# Standard library and entity store (std/*.doir, 04_Std.lean, libECRS)

State audited: v2 at 612869c, libECRS b731627, mizu df809df.
All runs used `doir-reference` on programs in `/tmp/std-audit-tests/` (scratch, not in the repository; the essential text is quoted here).
Findings F1–F6 were run again on an unmodified copy of the repository's own prebuilt binary, with the same result, except where marked.
"graph" is `--engine graph` and "mizu" is `--engine mizu`.
Paths are relative to the repository; a source link gives the file.

Summary, most severe first:

| # | Finding | Severity | Confidence | Known in docs? |
| --- | --- | --- | --- | --- |
| F1 | A closure type cannot be a parameter or result type unless something else happens to refresh the name table | high | high | no |
| F2 | Hidden stack slots (`std.extract_element` with a run-time index, nested collecting loops) are never freed inside a loop, so an ordinary loop overflows the stack | high/medium | high | only in general terms (`[MEM-Stack]`) |
| F3 | Generated closure code looks up `std.…` by name in the user's file, so a user's `std.pointers.load` silently changes results | medium | high | no |
| F4 | `std.fat_pointers.free` of the null that a refused collection yields is undefined | medium | high | no |
| F5 | The Mizu heap runs out for a program that frees everything, against the text of `[M-Heap]` | medium | high | mechanism yes, consequence wrongly denied |
| F6 | Overload choice counts functions that cannot be called, so a unique usable member is rejected as a tie | medium | high | no |
| F7 | Joining a function to a second set silently takes it out of the first | medium/low | high | no |
| F8 | `compiler.entities.declare` never returns when a draft's `parent` chain is a cycle | medium/low | high | no |
| F9 | Equal `std.closures.known(f, n)` calls make different types | low/medium | high | no |
| F10 | `04_Std` omits functions the lowering defines | low | high | no |
| F11 | Smaller library edges | low | high | partly |
| F12 | libECRS: reader accepts non-canonical and unbounded encodings; ids are unbounded; two smaller prose/theorem gaps | low | high | no |

## Is the heap in std/mizu.heap.doir correct?

### Takeaway
Its arithmetic, zero size, refusal, reallocation and alignment edges held up in every test.
The real problems are around it: its document promises it never runs out when it does (F5), and its companion `std.fat_pointers.free` is undefined on null (F4).

### Cited Findings
- **F5. A program that frees everything can still exhaust the region.** `[M-Heap]` says "a program that frees everything it allocates never runs out of the region" — [10_Machine.lean:932](/home/j/Dev/DOIR2/specification/DoirSpecification/10_Machine.lean). The heap only bumps `next`, and resets it only when `live` reaches 0 — [std/mizu.heap.doir:93-96](/home/j/Dev/DOIR2/std/mizu.heap.doir). So if lifetimes overlap (allocate the next buffer, then free the previous), nothing is ever reused.
  - Reproduction (`hp_churn.doir`): hold one 32 KiB block; repeat n times: allocate a new 32,760-byte block, free the old one, keep the new; free the last at the end. It counts null results. At most 64 KiB is ever live.
  - `mizu`, n = 5,000: `returned 0:u64`. `mizu`, n = 33,000: `returned 241:u64`, so 241 allocations were refused with only one block live. This is the 1 GiB `growCapacity` divided by about 32 KiB. (The n = 33,000 run used only the rebuilt binary.)
  - Faster variant with 1 KiB blocks aligned to 4 MiB, n = 400: graph `returned 0:u64`, mizu `returned 145:u64`.
  - Severity medium, confidence high. Acknowledgement: the text admits that blocks go "at the end of what the heap has used" and that only the last free starts over, but it draws the opposite conclusion. Returning null is itself permitted ("A target's heap may refuse at another size"), so this is a false claim plus unbounded fragmentation, not a refinement failure.
- **F4. `std.fat_pointers.free(null)` is undefined.** A collecting loop yields null when the heap refuses (`[B-Collect]`), but `std.fat_pointers.free` subtracts the header from its operand without a null test and frees that address — [05_Lower.lean:2932-2936](/home/j/Dev/DOIR2/specification/DoirSpecification/05_Lower.lean). `std.os.heap.free(null)` is defined to do nothing (`[OS-Heap]`), so callers will expect the same here.
  - Reproduction (`co_free_null.doir`): fill the heap with one 64 KiB block; `items := std.collect_for(…)` (null); `std.fat_pointers.free(items)`.
  - graph: `undefined behaviour: freeing a pointer that is not the start of a heap block`. mizu: `trapped outOfBounds`.
  - The rule text says `free(r)` "gives the buffer back" and never states that null is excluded. `std.fat_pointers.size(null)` has the same shape (by reading only). Severity medium, confidence high, not acknowledged.
- **Alignment and size edges, tested on both engines** (`hp_edge.doir`; allocate twice, check the address, free): 0 bits; alignments of 0, 7, 96 and 100 bits (not powers of two); 256 KiB alignment; and 2^64−1 bits (null on both). All agreed. For alignments of 2 GiB and above, mizu gives null where graph gives a block; that is documented ("also refuses when the region cannot grow or an address would overflow").
- **Double free is not detected on Mizu**: graph `undefined behaviour: freeing a heap block twice`; mizu `returned 3:u64`. Documented at [10_Machine.lean:933](/home/j/Dev/DOIR2/specification/DoirSpecification/10_Machine.lean); not a defect.
- **Threads**: the heap has no lock or atomics. The documents say so: it is safe because Lean Mizu switches threads only at `yield`, a parallel engine must run a heap call as one step, and recordings show a race on heap state — [10_Machine.lean:934-936](/home/j/Dev/DOIR2/specification/DoirSpecification/10_Machine.lean); also listed as a known gap in [roadmap.md](/home/j/Dev/DOIR2/roadmap.md) ("Mizu's heap state is accessed with plain accesses"). It is a real obligation on the future compiler, but known.

### Inferences
- F5 matters more than it looks because every growing `std.collect_*` buffer and every `reallocate` allocates the new block before freeing the old one. One long-lived block elsewhere is enough to stop all reuse.

### Gaps
- `doir-reference` has no option to choose a schedule, so I did not run new threaded heap programs under several schedules. The corpus program `OS-Heap.two_threads_collect_on_one_heap` declares `schedules: every`; I did not run the full self-test.

## Are closures correct, and is overload resolution as documented?

### Takeaway
Closures capture by value and call correctly when they work, but the most basic use, passing one to a function, is rejected with an internal error (F1). Overload resolution ranks by the weakest argument and does not check that a generic member can actually be called (F6).

### Cited Findings
- **F1. A closure type as a parameter or result type is rejected with an internal error.**
  - Reproduction (`cl_min.doir`, the whole program):
    ```
    f : (a: std.u32, b: std.u32) -> std.u32 => a `std.add` b
    A : type = std.closures.known(compiler.entities.of(f), (1 : std.u32))
    apply : (c: A) -> std.u32 => c((2 : std.u32))
    main : () -> std.u32 = { apply(A((10 : std.u32))) }
    ```
    Output: ``rejected [WF-Ty] no aggregate `%"built 2250"` ``. Expected `returned 12:u32`.
  - Same rejection when: the type is a result (`make : (n: std.u32) -> A`); the parameter is unused; the type comes from an imported file; the type is *erased* (`Er : type = std.closures.erased(S)` with `use : (c: Er) -> …`); no closure library is involved at all (an aggregate made with `std.builder.aggregate` and `compiler.types.of`).
  - It works when an unrelated line refreshes the table: adding `_ := compiler.entities.of(A)`, or adding `Er : type = std.closures.erased(S)` before `apply` in the known-closure program, gives `returned 12:u32`. A generic parameter `(T: deduced type, c: T)` or a pointer to `A` also works.
  - Likely cause (by reading; I did not patch it): `lowerAll` takes the name table once per round at [05_Lower.lean:3363](/home/j/Dev/DOIR2/specification/DoirSpecification/05_Lower.lean), then computes the type values, which adds built declarations to the table, then lowers functions with the old table. `aggFields` looks the aggregate up in that stale table at [05_Lower.lean:1275](/home/j/Dev/DOIR2/specification/DoirSpecification/05_Lower.lean).
  - The corpus program [IR-Build.closures](/home/j/Dev/DOIR2/tests/programs/IR-Build.closures.accept.doir) passes a closure by parameter, but its two `erased` lines happen to avoid the bug, so the gate misses it. Severity high, confidence high. The two closure limits in [roadmap.md:204](/home/j/Dev/DOIR2/roadmap.md) are different ones.
- **F3. Closure code is not hygienic.** `std.closures` generates functions in the *user's* file and refers to `std.extract_field`, `std.pointers.load`, `std.reinterpret_bits`, `std.byte_pointer` and `compiler.return` by path — [std/standard.closures.doir:67, 144-149, 177-183](/home/j/Dev/DOIR2/std/standard.closures.doir), [std/standard.builder.doir:59](/home/j/Dev/DOIR2/std/standard.builder.doir). Paths are looked up from where they are, and a program's own `std` namespace comes first (`[STD-Source]`).
  - Reproduction: a normal `known` + `erase` program calls `e(4)` with 9 captured in `a + b`. Output `returned 13:u32`. Add to the same file `std : namespace = { pointers : namespace = { load : (P: deduced type, p: P) -> A => A((1000 : std.u32)) } }`, which the program itself never calls. Output becomes **`returned 1004:u32`**, a silent wrong answer. A more specific `load : (p: compiler.types.pointer(std.u32))` gives a confusing `[WF-Type]` rejection instead.
  - Declaring parts of `std` is a supported thing to do (targets' layers, `STD-Source.own_name_over_std`). `compiler.functions.of`/entity references would avoid it for functions that have entities. Severity medium, confidence high. That `std.builder.path` looks names up at the use site is documented; that `std.closures` depends on it is not.
- **F6. `fit` counts functions that cannot be called.** The comment says "0 when it cannot be called so" — [std/standard.overloads.doir:19](/home/j/Dev/DOIR2/std/standard.overloads.doir) — but a parameter whose type is generic has no `type_of`, so `agree` returns 1 for any argument.
  - Reproduction: members `any : (T: deduced type, a: T, b: T)` and `by_u32 : (T: deduced type, a: T, b: std.u32)`, call `pick((1 : std.u8), (2 : std.u32))`. Only `by_u32` can be called. Output: ``rejected [Overload-Tie] a call of `pick`: two functions of the set fit equally well``. Without joining `any`: `returned 2:u32`.
  - Consequence 2: with `any` alone and `(u32, u64)`, the error is ``[D-Deduce] `T` is deduced as both std.u32 and std.u64``, not `[Overload-None]`.
  - Consequence 3: `(u32, u32)` also ties, although `by_u32` matches one parameter exactly; the result is the minimum over parameters (line 40). This follows the documented three-level rule but not "the member that fits best".
  - Leading `is_same_type` assertions, the way this library itself constrains a generic pointer parameter, are not consulted either (by reading only). Severity medium, confidence high, not acknowledged.
- **F7. A function is in only one set.** `member` is a single attribute and `join` overwrites it — [std/standard.overloads.doir:9-17](/home/j/Dev/DOIR2/std/standard.overloads.doir).
  - Reproduction: create sets `plus` and `sum`; `join(plus, f)`; `join(sum, f)`; call `plus((3 : std.u32))`. Output: ``rejected [Overload-None] a call of `plus`: no function of the set takes these arguments``. No diagnostic at the second `join`.
  - "the set it is in" hints at one set, but a silent removal is not documented. Severity medium/low, confidence high.
- **F9. `known` is not one type per function and count.** `A` and `B`, both `std.closures.known(compiler.entities.of(f), (1 : std.u32))`: `compiler.types.is_same_type(A, B)` gives 0. A function taking an `A` rejects a `B`. `erased` deliberately deduplicates ("One type for every closure of a signature", [line 114](/home/j/Dev/DOIR2/std/standard.closures.doir)); `known` does not, while its comment says "*The* type of the closures of `function` with its first `captured` parameters bound". Two libraries that spell the same closure type cannot exchange it. Severity low/medium, confidence high.
- Confirmed correct: capture is by value; closures with no captures and closures returning void work, directly and erased; recursion through an erased closure gives 5! = `returned 120:u32`; a closure run at compile time works; mismatched signatures are rejected. The caller must keep the environment alive, which is documented at [line 10](/home/j/Dev/DOIR2/std/standard.closures.doir).
- Order: joining the same function twice does not cause a tie. A set called by a `_` line *between* two `join` lines sees only the earlier members (observed 1 there, 2 later). That follows from `_` lines running in order (`[AT-Set]`), but `std.overloads` does not warn about it. Low.

### Inferences
- F1 affects every frontend that declares a type from compile-time code and uses it in a signature, not just closures.

### Gaps
- I did not verify F1's cause by patching the lowering.

## Is the declaration builder robust against misuse?

### Takeaway
Mostly yes: about 20 misuse programs gave clear rejections. One makes the compiler loop forever (F8), and a few mistakes are silently ignored.

### Cited Findings
- **F8. A cyclic `parent` makes `declare` loop forever.** `isFinished` follows `parent` with no bound or visited set — [05_Lower.lean:1996-2004](/home/j/Dev/DOIR2/specification/DoirSpecification/05_Lower.lean). The neighbouring `fileRoot` has fuel, and readers have `nestingLimit`.
  - Reproduction (`bd_cycle.doir`): inside a builder, `f := std.builder.function(here, …)`, `compiler.attributes.set(f, compiler.attributes.parent(f))`, `compiler.entities.declare(f)`. No output; killed by a 20 s limit using 19.7 s of CPU (exit 124), twice. A cycle through `signature` instead is rejected properly: `[E-Declaration] entity 2242 is nested too deeply`.
  - Severity medium/low (a buggy frontend hangs the compiler with no location), confidence high, not acknowledged.
- Rejected properly: missing terminator, self-reference, a line used before it is made or from another function, text after a return, duplicate name (`[I-Extern]`), marker name, unreadable constant or path, unknown value kind, missing `declared_type`, `none` as parent or value, double `declare`, an aggregate containing itself.
- Silently accepted (low): a draft never declared simply vanishes; `std.builder.parameter` on an *aggregate* attaches to the aggregate's `type` path and is ignored (`returned 7:u32`); names no program can write are accepted, such as `"a b.c"` and the empty string.
- Clashing by scope: naming a built parameter `compiler` did not break the generated `compiler.return` line (`returned 3:u32`).

### Inferences
- The unwritable names are harmless until something prints the program or looks for `a b.c` as a path.

### Gaps
- I did not test whether a build with an unwritable name survives `--write-binary`; that command reads only written lines.

## Are the integer and collect/loop/defer helpers right at the edges?

### Takeaway
Zero iterations, early exits, nested collections and refused allocation behave as specified and do not leak heap. Stack use inside loops is the problem (F2).

### Cited Findings
- **F2. Hidden stack slots accumulate per iteration.** Three constructs allocate a stack slot the programmer never wrote, at the point of use, and a stack block lives until the *function* returns (`[MEM-Stack]`):
  - `std.extract_element`/`std.insert_element` with a run-time index copy the whole array to a new slot each time — [05_Lower.lean:3107-3122](/home/j/Dev/DOIR2/specification/DoirSpecification/05_Lower.lean);
  - a loop that builds an array allocates the array and a counter — [05_Lower.lean:2614](/home/j/Dev/DOIR2/specification/DoirSpecification/05_Lower.lean);
  - a heap-collecting loop allocates three cells — [05_Lower.lean:2746-2748](/home/j/Dev/DOIR2/specification/DoirSpecification/05_Lower.lean) (by reading).
  - Reproduction (`ee_loop.doir`): sum `std.extract_element(table, k % 1024)` for k < n over a `std.u64` array of 1024. n = 100: both engines `returned 4950:u64`. n = 2100: graph `returned 1048878:u64`, mizu **`trapped stackOverflow`** (8 KiB × 2,048 = the 16 MiB stack).
  - Reproduction (`co_stack4.doir`): a loop whose body fills a one-element array of a 64 KiB type; n = 300: mizu `trapped stackOverflow` (the graph run hit my 250 s limit without ending). n = 4 returned normally in an earlier variant of it.
  - `[MEM-Stack]` allows an engine to overflow earlier than the reference, so refinement technically holds. But reading a table by index in a loop is ordinary code, and the lowering given here makes it fail on every bounded-stack backend. Neither `[B-Loop]` nor `[B-Collect]` mentions it. Severity high/medium, confidence high.
- Heap leaks: returning from the inner of two nested collecting loops left the whole 64 KiB free (`co_nested_leak.doir`, `returned 1:u64`, both engines). Collecting 20 elements of an empty aggregate works (`returned 20:u64`).
- **F11. Helper edges** (`de_edges.doir`, `returned 311:u64` on both engines):
  - `std.integer.align_up((18446744073709551609 : std.u64), 16)` and `align_up((250 : std.u8), 16)` wrap to 0. The comment promises "the smallest multiple … no less than `value`" and requires only that `alignment` is a power of two — [std/standard.integer.doir:18](/home/j/Dev/DOIR2/std/standard.integer.doir).
  - `is_power_of_two((-128 : std.i8))` is 1. The comment says "unsigned", but nothing checks it.
  - `std.clamp(5, 9, 3)` gives 3; a reversed range is neither checked nor mentioned.
  - `std.closures.known(add, 5)` on a two-parameter function is accepted, giving a closure that captures both and takes none (`returned 5:u32` for 9 − 4).
  - A captured function's default arguments are lost: with `b: std.u32 = 5`, calling the closure without `b` gives `[F-Default] … needs an argument`.
  - A member with a `pack` parameter can never be chosen: a direct `f(3, 4)` works, the same call through a set gives `[Overload-None]`.
  - `erase` has a written message for a non-pointer argument, "a closure is erased through a pointer to where it is stored". The user sees ``[D-Deduce] nothing at this call solves `Known` `` instead.
  - All low severity, high confidence, not acknowledged.
- `std.for` has no built-in counter or step, so bounds and negative steps are the program's own arithmetic. A `std.u8` counter with `i <= 254` stops correctly; zero iterations gives 0.

### Inferences
- F2 could be fixed in the lowering by hoisting fixed-size slots out of loops (one slot per use site), which needs no new operation.

### Gaps
- Overflow of the doubled capacity in `[B-Collect]` (`newCap × stride`) wraps in 64 bits by reading, but no reachable heap size triggers it.

## Does 04_Std.lean agree with std/*.doir and with the prose?

### Takeaway
The primitives agree in what I tested. The inventory is incomplete, and several documented functions have no worked program.

### Cited Findings
- **F10. Names the core defines but `04_Std` does not list:**
  - `std.extract_element` and `std.insert_element` are lowered at [05_Lower.lean:3087](/home/j/Dev/DOIR2/specification/DoirSpecification/05_Lower.lean) and used by a corpus program, but appear nowhere in `04_Std` (table, `prims` or `control`). No prose states that a run-time index out of range is undefined; observed: graph `undefined behaviour: access of 8 bytes at offset 72 of a 32-byte allocation`, mizu `returned 4:u64` (garbage).
  - `std.logical_not` and `std.logical_and` are in `prims` ([04_Std.lean:155](/home/j/Dev/DOIR2/specification/DoirSpecification/04_Std.lean)) but missing from the `[STD-Prim]` table.
  - `compiler.calls.tail` is in `compilerNames` but missing from the `[STD-Compiler]` table row for calls ([04_Std.lean:185](/home/j/Dev/DOIR2/specification/DoirSpecification/04_Std.lean)).
  - `std.pointer`, the machine-tier address type ([10_Machine.lean:653](/home/j/Dev/DOIR2/specification/DoirSpecification/10_Machine.lean)), is not in `[STD-Types]`.
  - `std.fat_pointers.{size, free}` and `std.os.heap.*` are in the prose but in no list. So the check in [11_Files.lean:224-229](/home/j/Dev/DOIR2/specification/DoirSpecification/11_Files.lean) that `std`'s source "declares nothing the core defines" cannot catch a clash with these or the two element functions.
  - Severity low, confidence high.
- `std.overloads`, `std.closures` and `std.builder` are documented only by comments in their files. The rule names their diagnostics use, `[Overload-None]` and `[Overload-Tie]`, are defined nowhere in the specification (search of `specification/DoirSpecification`, `tools` and `STYLE.md` found none). Low.
- No corpus program mentions (search of `tests/programs`): `std.collect_for`, `std.would_overflow.*`, `rotate_left`, `std.square_root`, volatile loads or stores, `std.insert_element`, or `std.builder.typed_call`/`type_from` directly. `is_power_of_two`, `align_up` and `align_down` are covered by one program.

### Inferences
- The heap source does use `std.would_overflow.add`, so that one is exercised indirectly on Mizu.

### Gaps
- The untested list is a text search. Graph-level examples (`13_Examples`) may cover the underlying opcodes.

## Does the libECRS specification have correctness holes?

### Takeaway
No serious hole found. It has no `sorry`, `axiom` or `native_decide`, and the theorems prove what the README's table claims. The remaining points are small.

### Cited Findings
- **F12a. The reader accepts many encodings of one store, some unbounded.** The text says "a damaged or hostile file is refused with an error rather than believed" — [03_File.lean, `[EC-Read]`](/home/j/Dev/DOIR2/libECRS/specification/EcrsSpecification/03_File.lean). Checked in Lean: a file with an overlong LEB128 `made`, an overlong payload and a duplicated, unused string table reads back equal to the canonical store (`(true, false)`: same store, different bytes). A number padded with 1,000 continuation bytes is accepted (`true`); `readUleb` is bounded only by file size — [02_Bytes.lean, `readUleb`](/home/j/Dev/DOIR2/libECRS/specification/EcrsSpecification/02_Bytes.lean). An implementation with a normal 5- or 10-byte limit would disagree with the specification, and a content hash of a file does not identify its store. Low.
- **F12b. Component numbers and partitions have no upper bound.** Entities must fit 32 bits, but a component numbered 2^70 in partition 2^90 is well formed and round-trips (`(true, true)`). No fixed-width implementation can be correct for all well-formed stores. Repeated field names in one component are also valid (`true`). Low.
- **F12c. `apply` cannot tell a later store from an unrelated one.** `[EC-Apply]` says changes apply "to the store they were made from, or to a later one"; the check compares only entity counts — [01_Changes.lean, `Store.apply`](/home/j/Dev/DOIR2/libECRS/specification/EcrsSpecification/01_Changes.lean). Changes from another store with no more entities are applied silently and their references land on unrelated entities. By reading. Low; a caller obligation that should be stated.
- **F12d. Laws not proved:** nothing states what `clear` or `referring` give (only that `clear` keeps a store well formed). The README does not claim otherwise. Low.
- Holds up: numbers are never reused, so generations are unnecessary; references to cleared entities are documented as finding nothing; running out of entity numbers returns `none`; iteration during mutation cannot arise because stores are values; the order and round-trip theorems cover every well-formed store.

### Inferences
- `[EC-AnyOrder]` is proved only for work whose `base` equals the current count, while the prose of `[EC-Apply]` is more general. The general statement looks true by reading, since no renumbering occurs.

### Gaps
- The production store does not exist yet (planned), so nothing was compared with an implementation.

## Suspicions checked and refuted

### Takeaway
These looked wrong and are not.

### Cited Findings
- Operator precedence in the heap's size and alignment formulas: backtick operators associate left, so the formulas are right (tested at the edges above).
- `[B-Collect]` pointer tagging: every buffer has at least an 8-byte header and 8-byte alignment, so the low bit is free.
- Early exit from nested collecting loops leaking: no leak (see above).
- Joining a function twice to one set causing a tie: no (`returned 3:u32`).
- A set that is itself a member of another set recursing: the chosen function's own hook does not run, as documented (`returned 3:u32`).
- A set called recursively from its own member: works (`returned 120:u32`).
- Unusual but documented: taking `std.functions.address` of a set gives the placeholder function, not a member.
- `append` renumbering a component with a program-fixed number (5 becomes 64): intended, components match by name, and a `#guard` tests it.

### Inferences
- None.

### Gaps
- Environment note: the installed `/usr/bin/lake` is Lean 4.36.0 and ignored the pinned 4.37.1, so my rebuild used 4.36.0. That is why the main findings were repeated with the repository's own binary.
