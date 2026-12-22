# Lowering and compile-time evaluation (`05_Lower.lean`)

State audited: branch `v2`, commit 612869c, in a scratch copy (`/tmp/doir-audit-lower/DOIR2`). `doir-reference` was rebuilt from that source; its self-test passes 227/227, so **none of the defects below is caught by the corpus**.
All `file:line` references are to `specification/DoirSpecification/05_Lower.lean` (short: [L]) unless another file is named. Line numbers were read from the file, and outputs are pasted from real runs (graph engine; Mizu agrees unless noted, because both engines run the same wrongly lowered graph).
"Acknowledged" means: searched `roadmap.md`, `drafts/`, `doir-v2-notes.md`, and the prose of the module. **None of L1-L13 is acknowledged there.**
Surface programs (`.doir`) are used where shorter; constants cross to runtime implicitly there (`[S-ToRuntime]`).

Ranking (most severe first):

| # | Defect | Severity | Confidence |
| --- | --- | --- | --- |
| L1 | Float `is_greater`/`is_greater_equal` fold to the opposite comparison at compile time | high (silent wrong value) | certain |
| L2 | Blocks and deferred blocks see names where they are *run*, not where they are *written* (shadowing captures) | high (silent wrong value) | certain |
| L3 | A `compiler.return` in a block reached through an alias, or through a block written outside an inlined function, returns from the branch and not the function | high (silent wrong control flow) | certain |
| L4 | Specialization key omits pack element types | high (silent wrong value, order dependent) | certain |
| L5 | Specialization key omits the deduced `-> _` result type | high (type hole / false rejection) | certain |
| L6 | A block passed in a pack is neither spliced nor in the key: second call runs the first call's block | medium-high (silent wrong value) | certain |
| L7 | Endless specialization and endless inlining: hang or out-of-memory, no diagnostic | medium-high | certain |
| L8 | Code that runs only at compile time is never IR-verified, so ill-typed conversions are accepted there | medium | certain |
| L9 | Values worked out by primitives are not "known at compile time" inside a function the interpreter runs, so one body is accepted at run time and rejected at compile time | medium | certain that it happens; design intent unclear |
| L10 | `compiler.types.array` length: negative hangs, large length exhausts memory | medium | certain |
| L11 | Early-return `std.if` is translated by copying the rest of the function: exponential | medium | certain |
| L12 | A by-value recursive struct returned from a loop overflows the stack (process abort) | medium | certain |
| L13 | Smaller acceptance and prose/code mismatches (a-i) | low to medium | see each |

## Does lowering miscompile or wrongly accept/reject any program?

### Takeaway
Yes. Five independent causes produce a silently wrong result in accepted programs (L1-L4, L6), and L5 lets a program load 4 bytes through a pointer to 1 byte by type confusion. The common roots are (i) name lookup by "view" instead of by the environment at the point of writing, (ii) a syntactic exit analysis that is not kept in step with the real translation, (iii) an instance key that leaves out type information, and (iv) duplicated lowering paths for known and unknown operands.

### Cited Findings

**L2. Blocks are not hygienic under shadowing (high).** — [L]:1077 (`Context.envFind`), [L]:658-667 (`Binding.quoted` keeps body and frame but no environment), [L]:2919-2926 (`std.defer`), [L]:2438-2441 (`compiler.run_block`)
- The prose says a block "names the bindings around the line that wrote it" ([L]:16) and "a block runs in the view it was written in" ([L]:687-688). The environment used, however, is the one at the place that *runs* the block, filtered only by function view. Any inner block of the same function that redeclares a name captures it. Shadowing in a nested block is legal: `[WF-Unique]` is per block (`01_Syntax.lean`:189-201).
- Repro A, `--arg u1:1`, expected `1`, **actual `returned 2:u32`**:
```
main : (c: std.u1) -> std.u32 = {
    x : std.u32 = compiler.stages.comptime_to_runtime((1 : std.u32))
    get : block = { compiler.block_result(x) }
    r : std.u32 = std.if(c, {
        x : std.u32 = compiler.stages.comptime_to_runtime((2 : std.u32))
        y : std.u32 = compiler.run_block(get)
        y
    }, { x })
    r
}
```
- Repro B (defer): the same cleanup sees a different variable depending on the exit taken. With `--arg u1:1` **traces 2**; with `u1:0` traces 1:
```
doir : namespace = { trace : (value: std.u64) -> void }
main : (c: std.u1) -> void = {
    x : std.u64 = compiler.stages.comptime_to_runtime((1 : std.u64))
    _ : void = std.defer({ doir.trace(x) })
    _ : void = std.if(c, {
        x : std.u64 = compiler.stages.comptime_to_runtime((2 : std.u64))
        compiler.return(nothing)
    }, { nothing })
    nothing
}
```
- The same happens for a block run in a `std.for` body that redeclares the name (traces 9, expected 5). If the inner name has another type, a valid program is rejected instead: `rejected [WF-Type] the value of `z` has type std.u8, where std.u32 is expected`.
- Passing a block to an *inlined function* that reuses the name is fine, since that function has its own view.

**L3. The exit analysis misses some returns, so `compiler.return` leaves only the branch (high).** — [L]:2435-2455 (`escapes`), callers [L]:2511 (`std.if`) and [L]:2622-2623 (loops)
- `escapes` re-derives syntactically which exits a branch can take. When it finds none, `translateIf` gives the branch the outer exits but the γ's own result types ([L]:2512-2518), so a missed return yields its value as the *value of the `std.if`*. Two misses:
  - It tracks `name : block = {…}` only. A line `b : alias = leave` (form #4, valid `[A-Bind]`) falls into `| _ => pure ()` ([L]:2454).
  - The top-level call passes the current `c`, not `{ c with frame := tf }`; names are looked up in the view of the function containing the `std.if`, not the view of the block's writer. The recursive call does it right ([L]:2448). So a block passed to an inlined function, which itself uses another block of the caller, is missed.
- Repro A (alias), `--arg u1:1`, expected `7`, **actual `returned 1007:u32`**:
```
main : (c: std.u1) -> std.u32 = {
    leave : block = { compiler.return((7 : std.u32)) }
    r : std.u32 = std.if(c, { b : alias = leave; v : std.u32 = compiler.run_block(b); v }, { (8 : std.u32) })
    r `std.add` (1000 : std.u32)
}
```
- Repro B (ordinary guard function, no alias), `--arg u1:1`, expected `7`, **actual `returned 1007:u32`**:
```
guard : (c: std.u1, b: block) -> std.u32 = { r : std.u32 = std.if(c, b, { (0 : std.u32) }); r }
main : (ok: std.u1) -> std.u32 = {
    fail : block = { compiler.return((7 : std.u32)) }
    r : std.u32 = guard(ok, { v : std.u32 = std.if(ok, fail, { (8 : std.u32) }); v })
    r `std.add` (1000 : std.u32)
}
```
- When types or the region shape differ, the user gets an internal-looking rejection. Alias inside a loop body: `rejected [RV-Region] the region yields [Doir.Ty.int 32 false, Doir.Ty.state], but must yield [Doir.Ty.int 1 false, Doir.Ty.int 32 false, Doir.Ty.state] (function 0)`.
- This breaks `[B-Return]` ([L]:2492-2493): "a `compiler.return` in a branch then ends the function, not the branch".

**L4. The specialization key omits the types of pack elements (high).** — [L]:1403-1406 (`specificationKey`: a runtime element is `"_"`), [L]:1409 (a constant is its digits, no type), consumed at [L]:1379-1381
- Two calls whose packs differ only in element types share one instance. The prose says instances are "memoized on the function, the stage and the bindings of every parameter that is not a runtime parameter" ([L]:1368-1369); an element's type is compile-time information the body can read with `compiler.packs.type_of`.
- Repro A: pointers erase to one graph type, so the verifier cannot notice. Expected `8064`, **actual `returned 8008:u32`; swapping the two lines `a` and `b` gives `64064`**:
```
size : (v: pack) -> std.u32 = {
    T : type = compiler.packs.type_of(v, (0 : std.u64))
    P8 : type = compiler.types.pointer(std.u8)
    std.if(compiler.types.is_same_type(T, P8), { (8 : std.u32) }, { (64 : std.u32) })
}
main : () -> std.u32 = {
    p := std.stack.allocate(std.u8)
    q := std.stack.allocate(std.u64)
    a : std.u32 = size(p)
    b : std.u32 = size(q)
    a `std.multiply` (1000 : std.u32) `std.add` b
}
```
- Repro B: a generic load through a pack, called first with a `u8` pointer then a `u32` pointer holding `0xAABBCCDD`, **returns 221 (0xDD)**: the second call loads one byte.
- Repro C: constants `(5 : std.u8)` and `(5 : std.u64)` in a pack: same instance, `8008` where `8064` is right.
- Repro D: runtime `u8` then runtime `u64` is a false rejection of a valid program: `rejected [WF-Type] `call` expects operands of types [Doir.Ty.int 8 false], got [Doir.Ty.int 64 false] (function 0, at %5)`. In effect a variadic function can be used with only one type list per program.
- The corpus has a single `F-Pack` program (`tests/programs/F-Pack.pack_count_get_and_forward.accept.ir.doir`), and it uses one element type.

**L5. The specialization key omits the deduced result of `-> _` (high).** — [L]:1604 (adds hidden parameter `" result"`), [L]:1646-1647 (only written deduced names go into the parameters), [L]:1379-1381
- `[D-Deduce]` calls a `-> _` result "a hidden deduced parameter" ([L]:1594), but it is not part of the instance. The second call reuses the first instance, and nothing checks its result type.
- Repro, **accepted; graph engine: `undefined behaviour: access of 4 bytes at offset 0 of a 1-byte allocation`; Mizu: `returned 1:u32`**:
```
f : (p: std.byte_pointer) -> _ = { compiler.return(p) }
main : () -> std.u32 = {
    p := std.stack.allocate(std.u8)
    std.pointers.store(p, (1 : std.u8))
    a : std.byte_pointer = f(p)
    b : compiler.types.pointer(std.u32) = f(p)
    std.pointers.load(b)
}
```
- Delete the unrelated line `a` and it is correctly rejected: `[WF-Type] the returned value has type compiler.types.pointer(std.u8), where compiler.types.pointer(std.u32) is expected`. So whether `b` is legal depends on an earlier line.
- With integer results of two widths the failure is a false rejection naming the caller: `[RV-Region] the region yields [… 32 …] but must yield [… 64 …]`.

**L6. Blocks inside packs (medium-high).** — [L]:1762 (inlining is triggered only by a parameter that *is* a block), [L]:1411 (`bindingKey … | _ => "?"`), [L]:1664-1667
- `[X-Call]` ([L]:1749) says a call "is inlined when it passes a block". A block in a pack is not detected; a separate instance is made, keyed `"?"`, so all blocks collide.
- Repro: `run : (x: std.u32, v: pack) -> std.u32` does `b : _ = compiler.packs.get(v, zero)` and `r = compiler.run_block(b)`. `main` calls it with a block yielding 1, then one yielding 2, and returns `10*a + b`. Expected `12`, **actual `returned 11:u32`**.
- By reading only: such a block also could not see its writer's variables or return from its writer, since the instance's environment holds neither.

**L13. Smaller mismatches.**
- (a) *Void destination with an early-return branch* (low-medium): `v : void = std.if(c, {return}, {block_result(x)})` binds `v` to a `u32`; `std.integer.add(v, v)` is accepted and returns 8 for x = 4. The early-return path checks only `t != .void` — [L]:2529-2535. The ordinary path rejects this — [L]:2480.
- (b) *Known branch values accepted only if the other branch returns* (low): in `.ir.doir`, a branch yielding a compile-time constant under a runtime condition is `[WF-ToRuntime]`-rejected ([L]:2482), but accepted (returns 2) when the other branch returns — [L]:2533-2536. `[B-If]` says "the branches yield runtime values" ([L]:2489).
- (c) *Tail call after `defer`* (low): `[B-Defer]` says no tail call may follow a deferred block ([L]:918). `compiler.calls.inline` of a generic function with `defer` then `tail g(x)` is accepted, running `g` and then the cleanup — [L]:1737-1740 tests the splice exit, which `deferCont` leaves in place.
- (d) *`compiler.diagnostics.assert` does not check for `u1`* (low): the error text says it "takes a u1" ([L]:2992) but a `u32` constant 1 passes and a runtime `u32` 2 is accepted and `trapped unreachable` — [L]:2985-2991.
- (e) *Function flags are not followed through aliases* (medium-low): with `G : alias = F` and `_ : type = compiler.stages.never_comptime(F)`, a function `g : G` is not marked, nor is `g : F` if the modifier names `G`; both give `rejected [C-Call] … mark its type never_comptime`, advice the user already followed. `fnFlags` uses `resolve?`, which does not follow aliases — [L]:1319-1323. Aggregate modifiers do follow them — [L]:1314.
- (f) *A local function whose named type is declared later in the body is not found* (medium-low): `f : F = {…}` before `F : type = (x: std.u32) -> std.u32` inside a body gives `rejected [I-Extern] `f` is not a function of this program…`; the other order returns 3. The same order dependence exists in a script's root (a file ending `compiler.halt()`), but not in an ordinary file. Cause: `fnType?` is asked of a half-filled table — [L]:296-299, [L]:367.
- (g) *`[V-Move]` tracks binding ids only* (low, may be intended): after `y := x`, `compiler.move(x)`, reading `y` is accepted, although `[A-Bind]` says a path value names the *existing* binding. Likewise `compiler.move(p)` of an inlined function's parameter leaves the caller's argument readable, and `packs.get` of a moved element works again — [L]:1080-1084, [L]:3068-3075.
- (h) *`std.insert_element` never folds* (low): on fully known operands in a namespace-level line it is rejected with `[C-Call] the array would run when the program runs…`, though `std.insert_field` folds — [L]:3100-3105 against [L]:3162-3163.
- (i) *Unused bad paths are accepted* (low): `a : std.u32 = missing` and `b : alias = also_missing` at namespace level compile if nothing uses them. `[X-Lower]` says "every namespace-level value is computed" ([L]:3343) but path values are skipped — [L]:3374-3376. (`[A-Res]` says an *alias* is followed where used, so only the typed line contradicts prose.)

### Inferences
- L2 and L3 hit ordinary guard/cleanup code, so frontends that lower onto quoted blocks would meet them early.
- Fix directions (not tried): L2, resolve a quoted block's free names against the environment as it was when the block was bound (keep the ids visible at that point). L3, record which exits the translation actually used, or treat an unresolved block argument as escaping, and pass the writer's frame. L4-L6, key instances on the full structural `ParameterSpecification` and the result type, not on rendered text.

### Gaps
- Not probed in depth: atomics/threads, `compiler.paste`/import merging, `union` constructors. Those are read-only reviewed.
- Side finding outside this module (`03_Surface`): `show : block = { doir.trace(n) }` with a void call last is rejected with `[WF-Val] `%"surface 0"` cannot be bound to a call`; adding `nothing` avoids it. The cause was not traced.

## Do compile-time and run-time evaluation give identical results?

### Takeaway
Integers and most float operations do, on a boundary-value sweep. Float `>` and `>=` do not, compile-time evaluation accepts ill-typed conversions, and some valid bodies cannot run at compile time.

### Cited Findings

**L1. Float greater-than folds as less-than (high).** — [L]:3262-3265 against [L]:3271; `04_Std.lean` table (`both "is_greater" .gt (some .flt) true`)
- `std.float.is_greater` is the opcode `flt` with operands swapped. The swap is applied at line 3271, after the early return to `foldPrim` at line 3265, so folded comparisons are never swapped. This affects `std.float.is_greater`, `std.float.is_greater_equal` and the `std.is_greater`, `std.is_greater_equal` wrappers on floats.
- Repro (2.5 > 1.5), **actual `returned 0:u1`**; the same comparison on a runtime `x = 2.5` returns `1:u1`:
```
one : std.f32 = 1.5
two : std.f32 = 2.5
wrong : std.u1 = std.float.is_greater(two, one)
main : () -> std.u1 = {
    r : std.u1 = compiler.stages.comptime_to_runtime(wrong)
    _ : _ = compiler.return(r)
}
```
- `std.is_greater_equal(1.5, 2.5)` on `f64` constants returns `1:u1`.
- Sweep: ~1,500 operand pairs over i8/u32/i64 arithmetic, division, remainder, shifts, rotates, xor, overflow tests and conversions, and f32 arithmetic, comparison, square root and conversion, including infinities, NaNs, −0 and subnormals. Every mismatch was in `is_greater`/`is_greater_equal` on floats (16 of 156 batches; both engines alike). Integer wrap, shift amounts at or above the width, `INT_MIN / -1`, and NaN payloads agreed.
- `roadmap.md`:115 lists "`gt` without swapped operands" as a mutation the Mizu lockstep catches; that covers the backend, not this folding path.
- It also applies in runtime bodies wherever both operands are known, including parameters of inlined functions (by reading: the test at [L]:3262 is on every non-interpreted stage).

**L8. Compile-time code escapes the IR verifier (medium).** — [L]:3288-3304 (`foldPrim` runs `evalInst` with no check), [L]:1502-1509 (`foldCall` interprets without `checkFunction`), [L]:3430-3432 (interpreted instances are pruned *before* `verifyModule`)
- `a : std.u64 = 300`, `b : std.u8 = std.numbers.widen(a)`: **accepted, 44**. On a runtime `a`: `rejected [N-Convert] widen goes from 64 to 8 bits; use truncate to narrow`.
- `std.numbers.truncate` from `u8` to `u64` is accepted at compile time (200), and so is `std.reinterpret_bits` from a `u64` to an `f32` (upper bits dropped).
- The same through a call: `g : (T: deduced type, a: T) -> std.u8 = { b : std.u8 = std.numbers.widen(a); b }` used only as `v : std.u8 = g((300 : std.u64))` is accepted and gives 44.

**L9. Constants computed inside interpreted code are not known (medium).** — [L]:3262 (`c.frame.stage != .interpreted`), similarly [L]:1775 and [L]:1845
- A generic body with `n : std.u64 = std.integer.add((1 : std.u64), (1 : std.u64))`, `A : type = compiler.types.array(std.u32, n)`: called with a runtime argument it returns 5; called with a known argument, `rejected [C-Valid] the length of compiler.types.array is known at compile time`.
- Likewise `std.if(1+1 == 2, …, { assert(false) })`: splicing drops the dead branch at run time but not in a compile-time run, which is `rejected [DG-Assert] assertion failed: dead`.
- `[C-Call]` says a folded call's "value is what running it gives" ([L]:1500). `roadmap.md`:204 lists related but different limits (`always_comptime`, `std.closures.erase`).

### Inferences
- Moving the operand swap before the fold, and sending folded operations and interpreted functions through `checkFunction`, would close L1 and L8.

### Gaps
- f64 arithmetic was only spot-checked, and 16-bit integers were not swept.

## Does compile-time evaluation terminate or fail with a clear diagnostic? Does `compiles` leak? Is the result order independent?

### Takeaway
A run of the interpreter is bounded and reports `[IL-Steps]`, but lowering itself has no bound: specialization, inlining and type size can hang or exhaust memory. No leak from `compiler.compiles` was found. Order dependence exists in several places.

### Cited Findings

**L7. No limit on specialization or splicing (medium-high).** — [L]:1424-1428 (`drain`), [L]:1763-1767 (inlining ignores `splicing` unless it comes from `flatten`), [L]:1808-1827
- `f : (n: comptime std.u32, x: std.u32) -> std.u32` whose body calls `f(n + 1, x)` under a runtime condition: **no output, killed after 20 s**. It also defeats `compiler.compiles`, which lowers instances with the same loop ([L]:2311-2314, by reading).
- A recursive function whose type is `always_inline`, with a runtime condition: **`INTERNAL PANIC: out of memory`** under an 8 GB limit.
- A recursive function that takes a block (always spliced): **no output, killed after 20 s**. Nothing in the prose says such recursion is illegal.
- A loop that never ends in compile-time code is handled: `rejected [IL-Steps] `f` did not finish within the compile-time step limit`. A hook that calls its own function is handled: `rejected [Q-Cycle] computing `hk` …`.

**L10. Array lengths (medium).** — [L]:2969-2973, [L]:998-1004 (one field per element is materialised)
- `n : std.i32 = -1`, `compiler.types.array(std.u8, n)`: the bit pattern 4294967295 is taken as the length; **no output, killed after 20 s**. `n = 100000000`: **`INTERNAL PANIC: out of memory`**. 3,000 elements take 0.3 s and 30,000 take 6 s, so growth is worse than linear. The length's type and sign are not checked.

**L11. Exponential translation (medium).** — [L]:2524-2537
- `rest` is translated once in every branch that falls through. n consecutive lines of `std.if(c, { std.if(c, { return }, { nothing }); nothing }, { nothing })` translate the tail 2^n times or more. User time: n = 8: 0.46 s, 9: 1.2 s, 10: 7.3 s; n = 11 did not finish in 60 s on a loaded machine. `[B-Return]` describes the substitution but not this cost; any compile-time effect in `rest` is repeated too (by reading).

**L12. Crash on a recursive struct (medium).** — [L]:2547-2557 (`zeroOf` recurses on by-value fields), reached from [L]:2634
- `S : type = { next : S; v : std.u32 }` with `main : (p: P, c: std.u1) -> S`, `P` a pointer to `S`, whose `std.while` body does `compiler.return(std.pointers.load(p))`: **`Stack overflow detected. Aborting.` (core dump)**. Without the loop the same type is properly rejected: `[Q-Cycle] aggregate 0 contains itself by value`. The comment at [L]:1277 says the field list is reserved first, but the code does not do so.

**Order dependence (L4, L5, L13f, and one more).**
- L4 and L5: swapping or deleting an unrelated call changes a result or a verdict.
- A value is computed once and kept ([L]:1526-1559), so a `_` line that merely *reads* it freezes it early. `marked : std.u32 = compiler.attributes.count(Cold)` is 1 when a later `_` line attaches one `Cold`; adding `_ := compiler.diagnostics.assert(std.is_equal(marked, 0), …)` before that line makes the program's `marked` **0**. `roadmap.md` (entities entry, line 186) and [L]:3353, 3368 say `_` lines run first, then values are computed. Severity low-medium.

### Inferences
- L7 and L10 need a stated limit with a rule tag (as `[IL-Steps]` has); a specification that hangs cannot serve as an oracle for whether a conforming compiler must reject the program.

### Gaps
- Unbounded *building* (`compiler.entities.declare` from a function that builds another such function) was not reproduced; by reading, the loop at [L]:3362 has no bound either.

## Are there internal errors reachable by user input? Are diagnostics located correctly?

### Takeaway
Yes: stack overflow (L12), out-of-memory panics (L7, L10) and verifier messages with internal type names (L3-L5) are reachable. Lowering diagnostics carry no location at all.

### Cited Findings
- `Diag` has only a rule, a message, a function index and a value id — `08_Typing.lean`:16-23. Errors from `05_Lower` go through `lfail`/`fail` with neither index ([L]:817). Example: a type error in function `g` of a three-function file prints only `rejected [WF-Type] the value of `y` has type std.u32, where std.u8 is expected`: no file, function or line. Severity low-medium for a reference tool; the struct's own comment promises "and where".
- When a lowering bug reaches the verifier, the message uses Lean names (`Doir.Ty.int 8 false`) and an index such as `(function 0, at %5)`. Outputs are under L3-L5.
- `compiler.unreachable()` where an aggregate is yielded is `rejected [WF-Term] compiler.unreachable where an aggregate is yielded`, although `zeroOf` handles aggregates ([L]:2551-2556) and `[WF-Term]`'s prose lists `compiler.unreachable` as a terminator without exception ([L]:2388) — [L]:2959-2962. Low; a frontend cannot write an unreachable arm for a struct-valued `std.if`.
- The several `"unreachable"` errors ([L]:1276, 1554, 1662, 2027, 2068, 2185-2186, 2227) were not reached by any test.

### Inferences
- `messageText` and `[DG-Report]` turn invalid UTF-8 into an empty message ([L]:3311, 2155); by reading only, trivial.

### Gaps
- No fuzzing was done; all programs were hand-written.

## Where do the prose, rule tags and code disagree?

### Takeaway
The main contradictions are the defects above: hygiene ([L]:16 against L2), `[B-Return]` (L3), `[C-Specialize]` and `[D-Deduce]` (L4, L5), `[X-Call]` (L6), `[B-Defer]` (L13c), `[B-If]` (L13b).

### Cited Findings
- `always_comptime` is stated only by name (`04_Std.lean`:184) and has no rule. In code it only skips the default runtime instance — [L]:3378. A runtime call of such a function is accepted and emitted: `g(x)` with a runtime `x` returned 1, with no complaint. Medium-low; the flag is needed by `roadmap.md`:204, which does not define it either.
- `[M-Flag]`, `[C-Interpret]` and `[A-Bind]` are cited in the module but no doc comment there or in `04_Std` defines `[M-Flag]` or `[C-Interpret]` in the `**[Tag] …**` form (searched `DoirSpecification/*.lean`).
- `[X-Local]` says a local function is found by `[R-Unqual]` ("innermost"), while `[R-Value]` searches all value bindings first ([L]:1197). A function `f` declared in an inner block is therefore hidden by an *outer* parameter `f`: `rejected [IR-Call] a runtime value cannot be called`. The two rules conflict; low.

### Inferences
- `C-Specialize`, `F-Pack` and `D-Return` most need more corpus cases: at least two differing instantiations per program, in both orders.

### Gaps
- The rendered `doir.specification.md` was not diffed against the module; it is generated from it.

## Refuted suspicions
Tested and correct:
- Nested `std.collect_while` with `defer` and an early return from the inner loop: deferred blocks ran in the right order and the program returned the expected value.
- Mutual recursion at compile time (`even`/`odd`), struct-of-array results across branches, zero-length arrays, and an array-building loop that never runs.
- Empty packs and forwarding them; a default before an empty pack; a default that does not fit a deduced `T` (`[V-Literal]`, clear).
- `compiler.compiles` leaking declarations, attributes, reports or instances: its state is discarded whole ([L]:2318-2321), and `C-Compiles.no_trace_remains` covers it.
- Ill-typed `logical_not`/`logical_and` or wrong arity at compile time are rejected (as "stuck"), unlike L8.
- Out-of-range *runtime* index in `std.extract_element` is undefined behaviour, not a trap (the graph says UB; Mizu read 0). `[Refine]` allows that; not a bug, though no prose found warns that this value-level operation can be UB.
- A zero-argument function that calls a prototype is rejected when called (`hello()` that traces): surprising, but stated by `[C-Call]` ([L]:1500-1501), and `never_comptime` is the documented way out.
- A by-value recursive struct in general is rejected with `[Q-Cycle]`; only the loop path (L12) crashes.
