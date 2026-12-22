# Fix DOIR2's oracle before building on it

The DOIR2 specification builds and passes its own gate, but it is not yet a safe oracle. Accepted programs silently compute wrong answers, and the refinement relation that every later engine will be judged by is wrong in both directions. The end goal, `Certified`, is false as stated: an out-of-range function index disproves it, and so does an ordinary program that returns a pointer comparison. In lowering, a float `>` folds to `<`, blocks capture shadowed names, and two generic calls can share one instance. A string constant such as `"éa"` changes when written to `.bin.doir`. The gate misses all of this: its corpus has no such cases, its `sorry` check can never match, and it never builds the proofs of Mizu or of the entity store. Integer division, shifts, layout and region typing held up well under test. Fix the gate first, then `[Refine]` and the address model, then the lowering bugs. Settle static data and bulk copy before an engine or the wire format depends on the current schema.

## What was audited, and how sure each finding is

The audit covered commit `612869c`, with `mizu` at `df809df` and `libECRS` at `b731627`. HEAD is now `83dacc7`. Since the audit only `.gitignore`, `doir-v2-notes.md`, `roadmap.md` and the new `tools/borrow/` have changed, so findings about `specification/`, `std/`, `tests/` and `tools/specification/` still apply. **`tools/borrow` was not audited**, and it has uncommitted edits. Roadmap line numbers below are from HEAD.

| Mark | Meaning |
| --- | --- |
| **R+** | Reproduced by an auditor, and again for this report with the repository's prebuilt `doir-reference` or by direct check |
| **R** | Reproduced by an auditor only |
| **S** | Found by reading or counting, not by running |
| **O** | Opinion or judgement |

No finding below is acknowledged in the repository's documents unless noted. "Graph" and "Mizu" are the two engines of `doir-reference`.

## Twenty-two issues matter most

| # | Issue | Where | Evidence |
| --- | --- | --- | --- |
| **High: the oracle is wrong** | | | |
| 1 | `Certified` and `mizuCertified` are false | [11_Files.lean:272](../specification/DoirSpecification/11_Files.lean#L272) | R |
| 2 | Pointer order and addresses are exact observables; graph and Mizu disagree | [09_Semantics.lean:29](../specification/DoirSpecification/09_Semantics.lean#L29), [:1377](../specification/DoirSpecification/09_Semantics.lean#L1377) | R+ |
| 3 | `[Refine]` ignores what a host call is pointed at, and volatile addresses | [09_Semantics.lean:1393](../specification/DoirSpecification/09_Semantics.lean#L1393) | R |
| 4 | `[Refine-Threads]` rejects legal weak-memory outcomes | [09_Semantics.lean:1437](../specification/DoirSpecification/09_Semantics.lean#L1437) | R |
| 5 | NaN bits are observable, though `[N-NaN]` says they are not | [00_Numeric.lean:289](../mizu/specification/MizuSpecification/00_Numeric.lean#L289) | R+ |
| 6 | Integer to `f32` rounds twice | [00_Numeric.lean:362](../mizu/specification/MizuSpecification/00_Numeric.lean#L362) | R+ |
| 7 | A loaded `u1` keeps junk bits on Mizu | [10_Machine.lean:180](../specification/DoirSpecification/10_Machine.lean#L180) | R+ |
| 8 | Machine-tier primitives are not type checked | [10_Machine.lean:816](../specification/DoirSpecification/10_Machine.lean#L816) | R+ |
| **High: accepted programs compute wrong answers** | | | |
| 9 | Float `>` and `>=` fold as `<` and `<=` | [05_Lower.lean:3262](../specification/DoirSpecification/05_Lower.lean#L3262) | R+ |
| 10 | Blocks and `defer` capture shadowed names | [05_Lower.lean:1077](../specification/DoirSpecification/05_Lower.lean#L1077) | R+ |
| 11 | `compiler.return` can leave only the branch | [05_Lower.lean:2435](../specification/DoirSpecification/05_Lower.lean#L2435) | R+ |
| 12 | The instance key omits pack types, blocks in packs and `-> _` results | [05_Lower.lean:1400](../specification/DoirSpecification/05_Lower.lean#L1400) | R+ |
| 13 | Rendering and `.bin.doir` corrupt string constants | [01_Syntax.lean:226](../specification/DoirSpecification/01_Syntax.lean#L226), [02_Parse.lean:108](../specification/DoirSpecification/02_Parse.lean#L108) | R+ |
| 14 | Hoisted signature types capture outer names | [03_Surface.lean:323](../specification/DoirSpecification/03_Surface.lean#L323) | R+ |
| **High: valid programs are rejected or fail** | | | |
| 15 | A closure type in a signature is rejected | [05_Lower.lean:3363](../specification/DoirSpecification/05_Lower.lean#L3363) | R+ |
| 16 | Indexing an array value in a loop overflows the stack | [05_Lower.lean:3107](../specification/DoirSpecification/05_Lower.lean#L3107) | R+ |
| 17 | Surface files reject IR-form bodies | [03_Surface.lean:465](../specification/DoirSpecification/03_Surface.lean#L465) | R+ |
| **High: the gate and the design** | | | |
| 18 | The gate accepts `sorry` | [SpecificationGate.lean:179](../tools/specification/SpecificationTools/SpecificationGate.lean#L179) | R+ |
| 19 | The gate never builds the Mizu or libECRS proofs | [DoirSpecification.lean](../specification/DoirSpecification.lean) | S |
| 20 | `grammar-check` needs `/home/j/Dev/DOIRprototype` | [dub.json:6](../tools/pegcheck/dub.json#L6) | R |
| 21 | No mutable, relocated, external or thread-local static data | [07_Schema.lean:364](../specification/DoirSpecification/07_Schema.lean#L364) | S |
| 22 | A generic `memcpy` is undefined, and there is no copy primitive | [09_Semantics.lean:119](../specification/DoirSpecification/09_Semantics.lean#L119) | R |

## Refinement is too strict about addresses and too loose about effects

**`Certified` has two independent counterexamples (1).** The first is mechanical. It quantifies over every function index and argument list, a bad index makes `meaning` return `.stuck`, and `refines` is false whenever the specification is stuck ([09_Semantics.lean:1425](../specification/DoirSpecification/09_Semantics.lean#L1425)). An auditor proved in Lean that no compiler emitting a binary for a trivial program can satisfy it. That proof takes one evaluated `meaning` result as a hypothesis. Restrict the statement to valid entries, well-typed arguments and hosts that match their prototypes.

**The second counterexample survives that repair (2).** `valueAgrees` relaxes pointer-typed values because "an engine's addresses are its own", but not the integers and booleans derived from them:

```
main : () -> std.u1 = {                    // .doir
    a := std.stack.allocate(std.u32)
    b := std.stack.allocate(std.u32)
    std.is_less(a, b)                      // graph 1, Mizu 0
}
```

Returning `std.reinterpret_bits(a)` as `u64` gives 4100 on the graph and 4294967260 on Mizu. Graph addresses are also unbounded integers, so `offset(null, -1) < null` is true there and false on Mizu. My recommendation (O) is to compare addresses modulo 2^64 and make the memory layout a parameter of the run, as the schedule already is; an engine then refines if some legal layout explains its result. The heap limit (64 KiB live) and the thread limit (64) need the same exemption that stack overflow has (S). `Certified` also needs a schedule quantifier, because `meaning` runs only round robin.

**The relation is also too weak (3).** `refines` accepts `write(ptr B, 5)` for `write(ptr A, 5)` with different blocks, and a volatile store to address 200 for one to 100. An engine that prints the wrong buffer or writes the wrong device register therefore counts as correct. The host is a function of name and arguments only, so `read(fd, buffer, n)` has no meaning at all. CompCert's external calls take and return memory, and its events name the global and offset of a volatile access ([CompCert Events](https://compcert.org/doc/html/compcert.common.Events.html)). That is the shape to copy.

**Threads have no usable refinement statement (4).** `refinesThreaded` says it admits runs no interleaving produces, then requires the outcome to match some interleaving. In release/acquire store buffering, both loads may read 0. That execution evaluates as consistent and race-free, yet is rejected. RC11 compiles these accesses to plain x86 loads and stores, so real hardware shows it ([RC11 paper](https://plv.mpi-sws.org/scfix/paper.pdf)). The function has no caller, while [roadmap.md:103](../roadmap.md#L103) lists it as done.

**Three numeric and register faults will become false alarms or real miscompiles (5–7).**

- **NaN bits.** `reinterpret_bits(0.0/0.0)` as `u32` is `0x7fc00000` on both engines, where x86-64 gives `0xffc00000`. Either canonicalize every float result or make the bits nondeterministic, as [WebAssembly does](https://webassembly.github.io/spec/core/exec/numerics.html).
- **Double rounding.** `float_convert` of `u64` 1152921573326323713 to `f32` gives `0x5d800000`; the correctly rounded value is `0x5d800001`. `intToFloat` goes through `f64`, while hardware rounds once ([CVTSI2SS](https://www.felixcloutier.com/x86/cvtsi2ss)). About 20,000 random samples found no mismatch, so fuzzing alone will not catch it.
- **Junk bits.** Storing byte 2, loading it as `u1` and using it as a pointer offset gives a difference of 0 on the graph and 2 on Mizu. Selection loads the storage width without masking, against `[M-Value]` ([10_Machine.lean:90](../specification/DoirSpecification/10_Machine.lean#L90)).

**Machine-tier code is barely checked (8).** The generic path takes the first operand's type and ignores the rest. This program is accepted and returns `0:u1`:

```
main : (a: std.u32, b: std.u64) -> std.u1 = {         // .ir.doir
    s : std.u32 = std.integer.add(a, b)               // mixed widths
    x : std.u1 = std.integer.add(a, a)                // wrong result type
    l : compiler.assembler.label = compiler.assembler.place_label()
    y : std.f64 = std.integer.is_less(a, b)           // f64 from a comparison
    p : std.u64 = std.pointers.load(a)                // load through a u32
    _ : _ = compiler.return(x)
}
```

Running the graph tier's `checkSimple` and `resultTys` on each `MInst.operation` looks like the direct fix (untested).

## Five root causes explain most wrong answers

### Names are resolved where code lands, not where it was written

`Binding.quoted` keeps a block's body and frame but not its environment, so **a redeclared name captures the block (10)**. This returns 2 for `c = 1`, and should return 1:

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

`std.defer` has the same fault, so one cleanup can act on different variables depending on the exit taken (R).

**The exit analysis repeats the mistake (11).** `escapes` looks names up in the wrong view and ignores aliases, so a missed `return` becomes the value of the `std.if`. An ordinary guard function triggers it. This returns 1007 for `ok = 1`, and should return 7:

```
guard : (c: std.u1, b: block) -> std.u32 = { r : std.u32 = std.if(c, b, { (0 : std.u32) }); r }
main : (ok: std.u1) -> std.u32 = {
    fail : block = { compiler.return((7 : std.u32)) }
    r : std.u32 = guard(ok, { v : std.u32 = std.if(ok, fail, { (8 : std.u32) }); v })
    r `std.add` (1000 : std.u32)
}
```

**Surface sugar has its own version (14).** `lowerSig` puts `compiler.types.pointer(T)` on the line before the function, outside the scope of its deduced `T`. With `T : alias = std.u8` in the file, `f : (T: deduced type, v: T, p: compiler.types.pointer(T)) -> T => v` accepts a `u32` with a `u8` pointer and rejects the correct call. Without the alias, it is rejected with "nothing named `T` is bound here".

Two medium cases share the cause. `std.closures` generates code that names `std.pointers.load` in the user's file, so declaring that name changed a closure's result from 13 to 1004 ([standard.closures.doir:144](../std/standard.closures.doir#L144), R). Import paths use a second lookup that can silently open the wrong file ([11_Files.lean:46](../specification/DoirSpecification/11_Files.lean#L46), R).

### The specialization key leaves out types

`specificationKey` renders a runtime pack element as `_`, a constant without its type and a block as `?`; a deduced result is not in the key at all **(12)**. The first call then decides what later calls mean:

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
    a `std.multiply` (1000 : std.u32) `std.add` b      // 8008; should be 8064
}
```

The `-> _` case is a type hole: `f : (p: std.byte_pointer) -> _`, used once as a byte pointer, is then accepted as returning a `u32` pointer, and the load reads 4 bytes of a 1-byte block. Two blocks passed in packs collide, giving 11 where 12 is right. Key instances on the structural `ParameterSpecification` plus the result type, and test two instantiations in both orders.

### Known operands take a path that skips the checks

**The operand swap for float `>` happens at line 3271, after the fold returns at line 3265 (9).** `std.float.is_greater` on constants 2.5 and 1.5 gives 0; the same comparison at run time gives 1. The fold also skips the verifier, so `std.numbers.widen` from a constant `u64` 300 to `u8` is accepted and gives 44 (medium, R+). In the other direction, a value computed inside interpreted code is not "known". One body can therefore be accepted at run time and rejected at compile time ([05_Lower.lean:3262](../specification/DoirSpecification/05_Lower.lean#L3262), medium, R).

### Text is the storage format

`escapeByte` writes two hex digits, but the reader consumes every hex digit that follows and keeps the low byte **(13)**. So `"éa"` renders as `"\xc3\xa9a"` and reads back as `"\xc3\x9a"`. Exported through `--write-binary` and imported, its second byte is 154 instead of 169, with exit status 0. This contradicts `[P-RoundTrip]`, `[E-RoundTrip]` and `[BIN-Import]`. Reading exactly two digits fixes the text; storing bytes would remove the risk from the binary path. Quoted identifiers containing `"` or a newline also fail to round-trip, and names in a binary are never validated (medium, R).

### State goes stale or grows without limit

**A closure type cannot be used in a signature (15)**, because functions are lowered with a name table taken before the types were built (cause by reading):

```
f : (a: std.u32, b: std.u32) -> std.u32 => a `std.add` b
A : type = std.closures.known(compiler.entities.of(f), (1 : std.u32))
apply : (c: A) -> std.u32 => c((2 : std.u32))
main : () -> std.u32 = { apply(A((10 : std.u32))) }     // [WF-Ty] no aggregate `%"built 2250"`
```

Adding the unrelated line `_ := compiler.entities.of(A)` makes it return 12.

**`std.extract_element` with a run-time index copies the whole array to a new stack slot each time (16)**, and slots live until the function returns. About 2,100 iterations over 1,024 `u64`s trap on Mizu's 16 MiB stack. One hoisted slot per use site would fix it.

**Surface DOIR is not a superset of IR (17).** A `.doir` body ending `_ : _ = compiler.return(a)` gets a second return appended and is rejected. Renaming the 124 single-file IR corpus programs to `.doir` changed 93 outputs, nearly all for this reason.

## The gate can say "ok" when the proofs are broken

**The `sorry` check is dead code (18).** It searches for `declaration uses 'sorry'` with straight quotes, while Lean 4.36.0 and 4.37.1 both print backticks. An appended false theorem still produced `gate: ok`. There is no axiom check either. Searches found no `sorry` or custom axiom today, so nothing is hidden yet.

**The gate does not reach most proofs (19).** I followed the imports from `DoirSpecification.lean`. They reach only DOIR's own two proof files, **none of Mizu's 32 and none of libECRS's 4**. The gate runs only that `lake build`, so a broken Mizu proof would pass. This also reconciles the auditors' conflicting reports about Lean 4.36.0:

| Build | 4.36.0 (`/usr/bin/lake`) | 4.37.1 (pinned) |
| --- | --- | --- |
| DOIR specification and gate | passes | passes |
| Mizu's full proof library | `Proofs/Layout.lean` times out | passes, 81 jobs |

Both reports are right, about different targets. `/usr/bin/lake` ignores the `lean-toolchain` pin, so the gate should check the version it runs under.

**The corpus runner forgives typos** (medium, R, [06_Programs.lean](../specification/DoirSpecification/06_Programs.lean)). `// outcomes:`, `//outcome:`, the kind `rejcet`, an unknown tag and a `.dior` suffix all pass or are skipped, and an empty directory passes. All 211 current cases are well formed.

**The grammar and the reader disagree, and nothing compares them** (medium, R). `grammar-check` is not part of the gate, runs only the PEG side, and silently drops its v1 files if the checkout is missing. The worst case is silent: `"\033[0m"` starts with byte 27 by the PEG's reading and byte 0 in Lean. Others that the PEG accepts and Lean rejects include `.5`, `"\u…"`, hexadecimal floats and path defaults. Three smaller gaps: there is no CI, the README has no build steps, and `render-specification` drops the definitions of `[I-Export]`, `[R-Open]`, `[M-Freeze]` and `[AT-Library]`.

**The notes' tag counts differ because they measure different things.** I recounted by regular expression, so treat each as within a few of exact:

| Count | What it measures |
| --- | --- |
| 29–30 | Tags raised in a diagnostic but defined nowhere (29 leaves out `RV-Gamma`) |
| 46 | Undefined tags used anywhere, in prose or diagnostics |
| 79 of 150 | Defined rules with no corpus file named after them |
| 70 of 150 | The same, after crediting expected-reject lines and graph examples |
| 63–66 of about 105 | Diagnostic tags no corpus program expects as its rejection |
| 52 of about 102 | The same, after also crediting graph rejects and `#guard`s |

The actionable numbers are the 30 undefined diagnostic tags, such as `WF-Term` and `C-Specialize`, and the 52 untested rejection paths. Some of those 52 are internal errors no program should reach.

## The schema lacks things a C frontend needs

**Static data is almost absent (21).** The only place that builds a `Global` makes read-only string bytes ([05_Lower.lean:1333](../specification/DoirSpecification/05_Lower.lean#L1333)). A program cannot declare a mutable static, a table of pointers or an external variable. `linker_metadata` exists as a pinned attribute, but `Function` and `Global` carry no linkage, section, alignment or thread-local field. The draft defers relocations and sections, although [doir-v2-notes.md:132](../doir-v2-notes.md) wants relocations in the core "from day one".

**Generic copying is undefined (22).** Loading one byte of a stored pointer, or any unwritten byte, is undefined, and no opcode copies memory in bulk. `memcpy`, `qsort` and C's `unsigned char` access therefore cannot be written, nor supplied by a host that cannot touch memory. Add `copy` and `fill` operations that preserve provenance and uninitialized bytes.

Three further interfaces need a decision before Phase 2 fixes its IR (medium, S). Graph nodes have no source location or side table, and `Diag` carries no position. Nothing says how a signature carries by-value aggregates, hidden returns or variadics. Compile-time limits (1,000,000 steps, 1,024 activations, 64 KiB of heap) decide which programs are valid but are not stated as rules.

## Medium and low findings

| Finding | Where | Evidence |
| --- | --- | --- |
| **Medium: unbounded work** | | |
| Endless specialization or splicing hangs or exhausts memory | [05_Lower.lean:1424](../specification/DoirSpecification/05_Lower.lean#L1424) | R |
| Array length −1 hangs; 100,000,000 runs out of memory | [05_Lower.lean:2969](../specification/DoirSpecification/05_Lower.lean#L2969) | R |
| Nested early-return `std.if` doubles the work per line | [05_Lower.lean:2524](../specification/DoirSpecification/05_Lower.lean#L2524) | R |
| A by-value recursive struct returned from a loop crashes the process | [05_Lower.lean:2547](../specification/DoirSpecification/05_Lower.lean#L2547) | R |
| A cyclic `parent` makes `declare` loop forever | [05_Lower.lean:1996](../specification/DoirSpecification/05_Lower.lean#L1996) | R |
| Malformed surface text: 132 bytes take 3 s, doubling per level | [03_Surface.lean:126](../specification/DoirSpecification/03_Surface.lean#L126) | R |
| A 1,389-byte `.bin.doir` hangs the reader | [14_Entities.lean:196](../specification/DoirSpecification/14_Entities.lean#L196) | R |
| **Medium: semantics and concurrency** | | |
| A prototype with a wrong result type gets a verified module stuck | [09_Semantics.lean:958](../specification/DoirSpecification/09_Semantics.lean#L958) | R |
| Mixed-width atomic races are missed under some schedules | [09_Semantics.lean:849](../specification/DoirSpecification/09_Semantics.lean#L849) | R |
| Releasing a stack frame is not a race-detected write | [09_Semantics.lean:799](../specification/DoirSpecification/09_Semantics.lean#L799) | R |
| Volatile accesses are events but not scheduling points | [09_Semantics.lean:1005](../specification/DoirSpecification/09_Semantics.lean#L1005) | R |
| Packed aggregates over 64 bits have no Mizu code | [10_Machine.lean:197](../specification/DoirSpecification/10_Machine.lean#L197) | R |
| `wait`/`wake` promise more than [Linux futexes](https://man7.org/linux/man-pages/man2/FUTEX_WAIT.2const.html) | [09_Semantics.lean:994](../specification/DoirSpecification/09_Semantics.lean#L994) | S |
| **Medium: library and files** | | |
| `std.fat_pointers.free(null)` is undefined, though a refused collection yields null | [05_Lower.lean:2932](../specification/DoirSpecification/05_Lower.lean#L2932) | R |
| The heap runs out with one block live; `[M-Heap]` says it cannot | [mizu.heap.doir:93](../std/mizu.heap.doir#L93) | R |
| Overload `fit` counts uncallable members, giving false ties | [standard.overloads.doir:19](../std/standard.overloads.doir#L19) | R |
| Joining a second overload set silently leaves the first | [standard.overloads.doir:9](../std/standard.overloads.doir#L9) | R |
| One file reached by relative and absolute paths becomes two types | [11_Files.lean:31](../specification/DoirSpecification/11_Files.lean#L31) | R |
| `(x : T)` parses as a function type | [03_Surface.lean:125](../specification/DoirSpecification/03_Surface.lean#L125) | R |
| **Low** | | |
| `compiler.import.nonsense` acts as `import` | [11_Files.lean:144](../specification/DoirSpecification/11_Files.lean#L144) | R |
| `[S-Type]` names two rules | [05_Lower.lean:551](../specification/DoirSpecification/05_Lower.lean#L551), [03_Surface.lean:314](../specification/DoirSpecification/03_Surface.lean#L314) | S |
| `std.extract_element` is missing from `04_Std` | [04_Std.lean](../specification/DoirSpecification/04_Std.lean) | S |
| libECRS accepts non-canonical encodings and unbounded component numbers | [03_File.lean](../libECRS/specification/EcrsSpecification/03_File.lean) | R |
| `pegcheck` corrupts its heap on malformed input; cause not found | [pegcheck](../tools/pegcheck/source/app.d) | R |

The notes in `research_notes/DOIR codebase and spec issues/` list further low items, many with reproductions.

## The planning documents describe several different projects

**`minimal-core-specification.md` is the harmful one** (high, S). It calls itself the companion schema but pins different wire ids from 6 onward: `block` is 6 and `type_of` is 7 there, while `type_of` is 6 in [07_Schema.lean:408](../specification/DoirSpecification/07_Schema.lean#L408). It also describes a D host. Archive it.

**The roadmap appends status instead of editing it** (medium, S). `[BIN-RoundTrip]` is "proved for every module" at line 147 and its proof is removed at line 221. `verify/` is "external to 100k" at line 326 and counted at line 389. The 7,710 lines at line 205 are 6,960 at line 375. The missing `borrow-reference` is largely resolved by `tools/borrow`, but line 334 still names `14_Borrow.lean`, and the gate program does not run the new self-test. `STYLE.md:216` requires wrapping that `:201` forbids and the gate rejects. [07_Schema.lean:10](../specification/DoirSpecification/07_Schema.lean#L10) claims a generated codec, but `emit-schema` emits only enums, structs and constants.

**The budget leaves little for verification** (O, on counted figures). About 19,400 lines exist, against the roadmap's 18,200. Adding the 65,500–78,500 target leaves **roughly 2,000–15,000 lines** for `verify/` and every certification proof, and Mizu's proofs alone took 6,790. Independent checking also comes late: the graph, Mizu and the corpus share one author group, so lockstep finds divergence but not shared misunderstanding. The `f32` rounding and NaN findings came from comparing with C on real hardware.

## Fix in this order

| Step | Work | Why here |
| --- | --- | --- |
| 1 | Repair the gate: match `sorry` with backticks, check axioms, build Mizu's and libECRS's proofs, check the Lean version, reject unknown corpus keys (18, 19) | Small, and every later fix relies on it |
| 2 | Add each reproduction here to the corpus with its correct outcome | Pins the bugs before the code moves |
| 3 | Fix the local bugs: float fold, `\x` digits, integer to `f32`, `u1` load, IR-form returns (6, 7, 9, 13, 17) | Each is confined to a few lines |
| 4 | Fix the lowering causes: block environments, exits, instance keys, stale table, signature hoisting, loop slots (10–12, 14–16) | Frontends lower onto exactly these |
| 5 | Redesign `[Refine]`, `Host`, layout, NaN bits and `Certified` together; type check the machine tier (1–5, 8) | Must precede any second engine |
| 6 | Decide static data, bulk copy, locations and signature classification (21, 22) | Changes the schema; cheap before engines exist |
| 7 | State limits as tagged rules, and bound specialization, splicing and expansion | An oracle that hangs gives no verdict |
| 8 | Vendor libparse, run both readers over one corpus, add CI, define the 30 tags (20) | Makes the gate portable |
| 9 | Archive the companion document, split plan from changelog, re-cost the budget | No code depends on it |

Steps 3 and 4 can run beside step 5, which needs design thought rather than code. If only one design item is done before Phase 1, make it step 5.

## Conclusion

The specification-first approach is working: short programs against an executable definition exposed these faults before any compiler existed. What failed is the assumption that two engines agreeing means the answer is right. Both run the same lowered graph, so a lowering bug passes lockstep unseen. The engines did disagree on addresses and junk bits, but the corpus never asked.

The cheapest lasting protection is therefore a different kind of test: order-swapped instantiations, compile-time against run-time evaluation of one expression, text against binary import, and conversions compared with a C compiler. Three areas remain thinly tested: `union` constructors, merging of pasted files, and heap use under varied thread schedules.
