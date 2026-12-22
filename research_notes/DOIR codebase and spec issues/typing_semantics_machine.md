# DOIR2 schema, typing, semantics, machine tier and proofs: defects

Audited: branch `v2` at `612869c`, `mizu` at `df809df`, in the scratch copy `/tmp/doir-audit-semantics/DOIR2`. Everything was rebuilt with the pinned Lean 4.37.1. `doir-reference --self-test` passes 227/227, so none of the defects below is caught by the corpus.
Paths: `S/` = `/home/j/Dev/DOIR2/specification/DoirSpecification/`, `Z/` = `/home/j/Dev/DOIR2/mizu/specification/MizuSpecification/`.
Reproductions: `/tmp/doir-audit-semantics/t/*.ir.doir` and `s.lean` (temporary; the essential source is inlined). "graph" / "mizu" = `doir-reference FILE --engine graph|mizu`.

| # | Finding | Severity | Confidence | Acknowledged? |
| --- | --- | --- | --- | --- |
| 1 | `[Goal-Certified]` is unsatisfiable by any compiler that emits a binary | high | high | no |
| 2 | Pointer order, adjacency and addresses: graph gives one exact answer, Mizu another; `[M-Refine]` false | high | high | no |
| 3 | Loading a non-byte-width integer leaves junk bits in a Mizu register; graph and Mizu disagree | high | high | no |
| 4 | Integer to `f32` rounds twice | high | high | no |
| 5 | Machine-tier body type checking is missing (operand 2, result, address) | high | high | no |
| 6 | `[Refine-Threads]` rejects legal weak behaviour it was written to accept | high | high | no |
| 7 | NaN bits are observable, though the prose says they are not | high | high | no |
| 8 | Prototype result types are trusted: verified modules get stuck | medium | high | partly |
| 9 | Race detector misses mixed-width atomic races under some schedules; axiomatic `hasRace` never sees them | medium | high | partly |
| 10 | Freeing a stack frame is not a race-detected write | medium | high | no |
| 11 | Volatile accesses are events but not scheduling points | medium | high | no |
| 12 | Packed aggregates over 64 bits (or nested) are accepted but have no Mizu code | medium | high | only in an error message |
| 13 | `wait`/`wake` promise more than Linux futexes give | medium | medium | no |
| 14 | Smaller items | low | high | see text |

## Type soundness: can an accepted program get stuck or reach a state the prose rules out?

### Takeaway
Yes. The graph verifier is solid on regions, SSA and state, but trusts prototype signatures, and the machine tier has almost no operand or result type checking. Type safety is openly unproved (roadmap line 152: "type safety (progress and preservation) is next").

### Cited Findings
- **F5 (high). Machine-tier code is not type checked.** The generic primitive path takes only the first register's type, asks for the opcode, and emits it without comparing the other operands, their number, or the declared destination type — [10_Machine.lean:816-827](file:///home/j/Dev/DOIR2/specification/DoirSpecification/10_Machine.lean). `checkFunction` then checks only `[M-Term]` and `[WF-Order]`.
  ```
  main : (a: std.u32, b: std.u64) -> std.u1 = {
      s : std.u32 = std.integer.add(a, b)
      x : std.u1 = std.integer.add(a, a)
      l : compiler.assembler.label = compiler.assembler.place_label()
      y : std.f64 = std.integer.is_less(a, b)      // f64 from an integer comparison
      p : std.u64 = std.pointers.load(a)           // loads through a u32
      _ : _ = compiler.return(x)
  }
  ```
  Actual with `u32:5 u64:300`: accepted, `returned 0:u1`. A second program, `x : std.u8 = std.integer.add(a: u32, b: u64)`, returns `49:u8` (305 mod 256). The graph tier rejects the same mistake (`WF-Type.mixed_operand_widths.reject`), and `[T-Machine]` promises each binding is "a register of its declared type". Fix direction: run `checkSimple`/`resultTys` on each `MInst.operation`. Not in the docs.
- **F8 (medium). Prototype signatures are not checked against what the semantics binds, so a verified module gets stuck.** `heapCall` matches on name and arguments and ignores the declared result type; `callPrototype` passes the host's result straight on — [09_Semantics.lean:958 and 1077](file:///home/j/Dev/DOIR2/specification/DoirSpecification/09_Semantics.lean). `Outcome.stuck` is documented as "a verified module never reaches this" (line 139).
  - Declaring `std.os.heap.allocate : (bits: std.u64, alignment: std.u64) -> std.u64`, then `std.integer.add(s, a)`: graph `stuck: [WF-Type] expected a 64-bit integer`; mizu `returned 2147483720:u64`.
  - Declaring `doir.trace : (x: std.u64) -> std.u64`: graph records the event, then `stuck: [RV-Region] wrong number of values`; mizu `returned 0:u64`.
  - Partly acknowledged: an *unbound* prototype getting stuck is a documented "link error"; a wrongly typed bound one is not mentioned.
- **F14a (low). Duplicate gamma cases slip through.** `cases.Nodup` compares integers, but `literalFits` lets `-1` and `255` both denote the same `i8`; dispatch compares bits — [08_Typing.lean:586](file:///home/j/Dev/DOIR2/specification/DoirSpecification/08_Typing.lean), against `gammaBranch` in 09. A raw graph with cases `[-1, 255]` on `i8` passes `verifyModule` (evaluated: `true`); the second branch is dead.

### Inferences
- F8 matters beyond bad input: "stuck" makes `refines` false (F1), and optimizers are told it cannot happen.

### Gaps
- The `Lower` checker (05) belongs to another auditor; only its effect on accepted programs was exercised.

## Integer and float semantics

### Takeaway
Integer arithmetic, division, shifts, remainder and float-to-integer are well specified and agree on graph and Mizu. Integer-to-`f32` conversion is numerically wrong, sub-byte loads break the register invariant, and NaN bits leak.

### Cited Findings
- **F4 (high). Integer to `f32` double-rounds.** `intToFloat` always converts to `Float` (f64) first, then `.toFloat32` — [00_Numeric.lean:362](file:///home/j/Dev/DOIR2/mizu/specification/MizuSpecification/00_Numeric.lean). `[N-FloatConvert]` says "round to nearest, ties to even".
  - `main : (v: std.u64) -> std.f32 = { r : std.f32 = std.numbers.float_convert(v) ... }` with `u64:1152921573326323713` (2^60 + 2^36 + 1): both engines `f32:0x5d800000`. Correct is `0x5d800001`: gcc on this x86-64 machine prints `direct 5d800001 via double 5d800000`, and Lean's own `UInt64.toFloat32` gives 1568669697 (`0x5d800001`). Same error for `i64` negatives (`dd800000` against `dd800001`).
  - DOIR disagrees with itself: the *literal* `1152921573326323713.0 : std.f32` gives `0x5d800001`, while compile-time conversion of the same integer gives `0x5d800000`.
  - Hardware rounds once from a 64-bit source, per MXCSR — [CVTSI2SS](https://www.felixcloutier.com/x86/cvtsi2ss). A backend using the natural instruction fails `[Refine]`.
  - Integer to `f64` is right: 20,000 sampled values had 0 mismatches against `UInt64.toFloat`. The same sample found 0 mismatches for `f32`, so random fuzzing alone is unlikely to find this.
- **F3 (high). A `u1` (or any width not a multiple of 8) loaded from memory is not normalized on Mizu.** Selection emits a load of the *storage* width — [10_Machine.lean:180, 316 and 376](file:///home/j/Dev/DOIR2/specification/DoirSpecification/10_Machine.lean) — although `[M-Value]` (line 90) says "A register holds a scalar in its low bits, the rest zero". The graph truncates on load (`decodeValue`).
  ```
  main : (v: std.u8) -> std.i64 = {
      a : p8 = std.stack.allocate(std.u8)
      _ : void = std.pointers.store(a, v)
      b : p1 = std.reinterpret_bits(a)         // pointer(std.u1)
      c : std.u1 = std.pointers.load(b)
      d : p8 = std.pointers.offset(a, c)
      r : std.i64 = std.pointers.difference(d, a)
      _ : _ = compiler.return(r)
  }
  ```
  `u8:2`: graph `0`, mizu `2`. Control flow is also hit: a verified raw graph whose θ condition is the loaded `u1`, with byte 3, gives graph `2:u32`, mizu `1:u32`, because Mizu's `jump_if` tests equality with exactly 1 (`03_Machine.lean:1215`). `select` tests "not 0" (line 377), so the two disagree on junk values too. Source-level `std.if`/`std.while` hide this through an extra `eq`, which an optimizer would remove. Not in the docs.
- **F7 (high). "NaN payloads are not observable" is false.** `[N-NaN]` ([00_Numeric.lean:289](file:///home/j/Dev/DOIR2/mizu/specification/MizuSpecification/00_Numeric.lean)) lets a backend produce any NaN because refinement ignores payloads, but `bitcast`, or a store as `f32` and load as `u32`, turns those bits into an integer, which `valueAgrees` compares exactly ([09_Semantics.lean:1377](file:///home/j/Dev/DOIR2/specification/DoirSpecification/09_Semantics.lean)).
  - `q = divide(z, z); r : std.u32 = reinterpret_bits(q)`, `z = 0`: both engines `2143289344` (`0x7fc00000`). The same computation in C on this x86-64 machine prints `0/0 = ffc00000`.
  - So either every backend must canonicalize every float result (cost not stated), or the semantics must make NaN bits nondeterministic. WebAssembly does the latter: sign nondeterministic, payload chosen from a set, with a separate deterministic profile — [Wasm numerics](https://webassembly.github.io/spec/core/exec/numerics.html).
- **F14b (low). Prose errors.** "At narrower widths the backend masks the amount with one `and`" ([00_Numeric.lean:176](file:///home/j/Dev/DOIR2/mizu/specification/MizuSpecification/00_Numeric.lean)) holds only for power-of-two widths; `[WF-Ty]` admits 1 to 64 bits, and `u24` needs a remainder. By reading only.

### Inferences
- Lean's kernel cannot evaluate the float operations, so F4 is outside every proof; the module says they are trusted, but the double rounding is in DOIR's own composition, not in the trusted primitives.

### Gaps
- No systematic comparison of `floatToInt`, `fsqrt` or `fConvert` with an independent softfloat; only edge cases were run (all right: -2^63, 2^63, -0.999…, smallest subnormal).

## Memory

### Takeaway
Provenance, bounds, uninitialized reads and exposure are carefully modelled. The hole is that addresses are *exact observable values* in the graph, which no engine with another layout can reproduce, including the project's own Mizu.

### Cited Findings
- **F2 (high). Address-dependent results are defined, deterministic and unmatched by Mizu, so `[M-Refine]` and `[Refine]` are false for accepted programs.** `[MEM-Ptr]` makes comparison and `ptr_to_int` defined from "a concrete, deterministic base address" ([09_Semantics.lean:29](file:///home/j/Dev/DOIR2/specification/DoirSpecification/09_Semantics.lean)); `refines` demands the same outcome. The comment on `valueAgrees` says "an engine's addresses are its own", but that relaxation covers only pointer-typed values, not integers or booleans derived from them.

  | Program (all accepted) | graph | mizu |
  | --- | --- | --- |
  | two `std.stack.allocate(std.u32)`; `is_less(a, b)` | `1:u1` | `0:u1` (stack grows down) |
  | two `u64` cells; `is_equal(offset(a, 8), b)` | `1:u1` | `0:u1` |
  | two cells of an empty struct; `is_equal(a, b)` | `0:u1` | `1:u1` |
  | return `ptr_to_int` of a stack cell | `4104` | `4294967256` |
  | `is_less(offset(null, -1), null)` | `1:u1` | `0:u1` |
  | `offset(offset(a, 2^63), 2^63) == a` | `0:u1` | `1:u1` |

  The last two are a second cause: graph addresses are unbounded `Int`s (`Pointer.address`, line 181), although `[N-Compare]` says "Pointers compare as unsigned addresses", so 64-bit wraparound is missing even with identical layouts. Fix direction: compare modulo 2^64, and make layout a parameter that refinement quantifies over. Not acknowledged.
- **F12 (medium). Accepted aggregates with no machine code.** `packed { wide: std.u64, small: std.u8 }`, built and read: graph `9:u8`; mizu `stuck: [M-Lower] Mizu packs aggregates of scalars into at most 64 bits` ([10_Machine.lean:197](file:///home/j/Dev/DOIR2/specification/DoirSpecification/10_Machine.lean)). `[S-Field]` explicitly allows packed aggregates to nest and gives no size limit. By reading, `select` on aggregates and volatile aggregate accesses are refused the same way. The refusal appears only at run time as "stuck", though `[M-Refine]` claims every accepted program.
- **F14c (low). A zero-filled pointer global cannot be read.** `[IR-Module]` says short contents are zero-filled, but loading a `ptr` global gives `undefined behaviour: load of data bytes as a pointer`. Shown with a raw verified graph; I found no surface syntax that reaches it today.

### Inferences
- F2 will show up as false alarms in the planned lockstep and fuzzing against x86-64.

### Gaps
- Heap address differences between the graph and `std/mizu.heap.doir` were not run separately; the same argument applies.

## Concurrency

### Takeaway
The axioms follow RC11 closely (coherence, atomicity, `psc`, no-thin-air were read against the paper with no discrepancy found), and simple races are found. The bridge between the operational semantics and the axiomatic model is where it breaks.

### Cited Findings
- **F6 (high). `refinesThreaded` rejects a correct engine showing store buffering.** The docstring says an engine "may run a threaded program in a way no interleaving does", yet the definition still requires the outcome to match *some* sequentially consistent schedule — [09_Semantics.lean:1437-1445](file:///home/j/Dev/DOIR2/specification/DoirSpecification/09_Semantics.lean).
  - Program: each thread does a release store of 1 to its own cell, then an acquire load of the other's. Mizu's own guard says release/acquire allows both loads to read 0 (`storeBuffering`, `01_MemoryModel.lean`).
  - Over 4,096 schedules `run` gives only 1, 2 and 3 (`2*r1 + r2`), never 0. The both-zero execution evaluates to `isConsistent = true, hasRace = false`, yet `refinesThreaded` of outcome 0 evaluates to `false`.
  - RC11's x86 scheme compiles everything but SC writes to plain loads and stores, so x86-64 shows this outcome — [RC11 paper, section 4](https://plv.mpi-sws.org/scfix/paper.pdf).
  - `refinesThreaded` has no caller in the repository, so nothing tests it. The roadmap (line 103) lists it as done.
- **F9 (medium). Mixed-width atomic races are missed.**
  - Operational: a thread's newer atomic access evicts its older one from a byte's history even if the older had another width (`location.isSome == location.isSome`) — [09_Semantics.lean:849](file:///home/j/Dev/DOIR2/specification/DoirSpecification/09_Semantics.lean). The stated reason ("a thread's earlier accesses happen before whatever its latest one does") ignores that conflict depends on the width. Program: worker does an atomic `u32` store then an atomic `u64` store to one cell; main does an atomic `u64` store. Of 4,096 schedules, 1,280 return `2:u64` with no race reported, though the `u32` and `u64` stores conflict with no happens-before.
  - Axiomatic: `hasRace` ([01_MemoryModel.lean:257](file:///home/j/Dev/DOIR2/mizu/specification/MizuSpecification/01_MemoryModel.lean)) compares start addresses and never sizes, and requires a non-atomic access. An atomic `u32`/`u64` conflict at one address, and plain overlapping writes at addresses 0 (8 bytes) and 4 (4 bytes), both evaluate to `hasRace = false`. The module's own rule (line 27) says such accesses "race".
  - Partly acknowledged: `[MM-Uniform]` and roadmap line 152 limit *faithfulness* to uniform accesses, but nothing says race detection is limited.
- **F10 (medium). A stack frame's release is not a write for race detection**, unlike `free` (`recordFree`) — `freeBlocks`, [09_Semantics.lean:799](file:///home/j/Dev/DOIR2/specification/DoirSpecification/09_Semantics.lean). A function starts a thread on its local cell and returns the thread number, and main joins later: 2,048 of 4,096 schedules report a dangling access, and 2,048 return `7:u64` cleanly, although the read and the return are unordered in both. The default round-robin run of `doir-reference` prints `returned 7:u64`. `[MEM-UB]` does not define which reading is meant.
- **F11 (medium). The schedules explored cannot show all behaviours of race-free programs.** `[OS-Thread]` claims that running a thread uninterrupted between synchronizing operations "loses nothing" ([09_Semantics.lean:1005](file:///home/j/Dev/DOIR2/specification/DoirSpecification/09_Semantics.lean)), but volatile accesses are observable events and do not yield. Two threads each doing two volatile stores to *separate* cells give exactly 2 event orders over 4,096 schedules (all of one thread, then the other). Real threads can interleave them (6 orders), which refinement would reject. By reading, a trap or main's return between another thread's volatile stores has the same problem.
- **F13 (medium). `wait`/`wake` are stronger than futexes.** `[OS-Thread]` says a sleeper gets 0 only when woken, and that `wake` wakes "those that slept first first" ([09_Semantics.lean:994](file:///home/j/Dev/DOIR2/specification/DoirSpecification/09_Semantics.lean)). Linux says callers should assume "a return value of 0 can mean a spurious wake-up" — [FUTEX_WAIT](https://man7.org/linux/man-pages/man2/FUTEX_WAIT.2const.html) — and "No guarantee is provided about which waiters are awoken" — [FUTEX_WAKE](https://man7.org/linux/man-pages/man2/FUTEX_WAKE.2const.html). A thin binding would not refine the specification. By reading; no DOIR document names futexes as the implementation, so a heavier runtime could still comply.
- **F14d (low). A false claim in the model's prose.** "Without relaxed accesses every atomic reads-from edge is also a synchronizes-with edge" ([01_MemoryModel.lean:223](file:///home/j/Dev/DOIR2/mizu/specification/MizuSpecification/01_MemoryModel.lean)) fails for one-sided updates: an acquire-only update's write does not release, and a release-only update's read does not acquire. The definitions handle this correctly; only the justification is wrong.

### Inferences
- F6, F11 and `[Goal-Certified]`'s missing schedule quantifier (F1) mean there is currently no usable refinement statement for a threaded native binary.

### Gaps
- No proof or live test links the vector clocks to `hasRace`; the roadmap (line 221) records that the litmus programs and recording checks that did this were deliberately removed.
- The POWER/ARM compilation claims were not independently checked.

## Theorems against claims

### Takeaway
The proofs are honest: no `sorry`, no `native_decide`, no custom axioms. But the headline goal is stated so that it is false, and the proofs cover Mizu's lower half and fuel, not typing, memory encoding, races or graph-to-machine selection.

### Cited Findings
- **F1 (high). `Certified` is false for every compiler that emits anything** — [11_Files.lean:272](file:///home/j/Dev/DOIR2/specification/DoirSpecification/11_Files.lean). It quantifies over *all* function indices, arguments and hosts. An out-of-range index or a wrong argument count makes `meaning` return `some (.stuck …)`, and `refines` is `false` whenever the specification is stuck ([09_Semantics.lean:1425](file:///home/j/Dev/DOIR2/specification/DoirSpecification/09_Semantics.lean)).
  - Evaluated on a trivial `main : () -> std.u1`: `meaning … 0 []` gives `returned 1:u1`; `meaning … 999999 []` gives `stuck: [IR-Call] no function 999999`; one extra argument gives `stuck: [IR-Call] wrong number of arguments`.
  - Proved in Lean (kernel-checked, axioms `propext, Classical.choice, Quot.sound`): `refines impl (.stuck r, e) = false` for every `impl`; and, given that evaluated `meaning` as a hypothesis, `¬ Certified target compile` for every target and every `compile` that emits a binary for this program.
  - So `mizuCertified` is false too. The section claims stating the goal early makes a choice "that would make it false or unprovable … an error now". Fix direction: require a valid entry, well-typed arguments and a host matching the prototypes, or give stuck runs no meaning. The roadmap says only that there is no proof yet.
  - It also never mentions a schedule: `meaning` uses round robin only, so threaded binaries are compared with a single interleaving.
- Axioms, by `#print axioms`: `compile_refines`, `run_not_fault`, `runRecording_faithful`, `run_fuel`, `evalInst_pure` and `evalInst_pure_address` depend only on `propext, Classical.choice, Quot.sound`. No `sorry`, `unsafe`, `native_decide` or `implemented_by` in the files in scope. The whole Mizu proof library builds on 4.37.1 (81 jobs).
- `[MZ-TargetRefines]` ([Refinement.lean:148](file:///home/j/Dev/DOIR2/mizu/specification/MizuSpecification/Proofs/Refinement.lean)) covers virtual code to operation code only, and excludes virtual runs that are undefined, fault or run out of steps; the docs say so. The graph to virtual step, where F2, F3 and F12 live, is only tested on the corpus.
- `encodeValue`, `decodeValue`, `packedBits`, `unpackBits` and `selectNodes` are `partial`, hence opaque to proofs. Nothing about memory contents or instruction selection can be proved until they are total. Acknowledged (roadmap: 108 `partial` definitions remain).
- `run_deterministic` ([Fuel.lean:485](file:///home/j/Dev/DOIR2/specification/DoirSpecification/Proofs/Fuel.lean)) is `x = x` by `rfl`. Its docstring admits this; it should not be counted as evidence.
- `[IR-Pure-Effect]` proves a pure node never traps and is never undefined, but allows "stuck", which "a well-typed module never reaches" — a claim with no proof. The file header also still lists `ptr_to_int` among pure nodes, although it takes the state since schema version 2 (low, doc drift).

### Inferences
- The corpus checks that a program's stated outcome holds on both engines, so it only covers address-, NaN- and junk-bit-free programs. A small differential fuzzer over loads of odd widths, pointer comparisons and conversions would have found F2, F3 and F12.

### Gaps
- Individual Mizu proof scripts were not reviewed line by line; statements and axioms were.

## Suspicions refuted

### Takeaway
These were tested or reasoned through and should not be reported as defects.

### Cited Findings
- `INT_MIN / -1`, zero divisors, over-wide shifts, truncation toward zero, float-to-integer range and signed zero negation: specified, and consistent on both engines — [00_Numeric.lean](file:///home/j/Dev/DOIR2/mizu/specification/MizuSpecification/00_Numeric.lean).
- "The Mizu proofs do not build" was a false alarm: `Proofs/Layout.lean` times out under Lean 4.36.0 (`/usr/bin/lake` ignored the pin) but builds under the pinned 4.37.1. Only a hint that nothing guards against the wrong toolchain — [lean-toolchain](file:///home/j/Dev/DOIR2/mizu/specification/lean-toolchain).
- State forking or dropping, tail calls inside loops, and values escaping regions are rejected — [08_Typing.lean](file:///home/j/Dev/DOIR2/specification/DoirSpecification/08_Typing.lean).
- The heap state race in recordings, joins trapping on Mizu where DOIR says undefined, and different stack-overflow depths are documented choices — [roadmap.md](file:///home/j/Dev/DOIR2/roadmap.md).
- `[MZ-TargetRefines]`'s hypotheses are not vacuous: the lockstep compiles and runs real programs that end — [Refinement.lean](file:///home/j/Dev/DOIR2/mizu/specification/MizuSpecification/Proofs/Refinement.lean).
- The detector can call a non-atomic write followed by a same-thread release store a race with a later acquire load. That program also races under the opposite schedule, so its overall meaning is unchanged — [09_Semantics.lean:830](file:///home/j/Dev/DOIR2/specification/DoirSpecification/09_Semantics.lean).

### Inferences
- None.

### Gaps
- None.
