# DOIR v2 Roadmap (DOIR v2 & Creek v2 Master Execution Plan)

This is DOIR v2's canonical roadmap.
It began as the execution plan drafted in Antigravity and moved here on 2026-12-19; decisions made since then are folded in.
`doir-v2-notes.md` records why v2 is built this way, and the v1 prototype's `DOIRprototype/DOIR/roadmap.md` covers v1 only.

This plan unifies [doir-v2-notes.md](doir-v2-notes.md), [minimal-core-specification.md](minimal-core-specification.md), [subtractive_blueprint.md](file:///home/j/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/a6422871-1738-40de-8767-fd4e66a79d27/subtractive_blueprint.md), [defect_catalog.md](file:///home/j/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/a6422871-1738-40de-8767-fd4e66a79d27/defect_catalog.md), [Coverage Checker Design for DOIR](t3-thread://v2/89819a37-4f79-4f5e-b9d7-91c7b286395e/e0847906-881b-4119-9015-3306357a8bbe), [Library Lines of Code Counts](t3-thread://v2/89819a37-4f79-4f5e-b9d7-91c7b286395e/f72d9499-c5c6-458e-91a2-9e86730aa0ea), and Phase 16 of [DOIR/roadmap.md](file:///home/j/Dev/DOIRprototype/DOIR/roadmap.md#L681-L689) into a clean execution roadmap staged in **`/home/j/Dev/DOIR2/`**.

> [!IMPORTANT]
> **Why This Beats Refactoring 280k lines of code (LOC) of D:** Bootstrapping DOIR v2 via Stage-0 `bin/creek` + `targets.c11 -> clang -O2 -g -fsanitize=address,undefined` ([doir-v2-notes.md §3.3](doir-v2-notes.md)) bypasses `DOIRprototype`'s native x86-64/ELF/Mizu/D bugs, provides instant ASan/UBSan + `-O2` + `-g`, produces a zero-D C11 bootstrap seed, and avoids spending weeks refactoring 280k LOC of `-betterC` D we are retiring.
> `DOIRprototype` is kept **strictly minimal**: (1) pass the Day-0 `targets.c11` smoke gate, and (2) keep its conformance corpus frozen as a reference (v1 `roadmap.md` Phase 16).
> The oracle is the Lean specification: `doir-reference` runs any program, and `doir-reference --self-test` checks v2's corpus, `tests/programs`, whose files are keyed by rule tag.

> [!NOTE]
> **Pre-Execution Gate:** Wait until concurrent edits in `/home/j/Dev/DOIRprototype` (`DOIR`, `creek`, `libparse`, `libECRS`, root) are finished and checkpoint-committed before touching any files in `DOIRprototype` or starting Phase 0.

---

## 0. Locked-In Architectural Contract (DOIR v2 in `/home/j/Dev/DOIR2/`)

| Dimension | Locked Design |
| --- | --- |
| **Host Language & Seed** | Written in **Creek 1.0** (boring fast-compiling subset during Stage 0), compiled via `DOIRprototype/creek` `targets.c11 -> clang -O2 -g -fsanitize=address,undefined` (with native `bin/creek` CI dogfooding) → zero-D C11 seed retiring all 280k LOC of D. |
| **Memory & Base (`~2.5k` source lines of code (SLOC))** | Arena-first (`creek::Allocator` + coarse arenas: persistent store, parse/CST, per-pass scratch `defer arena->destroy();`) + `alloca`/`SmallBuffer` (`<= 2–4 KiB` single-frame non-loop scratch) + Odin/Jai-style ambient scoped allocator (self-describing custom headers, zero Zig parameter spam). Core containers: `Arena`, `fp.pointer`/`fp.string`/`fp.dynarray` (`Vec(T)`), `PagedVec(T)`, `Map(K, V)`, `Interner`, `BitSet`, `StringBuilder`, [Ariadne](https://docs.rs/ariadne) diagnostic renderer, and UTF-8 interactive `io.reader` (for REPLs). |
| **ECS v2 (`~3k` SLOC)** | Paged Sparse-Set ECS (`sparse[entity >> 12]` 4096-entry pages + `PagedVec(T)` — zero per-entity `IndexList` mallocs), intrusive 20-byte `TreeLinks` + 8-byte `SliceRef` pools, width-relative `byte_len` CST (zero Myers LCS), **drop in-session `E-Remap`/`Relates`**, **strictly POD + ECS-owned handle components** (0 destructors, automatic Creek `constexpr for` reflection hashing/equality/`.bin.doir` serialization — **zero `.meta` or `HeaderCachePayload` sidecars**), native `(Entity, Component, Target)` revisions, `ScratchOverlay` replacing hot 330 MB transaction journal, `creek::Distinct(uint32_t)` typed IDs. |
| **Nomenclature & Extensions** | **`.doir`** (surface DOIR; `doir.peg`, `language "doir"`, LSP ID `doir`, bootstrap `frontends/doir_surface.ir.doir`), **`.ir.doir`** (canonical DOIR IR; `doir_ir.peg`, `language "doir-ir"`, LSP ID `doir-ir`), **`.bin.doir`** (reflection-serialized binary module). Longest-suffix dispatch (`.bin.doir` > `.ir.doir` > `.doir`) and collision-free cache keys. Zero `"DOIR+"` / `".doirp"`. |
| **Syntax & Core IR Axioms** | 1 fast RD parser emitting compact width-relative lossless CST directly into ECS v2 ([PEG](https://doi.org/10.1145/964001.964011)/[Pratt](https://doi.org/10.1145/512927.512931) + `parse.codegen` added in Phase 4 for Creek & foreign `I-Language` frontends). **Canonical [RVSDG](https://doi.org/10.1145/3391902) IR (λ/γ/θ/φ/δ regions plus an explicit state edge)**, typed `IntrinsicId`s, handle-addressed `IrBuilder`, interactive `eval_expr`/`probe_compiles`, strictly language-agnostic Level-0 flags, declarative on-demand targets & tower graph. **As much of DOIR as possible is a value-returning expression** (blocks, `std.if`, value-returning `B-Loop` `void`/comptime `array(τ, n)`/fail-fast leak-free `std.collect_*`, `std.jump_table`, modifiers); nominal aggregates + structural constructors; keep `F-Default`/`F-Pack`/`D-Assert`/`deduced type`/CFG `V-Move`/`INT_MIN / -1 = N-Wrap`; drop `FP-Bind`; overload sets kept, simplified, as a `std` library on a core call hook (every function a one-element set, `std.functions.add_overload`); no `<"f":L:C>` in `.ir.doir` (ECRS `core.location` + `compiler.meta.set_location`), kept as surface `.doir` sugar (`[S-Location]`); `compiler.calls.{inline,flatten}(c)` in `.ir.doir` (sugar in `.doir`); strict `WF-ToRuntime` in `.ir.doir` (scalar auto-materialization in `.doir`) + core `comptime` param qualifier; scoped per-type `I-Extern` fallback. |
| **Execution Engines (2 total)** | **Drop `libffi`; keep Mizu as DOIR's abstract machine:** (1) production Mizu, one ~2k-SLOC `-O0`-safe tail-call-threaded interpreter over the Mizu ISA (Tier-0 instant startup, WASI/cross-platform portability, `H-Det` differential oracle), specified by Lean Mizu and kept in sync with it (§4.2); threading is `-O0`-safe because `[B-Tail]` guarantees tail calls, including `tail_call_indirect`, + (2) One native x86-64 JIT & AOT code generation pipeline. |
| **Specification, Verifier, Borrow Checker & Coverage** | **Specification-First Literate Lean 4 (`specification/`, Phase 0A):** One literate Lean 4 specification carrying rich human-readable prose, diagrams, rationale, and worked examples (`/-! ... -/` & `/-- ... -/`) paired directly with executable typing (`WF-*`, `T-Legal`), operational semantics, `std/borrow` semantics, and single-source `ir_schema` — auto-rendering `specification/doir.specification.md` (zero flimsy prose drift) + auto-generated `std` Reference. Unified IR verifier (0 invariant gaps) + full post-lowering **`T-Legal`** (`L-Erase` read barrier + lower-level signatures) from week 1. **Pure-DOIR `std/borrow` `bind_pass`** (~2.0k–2.5k SLOC, zero policy in DOIR core): Rust-lite [Polonius](https://github.com/rust-lang/polonius)/[NLL](https://rust-lang.github.io/rfcs/2094-nll.html) + elision-first, monotonic-append `Arena`/`ArenaScope`, automatic `NoAlias`/`AliasScope` stamping, pure C23 `[[creek::...]]` attributes (function/namespace/module/pointer/slice). §5 coverage substrate + pure-DOIR `std/coverage.doir`. |
| **Configuration & Drivers** | **DOIR is configured in DOIR:** there is no separate build script, since every DOIR program is a script that says how to compile it; `bin/doir` takes files, bare-word modes (`check`, `lsp`) and `-D"name : type = value"` declarations only, never flags such as `-o` (`00_Philosophy` tenet 2). **Creek is a gcc-compatible frontend:** `creek` is a drop-in `CC`/`CXX` that accepts the gcc options real builds pass and translates them into the same `compiler.build` calls, so there is one configuration mechanism. **Builds described in any frontend language:** a pure Creek project's `constexpr` code calls DOIR's `compiler.build` API exactly as DOIR code does (in a `build.ck` of its own, if it likes), so it needs no CMake or make. |
| **Libraries, Creek v2 & Shared LSP** | Author passes, ELF/DWARF writers, and backends in **Creek** (`--emit-doir-module`) / surface `.doir` + declarative ISLE-style instruction selection/encoding DSL (`fp.dynarray(std.u8)` byte writer — zero `compiler.buffer`). Clean-sheet **Creek v2** in Creek (single-pass lowering, `parse.codegen` typed CST, `TargetDataModel`, per-entity ECRS headers). **One shared generic ECRS + CST LSP** + zero-TLS JSON-RPC (`~4.5k–5.3k` SLOC) serving `.doir`, `.ir.doir`, `.ck`, `.hk`, `.c`, `.h`. |

---

## 1. Execution Dependency Flow

```mermaid
flowchart TD
    P0A["Phase 0A (DOIR2 — Specification-First, Zero Prototype Edits!): Literate Lean 4 Core Specification (specification/*.lean w/ full prose/diagrams + ir_schema code generation + executable semantics/typing/borrow + rendered doir.specification.md)"] --> P05
    P0A --> P1
    P0B["Phase 0B (DOIRprototype): Day-0 targets.c11 + ASan/UBSan smoke gate & Phase 16 oracle prep"] --> P05
    P05["Phase 0.5 (DOIRprototype): Build std/borrow.doir Polonius bind_pass (diff-tested vs tools/borrow) + wire [[creek::borrow_checked]]/lifetime/unsafe into Stage-0 creek, then a temporary linear-value check behind [[creek::must_consume]]"] --> P1
    P1["Phase 1 (DOIR2 — Borrow-Checked from Line 1!): Arena/ArenaScope base (~2.5k) + Paged Sparse-Set ECS v2 (~3k, AT-Core & .bin.doir from specification/DoirSpecification/07_Schema.lean) + C99 doir.h"] --> P2
    P2["Phase 2 (DOIR2): Lossless CST + RD .ir.doir/.doir parser + RVSDG IR (generated from specification/DoirSpecification/07_Schema.lean) + Query Db + Verifier/T-Legal + production Mizu (lockstep vs specification/DoirSpecification/09_Semantics.lean)"] --> P3
    P3["Phase 3 (DOIR2): Native x86-64 JIT/AOT + ISLE DSL + VeriISLE/doir-tv/Lean-compiled Regalloc Validator + Port std/borrow + Linux ELF/DWARF/SysV/Itanium/Coverage (100% Phase 16 & 4-Way Lockstep)"] --> P4
    P4["Phase 4 (DOIR2): Lean PEG/Pratt + parse.codegen in Creek + Clean-Sheet Creek v2 (Single-Pass, Per-Entity ECRS Headers, std/borrow Wired)"] --> P5
    P5 --> P6["Final phase: certification (end-to-end theorem: every --certified binary refines the Lean specification)"]
```

---

## 2. Phase-by-Phase Roadmap

### Phase 0A — Specification-First Literate Lean 4 Core Specification (`specification/` in `/home/j/Dev/DOIR2/`, Zero Edits to `DOIRprototype`)
- **Why Specification-First:** Do **NOT** carry `DOIRprototype`'s flimsy, contradictory 2,540-line prose `doir.spec.md` into DOIR v2 and retrofit formal semantics in Phase 2/3.
  Write the **Literate Lean 4 Specification** *first* so every single phase (`0.5`, `1`, `2`, `3`) builds against one executable oracle and one generated `ir_schema` from day 1.
  Because this lives purely in `/home/j/Dev/DOIR2/`, it requires **zero edits to `DOIRprototype`** and can start immediately (prerequisite: install `elan`/Lean 4; `z3`/`bitwuzla` are only needed in Phase 3).
- **Literate Prose Requirement (Human-Readable Specification = Rendered Lean Specification):** Every `.lean` module in `specification/` preserves and elevates all human-readable explanations from [DOIR/doir.spec.md](file:///home/j/Dev/DOIRprototype/DOIR/doir.spec.md) and [minimal-core-specification.md](minimal-core-specification.md) inside structured Lean 4 module docstrings (`/-! ... -/`) and declaration docstrings (`/-- ... -/`) — Guiding Principle, 5-tenet Philosophy, ASCII architecture diagrams, syntax & declaration forms, plain-English rationale ("why this rule exists", corner cases, worked `.doir`/`.ir.doir` accept/reject examples) directly above every Lean definition and judgment.
- **Deliverables (`specification/` in `/home/j/Dev/DOIR2/`, ~3k–3.5k lines, external to 100k runtime SLOC):**
  1. **`specification/DoirSpecification/00_Philosophy.lean`:** Guiding Principle, 5 tenets, 3-tier extensions (`.doir` / `.ir.doir` / `.bin.doir`), expression-oriented axioms, value/binding/virtual-register/physical-register and level-tower ASCII diagrams, and clean `.ir.doir` vs `.doir` surface syntax specification.
  2. **`specification/DoirSpecification/07_Schema.lean` (Single-Source `ir_schema` + Codegen):** Frozen core IR schema (~40–50 canonical RVSDG operations, `AT-Core` pinned attribute IDs, `.bin.doir` portable wire layout) + **`lake exe emit-schema`** generating DOIR2's Creek `enum InstOp` / opcode tables / `.bin.doir` codec AND Lean's own `.bin.doir` decoder from one source (zero drift by construction).
  3. **`specification/DoirSpecification/08_Typing.lean` (Well-Formedness & `T-Legal`):** Nominal aggregates + structural constructors (`D5`), `F-Default`/`F-Pack`/`D-Assert`/`deduced type` (dropping `FP-Bind`; the core call hook, on which overload sets are a `std` library: every function is a one-element set extended by `std.functions.add_overload(f, g)` and resolved by DOIR code over the frozen set; `<"f":L:C>` only as surface `.doir` sugar, `[S-Location]`), strict `WF-ToRuntime` + `comptime` param qualifier, per-type `I-Extern` fallback, unified IR verifier invariants (`WF-*`), and full post-lowering **`T-Legal`** (`L-Erase` read barrier + lower-level signatures).
  4. **`specification/DoirSpecification/09_Semantics.lean` (Executable Operational Semantics — `lake exe doir-reference`):** Executable small-step operational semantics of DOIR v2's RVSDG IR (value-returning `B-Loop` / `std.if` / `std.jump_table` / blocks, CFG-aware `V-Move`, `N-Wrap` `INT_MIN / -1`, memory provenance, `NoAlias`/atomics, deterministic traps, [IEEE 754](https://doi.org/10.1109/IEEESTD.2019.8766229) float rounding/NaNs, `H-Det`), runnable directly on `.bin.doir` modules.
  5. **`14_Borrow.lean`, removed from the specification 2026-12-21 and restored as `tools/borrow/` in Phase 0.5 (Executable Borrow Checker Specification & Soundness Model — `lake exe borrow-reference`):** Formal specification, executable Polonius/NLL + linear `[[creek::must_consume]]` / `defer` reference checker, monotonic-append `Arena` / `ArenaScope` model, `[[creek::unsafe]]` boundary, and memory-safety / leak-freedom / `NoAlias` soundness theorems against `specification/DoirSpecification/09_Semantics.lean`.
  6. **`lake exe render-specification` → `specification/doir.specification.md`:** Automatically renders `specification/*.lean` literate prose + rule definitions into the clean human-readable Core Specification (`specification/doir.specification.md`) so the prose specification can **never** drift from the Lean semantics or compiler.
- **Gate:** `lake build` passes with **zero `sorry`**, `lake exe emit-schema` and `render-specification` are clean/deterministic with zero diffs, and self-tests on `doir-reference` and `borrow-reference` pass on core positive/negative rule cases.
- **Status (2026-12-20): complete, with concurrency.**
  The first pass (below) treated programs as sequential, which is the wrong assumption for a 2026 core, so the phase was reopened and concurrency went into the core while changing it was cheap.
  The gate passes again: `lake build` with no `sorry`, `specification-gate` (148 examples, borrow 23/23, machine code and Mizu operation code in lockstep with the graph on every worked program under every schedule) and `grammar-check`.
  - **Mizu package started:** `mizu/` is the `verified` branch of `doir-lang/mizu` (a separate history from `main` and `D`), registered as a submodule.
    Its Lean package `mizu/specification` (`MizuSpecification`, namespace `Mizu`) holds `00_Numeric` and `01_MemoryModel`, moved out of DOIR's specification; DOIR's specification requires it, opens `_root_.Mizu`, and renders both modules into `doir.specification.md`.
    DOIR's modules were renumbered `00_Philosophy` … `14_Borrow`.
  - **Memory model: done** (Mizu's `01_MemoryModel`, `[MM-*]`).
    - [Repaired C11 (RC11)](https://doi.org/10.1145/3062341.3062352) without relaxed accesses.
      Orderings are `acquire`, `release`, `acquireRelease` and `sequentiallyConsistent`; every other access is non-atomic.
      C23 `relaxed` compiles to acquire or release.
    - Sequentially consistent accesses follow RC11, not the original C11.
    - One width per atomic location; mixing widths is a race.
    - Racy programs are undefined (`[MEM-UB]`).
    - The model is axiomatic and executable.
      Litmus tests cover message passing, store buffering (with and without sequentially consistent accesses and fences), load buffering, independent reads of independent writes, read-read coherence, atomicity of fetch-and-add, and data races.
      Each guard was mutation-checked against the axiom it relies on.
    - `relaxed` and GPU scopes are deliberate later extensions, not gaps.
  - **Threads: done** (`09_Semantics`, `[OS-Thread]`, `[MEM-Race]`).
    - `Eval` is resumable: a thread's computation finishes or pauses with a request (yield, start, join, wait, wake), and `schedule` interleaves threads at those pauses.
      `run` and `runMachine` take a `Schedule` (default round-robin); `[H-Det]` is now "deterministic given the schedule".
    - `std.os.threads.{start, join, wait, wake}` are prototypes like `std.os.heap`, callable from source (`[STD-Prim]`).
      The program ends when the main thread returns; a new `deadlocked` outcome covers every thread waiting.
    - Synchronization edges: start, a thread's end into its join, wake into the threads it wakes, and every host call through one shared clock.
      Data races are undefined and found with vector clocks (per byte, per thread, the latest read and write, atomic and not).
    - Eight worked programs (`OS-Thread`, `MEM-Race`) run under several schedules, with machine code in lockstep under each schedule.
      Mutation-checked: dropping the start, join or wake edges, the new epoch after start, race detection itself, or the memory of earlier accesses each fails a program.
    - Mizu lockstep covers them too (item 5 below).
  - **Atomics: done** (`07_Schema`, `08_Typing`, `09_Semantics`, `[MEM-Atomic]`, `[WF-Atomic]`, `[MEM-Synchronize]`, `[MEM-Fence]`).
    - 13 atomic opcodes appended to the frozen list (77 opcodes, still schema version 1, existing ids unchanged): `atomic_load`, `atomic_store`, `atomic_add`, `atomic_subtract`, `atomic_and`, `atomic_or`, `atomic_xor`, `atomic_exchange`, `atomic_minimum`, `atomic_maximum`, `atomic_compare_exchange`, `atomic_float_add`, `atomic_float_subtract`.
      Each takes an ordering immediate (1 acquire, 2 release, 3 acquire-release, 4 sequentially consistent); `fence` takes one too.
    - Typing: loads acquire, stores release, read-modify-writes and fences take any ordering; integer widths 8–64, pointers and floats where they make sense.
      An atomic location must be aligned to its size at run time, which is how atomics on packed fields are ruled out.
    - Semantics: each atomic yields, runs indivisibly, records an atomic access for `[MEM-Race]`, and synchronizes through a per-location clock shared with `wait`/`wake`; fences use per-thread release and pending-acquire clocks, so one-sided read-modify-writes behave as in the model.
    - `std.atomics.{load, store, exchange, compare_exchange, add, subtract, bitwise_and, bitwise_or, bitwise_xor, minimum, maximum, fence}` lower to them, with orderings `std.atomics.{acquire, release, acquire_release, sequentially_consistent}`; the machine tier lowers them to Mizu's atomic instructions.
    - Nine worked programs (message passing by store and by update, data stored after the release, fences with one-sided updates, a missing acquire fence, concurrent adds, every read-modify-write, signed minimum and float add, a misaligned atomic) plus three rejects.
      Mutation-checked: each of the load, store, update and fence clock rules, yielding, atomic race records, compare and signedness, and Mizu's compare-exchange.
  - **Engine checks for threaded programs: done** (`[MEM-Record]`, `[Refine-Threads]`, `[MM-Litmus]`).
    - A run can record itself as an execution of the memory model; start, join, wake and host calls become release/acquire events on locations of their own.
    - `refinesThreaded`: an engine's recorded execution must be consistent, and either racy or with an outcome some schedule of the specification gives.
      `litmusAllowed` checks a litmus test's observed reads.
    - Checked on the reference itself: every threaded program's recording under every schedule is consistent and racy exactly when the run reports a race; the ten litmus tests of `01_MemoryModel` are generated as DOIR programs and give only allowed outcomes (or race only when the model says racy) under six schedules.
    - The host-call edge now has a program (`host_calls_order_the_threads_that_make_them`).
      Mutation-checked: each recorded edge, reading from the initial write, and the host edge.
  - **Mizu instruction set and the machine-tier merge: done** (Mizu's `02_Instructions`, `03_Machine`, `04_Target`; DOIR's `[M-Lower]`, `[M-Run]`, `11_Mizu`).
    - Mizu's package now specifies the whole machine with no DOIR imports: the 69 instructions and their 16-byte operations (`[MZ-Inst]`, `[MZ-Operation]`), what each does (`[MZ-Execute]`), threads and the scheduler (`[MZ-Thread]`, pausing where DOIR's reference does, so one schedule means the same interleaving on both), operation code (`[MZ-Step]`), virtual code with abstract calls, returns and thread starts (`[MZ-Virtual]`), and the target from virtual to operation code, register allocation and calling convention (`[MZ-Target]`).
    - The machine tier is Mizu's virtual code: `[M-Lower]` lowers each machine instruction to Mizu instructions (aggregates in stack storage, passed by address; `std.os.threads.*` calls become `forkCall`, `join`, `wait`, `wake`), and `[M-Run]` runs it.
      DOIR's own machine interpreter and the old Lean Mizu are gone.
    - Lockstep: graph, virtual code and operation code under every listed schedule, threaded programs included; operation code must end exactly as virtual code does and refine the graph.
      Mutation-checked: atomic add lowered as subtract, `gt` without swapped operands, and an operation `wait` that never sleeps each fail.
    - Lean Mizu is sequentially consistent (one thread at a time), a valid refinement of the memory model.
  - **Lean Mizu is a verified abstract machine: done** (Mizu's `05_Valid` and `Proofs/`, no `sorry`, no axioms).
    - Validator `[MZ-Valid]`: `OperationProgram.valid` checks register fields, modifier shapes, jump and fork targets, immediates, fall-through, trap codes, host indices and entries.
      Every program the lockstep compiles is checked valid.
      `operationAt` now reports an address naming an immediate as undefined behaviour instead of faulting.
    - Safety `[MZ-Safe]`: valid code on a host that binds its prototypes never ends in a fault (since 2026-12-22, nor in undefined behaviour), step by step and for whole runs (`OperationProgram.run_not_fault`).
    - Encoding `[MZ-OperationRoundTrip]`: decoding an encoded operation gives it back, for instructions that fit and have valid modifiers.
    - Fuel `[MZ-Fuel]`: a run that ends with some fuel ends the same way with more; running out of steps is now `Stop.outOfSteps`, separate from stack exhaustion.
    - Invariants: `x0` stays zero and the register file keeps its size (`[MZ-Zero]`); scheduler validity is preserved (`[MZ-SchedulerValid]`), the thread array never exceeds its capacity, a thread is joined at most once, `wake` wakes the earliest sleepers, and deadlock is reported exactly when no thread can run.
      Join-once and the deadlock equivalence assume a valid scheduler.
    - Target refinement `[MZ-TargetRefines]` (`compile_refines`, `Proofs/Refinement`): for well-formed virtual code whose functions have addresses of their own below `codeBase` and whose operation code's addresses fit 64 bits, every run that does not run out of steps, threaded or not, under any host, schedule and limits whose memory fits 64 bits, is matched by a run of the operation code `compile` makes that ends alike, with the same events, unless the virtual run is undefined or faults.
      The proof relates each virtual thread to its operation thread (`ThreadRel`), matches each virtual step with operation steps (`ThreadRel.stepMatches`), lifts that to whole scheduler loops (`Runnable.simulates`), and closes with `[MZ-Simulation]`.
    - Recording is invisible `[MZ-RecordingInvisible]` (`OperationProgram.runRecording_run`, `Proofs/Recording`): a recording run ends as the plain run does, with the same memory and events, so the target refinement holds of recording runs too (`compile_refines_recording`).
    - Memory-model soundness `[MZ-Sound]`: every execution an operation-code run records is consistent (`[MM-Closure]`, `[MM-Acyclic]`, `[MM-Ordered]`, `[MM-InterleavingSound]`).
      Recordings are also faithful `[MZ-Faithful]` (`OperationProgram.runRecording_faithful`, `Proofs/Faithful`): when the program's accesses are uniform `[MM-Uniform]` (accesses touching a common byte share one address and one size), each read's recorded value is the value of the write it reads from `[MM-Faithful]`.
    - `Instruction.fits` now includes `Modifier.valid`, so the round trip needs a single hypothesis.
  - **Runtime semantics, core gaps and core proofs: done (2026-12-21).**
    The rule: what changes the meaning of a program goes into the specification now; what changes only speed or hardening waits for production (§4.4).
    - Mizu:
      - limits are parameters (`[MZ-Limits]`), memory is bounded and an access outside it traps `outOfBounds` (`[MZ-Bounds]`), and running out of stack traps `stackOverflow`;
      - a jump or call to an address that is no legal code target traps `invalidCodeAddress` (`[MZ-CodeTarget]`, `[MZ-Contained]`);
      - `compile` emits valid code from well-formed virtual code (`[MZ-TargetValid]`), and the lockstep checks every lowered program is well formed;
      - a versioned module format (`[MZ-Module]`, `[MZ-ModuleRoundTrip]`), frozen opcode codes (`[MZ-Freeze]`) and modifier codes reserved for vector shapes (`[MZ-VectorReserved]`);
      - the heap left Mizu: Mizu binds only `mizu.memory.grow` (`[MZ-Grow]`), and DOIR's Mizu backend links `std.os.heap` in as virtual code (`[M-Heap]`) with `[OS-Heap]`'s capacity and refusals;
      - a host call that unwinds traps `foreignUnwind` (`[MZ-Unwind]`).
    - DOIR core, schema version 2:
      - `int_to_ptr` with exposed provenance (`[MEM-Expose]`, after [PNVI-ae-udi](https://doi.org/10.1145/3290380)); `ptr_to_int` now takes the state;
      - `alloca` with a size known only at run time (`[MEM-Stack]`);
      - the decoder rejects version 1 files (`[BIN-Version]`);
      - the stack is bounded and overflowing it traps (`[H-Stack]`), an unwind reaching DOIR code traps (`[H-Unwind]`), and a target may refuse threads at another count (`[OS-Thread]`).
    - DOIR core proofs, in `DoirSpecification/Proofs/`:
      - `[BIN-RoundTrip]`: decoding an encoded module gives it back, for every module;
      - `[Refine-Order]`: `refines` is reflexive except for stuck runs and transitive except through runs out of fuel, and `[MZ-RefineChain]`: the lockstep's links compose;
      - `[IR-Pure]`: pure operations never trap, are never undefined and change nothing (their values read memory only through block addresses, whose stability is not yet proved);
      - `[H-Fuel]`: a run that ends ends the same way with more fuel.
    - The lockstep requires operation code and virtual code to end identically only for programs with a defined meaning; for undefined ones, their stack layouts differ, and each is checked against the graph alone.
    - Known gaps: Mizu's heap state is accessed with plain accesses, so a recording of two threads using the heap shows a race the reference heap does not have; recordings are proved faithful only for uniform accesses (`[MZ-Faithful]`); type safety (progress and preservation) is next, after the `partial` definitions are made total.
- **Files and `std`'s source (2026-12-22):** a program may be several files, and part of `std` is written in DOIR.
  - `11_Files` loads a build: `compiler.import(p)` fills a namespace with what a finished file exports (`[I-Import]`), and `compiler.paste(p)` writes a file's lines in place (`[I-Paste]`).
  - `05_Lower` decides how names cross files: `export` and `unexport` now mean something (`[I-Export]`), `_ : namespace = X` opens a namespace (`[R-Open]`), several files may fill one (`[I-Merge]`), a definition supplies a prototype whichever of them is imported (`[I-Default]`), and `compiler.this_file()` names a file's root (`[I-ThisFile]`).
  - `std/standard.doir` is `std` as written in DOIR, below every program without an import (`[STD-Source]`).
  - A corpus program may be a folder of files.
    `tests/programs` has 179 programs; `doir-reference` and the end goal (`[Goal-Certified]`) take programs of several files.
  - Fixed: two local functions of one name in different branches both ran the first one's body, and a path through an alias of a namespace was refused.
  - The heap DOIR links into Mizu programs is `std/mizu.heap.doir`, ordinary DOIR, instead of Mizu code written by hand in `10_Machine` (`[M-Heap]`).
    Its code runs more instructions than the hand-written heap did, until a backend optimizes it.
  - Opcode names, in DOIR and in Mizu, come from the constructors' names, and a frozen opcode list is pinned by a fingerprint instead of a second copy.
  - The specification is 7,035 Lean lines, not counting comments, blank lines or `tools/`, against its budget of 8,000, which stays.
    That is 129 more than before this work: 395 for files and `std`'s source, less 266 from merging repeated code, the heap and the opcode tables.
  - Next: `drafts/imports-and-extensions.md`, step 6 (levels, the graph builder and passes); steps 3 to 5 are done, below.
- **Operations and safe joins (2026-12-22):** Mizu's 16-byte code units are *operations* (`Operation`, `OperationProgram`, *operation code*), no longer slots; the 64-bit value after a `load_immediate` is an *immediate* (`[MZ-Immediate]`), and a register's 8 bytes in a frame are its *home*.
  - A misused `join` (the main thread, the joining thread, no thread, or a thread another join has taken) traps `invalidJoin` (trap code 8) instead of being undefined; DOIR's `[OS-Thread]` still calls it undefined, which the trap refines.
  - `[MZ-Safe]` is stronger: a run of valid operation code, on a host that binds its prototypes, never ends in a fault *or undefined behaviour* (`OperationProgram.run_not_fault`), since operation code reserves no frames of virtual code (`Shared.Plain`).
  - The proofs are 6,790 lines.
  - Open: whether DOIR's thread handles become linear types, which would reject a double join when compiling; DOIR is to get linear types (Phase 0.5's decision), but threads are not committed to them.
- **The entity store has a specification (2026-12-22):** libECRS has a branch `V2`, a submodule here at `libECRS/`, which specifies the store in Lean as Mizu's `verified` branch does the machine, and knows nothing of DOIR.
  - A store is a finite map from a component, a partition and an entity to plain data, with a schema (`[EC-Store]`); pages, pools and speed are left to the implementation, which Phase 1 writes on the same branch and tests against it.
  - Its file format is there too (`[EC-Layout]`), and every well-formed store is proved to read back equal (`[EC-RoundTrip]`).
  - Also proved: every operation keeps a store well formed, bringing one store into another loses nothing, and work that made no entities and wrote to different places can be applied in any order, after [Core ECS](https://doi.org/10.1145/3763050).
  - DOIR's pinned attributes are a schema of that library, and the `.bin.doir` codec uses its byte primitives, which took the DOIR specification from 7,035 lines to 6,960.
- **Importing `.bin.doir` (2026-12-22):** a program's lines are entities of the store (`14_Entities`), and a `.bin.doir` is that store written out, with the graph after it.
  - Importing the binary means what importing its source means (`[BIN-Import]`); the corpus checks this for every program of several files, and that every program's lines come back equal from the store (`[E-RoundTrip]`).
  - The schema is version 3, with seven more core attributes for what lines hold: written types, values, arguments, paths, constants, signatures and parameters.
  - `doir-reference --write-binary FILE OUTPUT.bin.doir` writes one.
  - The specification is 7,145 lines.
- **Entities, attributes and `compiler.compiles` (2026-12-22):** compile-time code can read a program and attach facts to it.
  - `compiler.entity` is a handle to a declaration, a part of one, or a type, which exists only at compile time and is compared only for equality (`[C-Type]`).
  - `compiler.attributes.{has, get, set, remove, count, at}` work on core attributes, declared in `std/standard.doir`, and on a library's own, which are aggregate types (`[AT-Library]`).
    A type and its parts are entities too (`[AT-Type]`), and `type_of` and `type_layout` are worked out when asked (`[AT-Derived]`).
  - Interpreted code asks the compiler through one request (`[C-Service]`), so a library's functions are ordinary DOIR.
  - `_` lines of a file run first, then its values are computed, then its functions are translated, so what a function reads does not depend on the order functions are translated in (`[AT-Set]`).
  - `compiler.compiles` translates and checks a block and forgets it (`[C-Compiles]`).
  - Fixed in surface DOIR: a type written `_`, and a field whose type is a type call.
    `std.if` always has both its blocks; an `else` with nothing to do is written `{ nothing }` (`[B-If]`).
  - The specification is 7,494 lines.
- **Queries and the call hook (2026-12-22):** two more parts of the extension interface.
  - `compiler.queries.add(f, T…)` makes a function a query that owns attributes (`[Q-Library]`).
    The reference computes every answer when it is asked, and code sees only what the queries it asked attached, so an engine may keep answers without anyone noticing.
    Liveness, written in DOIR, is its worked program.
  - `call_hook`, core attribute 28, lets a function or a type choose what a call of it means (`[C-Hook]`).
    `std.overloads` is overload sets as a library over it: any file may add to a set, and the choice is by argument types and the destination's.
  - The specification is 7,597 lines.
- **The declaration builder, frontends and closures (2026-12-22):** the end of `drafts/imports-and-extensions.md`, step 5.
  - `compiler.entities.create` and `declare` add a declaration made of entities to the program, which then means what it would if it were written there (`[IR-Build]`).
    `std.builder` is a library over them.
  - A frontend is a DOIR function that builds declarations, named by `compiler.languages.add`; it reads `language "name" { … }` blocks and imported files with its suffix (`[I-Language]`).
    Its worked program is a small language whose frontend is about 150 lines of DOIR.
  - `std.closures` is known and erased closures as a library over the builder and the call hook.
  - Known limits: a function with no `compiler.entity` parameter that only works at compile time has to be marked `always_comptime`, or it is translated for run time too and rejected; and `std.closures.erase` is not available inside a function that is itself run at compile time.
  - The specification is 7,710 lines, which leaves 290 of its budget for step 6 (levels, the graph builder and passes).
- **License (2026-12-22):** DOIR2, Mizu's `verified` branch and libECRS's `V2` branch are under Apache 2.0 with LLVM exceptions.
- **Mizu proof pass (2026-12-21):** Mizu's proofs (`mizu/specification/MizuSpecification/Proofs`) went from 10,343 to 6,771 Lean lines, not counting comments or blank lines, against a 5,000-line budget; every `[MZ-…]` theorem is kept, including `[MZ-TargetRefines]`.
  - Six target simplifications, none changing what a DOIR program means:
    - a call with no result returns to an `add x0` of its own code;
    - tail calls share the return's frame teardown and fetch in `callIndirect`'s order;
    - operation code runs `load_immediate` through `execute`;
    - one fork trampoline after operation 0 (`headOperations`) replaces a stub per fork site;
    - prototypes are generated definitions (`[MZ-HostFunction]`), so a host call takes a frame, which `[Refine]` allows;
    - an explicit `yield` instruction (module format version 2, 70 instructions) replaces the implicit yield before atomics, fences, `wait`, `wake` and host calls; DOIR's lowering emits it, so every program keeps its scheduling points.
  - The proofs were then tightened by hand, file group by file group, without changing any statement another file uses.
  - Moving virtual code's registers into memory was considered and rejected: it saves about 800 lines but needs a return-address table, operands saved at yields and a new answer path.
  - Open: no corpus program depends on where threads switch around a host call, so the `yield` in a generated host function is untested.
- **Budget pass (2026-12-21):** the specification is about 7,000 Lean lines, not counting doc comments or blank lines (first recorded here as 8,062, which was wrong), with no change to what a program means.
  - The worked programs are files of `tests/programs` (`<Tag>.<case>.<accept|reject>.ir.doir`, or `.doir` for surface DOIR), each with its verdict in its leading `//` lines; `doir-reference --self-test` checks all 132, and the 16 hand-built graphs of `13_Examples`.
  - The executables moved to `tools/specification` (`doir-reference`, `emit-schema`, `render-specification`, `grammar-check`, `specification-gate`); run them from `specification/` as `lake -d ../tools/specification exe NAME`.
  - Removed: the borrow-checker model (`14_Borrow`, `borrow-reference`; borrow checking is a library, `std/borrow`, which brings its own oracle), `11_Mizu` and `Proofs/Refine` (the Mizu lockstep is now `[M-Refine]` in `10_Machine` and `13_Examples`), `Proofs/Codec` (the codec round trip is checked, not proved), the litmus programs and the run recordings checked against the memory model (`[MEM-Record]`; Mizu keeps `[MZ-Record]`).
  - Kept: `Proofs/Pure` (`[IR-Pure-Effect]`) and `Proofs/Fuel` (`[H-Fuel]`).
- **First pass (2026-12-20):** the modules are numbered in reading order (`00_Philosophy` … `14_Borrow`) and include the surface language (`03_Surface`), the machine tier (`10_Machine`) and Lean Mizu (`11_Mizu`).
  `lake exe specification-gate` and `lake exe grammar-check` pass (Lean executables); `doir-reference --self-test` prints its progress and takes about 17 seconds.
  - **Lean Mizu** (`11_Mizu`), DOIR's abstract machine:
    - the v1 register layout (x0 = zero, t0–t19, ra, a0 and up);
    - flat little-endian memory, with a downward stack and the `[OS-Heap]` heap;
    - a total `step`/`run`;
    - a backend from the machine tier, `[MZ-Select]`, whose code runs in lockstep with the graph semantics on all 68 worked programs (since replaced by the Mizu package's virtual code and target, above).
    - `doir-reference --engine mizu` runs one program on it.
  - **The opcode set is frozen** (`[IR-Freeze]`, schema version 1, 64 opcodes):
    - changing `Opcode.all` without adding a schema version fails `lake build`;
    - a guard checked that the old Mizu backend selected every opcode; `[M-Lower]` now refuses an opcode it has no code for, and the lockstep runs every opcode the worked programs use.
    - The freeze covers the set and the ids; the mnemonics' text spellings may still be renamed.
  - **The end goal of §4.1 is stated** as `Certified target compile` (`[Goal-Certified]`), with no proof yet.
    `mizuCertified` is the instance the Mizu lockstep tests on each worked program.
  - `[B-Tail]` guarantees tail calls at every optimization level, including `tail_call_indirect` through a pointer.
  - **Continuing in every phase:** write specification code as total functions (fuel, no `partial`) wherever it is cheap. 108 `partial` definitions remain, mostly in the lowering (`05_Lower`) and the surface parser (`03_Surface`).

### Phase 0B — Minimal `DOIRprototype` Pre-Flight (Smoke Gate + Oracle Prep)
- **Strict boundary:** Wait until concurrent edits in `DOIRprototype` are checkpointed; do **NOT** do large D refactors on `DOIRprototype` (`libfp`, `libECRS`, `DOIRcore`, `creek`).
  Only unblock the Stage-0 C11 seed and the Phase 16 conformance oracle:
  1. **Day-0 `targets.c11` Smoke Gate ([doir-v2-notes.md §3.3](doir-v2-notes.md)):** Compile a representative Creek 1.0 stress test (`enum union`, `enum struct`, exhaustive `=>` `switch`, `creek::Distinct`, `constexpr type` `Vec(T)`/`PagedVec(T)`/`Map(K, V)`, `constexpr for` `creek::fields`, `creek::Allocator`, `or`/`error defer`, multi-file `.ck` modules, C `#include`) through **both** `bin/creek --target=c11 -> clang -O2 -g -Wall -Werror -fsanitize=address,undefined` and native `bin/creek`.
     Fix **only** the `format.c*.doir` / `creek/` P0/P1 defects from [defect_catalog.md](file:///home/j/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/a6422871-1738-40de-8767-fd4e66a79d27/defect_catalog.md) that actually break this subset (specifically auditing `format.c` `classify_path:1025`, `(uint16_t)` signed multiply UB, `remainder(INT_MIN,-1)`, `_pad_0`/`_Alignas` offset bug, and `emit_reloc_struct:389`).
  2. **Phase 16 (retired to v2):** v1's conformance corpus is frozen as a reference; v2 checks itself against `doir-reference` and the corpus in `tests/programs`, not against `conformance.py`.
- **Status (2026-12-22): the smoke gate passes.**
  - `creek/tests/creek/stage0_smoke.ck` (with `stage0_mod/`) covers the subset, and `stage0_arithmetic.ck` covers the named defects.
    `creek_run.py` runs both natively and through C11 under the sanitizers (`creek/stage0_c11_sanitized`).
  - **Fixed in the C11 backend:** `static` functions marked weak, signed overflow in 16-bit multiplication, and the most negative value over -1.
  - **Fixed in the x86-64 backend:** the same division trapped for `i64`.
  - **Fixed in speed and scale:** the C11 backend rescanned a function for every operand, compile-time memory checks scanned every allocation ever made, and one build stopped at 2^24 compiler calls.
    `creek_1_0.ck` went from 252 s to under 3 s, and an 8,300-line program that used to be refused now compiles in 57 s.
  - Build Creek with `--build=release` for this work; the debug build checks invariants on every step and is more than ten times slower.
- **Gate:** Day-0 Creek 1.0 smoke test compiles cleanly under `targets.c11 -> clang -Wall -Werror -fsanitize=address,undefined` with 0 warnings and 0 sanitizer errors.

### Phase 0.5 — Borrow Checker Library (`std/borrow.doir`), Linear Types & Stage-0 Creek Wiring (in `DOIRprototype`)
- **Goal:** check `/home/j/Dev/DOIR2/` statically from line 1 of Phase 1, with no borrow-checker policy in DOIR's core and no new Creek keywords.
- **Decision (2026-12-22): one mechanism for "used exactly once".**
  DOIR v2 gets linear types, and `[[creek::must_consume]]` is only how Creek spells one; `std/borrow` has no rule of its own for it.
  - A linear value is consumed exactly once on every path out of its scope: moved, returned, or passed to a parameter that takes it by value.
    A `defer` consumes at the exit it runs on, so uses before that exit stay legal.
  - The split: linear types say *whether* a value was consumed; `std/borrow` says whether a *reference* into it is still valid.
  - Every frontend gets the check, since the rule belongs to the type and not to Creek.
  - Open, to settle when the rule is written into the specification:
    - whether the rule sits in the core's typing or in a library over the extension interface;
    - what a trap, or a call that never returns, does to a live linear value;
    - linear values stored in memory and in generic containers such as `Vec(T)`;
    - closures that own one (`drafts/imports-and-extensions.md`).
  - Thread handles are not committed to being linear.
- **Order:** Phase 0A's step 6 (levels, the graph builder and passes) does not block this phase, because the prototype already has passes; it does come before the Phase 3 port.
- **Deliverables, in this order:**
  1. **The oracle, `tools/borrow/` (Lean, outside the specification and its line budget):** restore the model removed in `ceb2752` (`git show ceb2752^:specification/DoirSpecification/14_Borrow.lean`, 811 lines with its soundness proofs and examples) and its `borrow-reference` executable.
     It stays the reference for loans in every phase, and for linear values until the specification has its own rule.
  2. **Loans, in `DOIR/std/borrow.doir`:** a pure-DOIR `bind_pass` library over `DOIR/std/analysis.doir` and ECRS attributes.
     - **Schema (plain data):** `BorrowKind { shared, exclusive, own, raw }`, `OriginId`, `OutlivesEdge { sub, sup }`, `PlaceLoan`, `UnsafeRegion`.
     - **Solver:** over the control-flow graph, liveness and `escapes_frame`, it enforces:
       - aliasing XOR mutability, where a loan expires at its last use;
       - tracking of moves, partial moves and initialization (`V-Move`);
       - rejection of references that outlive their stack frame;
       - outlives rules across functions, elided first, with explicit lifetimes (`a`, `b`) where elision is ambiguous.
     - **Diagnostics:** errors point at each place involved (`borrow started`, `conflicting write`, `borrow later used`) through `compiler.builder.report_diagnostic`.
     - **For the optimizer:** proven `NoAlias`/`AliasScope` attributes on exclusive borrows, for `-O2`.
  3. **Stage-0 Creek wiring (`creek/`, only C23 `[[creek::...]]` attributes):**
     - `[[creek::borrow_checked]]` on functions, namespaces and modules, and on single pointers and slices (`T * [[creek::borrow_checked]]` / `creek::Borrow(T)`) inside unchecked functions.
     - `[[creek::lifetime(a)]]` / `[[creek::borrow_checked(a)]]` (and `creek::Borrow(T, a)`) for functions with several inputs and for borrowed structs; `[[creek::raw]]` (`creek::RawPtr(T)`); and `[[creek::unsafe]] { ... }` blocks.
     - Creek only emits DOIR's attributes and runs the pass on what contains a checked scope or pointer.
  4. **Linear values, last, in a file of their own (`DOIR/std/linear.doir`):** the prototype has no linear types, so `[[creek::must_consume]]` sets a `linear` attribute on the type and a small pass checks it.
     This pass is temporary: v2's linear types replace it, and Creek's spelling does not change.
- **Status (2026-12-22): deliverable 1, the oracle, is done.**
  - `tools/borrow` builds on its own, with the soundness proofs intact: from `tools/borrow`, `lake exe borrow-reference --self-test` passes its 27 examples.
  - The proofs cover one path at a time, so the self-test also compares the graph checker with the proved path checker on 40,000 random bodies; without loops the two must agree exactly.
  - Fixed on the way: unreachable code changed the verdict on live code, and assigning over an unconsumed linear value was accepted.
  - **Not in the model yet, and needed before the gate can compare those cases:** borrowing through another reference, lifetimes across calls, and `[[creek::unsafe]]` blocks.
- **Gate:** the borrow-checker suite passes under Stage-0 `bin/creek` and `targets.c11`, and every case gets the same verdict from `tools/borrow`'s `borrow-reference`.
  - **Loans:** aliasing XOR mutability, release at last use, move while borrowed, use after move, references that outlive an `Arena` or `ArenaScope`, single checked pointers, and the `[[creek::unsafe]]` boundary.
  - **Linear values:** a leak, a double consume, and a use after the consuming `defer`.

### Phase 1 — `DOIR2` Foundation (Borrow-Checked from Line 1!): Arena `base` + Paged Sparse-Set ECS v2 (`~5.5k` production SLOC)
- **Location:** `/home/j/Dev/DOIR2/` (fresh git repository, `tools/budget` (a Creek `constexpr` tool; v2 has no Python) + `lake build` CI gates wired from day 1, built via Stage-0 `bin/creek --target=c11 -> clang -O2 -g -fsanitize=address,undefined` with `[[creek::borrow_checked]]` enforced on `DOIR2` modules!).
- **Deliverables:**
  1. **`base/` (`~2.5k` SLOC):** `[[creek::must_consume]] Arena` with **monotonic-append `alloc`** (borrowing `const Arena * [[creek::lifetime(a)]]` via tiny `[[creek::unsafe]]` bump so multiple live allocations coexist while `destroy()` move & `reset()` exclusive `Arena *` statically reject dangling refs) + **`[[creek::must_consume]] ArenaScope`** (`scope()` / `defer s->end()`) pinning scratch lifetimes, `SmallBuffer` (`alloca` + arena/heap fallback), Odin/Jai-style ambient `Allocator` + self-describing custom header, `fp.pointer` / `fp.string` / `fp.dynarray` (`Vec(T)`), `PagedVec(T)`, `Map(K, V)`, `Interner`, `BitSet`, `StringBuilder`, Ariadne diagnostic renderer (`OriginMap` + multi-span hints), and UTF-8 interactive `io.reader` (for REPLs).
  2. **The entity store, in `libECRS/` on branch `V2` beside its specification (`~3k` SLOC):** `[[creek::must_consume]]` Paged Sparse-Set ECS (`sparse[entity >> 12]`, POD value-copy reads `ecs->copy(C, id)` + disjoint per-storage `ecs->storage(C)` borrows for effortless borrow-checker ergonomics), 20-byte `TreeLinks`, 8-byte `SliceRef` pools, strictly POD+handle components (zero destructors), Creek `constexpr for` reflection for automatic hashing/equality/debug-print/portable little-endian `.bin.doir` serialization conforming directly to `specification/DoirSpecification/07_Schema.lean`'s pinned `AT-Core` IDs & wire layout (remapping `EntityId`s ONLY at `.bin.doir` boundaries — zero `Relates`, zero `.meta`/blob sidecars!), native `(EntityId, ComponentId, TargetId)` component-granularity revisions, arena-backed `ScratchOverlay` for speculative probes, and `creek::Distinct(uint32_t)` typed IDs (`NodeId`, `DeclId`, `TypeId`, `BlockId`, `InstId`, `QueryId`).
  3. **Skeleton `include/doir.h` + CLI harness** so the `doir-reference` corpus can drive `DOIR2` immediately.
- **Gate:** Unit tests + randomized ECS/overlay/serialization fuzz tests pass under `clang -fsanitize=address,undefined` with 0 leaks, and `.bin.doir` round-trips cleanly into `specification/DoirSpecification/07_Schema.lean`'s Lean decoder.

### Phase 2 — Unified DOIR v2 Core: CST, IR, Query `Db`, Verifier/`T-Legal` & Production Mizu (`~12k–15k` production SLOC)
- **Deliverables (built directly from Phase 0A's `specification/`):**
  1. **Compact Lossless CST & Parser:** Hand-written RD parser for `.ir.doir` (and surface `.doir` bootstrap) matching `specification/DoirSpecification/00_Philosophy.lean`, writing width-relative (`uint32_t byte_len`) `TreeLinks` CST nodes directly into ECS v2; longest-suffix dispatch (`.bin.doir` > `.ir.doir` > `.doir`), zero `"DOIR+"`/`.doirp`, `<"f":L:C>` only as surface `.doir` sugar (`[S-Location]`).
  2. **Canonical RVSDG IR & Handle-Addressed `IrBuilder`:** Consumes Creek `enum InstOp` / opcode tables / `.bin.doir` codec **generated directly by `specification/DoirSpecification/07_Schema.lean` (`lake exe emit-schema`)**; λ/γ/θ/φ/δ regions with an explicit state edge (labels, jumps and registers only in the machine tier), typed `IntrinsicId`s (zero `Parent`-chain string scans), strictly language-agnostic Level-0 flags, handle-addressed builder (`create_call(DeclId, ValueId[])`), `compiler.calls.{inline,flatten}(c)`, `compiler.meta.set_location`, first-class `comptime` params, nominal aggregates + structural constructors (`D5`), `F-Default`/`F-Pack`/`D-Assert`/`deduced type` (zero `FP-Bind`), the call hook (overload sets themselves are the Phase 3 `std` library), value-returning `B-Loop` / `std.if` / `std.jump_table` / blocks, CFG-aware `V-Move`, `INT_MIN / -1 = N-Wrap`, scoped per-type `I-Extern` fallback, `fp.string` core string, and declarative lazy target/tower data (zero `L-Scan`, zero `builtin` AST pruning).
  3. **Unified Query `Db` + Interactive Comptime:** Single compiler core parameterized over tracking vs non-tracking `Db` with native `(Entity, Component, Target)` dependency keys (zero `evictTargetDependent`, zero `Profile.core`/`Profile.full` god-struct split), plus interactive `eval_expr(scope, expr)` and `ScratchOverlay`-backed `probe_compiles(scope, block)`.
  4. **Phase 16 Verifier (`verify` + full `T-Legal`) from Day 1:** Implements `specification/DoirSpecification/08_Typing.lean` directly (zero invariant gaps + post-lowering `T-Legal` `L-Erase` read barrier & lower-level signature checks running after every lowering pass).
  5. **Engine #1 — production Mizu, an `-O0`-safe tail-call-threaded interpreter (`~2k` SLOC):** the machine tier is lowered onto the Mizu ISA and interpreted, with deterministic `maxSteps` + `maxCallDepth` budgeting, sandboxed `ComptimeMemory`, full `H-Det` determinism and no `libffi`; held to at most 10× slower than native (§3.1); kept in sync with Lean Mizu per §4.2, and **differential-tested on every commit against `specification/DoirSpecification/09_Semantics.lean` (`lake exe doir-reference`)** on actual `.bin.doir` outputs (asserting identical return values, memory traces, and trap codes).
- **Order within Phase 2:** production Mizu comes last.
  It interprets the machine tier lowered onto the Mizu ISA, so it needs the RVSDG IR (item 2) and the lowering from it to the machine tier first.
  Its first consumer is compile-time evaluation: DOIR's types and `std` helpers are compile-time functions, so the core cannot check real programs until Mizu runs them.
  Nothing before Phase 2 needs it: Phase 0A needs only Lean Mizu (its specification), Phases 0B and 0.5 run in `DOIRprototype` on v1's Mizu, and Phase 1 builds library code with the Stage-0 v1 `bin/creek`.
  Deferring it past Phase 2 would mean running compile-time code on `doir-reference` linked through `@[export]`, which ties the compiler to the Lean runtime and is slow, so it is not planned.
- **Gate:** Semantic + comptime + `T-Legal` portion of `DOIRprototype`'s conformance corpus + DOIR-smith fuzzer passes on production Mizu under ASan/UBSan and matches `specification/DoirSpecification/09_Semantics.lean` (`lake build` clean, zero `sorry`, zero stale `ir_schema` or `specification/doir.specification.md` diffs); `doir-simulate`-style randomized edit fuzzing confirms incremental CST + query equivalence.

### Phase 3 — Native x86-64 JIT/Codegen, ISLE Encoding, Libraries, **Backend Verification** & **100% Phase 16 Oracle** (`~16k–20k` production SLOC)
- **Deliverables:**
  0. **Trial of the x86 model, before the backend's design is fixed:** pin a copy of the Lean packages `x86` and `x86-user` of [Rattle's x86 model](https://github.com/anthropics/rattle/tree/main/x86-model), port them to v2's Lean version, and prove one instruction-selection rule and one tiny ELF program against them.
     If that is not practical, Sail's x86-64 model is the fallback (§4.1).
  1. **Engine #2 — Native x86-64 JIT & AOT Codegen (`~6k–7k` SLOC):** Clean register allocator (explicit register lists, hardware aliases, fixed inputs/outputs/clobbers, strict `tail`, `naked`/`no_red_zone`, scalar/float/vector banks) + W^X native JIT + AOT section placement (`SectionDef` entities, zero `.meta` sidecars) + structured pre/post-register allocation `.bin.doir` dump hook for the external Lean-compiled register-allocation validator.
  2. **Declarative ISLE-Style Isel/Encoding DSL + x86-64 Linux Libraries (`~12k–16.5k` SLOC):** Authored in Creek (`--emit-doir-module`) and/or surface `.doir` using `fp.dynarray(std.u8)` byte writers: `std` (`standard`, `emulated`, `overload` (overload sets on the core call hook: membership relation, viability through comptime `D-Deduce`/type-equivalence queries, swappable ranking policy, diagnostics for no viable member and ambiguity), `fat_pointers`/`fp.string`/`fp.dynarray`, `passes`, **`std/borrow`** ported cleanly onto DOIR v2's RVSDG IR ~2.0k–2.5k SLOC, `optimize`/`aegraph`, `jump_table`, `testing`, **`coverage.doir`** via §5 substrate), `x86-64` ISA + SSE2/AVX2/FMA, System V AMD64 ABI (`abi.x86_64.sysv`), Linux OS (`os.linux`), ELF64 + DWARF v4 + `.eh_frame`/LSDA (`format.elf`), Itanium C++ mangler (`mangle.itanium`), and `frontends/doir_surface.ir.doir`.
  3. **Backend & Optimizer Verification (`verify/` in `/home/j/Dev/DOIR2/` monorepo, external to 100k runtime SLOC) & Hard Anti-Drift CI Gate:**
     - **VeriISLE-style SMT Rule & Encoder Verifier (`verify/isle_verify/`):** Parses the **exact same `.isle` files** compiled into `bin/doir` (zero hand-copied duplicates) and proves every x86-64 lowering rule AND byte-encoding round-trip (`decode_x86_64(encode(inst)) == semantics(inst)`) in Z3/Bitwuzla against an x86-64 semantics: [Rattle's x86 model](https://github.com/anthropics/rattle/tree/main/x86-model) if the trial below (item 0) succeeds, otherwise Sail's.
     - **[Alive2](https://doi.org/10.1145/3453483.3454030)-style SMT Translation Validator (`verify/doir_tv/`, `--verify-smt`):** Parses the exact `std/aegraph` rewrite rules and validates actual pre/post `.bin.doir` IR emitted by `bin/doir` (`IR_before ⊑ IR_after`) across `std/optimize` and `abi.x86_64.sysv_lower`.
     - **[CompCert](https://doi.org/10.1145/1538788.1538814)-style Verified Regalloc Validator (`verify/regalloc_check/`, ~500 lines in Lean 4):** Proved in Lean 4 against `specification/DoirSpecification/09_Semantics.lean` and **compiled directly from Lean 4 to native/C** (zero manual Creek port to drift!) to run in CI on DOIR2's actual pre/post-register allocation `.bin.doir` dumps, checking register/spill/parallel-move/callee-saved/SysV ABI equivalence across every CFG edge.
     - **`std/borrow` Differential Lockstep:** Every DOIR2 `std/borrow` test & fuzzed function runs in differential lockstep against `tools/borrow` (`borrow-reference`).
     - **Linear types:** the specification's rule replaces the prototype's temporary `std/linear.doir`, and is checked against `doir-reference`.
     - **Hard Atomic Monorepo CI Gate:** `specification/` and `verify/` live in `/home/j/Dev/DOIR2/` (compiler + specification + proof updates land atomically); CI fails on any `sorry`, stale `ir_schema` or `specification/doir.specification.md` diff, failing `lake build`, failing SMT/validator check, or any divergence across the **4-way executable lockstep** (**`specification/DoirSpecification/09_Semantics.lean` == Lean Mizu == Engine #1 production Mizu == Engine #2 x86-64 JIT & AOT ELF**).
  4. **Phase 16 Full Conformance Oracle & Auto-Generated `std` Reference (`D18`):** Complete accept + reject conformance coverage across **100% of specification rule tags** in `specification/` (including all previously unenforced/untested rules from `D22`), 4-way `H-Det` differential parity (Lean 4 specification == Lean Mizu == production Mizu == x86-64 JIT == x86-64 AOT binary bit-for-bit), and auto-generated `std` Reference paired with the rendered `specification/doir.specification.md`.
- **Gate:** **100% Phase 16 conformance corpus green** under `T-Legal`, `--verify-smt` (`doir-tv`), VeriISLE x86-64 proofs, Lean-compiled register-allocation validator, `specification/DoirSpecification/14_Borrow.lean` proof + differential lockstep, 4-way `H-Det` lockstep (zero `sorry`, zero stale `ir_schema` / `specification/doir.specification.md`), ASan/UBSan, and `tools/budget` (a Creek `constexpr` tool; v2 has no Python) for source lines, the Phase 3 speed budgets and code size (§3.1).

### Phase 4 — Lean PEG/Pratt + `parse.codegen` & Clean-Sheet **Creek v2** (`~24k–28k` production SLOC)
- **Deliverables:**
  1. **`parse/` (`~6k–8k` SLOC in Creek):** Clean committed-PEG + Pratt VM writing width-relative `TreeLinks` CST nodes directly into ECS v2 (zero duplicate CST mirroring!), `@fixit` error recovery, `parse.editor` syntax tokens/folding, and **`parse.codegen`** generating typed Creek CST node structs & `RuleId` enums directly from `.peg`.
  2. **`creek/` v2 (`~18k–20k` SLOC in Creek, incl.
     `creek.peg` & `creek_stdlib.ck`):**
     - Generated typed CST wrappers from `creek.peg` (**zero raw-string CST scanning**).
     - Direct handle-addressed DOIR v2 `IrBuilder` + interactive `eval_expr` / `ScratchOverlay` `probe_compiles` (zero `comptime_eval.d` text round-trip, zero `ProbeSnapshot`, zero `Lookup*` string mangling).
     - **Single-pass** typed lowering pipeline (`TargetDataModel` from day 1, overloads, operators and UFCS through DOIR's shared resolution utilities, with Creek supplying only its ranking policy (the frontend is a thin wrapper, `00_Philosophy` tenet 3), full C23 + Creek generics/slices/lambdas/`Distinct`/`Vector`/`move_only`/`operator error` + C++ Itanium interop delegated to DOIR's ABI mangler).
     - **Per-entity ECRS header persistence** inside `.bin.doir` (`CreekMacro`, `CreekTypeInfo`, `CreekSymbolMeta` — zero `header_codec.d`, zero `HeaderCachePayload` blob).
     - **First-class `std/borrow` integration:** Wire `[[creek::borrow_checked]]` (function/namespace/module/pointer/slice), `[[creek::lifetime(a)]]`, `[[creek::raw]]`, and `[[creek::unsafe]] { ... }` cleanly into DOIR v2's `std/borrow` `bind_pass`, with `[[creek::must_consume]]` marking a DOIR linear type (so Stage-1 Creek v2 statically borrow-checks all of `DOIR2` + `creek` v2 itself!).
     - Every emitted IR block checked live by `verify` + `T-Legal`!
     - **gcc-compatible driver:** `creek` works as a drop-in `CC`/`CXX` for make, CMake and Meson.
       It accepts the gcc options real builds pass (`-o`, `-c`, `-E`, `-S`, `-I`, `-isystem`, `-D`, `-U`, `-l`, `-L`, `-std=`, the `-M*` dependency-file family, and the `-W`, `-f`, `-O`, `-g` and `-m` families), warns about and ignores unknown options rather than failing, writes `compile_commands.json`, and translates every option into the same `compiler.build` calls DOIR code makes (`00_Philosophy` tenet 2); it is a translator, not a second configuration mechanism.
     - **Builds described in Creek:** `compiler.build` is exposed to Creek, so a pure Creek project's `constexpr` code declares targets, sources, options and outputs through the same API as DOIR code; no CMake or make is needed.
       By convention a larger project keeps this in a `build.ck` (`creek build.ck`, like `doir build.doir`), which is an ordinary program, not a special kind of file.
       The gcc-compatible driver and such code make the same calls, so a project can move between them.
- **Gate:** Full `DOIRprototype/creek/tests/` conformance suite passes 100% on Creek v2 (differential parity against Stage-0 `bin/creek` + ASan/UBSan clean) + **Csmith / YARPGen / DOIR-smith differential fuzzing** against Clang/GCC with `doir-tv` + register-allocation validator active.

### Phase 5 — Shared ECRS Creek + DOIR LSP, Verified DDC Bootstrap & D Retirement (`~4.5k–5.3k` production SLOC)
- **Deliverables:**
  1. **Zero-TLS JSON / JSON-RPC (`~1.1k` SLOC) + Shared Generic ECRS LSP (`~3.4k–4.2k` SLOC):** Serves `.doir`, `.ir.doir`, `.ck`, `.hk`, `.c`, and `.h` uniformly from ECS v2 + width-relative CST (`libparse` `parse.editor` syntax + generic ECRS semantic hover/definition/typedef/references/rename/completion/inlay/diagnostics/`unittest` CodeLens + ~500–800 SLOC Creek type/macro/formatting hooks), dual editor registrations (`doir` / `doir-ir` / `creek`).
  2. **Verified Diverse Double-Compiling (DDC) Self-Hosting Bootstrap:**
     - Build **Stage-1 `DOIR2` + `creek` v2** from the Stage-0 C11 seed using **both `clang` and `gcc`**.
     - Each Stage-1 natively compiles `DOIR2` + `creek` v2 → **Stage-2** (with `std/borrow`, `T-Legal`, `doir-tv`, and the Lean-compiled register-allocation validator active on DOIR2 compiling *itself*!), then Stage-2 → **Stage-3**.
     - Verify **Stage-2(clang) == Stage-2(gcc) == Stage-3 bit-for-bit (`H-Det`)**, 100% Phase 16 + Creek + LSP suites green, and **`tools/budget` (a Creek `constexpr` tool; v2 has no Python) <= 100,000 production SLOC**!
  3. **Retire `DOIRprototype` cleanly** (keeping the emitted Stage-0 C11 seed for reproducible zero-D cold builds).

---

## 3. Target `<= 100k` Production-SLOC Budget (Complete x86-64 Linux Creek Stack + LSP)

Baseline in `DOIRprototype` from [Library Lines of Code Counts](t3-thread://v2/89819a37-4f79-4f5e-b9d7-91c7b286395e/f72d9499-c5c6-458e-91a2-9e86730aa0ea): `241,701` production SLOC (all 10 packages, all targets).
Enforced in `/home/j/Dev/DOIR2/` via `tools/budget` (a Creek `constexpr` tool; v2 has no Python).

**What counts (2026-12-22):** the 100,000 lines cover all the code of v2, whatever its language: Lean (specification, proofs and tools, Mizu's included), Creek and DOIR.
Comments, documentation, blank lines and tests do not count.
Neither do outside dependencies, such as the x86 model of §4.1; what we write to use one does.
A line of Lean is therefore a line less of Creek.

The Lean and DOIR written so far take about 18,200 lines: 6,960 for the DOIR specification, 9,514 for Mizu's, 6,790 of them proofs, 1,052 for the entity store's, 724 of them proofs, 573 for the tools and about 130 for `std`.
That leaves about 81,800 for everything below, enough for the targets (65,500 to 78,500) but not for every row at its ceiling (97,500).
Any further proof in Lean, such as the end goal, comes out of the same room.

| Layer in `/home/j/Dev/DOIR2/` | `DOIRprototype` Today | `DOIR2` Target | Ceiling |
| --- | ---: | ---: | ---: |
| Arena `base/` (incl. `fp.*`, Ariadne diagnostics, `io.reader`) | `11,729` | **~2.5k** | `<= 4.0k` |
| Paged Sparse-Set `ecs/` (ECS v2 + reflection `.bin.doir` + `ScratchOverlay`) | `6,900` | **~3.0k** | `<= 4.5k` |
| Unified DOIR v2 Core (CST, RD parser, RVSDG IR + `ir_schema`, Query `Db`, Verifier/`T-Legal`, IR Interpreter, x86-64 JIT/AOT) | `76,038` *(incl. Mizu)* | **~18.5k–22.5k** | `<= 27.0k` |
| x86-64 Linux Libraries (`std`, `std/borrow` ~2.5k, ISLE/x86-64, SysV ABI, Linux OS, ELF/DWARF, Itanium, Coverage, `doir_surface`) | `69,578` | **~12k–16.5k** | `<= 21.5k` |
| Lean PEG/Pratt VM + `parse.codegen` (in Creek) | `15,174` | **~6k–8k** | `<= 10.0k` |
| Clean-Sheet `creek` v2 (`source` + `creek.peg` + `creek_stdlib.ck`) | `54,966` | **~18k–20k** | `<= 24.0k` |
| Shared ECRS Creek + DOIR LSP + Zero-TLS JSON-RPC | `4,440` *(+3k HTTP)* | **~4.5k–5.3k** | `<= 6.5k` |
| **Total Complete x86-64 Linux Creek Stack + Borrow Checker + LSP** | **`241,701`** | **~65.5k–78.5k** | **`<= 100,000`** |
| *`specification/` & `verify/`, counted in the 100,000 but not in the rows above (Literate Lean 4 Core Specification `specification/*.lean` + `doir.specification.md` renderer + VeriISLE/`doir-tv` SMT + Lean-compiled register-allocation validator)* | *—* | *about 18.2k today* | *not linked into runtime* |


### 3.1 Speed, memory and size budgets

Proposed 2026-12-20, to be revised once Phase 1 has real measurements.
Enforced by `tools/budget` next to the source-line budget: CI fails when a budget is missed, or when a number gets more than 10% worse than the last release.

**How they are measured.**
- **Machine:** the reference laptop, an Intel Core i5-1334U with 32 GiB of memory.
  Budgets that hold on a U-series laptop chip hold anywhere.
- **Build and threads:** release builds, one thread unless a line says otherwise; each result is the median of 5 runs with a warm file cache.
- **What counts as a line:** a non-blank, non-comment source line.
  For Creek, the lines of every included header count once per project, not once per file that includes them.
- **Fixed inputs:** a generated 100k-line `.ir.doir` file, a generated 15-million-line Creek project, the conformance corpus, a fixed benchmark set of C programs for generated-code speed, and the DOIR2 compiler's own source (about 100k lines of Creek).

| Budget | Target | Gates |
| --- | --- | --- |
| Parsing (source to the lossless syntax tree in the entity store) | at least 10 million lines/s (about 300 MB/s) | Phase 2 |
| Reparse after a one-line edit in a 100k-line file | under 1 ms | Phase 2 |
| Syntax-tree memory | at most 64 bytes per line | Phase 2 |
| `.bin.doir` on disk | at most 16 bytes per IR line | Phase 2 |
| Production Mizu | at most 10× slower than native | Phase 2 |
| `bin/doir` startup, doing nothing | under 5 ms | Phase 2 |
| Compiling DOIR to an x86-64 object, debug | at least 2 million `.ir.doir` lines/s per thread; at least 6× that on all 12 threads | Phase 3 |
| Compiling DOIR, optimized | at least 50k lines/s per thread | Phase 3 |
| Comptime call through the JIT, once compiled | under 100 ns | Phase 3 |
| Compiling a function for comptime through the JIT | under 20 µs per 100 lines | Phase 3 |
| Peak memory while compiling | at most 1 KiB per line | Phase 3 |
| Optimized code size against `clang -O2` on the same C | no larger | Phase 3 |
| Code size in the size-optimizing mode against `clang -Os` | no larger | Phase 3 |
| Code size of debug builds | at most 2× the optimized size | Phase 3 |
| Code added by using `std` (strings, dynamic arrays, hash tables) | at most 16 KiB | Phase 3 |
| Debug information (DWARF) against `clang -g` on the same C | no larger | Phase 3 |
| Speed of generated code against `clang -O2` on the benchmark set | optimized within 20%; debug within 3× | Phase 3 |
| Linking | at least 1 GB/s of output | Phase 3 |
| Compiling Creek, debug | at least 1 million lines/s per thread, header lines included | Phase 4 |
| Compiling Creek, optimized | at least 30k lines/s | Phase 4 |
| Creek hello world, static, no libc | at most 1 KiB | Phase 4 |
| Creek hello world, dynamically linked against libc | at most 16 KiB | Phase 4 |
| LSP diagnostics after a keystroke, 100k-line project | under 16 ms (one frame at 60 Hz) | Phase 5 |
| LSP completion and go-to-definition, 100k-line project | under 10 ms | Phase 5 |
| A 15-million-line Creek project held in one process (LSP or whole-program build) | under 24 GiB peak, about 1.6 KiB per line | Phase 5 |
| Edit to rebuilt binary after a one-line change, 15-million-line project | under 100 ms | Phase 5 |
| DOIR2 compiling itself | under 250 ms debug, under 10 s optimized; the three-stage bootstrap under 1 minute | Phase 5 |
| `bin/doir`, statically linked, stripped | at most 2 MiB | Phase 5 |
| `libdoir_core` (the embeddable JIT) | at most 512 KiB | Phase 5 |
| Production Mizu interpreter | at most 64 KiB | Phase 5 |
| The whole toolchain download (compiler, `std` sources, headers), compressed | at most 10 MiB | Phase 5 |
| The incremental cache on disk | at most 2× the source size | Phase 5 |
| LSP memory on an empty project, idle | at most 50 MiB | Phase 5 |

**Why these numbers.**
The aim is to be fast, not merely good.
TCC compiles C at roughly a million lines a second and Jai aims for the same, so debug Creek matches them; an `.ir.doir` line is about one instruction, far less work than a line of C, so DOIR's per-line budget is higher.
Fast hand-written parsers run at hundreds of MB/s, and `.ir.doir` is a regular syntax, so parsing gets 10 million lines a second; if the syntax tree or entity store cannot reach that, it should show in Phase 2, not Phase 5.
Good threaded interpreters (wasm3, LuaJIT's interpreter) run 3–10× slower than native, so Mizu gets 10×.
A comptime call into compiled code should cost about a native call, so that type-level helpers stay cheap.
The i5-1334U has 2 performance and 8 efficiency cores, so about 6× is the realistic scaling ceiling on 12 threads.
Compile speed means little if the output is slow, so generated code is held to `clang -O2`, and the edit-to-binary loop, which users notice most, is what the query database is for.
The aim is also to be small: mainstream toolchains (clang, Zig, rustc with LLVM) ship 100–200+ MB and Zig's download is about 45 MB compressed, while TCC is about 300 KB and LuaJIT about 600 KB.
Compiled code takes roughly 10–30 bytes per source line, so the 100k-line stack fits in 2 MiB, and the core in 512 KiB.
Generated code may not be larger than clang's, which almost no new compiler manages.
The 15-million-line budget beats existing tools (rust-analyzer uses roughly 2–5 KiB per line; clangd keeps its Chromium index on disk), so it constrains the design:
- **Headers are parsed once per project**, into the entity store like modules, not once per translation unit.
- **Only per-declaration facts stay resident**, split roughly as: syntax tree 64 bytes, names, types and bindings 256 bytes, query records and dependency edges 256 bytes, diagnostics, locations and other extras 128 bytes per line — about 700 bytes, leaving about 900 bytes of headroom for short-lived work.
  Phase 2 checks this split on the 100k-line input.
- **A function's graph IR and machine code are dropped once its object code is emitted** and rebuilt on demand through the query database.
- **Bodies of files nobody is editing can be evicted** and reloaded from `.bin.doir`, so resident memory stays flat as the project grows.
- **Whole-program optimization works on summaries** (ThinLTO-style), never on every function's optimized IR at once.

---

## 4. Verification: Certified DOIR and the Two Mizus

### 4.1 End goal

For any `.ir.doir` program, every binary that `bin/doir --certified` emits refines the Lean specification's meaning of that program.
This is proved in Lean by composing proved validators.
The trusted base is written down and kept short: the Lean kernel and compiler, the model of x86-64 and Linux, and the hardware and kernel that the model describes.

**The model (2026-12-22)** is to be [Rattle's x86 model](https://github.com/anthropics/rattle/tree/main/x86-model), which is written in Lean 4.
- It covers a Linux process as well as the processor: ELF loading, system calls, signals and threads, so the loader is part of the theorem instead of being trusted.
  Its encoder is proved to decode back to the same instruction.
- It goes under the native backend only: DOIR's semantics and Mizu stay as they are.
- It is an outside dependency, pinned at one version, and does not count toward the 100,000 lines.
- What it leaves to us: proving that DOIR's RC11 atomics compile correctly to its store-buffer memory (TSO), and a program logic beyond its demo's, which has one thread and integer registers.
- Its authors test it against real chips and Linux but do not prove it, and publish it as a research preview they do not maintain, for Lean 4.33.1; we port the copy we pin.
- Sail's x86-64 model, with a trusted loader, is the fallback if the trial at the start of Phase 3 fails.

The proofs stay in Lean: Rattle's own proof language, AnTT, is not adopted.

**Stretch goals, not part of the end goal:**
- verifying Creek's C23 frontend, which needs a formal C23 + Creek semantics;
- Aeneas-style pure translation of DOIR into Lean (Lean backend level 3);
- a CakeML-style proof of the compiler's own source.

### 4.2 Keeping Lean Mizu and production Mizu in sync

Production Mizu is an interpreter, not a compiler: each instruction is a local function from machine state to machine state, and the whole state is observable after every step.
So the two copies are compared **per instruction**, not only per program.

1. **One ISA definition.**
   The Lean module is the only place the ISA is written: opcodes, operand fields, encoding, register roles.
   `lake exe emit-schema` generates production Mizu's opcode enum, decoder and encoder tables.
   Format drift cannot happen, and a new opcode without a production handler fails to compile.
   The table from opcode to handler pointer that threading builds is generated too.
2. **Per-instruction differential testing.**
   Threading makes every handler a separate function with one signature, so a test calls one directly, with a stub for "next instruction" that hands back the machine state.
   Lean Mizu's `step` is exported (`@[export]`) as a C library and linked into production Mizu's test binary.
   For every opcode, random and edge-case machine states are run one step through both and the full states compared: registers, the touched memory, the trap and the event.
   Ops on 8-bit and 16-bit types are checked exhaustively; wider types are checked on edge cases plus random samples.
   CI fails if any opcode/type pair has no cases.
3. **Trace lockstep on whole programs.**
   Production Mizu has a trace mode that records `(pc, register written, value, memory written, event)` for each step.
   Lean Mizu replays the trace and checks each step.
   The conformance corpus and the DOIR-smith fuzzer run this on every commit, and debug builds can sample it on real comptime work.
4. **Handler proofs (final phase).**
   Each production handler is small loop-free bit-vector code.
   After it is lowered to DOIR, its equivalence with Lean `step` for that opcode is an SMT query that always terminates.
   This turns step 2 from testing into proof without proving the dispatch loop by hand.
5. **Speed tricks must be specified.**
   Superinstructions and register caching are allowed only if Lean Mizu defines each as a sequence of base instructions and the per-instruction check covers it.
   Production memory is host memory plus a base offset; that offset is the abstraction function the checks use.

What stays trusted on the production side: the shared dispatch step (load the next handler, tail-call it) and the host-call bridge, both small and exercised by every trace check.
v1's lessons carry over as compile errors rather than stack overflows: cold paths stay out of line so they do not block the tail call, and a handler has one tail-call site per exit.

### 4.3 Final phase: certification (after Phase 5, ~8–12 months; each step is usable alone)

Along the way, Phases 2 and 3 provide the hooks this needs: `.bin.doir` dumps at every stage boundary (after lowering, after optimization, before and after register allocation, and the final machine code), and a lowering validator in CI from day one (the compiler's graph must equal the Lean lowering's graph, up to renaming).
Per-compile Alive2 counts as *testing*; optimizer rules get per-rule verification.

1. Make the semantics, Lean Mizu and instruction selection total; prove `[M-Refine]` (graph to machine) and verifier progress (verified graphs never get stuck).
2. Lean backend level 2, with its generic correctness theorem: a second fully verified backend, and a program-verification path for DOIR code.
3. Prove the flat-memory refinement once: blocks with provenance onto Lean Mizu's flat memory.
4. Finish the x86-64 chain on the model of §4.1: the instruction-selection rule driver, proofs for backend `std` primitives, calling-convention semantics, atomics from RC11 to TSO, and encoding and ELF writing checked against the model's decoder and loader.
5. Compose the theorem and add `--certified`, which runs every validator and refuses to emit on any failure.
   The gate rechecks the main theorems from scratch with `leanchecker`, and the large definitions are `irreducible` except where a proof unfolds them, which keeps that quick.

### 4.4 Mizu as a runtime

Production Mizu is also a standalone runtime, which may run untrusted code.
Lean Mizu specifies one semantics for it: *sandboxed* (bounded memory, traps at every escape) is the semantics, and *trusted* is the case where the bounds cover the whole address space, so skipping a check is a valid optimization.

Checks come in three tiers:
1. **The validator, at load time** (specified in Lean and proved): everything decidable from the code, in one linear pass, including the table of legal code targets.
   Code that `compile` just made may skip it in trusted mode (`[MZ-TargetValid]`); sandboxed mode always validates.
2. **Dynamic checks** (specified as traps, implemented in production): memory bounds, computed jump targets, stack overflow, refused growth; in sandboxed mode every remaining undefined stop becomes a trap.
3. **Production only** (must refine the specification, checked by tests, recorded runs and per-handler equivalence, not Lean proofs): guard pages and bounds-check elimination, the code-target table's layout or a shadow stack, handler specialization, a just-in-time compiler, offset translation at host calls, FFI, preemptive scheduling, module signatures and quotas.

Deferred to production (Phase 2 and later):
- the real sandbox, and a capability-based host interface in the WebAssembly System Interface ([WASI](https://wasi.dev/)) model with stable names;
- FFI through libffi, trusted mode only;
- preemptive operating-system threads beside the cooperative deterministic scheduler;
- SIMD as groups of consecutive registers (lane shape in the modifier, fixed 128-, 256- and 512-bit widths, about ten new opcodes), specified under the validator and safety proofs, in the reserved modifier codes;
- unwinding inside DOIR code: `raise` and a catching call, when Creek needs C++ or Rust interop;
- the handler generator with per-handler equivalence checks.
