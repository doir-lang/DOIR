# DOIR v2 Restart Notes (Clean-Slate Architecture in Creek)

This document synthesizes lessons from auditing the full `DOIRprototype` stack (`libfp`, `bc-threads`, `libdiagnose`, `libECRS`, `libparse`, `bc-fetch`, `DOIR/mizu`, `DOIR/core`, `DOIR`, and `creek`) to guide a clean-slate rewrite of DOIR in **Creek** (the *"much simpler rewrite"* anticipated in [`DOIR/roadmap.md`](DOIR/roadmap.md)).

---

## 1. Footprint Snapshot & Diagnosis

[`DOIR/docs/minimal-core-specification.md`](DOIR/docs/minimal-core-specification.md) targeted an irreducible host core of **~18k–22k lines of code (LOC)**.
In practice, the prototype grew to **~280k LOC of `-betterC` D** plus **~66.7k non-test (~76.6k total) LOC of `.doir`**:

| Package | Non-test `.d` LOC | `.doir` LOC | Notable Weight / Role |
| --- | ---: | ---: | --- |
| `libfp` | 22,549 | — | Custom `-betterC` stdlib (fat pointers, containers, rope, UTF-8, OS, testing) |
| `bc-threads` | 5,466 | — | Threads, pools, monitors, channels, atomics, WASI shims |
| `libdiagnose` | 2,674 | — | [Ariadne](https://docs.rs/ariadne)-style diagnostics |
| `libECRS` | 17,879 | — | ECS store, relations, transactions, serialization, unused Datalog, query engine |
| `libparse` | 23,644 | — | [PEG](https://doi.org/10.1145/964001.964011)+[Pratt](https://doi.org/10.1145/512927.512931) VM, ECRS CST, fix-its, editor queries |
| `bc-fetch` | 7,931 | — | HTTP, JSON, JSON-RPC (LSP transport) |
| `DOIR/mizu` | 16,114 | — | Tail-call register VM, SIMD, FFI/trampolines, coroutines |
| `DOIR/core` | 76,998 | — | Embeddable waterfall DOIR, `mizu_jit.d` (5,610), `emit.d` (4,605), `lowering.d` (4,331) |
| `DOIR` | 40,782 | 76,558 | Query engine, `libparse` `.doir` parser, tower, backends, formats, `std`, LSP |
| `creek` | 66,386 | 1,221 | C23 + Creek frontend (54× more D than `creek.doir`) |
| **Total** | **280,423** | **77,779** | |

### What to Keep

- **One unified data-oriented entity store** as the source of truth across parsing, semantics, lowering, queries, and tooling.
- **Explicit staging and compile-time evaluation** (`comptime`, `std.comptime_to_runtime`, `H-Det` determinism).
- **4-layer orthogonal target separation** (architecture ISA, calling-convention ABI, OS, executable format).
- **Rule-tagged specification and conformance corpus** (`DOIR/doir.spec.md`, `DOIR/tests/conformance.py`), `H-Det` differential testing, and randomized edit simulation (`doir-simulate`).
- **Ariadne-style multi-annotation diagnostics** with actionable hints.

---

## 2. Core Architectural Changes (DOIR v1 -> DOIR v2)

### 2.1 Move Off `-betterC` D (LDC-Only)

Building the prototype in `-betterC` D imposed a heavy continuous tax:

- **~36k LOC rebuilding a stdlib/OS/threading/JSON stack** (`libfp`, `bc-threads`, `bc-fetch`) to replace Phobos and druntime.
- **Toolchain and linker workarounds:** LDC-only lock-in (`libfp/source/fp/pointer.d:29`), weak-linked manually mangled druntime hash symbols for `Nullable` (`libfp/source/fp/pointer.d:888`), dummy wrapper structs so `Nullable!size_t` compiles, inline LLVM IR for WASI TLS requiring a custom source-built LDC (`libfp/source/fp/pointer.d:913`), manual `tests/runner.d` module lists, non-`-betterC` builds for coverage, and `dub.selections.json` regeneration scripts.
- **Manual per-object cleanup + regex policing:** forbidding RAII destructors (`libfp/STYLE.md:9`) while enforcing OOM-safe rollback caused 40+ double-frees in `creek/` (`creek/roadmap.md:96`) and required a ~1,145-line regex linter duplicated across packages.

Rewriting in **Creek** removes this layer directly (see §3).

### 2.2 Collapse the 8 Execution Engines Down to 2 (Drop `libffi`; Keep Mizu as the Abstract Machine)

The prototype maintains eight overlapping evaluators/compilers:

1. Constant-folding treewalker (`DOIR/core/source/doir/core/folding.d`, 1,637 LOC).
2. Speculative `compiles` probe treewalker (`DOIR/core/source/doir/core/compiles.d`, 1,777 LOC, with a 38-field manual rollback `SandboxState`).
3. Machine-body treewalker (`DOIR/core/source/doir/core/emit.d:3145`).
4. In-emitter Mizu tiering JIT (`DOIR/core/source/doir/core/emit.d:2564`).
5. Baked-in Mizu bytecode JIT (`DOIR/core/source/doir/core/mizu_jit.d`, **5,610 LOC** — more than 2× larger than the native x64 JIT, injecting custom DOIR-only mega-instructions `doirPrimitive`/`doirVectorOp`/`doirHostHook` that bypass Mizu's own ISA).
6. Native x64 JIT (`DOIR/core/source/doir/core/jit_native.d`, 2,528 LOC — containing ~375 lines of hand-encoded x64 hex stubs despite the zero-hand-written-encoder goal).
7. Tiered comptime host wrapper (`DOIR/source/doir/comptime.d`).
8. Full AOT DOIR-source lowering and emission.

Worse, Mizu relies on tail-call dispatch without `musttail`, which **forces `-O1+` optimization into `debug` and `unittest` builds across the entire stack** (`DOIR/dub.json:57`), while dragging in `libffi` + closures + WASI trampolines.

**v2 design:**
- Drop `libffi` and v1 Mizu's code (the DOIR-only mega-instructions and the `-O1` requirement), **but keep Mizu as DOIR's abstract machine**, which was always its purpose.
  Mizu is the register machine (x0 = zero, t-registers, ra, a-registers) that the machine tier, `[M-Select]` and every backend lower onto.
  It exists twice (see `roadmap.md`):
  - **Lean Mizu** (`specification/`, Phase 0A) is the specification: a total `step`/`run` over flat little-endian memory.
    It is never on the compile path.
  - **Production Mizu** is engine #1: **one small (~2k LOC), `-O0`-safe tail-call-threaded interpreter over the Mizu ISA**, as in v1: each instruction is a handler with one fixed signature that tail-calls the next through its handler pointer.
    It gives instant Tier-0 comptime startup, WASI/ARM64/Windows portability, and the `H-Det` differential oracle.
    It is held to a speed floor of about 10–30× native, not a tree-walker's 200×+, because run-once comptime calls never tier up and some hosts (the browser, iOS) have no JIT.
- **What makes threading `-O0`-safe in v2:** a tail call is a guarantee of the language, not an optimization (`[B-Tail]`, including `tail_call_indirect` through a pointer).
  Every backend honours it at every optimization level or refuses the program; it never emits an ordinary call instead.
  Creek spells it `[[creek::musttail]]`, and the Stage-0 C11 seed emits `__attribute__((musttail))` (Clang 13+, GCC 15+).
  Wasm builds need the tail-call extension, as v1's already did.
- Pair it with **one native JIT/code generation backend**.
- Externs and the heap are Mizu `host` calls specified as events, so neither copy needs `libffi`.

### 2.3 Kill the "Waterfall `DOIRcore` Wrapped by Query `DOIR`" Inversion

Wrapping a single mutable waterfall evaluator inside a Salsa-style query engine (`DOIR/roadmap.md` Principle 10) inverted cleanly in neither direction:

- `Evaluation` (`DOIR/core/source/doir/core/evaluation.d:370`) grew into a **72-field mutable god-struct with 19+ `void*` callbacks** (`DemandHooks` expanded from 4 hooks to 12 with 3 separate contexts, plus 10 top-level hooks including `ParsePegCstHook`).
- Re-entrant scopes manually save, swap, and restore 7–38 fields (`Semantics`, `StandaloneScope`, `SandboxState`).
- **11k LOC of `Profile.full` emission** (`emission.d`, `emit.d`, `jit_native.d`, `jit_loader.d`) and `libparse` CST schemas leaked back into `DOIRcore`, duplicating `foldBuiltin` and flipping `Profile.core` to `Profile.full` internally.
- `Semantics` (`DOIR/source/doir/semantics.d:74`) wraps one mutable `Evaluation`, serializing evaluation.
- `doir.imports` went completely unused while `module_cache` disables query hooks and runs waterfall mode.
- **`T-Split` was never truly target-keyed:** `Evaluate.Key` holds only `EntityId`, so switching targets runs an O(N²) eviction closure (`evictTargetDependent`, `DOIR/source/doir/semantics.d:293`) and overwrites target-0 components in place.

**v2 design:**
- Build **one compiler core over a small, clean query/database interface** where batch/embedded mode is simply a non-tracking `Db` implementation.
- Support native `(EntityId, ComponentId, TargetId)` storage and dependency keys from day one.
- Eliminate the artificial `Profile.core` vs `Profile.full` split inside a single mutable struct.

### 2.4 Keep One Compact Lossless CST Everywhere

Rejecting a separate syntax tree for `.doir` (`DOIR/AGENTS.md:21`) ended up costing more complexity than keeping one:

- **1,658 lines of incremental AST reconciliation** (Myers LCS, LIS over order keys, hand-written chunk cutter, double-skimming) in `DOIR/source/doir/source/commits.d`.
- **Two parallel `.doir` parsers:** hand-written RD in `DOIR/core/source/doir/core/syntax/` plus a 2,618-LOC programmatic `libparse` grammar in `DOIR/source/doir/parser.d` that parses into a throwaway `Context`, lowers to `Description`s, and discards the CST (requiring `parse_diff.py` to detect drift).
- **CST mirroring across the core/full wall:** `parse.cst` copied field-for-field into `AT-Core` IDs 24..28 (`DOIR/core/source/doir/core/components/types.d:491`).
- **Split-brain LSP & re-lexing:** `.doir` documents discard their CST so formatting, hover, semantic tokens, and highlights re-lex raw text and use a second LSP name resolver, while foreign documents keep a separate per-document `cstStore` (`DOIR/source/doir/lsp/session.d:39`).

**v2 design:**
- Keep **one compact lossless CST directly in the main ECS** (see §4) shared uniformly by `.doir`, LSP, formatting, and foreign frontends.
- Write **one fast hand-written recursive-descent parser** for `.doir` directly emitting that compact CST.
- Reserve a PEG/Pratt library strictly for user-defined languages (and add it *after* the core compiler is green, rather than porting 23.6k LOC of `libparse` upfront).

### 2.5 Fix IR Foundations & Authoring Ergonomics Before Writing Large Libraries

The prototype accumulated **~76.6k LOC of `.doir`** (`format.elf_core.doir` alone is 7,631 LOC; `architecture.x86*.doir` is 9,804 LOC; `std` optimization/analysis/pass libraries total 9,148 LOC):

- **Raw A-normal-form `.doir` verbosity:** No nested expressions, no inline literals in calls, `block`/`block_result` ceremony for every `if`, separate `foo_t` + modifier lines for every function, and 3-statement attribute projections (`emit_rex` takes 25 lines; `read_u32_le` takes 27 lines; a hand-rolled `EntityId` vector in `abi.x86_64.sysv_lower.doir:120` takes 103 lines).
- **Comptime execution cost:** Running massive `.doir` passes/format writers forced 30-second comptime timeouts, a two-tier comptime JIT, and a 115-line D fast-path bypassing `lower_abi` (`DOIR/source/doir/emit.d:867`).
- **Missing IR primitives:**
  - **[RVSDG](https://doi.org/10.1145/3391902) regions** (decided: canonical IR is pure RVSDG; a CFG exists only inside the native backend) should be first-class from day one to eliminate unsafe `share_register` pinning and stack-cell loop counters (`DOIR/ir-design.md:19`).
  - **Typed `IntrinsicId` tags** on builtin/intrinsic entities instead of walking `Parent` chains to rebuild path strings and linearly scanning 229 `HostServices` + 73 `compiler` strings on every call (`DOIR/core/source/doir/core/host.d:88`).
  - **Strict Level-0 hygiene:** Never leak frontend/ABI-specific concepts (`CxxUserCtor`, `CxxNonTrivial`, `CxxMemberFunction`, `ExtendedFloat`, `Complex`, `AbiLowered`) into Level-0 `Flags` (`DOIR/reference/compiler.doir:116`).
  - **Clean CST-to-IR separation** instead of keeping parallel unresolved `Lookup*` and resolved components on the same entities.

**v2 design:**
- Keep canonical DOIR IR minimal and pure RVSDG: λ/γ/θ/φ/δ regions plus an explicit memory/IO state edge; no blocks, jumps or labels (surface `std.jump_to` is restructured away); only the x86-64 backend schedules a private CFG.
- Author passes, ELF/DWARF writers, and backend libraries in **Creek** (compiling to DOIR modules via `--emit-doir-module`) paired with an **ISLE-style declarative instruction selection/encoding DSL** (anticipated in `DOIR/roadmap.md:743`) instead of hand-writing tens of thousands of lines of raw `.doir`.

### 2.6 Design the Frontend / IR / Comptime Boundary for Real Languages (Lessons from Creek)

`creek/` (**66,386 LOC of D** vs **1,221 LOC of `creek.doir`**) bypassed `compiler.levels`, `lower_to`, and `bind_pass` completely and disabled query tracking (`engine.trackDependencies = false` at `creek/source/creek/driver.d:425`).
It exposed three missing contracts in DOIR:

1. **Entity-addressed IR builders:** `doir.core.builders` is parser-oriented (`StringId` dotted paths / `LookupCall`), forcing Creek to synthesize thousands of mangled temporary names, re-run DOIR name resolution on already-resolved symbols, splice a separate `typesBlock` into `rootBlock`, and manually stamp `LexicalPosition`s.
2. **Interactive mid-frontend comptime:** Evaluating `constexpr`, `static_assert`, and `compiles(...)` during type checking forced `creek/source/creek/comptime_eval.d` to synthesize detached `always_comptime` wrapper functions and emit dummy `std.stack.allocate` slots for every local variable in scope.
3. **First-class C ABI & object-file primitives:** Target data models (`machine.c_abi`), aggregate classification, over-alignment, static relocations, COMDAT, and DWARF belong in the core IR/backend contract from day one rather than Gaps 1–5 retrofits.

**v2 design:**
- Expose **typed handle-addressed builders** (`create_call(callee: DeclId, arguments: ValueId[])`) as a first-class API alongside the text parser.
- Expose a **native interactive comptime API** (`eval_expr(scope, expr) -> Value`, `probe_compiles(scope, block) -> bool`).

### 2.7 Make the Target / Build / Tower Graph Declarative Data

Wiring targets and towers via imperative `paste_file` and comptime calls in `DOIR/builtin.doir` forced:

- `DOIR/source/doir/tower.d` (2,241 LOC) re-implementing a parallel static name resolver over unresolved `Lookup*` ASTs plus raw disk text-scans (`hasTowerCallOutsideComments`).
- `DOIR/source/doir/build.d:2500` carrying ~400 lines of pre-paste AST mutation (`pruneUnusedBuiltinTargets`) to delete unused backends out of `builtin.doir` before evaluation.
- `DOIR/source/doir/capi.d:480` maintaining twin `baseBuild`/`customBuild` pairs switched by raw substring checks (`"compiler.levels."`).

**v2 design:**
- Make targets and levels **lazy, on-demand imported modules** (never eagerly pasted into a prelude and pruned back out).
- Represent build topology and tower edges as **declarative data** inside the store rather than reverse-engineering them from half-parsed ASTs.

### 2.8 Locked-In Language, Nomenclature, Verifier & Tooling Contracts

Synthesizing the 26-pass whole-stack audit (`DOIRprototype`) and design review into DOIR v2's permanent surface contracts:

- **3-Tier Extension & Nomenclature Family (Zero `"DOIR+"` / `".doirp"`):**
  - **`.doir`** = **DOIR** (human-authored surface language; grammar `doir.peg`, embedded `language "doir"`, LSP ID `doir`, bootstrap frontend `frontends/doir_surface.ir.doir`).
  - **`.ir.doir`** = **DOIR IR** (canonical minimal RVSDG IR; grammar `doir_ir.peg`, embedded `language "doir-ir"`, LSP ID `doir-ir`).
  - **`.bin.doir`** = serialized binary module (POD+handle ECS reflection, zero `.meta` / `HeaderCachePayload` sidecars).
  - Extension dispatch uses **longest-suffix matching** with reserved core suffixes (`.bin.doir` > `.ir.doir` > `.doir`) and collision-free cache keys.
- **Expression-Oriented Language & Clean Core Axioms:**
  - **As much of DOIR as possible is a value-returning expression:** blocks (`{ ... }`), `std.if`, every DOIR loop (`B-Loop`: `void`, comptime `array(τ, n)`, fail-fast leak-free `std.collect_*`), `std.jump_table`, and modifiers.
  - **Nominal declared aggregates** (`S : type = { ... }`) + O(1) structural canonical constructors (`pointer`, `array`, `vector`, `function`); decouple `void` from `Shape.aggregate`; unified ZST code generation.
  - Keep `F-Default`, `F-Pack`, `D-Assert`, `deduced type`, CFG-aware `V-Move`, and `INT_MIN / -1 = N-Wrap`; **drop `FP-Bind` and `<"f":L:C>` `SourceInfo` syntax**; keep overload sets in DOIR, simplified (every function is a one-element set; `std.functions.add_overload(f, g)` is the only operation; superseded 2026-12-20, see `00_Philosophy` tenet 3) (frontends attach ECRS `core.location` directly; textual `.ir.doir` uses `std.meta.set_location`).
  - Replace `.ir.doir` `inline`/`flatten` keywords with `std.calls.{inline,flatten}(c)` (keeping `inline`/`flatten` sugar in surface `.doir`); keep `WF-ToRuntime` strict in `.ir.doir` (surface `.doir` auto-materializes pure scalar comptime values into explicit `comptime_to_runtime` calls) + first-class `comptime` parameter qualifier.
  - Scoped **per-type `I-Extern` fallback** so architecture libraries override hardware-supported types and delegate unsupported SIMD/wide types cleanly to `std.emulated`.
  - Unify core runtime/comptime string and format byte-buffers on **`fp.pointer` / `fp.string` / `fp.dynarray`** (zero `compiler.buffer` or `compiler.retype_string` host builtins; higher-level string helpers stay opt-in).
- **Specification-First Literate Lean 4 Core Specification (`specification/`, Phase 0A) & Phase 16 Verifier (`T-Legal`) from Week 1:**
  - Write DOIR v2's specification **first** as a **Literate Lean 4 specification (`specification/*.lean`)** BEFORE implementing Phase 0.5/1/2 — never pulling across `DOIRprototype`'s flimsy, contradictory 2,540-line prose specification.
  - Every `.lean` specification module (`Philosophy.lean`, `Schema.lean`, `Typing.lean`, `Semantics.lean`, `Borrow.lean`) embeds rich human-readable explanations inside structured Lean 4 `/-! ... -/` and `/-- ... -/` docstrings (preserving and elevating the philosophy, ASCII architecture diagrams, syntax & declaration forms, worked `.doir`/`.ir.doir` examples, corner-case rationale, and accept/reject examples from `DOIR/doir.spec.md` and `minimal-core-specification.md`) directly paired with executable Lean 4 judgments and operational semantics.
  - A thin doc renderer (`tools/render_specification.py` or Lean Verso) automatically generates the clean human-readable Core Specification (`specification/doir.specification.md`) directly from `specification/*.lean` (paired with an auto-generated `std` Reference), while `lake exe emit-schema` generates DOIR2's Creek `enum InstOp` / opcode tables / `.bin.doir` codec from `specification/Schema.lean`.
  - Build the unified IR verifier (zero invariant gaps) and full post-lowering **`T-Legal`** (`L-Erase` read barrier + lower-level signature legality) into DOIR v2 from week 1 directly against `specification/Typing.lean` and the 100%-tag Phase 16 conformance corpus.
- **Source-Based Coverage Substrate (Zero Core Bloat):**
  - `end_line`/`end_column` on `core.location` + `OriginMap`, complete `region_role` stamping (`ifElse`, `loopBody`, `loopStep`), uniform `.fini_array`/`atexit`/interpreter exit flush, and generic `--inject-pass` / `bind_pass` enabling 100% pure-DOIR `std/coverage.doir`.
- **Pure-DOIR Borrow Checker (`std/borrow`) & Creek Integration (Borrow-Checked from Line 1):**
  - **Architecture:** Implemented as a pure-DOIR `bind_pass` library (`std/borrow`, ~2.0k–2.5k production source lines of code (SLOC), zero borrow-checker policy in DOIR core) using Rust-lite [Polonius](https://github.com/rust-lang/polonius)/[NLL](https://rust-lang.github.io/rfcs/2094-nll.html) + elision-first over POD ECRS attributes (`BorrowKind`, `OriginId`, `OutlivesEdge`, `PlaceLoan`, `UnsafeRegion`), automatically stamping proven `NoAlias`/`AliasScope` facts for `-O2` optimizers.
  - **Creek Surface (pure C23 `[[creek::...]]` attributes — zero new keywords/lexer conflicts):** `[[creek::borrow_checked]]` on functions, namespaces, modules, **and individual pointers/slices** (`T * [[creek::borrow_checked]]` / `creek::Borrow(T)`); inside checked scopes `const T *`/`const T[]` = shared borrow and `T *`/`T[]` = exclusive mutable borrow; optional `[[creek::lifetime(a)]]` / `[[creek::borrow_checked(a)]]` for multi-input disambiguation or borrowed structs; `[[creek::raw]]` (`creek::RawPtr(T)`) + `[[creek::unsafe]] { ... }` escape hatch.
  - **Law 2, linear types + `defer`:** `[[creek::must_consume]]` is Creek's spelling of a DOIR linear type, not a rule of `std/borrow` (decided 2026-12-22, [roadmap.md](roadmap.md) Phase 0.5).
    Its resources (`Arena`, `ArenaScope`, `Ecs`, `File`) must be explicitly consumed on every CFG exit path (via visible `defer`/`error defer`/move/`return`), proving zero leaks, zero double-frees, and zero use-after-`defer`-free with zero hidden destructors.
  - **Arena & ECS Ergonomics:** `Arena::alloc` uses monotonic-append shared borrows (`const Arena * [[creek::lifetime(a)]]`, tiny `[[creek::unsafe]]` bump inside `base/arena.ck`) so live allocations coexist while `arena->destroy()` (move) & `arena->reset()` (exclusive `Arena *`) statically reject dangling refs; `ArenaScope` pins scratch lifetimes to `defer scope->end()`; ECS v2 uses POD value-copy (`ecs->copy`) + disjoint per-storage `ecs->storage(C)` views.
  - **Bootstrap Sequence:** Build `std/borrow.doir` + Creek attribute wiring in `DOIRprototype` first (Phase 0.5) so Stage-0 `bin/creek --target=c11` statically borrow-checks `/home/j/Dev/DOIR2/` from Line 1 of Phase 1, then port `std/borrow` onto DOIR v2's RVSDG IR in Phase 3 and wire into Creek v2 in Phase 4.
- **Formal Verification Track (Specification-First Lean 4 + [CompCert](https://doi.org/10.1145/1538788.1538814) Validator + [Alive2](https://doi.org/10.1145/3453483.3454030) + VeriISLE — Zero Runtime SLOC Bloat):**
  - **Specification-First Executable Semantics & Borrow Proof (`specification/`, Lean 4, Phase 0A, ~3k–3.5k lines):** `specification/Semantics.lean` (`lake exe doir-reference`) defines small-step operational semantics of DOIR v2's small frozen RVSDG core (~40–50 operations: memory provenance, `NoAlias`/atomics, `N-Wrap` `INT_MIN / -1`, deterministic traps, float rounding/NaNs, `H-Det`), never mirroring volatile frontend/LSP/ECS internals; `tools/borrow` (`borrow-reference`, outside the specification) mechanizes Polonius/NLL + linear / `defer` memory safety, leak-freedom, and `NoAlias` soundness against `specification/Semantics.lean` (outside audited `[[creek::unsafe]]` blocks) and diffs against `std/borrow` from Phase 0.5 onward.
  - **VeriISLE-Style SMT Rule & Encoder Verification (`verify/isle_verify/`, Phase 3):** Parses the exact `.isle` files compiled into `bin/doir` and verifies every x86-64 lowering rule and byte-encoding round-trip (`decode_x86_64(encode(inst)) == semantics(inst)`) in Z3/Bitwuzla against Sail x86-64 semantics.
  - **Alive2-Style SMT Translation Validation (`verify/doir_tv/`, `--verify-smt`, Phase 3):** Parses the exact `std/aegraph` rewrite files and validates actual pre/post `.bin.doir` IR emitted by `bin/doir` (`IR_before ⊑ IR_after`) across `std/optimize` and `abi.x86_64.sysv_lower`.
  - **CompCert-Style Verified Regalloc Validator (`verify/regalloc_check/`, Phase 3, ~500 lines, proved & compiled from Lean 4):** Symbolically checks register/spill/parallel-move/callee-saved/SysV ABI equivalence across every CFG edge by compiling directly from Lean 4 to native/C and running on DOIR2's actual pre/post-register allocation `.bin.doir` dumps (zero manual Creek port to drift).
  - **4 DOIR2 ↔ Lean 4 Anti-Drift Guarantees:** (1) **Single-source code generation** — `specification/Schema.lean` generates both Creek `enum InstOp`/tables/`.bin.doir` codec AND Lean 4's decoder (`specification/*.lean` also renders `specification/doir.specification.md`), while `isle_verify`/`doir-tv` parse the exact compiler `.isle`/`std/aegraph` files; (2) **Validate real compiler outputs & run Lean's actual checkers** — `doir-tv` and the Lean-compiled register-allocation validator consume DOIR2's actual `.bin.doir` dumps, and `lake exe borrow-reference` diffs against `std/borrow`; (3) **3-way executable lockstep on every commit** — Phase 16 corpus + DOIR-smith fuzzer assert identical return values, memory traces, and traps across `specification/Semantics.lean` == Lean Mizu == Engine #1 production Mizu == Engine #2 x86-64 JIT & AOT ELF; (4) **Same monorepo, hard CI gate, frozen core** — `specification/` and `verify/` live in `/home/j/Dev/DOIR2/` with atomic commits, failing CI on any `sorry`, stale `ir_schema`/`doir.specification.md` diff, failing `lake build`, or failing SMT/differential check.
  - **Verified Bootstrap & Frontend Boundary:** Diverse Double-Compiling (`clang` vs `gcc` compiling Stage-0 C11 seed → bit-for-bit `Stage-2 == Stage-3` with `std/borrow` + `T-Legal` + `doir-tv` + Lean-compiled register-allocation validator active on DOIR2 compiling itself), paired with Csmith/YARPGen/DOIR-smith differential fuzzing on Creek v2 against Clang/GCC.
- **Shared ECRS Creek + DOIR LSP & `<= 100k` Prod-SLOC Target:**
  - Serve `.doir`, `.ir.doir`, `.ck`, `.hk`, `.c`, and `.h` from **one generic ECRS + lossless-CST LSP + zero-TLS JSON-RPC** (`~4.5k–5.3k` production SLOC total, with Creek contributing only ~500–800 SLOC of type/macro/formatting hooks).
  - Keep a small interactive UTF-8 terminal line editor (`io.reader` pattern) in `base` for future `doir`/`creek` REPLs.
  - Enforce a **<= 100k production-SLOC ceiling** (complete x86-64 Linux Creek stack + borrow checker + LSP, counting the Lean specification and proofs, excluding docs and tests; projected **~65.5k–78.5k production SLOC**) via a ratcheting `sloc_budget.py` CI gate.

---

## 3. Writing DOIR v2 in Creek: Bootstrap, Memory, and Dogfooding Plan

### 3.1 What Creek 1.0 Solves Immediately

Creek 1.0 already provides the language features `-betterC` D lacked:

- **Tagged sum types + exhaustive `=>` `switch`** (`enum union`, `enum struct`).
- **First-class `creek::Option(T)` / `Result(T, E)` + `or` / `error defer`** (clean error and OOM propagation without `Nullable` linker hacks).
- **Zero-cost strongly typed IDs via `creek::Distinct(uint32_t)`** (`NodeId`, `DeclId`, `TypeId`, `BlockId`, `InstId`, `QueryId`).
- **`constexpr type` generics + `constexpr for` reflection (`creek::fields`)** for compile-time-checked hashing, equality, ECS registration, and binary serialization without mixins or regex linters.
- **Direct C23 `#include`, `T[]` slices, and built-in `unittest` (`creek test`)**, removing the ~36k LOC `libfp`/`bc-threads`/`bc-fetch` layer and manual test runners.
- **Ergonomic authoring language for DOIR libraries:** Creek's `--emit-doir-module` and `doir::` passthrough let passes, format writers, and backend libraries be written in Creek rather than raw `.doir` or a separate `doirp` language.

### 3.2 Memory Management: Arena-First, Never Port `libfp`'s Per-Object `free()`

Creek's Law 2 (*no hidden execution*, no RAII destructors, no borrow checker) means per-object manual `free()` + OOM rollback will recreate the double-free bugs seen in D (`creek/roadmap.md:96`).

- **Design around coarse Arenas backed by `creek::Allocator`:** one arena for the persistent store, one per parse/CST, and scratch arenas per query/lowering/register allocation pass (`defer arena->destroy();`).
- **Start with a tiny ~1.5k–2.5k LOC `base` library in Creek** (since Creek 1.0 deferred `Vec`/`HashMap` to 1.1 in `creek/roadmap.md:88,117`): `Arena`, `Vec(T)`, `PagedVec(T)`, `Map(K, V)`, `Interner`, `BitSet`, `StringBuilder`, and a minimal Ariadne diagnostic renderer — not a 22k LOC `libfp` port.

### 3.3 Bootstrap Strategy: Use Creek's `targets.c11` as the Stage-0 Seed

Creek 1.0 does not yet ship an optimizing middle-end wired by default, `-fsanitize=...`, `creek lsp`/`creek fmt`, or native ARM64/Win64/WASM backends (`creek/roadmap.md:116-117`), **but it does support `targets.c11`** (`creek/roadmap.md:110,115`).

1. **Stage-0 dev & testing path:** Compile DOIR v2 with current `bin/creek` via **`targets.c11` -> `clang -O2 -g -fsanitize=address,undefined`** (while also keeping direct native `bin/creek` builds in CI for dogfooding).
   This immediately provides real `-O2` performance, ASan/UBSan/LSan memory safety, full `-g` debugging, and cross-platform portability.
2. **Clean retirement of D/LDC:** Once DOIR v2 passes the conformance suite and hosts Creek, the emitted C11 acts as a **zero-D bootstrap seed** so the entire 280k LOC D prototype can be retired cleanly.
3. **Day-0 smoke gate:** Before writing compiler modules, verify the target Creek subset (`enum union`, `creek::Distinct`, `constexpr type Vec(T)`/`Map(K, V)`, `creek::Allocator`, `error defer`, multi-file `.ck` modules) through *both* native `bin/creek` and `targets.c11 -> clang -Wall -Werror -fsanitize=address,undefined`.

### 3.4 Dogfooding Discipline & Keeping DOIR Language-Agnostic

- **Stay in a boring, fast-compiling subset of Creek 1.0** during Stage 0 (structs, `enum struct`, `enum union`, `=>` `switch`, slices, `or`/`defer`, `Distinct`, shallow `constexpr type` containers); avoid deep `constexpr` metaprogramming in hot compile paths until DOIR v2 itself compiles it.
- **Keep a clean C ABI (`doir.h`) from week 1** so the existing `tests/conformance.py`, `tests/hdet_diff.py`, and `tests/native_run.py` suites drive DOIR v2 directly as an executable oracle.
- **Resist Creek-into-DOIR leakage:** Writing DOIR v2 in Creek makes it tempting to bake Creek/C++ concepts into Level-0 core flags; keep DOIR v2's core IR strictly language-agnostic.

---

## 4. Maintaining One Monolithic ECS: Why the CST Hurt in `libECRS` & The 7 ECS v2 Changes

A compact lossless CST **can** live as entities in a single ECS — `libparse` already mostly did this (`libparse/source/parse/cst.d:29-98`).
The bottleneck was not "ECS vs. CST" in principle, but **`libECRS`'s specific internal layout**.

### 4.1 Why `libECRS` Blew Up on Large CSTs

On a 1M-line file (~42 MB, ~11M tokens, ~1–2M structural CST nodes):

1. **Per-entity `IndexList` (`libECRS/source/ecrs/storage.d:28-33`):** Every entity owns a separate heap-allocated `DynamicArray!uint` sized to `highestComponentIdOnEntity + 1`.
   With ~208 component types across the stack, attaching *any* component registered at ID 180+ forces a **720+ byte allocation + malloc overhead** on that entity just for its index table.
   This forced component pre-registration hacks (`DOIR/source/doir/source/files.d:78`) and kept leaf tokens out of the ECS in `DocumentTokens` (`16 B/token`, 0 mallocs) rather than `CstStorageMode.expanded` (`80–800+ B/token`, 11M mallocs).
2. **Per-node heap `Children` arrays (`libparse/source/parse/cst.d:96-98`):** `Relates;` allocates a separate heap `DynamicArray!EntityId` for every internal CST node (a second `malloc` per node).
3. **Absolute byte offsets (`libparse/source/parse/cst.d:68,84`):** Storing absolute `startByte` on every node/token cascades updates across the whole file on edits near line 1.
4. **Ephemeral throwaway `Context` + mirroring:** `DOIR/source/doir/parser.d:143` parsed into a throwaway `Context` and discarded it, while foreign frontends mirrored CST nodes into duplicate `AT-Core` components 24..28.

### 4.2 The 7 Changes for ECS v2 (in Creek)

1. **Replace per-entity `IndexList` with a Paged Sparse-Set ECS (EnTT-style):**
   - Each component storage owns a lazily allocated paged sparse table (`sparse[entity >> 12]` -> 4096-entry page of `uint32_t` dense indices, allocated only when a page contains an entity with that component) plus a pointer-stable `PagedVec(T)` dense array and `PagedVec(EntityId)` owner array.
   - **Zero per-entity allocation:** an entity is just a `uint32_t`.
   - Component registration order no longer matters: 300 registered component types cost **0 bytes** on entities that do not carry them.
   - Adding/removing analysis components across passes (`+TypeOf`, `+Comptime`, `+VirtualReg`, `+PhysicalReg`, `+CodeSpan`, `+UserAttr`) stays O(1) with **no archetype moves or archetype explosion**.
   - A 1M-node CST allocated in contiguous entity IDs pays 4 bytes/node per component it actually holds (~244 pages, 0 per-entity mallocs) and 0 bytes across all other storages.

2. **Replace per-node `DynamicArray` `Children` with intrusive tree links or pool spans:**
   - For mutable trees (CSTs, AST blocks, scopes): use one fixed 20-byte POD component `TreeLinks { parent, first_child, last_child, prev_sibling, next_sibling }` (**0 mallocs**, O(1) insert/remove/splice).
   - For flat lists (call arguments, parameter lists, token slices): store an 8-byte `SliceRef { uint32_t offset, len; }` into an ECS-owned arena/slab.
   - Each CST node entity drops to ~48 bytes total with **0 per-node mallocs**.

3. **Store relative widths (`byte_len`), not absolute byte offsets:**
   - Keep `uint32_t byte_len` on CST nodes/tokens and derive absolute byte/line/col on demand via a per-file rope or subtree-width summary tree.
   - Editing line 1 touches **zero** components on unchanged subtrees, eliminating Myers LCS reconciliation.

4. **Drop in-session global `E-Remap` (and `Relates` / `MEM-Escape` contortions):**
   - Never renumber live `EntityId`s during a session (paged sparse-sets tolerate holes cheaply, and empty pages/freelists recycle at coarse boundaries).
   - Remap entity IDs **only at binary serialization boundaries** (`.bin.doir`), using Creek's `constexpr for` reflection over `creek::fields(T)` to locate every `EntityId` field automatically — zero `Relates` mixins, zero offset-0 constraints, and holding `EntityId`s in comptime `Vec(EntityId)` becomes completely sound.

5. **Enforce strictly POD + ECS-owned handle components:**
   - Components hold only scalars, `EntityId`s, and handles (`StringId`, `BlobId`, `SliceRef`) into ECS-owned arenas/interners — never raw heap pointers or owned `DynamicArray`s.
   - Gives **zero component destructors** (O(1) store/storage clear, zero rollback double-frees) and **automatic generic hashing, equality, debug printing, and portable little-endian binary serialization** via Creek `constexpr` reflection for 100% of compiler state (eliminating `.meta` sidecars and manual binary codecs).

6. **Build component-granularity revisions and native target partitioning into the ECS core:**
   - Track `uint32_t changed_at` per `(ComponentStorage, denseSlot)` and record `(EntityId, ComponentId, TargetId)` reads directly inside `ecs.get(...)` when a query is active — so editing `SourceSpan` or `CodeSpan` never invalidates queries that only read `TypeOf`.
   - Support **target-partitioned storages** (`ecs.get_for(TypeOf, entity, target_id)`) natively, eliminating `evictTargetDependent`'s O(N²) eviction loop.
   - Enforce read-vs-write access through `const` (`const T *get(...)` vs `void set(...)` / `T *mut(...)`), eliminating `ECRS-Write` linting.

7. **Drop transaction journaling and Datalog from the ECS core; add thin typed handles:**
   - Remove the hot transaction journal (which consumed 25% of peak RAM / 330+ MB on the 1M-line benchmark in `DOIR/roadmap.md:224`) and use a lightweight arena-backed read-through `ScratchOverlay` for speculative probes (`compiles(...)`).
   - Remove unused Datalog (140 KB / 0 runtime callers) from core ECS types; if needed later, layer it externally over component storages.
   - Wrap `EntityId` with `creek::Distinct(uint32_t)` handles (`NodeId`, `DeclId`, `TypeId`, `BlockId`, `InstId`, `QueryId` with an explicit `.entity()` escape hatch) for compile-time safety without breaking single-store uniformity.

---

## 5. DOIR v2 Target Blueprint Summary

| Layer | v1 Prototype (`DOIRprototype`) | v2 Clean-Slate Target (in Creek) |
| --- | --- | --- |
| **Host Language & Base** | `-betterC` D (LDC-only) + 36k LOC `libfp`/`bc-threads`/`bc-fetch` | Creek 1.0 (`targets.c11` + `clang -O2 -fsanitize=address,undefined` Stage-0 seed) + ~2k LOC arena-first `base` |
| **Entity Store** | 17.9k LOC `libECRS` (per-entity `IndexList`, `Relates`/`E-Remap`, journal, unused Datalog) | ~2–3k LOC Paged Sparse-Set ECS in Creek (`TreeLinks`, POD+handle components, `(Entity, Component, Target)` revisions, reflection serialization, `ScratchOverlay`) |
| **Syntax / CST** | 2 `.doir` parsers + 1,658-LOC LCS commits + throwaway CST + `AT-Core` mirroring | 1 hand-written RD `.doir` parser -> 1 width-relative compact lossless CST in the main ECS (PEG library later for foreign languages) |
| **Query & Evaluation** | Mutable 72-field waterfall `Evaluation` wrapped via 19+ `void*` hooks; O(N²) `T-Split` eviction | One compiler core over a clean query `Db` interface with native `(Entity, Component, Target)` tracking |
| **IR & Frontend API** | Stringly-typed `Lookup*` builders, 229+ string-matched hooks, `share_register` pinning, C++ flags in Level 0 | RVSDG regions with an explicit state edge, typed `IntrinsicId`s, handle-addressed builders, interactive `eval_expr`/`probe_compiles`, strictly language-agnostic Level 0 |
| **Execution Engines** | 8 overlapping engines (3 treewalkers + 2 Mizu JITs + hand-stubbed x64 JIT + tiered + AOT) + `libffi` + `-O1` debug builds | 2 engines: production Mizu, a ~2k LOC `-O0`-safe interpreter over the Mizu ISA (Tier-0 + portable + `H-Det`), kept in lockstep with Lean Mizu (`roadmap.md`) + 1 native JIT/code generation pipeline |
| **Libraries & Backends** | ~76.6k LOC raw A-normal-form `.doir` + `builtin.doir` AST pruning + `tower.d` text scans | Lazy on-demand target modules authored in Creek (`--emit-doir-module`) + declarative ISLE-style instruction selection/encoding DSL + declarative tower data |

---

## 6. Roadmap

The build plan, including the verification track (certified DOIR as the end goal) and how Lean Mizu and production Mizu are kept in sync, is [`roadmap.md`](roadmap.md).
