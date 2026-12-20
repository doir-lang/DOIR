# DOIR v2 Roadmap (DOIR v2 & Creek v2 Master Execution Plan)

This is DOIR v2's canonical roadmap.
It began as the execution plan drafted in Antigravity and moved here on 2026-12-19; decisions made since then are folded in.
`doir-v2-notes.md` records why v2 is built this way, and the v1 prototype's `DOIRprototype/DOIR/roadmap.md` covers v1 only.

This plan unifies [doir-v2-notes.md](doir-v2-notes.md), [minimal-core-specification.md](minimal-core-specification.md), [subtractive_blueprint.md](file:///home/j/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/a6422871-1738-40de-8767-fd4e66a79d27/subtractive_blueprint.md), [defect_catalog.md](file:///home/j/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/a6422871-1738-40de-8767-fd4e66a79d27/defect_catalog.md), [Coverage Checker Design for DOIR](t3-thread://v2/89819a37-4f79-4f5e-b9d7-91c7b286395e/e0847906-881b-4119-9015-3306357a8bbe), [Library Lines of Code Counts](t3-thread://v2/89819a37-4f79-4f5e-b9d7-91c7b286395e/f72d9499-c5c6-458e-91a2-9e86730aa0ea), and Phase 16 of [DOIR/roadmap.md](file:///home/j/Dev/DOIRprototype/DOIR/roadmap.md#L681-L689) into a clean execution roadmap staged in **`/home/j/Dev/DOIR2/`**.

> [!IMPORTANT]
> **Why This Beats Refactoring 280k lines of code (LOC) of D:** Bootstrapping DOIR v2 via Stage-0 `bin/creek` + `targets.c11 -> clang -O2 -g -fsanitize=address,undefined` ([doir-v2-notes.md §3.3](doir-v2-notes.md)) bypasses `DOIRprototype`'s native x86-64/ELF/Mizu/D bugs, provides instant ASan/UBSan + `-O2` + `-g`, produces a zero-D C11 bootstrap seed, and avoids spending weeks refactoring 280k LOC of `-betterC` D we are retiring.
> `DOIRprototype` is kept **strictly minimal**: (1) pass the Day-0 `targets.c11` smoke gate, and (2) keep its conformance corpus frozen as a reference (v1 `roadmap.md` Phase 16).
> The oracle is the Lean specification: `lake exe doir-reference` runs every program and `doir-reference --emit-examples` writes v2's corpus keyed by rule tag.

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
| **Syntax & Core IR Axioms** | 1 fast RD parser emitting compact width-relative lossless CST directly into ECS v2 (PEG/Pratt + `parse.codegen` added in Phase 4 for Creek & foreign `I-Language` frontends). **Canonical RVSDG IR (λ/γ/θ/φ/δ regions plus an explicit state edge)**, typed `IntrinsicId`s, handle-addressed `IrBuilder`, interactive `eval_expr`/`probe_compiles`, strictly language-agnostic Level-0 flags, declarative on-demand targets & tower graph. **As much of DOIR as possible is a value-returning expression** (blocks, `std.if`, value-returning `B-Loop` `void`/comptime `array(τ, n)`/fail-fast leak-free `std.collect_*`, `std.jump_table`, modifiers); nominal aggregates + structural constructors; keep `F-Default`/`F-Pack`/`D-Assert`/`deduced type`/CFG `V-Move`/`INT_MIN / -1 = N-Wrap`; drop `FP-Bind`/`TF-Overload`; no `<"f":L:C>` in `.ir.doir` (ECRS `core.location` + `compiler.meta.set_location`), kept as surface `.doir` sugar (`[S-Location]`); `compiler.calls.{inline,flatten}(c)` in `.ir.doir` (sugar in `.doir`); strict `WF-ToRuntime` in `.ir.doir` (scalar auto-materialization in `.doir`) + core `comptime` param qualifier; scoped per-type `I-Extern` fallback. |
| **Execution Engines (2 total)** | **Drop `libffi`; keep Mizu as DOIR's abstract machine:** (1) production Mizu, one ~2k-SLOC `-O0`-safe tail-call-threaded interpreter over the Mizu ISA (Tier-0 instant startup, WASI/cross-platform portability, `H-Det` differential oracle), specified by Lean Mizu and kept in sync with it (§4.2); threading is `-O0`-safe because `[B-Tail]` guarantees tail calls, including `tail_call_indirect`, + (2) One native x86-64 JIT & AOT code generation pipeline. |
| **Specification, Verifier, Borrow Checker & Coverage** | **Specification-First Literate Lean 4 (`specification/`, Phase 0A):** One literate Lean 4 specification carrying rich human-readable prose, diagrams, rationale, and worked examples (`/-! ... -/` & `/-- ... -/`) paired directly with executable typing (`WF-*`, `T-Legal`), operational semantics, `std/borrow` semantics, and single-source `ir_schema` — auto-rendering `specification/doir.specification.md` (zero flimsy prose drift) + auto-generated `std` Reference. Unified IR verifier (0 invariant gaps) + full post-lowering **`T-Legal`** (`L-Erase` read barrier + lower-level signatures) from week 1. **Pure-DOIR `std/borrow` `bind_pass`** (~2.0k–2.5k SLOC, zero policy in DOIR core): Rust-lite Polonius/NLL + elision-first, linear `[[creek::must_consume]]` + `defer`-aware zero-leak/zero-UAF checks, monotonic-append `Arena`/`ArenaScope`, automatic `NoAlias`/`AliasScope` stamping, pure C23 `[[creek::...]]` attributes (function/namespace/module/pointer/slice). §5 coverage substrate + pure-DOIR `std/coverage.doir`. |
| **Libraries, Creek v2 & Shared LSP** | Author passes, ELF/DWARF writers, and backends in **Creek** (`--emit-doir-module`) / surface `.doir` + declarative ISLE-style instruction selection/encoding DSL (`fp.dynarray(std.u8)` byte writer — zero `compiler.buffer`). Clean-sheet **Creek v2** in Creek (single-pass lowering, `parse.codegen` typed CST, `TargetDataModel`, per-entity ECRS headers). **One shared generic ECRS + CST LSP** + zero-TLS JSON-RPC (`~4.5k–5.3k` SLOC) serving `.doir`, `.ir.doir`, `.ck`, `.hk`, `.c`, `.h`. |

---

## 1. Execution Dependency Flow

```mermaid
flowchart TD
    P0A["Phase 0A (DOIR2 — Specification-First, Zero Prototype Edits!): Literate Lean 4 Core Specification (specification/*.lean w/ full prose/diagrams + ir_schema code generation + executable semantics/typing/borrow + rendered doir.specification.md)"] --> P05
    P0A --> P1
    P0B["Phase 0B (DOIRprototype): Day-0 targets.c11 + ASan/UBSan smoke gate & Phase 16 oracle prep"] --> P05
    P05["Phase 0.5 (DOIRprototype): Build std/borrow.doir Polonius bind_pass (diff-tested vs specification/DoirSpecification/14_Borrow.lean) + wire [[creek::borrow_checked]]/lifetime/must_consume/unsafe into Stage-0 creek"] --> P1
    P1["Phase 1 (DOIR2 — Borrow-Checked from Line 1!): Arena/ArenaScope base (~2.5k) + Paged Sparse-Set ECS v2 (~3k, AT-Core & .bin.doir from specification/DoirSpecification/08_Schema.lean) + C99 doir.h"] --> P2
    P2["Phase 2 (DOIR2): Lossless CST + RD .ir.doir/.doir parser + RVSDG IR (generated from specification/DoirSpecification/08_Schema.lean) + Query Db + Verifier/T-Legal + production Mizu (lockstep vs specification/DoirSpecification/10_Semantics.lean)"] --> P3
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
  2. **`specification/DoirSpecification/08_Schema.lean` (Single-Source `ir_schema` + Codegen):** Frozen core IR schema (~40–50 canonical RVSDG operations, `AT-Core` pinned attribute IDs, `.bin.doir` portable wire layout) + **`lake exe emit-schema`** generating DOIR2's Creek `enum InstOp` / opcode tables / `.bin.doir` codec AND Lean's own `.bin.doir` decoder from one source (zero drift by construction).
  3. **`specification/DoirSpecification/09_Typing.lean` (Well-Formedness & `T-Legal`):** Nominal aggregates + structural constructors (`D5`), `F-Default`/`F-Pack`/`D-Assert`/`deduced type` (dropping `FP-Bind`/`TF-Overload`; `<"f":L:C>` only as surface `.doir` sugar, `[S-Location]`), strict `WF-ToRuntime` + `comptime` param qualifier, per-type `I-Extern` fallback, unified IR verifier invariants (`WF-*`), and full post-lowering **`T-Legal`** (`L-Erase` read barrier + lower-level signatures).
  4. **`specification/DoirSpecification/10_Semantics.lean` (Executable Operational Semantics — `lake exe doir-reference`):** Executable small-step operational semantics of DOIR v2's RVSDG IR (value-returning `B-Loop` / `std.if` / `std.jump_table` / blocks, CFG-aware `V-Move`, `N-Wrap` `INT_MIN / -1`, memory provenance, `NoAlias`/atomics, deterministic traps, IEEE-754 float rounding/NaNs, `H-Det`), runnable directly on `.bin.doir` modules.
  5. **`specification/DoirSpecification/14_Borrow.lean` (Executable Borrow Checker Specification & Soundness Model — `lake exe borrow-reference`):** Formal specification, executable Polonius/NLL + linear `[[creek::must_consume]]` / `defer` reference checker, monotonic-append `Arena` / `ArenaScope` model, `[[creek::unsafe]]` boundary, and memory-safety / leak-freedom / `NoAlias` soundness theorems against `specification/DoirSpecification/10_Semantics.lean`.
  6. **`lake exe render-specification` → `specification/doir.specification.md`:** Automatically renders `specification/*.lean` literate prose + rule definitions into the clean human-readable Core Specification (`specification/doir.specification.md`) so the prose specification can **never** drift from the Lean semantics or compiler.
- **Gate:** `lake build` passes with **zero `sorry`**, `lake exe emit-schema` and `render-specification` are clean/deterministic with zero diffs, and self-tests on `doir-reference` and `borrow-reference` pass on core positive/negative rule cases.
- **Status (2026-12-19):** the modules are numbered in reading order (`00_Philosophy` … `14_Borrow`) and include the surface language (`03_Surface`) and the machine tier (`11_Machine`), whose `[M-Select]` output runs in lockstep with the graph semantics.
  `lake exe specification-gate` and `lake exe grammar-check` pass (Lean executables; v2 has no shell scripts).
  `[B-Tail]` guarantees tail calls at every optimization level, including `tail_call_indirect` through a pointer.
  **Remaining:**
  - **Lean Mizu** (`specification/DoirSpecification/12_Mizu.lean`), DOIR's abstract machine: the v1 register layout (x0 = zero, t0–t19, ra, a0 and up), flat little-endian memory with a downward stack and the `[OS-Heap]` heap, a total `step`/`run`, and a backend from the machine tier run in lockstep against `Doir.run` on every program.
  - Freeze the core opcode set.
  - Write the end-goal theorem's **statement** (§4.1) into the specification as a definition with no proof yet, so later designs are checked against it.
  - Write new specification code as total functions (fuel, no `partial`) wherever it is cheap; this continues through every phase.

### Phase 0B — Minimal `DOIRprototype` Pre-Flight (Smoke Gate + Oracle Prep)
- **Strict boundary:** Wait until concurrent edits in `DOIRprototype` are checkpointed; do **NOT** do large D refactors on `DOIRprototype` (`libfp`, `libECRS`, `DOIRcore`, `creek`).
  Only unblock the Stage-0 C11 seed and the Phase 16 conformance oracle:
  1. **Day-0 `targets.c11` Smoke Gate ([doir-v2-notes.md §3.3](doir-v2-notes.md)):** Compile a representative Creek 1.0 stress test (`enum union`, `enum struct`, exhaustive `=>` `switch`, `creek::Distinct`, `constexpr type` `Vec(T)`/`PagedVec(T)`/`Map(K, V)`, `constexpr for` `creek::fields`, `creek::Allocator`, `or`/`error defer`, multi-file `.ck` modules, C `#include`) through **both** `bin/creek --target=c11 -> clang -O2 -g -Wall -Werror -fsanitize=address,undefined` and native `bin/creek`.
     Fix **only** the `format.c*.doir` / `creek/` P0/P1 defects from [defect_catalog.md](file:///home/j/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/a6422871-1738-40de-8767-fd4e66a79d27/defect_catalog.md) that actually break this subset (specifically auditing `format.c` `classify_path:1025`, `(uint16_t)` signed multiply UB, `remainder(INT_MIN,-1)`, `_pad_0`/`_Alignas` offset bug, and `emit_reloc_struct:389`).
  2. **Phase 16 (retired to v2):** v1's conformance corpus is frozen as a reference; v2 checks itself against `lake exe doir-reference` and the corpus `doir-reference --emit-examples` writes, not against `conformance.py`.
- **Gate:** Day-0 Creek 1.0 smoke test compiles cleanly under `targets.c11 -> clang -Wall -Werror -fsanitize=address,undefined` with 0 warnings and 0 sanitizer errors.

### Phase 0.5 — Pure-DOIR Polonius Borrow Checker (`std/borrow.doir`) & Stage-0 Creek Wiring (in `DOIRprototype`)
- **Goal:** Enable static borrow checking of `/home/j/Dev/DOIR2/` from Line 1 of Phase 1 without baking borrow-checker logic into DOIR core or adding lexer/keyword conflicts to C23, **implemented directly against `specification/DoirSpecification/14_Borrow.lean` (`lake exe borrow-reference`)**.
- **Deliverables:**
  1. **`DOIR/std/borrow.doir` (Pure-DOIR `bind_pass` library over `DOIR/std/analysis.doir` + ECRS attributes):**
     - **POD ECRS Borrow Schema:** `BorrowKind { shared, exclusive, own, raw }`, `OriginId`, `OutlivesEdge { sub, sup }`, `PlaceLoan`, `UnsafeRegion`, `MustConsume`.
     - **Polonius/NLL Solver (Elision-First):** Over CFG + liveness + `escapes_frame`, enforces Aliasing-XOR-Mutability (non-lexical — loans expire at last use), move/partial-move/init tracking (`V-Move`), stack-escape rejection, cross-function elided and explicit-lifetime (`a`, `b`) outlives checking, and **linear `MustConsume` + `defer`-aware checking** (proving zero leaks, zero double-frees, and zero use-after-`defer`-free across every CFG exit path while honoring Law 2!).
     - **Optimizer synergy & diagnostics:** Emits multi-span Ariadne diagnostics (`borrow started`, `conflicting write`, `borrow later used`, `unconsumed resource on exit`) via `compiler.builder.report_diagnostic`, and stamps proven `NoAlias`/`AliasScope` attributes onto exclusive borrows for `-O2`.
  2. **Stage-0 Creek Wiring (`creek/` — pure C23 `[[creek::...]]` attributes, zero new keywords/tokens):**
     - `[[creek::borrow_checked]]` on **functions, namespaces, modules, AND individual pointers/slices** (`T * [[creek::borrow_checked]]` / `creek::Borrow(T)` — checking all `T *`/`const T *`/`T[]`/`const T[]` inside a checked scope, or individual annotated pointers inside ordinary unchecked `.ck` functions).
     - `[[creek::lifetime(a)]]` / `[[creek::borrow_checked(a)]]` (plus `creek::Borrow(T, a)`) for explicit lifetimes on multi-input functions and borrowed structs; `[[creek::raw]]` (`creek::RawPtr(T)`); `[[creek::must_consume]]`; and `[[creek::unsafe]] { ... }` blocks (already parsed by `creek.peg:511-515` and `namespace_declaration`!).
     - Emit DOIR borrow attributes and invoke `std/borrow.doir` `bind_pass` on any module/function containing `[[creek::borrow_checked]]` scopes or pointers.
- **Gate:** Borrow-checker conformance suite (aliasing-XOR-mutability, NLL last-use release, move-while-borrowed, use-after-move, `[[creek::must_consume]]` leak/double-free/use-after-`defer`, monotonic-append `Arena` + `ArenaScope` dangling rejection, pointer-level `T * [[creek::borrow_checked]]`, `[[creek::unsafe]]` boundary) passes 100% under Stage-0 `bin/creek` + `targets.c11` **and matches `specification/DoirSpecification/14_Borrow.lean` (`lake exe borrow-reference`) in differential lockstep**.

### Phase 1 — `DOIR2` Foundation (Borrow-Checked from Line 1!): Arena `base` + Paged Sparse-Set ECS v2 (`~5.5k` production SLOC)
- **Location:** `/home/j/Dev/DOIR2/` (fresh git repository, `tools/$1_budget` (a Creek `constexpr` tool; v2 has no Python) + `lake build` CI gates wired from day 1, built via Stage-0 `bin/creek --target=c11 -> clang -O2 -g -fsanitize=address,undefined` with `[[creek::borrow_checked]]` enforced on `DOIR2` modules!).
- **Deliverables:**
  1. **`base/` (`~2.5k` SLOC):** `[[creek::must_consume]] Arena` with **monotonic-append `alloc`** (borrowing `const Arena * [[creek::lifetime(a)]]` via tiny `[[creek::unsafe]]` bump so multiple live allocations coexist while `destroy()` move & `reset()` exclusive `Arena *` statically reject dangling refs) + **`[[creek::must_consume]] ArenaScope`** (`scope()` / `defer s->end()`) pinning scratch lifetimes, `SmallBuffer` (`alloca` + arena/heap fallback), Odin/Jai-style ambient `Allocator` + self-describing custom header, `fp.pointer` / `fp.string` / `fp.dynarray` (`Vec(T)`), `PagedVec(T)`, `Map(K, V)`, `Interner`, `BitSet`, `StringBuilder`, Ariadne diagnostic renderer (`OriginMap` + multi-span hints), and UTF-8 interactive `io.reader` (for REPLs).
  2. **`ecs/` (`~3k` SLOC):** `[[creek::must_consume]]` Paged Sparse-Set ECS (`sparse[entity >> 12]`, POD value-copy reads `ecs->copy(C, id)` + disjoint per-storage `ecs->storage(C)` borrows for effortless borrow-checker ergonomics), 20-byte `TreeLinks`, 8-byte `SliceRef` pools, strictly POD+handle components (zero destructors), Creek `constexpr for` reflection for automatic hashing/equality/debug-print/portable little-endian `.bin.doir` serialization conforming directly to `specification/DoirSpecification/08_Schema.lean`'s pinned `AT-Core` IDs & wire layout (remapping `EntityId`s ONLY at `.bin.doir` boundaries — zero `Relates`, zero `.meta`/blob sidecars!), native `(EntityId, ComponentId, TargetId)` component-granularity revisions, arena-backed `ScratchOverlay` for speculative probes, and `creek::Distinct(uint32_t)` typed IDs (`NodeId`, `DeclId`, `TypeId`, `BlockId`, `InstId`, `QueryId`).
  3. **Skeleton `include/doir.h` + CLI harness** so the `doir-reference` corpus can drive `DOIR2` immediately.
- **Gate:** Unit tests + randomized ECS/overlay/serialization fuzz tests pass under `clang -fsanitize=address,undefined` with 0 leaks, and `.bin.doir` round-trips cleanly into `specification/DoirSpecification/08_Schema.lean`'s Lean decoder.

### Phase 2 — Unified DOIR v2 Core: CST, IR, Query `Db`, Verifier/`T-Legal` & Production Mizu (`~12k–15k` production SLOC)
- **Deliverables (built directly from Phase 0A's `specification/`):**
  1. **Compact Lossless CST & Parser:** Hand-written RD parser for `.ir.doir` (and surface `.doir` bootstrap) matching `specification/DoirSpecification/00_Philosophy.lean`, writing width-relative (`uint32_t byte_len`) `TreeLinks` CST nodes directly into ECS v2; longest-suffix dispatch (`.bin.doir` > `.ir.doir` > `.doir`), zero `"DOIR+"`/`.doirp`, `<"f":L:C>` only as surface `.doir` sugar (`[S-Location]`).
  2. **Canonical RVSDG IR & Handle-Addressed `IrBuilder`:** Consumes Creek `enum InstOp` / opcode tables / `.bin.doir` codec **generated directly by `specification/DoirSpecification/08_Schema.lean` (`lake exe emit-schema`)**; λ/γ/θ/φ/δ regions with an explicit state edge (labels, jumps and registers only in the machine tier), typed `IntrinsicId`s (zero `Parent`-chain string scans), strictly language-agnostic Level-0 flags, handle-addressed builder (`create_call(DeclId, ValueId[])`), `compiler.calls.{inline,flatten}(c)`, `compiler.meta.set_location`, first-class `comptime` params, nominal aggregates + structural constructors (`D5`), `F-Default`/`F-Pack`/`D-Assert`/`deduced type` (zero `FP-Bind`/`TF-Overload`), value-returning `B-Loop` / `std.if` / `std.jump_table` / blocks, CFG-aware `V-Move`, `INT_MIN / -1 = N-Wrap`, scoped per-type `I-Extern` fallback, `fp.string` core string, and declarative lazy target/tower data (zero `L-Scan`, zero `builtin` AST pruning).
  3. **Unified Query `Db` + Interactive Comptime:** Single compiler core parameterized over tracking vs non-tracking `Db` with native `(Entity, Component, Target)` dependency keys (zero `evictTargetDependent`, zero `Profile.core`/`Profile.full` god-struct split), plus interactive `eval_expr(scope, expr)` and `ScratchOverlay`-backed `probe_compiles(scope, block)`.
  4. **Phase 16 Verifier (`verify` + full `T-Legal`) from Day 1:** Implements `specification/DoirSpecification/09_Typing.lean` directly (zero invariant gaps + post-lowering `T-Legal` `L-Erase` read barrier & lower-level signature checks running after every lowering pass).
  5. **Engine #1 — production Mizu, an `-O0`-safe tail-call-threaded interpreter (`~2k` SLOC):** the machine tier is lowered onto the Mizu ISA and interpreted, with deterministic `maxSteps` + `maxCallDepth` budgeting, sandboxed `ComptimeMemory`, full `H-Det` determinism and no `libffi`; held to roughly 10–30× native; kept in sync with Lean Mizu per §4.2, and **differential-tested on every commit against `specification/DoirSpecification/10_Semantics.lean` (`lake exe doir-reference`)** on actual `.bin.doir` outputs (asserting identical return values, memory traces, and trap codes).
- **Order within Phase 2:** production Mizu comes last. It interprets the machine tier lowered onto the Mizu ISA, so it needs the RVSDG IR (item 2) and the lowering from it to the machine tier first.
  Its first consumer is compile-time evaluation: DOIR's types and `std` helpers are compile-time functions, so the core cannot check real programs until Mizu runs them.
  Nothing before Phase 2 needs it: Phase 0A needs only Lean Mizu (its specification), Phases 0B and 0.5 run in `DOIRprototype` on v1's Mizu, and Phase 1 builds library code with the Stage-0 v1 `bin/creek`.
  Deferring it past Phase 2 would mean running compile-time code on `doir-reference` linked through `@[export]`, which ties the compiler to the Lean runtime and is slow, so it is not planned.
- **Gate:** Semantic + comptime + `T-Legal` portion of `DOIRprototype`'s conformance corpus + DOIR-smith fuzzer passes on production Mizu under ASan/UBSan and matches `specification/DoirSpecification/10_Semantics.lean` (`lake build` clean, zero `sorry`, zero stale `ir_schema` or `specification/doir.specification.md` diffs); `doir-simulate`-style randomized edit fuzzing confirms incremental CST + query equivalence.

### Phase 3 — Native x86-64 JIT/Codegen, ISLE Encoding, Libraries, **Backend Verification** & **100% Phase 16 Oracle** (`~16k–20k` production SLOC)
- **Deliverables:**
  1. **Engine #2 — Native x86-64 JIT & AOT Codegen (`~6k–7k` SLOC):** Clean register allocator (explicit register lists, hardware aliases, fixed inputs/outputs/clobbers, strict `tail`, `naked`/`no_red_zone`, scalar/float/vector banks) + W^X native JIT + AOT section placement (`SectionDef` entities, zero `.meta` sidecars) + structured pre/post-register allocation `.bin.doir` dump hook for the external Lean-compiled register-allocation validator.
  2. **Declarative ISLE-Style Isel/Encoding DSL + x86-64 Linux Libraries (`~12k–16.5k` SLOC):** Authored in Creek (`--emit-doir-module`) and/or surface `.doir` using `fp.dynarray(std.u8)` byte writers: `std` (`standard`, `emulated`, `fat_pointers`/`fp.string`/`fp.dynarray`, `passes`, **`std/borrow`** ported cleanly onto DOIR v2's RVSDG IR ~2.0k–2.5k SLOC, `optimize`/`aegraph`, `jump_table`, `testing`, **`coverage.doir`** via §5 substrate), `x86-64` ISA + SSE2/AVX2/FMA, System V AMD64 ABI (`abi.x86_64.sysv`), Linux OS (`os.linux`), ELF64 + DWARF v4 + `.eh_frame`/LSDA (`format.elf`), Itanium C++ mangler (`mangle.itanium`), and `frontends/doir_surface.ir.doir`.
  3. **Backend & Optimizer Verification (`verify/` in `/home/j/Dev/DOIR2/` monorepo, external to 100k runtime SLOC) & Hard Anti-Drift CI Gate:**
     - **VeriISLE-style SMT Rule & Encoder Verifier (`verify/isle_verify/`):** Parses the **exact same `.isle` files** compiled into `bin/doir` (zero hand-copied duplicates) and proves every x86-64 lowering rule AND byte-encoding round-trip (`decode_x86_64(encode(inst)) == semantics(inst)`) in Z3/Bitwuzla against Sail x86-64 semantics.
     - **Alive2-style SMT Translation Validator (`verify/doir_tv/`, `--verify-smt`):** Parses the exact `std/aegraph` rewrite rules and validates actual pre/post `.bin.doir` IR emitted by `bin/doir` (`IR_before ⊑ IR_after`) across `std/optimize` and `abi.x86_64.sysv_lower`.
     - **CompCert-style Verified Regalloc Validator (`verify/regalloc_check/`, ~500 lines in Lean 4):** Proved in Lean 4 against `specification/DoirSpecification/10_Semantics.lean` and **compiled directly from Lean 4 to native/C** (zero manual Creek port to drift!) to run in CI on DOIR2's actual pre/post-register allocation `.bin.doir` dumps, checking register/spill/parallel-move/callee-saved/SysV ABI equivalence across every CFG edge.
     - **`std/borrow` Differential Lockstep:** Every DOIR2 `std/borrow` test & fuzzed function runs in differential lockstep against `specification/DoirSpecification/14_Borrow.lean` (`lake exe borrow-reference`).
     - **Hard Atomic Monorepo CI Gate:** `specification/` and `verify/` live in `/home/j/Dev/DOIR2/` (compiler + specification + proof updates land atomically); CI fails on any `sorry`, stale `ir_schema` or `specification/doir.specification.md` diff, failing `lake build`, failing SMT/validator check, or any divergence across the **4-way executable lockstep** (**`specification/DoirSpecification/10_Semantics.lean` == Lean Mizu == Engine #1 production Mizu == Engine #2 x86-64 JIT & AOT ELF**).
  4. **Phase 16 Full Conformance Oracle & Auto-Generated `std` Reference (`D18`):** Complete accept + reject conformance coverage across **100% of specification rule tags** in `specification/` (including all previously unenforced/untested rules from `D22`), 4-way `H-Det` differential parity (Lean 4 specification == Lean Mizu == production Mizu == x86-64 JIT == x86-64 AOT binary bit-for-bit), and auto-generated `std` Reference paired with the rendered `specification/doir.specification.md`.
- **Gate:** **100% Phase 16 conformance corpus green** under `T-Legal`, `--verify-smt` (`doir-tv`), VeriISLE x86-64 proofs, Lean-compiled register-allocation validator, `specification/DoirSpecification/14_Borrow.lean` proof + differential lockstep, 4-way `H-Det` lockstep (zero `sorry`, zero stale `ir_schema` / `specification/doir.specification.md`), ASan/UBSan, `tools/$1_budget` (a Creek `constexpr` tool; v2 has no Python), and `tools/$1_budget` (a Creek `constexpr` tool; v2 has no Python).

### Phase 4 — Lean PEG/Pratt + `parse.codegen` & Clean-Sheet **Creek v2** (`~24k–28k` production SLOC)
- **Deliverables:**
  1. **`parse/` (`~6k–8k` SLOC in Creek):** Clean committed-PEG + Pratt VM writing width-relative `TreeLinks` CST nodes directly into ECS v2 (zero duplicate CST mirroring!), `@fixit` error recovery, `parse.editor` syntax tokens/folding, and **`parse.codegen`** generating typed Creek CST node structs & `RuleId` enums directly from `.peg`.
  2. **`creek/` v2 (`~18k–20k` SLOC in Creek, incl.
     `creek.peg` & `creek_stdlib.ck`):**
     - Generated typed CST wrappers from `creek.peg` (**zero raw-string CST scanning**).
     - Direct handle-addressed DOIR v2 `IrBuilder` + interactive `eval_expr` / `ScratchOverlay` `probe_compiles` (zero `comptime_eval.d` text round-trip, zero `ProbeSnapshot`, zero `Lookup*` string mangling).
     - **Single-pass** typed lowering pipeline (`TargetDataModel` from day 1, unified overload/operator/UFCS scorer, full C23 + Creek generics/slices/lambdas/`Distinct`/`Vector`/`move_only`/`operator error` + C++ Itanium interop delegated to DOIR's ABI mangler).
     - **Per-entity ECRS header persistence** inside `.bin.doir` (`CreekMacro`, `CreekTypeInfo`, `CreekSymbolMeta` — zero `header_codec.d`, zero `HeaderCachePayload` blob).
     - **First-class `std/borrow` integration:** Wire `[[creek::borrow_checked]]` (function/namespace/module/pointer/slice), `[[creek::lifetime(a)]]`, `[[creek::raw]]`, `[[creek::must_consume]]`, and `[[creek::unsafe]] { ... }` cleanly into DOIR v2's `std/borrow` `bind_pass` (so Stage-1 Creek v2 statically borrow-checks all of `DOIR2` + `creek` v2 itself!).
     - Every emitted IR block checked live by `verify` + `T-Legal`!
- **Gate:** Full `DOIRprototype/creek/tests/` conformance suite passes 100% on Creek v2 (differential parity against Stage-0 `bin/creek` + ASan/UBSan clean) + **Csmith / YARPGen / DOIR-smith differential fuzzing** against Clang/GCC with `doir-tv` + register-allocation validator active.

### Phase 5 — Shared ECRS Creek + DOIR LSP, Verified DDC Bootstrap & D Retirement (`~4.5k–5.3k` production SLOC)
- **Deliverables:**
  1. **Zero-TLS JSON / JSON-RPC (`~1.1k` SLOC) + Shared Generic ECRS LSP (`~3.4k–4.2k` SLOC):** Serves `.doir`, `.ir.doir`, `.ck`, `.hk`, `.c`, and `.h` uniformly from ECS v2 + width-relative CST (`libparse` `parse.editor` syntax + generic ECRS semantic hover/definition/typedef/references/rename/completion/inlay/diagnostics/`unittest` CodeLens + ~500–800 SLOC Creek type/macro/formatting hooks), dual editor registrations (`doir` / `doir-ir` / `creek`).
  2. **Verified Diverse Double-Compiling (DDC) Self-Hosting Bootstrap:**
     - Build **Stage-1 `DOIR2` + `creek` v2** from the Stage-0 C11 seed using **both `clang` and `gcc`**.
     - Each Stage-1 natively compiles `DOIR2` + `creek` v2 → **Stage-2** (with `std/borrow`, `T-Legal`, `doir-tv`, and the Lean-compiled register-allocation validator active on DOIR2 compiling *itself*!), then Stage-2 → **Stage-3**.
     - Verify **Stage-2(clang) == Stage-2(gcc) == Stage-3 bit-for-bit (`H-Det`)**, 100% Phase 16 + Creek + LSP suites green, and **`tools/$1_budget` (a Creek `constexpr` tool; v2 has no Python) <= 100,000 production SLOC**!
  3. **Retire `DOIRprototype` cleanly** (keeping the emitted Stage-0 C11 seed for reproducible zero-D cold builds).

---

## 3. Target `<= 100k` Production-SLOC Budget (Complete x86-64 Linux Creek Stack + LSP)

Baseline in `DOIRprototype` from [Library Lines of Code Counts](t3-thread://v2/89819a37-4f79-4f5e-b9d7-91c7b286395e/f72d9499-c5c6-458e-91a2-9e86730aa0ea): `241,701` production SLOC (all 10 packages, all targets). Enforced in `/home/j/Dev/DOIR2/` via `tools/$1_budget` (a Creek `constexpr` tool; v2 has no Python) (**production code SLOC only** — never cutting docstrings, Phase 16 / Creek test suites, or external `verify/` Lean 4 / SMT proofs):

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
| *External `specification/` & `verify/` (Literate Lean 4 Core Specification `specification/*.lean` + `doir.specification.md` renderer + VeriISLE/`doir-tv` SMT + Lean-compiled register-allocation validator)* | *—* | *~5.5k–7.5k (external)* | *not linked into runtime* |

---

## 4. Verification: Certified DOIR and the Two Mizus

### 4.1 End goal

For any `.ir.doir` program, every binary that `bin/doir --certified` emits refines the Lean specification's meaning of that program.
This is proved in Lean by composing proved validators.
The trusted base is written down and kept short: the Lean kernel and compiler, the Sail x86-64 model, the loader, and the hardware.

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
4. Finish the x86-64 chain: the instruction-selection rule driver, proofs for backend `std` primitives, calling-convention semantics, and either a final-binary validator or encoding and ELF writing listed as trusted.
5. Compose the theorem and add `--certified`, which runs every validator and refuses to emit on any failure.

