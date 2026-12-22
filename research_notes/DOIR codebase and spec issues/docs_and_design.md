# DOIR v2: document inconsistencies, specification gaps and plan risks

Baseline: branch `v2` at `612869c`.
Local citations are `file:line` at that commit; external ones have URLs.
`spec/` abbreviates `specification/DoirSpecification/`.
Severity is H/M/L. "Ack" says whether the repository already admits the problem.
Experiments used the `doir-reference` binary and compiled Lean modules of a scratch copy (`/tmp/doir-audit-docs/`); nothing in the repository was changed except this file.

**Caution for the writer: the working tree moved during this audit.**
Commit `d9baa66` ("Plan `must_consume` as Creek's spelling of a linear type") landed on top of `612869c`, editing `roadmap.md` and `doir-v2-notes.md`, and an untracked `tools/borrow/` appeared.
It largely addresses finding A1. Roadmap line numbers here are those of `612869c`, so later ones have shifted.

**The six findings that matter most**

1. B1: the stated end goal (`Certified`, `mizuCertified`) is false as written. Reproduced on a six-line program.
2. B2: the refinement relation cannot see what a pointer passed to the host points to, nor volatile addresses, so wrong output counts as correct.
3. B3: DOIR text has no mutable static storage, and the schema has no relocations, external data, linkage or thread-local data.
4. B4: a byte-wise `memcpy` of anything containing a pointer or padding is undefined, and there is no bulk-copy primitive.
5. A2: `minimal-core-specification.md`, called the "companion", gives a different set of pinned attribute ids and a D host design.
6. C1: the 100,000-line budget leaves about 2,000 lines at the top of the stated targets, before `verify/` and the certification proofs.

## Where do the documents contradict each other or the code?

### Takeaway
The Lean modules and their generated files agree with each other. The planning prose around them does not: three of the six documents still describe designs that were dropped or replaced, and the roadmap mixes current status with superseded status in one list.

### Cited Findings

- **A1. `14_Borrow` is specified as a deliverable and gate, but was removed. (H at `612869c`; confidence high; Ack: partly)**
  - Removed: `roadmap.md:221`, "Removed: the borrow-checker model (`14_Borrow`, `borrow-reference`…), which brings its own oracle". `spec/14_Entities.lean` now has the number 14, and no `borrow-reference` executable exists in `tools/specification/lakefile.toml`.
  - Still required by `roadmap.md:42, 64, 66, 257, 267, 301, 304`. Lines 66, 267 and 304 are phase gates, so as written Phases 0A, 0.5 and 3 cannot pass.
  - `roadmap.md:67` says Phase 0A is "complete" although its gate (`:66`) needs `borrow-reference`; the status text cites "borrow 23/23" (`:69`), which no longer runs.
  - `doir-v2-notes.md:180, 184` also depend on `specification/Borrow.lean`.
  - Direct answer to the assignment: it is absent, and the drop *is* recorded, but only in one status bullet. Commit `d9baa66`, after the baseline, plans its return as `tools/borrow/` from `ceb2752^` and marks item 5 as removed.

- **A2. `minimal-core-specification.md` conflicts with the Lean schema on frozen wire-format ids. (H; high; Ack: no)**
  - It calls itself "companion document" to the specification and "specifies the concrete ECRS component schema" (`minimal-core-specification.md:5`). `roadmap.md:7` unifies it into the plan and `roadmap.md:58` tells spec authors to preserve it.
  - Pinned ids differ from 6 onward. Companion: 6 `block`, 7 `type_of`, 8 `type_definition`, 12 `comptime_value`, 21 `field_layout` (`:53-68`). Specification: 6 `type_of`, 7 `type_layout`, 8 `comptime_value`, 16 `field_layout`, 21 `declared_type` (`spec/07_Schema.lean:408-424`).
  - It reserves 22-63 (`:70`), whereas the schema uses 22-28 (`spec/07_Schema.lean:425-431`).
  - It describes a host in D (`:9`), `libffi` closures (`:32`), flat CFG lowering (`:35`), string-named passes (`:211`) and "incremental convergence on `query-prototype` (replacing a clean-slate rewrite…)" (`:5`). v2 is the clean-slate rewrite in Creek, drops `libffi` (`roadmap.md:28`) and names passes by function (`drafts/imports-and-extensions.md:16`).
  - It uses `std.import` (`:173`); the draft makes `compiler.import` "the only spelling" (`drafts/imports-and-extensions.md:12`).
  - Its §6 gates name "`roadmap.md` Phase 15.5" (`:264`), which does not exist, and `tools/sync_shared.py`, `DOIR/tools/doir_doc.py`, `tools/test_all.py` (`:265-267`), none of which exist here. The link `../std/standard.passes.doir` (`:237`) is broken.
  - Only two commits ever touched it (`8b14ab2`, `9d1539a`), the second changing one line.

- **A3. The budget section uses stale and internally inconsistent numbers. (M; high; Ack: no)**
  - `roadmap.md:345` counts 6,960 lines for the DOIR specification; `roadmap.md:205` says 7,710.
  - My count (non-blank, comments stripped): DOIR specification 7,743; Mizu 9,514 (6,790 proofs, matching the roadmap); entity store 1,052 (724 proofs, matching); tools 598 (roadmap: 573); `std/*.doir` 455 (roadmap: "about 130").
  - Total is about 19,360, not "about 18,200" (`:345`, `:359`).
  - The rows' targets (`:351-357`) add to 64.5k-77.8k; the stated total is 65.5k-78.5k (`:358`). The ceilings do add to 97.5k as `:346` says.
  - `roadmap.md:59` and `:297` call `specification/` and `verify/` "external to 100k runtime SLOC"; `:340` and `:359` count them. The count-everything rule is dated 2026-12-22, so the first two are leftovers.

- **A4. The opcode count is stated three ways. (L; high; Ack: no)**
  - "~40-50 canonical RVSDG operations" (`roadmap.md:61`, `doir-v2-notes.md:180`); 77 (`roadmap.md:95`); 64 (`roadmap.md:231`). Actual: 78, guarded (`spec/07_Schema.lean:196`).
  - The 77 and 64 are dated history. The 40-50 is still in the deliverable text and is off by more than half.
  - Related: `roadmap.md:95` says 13 opcodes were added at "still schema version 1", and `:231` calls version 1 "frozen… 64 opcodes". The set changed after being declared frozen without a version change.

- **A5. The specification claims generated artefacts that the generator does not produce. (M; high; Ack: no)**
  - `spec/07_Schema.lean:10` says generation means the compiler's "`.bin.doir` codec cannot drift", and `spec/12_Codec.lean:13` says the compiler's codec "is generated from the same constants". `roadmap.md:61, 280` says `emit-schema` generates the codec "AND Lean's own `.bin.doir` decoder".
  - `EmitSchema.lean:52-91` emits only enums, mnemonics, classes, state flags, attribute structs, flag bits and the magic. It emits no encoder, decoder, field layout or operand counts. The Lean decoder is hand-written (`spec/12_Codec.lean:109-187`).
  - An implementer must hand-write the codec from the layout comment (`spec/12_Codec.lean:25-46`) plus libECRS `03_File`; drift is possible and needs tests.
  - `roadmap.md:463` also says `emit-schema` generates Mizu's opcode, encoder and decoder tables. It does not yet; read as a plan, this is not a defect.

- **A6. The specification's own coverage promise is untrue. (M; high; Ack: no)**
  - `spec/00_Philosophy.lean:13`: "each rule has at least one corpus case that it alone decides", named by tag. `STYLE.md:217` asks for the same.
  - By file name, 79 of the 150 rule tags defined in the DOIR modules have no case in `tests/programs`. Some are theorems or meta-rules, and the 16 graph examples in `spec/13_Examples.lean:191-194` cover a few (`RV-Scope`, `RV-State`, `RV-Region`, `RV-Node`, `WF-SSA`). Others are ordinary checkable rules: `T-Legal`, `S-Field`, `S-Layout`, `R-Qual`, `WF-Symbols`, `X-Suffix`, `BIN-Version`. Several of those have `#guard`s, which an external engine cannot run.
  - 66 rule names that code can emit as a diagnostic are never the expected rejection of any corpus program. Examples: `IL-Steps`, `C-ToRuntime`, `M-Flag`, `B-Label`, `FP-Call`, `V-Constant`, `IR-Call`. (Regex count; some emissions are run-time or graph-only.)
  - Public names with no test or `std` use: `compiler.attributes.remove`, `compiler.calls.flatten`, `compiler.calls.always_inline`, `compiler.packs.type_of`, `compiler.stages.is_comptime_evaluation`, `compiler.stages.never_comptime`, `compiler.types.union`.

- **A7. `STYLE.md` contradicts itself, the gate and the tree. (M; high; Ack: no)**
  - `:216` says Lean doc comments wrap at 92 columns, "the one place prose is hard-wrapped". `:201` says never hard-wrap, naming Lean comments. The gate enforces `:201` on Lean files (`SpecificationGate.lean:29-34, 200-203`), so following `:216` fails the build gate.
  - `:214` gives the modules as `00_Philosophy` … `13_Examples`; `14_Entities` exists. It also asks that `DoirSpecification.lean` import them in reading order; that file imports `14_Entities` before `05_Lower` and `06_Programs` after `12_Codec`.
  - `:217` puts worked programs in `06_Programs.lean`; they moved to `tests/programs` (`roadmap.md:219`).
  - `:225-226` allows only Lean or Creek tools and "every tool… is a Creek `constexpr` function". `tools/pegcheck` is a D program whose dependency is the absolute path `/home/j/Dev/DOIRprototype/libparse` (`tools/pegcheck/dub.json`). It cannot build on another machine. `grammar-check` (Lean) appears to have replaced part of it.

- **A8. The draft's header denies what its body and the code show. (M; high; Ack: no)**
  - `drafts/imports-and-extensions.md:4`: "Part 2 is an outline, and nothing of it is in the specification yet." The same file marks sections 1, 2, 3, 4, 6 and 8 as *Done* (`:264, :289, :296, :308, :333, :399`), and `roadmap.md:181-205` agrees.
  - `:313` still says `compiler.builder` makes the eight forms; `:309` says the core has only `compiler.entities.{create, declare}`.

- **A9. The restart notes keep superseded names and tools. (L-M; high; Ack: one item only)**
  - Python tools `tools/render_specification.py` (`doir-v2-notes.md:169`) and `sloc_budget.py` (`:189`) against "v2 has no Python" (`roadmap.md:270`) and `STYLE.md:225`. The renderer is Lean.
  - Old module paths `specification/Schema.lean`, `Typing.lean`, `Semantics.lean`, `Borrow.lean` (`:168-184`).
  - `std.calls.{inline,flatten}` (`:163`) and `std.meta.set_location` (`:162`); the specification has `compiler.calls.*` and `compiler.meta.set_location` (`spec/04_Std.lean:185, 189`).
  - Mizu's speed floor is "about 10-30× native" (`:71`) against "at most 10× slower" (`roadmap.md:283, 381`).
  - Drops `libffi` (`:64, 77`; `roadmap.md:28, 283`) while `roadmap.md:512` plans "FFI through libffi, trusted mode only". Probably intentional, but the two are not reconciled.
  - Relative links `DOIR/roadmap.md` and `DOIR/docs/minimal-core-specification.md` (`:3, :9`) resolve only in the prototype repository.

- **A10. The overload API named in the plan is not the one built. (L; high; Ack: no)**
  - `roadmap.md:27, 62` name `std.functions.add_overload(f, g)` with every function a one-element set. What exists is the library `std.overloads` over `[C-Hook]` (`roadmap.md:196`, `std/standard.overloads.doir`); `add_overload` appears nowhere in `std/` or `spec/`.

- **A11. Status bullets assert work that a later bullet removed. (M; high; Ack: by position only)**
  - `roadmap.md:147` lists `[BIN-RoundTrip]` as proved "for every module"; `:221` says `Proofs/Codec` was removed and the round trip is only checked. `spec/12_Codec.lean:194` agrees it is only checked.
  - `:103-109` says recording against the memory model is done (`[MEM-Record]`); `:221` removed it.
  - `:148` cites `[Refine-Order]` and `[MZ-RefineChain]`; `Proofs/Refine` is gone and neither tag is defined.
  - The list is not chronological (2026-12-20, -21, then -22, then back), so a reader meets the superseded claim first.
  - `:238` gives 108 `partial` definitions; there are now 154, of which 111 are in `05_Lower`. The trend is opposite to the instruction in the same line.

- **A12. Commands in the documents fail as written. (L; high; Ack: yes)**
  - `lake exe doir-reference`, `emit-schema`, `render-specification`, `specification-gate`, `grammar-check` (`spec/00_Philosophy.lean:22`, `07_Schema.lean:10, 19`, `09_Semantics.lean:10`, `02_Parse.lean:6`; `roadmap.md:61-66, 224, 283`) moved to a second package. The working form, `lake -d ../tools/specification exe NAME`, is in `roadmap.md:220` and `STYLE.md:218`.

- **A13. Other stale or unusable references. (L; high; Ack: no)**
  - `mizu/README.md` lists two modules and says the instruction set is "still being moved here"; the package has six modules and 32 proof files.
  - `spec/00_Philosophy.lean:143` marks `[X-Value]` prose-only "formalized when the surface grammar is specified". `03_Surface` specifies it. `expressionOriented : Bool := true` (`:152`) carries no content.
  - `spec/07_Schema.lean:19` says "CI fails when the generated file is stale". There is no CI configuration in the repository; only the manual gate checks it.
  - `roadmap.md:7, 243` link to `file:///home/j/.t3/…` and `t3-thread://…`. The defect catalogue exists on the author's machine but is unreachable to anyone else, and Phase 0B's scope depends on it.
  - `README.md` is only a licence notice: no build, test or orientation instructions.
  - `roadmap.md:14` tells readers to wait for a gate before Phase 0, though Phase 0A is reported complete and Phase 0B passed.

### Which files or tools are referred to but do not exist?
- **Dropped or replaced:** `14_Borrow`, `borrow-reference`, `11_Mizu`, `Proofs/Codec`, `Proofs/Refine`, `render_specification.py`, `sloc_budget.py`, `sync_shared.py`, `test_all.py`, `doir_doc.py`, `std/standard.passes.doir`.
- **Planned, so not defects:** `tools/budget`, `verify/`, `include/doir.h`, `frontends/doir_surface.ir.doir`, `std/borrow`, `bin/doir`.
- **Checked and present:** the Phase 0B tests `stage0_smoke.ck`, `stage0_arithmetic.ck` and `stage0_mod/` exist in the prototype repository, supporting `roadmap.md:247`. I did not run them.

### Which rule tags are undefined or defined twice?
- **A14. 46 distinct tags are used but have no defining rule. (M; high; Ack: no)** A definition is taken to be a bold `**[Tag]…**`, the convention of `STYLE.md:215`.
  - 35 are cited in Lean prose: `A-Bind, B-Inline, B-Label, B-Scope, BIN-RoundTrip, C-Comptime, C-Constant, C-FnType, C-Interpret, C-RuntimeParam, C-Specialize, C-Splice, C-Term, D-Return, DG-Assert, F-Forward, FP-Call, IL-Steps, IR-Call, IR-Verify, L-Erase, M-Flag, MEM-Record, MEM-Static, N-Kind, N-Operand, R-Merge, R-Param, REG-Share, S-Literal, S-Numeric, S-ToRuntime, T-Optional, WF-Term, X-Location`.
  - 30 are emitted as a diagnostic's rule, including 11 cited nowhere in prose: `C-Valid, F-Access, F-Type, FP-Type, MEM-Access, RF-FieldPtr, RV-Gamma, S-Call, S-Function, V-Unique, WF-Void`.
  - Many are v1 tags, whose text is only in the prototype's `doir.spec.md`, a document `roadmap.md:55` calls "flimsy, contradictory".
  - Worst cases: `WF-Term` (when a block is terminated), `C-Specialize`, `C-Interpret`, `B-Inline`, `REG-Share`. Users see these tags in errors and the corpus is keyed by some of them (`B-Inline`, `C-Specialize`, `C-Splice`, `DG-Assert`, `FP-Call`, `REG-Share` …).
- **A15. One tag names two different rules. (L; high; Ack: no)** `[S-Type]` is "The types the checker compares" (`spec/05_Lower.lean:551`) and "A surface type as a DOIR IR type" (`spec/03_Surface.lean:314`). `spec/00_Philosophy.lean:13` says "A tag names one rule".
  - Other repeats (`I-Export`, `STD-Prim`, `STD-Types`, `RV-State`, `X-Lower`, many `MZ-*`) are several definitions or lemmas of one rule and look intentional.
- Tags in the draft with no definition (`L-Edge, L-Mono, L-Pass, L-Scan, T-Split`) belong to unfinished step 6 and are not defects.

### Inferences
- The recurring cause is that status is appended rather than edited in place. (Opinion) Splitting `roadmap.md` into a current plan and a changelog, and archiving `minimal-core-specification.md`, would remove most of these.
- The gate already reads all tags' files; a check that every cited or emitted tag has a definition would be small and would have caught A14 and A15.

### Gaps
- Verified on the scratch copy: `emit-schema --check` and `render-specification --check` pass, so the generated files are current, and `doir-reference --self-test` gives 227/227 (211 programs, 16 graphs). It took 281 s on a heavily loaded machine, against "about 17 seconds" at `roadmap.md:224` for a smaller corpus; do not read that as a benchmark. The combined `specification-gate` command had not finished its last step when I stopped.
- Prototype line counts in `doir-v2-notes.md` §1 were not re-measured.

## What does an implementer need that is not specified?

### Takeaway
Integer arithmetic, layout, memory validity and the graph are specified precisely. The boundary with the outside world is not: observable behaviour, host memory, static data, linkage, and resource limits. Two of these make the headline correctness statement false or too weak today.

### Cited Findings

**True gaps or errors, not acknowledged**

- **B1. `Certified` is false for ordinary programs, including for the project's own engine. (H; very high, reproduced; Ack: no)**
  - The goal: every run of the binary refines the specification's run (`spec/11_Files.lean:269-276`). `refines` compares integers exactly but pointers only by nullness, since "an engine's addresses are its own" (`valueAgrees`, `spec/09_Semantics.lean:1376-1377`). `[MEM-Ptr]` and `[MEM-Init]` give every block a concrete address from 4096 upward, and `ptr_to_int`, `ptr_diff` and pointer comparison turn addresses into integers.
  - Reproduction 1: `main` allocates a `u32` on the stack and returns `std.reinterpret_bits(cell)` as `u64`. Graph: `returned 4100:u64`. Mizu: `returned 4294967260:u64`.
  - Reproduction 2: comparing `std.pointers.difference` of two stack cells with 0. Graph gives 1, Mizu gives 0.
  - Both added as corpus cases fail: `FAIL MEM-Expose.address_returned: Mizu returned 4294967260:u64, graph returned 4100:u64`.
  - So `mizuCertified` (`spec/11_Files.lean:280`) has a counterexample. `:248` says stating the goal exists so that "a design choice that would make it false or unprovable is an error now"; nothing checks that, and the corpus misses it because `MEM-Expose` programs never let an address reach the outcome.
  - Consequence: any engine must either reproduce the reference's addresses (impossible natively) or the semantics must make addresses nondeterministic or parametric. That touches `[MEM-Ptr]`, `[H-Det]` and `[Refine]`.
  - Same class, by reading rather than running two engines:
    - **Heap.** The reference heap refuses beyond 65,536 live bytes (`spec/09_Semantics.lean:936`) and says "a target's heap may refuse at another size". `refines` has an exemption for stack overflow but none for heap refusal, so a native heap that satisfies a 100,000-byte request gives a different outcome. I confirmed the reference returns null for that request; Mizu copies the 64 KiB limit, which hides the problem.
    - **Threads.** `threadCapacity` 64 has the same wording and the same missing exemption (`:1012`).
    - **Schedules.** `meaning` runs one default schedule (`spec/11_Files.lean:250-263`), so a threaded binary must match round-robin. The rule written for this, `[Refine-Threads]`, is not used by `Certified`.
  - The self-test compares the same schedule on both engines, so none of this shows up there.

- **B2. Refinement is too weak where output matters. (H; very high, evaluated in Lean; Ack: partly)**
  - `eventAgrees` compares pointer arguments only by nullness and ignores volatile addresses (`spec/09_Semantics.lean:1393-1399`; `[H-Event]` at `:102`).
  - Evaluated: `refines` returns `true` for `write(ptr A, 5)` against `write(ptr B, 5)` with different blocks, and for a volatile store to address 100 against one to 200.
  - An engine that prints the wrong bytes through a pointer-taking host call, or writes the wrong device register, therefore counts as correct. A certified binary would have no guarantee about the text it prints.
  - The host is `String → List Value → Option HostAnswer` (`:312`), a function of the name and arguments only. It cannot read or write program memory, and cannot answer two identical calls differently. `read(fd, buffer, n)`, `memcpy`, `fopen` or any C library function that fills memory has no meaning in the model.
  - Comparison: CompCert's external calls take and return memory, `Senv.t -> list val -> mem -> trace -> val -> mem -> Prop`, and its events name the global and offset of a pointer and of each volatile access — [CompCert Events](https://compcert.org/doc/html/compcert.common.Events.html).
  - Also, `refines` accepts any run that overflows the stack at once. This one is acknowledged: "a quality of the target, not of its correctness" (`spec/09_Semantics.lean:1417`). As a certification statement it means a compiler emitting only an overflow trap satisfies the theorem.

- **B3. Static data is nearly absent. (H; high; Ack: relocations and sections only)**
  - Lowering creates globals in exactly one place, from string constants, always `readOnly := true` (`spec/05_Lower.lean:1332-1333`). No DOIR text can declare a mutable static variable; I found no syntax, rule or note about it.
  - `Global` is a name, type, byte list and `readOnly` flag (`spec/07_Schema.lean:364-369`). Initial bytes cannot hold a pointer: loading data bytes as a pointer is undefined (`spec/09_Semantics.lean:119-128`). So C's `const char *names[] = {"a"}`, virtual tables and dispatch tables cannot be static data.
  - There is no external (undefined) global, so C `extern` data such as `environ` cannot be referred to.
  - `Function` and `Global` carry no linkage, visibility, section, alignment or thread-local field. The `thread_local`, `naked` and `no_red_zone` flags exist only as bit names (`spec/07_Schema.lean:440-444`) with no semantics.
  - The restart notes require the opposite: "static relocations, COMDAT, and DWARF belong in the core IR/backend contract from day one" (`doir-v2-notes.md:132`). The draft defers "object files, sections, relocations, symbols" (`drafts/imports-and-extensions.md:460`).
  - It is cheap to add before engines exist; later it needs a schema version, and readers accept only their own version (B9).

- **B4. Copying memory generically is undefined, and there is no copy primitive. (H; high, reproduced; Ack: no)**
  - Loading a pointer's bytes as data, or a never-written byte, is undefined (`spec/09_Semantics.lean:119-134`). There is no bulk copy or fill among the 78 opcodes or in `[STD-Prim]`, and `[M-*]`/roadmap text do not mention one.
  - Reproduced: storing a pointer, then loading its first byte through `std.byte_pointer`, gives `undefined behaviour: load of a pointer's bytes as data`. Loading an unwritten byte is likewise undefined.
  - So `memcpy`, `memmove`, `qsort`, generic containers and C `unsigned char` access to structures cannot be written in DOIR, and cannot be host functions either (B2). `std.os.heap.reallocate` copies such bytes, but only by being built in.
  - Typed aggregate load and store work, so the workaround covers known types only. A C23 frontend cannot rely on that.

- **B5. Compile-time limits decide which programs are valid, but are not a stated rule. (M; high, reproduced; Ack: no)**
  - A folded call gets 1,000,000 steps (`spec/05_Lower.lean:2325`, a default argument) and 1,024 nested activations (`stackCapacity`, `spec/09_Semantics.lean:1119`). Exceeding either rejects the program (`[IL-Steps]`, undefined as a tag; `[C-Call]`).
  - Reproduced: compile-time recursion of depth 900 is accepted, and depth 1,100 is rejected with "trapped (stackOverflow) when run at compile time".
  - The run-time rule says depth may differ by target, so the production compiler can accept what the oracle rejects. The step unit is an evaluator step, which production Mizu, running other instructions, cannot reproduce. `roadmap.md:283` promises "deterministic `maxSteps` + `maxCallDepth`" without giving values.
  - Compile-time heap (64 KiB) is likewise a portability limit. `Entities.nestingLimit` is 1,000 (`spec/14_Entities.lean:237`), but the parser has no named limit that I found.

- **B6. No native calling convention or interoperability contract. (M; high; Ack: assigned to Phase 3 libraries)**
  - Mizu's convention is specified (`[MZ-Call]`, `mizu/specification/MizuSpecification/04_Target.lean:115`). For x86-64 there is only a legality profile: widths 1, 8, 16, 32, 64, two floats, no aggregates (`spec/08_Typing.lean:660-662`).
  - `spec/00_Philosophy.lean:159` leaves each target to its own backend. That is a legitimate deferral of System V rules. What is missing in the core is the interface: how a signature carries aggregate classification, by-value memory arguments, hidden return pointers and variadic calls. `Function` has only types, and variadics are not mentioned anywhere in the specification.
  - Attributes 17 `abi_override` and 18 `mangler_override` exist with no rule describing them.

- **B7. Debug information has no path through the graph. (M; medium-high; Ack: no)**
  - `location` is an attribute of declarations; `Node`, `Region` and `Function` have no location or entity reference (`spec/07_Schema.lean:316-360`). `compiler.meta.set_location` checks its arguments and then does nothing (`spec/05_Lower.lean:3035-3039`).
  - `.bin.doir` can carry the declaration store and the graph (`spec/12_Codec.lean:7-14`), but no rule links the two. A pass or backend reading the graph cannot recover lines, variables, or trap locations.
  - Phase 3 requires DWARF no larger than clang's (`roadmap.md:392`) and coverage relies on `region_role`, which the graph also lacks.
  - It could be solved by a side table outside the semantics. It needs deciding before Phase 2's IR.

- **B8. Diagnostics are tested by tag only, and one at a time. (M; high; Ack: no)**
  - A diagnostic is a rule, a message, and optionally a function and value (`spec/08_Typing.lean:20-27`), with no source position. `Check` stops at the first error.
  - The corpus asserts only the tag (`// rejected: RULE`), so which of several errors is reported first is an accident of evaluation order that the production compiler must copy to pass.
  - The plan wants recovery, multi-span diagnostics and an editor server, for which the oracle offers nothing.

- **B9. Versioning is exact-match, with no upgrade story. (L-M; high; Ack: yes for the rule, no for its effect)**
  - "A reader rejects every version but its own" (`spec/12_Codec.lean:168-174`); three versions have existed in three days. No language version exists for `.doir`/`.ir.doir` text or `std`.
  - `.bin.doir` is also meant to be the module and header distribution format (`roadmap.md:314`), so every schema change invalidates every shipped library. Acceptable before 1.0; no document says when that ends.

**Explicitly deferred, so not defects**

- Levels, the graph builder and passes, `[L-Pass]`, `[T-Legal]` per edge: draft step 6 (`drafts/imports-and-extensions.md:472`). It is wanted "before its pass manager is" designed in Phase 2 (`:475`), with 290 lines of budget left by the roadmap's count (`roadmap.md:205`) and about 257 by mine. This is the most likely real blocker for Phase 2.
- Object files, sections, relocations, symbols, `compiler.build` outputs (`:460`). `compiler.build` is nevertheless called the single configuration mechanism (`spec/00_Philosophy.lean:39`).
- SIMD (`roadmap.md:514`), unwinding (`:515`, `[H-Unwind]`), relaxed atomics and GPU scopes (`:83`), preemptive threads (`:513`).
- Type safety (progress and preservation) is unproved (`roadmap.md:152`).

**Checked and found adequately specified**
- Data layout: sizes, alignment, packing, unions, 64-bit pointers, little-endian (`[S-Layout]`, `[S-Field]`, `spec/08_Typing.lean:81-140`; `[MEM-Encode]`). Undefined behaviour is an explicit closed list (`[MEM-UB]`). Integer edge cases are defined or trap.
- Separate compilation at source level: imports, cycles, exports, symbol naming (`spec/11_Files.lean`, `05_Lower.lean:125-129`). What is missing is only the linker level.

### Inferences
- B1 and B2 pull opposite ways: the relation is too strict about addresses and capacities and too loose about effects. (Opinion) Both should be fixed before any engine is tested against the oracle, since `[Refine]` is what every later check compares with.
- WebAssembly met a version of this at the same place: the first mechanisation found the host-function interface unsound — [Watt slides](https://www.cl.cam.ac.uk/~caw77/slides/fmmj-conrad.pdf) (from a search summary, not re-read in full).

### Gaps
- For B3, absence is argued from the only construction site of `Global` and a text search, not from a proof that no route exists.
- For heap refusal I ran only the project's two engines, which share the limit; the failure for a real target follows from the definition of `refines`.

## Which plan assumptions look risky?

### Takeaway
The biggest schedule risks are a line budget that no longer fits the verification work, one team writing the design, the oracle and the tests, and performance goals beyond what comparable systems have shown. Severity here is judgement; cited facts are marked by their sources.

### Cited Findings

- **C1. The budget does not fit its own verification plan. (H; high on arithmetic; Ack: partly)**
  - About 19.4k of 100k is used. Adding the stated target of 65.5k-78.5k gives 85k-98k, leaving 2k-15k for `verify/` (rule verifier, `doir-tv`, register-allocation validator) and all of §4.3's proofs, for which the table has no figure (`roadmap.md:359`). `roadmap.md:347` admits "any further proof… comes out of the same room" without sizing it.
  - Local evidence of proof cost: Mizu's proofs, mostly one refinement from virtual to operation code, take 6,790 lines after a dedicated reduction from 10,343 (`roadmap.md:207`), above their own 5,000-line budget.
  - External evidence: CompCert took "100 000 lines of Coq and six person-years", and its verified chain still "ends at the generated assembly code" — [AbsInt](http://www.absint.com/compcert/structure.htm). DOIR's goal goes further, to encoding, ELF and the loader.
  - Validators need much less proof than a verified compiler, so the totals are not directly comparable. A verified validator per stage for a production-sized backend in a few thousand lines still has no precedent I found.
  - `roadmap.md:487` allots ~8-12 months to certification, with no staffing stated.

- **C2. A single oracle by the same hands as the design. (H; medium-high; Ack: no)**
  - Lean Mizu and production Mizu, the graph semantics and the corpus verdicts share one author group, so the "4-way lockstep" (`roadmap.md:302`) detects divergence, not a shared misunderstanding. B1, B2 and B4 are exactly that kind: all engines and the full corpus agree.
  - WebAssembly had a formal specification, a reference interpreter and a test suite, and independent work still found errors: Watt's mechanisation "exposed several issues with the official specification" — [CPP 2018 paper](https://www.cl.cam.ac.uk/~caw77/papers/mechanising-and-verifying-the-webassembly-specification.pdf). SpecTec found "ten errors in five proposals ready for inclusion" — [PLDI 2024](https://spiral.imperial.ac.uk/entities/publication/6acb6725-f43d-4fcd-a7b2-2ba397f75490).
  - In DOIR's favour: executable and rendered from one source is the model Wasm later adopted — [SpecTec adoption](https://webassembly.org/news/2025-03-27-spectec/).
  - Planned mitigations (DOIR-smith, Csmith, YARPGen, `roadmap.md:289, 322`) arrive in Phases 2-4. Csmith against GCC and Clang is the first truly independent check and comes in Phase 4. (Opinion) Running a small C subset against GCC, or proving progress and preservation, earlier would be cheap insurance.

- **C3. Generated-code targets exceed published RVSDG results. (M-H; high on the data; Ack: "almost no new compiler manages", `roadmap.md:421`)**
  - Phase 3 wants code within 20% of `clang -O2` and no larger than `clang -O2` and `-Os` (`roadmap.md:388-393`), from an optimizer inside a 12k-16.5k-line library row.
  - jlm, the main RVSDG compiler, reached a geometric-mean speedup of 2.70 over `-O0` on PolyBench, against 3.22 for LLVM 7 `-O3` and 2.95 without vectorization, while using `llc -O3` as its backend. That is about 16% behind `-O3`. Its text sections were about 39% larger than `-Os`, which the authors blame on naive unrolling, not on RVSDG — [Reissmann et al.](https://arxiv.org/pdf/1912.05036).
  - The gap to `-O3` came largely from missing vectorization, and DOIR's graph has no vector type (`spec/07_Schema.lean:39-46`).
  - So 20% is plausible with an LLVM-class backend; DOIR must write that backend as well.

- **C4. Instruction-selection proofs are feasible, but x86-64 breadth is unproven. (M; high; Ack: trial planned)**
  - Arrival verified 10,807 of 10,834 type instantiations of Cranelift's AArch64 rules; 27 timed out at 4 hours, mainly division, remainder and population count. SIMD and control flow are future work — [McLoughlin et al., OOPSLA 2025](https://cs.wellesley.edu/~avh/scaling-isa-preprint.pdf).
  - That covers one architecture and the Wasm-reachable subset, by a team including Cranelift engineers. DOIR's gate asks for "every x86-64 lowering rule AND byte-encoding round-trip" with SSE2, AVX2 and FMA (`roadmap.md:296-298`).
  - (Opinion) Plan for a timeout list; a gate of 100% will not hold for division.

- **C5. The x86 model is unmaintained, as the plan says. (M; high; Ack: yes, `roadmap.md:446-447`)**
  - Its repository says "Research preview. Not maintained and not accepting contributions", uses x86-TSO, and its match with real machines "is tested, not proved" — [Rattle README](https://github.com/anthropics/rattle).
  - The trial before the backend design is a good mitigation. The fallback, Sail with a trusted loader, would shrink the theorem, which `roadmap.md:438` does not say.

- **C6. Everything up to Phase 5 rests on the prototype being retired. (M-H; high on the dependency; Ack: yes, as a choice)**
  - Phases 1-3 are compiled by v1's `bin/creek`, and Phase 0.5 adds a new borrow checker and Creek wiring there (`roadmap.md:256-270`), code later thrown away or ported. Phase 3 then ports it.
  - Phase 0B already found real miscompilations: weak statics, signed-overflow and `INT_MIN / -1` bugs (`roadmap.md:249-250`). An 8,300-line program takes 57 s (`:252`). If time per line held, the 100k-line stack would take over 11 minutes per full build, before clang and sanitizers. That is an extrapolation, not a measurement.
  - Removing or shrinking Phase 0.5 would shorten the critical path; ASan and UBSan already cover much of the same class of bug during Stage 0.

- **C7. The C11 seed may be large and target-specific. (M; medium; Ack: no)**
  - Zig rejected committed C as its seed: the output was target-specific and 80 MiB. It chose a 2.6 MiB WebAssembly binary, 637 KB compressed — [Zig, "Goodbye to the C++ Implementation of Zig"](https://ziglang.org/news/goodbye-cpp/).
  - Zig also paid for two compilers: language features "had to be implemented twice". DOIR has the same period between v1 and v2 Creek.
  - DOIR's seed targets one platform and a smaller compiler, so size may be fine. No document sets a size limit, states whether the seed is committed, or says how it is refreshed when the language changes.

- **C8. Guaranteed tail calls conflict with part of the test matrix. (M; medium; Ack: partly)**
  - The seed relies on `musttail` in Clang 13+ and GCC 15+ (`doir-v2-notes.md:74`), the default build uses AddressSanitizer (`roadmap.md:23`), and bootstrap must work with both compilers (`:328`).
  - GCC 15 had errors combining the two; [bug 120608](https://gcc.gnu.org/bugzilla/show_bug.cgi?id=120608) is fixed, and [bug 121389](https://gcc.gnu.org/bugzilla/show_bug.cgi?id=121389) (`-O0` with ASan) was reported open in search results. The pages blocked direct fetching, so check their current state.
  - ASan with Clang, which the plan uses day to day, is not affected by these bugs.
  - The Phase 0B feature list (`roadmap.md:243`) does not include a `musttail` test, though Engine #1 depends on it.

- **C9. Performance budgets are set before any measurement. (L-M; high; Ack: yes, "Proposed… to be revised", `roadmap.md:364`)**
  - Some are Phase gates, such as 10 million lines/s parsing into an entity store and 2 million IR lines/s to machine code on a laptop chip (`:377, :383`). Treating them as gates rather than goals could stall Phase 2 on tuning.

### Inferences
- (Opinion) Suggested order of work before Phase 1 or 2:
  1. Fix `[Refine]`, `Host` and the address model (B1, B2), adding the two failing programs to the corpus.
  2. Add static data and bulk copy while the schema is cheap to change (B3, B4).
  3. Finish step 6 or raise its budget knowingly.
  4. State compile-time limits as rules (B5).
  5. Re-cost the 100,000 lines with a row for `verify/` and proofs (C1).
- The specification-first approach is paying off: these are found by running short programs against an executable definition, before a compiler exists.

### Gaps
- I found no reliable published size for CakeML's proofs in this pass, so no figure is given.
- No evidence was collected on MLIR; nothing here relies on it.
- Team size is not stated in the repository, so calendar estimates cannot be judged.
