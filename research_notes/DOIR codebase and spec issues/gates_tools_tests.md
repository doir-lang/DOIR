# Build, verification tooling and test corpus (DOIR2, v2 @ 612869c)

Scope: `tools/`, lakefiles, submodules, gates, `tests/`. All runs were in `/tmp/doir-audit-tools` (copy) and `/tmp/doir-audit-tools-clone` (fresh clone); the repository was not edited. Sources are repo paths at 612869c or commands run on 2026-12-22. `B` = `tools/specification/.lake/build/bin`. The machine was shared with other auditors (load average up to 33 on 12 threads), so timings are upper bounds.

**Ranked findings**

| # | Severity | Finding |
|---|---|---|
| 1 | High | The gate's no-`sorry` check never matches; a module with `sorry` prints `gate: ok` |
| 2 | High (for anyone but the author) | `grammar-check` cannot run on another machine: absolute `/home/j/Dev/DOIRprototype` dependency |
| 3 | Medium | The PEG grammar and the Lean reader accept different languages; no gate compares them |
| 4 | Medium | Self-test ignores misspelled verdict lines, misnamed files, and an empty corpus |
| 5 | Medium | 29 rule tags appear in diagnostics but have no definition in the specification |
| 6 | Medium | 52 of about 102 diagnostic tags have no reject case, against STYLE.md:217 |
| 7 | Medium | Definitions of 4 tested rules are dropped from the rendered specification |
| 8 | Medium | `specification-gate` omits `grammar-check`, no CI exists, README has no build steps |
| 9 | Low | grammar-check skips the v1 corpus and misnamed files silently; other small tool and doc issues |

## Do the build and all gates pass at 612869c, and are generated files fresh?

### Takeaway
Yes. Everything passes, both in a copy with system Lean 4.36.0 and in a fresh clone with the pinned Lean 4.37.1, and both generated files are byte-identical to fresh output. "Passes" is weaker than it looks because of findings 1 and 4.

### Cited Findings
- Commands and results, all run from `specification/`:

| Command | Toolchain / tree | Result | Wall time |
|---|---|---|---|
| `lake build` | 4.37.1 (elan), fresh clone | success | 4m11s |
| `lake -d ../tools/specification exe specification-gate` | 4.37.1, fresh clone | `227/227 pass (211 programs, 16 graphs; 124707 ms)`, `gate: ok`, exit 0 | 4m47s |
| same | 4.36.0 (`/usr/bin/lake`), copy, full rebuild | `227/227 pass (… 146912 ms)`, `gate: ok`, exit 0 | 12m46s |
| `lake -d ../tools/specification exe grammar-check` | 4.37.1, fresh clone | 387 + 505 files ok, `grammar check: ok`, exit 0 | 2m50s |
| `$B/doir-reference --self-test ../tests/programs` | 4.36.0, lighter load | 227/227 | 40s |
| `$B/render-specification` | copy | `26 modules, 226 rules` | 6.5s |

  — source: `/tmp/clonebuild.log`, `/tmp/doir-gate.log`
- pegcheck reports 42 rules (IR) and 67 rules (surface), 0 warnings, 1 fix-it verified in each — grammar-check output
- `render-specification` and `emit-schema` rewrote their files; `cmp` found both identical to the committed copies, and `git status` stayed clean — run in copy
- Controls: appending a line to `doir.specification.md`, or deleting one from `ir_schema.h`, makes the matching `--check` fail with exit 1. A wrong `// outcome:` value fails the self-test with exit 1 — run in copy
- roadmap.md:66-69 and :222-225 describe the claimed gate. Its figures (148 examples, borrow 23/23, "about 17 seconds") are dated history, so they are not counted as a defect. `borrow-reference` was deliberately removed (roadmap.md:221), but Phase 0A's gate (:66) and Phases 0.5/2/3 (:257, :301) still require it or `14_Borrow.lean`. Low, high confidence, by reading. While this audit ran, commits after 612869c brought a borrow oracle back in `tools/borrow`, so this point is probably resolved at the new HEAD; those commits were not audited. The dead `sorry` check is still present there

### Inferences
- Lean 4.36.0 is used silently when `/usr/bin/lake` precedes elan in `PATH`, despite `lean-toolchain` saying v4.37.1. No failure resulted, so this is a caution, not a defect.

### Gaps
- No clean timing on an idle machine.

## Can any gate pass vacuously?

### Takeaway
Yes. The `sorry` check is dead code, and the corpus runner and grammar-check silently ignore several kinds of author mistake.

### Cited Findings

**1. The gate accepts `sorry`. High. Confidence: certain (demonstrated). Not acknowledged; roadmap.md:66, :69 and STYLE.md:218 claim the opposite.**
- `tools/specification/SpecificationTools/SpecificationGate.lean`, `main`, searches the build output for `declaration uses 'sorry'` with straight quotes. Lean prints backticks: ``warning: declaration uses `sorry` ``. Checked on both 4.36.0 and the pinned 4.37.1.
- Reproduction: append `theorem Doir.auditBogus : (1 : Nat) = 2 := by sorry` to `13_Examples.lean` and run the gate. Output:
  ```
  warning: DoirSpecification/13_Examples.lean:283:8: declaration uses `sorry`
  ...
  227/227 pass (211 programs, 16 graphs; 128180 ms)
  gate: ok
  exit 0
  ```
- A grep finds no `sorry`, `axiom` or `native_decide` in the DOIR, Mizu or ECRS sources today, so nothing is currently hidden.
- Related gap: replacing the line with `axiom Doir.auditAxiom : (1 : Nat) = 2` gives a clean `lake build` with no warning, and the gate has no axiom check (by reading; the full gate was not run on this variant). A `#print axioms`-style check would cover both.

**4. The corpus runner ignores malformed cases. Medium. Confidence: certain (demonstrated). Not acknowledged.**
- `06_Programs.lean`, `Case.parse`: unknown `//` keys fall to `| _ => pure ()`; the kind is compared only with `reject`; accept cases need no outcome; `// host:` ignores its value. `13_Examples.lean`, `readCorpus`: files not ending in `.doir` are skipped; no minimum count is required.
- Each row was run alone through `--self-test`. The outcome used, `999:u32`, is wrong for that program:

| Mutation | Result |
|---|---|
| `// outcome: returned 999:u32` (control) | FAIL, exit 1 |
| `// outcomes: returned 999:u32` | 17/17 pass, exit 0 |
| `//outcome: returned 999:u32` (no space) | 17/17 pass, exit 0 |
| `// entry: nosuch`, no outcome line | 17/17 pass, exit 0 |
| file renamed to `….ir.dior` | skipped, 16/16, exit 0 |
| kind `rejcet` | treated as accept, passes |
| file tag `No-SuchRule` | passes |
| `// host: nonsense` | passes (always the unwinding host) |
| empty directory | `16/16 pass (0 programs…)`, exit 0 |

- Present impact: none found. A script checked all 211 cases: every accept has an outcome, and no directive is misspelled. The risk is to future tests.

**9a. grammar-check silently shrinks its corpus. Low-medium. Confidence: certain.**
- `GrammarCheck.lean`, `check`: if the v1 checkout is missing, its files are skipped with no message. `DOIR_V1=/nonexistent $B/grammar-check` reports 136 + 285 files instead of 387 + 505 and still prints `grammar check: ok`, exit 0. The header says "when the v1 checkout is present", but the output does not say it was absent.
- Misnamed files are ignored: garbage in `tests/syntax/x.accept.ir.dior` and `tests/syntax/forms.acccept.ir.doir` left the count at 136 with no complaint.
- Expected rejects are picked by file-name prefix `P-Read.` / `WF-Arg.`, ignoring the `accept` part. A valid program named `P-Read.any_valid_file.accept.ir.doir` produces `FAIL`. This is a false failure, not a false pass.

**9b. pegcheck alone checks nothing without documents. Low. Certain.**
- `app.d` compiles the grammar only on reaching the first document. `pegcheck bad.peg`, whose rule names an undefined rule, prints `pegcheck: ok`, exit 0. grammar-check always passes documents, so the real gate is unaffected.

**9c. `doir-reference` exits 0 for functions it cannot run. Low. Certain.**
- `--entry 7` on a one-function program prints `stuck: [IR-Call] no function 7`, exit 0; a surplus `--arg` prints `stuck: … wrong number of arguments`, exit 0. The header says exit 0 means "the program ran".
- The header says function 0 is the default only for `.bin.doir`; `entryIndex` also applies it to text files, so a text program without `main` runs its first function.

**Refuted suspicions**
- *Rejects pass for the wrong reason.* All 87 rejects were run and their messages read; each names the intended problem. The self-test compares only the tag, not the message.
- *Syntax rejects fail for unrelated reasons.* All 12 rejects in `tests/syntax` give a relevant diagnostic in pegcheck.
- *The `.bin.doir` repeat is skipped.* `Case.binary` returned a case for all 41 programs with more than one file.
- *Modules are missing from the build.* Every numbered module is imported by its root file.
- *Edits to `std/` go unnoticed.* `lakefile.toml` declares `../std` as an input directory, and `mizu.heap.doir` is included from `10_Machine.lean:940` (by reading only).

### Inferences
- Failing on unknown directives, unknown kinds, unknown tags and unexpected file names would close finding 4 at little cost.

### Gaps
- The 16 graph examples and Lean `#guard`s were not mutation-tested individually.

## Do the grammar and the Lean reader agree?

### Takeaway
No. The two definitions of the syntax differ on several literal and identifier forms, and no gate compares them.

### Cited Findings

**3. The PEG accepts text the Lean reader rejects. Medium. Confidence: certain. Partly acknowledged.**
- `02_Parse.lean:9` calls the reader "a direct transcription of the grammar's rules". Files in `tests/syntax` are run only through pegcheck, never through Lean.
- One-line probes. pegcheck `--accept doir_ir.peg` accepts all of them:

| Input | Lean reader | Acknowledged? |
|---|---|---|
| `αβγ : std.u32 = 2` | `[P-Read] 1:1: expected an identifier` | yes, 02_Parse header |
| `x : std.f64 = 0x1.8p1` | `[P-Read] … hexadecimal floats are not read by the reference reader` | only in the message |
| `x : std.f64 = 0x1_0p3` | `[P-Read] 1:20: expected the end of the declaration, found p` | no |
| `y : std.f64 = .5` | `[P-Read] 1:15: expected an identifier` | no |
| `"é"` | ``[P-Read] unknown escape `\u` `` | no |
| `"\101"` (octal) | ``[P-Read] unknown escape `\1` `` | no |
| `id_t : type = (_: std.u8 = z) -> std.u8` (named default) | `[P-Read] 1:28: expected a number` | no |

- The v1 files `numbers`, `literals`, `identifiers` and `function-types.accept.doir`, which grammar-check requires the v2 grammar to accept, are rejected by the reader. Other disagreements on v1 files are `[WF-Marker]` or `[V-Literal]` rules applied after parsing and are not counted.

### Inferences
- An engine built from `doir_ir.peg` would accept programs the oracle rejects. Either the grammar or the reader needs narrowing, plus a gate step that runs both over one corpus.

### Gaps
- No systematic fuzzing; the surface grammar (`doir.peg`) was compared only on `tests/syntax`, where both agree on every reject.

## Which rule tags lack tests, and which tests name undefined tags?

### Takeaway
Of 150 tags defined in the DOIR modules, 70 have no test program or graph example, though many are conceptual. More telling, 52 of 102 tags used in diagnostics have no reject case, and 29 raised tags are defined nowhere.

### Cited Findings
- Method: a script took bold `**[Tag]**` definitions from the Lean sources, file names and `// rejected:` lines from `tests/programs`, `tag :=` from `13_Examples.lean`, and tags in string literals of the numbered modules. Corpus: 124 accept, 87 reject. Counts are regex-based; treat them as within a few of exact.

**5. Diagnostics cite undefined rules. Medium. Confidence: high. Not acknowledged.**
- STYLE.md:215 says each rule is stated in the doc comment of its definition, and :217 says diagnostics carry the tag of the rule they enforce.
- Raised but defined nowhere (29): `F-Type S-Call` (written inside the message, `03_Surface.lean:231`, `:160`) and `B-Inline B-Label C-Comptime C-Interpret C-Specialize C-Valid D-Return DG-Assert F-Access FP-Call FP-Type IL-Steps IR-Call L-Erase M-Flag MEM-Access MEM-Static N-Kind N-Operand REG-Share RF-FieldPtr S-Function S-Literal V-Unique WF-Term WF-Void X-Location`. Examples: `WF-Term` at `05_Lower.lean:1477`, `C-Comptime` at `:1688`, `IR-Call` at `08_Typing.lean:208`. Of nine checked in v1's `doir.spec.md`, most appear there, so they look like leftovers from v1.
- Tests naming undefined tags (14): `B-Inline C-Comptime C-Specialize C-Splice D-Return DG-Assert F-Type FP-Call IR-Call M-Flag REG-Share S-Call S-Literal WF-Term`. Graph examples add `RV-Gamma` and `N-Operand`. `Overload-None`, `Overload-Tie` and `Short-Names` are library-defined and fine.
- Cross-references to undefined tags that are never raised include `S-ToRuntime` (6 places), `R-Merge`, `A-Bind`, `C-Constant`, `C-FnType`, `B-Scope`, `C-Term`, `R-Param`, `F-Forward`, `C-RuntimeParam`, `IR-Verify`, `T-Optional`, `S-Numeric` and `BIN-RoundTrip`.

**6. Rejection paths without a reject case. Medium. Confidence: high. Known as a goal: roadmap.md:303 plans 100% accept and reject coverage in Phase 3, but STYLE.md:217 already requires a program "for each rule a program can break".**
- No reject program, graph reject or `T-Legal`/`L-Erase` guard (52): `AT-Derived AT-Type B-Collect B-Defer B-Label B-Loop B-Result B-Return C-Compiles C-Hook C-Inline C-Interpret C-Service C-ToRuntime C-Valid DG-Report E-Declaration E-Of F-Access F-Default F-Pack FP-Call FP-Type I-ThisFile IL-Steps IR-Call IR-Op M-Flag M-Lower MEM-Access MEM-Stack MEM-Static N-Convert N-Kind OS-Heap OS-Thread R-Qual R-Value RF-FieldPtr S-Field S-Function T-Machine TF-Construct TF-Resolve V-Constant V-Unique WF-Result WF-Symbols WF-Ty WF-Void X-Location X-Lower`. Some are internal-consistency errors no program should reach (such as `IR-Op` "unreachable opcode class").
- Reachable from ordinary source, confirmed by probe: `F-Default` (surplus argument), `B-Label` (jump to an unknown label), `N-Kind` (`bitwise_and` on f32), `FP-Type` (function pointer of `std.u32`).
- `C-Hook` and `T-Machine` do have files named `*.reject`, but none raises that tag. In 27 of 87 rejects the file's tag differs from the rule raised; the five `T-Machine` rejects raise `M-Term`, `T-Tier`, `WF-Order`, `REG-Share` and `WF-Type`. By design the name can be the topic, but counting by file name overstates coverage.

**Defined tags with no program or graph example (70)**
- `AT-Core AT-Flags AT-Type B-Result BIN-Import BIN-Layout BIN-Version C-Service C-ToRuntime C-Value E-Declaration E-Of E-RoundTrip F-Forms Goal-Certified Goal-Meaning Goal-Mizu H-Det H-Det-Run H-Fuel IR-Exec IR-Freeze IR-Func IR-Module IR-Op IR-Pure-Address IR-Pure-Effect IR-Run IR-Type M-Heap M-Inst M-Lower M-Refine M-Run M-Select M-Value MEM-Encode MEM-Init P-RoundTrip R-Qual R-Value RV-Call RV-Eval-Node RV-Eval-Region Refine Refine-Threads S-Field S-Hoist S-Layout S-Nominal STD-Compiler STD-Const STD-Prim STD-Types Schema-Single T-Legal TF-Resolve V-Constant WF-Module WF-Result WF-Symbols WF-Ty X-Build X-Call X-Function X-Local X-Lower X-Suffix X-Tier X-Value`
- Many of these are exercised indirectly by every program (`X-Lower`, `IR-Run`, `M-Refine`, `BIN-Import`, `E-RoundTrip`), by proofs (`IR-Pure-Effect`, `H-Fuel`) or by `#guard` (`T-Legal`, `BIN-Version`). "No test" here means no test keyed to the tag.

**Tags with only one kind of case (by file name or rule raised, corpus only)**
- Accept only: `A-Res AT-Derived B-Collect B-Defer B-Loop B-Return C-Compiles C-Inline C-Splice D-Assert F-Default F-Pack FP-Call H-Event H-Stack H-Unwind I-Once I-Symbol I-ThisFile IR-Call IR-Pure M-Flag MEM-Atomic MEM-Expose MEM-Fence MEM-Ptr MEM-Race MEM-Synchronize MEM-UB N-Div N-Float N-FloatConvert N-Shift OS-Heap OS-Thread S-Block S-Type STD-Source TF-Construct Trap`. For run-time rules (`N-*`, `MEM-*`, `H-*`, `OS-*`, `Trap`) a compile-time reject mostly does not apply.
- Reject only: `AT-Library C-Comptime C-Specialize C-Type D-Return DG-Report F-Type I-Cycle M-Freeze M-Term P-Read Q-Cycle REG-Share S-Call S-Literal S-Location T-Tier TF-Name V-Move WF-Arg WF-Atomic WF-Marker WF-Order WF-Term WF-ToRuntime WF-Type WF-Unique WF-Val` (plus the three library tags). `WF-Atomic` has three rejects; valid atomics are covered under `MEM-Atomic`. `V-Move` has no accepted program that moves a value correctly under that tag.
- Already acknowledged: no program depends on thread switching around a host call, so `yield` in generated host functions is untested (roadmap.md:217).

**7. Rendered specification drops rule definitions. Medium. Confidence: certain. Not acknowledged.**
- `RenderSpecification.lean`, `rule?`, keeps a declaration's doc comment only if it *begins* with a tag. These appear later in a comment, so the definition is absent from `doir.specification.md`: `[I-Export]` (`05_Lower.lean:203`, `:288`), `[R-Open]` (`:204`), `[M-Freeze]` (`:530`), `[AT-Library]` (`:1944`). `AT-Library` does not appear in the rendered file at all. All four have reject programs. `render-specification --check` cannot notice, since it compares the renderer with itself.
- 17 rendered headings have an empty title, such as `### **[S-Type] **` (`doir.specification.md:379`; also :470, :940, :988, :1037, :2235, :2695, :6787), and five tags have several headings (`S-Type`, `STD-Types`, `STD-Prim`, `X-Lower`, `IR-Pure-Effect`). `**[Tag]** text` in the source causes the empty titles. Low.

### Inferences
- A small gate step could enforce: every raised, tested or referenced tag is defined exactly once and rendered.

### Gaps
- Each of the 52 paths was not checked for reachability; only the four above were confirmed.

## Is a fresh clone buildable?

### Takeaway
The specification and its gate, yes. `grammar-check`, only on the author's machine. Nothing tells a newcomer how to build.

### Cited Findings
- `git clone -b v2` plus `git submodule update --init` worked; both submodules came from GitHub at the pinned commits, which are the current heads of `mizu:verified` (df809df) and `libECRS:V2` (b731627). `lake build` and the gate then passed on Lean 4.37.1 — `/tmp/clonebuild.log`, `git ls-remote`

**2. `grammar-check` needs the author's directories. High for any other machine or CI, no effect locally. Confidence: certain. The absolute path is not listed as a problem in the docs.**
- `tools/pegcheck/dub.json:6`: `"libparse": { "path": "/home/j/Dev/DOIRprototype/libparse" }`. libparse is not a submodule. `GrammarCheck.lean:101` also defaults the v1 corpus to `/home/j/Dev/DOIRprototype/DOIR`, and its `PATH` adds `$HOME/Dev/Packages/ldc/build/install/bin`.
- Reproduction: in the fresh clone, hide the directory with `bwrap --dev-bind / / --tmpfs /home/j/Dev/DOIRprototype …/grammar-check`:
  ```
  Error No package file found in /home/j/Dev/DOIRprototype/libparse/, expected one of dub.json/dub.sdl/package.json
  grammar check: pegcheck does not build
  exit 1
  ```
- It fails loudly, not vacuously. `github.com/doir-lang/{libparse,libfp,libdiagnose,bc-threads}` all answer `git ls-remote`, so a submodule or pinned dependency looks possible.
- `dub.selections.json` is ignored by `.gitignore:5`, so nothing records which libparse commit the grammars were checked against. The clone built without it.

**8. The gates are not tied together or automated. Medium. Confidence: certain. Partly acknowledged.**
- `SpecificationGate.lean` runs emit-schema, render-specification and the self-test, not `grammar-check`. Its header says "a change is done only when it prints `gate: ok`" (STYLE.md:218 says the same), so a grammar edit that breaks the PEG can still count as done. By reading only.
- There is no `.github` directory or other CI configuration. `EmitSchema.lean`'s header says `--check` exists "so CI catches a schema edited without regenerating". roadmap.md:270 plans CI gates "from day 1" of Phase 1, so CI is planned work; the gap is that present-tense comments rely on it.
- `README.md` is 108 bytes, licence only: no mention of `--recurse-submodules`, elan, the working directory (`specification/`) or the gate commands. The commands are in STYLE.md:218 and roadmap.md:220; elan is mentioned at roadmap.md:57.

**9d. Documentation contradictions. Low. Confidence: certain, by reading.**
- STYLE.md:201 says never hard-wrap a sentence, including Lean doc comments, and the gate enforces that. STYLE.md:216 says Lean doc comments wrap at 92 columns, "the one place prose is hard-wrapped". Following :216 fails the gate.
- STYLE.md:217 puts worked programs in `06_Programs.lean`; they live in `tests/programs`.
- STYLE.md:214 says modules are numbered in reading order and imported in that order. `DoirSpecification.lean` imports `14_Entities` before `05_Lower`, and `06_Programs` after `12_Codec`.
- roadmap.md:7 links to `file:///home/j/…` and `t3-thread://…`, which no other reader can open.

### Inferences
- Making libparse a pinned submodule and adding `grammar-check` to the gate would make a one-command CI job possible.

### Gaps
- Not tested on a separate machine or OS; the clone shared this machine's elan toolchain, dub cache and git credentials, so public access to the repositories was not proven.
