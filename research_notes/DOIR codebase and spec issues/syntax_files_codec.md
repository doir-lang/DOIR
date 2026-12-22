# Syntax, parsing, surface language, files and binary codec

Audited: v2 at `612869c`, in a scratch copy (`/tmp/doir-audit-syntax/DOIR2`), 2026-12-22.
Paths are relative to the repository; `NN_X.lean` means `specification/DoirSpecification/NN_X.lean`.
"Lean" = `doir-reference`. "PEG" = `tools/pegcheck/bin/pegcheck` with `doir_ir.peg` (plus `doir.peg --start=plus_program` for surface).
All outputs below were observed unless marked "by reading only".
The repository's own `grammar-check` passes (387 IR files, 505 surface files), so none of this is caught by CI.

Ranking (most important first):

| # | Finding | Severity | Confidence | Acknowledged? |
| --- | --- | --- | --- | --- |
| 1 | String constants are corrupted by rendering and by `.bin.doir` | high | certain | no; contradicts `[P-RoundTrip]`, `[E-RoundTrip]`, `[BIN-Import]` |
| 2 | Surface files reject function bodies written in IR form | medium-high | certain | no; contradicts `03_Surface:6` |
| 3 | A type call in a generic signature is hoisted out of its scope and captures an outer name | high | certain | no |
| 4 | Octal escapes: PEG reads one byte, Lean silently reads another | medium-high | certain | no |
| 5 | One file reached by two paths becomes two files | medium | certain | partly: `..` resolved in text is documented |
| 6 | Import path lookup differs from ordinary lookup, and can load the wrong file | medium | certain | no |
| 7 | More PEG/Lean/prose disagreements (table) | medium | certain | only Unicode identifiers and hex floats |
| 8 | Exponential parse time on malformed surface text | medium | certain | no |
| 9 | Hostile `.bin.doir`: exponential signature expansion, names never validated | medium | certain | no |
| 10 | Errors after parsing give no file, line or name; signature errors point to the wrong place | medium | certain | no |
| 11 | `(x : T)` is a function type, not an annotation | medium | certain | no |
| 12 | Low-severity items | low | see each | no |

## Where do the PEG grammars, the Lean parser and the prose disagree?

### Takeaway
They disagree on escapes, character literals, floats, default values, `tail`, and line breaks. `[P-Read]` says the parser reads the text that matches the grammar, and `02_Parse.lean:7` calls it "a direct transcription". Two disagreements (octal escapes, over-long `\x`) are silent: the program is accepted with other bytes. `grammar-check` never compares the two readers.

### Cited Findings

- **F4. Octal escapes are silently misread (medium-high).** `doir_ir.peg` `StringChar` accepts `'\\' [0-7]+` as one character. `02_Parse.lean:104-121` knows only `\0`, so the remaining digits become text. Repro: `s : std.byte_pointer = "\033[0m"`, then load byte 0 and byte 1. PEG: `ok`. Lean: `returned 0:u8` and `returned 51:u8` (`'3'`), where byte 0 should be 27. The value of an octal escape is not stated in any prose found. — [doir_ir.peg `StringChar`](../../doir_ir.peg), [02_Parse.lean:104](../../specification/DoirSpecification/02_Parse.lean)
- **`\x` takes any number of digits and keeps the low byte (medium).** `"\x1234"` byte 0 is `52:u8` (0x34); no error. PEG also accepts `HexDigit+`, so only the truncation at `02_Parse.lean:122` (`UInt8.ofNat code`) is Lean's. This is also the cause of F1. — [02_Parse.lean:108-122](../../specification/DoirSpecification/02_Parse.lean)
- **F7. Table of other disagreements.** Every row was run through both readers.

| Text | PEG | Lean | Note |
| --- | --- | --- | --- |
| `"é"`, `'é'` | ok | `[P-Read] unknown escape \u` | `\u`, `\U` missing in Lean |
| `'\012'`, `'\xe9'` | ok | `a character constant holds one character` | a character is decoded as UTF-8 bytes in Lean |
| `'"'` | FAIL syntax error | accepted (value 34) | `StringChar` excludes `"` even inside `'…'` |
| `'''` | ok | rejected | `StringChar` allows an unescaped `'` |
| `.5`, `-.5` | ok | `expected an identifier` | `value`, `02_Parse.lean:343`, needs a digit first; `number` itself would read them |
| `0x1.8p1`, `0x1p3` | ok | rejected | the first message says so; `01_Syntax:33` says floats are decimal only, so the grammar is wider than the abstract syntax. `0x1p3` gives an unrelated message (found `p`) |
| `f : (x: std.u32 = one) -> …` | ok | `expected a number` | `Parameter` allows `default:(Constant / Path)`; `Param` in `01_Syntax:55-59` holds only a `Literal` |
| surface: parameter named `tail`, passed as `id(tail)` | ok | `[P-Read] 2:45: expected an identifier` | `plusModifier` (`03_Surface:79`) does not check that a callee follows, as it does for `inline` and `flatten`, and as `doir.peg` does for all three |
| surface: `x : std.u32` newline `= 5` | ok | `expected an identifier` | Lean's IR reader accepts this split (`02_Parse:396` uses `ws`), its surface reader does not (`03_Surface:225`) |
| surface: `f := (x: std.u32)` newline `-> std.u32` newline `=> x` | FAIL | accepted, runs | `parenthesized` uses `ws`; PEG skips only `wsc` before `=>` |
| `(a: comptime.x)` with `comptime` a namespace | ok | `expected an identifier` | the grammar comment promises `comptime` "stays a name elsewhere" |
| no-break space between tokens | ok | `expected an identifier` | PEG uses `\p{White_Space}`; `02_Parse:11-12` admits only that Unicode *identifiers* are missing |

- **A call split over lines means two things (medium).** `x : std.u32 = f` newline `()` is one call in IR (both PEG `Call <- Path _ Arguments` and `02_Parse:349` cross the newline). In a surface file it is two statements: `x` bound to the function `f`, then the expression `()`. PEG surface says `ok`; Lean gives `[WF-Type] the value of x is a function`. — [03_Surface.lean:149-163](../../specification/DoirSpecification/03_Surface.lean)
- **`[WF-Arg]` is not given for a nested call (low).** `std.add(a, std.add(a, a))` in IR gives ``[P-Read] 2:34: expected `)` ``. The grammar and the rule's own text ("a constant, a block or another call") promise the `[WF-Arg]` message. `argument` (`02_Parse:322`) checks only constants and blocks. The corpus case `WF-Arg.nested_call_argument` passes only because its first bad argument is a constant.
- **`grammar-check` cannot find these.** It runs only pegcheck on the corpus; it never runs the Lean parser on `tests/syntax` or compares verdicts. — [GrammarCheck.lean](../../tools/specification/SpecificationTools/GrammarCheck.lean)
- **Cases that agree** (checked): `INT_MIN` for i64 accepted, one below rejected with `[V-Literal]`; 9223372036854775808 fits `i64` as a bit pattern (deliberate, see corpus `V-Literal.ff_is_minus_one_on_i8`); `300 : u8` rejected; `-0x80 : i8`; `00.5`; `5.`; `1__0` and `1_` rejected; `0XFF` rejected; CRLF, lone CR, empty file, nested comments, `#` comments; BOM rejected; invalid UTF-8 rejected; left-associative infix (`10 - 3 - 2 = 5`), infix binds tighter than `|>`.

### Inferences
- The production RD parser is meant to match this specification (roadmap Phase 2), so each row needs a decision about which side is right. A differential run of both readers over `tests/syntax` plus a small edge-case corpus would keep them together.

### Gaps
- Unicode identifiers were not explored beyond confirming the documented gap (`é` rejected by Lean, accepted by PEG).
- The PEG's own tree shapes were not compared with Lean's trees, only accept/reject and, where run, the resulting value.

## Does the parser have silent misparses, bad locations, or performance problems?

### Takeaway
There are no crashes on deep input, but one surface form is misread by design, a 132-byte malformed line takes seconds and a slightly longer one minutes, and error positions are lost in the two places users will hit most.

### Cited Findings

- **F11. `(x : T)` is read as a function type (medium).** `parenthesized` tries a signature first (`03_Surface:125-134`; `doir.peg` `primary` has the same order), so a name in parentheses with an annotation is a one-parameter function type. Repro: `x := (5 : std.u32)`, then `(x : std.u32)` as a body's last line gives ``[WF-Val] `%"surface 0"` has a function type as its value``; as an argument, `id((x : std.u32))` gives `[WF-Type] the returned value has type type`. `(5 : std.u32)` works. The table at `03_Surface:18` shows only a constant and does not mention the exception. Similarly `()` is a function type.
- **F8. Exponential time on malformed surface text (medium).** `attempt functionSig` followed by a re-read as `paren_expr` doubles the work per level. Input: `x := ` + `(a : f(` × n + `!`. Measured: n=14 0.5 s, 16 0.8 s, 17 1.6 s, 18 3.2 s (132 bytes; 44 s in a loaded run), 22 more than 100 s. This is roughly a doubling per level; timings are noisy because other work ran at the same time. Valid deep nesting is linear: 100,000 nested parentheses parse in 0.6 s, 100,000 nested comments in 0.2 s. An editor feeding incomplete text to a parser transcribed from this one would hang. — [03_Surface.lean:126](../../specification/DoirSpecification/03_Surface.lean)
- **Pegcheck itself crashes on the same input.** With n=12, pegcheck aborts: `realloc(): invalid next size`, exit −6. The bug is in the external libparse or in `tools/pegcheck/source/app.d`, not in the grammar (cause not investigated); it was producing 128 diagnostics at n=8. A heap corruption in the checker makes a pass or fail verdict on malformed input unreliable.
- **F10a. Errors inside a signature are reported at the wrong place (medium).** `f := (x: std.u32, y: compiler.types.pointer(3 4)) -> std.u32 => x` gives ``[P-Read] 1:17: expected `)` ``, the comma after the first parameter; the real error is at column 47 (PEG reports 47). `y std.u32` (missing colon) also gives 1:17. `attempt` discards the deeper error (`02_Parse:49-51`), then the parenthesized-expression reading fails earlier.
- **F10b. Errors after parsing have no location at all (medium).** `Diag` is a rule and a message. Repro: main imports `a.doir`, whose line 4 has `y : std.u8 = 300`. Output in full: `rejected [V-Literal] 300 does not fit a 8-bit integer`: no file, line or declaration. An undefined name in the imported file is reported the same way. Parse errors do name the imported file (`a.doir:2:5`). Messages also expose generated names, such as `` the constant bound to `%"surface 5"` needs its type written``.
- **Lone CR line endings (low).** They end lines for the grammar and parser, but `lineColumn` (`02_Parse:404`) counts only `\n`, so an error on the third line is reported at `1:51`; pegcheck reports `3:4`.
- **An empty raw string cannot be written, nor one starting with a quote (low).** `""""""` opens a six-quote string (`unterminated raw string`, reported at end of file rather than at the opening). Both readers agree; the prose does not warn.
- **Quadratic/worse in lowering, not parsing (low).** An infix chain of 400, 800, 1600 operators takes 0.6, 1.9, 12.3 s. Namespaces nested 200, 300 deep take 1.3 and 6.3 s and 400 did not end in 60 s, while parse-only for 400 took 2 s. Acceptable for a reference, but it limits fuzzing.

### Inferences
- F10b matters more than its class suggests: the corpus compares only rule names, so nothing pushes the specification to say where an error is, and the compiler has no oracle for locations.

### Gaps
- Whether libparse or pegcheck owns the heap corruption.

## Does 12_Codec round-trip all programs and handle hostile input safely?

### Takeaway
No to the first: ordinary non-ASCII strings change when a file is written as `.bin.doir`. The byte layer is robust against truncation and bad counts, but the program inside the store is not validated, and a 1.4 kB file hangs the reader.

### Cited Findings

- **F1. String constants are silently corrupted (high).** `escapeByte` (`01_Syntax:226-230`) writes a non-printing byte as `\x` and two digits, but the reader takes all following hex digits (`02_Parse:108-120`) and keeps the low byte. Any byte ≥ 0x7F or unlisted control byte followed by one of `0-9a-fA-F` is damaged, and characters are lost.
  - `s : std.byte_pointer = "éa"` renders as `"\xc3\xa9a"` and reads back as `"\xc3\x9a"`; `roundTrips` is `false` for both `Parse.roundTrips` (`[P-RoundTrip]`) and `Entities.roundTrips` (`[E-RoundTrip]`). `"\0a"` reads back as `"\n"`.
  - End to end: a library exporting `"éa"`, converted by `doir-reference --write-binary` with exit 0 and no message. Bytes 0..2 through `import strlib.ir.doir`: 195, 169, 97. Through `import strlib.bin.doir`: **195, 154, 0**. This is a miscompile, and contradicts `[BIN-Import]` ("a program means the same").
  - It reaches `.bin.doir` because `14_Entities:115` stores a constant as its rendered text. Not caught because the corpus check of `[E-RoundTrip]` has no such string. `"café bar"` survives by luck (a space follows).
- **F1b. Quoted identifiers do not round-trip either (medium).** `identifier` decodes escapes in `%"…"` and stores the raw characters (`02_Parse:128-131`), and `render` writes them back without escaping. `%"a\"b" : std.u32 = 1`, used by a function, works when imported as `.ir.doir` (`returned 1:u32`). `--write-binary` succeeds, and importing the result gives ``[E-Declaration] entity 9 has the path `%"a"b"`, which does not read``. The same happens for newline; a backslash name fails `[P-RoundTrip]` too.
- **F9a. Exponential expansion of shared signatures (medium).** `Reading.type` (`14_Entities:196`) expands the type graph as a tree. A chain of n `signature` entities whose result and parameter are both the next one doubles per level. The store is `wellFormed`. Importing: n=16 3.6 s, 18 9.3 s, 20 16.7 s, 40 (a **1,389-byte** file) did not end in 30 s. `nestingLimit` (1000) bounds depth, not work. Contradicts the intent of `[EC-Read]`, "a damaged or hostile file is refused with an error rather than believed", as extended to declarations.
- **F9b. Names are not validated (medium-low).** `Reading.name` takes any UTF-8 text. A crafted declaration named `not a name; x : std.u8 = 1` is accepted by `toProgram`, and rendering the program gives `export not a name; x : std.u8 = 1 : std.u32 = 5`, so text dumped from a binary can contain injected declarations. Paths and constants, by contrast, are re-parsed. Whether it can clash with symbols was not tested.
- **Unknown `flags` are ignored (low).** Flags 3 (export and unexport) reads as no visibility; any nonzero flags on the file entity mean surface DOIR (`14_Entities:254`), not only the `implicit_stages` bit. So a flag added later would silently turn on implicit stage crossing.
- **Store and graph need not agree, and nothing says so (medium-low).** A file whose store has `main : () -> void` and whose graph has `main` returning 42 decodes and runs: `returned 42:u32`. An importer would see the other program. `[BIN-Layout]` says "either may be empty" but gives no rule for both present. Relatedly, `--write-binary` never writes a graph, so running its output gives ``no function `main` `` though the program has one.
- **`schemaVersion` does not version the declaration layout (low).** Version 3 was set in `6069b83`; since then field `type` of `parameter` was renamed `type_entity` (`dc653e4`) and `call_hook` was added (`e77ca36`), with the version still 3. `[BIN-Version]` says a reader "reads exactly its own schema version". A file from before the rename is version 3 but would be refused with "the component `parameter` is declared in two ways" (by reading `Schema.adopt`), not `[BIN-Version]`. `[IR-Freeze]` guards only opcodes with a fingerprint.
- **Numbers have many encodings (low).** Version 3 written `83 80 00` is accepted. `[EC-Layout]` says equal stores are written as the same bytes, but a reader does not require it, so byte-level caching or signing of files is not canonical. Decoding a long LEB128 number is quadratic: 25k, 50k, 100k bytes of `0xff` took 0.16, 0.58, 2.56 s; there is no length bound. (A run that included a 1 MB number was stopped after about 13 CPU-minutes; output was buffered, so that this case was the slow one is inferred.)
- **What held.** Every truncation of a 744-byte sample file (store, one aggregate, one global) was refused; 3,611 single-byte mutations gave 2,052 refusals, 1,559 decodes (934 refused later as programs, 625 readable) and no crash or hang. A count of 2^64, a `made` of 2^64, version 4, 200,000 nested thetas, a signature cycle, a self-parent and a trailing file cut gave clean errors.
- **The wire format is specified.** LEB128 throughout, so there are no endianness or alignment questions; tags, magic, version and end-of-file rule are written in `[BIN-Layout]`, `[EC-Layout]` and `[EC-Bytes]`. — [12_Codec.lean](../../specification/DoirSpecification/12_Codec.lean), [02_Bytes.lean](../../libECRS/specification/EcrsSpecification/02_Bytes.lean)

### Inferences
- F1 needs only a small fix (read exactly two digits after `\x`, matching the renderer, and change the grammar), but it changes the meaning of source strings, so it is best decided before the production parser exists. Storing constant bytes rather than text would also remove it from the binary path.

### Gaps
- Not tested: whether a module with a hostile graph can crash `verifyModule` (another auditor's area).

## Do import, export, paste, default and extern rules have holes?

### Takeaway
File identity is the spelling of the path, so a type can become two types; and paths are looked up by a second, weaker lookup that can pick a different file from the one ordinary name lookup means.

### Cited Findings

- **F5. One file, two identities (medium).** `resolvePath` (`11_Files:31`) works in text and never makes a path absolute. Main imports `a.doir` as `a` and the same file as `b`, then calls `b.rd(a.mk())`:
  - `./x/../a.doir`: works, `returned 7:u32`.
  - `/abs/dir/a.doir`, or `../dir/a.doir`: `[WF-Type] the argument for a has type aggregate #0, where aggregate #1 is expected`.
  - This breaks `[I-Once]` ("Every import of a file names the same declarations, so a type reached along two routes is one type") and the heading "A path names one file". Its compile-time lines would also run twice.
- **Symbolic links (low; documented choice).** With `lib -> real/deep`, `lib/../a.doir` opens `./a.doir`, while the operating system opens `real/a.doir` (observed: reference returned 1, OS file holds 2). `[I-Path]` says `..` is "worked out in the text", so this is by design, but the consequence is not mentioned.
- **F6. A path constant is not looked up as other names are (medium).** `literalNamed` (`11_Files:46`) searches only the single block being expanded and those around it.
  - *Wrong file, silently.* Root has `p = "a.doir"`; `n` is opened once with `p = "b.doir"` and again with `compiler.paste(p)`. Result: `returned 1:u32`, i.e. **a.doir**. Ordinary lookup in the same shape (`p` read by a function in the second opening) gives the `p` of `n` (`returned 2:u32`), as `[R-Merge]` requires. With no outer `p` the program is rejected: `` `p` is not declared here``.
  - *Pasted constants are invisible.* `paths.doir` holds `p : std.byte_pointer = "a.doir"`; main pastes it and imports `p`: ``[I-Path] `p` is not declared here``. `[I-Paste]` says pasted declarations "see its names and are seen by them".
  - `[I-Path]` says "in the blocks around the line", which can be read as excusing this, but it states neither exception.
- **Accepted garbage (low-medium).** `n : namespace = compiler.import.nonsense.more(p)` and `_ : _ = compiler.paste.nonsense(p)` are accepted and behave as `import` and `paste` (`returned 1:u32`): the patterns at `11_Files:144` and `:152` match any callee starting with `compiler.paste` or `compiler.import`. A misspelt or future `compiler.import.*` would silently be a plain import.
- **Importing a folder crashes the tool (low).** A path naming a directory gives `uncaught exception: inappropriate type (error code: 21, illegal operation on a directory)` instead of `[I-Path]`: `DoirReference.lean` `read` tests `pathExists`, not that it is a file.
- **A file with no suffix (low).** Importing `lib/foo` reports that nothing reads the language `` `lib/foo` ``: `(file.splitOn ".").getLast!` returns the whole path (`11_Files:93`).
- **What held.** Cycles, including through an absolute path back to the root when the root was run by absolute path, give `[Q-Cycle]`. Alias cycles are found. Importing one file twice into one namespace is accepted, as `[I-Merge]` says. `compiler.paste` in a function body and imports in a type body are rejected. A wrongly typed path constant is rejected later.

### Inferences
- A cycle written with a mix of relative and absolute paths would be found only after a second trip round, since the first repeat has another spelling (by reading `checkCircle`).

### Gaps
- `[I-Default]` and `[I-Extern]` order dependence was not attacked beyond the corpus, which covers both orders.

## Is the surface-to-IR translation hygienic, and does it preserve evaluation order?

### Takeaway
Order is preserved. Hygiene is not: hoisting a type call out of a generic signature moves it out of the scope of the type parameter, so it fails or means something else. Also, surface DOIR is not a superset of DOIR IR as claimed.

### Cited Findings

- **F3. Hoisted signature types capture outer names (high).** `lowerSig` (`03_Surface:323-336`, `[S-Type]`) puts `t : type = compiler.types.pointer(T)` on the line *before* the function, where the parameter `T` is not in scope.
  - *Without an outer `T`:* `f : (T: deduced type, p: compiler.types.pointer(T)) -> T => std.pointers.load(p)` is rejected with ``[R-Unqual] nothing named `T` is bound here``. The most natural generic pointer signature cannot be written, and the message does not say why.
  - *With an outer `T : alias = std.u8`:* it silently means the outer one. `f : (T: deduced type, v: T, p: compiler.types.pointer(T)) -> T => v` called as `f((5 : std.u32), c)` with `c` a **u8** pointer is accepted: `returned 5:u32`, though `T` is `u32`. The correct call, with a `u32` pointer, is rejected: `has type compiler.types.pointer(std.u32), where compiler.types.pointer(std.u8) is expected`.
  - The result type has the same capture.
  - Tried to refute: IR cannot express a dependent parameter type either (`[TF-Name]`), and the known idiom is a separate deduced parameter plus `[D-Assert]`. So the limit is partly intended, but the capture is not described anywhere found, and `03_Surface:22` says the sugar works for `p : compiler.types.pointer(T)`.
- **F2. Surface DOIR rejects IR-form bodies (medium-high).** `03_Surface:6`: "Surface DOIR is DOIR IR with expressions"; `GrammarCheck.lean`: "The surface accepts all DOIR IR text". But `stmts` recognizes a terminator only as a bare expression. A body ending in `_ : _ = compiler.return(a)` or `_ := compiler.return(a)` gets a second `compiler.return(nothing)` appended.
  - Minimal: `main : (a: std.u32) -> std.u32 = {` / `_ : _ = compiler.return(a)` / `}` in a `.doir` file gives ``[WF-Term] nothing may follow the terminator `compiler.return` in its block``. Written `compiler.return(a)` it returns 3.
  - Scale: renaming each of the 124 single-file `tests/programs/*.ir.doir` to `.doir` changes the output of **93**; nearly all are this error. A few are machine-code bodies (`[WF-Type] this function returns a value`), and `WF-Term.block_without_terminator` becomes accepted, which is expected of the sugar.
  - `[S-Block]` itself says "a body that ends with a terminator ends there", so the code (`03_Surface:465`) contradicts its own rule.
- **Generated lines name `std.*` and `compiler.*` by ordinary lookup (low-medium).** `<file:line:column>` becomes constants of type `std.u32`. In a namespace that has its own `std` with `u32 : type = { a : std.u8 }`, adding a location turns a valid function into `[V-Literal] the constant 1 cannot have type aggregate #0`. `[STD-Source]` explicitly allows a program its own `std`, and `[X-Location]` says a location changes nothing. Parameters named `std` or `compiler` do *not* break generated lines (tested).
- **`std.if` is special only when spelled so (low).** `if : alias = std.if`, then `if(c, { a }, { 0 })` is rejected with `[S-Literal]`, while `std.if(…)` returns 1: `lineFor` and `stmts` compare the text (`03_Surface:373`, `:457`). An alias is otherwise "another name for a binding".
- **Evaluation order holds.** `std.add(t(a), t(b)) \`std.add\` t(c) |> std.add(t(d))` with a tracing `t` gives trace 1, 2, 3, 4 and 10.
- **Surface temporaries.** `%"surface N"` clashes with a user's name of that spelling are acknowledged at `03_Surface:25`; a deliberate `%"surface 0"` at the root caused no error in the one case tried. Pasted files continue the numbering and binaries are renamed by file.

### Inferences
- F3 could be fixed by hoisting into the function when the type mentions a parameter (matching `[D-Assert]`), or at least by rejecting a signature type call that names one of the signature's own parameters.

### Gaps
- Field types were tested for the same capture only lightly: a field named like an outer type did not produce an error, and its meaning was not inspected.

## Refuted suspicions

### Takeaway
These were tested because the code looked risky, and they held.

### Cited Findings
- Huge float exponents (`1e100000000`, `1e-100000000`) do not hang; constants were processed in 0.4 s.
- Deep nesting does not overflow the parser's stack (100,000 parentheses; 100,000 comments).
- Parent cycles and self-reference in a store do not loop; `nestingLimit` stops them or they are unreachable. Unreachable entities are silently ignored.
- `\0` inside an import path does not truncate it.
- Quoted and plain names do not collide: `%"a.b"` is one segment.
- 4,000 root constants (5.6 s) and a 4,000-line body (0.5 s) show no quadratic blow-up of note.

### Inferences
- None.

### Gaps
- The full `--self-test` was not run; only individual programs and `grammar-check`.
