/-!
# `grammar-check`

Checks the libparse grammars `doir_ir.peg` (DOIR IR, `.ir.doir`) and `doir.peg` (the DOIR surface overlay, `.doir`): both load and compile with no linter warnings, their `@fix-it` blocks verify, every accepted file parses with no diagnostics and reprints byte for byte, and every rejected file produces a diagnostic.
Run it from `specification/`.

Corpus: `tests/syntax`, the worked programs of `tests/programs`, `std/`, and, when the v1 checkout is present (`DOIR_V1`, by default `/home/j/Dev/DOIRprototype/DOIR`), its syntax and conformance tests and its `.doirp` programs.

The checker itself, `tools/pegcheck`, is still a D program built with dub and LDC.
-/

namespace Doir.GrammarCheck

/-- Every file under `directory` whose name satisfies `keep`, skipping directories `skip` rejects, sorted. -/
partial def filesUnder (directory : System.FilePath) (keep : String → Bool)
    (skip : System.FilePath → Bool := fun _ => false) : IO (Array System.FilePath) := do
  if !(← directory.isDir) then return #[]
  let mut found := #[]
  for entry in ← directory.readDir do
    if ← entry.path.isDir then
      unless skip entry.path do found := found ++ (← filesUnder entry.path keep skip)
    else if keep entry.fileName then found := found.push entry.path
  return found.qsort (·.toString < ·.toString)

def isDigit (c : Char) : Bool := c.isDigit

/-- Whether `text` has `= inline x`, `= flatten x` or `= tail x`: the call modifiers v2 dropped from the text, which writes them as `compiler.calls.*` calls. -/
def usesCallModifier (text : String) : Bool :=
  (text.splitOn "=").drop 1 |>.any fun after =>
    let rest := after.toList.dropWhile Char.isWhitespace
    ["inline", "flatten", "tail"].any fun word =>
      rest.take word.length == word.toList &&
        match rest.drop word.length with
        | c :: more => (c == ' ' || c == '\t') &&
          match (more.dropWhile (fun c => c == ' ' || c == '\t')) with
          | d :: _ => d.isAlpha || d == '%' || d == '_'
          | [] => false
        | [] => false

/-- Whether `text` has a v1 source location, `<"file":line:column>` or `<file:line:column>`, which v2 dropped from `.ir.doir`. -/
def usesLocation (text : String) : Bool :=
  (text.splitOn "<").drop 1 |>.any fun after =>
    let cs := after.toList
    let pathChar (c : Char) := c.isAlphanum || "_./-".contains c
    let afterPath : Option (List Char) := match cs with
      | '"' :: rest =>
        let path := rest.takeWhile (· != '"')
        if path.length < rest.length then some (rest.drop (path.length + 1)) else none
      | _ =>
        let path := cs.takeWhile pathChar
        if path.isEmpty then none else some (cs.drop path.length)
    match afterPath with
    | some (':' :: rest) =>
      let line := rest.takeWhile isDigit
      if line.isEmpty then false
      else if cs.head? == some '"' then true
      else
        let rest := rest.drop line.length
        let rest := match rest with
          | '-' :: more => if (more.takeWhile isDigit).isEmpty then rest else more.dropWhile isDigit
          | _ => rest
        match rest with
        | ':' :: d :: _ => d.isDigit
        | _ => false
    | _ => false

/-- `text` with v1's `internal` at the start of a declaration spelled `unexport`, as v2 spells it. -/
def renameUnexport (text : String) : String :=
  "\n".intercalate <| (text.splitOn "\n").map fun line =>
    let indent := String.ofList (line.toList.takeWhile Char.isWhitespace)
    if line.startsWith (indent ++ "internal ") then
      indent ++ "unexport " ++ String.ofList (line.toList.drop (indent.length + "internal ".length))
    else line

/-- The file to check for a v1 file: itself, or a copy in `directory` when `renameUnexport` changes it. -/
def currentSpelling (directory v1 file : System.FilePath) (text : String) : IO System.FilePath := do
  let renamed := renameUnexport text
  if renamed == text then return file
  let copy := directory / ((file.toString.drop (v1.toString.length + 1)).toString.replace "/" "%")
  IO.FS.writeFile copy renamed
  return copy

/-- The lines of a checker log worth showing: the grammar summary, warnings, fix-it failures, and the diagnostics of failing files only. -/
def summary (log : String) : List String := Id.run do
  let mut shown := []
  let mut inFailure := false
  for line in log.splitOn "\n" do
    if line.startsWith "ok " || line.startsWith "FAIL " then inFailure := line.startsWith "FAIL "
    if ["grammar", "warning", "fix-it", "FAIL", "pegcheck"].any (fun p => line.startsWith p) then
      shown := shown ++ [line]
    else if inFailure then shown := shown ++ [line]
  return shown

def run (command : String) (arguments : Array String) (directory : Option System.FilePath := none)
    (environment : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output { cmd := command, args := arguments, cwd := directory, env := environment }

def check (copies : System.FilePath) : IO UInt32 := do
  let here ← IO.currentDir
  let some root := here.parent | IO.eprintln "run grammar-check from specification/"; return 2
  let v1 : System.FilePath := (← IO.getEnv "DOIR_V1").getD "/home/j/Dev/DOIRprototype/DOIR"
  let home := (← IO.getEnv "HOME").getD ""
  let path := s!"{home}/Dev/Packages/ldc/build/install/bin:{(← IO.getEnv "PATH").getD ""}"
  let built ← run "dub" #["build", "-q", "--compiler=ldc2"] (some (root / "tools" / "pegcheck"))
    #[("PATH", some path)]
  if built.exitCode != 0 then
    IO.eprint (built.stdout ++ built.stderr)
    IO.eprintln "grammar check: pegcheck does not build"
    return 1
  let checker := (root / "tools" / "pegcheck" / "bin" / "pegcheck").toString
  let examples := root / "tests" / "programs"
  let syntaxTests := root / "tests" / "syntax"
  let mut irAccept ← filesUnder syntaxTests (·.endsWith ".accept.ir.doir")
  let mut irReject ← filesUnder syntaxTests (·.endsWith ".reject.ir.doir")
  -- Only these reference programs are rejected by the grammar; the rest are well-formed text that later rules reject.
  for f in ← filesUnder examples (·.endsWith ".ir.doir") do
    let name := f.fileName.getD ""
    if name.startsWith "P-Read." || name.startsWith "WF-Arg." then irReject := irReject.push f
    else irAccept := irAccept.push f
  let mut surfaceAccept ← filesUnder syntaxTests (fun n => n.endsWith ".accept.doir" && !n.endsWith ".ir.doir")
  let isSurface (n : String) := n.endsWith ".doir" && !n.endsWith ".ir.doir"
  let mut surfaceReject ← filesUnder syntaxTests (fun n => n.endsWith ".reject.doir" && !n.endsWith ".ir.doir")
  -- Again, only these are not text of the grammar.
  let notSurface := ["S-Desugar.declaration_without_a_type.reject.doir", "S-Desugar.location_range.reject.doir"]
  for f in (← filesUnder examples isSurface) ++ (← filesUnder (root / "std") isSurface) do
    if notSurface.contains (f.fileName.getD "") then surfaceReject := surfaceReject.push f
    else surfaceAccept := surfaceAccept.push f
  if ← (v1 / "tests" / "syntax").isDir then
    -- v1 files that use what v2 dropped from the text, call modifiers `inline`/`flatten`/`tail` and `<"file":line:column>` locations, are rejects here.
    for f in ← filesUnder v1 (fun n => n.endsWith ".doir" && !n.endsWith ".bin.doir" && !n.endsWith ".reject.doir")
        (fun d => d == v1 / "mizu") do
      let text ← IO.FS.readFile f
      if usesCallModifier text || usesLocation text then irReject := irReject.push f
      else irAccept := irAccept.push (← currentSpelling copies v1 f text)
    -- v1 rejects whose reason v2 removed: `tail` is no longer a keyword, so `tail.x(a)` is a path like any other.
    let nowAccepted := ["keyword-prefix-dotted.reject.doir"]
    for f in ← filesUnder (v1 / "tests" / "syntax") (·.endsWith ".reject.doir") do
      if nowAccepted.contains (f.fileName.getD "") then irAccept := irAccept.push f
      else irReject := irReject.push f
    for f in ← filesUnder (v1 / "tests") (·.endsWith ".doirp") do
      surfaceAccept := surfaceAccept.push (← currentSpelling copies v1 f (← IO.FS.readFile f))
  let strings (fs : Array System.FilePath) := fs.map (·.toString)
  let mut failed := false
  let mut warned := false
  IO.println "== doir_ir.peg"
  let ir ← run checker (#[(root / "doir_ir.peg").toString, "--accept"] ++ strings irAccept ++
    #["--reject"] ++ strings irReject)
  let irLog := ir.stdout ++ ir.stderr
  if ir.exitCode != 0 then failed := true
  (summary irLog).forM IO.println
  IO.println s!"{((irLog.splitOn "\n").filter (·.startsWith "ok ")).length} files ok"
  -- The surface accepts all DOIR IR text, so the accepted IR files run through it too.
  -- v1's IL-Nest limit case (256 nested blocks) is left out: the surface grammar needs about ten parser frames per level, more than libparse's 2048-frame call stack allows.
  let surfaceFromIr := irAccept.filter fun f => (f.toString.splitOn "IL-Nest.at-the-limit").length == 1
  IO.println "== doir.peg (over doir_ir.peg)"
  let surface ← run checker (#["--start=plus_program", (root / "doir_ir.peg").toString,
    (root / "doir.peg").toString, "--accept"] ++ strings surfaceAccept ++ strings surfaceFromIr ++
    #["--reject"] ++ strings surfaceReject)
  let surfaceLog := surface.stdout ++ surface.stderr
  if surface.exitCode != 0 then failed := true
  (summary surfaceLog).forM IO.println
  IO.println s!"{((surfaceLog.splitOn "\n").filter (·.startsWith "ok ")).length} files ok"
  for log in [irLog, surfaceLog] do
    if (log.splitOn "\n").any (·.startsWith "warning") then warned := true
  if warned then IO.eprintln "grammar check: grammar warnings"
  if failed || warned then
    IO.eprintln "grammar check: FAILED"
    return 1
  IO.println "grammar check: ok"
  return 0

def main : IO UInt32 := IO.FS.withTempDir check

end Doir.GrammarCheck

def main : IO UInt32 := Doir.GrammarCheck.main
