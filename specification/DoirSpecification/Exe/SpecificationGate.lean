/-!
# `lake exe specification-gate`

The Phase 0A gate: the Lean specification builds with no `sorry`, its generated files are current, and both reference executables pass their self-tests.
Run it from `specification/`; a change is done only when it prints `gate: ok`.

It imports nothing from the specification, so it builds and reports even when the specification does not.
-/

namespace Doir.SpecificationGate

/-- Run a command, passing its output through; whether it succeeded. -/
def step (command : String) (arguments : List String) : IO Bool := do
  IO.println s!"$ {command} {" ".intercalate arguments}"
  let child ← IO.Process.spawn { cmd := command, args := arguments.toArray }
  return (← child.wait) == 0

/-- The identifier-like words of `text`. -/
def words (text : String) : List String :=
  let word (c : Char) := c.isAlphanum || c == '_'
  let rec go : List Char → List Char → List String
    | [], current => if current.isEmpty then [] else [String.ofList current.reverse]
    | c :: rest, current =>
      if word c then go rest (c :: current)
      else if current.isEmpty then go rest []
      else String.ofList current.reverse :: go rest []
  go text.toList []

/-- Lean source with its comments and string literals blanked out, line breaks kept, so a word found in it is code. -/
def code (source : String) : String := Id.run do
  let blank (c : Char) : Char := if c == '\n' then c else ' '
  -- `comments` is how deeply nested in block comments the scan is; `inString` whether it is in a string literal; `inLine` whether it is in a line comment.
  let mut out : Array Char := #[]
  let mut comments := 0
  let mut inString := false
  let mut inLine := false
  let mut rest := source.toList
  for _ in [0:source.length + 1] do
    match rest with
    | [] => break
    | c :: more =>
      if inLine then
        if c == '\n' then inLine := false
        out := out.push (blank c)
        rest := more
      else if comments > 0 then
        match c, more with
        | '-', '/' :: after => comments := comments - 1; out := out.push ' ' |>.push ' '; rest := after
        | '/', '-' :: after => comments := comments + 1; out := out.push ' ' |>.push ' '; rest := after
        | _, _ => out := out.push (blank c); rest := more
      else if inString then
        match c, more with
        | '\\', _ :: after => out := out.push ' ' |>.push ' '; rest := after
        | '"', _ => inString := false; out := out.push ' '; rest := more
        | _, _ => out := out.push (blank c); rest := more
      else
        match c, more with
        | '-', '-' :: after => inLine := true; out := out.push ' ' |>.push ' '; rest := after
        | '/', '-' :: after => comments := 1; out := out.push ' ' |>.push ' '; rest := after
        | '"', _ => inString := true; out := out.push ' '; rest := more
        -- A character literal, such as `'"'`, is not the start of a string.
        | '\'', '\\' :: _ :: '\'' :: after => out := out ++ #[' ', ' ', ' ', ' ']; rest := after
        | '\'', x :: '\'' :: after => out := out ++ #[' ', blank x, ' ']; rest := after
        | _, _ => out := out.push c; rest := more
  return String.ofList out.toList

/-- Whether any line of a `.lean` file under `directory` uses `sorry` outside a comment. -/
partial def sorryIn (directory : System.FilePath) : IO (List String) := do
  let mut found := []
  for entry in ← directory.readDir do
    if ← entry.path.isDir then
      found := found ++ (← sorryIn entry.path)
    else if entry.path.extension == some "lean" then
      let lines := (code (← IO.FS.readFile entry.path)).splitOn "\n"
      for (line, number) in lines.zipIdx do
        if words line |>.contains "sorry" then
          found := found ++ [s!"{entry.path}:{number + 1}: {line}"]
  return found

/-! ## One sentence per line

`STYLE.md` puts each sentence of Markdown, and of Lean doc and line comments, on its own line, and never hard-wraps one.
The check reads prose the way Markdown does: a paragraph or list item is one unit, fenced code, tables, headings and alert markers are left alone.
Every line of a unit but its last must end a sentence, and no line may hold the end of one sentence and the start of another.
A sentence ends at `.`, `!` or `?` outside code, followed by a space and a capital letter, code, emphasis, a link or a parenthesis, unless the word before it is an abbreviation. -/

def trimStart (s : String) : String := String.ofList (s.toList.dropWhile Char.isWhitespace)
def trimEnd (s : String) : String := String.ofList (s.toList.reverse.dropWhile Char.isWhitespace).reverse
def trimBoth (s : String) : String := trimEnd (trimStart s)
def dropText (n : Nat) (s : String) : String := String.ofList (s.toList.drop n)
def dropEnd (n : Nat) (s : String) : String := String.ofList (s.toList.reverse.drop n).reverse
def endsWithText (s suffix : String) : Bool := s.toList.reverse.take suffix.length == suffix.toList.reverse

def abbreviations : List String := ["e.g", "i.e", "etc", "vs", "cf", "approx", "resp", "Fig", "No"]

def closers : List Char := [')', ']', '*', '_', '"', '\'']

def startsSentence (c : Char) : Bool := c.isUpper || "`*[(\"".contains c

/-- The word that ends `before`: letters, dots and `§`. -/
def lastWord (before : List Char) : String :=
  String.ofList (before.reverse.takeWhile (fun c => c.isAlpha || c == '.' || c == '§')).reverse

/-- Whether `text` holds the end of one sentence and the start of another. -/
def twoSentences (text : String) : Bool := Id.run do
  let chars := text.toList.toArray
  let mut inCode := false
  for i in [0:chars.size] do
    let c := chars[i]!
    if c == '`' then inCode := !inCode
    else if !inCode && (c == '.' || c == '!' || c == '?') then
      let mut j := i + 1
      while j < chars.size && closers.contains chars[j]! do j := j + 1
      if j < chars.size && chars[j]! == ' ' then
        let mut k := j
        while k < chars.size && chars[k]! == ' ' do k := k + 1
        -- A version such as `v1` starts a sentence too, though it is lowercase.
        let version := k + 1 < chars.size && chars[k]! == 'v' && chars[k + 1]!.isDigit
        if k < chars.size && (startsSentence chars[k]! || version) then
          let word := lastWord (chars.extract 0 i).toList
          let initial := c == '.' && word.length == 1 && word.all Char.isUpper
          unless abbreviations.contains word || initial do return true
  return false

/-- Whether `line` ends a sentence: its last character, past closing marks and code, is `.`, `!` or `?`. -/
def endsSentence (line : String) : Bool :=
  match ((trimEnd line).toList.reverse.dropWhile (fun c => closers.contains c || c == '`')) with
  | c :: _ => c == '.' || c == '!' || c == '?'
  | [] => true

def isListMarker (line : String) : Bool :=
  let t := trimStart line
  t.startsWith "- " || t.startsWith "* " || t.startsWith "+ " ||
    (let digits := t.toList.takeWhile Char.isDigit
     !digits.isEmpty && ((dropText digits.length t).startsWith ". " || (dropText digits.length t).startsWith ") "))

def isVerbatim (line : String) : Bool :=
  let t := trimBoth line
  t.isEmpty || t.startsWith "|" || t.startsWith "#" || t.startsWith "<!--" || t.startsWith "```" ||
    (t.startsWith ">" && (trimStart (dropText 1 t)).startsWith "[!")

/-- A line without its list marker or quote mark, so `1.` is not read as the end of a sentence. -/
def withoutMarker (line : String) : String :=
  let t := trimStart line
  let digits := t.toList.takeWhile Char.isDigit
  if isListMarker line then
    if digits.isEmpty then dropText 2 t else dropText (digits.length + 2) t
  else if t.startsWith ">" then dropText 1 t
  else t

/-- The problems in Markdown lines, numbered from `first`. -/
def proseProblems (lines : List String) (first : Nat) : List (Nat × String) := Id.run do
  let mut problems : List (Nat × String) := []
  let mut fence := false
  -- The previous line of the current unit, if any, and its number.
  let mut previous : Option (Nat × String) := none
  for (line, index) in lines.zipIdx do
    let number := first + index
    if (trimBoth line).startsWith "```" then
      fence := !fence
      previous := none
      continue
    if fence || isVerbatim line then
      previous := none
      continue
    if twoSentences (withoutMarker line) then problems := problems ++ [(number, "two sentences on one line")]
    let continues := !isListMarker line && !((trimStart line).startsWith ">" && previous.isNone)
    if continues then
      if let some (at_, text) := previous then
        unless endsSentence text do problems := problems ++ [(at_, "a sentence wraps onto the next line")]
    previous := some (number, line)
  return problems

/-- The prose of a Lean file, as runs of lines with the number of their first line: each doc comment, and each run of line comments with the same indentation. -/
def leanProse (source : String) : List (List String × Nat) := Id.run do
  let lines := (source.splitOn "\n").toArray
  let mut runs : List (List String × Nat) := []
  let mut i := 0
  while i < lines.size do
    let line := lines[i]!
    let t := trimStart line
    let indentation := line.length - t.length
    if t.startsWith "/--" || t.startsWith "/-!" then
      let mut body : Array String := #[]
      let opening := dropText 3 t
      let mut j := i
      if endsWithText (trimEnd opening) "-/" then
        body := body.push (String.ofList (List.replicate indentation ' ') ++ trimStart (dropEnd 2 (trimEnd opening)))
      else
        body := body.push (String.ofList (List.replicate indentation ' ') ++ trimStart opening)
        j := i + 1
        while j < lines.size && !endsWithText (trimEnd lines[j]!) "-/" do
          body := body.push lines[j]!
          j := j + 1
        if j < lines.size then body := body.push (dropEnd 2 (trimEnd lines[j]!))
      runs := runs ++ [(body.toList, i + 1)]
      i := j + 1
    else if t.startsWith "-- " then
      let mut body : Array String := #[]
      let mut j := i
      while j < lines.size && (trimStart lines[j]!).startsWith "-- " &&
          lines[j]!.length - (trimStart lines[j]!).length == indentation do
        -- Each comment line is a line of one paragraph.
        body := body.push (String.ofList (List.replicate indentation ' ') ++ (dropText 3 (trimStart lines[j]!)))
        j := j + 1
      runs := runs ++ [(body.toList, i + 1)]
      i := j
    else i := i + 1
  return runs

/-- The one-sentence-per-line problems of the `.lean` files under `directory`. -/
partial def leanSentenceProblems (directory : System.FilePath) : IO (List String) := do
  let mut found := []
  for entry in ← directory.readDir do
    if ← entry.path.isDir then
      found := found ++ (← leanSentenceProblems entry.path)
    else if entry.path.extension == some "lean" then
      for (lines, first) in leanProse (← IO.FS.readFile entry.path) do
        for (number, problem) in proseProblems lines first do
          found := found ++ [s!"{entry.path}:{number}: {problem}"]
  return found

def markdownSentenceProblems (path : System.FilePath) : IO (List String) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  return (proseProblems lines 1).map fun (number, problem) => s!"{path}:{number}: {problem}"

#guard twoSentences "It ends. Another starts."
#guard !twoSentences "One sentence, e.g. `this`, with `a.b` inside."
#guard twoSentences "It ends. v2 starts another."
#guard !endsSentence "a sentence that"
#guard !twoSentences (withoutMarker "1. **One entity store.**")
#guard endsSentence "a sentence that ends (`[MZ-Run]`)."

def main : IO UInt32 := do
  let build ← IO.Process.output { cmd := "lake", args := #["build"] }
  IO.print build.stdout
  IO.eprint build.stderr
  if build.exitCode != 0 then
    IO.eprintln "gate: the specification does not build"
    return 1
  if (build.stdout ++ build.stderr).contains "declaration uses 'sorry'" then
    IO.eprintln "gate: a declaration uses sorry"
    return 1
  let sorries := (← sorryIn "DoirSpecification") ++ (← sorryIn "../mizu/specification/MizuSpecification")
  unless sorries.isEmpty do
    sorries.forM IO.eprintln
    IO.eprintln "gate: sorry in the sources"
    return 1
  let mut sentences := (← leanSentenceProblems "DoirSpecification") ++
    (← leanSentenceProblems "../mizu/specification/MizuSpecification")
  for path in ["../roadmap.md", "../doir-v2-notes.md", "../minimal-core-specification.md", "../README.md", "../STYLE.md"] do
    sentences := sentences ++ (← markdownSentenceProblems path)
  unless sentences.isEmpty do
    sentences.forM IO.eprintln
    IO.eprintln s!"gate: {sentences.length} lines break the one-sentence-per-line rule (`STYLE.md`)"
    return 1
  let checks : List (List String) := [
    ["exe", "emit-schema", "--check", "generated/ir_schema.h"],
    ["exe", "render-specification", "--check"],
    ["exe", "doir-reference", "--self-test"],
    ["exe", "borrow-reference", "--self-test"]]
  for arguments in checks do
    unless ← step "lake" arguments do
      IO.eprintln s!"gate: `lake {" ".intercalate arguments}` failed"
      return 1
  IO.println "gate: ok"
  return 0

end Doir.SpecificationGate

def main : IO UInt32 := Doir.SpecificationGate.main
