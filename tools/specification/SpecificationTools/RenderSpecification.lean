/-!
# `render-specification`

Renders `doir.specification.md` from the literate Lean sources in `DoirSpecification/`.
The Lean sources are the specification; this only lays them out for reading.
Modules are rendered in the order `DoirSpecification.lean` imports them.
From each module it takes:

- every module or section doc comment (`/-! … -/`), as Markdown, with headings demoted one level after the first module, so the first module's title is the document's title;
- every rule: a declaration doc comment that opens with a bold tag such as `**[N-Wrap] Integer arithmetic wraps.**`.
  It becomes a `### **[N-Wrap] …**` heading, then the rest of the doc comment, then the declaration it documents as a Lean code block.
  The declaration runs to the first blank line.

Doc comments without a tag document helpers and are left out; read the Lean for those.

```
lake -d ../tools/specification exe render-specification           # write doir.specification.md
lake -d ../tools/specification exe render-specification --check   # fail if doir.specification.md is stale
```

Run it from `specification/`.
-/

namespace Doir.RenderSpecification

def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def text (cs : List Char) : String := String.ofList cs

def stripWith (p : Char → Bool) (cs : List Char) : List Char :=
  ((cs.dropWhile p).reverse.dropWhile p).reverse

def strip (cs : List Char) : List Char := stripWith isSpace cs

def isBlank (line : String) : Bool := line.all isSpace

/-- Whether `pat` occurs in `a` at `i`. -/
def startsAt (a : Array Char) (pat : List Char) (i : Nat) : Bool :=
  pat.zipIdx.all fun (c, k) => a[i + k]? == some c

/-- The first occurrence of `pat` in `a` at or after `i`. -/
def findFrom (a : Array Char) (pat : List Char) (i : Nat) : Option Nat :=
  (List.range (a.size + 1 - i)).findSome? fun k => if startsAt a pat (i + k) then some (i + k) else none

def slice (a : Array Char) (lo hi : Nat) : List Char := (a.extract lo hi).toList

/-- The index just past the end of the comment opened at `start`, honouring nesting. -/
def commentEnd (a : Array Char) (start : Nat) : Option Nat := Id.run do
  let mut depth := 0
  let mut i := start
  while i + 1 < a.size do
    if startsAt a ['/', '-'] i then
      depth := depth + 1
      i := i + 2
    else if startsAt a ['-', '/'] i then
      depth := depth - 1
      i := i + 2
      if depth == 0 then return some i
    else i := i + 1
  return none

/-- The declaration following a doc comment: up to the first blank line. -/
def declarationAfter (a : Array Char) (start : Nat) : String :=
  let rest := text ((slice a start a.size).dropWhile (· == '\n'))
  let lines := (rest.splitOn "\n").takeWhile (!isBlank ·)
  text (("\n".intercalate lines).toList.reverse.dropWhile isSpace).reverse

/-- Push every Markdown heading down one level, outside code fences. -/
def demote (markdown : String) : String := Id.run do
  let mut out : Array String := #[]
  let mut fenced := false
  for line in markdown.splitOn "\n" do
    if line.startsWith "```" then fenced := !fenced
    let hashes := line.toList.takeWhile (· == '#')
    let heading := 1 ≤ hashes.length && hashes.length ≤ 5 &&
      line.toList[hashes.length]? == some ' '
    out := out.push (if !fenced && heading then "#" ++ line else line)
  return "\n".intercalate out.toList

/-- A rule's tag, title and the rest of its doc comment, when it opens with `**[TAG] Title**`. -/
def rule? (doc : List Char) : Option (String × String × String) := do
  let '*' :: '*' :: '[' :: rest := doc | none
  let tag := rest.takeWhile fun c => c.isAlphanum || c == '-'
  if tag.isEmpty then none
  let ']' :: afterTag := rest.drop tag.length | none
  let afterTag := afterTag.dropWhile isSpace
  let a := afterTag.toArray
  let close ← findFrom a ['*', '*'] 0
  let title := slice a 0 close
  let restDoc := (slice a (close + 2) a.size).dropWhile isSpace
  let words := (title.splitBy fun x y => isSpace x == isSpace y).filter fun w => !(w.all isSpace)
  pure (text tag, " ".intercalate (words.map text), text (strip restDoc))

def renderModule (source : String) (first : Bool) : String := Id.run do
  let a := source.toList.toArray
  let mut parts : Array String := #[]
  let mut i := 0
  repeat
    let some start := findFrom a ['/', '-'] i | break
    let some stop := commentEnd a start | break
    let body := stripWith (· == '\n') (slice a (start + 3) (stop - 2))
    if startsAt a ['/', '-', '!'] start then
      let doc := text (strip body)
      parts := parts.push (if first then doc else demote doc)
    else if startsAt a ['/', '-', '-'] start then
      if let some (tag, title, rest) := rule? (strip body) then
        let declaration := declarationAfter a stop
        let mut lines := #[s!"### **[{tag}] {title}**"]
        if !rest.isEmpty then lines := lines.push rest
        if !declaration.isEmpty then lines := lines.push s!"```lean\n{declaration}\n```"
        parts := parts.push ("\n\n".intercalate lines.toList)
    i := stop
  return "\n\n".intercalate parts.toList

/-- The module files, in the order the root module imports them.
Modules of the specifications DOIR's builds on, Mizu's and the entity store's, are read from their packages. -/
def moduleOrder (root : String) : List String :=
  (root.splitOn "\n").filterMap fun line =>
    let directory :=
      if line.startsWith "import DoirSpecification." then some ""
      else if line.startsWith "import MizuSpecification." then some "../mizu/specification/"
      else if line.startsWith "import EcrsSpecification." then some "../libECRS/specification/"
      else none
    directory.map fun directory =>
      let name := (line.toList.drop "import ".length).filter (fun c => c != '«' && c != '»')
      directory ++ text (name.map fun c => if c == '.' then '/' else c) ++ ".lean"

def render : IO (String × Nat) := do
  let modules := moduleOrder (← IO.FS.readFile "DoirSpecification.lean")
  let mut rendered : Array String := #[]
  for (path, index) in modules.zipIdx do
    rendered := rendered.push (renderModule (← IO.FS.readFile path) (index == 0))
  let header := "<!-- Generated by `lake -d ../tools/specification exe render-specification` from specification/DoirSpecification/*.lean, mizu/specification/MizuSpecification/*.lean and libECRS/specification/EcrsSpecification/*.lean. " ++
    "Do not edit; edit the Lean sources. -->"
  return (header ++ "\n\n" ++ "\n\n".intercalate rendered.toList ++ "\n", modules.length)

end Doir.RenderSpecification

open Doir.RenderSpecification in
def main (arguments : List String) : IO UInt32 := do
  let (doc, modules) ← render
  let output := "doir.specification.md"
  if arguments.contains "--check" then
    let current ← (IO.FS.readFile output).toBaseIO
    match current with
    | .ok t => if t == doc then return 0
    | .error _ => pure ()
    IO.eprintln s!"specification/{output} is stale; run `lake -d ../tools/specification exe render-specification` in specification/"
    return 1
  IO.FS.writeFile output doc
  let rules := (doc.splitOn "\n").filter (·.startsWith "### **[") |>.length
  IO.println s!"wrote specification/{output}: {modules} modules, {rules} rules"
  return 0
