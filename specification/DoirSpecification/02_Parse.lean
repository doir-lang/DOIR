import DoirSpecification.«01_Syntax»

/-!
# Reading DOIR Text

The reference reader for DOIR IR, whose grammar is `doir_ir.peg` (in libparse's dialect; `lake exe grammar-check` checks it).
It is a direct transcription of the grammar's rules into a backtracking recursive-descent parser, so each function below is named after the rule it implements.
It reads the eight forms (`[F-Forms]`) and nothing else; a `language` block (`[I-Language]`) is a constant, whose text another frontend reads.
A source location is not syntax: it is the call `compiler.meta.set_location(file, line, column)` (`[X-Location]`).

Identifiers are ASCII letters, digits and `_`, or `%` followed by those, or `%"any text"`.
The full grammar also admits Unicode identifier characters; they change no rule.
-/

namespace Doir.Parse
open _root_.Mizu
open Doir.Syntax

structure Input where
  chars : Array Char
  pos : Nat

abbrev Parser := StateT Input (Except (Nat × String))

def peek : Parser (Option Char) := do
  let s ← get
  pure s.chars[s.pos]?

def peekAt (k : Nat) : Parser (Option Char) := do
  let s ← get
  pure s.chars[s.pos + k]?

def advance (n : Nat := 1) : Parser Unit := modify fun s => { s with pos := s.pos + n }

def failHere {α : Type} (message : String) : Parser α := do
  throw ((← get).pos, message)

def lit (s : String) : Parser Bool := do
  let state ← get
  let cs := s.toList
  if (cs.zipIdx.all fun (c, k) => state.chars[state.pos + k]? == some c) then
    advance cs.length; pure true
  else pure false

def expect (s : String) : Parser Unit := do
  unless (← lit s) do failHere s!"expected `{s}`"

/-- Try `p`; on failure, restore the position and return `none`. -/
def attempt {α : Type} (p : Parser α) : Parser (Option α) := do
  let saved ← get
  try some <$> p catch _ => do set saved; pure none

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentContinue (c : Char) : Bool := c.isAlphanum || c == '_'

/-! ## Whitespace and comments -/

partial def longComment : Parser Unit := do
  expect "/*"
  repeat
    if (← lit "*/") then return
    if (← peek) == some '/' && (← peekAt 1) == some '*' then longComment
    else if (← peek).isNone then failHere "unterminated block comment"
    else advance

def lineComment : Parser Unit := do
  repeat
    match ← peek with
    | some '\n' | some '\r' | none => return
    | _ => advance

/-- `_`: whitespace, newlines and comments.
When `newlines` is false this is `wsc`. -/
partial def skipSpace (newlines : Bool := true) : Parser Unit := do
  match ← peek with
  | some c =>
    if c == '\n' || c == '\r' then
      if newlines then advance; skipSpace newlines
    else if c == ' ' || c == '\t' || c == '\x0b' || c == '\x0c' then advance; skipSpace newlines
    else if c == '/' && (← peekAt 1) == some '*' then longComment; skipSpace newlines
    else if c == '/' && (← peekAt 1) == some '/' then lineComment; skipSpace newlines
    else if c == '#' then lineComment; skipSpace newlines
    else pure ()
  | none => pure ()

def ws : Parser Unit := skipSpace true
def wsc : Parser Unit := skipSpace false

/-! ## Identifiers and paths -/

def keywords : List String := ["deduced", "export", "language", "unexport"]

partial def stringChars (close : Char) : Parser (List UInt8) := do
  let mut out : Array UInt8 := #[]
  repeat
    match ← peek with
    | none | some '\n' | some '\r' => failHere "unterminated string"
    | some c =>
      if c == close then advance; return out.toList
      advance
      if c == '\\' then
        let some e ← peek | failHere "unterminated escape"
        advance
        let code : Nat ← match e with
          | 'n' => pure 10 | 't' => pure 9 | 'r' => pure 13 | '0' => pure 0
          | 'a' => pure 7 | 'b' => pure 8 | 'f' => pure 12 | 'v' => pure 11
          | '\\' => pure 92 | '"' => pure 34 | '\'' => pure 39 | '?' => pure 63 | '%' => pure 37
          | 'x' => do
            let mut v := 0
            let mut any := false
            repeat
              match ← peek with
              | some d =>
                if d.isDigit then v := v * 16 + (d.toNat - '0'.toNat); advance; any := true
                else if 'a' ≤ d.toLower && d.toLower ≤ 'f' then
                  v := v * 16 + (d.toLower.toNat - 'a'.toNat + 10); advance; any := true
                else break
              | none => break
            unless any do failHere "`\\x` needs hex digits"
            pure v
          | c => failHere s!"unknown escape `\\{c}`"
        out := out.push (UInt8.ofNat code)
      else
        for b in c.toString.toUTF8.toList do out := out.push b
  return out.toList

def identifier : Parser Name := do
  if (← lit "%\"") then
    let bytes ← stringChars '"'
    match String.fromUTF8? ⟨bytes.toArray⟩ with
    | some s => pure ("%\"" ++ s ++ "\"")
    | none => failHere "identifier is not UTF-8"
  else
    let state ← get
    let start := state.pos
    match ← peek with
    | some '%' => advance
    | some c => if isIdentStart c then advance else failHere "expected an identifier"
    | none => failHere "expected an identifier"
    repeat
      match ← peek with
      | some c => if isIdentContinue c then advance else break
      | none => break
    let name := String.ofList ((← get).chars.extract start (← get).pos).toList
    if keywords.contains name then
      set state; failHere s!"`{name}` is a keyword"
    pure name

def path : Parser Path := do
  let first ← identifier
  let mut segs := #[first]
  repeat
    if (← peek) == some '.' then
      match ← attempt (do advance; identifier) with
      | some s => segs := segs.push s
      | none => break
    else break
  pure ⟨segs.toList⟩

def keyword (k : String) : Parser Bool := do
  let saved ← get
  if (← lit k) then
    match ← peek with
    | some c => if isIdentContinue c then set saved; pure false else pure true
    | none => pure true
  else pure false

/-! ## Constants -/

def digitValue (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 'a'.toNat + 10)
  else none

/-- Digits in `base`, with single `_` separators between them. -/
def digits (base : Nat) : Parser (List Nat) := do
  let mut out : Array Nat := #[]
  repeat
    match ← peek with
    | some '_' =>
      if out.isEmpty then break
      match (← peekAt 1).bind digitValue with
      | some d => if d < base then advance else break
      | none => break
    | some c =>
      match digitValue c with
      | some d => if d < base then out := out.push d; advance else break
      | none => break
    | none => break
  pure out.toList

def ofDigits (base : Nat) (ds : List Nat) : Nat := ds.foldl (fun a d => a * base + d) 0

def number : Parser Literal := do
  let neg ← lit "-"
  let sign : Int → Int := fun n => if neg then -n else n
  for (pre, base) in [("0x", 16), ("0b", 2), ("0o", 8)] do
    if (← lit pre) then
      let ds ← digits base
      if ds.isEmpty then failHere s!"`{pre}` needs digits"
      if (← peek) == some '.' then failHere "hexadecimal floats are not read by the reference reader"
      return .int (sign (ofDigits base ds))
  let whole ← digits 10
  let mut frac : List Nat := []
  let mut isFloat := false
  if (← peek) == some '.' && ((← peekAt 1).bind digitValue).any (· < 10) then
    advance; frac ← digits 10; isFloat := true
  else if (← peek) == some '.' && !whole.isEmpty then
    advance; isFloat := true
  if whole.isEmpty && frac.isEmpty then failHere "expected a number"
  let mut exp : Int := 0
  if (← peek) == some 'e' || (← peek) == some 'E' then
    advance
    let eneg ← lit "-"
    if !eneg then discard <| lit "+"
    let eds ← digits 10
    if eds.isEmpty then failHere "an exponent needs digits"
    exp := if eneg then -(ofDigits 10 eds : Int) else ofDigits 10 eds
    isFloat := true
  if isFloat then
    -- Canonical form: no trailing zeros in the mantissa.
    let mut m := ofDigits 10 (whole ++ frac)
    let mut e : Int := exp - frac.length
    while m != 0 && m % 10 == 0 do m := m / 10; e := e + 1
    if m == 0 then e := 0
    return .float neg m e
  if whole.length > 1 && whole.head? == some 0 then
    failHere "a leading 0 does not mean octal; write 0o"
  return .int (sign (ofDigits 10 whole))

def constant : Parser Literal := do
  match ← peek with
  | some '"' =>
    if (← lit "\"\"\"") then
      -- A raw string opens with three or more quotes and closes at the same run of quotes when no further quote follows it (`RawString` in `doir_ir.peg`).
      let mut run := 3
      while (← peek) == some '"' do advance; run := run + 1
      let closer := String.ofList (List.replicate run '"')
      let mut out : Array UInt8 := #[]
      repeat
        let saved ← get
        if (← lit closer) then
          if (← peek) != some '"' then break
          set saved
        let some c ← peek | failHere "unterminated raw string"
        advance
        for b in c.toString.toUTF8.toList do out := out.push b
      pure (.string out.toList)
    else do advance; pure (.string (← stringChars '"'))
  | some '\'' =>
    advance
    let bs ← stringChars '\''
    let s := (String.fromUTF8? ⟨bs.toArray⟩).getD ""
    match s.toList with
    | [c] => pure (.char c.toNat)
    | _ => failHere "a character constant holds one character"
  | _ => number

/-! ## Types -/

/-- A parameter whose type `type` reads: its name, and unless it is `deduced type`, its type, its default and whether it is `comptime`. -/
def parameterOf {α : Type} (type : Parser α) : Parser (Name × Option (α × Option Literal × Bool)) := do
  let n ← identifier
  ws; expect ":"; ws
  if (← keyword "deduced") then
    ws
    unless (← keyword "type") do failHere "expected `deduced type`"
    return (n, none)
  -- `comptime` qualifies a type that follows it; alone, it is the type's name.
  let saved ← get
  let mut k ← keyword "comptime"
  if k then
    ws
    if (← peek).all (fun c => c == ',' || c == ')' || c == '=') then
      set saved
      k := false
  let t ← type
  ws
  let d ← if (← lit "=") then do ws; let l ← constant; ws; pure (some l) else pure none
  pure (n, some (t, d, k))

mutual
partial def typeExpr : Parser TypeExpr := do
  if (← peek) == some '(' then functionType
  else if (← peek) == some '_' && !((← peekAt 1).any isIdentContinue) then advance; pure .deduce
  else pure (.path (← path))

partial def parameter : Parser Param := do
  match ← parameterOf typeExpr with
  | (n, none) => pure (.deduced n)
  | (n, some (t, d, k)) => pure (.typed n t d k)

partial def functionType : Parser TypeExpr := do
  expect "("; ws
  let mut ps : Array Param := #[]
  if (← peek) != some ')' then
    ps := ps.push (← parameter); ws
    while (← lit ",") do ws; ps := ps.push (← parameter); ws
  expect ")"
  let saved ← get
  ws
  if (← lit "->") then ws; pure (.function ps.toList (some (← typeExpr)))
  else set saved; pure (.function ps.toList none)
end

/-! ## Declarations -/

def visibility : Parser Visibility := do
  if (← keyword "export") then do ws; pure .export
  else if (← keyword "unexport") then do ws; pure .unexport
  else pure .default

def terminator : Parser Unit := do
  match ← peek with
  | some ';' | some '\n' => advance
  | some '\r' => advance; discard <| lit "\n"
  | some '}' | none => pure ()
  | some c => failHere s!"expected the end of the declaration, found `{c}`"

/-- **[WF-Arg] Arguments name bindings.**
Nothing nests inside a call: a constant, a block or another call is bound to a name on its own line, and the name is passed. -/
def argument : Parser Path := do
  match ← peek with
  | some c =>
    if c.isDigit || c == '"' || c == '\'' || c == '{' || c == '-' then
      failHere "[WF-Arg] an argument is a name: bind the constant or block to a name on its own line and pass that"
    path
  | none => path

mutual
partial def block : Parser (List Decl) := do
  expect "{"; ws
  let mut ds : Array Decl := #[]
  while (← peek) != some '}' do
    if (← peek).isNone then failHere "unterminated block"
    ds := ds.push (← declaration); ws
  expect "}"
  pure ds.toList

partial def value : Parser Value := do
  let c ← peek
  if c == some '{' then let b ← block; wsc; return .block b
  if c == some '"' || c == some '\'' || c.any Char.isDigit ||
      (c == some '-' && ((← peekAt 1).any Char.isDigit)) then
    let l ← constant; wsc; return .constant l
  if c == some '(' then let t ← typeExpr; wsc; return .type t
  let p ← path
  let saved ← get
  ws
  if (← lit "(") then
    ws
    let mut arguments : Array Path := #[]
    if (← peek) != some ')' then
      arguments := arguments.push (← argument); ws
      while (← lit ",") do ws; arguments := arguments.push (← argument); ws
    expect ")"; wsc
    return .call p arguments.toList
  set saved
  wsc
  return .path p

/-- What follows `language` (`language_block` in `doir_ir.peg`): the language's name, then its text, a raw string or whatever is between braces that balance.
Braces in the text's string literals do not count.
It is a constant, whose type names the language (`[I-Language]`). -/
partial def languageBlock : Parser Decl := do
  ws
  let .string name ← constant | failHere "a `language` block names its language, `language \"name\" { … }`"
  ws
  let text ← if ← lit "{" then do
      let start := (← get).pos
      let mut depth := 1
      while depth > 0 do
        match ← peek with
        | none => failHere "the braces of this `language` block do not balance"
        | some '"' => if (← attempt constant).isNone then advance
        | some c => depth := if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth; advance
      let s ← get
      pure (String.ofList (s.chars.extract start (s.pos - 1)).toList).toUTF8.data.toList
    else do
      let .string text ← constant | failHere "the text of a `language` block is in braces or a raw string"
      pure text
  return .mk .default "_" (.path ⟨["compiler", "languages", (String.fromUTF8? ⟨name.toArray⟩).getD ""]⟩) (some (.constant (.string text)))

partial def declaration : Parser Decl := do
  if (← keyword "language") then
    let block ← languageBlock
    wsc
    terminator
    return block
  let vis ← visibility
  let n ← identifier
  ws; expect ":"; ws
  let t ← typeExpr
  wsc
  let saved ← get
  ws
  let v ← if (← lit "=") then do ws; some <$> value else do set saved; pure none
  wsc
  terminator
  pure (.mk vis n t v)
end

/-- The 1-based line and column of an offset. -/
def lineColumn (chars : Array Char) (pos : Nat) : Nat × Nat := Id.run do
  let mut line := 1
  let mut col := 1
  for c in chars.extract 0 pos do
    if c == '\n' then line := line + 1; col := 1 else col := col + 1
  return (line, col)

/-- Read a whole text as `item`s, or report the line and column where it stops matching. -/
def readAll {α : Type} (item : Parser α) (text : String) : Except String (List α) :=
  let chars := text.toList.toArray
  let p : Parser (List α) := do
    ws
    let mut items : Array α := #[]
    while (← peek).isSome do
      items := items.push (← item); ws
    pure items.toList
  match p.run ⟨chars, 0⟩ with
  | .ok (items, _) => .ok items
  | .error (pos, message) =>
    let (l, c) := lineColumn chars pos
    -- A message that names its own rule keeps it.
    match message.splitOn "] " with
    | tag :: rest@(_ :: _) =>
      if tag.startsWith "[" then .error s!"{tag}] {l}:{c}: {"] ".intercalate rest}"
      else .error s!"[P-Read] {l}:{c}: {message}"
    | _ => .error s!"[P-Read] {l}:{c}: {message}"

/-- **[P-Read] Reading a file.**

`parseProgram` reads a whole file as the declarations at its root, or reports the line and column where the text stops matching `doir_ir.peg`. -/
def parseProgram (text : String) : Except String Program := readAll declaration text

/-- **[P-RoundTrip] Reading the rendered text gives the program back.** -/
def roundTrips (p : Program) : Bool :=
  match parseProgram (Program.render p) with
  | .ok q => q == p
  | .error _ => false

def sample : String := "
%1 : std.pointer_sized = 5                      // #1: Constant binding
%2 : block = {                                  // #2: Block binding (quoted code)
    six : std.pointer_sized = 6
    _ : _ = compiler.block_result(six)               // #3: Call binding
}
%3 : alias = %1                                 // #4: Alias
math : namespace = {                            // #5: Namespace
    vector2 : type = {                             // #6: Type
        x : std.pointer_sized                   // #7: Valueless binding
        y : std.pointer_sized; z : std.f64 = -1.5e3
    }
    length : (vector: vector2, T: deduced type, count: std.u8 = 0x1_0) -> std.pointer_sized = { /* #8 */
      text : std.byte_pointer = \"hi\\n\"; letter : std.u32 = 'é'
      _ : _ = compiler.return(result)
    }
    log_type : type = (level: std.u8)
}
"

#guard (parseProgram sample).toOption.map (·.length) == some 4
#guard (parseProgram sample).toOption.all roundTrips
#guard ((parseProgram sample).toOption.getD []).map (·.form (fun _ => false) |>.toOption) ==
  [some .constant, some .block, some .alias, some .namespace]
#guard (parseProgram "x : std.u8 = 010").toOption.isNone
#guard (parseProgram "x : std.u8 = add(1, y)").toOption.isNone   -- [WF-Arg]: arguments are names


/-- The bytes of the first declaration's string constant, if it has one. -/
def firstString? (text : String) : Option String :=
  match parseProgram text with
  | Except.ok (.mk _ _ _ (some (.constant (.string bytes))) :: _) => String.fromUTF8? ⟨bytes.toArray⟩
  | _ => none

-- A raw string closes at the run of quotes that opened it, unless another quote follows.
#guard firstString? "a : T = \"\"\"has \"\" inside\"\"\"" == some "has \"\" inside"
#guard firstString? "b : T = \"\"\"\"q \"\"\" q\"\"\"\"" == some "q \"\"\" q"
#guard firstString? "c : T = \"\"\"a\"\"\"\"" == some "a\""

end Doir.Parse
