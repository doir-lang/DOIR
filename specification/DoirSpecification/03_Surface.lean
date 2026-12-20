import DoirSpecification.«06_Programs»

/-!
# The Surface Syntax

Surface DOIR (`.doir`, grammar `doir.peg`) is DOIR IR (`.ir.doir`) with expressions.
It has no operators and no constructs of its own: every surface construct is sugar for lines of the eight forms (`[F-Forms]`), and this module is the translation (`[S-Desugar]`).
A surface program means what its translation means.

| Surface | DOIR IR |
| --- | --- |
| `x := e` | `x : _ = e` |
| `f(g(x))` | `t : _ = g(x)` then `f(t)` (`[S-Hoist]`) |
| ``a `f` b`` | `f(a, b)` |
| `x \|> f(y)` | `f(x, y)` |
| `inline f(x)`, `flatten f(x)` | `compiler.calls.inline(f, x)`, `compiler.calls.flatten(f, x)` (`[C-Inline]`) |
| `tail f(x)` | `compiler.calls.tail(f, x)` (`[B-Tail]`) |
| `(3 : T)` | `t : T = 3` (`[S-Literal]`) |
| `{ …; e }` | a block whose last line is `compiler.block_result(e)` (`[S-Block]`) |
| `(x: T) -> R => e`, `(x: T) -> R = { … }` | a function: form 8, ending `compiler.return(e)` |
| `std.if(c, { … })` | `std.if(c, { … }, { compiler.block_result(nothing) })` |
| `p : compiler.types.pointer(T)` | `t : type = compiler.types.pointer(T)` then `p : t` |
| `s <"f":L:C>` | `compiler.meta.set_location("f", L, C)` before `s` (`[S-Location]`) |

The temporaries the translation introduces are named `%"surface N"`, which no surface identifier the program writes is likely to be, and are declared on the line before their use, so `[WF-Order]` holds.
A surface program also crosses stages implicitly (`[S-ToRuntime]`): a constant is made a runtime value where a runtime value is needed.
-/

namespace Doir.Surface
open _root_.Mizu
open Doir Doir.Syntax Doir.Parse

/-! ## The surface tree -/

inductive SMod where
  | none | tail | inline | flatten
  deriving DecidableEq, Repr

mutual
inductive SExpr where
  | lit (l : Literal)
  | path (p : Path)
  | call (m : SMod) (f : Path) (arguments : List SExpr)
  | annot (e : SExpr) (t : SType)
  | block (body : List SStmt)
  | function (params : List SParam) (result : Option SType) (body : SExpr)
  | ftype (params : List SParam) (result : Option SType)

inductive SType where
  | path (p : Path)
  | call (f : Path) (arguments : List SExpr)
  | function (params : List SParam) (result : Option SType)

inductive SParam where
  | deduced (n : Name)
  | typed (n : Name) (t : SType) (default : Option Literal) (comptime : Bool)

inductive SStmt where
  | declaration (vis : Visibility) (n : Name) (t : Option SType) (v : Option SExpr)
  | expr (e : SExpr)
  /-- A statement with a source location after it (`[S-Location]`). -/
  | located (file : List UInt8) (line column : Nat) (s : SStmt)
end

instance : Inhabited SExpr := ⟨.path ⟨[]⟩⟩
instance : Inhabited SType := ⟨.path ⟨[]⟩⟩
instance : Inhabited SParam := ⟨.deduced ""⟩
instance : Inhabited SStmt := ⟨.expr default⟩

/-! ## Reading `doir.peg`

A transcription of `doir.peg` into the reader of `02_Parse`, named after its rules.
`inline` and `flatten` are words only before a callee (`plus_modifier`). -/

def startsPath : Parser Bool := do
  pure ((← peek).any fun c => isIdentStart c || c == '%')

def plusModifier : Parser SMod := do
  if (← keyword "tail") then ws; return .tail
  for (w, m) in [("inline", SMod.inline), ("flatten", SMod.flatten)] do
    let saved ← get
    if (← keyword w) then
      ws
      if (← startsPath) then return m
      set saved
  pure .none

/-- A call's arguments, after its `(`. -/
partial def commaList {α : Type} (item : Parser α) (close : Char) : Parser (List α) := do
  ws
  let mut xs : Array α := #[]
  if (← peek) != some close then
    xs := xs.push (← item); ws
    while (← lit ",") do ws; xs := xs.push (← item); ws
  expect (String.singleton close)
  pure xs.toList

mutual
partial def plusType : Parser SType := do
  if (← peek) == some '(' then
    let (ps, r) ← functionSig
    return .function ps r
  let p ← path
  let saved ← get
  wsc
  if (← lit "(") then return .call p (← commaList expr ')')
  set saved
  pure (.path p)

partial def plusParameter : Parser SParam := do
  let n ← identifier
  ws; expect ":"; ws
  if (← keyword "deduced") then
    ws
    unless (← keyword "type") do failHere "expected `deduced type`"
    return .deduced n
  let saved ← get
  let mut k ← keyword "comptime"
  if k then
    ws
    if (← peek).all (fun c => c == ',' || c == ')' || c == '=') then
      set saved
      k := false
  let t ← plusType
  ws
  let d ← if (← lit "=") then do ws; let l ← constant; ws; pure (some l) else pure none
  pure (.typed n t d k)

partial def functionSig : Parser (List SParam × Option SType) := do
  expect "("
  let ps ← commaList plusParameter ')'
  let saved ← get
  ws
  if (← lit "->") then ws; return (ps, some (← plusType))
  set saved
  pure (ps, none)

/-- `function_literal / function_type / paren_expr`, in that order. -/
partial def parenthesized : Parser SExpr := do
  if let some (ps, r) ← attempt functionSig then
    let saved ← get
    ws
    if (← lit "=>") then ws; return .function ps r (← expr)
    if (← lit "=") then
      ws
      if (← peek) == some '{' then return .function ps r (.block (← plusBlock))
    set saved
    return .ftype ps r
  expect "("; ws
  let e ← expr
  ws; expect ")"
  pure e

partial def primary : Parser SExpr := do
  let c ← peek
  if c == some '(' then return ← parenthesized
  if c == some '{' then return .block (← plusBlock)
  if c == some '"' || c == some '\'' || c.any Char.isDigit ||
      (c == some '-' && ((← peekAt 1).any Char.isDigit)) then
    return .lit (← constant)
  pure (.path (← path))

partial def callExpr : Parser SExpr := do
  let m ← plusModifier
  let mut e ← primary
  let mut called := false
  repeat
    let saved ← get
    wsc
    if (← lit "(") then
      let arguments ← commaList expr ')'
      match e, called with
      | .path f, false => e := .call m f arguments; called := true
      | _, _ => failHere "[S-Call] only a function's name is called: bind what is called to a name first"
    else
      set saved
      break
  if m != .none && !called then failHere "a call modifier needs a call"
  pure e

partial def infixExpr : Parser SExpr := do
  let mut e ← callExpr
  repeat
    let saved ← get
    wsc
    if (← lit "`") then
      let operation ← path
      expect "`"; ws
      e := .call .none operation [e, ← callExpr]
    else
      set saved
      break
  pure e

partial def pipeExpr : Parser SExpr := do
  let mut e ← infixExpr
  repeat
    let saved ← get
    wsc
    if (← lit "|>") then
      ws
      let m ← plusModifier
      let f ← path
      let saved2 ← get
      wsc
      let arguments ← if (← lit "(") then commaList expr ')' else do set saved2; pure []
      e := .call m f (e :: arguments)
    else
      set saved
      break
  pure e

partial def expr : Parser SExpr := do
  let e ← pipeExpr
  let saved ← get
  wsc
  if (← lit ":") && (← peek) != some '=' then
    ws
    return .annot e (← plusType)
  set saved
  pure e

partial def statement : Parser SStmt := do
  if (← keyword "language") then failHere "`language` blocks are not read by the reference reader"
  let saved ← get
  let vis ← if (← keyword "export") then do ws; pure Visibility.export
    else if (← keyword "internal") then do ws; pure Visibility.internal
    else pure Visibility.default
  if let some n ← attempt identifier then
    wsc
    if (← lit ":=") then
      ws
      let e ← expr
      return ← statementEnd (.declaration vis n none (some e))
    if (← lit ":") then
      ws
      let t ← plusType
      let s2 ← get
      wsc
      let v ← if (← lit "=") then do ws; some <$> expr else do set s2; pure none
      return ← statementEnd (.declaration vis n (some t) v)
    if (← peek) == some '=' && (← peekAt 1) != some '>' then
      failHere "[F-Type] a declaration needs a type: `name := value` or `name : Type = value`"
  set saved
  let e ← expr
  statementEnd (.expr e)

/-- `statement_end`: an optional source location, then the end of the line. -/
partial def statementEnd (s : SStmt) : Parser SStmt := do
  wsc
  let s ← if (← lit "<") then do
      let file ← if (← lit "\"") then stringChars '"' else do
        let state ← get
        let mut cs : Array Char := #[]
        repeat
          match ← peek with
          | some c =>
            if c == ':' || c == '>' || c == '"' || c == '\n' then break
            cs := cs.push c
            advance
          | none => break
        if cs.isEmpty then set state; failHere "a source location starts with its file"
        pure (String.ofList cs.toList).toUTF8.toList
      expect ":"
      let line ← locationNumber
      expect ":"
      let column ← locationNumber
      expect ">"
      wsc
      pure (SStmt.located file line column s)
    else pure s
  terminator
  pure s

partial def locationNumber : Parser Nat := do
  let .int n ← number | failHere "[S-Location] a line or column is a whole number"
  if n < 0 then failHere "[S-Location] a line or column is a whole number"
  if (← peek) == some '-' then
    failHere "[S-Location] a location is one line and one column, not a range"
  pure n.toNat

partial def plusBlock : Parser (List SStmt) := do
  expect "{"; ws
  let mut ss : Array SStmt := #[]
  while (← peek) != some '}' do
    if (← peek).isNone then failHere "unterminated block"
    ss := ss.push (← statement); ws
  expect "}"
  pure ss.toList
end

/-- Read a surface file (`[P-Read]` for `doir.peg`). -/
def parseSurface (text : String) : Except String (List SStmt) :=
  let chars := text.toList.toArray
  let p : Parser (List SStmt) := do
    ws
    let mut ss : Array SStmt := #[]
    while (← peek).isSome do
      ss := ss.push (← statement); ws
    pure ss.toList
  match p.run ⟨chars, 0⟩ with
  | .ok (prog, _) => .ok prog
  | .error (pos, message) =>
    let (l, c) := lineColumn chars pos
    match message.splitOn "] " with
    | tag :: rest@(_ :: _) =>
      if tag.startsWith "[" then .error s!"{tag}] {l}:{c}: {"] ".intercalate rest}"
      else .error s!"[P-Read] {l}:{c}: {message}"
    | _ => .error s!"[P-Read] {l}:{c}: {message}"

/-! ## Translation -/

abbrev D := StateT Nat (Except Diag)

def dfail {α : Type} (rule message : String) : D α := StateT.lift (.error { rule, message })

def temp : D Name := modifyGet fun n => (s!"%\"surface {n}\"", n + 1)

def named (n : String) : TypeExpr := .path ⟨[n]⟩

def line (n : Name) (t : TypeExpr) (v : Syntax.Value) : Decl := .mk .default n t (some v)

def nothingPath : Path := ⟨["nothing"]⟩

/-- The terminators: a body that ends with one ends there (`[WF-Term]`). -/
def isTerminator : SExpr → Bool
  | .call .tail .. => true
  | .call _ f _ => ["compiler.return", "compiler.block_result", "compiler.unreachable", "compiler.halt"].contains (toString f)
  | _ => false

/-- How a body ends: a block yields its last expression, a function returns it. -/
inductive Ending where
  | block | function (void : Bool)

mutual
/-- **[S-Type]** A surface type as a DOIR IR type: a type call is hoisted to a `t : type = …` line before the line that uses it. -/
partial def lowerType : SType → D (List Decl × TypeExpr)
  | .path p => pure ([], .path p)
  | .call f arguments => do
    let (ds, ps) ← atoms arguments
    let n ← temp
    pure (ds ++ [line n (named "type") (.call f ps)], named n)
  | .function ps r => lowerSig ps r

partial def lowerSig (ps : List SParam) (r : Option SType) : D (List Decl × TypeExpr) := do
  let mut ds : List Decl := []
  let mut out : Array Param := #[]
  for p in ps do
    match p with
    | .deduced n => out := out.push (.deduced n)
    | .typed n t d k =>
      let (dt, te) ← lowerType t
      ds := ds ++ dt
      out := out.push (.typed n te d k)
  let (dr, re) ← match r with
    | some t => do let (d, e) ← lowerType t; pure (d, some e)
    | none => pure ([], none)
  pure (ds ++ dr, .function out.toList re)

partial def atoms (es : List SExpr) : D (List Decl × List Path) := do
  let mut ds : List Decl := []
  let mut ps : Array Path := #[]
  for e in es do
    let (d, p) ← atom e
    ds := ds ++ d
    ps := ps.push p
  pure (ds, ps.toList)

/-- **[S-Hoist] Nested expressions are hoisted.**
An argument that is not a name is bound to a temporary on the line before, and the temporary is passed (`[WF-Arg]`).
A block passed as an argument is a quoted block; a function literal is a local function. -/
partial def atom : SExpr → D (List Decl × Path)
  | .path p => pure ([], p)
  | .lit _ =>
    dfail "S-Literal" "a constant passed as an argument needs its type written: `(3 : std.u32)`"
  | .block ss => do
    let n ← temp
    let body ← stmts ss .block
    pure ([line n (named "block") (.block body)], ⟨[n]⟩)
  | e => do
    let n ← temp
    pure (← lineFor n .deduce e, ⟨[n]⟩)

/-- The lines that bind `name : ty` to the value of `e`. -/
partial def lineFor (name : Name) (ty : TypeExpr) : SExpr → D (List Decl)
  | .lit l =>
    if ty == .deduce then
      dfail "S-Literal" s!"the constant bound to `{name}` needs its type written: `{name} : T = …` or `(… : T)`"
    else pure [line name ty (.constant l)]
  | .path p => pure [line name ty (.path p)]
  | .annot e t => do
    let (dt, te) ← lowerType t
    pure (dt ++ (← lineFor name te e))
  | .call m f arguments => do
    let arguments := if toString f == "std.if" && arguments.length == 2 then
        arguments ++ [.block [.expr (.call .none ⟨["compiler", "block_result"]⟩ [.path nothingPath])]]
      else arguments
    let (ds, ps) ← atoms arguments
    let v : Syntax.Value := match m with
      | .none => .call f ps
      | .tail => .call ⟨["compiler", "calls", "tail"]⟩ (f :: ps)
      | .inline => .call ⟨["compiler", "calls", "inline"]⟩ (f :: ps)
      | .flatten => .call ⟨["compiler", "calls", "flatten"]⟩ (f :: ps)
    pure (ds ++ [line name ty v])
  | .block ss => do
    if ty.isMarker "namespace" || ty.isMarker "type" then
      pure [line name ty (.block (← declarations ss (fields := ty.isMarker "type")))]
    else pure [line name ty (.block (← stmts ss .block))]
  | .function ps r body => do
    unless ty == .deduce do
      dfail "S-Function" s!"`{name}` is a function: its type is its signature, `{name} := (…) -> R => …`"
    let (ds, sig) ← lowerSig ps r
    let void := match r with
      | none => true
      | some (.path p) => toString p == "void"
      | _ => false
    let ss := match body with
      | .block ss => ss
      | e => [.expr e]
    pure (ds ++ [line name sig (.block (← stmts ss (.function void)))])
  | .ftype ps r => do
    let (ds, sig) ← lowerSig ps r
    pure (ds ++ [line name (if ty == .deduce then named "type" else ty) (.type sig)])

/-- One statement's lines. -/
partial def statementLines : SStmt → D (List Decl)
  | .declaration vis n t v => do
    let (dt, te) ← match t with
      | some t => lowerType t
      | none => pure ([], .deduce)
    match v with
    | none => pure (dt ++ [.mk vis n te none])
    | some e =>
      let ds ← lineFor n te e
      -- The declaration itself is the last line; the visibility is its.
      let ds := match ds.reverse with
        | .mk _ m ty val :: before => (.mk vis m ty val :: before).reverse
        | [] => []
      pure (dt ++ ds)
  | .expr e => lineFor "_" .deduce e
  | .located file l col s => do pure ((← locationLines file l col) ++ (← statementLines s))

/-- **[S-Location] A source location is sugar.**
`<"file":line:column>` after a statement is `compiler.meta.set_location(file, line, column)` on the line before the statement's lines (`[X-Location]`), its three arguments bound to constants first (`[WF-Arg]`).
The unquoted form `<file:line:column>` reads the file up to the `:`. -/
partial def locationLines (file : List UInt8) (l col : Nat) : D (List Decl) := do
  let f ← temp
  let ln ← temp
  let cn ← temp
  pure [line f (.path ⟨["std", "byte_pointer"]⟩) (.constant (.string file)),
        line ln (.path ⟨["std", "u32"]⟩) (.constant (.int l)),
        line cn (.path ⟨["std", "u32"]⟩) (.constant (.int col)),
        line "_" (named "void") (.call ⟨["compiler", "meta", "set_location"]⟩ [⟨[f]⟩, ⟨[ln]⟩, ⟨[cn]⟩])]

/-- **[S-Block] A body's last expression is its value.**
A block's last line becomes `compiler.block_result(e)`, a function body's `compiler.return(e)`; a body that ends with a terminator ends there, and one that ends with a declaration, or a void function's body, yields `nothing`. -/
partial def stmts (ss : List SStmt) (ending : Ending) : D (List Decl) := do
  let finish (p : Path) : Decl := match ending with
    | .block => line "_" .deduce (.call ⟨["compiler", "block_result"]⟩ [p])
    | .function _ => line "_" .deduce (.call ⟨["compiler", "return"]⟩ [p])
  let mut out : List Decl := []
  for s in ss.dropLast do
    out := out ++ (← statementLines s)
  -- The last statement's location goes before it; the statement still ends the body.
  let mut last := ss.getLast?
  while true do
    match last with
    | some (.located file l col s) =>
      out := out ++ (← locationLines file l col)
      last := some s
    | _ => break
  match last, ending with
  | some (.expr e), _ =>
    if isTerminator e then return out ++ (← lineFor "_" .deduce e)
    if let .function true := ending then
      return out ++ (← lineFor "_" .deduce e) ++ [finish nothingPath]
    let (ds, p) ← atom e
    pure (out ++ ds ++ [finish p])
  | some s, _ => pure (out ++ (← statementLines s) ++ [finish nothingPath])
  | none, _ => pure [finish nothingPath]

/-- A namespace's or an aggregate type's lines: declarations, no terminator. -/
partial def declarations (ss : List SStmt) (fields : Bool := false) : D (List Decl) := do
  let mut out : List Decl := []
  for s in ss do
    if fields && s matches .located .. then
      dfail "S-Location" "a field is not a line that runs, so it has no source location"
    out := out ++ (← statementLines s)
  pure out
end

/-- **[S-Desugar]** A surface program as DOIR IR. -/
def desugar (ss : List SStmt) : Except Diag Program :=
  (declarations ss).run' 0

/-- Read, translate and lower a surface program (`[S-Desugar]`, `[S-ToRuntime]`). -/
def checkSource (source : String) : Check Module := do
  let ss ← (parseSurface source).mapError Lower.tagged
  let p ← desugar ss
  (·.module) <$> Lower.lowerProgramFull p (autoRuntime := true)

/-! ## Worked surface programs -/

structure Case where
  name : String
  source : String
  entry : String := "main"
  arguments : List Value := []
  rejectRule : Option String := none
  outcome : Option Outcome := none
  events : List Event := []

def Case.passes (c : Case) : Bool :=
  match checkSource c.source, c.rejectRule with
  | .error d, some r => d.rule == r
  | .error _, none => false
  | .ok _, some _ => false
  | .ok m, none =>
    match c.outcome, m.functions.findIdx? (·.name == c.entry) with
    | some o, some f =>
      let (o', evs) := Doir.run m f c.arguments
      refines (o', evs.toList) (o, c.events) && refines (o, c.events) (o', evs.toList)
    | none, _ => true
    | some _, none => false

def Case.report (c : Case) : String :=
  match checkSource c.source with
  | .error d => s!"{c.name}: rejected {d}"
  | .ok m => match m.functions.findIdx? (·.name == c.entry) with
    | some f => s!"{c.name}: accepted, {(Doir.run m f c.arguments).1.render}"
    | none => s!"{c.name}: accepted, no `{c.entry}`"

/-- The sampler from `tests/syntax/surface.accept.doir`, run. -/
def samplerSource : String := "
u32 : alias = std.u32
math : namespace = {
    export twice := (value: u32) -> u32 => value `std.integer.add` value
    export sum := (left: u32, right: u32 = 1) -> u32 = {
        total := left `std.integer.add` right |> twice() |> inline twice
        std.if(std.integer.is_equal(total, (0 : u32)), { compiler.return(total) })
        total
    }
    identity := (T: deduced type, value: T) -> T => value
    scale := (value: u32, factor: comptime u32 = 3) -> u32 => value `std.integer.multiply` factor
    flat := (value: u32) -> u32 => flatten twice(value)
}
main := () -> u32 => math.sum((2 : u32))
"

def sampler : Case :=
  { name := "sampler", source := samplerSource,
    outcome := some (.returned (some (Programs.u 32 12))) }

/-- A loop and a heap collection in surface syntax: blocks are arguments, the counter is a stack cell, and the constants cross to runtime implicitly (`[S-ToRuntime]`). -/
def loopSource : String := "
u64 : alias = std.u64
u64_pointer : type = compiler.types.pointer(u64)
doir : namespace = {
    trace : (value: u64) -> void
}
main := () -> u64 = {
    counter : u64_pointer = std.stack.allocate(u64)
    std.pointers.store(counter, (0 : u64))
    items : u64_pointer = std.collect_while(
        { std.pointers.load(counter) `std.integer.is_less` (4 : u64) },
        {
            current := std.pointers.load(counter)
            std.pointers.store(counter, current `std.integer.add` (1 : u64))
            current `std.integer.multiply` current
        })
    last := std.pointers.offset(items, (24 : std.i64)) |> std.pointers.load
    doir.trace(std.fat_pointers.size(items))
    std.fat_pointers.free(items)
    last
}
"

def loop : Case :=
  { name := "collect_squares", source := loopSource,
    outcome := some (.returned (some (Programs.u 64 9))),
    events := [.extern "doir.trace" [Programs.u 64 4] none] }

def voidSource : String := "
doir : namespace = {
    trace : (value: std.u32) -> void
}
main := () -> void = {
    doir.trace((5 : std.u32))
}
"

def voidBody : Case :=
  { name := "void_function_ends_with_a_call", source := voidSource,
    outcome := some (.returned none), events := [.extern "doir.trace" [Programs.u 32 5] none] }

def locationSource : String := "
twice := (value: std.u32) -> std.u32 => value `std.integer.add` value <\"main.c\":3:5>
main := () -> std.u32 = {
    result := twice((21 : std.u32)) <main.c:7:9>
    result <\"main.c\":8:2>
}
"

def locations : Case :=
  { name := "source_locations_are_sugar", source := locationSource,
    outcome := some (.returned (some (Programs.u 32 42))) }

/-- `tail f(x)` is sugar for `compiler.calls.tail(f, x)` (`[B-Tail]`). -/
def tailSource : String := "
count_down := (remaining: std.u64, accumulator: std.u64) -> std.u64 = {
    std.if(std.integer.is_equal(remaining, (0 : std.u64)), { compiler.return(accumulator) })
    tail count_down(remaining `std.integer.subtract` (1 : std.u64), accumulator `std.integer.add` (2 : std.u64))
}
main := () -> std.u64 => count_down((1000 : std.u64), (0 : std.u64))
"

def tailSugar : Case :=
  { name := "tail_is_sugar_for_compiler_calls_tail", source := tailSource,
    outcome := some (.returned (some (Programs.u 64 2000))) }

-- The sugar makes a real tail call, not an ordinary one.
#guard match checkSource tailSource with
  | .ok m => (m.functions.find? (·.name == "count_down")).any fun f =>
      (f.body.map Programs.regionOps).getD [] |>.contains .tailCall
  | .error _ => false

def all : List Case :=
  [sampler, loop, voidBody, locations, tailSugar,
   { name := "location_range", rejectRule := some "S-Location", source := "
main := () -> std.u32 => (1 : std.u32) <\"main.c\":12-14:5>
" },
   { name := "location_on_a_field", rejectRule := some "S-Location", source := "
point : type = {
    x : std.u32 <\"main.c\":2:5>
}
" },
   { name := "unannotated_constant", rejectRule := some "S-Literal", source := "
main := () -> std.u32 => std.integer.add(1, 2)
" },
   { name := "declaration_without_a_type", rejectRule := some "F-Type", source := "
main = () -> std.u32 => (1 : std.u32)
" },
   { name := "call_of_a_call", rejectRule := some "S-Call", source := "
constant_one := () -> std.u32 => (1 : std.u32)
main := () -> std.u32 => constant_one()()
" }]

-- A function, not a constant, and kept out of closed-term extraction: a compiled program computes its constants when it starts, and these run every example.
set_option compiler.extract_closed false in
def failures (_ : Unit) : List String := (all.filter (!·.passes)).map Case.report

#guard failures () == []

/-- **[S-Text] The translation is DOIR IR text.**
Rendering an accepted program's translation and reading it back with the IR reader gives the same declarations, so a surface program can be handed to any tool as `.ir.doir`. -/
def translationsReadBack : Bool :=
  all.all fun c => c.rejectRule.isSome ||
    match (parseSurface c.source).toOption.map desugar with
    | some (.ok p) => Parse.roundTrips p
    | _ => false

#guard translationsReadBack

end Doir.Surface
