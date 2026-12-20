import MizuSpecification.«00_Numeric»

/-!
# The Eight Declaration Forms

DOIR is small: every line is a declaration, and there are eight kinds of declaration.
Control flow, arithmetic, memory, modifiers and attributes are not syntax: they are calls to functions some level defines.
`std.integer.add` and `std.if` are ordinary call bindings, and what they mean is what `std` says they mean (`04_Std`), or, in a build that does not import `std`, what the backend that defines them says.

This module is the abstract syntax of that language and the rules that need nothing but the syntax.
`02_Parse` reads it from text (grammar `doir_ir.peg`); `05_Lower` resolves names and gives a `std`-level program its meaning.
-/

namespace Doir.Syntax
open _root_.Mizu

/-- An identifier.
`_` in a name position is the anonymous name: nothing can refer to it. -/
abbrev Name := String

/-- A qualified path, `math.vector2.x`: one identifier per segment (`[R-Qual]`). -/
structure Path where
  segs : List Name
  deriving DecidableEq, Repr, Inhabited, Hashable

instance : ToString Path := ⟨fun p => ".".intercalate p.segs⟩

def Path.ofString (s : String) : Path := ⟨s.splitOn "."⟩

/-- A constant (`[V-Literal]`).

An integer is written in decimal, `0x` hex, `0b` binary or `0o` octal.
A float is written in decimal and kept exactly, as `mantissa × 10^exponent`, until its type rounds it.
A character is its code point; a string is its UTF-8 bytes. -/
inductive Literal where
  | int (value : Int)
  | float (negative : Bool) (mantissa : Nat) (exponent : Int)
  | char (code : Nat)
  | string (bytes : List UInt8)
  deriving DecidableEq, Repr, Inhabited

mutual
/-- **[TF-Name] A type position is a name or a function type.**

A constructed type is never written inline: a type former is an ordinary comptime call, so its result is bound to a name first, `u8_pointer : type = compiler.types.pointer(std.u8)`, and the name is used.
`_` asks for the type to be deduced (`[D-Deduce]`).
The abstract syntax cannot say anything else, so the rule holds by construction. -/
inductive TypeExpr where
  | path (p : Path)
  | deduce
  /-- `(params) -> result`; with no `-> result`, the function returns `void`. -/
  | function (params : List Param) (result : Option TypeExpr)
  deriving Repr, Inhabited

/-- A parameter: `T: deduced type`, or `name: Type` with an optional default constant (`[F-Default]`).
`name: comptime Type` takes only values known at compile time, and each emitted body of the function is specialized on its value (`[C-Comptime]`). -/
inductive Param where
  | deduced (name : Name)
  | typed (name : Name) (ty : TypeExpr) (default : Option Literal) (comptime : Bool := false)
  deriving Repr, Inhabited
end

mutual
def TypeExpr.beq : TypeExpr → TypeExpr → Bool
  | .path p, .path q => p == q
  | .deduce, .deduce => true
  | .function ps r, .function qs s => Param.beqList ps qs && TypeExpr.beqOpt r s
  | _, _ => false
def TypeExpr.beqOpt : Option TypeExpr → Option TypeExpr → Bool
  | none, none => true
  | some a, some b => TypeExpr.beq a b
  | _, _ => false
def Param.beq : Param → Param → Bool
  | .deduced a, .deduced b => a == b
  | .typed a t d c, .typed b u e k => a == b && TypeExpr.beq t u && d == e && c == k
  | _, _ => false
def Param.beqList : List Param → List Param → Bool
  | [], [] => true
  | a :: as, b :: bs => Param.beq a b && Param.beqList as bs
  | _, _ => false
end

instance : BEq TypeExpr := ⟨TypeExpr.beq⟩
instance : BEq Param := ⟨Param.beq⟩

def Param.name : Param → Name
  | .deduced n => n
  | .typed n .. => n

def TypeExpr.named (s : String) : TypeExpr := .path (Path.ofString s)

/-- `export` makes a declaration visible to the levels above; `internal` keeps it in its file. -/
inductive Visibility where
  | default | export | internal
  deriving DecidableEq, Repr, Inhabited

mutual
/-- The value of a declaration: a constant, a block, a call, a path, or a function type.
Arguments of a call are paths only (`[WF-Arg]`). -/
inductive Value where
  | constant (lit : Literal)
  | block (body : List Decl)
  | call (callee : Path) (arguments : List Path)
  | path (p : Path)
  | type (t : TypeExpr)
  deriving Repr, Inhabited

/-- One line of DOIR: `name : Type = value`, with the value optional. -/
inductive Decl where
  | mk (visibility : Visibility) (name : Name) (ty : TypeExpr) (value : Option Value)
  deriving Repr, Inhabited
end

def Decl.name : Decl → Name | .mk _ n _ _ => n
def Decl.ty : Decl → TypeExpr | .mk _ _ t _ => t
def Decl.value : Decl → Option Value | .mk _ _ _ v => v
def Decl.visibility : Decl → Visibility | .mk v _ _ _ => v

mutual
def Value.beq : Value → Value → Bool
  | .constant a, .constant b => a == b
  | .block a, .block b => Decl.beqList a b
  | .call f as, .call g bs => f == g && as == bs
  | .path p, .path q => p == q
  | .type t, .type u => t == u
  | _, _ => false
def Value.beqOpt : Option Value → Option Value → Bool
  | none, none => true
  | some a, some b => Value.beq a b
  | _, _ => false
def Decl.beq : Decl → Decl → Bool
  | .mk v n t x, .mk w m u y => v == w && n == m && t == u && Value.beqOpt x y
def Decl.beqList : List Decl → List Decl → Bool
  | [], [] => true
  | a :: as, b :: bs => Decl.beq a b && Decl.beqList as bs
  | _, _ => false
end

instance : BEq Value := ⟨Value.beq⟩
instance : BEq Decl := ⟨Decl.beq⟩

/-- A file: the declarations at its root. -/
abbrev Program := List Decl

/-! ## The eight forms -/

/-- **[F-Forms] Every declaration is one of eight forms.**

```
%1 : std.pointer_sized = 5                      // #1: Constant binding
%2 : block = {                                  // #2: Block binding (quoted code)
    six : std.pointer_sized = 6
    _ : _ = compiler.block_result(six)               // #3: Call binding
}
%3 : alias = %1                                 // #4: Alias (another name for %1)
math : namespace = {                            // #5: Namespace
    vector2 : type = {                          // #6: Type (an aggregate's fields)
        x : std.pointer_sized                   // #7: Valueless binding
        y : std.pointer_sized
    }
    length : (vector: vector2) -> std.pointer_sized = { // #8: Function definition
      _ : _ = compiler.return(result)
    }
}
```

Seven forms produce a binding; the alias form only adds a name.
The form follows from the declared type and the shape of the value:

| Declared type | Value | Form |
| --- | --- | --- |
| any | constant | #1 constant |
| `block` | block | #2 block, quoted: it runs where a call splices it |
| a value type | block | #2 block, run in place: its value is its `compiler.block_result` (`[B-Result]`) |
| any | call | #3 call |
| `alias`, or any | path | #4 alias (`[A-Bind]`: a path value names an existing binding) |
| `namespace` | block | #5 namespace |
| `type` | block, or function type | #6 type: an aggregate's fields, or a function type |
| any | none | #7 valueless: a field, or a prototype when its type is a function type |
| a function type | block | #8 function definition |

Whether a declared type is a function type can depend on what a name resolves to (`has_flag : has_flag_t = { ... }`), so `Decl.form` takes that answer from resolution. -/
inductive Form where
  | constant | block | call | alias | namespace | type | valueless | function
  deriving DecidableEq, Repr, Inhabited

/-- The number v1 and this specification give each form. -/
def Form.number : Form → Nat
  | .constant => 1 | .block => 2 | .call => 3 | .alias => 4
  | .namespace => 5 | .type => 6 | .valueless => 7 | .function => 8

def TypeExpr.isMarker (t : TypeExpr) (m : String) : Bool := t == TypeExpr.named m

/-- **[WF-Val] Each declaration has one form.**

A declaration whose type and value fit no row of the table in `[F-Forms]` is ill-formed: a namespace or an aggregate whose value is not a block, an alias whose value is not a path, a block binding whose value is not a block, or a marker type (`namespace`, `alias`) with no value. -/
def Decl.form (isFunctionType : TypeExpr → Bool) (d : Decl) : Except String Form :=
  let t := d.ty
  match d.value with
  | none =>
    if t.isMarker "namespace" || t.isMarker "alias" || t.isMarker "block" then
      .error s!"[WF-Val] `{d.name}` is a {repr t} and needs a value"
    else .ok .valueless
  | some (.constant _) =>
    if t.isMarker "namespace" || t.isMarker "type" || t.isMarker "block" || t.isMarker "alias" then
      .error s!"[WF-Val] `{d.name}` cannot be a constant"
    else .ok .constant
  | some (.call ..) =>
    if t.isMarker "namespace" || t.isMarker "alias" || t.isMarker "block" then
      .error s!"[WF-Val] `{d.name}` cannot be bound to a call"
    else .ok .call
  | some (.path _) =>
    if t.isMarker "namespace" || t.isMarker "block" then
      .error s!"[WF-Val] `{d.name}` cannot be another name for a binding"
    else .ok .alias
  | some (.type _) =>
    if t.isMarker "type" then .ok .type
    else .error s!"[WF-Val] `{d.name}` has a function type as its value, so its type is `type`"
  | some (.block _) =>
    if t.isMarker "namespace" then .ok .namespace
    else if t.isMarker "type" then .ok .type
    else if t.isMarker "block" then .ok .block
    else if t.isMarker "alias" then .error s!"[WF-Val] alias `{d.name}` names a path, not a block"
    else if isFunctionType t then .ok .function
    else .ok .block

/-- **[WF-Unique] One declaration per name per block.**

A block may not declare a name twice.
Namespaces are the one thing that may be reopened (`[R-Merge]`), and `_` declarations have no name, so they never collide. -/
def checkUnique (decls : List Decl) : Except String Unit := do
  let mut seen : List (Name × Bool) := []
  for d in decls do
    if d.name == "_" then continue
    let isNs := d.ty.isMarker "namespace"
    match seen.find? (·.1 == d.name) with
    | some (_, wasNs) =>
      if !(isNs && wasNs) then
        throw s!"[WF-Unique] `{d.name}` is declared twice in one block"
    | none => seen := (d.name, isNs) :: seen

/-- The words a line's type is written with: the form markers, the pack marker, the empty type and its value. -/
def markers : List Name := ["type", "block", "namespace", "alias", "pack", "void", "nothing"]

/-- **[WF-Marker] A marker is not a name.**

`type`, `block`, `namespace`, `alias`, `pack`, `void` and `nothing` decide how a line reads (`[F-Forms]`) before any name is looked up, so no declaration or parameter may be named one of them: a binding named `type` would make `x : type = …` mean two things.
They are not keywords: a path may still have them as later segments (`x.type`), and the grammar reads them as identifiers. -/
def checkMarkers (decls : List Decl) : Except String Unit := do
  for d in decls do
    if markers.contains d.name then
      throw s!"[WF-Marker] `{d.name}` is how a line is written, so it cannot be a name; choose another"
    if let .function ps _ := d.ty then
      for p in ps do
        if markers.contains p.name then
          throw s!"[WF-Marker] `{p.name}` is how a line is written, so it cannot name a parameter"

/-! ## Text

`render` writes the canonical text of a program, which `02_Parse` reads back: `parse (render p) = p` (`[P-RoundTrip]`). -/

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!

def escapeByte (b : UInt8) : String :=
  match b.toNat with
  | 10 => "\\n" | 9 => "\\t" | 13 => "\\r" | 92 => "\\\\" | 34 => "\\\"" | 39 => "\\'"
  | n => if 32 ≤ n && n < 127 then (Char.ofNat n).toString
         else "\\x" ++ (hexDigit (n / 16)).toString ++ (hexDigit n).toString

def Literal.render : Literal → String
  | .int v => toString v
  | .float neg m e =>
    (if neg then "-" else "") ++ toString m ++ s!"e{e}"
  | .char c => "'" ++ escapeByte (UInt8.ofNat c) ++ "'"
  | .string bs => "\"" ++ String.join (bs.map escapeByte) ++ "\""

mutual
def TypeExpr.render : TypeExpr → String
  | .path p => toString p
  | .deduce => "_"
  | .function ps r =>
    "(" ++ Param.renderList ps ++ ")" ++
      (match r with | none => "" | some t => " -> " ++ TypeExpr.render t)
def Param.render : Param → String
  | .deduced n => s!"{n}: deduced type"
  | .typed n t d k =>
    s!"{n}: " ++ (if k then "comptime " else "") ++ TypeExpr.render t ++
      (match d with | none => "" | some l => s!" = {l.render}")
def Param.renderList : List Param → String
  | [] => ""
  | [p] => Param.render p
  | p :: ps => Param.render p ++ ", " ++ Param.renderList ps
end

def Visibility.prefix : Visibility → String
  | .default => "" | .export => "export " | .internal => "internal "

mutual
def Value.render (indent : String) : Value → String
  | .constant l => l.render
  | .block ds => "{\n" ++ Decl.renderList (indent ++ "    ") ds ++ indent ++ "}"
  | .call f arguments => toString f ++ "(" ++ ", ".intercalate (arguments.map toString) ++ ")"
  | .path p => toString p
  | .type t => t.render
def Decl.render (indent : String) : Decl → String
  | .mk vis n t v =>
    indent ++ vis.prefix ++ n ++ " : " ++ t.render ++
      (match v with | none => "" | some x => " = " ++ Value.render indent x) ++ "\n"
def Decl.renderList (indent : String) : List Decl → String
  | [] => ""
  | d :: ds => Decl.render indent d ++ Decl.renderList indent ds
end

def Program.render (p : Program) : String := Decl.renderList "" p

end Doir.Syntax
