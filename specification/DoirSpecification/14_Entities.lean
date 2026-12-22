import EcrsSpecification.«03_File»
import DoirSpecification.«02_Parse»
import DoirSpecification.«08_Typing»

/-!
# Declarations as Entities

A program is kept in the entity store like everything else: each declaration is an entity, and what the eight forms say of it are its attributes.
This module says which attributes those are, by writing a program into a store and reading it back.

Three things are this one correspondence:

- reflection, where compile-time code reads the attributes of a declaration (`[AT-Get]`);
- building, where it makes entities with these attributes, which then mean the lines they stand for (`[IR-Build]`);
- a `.bin.doir` file, which is a store with a program in it (`[BIN-Layout]`).
-/

namespace Doir.Entities
open Doir Doir.Syntax
open _root_.Ecrs (Entity Store)

/-- The number of a core component (`[AT-Core]`). -/
def coreId (name : String) : Nat := ((coreAttributes.named? name).map (·.id)).getD 0

def textOf (s : String) : Ecrs.Field := .bytes s.toUTF8.data.toList

/-- What `value` says a declaration's value is; the number is the attribute's `kind`. -/
inductive ValueKind where
  | none | constant | block | call | path | type
  deriving DecidableEq, Repr, Inhabited

def ValueKind.all : List ValueKind := [.none, .constant, .block, .call, .path, .type]

/-- The attributes that say how a declaration was written (`[E-Declaration]`). -/
def structural : List String :=
  ["name", "parent", "flags", "declared_type", "value", "argument", "signature", "parameter", "path", "constant"]

/-! ## Writing -/

structure Writing where
  store : Store := { schema := coreAttributes }
  /-- The entity of each path and constant written so far: they have no identity, so one of a text is enough. -/
  shared : _root_.Std.HashMap (Nat × String) Entity := {}
  /-- The namespace-level declarations and fields, by their paths. -/
  places : Array (Entity × List Name) := #[]

abbrev Write := StateM Writing

/-- Make an entity; 0 when a store has no more. -/
def make : Write Entity := modifyGet fun w => match w.store.create with
  | some (e, store) => (e, { w with store })
  | none => (0, w)

/-- Attach a core attribute. -/
def put (e : Entity) (component : String) (payload : List Ecrs.Field) : Write Unit := modify fun w =>
  { w with store := (w.store.set (coreId component) e payload).getD w.store }

/-- The entity of a path or a constant, by its text. -/
def shared (component text : String) : Write Entity := do
  let key := (coreId component, text)
  if let some e := (← get).shared[key]? then return e
  let e ← make
  put e component [textOf text]
  modify fun w => { w with shared := w.shared.insert key e }
  return e

/-- **[E-Declaration] A declaration is an entity.**

| Attribute | Of | What it holds |
| --- | --- | --- |
| `name` | a declaration or parameter | its name; one named `_` has none |
| `parent` | a declaration, parameter or argument | the block, file, signature or call it is in |
| `flags` | a declaration, a file | `export` and `unexport`; `implicit_stages` for surface DOIR (`[S-ToRuntime]`) |
| `declared_type` | a declaration | the type it is written with, a path or a signature |
| `value` | a declaration with a value | a kind, and what the value is: 1 a constant, 2 a block, 3 the callee of a call, 4 a path, 5 a function type |
| `argument` | an argument of a call | the path passed |
| `signature` | a function type | its result, 0 when none is written, and the declaration it is part of |
| `parameter` | a parameter | a kind, 1 deduced and 2 `comptime`; its type; its default, or 0 |
| `path` | a path | its text; `_` for a type left to be deduced |
| `constant` | a constant | its text (`[V-Literal]`) |

The lines of a block, the parameters of a signature and the arguments of a call are the entities whose `parent` it is, in the order they were made (`[EC-Order]`).
A file is an entity too, the first of a `.bin.doir`. -/
partial def writeType (declaration : Entity) : TypeExpr → Write Entity
  | .deduce => shared "path" "_"
  | .path p => shared "path" (toString p)
  | .function parameters result => do
    let e ← make
    put e "signature" [.entity (← match result with | none => pure 0 | some t => writeType declaration t), .entity declaration]
    for p in parameters do
      let q ← make
      put q "name" [textOf p.name]
      put q "parent" [.entity e]
      match p with
      | .deduced _ => put q "parameter" [.integer 1, .entity 0, .entity 0]
      | .typed _ t d c =>
        let default ← match d with | none => pure 0 | some l => shared "constant" l.render
        put q "parameter" [.integer (if c then 2 else 0), .entity (← writeType declaration t), .entity default]
    return e

partial def writeDeclaration (parent : Entity) (place : Option (List Name)) (d : Decl) : Write Unit := do
  let e ← make
  put e "parent" [.entity parent]
  let here := if d.name == "_" then none else place.map (· ++ [d.name])
  if d.name != "_" then put e "name" [textOf d.name]
  if let some path := here then modify fun w => { w with places := w.places.push (e, path) }
  match d.visibility with
  | .default => pure ()
  | .export => put e "flags" [.integer 1]
  | .unexport => put e "flags" [.integer 2]
  put e "declared_type" [.entity (← writeType e d.ty)]
  let value (kind : ValueKind) (target : Entity) := put e "value" [.integer (ValueKind.all.idxOf kind), .entity target]
  match d.value with
  | none => pure ()
  | some (.constant l) => value .constant (← shared "constant" l.render)
  | some (.path p) => value .path (← shared "path" (toString p))
  | some (.type t) => value .type (← writeType e t)
  | some (.call f arguments) =>
    value .call (← shared "path" (toString f))
    for p in arguments do
      let target ← shared "path" (toString p)
      let a ← make
      put a "parent" [.entity e]
      put a "argument" [.entity target]
  | some (.block ds) =>
    value .block 0
    let inside := if d.ty.isMarker "namespace" || d.ty.isMarker "type" then here else none
    for d in ds do writeDeclaration e inside d

/-- Write a file, giving its entity; `root` is the segment its paths start with, if it has one. -/
def writeFile (root : List Name) (surface : Bool) (p : Program) : Write Entity := do
  let e ← make
  modify fun w => { w with places := w.places.push (e, root) }
  put e "flags" [.integer (if surface then 2 ^ ((coreFlags.lookup "implicit_stages").getD 0) else 0)]
  for d in p do writeDeclaration e (some root) d
  return e

/-! ## Reading -/

structure Reading where
  store : Store
  children : _root_.Std.HashMap Entity (Array Entity)
  /-- What names an entity that a declaration refers to directly: only a program being built has such references (`[IR-Build]`). -/
  named : Entity → Option Path := fun _ => none
  /-- The names of a file's surface temporaries, which another file may use too. -/
  rename : Name → Name := id
  /-- The entities other entities refer to. -/
  referenced : _root_.Std.HashMap Entity Unit := {}

def Reading.of (store : Store) : Reading :=
  { store, children := store.table.toList.foldl (init := {}) fun children (key, payload) =>
      match key.component == coreId "parent", payload with
      | true, [.entity parent] => children.insert parent ((children.getD parent #[]).push key.entity)
      | _, _ => children
    referenced := store.table.toList.foldl (init := {}) fun referenced (key, payload) =>
      if key.component == coreId "parent" then referenced
      else payload.foldl (fun referenced field => field.references.foldl (·.insert · ()) referenced) referenced }

def malformed {α : Type} (e : Entity) (message : String) : Check α := fail "E-Declaration" s!"entity {e} {message}"

def Reading.get? (r : Reading) (e : Entity) (component : String) : Option (List Ecrs.Field) := r.store.get? (coreId component) e

def Reading.text? (r : Reading) (e : Entity) (component : String) : Option String :=
  match r.get? e component with
  | some [.bytes bytes] => String.fromUTF8? ⟨bytes.toArray⟩
  | _ => none

/-- Read a text back with the reader of `02_Parse`. -/
def Reading.parsed {α : Type} (r : Reading) (e : Entity) (component : String) (parser : Parse.Parser α) : Check α := do
  let some text := r.text? e component | malformed e s!"has no `{component}`"
  match Parse.readAll parser text with
  | .ok [value] => pure value
  | _ => malformed e s!"has the {component} `{text}`, which does not read"

def Reading.name (r : Reading) (e : Entity) : Name := ((r.text? e "name").map r.rename).getD "_"

/-- What a reference names: a path as it was written, or a declaration that was built. -/
def Reading.path (r : Reading) (e : Entity) : Check Path := do
  if let some p := r.named e then return p
  let p ← r.parsed e "path" Parse.path
  return ⟨p.segs.map r.rename⟩

def Reading.constant (r : Reading) (e : Entity) : Check Literal := r.parsed e "constant" Parse.constant

/-- The entities in `e` that have an attribute, in order, with its fields. -/
def Reading.inside (r : Reading) (e : Entity) (component : String) : List (Entity × List Ecrs.Field) :=
  (r.children.getD e #[]).toList.filterMap fun c => (r.get? c component).map (c, ·)

mutual
def Reading.type (r : Reading) (e : Entity) : (fuel : Nat) → Check TypeExpr
  | 0 => malformed e "is nested too deeply"
  | fuel + 1 => do
    if r.text? e "path" == some "_" then return .deduce
    let some [.entity result, _] := r.get? e "signature" | return .path (← r.path e)
    let parameters ← (r.inside e "parameter").mapM fun (q, fields) => do
      let [.integer kind, .entity type, .entity default] := fields | malformed q "is no parameter"
      if kind == 1 then return Param.deduced (r.name q)
      return .typed (r.name q) (← r.type type fuel) (← if default == 0 then pure none else some <$> r.constant default) (kind == 2)
    return .function parameters (← if result == 0 then pure none else some <$> r.type result fuel)

/-- The declaration an entity is, read back. -/
def Reading.declaration (r : Reading) (e : Entity) : (fuel : Nat) → Check Decl
  | 0 => malformed e "is nested too deeply"
  | fuel + 1 => do
    let some [.entity type] := r.get? e "declared_type" | malformed e "has no `declared_type`"
    let type ← r.type type fuel
    let visibility : Visibility := match r.get? e "flags" with
      | some [.integer 1] => .export | some [.integer 2] => .unexport | _ => .default
    let some [.integer kind, .entity target] := r.get? e "value" | return .mk visibility (r.name e) type none
    let value ← match ValueKind.all[kind.toNat]? with
      | some .constant => Value.constant <$> r.constant target
      | some .path => Value.path <$> r.path target
      | some .type => Value.type <$> r.type target fuel
      | some .call => do
        let arguments ← (r.inside e "argument").mapM fun (a, fields) => match fields with
          | [.entity value] => r.path value
          | _ => malformed a "is no argument"
        pure (Value.call (← r.path target) arguments)
      | some .block => Value.block <$> r.lines e fuel
      | _ => malformed e s!"has a value of kind {kind}, which there is not"
    return .mk visibility (r.name e) type (some value)

/-- The lines of a block or a file. -/
def Reading.lines (r : Reading) (e : Entity) : (fuel : Nat) → Check (List Decl)
  | 0 => malformed e "is nested too deeply"
  | fuel + 1 => do
    let parameterLines ← match r.get? e "declared_type" with
      | some [.entity signature] => pure ((r.inside signature "parameter").flatMap fun (q, _) => alias q)
      | _ => pure []
    let lines ← (r.inside e "declared_type").mapM fun (line, _) => do pure ((← r.declaration line fuel) :: alias line)
    return parameterLines ++ lines.flatten
where
  /-- A built line refers to another by its entity, so the other gets a name nothing else has. -/
  alias (e : Entity) : List Decl :=
    match r.named e, r.referenced.contains e with
    | some ⟨[n]⟩, true => [.mk .default n (.named "alias") (some (.path ⟨[r.name e]⟩))]
    | _, _ => []
end

/-- The deepest a declaration may be nested. -/
def nestingLimit : Nat := 1000

/-! ## Files -/

/-- A store holding one file's program. -/
def ofProgram (surface : Bool) (p : Program) : Store :=
  let store := ((writeFile [] surface p).run {}).2.store
  -- A file declares only the attributes it has.
  { store with schema := store.schema.filter fun c => !(store.holders c.id).isEmpty }

/-- The program of a store read from a file, and whether it is surface DOIR; a store with no entity has none.
`file` tells its surface temporaries from those of the file that pastes it (`[S-Desugar]`). -/
def toProgram (file : String) (store : Store) : Check (Program × Bool) := do
  if store.made == 0 then return ([], false)
  let rename (n : Name) : Name :=
    if n.startsWith "%\"surface " then s!"{String.ofList n.toList.dropLast} of {file}\"" else n
  let r := { Reading.of store with rename }
  let implicit := match r.get? 1 "flags" with | some [.integer bits] => bits != 0 | _ => false
  return (← r.lines 1 nestingLimit, implicit)

/-- **[E-RoundTrip] Reading what was written gives the program back.** -/
def roundTrips (p : Program) (surface : Bool) : Bool :=
  let store := ofProgram surface p
  store.wellFormed && match (Reading.of store).lines 1 nestingLimit, toProgram "" store with
  | .ok q, .ok (_, s) => p == q && s == surface
  | _, _ => false

#guard ((Parse.parseProgram Parse.sample).toOption.map (roundTrips · false)) == some true

end Doir.Entities
