import Std.Data.HashMap
import DoirSpecification.«08_Typing»
import DoirSpecification.«02_Parse»
import DoirSpecification.«04_Std»
import DoirSpecification.«09_Semantics»
import DoirSpecification.«14_Entities»

/-!
# From the Eight Forms to the Graph

This module gives a `std`-level DOIR program its meaning.
It resolves every name (`[R-Unqual]`, `[R-Qual]`, `[A-Res]`), decides what is known at compile time and what runs (`[C-Call]`, `[WF-ToRuntime]`), deduces and specializes (`[D-Deduce]`, `[C-Specialize]`), and translates what runs into the graph form of `07_Schema`, whose execution `09_Semantics` defines.
The meaning of a program is the meaning of its graph (`[X-Lower]`).

The translation is β-reduction.
Control flow is a call whose arguments are blocks (`std.if(c, then, else)`), and a block is not a closure: it names the bindings around the line that wrote it, so every call that passes a block is spliced in place (`[B-Inline]`).
Splicing `std.if` gives a γ node whose branches are the two blocks, `std.while` a θ node, `compiler.run_block` the block's own lines, an inlined function its body.
Every other `std` primitive becomes the node `[STD-Prim]` names, and a call to a function of the program becomes a call node — or, when everything it is given is known at compile time, the value running it gives, computed by the reference interpreter itself (`[C-Call]`).

Two things are outside this module.
Labels, jumps and registers are the machine tier (`10_Machine`), which code above the backends does not use (`[T-Tier]`).
What a `language` block's text means is its frontend's business (`[I-Language]`).
-/

namespace Doir.Lower
open _root_.Mizu
open Doir Doir.Syntax

/-- How a call is made: an ordinary call, or a tail call that ends its function (`[B-Tail]`).
DOIR IR writes a tail call as a call, `compiler.calls.tail(f, x)`, as it writes the other call requests, `compiler.calls.inline(f, x)` and `compiler.calls.flatten(f, x)` (`[C-Inline]`). -/
inductive CallModifier where
  | none | tail
  deriving DecidableEq, Repr, Inhabited

/-- A call of `compiler.calls.tail` is a tail call of its first argument on the rest. -/
def splitTail (f : Path) (arguments : List Path) : CallModifier × Path × List Path :=
  match f.segs, arguments with
  | ["compiler", "calls", "tail"], g :: rest => (.tail, g, rest)
  | _, _ => (.none, f, arguments)

abbrev FullPath := List Name

/-- A declaration at namespace level, or a local type or function, with its full path and the scope its own names resolve in. -/
structure Entry where
  path : FullPath
  declaration : Decl
  scope : FullPath
  /-- Whether importers may see it (`[I-Export]`). -/
  exported : Bool := false
  deriving Inhabited

/-- A file of a build (`[I-Import]`): the segment its paths start with, none for the file the build runs, its lines, and whether it is surface DOIR (`[S-ToRuntime]`). -/
structure SourceFile where
  root : FullPath := []
  program : Program
  surface : Bool := false
  deriving Inhabited

/-- The segment the paths of an imported file start with: its name and a colon, which no identifier ends with. -/
def fileSegment (file : String) : Name := file ++ ":"

/-- Where `std`'s own source is, the level below every program (`11_Files`). -/
def standardRoot : FullPath := [fileSegment "<std>"]

/-- The root of the file a path is in. -/
def fileOf : FullPath → FullPath
  | segment :: _ => if segment.endsWith ":" then [segment] else []
  | [] => []

/-- What fills a namespace besides a block of its own: another file's root, or a namespace named where the line is written. -/
inductive Filling where
  | root (path : FullPath)
  | named (path : Path) (scope : FullPath)
  deriving Inhabited

/-- One line that fills a namespace with what is declared elsewhere: a named one adds to the namespace (`[I-Merge]`), an unnamed one opens into the scope around it (`[R-Open]`). -/
structure Opening where
  into : FullPath
  filling : Filling
  named : Bool
  exported : Bool
  deriving Inhabited

structure Table where
  entries : Array Entry := #[]
  openings : Array Opening := #[]
  /-- The aliases that are lines of function bodies; those that name a namespace become entries (`buildTable`), and the rest are bindings (`[A-Bind]`). -/
  localAliases : Array Entry := #[]
  /-- The files whose lines cross stages implicitly (`[S-ToRuntime]`). -/
  surfaceFiles : List FullPath := []
  /-- The prototypes a definition in another file supplies (`[I-Merge]`). -/
  bound : List (FullPath × FullPath) := []
  /-- `_ : type = …` lines: the type modifiers, `compiler.types.packed(T)` and the like. -/
  modifiers : Array Entry := #[]
  /-- Other `_` lines at namespace level, run at compile time for what they check. -/
  effects : Array Entry := #[]
  deriving Inhabited

/-- A diagnostic from a message that starts with its rule tag, `[WF-Val] …`. -/
def tagged (s : String) : Diag :=
  if s.startsWith "[" then
    match s.splitOn "] " with
    | tag :: rest => { rule := String.ofList (tag.toList.drop 1), message := "] ".intercalate rest }
    | [] => { rule := "X-Lower", message := s }
  else { rule := "X-Lower", message := s }

def ofTagged {α : Type} : Except String α → Check α
  | .ok a => .ok a
  | .error s => .error (tagged s)

/-! ## Names -/

def Table.find? (t : Table) (p : FullPath) : Option Entry := t.entries.find? (·.path == p)

def Table.isNamespace (e : Entry) : Bool := e.declaration.ty.isMarker "namespace"

/-- **[I-ThisFile] `compiler.this_file()` names the root namespace of the file it is written in.**
`here : alias = compiler.this_file()` lets a line name a declaration of the root that a nearer one hides, `here.x`, and lets a file name itself where a namespace is wanted.
In a pasted file it is the root of the file that pastes it, whose lines these are (`[I-Paste]`). -/
def Table.isThisFile (e : Entry) : Bool :=
  e.declaration.ty.isMarker "alias" && match e.declaration.value with
    | some (.call f []) => f.segs == ["compiler", "this_file"]
    | _ => false

/-- The name a declaration has in the graph: its path in its file (`[I-Symbol]`), after the file's name unless the file is the one the build runs, or `std`'s own source, or the declaration is a prototype, whose name the outside world knows. -/
def Entry.symbol (e : Entry) : String :=
  let own := ".".intercalate ((e.path.drop (fileOf e.path).length).filter (!·.startsWith " "))
  let bare := fileOf e.path == standardRoot || !(e.declaration.value matches some (.block _))
  if bare then own else String.join (fileOf e.path) ++ own

/-- A declaration a lookup reached.
`opened` is whether an unnamed namespace was opened on the way (`[R-Open]`), `reachable` is whether every opening on the way may be seen by the file that looks, and `visible` whether the declaration may be too (`[I-Export]`). -/
structure Found where
  entry : Entry
  opened : Bool := false
  reachable : Bool
  visible : Bool

mutual
/-- The declarations named `segment` in the namespace at `base`, as file `viewer` sees them.
`seen` holds the openings and aliases on the way, so one that leads back to itself ends. -/
partial def Table.members (t : Table) (viewer : FullPath) (seen : List FullPath) (base : FullPath) (segment : Name) :
    List Found :=
  let here := fileOf base == viewer
  let own := (t.find? (base ++ [segment])).toList.map fun e =>
    { entry := e, reachable := true, visible := e.exported || here }
  let through (named : Bool) := t.openings.toList.zipIdx.flatMap fun (o, i) =>
    let mark := [s!" {i}"]
    if o.into != base || o.named != named || seen.contains mark then [] else
    (t.filled (mark :: seen) o.filling).flatMap fun target =>
      (t.members viewer (mark :: seen) target segment).map fun f =>
        { f with reachable := f.reachable && (o.exported || here), opened := f.opened || !named }
  own ++ through true ++ through false

/-- The namespaces a filling stands for. -/
partial def Table.filled (t : Table) (seen : List FullPath) : Filling → List FullPath
  | .root path => [path]
  | .named p scope => (t.lookup seen scope p).flatMap fun f => t.namespaces seen f.entry

/-- The namespaces a declaration names: itself, or what an alias names. -/
partial def Table.namespaces (t : Table) (seen : List FullPath) (e : Entry) : List FullPath :=
  if Table.isNamespace e then [e.path]
  else if Table.isThisFile e then [fileOf e.scope]
  else if seen.contains e.path then []
  else match e.declaration.value with
    | some (.path q) => t.filled (e.path :: seen) (.named q e.scope)
    | _ => []

/-- A path from the namespaces `bases`: each segment but the last names a namespace. -/
partial def Table.walk (t : Table) (viewer : FullPath) (seen : List FullPath) (bases : List FullPath) :
    List Name → List Found
  | [] => []
  | [segment] => bases.flatMap (t.members viewer seen · segment)
  | segment :: rest => (bases.flatMap (t.members viewer seen · segment)).flatMap fun f =>
      (t.walk viewer seen (t.namespaces seen f.entry) rest).map fun g => 
        { g with reachable := g.reachable && f.reachable, opened := g.opened || f.opened }

/-- **[R-Unqual] Unqualified lookup** walks outward from the innermost scope to the file's root, never into the file that imports it; **[R-Qual]** a path's later segments are sought inside what its first segment names, through aliases of namespaces.
Both are this one search over the scope's prefixes.
Past the root is the level below, `std`'s source (`[STD-Source]`), and what neither has is the core's own, such as `std.integer.add`. -/
partial def Table.lookup (t : Table) (seen : List FullPath) (scope : FullPath) (p : Path) : List Found :=
  -- A built line names a declaration by its entity (`[IR-Build]`), wherever it is.
  if p.segs.head? == some " @" then (t.find? (p.segs.drop 1)).toList.map fun entry => { entry, reachable := true, visible := true } else
  let root := fileOf scope
  let scopes := (List.range (scope.length - root.length + 1)).reverse.map fun k => scope.take (root.length + k)
  let found := (if root == standardRoot then scopes else scopes ++ [standardRoot]).map fun base =>
    t.walk root seen [base] p.segs
  match found.find? (·.any fun f => f.reachable && f.visible) with
  | some fs =>
    let fs := fs.filter fun f => f.reachable && f.visible
    if fs.all fun f => f.opened || Table.isNamespace f.entry then fs else fs.filter (!·.opened)
  | none => ((found.find? (!·.isEmpty)).getD []).map fun f => { f with visible := false }
end

/-- How messages name the file a declaration is in. -/
def fileName (path : FullPath) : String :=
  match fileOf path with
  | [segment] => String.ofList (segment.toList.dropLast)
  | _ => "the program's own file"

mutual
/-- What a path names, before aliases are followed.
**[I-Export]** A declaration of another file that is not exported is there but may not be named.
**[R-Open] An unnamed namespace opens into the scope around it.**
`_ : namespace = X`, where `X` is a block, an import or the name of a namespace, makes the members of `X` findable there without a prefix.
What the scope has itself, in it or in a namespace of it, wins over what is opened, so opening a file adds only what is missing.
A name several openings give is an error where it is used, unless they all mean one declaration; namespaces of one name join. -/
partial def Table.resolve (t : Table) (scope : FullPath) (p : Path) (fuel : Nat) : Check (Option Entry) := do
  let found := t.lookup [] scope p
  let some first := found.head? | return none
  -- A namespace may be named on the way to what it exports.
  if found.all (Table.isNamespace ·.entry) then return some first.entry
  unless first.visible do
    unless first.reachable do
      fail "I-Export" s!"`{p}` goes through an import, or a namespace opened with `_`, that its file does not export"
    fail "I-Export" s!"`{p}` is not exported by {fileName first.entry.path}"
  let mut one := first.entry
  if found.length > 1 then
    let targets ← found.mapM fun f => t.follow f.entry fuel
    for (f, target) in found.zip targets do
      unless target.path == targets.head!.path do
        fail "R-Open" s!"`{p}` could be the one of {fileName first.entry.path} or of {fileName f.entry.path}; name it through its namespace"
  -- A prototype another file defines is that definition.
  if let some (_, definition) := t.bound.find? (·.1 == one.path) then one := (t.find? definition).getD one
  return some one

/-- **[A-Res] An alias is followed to what it names**, where it is used.
A chain that returns to itself is a cycle (`[Q-Cycle]`). -/
partial def Table.follow (t : Table) (e : Entry) (fuel : Nat) : Check Entry := do
  if fuel == 0 then fail "Q-Cycle" s!"the alias chain through `{".".intercalate e.path}` is a cycle"
  if Table.isNamespace e then return e
  match e.declaration.value with
  | some (.path q) =>
    match ← t.resolve e.scope q (fuel - 1) with
    | some e' => t.follow e' (fuel - 1)
    | none => pure e
  | _ => pure (match t.bound.find? (·.1 == e.path) with
    | some (_, definition) => (t.find? definition).getD e
    | none => e)
end

def Table.resolve? (t : Table) (scope : FullPath) (p : Path) : Option Entry :=
  (t.resolve scope p (t.entries.size + 1)).toOption.join

def Table.resolveFollow? (t : Table) (scope : FullPath) (p : Path) : Check (Option Entry) := do
  match ← t.resolve scope p (t.entries.size + 1) with
  | some e => some <$> t.follow e (t.entries.size + 1)
  | none => pure none

/-- The parameters and result of a function type, and the scope they resolve in. -/
partial def Table.fnType? (t : Table) (scope : FullPath) (ty : TypeExpr) (fuel : Nat := 64) :
    Option (List Param × Option TypeExpr × FullPath) :=
  if fuel == 0 then none else
  match ty with
  | .function ps r => some (ps, r, scope)
  | .path p =>
    match t.resolve? scope p with
    | some e => match e.declaration.value with
      | some (.type (.function ps r)) => some (ps, r, e.scope)
      | some (.path q) => t.fnType? e.scope (.path q) (fuel - 1)
      | _ => none
    | none => none
  | .deduce => none

def Table.isFunction (t : Table) (e : Entry) : Bool :=
  (t.fnType? e.scope e.declaration.ty).isSome &&
    (e.declaration.value.isNone || e.declaration.value matches some (.block _))

def Table.isAggregate (e : Entry) : Bool :=
  e.declaration.ty.isMarker "type" && e.declaration.value matches some (.block _)

/-- The functions of the machine tier: labels, jumps and register sharing (`[B-Label]`, `[REG-Share]`). -/
def machineTierFunctions : List String :=
  ["compiler.assembler.place_label", "compiler.assembler.jump_to", "compiler.assembler.jump_to_if", "compiler.assembler.share_register"]

/-- **[T-Tier] A body is in the machine tier** when one of its lines calls a machine-tier function.
Such a body is a straight list of instructions: it is translated by `10_Machine`, not here, and it may not also use the structured forms. -/
def usesMachineTier (body : List Decl) : Bool :=
  body.any fun d => match d.value with
    | some (.call f _) => machineTierFunctions.contains (toString f)
    | _ => false

/-- The scope of the block written on a line: the enclosing scope and the line's distance from the end of its block, a segment no identifier can spell. -/
def blockScope (scope : FullPath) (rest : List Decl) : FullPath := scope ++ [s!" {rest.length}"]

/-- Gather the namespace-level declarations of a block, merging reopened namespaces (`[R-Merge]`).
In a script's root (`[L-Entry]`), calls and blocks are the entry's code.
`exported` is whether the block is inside an exported namespace: **[I-Export]** a declaration is exported when it is written `export`, or is written neither way inside an exported namespace. -/
partial def collect (scope : FullPath) (ds : List Decl) (t : Table) (script : Bool := false) (exported : Bool := false) :
    Check Table := do
  ofTagged (checkUnique ds)
  let mut t := t
  for d in ds do
    let isCode := match d.value with
      | some (.call ..) => !(d.ty.isMarker "type" || d.ty.isMarker "namespace" || Table.isThisFile { path := [], declaration := d, scope })
      | some (.block _) => !(d.ty.isMarker "namespace" || d.ty.isMarker "type" ||
          (t.fnType? scope d.ty).isSome)
      | _ => false
    if script && isCode then continue
    let exported := match d.visibility with | .export => true | .unexport => false | .default => exported
    if d.ty.isMarker "namespace" then
      let named := d.name != "_"
      -- An unnamed block is a namespace no path can spell, opened into this one.
      let path := scope ++ [if named then d.name else s!" open {t.openings.size}"]
      let isNew := !(t.entries.any (·.path == path))
      if let some e := t.find? path then
        unless Table.isNamespace e do fail "WF-Unique" s!"`{".".intercalate path}` is declared twice"
      let opening (filling : Filling) : Opening := { into := if named then path else scope, filling, named, exported }
      let withEntry := if named && isNew then { t with entries := t.entries.push ⟨path, d, scope, exported⟩ } else t
      t ← match d.value with
        | some (.block body) =>
          if named then collect path body withEntry false exported
          else
            collect path body { t with entries := t.entries.push ⟨path, d, scope, exported⟩, openings := t.openings.push (opening (.root path)) }
              false exported
        | some (.path q) => pure { withEntry with openings := withEntry.openings.push (opening (.named q scope)) }
        | some (.call ⟨["compiler", "import", file]⟩ []) =>
          pure { withEntry with openings := withEntry.openings.push (opening (.root [fileSegment file])) }
        | some (.call ⟨["compiler", "import"]⟩ _) =>
          fail "I-Import" s!"`{d.name}` imports a file, which a line of a namespace does, not one of a function"
        | _ => fail "WF-Val" s!"namespace `{d.name}` needs a block, an import or the name of a namespace"
      continue
    if d.name == "_" then
      if d.ty.isMarker "type" then t := { t with modifiers := t.modifiers.push { path := scope ++ ["_"], declaration := d, scope } }
      else t := { t with effects := t.effects.push { path := scope ++ [s!"_ {t.effects.size}"], declaration := d, scope } }
      continue
    let path := scope ++ [d.name]
    match t.entries.findIdx? (·.path == path) with
    | none => t := { t with entries := t.entries.push ⟨path, d, scope, exported⟩ }
    | some i => t ← bindPrototype t i ⟨path, d, scope, exported⟩
  return t
where
  /-- **[I-Extern] A prototype binds to the program's own definition** of the same path, written in another opening of its namespace (`[R-Merge]`); only a prototype nothing in the program defines is left for the build to bind.
  The two must have the same signature.
  Any other name declared in two openings is declared twice (`[WF-Unique]`). -/
  bindPrototype (t : Table) (i : Nat) (e : Entry) : Check Table := do
    let old := t.entries[i]!
    let name := ".".intercalate e.path
    let isFn (x : Entry) := (t.fnType? x.scope x.declaration.ty).isSome
    unless isFn old && isFn e do
      fail "WF-Unique" s!"`{name}` is declared in two openings of its namespace"
    unless sameSignature old.declaration.ty e.declaration.ty do
      fail "I-Extern" s!"`{name}` is declared with two different signatures"
    match old.declaration.value, e.declaration.value with
    | none, none => pure t
    | none, some _ => pure { t with entries := t.entries.set! i e }
    | some _, none => pure t
    | some _, some _ => fail "I-Extern" s!"`{name}` is defined twice"
  sameSignature : TypeExpr → TypeExpr → Bool
    | .function ps r, .function qs s =>
      let key : Param → Option (TypeExpr × Bool) := fun
        | .typed _ ty _ c => some (ty, c)
        | .deduced _ => none
      ps.map key == qs.map key && r == s
    | a, b => a == b

/-- **[X-Local] Local types and functions.**
A type, function, prototype or namespace declared inside a function body is a declaration of the scope it is written in: it is found from there by `[R-Unqual]`, it sees only names (never the values or deduced types of the function around it, which it does not capture), and it is lowered as any other.
Blocks nest scopes, so two branches may each declare their own `helper`. -/
partial def collectLocals (t : Table) (scope : FullPath) (ds : List Decl) (addDecls : Bool := true)
    (atNamespace : Bool := false) : Check Table := do
  let mut t := t
  let mut rest := ds
  for d in ds do
    rest := rest.drop 1
    let path := scope ++ [d.name]
    let isFn := (t.fnType? scope d.ty).isSome
    match d.value with
    | some (.block body) =>
      if d.ty.isMarker "namespace" then
        if addDecls then
          t ← collect scope [d] t
          t ← collectLocals t path body false
      else if d.ty.isMarker "type" then
        if addDecls then t := { t with entries := t.entries.push { path, declaration := d, scope } }
      else if isFn then
        -- A function of the namespace is a table entry already; `buildTable` visits it.
        if addDecls then
          t := { t with entries := t.entries.push { path, declaration := d, scope } }
          t ← collectLocals t path body
      else
        -- A namespace-level value block is computed on its own (`foldEntry`).
        let inner := if atNamespace then path ++ [" value"] else blockScope scope rest
        t ← collectLocals t inner body
    | some (.type _) =>
      if addDecls && d.ty.isMarker "type" then t := { t with entries := t.entries.push { path, declaration := d, scope } }
    | some (.call ..) =>
      if addDecls && (d.ty.isMarker "namespace" || Table.isThisFile { path, declaration := d, scope }) then
        t ← collect scope [d] t
      else if addDecls && d.ty.isMarker "type" then
        if d.name == "_" then t := { t with modifiers := t.modifiers.push { path := scope ++ ["_"], declaration := d, scope } }
        else t := { t with entries := t.entries.push { path, declaration := d, scope } }
    | some (.path _) =>
      if addDecls && d.ty.isMarker "namespace" then t ← collect scope [d] t
      else if addDecls && d.ty.isMarker "alias" then
        t := { t with localAliases := t.localAliases.push { path, declaration := d, scope } }
    | none =>
      if addDecls && isFn then t := { t with entries := t.entries.push { path, declaration := d, scope } }
    | _ => pure ()
  return t

/-- `[WF-Unique]` in every block of a program, function bodies included. -/
partial def checkBlocks (ds : List Decl) : Check Unit := do
  ofTagged (checkUnique ds)
  ofTagged (checkMarkers ds)
  for d in ds do
    if let some (.block body) := d.value then checkBlocks body

/-- **[L-Entry] A program is a script** when its root ends with `compiler.halt()`: its root lines run in order as the program's entry, `%root`.
Any other file contributes names only, and its root lines are evaluated at compile time like a namespace's. -/
def isScript (p : Program) : Bool :=
  match p.getLast? with
  | some (.mk _ _ _ (some (.call f _))) => f.segs == ["compiler", "halt"]
  | _ => false

/-- The text of a type with every name resolved, so two files that spell one type differently agree. -/
partial def Table.resolvedType (t : Table) (scope : FullPath) (ty : TypeExpr) (fuel : Nat := 64) : String :=
  if fuel == 0 then ty.render else
  match ty with
  | .deduce => "_"
  | .function ps r =>
    let parameters := ps.map fun
      | .deduced n => s!"{n}: deduced"
      | .typed _ ty _ c => (if c then "comptime " else "") ++ t.resolvedType scope ty (fuel - 1)
    s!"({", ".intercalate parameters}) -> {(r.map (t.resolvedType scope · (fuel - 1))).getD "void"}"
  | .path p =>
    match (t.resolveFollow? scope p).toOption.join with
    | some e => match e.declaration.value with
      | some (.type ty) => t.resolvedType e.scope ty (fuel - 1)
      -- An alias that leads out of the program names the core's type.
      | some (.path q) => toString q
      | _ => ".".intercalate e.path
    | none => toString p

/-- The names in the namespace at `base` that `viewer` may see: its own, those of the named lines that fill it, and those opened into it. -/
partial def Table.names (t : Table) (viewer : FullPath) (seen : List FullPath) (base : FullPath) : List Name :=
  let own := t.entries.toList.filterMap fun e =>
    if e.path.length == base.length + 1 && base.isPrefixOf e.path then e.path.getLast? else none
  let filled := t.openings.toList.zipIdx.flatMap fun (o, i) =>
    let mark := [s!" {i}"]
    if o.into != base || seen.contains mark then [] else
    (t.filled (mark :: seen) o.filling).flatMap (t.names viewer (mark :: seen))
  (own ++ filled).eraseDups

/-- A prototype is `definition`, for every file that names it.
It has one definition in a build, since outside the build it is one symbol (`[I-Symbol]`). -/
def Table.bind (t : Table) (prototype definition : Entry) : Check Table := do
  if prototype.path == definition.path then return t
  match t.bound.lookup prototype.path with
  | none => return { t with bound := (prototype.path, definition.path) :: t.bound }
  | some path =>
    unless path == definition.path do
      fail "WF-Unique" s!"`{prototype.symbol}` is defined by {fileName path} and by {fileName definition.path}"
    return t

/-- **[I-Merge] Several files may fill one namespace.**
Each name of a namespace, and of the namespaces in it, means one declaration; two lines that give the same one do not clash.
A prototype is supplied by the one definition another of the lines gives, whose type is the same; anything else is a name declared twice (`[WF-Unique]`).

**[I-Default] A definition supplies a prototype, whichever of them is imported.**
This holds for what an unnamed namespace opens into the same place too.
A prototype is the definition of its name that is written there, and when there is none, the one that is opened there.
So a file of defaults, such as software versions of what a target lacks, is opened with `_` and gives only what is missing, and a file of declarations is opened with `_` by the file that defines them.

`bases` are the lines that fill the namespace, and `defaults` what is opened into it. -/
partial def Table.mergeOpenings (t : Table) (viewer : FullPath) (bases defaults : List FullPath) : Check Table := do
  let mut t := t
  let distinct (es : List Entry) := es.foldl (init := []) fun kept e => if kept.any (·.path == e.path) then kept else kept ++ [e]
  let isDefinition (e : Entry) := e.declaration.value.isSome
  for name in ((bases ++ defaults).flatMap (t.names viewer [])).eraseDups do
    let seenBy (found : List Found) := found.filter fun f => f.reachable && (f.visible || Table.isNamespace f.entry)
    let found := seenBy (bases.flatMap (t.members viewer [] · name))
    let opened := (found.filter (·.opened)).map (·.entry) ++ (seenBy (defaults.flatMap (t.members viewer [] · name))).map (·.entry)
    let written := found.map (·.entry) ++ opened
    let followed (es : List Entry) := es.mapM (t.follow · (t.entries.size + 1))
    let targets := distinct (← followed ((found.filter (!·.opened)).map (·.entry)))
    let opened := distinct (← followed opened)
    if targets.all Table.isNamespace then
      let openedNamespaces := opened.filter Table.isNamespace
      if targets.length + openedNamespaces.length > 1 then
        t ← t.mergeOpenings viewer (targets.map (·.path)) (openedNamespaces.map (·.path))
      if !targets.isEmpty then continue
    let isFunction (e : Entry) := (t.fnType? e.scope e.declaration.ty).isSome
    let files := " and of ".intercalate (targets.map fun e => fileName e.path)
    unless targets.length ≤ 1 || targets.all isFunction do
      fail "WF-Unique" s!"`{name}`, of {files}, is declared twice in one namespace"
    let own := targets.filter isDefinition
    if own.length > 1 then fail "WF-Unique" s!"`{name}`, of {files}, is defined twice in one namespace"
    unless targets.all isFunction do continue
    let openedDefinitions := opened.filter fun e => isFunction e && isDefinition e
    if own.isEmpty && openedDefinitions.length > 1 then
      -- Without a prototype that needs one of them, they clash only where the name is used (`[R-Open]`).
      if targets.isEmpty then continue
      fail "R-Open" s!"`{name}` has a default in {" and in ".intercalate (openedDefinitions.map fun e => fileName e.path)}; define it, or open only one"
    let some definition := own.head? <|> openedDefinitions.head? | continue
    let agrees (e : Entry) := t.resolvedType e.scope e.declaration.ty == t.resolvedType definition.scope definition.declaration.ty
    for e in targets do
      unless agrees e do
        fail "I-Extern" s!"`{name}`, of {fileName e.path} and of {fileName definition.path}, is declared with two different signatures"
    -- An opened prototype of another signature is only hidden.
    let prototypes := (targets ++ written).filter fun e => isFunction e && !isDefinition e && agrees e
    for e in prototypes do t ← t.bind e definition
  return t

/-- **[I-Symbol]** A prototype in an imported file stands for a symbol, so what the file the build runs exports under that name defines it, whether or not a namespace joins the two. -/
def Table.bindSymbols (t : Table) : Check Table := do
  let isFunction (e : Entry) := (t.fnType? e.scope e.declaration.ty).isSome
  let exports := t.entries.toList.filter fun e =>
    fileOf e.path == [] && e.exported && isFunction e && e.declaration.value matches some (.block _)
  let mut t := t
  for e in t.entries do
    if e.declaration.value.isSome || fileOf e.path == [] || (t.bound.lookup e.path).isSome || !isFunction e then continue
    let some definition := exports.find? (·.symbol == e.symbol) | continue
    unless t.resolvedType e.scope e.declaration.ty == t.resolvedType definition.scope definition.declaration.ty do
      fail "I-Extern" s!"`{e.symbol}`, a prototype of {fileName e.path}, is exported by {fileName definition.path} with a different signature"
    t ← t.bind e definition
  return t

/-- Add lines to the namespace at `scope`, with the local declarations in them. -/
partial def Table.add (t : Table) (scope : FullPath) (lines : Program) (script : Bool := false) (exported : Bool := false) : Check Table := do
  let before := t.entries.size
  let mut t ← collect scope lines t script exported
  for e in t.entries.extract before t.entries.size do
    if let some (.block body) := e.declaration.value then
      if (t.fnType? e.scope e.declaration.ty).isSome then t ← collectLocals t e.path body
      else if e.declaration.ty.isMarker "namespace" then t ← collectLocals t e.path body false true
  if script then collectLocals t (scope ++ ["%root"]) lines false else collectLocals t scope lines false true

/-- The table of a build: each file's namespace-level names and every local one.
**[M-Freeze]** A file is finished before another sees it, so a modifier changes only a type of its own file. -/
partial def buildTable (files : List SourceFile) : Check Table := do
  let mut t : Table := { surfaceFiles := (files.filter (·.surface)).map (·.root) }
  for file in files do t ← t.add file.root file.program (isScript file.program)
  for e in t.localAliases do
    if !(t.namespaces [] e).isEmpty then t := { t with entries := t.entries.push e }
  for into in (t.openings.toList.map (·.into)).eraseDups do
    t ← t.mergeOpenings (fileOf into) [into] []
  t ← t.bindSymbols
  for m in t.modifiers do
    if let some (.call f (target :: _)) := m.declaration.value then
      if let some e ← t.resolveFollow? m.scope target then
        unless fileOf e.path == fileOf m.path do
          fail "M-Freeze" s!"`{f}` changes `{target}`, which {fileName e.path} has finished; only that file may change it"
  return t

/-! ## Checker types

The graph erases what the machine does not need (`[IR-Type]`): a pointer is a pointer, and a function type is not a value type.
The checker keeps it, so that a load from a `pointer(u32)` is a `u32` and a deduced `T` can be read off the type of a pointer (`[D-Assert]`). -/

/-- **[S-Type] The types the checker compares.**
Pointers, arrays and function types are structural; a declared aggregate is its own type (`[S-Nominal]`).
`type`, `block`, `pack` and function types are always known at compile time (`[C-Type]`): they have no runtime form. -/
inductive STy where
  | int (width : Nat) (signed : Bool)
  | float (fmt : FloatFormat)
  | void
  | pointer (to : STy)
  | fnptr (params : List STy) (result : STy)
  | agg (index : Nat)
  | array (elem : STy) (count : Nat)
  | function (params : List STy) (result : STy)
  | type
  | block
  | pack
  | label
  /-- `compiler.entity`, a handle to an entity of the store. -/
  | entity
  deriving Repr, Inhabited, BEq

def STy.u1 : STy := .int 1 false
def STy.u8 : STy := .int 8 false
def STy.u32 : STy := .int 32 false
def STy.u64 : STy := .int 64 false
def STy.i64 : STy := .int 64 true

def STy.ofTy : Ty → STy
  | .int w s => .int w s
  | .float f => .float f
  | .ptr => .pointer .u8
  | _ => .void

/-- A checker type as `.ir.doir` writes it. -/
partial def STy.render : STy → String
  | .int w s => s!"std.{if s then "i" else "u"}{w}"
  | .float .f32 => "std.f32"
  | .float .f64 => "std.f64"
  | .void => "void"
  | .pointer t => s!"compiler.types.pointer({t.render})"
  | .fnptr ps r => s!"compiler.types.function_pointer(({", ".intercalate (ps.map STy.render)}) -> {r.render})"
  | .agg i => s!"aggregate #{i}"
  | .array t n => s!"compiler.types.array({t.render}, {n})"
  | .function ps r => s!"({", ".intercalate (ps.map STy.render)}) -> {r.render}"
  | .type => "type"
  | .block => "block"
  | .pack => "pack"
  | .label => "compiler.assembler.label"
  | .entity => "compiler.entity"

instance : ToString STy := ⟨STy.render⟩

/-- Values of these types exist only in the compiler (`[C-Type]`). -/
def STy.alwaysComptime : STy → Bool
  | .type | .block | .pack | .function .. | .label => true
  | _ => false

def STy.isInt : STy → Bool | .int .. => true | _ => false
def STy.isFloat : STy → Bool | .float _ => true | _ => false
def STy.isPointer : STy → Bool | .pointer _ | .fnptr .. => true | _ => false

/-- **[STD-Types]** as checker types, with the builtin markers `type`, `block`, `pack` and `compiler.assembler.label`.
`std.byte_pointer` is `compiler.types.pointer(std.byte)`. -/
def stdType (s : String) : Option STy :=
  match s with
  | "type" => some .type | "block" => some .block | "pack" => some .pack
  | "compiler.assembler.label" => some .label
  | "compiler.entity" => some .entity
  | "std.byte_pointer" => some (.pointer .u8)
  | _ => (Std.types.lookup s).map STy.ofTy

/-- **[C-Value] A value known at compile time.**
Integers and floats are their bits; a pointer known at compile time is null, a function's address or an address inside a static, which is what a program can hold in its constants.
A pointer into memory the compile-time evaluation allocated cannot leave it (`[C-ToRuntime]`). -/
inductive CVal where
  | int (width : Nat) (bits : Nat)
  | float (fmt : FloatFormat) (bits : Nat)
  | null
  | func (index : Nat)
  | global (index : Nat) (offset : Nat)
  | agg (fields : List CVal)
  deriving Repr, Inhabited, BEq

partial def CVal.render : CVal → String
  | .int _ b => toString b
  | .float _ b => s!"0f{b}"
  | .null => "null"
  | .func i => s!"&fn{i}"
  | .global g o => s!"&static{g}+{o}"
  | .agg fs => "{" ++ ", ".intercalate (fs.map CVal.render) ++ "}"

/-! ## Bindings, frames and continuations -/

/-- How far a frame is from running: an emitted body (`runtime`), a body the compile-time interpreter runs (`interpreted`, `[C-Interpret]`), or a namespace-level line that must be known without running anything (`comptime`). -/
inductive Stage where
  | runtime | interpreted | comptime
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Where a line was written: the scope its names resolve in, the view of the bindings it sees, the exit its `compiler.return` takes, the type that exit returns, and its stage. -/
structure Frame where
  scope : FullPath
  view : Nat
  exit : Nat
  result : STy
  stage : Stage
  deriving Inhabited

/-- What a name in a body is bound to. -/
inductive Binding where
  /-- A value the program computes when it runs. -/
  | value (v : VarId) (ty : STy)
  /-- A value known at compile time (`[C-Constant]`, `[C-Call]`). -/
  | comptime (c : CVal) (ty : STy)
  | type (t : STy)
  /-- A function: a function is always known at compile time (`[C-FnType]`). -/
  | func (e : Entry)
  /-- A block, with where it was written: it runs only where a call splices it. -/
  | quoted (body : List Decl) (frame : Frame)
  /-- A pack of arguments, each with its own stage (`[F-Pack]`). -/
  | pack (elems : List Binding)
  /-- What a line with a deduced type is bound to when its call yields `nothing`. -/
  | nothing
  deriving Inhabited

partial def Binding.vars : Binding → List VarId
  | .value v _ => [v]
  | .pack es => es.flatMap Binding.vars
  | _ => []

/-- Replace the values of a binding, in order. -/
partial def Binding.replace : Binding → List VarId → Binding × List VarId
  | .value _ t, v :: rest => (.value v t, rest)
  | .pack es, values =>
    let (es', vs') := es.foldl (fun (acc, values) e => let (e', vs') := e.replace values; (acc.push e', vs')) (#[], values)
    (.pack es'.toList, vs')
  | b, values => (b, values)

/-- One name in scope.
Each binding has an id, for `[V-Move]`, and the view it belongs to: an inlined function sees its own view, and a block runs in the view it was written in. -/
structure Item where
  name : Name
  view : Nat
  id : Nat
  b : Binding
  deriving Inhabited

/-- The names in scope, innermost first. -/
abbrev Env := List Item

def Env.vars (environment : Env) : List VarId := environment.flatMap (·.b.vars)

def Env.replaceVars (environment : Env) (values : List VarId) : Env :=
  (environment.foldl (fun (acc, values) it => let (b, vs') := it.b.replace values; (acc.push { it with b }, vs')) (#[], values)).1.toList

/-- The environment as it was before a block added to it: `[B-Scope]` ends a block's names. -/
def Env.restore (environment : Env) (outerLen : Nat) : Env := environment.drop (environment.length - outerLen)

/-- A function instance: a function, the stage it is lowered for, and how each parameter is bound (`[C-Specialize]`). -/
inductive ParameterSpecification where
  | runtime (ty : STy)
  | fixed (b : Binding)
  | pack (elems : List ParameterSpecification)
  deriving Inhabited

inductive FnBody where
  | pending | lowering | done (r : Region) | proto
  /-- A body in the machine tier, which `10_Machine` translates (`[T-Tier]`). -/
  | machine
  deriving Inhabited

structure FnInfo where
  entry : Entry
  stage : Stage
  params : List (Name × ParameterSpecification)
  result : STy
  name : String
  /-- The part of the name that says which instance it is. -/
  suffix : String := ""
  header : Function
  body : FnBody
  /-- The file whose code asked for it. -/
  home : FullPath := []
  deriving Inhabited

inductive AggKey where
  | declared (path : FullPath)
  | array (elem : STy) (count : Nat)
  deriving Inhabited, BEq

structure AggInfo where
  key : AggKey
  name : String
  fields : Option (List (Name × STy)) := none
  deriving Inhabited

/-- A query (`[Q-Library]`): its function and the attributes it owns. -/
structure Query where
  path : FullPath
  owned : List Nat
  deriving Inhabited

/-- What asking a query attached: its number, and payloads by component and entity. -/
structure Answer where
  query : Nat
  arguments : List CVal
  attached : List ((Nat × Ecrs.Entity) × List Ecrs.Field) := []

structure LState where
  next : VarId := 0
  nodes : Array Node := #[]
  state : VarId := 0
  types : _root_.Std.HashMap VarId Ty := {}
  moved : List Nat := []
  /-- String constants become read-only statics (`[MEM-Static]`). -/
  strings : Array (List UInt8) := #[]
  aggs : Array AggInfo := #[]
  functions : Array FnInfo := #[]
  folded : List (FullPath × Option Binding) := []
  folding : List FullPath := []
  nextId : Nat := 1
  yielded : Option (Option Binding) := none
  files : List SourceFile := []
  /-- The names of the build, with those of the declarations built so far (`[IR-Build]`). -/
  table : Table := {}
  /-- The program as entities, written when a line first asks for one. -/
  entities : Option Entities.Writing := none
  /-- The entity of each type that is not a declaration (`[AT-Derived]`). -/
  typeEntities : Array (Ecrs.Entity × STy) := #[]
  /-- The last entity of the program as it was written; those after it were made by compile-time code or the compiler. -/
  written : Ecrs.Entity := 0
  /-- The file whose code is running, and whether it is a `_` line, which may change attributes (`[AT-Set]`). -/
  home : FullPath := []
  inLine : Bool := false
  queries : Array Query := #[]
  /-- The queries being answered, the innermost first (`[Q-Cycle]`). -/
  asking : List (Nat × List CVal) := []
  /-- The query whose code is running, and what it has attached. -/
  answering : Option Answer := none
  /-- What the running line, function or query has asked, the newest first. -/
  answers : List Answer := []
  /-- The frontends, by the names of their languages (`[I-Language]`). -/
  languages : List (String × Entry) := []
  deriving Inhabited

abbrev L := StateT LState Check

/-- The name of a declaration built without one, which no program can write. -/
def builtName (e : Ecrs.Entity) : Name := s!"%\"built {e}\""

/-- Read declarations back, where what a line refers to may be a type, a declaration or another line instead of a path (`[IR-Build]`). -/
def LState.reading (s : LState) (store : Ecrs.Store) : Entities.Reading :=
  { Entities.Reading.of store with
    named := fun e =>
      if (s.typeEntities.find? (·.1 == e)).isSome then some ⟨[" type", toString e]⟩
      else if let some (_, place) := (s.entities.bind fun w => w.places.find? (·.1 == e)) then some ⟨" @" :: place⟩
      else if (store.get? (Entities.coreId "path") e).isSome then none
      else some ⟨[builtName e]⟩ }

/-- The attributes that are worked out (`[AT-Derived]`). -/
def derivedAttributes : List String := ["type_of", "type_layout"]

/-- What the store keeps a field of this type as (`[AT-Library]`). -/
def attributeKind (t : STy) : Option Ecrs.FieldKind :=
  [(STy.entity, .entity), (.u8, .u8), (.u32, .u32), (.int 32 true, .i32), (.u64, .u64), (.pointer .u8, .bytes)].lookup t

instance {α : Type} : Inhabited (L α) := ⟨fun _ => .error default⟩

def lfail {α : Type} (rule message : String) : L α := StateT.lift (fail rule message)
def lift {α : Type} (k : Check α) : L α := StateT.lift k

def freshId : L Nat := modifyGet fun s => (s.nextId, { s with nextId := s.nextId + 1 })

/-- What a function's translation needs to know. -/
structure Context where
  table : Table
  frame : Frame
  /-- The functions being inlined around this line, so `flatten` stops at recursion. -/
  splicing : List FullPath := []
  flatten : Bool := false
  deriving Inhabited

/-- Where `compiler.return` goes.
Each function body and each inlined call has its own exit; a block runs with the exit of the code that wrote it (`[B-Return]`). -/
structure Exit where
  id : Nat
  result : STy
  /-- Whether the value must be a runtime value: an emitted function's return (`[C-Term]`). -/
  runtime : Bool
  splice : Bool
  k : Env → Option Binding → L (List VarId)

/-- What happens when a block ends: by `compiler.block_result` (`fall`), or by leaving through an exit, and what the region it is in yields.
`tailOk` says whether the region's results are the function's own, so a tail call may end it (`[B-Tail]`). -/
structure Cont where
  resultTys : List Ty
  fall : Env → Option Binding → L (List VarId)
  exits : List Exit
  tailOk : Bool

/-! ## Emitting nodes -/

def freshTy (t : Ty) : L VarId := modifyGet fun s =>
  (s.next, { s with next := s.next + 1, types := s.types.insert s.next t })

def tyOf (v : VarId) : L Ty := do
  match (← get).types[v]? with
  | some t => pure t
  | none => lfail "RV-Scope" s!"%{v} has no type"

def emit (n : Node) : L Unit := modify fun s => { s with nodes := s.nodes.push n }

/-- Emit a simple node with at most one value output of type `out`, threading the state through it when its opcode takes one. -/
def emitNode (operation : Opcode) (ty : Ty) (arguments : List VarId) (immediates : List Int := [])
    (out : Option Ty := none) : L (Option VarId) := do
  let v ← match out with
    | some t => some <$> freshTy t
    | none => pure none
  if operation.takesState then
    let state := (← get).state
    let st' ← freshTy .state
    emit (.simple operation ty (arguments ++ [state]) immediates (v.toList ++ [st']))
    modify fun s => { s with state := st' }
  else
    emit (.simple operation ty arguments immediates v.toList)
  pure v

def emitValue (operation : Opcode) (ty : Ty) (arguments : List VarId) (immediates : List Int) (out : Ty) : L VarId := do
  match ← emitNode operation ty arguments immediates (some out) with
  | some v => pure v
  | none => lfail "WF-Result" s!"`{operation.mnemonic}` yields no value"

def constant (t : Ty) (n : Int) : L VarId := emitValue .iconst t [] [n] t
def u1const (b : Nat) : L VarId := constant .u1 b

/-- Whether `p` is null (`eq`) or not (`ne`). -/
def nullTest (operation : Opcode) (p : VarId) : L VarId := do
  emitValue operation .ptr [p, ← emitValue .nullptr .ptr [] [] .ptr] [] .u1

/-- Finish a region: its results are `values` and the current state. -/
def finish (values : List VarId) : L (List VarId) := return values ++ [(← get).state]

/-- The prototype of a function of the operating system layer, declared in the module the first time a line needs it (`[OS-Heap]`). -/
def osFunction (name : String) (params : List Ty) (result : Ty) (stage : Stage := .runtime) : L Nat := do
  match (← get).functions.findIdx? (·.name == name) with
  | some i => pure i
  | none =>
    let info : FnInfo :=
      { entry := default, stage, params := [], result := .void, name,
        header := { name, params, result }, body := .proto }
    modify fun s => { s with functions := s.functions.push info }
    pure ((← get).functions.size - 1)

/-- Call a function of the operating system layer (`[OS-Heap]`). -/
def callOs (name : String) (params : List Ty) (result : Ty) (arguments : List VarId) (stage : Stage := .runtime) : L (Option VarId) := do
  let functionIndex ← osFunction name params result stage
  emitNode .call .void arguments [functionIndex] (if result == .void then none else some result)

def heapReallocate (p bits align : VarId) : L VarId := do
  let some v ← callOs "std.os.heap.reallocate" [.ptr, .u64, .u64] .ptr [p, bits, align]
    | lfail "OS-Heap" "std.os.heap.reallocate gives a pointer"
  pure v

def heapFree (p : VarId) : L Unit := discard <| callOs "std.os.heap.free" [.ptr] .void [p]

/-- **[B-Defer] A deferred block runs whenever its block is left.**

`_ : void = std.defer(cleanup)` makes `cleanup` run when the block the line is in ends, by its `compiler.block_result` or by leaving through any exit after the line (`compiler.return`, a loop's exit); several run in the reverse of the order they were deferred.
`release e next` translates the cleanup where the block is left and continues with `next`.
A tail call would skip the cleanup, so none may follow a deferred block in its block. -/
def deferCont (k : Cont) (release : Env → (Env → L (List VarId)) → L (List VarId)) : Cont :=
  { k with
    tailOk := false,
    fall := fun e v => release e fun e' => k.fall e' v,
    exits := k.exits.map fun ex => { ex with k := fun e v => release e fun e' => ex.k e' v } }

/-- A heap collection in progress (`[B-Collect]`): the element type, its layout in bits, the header before element 0 in bytes, and the environment ids of the three stack cells — the tagged buffer pointer, the capacity and the count. -/
structure HeapCollect where
  et : STy
  ety : Ty
  strideBits : Nat
  alignBits : Nat
  headerBytes : Nat
  cell : Nat
  cap : Nat
  cnt : Nat

/-- The IEEE 754 bits of a decimal constant, rounded to nearest-even by the host (`[N-Float]`). -/
def floatBits (f : FloatFormat) (neg : Bool) (m : Nat) (e : Int) : Nat :=
  match f with
  | .f64 =>
    let b := (Float.ofScientific m (e < 0) e.natAbs).toBits.toNat
    if neg then b ^^^ 2 ^ 63 else b
  | .f32 =>
    let b := (Float32.ofScientific m (e < 0) e.natAbs).toBits.toNat
    if neg then b ^^^ 2 ^ 31 else b

/-- **[STD-Prim]** The operation a primitive is, its type and its immediates, for a first operand of type `first` and a result of type `out`; a store has the type of what it stores as `out`.
Structured code and machine code (`[T-Machine]`) choose their operations here. -/
def primitiveOperation (name : String) (prim : Std.Prim) (first out : Ty) : Check (Opcode × Ty × List Int) :=
  match prim with
  | .arith integer float _ => do
    let some operation := (match first with | .float _ => float | .int .. | .ptr => integer | _ => none)
      | fail "N-Kind" s!"`{name}` does not take a {(STy.ofTy first).render}"
    unless first != .ptr || operation.cls == .compare do fail "N-Kind" s!"`{name}` does not take pointers"
    pure (operation, first, [])
  | .overflow operation => pure (operation, first, [])
  | .squareRoot => pure (.fsqrt, first, [])
  | .logicalNot => pure (.not, .u1, [])
  | .logicalAnd => pure (.and, .u1, [])
  | .convert => match first, out with
    | .int .., .int .. => pure (if name == "std.numbers.widen" then .widen else .truncate, out, [])
    | .float _, .float _ => pure (.fConvert, out, [])
    | .float _, .int .. => pure (.fToI, out, [])
    | .int .., .float _ => pure (.iToF, out, [])
    | _, _ => fail "N-Convert" s!"`{name}` converts between numbers"
  | .reinterpret => do
    if first == .ptr then return (.ptrToInt, out, [])
    if out != .ptr then return (.bitcast, out, [])
    -- [MEM-Expose] An integer becomes a pointer through the block its address exposed.
    unless first == .u64 do fail "WF-Type" s!"`{name}` makes a pointer of a std.u64, not of a {(STy.ofTy first).render}"
    pure (.intToPtr, .ptr, [])
  | .load vol => pure (if vol then .loadVolatile else .load, out, [0])
  | .store vol => pure (if vol then .storeVolatile else .store, out, [0])
  | .offset => pure (.ptrAdd, .ptr, [])
  | .difference => pure (.ptrDiff, .i64, [])
  | .isNull => pure (.eq, .ptr, [])
  | _ => fail "T-Machine" s!"`{name}` works on aggregates or functions, not on scalars"

/-! ## Types and aggregates -/

def aggIndex (key : AggKey) (name : String) : L Nat := do
  let s ← get
  match s.aggs.findIdx? (·.key == key) with
  | some i => pure i
  | none =>
    set { s with aggs := s.aggs.push { key, name } }
    pure s.aggs.size

/-- **[STD-Prim] erasure.**
The graph type of a checker type. -/
partial def erase (t : STy) : L Ty := do
  match t with
  | .int w s => pure (.int w s)
  | .float f => pure (.float f)
  | .void => pure .void
  | .pointer _ | .fnptr .. => pure .ptr
  | .entity => pure .u32
  | .agg i => pure (.agg i)
  | .array e n =>
    let i ← aggIndex (.array e n) s!"array"
    let s ← get
    if (s.aggs[i]!).fields.isNone then
      let fields := (List.range n).map fun k => (s!"{k}", e)
      set { s with aggs := s.aggs.modify i fun a => { a with fields := some fields } }
    pure (.agg i)
  | t => lfail "C-Type" s!"a {t} exists only at compile time and has no runtime form"

/-- The value of a compile-time constant as the interpreter sees it. -/
partial def CVal.toValue (m : Module) : CVal → Value
  | .int w b => .int w (BitVec.ofNat w b)
  | .float f b => .float f (BitVec.ofNat f.width b)
  | .null => .ptr ⟨0, 0⟩
  | .func i => .ptr ⟨codeBlock i, 0⟩
  | .global g o => .ptr ⟨globalBlock m g, o⟩
  | .agg fs => .agg (fs.map (CVal.toValue m))

/-- A value the interpreter computed, as a constant; `none` for a pointer into memory the evaluation allocated. -/
partial def CVal.ofValue (m : Module) : Value → Option CVal
  | .int w b => some (.int w b.toNat)
  | .float f b => some (.float f b.toNat)
  | .ptr p =>
    if p.isNull then some .null
    else if p.block ≤ m.functions.length && p.offset == 0 then some (.func (p.block - 1))
    else if p.block > m.functions.length && p.block ≤ m.functions.length + m.globals.length && p.offset ≥ 0 then
      some (.global (p.block - 1 - m.functions.length) p.offset.toNat)
    else none
  | .agg values => (values.mapM (CVal.ofValue m)).map .agg
  | .state => none

/-- A string constant's static (`[MEM-Static]`). -/
def internString (bs : List UInt8) : L Nat := do
  let s ← get
  match s.strings.findIdx? (· == bs ++ [0]) with
  | some i => pure i
  | none =>
    set { s with strings := s.strings.push (bs ++ [0]) }
    pure s.strings.size

/-- **[V-Constant] A constant takes the type it is declared with.**
An integer or character must fit that type (`[V-Literal]`); a float constant is rounded to its float type; a string is a pointer to a read-only static holding its bytes and a terminating zero. -/
def constOf (ty : STy) (l : Literal) : L CVal := do
  match l, ty with
  | .int v, .int w s =>
    unless literalFits (.int w s) v do lfail "V-Literal" s!"{v} does not fit a {w}-bit integer"
    pure (.int w (BitVec.ofInt w v).toNat)
  | .char k, .int w s =>
    unless literalFits (.int w s) k do lfail "V-Literal" s!"the character {k} does not fit a {w}-bit integer"
    pure (.int w k)
  | .float neg m e, .float f => pure (.float f (floatBits f neg m e))
  | .int v, .float f => pure (.float f (floatBits f (v < 0) v.natAbs 0))
  | .string bs, .pointer (.int 8 _) => pure (.global (← internString bs) 0)
  | _, _ => lfail "V-Literal" s!"the constant {l.render} cannot have type {ty}"

/-- **[C-ToRuntime]** The nodes that produce a compile-time value at run time. -/
partial def materialize (v : CVal) (ty : STy) : L VarId := do
  match v, ty with
  | .int _ b, _ => emitValue .iconst (← erase ty) [] [b] (← erase ty)
  | .float _ b, _ => emitValue .fconst (← erase ty) [] [b] (← erase ty)
  | .null, _ => emitValue .nullptr .ptr [] [] .ptr
  | .func i, _ => emitValue .funcAddr .ptr [] [i] .ptr
  | .global g o, _ =>
    let p ← emitValue .globalAddr .ptr [] [g] .ptr
    if o == 0 then pure p else
      emitValue .ptrAdd .ptr [p, ← emitValue .iconst .u64 [] [o] .u64] [] .ptr
  | .agg fs, t =>
    let types ← match t with
      | .array e n => pure (List.replicate n e)
      | .agg i =>
        match ((← get).aggs[i]?).bind (·.fields) with
        | some f => pure (f.map (·.2))
        | none => lfail "WF-Ty" "an aggregate constant of an unknown type"
      | _ => lfail "WF-Ty" "an aggregate constant of a non-aggregate type"
    let values ← (fs.zip types).mapM fun (f, ft) => materialize f ft
    emitValue .aggMake (← erase t) values [] (← erase t)

/-! ## The translation -/

def Context.envFind (c : Context) (environment : Env) (n : Name) : Option Item :=
  environment.find? fun it => it.name == n && (it.view == c.frame.view || n.startsWith " ")

def bindIn (view : Nat) (environment : Env) (n : Name) (b : Binding) : L Env := do
  if n == "_" then return environment
  return { name := n, view, id := ← freshId, b } :: environment

def Context.bind (c : Context) (environment : Env) (n : Name) (b : Binding) : L Env := bindIn c.frame.view environment n b

/-- Bind a name no identifier can spell, giving its id. -/
def hide (environment : Env) (n : Name) (b : Binding) : L (Env × Nat) := do
  let environment ← bindIn 0 environment n b
  pure (environment, environment.head!.id)

def bindingType : Binding → Option STy
  | .value _ t | .comptime _ t => some t
  | .type _ => some .type
  | .quoted .. => some .block
  | .pack _ => some .pack
  | .func _ => none
  | .nothing => some .void

def describe : Binding → String
  | .value .. => "a runtime value" | .comptime .. => "a value known at compile time"
  | .type _ => "a type" | .func _ => "a function" | .quoted .. => "a block" | .pack _ => "a pack"
  | .nothing => "nothing"

def isFoldable : Binding → Bool
  | .comptime .. | .type _ | .func _ => true
  | .pack es => es.all isFoldable
  | _ => false

/-- The positions of `rest` after a line. -/
def scopeAfter (c : Context) (rest : List Decl) : Frame := { c.frame with scope := blockScope c.frame.scope rest }

/-- Put back the translation state of the function `saved` was in, after another was translated. -/
def restoreFn (saved : LState) : L Unit := modify fun s =>
  { s with next := saved.next, nodes := saved.nodes, state := saved.state, types := saved.types, moved := saved.moved,
           home := saved.home, inLine := saved.inLine, answering := saved.answering, answers := saved.answers }

/-- A region over `environment`: it takes every runtime value in scope as an argument, so it is closed (`[RV-Scope]`), and the names keep their meaning inside it. -/
def withRegion (environment : Env) (body : Env → L (List VarId)) : L Region := do
  let saved ← get
  let vars := (Env.vars environment)
  let types ← vars.mapM tyOf
  let fresh ← types.mapM freshTy
  let stArg ← freshTy .state
  modify fun s => { s with nodes := #[], state := stArg }
  let results ← body (Env.replaceVars environment fresh)
  let inner ← get
  set { inner with nodes := saved.nodes, state := saved.state }
  pure (.mk (fresh.zip types ++ [(stArg, .state)]) inner.nodes.toList results)

/-- A γ node over `environment` on `predicate`; returns its value outputs.
Each branch starts from the moves made before it, and after the γ a binding is moved if any branch moved it (`[V-Move]`). -/
def emitGamma (environment : Env) (predicate : VarId) (cases : List Int)
    (branches : List (Env → L (List VarId))) (outTys : List Ty) : L (List VarId) := do
  let before := (← get).moved
  let mut registers : Array Region := #[]
  let mut after : List Nat := before
  for b in branches do
    modify fun s => { s with moved := before }
    registers := registers.push (← withRegion environment b)
    after := after ++ ((← get).moved.filter (!after.contains ·))
  modify fun s => { s with moved := after }
  let outputs ← outTys.mapM freshTy
  let stOut ← freshTy .state
  let inputs := (Env.vars environment) ++ [(← get).state]
  emit (.gamma predicate cases inputs registers.toList (outputs.zip outTys ++ [(stOut, .state)]))
  modify fun s => { s with state := stOut }
  pure outputs

/-- A θ node whose loop variables are the runtime values in `environment`; returns their final values. -/
def emitTheta (environment : Env) (body : Env → L (List VarId)) : L (List VarId) := do
  let r ← withRegion environment body
  let vars := (Env.vars environment)
  let types ← vars.mapM tyOf
  let outputs ← types.mapM freshTy
  let stOut ← freshTy .state
  emit (.theta (vars ++ [(← get).state]) r (outputs.zip types ++ [(stOut, .state)]))
  modify fun s => { s with state := stOut }
  pure outputs

def Cont.exit? (k : Cont) (id : Nat) : Option Exit := k.exits.find? (·.id == id)

/-- Pure primitives fold when every operand is known: the reference interpreter's own `[IR-Exec]` computes the result. -/
def foldable (operation : Opcode) : Bool :=
  match operation.cls with
  | .intBinary | .intUnary | .compare | .overflow | .conversion | .floatBinary | .floatUnary
  | .floatCompare | .select => operation != .ptrToInt
  | .aggregate => true
  | _ => false

/-- **[V-Move]** A moved binding may not be read again on any path after the move. -/
def checkLive (it : Item) : L Unit := do
  if (← get).moved.contains it.id then
    lfail "V-Move" s!"`{it.name}` was moved by compiler.move, and is read on a path after the move"

/-- The aggregate definitions, every field elaborated, for a module. -/
def aggDefsOf (s : LState) (modifiers : List (Nat × String)) : Check (List AggDef) :=
  s.aggs.toList.zipIdx.mapM fun (a, i) => do
    let some fields := a.fields | fail "WF-Ty" s!"the fields of `{a.name}` were never elaborated"
    let types ← fields.mapM fun (_, t) => match (erase t).run s with
      | .ok (ty, _) => pure ty
      | .error d => .error d
    let mods := modifiers.filter (·.1 == i) |>.map (·.2)
    pure { name := a.name, fields := types, packed := mods.contains "compiler.types.packed",
           union := mods.contains "compiler.types.union" }

/-- What one parameter of a call receives. -/
structure ParamArg where
  name : Name
  binding : Binding
  specification : ParameterSpecification

mutual

-- ### Names and types inside a body

/-- **[R-Value] What a path names.**
A single name is looked up innermost first among the bindings in the frame's view, including the parameters (`[R-Param]`); then among the namespaces and local declarations; then in `std`, whose constants are `[STD-Const]` and whose types are `[STD-Types]`.
`nothing` is the value of `void`, `none` here. -/
partial def resolveValue (c : Context) (environment : Env) (p : Path) : L (Option Binding) := do
  if let [n] := p.segs then
    if let some it := c.envFind environment n then
      checkLive it
      return if it.b matches .nothing then none else some it.b
  if let [" type", k] := p.segs then
    if let some (_, t) := (← get).typeEntities.find? (toString ·.1 == k) then return some (.type t)
  match ← lift (c.table.resolveFollow? c.frame.scope p) with
  | some e => entryBinding c e
  | none =>
    match Std.constants.lookup (toString p) with
    | some (.bool b) => pure (some (.comptime (.int 1 (if b then 1 else 0)) .u1))
    | some .nothing => pure none
    | some .null => pure (some (.comptime .null (.pointer .u8)))
    | some .noEntity => pure (some (.comptime (.int 32 0) .entity))
    | some (.ordering o) => pure (some (.comptime (.int 8 (immediateOfOrdering o).toNat) .u8))
    | none =>
      match stdType (toString p) with
      | some t => pure (some (.type t))
      | none => lfail "R-Unqual" s!"nothing named `{p}` is bound here; a value is read only after the line that binds it (WF-Order)"

partial def needBinding (c : Context) (environment : Env) (p : Path) : L Binding := do
  match ← resolveValue c environment p with
  | some b => pure b
  | none => lfail "WF-Void" s!"`{p}` is `nothing`, which has no value to pass"

/-- What a declaration of the table is, used by name. -/
partial def entryBinding (c : Context) (e : Entry) : L (Option Binding) := do
  let d := e.declaration
  if c.table.isFunction e then return some (.func e)
  if d.ty.isMarker "namespace" || Table.isThisFile e then
    lfail "R-Value" s!"`{".".intercalate e.path}` is a namespace, not a value"
  match d.value with
  | some (.block _) =>
    if d.ty.isMarker "type" then return some (.type (.agg (← aggIndex (.declared e.path) (".".intercalate e.path))))
    foldEntry c e
  | some (.type t) => return some (.type (← elabType (ctxAt c e.scope) [] t))
  | some (.constant l) =>
    let ty ← elabType (ctxAt c e.scope) [] d.ty
    return some (.comptime (← constOf ty l) ty)
  | some (.call ..) => foldEntry c e
  | some (.path _) => foldEntry c e
  | none => lfail "R-Value" s!"`{".".intercalate e.path}` is a valueless binding: a field or a prototype"

/-- A context for elaborating a declaration of the table, at compile time. -/
partial def ctxAt (c : Context) (scope : FullPath) : Context :=
  { table := c.table, frame := { scope, view := 0, exit := 0, result := .void, stage := .comptime } }

/-- **[TF-Resolve] A type position names a type.**
A name in a type position resolves, by `[R-Value]`, to a type: a `std` type, a declared aggregate, a binding whose value is a type former's result (`u8_pointer : type = compiler.types.pointer(std.u8)`), a deduced type, or another name for one of these.
A function type written in place is a function type. -/
partial def elabType (c : Context) (environment : Env) (t : TypeExpr) : L STy := do
  match t with
  | .deduce => lfail "D-Deduce" "this position needs its type written"
  | .function ps r =>
    let params ← ps.mapM fun
      | .typed _ ty _ _ => elabType c environment ty
      | .deduced n => lfail "C-Specialize" s!"a function type with the deduced parameter `{n}` is generic, so it is not one type"
    let result ← match r with
      | none => pure .void
      | some .deduce => lfail "D-Return" "a function type whose result is `_` is generic, so it is not one type"
      | some rt => elabType c environment rt
    pure (.function params result)
  | .path p =>
    match ← resolveValue c environment p with
    | some (.type ty) => pure ty
    | some (.func _) => lfail "TF-Name" s!"`{p}` is a function, not a type; its type is the type it was declared with"
    | _ => lfail "TF-Resolve" s!"`{p}` is not a type"

/-- The fields of aggregate `i`, elaborated where it is declared. -/
partial def aggFields (c : Context) (i : Nat) : L (List (Name × STy)) := do
  let some a := (← get).aggs[i]? | lfail "WF-Ty" s!"no aggregate {i}"
  if let some fs := a.fields then return fs
  match a.key with
  | .array e n => discard <| erase (.array e n); aggFields c i
  | .declared path =>
    let some e := c.table.find? path | lfail "WF-Ty" s!"no aggregate `{".".intercalate path}`"
    let some (.block fields) := e.declaration.value | lfail "WF-Val" "unreachable"
    -- Reserve the field list first, so a field that is a pointer back to this type elaborates; a field that is this type by value is a cycle the layout reports.
    let fs ← fields.mapM fun f => do
      if f.value.isSome then
        lfail "WF-Val" s!"field `{f.name}` of `{".".intercalate path}` is a valueless binding"
      pure (f.name, ← elabType (ctxAt c e.scope) [] f.ty)
    modify fun s => { s with aggs := s.aggs.modify i fun a => { a with fields := some fs } }
    pure fs

/-- A field path such as `vec2.x`: its aggregate, its position and its type. -/
partial def fieldOf (c : Context) (environment : Env) (p : Path) : L (Nat × Nat × STy) := do
  let segs := p.segs
  let some field := segs.getLast? | lfail "R-Qual" "empty field path"
  match ← elabType c environment (.path ⟨segs.dropLast⟩) with
  | .agg i =>
    let fs ← aggFields c i
    match fs.findIdx? (·.1 == field) with
    | some k => pure (i, k, fs[k]!.2)
    | none => lfail "R-Qual" s!"`{".".intercalate segs.dropLast}` has no field `{field}`"
  | _ => lfail "TF-Name" s!"`{p}` is not a field of an aggregate"

/-- Every declared aggregate's fields, and every array's, elaborated. -/
partial def finishTypes (c : Context) : L Unit := do
  let mut i := 0
  while i < (← get).aggs.size do
    discard <| aggFields c i
    for (_, t) in ← aggFields c i do discard <| erase t
    i := i + 1

/-- The table's type modifiers, as the modifier, its target and the scope of its line (`[M-Flag]`). -/
partial def Table.modifierLines (t : Table) : List (String × Path × FullPath) := t.modifiers.toList.filterMap fun m =>
  match m.declaration.value with
  | some (.call f [target]) => some (toString f, target, m.scope)
  | _ => none

/-- Those that modify aggregates, as `(aggregate, modifier)` pairs. -/
partial def aggModifiers (c : Context) : L (List (Nat × String)) :=
  (Table.modifierLines c.table).filter (Std.typeModifiers.contains ·.1) |>.mapM fun (f, target, scope) => do
    match ← elabType (ctxAt c scope) [] (.path target) with
    | .agg i => pure (i, f)
    | _ => lfail "M-Flag" s!"`{f}` modifies an aggregate type"

/-- The flags the modifiers give a function's type: `never_comptime`, and `always_inline` (`[M-Flag]`). -/
partial def fnFlags (c : Context) (e : Entry) : List String := Id.run do
  let .path p := e.declaration.ty | return []
  let some te := c.table.resolve? e.scope p | return []
  return (Table.modifierLines c.table).filterMap fun (f, target, scope) =>
    if (c.table.resolve? scope target).any (·.path == te.path) then some f else none

/-- The module as it stands: every aggregate, every static, every function lowered so far (a function still being lowered has no body yet). -/
partial def snapshot (c : Context) : L Module := do
  finishTypes c
  let mods ← aggModifiers c
  let s ← get
  let types ← lift (aggDefsOf s mods)
  let strTypes := s.strings.toList.map fun bs => ({ name := "string", fields := bs.map fun _ => Ty.u8 } : AggDef)
  let globals := s.strings.toList.zipIdx.map fun (bs, i) =>
    ({ name := s!"string.{i}", ty := .agg (types.length + i), init := bs, readOnly := true } : Global)
  let functions := s.functions.toList.map fun f =>
    match f.body with
    | .done r => { f.header with body := some r }
    | _ => f.header
  pure { types := types ++ strTypes, globals, functions := functions }

/-- **[C-Type] Some types exist only at compile time**: `type`, `block`, `pack` and function types, `compiler.entity`, and any type that holds one by value. -/
partial def isCompileTime (c : Context) (t : STy) (fuel : Nat := 64) : L Bool := do
  match t, fuel with
  | _, 0 => pure false
  | .entity, _ => pure true
  | .agg i, fuel + 1 => (← aggFields c i).anyM fun (_, t) => isCompileTime c t fuel
  | .array t _, fuel + 1 => isCompileTime c t fuel
  | t, _ => pure t.alwaysComptime

/-- **[WF-ToRuntime] Runtime operands are runtime values.**
An emitted node takes values the program computes; a binding known at compile time must first cross with `compiler.stages.comptime_to_runtime` (`[C-ToRuntime]`).
In a body the interpreter runs there is nothing to cross, so the constant is used as is (`[C-Interpret]`). -/
partial def runtimeOperand (c : Context) (b : Binding) (what : String) : L VarId := do
  match b with
  | .value v _ => pure v
  | .comptime v t =>
    match c.frame.stage with
    | .interpreted => materialize v t
    | .runtime =>
      if ← isCompileTime c t then lfail "C-Type" s!"{what} is a {t}, which exists only at compile time"
      -- [S-ToRuntime] In a line of a surface file, a value known at compile time becomes a runtime value where one is needed, as `compiler.stages.comptime_to_runtime` would make it.
      if c.table.surfaceFiles.contains (fileOf c.frame.scope) then materialize v t
      else lfail "WF-ToRuntime" s!"{what} is known at compile time; convert it with compiler.stages.comptime_to_runtime first"
    | .comptime => lfail "C-Call" s!"{what} would run when the program runs, but this line must be known at compile time"
  | b => lfail "WF-Type" s!"{what} is {describe b}, not a value"

-- ### Instances and compile-time evaluation

/-- The instance of `e` with these parameter bindings, registered if new (`[C-Specialize]`).
Instances are memoized on the function, the stage and the bindings of every parameter that is not a runtime parameter. -/
partial def instanceOf (_ : Context) (e : Entry) (stage : Stage) (params : List (Name × ParameterSpecification))
    (result : STy) : L Nat := do
  let key := keyText params
  let suffix := (if key.isEmpty then "" else "<" ++ key ++ ">") ++
    (if stage == .interpreted then " (comptime)" else "")
  let isProto := !(e.declaration.value matches some (.block _))
  let name := e.symbol ++ suffix
  let s ← get
  -- A prototype is its symbol, whichever file declares it; a definition is its declaration, so two local functions of one name are two functions.
  match s.functions.findIdx? fun f => f.suffix == suffix &&
      (if isProto then f.body matches .proto && f.name == name else f.entry.path == e.path) with
  | some i => pure i
  | none =>
    let runtimeTys := flatRuntime params
    let ps ← runtimeTys.mapM erase
    let r ← if result == .void then pure .void else erase result
    let name := if !isProto && s.functions.any (·.name == name) then s!"{name} #{s.functions.size}" else name
    let info : FnInfo :=
      { entry := e, stage := stage, params := params, result := result, name := name, suffix := suffix,
        header := { name := name, params := ps, result := r },
        body := if isProto then .proto else .pending
        home := if key.isEmpty && fileOf e.path != standardRoot then fileOf e.path else s.home }
    modify fun s => { s with functions := s.functions.push info }
    pure (← get).functions.size.pred
where
  flatRuntime (ps : List (Name × ParameterSpecification)) : List STy :=
    ps.flatMap fun (_, s) => specificationRuntime s
  specificationRuntime : ParameterSpecification → List STy
    | .runtime t => [t]
    | .fixed _ => []
    | .pack es => es.flatMap specificationRuntime
  keyText (ps : List (Name × ParameterSpecification)) : String :=
    ", ".intercalate (ps.filterMap fun (n, s) => (specificationKey s).map (n ++ "=" ++ ·))
  specificationKey : ParameterSpecification → Option String
    | .runtime _ => none
    | .fixed b => some (bindingKey b)
    | .pack es => some ("(" ++ ", ".intercalate (es.map fun s => (specificationKey s).getD "_") ++ ")")
  bindingKey : Binding → String
    | .type t => tyKey t
    | .comptime v _ => v.render
    | .func e => ".".intercalate e.path
    | _ => "?"
  tyKey : STy → String
    | .int w s => s!"{if s then "i" else "u"}{w}"
    | .float .f32 => "f32" | .float .f64 => "f64"
    | .void => "void"
    | .pointer t => s!"ptr({tyKey t})"
    | .fnptr ps r => s!"fnptr({", ".intercalate (ps.map tyKey)} -> {tyKey r})"
    | .agg i => s!"agg{i}"
    | .array t n => s!"array({tyKey t}, {n})"
    | .function ps r => s!"({", ".intercalate (ps.map tyKey)}) -> {tyKey r}"
    | .type => "type" | .block => "block" | .pack => "pack" | .label => "label" | .entity => "entity"

/-- Lower every instance not yet lowered. -/
partial def drain (c : Context) : L Unit := do
  let mut i := 0
  while i < (← get).functions.size do
    if (← get).functions[i]!.body matches .pending then lowerInstance c i
    i := i + 1

/-- **[X-Function] A function instance becomes a function of the module.**
Its region takes its runtime parameters and the state and yields its result and the state; the parameters it is specialized on are bound to their values. -/
partial def lowerInstance (c0 : Context) (i : Nat) : L Unit := do
  let c0 := { c0 with table := (← get).table }
  let info := (← get).functions[i]!
  let some (.block body) := info.entry.declaration.value | pure ()
  if usesMachineTier body then
    modify fun s => { s with functions := s.functions.modify i fun f => { f with body := .machine } }
    -- `10_Machine` translates the body; the functions it calls are part of the program too.
    for d in body do
      if let some (.call written arguments) := d.value then
        let (_, callee, _) := splitTail written arguments
        if let some e ← lift (c0.table.resolveFollow? info.entry.path callee) then
          if c0.table.isFunction e then
            if let some (ps, rt) ← monomorphic? c0 e then
              discard <| instanceOf c0 e .runtime (ps.map fun (n, t) => (n, .runtime t)) rt
    return
  modify fun s => { s with functions := s.functions.modify i fun f => { f with body := .lowering } }
  let saved ← get
  modify fun s => { s with next := 0, nodes := #[], types := {}, moved := [], home := info.home, inLine := false, answering := none, answers := [] }
  let view ← freshId
  let exitId ← freshId
  let frame : Frame := { scope := info.entry.path, view, exit := exitId, result := info.result, stage := info.stage }
  let c : Context := { c0 with frame, splicing := [], flatten := false }
  let mut environment : Env := []
  let mut argVars : Array (VarId × Ty) := #[]
  for (n, specification) in info.params do
    let (b, values) ← bindSpecification specification
    argVars := argVars ++ values
    environment ← c.bind environment n b
  let state ← freshTy .state
  modify fun s => { s with state }
  let resultTys ← if info.result == .void then pure [] else pure [← erase info.result]
  let exitK : Env → Option Binding → L (List VarId) := fun _ v => do
      match v with
      | none =>
        unless info.result == .void do
          lfail "D-Return" s!"`{info.name}` returns a {info.result}, but this return gives nothing"
        finish []
      | some b =>
        checkBinding c b info.result "the returned value"
        finish [← runtimeOperand c b "the returned value"]
  let exit : Exit :=
    { id := exitId, result := info.result, runtime := info.stage == .runtime, splice := false,
      k := exitK }
  let k : Cont :=
    { resultTys := resultTys, tailOk := true, exits := [exit],
      fall := fun _ _ => lfail "WF-Term" "a function body ends with compiler.return, not compiler.block_result" }
  let results ← translateDecls c environment body k
  let s ← get
  let region := Region.mk (argVars.toList ++ [(state, .state)]) s.nodes.toList results
  restoreFn saved
  modify fun s => { s with functions := s.functions.modify i fun f => { f with body := .done region } }
where
  bindSpecification : ParameterSpecification → L (Binding × Array (VarId × Ty))
    | .runtime t => do
      let ty ← erase t
      let v ← freshTy ty
      pure (.value v t, #[(v, ty)])
    | .fixed b => pure (b, #[])
    | .pack es => do
      let mut bs : Array Binding := #[]
      let mut values : Array (VarId × Ty) := #[]
      for e in es do
        let (b, v) ← bindSpecification e
        bs := bs.push b
        values := values ++ v
      pure (.pack bs.toList, values)

/-- **[C-Call] A call whose arguments are all known folds.**
Its value is what running it gives: the instance of the callee for the interpreter is lowered, with everything it reaches, and run by `[IR-Run]` from the initial memory (`[C-Interpret]`).
A call that would need the outside world — a prototype — cannot fold, and neither can one that traps, does something undefined, or runs out of steps (`[IL-Steps]`); each is a compile-time error. -/
partial def foldCall (c : Context) (e : Entry) (params : List (Name × ParameterSpecification)) (arguments : List CVal)
    (result : STy) : L (Option Binding) := do
  let i ← instanceOf c e .interpreted params result
  drain c
  let m ← snapshot c
  let name := ".".intercalate e.path
  let (outcome, memory) ← interpret c m i (arguments.map (CVal.toValue m))
  match outcome with
  | .returned none => pure none
  | .returned (some v) =>
    match ← ofValue? m memory false v with
    | some cv => pure (some (.comptime cv result))
    | none => lfail "C-ToRuntime" s!"`{name}` returned a pointer into memory its compile-time run allocated"
  | .trapped t => lfail "C-Call" s!"`{name}` trapped ({t.name}) when run at compile time"
  | .undefined r => lfail "C-Call" s!"`{name}` did something undefined when run at compile time: {r}"
  | .outOfFuel => lfail "IL-Steps" s!"`{name}` did not finish within the compile-time step limit"
  | .deadlocked => lfail "C-Call" s!"`{name}` deadlocked when run at compile time"
  | .stuck r =>
    if (← get).functions.any (fun f => f.body matches .lowering && (r.splitOn s!"`{f.name}`").length > 1) then
      lfail "Q-Cycle" s!"computing `{name}` at compile time needs a function whose own lowering needs it: {r}"
    else
      lfail "C-Call" s!"`{name}` cannot run at compile time: {r}; give it a runtime argument or mark its type never_comptime"

/-- A namespace-level line used by name: computed at compile time, once (`[C-Call]`). -/
partial def foldEntry (c : Context) (e : Entry) : L (Option Binding) := do
  if let some (_, b) := (← get).folded.find? (·.1 == e.path) then return b
  if (← get).folding.contains e.path then
    lfail "Q-Cycle" s!"computing `{".".intercalate e.path}` needs its own value"
  modify fun s => { s with folding := e.path :: s.folding }
  let saved ← get
  let file := fileOf e.path
  modify fun s => { s with nodes := #[], yielded := none, inLine := e.declaration.name == "_", answering := none, answers := [],
                           home := if file == standardRoot then s.home else file }
  let view ← freshId
  let exitId ← freshId
  let c' : Context := { c with table := saved.table, frame := { scope := e.scope, view, exit := exitId, result := .void, stage := .comptime } }
  let d := e.declaration
  let probe := Decl.mk .default d.name d.ty d.value
  let yielded : Path := if d.name == "_" then ⟨["nothing"]⟩ else ⟨[d.name]⟩
  let yieldLine := Decl.mk .default "_" .deduce (some (.call ⟨["compiler", "block_result"]⟩ [yielded]))
  let record : Env → Option Binding → L (List VarId) := fun _ v => do
    modify fun s => { s with yielded := some v }
    pure []
  let k : Cont := { resultTys := [], tailOk := false, exits := [], fall := record }
  match d.value with
  | some (.block body) =>
    if d.ty.isMarker "block" then discard <| translateDecls c' [] [probe, yieldLine] k
    else
      let fr := { c'.frame with scope := e.path ++ [" value"] }
      discard <| runBlock c' [] probe body fr [yieldLine] k
  | _ => discard <| translateDecls c' [] [probe, yieldLine] k
  let emitted := (← get).nodes
  let some b := (← get).yielded | lfail "C-Call" "unreachable"
  restoreFn saved
  unless emitted.isEmpty do
    lfail "C-Call" s!"`{".".intercalate e.path}` is computed when the program runs, but a namespace-level declaration is known at compile time"
  modify fun s => { s with folding := s.folding.erase e.path, folded := (e.path, b) :: s.folded }
  pure b

-- ### Calls

/-- Check a binding against the type a position expects. -/
partial def checkBinding (_c : Context) (b : Binding) (want : STy) (what : String) : L Unit := do
  if b matches .quoted .. then
    unless want == .block do
      lfail "B-Inline" s!"{what} is a block, which is spliced where a call takes it; it is not a value"
  match bindingType b with
  | some t => unless t == want do lfail "WF-Type" s!"{what} has type {t}, where {want} is expected"
  | none => lfail "WF-Type" s!"{what} is {describe b}, where a {want} is expected"

/-- Bind a call's result to its destination, checking the declared type.
A destination named `_` with type `_` takes whatever the call yields. -/
partial def bindResult (c : Context) (environment : Env) (d : Decl) (v : Option Binding) : L Env := do
  if d.ty == .deduce then
    match v with
    | some b => c.bind environment d.name b
    | none => c.bind environment d.name .nothing
  else
    let want ← elabType c environment d.ty
    match v with
    | none =>
      unless want == .void do lfail "D-Return" s!"`{d.name}` is a {want}, but its value is nothing"
      pure environment
    | some b =>
      if want == .void then
        lfail "WF-Type" s!"`{d.name}` is void, but it is given {describe b}"
      checkBinding c b want s!"the value of `{d.name}`"
      c.bind environment d.name b

/-- **[D-Deduce] Bidirectional deduction**, **[F-Default]**, **[F-Pack]**.

A call writes its arguments for the parameters that are not deduced, in order.
A deduced parameter `T` is solved from the type of an argument whose parameter is declared `T`, or else from the destination's declared type when the result is `T` (`[D-Return]`: a `-> _` result is a hidden deduced parameter).
A parameter still unsolved is read off the leading assertions of the body (`[D-Assert]`).
A trailing `pack` parameter takes the remaining arguments, and a pack passed last spreads into them (`[F-Forward]`); omitted trailing arguments take their defaults.

A parameter is a runtime parameter when its type is a value type and it is not marked `comptime` (`[C-RuntimeParam]`); every other parameter is bound at compile time and keys the instance (`[C-Specialize]`). -/
partial def prepareCall (c : Context) (environment : Env) (e : Entry) (arguments : List Path) (dest : Option STy) :
    L (List ParamArg × STy) := do
  let fname := ".".intercalate e.path
  let some (ps, r, sc) := c.table.fnType? e.scope e.declaration.ty | lfail "IR-Call" s!"`{fname}` is not a function"
  let deduced := ps.filterMap fun | .deduced n => some n | _ => none
  let deduced := if r matches some .deduce then deduced ++ [" result"] else deduced
  let written := ps.filter fun | .deduced _ => false | _ => true
  let isPack : Param → Bool := fun | .typed _ (.path ⟨["pack"]⟩) _ _ => true | _ => false
  let hasPack := written.getLast?.any isPack
  let mut argBs : Array Binding := #[]
  for a in arguments do argBs := argBs.push (← needBinding c environment a)
  -- [F-Forward] a pack passed last to a pack parameter spreads.
  if hasPack then
    if let some (.pack es) := argBs.back? then
      if argBs.size ≥ written.length then argBs := argBs.pop ++ es.toArray
  let fixed := if hasPack then written.dropLast else written
  if argBs.size > fixed.length && !hasPack then
    lfail "F-Default" s!"`{fname}` takes {fixed.length} arguments, but this call passes {argBs.size}"
  let mut solved : List (Name × STy) := []
  -- Forward: from the arguments of parameters declared with a bare deduced name.
  for (p, b) in fixed.zip argBs.toList do
    if let .typed _ (.path ⟨[tn]⟩) _ _ := p then
      if deduced.contains tn then
        let some t := bindingType b | lfail "D-Deduce" s!"the argument for `{p.name}` has no type"
        match solved.lookup tn with
        | some t' => unless t == t' do lfail "D-Deduce" s!"`{tn}` is deduced as both {t'} and {t}"
        | none => solved := (tn, t) :: solved
  -- Backward: from the destination's type.
  let resultName? : Option Name := match r with
    | some .deduce => some " result"
    | some (.path ⟨[tn]⟩) => if deduced.contains tn then some tn else none
    | _ => none
  if let some rn := resultName? then
    if (solved.lookup rn).isNone then
      if let some t := dest then solved := (rn, t) :: solved
  -- [D-Assert] the leading assertions of the body.
  if deduced.any (fun n => (solved.lookup n).isNone) then
    if let some (.block body) := e.declaration.value then
      solved ← deduceFromAssertions body solved
  for n in deduced do
    if (solved.lookup n).isNone && n != " result" then
      lfail "D-Deduce" s!"nothing at this call solves `{n}`, a deduced parameter of `{fname}`"
  let some _ := (if r matches some .deduce then solved.lookup " result" else some .void)
    | lfail "D-Deduce" s!"`{fname}` deduces its result from the destination, so the destination names its type"
  let tyEnv ← solved.foldlM (fun environment (n, t) => bindIn 0 environment n (.type t)) []
  let cAt : Context := { ctxAt c sc with frame := { (ctxAt c sc).frame with view := 0 } }
  let mut out : Array ParamArg := #[]
  for n in ps.filterMap (fun | .deduced n => some n | _ => none) do
    out := out.push { name := n, binding := .type (solved.lookup n).get!, specification := .fixed (.type (solved.lookup n).get!) }
  let mut index := 0
  for p in fixed do
    let .typed pn pty dflt isCt := p | continue
    let b ← match argBs[index]? with
      | some b => pure b
      | none =>
        match dflt with
        | some l =>
          let t ← elabType cAt tyEnv pty
          pure (.comptime (← constOf t l) t)
        | none => lfail "F-Default" s!"`{fname}` needs an argument for `{pn}`"
    index := index + 1
    out := out.push (← paramArg cAt tyEnv pn pty isCt b)
  if hasPack then
    let some (.typed pn _ _ _) := written.getLast? | lfail "F-Pack" "unreachable"
    let rest := argBs.toList.drop fixed.length
    let specifications := rest.map fun b => match b with
      | .value _ t => ParameterSpecification.runtime t
      | b => .fixed b
    out := out.push { name := pn, binding := .pack rest, specification := .pack specifications }
  let result ← match r with
    | none => pure .void
    | some .deduce => pure (solved.lookup " result").get!
    | some rt => elabType cAt tyEnv rt
  return (out.toList, result)

/-- Check one argument against its parameter and say how the parameter is bound. -/
partial def paramArg (cAt : Context) (tyEnv : Env) (pn : Name) (pty : TypeExpr) (isCt : Bool) (b : Binding) :
    L ParamArg := do
  let want ← if pty matches .function .. then pure none else some <$> elabType cAt tyEnv pty
  let kind (what : String) (fits : Bool) : L ParamArg := do
    unless fits do lfail "WF-Type" s!"`{pn}` takes a {what}, but it is given {describe b}"
    pure { name := pn, binding := b, specification := .fixed b }
  match want with
  | none | some (.function ..) => kind "function" (b matches .func _)
  | some .block => kind "block" (b matches .quoted ..)
  | some .type => kind "type" (b matches .type _)
  | some want =>
    checkBinding cAt b want s!"the argument for `{pn}`"
    if isCt && !(b matches .comptime ..) then
      lfail "C-Comptime" s!"`{pn}` is a comptime parameter, so its argument is known at compile time"
    pure { name := pn, binding := b, specification := if isCt then .fixed b else .runtime want }

/-- **[D-Assert] A leading assertion solves a constructed parameter type.**
The body's opening run of `compiler.diagnostics.assert(compiler.types.is_same_type(P, X), message)` lines, with the type bindings, conditions and messages they name, is read as a set of equations: when `P` is solved and `X` is `compiler.types.pointer(T)` or `compiler.types.array(T, n)` of an unsolved `T`, `T` is what `P` was built from. -/
partial def deduceFromAssertions (body : List Decl) (solved : List (Name × STy)) :
    L (List (Name × STy)) := do
  let mut formers : List (Name × String × Path) := []
  let mut conds : List (Name × Path × Path) := []
  let mut solved := solved
  for d in body do
    match d.value with
    | some (.call f arguments) =>
      match toString f, arguments with
      | "compiler.types.pointer", [t] => formers := (d.name, "pointer", t) :: formers
      | "compiler.types.array", [t, _] => formers := (d.name, "array", t) :: formers
      | "compiler.types.is_same_type", [a, b] => conds := (d.name, a, b) :: conds
      | "compiler.diagnostics.assert", [cp, _] =>
        if let some (_, a, b) := conds.find? (·.1 == toString cp) then
          solved := solveEq formers solved a b
          solved := solveEq formers solved b a
      | _, _ => break
    | some (.constant _) => pure ()
    | _ => break
  pure solved
where
  solveEq (formers : List (Name × String × Path)) (solved : List (Name × STy)) (p x : Path) :
      List (Name × STy) := Id.run do
    let [parameter] := p.segs | return solved
    let some pt := solved.lookup parameter | return solved
    let some (n, t) := element formers (toString x) pt | return solved
    if (solved.lookup n).isNone && !(formers.any (·.1 == n)) then return (n, t) :: solved
    -- A constructor applied to a constructor solves recursively.
    if let some (inner, t) := element formers n t then
      if (solved.lookup inner).isNone then return (inner, t) :: solved
    return solved
  /-- What the type former named `former` was given, by its name, when it built `built`. -/
  element (formers : List (Name × String × Path)) (former : Name) (built : STy) : Option (Name × STy) :=
    match formers.lookup former, built with
    | some ("pointer", inner), .pointer t | some ("array", inner), .array t _ => some (toString inner, t)
    | _, _ => none

/-- Emit a call to `callee`: `ordinary`, or `tail` for a tail call, which ends the function (`[B-Tail]`).
Through a pointer the rules are the same as for a direct call. -/
partial def emitCall (c : Context) (environment : Env) (d : Decl) (m : CallModifier) (callee : String) (ordinary tail : Opcode)
    (ty : Ty) (operands : List VarId) (immediates : List Int) (result : STy) (rest : List Decl) (k : Cont) : L (List VarId) := do
  let resultTy ← if result == .void then pure none else some <$> erase result
  let call : L (Option Binding) := return (← emitNode ordinary ty operands immediates resultTy).map (.value · result)
  if m != .tail then return ← translateDecls c (← bindResult c environment d (← call)) rest k
  unless k.tailOk do
    -- In an inlined function a tail call ends the splice with the call's value.
    if let some ex := (k.exit? c.frame.exit).filter (·.splice) then return ← ex.k environment (← call)
    lfail "B-Tail" "a tail call ends its function, so it cannot be inside a loop or a block whose value is used"
  unless result == c.frame.result do
    lfail "B-Tail" s!"a tail call returns the caller's type: {callee} returns {result}, the caller {c.frame.result}"
  let outputs ← (resultTy.toList ++ [Ty.state]).mapM freshTy
  emit (.simple tail ty (operands ++ [(← get).state]) immediates outputs)
  return outputs

/-- **[X-Call] A call becomes a node, a fold, or a splice.**

A call to a function of the program is inlined when it passes a block (`[B-Inline]`), when it returns something that exists only at compile time, when the function's type is marked `always_inline`, or when written `compiler.calls.inline(f, …)` (`[C-Inline]`).
Otherwise it folds when everything it is given is known (`[C-Call]`), unless the function's type is marked `never_comptime`; otherwise it is emitted as a call to the instance its compile-time parameters select (`[C-Specialize]`), its runtime arguments runtime values (`[WF-ToRuntime]`), or, written `compiler.calls.tail(f, …)`, a tail call that ends the function (`[B-Tail]`).
A call to a prototype is always emitted (`[I-Extern]`). -/
partial def callFunction (c : Context) (environment : Env) (d : Decl) (m : CallModifier) (e : Entry)
    (arguments : List Path) (rest : List Decl) (k : Cont) (forceInline : Bool := false)
    (flatten : Bool := false) (hooked : Bool := false) : L (List VarId) := do
  let dest ← if d.ty == .deduce then pure none else some <$> elabType c environment d.ty
  let hook ← if hooked then pure none else chosen c environment e.path arguments dest
  let e := hook.getD e
  let fname := ".".intercalate e.path
  let (pas, result) ← prepareCall c environment e arguments dest
  let flags := fnFlags c e
  let hasBody := e.declaration.value matches some (.block _)
  let compileTimeOnly := result.alwaysComptime || pas.any fun pa => pa.binding matches .quoted ..
  let inl := forceInline || compileTimeOnly || flags.contains "compiler.calls.always_inline" ||
    (c.flatten && hasBody && !c.splicing.contains e.path)
  if inl then
    unless hasBody do lfail "C-Inline" s!"`{fname}` is a prototype, so it has no body to splice"
    return ← inlineCall c environment d e pas result rest k (flatten || c.flatten)
  let specifications := pas.map fun pa => (pa.name, pa.specification)
  if let some query := (← get).queries.findIdx? (·.path == e.path) then
    let given := pas.map fun pa => (pa.binding, (bindingType pa.binding).getD .void)
    return ← translateDecls c (← bindResult c environment d (← callService c "compiler.queries.ask" query given result)) rest k
  if c.frame.stage == .runtime && !pas.all (fun pa => isFoldable pa.binding) then
    if (← isCompileTime c result) || (← pas.anyM fun pa => match pa.specification with | .runtime t => isCompileTime c t | _ => pure false) then
      lfail "C-Type" s!"`{fname}` takes or gives an entity, so everything it is given is known at compile time"
  if hasBody && c.frame.stage != .interpreted && m != .tail &&
      !flags.contains "compiler.stages.never_comptime" && pas.all (fun pa => isFoldable pa.binding) then
    let argVals := pas.flatMap fun pa => cvals pa.specification pa.binding
    let v ← foldCall c e specifications argVals result
    return ← translateDecls c (← bindResult c environment d v) rest k
  if c.frame.stage == .comptime then
    lfail "C-Call" s!"the call to `{fname}` is computed when the program runs, but this line must be known at compile time"
  if !hasBody && specifications.any (fun (_, s) => !(s matches .runtime _)) then
    lfail "I-Extern" s!"`{fname}` is a prototype, so every parameter is a runtime parameter"
  let stage := if c.frame.stage == .interpreted then Stage.interpreted else .runtime
  let functionIndex ← instanceOf c e stage specifications result
  let mut values : Array VarId := #[]
  for pa in pas do values := values ++ (← operands c pa.specification pa.binding s!"the argument for `{pa.name}` of `{fname}`")
  emitCall c environment d m s!"`{fname}`" .call .tailCall .void values.toList [functionIndex] result rest k
where
  cvals : ParameterSpecification → Binding → List CVal
    | .runtime _, .comptime v _ => [v]
    | .pack ss, .pack bs => (ss.zip bs).flatMap fun (s, b) => cvals s b
    | _, _ => []

/-- The runtime operands a parameter binding passes. -/
partial def operands (c : Context) (specification : ParameterSpecification) (b : Binding) (what : String) : L (List VarId) := do
  match specification, b with
  | .runtime _, b => pure [← runtimeOperand c b what]
  | .pack ss, .pack bs =>
    let mut out := []
    for (s, b) in ss.zip bs do out := out ++ (← operands c s b what)
    pure out
  | _, _ => pure []

/-- **[C-Inline] Inlining splices the body.**
The callee's body runs in the caller's region as a fresh scope with its own view of names, its parameters bound to what the call passes — with their stage unchanged, so a known argument stays known inside — and its own exit: its `compiler.return` ends the splice, whose value is the call's.
A block passed in keeps the exit of the code that wrote it, so its `compiler.return` leaves the caller (`[B-Return]`). -/
partial def inlineCall (c : Context) (environment : Env) (d : Decl) (e : Entry) (pas : List ParamArg) (result : STy)
    (rest : List Decl) (k : Cont) (flatten : Bool) : L (List VarId) := do
  let some (.block body) := e.declaration.value | lfail "C-Inline" "no body"
  if usesMachineTier body then
    lfail "T-Tier" s!"`{".".intercalate e.path}` is machine-tier code, which is called, never spliced into structured code"
  let view ← freshId
  let exitId ← freshId
  let frame : Frame := { scope := e.path, view, exit := exitId, result, stage := c.frame.stage }
  let c' : Context := { c with frame, splicing := e.path :: c.splicing, flatten }
  let outerLen := environment.length
  let mut env' := environment
  for pa in pas do env' ← bindIn view env' pa.name pa.binding
  let exitK : Env → Option Binding → L (List VarId) := fun e2 v => do
    if let some b := v then checkBinding c b result s!"the value `{".".intercalate e.path}` returns"
    translateDecls c (← bindResult c (Env.restore e2 outerLen) d v) rest k
  let exit : Exit := { id := exitId, result := result, runtime := false, splice := true, k := exitK }
  let k' : Cont :=
    { resultTys := k.resultTys, tailOk := false, exits := exit :: k.exits,
      fall := fun _ _ => lfail "WF-Term" "a function body ends with compiler.return, not compiler.block_result" }
  translateDecls c' env' body k'

/-- **[TF-Construct] Calling an aggregate type builds a value of it**, from one value per field in order (one, for its first field, for a union).
It is known at compile time when every field is. -/
partial def construct (c : Context) (environment : Env) (d : Decl) (ty : STy) (arguments : List Path) (rest : List Decl)
    (k : Cont) : L (List VarId) := do
  let fieldTys ← match ty with
    | .agg i => pure ((← aggFields c i).map (·.2))
    | .array t n => pure (List.replicate n t)
    | _ => lfail "TF-Construct" s!"a {ty} cannot be called"
  let isUnion ← match ty with
    | .agg i => pure ((← aggModifiers c).contains (i, "compiler.types.union"))
    | _ => pure false
  let want := if isUnion then fieldTys.take 1 else fieldTys
  unless arguments.length == want.length do
    lfail "TF-Construct" s!"constructing a {ty} takes {want.length} values, not {arguments.length}"
  let bs ← arguments.mapM (needBinding c environment)
  for (b, t) in bs.zip want do checkBinding c b t "a field value"
  if bs.all (· matches .comptime ..) && c.frame.stage != .interpreted then
    let values := bs.filterMap fun | .comptime v _ => some v | _ => none
    return ← translateDecls c (← bindResult c environment d (some (.comptime (.agg values) ty))) rest k
  let values ← bs.mapM (runtimeOperand c · "a field value")
  let v ← emitValue .aggMake (← erase ty) values [] (← erase ty)
  translateDecls c (← bindResult c environment d (some (.value v ty))) rest k

-- ### Entities and attributes

/-- The program as entities: every file's lines, `std`'s source among them, and what was attached to them or built since (`[E-Declaration]`). -/
partial def world : L Entities.Writing := do
  let s ← get
  if let some w := s.entities then return w
  let w := ((s.files.forM fun f => discard <| Entities.writeFile f.root f.surface f.program : Entities.Write Unit).run {}).2
  set { s with entities := some w, written := w.store.made }
  return w

partial def write {α : Type} (k : Entities.Write α) : L α := do
  let (a, w) := k.run (← world)
  modify fun s => { s with entities := some w }
  pure a

/-- The path of a declaration that has one. -/
partial def placeOf (e : Ecrs.Entity) : L (Option FullPath) := return ((← world).places.find? (·.1 == e)).map (·.2)

/-- **[AT-Type] A type is one entity**, so two types are the same when their entities are equal.
A declared aggregate is its declaration.
Any other type is an entity that says what it was made from, as the lines of a program would: `path` is the name of a scalar, `value` and `argument` are the call of a type former, and `signature` and `parameter` are a function type. -/
partial def typeEntity (t : STy) : L Ecrs.Entity := do
  if let .agg i := t then
    if let .declared path := (← get).aggs[i]!.key then
      if let some (e, _) := (← world).places.find? (·.2 == path) then return e
  if let some (e, _) := (← get).typeEntities.find? (·.2 == t) then return e
  let e ← write Entities.make
  modify fun s => { s with typeEntities := s.typeEntities.push (e, t) }
  let part (component : String) (payload : List Ecrs.Field) : L Unit := write do
    let p ← Entities.make
    Entities.put p "parent" [.entity e]
    Entities.put p component payload
  let former (name : String) (arguments : List Ecrs.Entity) : L Unit := do
    write (do Entities.put e "value" [.integer 3, .entity (← Entities.shared "path" name)])
    for a in arguments do part "argument" [.entity a]
  match t with
  | .pointer t => former "compiler.types.pointer" [← typeEntity t]
  | .array t n => former "compiler.types.array" [← typeEntity t, ← write (Entities.shared "constant" (toString n))]
  | .fnptr ps r => former "compiler.types.function_pointer" [← typeEntity (.function ps r)]
  | .function ps r =>
    let result ← typeEntity r
    write (Entities.put e "signature" [.entity result, .entity 0])
    for p in ps do part "parameter" [.integer 0, .entity (← typeEntity p), .entity 0]
  | t => write (Entities.put e "path" [Entities.textOf t.render])
  pure e

/-- The type an entity is, if it is one (`[AT-Type]`). -/
partial def entityType? (c : Context) (e : Ecrs.Entity) : L (Option STy) := do
  if let some (_, t) := (← get).typeEntities.find? (·.1 == e) then return some t
  let some place ← placeOf e | return none
  let some entry := c.table.find? place | return none
  unless entry.declaration.ty.isMarker "type" do return none
  match ← entryBinding c entry with
  | some (.type t) => pure (some t)
  | _ => pure none

/-- **[AT-Derived] Two attributes are worked out, not attached.**

- `type_of` is the type of a declaration that has a path and is written with one, of a parameter of such a function, or, for a signature, the type of its result.
  Nothing has one while its type is generic, and neither has a line of a body, whose types depend on how the body is used.
- `type_layout` is the size, alignment and stride of a type, in bits. -/
partial def derived (c : Context) (component : String) (e : Ecrs.Entity) : L (Option (List Ecrs.Field)) := do
  let store := (← world).store
  let r : Entities.Reading := { store, children := {} }
  if component == "type_layout" then
    let some t ← entityType? c e | return none
    if t.alwaysComptime then return none
    let layout ← lift ((← snapshot c).layout (← erase t))
    return some [.integer layout.size, .integer layout.memAlign, .integer layout.stride]
  -- The declaration the type is written in, and what is written.
  let written : Option (Ecrs.Entity × Ecrs.Entity) := match r.get? e "signature", r.get? e "parameter", r.get? e "declared_type" with
    | some [.entity result, .entity declaration], _, _ => some (declaration, result)
    | _, some [_, .entity type, _], _ => match r.get? e "parent" with
      | some [.entity signature] => match r.get? signature "signature" with
        | some [_, .entity declaration] => some (declaration, type)
        | _ => none
      | _ => none
    | _, _, some [.entity type] => some (e, type)
    | _, _, _ => none
  let some (declaration, type) := written | return none
  if declaration == 0 then return some [.entity type]
  let some place ← placeOf declaration | return none
  if type == 0 then return some [.entity (← typeEntity (if (r.get? e "signature").isSome then .void else .type))]
  let r := (← get).reading store
  let .ok type := r.type type Entities.nestingLimit | return none
  let s ← get
  -- A generic type is none, not an error.
  match (elabType (ctxAt c place.dropLast) [] type).run s with
  | .ok (t, s) => set s; pure (some [.entity (← typeEntity t)])
  | .error _ => pure none

/-- The component an aggregate type is, registered when it is first used.
**[AT-Library] A library's attribute is an aggregate type it declares**, whose fields are `compiler.entity`, `std.u8`, `std.u32`, `std.i32`, `std.u64` or `std.byte_pointer`, a string that ends with a zero.
The core's own (`[AT-Core]`) are declared in `std/standard.doir` as members of `compiler.attributes`. -/
partial def componentOf (c : Context) (t : STy) : L Ecrs.Component := do
  let .agg i := t | lfail "AT-Library" s!"an attribute is an aggregate type, not {t}"
  let .declared path := (← get).aggs[i]!.key | lfail "AT-Library" "an attribute is a declared type, not an array"
  let core := standardRoot ++ ["compiler", "attributes"]
  let name := if path.dropLast == core then path.getLast! else ".".intercalate path
  if let some component := (← world).store.schema.named? name then return component
  let fields ← (← aggFields c i).mapM fun (n, t) => match attributeKind t with
    | some kind => pure (n, kind)
    | none => lfail "AT-Library" s!"the field `{n}` of the attribute `{name}` is a {t}, which the store does not hold"
  let some (id, store) := (← world).store.register name fields | lfail "AT-Library" s!"there is already a component `{name}`"
  modify fun s => { s with entities := s.entities.map ({ · with store }) }
  return { id, name, fields }

/-- What an entity has for a component, attached or derived. -/
partial def attribute? (c : Context) (component : Ecrs.Component) (e : Ecrs.Entity) : L (Option (List Ecrs.Field)) := do
  let store := (← world).store
  if e == 0 || e > store.made then lfail "AT-Get" "compiler.entities.none has no attributes"
  if let some payload := (← attachedBy component).lookup e <|> store.get? component.id e then return some payload
  if derivedAttributes.contains component.name then derived c component.name e else pure none

/-- **[AT-Set] What may be written, and by whom.**

- An entity that was made and not yet declared (`[IR-Build]`) is its maker's to write.
- A declaration takes attributes only from the `_` lines of its own file, which run before any function is translated, so a finished file never changes (`[M-Freeze]`) and what a function's body reads does not depend on which body is translated first.
- What a declaration was written as (`[E-Declaration]`), and what is derived, is never changed. -/
partial def checkWrite (component : Ecrs.Component) (e : Ecrs.Entity) : L Unit := do
  let s ← get
  let w ← world
  if e == 0 || e > w.store.made then lfail "AT-Set" "compiler.entities.none has no attributes"
  if let some owner := s.queries.find? (·.owned.contains component.id) then
    lfail "Q-Library" s!"`{component.name}` is attached only by the query `{".".intercalate owner.path}`"
  if s.answering.isSome then lfail "Q-Library" s!"a query attaches only what it owns, and it does not own `{component.name}`"
  if derivedAttributes.contains component.name then lfail "AT-Set" s!"`{component.name}` is worked out, not attached"
  unless ← isFinished e do return
  let some root ← fileRoot w e w.store.made | lfail "AT-Set" s!"`{component.name}` is attached to a type or a name, which no file owns"
  if Entities.structural.contains component.name then
    lfail "AT-Set" s!"`{component.name}` says how a declaration was written, so a finished one keeps it"
  unless root == s.home do lfail "M-Freeze" s!"`{component.name}` is attached to a declaration of {fileName root}, which only that file may change"
  unless s.inLine do lfail "AT-Set" s!"`{component.name}` is attached by a function's body; a `_` line of the file attaches it"
where
  /-- The file an entity is in. -/
  fileRoot (w : Entities.Writing) (e : Ecrs.Entity) : Nat → L (Option FullPath)
    | 0 => pure none
    | fuel + 1 => do
      match w.store.get? (Entities.coreId "parent") e with
      | some [.entity parent] => fileRoot w parent fuel
      | _ => pure (((← get).files.find? fun f => w.places.any (· == (e, f.root))).map (·.root))

/-- Whether an entity is part of the program: written in it, declared, or a type.
Any other is still being built (`[IR-Build]`). -/
partial def isFinished (e : Ecrs.Entity) : L Bool := do
  let s ← get
  if e ≤ s.written || s.typeEntities.any (·.1 == e) || (← placeOf e).isSome then return true
  match (← world).store.get? (Entities.coreId "parent") e with
  | some [.entity parent] =>
    -- A draft names the namespace it is for as its parent, and is no part of it yet.
    if (← isNamespaceEntity parent) then return false else isFinished parent
  | _ => pure false

/-- Whether an entity is a namespace or a file, which declarations are built into. -/
partial def isNamespaceEntity (e : Ecrs.Entity) : L Bool := do
  let some place ← placeOf e | return false
  return place == fileOf place || ((← get).table.find? place).any Table.isNamespace

/-- **[IR-Build] Building is writing.**

`compiler.entities.create()` makes an entity, which its maker gives the attributes of a declaration and of its parts (`[E-Declaration]`), and `compiler.entities.declare(e)` adds the declaration `e` to the namespace or file that is its `parent`.
From then on the program means what it would if the declaration were written there, by the same rules, and it is finished: `[AT-Set]` protects it.

- Where a written line has a path, a built one may refer to an entity: a type, a declaration of any file, whether or not it is exported, a parameter, or another line of the same body.
  What a frontend has resolved is not looked up again, so its scoping is its own.
  A path is still looked up from where it is, and a line that is referred to by entity has no name to find by a path.
- Lines are in the order their entities were made (`[EC-Order]`).
- A declaration is built only into the file whose code asked for it (`[M-Freeze]`).
- A `_` line may build declarations with names, which every function then sees.
  Any code but a query may build one without a name, which only its entity refers to: a function called through `compiler.functions.of(e)`, or a type through `compiler.types.of(e)`. -/
partial def declare (e : Ecrs.Entity) : L Unit := do
  if ← isFinished e then lfail "IR-Build" s!"{← describeEntity e} is declared already"
  let store := (← world).store
  let some [.entity parent] := store.get? (Entities.coreId "parent") e | lfail "IR-Build" "a declaration has a `parent`, the namespace it is in"
  unless ← isNamespaceEntity parent do lfail "IR-Build" "a declaration is built into a namespace or a file"
  let some scope ← placeOf parent | lfail "IR-Build" "unreachable"
  let s ← get
  unless fileOf scope == s.home do lfail "M-Freeze" s!"a declaration is built into {fileName scope}, which only that file may add to"
  if (store.get? (Entities.coreId "name") e).isSome && !s.inLine then
    lfail "IR-Build" s!"{← describeEntity e} is built by a function's body, so it may not have a name that others could find or miss"
  place (Entities.Reading.of store) scope e
  let .mk visibility name type value ← lift ((← get).reading store |>.declaration e Entities.nestingLimit)
  lift (checkBlocks [.mk visibility name type value])
  let exported := (s.table.find? scope).any (·.exported)
  let table ← lift (s.table.add scope [.mk visibility name type value] false exported)
  modify fun s => { s with table }
where
  /-- Give a declaration its path, and those in it if it is a namespace or a type theirs. -/
  place (r : Entities.Reading) (scope : FullPath) (e : Ecrs.Entity) : L Unit := do
    let path := scope ++ [(r.text? e "name").getD (builtName e)]
    write (modify fun w => { w with places := w.places.push (e, path) })
    if let some [.entity type] := r.get? e "declared_type" then
      if [some "namespace", some "type"].contains (r.text? type "path") then
        for (inner, _) in r.inside e "declared_type" do place r path inner

/-- A `language` block's language and text: a constant whose type is a member of `compiler.languages` (`[I-Language]`). -/
partial def languageBlock? (d : Decl) : Option (Name × List UInt8) :=
  match d with
  | .mk _ "_" (.path ⟨["compiler", "languages", language]⟩) (some (.constant (.string text))) => some (language, text)
  | _ => none

/-- **[I-Language] A frontend is a function that builds declarations.**

`_ := compiler.languages.add("name", f)` makes `f`, a `(source: std.byte_pointer, target: compiler.entity) -> void`, the frontend of a language.

- `language "name" """…"""`, or with the text in braces that balance, is a line of a file or a namespace, and runs `f` with the text and that namespace, where the declarations the text stands for are built (`[IR-Build]`).
  It is another way to write the constant `_ : compiler.languages.name = """…"""`.
- Importing a file whose suffix is no DOIR one (`[X-Suffix]`), `geometry.name`, imports a file with that one line, so the declarations others are to see are built with `export` in their `flags`.
- It is one of the file's `_` lines, so it runs after those of the files imported before it, and after the ones above it.
  A name belongs to one frontend in a build.

The text has no other meaning than what `f` builds, so a language needs no semantics of its own here. -/
partial def readLanguage (c : Context) (e : Entry) (language : Name) (text : List UInt8) : L Unit := do
  let s ← get
  let some f := s.languages.lookup language | lfail "I-Language" s!"nothing reads the language `{language}`; `compiler.languages.add` names its frontend, in a file imported before this line"
  let some (target, _) := (← world).places.find? (·.2 == e.scope) | lfail "I-Language" "a `language` block is a line of a file or a namespace"
  let some (parameters, _) ← plainSignature? c f | lfail "I-Language" "unreachable"
  modify fun s => { s with home := fileOf e.path, inLine := true }
  discard <| foldCall c f (parameters.map fun (n, t) => (n, .runtime t)) [.global (← internString text) 0, .int 32 target] .void
  modify fun s => { s with home := s.home, inLine := false, answers := [] }

/-- A field as compile-time code sees it, and back. -/
partial def ofField (kind : Ecrs.FieldKind) : Ecrs.Field → L CVal
  | .entity e => pure (.int 32 e)
  | .integer i =>
    let width := match kind with | .u8 => 8 | .u64 => 64 | _ => 32
    pure (.int width (BitVec.ofInt width i).toNat)
  | .bytes bs => return .global (← internString bs) 0
  | .entities _ => lfail "AT-Library" "a list of entities is read one at a time"

partial def toField (kind : Ecrs.FieldKind) (v : CVal) : L Ecrs.Field := do
  match kind, v with
  | .entity, .int _ e => pure (.entity e)
  | .i32, .int _ b => pure (.integer (BitVec.ofNat 32 b).toInt)
  | _, .int _ b => pure (.integer b)
  | _, .global g o => pure (.bytes (((← get).strings[g]!.drop o).takeWhile (· != 0)))
  | _, .null => pure (.bytes [])
  | _, _ => lfail "AT-Set" "an attribute holds integers, entities and strings"

/-- **[C-Service] What compile-time code asks of the compiler.**
Each is a function of `compiler`, which a namespace-level line or a run of the interpreter calls with known values; `name` ends with the number of the component a type argument names.

| Function | What it does |
| --- | --- |
| `compiler.attributes.has(e, T)` | 1 when `e` has the attribute `T` |
| `compiler.attributes.get(e, T)` | the attribute, a `T`; **[AT-Get]** one that is not there is an error |
| `compiler.attributes.set(e, value)` | attach `value`, whose type is the attribute, in place of any before it (`[AT-Set]`) |
| `compiler.attributes.remove(e, T)` | take it away |
| `compiler.attributes.count(T)`, `count(T, e)` | how many entities have it, or how many of those whose `parent` is `e` |
| `compiler.attributes.at(T, i)`, `at(T, i, e)` | the `i`-th of them, in the order they were made (`[EC-Order]`) |
| `compiler.entities.create()`, `declare(e)` | build a declaration (`[IR-Build]`) |
| `compiler.entities.this_file()` | the file whose code asked for the running function, where a library builds |
| `compiler.diagnostics.report(e, message)` | **[DG-Report]** reject the program, saying where `e` is; a message may start with its rule, `[Rule] …` |

An entity is a number inside the interpreter and exists nowhere else (`[C-Type]`), so none of these has a runtime form. -/
partial def service (c : Context) (name : String) (arguments : List CVal) : L (Option CVal) := do
  let (function, number) := match name.splitOn " " with | [f, n] => (f, n.toNat!) | _ => (name, 0)
  let component := ((← world).store.schema.component? number).getD default
  let holders (inside : List CVal) : L (List Ecrs.Entity) := do
    if derivedAttributes.contains component.name then lfail "AT-Derived" s!"`{component.name}` is worked out for the entity that is asked, so there is no list of its holders"
    let store := (← world).store
    let parent := Entities.coreId "parent"
    let all := ((← attachedBy component).map (·.1)).mergeSort.eraseDups ++ store.holders component.id
    pure (match inside with
      | .int _ e :: _ => all.filter fun h => store.get? parent h == some [.entity e]
      | _ => all)
  match function, arguments with
  | "compiler.attributes.has", [.int _ e] => return some (.int 1 (if (← attribute? c component e).isSome then 1 else 0))
  | "compiler.attributes.get", [.int _ e] =>
    let some payload ← attribute? c component e | lfail "AT-Get" s!"{← describeEntity e} has no `{component.name}`"
    return some (.agg (← (component.fields.zip payload).mapM fun ((_, kind), field) => ofField kind field))
  | "compiler.queries.ask", _ => ask c number arguments
  | "compiler.entities.this_file", _ =>
    let home := (← get).home
    return ((← world).places.find? (·.2 == home)).map fun (e, _) => .int 32 e
  | "compiler.entities.create", _ | "compiler.entities.declare", _ =>
    if (← get).answering.isSome then lfail "Q-Library" "a query builds nothing"
    let [.int _ e] := arguments | return some (.int 32 (← write Entities.make))
    declare e
    return none
  | "compiler.attributes.set", [.int _ e, .agg values] =>
    let payload ← (component.fields.zip values).mapM fun ((_, kind), v) => toField kind v
    if let some a := (← get).answering then
      if (← get).queries[a.query]!.owned.contains component.id then
        modify fun s => { s with answering := some { a with attached := ((component.id, e), payload) :: a.attached } }
        return none
    checkWrite component e
    if let ("parent", [.entity parent]) := (component.name, payload) then
      if (← isFinished parent) && !(← isNamespaceEntity parent) then
        lfail "AT-Set" s!"{← describeEntity parent} is finished, so nothing is added to it"
    let some store := (← world).store.set component.id e payload | lfail "AT-Set" s!"`{component.name}` holds an entity that was never made"
    modify fun s => { s with entities := s.entities.map ({ · with store }) }
    return none
  | "compiler.attributes.remove", [.int _ e] =>
    checkWrite component e
    modify fun s => { s with entities := s.entities.map fun w => { w with store := w.store.remove component.id e } }
    return none
  | "compiler.attributes.count", inside => return some (.int 32 (← holders inside).length)
  | "compiler.attributes.at", .int _ i :: inside =>
    let some e := (← holders inside)[i]? | lfail "AT-Get" s!"there are not {i + 1} entities with `{component.name}` there"
    return some (.int 32 e)
  | "compiler.diagnostics.report", [.int _ e, message] =>
    let .bytes text ← toField .bytes message | lfail "DG-Report" "a message is a string"
    let diagnostic := tagged ((String.fromUTF8? ⟨text.toArray⟩).getD "")
    lfail (if diagnostic.rule == "X-Lower" then "DG-Report" else diagnostic.rule) s!"{← describeEntity e}: {diagnostic.message}"
  | _, _ => lfail "C-Service" s!"`{function}` is not given what it takes"

/-- What queries attached of a component, as the running code sees it: a query sees its own, and other code sees what the queries it asked attached. -/
partial def attachedBy (component : Ecrs.Component) : L (List (Ecrs.Entity × List Ecrs.Field)) := do
  let s ← get
  let some owner := s.queries.findIdx? (·.owned.contains component.id) | return []
  let answers := match s.answering with | some a => if a.query == owner then [a] else s.answers | none => s.answers
  let answers := answers.filter (·.query == owner)
  if answers.isEmpty then
    lfail "Q-Library" s!"`{component.name}` is there once the query `{".".intercalate s.queries[owner]!.path}` is asked, which this code has not done"
  return answers.flatMap fun a => a.attached.filterMap fun ((id, e), payload) => if id == component.id then some (e, payload) else none

/-- **[Q-Library] A query answers as if it were computed when asked.**

`_ := compiler.queries.add(f, T, …)`, in the file that defines `f`, makes `f` a query, which owns the attributes `T, …`; it is called like any other function.

- Its arguments and its result are entities and plain values, and what it reads is what the store holds when it is asked.
- It attaches only the attributes it owns, to any entity, and it builds nothing.
- An attribute has at most one owner.
  Code sees what the queries it has asked itself attached, and reading an owned attribute without asking its query is an error, since the answer would depend on what else had run.
- What it reports is part of its answer.
- **[Q-Cycle]** A query that needs its own answer is an error.

An engine may keep answers and recompute only those whose reads changed, and these rules make that impossible to notice; here every asking computes. -/
partial def ask (c : Context) (query : Nat) (arguments : List CVal) : L (Option CVal) := do
  let saved ← get
  let path := saved.queries[query]!.path
  if saved.asking.contains (query, arguments) then lfail "Q-Cycle" s!"the query `{".".intercalate path}` needs its own answer"
  let some e := c.table.find? path | lfail "Q-Library" "unreachable"
  let some (parameters, result) ← plainSignature? c e | lfail "Q-Library" "unreachable"
  set { saved with asking := (query, arguments) :: saved.asking, answering := some { query, arguments }, answers := [], inLine := false }
  let answer ← foldCall c e (parameters.map fun (n, t) => (n, .runtime t)) arguments result
  let attached := (← get).answering
  modify fun s => { s with asking := saved.asking, answering := saved.answering, inLine := saved.inLine,
                           answers := attached.toList ++ saved.answers.filter fun a => (a.query, a.arguments) != (query, arguments) }
  pure (match answer with | some (.comptime v _) => some v | _ => none)

/-- **[C-Hook] A function may choose what a call of it means.**

The attribute `call_hook` of a function names another, `(call: compiler.entity) -> compiler.entity`, which runs whenever the first is called and gives the function to call instead, with the same arguments.
That call then goes through the ordinary rules, so a hook can choose a call but never make a wrong one legal, and the hook of the function it chose does not run.
On an aggregate type, the hook says what calling a value of the type means, and the value is passed first.

The call is an entity made for the hook to read: its `value` has the kind of a call and what is called, its `type_of` is the type the destination names, if it names one, and each `argument` in it has a `type_of`, and holds the entity of a function or a type that is passed.
A hook that finds nothing to call reports why; giving `compiler.entities.none` is an error too. -/
partial def chosen (c : Context) (environment : Env) (callee : FullPath) (arguments : List Path) (wanted : Option STy) : L (Option Entry) := do
  let some w := (← get).entities | return none
  let some (called, _) := w.places.find? (·.2 == callee) | return none
  let some [.entity hook] := w.store.get? (Entities.coreId "call_hook") called | return none
  let name := ".".intercalate callee
  let some e := (← placeOf hook).bind c.table.find? | lfail "C-Hook" s!"the call hook of `{name}` is not a function"
  let some ([(parameter, .entity)], .entity) ← plainSignature? c e
    | lfail "C-Hook" s!"the call hook of `{name}` takes the call, a compiler.entity, and gives one"
  let call ← write Entities.make
  let typed (e : Ecrs.Entity) (t : Option STy) : L Unit := do
    if let some t := t then
      let type ← typeEntity t
      write (Entities.put e "type_of" [.entity type])
  write (Entities.put call "value" [.integer 3, .entity called])
  typed call wanted
  for p in arguments do
    let b ← needBinding c environment p
    let passed ← match b with | .func _ | .type _ => entityOf c environment p | _ => pure 0
    let a ← write do
      let a ← Entities.make
      Entities.put a "parent" [.entity call]
      Entities.put a "argument" [.entity passed]
      pure a
    typed a (bindingType b)
  let some (.comptime (.int _ answer) _) ← foldCall c e [(parameter, .runtime .entity)] [.int 32 call] .entity
    | lfail "C-Hook" "unreachable"
  let table := (← get).table
  match (← placeOf answer).bind table.find? with
  | some e => if table.isFunction e then return some e else lfail "C-Hook" s!"the call hook of `{name}` chose `{".".intercalate e.path}`, which is not a function"
  | none => lfail "C-Hook" s!"the call hook of `{name}` chose nothing to call"

/-- How messages name an entity. -/
partial def describeEntity (e : Ecrs.Entity) : L String := do
  match (← placeOf e).bind (·.getLast?), ({ store := (← world).store, children := {} } : Entities.Reading).text? e "name" with
  | some n, _ | none, some n => pure s!"`{n}`"
  | _, _ =>
    match (← world).store.get? (Entities.coreId "value") e with
    | some [.integer 3, .entity callee] => if (← placeOf callee).isSome then pure s!"a call of {← describeEntity callee}" else pure s!"entity {e}"
    | _ => pure s!"entity {e}"

/-- Translate a call of `[C-Service]`: answered here when everything it is given is known, and asked by the interpreter when it runs. -/
partial def translateService (c : Context) (environment : Env) (fname : String) (arguments : List Path) : L (Option Binding) := do
  let arg (i : Nat) (want : STy) : L (Binding × STy) := do
    let some p := arguments[i]? | lfail "WF-Type" s!"`{fname}` takes more arguments"
    let b ← needBinding c environment p
    checkBinding c b want s!"an argument of `{fname}`"
    pure (b, want)
  let typeArg (i : Nat) : L STy := do
    let some p := arguments[i]? | lfail "WF-Type" s!"`{fname}` takes a type"
    elabType c environment (.path p)
  let inside (i : Nat) : L (List (Binding × STy)) := do if arguments.length > i then pure [← arg i .entity] else pure []
  let (component, given, result) ← match fname with
    | "compiler.attributes.has" => pure (some (← typeArg 1), [← arg 0 .entity], STy.u1)
    | "compiler.attributes.get" => let t ← typeArg 1; pure (some t, [← arg 0 .entity], t)
    | "compiler.attributes.set" =>
      let value ← needBinding c environment (arguments.getD 1 ⟨["_"]⟩)
      let some t := bindingType value | lfail "WF-Type" s!"`{fname}` takes a value"
      pure (some t, [← arg 0 .entity, (value, t)], .void)
    | "compiler.attributes.remove" => pure (some (← typeArg 1), [← arg 0 .entity], .void)
    | "compiler.attributes.count" => pure (some (← typeArg 0), ← inside 1, .u32)
    | "compiler.attributes.at" => pure (some (← typeArg 0), (← arg 1 .u32) :: (← inside 2), .entity)
    | "compiler.entities.create" | "compiler.entities.this_file" => pure (none, [], .entity)
    | "compiler.entities.declare" => pure (none, [← arg 0 .entity], .void)
    | "compiler.diagnostics.report" => pure (none, [← arg 0 .entity, ← arg 1 (.pointer .u8)], .void)
    | _ => lfail "C-Service" s!"`{fname}` is no service"
  let written := given.length + if component.isSome && fname != "compiler.attributes.set" then 1 else 0
  if arguments.length > written then lfail "WF-Type" s!"`{fname}` takes {written} arguments"
  callService c fname (← match component with | some t => (·.id) <$> componentOf c t | none => pure 0) given result

/-- Call the service `fname`, about the component or query `number`. -/
partial def callService (c : Context) (fname : String) (number : Nat) (operands : List (Binding × STy)) (result : STy) : L (Option Binding) := do
  let name := s!"{fname} {number}"
  if c.frame.stage != .interpreted then
    let known := operands.filterMap fun | (.comptime v _, _) => some v | _ => none
    if known.length < operands.length then lfail "C-Type" s!"`{fname}` is asked with a value known only when the program runs"
    return (← service c name known).map (.comptime · result)
  let values ← operands.mapM fun (b, _) => runtimeOperand c b "an argument"
  let v ← callOs name (← operands.mapM fun (_, t) => erase t) (← erase result) values .interpreted
  return v.map (.value · result)

/-- **[E-Of] `compiler.entities.of(x)` is the entity of what `x` names**: a declaration, a namespace, or a type (`[AT-Type]`). -/
partial def entityOf (c : Context) (environment : Env) (p : Path) : L Ecrs.Entity := do
  let isBound := match p.segs with | [n] => (c.envFind environment n).isSome | _ => false
  let place (path : FullPath) : L Ecrs.Entity := do
    let some (e, _) := (← world).places.find? (·.2 == path) | lfail "E-Of" s!"`{p}` is a local declaration, which is reached through the function it is in"
    pure e
  if !isBound then
    if let some e ← lift (c.table.resolveFollow? c.frame.scope p) then
      unless e.declaration.ty.isMarker "type" && !Table.isAggregate e do
        return ← place (if Table.isThisFile e then fileOf e.scope else e.path)
  match ← needBinding c environment p with
  | .type t => typeEntity t
  | .func e => place e.path
  | b => lfail "E-Of" s!"`{p}` is {describe b}, not a declaration"

/-- **[C-Compiles] `compiler.compiles({ … })` is 1 when the block would be accepted where it is written, and 0 when it would not**, a `std.u1` known at compile time.

The block is translated and checked as if it ran there (`[X-Lower]`, `[IR-Verify]`), with the functions it would be the first to use, and then forgotten: it runs only what its translation computes, and nothing it declares, attaches or reports remains.
Its `compiler.return` is checked against the function it is in and leads nowhere. -/
partial def compiles (c : Context) (environment : Env) (body : List Decl) (frame : Frame) (k : Cont) : L Bool := do
  let attempt : L Unit := do
    let before := (← get).functions.size
    let leave (result : STy) (_ : Env) (v : Option Binding) : L (List VarId) := do
      match v with
      | some b => checkBinding c b result "the returned value"
      | none => unless result == .void do lfail "D-Return" s!"a {result} is returned here"
      finish []
    let region ← withRegion environment fun e => translateDecls { c with frame } e body
      { resultTys := [], tailOk := false, exits := k.exits.map fun ex => { ex with splice := true, k := leave ex.result }, fall := fun _ _ => finish [] }
    let mut i := before
    while i < (← get).functions.size do
      if (← get).functions[i]!.body matches .pending then lowerInstance c i
      i := i + 1
    let m ← snapshot c
    lift (checkFunction m m.functions.length { name := "compiler.compiles", params := region.arguments.dropLast.map (·.2), body := some region })
    for (f, index) in m.functions.zipIdx.drop before do lift (checkFunction m index f)
  let s ← get
  match attempt.run s with
  | .ok _ => pure true
  | .error _ => pure false

/-- Run function `i` of `m` as compile-time code (`[C-Interpret]`), answering what it asks the compiler (`[C-Service]`).
A run that starts threads is run by the scheduler, and cannot ask. -/
partial def interpret (c : Context) (m : Module) (i : FuncId) (arguments : List Value) (fuel : Nat := 1000000) : L (Outcome × Memory) := do
  let context : Doir.Context := { m, varTys := (m.functions.map (functionVarTys m)).toArray, host := fun _ _ => none }
  let .ok memory := initialMemory m | lfail "C-Interpret" "the statics have no layout"
  let mut step := Doir.callFunction context fuel i arguments { memory, events := #[], steps := fuel, environment := {}, allocas := [], clock := #[1] }
  let mut ended := none
  while ended.isNone do
    match step with
    | .done (.ok r) s => ended := some (Outcome.returned r, s.memory)
    | .done (.error o) s => ended := some (o, s.memory)
    | .pause s .yield resume => step := resume none s
    | .pause s (.compiler name values) resume =>
      let some known ← values.mapM (ofValue? m s.memory true) <&> (·.mapM id)
        | lfail "C-Service" s!"`{name}` is given a pointer to something that is not a string"
      let answer ← service { c with table := (← get).table } name known
      let (value, memory) ← match answer with
        | some v => do let (v, memory) ← toValue m s.memory v; pure (some v, memory)
        | none => pure (none, s.memory)
      step := resume value { s with memory }
    | .pause .. => ended := some ((Doir.run m i arguments fuel fun _ _ => none).1, memory)
  pure (ended.getD (.outOfFuel, memory))

/-- A value of a run as a constant (`[C-Value]`): a pointer to a string the compiler gave the run becomes a static, and, if `strings`, so does one to a string anywhere.
`none` for any other pointer into the run's own memory. -/
partial def ofValue? (m : Module) (memory : Memory) (strings : Bool) (v : Value) : L (Option CVal) := do
  if let .agg values := v then return (← values.mapM (ofValue? m memory strings)).mapM id |>.map .agg
  if let some cv := CVal.ofValue m v then return some cv
  let .ptr p := v | return none
  let some block := memory.blocks[p.block]? | return none
  unless block.live && p.offset ≥ 0 && (strings || block.kind == .global true) do return none
  let rest := (block.bytes.toList.drop p.offset.toNat).map fun | .byte b => some b | _ => none
  let text := rest.takeWhile (· != some 0)
  if text.length == rest.length || text.contains none then return none
  return some (.global (← internString (text.filterMap id)) 0)

/-- A constant in the memory of a run: a static the run's module does not have is put there. -/
partial def toValue (m : Module) (memory : Memory) (v : CVal) : L (Value × Memory) := do
  match v with
  | .agg fs =>
    let mut memory := memory
    let mut values := #[]
    for f in fs do
      let (v, next) ← toValue m memory f
      memory := next
      values := values.push v
    pure (.agg values.toList, memory)
  | .global g o =>
    if g < m.globals.length then return (v.toValue m, memory)
    let bytes := (← get).strings[g]!
    let (memory, block) := memory.allocate (.global true) bytes.length 1 (bytes.map .byte).toArray
    pure (.ptr ⟨block, o⟩, memory)
  | v => pure (v.toValue m, memory)

-- ### Lines and blocks

/-- **[X-Lower] A block becomes nodes of the region it is in.**

Lines are translated in order.
A constant is known at compile time (`[C-Constant]`); a quoted block is remembered, with where it was written, until a call splices it; a block run in place is spliced at once (`[B-Result]`); a path is another name for a binding (`[A-Bind]`); a call becomes what `[X-Call]` says.
Local types and functions are names of the table (`[X-Local]`).
A block must end with a terminator (`[WF-Term]`), and the terminator decides what the region yields. -/
partial def translateDecls (c : Context) (environment : Env) (ds : List Decl) (k : Cont) : L (List VarId) := do
  match ds with
  | [] =>
    lfail "WF-Term" "a block ends with a terminator: compiler.return, compiler.block_result, a tail call or compiler.unreachable"
  | d :: rest =>
    let form ← lift (ofTagged (d.form fun t => (c.table.fnType? c.frame.scope t).isSome))
    match form, d.value with
    | .constant, some (.constant l) =>
      if d.ty == .deduce then lfail "V-Constant" s!"the constant `{d.name}` needs its type written"
      let ty ← elabType c environment d.ty
      let v ← constOf ty l
      translateDecls c (← c.bind environment d.name (.comptime v ty)) rest k
    | .block, some (.block body) =>
      let fr := scopeAfter c rest
      if d.ty.isMarker "block" then translateDecls c (← c.bind environment d.name (.quoted body fr)) rest k
      else runBlock c environment d body fr rest k
    | .alias, some (.path p) =>
      -- An alias of a namespace is a name of the table (`[A-Res]`).
      let isBound := match p.segs with | [n] => (c.envFind environment n).isSome | _ => false
      if !isBound then
        if let some e ← lift (c.table.resolveFollow? c.frame.scope p) then
          if Table.isNamespace e || Table.isThisFile e then return ← translateDecls c environment rest k
      let b ← resolveValue c environment p
      let environment ← if d.ty.isMarker "alias" then
          match b with
          | some b => c.bind environment d.name b
          | none => pure environment
        else bindResult c environment d b
      translateDecls c environment rest k
    | .call, some (.call f arguments) => translateCall c environment d f arguments rest k
    -- A type computed in a body may name the body's deduced types, so it runs in place.
    | .type, some (.call f arguments) => translateCall c environment d f arguments rest k
    | .type, some (.type te) =>
      translateDecls c (← c.bind environment d.name (.type (← elabType c environment te))) rest k
    | .namespace, _ | .type, _ | .function, _ | .alias, some (.call ..) => translateDecls c environment rest k
    | .valueless, none =>
      if (c.table.fnType? c.frame.scope d.ty).isSome then translateDecls c environment rest k
      else lfail "WF-Val" s!"`{d.name}` is a valueless binding, which is a field or a prototype, not a line of a body"
    | form, _ =>
      lfail "WF-Val" s!"`{d.name}` is a form #{form.number} declaration, which this position does not allow"

/-- **[B-Result] A block run in place** yields the value of its `compiler.block_result` to the declaration it is bound to; its own names end with it (`[B-Scope]`). -/
partial def runBlock (c : Context) (environment : Env) (d : Decl) (body : List Decl) (fr : Frame) (rest : List Decl)
    (k : Cont) : L (List VarId) := do
  let outerLen := environment.length
  translateDecls { c with frame := fr } environment body { k with
    fall := fun e v => do
      translateDecls c (← bindResult c (Env.restore e outerLen) d v) rest k }

/-- Whether running `ds` can leave through an exit: the exits a `compiler.return` or a tail call here, or in a block a call here splices, can take. -/
partial def escapes (c : Context) (environment : Env) (ds : List Decl) (fr : Frame) (fuel : Nat := 64) : List Nat := Id.run do
  if fuel == 0 then return [fr.exit]
  let mut environment := environment
  let mut out : List Nat := []
  for d in ds do
    match d.value with
    | some (.call written writtenArguments) =>
      let (m, f, arguments) := splitTail written writtenArguments
      if m == .tail || toString f == "compiler.return" || toString f == "compiler.halt" then
        out := fr.exit :: out
      for a in arguments do
        if let [n] := a.segs then
          if let some { b := .quoted body bf, .. } := c.envFind environment n then
            out := out ++ escapes { c with frame := bf } environment body bf (fuel - 1)
    | some (.block body) =>
      if d.ty.isMarker "block" then
        environment := { name := d.name, view := c.frame.view, id := 0, b := .quoted body fr } :: environment
      else if !(d.ty.isMarker "namespace" || d.ty.isMarker "type") then
        out := out ++ escapes c environment body fr (fuel - 1)
    | _ => pure ()
  return out.eraseDups

partial def quotedBlock (c : Context) (environment : Env) (p : Path) : L (List Decl × Frame) := do
  if let [n] := p.segs then
    if let some { b := .quoted body fr, .. } := c.envFind environment n then return (body, fr)
  -- A block of a namespace sees that namespace and has no function to return from.
  if let some e ← lift (c.table.resolveFollow? c.frame.scope p) then
    if let (true, some (.block body)) := (e.declaration.ty.isMarker "block", e.declaration.value) then
      return (body, { c.frame with scope := e.path ++ [" value"], view := ← freshId, exit := 0 })
  lfail "B-Inline" s!"`{p}` is not a block binding in scope"

/-- The type a control-flow call yields to its destination; `_ : _ = std.if(…)` is run for its effects. -/
partial def yieldType (c : Context) (environment : Env) (d : Decl) (what : String) : L STy := do
  if d.ty == .deduce then
    if d.name == "_" then return .void
    lfail "D-Return" s!"name the type {what} yields: `{d.name} : T = {what}(…)`"
  elabType c environment d.ty

/-- Hand a block's yield to a region's results: a runtime value (`[C-Term]`). -/
partial def yieldRuntime (c : Context) (t : STy) (v : Option Binding) : L (List VarId) := do
  match v with
  | none =>
    unless t == .void do lfail "D-Return" s!"a block yields nothing where a {t} is expected"
    finish []
  | some b =>
    if t == .void then lfail "D-Return" s!"a block yields {describe b} where nothing is expected"
    checkBinding c b t "the value the block yields"
    finish [← runtimeOperand c b "the value a branch yields"]

/-- **[B-If] Selection is a γ node.**

`r : T = std.if(c, then, else)` runs `then` when `c` is 1 and `else` otherwise, and `r` is the value the branch yields.
Both blocks are always written; one with nothing to do is `{ nothing }`.
When `c` is known at compile time, only the branch it selects is translated at all (`[C-Splice]`).
Otherwise it becomes `gamma c [1] [then, else]`, and the branches yield runtime values.
When neither branch can leave through an exit, the γ's outputs are `r` and the code after the `std.if` follows it.

**[B-Return]** When a branch can leave, the code after the `std.if` is translated into each branch that falls through, so the γ's outputs are what the enclosing region yields: a `compiler.return` in a branch then ends the function, not the branch.
This is the continuation of the `std.if` substituted into its branches, β-reduction again. -/
partial def translateIf (c : Context) (environment : Env) (d : Decl) (arguments : List Path) (rest : List Decl)
    (k : Cont) : L (List VarId) := do
  let [cp, tp, fp] := arguments | lfail "B-If" "std.if takes a condition and two blocks; an else with nothing to do is `{ nothing }`"
  let cond ← needBinding c environment cp
  unless bindingType cond == some .u1 do lfail "B-If" "the condition of std.if is a u1"
  let (tb, tf) ← quotedBlock c environment tp
  let (fb, ff) ← quotedBlock c environment fp
  let t ← yieldType c environment d "std.if"
  if let .comptime (.int _ b) _ := cond then
    let (body, fr) := if b == 1 then (tb, tf) else (fb, ff)
    let outerLen := environment.length
    return ← translateDecls { c with frame := fr } environment body { k with
      fall := fun e v => do
        let e0 := Env.restore e outerLen
        if d.name == "_" && d.ty == .deduce then translateDecls c e0 rest k
        else translateDecls c (← bindResult c e0 d v) rest k }
  let condV ← runtimeOperand c cond "the condition of std.if"
  let esc := escapes c environment tb tf ++ escapes c environment fb ff
  if esc.isEmpty then
    let outTys ← if t == .void then pure [] else pure [← erase t]
    let branch (body : List Decl) (fr : Frame) : Env → L (List VarId) := fun e =>
      translateDecls { c with frame := fr } e body
        { resultTys := outTys, tailOk := false, exits := k.exits,
          fall := fun _ v => yieldRuntime c t v }
    let outputs ← emitGamma environment condV [1] [branch tb tf, branch fb ff] outTys
    let env' ← match outputs.head? with
      | some o => c.bind environment d.name (.value o t)
      | none => pure environment
    translateDecls c env' rest k
  else
    let branch (body : List Decl) (fr : Frame) : Env → L (List VarId) := fun e => do
      let len := e.length
      translateDecls { c with frame := fr } e body { k with
        fall := fun e2 v => do
          let e0 := Env.restore e2 len
          if t != .void then
            match v with
            | some b => checkBinding c b t "the value the branch yields"
            | none => lfail "D-Return" s!"a branch yields nothing where a {t} is expected"
          let e1 ← match v with
            | some b => c.bind e0 d.name b
            | none => pure e0
          translateDecls c e1 rest k }
    let outputs ← emitGamma environment condV [1] [branch tb tf, branch fb ff] k.resultTys
    finish (outputs.take k.resultTys.length)

/-- The runtime value of the binding with id `id`. -/
partial def varOf (e : Env) (id : Nat) : L VarId := do
  match e.find? (·.id == id) with
  | some { b := .value v _, .. } => pure v
  | _ => lfail "B-Loop" "a loop's own binding is missing"

/-- A zero of a graph type: what a region yields on a path that never returns (`compiler.unreachable`), and the value an exit's slot holds before the exit is taken. -/
partial def zeroOf (c : Context) (t : Ty) : L VarId := do
  match t with
  | .float f => emitValue .fconst t [] [0] (.float f)
  | .ptr => emitValue .nullptr .ptr [] [] .ptr
  | .agg i =>
    let fs ← aggFields c i
    let isUnion := (← aggModifiers c).contains (i, "compiler.types.union")
    let fs := if isUnion then fs.take 1 else fs
    let values ← fs.mapM fun (_, ft) => do zeroOf c (← erase ft)
    emitValue .aggMake t values [] t
  | t => emitValue .iconst t [] [0] t

/-- A loop condition: a known one is made a runtime value, since a θ needs one (`[C-Splice]` does not apply to a loop, whose condition is read every iteration). -/
partial def predicate (c : Context) (b : Binding) (what : String) : L VarId := do
  match b with
  | .comptime v t => materialize v t
  | b => runtimeOperand c b what

/-- The loop's exits: inside the θ, leaving through exit `id` sets the loop's exit flag to the exit's number and its slot to the value, and stops the loop; after the θ, a γ on the flag takes the exit or runs the code after the loop (`[B-Return]`). -/
partial def loopExits (c : Context) (k : Cont) (esc : List Nat) (loopLen flagId : Nat)
    (slots : List (Nat × Nat)) : List Exit :=
  esc.filterMap fun id => (k.exit? id).map fun ex =>
    let leave : Env → Option Binding → L (List VarId) := fun e v => do
      let e0 := Env.restore e loopLen
      let code ← emitValue .iconst .u32 [] [esc.idxOf id + 1] .u32
      let mut x : Option Binding := none
      if ex.result != .void then
        let some b := v | lfail "D-Return" s!"this exit returns a {ex.result}, but it is given nothing"
        checkBinding c b ex.result "the returned value"
        x := some (.value (← runtimeOperand c b "the value returned from inside a loop") ex.result)
      let slot := slots.lookup id
      let e1 := e0.map fun it =>
        if it.id == flagId then { it with b := .value code .u32 }
        else if some it.id == slot then
          match x with
          | some b => { it with b := b }
          | none => it
        else it
      let again ← u1const 0
      finish (again :: (Env.vars e1))
    { ex with runtime := true, splice := false, k := leave }

/-- **[B-Loop] Iteration is a θ node.**

`_ : void = std.while(condition, body)` runs `condition`; if it yields 0 the loop is over, otherwise it runs `body` and starts again.
`std.for(init, condition, step, body)` runs `init` once first and `step` after each `body`.
A θ node is a do-while loop, so the θ's region runs `condition` and then a γ: the γ runs the body and yields 1 (go round again), or yields 0.
The loop variables are the runtime values in scope, which a loop cannot rebind: everything that changes from one iteration to the next is in memory.

A loop whose destination is `compiler.types.array(T, n)` collects what its body yields: the body's `compiler.block_result(v)` stores `v` as the next element, and a loop that runs its body other than exactly `n` times traps.
A loop whose body can leave through an exit carries a flag and the value out of the θ (`[B-Return]`).
Moving a binding from before the loop in its body is an error, since the next iteration would read it moved (`[V-Move]`). -/
partial def translateLoop (c : Context) (environment : Env) (d : Decl) (cond body : List Decl × Frame)
    (step : Option (List Decl × Frame)) (rest : List Decl) (k : Cont)
    (heap : Option HeapCollect := none) : L (List VarId) := do
  let (cb, cf) := cond
  let (bb, bf) := body
  let t ← yieldType c environment d "the loop"
  let env0Len := environment.length
  let mut environment := environment
  -- The array's buffer and count live in memory, allocated before the loop.
  let mut collect : Option (STy × Nat × Nat × Nat) := none
  match t, heap with
  | _, some _ => pure ()
  | .void, none => pure ()
  | .array et n, none =>
    let arrTy ← erase t
    let buf ← emitValue .alloca arrTy [] [0] .ptr
    let cnt ← emitValue .alloca .u64 [] [0] .ptr
    discard <| emitNode .store .u64 [cnt, ← constant .u64 0] [0]
    let (e1, bufId) ← hide environment " buffer" (.value buf (.pointer t))
    let (e2, cntId) ← hide e1 " count" (.value cnt (.pointer .u64))
    environment := e2
    collect := some (et, n, bufId, cntId)
  | other, none => lfail "B-Loop" s!"a loop yields void or an array, not {other}; std.collect_while and std.collect_for yield a fat pointer"
  let esc := (escapes c environment cb cf ++ escapes c environment bb bf ++
    (step.map fun (sb, sf) => escapes c environment sb sf).getD []).eraseDups.filter (k.exit? · |>.isSome)
  -- The exit flag and the exit slots, under names no identifier can spell.
  let mut flagId := 0
  let mut slots : List (Nat × Nat) := []
  if !esc.isEmpty then
    let (e1, flag) ← hide environment " exit" (.value (← constant .u32 0) .u32)
    environment := e1
    flagId := flag
    for id in esc do
      if let some ex := k.exit? id then
        if ex.result != .void then
          let (e1, slot) ← hide environment " exit value" (.value (← zeroOf c (← erase ex.result)) ex.result)
          environment := e1
          slots := (id, slot) :: slots
  let loopLen := environment.length
  let exitsIn := loopExits c k esc loopLen flagId slots
  let inner (rt : List Ty) (fall : Env → Option Binding → L (List VarId)) : Cont :=
    { resultTys := rt, tailOk := false, fall := fall,
      exits := exitsIn ++ k.exits.filter (fun ex => !esc.contains ex.id) }
  let movedBefore := (← get).moved
  let moveStart := (← get).nextId
  let outputs ← emitTheta environment fun eB => do
    let rt := Ty.u1 :: (← (Env.vars eB).mapM tyOf)
    let again (e : Env) : L (List VarId) := do
      let one ← u1const 1
      finish (one :: Env.vars (Env.restore e loopLen))
    let afterBody : Env → Option Binding → L (List VarId) := fun e v => do
      let e3 := Env.restore e loopLen
      match heap with
      | some h =>
        let some yv := v | lfail "B-Collect" "the body of a collecting loop yields its next element"
        checkBinding c yv h.et "the element the body yields"
        storeHeapElement e3 h (← runtimeOperand c yv "the element the body yields")
      | none =>
        match collect with
        | some (et, n, bufId, cntId) =>
          let some yv := v | lfail "B-Loop" "the body of a loop that builds an array yields its next element"
          checkBinding c yv et "the element the body yields"
          storeElement e3 et n bufId cntId (← runtimeOperand c yv "the element the body yields")
        | none =>
          if v.isSome then lfail "B-Loop" "the body of a loop whose destination is void yields nothing"
      match step with
      | none => again e3
      | some (sb, sf) => translateDecls { c with frame := sf } e3 sb (inner rt fun e _ => again e)
    let afterCond : Env → Option Binding → L (List VarId) := fun e v => do
      let some cv := v | lfail "B-Loop" "the condition block yields a u1"
      unless bindingType cv == some .u1 do lfail "B-Loop" "the condition block yields a u1"
      let e0 := Env.restore e loopLen
      let p ← predicate c cv "the loop condition"
      let stop : Env → L (List VarId) := fun eg => do
        let stopped ← u1const 0
        finish (stopped :: (Env.vars eg))
      let run : Env → L (List VarId) := fun eg =>
        translateDecls { c with frame := bf } eg bb (inner rt afterBody)
      finish (← emitGamma e0 p [1] [run, stop] rt)
    let runCond : Env → L (List VarId) := fun e => translateDecls { c with frame := cf } e cb (inner rt afterCond)
    match heap with
    | none => runCond eB
    | some h =>
      -- [B-Collect] A refused allocation ends the loop before the condition runs again.
      let live ← nullTest .ne (← emitValue .load .ptr [← varOf eB h.cell] [0] .ptr)
      let stop : Env → L (List VarId) := fun eg => do
        let ended ← u1const 0
        finish (ended :: Env.vars eg)
      finish (← emitGamma eB live [1] [runCond, stop] rt)
  -- [V-Move] nothing from before the loop may be moved inside it.
  for id in (← get).moved do
    if !movedBefore.contains id && id < moveStart then
      lfail "V-Move" "a binding from before the loop is moved inside it, so the next iteration would read it moved"
  modify fun s => { s with moved := movedBefore }
  let envAfter := Env.replaceVars environment outputs
  let finishLoop : Env → L (List VarId) := fun e => do
    let e0 := Env.restore e env0Len
    if let some h := heap then
      let r ← finishHeap e h
      return ← translateDecls c (← bindResult c e0 d (some (.value r t))) rest k
    match collect with
    | none => translateDecls c (← bindResult c e0 d none) rest k
    | some (_, n, bufId, cntId) =>
      let buf ← varOf e bufId
      let cnt ← varOf e cntId
      let ok ← emitValue .eq .u64 [← emitValue .load .u64 [cnt] [0] .u64, ← constant .u64 n] [] .u1
      discard <| emitGamma e ok [1] [fun _ => finish [], fun _ => do
        discard <| emitNode .trap .void []
        finish []] []
      let arrTy ← erase t
      let v ← emitValue .load arrTy [buf] [0] arrTy
      translateDecls c (← bindResult c e0 d (some (.value v t))) rest k
  if esc.isEmpty then return ← finishLoop envAfter
  let flag ← varOf envAfter flagId
  let leave := esc.map fun id => fun (e : Env) => do
    let some ex := k.exit? id | lfail "B-Return" "a loop's exit is missing"
    let v := (slots.lookup id).bind fun sid => (e.find? (·.id == sid)).map (·.b)
    ex.k (Env.restore e env0Len) v
  let after ← emitGamma envAfter flag ((List.range esc.length).map fun i => ((i + 1 : Nat) : Int))
    (leave ++ [finishLoop]) k.resultTys
  finish (after.take k.resultTys.length)

/-- An element type's stride and alignment in bits, and the bytes of the header a fat pointer keeps before element 0: the count, a `u64`, padded to the element's alignment. -/
partial def collectLayout (c : Context) (et : STy) : L (Nat × Nat × Nat) := do
  let m ← snapshot c
  let l ← lift (m.layout (← erase et))
  let header := max 8 (l.memAlign / 8)
  pure (l.stride, max 64 l.memAlign, header)

/-- **[B-Collect] A loop that collects into the heap.**

`r : compiler.types.pointer(T) = std.collect_while(condition, body)`, and `std.collect_for(init, condition, step, body)`, run like `std.while` and `std.for` (`[B-Loop]`), and each value the body yields is appended to a buffer on the heap (`[OS-Heap]`).
`r` is a fat pointer: it points at element 0, the element count is the `u64` just before it (`std.fat_pointers.size(r)`), and `std.fat_pointers.free(r)` gives the buffer back.

The buffer starts with room for four elements and doubles when full.
Three stack cells hold its state: the buffer pointer, the capacity, and the count.
The buffer pointer is *tagged*: its lowest bit, which alignment leaves 0, is the loop's **finished flag**.
The line defers a release for the rest of its block (`[B-Defer]`) that frees the buffer when the flag is 0.
So a loop left early — by `compiler.return` from its body, or any exit — frees what it collected, and a loop that ran to the end sets the flag and hands the buffer to `r`, which owns it from then on.

A refused allocation fails fast: the buffer is freed, the cell is set to null, the loop ends before its condition runs again, and `r` is null.
An empty loop yields a buffer with no elements, not null, so null always means the heap refused. -/
partial def startCollect (c : Context) (environment : Env) (d : Decl) (fname : String) : L (Env × HeapCollect) := do
  let t ← yieldType c environment d fname
  let .pointer et := t
    | lfail "B-Collect" s!"`{fname}` yields a fat pointer: write its destination as compiler.types.pointer(T)"
  let (stride, align, header) ← collectLayout c et
  let cell ← emitValue .alloca .ptr [] [0] .ptr
  let cap ← emitValue .alloca .u64 [] [0] .ptr
  let cnt ← emitValue .alloca .u64 [] [0] .ptr
  let base ← heapReallocate (← emitValue .nullptr .ptr [] [] .ptr) (← constant .u64 (header * 8 + 4 * stride)) (← constant .u64 align)
  discard <| emitNode .store .ptr [cell, base] [0]
  discard <| emitNode .store .u64 [cap, ← constant .u64 4] [0]
  discard <| emitNode .store .u64 [cnt, ← constant .u64 0] [0]
  let (environment, cellId) ← hide environment " buffer" (.value cell (.pointer (.pointer et)))
  let (environment, capId) ← hide environment " capacity" (.value cap (.pointer .u64))
  let (environment, cntId) ← hide environment " count" (.value cnt (.pointer .u64))
  pure (environment, { et, ety := ← erase et, strideBits := stride, alignBits := align, headerBytes := header,
                       cell := cellId, cap := capId, cnt := cntId })

/-- The deferred release of `[B-Collect]`: free the buffer unless the finished flag is set. -/
partial def releaseCollect (h : HeapCollect) (e : Env) (next : Env → L (List VarId)) : L (List VarId) := do
  let tagged ← emitValue .load .ptr [← varOf e h.cell] [0] .ptr
  let bits ← emitValue .ptrToInt .u64 [tagged] [] .u64
  let flag ← emitValue .and .u64 [bits, ← constant .u64 1] [] .u64
  let unfinished ← emitValue .eq .u64 [flag, ← constant .u64 0] [] .u1
  let (e1, pId) ← hide e " buffer pointer" (.value tagged (.pointer h.et))
  discard <| emitGamma e1 unfinished [1] [fun eb => do heapFree (← varOf eb pId); finish [], fun _ => finish []] []
  next e

/-- Store `x` at index `i` of the elements starting `headerBytes` past `base`, and make the count at `countCell` `i + 1`. -/
partial def putElement (ety : Ty) (headerBytes : Nat) (base i x countCell : VarId) : L (List VarId) := do
  let elements ← if headerBytes == 0 then pure base else emitValue .ptrAdd .ptr [base, ← constant .i64 headerBytes] [] .ptr
  discard <| emitNode .store ety [← emitValue .elemPtr ety [elements, i] [] .ptr, x] [0]
  discard <| emitNode .store .u64 [countCell, ← emitValue .add .u64 [i, ← constant .u64 1] [] .u64] [0]
  finish []

/-- Append an element to a `[B-Collect]` buffer, growing it when full. -/
partial def storeHeapElement (e : Env) (h : HeapCollect) (x : VarId) : L Unit := do
  let base ← emitValue .load .ptr [← varOf e h.cell] [0] .ptr
  let cap ← emitValue .load .u64 [← varOf e h.cap] [0] .u64
  let n ← emitValue .load .u64 [← varOf e h.cnt] [0] .u64
  let full ← emitValue .eq .u64 [n, cap] [] .u1
  let (e1, baseId) ← hide e " base" (.value base (.pointer h.et))
  let (e1, capId) ← hide e1 " old capacity" (.value cap STy.u64)
  let grow : Env → L (List VarId) := fun eb => do
    let newCap ← emitValue .mul .u64 [← varOf eb capId, ← constant .u64 2] [] .u64
    let body ← emitValue .mul .u64 [newCap, ← constant .u64 h.strideBits] [] .u64
    let bits ← emitValue .add .u64 [body, ← constant .u64 (h.headerBytes * 8)] [] .u64
    let nb ← heapReallocate (← varOf eb baseId) bits (← constant .u64 h.alignBits)
    discard <| emitNode .store .ptr [← varOf eb h.cell, nb] [0]
    discard <| emitNode .store .u64 [← varOf eb h.cap, newCap] [0]
    discard <| emitGamma eb (← nullTest .eq nb) [1]
      [fun er => do heapFree (← varOf er baseId); finish [], fun _ => finish []] []
    finish []
  discard <| emitGamma e1 full [1] [grow, fun _ => finish []] []
  let now ← emitValue .load .ptr [← varOf e h.cell] [0] .ptr
  let live ← nullTest .ne now
  let (e2, nowId) ← hide e " base" (.value now (.pointer h.et))
  let (e2, indexId) ← hide e2 " index" (.value n STy.u64)
  let (e2, elementId) ← hide e2 " element" (.value x h.et)
  let put : Env → L (List VarId) := fun eb => do
    putElement h.ety h.headerBytes (← varOf eb nowId) (← varOf eb indexId) (← varOf eb elementId) (← varOf eb h.cnt)
  discard <| emitGamma e2 live [1] [put, fun _ => finish []] []

/-- End a `[B-Collect]` loop: null if the heap refused, else write the count, set the finished flag, and give the pointer to element 0. -/
partial def finishHeap (e : Env) (h : HeapCollect) : L VarId := do
  let base ← emitValue .load .ptr [← varOf e h.cell] [0] .ptr
  let refused ← nullTest .eq base
  let (e1, baseId) ← hide e " base" (.value base (.pointer h.et))
  let done : Env → L (List VarId) := fun eb => do
    let b ← varOf eb baseId
    let elements ← emitValue .ptrAdd .ptr [b, ← constant .i64 h.headerBytes] [] .ptr
    let countAt ← emitValue .ptrAdd .ptr [elements, ← constant .i64 (-8)] [] .ptr
    discard <| emitNode .store .u64 [countAt, ← emitValue .load .u64 [← varOf eb h.cnt] [0] .u64] [0]
    discard <| emitNode .store .ptr [← varOf eb h.cell, ← emitValue .ptrAdd .ptr [b, ← constant .i64 1] [] .ptr] [0]
    finish [elements]
  let outputs ← emitGamma e1 refused [1] [fun _ => do finish [← emitValue .nullptr .ptr [] [] .ptr], done] [.ptr]
  let some r := outputs.head? | lfail "B-Collect" "the γ yields the pointer"
  pure r

/-- Store a loop's next element, trapping if there are already `n` (`[B-Loop]`). -/
partial def storeElement (environment : Env) (et : STy) (n bufId cntId : Nat) (x : VarId) : L Unit := do
  let index ← emitValue .load .u64 [← varOf environment cntId] [0] .u64
  let ok ← emitValue .lt .u64 [index, ← constant .u64 n] [] .u1
  let (e1, indexId) ← hide environment " index" (.value index .u64)
  let (e2, elementId) ← hide e1 " element" (.value x et)
  let ety ← erase et
  let put : Env → L (List VarId) := fun e => do
    putElement ety 0 (← varOf e bufId) (← varOf e indexId) (← varOf e elementId) (← varOf e cntId)
  discard <| emitGamma e2 ok [1] [put, fun _ => do discard <| emitNode .trap .void []; finish []] []

-- ### `std`

/-- Dispatch a call that is not to a binding or a declaration of the program. -/
partial def translateCall (c : Context) (environment : Env) (d : Decl) (written : Path)
    (writtenArguments : List Path) (rest : List Decl) (k : Cont) : L (List VarId) := do
  let c := { c with table := (← get).table }
  let (m, f, arguments) := splitTail written writtenArguments
  let fname := toString f
  let terminator := m == .tail ||
    ["compiler.return", "compiler.block_result", "compiler.unreachable", "compiler.halt"].contains fname
  if terminator && !rest.isEmpty then
    lfail "WF-Term" s!"nothing may follow the terminator `{fname}` in its block"
  if let [n] := f.segs then
    if let some it := c.envFind environment n then
      checkLive it
      return ← callBinding c environment d m f it.b arguments rest k
  match ← lift (c.table.resolveFollow? c.frame.scope f) with
  | some e =>
    match ← entryBinding c e with
    | some b => callBinding c environment d m f b arguments rest k
    | none => lfail "IR-Call" s!"`{f}` is not a function"
  | none => translateStd c environment d m fname arguments rest k

/-- A call through a binding: a function, a type (a constructor), or a function pointer (an indirect call, `[FP-Call]`). -/
partial def callBinding (c : Context) (environment : Env) (d : Decl) (m : CallModifier) (callee : Path) (b : Binding)
    (arguments : List Path) (rest : List Decl) (k : Cont) : L (List VarId) := do
  match b with
  | .func e => callFunction c environment d m e arguments rest k
  | .type t => construct c environment d t arguments rest k
  | .value _ (.fnptr ps r) | .comptime _ (.fnptr ps r) =>
    if c.frame.stage == .comptime then lfail "C-Call" "an indirect call is computed when the program runs"
    let fp ← runtimeOperand c b "the function pointer"
    let bs ← arguments.mapM (needBinding c environment)
    unless bs.length == ps.length do lfail "FP-Call" s!"the function pointer takes {ps.length} arguments"
    for (b, t) in bs.zip ps do checkBinding c b t "an argument of an indirect call"
    let values ← bs.mapM (runtimeOperand c · "an argument of an indirect call")
    emitCall c environment d m "the function pointer" .callIndirect .tailCallIndirect (← erase r) (fp :: values) [] r rest k
  | b =>
    if let some (.agg i) := bindingType b then
      if let .declared path := (← get).aggs[i]!.key then
        let wanted ← if d.ty == .deduce then pure none else some <$> elabType c environment d.ty
        if let some e ← chosen c environment path (callee :: arguments) wanted then
          return ← callFunction c environment d m e (callee :: arguments) rest k (hooked := true)
    lfail "IR-Call" s!"{describe b} cannot be called"

/-- **[STD-Prim]**, the control-flow functions, the type formers and modifiers, and the compile-time functions of `std`. -/
partial def translateStd (c : Context) (environment : Env) (d : Decl) (m : CallModifier) (fname : String)
    (arguments : List Path) (rest : List Decl) (k : Cont) : L (List VarId) := do
  let continueWith (v : Option Binding) : L (List VarId) := do
    translateDecls c (← bindResult c environment d v) rest k
  let declared : L STy := if d.ty == .deduce then lfail "D-Deduce" s!"name the type `{fname}` yields" else elabType c environment d.ty
  let arg (i : Nat) : L Binding := do
    match arguments[i]? with
    | some p => needBinding c environment p
    | none => lfail "WF-Type" s!"`{fname}` takes more arguments"
  let typeArg (i : Nat) : L STy := do
    match arguments[i]? with
    | some p => elabType c environment (.path p)
    | none => lfail "WF-Type" s!"`{fname}` takes a type"
  let runsLater : L Unit := do
    if c.frame.stage == .comptime then lfail "C-Call" s!"`{fname}` runs when the program runs, but this line must be known at compile time"
  if m == .tail then lfail "B-Tail" s!"`{fname}` is not a function of the program, so it cannot be a tail call"
  let whileLoop (environment : Env) (k : Cont) (heap : Option HeapCollect) : L (List VarId) := do
    let [cp, bp] := arguments | lfail "B-Loop" s!"`{fname}` takes a condition block and a body block"
    translateLoop c environment d (← quotedBlock c environment cp) (← quotedBlock c environment bp) none rest k heap
  let forLoop (environment : Env) (k : Cont) (heap : Option HeapCollect) : L (List VarId) := do
    let [ip, cp, sp, bp] := arguments | lfail "B-Loop" s!"`{fname}` takes init, condition, step and body blocks"
    let (ib, ifr) ← quotedBlock c environment ip
    let cond ← quotedBlock c environment cp
    let step ← quotedBlock c environment sp
    let body ← quotedBlock c environment bp
    let len := environment.length
    -- [B-Loop] init runs once, in place, for its effects; its names end with it.
    let afterInit : Env → Option Binding → L (List VarId) := fun e v => do
      if v.isSome then lfail "B-Loop" "the init block yields nothing"
      translateLoop c (Env.restore e len) d cond body (some step) rest k heap
    translateDecls { c with frame := ifr } environment ib { k with fall := afterInit }
  match fname with
  | "std.if" => translateIf c environment d arguments rest k
  | "std.while" => whileLoop environment k none
  | "std.for" => forLoop environment k none
  | "std.collect_while" | "std.collect_for" =>
    let (environment, h) ← startCollect c environment d fname
    let k := deferCont k (releaseCollect h)
    if fname == "std.collect_while" then whileLoop environment k (some h) else forLoop environment k (some h)
  | "std.defer" =>
    let [bp] := arguments | lfail "B-Defer" "std.defer takes one block"
    let (body, fr) ← quotedBlock c environment bp
    let release (e : Env) (next : Env → L (List VarId)) : L (List VarId) := do
      let len := e.length
      translateDecls { c with frame := fr } e body
        { resultTys := [], tailOk := false, exits := [],
          fall := fun e2 v2 => do
            if v2.isSome then lfail "B-Defer" "a deferred block yields nothing"
            next (Env.restore e2 len) }
    translateDecls c (← bindResult c environment d none) rest (deferCont k release)
  | "std.fat_pointers.size" =>
    let p ← arg 0
    let some (.pointer _) := bindingType p | lfail "WF-Type" "std.fat_pointers.size takes a fat pointer"
    let at8 ← emitValue .ptrAdd .ptr [← runtimeOperand c p "the fat pointer", ← constant .i64 (-8)] [] .ptr
    continueWith (some (.value (← emitValue .load .u64 [at8] [0] .u64) STy.u64))
  | "std.fat_pointers.free" =>
    let p ← arg 0
    let some (.pointer et) := bindingType p | lfail "WF-Type" "std.fat_pointers.free takes a fat pointer"
    let (_, _, header) ← collectLayout c et
    heapFree (← emitValue .ptrAdd .ptr [← runtimeOperand c p "the fat pointer", ← constant .i64 (-(header : Int))] [] .ptr)
    continueWith none
  | "compiler.run_block" =>
    let [bp] := arguments | lfail "B-Result" "compiler.run_block takes one block"
    let (body, fr) ← quotedBlock c environment bp
    runBlock c environment d body fr rest k
  | "compiler.return" =>
    let v ← match arguments with
      | [] => pure none
      | [vp] => resolveValue c environment vp
      | _ => lfail "B-Return" "compiler.return takes one value"
    let some ex := k.exit? c.frame.exit
      | lfail "B-Return" "compiler.return is used where there is no function to return from"
    ex.k environment v
  | "compiler.halt" =>
    let some ex := k.exit? c.frame.exit
      | lfail "L-Entry" "compiler.halt ends a script's root"
    unless c.frame.scope.head? == some "%root" do
      lfail "L-Entry" "compiler.halt ends a script's root, not a function"
    ex.k environment none
  | "compiler.block_result" =>
    let [vp] := arguments | lfail "B-Result" "compiler.block_result takes one value"
    k.fall environment (← resolveValue c environment vp)
  | "compiler.unreachable" =>
    discard <| emitNode .trap .void []
    finish (← k.resultTys.mapM fun t =>
      if t matches .agg _ then lfail "WF-Term" "compiler.unreachable where an aggregate is yielded" else zeroOf c t)
  -- Type formers and modifiers.
  | "compiler.types.pointer" => continueWith (some (.type (.pointer (← typeArg 0))))
  | "compiler.types.function_pointer" =>
    match ← typeArg 0 with
    | .function ps r => continueWith (some (.type (.fnptr ps r)))
    | t => lfail "FP-Type" s!"compiler.types.function_pointer takes a function type, not {t}"
  | "compiler.types.array" =>
    let t ← typeArg 0
    match ← arg 1 with
    | .comptime (.int _ n) _ => continueWith (some (.type (.array t n)))
    | _ => lfail "C-Valid" "the length of compiler.types.array is known at compile time"
  | "compiler.types.packed" | "compiler.types.union" | "compiler.stages.never_comptime" | "compiler.stages.always_comptime"
  | "compiler.calls.always_inline" =>
    -- [M-Flag] Applied to the type where it is declared; the line hands the type back.
    continueWith (some (← arg 0))
  | "compiler.types.is_same_type" =>
    let a ← typeArg 0
    let b ← typeArg 1
    continueWith (some (.comptime (.int 1 (if a == b then 1 else 0)) .u1))
  | "compiler.diagnostics.assert" =>
    -- [DG-Assert] A known condition is checked at compile time; a runtime one traps.
    match ← arg 0 with
    | .comptime (.int _ b) _ =>
      if b == 1 then continueWith none
      else lfail "DG-Assert" s!"assertion failed: {← messageText (← arg 1)}"
    | .value cv _ =>
      let e ← bindIn 0 environment " assert" (.value cv .u1)
      let _ ← emitGamma e cv [1] [fun _ => finish [], fun _ => do discard <| emitNode .trap .void []; finish []] []
      continueWith none
    | _ => lfail "DG-Assert" "compiler.diagnostics.assert takes a u1"
  | "compiler.attributes.has" | "compiler.attributes.get" | "compiler.attributes.set" | "compiler.attributes.remove"
  | "compiler.attributes.count" | "compiler.attributes.at" | "compiler.diagnostics.report"
  | "compiler.entities.create" | "compiler.entities.declare" | "compiler.entities.this_file" =>
    continueWith (← translateService c environment fname arguments)
  | "compiler.queries.add" =>
    let fp :: owned := arguments | lfail "Q-Library" "compiler.queries.add takes a function and the attributes it owns"
    let .func e ← needBinding c environment fp | lfail "Q-Library" s!"`{fp}` is not a function"
    let s ← get
    unless s.inLine && fileOf e.path == s.home do lfail "Q-Library" s!"a `_` line of the file that defines `{fp}` makes it a query"
    if (← plainSignature? c e).isNone then lfail "Q-Library" s!"`{fp}` is not a query: its parameters and result are entities and plain values"
    let owned ← owned.mapM fun p => do componentOf c (← elabType c environment (.path p))
    if let some taken := owned.find? fun component => s.queries.any (·.owned.contains component.id) then
      lfail "Q-Library" s!"`{taken.name}` already has a query that owns it"
    modify fun s => { s with queries := s.queries.push { path := e.path, owned := owned.map (·.id) } }
    continueWith none
  | "compiler.entities.of" =>
    let [p] := arguments | lfail "E-Of" "compiler.entities.of takes the name of a declaration"
    continueWith (some (.comptime (.int 32 (← entityOf c environment p)) .entity))
  | "compiler.functions.of" =>
    -- [IR-Build] The function an entity is, for a line that calls it or takes its address.
    let .comptime (.int _ e) .entity ← arg 0 | lfail "C-Comptime" "compiler.functions.of takes an entity known at compile time"
    let some f := (← placeOf e).bind (← get).table.find? | lfail "IR-Build" s!"{← describeEntity e} is not declared"
    unless c.table.isFunction f do lfail "IR-Build" s!"{← describeEntity e} is not a function"
    continueWith (some (.func f))
  | "compiler.languages.add" =>
    let language ← messageText (← arg 0)
    let .func f ← arg 1 | lfail "I-Language" "compiler.languages.add takes a language's name and its frontend"
    let some ([(_, .pointer (.int 8 false)), (_, .entity)], .void) ← plainSignature? c f
      | lfail "I-Language" s!"the frontend of `{language}` takes the text, a std.byte_pointer, and the namespace it is in, a compiler.entity, and gives nothing"
    unless (← get).inLine do lfail "I-Language" "a `_` line names a language's frontend"
    if ((← get).languages.lookup language).isSome then lfail "I-Language" s!"`{language}` has two frontends"
    modify fun s => { s with languages := (language, f) :: s.languages }
    continueWith none
  | "compiler.types.of" =>
    -- [AT-Type] The type an entity is, for a line that needs a type.
    let .comptime (.int _ e) .entity ← arg 0 | lfail "C-Comptime" "compiler.types.of takes an entity known at compile time"
    let some t ← entityType? c e | lfail "AT-Type" s!"{← describeEntity e} is not a type"
    continueWith (some (.type t))
  | "compiler.compiles" =>
    let [bp] := arguments | lfail "C-Compiles" "compiler.compiles takes one block"
    let (body, frame) ← quotedBlock c environment bp
    continueWith (some (.comptime (.int 1 (if ← compiles c environment body frame k then 1 else 0)) .u1))
  | "compiler.meta.set_location" =>
    -- [X-Location] A source location is an attribute: it changes nothing the program does.
    for i in [0:arguments.length] do
      unless isFoldable (← arg i) do lfail "X-Location" "compiler.meta.set_location takes values known at compile time"
    continueWith none
  | "compiler.import" => lfail "I-Import" "`compiler.import` fills a namespace, `name : namespace = compiler.import(path)`"
  | "compiler.paste" => lfail "I-Paste" "`compiler.paste` writes a file's declarations into a namespace, so it is not a line of a function"
  | "compiler.this_file" => lfail "I-ThisFile" "`compiler.this_file()` is named by an alias, `here : alias = compiler.this_file()`"
  | "compiler.calls.tail" => lfail "B-Tail" "`compiler.calls.tail` takes the function it calls, then that function's arguments"
  | "compiler.calls.inline" | "compiler.calls.flatten" =>
    let fp :: rest' := arguments | lfail "C-Inline" s!"`{fname}` takes a function and its arguments"
    match ← needBinding c environment fp with
    | .func e => callFunction c environment d m e rest' rest k (forceInline := true) (flatten := fname == "compiler.calls.flatten")
    | b => lfail "C-Inline" s!"`{fname}` splices a function, not {describe b}"
  | "compiler.stages.is_comptime_evaluation" =>
    continueWith (some (.comptime (.int 1 (if c.frame.stage == .runtime then 0 else 1)) .u1))
  | "compiler.stages.comptime_to_runtime" =>
    let b ← arg 0
    match c.frame.stage, b with
    | .interpreted, .value .. => continueWith (some b)
    | .interpreted, .comptime v t => continueWith (some (.value (← materialize v t) t))
    | .runtime, .comptime v t =>
      if ← isCompileTime c t then lfail "C-ToRuntime" s!"a {t} has no runtime form"
      continueWith (some (.value (← materialize v t) t))
    | .runtime, .value .. => lfail "C-ToRuntime" "compiler.stages.comptime_to_runtime takes a value known at compile time; this one is already a runtime value"
    | .comptime, _ => lfail "C-Call" "compiler.stages.comptime_to_runtime runs when the program runs, so it cannot be part of a namespace-level line"
    | _, b => lfail "C-ToRuntime" s!"compiler.stages.comptime_to_runtime takes a value, not {describe b}"
  | "compiler.stages.comptime_to_runtime_if_needed" =>
    let b ← arg 0
    match c.frame.stage, b with
    | .runtime, .comptime v t => continueWith (some (.value (← materialize v t) t))
    | _, b => continueWith (some b)
  | "compiler.copy" => continueWith (some (← arg 0))
  | "compiler.move" =>
    let [vp] := arguments | lfail "V-Move" "compiler.move takes one value"
    if let [n] := vp.segs then
      if let some it := c.envFind environment n then
        checkLive it
        modify fun s => { s with moved := it.id :: s.moved }
        return ← continueWith (some it.b)
    continueWith (some (← arg 0))
  | "compiler.packs.count" =>
    let .pack es ← arg 0 | lfail "F-Access" "compiler.packs.count takes a pack"
    continueWith (some (.comptime (.int 64 es.length) .u64))
  | "compiler.packs.type_of" | "compiler.packs.get" =>
    let .pack es ← arg 0 | lfail "F-Access" s!"`{fname}` takes a pack"
    let .comptime (.int _ i) _ ← arg 1 | lfail "F-Access" "a pack's index is known at compile time"
    let some b := es[i]? | lfail "F-Access" s!"the pack has {es.length} elements, so there is no element {i}"
    if fname == "compiler.packs.get" then continueWith (some b)
    else
      let some t := bindingType b | lfail "F-Access" "a function in a pack has no type"
      continueWith (some (.type t))
  | "std.extract_element" | "std.insert_element" =>
    let a ← arg 0
    let some (.array et n) := bindingType a | lfail "TF-Construct" s!"`{fname}` takes an array"
    let ix ← arg 1
    let arrTy ← erase (.array et n)
    let ety ← erase et
    match ix with
    | .comptime (.int _ i) _ =>
      if i ≥ n then lfail "TF-Construct" s!"index {i} is outside an array of {n}"
      if fname == "std.extract_element" then
        if let .comptime (.agg fs) _ := a then return ← continueWith (some (.comptime fs[i]! et))
        let av ← runtimeOperand c a "the array"
        continueWith (some (.value (← emitValue .aggGet arrTy [av] [i] ety) et))
      else
        let nv ← arg 2
        checkBinding c nv et "the new element"
        let av ← runtimeOperand c a "the array"
        let x ← runtimeOperand c nv "the new element"
        continueWith (some (.value (← emitValue .aggSet arrTy [av, x] [i] arrTy) (.array et n)))
    | _ =>
      -- A runtime index goes through memory: the array in a stack slot, `elem_ptr`.
      let av ← runtimeOperand c a "the array"
      let iv ← runtimeOperand c ix "the index"
      let slot ← emitValue .alloca arrTy [] [0] .ptr
      discard <| emitNode .store arrTy [slot, av] [0]
      let p ← emitValue .elemPtr ety [slot, iv] [] .ptr
      if fname == "std.extract_element" then
        continueWith (some (.value (← emitValue .load ety [p] [0] ety) et))
      else
        let nv ← arg 2
        checkBinding c nv et "the new element"
        discard <| emitNode .store ety [p, ← runtimeOperand c nv "the new element"] [0]
        continueWith (some (.value (← emitValue .load arrTy [slot] [0] arrTy) (.array et n)))
  | _ =>
  if machineTierFunctions.contains fname then
    lfail "T-Tier" s!"`{fname}` is machine-tier code; a body that uses labels and jumps is a straight list of lines with no blocks"
  let some prim := Std.prims.lookup fname
    | lfail "I-Extern" s!"`{fname}` is not a function of this program or of the std or compiler core this specification defines"
  match prim with
  | .identity => continueWith (some (← arg 0))
  | .stackAllocate =>
    let t ← typeArg 0
    runsLater
    if c.frame.stage == .runtime && (← isCompileTime c t) then lfail "C-Type" s!"a {t} exists only at compile time, so it has no place in memory when the program runs"
    -- [MEM-Stack] `std.stack.allocate(T, count)` allocates `count` elements, a `std.u64` known when the program runs.
    let count ← match arguments.length with
      | 1 => pure []
      | 2 => do
        let b ← arg 1
        checkBinding c b STy.u64 "the element count of std.stack.allocate"
        pure [← runtimeOperand c b "the element count of std.stack.allocate"]
      | _ => lfail "WF-Type" "std.stack.allocate takes a type and, optionally, a std.u64 element count"
    continueWith (some (.value (← emitValue .alloca (← erase t) count [0] .ptr) (.pointer t)))
  | .functionAddress =>
    let [fp] := arguments | lfail "WF-Type" "std.functions.address takes a function"
    let .func e ← needBinding c environment fp | lfail "IR-Call" s!"`{fp}` is not a function"
    let some (ps, rt) ← monomorphic? c e
      | lfail "C-Specialize" s!"`{fp}` is generic, so it has no one address"
    let functionIndex ← instanceOf c e .runtime (ps.map fun (n, t) => (n, .runtime t)) rt
    continueWith (some (.comptime (.func functionIndex) (.fnptr (ps.map (·.2)) rt)))
  | .extractField =>
    let [vp, fp] := arguments | lfail "WF-Type" "std.extract_field takes a value and a field"
    let (i, kf, ft) ← fieldOf c environment fp
    let v ← needBinding c environment vp
    checkBinding c v (.agg i) "the aggregate"
    if let .comptime (.agg fs) _ := v then return ← continueWith (some (.comptime fs[kf]! ft))
    let x ← runtimeOperand c v "the aggregate"
    continueWith (some (.value (← emitValue .aggGet (.agg i) [x] [kf] (← erase ft)) ft))
  | .insertField =>
    let [vp, fp, np] := arguments | lfail "WF-Type" "std.insert_field takes a value, a field and a new value"
    let (i, kf, ft) ← fieldOf c environment fp
    let v ← needBinding c environment vp
    let nv ← needBinding c environment np
    checkBinding c v (.agg i) "the aggregate"
    checkBinding c nv ft "the new field value"
    match v, nv with
    | .comptime (.agg fs) t, .comptime x _ => continueWith (some (.comptime (.agg (fs.set kf x)) t))
    | _, _ =>
      let a ← runtimeOperand c v "the aggregate"
      let x ← runtimeOperand c nv "the new field value"
      continueWith (some (.value (← emitValue .aggSet (.agg i) [a, x] [kf] (.agg i)) (.agg i)))
  | .fieldPointer =>
    let [pp, fp] := arguments | lfail "WF-Type" "std.types.field_pointer takes a pointer and a field"
    let (i, kf, ft) ← fieldOf c environment fp
    let p ← needBinding c environment pp
    checkBinding c p (.pointer (.agg i)) "the pointer"
    let pv ← runtimeOperand c p "the pointer"
    continueWith (some (.value (← emitValue .fieldPtr (.agg i) [pv] [kf] .ptr) (.pointer ft)))
  | .fence =>
    let [op] := arguments | lfail "WF-Atomic" "std.atomics.fence takes its ordering"
    let o ← orderingArgument c environment fname op
    runsLater
    discard <| emitNode .fence .void [] [o]
    continueWith none
  | .atomic integer float =>
    -- [MEM-Atomic] An atomic operation: the pointer, its operands, then the ordering.
    runsLater
    let some op := arguments.getLast? | lfail "WF-Atomic" s!"`{fname}` takes its ordering last"
    let o ← orderingArgument c environment fname op
    let p :: values ← arguments.dropLast.mapM (needBinding c environment)
      | lfail "WF-Type" s!"`{fname}` takes a pointer first"
    let some (.pointer pt) := bindingType p | lfail "WF-Type" s!"`{fname}` takes a pointer first"
    let operation := match pt, float with
      | .float _, some f => f
      | _, _ => integer
    let ty ← erase pt
    let operandCount := match operation with
      | .atomicLoad => 0 | .atomicCompareExchange => 2 | _ => 1
    if values.length != operandCount then
      lfail "WF-Type" s!"`{fname}` takes a pointer, {operandCount} values and an ordering"
    for v in values do checkBinding c v pt s!"a value of `{fname}`"
    lift (checkAtomic operation ty (.ptr :: values.map fun _ => ty) [o])
    let operands ← (p :: values).mapM (runtimeOperand c · s!"an operand of `{fname}`")
    if operation == .atomicStore then
      discard <| emitNode operation ty operands [o]
      continueWith none
    else continueWith (some (.value (← emitValue operation ty operands [o] ty) pt))
  | .operatingSystem params result =>
    -- [OS-Thread] A function of the operating system layer: a call of its prototype.
    runsLater
    let bs ← arguments.mapM (needBinding c environment)
    if bs.length != params.length then
      lfail "WF-Type" s!"`{fname}` takes {params.length} arguments"
    let mut operands : List VarId := []
    for (b, want) in bs.zip params do
      let some t := bindingType b | lfail "WF-Type" s!"an argument of `{fname}` is {describe b}, where a value is expected"
      unless (← erase t) == want do
        lfail "WF-Type" s!"an argument of `{fname}` has type {t}, which is not {(STy.ofTy want).render}"
      operands := operands ++ [← runtimeOperand c b s!"an argument of `{fname}`"]
    let some v ← callOs fname params result operands
      | lfail "OS-Thread" s!"`{fname}` gives a value"
    let .int w signed := result | lfail "OS-Thread" s!"`{fname}` gives an integer"
    continueWith (some (.value v (STy.ofTy (.int w signed))))
  | prim =>
  let bs ← arguments.mapM (needBinding c environment)
  let types := bs.map bindingType
  let some t0 := types.headD none | lfail "WF-Type" s!"`{fname}` takes values"
  -- [STD-Prim] Reinterpreting a pointer as another pointer type is no node.
  if prim matches .reinterpret then
    if let (some (.pointer _), [b]) := (types.headD none, bs) then
      let dest ← declared
      if let .pointer _ := dest then
        match b with
        | .value v _ => return ← continueWith (some (.value v dest))
        | .comptime v _ => return ← continueWith (some (.comptime v dest))
        | _ => pure ()
  let sameAll (what : String) : L Unit := do
    for t in types do
      unless t == some t0 do lfail "WF-Type" s!"`{fname}` takes {what} of one type"
  let pointee : L STy := match t0 with
    | .pointer t => pure t
    | t => lfail "WF-Type" s!"`{fname}` takes a pointer, not {t}"
  -- The type of the result, and of what a store stores.
  let out ← match prim with
    | .arith .. => sameAll "operands"; pure t0
    | .overflow _ => sameAll "operands"; pure STy.u1
    | .convert | .reinterpret => declared
    | .load _ =>
      let pt ← pointee
      if d.ty != .deduce then
        let dt ← declared
        unless dt == pt do lfail "WF-Type" s!"a load through a pointer to {pt} yields a {pt}, not {dt}"
      pure pt
    | .store _ =>
      let pt ← pointee
      unless types[1]? == some (some pt) do lfail "WF-Type" s!"a store through a pointer to {pt} stores a {pt}"
      pure pt
    | .difference => pure STy.i64
    | .isNull | .logicalNot | .logicalAnd => pure STy.u1
    | _ => pure t0
  let (operation, ty, immediates) ← lift (primitiveOperation fname prim (← erase t0) (← erase out))
  if (t0 == .entity && ![.eq, .ne].contains operation) || (out == .entity && t0 != .entity && !(prim matches .load _ | .store _)) then
    lfail "C-Type" s!"`{fname}` takes numbers; a compiler.entity can only be compared for equality"
  let out := if prim matches .store _ then .void else if [.compare, .floatCompare].contains operation.cls then STy.u1 else out
  -- [C-Call] A pure primitive folds when all its operands are known.
  if foldable operation && c.frame.stage != .interpreted && ty != .ptr && bs.all (· matches .comptime ..) then
    let values := bs.filterMap fun | .comptime v _ => some v | _ => none
    let argTys ← (types.filterMap id).mapM erase
    return ← continueWith (← foldPrim c operation ty argTys values immediates out)
  runsLater
  let operandVars ← bs.mapM (runtimeOperand c · s!"an operand of `{fname}`")
  let operandVars ← if prim matches .isNull then
      pure (operandVars ++ [← emitValue .nullptr .ptr [] [] .ptr])
    else pure operandVars
  let values := if prim matches .arith _ _ true && ty matches .float _ then operandVars.reverse else operandVars
  if out == .void then
    discard <| emitNode operation ty values immediates
    continueWith none
  else
    let v ← emitValue operation ty values immediates (← erase out)
    continueWith (some (.value v out))

/-- An ordering argument: one of the `std.atomics` orderings, known at compile time (`[STD-Const]`). -/
partial def orderingArgument (c : Context) (environment : Env) (fname : String) (p : Path) : L Int := do
  match ← needBinding c environment p with
  | .comptime (.int _ o) _ =>
    if (orderingOfImmediate o).isSome then pure (o : Int)
    else lfail "WF-Atomic" s!"{o} is not one of the orderings `{fname}` takes"
  | _ => lfail "WF-Atomic" s!"the ordering of `{fname}` is known at compile time: std.atomics.acquire, release, acquire_release or sequentially_consistent"

/-- A pure primitive on known operands, computed by `[IR-Exec]`. -/
partial def foldPrim (c : Context) (operation : Opcode) (ty : Ty) (argTys : List Ty) (values : List CVal) (immediates : List Int)
    (out : STy) : L (Option Binding) := do
  let m ← snapshot c
  let varTys : _root_.Std.HashMap VarId Ty := (argTys.zipIdx.map fun (t, i) => (i, t)).foldl (fun h (i, t) => h.insert i t) {}
  let context : Doir.Context := { m, varTys := #[varTys], host := defaultHost }
  let environment : _root_.Std.HashMap VarId Value := (values.zipIdx.map fun (v, i) => (i, v.toValue m)).foldl (fun h (i, v) => h.insert i v) {}
  let memory : Memory := { blocks := #[], nextAddress := 4096 }
  -- An instruction that takes the state takes it last.
  let environment := environment.insert values.length .state
  let arguments := List.range (values.length + if operation.takesState then 1 else 0)
  match evalInst context 0 environment memory { operation, ty, arguments, immediates } with
  | .ok effect =>
    match effect.value.bind (CVal.ofValue m) with
    | some v => pure (some (.comptime v out))
    | none => lfail "C-Call" s!"`{operation.mnemonic}` gave no value at compile time"
  | .error (.trapped t) => lfail "C-Call" s!"`{operation.mnemonic}` traps ({t.name}) on these values, known at compile time"
  | .error o => lfail "C-Call" s!"`{operation.mnemonic}` cannot be computed at compile time: {o.render}"

/-- A message argument as text, for a compile-time diagnostic. -/
partial def messageText (b : Binding) : L String := do
  match b with
  | .comptime (.global g _) _ =>
    match (← get).strings[g]? with
    | some bs => pure ((String.fromUTF8? ⟨(bs.dropLast).toArray⟩).getD "")
    | none => pure ""
  | _ => pure "(no message)"

/-- The runtime parameters and result of a function that is not generic: every parameter a runtime value of a written type, and the result written (`[C-Specialize]`). -/
partial def monomorphic? (c : Context) (e : Entry) : L (Option (List (Name × STy) × STy)) := do
  let some (ps, rt) ← plainSignature? c e | return none
  if (← isCompileTime c rt) || (← ps.anyM fun (_, t) => isCompileTime c t) then return none
  return some (ps, rt)

/-- The same, where entities are plain values too. -/
partial def plainSignature? (c : Context) (e : Entry) : L (Option (List (Name × STy) × STy)) := do
  let some (ps, r, sc) := c.table.fnType? e.scope e.declaration.ty | return none
  let cAt := ctxAt c sc
  let mut out : Array (Name × STy) := #[]
  for p in ps do
    match p with
    | .typed n (.path q) _ false =>
      let ty ← elabType cAt [] (.path q)
      if ty.alwaysComptime then return none
      out := out.push (n, ty)
    | _ => return none
  let rt ← match r with
    | none => pure STy.void
    | some .deduce => return none
    | some t => elabType cAt [] t
  if rt.alwaysComptime then return none
  return some (out.toList, rt)

/-- **[X-Lower] Lowering a program.**
The files of a build are lowered into one graph, the file the build runs first.
Declared aggregates take positions in the order they are declared.
Every `_` line at namespace level is run for what it checks or attaches (`[AT-Set]`), every namespace-level value is computed (`[C-Call]`), every function that is not generic is lowered, and a script's root becomes its entry, `%root` (`[L-Entry]`).
Generic functions are lowered only as instances a call or an address asks for (`[C-Specialize]`). -/
partial def lowerAll (c : Context) (p : Program) : L Unit := do
  -- `std`'s own source gives a program only what it uses.
  let entriesFrom (first : Nat) : L (List Entry) :=
    return (((← get).table.entries.toList.drop first).filter fun e => fileOf e.path != standardRoot)
  let number (es : List Entry) : L Unit := do
    for e in es do
      if Table.isAggregate e then discard <| aggIndex (.declared e.path) (".".intercalate e.path)
  number (← entriesFrom 0)
  -- `_` lines may attach what the functions read, so they run first (`[AT-Set]`).
  -- Those of the files a program imports run before its own, since those files are finished first (`[I-Import]`).
  let (own, imported) := (c.table.effects.filter (fileOf ·.path != standardRoot)).partition (fileOf ·.path == [])
  for e in imported ++ own do
    match languageBlock? e.declaration with
    | some (language, text) => readLanguage c e language text
    | none => discard <| foldEntry c e
  -- What is built while the rest is translated is translated after it, until nothing is (`[IR-Build]`).
  let mut done := 0
  while done < (← get).table.entries.size do
    let c := { c with table := (← get).table }
    let entries ← entriesFrom done
    number entries
    let (functions, values) := (entries.filter fun e =>
      !(Table.isNamespace e || Table.isThisFile e || Table.isAggregate e)).partition c.table.isFunction
    -- Then the values, since computing one translates the functions asked for so far, and those may read any value.
    for e in values do
      -- A type a function body computes may name the body's deduced types, so it is computed where the body runs, not here.
      let inBody := c.table.entries.any fun f =>
        f.path != e.path && f.path.isPrefixOf e.path && c.table.isFunction f
      unless inBody || e.declaration.ty.isMarker "block" do
        match e.declaration.value with
        | some (.call ..) | some (.constant _) | some (.block _) => discard <| entryBinding c e
        | _ => pure ()
    for e in functions do
      if e.declaration.value.isSome && !(fnFlags c e).contains "compiler.stages.always_comptime" then
        if let some (ps, rt) ← monomorphic? c e then
          discard <| instanceOf c e .runtime (ps.map fun (n, t) => (n, .runtime t)) rt
    if done == 0 && isScript p then
      let root : Entry :=
        { path := ["%root"], declaration := .mk .default "%root" (.function [] none) (some (.block p)), scope := [] }
      discard <| instanceOf c root .runtime [] .void
    done := c.table.entries.size
    drain c

end

mutual
/-- Renumber the functions a region calls or takes the address of. -/
partial def Region.remapFunctions (f : Nat → Nat) : Region → Region
  | .mk a ns r => .mk a (ns.map (Node.remapFunctions f)) r
partial def Node.remapFunctions (f : Nat → Nat) : Node → Node
  | .simple operation ty arguments immediates outputs =>
    if operation == .call || operation == .tailCall || operation == .funcAddr then
      .simple operation ty arguments (immediates.map fun i => ((f i.toNat : Nat) : Int)) outputs
    else .simple operation ty arguments immediates outputs
  | .gamma p cs instruction bs outputs => .gamma p cs instruction (bs.map (Region.remapFunctions f)) outputs
  | .theta instruction b outputs => .theta instruction (Region.remapFunctions f b) outputs
end

/-- The module without the instances only the compile-time interpreter runs (`[C-Interpret]`): no runtime function calls one. -/
def pruneComptime (m : Module) (keep : List Bool) : Module :=
  let kept := (m.functions.zip keep).zipIdx.filterMap fun ((_, k), i) => if k then some i else none
  let index (i : Nat) : Nat := (kept.idxOf? i).getD i
  let functions := (m.functions.zip keep).filterMap fun (f, k) =>
    if k then some { f with body := f.body.map (Region.remapFunctions index) } else none
  { m with functions := functions }

/-- A program's graph, with the functions whose bodies are machine-tier code: their position in the module, their declaration, and the table their names resolve in. -/
structure Lowered where
  module : Module
  table : Table
  machine : List (Nat × Entry)
  /-- The function of the module each declaration that is not generic became. -/
  instances : List (FullPath × FuncId)

/-- **[X-Lower]** The graph of a build, the file it runs first, verified (`[IR-Verify]`).
A machine-tier function is a function of the module without a body here; `10_Machine` gives it its code. -/
def lowerBuild (files : List SourceFile) : Check Lowered := do
  let some main := files.head? | fail "X-Lower" "a build has a file"
  for file in files do checkBlocks file.program
  let t ← buildTable files
  let c : Context :=
    { table := t,
      frame := { scope := [], view := 0, exit := 0, result := .void, stage := .comptime } }
  let (m, s) ← (do lowerAll c main.program; snapshot { c with table := (← get).table } : L Module).run { files, table := t }
  let t := s.table
  let keep := s.functions.toList.map (·.stage != .interpreted)
  let m := pruneComptime m keep
  verifyModule m
  let kept := (s.functions.toList.zip keep).filter (·.2) |>.map (·.1)
  let machine := kept.zipIdx.filterMap fun (f, i) => if f.body matches .machine then some (i, f.entry) else none
  -- A prototype several files declare is one function (`[I-Symbol]`).
  let functionOf (e : Entry) : Option FuncId := kept.findIdx? fun f => f.suffix.isEmpty &&
    (f.entry.path == e.path || (f.body matches .proto) && !(e.declaration.value matches some (.block _)) && f.name == e.symbol)
  let instances := t.entries.toList.filterMap fun e => (functionOf e).map (e.path, ·)
  pure { module := m, table := t, machine, instances }

end Doir.Lower
