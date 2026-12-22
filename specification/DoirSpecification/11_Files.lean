import DoirSpecification.«00_Philosophy»
import DoirSpecification.«03_Surface»
import DoirSpecification.«10_Machine»
import DoirSpecification.«12_Codec»
import DoirSpecification.«14_Entities»

/-!
# Files

A program may be several files.
This module says which files a build reads and how each becomes part of the program: an import (`[I-Import]`) names what another, finished file exports, and a paste (`[I-Paste]`) writes a file's declarations where the line is.
It gives `05_Lower` the files with every paste written out and every import naming its file; how names cross from one to another is decided there (`[I-Export]`, `[R-Open]`, `[I-Merge]`, `[I-Default]`, `[I-ThisFile]`, `[M-Freeze]`).

`std` has source of its own, which every build has below it (`[STD-Source]`).
The last section states the end goal: what a program means, over the files it is written in, and what it is for a compiler to keep that meaning.
-/

namespace Doir.Files
open Doir Doir.Syntax Doir.Lower Doir.Machine

/-! ## Paths -/

/-- **[I-Path] A path names one file.**
The path of an import or a paste is a name bound to a string literal, or an alias of one, in the blocks around the line, so every file of a build is known before anything is evaluated.

- It is relative to the folder of the file the line is written in, unless it starts with `/`.
- `.` and `..` are worked out in the text, so two spellings of one file, `a.doir` and `lib/../a.doir`, are one file.
- Its suffix says how it is read (`[X-Suffix]`).
- A file that does not exist is an error at the line that names it. -/
def resolvePath (file path : String) : String :=
  let folder := if path.startsWith "/" then [] else (file.splitOn "/").dropLast
  let segments := (folder ++ path.splitOn "/").foldl (init := []) fun kept segment =>
    match segment, kept with
    | ".", _ => kept
    | "", _ :: _ => kept
    | "..", last :: rest => if last == ".." || last == "" then segment :: kept else rest
    | _, _ => segment :: kept
  "/".intercalate segments.reverse

#guard resolvePath "main.doir" "lib/../a.doir" == "a.doir"
#guard resolvePath "lib/b.doir" "./c.doir" == "lib/c.doir"
#guard resolvePath "lib/b.doir" "../../c.doir" == "../c.doir"
#guard resolvePath "/work/b.doir" "../c.doir" == "/c.doir"
#guard resolvePath "lib/b.doir" "/c.doir" == "/c.doir"

/-- The string literal `p` names, sought in `scopes`, the innermost first. -/
def literalNamed (scopes : List Program) (p : Path) : (fuel : Nat) → Check String
  | 0 => fail "Q-Cycle" s!"the alias chain through `{p}` is a cycle"
  | fuel + 1 => do
    let first :: rest := p.segs | fail "I-Path" "a file's path is a name"
    let some depth := scopes.findIdx? (·.any (·.name == first))
      | fail "I-Path" s!"`{p}` is not declared here; a file's path is a name bound to a string literal"
    let around := scopes.drop depth
    let values : List Syntax.Value := (around.headD []).filterMap fun d => if d.name == first then d.value else none
    match rest, values with
    | [], [.constant (.string bytes)] =>
      let some path := String.fromUTF8? ⟨bytes.toArray⟩ | fail "I-Path" s!"the path `{p}` is not UTF-8"
      pure path
    | [], [.path q] => literalNamed around q fuel
    | _ :: _, _ =>
      let block := values.flatMap fun | .block ds => ds | _ => []
      unless block.any (·.name == rest.headD "") do fail "I-Path" s!"`{p}` is not declared here"
      literalNamed (block :: around) ⟨rest⟩ fuel
    | _, _ => fail "I-Path" s!"`{p}` is worked out when the program is compiled; a file's path is a name bound to a string literal"

/-! ## Loading -/

/-- What loading a build has done so far: the files it finished, each after those it imports, and the number of the next surface temporary. -/
structure Loading where
  finished : List SourceFile := []
  next : Nat := 0

abbrev Loader (m : Type → Type) := StateT Loading (ExceptT Diag m)

instance {m : Type → Type} [Monad m] {α : Type} : Inhabited (Loader m α) := ⟨throw default⟩

/-- How a build gets a file's bytes, if there is such a file. -/
abbrev Read (m : Type → Type) := String → m (Option ByteArray)

/-- **[BIN-Import] Importing a binary file is importing its source.**
A `.bin.doir` holds the lines of one file (`[E-Declaration]`), those of a surface file after `[S-Desugar]`, so a program means the same whether it names `a.doir`, `a.ir.doir` or the `a.bin.doir` written from it.
That includes what a graph cannot hold: namespaces, exports, constants and generic functions.
The imports and pastes in it are lines like any other, whose paths are relative to it. -/
def writeBinary (program : Program) (surface : Bool) (graph : Module := {}) : ByteArray :=
  encodeFile (Entities.ofProgram surface program) graph

/-- Read a file by its suffix (`[X-Suffix]`), as lines of the eight forms, and whether it is surface DOIR. -/
def readFile {m : Type → Type} [Monad m] (read : Read m) (file : String) (main : Bool) :
    Loader m (Program × Bool) := do
  let some bytes ← (read file : m (Option ByteArray)) | throw { rule := "I-Path", message := s!"there is no file `{file}`" }
  let some kind := SourceKind.ofPath file
    | -- [I-Language] A file of another language is one block of it.
      let language := (file.splitOn ".").getLast!
      return ([.mk .default "_" (.path ⟨["compiler", "languages", language]⟩) (some (.constant (.string bytes.data.toList)))], false)
  let located (message : String) : Diag :=
    let d := tagged message
    if main then d else { d with message := s!"{file}:{d.message}" }
  if kind == .binary then
    let (store, _) ← liftExcept ((decodeFile bytes).mapError located)
    return ← liftExcept (Entities.toProgram file store)
  let some source := String.fromUTF8? bytes | throw { rule := "P-Read", message := s!"`{file}` is not UTF-8" }
  match kind with
  | .surface =>
    let parsed ← liftExcept ((Surface.parseSurface source).mapError located)
    let (program, next) ← liftExcept (Surface.desugarFrom (← get).next parsed)
    modify fun s => { s with next }
    pure (program, true)
  | _ => pure (← liftExcept ((Parse.parseProgram source).mapError located), false)
where
  liftExcept {α : Type} (e : Except Diag α) : Loader m α := match e with | .ok a => pure a | .error d => throw d

/-- **[I-Cycle] Files do not import or paste each other in a circle.**
Each would have to be finished before the other; the error lists the files on the circle. -/
def checkCircle (chain : List String) (file : String) : Check Unit :=
  if chain.contains file then
    let circle := (chain.takeWhile (· != file)).reverse
    fail "Q-Cycle" s!"files import each other in a circle: {" → ".intercalate (file :: circle ++ [file])}"
  else pure ()

mutual
/-- **[I-Paste] Pasting a file writes its declarations here.**
`_ : _ = compiler.paste(p)` means what the lines of the file `p` would mean written on that line, in a namespace or at a file's root.

- They belong to the file that pastes them: they see its names and are seen by them, `unexport` ones included, either may modify the other's types, and their symbols are their paths where they are.
- Pasting one file twice into one scope declares its names twice (`[WF-Unique]`), and into two scopes makes two copies; `[I-Once]` is about imports.
- Paths in the pasted file are relative to that file (`[I-Path]`).
- A file that pastes itself, directly or through others, is an error (`[I-Cycle]`).
- A `.ir.doir` file pastes only `.ir.doir` files, since its lines cross stages explicitly (`[S-ToRuntime]`).

Import a file that stands on its own; paste one that is a piece of something larger, such as one layer of a target or one part of `std`. -/
partial def expand {m : Type → Type} [Monad m] (read : Read m) (chain : List String) (surface : Bool)
    (outer : List Program) (ds : Program) : Loader m Program := do
  let file := chain.headD ""
  let scopes := ds :: outer
  let check {α : Type} (e : Check α) : Loader m α := match e with | .ok a => pure a | .error d => throw d
  let fileNamed (line : String) (arguments : List Path) : Loader m String := do
    let [p] := arguments | throw { rule := "I-Path", message := s!"`{line}` takes the path of one file" }
    let path := resolvePath file (← check (literalNamed scopes p 64))
    check (checkCircle chain path)
    pure path
  let mut out : Array Decl := #[]
  for d in ds do
    match d.value with
    | some (.call ⟨"compiler" :: "paste" :: _⟩ arguments) =>
      unless d.name == "_" && d.ty matches .deduce && d.visibility matches .default do
        throw { rule := "I-Paste", message := s!"a pasted file has no name or type of its own; write `_ : _ = compiler.paste(path)`" }
      let path ← fileNamed "compiler.paste" arguments
      let (pasted, isSurface) ← readFile read path false
      if isSurface && !surface then
        throw { rule := "I-Paste", message := s!"`{path}` is surface DOIR, which a `.ir.doir` file cannot hold; import it" }
      out := out ++ (← expand read (path :: chain) surface scopes pasted)
    | some (.call ⟨"compiler" :: "import" :: _⟩ arguments) =>
      unless d.ty.isMarker "namespace" do
        throw { rule := "I-Import", message := s!"`{d.name}` is what a file exports, so it is a namespace: `{d.name} : namespace = compiler.import(path)`" }
      let path ← fileNamed "compiler.import" arguments
      finish read (path :: chain)
      out := out.push (.mk d.visibility d.name d.ty (some (.call ⟨["compiler", "import", path]⟩ [])))
    | some (.block body) =>
      if d.ty.isMarker "namespace" then
        out := out.push (.mk d.visibility d.name d.ty (some (.block (← expand read chain surface scopes body))))
      else out := out.push d
    | _ => out := out.push d
  pure out.toList

/-- **[I-Import] An import is a namespace of a finished file.**
`n : namespace = compiler.import(p)` fills the namespace `n` with what the file `p` exports (`[I-Export]`).

- The file is finished first, as a program of its own: it does not see who imports it, and no one may modify its types (`[M-Freeze]`).
  What only it runs, a script's lines (`[L-Entry]`), an importer does not run.
- An import is a line of a namespace or of a file's root, never of a function's body.
- As with every other declaration there, which line it is on does not matter.

**[I-Once] A file is loaded once.**
Every import of a file names the same declarations, so a type reached along two routes is one type, and its compile-time lines run once. -/
partial def finish {m : Type → Type} [Monad m] (read : Read m) (chain : List String) : Loader m Unit := do
  let file := chain.headD ""
  let main := chain.length == 1
  let root := if main then [] else [fileSegment file]
  if !main && (← get).finished.any (·.root == root) then return
  let (program, surface) ← readFile read file main
  let program ← expand read chain surface [] program
  modify fun s => { s with finished := s.finished ++ [{ root, program, surface }] }
end

/-- The files of the build that runs `root`, that file first, then the ones it imports; `read` gives a file's text, if there is one. -/
def load {m : Type → Type} [Monad m] (read : Read m) (root : String) : m (Check (List SourceFile)) := do
  match ← ((finish read [resolvePath "" root]).run {}).run with
  | .error d => pure (.error d)
  | .ok ((), s) => pure (.ok (s.finished.getLast?.toList ++ s.finished.dropLast))

/-- The files a program is written in: the text of each, by its path, and the one the build runs. -/
structure Sources where
  read : String → Option ByteArray
  root : String

/-- One file and nothing beside it. -/
def Sources.single (root text : String) : Sources := { root, read := fun path => if path == root then some text.toUTF8 else none }

/-! ## `std`'s source -/

/-- The files of `std/`. -/
def standardFiles : List (String × String) :=
  [("standard.doir", include_str "../../std/standard.doir"),
   ("standard.integer.doir", include_str "../../std/standard.integer.doir"),
   ("standard.overloads.doir", include_str "../../std/standard.overloads.doir"),
   ("standard.builder.doir", include_str "../../std/standard.builder.doir"),
   ("standard.closures.doir", include_str "../../std/standard.closures.doir")]

/-- `std/standard.doir`, read as any file is. -/
def standardLoaded : Check (List SourceFile) :=
  Id.run (load (fun path => (standardFiles.lookup path).map (·.toUTF8)) "standard.doir")

/-- **[STD-Source] `std` is written in DOIR where it can be.**
`std/standard.doir` holds the part of `std` that needs nothing but other `std` functions, such as `std.maximum`.
It is a file of the level below every program: a name that no scope of a program's file declares is sought there (`[R-Unqual]`), so nothing imports it, and a program's own `std` namespace, such as a target's layer, comes first.
A build has only the functions of it that the program uses.
What it cannot be written in terms of is the core `04_Std` defines (`[STD-Prim]`). -/
def standard : List SourceFile :=
  ((standardLoaded.toOption.getD []).take 1).map ({ · with root := standardRoot })

-- `std` is one file, with its pieces pasted in, and is a valid program by itself.
#guard (standardLoaded.toOption.map (·.length)) == some 1
#guard (standardLoaded >>= lowerBuild).toOption.isSome
-- It declares nothing the core defines.
#guard match standardLoaded >>= buildTable with
  | .error _ => false
  | .ok table => table.entries.all fun e => Table.isNamespace e ||
      let name := ".".intercalate e.path
      !(Std.prims.map (·.1) ++ Std.control ++ Std.constants.map (·.1)).contains name
-- It declares every core attribute (`[AT-Core]`), with the fields the schema gives it.
#guard match standardLoaded >>= buildTable with
  | .error _ => false
  | .ok table => coreAttributes.all fun component =>
      match (table.find? ["compiler", "attributes", component.name]).bind (·.declaration.value) with
      | some (.block fields) => fields.map (fun f => (f.name, (stdType f.ty.render).bind attributeKind)) ==
          component.fields.map fun (name, kind) => (name, some kind)
      | _ => false

/-- **[X-Build] A build lowered**: the files of the program (`[I-Import]`), over `std`'s source, as one graph (`[X-Lower]`). -/
def lowerFiles (files : List SourceFile) : Check Lowered := lowerBuild (files ++ standard)

def lowerSources (sources : Sources) : Check Lowered :=
  Id.run (load sources.read sources.root) >>= lowerFiles

/-! ## The end goal

`roadmap.md` §4.1 states what certified DOIR will prove: for any program, every binary `bin/doir --certified` emits refines the Lean specification's meaning of that program.
This section states it as a Lean proposition with no proof yet, so a design choice that would make it false or unprovable is an error now rather than a surprise in the certification phase. -/

/-- **[Goal-Meaning] What a program means.**
The specification's run of function `f` of the build `sources` on `arguments` with `fuel` steps and `host`: on the graph semantics, or on Mizu when the program has machine-tier code (`[M-Run]`).
`none` when the program is rejected; it has no meaning. -/
def meaning (sources : Sources) (f : FuncId) (arguments : List Value) (fuel : Nat) (host : Host) :
    Option (Outcome × List Event) :=
  match do let lowered ← lowerSources sources; pure (lowered, ← ofLowered lowered) with
  | .error _ => none
  | .ok (lowered, machineProgram) =>
    let (outcome, events) :=
      if lowered.machine.isEmpty then Doir.run lowered.module f arguments fuel host
      else runMachine machineProgram f arguments fuel host
    some (outcome, events.toList)

/-- A compilation target: the binaries it runs and the model that runs them.
For the native backend the model is the trusted base of §4.1 (the model of x86-64 and Linux, and the hardware it describes); for Mizu it is `runMachine`. -/
structure Target where
  Binary : Type
  run : Binary → FuncId → List Value → (fuel : Nat) → Host → Outcome × List Event

/-- **[Goal-Certified] The end goal.**
`compile` is certified for `target` when every binary it emits refines the meaning of its program (`[Refine]`): for every function, arguments and host, and every amount of fuel the specification is given, some amount of fuel makes the binary's run refine the specification's.
A program the specification rejects has no meaning, so `compile` may do anything with it. -/
def Certified (target : Target) (compile : Sources → Option target.Binary) : Prop :=
  ∀ (sources : Sources) (binary : target.Binary), compile sources = some binary →
    ∀ (f : FuncId) (arguments : List Value) (host : Host) (fuel : Nat) specification,
      meaning sources f arguments fuel host = some specification →
      ∃ fuel', refines (target.run binary f arguments fuel' host) specification = true

/-- **[Goal-Mizu]** The end goal for Mizu, whose binaries are machine programs run by `[M-Run]`, compiled by reading, lowering and `[M-Select]`.
The Mizu lockstep of `doir-reference --self-test` checks one instance of it per worked program. -/
def mizuCertified : Prop :=
  Certified { Binary := MProgram, run := fun p f arguments fuel host => let r := runMachine p f arguments fuel host; (r.1, r.2.toList) }
    fun sources => (lowerSources sources >>= ofLowered).toOption

end Doir.Files
