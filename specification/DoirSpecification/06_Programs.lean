import DoirSpecification.«11_Files»

/-!
# Worked Programs

Every worked program is a file of `tests/programs`, named `<Tag>.<case>.<accept|reject>.ir.doir`, or `.doir` for surface DOIR, and its leading `//` lines give the verdict the specification gives it.
A program of several files is a folder named `<Tag>.<case>.<accept|reject>`, whose `main.doir` or `main.ir.doir` is the file a build runs and holds the `//` lines.
The lines are:

- `// rejected: RULE`: the program is rejected, naming the rule;
- `// entry: NAME` and one `// argument: TYPE:VALUE` per argument: the function a run calls, `main` by default, and what with;
- `// event: …` and `// outcome: …`: what the run shows, as `Event.render` and `Outcome.render` print it, except that an undefined run's reason is not compared, since `[Refine]` ignores it;
- `// schedules: fair`, `every` or `first`: the schedules the outcome must hold under (`[IR-Run]`), round robin by default;
- `// host: unwinding`: `doir.unwind` is bound to a host function that unwinds (`[H-Unwind]`);
- `// emits: FUNCTION OPERATION`: the lowered function contains the operation, by its mnemonic.

Every run's host binds `doir.difference(left: u64, right: u64) -> u64` to `left - right`, as well as what the reference host binds, so a program can pass a host more than one argument and use what it gives (`I-Extern`).
Its other `//` lines say what the program shows.
Every program goes through the whole pipeline, `[P-Read]`, `[X-Lower]`, `[WF-Module]` and `[IR-Run]`, and `doir-reference --self-test` checks each against its verdict, on the graph, the machine tier and Mizu (`13_Examples`).
-/

namespace Doir.Programs
open _root_.Mizu
open Doir

/-- An argument: `u64:10`, `i32:-5`, `f64:4611686018427387904` (a float's bits, in decimal or `0x` hexadecimal), or `null`. -/
def parseArgument (s : String) : Except String Value := do
  if s == "null" then return .ptr ⟨0, 0⟩
  let [ty, v] := s.splitOn ":" | throw s!"argument `{s}` is not TYPE:VALUE"
  let number : Option Int :=
    if v.startsWith "0x" then
      (v.toList.drop 2).foldlM (fun acc c =>
        if c.isDigit then some (acc * 16 + (c.toNat - '0'.toNat))
        else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (acc * 16 + (c.toLower.toNat - 'a'.toNat + 10))
        else none) 0
    else v.toInt?
  let some n := number | throw s!"`{v}` is not a number"
  match ty.toList.head?, (String.ofList (ty.toList.drop 1)).toNat? with
  | some 'u', some w | some 'i', some w => return .int w (BitVec.ofInt w n)
  | some 'f', some 32 => return .float .f32 (BitVec.ofInt 32 n)
  | some 'f', some 64 => return .float .f64 (BitVec.ofInt 64 n)
  | _, _ => throw s!"`{ty}` is not a type such as u64, i32 or f64"

/-- Schedules that take turns, and ones that run a thread as long as they can. -/
def fair : List Schedule := [roundRobin, fun k => 3 * k + 1]
def everySchedule : List Schedule := fair ++ [fun _ => 0]

/-- The host of the worked programs: the reference host, with `doir.difference` bound to the difference of its two `u64` arguments. -/
def corpusHost : Doir.Host
  | "doir.difference", [.int 64 left, .int 64 right] => some (.returned (some (.int 64 (left - right))))
  | name, arguments => defaultHost name arguments

/-- The host of the worked programs, with `doir.unwind` bound to a host function that unwinds. -/
def unwindingHost : Doir.Host
  | "doir.unwind", _ => some .unwound
  | name, arguments => corpusHost name arguments

structure Case where
  tag : String
  name : String
  /-- The file the build runs, and its text. -/
  root : String
  source : String
  /-- The files beside it, by their paths. -/
  files : List (String × ByteArray) := []
  entry : String := "main"
  arguments : List Value := []
  rejectRule : Option String := none
  outcome : Option String := none
  events : List String := []
  schedules : List Schedule := [roundRobin]
  host : Doir.Host := corpusHost
  emits : List (String × String) := []

/-- Read a corpus program: its name says the tag, the case and the verdict's kind, the leading `//` lines of its root file the rest. -/
def Case.parse (fileName root source : String) (files : List (String × ByteArray) := []) : Except String Case := do
  let tag :: name :: kind :: _ := fileName.splitOn "." | throw s!"`{fileName}` is not TAG.CASE.KIND.ir.doir"
  let mut c : Case := { tag, name, root, source, files }
  for line in source.splitOn "\n" do
    unless line.startsWith "//" do break
    match (line.drop 3).toString.splitOn ": " with
    | key :: rest =>
      let value := ": ".intercalate rest
      match key with
      | "rejected" => c := { c with rejectRule := some value }
      | "entry" => c := { c with entry := value }
      | "argument" => c := { c with arguments := c.arguments ++ [← parseArgument value] }
      | "event" => c := { c with events := c.events ++ [value] }
      | "outcome" => c := { c with outcome := some value }
      | "schedules" =>
        c := { c with schedules := ← match value with
          | "fair" => pure fair | "every" => pure everySchedule | "first" => pure [fun _ => 0]
          | _ => throw s!"{fileName}: no schedules `{value}`" }
      | "host" => c := { c with host := unwindingHost }
      | "emits" =>
        let [function, operation] := value.splitOn " " | throw s!"{fileName}: `emits` takes a function and an operation"
        c := { c with emits := c.emits ++ [(function, operation)] }
      | _ => pure ()
    | [] => pure ()
  if (kind == "reject") != c.rejectRule.isSome then throw s!"{fileName}: a rejected program names its rule"
  return c

/-- Read and lower the program's files (`[X-Build]`). -/
def Case.lowered (c : Case) : Check Lower.Lowered :=
  Files.lowerSources { root := c.root, read := fun path => ((c.root, c.source.toUTF8) :: c.files).lookup path }

/-- The program of the file the build runs, and whether it is surface DOIR. -/
def Case.program? (c : Case) : Option (Syntax.Program × Bool) :=
  match (Files.readFile (m := Id) (fun _ => some c.source.toUTF8) c.root true).run {} with
  | .ok (read, _) => some read
  | .error _ => none

/-- The case with every file but the root written as a `.bin.doir`, and imported and pasted as one (`[BIN-Import]`); `none` when a file does not read, so there is nothing to write. -/
def Case.binary (c : Case) : Option Case := do
  let retarget (text : String) : String :=
    let marked := text.replace ".ir.doir\"" ".bin.doir\""
    "\"".intercalate ((marked.splitOn "\"").map fun part =>
      if part.endsWith ".doir" && !part.endsWith ".bin.doir" then SourceKind.stem part ++ ".bin.doir" else part)
  let files ← c.files.mapM fun (path, bytes) => do
    -- A file of another language stays as it is (`[I-Language]`).
    if (SourceKind.ofPath path).isNone then return (path, bytes)
    let text ← String.fromUTF8? bytes
    let read : Files.Read Id := fun _ => some (retarget text).toUTF8
    let .ok ((program, surface), _) := (Files.readFile read path false).run {} | none
    some (SourceKind.stem path ++ ".bin.doir", Files.writeBinary program surface)
  if files.isEmpty then none else some { c with source := retarget c.source, files }

/-- How a run shows, as the corpus writes it: the events, then the outcome, an undefined run without its reason. -/
def shown (run : Outcome × Array Event) : List String :=
  run.2.toList.map (·.render) ++ [match run.1 with | .undefined _ => "undefined behaviour" | o => o.render]

/-- The expected run, as `shown` writes it. -/
def Case.expected (c : Case) : Option (List String) :=
  c.outcome.map fun o => c.events ++ [if o.startsWith "undefined behaviour" then "undefined behaviour" else o]

def regionOps : Region → List Opcode
  | .mk _ ns _ => ns.flatMap nodeOps
  where nodeOps : Node → List Opcode
    | .simple operation .. => [operation]
    | .gamma _ _ _ bs _ => bs.flatMap regionOps
    | .theta _ b _ => regionOps b

end Doir.Programs
