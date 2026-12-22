import DoirSpecification

/-!
# `doir-reference`

The reference interpreter: `05_Lower`, `09_Semantics` and `10_Machine` compiled.
Given a `.ir.doir` program, or a surface `.doir` program (`03_Surface`), it reads it (`[P-Read]`), lowers its `std`-level code to the graph (`[X-Lower]`), verifies the graph (`[WF-Module]`), runs one function, and prints the events and the outcome.
A program with machine-tier code runs on Mizu (`[M-Run]`), as does any program with `--engine mizu`.
A program of several files is read from the paths its imports and pastes name (`[I-Path]`).
Given a `.bin.doir` graph it decodes and verifies it instead.
The engines are tested against its output (`[Refine]`).

```
doir-reference FILE.ir.doir [--entry NAME] [--engine graph|mizu] [--fuel N] [--arg TYPE:VALUE]...
doir-reference FILE.bin.doir [--entry NAME-OR-INDEX] [--fuel N] [--arg TYPE:VALUE]...
doir-reference --write-binary FILE OUTPUT.bin.doir
doir-reference --self-test [DIRECTORY]
```

The entry defaults to `main`, or function 0 of a `.bin.doir` graph.
An argument is written as `06_Programs` writes one, such as `u64:10` or `null`.
`--write-binary` writes the lines of one file as a `.bin.doir`, which imports as the file does (`[BIN-Import]`).
The self-test checks the worked programs of `DIRECTORY`, by default `../tests/programs`, and the graph examples of `13_Examples`.
Exit status: 0 when the program ran, 1 when it was rejected or could not be read, 2 for a usage error.
-/

namespace Doir.DoirReference
open Doir

/-- The function an `--entry` names: by name, or by index. -/
def entryIndex (m : Module) (entry : Option String) : Option Nat :=
  match entry with
  | none => (m.functions.findIdx? (·.name == "main")).orElse fun _ =>
      if m.functions.isEmpty then none else some 0
  | some e => (m.functions.findIdx? (·.name == e)).orElse fun _ => e.toNat?

def report (run : Outcome × Array Event) : IO UInt32 := do
  for e in run.2 do IO.println e.render
  IO.println run.1.render
  return 0

def runFile (path : String) (entry : Option String) (engine : String) (fuel : Nat) (arguments : List Value) :
    IO UInt32 := do
  let rejected (d : Diag) : IO UInt32 := do IO.println s!"rejected {d}"; return 1
  let missing : IO UInt32 := do IO.eprintln s!"no function `{entry.getD "main"}`"; return 1
  if path.endsWith ".bin.doir" then
    match decodeModule (← IO.FS.readBinFile path) with
    | .error e => IO.eprintln e; return 1
    | .ok m =>
      match verifyModule m, entryIndex m entry with
      | .error d, _ => rejected d
      | _, none => missing
      | .ok (), some f => report (run m f arguments fuel)
  else
    let read (file : String) : IO (Option ByteArray) := do
      if ← System.FilePath.pathExists file then return some (← IO.FS.readBinFile file) else return none
    match (← Files.load read path) >>= Files.lowerFiles >>= fun lowered => do pure (lowered, ← Machine.ofLowered lowered) with
    | .error d => rejected d
    | .ok (lowered, machineProgram) =>
      match entryIndex lowered.module entry with
      | none => missing
      | some f =>
        if engine == "mizu" || !lowered.machine.isEmpty then report (Machine.runMachine machineProgram f arguments (fuel * 64))
        else report (run lowered.module f arguments fuel)

/-- Every worked program passes (`13_Examples`), and every graph example passes again after a trip through the codec (`[BIN-RoundTrip]`). -/
def selfTest (directory : System.FilePath) : IO UInt32 := do
  let started ← IO.monoMsNow
  let cases ← Examples.readCorpus directory
  let mut bad := 0
  for (c, i) in cases.zipIdx do
    let failure := match c with
      | .error e => some e
      | .ok c => (Examples.corpusProblem c).map (s!"{c.tag}.{c.name}: {·}")
    if let some failure := failure then
      bad := bad + 1
      IO.eprintln s!"\nFAIL {failure}"
    IO.print s!"\rprograms: {i + 1}/{cases.size}"
    (← IO.getStdout).flush
  IO.println ""
  for c in Examples.all do
    let ok := c.passes && match decodeModule (encodeModule c.module) with
      | .ok m => m == c.module && { c with module := m }.passes
      | .error _ => false
    unless ok do
      bad := bad + 1
      IO.eprintln s!"FAIL {c.tag}.{c.name}"
  let total := cases.size + Examples.all.length
  IO.println s!"{total - bad}/{total} pass ({cases.size} programs, {Examples.all.length} graphs; {(← IO.monoMsNow) - started} ms)"
  return if bad == 0 then 0 else 1

def writeBinary (path output : String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  match (Files.readFile (m := Id) (fun _ => some bytes) path true).run {} with
  | .error d => IO.println s!"rejected {d}"; return 1
  | .ok ((program, surface), _) =>
    IO.FS.writeBinFile output (Files.writeBinary program surface)
    return 0

structure Options where
  file : Option String := none
  entry : Option String := none
  engine : String := "graph"
  fuel : Nat := 1000000
  arguments : List Value := []

partial def parseOptions (o : Options) : List String → Except String Options
  | [] => pure { o with arguments := o.arguments.reverse }
  | "--entry" :: e :: rest => parseOptions { o with entry := some e } rest
  | "--engine" :: e :: rest =>
    if ["graph", "mizu"].contains e then parseOptions { o with engine := e } rest
    else throw s!"--engine is graph or mizu, not `{e}`"
  | "--fuel" :: n :: rest => do
    let some f := n.toNat? | throw s!"--fuel takes a step count, not `{n}`"
    parseOptions { o with fuel := f } rest
  | "--arg" :: a :: rest => do parseOptions { o with arguments := (← Programs.parseArgument a) :: o.arguments } rest
  | f :: rest =>
    if f.startsWith "--" then throw s!"unknown option {f}"
    else parseOptions { o with file := some f } rest

end Doir.DoirReference

open Doir.DoirReference in
def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["--write-binary", path, output] => writeBinary path output
  | ["--self-test"] => selfTest "../tests/programs"
  | ["--self-test", directory] => selfTest directory
  | _ =>
    match parseOptions {} arguments with
    | .error e => IO.eprintln e; return 2
    | .ok { file := none, .. } =>
      IO.eprintln "usage: doir-reference FILE.ir.doir|FILE.bin.doir [--entry NAME] [--engine graph|mizu] [--fuel N] [--arg TYPE:VALUE]...\n       doir-reference --write-binary FILE OUTPUT.bin.doir\n       doir-reference --self-test [DIRECTORY]"
      return 2
    | .ok { file := some f, entry, engine, fuel, arguments } => runFile f entry engine fuel arguments
