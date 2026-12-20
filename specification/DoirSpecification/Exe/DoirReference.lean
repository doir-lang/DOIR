import DoirSpecification

/-!
# `lake exe doir-reference`

The reference interpreter: `05_Lower`, `09_Semantics`, `10_Machine` and `11_Mizu` compiled.
Given a `.ir.doir` program, or a surface `.doir` program (`03_Surface`), it reads it (`[P-Read]`), lowers its `std`-level code to the graph (`[X-Lower]`), verifies the graph (`[WF-Module]`), runs one function, and prints the events and the outcome.
Given a `.bin.doir` graph it decodes and verifies it instead.
The engines are tested against its output (`[Refine]`).

```
doir-reference FILE.ir.doir [--entry NAME] [--engine graph|machine|mizu] [--fuel N] [--arg TYPE:VALUE]...
doir-reference FILE.bin.doir [--entry NAME-OR-INDEX] [--fuel N] [--arg TYPE:VALUE]...
doir-reference --self-test
doir-reference --emit-examples DIR
```

The entry defaults to `main`, or function 0 of a `.bin.doir` graph.
An argument is `u64:10`, `i32:-5`, `f64:0x4000000000000000` (a float's bits), or `null`.
Exit status: 0 when the program ran, 1 when it was rejected or could not be read, 2 for a usage error.
-/

namespace Doir.DoirReference
open _root_.Mizu
open Doir

def parseArg (s : String) : Except String Value := do
  if s == "null" then return .ptr ⟨0, 0⟩
  let [ty, v] := s.splitOn ":" | throw s!"argument `{s}` is not TYPE:VALUE"
  let num : Option Int :=
    if v.startsWith "0x" then
      (v.toList.drop 2).foldlM (fun acc c =>
        if c.isDigit then some (acc * 16 + (c.toNat - '0'.toNat))
        else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (acc * 16 + (c.toLower.toNat - 'a'.toNat + 10))
        else none) 0
    else v.toInt?
  let some n := num | throw s!"`{v}` is not a number"
  match ty.toList.head?, (String.ofList (ty.toList.drop 1)).toNat? with
  | some 'u', some w | some 'i', some w => return .int w (BitVec.ofInt w n)
  | some 'f', some 32 => return .float .f32 (BitVec.ofInt 32 n)
  | some 'f', some 64 => return .float .f64 (BitVec.ofInt 64 n)
  | _, _ => throw s!"`{ty}` is not a type such as u64, i32 or f64"

/-- The function an `--entry` names: by name, or by index. -/
def entryIndex (m : Module) (entry : Option String) : Option Nat :=
  match entry with
  | none => (m.functions.findIdx? (·.name == "main")).orElse fun _ =>
      if m.functions.isEmpty then none else some 0
  | some e => (m.functions.findIdx? (·.name == e)).orElse fun _ => e.toNat?

def runModule (m : Module) (entry : Option String) (fuel : Nat) (arguments : List Value) : IO UInt32 := do
  let some f := entryIndex m entry
    | IO.eprintln s!"no function `{entry.getD "main"}`"; return 1
  let (o, evs) := run m f arguments fuel
  for e in evs do IO.println e.render
  IO.println o.render
  return 0

def runMachineProgram (p : Machine.MProgram) (entry : Option String) (fuel : Nat) (arguments : List Value) :
    IO UInt32 := do
  let some f := entryIndex p.module entry
    | IO.eprintln s!"no function `{entry.getD "main"}`"; return 1
  let (o, evs) := Machine.runMachine p f arguments (fuel * 8)
  for e in evs do IO.println e.render
  IO.println o.render
  return 0

def runMizuProgram (p : Machine.MProgram) (entry : Option String) (fuel : Nat) (arguments : List Value) :
    IO UInt32 := do
  let some f := entryIndex p.module entry
    | IO.eprintln s!"no function `{entry.getD "main"}`"; return 1
  match Mizu.compile p with
  | .error d => IO.println s!"rejected {d}"; return 1
  | .ok program =>
    let (o, evs) := Mizu.run program f arguments (fuel * 64)
    for e in evs do IO.println e.render
    IO.println o.render
    return 0

def runFile (path : String) (entry : Option String) (engine : String) (fuel : Nat) (arguments : List Value) :
    IO UInt32 := do
  if path.endsWith ".bin.doir" then
    match decodeModule (← IO.FS.readBinFile path) with
    | .error e => IO.eprintln e; return 1
    | .ok m =>
      match verifyModule m with
      | .error d => IO.println s!"rejected {d}"; return 1
      | .ok () => runModule m entry fuel arguments
  else
    let source ← IO.FS.readFile path
    -- A `.doir` file is surface syntax (`[S-Desugar]`); a `.ir.doir` file is DOIR IR.
    let surface := !path.endsWith ".ir.doir"
    let parsed : Check Syntax.Program :=
      if surface then (Surface.parseSurface source).mapError Lower.tagged >>= Surface.desugar
      else (Parse.parseProgram source).mapError Lower.tagged
    match parsed >>= (Lower.lowerProgramFull · surface) with
    | .error d => IO.println s!"rejected {d}"; return 1
    | .ok lowered =>
      match Machine.ofLowered lowered with
      | .error d => IO.println s!"rejected {d}"; return 1
      | .ok machineProgram =>
        -- A program with machine-tier code runs on the machine engine (`[M-Run]`).
        if engine == "mizu" then runMizuProgram machineProgram entry fuel arguments
        else if !lowered.machine.isEmpty || engine == "machine" then runMachineProgram machineProgram entry fuel arguments
        else runModule lowered.module entry fuel arguments

/-- One section of the self-test: runs `check` on every case, prints each failure, and prints its progress, so a long run shows where it is.
A case that takes more than a second is named with its time.
Returns the number of failures. -/
def checkSection {α : Type} (title : String) (cases : List α) (name : α → String)
    (check : α → Option String) : IO Nat := do
  let stdout ← IO.getStdout
  let started ← IO.monoMsNow
  let mut bad := 0
  for (c, i) in cases.zipIdx do
    let before ← IO.monoMsNow
    -- `check` is pure, so the time is taken around a value the next line forces.
    let result := check c
    -- A message starts a new line, leaving the progress count above it.
    if let some failure := result then
      bad := bad + 1
      stdout.putStrLn ""
      stdout.flush
      IO.eprintln s!"FAIL {failure}"
    let took := (← IO.monoMsNow) - before
    if took > 1000 then IO.println s!"\n  slow: {name c} took {took} ms"
    stdout.putStr s!"\r{title}: {i + 1}/{cases.length}"
    stdout.flush
  let took := (← IO.monoMsNow) - started
  IO.println s!"\r{title}: {cases.length - bad}/{cases.length} pass ({took} ms)"
  return bad

/-- Every program and graph example passes; every program's text reads back the same after rendering (`[P-RoundTrip]`); every graph passes again after a trip through the codec (`[BIN-RoundTrip]`); the machine tier's code and Mizu's code refine the graph on every accepted program.
Each section prints its progress as it runs. -/
def selfTest : IO UInt32 := do
  let programName (c : Programs.Case) := s!"{c.tag}.{c.name}"
  let mut bad ← checkSection "programs" Programs.all programName fun c =>
    let roundTrip := match Parse.parseProgram c.source with
      | .ok p => Parse.roundTrips p
      | .error _ => c.rejectRule.isSome
    if c.passes && roundTrip then none else some c.report
  bad := bad + (← checkSection "graphs" Examples.all (fun c => s!"{c.tag}.{c.name}") fun c =>
    let decoded := (decodeModule (encodeModule c.module)).toOption
    let ok := c.passes && match decoded with
      | some m => m == c.module && { c with module := m }.passes
      | none => false
    if ok then none else some s!"{c.tag}.{c.name}")
  bad := bad + (← checkSection "machine-tier programs" Machine.all (fun c => s!"T-Machine.{c.name}") fun c =>
    if c.passes then none else some s!"T-Machine.{c.name}")
  bad := bad + (← checkSection "surface programs" Surface.all (fun c => s!"S-Desugar.{c.name}") fun c =>
    if c.passes then none else some s!"S-Desugar.{c.name}")
  bad := bad + (← checkSection "machine code in lockstep" Programs.all programName fun c =>
    (Machine.lockstepCase c).map (s!"lockstep {·}"))
  bad := bad + (← checkSection "Mizu code in lockstep" Programs.all programName fun c =>
    (Mizu.lockstepCase c).map (s!"Mizu lockstep {·}"))
  bad := bad + (← checkSection "machine-tier programs on Mizu" Machine.all (fun c => s!"T-Machine.{c.name}") fun c =>
    (Mizu.machineCase c).map (s!"Mizu {·}"))
  let total := Programs.all.length + Examples.all.length + Machine.all.length + Surface.all.length
  if bad == 0 then
    IO.println s!"{total}/{total} examples pass ({Programs.all.length} programs, {Examples.all.length} graphs, {Machine.all.length} machine-tier programs, {Surface.all.length} surface programs; machine code and Mizu code in lockstep with the graph)"
  else IO.println s!"{bad} checks fail"
  return if bad == 0 then 0 else 1

def expectText (rejectRule : Option String) (outcome : Option Outcome) (events : List Event) : String :=
  match rejectRule, outcome with
  | some r, _ => s!"rejected [{r}]\n"
  | none, some o => String.join (events.map (·.render ++ "\n")) ++ o.render ++ "\n"
  | none, none => "accepted\n"

/-- Write each example as a corpus case, with its expected verdict alongside. -/
def emitExamples (dir : String) : IO UInt32 := do
  IO.FS.createDirAll dir
  for c in Programs.all do
    let kind := if c.rejectRule.isSome then "reject" else "accept"
    let stem := s!"{dir}/{c.tag}.{c.name}.{kind}"
    IO.FS.writeFile s!"{stem}.ir.doir" c.source
    IO.FS.writeFile s!"{stem}.expect" (expectText c.rejectRule c.outcome c.events)
  for c in Examples.all do
    let kind := if c.rejectRule.isSome then "reject" else "accept"
    let stem := s!"{dir}/{c.tag}.{c.name}.{kind}"
    IO.FS.writeBinFile s!"{stem}.bin.doir" (encodeModule c.module)
    IO.FS.writeFile s!"{stem}.expect" (expectText c.rejectRule c.outcome c.events)
  for c in Machine.all do
    let kind := if c.rejectRule.isSome then "reject" else "accept"
    let stem := s!"{dir}/T-Machine.{c.name}.{kind}"
    IO.FS.writeFile s!"{stem}.ir.doir" c.source
    IO.FS.writeFile s!"{stem}.expect" (expectText c.rejectRule c.outcome [])
  for c in Surface.all do
    let kind := if c.rejectRule.isSome then "reject" else "accept"
    let stem := s!"{dir}/S-Desugar.{c.name}.{kind}"
    IO.FS.writeFile s!"{stem}.doir" c.source
    IO.FS.writeFile s!"{stem}.expect" (expectText c.rejectRule c.outcome c.events)
  let total := Programs.all.length + Examples.all.length + Machine.all.length + Surface.all.length
  IO.println s!"wrote {total} examples to {dir}"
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
    if ["graph", "machine", "mizu"].contains e then parseOptions { o with engine := e } rest
    else throw s!"--engine is graph, machine or mizu, not `{e}`"
  | "--fuel" :: n :: rest => do
    let some f := n.toNat? | throw s!"--fuel takes a step count, not `{n}`"
    parseOptions { o with fuel := f } rest
  | "--arg" :: a :: rest => do parseOptions { o with arguments := (← parseArg a) :: o.arguments } rest
  | f :: rest =>
    if f.startsWith "--" then throw s!"unknown option {f}"
    else parseOptions { o with file := some f } rest

end Doir.DoirReference

open Doir.DoirReference in
def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | ["--self-test"] => selfTest
  | ["--emit-examples", dir] => emitExamples dir
  | _ =>
    match parseOptions {} arguments with
    | .error e => IO.eprintln e; return 2
    | .ok { file := none, .. } =>
      IO.eprintln "usage: doir-reference FILE.ir.doir|FILE.bin.doir [--entry NAME] [--engine graph|machine|mizu] [--fuel N] [--arg TYPE:VALUE]...\n       doir-reference --self-test\n       doir-reference --emit-examples DIR"
      return 2
    | .ok { file := some f, entry, engine, fuel, arguments } => runFile f entry engine fuel arguments
