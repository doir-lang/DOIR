import DoirSpecification.«06_Programs»
import DoirSpecification.«10_Machine»
import DoirSpecification.«12_Codec»
import MizuSpecification.«05_Valid»

/-!
# Graph Examples

Each example is a small graph module, written as a raw term rather than lowered from text, with the verdict the specification gives it: the graph verifier's (accept, or reject naming a rule) and, for accepted modules, the outcome of running it.
They are graphs lowering never makes: most break rules about regions and the state, such as a forked state or a value escaping its region, which a pass rewriting the graph, or a `.bin.doir` file, could.
They are checked when `lake build` runs (`#guard`), and `doir-reference --self-test` re-runs them through the `.bin.doir` codec.
The worked programs, as text, are in `tests/programs`; the last section checks them.
-/

namespace Doir.Examples
open _root_.Mizu
open Doir

/-- A worked example: a module, an entry, arguments, and the expected verdict: `rejectRule` when the verifier rejects it, else the expected outcome and events of its run. -/
structure Case where
  tag : String
  name : String
  module : Module
  entry : FuncId := 0
  arguments : List Value := []
  rejectRule : Option String := none
  outcome : Option Outcome := none
  events : List Event := []

def Case.verdict (c : Case) : Option String :=
  match verifyModule c.module with
  | .ok () => none
  | .error d => some d.rule

def Case.passes (c : Case) : Bool :=
  c.verdict == c.rejectRule &&
    match c.rejectRule, c.outcome with
    | none, some o =>
      let (o', evs) := run c.module c.entry c.arguments
      refines (o', evs.toList) (o, c.events) && refines (o, c.events) (o', evs.toList)
    | _, _ => true

/-- A function with a hand-written region. -/
def rawFn (name : String) (params : List Ty) (result : Ty) (body : Region) : Function :=
  { name, params, result, body := some body }

/-- A function `f(c : u1) -> u32` with the given region nodes and results: value 0 is the parameter, value 1 the state. -/
def rawU32 (nodes : List Node) (results : List VarId) : Module :=
  { functions := [rawFn "f" [.u1] .u32 (.mk [(0, .u1), (1, .state)] nodes results)] }

/-- A value defined inside a gamma branch is not visible after the gamma. -/
def useAcrossRegions : Case :=
  { tag := "RV-Scope", name := "value_from_inside_a_branch",
    module := rawU32
      [.gamma 0 [1] [1]
        [.mk [(10, .state)] [.simple .iconst .u32 [] [1] [11]] [10],
         .mk [(12, .state)] [] [12]]
        [(2, .state)]]
      [11, 2],
    rejectRule := some "RV-Scope" }

/-- A region may not use a value of its enclosing region except through an input. -/
def captureFromOutside : Case :=
  { tag := "RV-Scope", name := "branch_captures_an_outer_value",
    module := rawU32
      [.simple .iconst .u32 [] [5] [2],
       .gamma 0 [1] [1]
         [.mk [(10, .state)] [] [2, 10], .mk [(12, .state)] [] [2, 12]]
         [(3, .u32), (4, .state)]]
      [3, 4],
    rejectRule := some "RV-Scope" }

def doubleDef : Case :=
  { tag := "WF-SSA", name := "value_defined_twice",
    module := rawU32
      [.simple .iconst .u32 [] [1] [2], .simple .iconst .u32 [] [2] [2]] [2, 1],
    rejectRule := some "WF-SSA" }

def branchWrongType : Case :=
  { tag := "RV-Region", name := "branch_yields_the_wrong_type",
    module := rawU32
      [.gamma 0 [1] [1]
        [.mk [(10, .state)] [.simple .iconst .u8 [] [1] [11]] [11, 10],
         .mk [(12, .state)] [.simple .iconst .u32 [] [1] [13]] [13, 12]]
        [(2, .u32), (3, .state)]]
      [2, 3],
    rejectRule := some "RV-Region" }

def stateUsedTwice : Case :=
  { tag := "RV-State", name := "state_forked",
    module := { functions := [rawFn "f" [.ptr] .u32 (.mk [(0, .ptr), (1, .state)]
        [.simple .load .u32 [0, 1] [0] [2, 3],
         .simple .load .u32 [0, 1] [0] [4, 5]]
        [2, 5])] },
    rejectRule := some "RV-State" }

def stateDropped : Case :=
  { tag := "RV-State", name := "state_dropped",
    module := { functions := [rawFn "f" [.ptr] .u32 (.mk [(0, .ptr), (1, .state)]
        [.simple .load .u32 [0, 1] [0] [2, 3]]
        [2, 1])] },
    rejectRule := some "RV-State" }

def pureWithState : Case :=
  { tag := "RV-State", name := "pure_node_given_the_state",
    module := rawU32 [.simple .add .u32 [1, 1] [] [2]] [2, 1],
    rejectRule := some "RV-State" }

def mixedOperands : Case :=
  { tag := "WF-Type", name := "add_of_different_widths",
    module := rawU32 [.simple .iconst .u32 [] [1] [2], .simple .iconst .u8 [] [1] [3], .simple .add .u32 [2, 3] [] [4]] [4, 1],
    rejectRule := some "WF-Type" }

def floatCompareInt : Case :=
  { tag := "N-Operand", name := "integer_compare_of_floats",
    module := { functions := [rawFn "f" [] .u1 (.mk [(0, .state)]
      [.simple .fconst (.float .f64) [] [0] [1], .simple .eq (.float .f64) [1, 1] [] [2]] [2, 0])] },
    rejectRule := some "N-Operand" }

def tailWrongType : Case :=
  { tag := "B-Tail", name := "tail_call_of_other_return_type",
    module := { functions := [
      rawFn "f" [] .u64 (.mk [(0, .state)] [.simple .tailCall .void [0] [1] [1, 2]] [1, 2]),
      rawFn "g" [] .u32 (.mk [(0, .state)] [.simple .iconst .u32 [] [0] [1]] [1, 0])] },
    rejectRule := some "B-Tail" }

/-- A tail call whose result the function goes on to use is not in tail position. -/
def tailNotLast : Case :=
  { tag := "B-Tail", name := "tail_call_result_used",
    module := { functions := [rawFn "f" [] .u64 (.mk [(0, .state)]
        [.simple .tailCall .void [0] [0] [1, 2], .simple .add .u64 [1, 1] [] [3]]
        [3, 2])] },
    rejectRule := some "B-Tail" }

/-- A tail call inside a loop body cannot end the function. -/
def tailInTheta : Case :=
  { tag := "B-Tail", name := "tail_call_in_a_loop",
    module := { functions := [rawFn "f" [] .void (.mk [(0, .state)]
        [.theta [0] (.mk [(10, .state)] [.simple .tailCall .void [10] [0] [11]] [11, 11]) [(1, .state)]]
        [1])] },
    rejectRule := some "B-Tail" }

/-- `main` calls `double` through its address, passing an `argumentType`. -/
def indirectModule (argumentType : Ty) : Module :=
  { functions := [
    rawFn "main" [] .u32 (.mk [(0, .state)]
      [.simple .funcAddr .ptr [] [1] [1], .simple .iconst argumentType [] [20] [2],
       .simple .callIndirect .u32 [1, 2, 0] [] [3, 4]] [3, 4]),
    rawFn "double" [.u32] .u32 (.mk [(0, .u32), (1, .state)] [.simple .add .u32 [0, 0] [] [2]] [2, 1])] }

def indirectMismatch : Case :=
  { tag := "MEM-UB", name := "indirect_call_of_wrong_signature", module := indirectModule .u64,
    outcome := some (.undefined "indirect call through a pointer to a function of another signature") }

/-- `std.switch`: a gamma with several cases and a default. -/
def switchModule : Module :=
  let branch (n : Nat) : Region := .mk [(n, .state)] [.simple .iconst .i32 [] [n] [n + 1]] [n + 1, n]
  { functions := [rawFn "f" [.i32] .i32 (.mk [(0, .i32), (1, .state)]
    [.gamma 0 [-1, 5] [1] [branch 10, branch 20, branch 30] [(2, .i32), (3, .state)]] [2, 3])] }

def switchCase : Case :=
  { tag := "RV-Gamma", name := "switch_selects_a_case", module := switchModule,
    arguments := [.int 32 (BitVec.ofInt 32 (-1))], outcome := some (.returned (some (.int 32 10))) }

def switchDefault : Case :=
  { tag := "RV-Gamma", name := "switch_falls_to_the_default", module := switchModule,
    arguments := [.int 32 7], outcome := some (.returned (some (.int 32 30))) }

def gammaCaseCount : Case :=
  { tag := "RV-Node", name := "gamma_without_a_default",
    module := rawU32
      [.gamma 0 [1] [1] [.mk [(10, .state)] [] [10]] [(2, .state)],
       .simple .iconst .u32 [] [0] [3]]
      [3, 2],
    rejectRule := some "RV-Node" }

/-! ## Target legality -/

def aggValueReturn : Module :=
  { types := [{ name := "pair", fields := [.u8, .u32] }],
    functions := [rawFn "f" [] (.agg 0) (.mk [(0, .state)]
      [.simple .iconst .u8 [] [1] [1], .simple .iconst .u32 [] [2] [2], .simple .aggMake (.agg 0) [1, 2] [] [3]] [3, 0])] }

#guard (checkLegal .interpreter aggValueReturn).toOption.isSome
#guard (match checkLegal .x86_64 aggValueReturn with | .error d => d.rule == "T-Legal" | .ok _ => false)
#guard (match checkLegal { TargetProfile.x86_64 with retired := [1] } (indirectModule .u32) with
        | .error d => d.rule == "L-Erase" | .ok _ => false)

/-! ## The example table -/

def all : List Case :=
  [useAcrossRegions, captureFromOutside, doubleDef, branchWrongType, stateUsedTwice, stateDropped, pureWithState,
   mixedOperands, floatCompareInt, tailWrongType, tailNotLast, tailInTheta, indirectMismatch, switchCase, switchDefault,
   gammaCaseCount]

-- A function, not a constant, and kept out of closed-term extraction: a compiled program computes its constants when it starts, and these run every example.
set_option compiler.extract_closed false in
/-- The cases that fail, with what the verifier and the run actually said. -/
def failures (_ : Unit) : List String :=
  all.filter (!·.passes) |>.map fun c =>
    s!"{c.tag}.{c.name}: verdict {c.verdict}, run {(run c.module c.entry c.arguments).1.render}"

#guard failures () == []
#guard all.all fun c => roundTrips c.module

/-! ## The corpus

`doir-reference --self-test` checks every program of `tests/programs` (`06_Programs`): its verdict, which a machine-tier body's checks are part of (`[T-Machine]`), its text and its store reading back, its run on the graph under each of its schedules, and its run on Mizu.

**[M-Refine] Mizu refines the graph.**
For every accepted program, the operation code of its `[M-Select]` machine code is valid (`[MZ-Valid]`), so it never faults and is never undefined (`[MZ-Safe]`), and under every schedule the program lists, running it on Mizu (`[M-Run]`) refines running the graph (`[Refine]`).
A program whose stated outcome is a stack overflow must overflow on Mizu too (`[H-Stack]`), since `[Refine]` alone would accept running out of fuel there.
A machine-tier program has no graph to compare with, so its run on Mizu must show what the program states.
A program the graph finds stuck, such as one calling a prototype nothing binds, has no behaviour to refine. -/

open Programs in
/-- Why a case disagrees with its verdict, if it does. -/
def caseProblem (c : Programs.Case) : Option String :=
  match c.lowered >>= fun lowered => do pure (lowered, ← Machine.ofLowered lowered), c.rejectRule with
  | .error d, some r => if d.rule == r then none else some s!"rejected {d}, expected [{r}]"
  | .error d, none => some s!"rejected {d}"
  | .ok _, some r => some s!"accepted, expected a rejection naming [{r}]"
  | .ok (lowered, machineProgram), none =>
    let m := lowered.module
    let roundTrip := !c.root.endsWith ".ir.doir" || match Parse.parseProgram c.source with
      | .ok p => Parse.roundTrips p
      | .error _ => false
    let missing := c.emits.find? fun (function, operation) =>
      !((m.functions.find? (·.name == function)).any fun f =>
        ((f.body.map regionOps).getD []).any (·.mnemonic == operation))
    let operationsValid := match Machine.lower machineProgram >>= fun v => (_root_.Mizu.compile v).mapError fun message => ({ rule := "MZ-Target", message } : Diag) with
      | .ok operations => operations.valid
      | .error _ => false
    if !roundTrip then some "the text does not read back the same (`[P-RoundTrip]`)"
    else if let some (function, operation) := missing then some s!"`{function}` does not emit `{operation}`"
    else if !operationsValid then some "the operation code is not valid (`[MZ-Valid]`)"
    else match m.functions.findIdx? (·.name == c.entry) with
    | none => if c.outcome.isSome then some s!"no function `{c.entry}`" else none
    | some f => c.schedules.findSome? fun schedule =>
      let mizu := Machine.runMachine machineProgram f c.arguments (host := c.host) (schedule := schedule)
      if !lowered.machine.isEmpty then
        match c.expected with
        | some expected => if shown mizu == expected then none else some s!"Mizu ran {shown mizu}, expected {expected}"
        | none => none
      else
        let graph := Doir.run m f c.arguments (host := c.host) (schedule := schedule)
        if c.expected.any (· != shown graph) then some s!"ran {shown graph}, expected {c.expected.getD []}"
        else if graph.1 matches .stuck _ then none
        else if c.outcome == some (Outcome.trapped .stackOverflow).render && mizu.1 != .trapped .stackOverflow then
          some s!"Mizu {mizu.1.render}, expected a stack overflow (`[H-Stack]`)"
        else if refines (mizu.1, mizu.2.toList) (graph.1, graph.2.toList) then none
        else some s!"Mizu {mizu.1.render}, graph {graph.1.render}"

/-- Why a corpus case fails: it disagrees with its verdict, as it is or with the files it imports written as `.bin.doir` (`[BIN-Import]`), or its program does not read back from a store (`[E-RoundTrip]`). -/
def corpusProblem (c : Programs.Case) : Option String :=
  if c.program?.any fun (program, surface) => !Entities.roundTrips program surface then some "the program does not read back from a store (`[E-RoundTrip]`)"
  else caseProblem c <|> (c.binary.bind caseProblem).map ("with its files as .bin.doir: " ++ ·)

/-- The DOIR files under `directory`, by their paths from it. -/
partial def sourcesUnder (directory : System.FilePath) (from_ : String := "") : IO (List (String × ByteArray)) := do
  let mut found := []
  for entry in (← directory.readDir).qsort (·.fileName < ·.fileName) do
    let path := from_ ++ entry.fileName
    if ← entry.path.isDir then found := found ++ (← sourcesUnder entry.path (path ++ "/"))
    else if path.endsWith ".doir" then found := found ++ [(path, ← IO.FS.readBinFile entry.path)]
  return found

/-- The corpus cases under `directory`, read and parsed: each `.doir` file, and each folder that has a `main` file. -/
def readCorpus (directory : System.FilePath) : IO (Array (Except String Programs.Case)) := do
  let entries := (← directory.readDir).qsort (·.fileName < ·.fileName)
  entries.filterMapM fun entry => do
    if ← entry.path.isDir then
      let files ← sourcesUnder entry.path
      let isMain (path : String) := path == "main.doir" || path == "main.ir.doir"
      let some (root, bytes) := files.find? (isMain ·.1) | return some (.error s!"{entry.fileName}: no main.doir or main.ir.doir")
      return some (Programs.Case.parse entry.fileName root ((String.fromUTF8? bytes).getD "") (files.filter (!isMain ·.1)))
    else if entry.fileName.endsWith ".doir" then
      return some (Programs.Case.parse entry.fileName entry.fileName (← IO.FS.readFile entry.path))
    else return none

end Doir.Examples
