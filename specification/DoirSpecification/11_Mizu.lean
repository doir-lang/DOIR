import DoirSpecification.«10_Machine»
import DoirSpecification.Proofs.Refine
import MizuSpecification.«05_Valid»

/-!
# Mizu, DOIR's Abstract Machine

Mizu is the machine every DOIR program can run on.
Its production implementation is engine #1, a direct-threaded interpreter that runs compile-time code and serves as a portable fallback.
Its specification is Lean Mizu, the `MizuSpecification` package of the Mizu repository, which knows nothing of DOIR:

- `00_Numeric`, the arithmetic both share, and `01_MemoryModel`, the memory model (`[MM-*]`) DOIR's atomics and threads follow;
- `02_Instructions`, the 69 instructions and their 16-byte slots (`[MZ-Inst]`, `[MZ-Slot]`);
- `03_Machine`, what an instruction does (`[MZ-Execute]`), threads and the scheduler (`[MZ-Thread]`), and the two forms of Mizu code: slot code (`[MZ-Step]`), what engines run, and virtual code (`[MZ-Virtual]`), Mizu's instructions over unlimited registers with abstract calls;
- `04_Target`, the compiler from virtual code to slot code (`[MZ-Target]`): register allocation and the calling convention.

DOIR's machine tier is Mizu's virtual code (`[M-Lower]`, `10_Machine`).
This module joins the chain end to end, graph → machine tier → virtual code → slot code, checks it on every worked program under every schedule, and states the end goal.
-/

namespace Doir.Mizu
open Doir Doir.Machine

/-- **[M-Mizu] A Mizu program of DOIR**: the module it is the code of, its virtual code, and the slot code Mizu's target makes of that. -/
structure Program where
  module : Module
  virtual : _root_.Mizu.VirtualProgram
  slots : _root_.Mizu.SlotProgram

/-- The Mizu program of a machine program: `[M-Lower]`, then `[MZ-Target]`. -/
def compile (p : MProgram) : Check Program := do
  let virtual ← lower p
  match _root_.Mizu.compile virtual with
  | .ok slots => pure { module := p.module, virtual, slots }
  | .error message => fail "MZ-Target" message

/-- **[M-MizuRun] Running a function's slot code.**
Its arguments go in `a0`, `a1`, …; a function returning an aggregate is given, before them, the address of space for it below the stack (`[M-Lower]`).
The ending reads back as `[M-Run]` reads the virtual code's. -/
def run (program : Program) (f : FuncId) (arguments : List Value) (fuel : Nat := 60000000)
    (host : Host := defaultHost)
    (schedule : Schedule := roundRobin) : Outcome × Array Event :=
  let m := program.module
  match m.function? f with
  | none => (.stuck s!"[MZ-Run] there is no function {f}", #[])
  | some function =>
    match entrySetup m function arguments with
    | none => (.stuck "[MZ-Run] the arguments do not fit the entry's parameters", #[])
    | some (resultAddress, stackPointer, words) =>
      outcomeOf m function resultAddress
        (_root_.Mizu.runCompiled program.slots program.virtual f words stackPointer fuel
          (mizuHost m host) schedule)

/-! ## Lockstep with the graph semantics

**[MZ-Refine] Mizu refines the graph.**
For every accepted worked program, its virtual code is well formed (`[MZ-VirtualWellFormed]`), so its slot code is valid by `[MZ-TargetValid]` and a trusted runtime may skip validating it; the lockstep still checks that the slot code is valid (`[MZ-Valid]`), so it never faults (`[MZ-Safe]`), and under every schedule the program lists, the slot code of its `[M-Select]` machine code ends as its virtual code does (`[MZ-TargetRefines]`), with the same events, and so refines running the graph (`[Refine]`, with `[M-Refine]`).
The lockstep checks two links, slot code identical to virtual code and slot code refining the graph, and `[MZ-RefineChain]` proves they give the third, virtual code refining the graph, so the chain graph → machine tier → virtual code → slot code composes.
Threaded programs included: slot code pauses where virtual code and the graph semantics do (`[MZ-Thread]`).
A program the graph says is undefined is exempt from the identical-ending check: slot code and virtual code lay out stack frames differently, so an access outside its block can trap `outOfBounds` in one and land in a frame in the other, and both refine undefined behaviour; the lockstep then checks each against the graph on its own.
A program whose stated outcome is a stack overflow must overflow on Mizu too (`[H-Stack]`), since `[Refine]` alone would accept running out of fuel there. -/

def lockstepCase (c : Programs.Case) : Option String :=
  match c.verdict, c.rejectRule with
  | .ok m, none =>
    match m.functions.findIdx? (·.name == c.entry) with
    | none => none
    | some f =>
      match ofLowered { module := m, table := {}, machine := [] } >>= fun p => do pure (p, ← compile p) with
      | .error d => some s!"{c.tag}.{c.name}: no Mizu code: {d}"
      | .ok (machineProgram, program) =>
        if !program.virtual.wellFormed then some s!"{c.tag}.{c.name}: the virtual code is not well formed (`[MZ-VirtualWellFormed]`)" else
        if !program.slots.valid then some s!"{c.tag}.{c.name}: the slot code is not valid (`[MZ-Valid]`)" else
        c.schedules.findSome? fun schedule =>
          let specification := Doir.run m f c.arguments (host := c.host) (schedule := schedule)
          let virtual := runMachine machineProgram f c.arguments (host := c.host) (schedule := schedule)
          let slots := run program f c.arguments (host := c.host) (schedule := schedule)
          let graphUndefined := match specification.1 with | .undefined _ => true | _ => false
          if !graphUndefined && !identicalRuns (slots.1, slots.2.toList) (virtual.1, virtual.2.toList) then
            some s!"{c.tag}.{c.name}: slot code {slots.1.render}, virtual code {virtual.1.render}"
          else if c.outcome == some (.trapped .stackOverflow) && slots.1 != .trapped .stackOverflow then
            some s!"{c.tag}.{c.name}: Mizu {slots.1.render}, expected a stack overflow (`[H-Stack]`)"
          else if !refines (virtual.1, virtual.2.toList) (specification.1, specification.2.toList) then
            some s!"{c.tag}.{c.name}: virtual code {virtual.1.render}, graph {specification.1.render}"
          else if refines (slots.1, slots.2.toList) (specification.1, specification.2.toList) then none
          else some s!"{c.tag}.{c.name}: Mizu {slots.1.render}, graph {specification.1.render}"
  | _, _ => none

/-- **[MZ-RefineChain] The lockstep's links compose.**
Slot code that ends exactly as virtual code does (`identicalRuns`, which is equality by `identicalRuns_iff`) refines the graph exactly when the virtual code does.
So when the lockstep finds the slot code identical to the virtual code and refining the graph, the virtual code, which is the machine tier (`[M-Lower]`), refines the graph too, and conversely a virtual run that refines the graph makes every identical slot run refine it.
Threaded runs compose the same way (`refinesThreaded_identical`), and a chain through a run that returned or trapped other than by overflowing its stack, or through runs none of which ran out of fuel or, past the first, overflowed, composes by `[Refine-Order]`. -/
theorem refineChain (slots virtual graph : Outcome × List Event) (same : identicalRuns slots virtual = true) :
    refines slots graph = refines virtual graph := by
  rw [(identicalRuns_iff _ _).1 same]

/-- `[MZ-RefineChain]`, as the lockstep uses it: its two checks on a schedule give the virtual code's refinement of the graph. -/
theorem lockstepRefines {slots virtual graph : Outcome × List Event}
    (checked : (identicalRuns slots virtual && refines slots graph) = true) :
    refines virtual graph = true ∧ refines slots graph = true := by
  simp only [Bool.and_eq_true] at checked
  exact ⟨refineChain slots virtual graph checked.1 ▸ checked.2, checked.2⟩

/-- Machine-tier programs run on Mizu's slot code with the outcome they state. -/
def machineCase (c : Machine.Case) : Option String :=
  match c.rejectRule, c.outcome with
  | none, some want =>
    match Machine.checkSource c.source >>= compile with
    | .error d => some s!"T-Machine.{c.name}: no Mizu code: {d}"
    | .ok p =>
      if !p.virtual.wellFormed then some s!"T-Machine.{c.name}: the virtual code is not well formed (`[MZ-VirtualWellFormed]`)" else
      if !p.slots.valid then some s!"T-Machine.{c.name}: the slot code is not valid (`[MZ-Valid]`)" else
      match p.module.functions.findIdx? (·.name == c.entry) with
      | none => some s!"T-Machine.{c.name}: no function `{c.entry}`"
      | some f =>
        let o := (run p f c.arguments).1
        if refines (o, []) (want, []) then none
        else some s!"T-Machine.{c.name}: Mizu {o.render}, expected {want.render}"
  | _, _ => none

-- `lake exe doir-reference --self-test` runs both checks on every case, compiled: the interpreter behind `#guard` is slow over slot code's byte-addressed memory.

/-! ## The end goal

`roadmap.md` §4.1 states what certified DOIR will prove: for any `.ir.doir` program, every binary `bin/doir --certified` emits refines the Lean specification's meaning of that program.
This section states it as a Lean proposition with no proof yet.
Later designs are checked against it: a choice that would make it false, or unprovable, is a design error now rather than a surprise in the certification phase. -/

/-- **[Goal-Meaning] What a program means.**
The specification's run of function `f` of the program `source` on `arguments` with `fuel` steps and `host`, as `doir-reference` runs it: on the graph semantics, or on the machine tier when the program has machine-tier code (`[M-Run]`).
`none` when the program is rejected; it has no meaning. -/
def meaning (source : String) (f : FuncId) (arguments : List Value) (fuel : Nat) (host : Host) :
    Option (Outcome × List Event) :=
  match (Parse.parseProgram source).mapError Lower.tagged >>= Lower.lowerProgramFull with
  | .error _ => none
  | .ok lowered =>
    match Machine.ofLowered lowered with
    | .error _ => none
    | .ok machineProgram =>
      let (outcome, events) :=
        if lowered.machine.isEmpty then Doir.run lowered.module f arguments fuel host
        else Machine.runMachine machineProgram f arguments fuel host
      some (outcome, events.toList)

/-- A compilation target: the binaries it runs and the model that runs them.
For the native backend the model is the trusted base of §4.1 (the Sail x86-64 model, the loader and the hardware); for Mizu it is `11_Mizu`'s `run`. -/
structure Target where
  Binary : Type
  run : Binary → FuncId → List Value → (fuel : Nat) → Host → Outcome × List Event

/-- **[Goal-Certified] The end goal.**
`compile` is certified for `target` when every binary it emits refines the meaning of its program (`[Refine]`): for every function, arguments and host, and every amount of fuel the specification is given, some amount of fuel makes the binary's run refine the specification's.
A program the specification finishes, the binary finishes the same way with the same events; a program the specification has not finished yet, the binary has done nothing that disagrees with so far.
A program the specification rejects has no meaning, so `compile` may do anything with it. -/
def Certified (target : Target) (compile : String → Option target.Binary) : Prop :=
  ∀ (source : String) (binary : target.Binary), compile source = some binary →
    ∀ (f : FuncId) (arguments : List Value) (host : Host) (fuel : Nat) specification,
      meaning source f arguments fuel host = some specification →
      ∃ fuel', refines (target.run binary f arguments fuel' host) specification = true

/-- Mizu as a target: its binaries are Mizu programs, run by `run`. -/
def mizuTarget : Target :=
  { Binary := Program,
    run := fun program f arguments fuel host =>
      let (outcome, events) := run program f arguments fuel host
      (outcome, events.toList) }

/-- The Mizu compiler of this specification: read, lower, select the machine tier (`[M-Select]`), then Mizu virtual code (`[M-Lower]`) and slot code (`[MZ-Target]`). -/
def mizuCompile (source : String) : Option Program :=
  match (Parse.parseProgram source).mapError Lower.tagged >>= Lower.lowerProgramFull
      >>= Machine.ofLowered >>= compile with
  | .ok program => some program
  | .error _ => none

/-- **[Goal-Mizu]** The end goal for the chain this specification already has.
The Mizu lockstep of `doir-reference --self-test` checks one instance of it per worked program; the proof is the certification phase's (`roadmap.md` §4.3). -/
def mizuCertified : Prop := Certified mizuTarget mizuCompile


end Doir.Mizu
