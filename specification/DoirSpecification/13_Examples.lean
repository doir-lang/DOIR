import DoirSpecification.«09_Semantics»
import DoirSpecification.«12_Codec»

/-!
# Graph Examples

Each example is a small graph module, built directly rather than lowered from text, with the verdict the specification gives it: the graph verifier's (accept, or reject naming a rule) and, for accepted modules, the outcome of running it.
Most of the rejected ones break rules about regions and the state that lowering never breaks, such as a forked state or a value escaping its region, and that a pass rewriting the graph could.
They are checked when `lake build` runs (`#guard`), and `doir-reference --self-test` re-runs them through the `.bin.doir` codec.
They seed the conformance corpus: `doir-reference --emit-examples DIR` writes each as `<Tag>.<case>.{accept,reject}.bin.doir`.
The worked programs, as text, are in `06_Programs`.
-/

namespace Doir.Examples
open _root_.Mizu
open Doir

/-! ## A builder

Writing regions by hand means numbering every value and threading the state through every effectful node.
The builder does both: it hands out fresh value numbers, keeps the current state, and closes each region with the state it ends in.
Ill-formed examples, which the builder could not produce, are written as raw `Region.mk` and `Node` terms.
-/

structure B where
  next : VarId := 0
  nodes : Array Node := #[]
  state : VarId := 0
  /-- Set when the region ended in a tail call: its outputs are the region's results. -/
  tailOuts : Option (List VarId) := none

abbrev Build := ReaderT Module (StateM B)

def fresh : Build VarId := modifyGet fun b => (b.next, { b with next := b.next + 1 })

def emit (n : Node) : Build Unit := modify fun b => { b with nodes := b.nodes.push n }

/-- A simple node; returns its value outputs, threading the state if it takes it. -/
def node (o : Opcode) (ty : Ty) (arguments : List VarId := []) (immediates : List Int := []) :
    Build (List VarId) := do
  let types := (resultTys (← read) o ty immediates).toOption.getD []
  let outputs ← types.mapM fun _ => fresh
  if o.takesState then
    let state := (← get).state
    emit (.simple o ty (arguments ++ [state]) immediates outputs)
    modify fun b => { b with state := outputs.getLastD state }
    pure outputs.dropLast
  else
    emit (.simple o ty arguments immediates outputs)
    pure outputs

def operation (o : Opcode) (ty : Ty) (arguments : List VarId := []) (immediates : List Int := []) : Build VarId :=
  return (← node o ty arguments immediates).headD 0

def effect (o : Opcode) (ty : Ty) (arguments : List VarId := []) (immediates : List Int := []) : Build Unit :=
  discard (node o ty arguments immediates)

def k (ty : Ty) (n : Int) : Build VarId := operation (if ty matches .float _ then .fconst else .iconst) ty [] [n]

def tailCall (f : FuncId) (arguments : List VarId) : Build Unit := do
  let types := (resultTys (← read) .tailCall .void [f]).toOption.getD []
  let outputs ← types.mapM fun _ => fresh
  emit (.simple .tailCall .void (arguments ++ [(← get).state]) [f] outputs)
  modify fun b => { b with tailOuts := some outputs }

/-- A region taking `argTys` and the state, yielding `body`'s values and the state. -/
def region (argTys : List Ty) (body : List VarId → Build (List VarId)) : Build Region := do
  let saved ← get
  let arguments ← argTys.mapM fun _ => fresh
  let state ← fresh
  modify fun b => { b with nodes := #[], state, tailOuts := none }
  let values ← body arguments
  let b ← get
  set { b with nodes := saved.nodes, state := saved.state, tailOuts := saved.tailOuts }
  pure (.mk (arguments.zip argTys ++ [(state, .state)]) b.nodes.toList (b.tailOuts.getD (values ++ [b.state])))

/-- A gamma on `predicate` over `inputs` (of types `inTys`), threading the state. -/
def gamma (predicate : VarId) (cases : List Int) (inputs : List VarId) (inTys outTys : List Ty)
    (branches : List (List VarId → Build (List VarId))) : Build (List VarId) := do
  let registers ← branches.mapM (region inTys)
  let outputs ← outTys.mapM fun _ => fresh
  let state ← fresh
  emit (.gamma predicate cases (inputs ++ [(← get).state]) registers (outputs.zip outTys ++ [(state, .state)]))
  modify fun b => { b with state }
  pure outputs

/-- `if c then t else e`, the gamma with the single case 1. -/
def ite (c : VarId) (inputs : List VarId) (inTys outTys : List Ty)
    (t e : List VarId → Build (List VarId)) : Build (List VarId) :=
  gamma c [1] inputs inTys outTys [t, e]

/-- A do-while loop over `inputs`: `body` returns whether to go round again and the next values. -/
def loop (inputs : List VarId) (types : List Ty) (body : List VarId → Build (VarId × List VarId)) :
    Build (List VarId) := do
  let r ← region types fun xs => do let (c, next) ← body xs; pure (c :: next)
  let outputs ← types.mapM fun _ => fresh
  let state ← fresh
  emit (.theta (inputs ++ [(← get).state]) r (outputs.zip types ++ [(state, .state)]))
  modify fun b => { b with state }
  pure outputs

/-- A function definition: its signature and a builder for its body's result. -/
structure Def where
  name : String
  params : List Ty := []
  result : Ty := .void
  body : Option (List VarId → Build (Option VarId)) := none

/-- Build a module: signatures first, so bodies can call any function. -/
def mkModule (definitions : List Def) (types : List AggDef := []) (globals : List Global := []) :
    Module :=
  let sig (d : Def) : Function := { name := d.name, params := d.params, result := d.result }
  let sigs : Module := { types, globals, functions := definitions.map sig }
  let build (d : Def) (b : List VarId → Build (Option VarId)) : Region :=
    ((region d.params fun xs => do pure (← b xs).toList).run sigs).run' {}
  { sigs with functions := definitions.map fun d => { sig d with body := d.body.map (build d) } }

/-- A function definition, positionally. -/
def function (name : String) (params : List Ty) (result : Ty)
    (body : Option (List VarId → Build (Option VarId))) : Def :=
  { name, params, result, body }

def u (w : Nat) (n : Nat) : Value := .int w (BitVec.ofNat w n)
def s (w : Nat) (n : Int) : Value := .int w (BitVec.ofInt w n)

/-- A worked example: a module, an entry, arguments, and the expected verdict. -/
structure Case where
  /-- The rule the example is filed under, and a short name. -/
  tag : String
  name : String
  module : Module
  entry : FuncId := 0
  arguments : List Value := []
  /-- `none` when the verifier accepts; otherwise the rule it rejects with. -/
  rejectRule : Option String := none
  /-- The expected outcome of the run, for accepted modules. -/
  outcome : Option Outcome := none
  /-- The expected events, for accepted modules. -/
  events : List Event := []

def Case.verdict (c : Case) : Option String :=
  match verifyModule c.module with
  | .ok () => none
  | .error d => some d.rule

def Case.passes (c : Case) : Bool :=
  c.verdict == c.rejectRule &&
    match c.rejectRule, c.outcome with
    | none, some (.stuck r) =>
      -- A link error is not a behaviour to refine; compare it directly.
      (run c.module c.entry c.arguments).1 == .stuck r
    | none, some o =>
      let (o', evs) := run c.module c.entry c.arguments
      refines (o', evs.toList) (o, c.events) && refines (o, c.events) (o', evs.toList)
    | _, _ => true

/-! ## Theta: a loop with no stack cells

```
factorial(n: u64) -> u64:
  r = gamma (n == 0) [n, 1]
    branch 0 (n, one): yield one
    branch 1 (n, one):
      (i, acc) = theta (n, one):     // do-while
        acc' = acc * i
        i'   = i - 1
        again (i' != 0) with (i', acc')
      yield acc
  return r
```

A θ is a do-while loop, so a `while` is a γ around a θ: the γ skips the loop when it would run zero times.
-/

def factorial : Module := mkModule [function "factorial" [.u64] .u64 (some fun xs => do
    let n := xs.headD 0
    let one ← k .u64 1
    let zeroK ← k .u64 0
    let isZero ← operation .eq .u64 [n, zeroK]
    let r ← ite isZero [n, one] [.u64, .u64] [.u64]
      (fun ys => pure [ys.getD 1 0])
      (fun ys => do
        let outputs ← loop ys [.u64, .u64] fun zs => do
          let (i, acc) := (zs.getD 0 0, zs.getD 1 0)
          let acc' ← operation .mul .u64 [acc, i]
          let one ← k .u64 1
          let i' ← operation .sub .u64 [i, one]
          let zeroK ← k .u64 0
          let more ← operation .ne .u64 [i', zeroK]
          pure (more, [i', acc'])
        pure [outputs.getD 1 0])
    pure r.head?)]

def factorialCase : Case :=
  { tag := "RV-Theta", name := "factorial", module := factorial, arguments := [u 64 10],
    outcome := some (.returned (some (u 64 3628800))) }

def factorialZero : Case :=
  { tag := "RV-Gamma", name := "factorial_of_zero", module := factorial, arguments := [u 64 0],
    outcome := some (.returned (some (u 64 1))) }

/-! ## Integer rules -/

/-- `f(a, b) = a / b` at `i32`. -/
def divModule : Module := mkModule [function "divide" [.i32, .i32] .i32 (some fun xs => do return some (← operation .div .i32 xs))]

def divByZero : Case :=
  { tag := "N-Div", name := "zero_divisor_traps", module := divModule,
    arguments := [s 32 7, s 32 0], outcome := some (.trapped .divideByZero) }

def divIntMin : Case :=
  { tag := "N-Div", name := "int_min_by_minus_one_wraps", module := divModule,
    arguments := [s 32 (-2147483648), s 32 (-1)], outcome := some (.returned (some (s 32 (-2147483648)))) }

def divTruncates : Case :=
  { tag := "N-Div", name := "truncates_toward_zero", module := divModule,
    arguments := [s 32 (-7), s 32 2], outcome := some (.returned (some (s 32 (-3)))) }

/-- `f(x) = x << 33` at `u32`: the amount is taken modulo 32. -/
def shiftCase : Case :=
  { tag := "N-Shift", name := "amount_modulo_width",
    module := mkModule [function "shift" [.u32] .u32 (some fun xs => do return some (← operation .shl .u32 [xs.headD 0, ← k .u32 33]))],
    arguments := [u 32 1], outcome := some (.returned (some (u 32 2))) }

def literalTooWide : Case :=
  { tag := "V-Literal", name := "constant_out_of_range",
    module := mkModule [function "f" [] .u8 (some fun _ => some <$> k .u8 256)],
    rejectRule := some "V-Literal" }

def literalSignedPattern : Case :=
  { tag := "V-Literal", name := "ff_is_minus_one_on_i8",
    module := mkModule [function "f" [] (.int 8 true) (some fun _ => some <$> k (.int 8 true) 0xFF)],
    outcome := some (.returned (some (s 8 (-1)))) }

/-! ## Well-formedness

These are written as raw terms.
Value 0 is the parameter, the state is value 1. -/

/-- A function with a hand-written region. -/
def rawFn (name : String) (params : List Ty) (result : Ty) (body : Region) : Function :=
  { name, params, result, body := some body }

/-- A function `f(c : u1) -> u32` with the given region nodes and results. -/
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

/-- The join of an `if`: each branch yields its value as a gamma result. -/
def joinThroughOutputs : Case :=
  { tag := "RV-Gamma", name := "branches_yield_the_join_value",
    module := mkModule [function "f" [.u1] .u32 (some fun xs => do
        let r ← ite (xs.headD 0) [] [] [.u32]
          (fun _ => do pure [← k .u32 1]) (fun _ => do pure [← k .u32 2])
        pure r.head?)],
    arguments := [u 1 0], outcome := some (.returned (some (u 32 2))) }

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
    module := mkModule [function "f" [] .u32 (some fun _ => do
      return some (← operation .add .u32 [← k .u32 1, ← k .u8 1]))],
    rejectRule := some "WF-Type" }

def floatCompareInt : Case :=
  { tag := "N-Operand", name := "integer_compare_of_floats",
    module := mkModule [function "f" [] .u1 (some fun _ => do
      let x ← k (.float .f64) 0
      return some (← operation .eq (.float .f64) [x, x]))],
    rejectRule := some "N-Operand" }

/-! ## Memory -/

def pairTy : AggDef := { name := "pair", fields := [.u8, .u32] }

/-- Store a pair into a stack slot, load field 1 back through `field_ptr`. -/
def storeLoad : Case :=
  { tag := "MEM-Encode", name := "store_aggregate_load_field",
    module := mkModule (types := [pairTy]) [function "f" [] .u32 (some fun _ => do
      let p ← operation .alloca (.agg 0) [] [0]
      let v ← operation .aggMake (.agg 0) [← k .u8 7, ← k .u32 0xDEADBEEF]
      effect .store (.agg 0) [p, v] [0]
      let q ← operation .fieldPtr (.agg 0) [p] [1]
      return some (← operation .load .u32 [q] [0]))],
    outcome := some (.returned (some (u 32 0xDEADBEEF))) }

/-- Reading the padding of a stored aggregate reads memory never written. -/
def readPadding : Case :=
  { tag := "MEM-UB", name := "load_of_padding",
    module := mkModule (types := [pairTy]) [function "f" [] .u8 (some fun _ => do
      let p ← operation .alloca (.agg 0) [] [0]
      let v ← operation .aggMake (.agg 0) [← k .u8 7, ← k .u32 1]
      effect .store (.agg 0) [p, v] [0]
      let q ← operation .ptrAdd .ptr [p, ← k .i64 1]
      return some (← operation .load .u8 [q] [0]))],
    outcome := some (.undefined "load of memory that was never written") }

/-- A callee hands back a pointer to its own stack slot; using it is undefined. -/
def dangling : Case :=
  { tag := "MEM-UB", name := "pointer_to_returned_frame",
    module := mkModule [
      function "main" [] .u32 (some fun _ => do
          let p ← operation .call .ptr [] [1]
          return some (← operation .load .u32 [p] [0])),
      function "leak" [] .ptr (some fun _ => do
          let p ← operation .alloca .u32 [] [0]
          effect .store .u32 [p, ← k .u32 5] [0]
          return some p)],
    outcome := some (.undefined "access through a dangling pointer (its frame has returned)") }

def nullDeref : Case :=
  { tag := "MEM-UB", name := "load_through_null",
    module := mkModule [function "f" [] .u32 (some fun _ => do
      return some (← operation .load .u32 [← operation .nullptr .ptr] [0]))],
    outcome := some (.undefined "access through a null pointer") }

/-- A pointer stored in memory and loaded back keeps its provenance. -/
def pointerRoundTrip : Case :=
  { tag := "MEM-Ptr", name := "stored_pointer_keeps_provenance",
    module := mkModule [function "f" [] .u32 (some fun _ => do
      let p ← operation .alloca .u32 [] [0]
      effect .store .u32 [p, ← k .u32 42] [0]
      let pp ← operation .alloca .ptr [] [0]
      effect .store .ptr [pp, p] [0]
      let q ← operation .load .ptr [pp] [0]
      return some (← operation .load .u32 [q] [0]))],
    outcome := some (.returned (some (u 32 42))) }

/-- Pointers into different blocks subtract as addresses: pure nodes are never undefined. -/
def ptrDiffAcross : Case :=
  { tag := "IR-Pure", name := "ptr_diff_across_blocks_is_defined",
    module := mkModule [function "f" [] .u1 (some fun _ => do
      let p ← operation .alloca .u64 [] [0]
      let q ← operation .alloca .u64 [] [0]
      let d ← operation .ptrDiff .i64 [q, p]
      return some (← operation .gt .i64 [d, ← k .i64 0]))],
    outcome := some (.returned (some (u 1 1))) }

def readOnlyStore : Case :=
  { tag := "MEM-UB", name := "store_into_read_only_global",
    module := mkModule (globals := [{ name := "k", ty := .u32, init := [1, 0, 0, 0], readOnly := true }])
      [function "f" [] .void (some fun _ => do
        effect .store .u32 [← operation .globalAddr .ptr [] [0], ← k .u32 2] [0]
        return none)],
    outcome := some (.undefined "store into read-only static storage") }

def packedBitsTy : AggDef := { name := "bits", fields := [.u1, .int 2 false, .int 5 false], packed := true }

/-- A packed aggregate is stored as one little-endian bit string. -/
def packedStore : Case :=
  { tag := "S-Field", name := "packed_fields_share_a_byte",
    module := mkModule (types := [packedBitsTy]) [function "f" [] .u8 (some fun _ => do
      let p ← operation .alloca (.agg 0) [] [0]
      let v ← operation .aggMake (.agg 0) [← k .u1 1, ← k (.int 2 false) 2, ← k (.int 5 false) 3]
      effect .store (.agg 0) [p, v] [0]
      return some (← operation .load .u8 [p] [0]))],
    -- 1 | 2 << 1 | 3 << 3 = 0b00011101 = 29
    outcome := some (.returned (some (u 8 29))) }

/-! ## Calls -/

def recursion : Case :=
  { tag := "IR-Call", name := "recursive_sum",
    module := mkModule [function "sum" [.u32] .u32 (some fun xs => do
      let n := xs.headD 0
      let r ← ite (← operation .eq .u32 [n, ← k .u32 0]) [n] [.u32] [.u32]
        (fun _ => do pure [← k .u32 0])
        (fun ys => do
          let n := ys.headD 0
          let m ← operation .call .u32 [← operation .sub .u32 [n, ← k .u32 1]] [0]
          pure [← operation .add .u32 [n, m]])
      pure r.head?)],
    arguments := [u 32 100], outcome := some (.returned (some (u 32 5050))) }

/-- `count(n, acc) = n == 0 ? acc : become count(n - 1, acc + 1)`.
The tail call ends a gamma branch in tail position, and 100000 iterations run in constant space. -/
def countdown : Module :=
  mkModule [function "count" [.u64, .u64] .u64 (some fun xs => do
    let r ← ite (← operation .eq .u64 [xs.headD 0, ← k .u64 0]) xs [.u64, .u64] [.u64]
      (fun ys => pure [ys.getD 1 0])
      (fun ys => do
        let one ← k .u64 1
        tailCall 0 [← operation .sub .u64 [ys.getD 0 0, one], ← operation .add .u64 [ys.getD 1 0, one]]
        pure [])
    pure r.head?)]

def tailLoop : Case :=
  { tag := "B-Tail", name := "tail_call_in_a_branch_reuses_the_activation",
    module := countdown, arguments := [u 64 100000, u 64 0],
    outcome := some (.returned (some (u 64 100000))) }

def tailWrongType : Case :=
  { tag := "B-Tail", name := "tail_call_of_other_return_type",
    module := mkModule [
      function "f" [] .u64 (some fun _ => do tailCall 1 []; pure none),
      function "g" [] .u32 (some fun _ => some <$> k .u32 0)],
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

def indirectModule (argTy : Ty) : Module :=
  mkModule [
    function "main" [] .u32 (some fun _ => do
        let f ← operation .funcAddr .ptr [] [1]
        return some (← operation .callIndirect .u32 [f, ← k argTy 20])),
    function "double" [.u32] .u32 (some fun xs => do
        return some (← operation .add .u32 [xs.headD 0, xs.headD 0]))]

def indirect : Case :=
  { tag := "IR-Call", name := "call_through_function_address", module := indirectModule .u32,
    outcome := some (.returned (some (u 32 40))) }

def indirectMismatch : Case :=
  { tag := "MEM-UB", name := "indirect_call_of_wrong_signature", module := indirectModule .u64,
    outcome := some (.undefined "indirect call through a pointer to a function of another signature") }

/-- A prototype bound by the host: its calls are the observable events. -/
def externTrace : Case :=
  { tag := "H-Event", name := "extern_calls_are_observable",
    module := mkModule [
      function "main" [] .void (some fun _ => do
          effect .call .void [← k .u64 1] [1]
          effect .call .void [← k .u64 2] [1]
          return none),
      function "doir.trace" [.u64] .void none],
    outcome := some (.returned none),
    events := [.extern "doir.trace" [u 64 1] none, .extern "doir.trace" [u 64 2] none] }

def unboundExtern : Case :=
  { tag := "I-Extern", name := "unbound_prototype_is_a_link_error",
    module := mkModule [
      function "main" [] .void (some fun _ => do effect .call .void [] [1]; return none),
      function "missing" [] .void none],
    outcome := some (.stuck "[I-Extern] nothing is bound to prototype `missing`") }

/-- `std.switch`: a gamma with several cases and a default. -/
def switchModule : Module :=
  mkModule [function "f" [.i32] .i32 (some fun xs => do
    let r ← gamma (xs.headD 0) [-1, 5] [] [] [.i32]
      [fun _ => do pure [← k .i32 10], fun _ => do pure [← k .i32 20], fun _ => do pure [← k .i32 30]]
    pure r.head?)]

def switchCase : Case :=
  { tag := "RV-Gamma", name := "switch_selects_a_case", module := switchModule,
    arguments := [s 32 (-1)], outcome := some (.returned (some (s 32 10))) }

def switchDefault : Case :=
  { tag := "RV-Gamma", name := "switch_falls_to_the_default", module := switchModule,
    arguments := [s 32 7], outcome := some (.returned (some (s 32 30))) }

def gammaCaseCount : Case :=
  { tag := "RV-Node", name := "gamma_without_a_default",
    module := rawU32
      [.gamma 0 [1] [1] [.mk [(10, .state)] [] [10]] [(2, .state)],
       .simple .iconst .u32 [] [0] [3]]
      [3, 2],
    rejectRule := some "RV-Node" }

def unreachableTraps : Case :=
  { tag := "Trap", name := "unreachable_traps",
    module := mkModule [function "f" [] .void (some fun _ => do effect .trap .void; return none)],
    outcome := some (.trapped .unreachable) }

/-- Events before a trap are still observed. -/
def traceThenTrap : Case :=
  { tag := "H-Event", name := "events_before_a_trap_are_kept",
    module := mkModule [
      function "main" [] .void (some fun _ => do
          effect .call .void [← k .u64 7] [1]
          effect .trap .void
          return none),
      function "doir.trace" [.u64] .void none],
    outcome := some (.trapped .unreachable),
    events := [.extern "doir.trace" [u 64 7] none] }

/-! ## Floats -/

/-- `0.0 / 0.0` is NaN; `fne` of NaN with itself is true. -/
def nanCompare : Case :=
  { tag := "N-Float", name := "nan_is_not_equal_to_itself",
    module := mkModule [function "f" [] .u1 (some fun _ => do
      let z ← k (.float .f64) 0
      let n ← operation .fdiv (.float .f64) [z, z]
      return some (← operation .fne (.float .f64) [n, n]))],
    outcome := some (.returned (some (u 1 1))) }

def floatToIntNaN : Case :=
  { tag := "N-FloatConvert", name := "nan_to_integer_traps",
    module := mkModule [function "f" [] .i32 (some fun _ => do
      let z ← k (.float .f64) 0
      return some (← operation .fToI .i32 [← operation .fdiv (.float .f64) [z, z]]))],
    outcome := some (.trapped .invalidConversion) }

def floatToIntTruncates : Case :=
  { tag := "N-FloatConvert", name := "truncates_toward_zero",
    -- -2.75 as an f64 bit pattern
    module := mkModule [function "f" [] .i32 (some fun _ => do
      return some (← operation .fToI .i32 [← k (.float .f64) 0xC006000000000000]))],
    outcome := some (.returned (some (s 32 (-2)))) }

/-! ## Target legality -/

def aggValueReturn : Module :=
  mkModule (types := [pairTy]) [function "f" [] (.agg 0) (some fun _ => do
    return some (← operation .aggMake (.agg 0) [← k .u8 1, ← k .u32 2]))]

#guard (checkLegal .interpreter aggValueReturn).toOption.isSome
#guard (match checkLegal .x86_64 aggValueReturn with | .error d => d.rule == "T-Legal" | .ok _ => false)
#guard (match checkLegal { TargetProfile.x86_64 with retired := [1] } indirect.module with
        | .error d => d.rule == "L-Erase" | .ok _ => false)

/-! ## The example table -/

def all : List Case :=
  [factorialCase, factorialZero, divByZero, divIntMin, divTruncates, shiftCase,
   literalTooWide, literalSignedPattern, useAcrossRegions, captureFromOutside,
   joinThroughOutputs, doubleDef, branchWrongType, stateUsedTwice, stateDropped,
   pureWithState, mixedOperands, floatCompareInt, storeLoad, readPadding, dangling,
   nullDeref, pointerRoundTrip, ptrDiffAcross, readOnlyStore, packedStore, recursion,
   tailLoop, tailWrongType, tailNotLast, tailInTheta, indirect, indirectMismatch,
   externTrace, unboundExtern, switchCase, switchDefault, gammaCaseCount,
   unreachableTraps, traceThenTrap, nanCompare, floatToIntNaN, floatToIntTruncates]

-- A function, not a constant, and kept out of closed-term extraction: a compiled program computes its constants when it starts, and these run every example.
set_option compiler.extract_closed false in
/-- The cases that fail, with what the verifier and the run actually said. -/
def failures (_ : Unit) : List String :=
  all.filter (!·.passes) |>.map fun c =>
    s!"{c.tag}.{c.name}: verdict {c.verdict}, run {(run c.module c.entry c.arguments).1.render}"

#guard failures () == []
#guard all.all fun c => roundTrips c.module

end Doir.Examples
