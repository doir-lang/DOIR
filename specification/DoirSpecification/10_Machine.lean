import DoirSpecification.«06_Programs»
import MizuSpecification.«03_Machine»

/-!
# The Machine Tier

Level 0 is where DOIR meets assembly: labels, jumps and registers (`[B-Label]`, `[REG-Share]`).
A backend's code is a straight list of instructions over registers, with no regions, no γ and no θ, and its control flow is jumps to labels.
This module gives that tier a meaning and connects it to the graph:

- `MInst` is one machine instruction, `MFunction` a function's code, and `MProgram` a module whose functions are machine code, prototypes, or both.
- `[M-Lower]` makes Mizu virtual code (`[MZ-Virtual]`) of a machine program, and `[M-Run]` runs it: machine code means what Mizu does with it, so DOIR's lowest tier and Mizu's instruction set are one language, Mizu's target (`[MZ-Target]`) adding only register allocation and the calling convention.
- `[M-Select]` is the backend from the graph to machine code: a γ becomes a compare and a conditional jump per case, a θ a label and a jump back with parallel moves.
- `[T-Machine]` reads a machine-tier body of a `.ir.doir` program: each binding is a register, `compiler.assembler.place_label` places a label, `compiler.assembler.jump_to` and `compiler.assembler.jump_to_if` jump to one, and `compiler.assembler.share_register` makes two bindings one register.
- `[WF-Order]` and `[M-Term]` are what a machine function must satisfy: every register is written on every path before it is read, and no path runs off the end.

The lockstep at the end checks `[M-Select]` and `[M-Lower]` against `09_Semantics` on every accepted worked program: the machine engine refines the graph semantics (`[Refine]`).
-/

namespace Doir.Machine
open _root_.Mizu
open Doir Doir.Syntax

/-- A register.
Registers are numbered per function. -/
abbrev Reg := Nat

/-- **[M-Inst] A machine instruction.**

- `operation operation ty arguments immediates destination`: an operation with no control flow, by `[IR-Exec]`; it writes its value, if it has one, to `destination`.
  Effects are ordered by position, so there is no state operand.
- `call f arguments destination`, `callIndirect ty target arguments destination`: a call; `ty` is the result type an indirect call expects (`[MEM-UB]`).
- `tailCall f arguments`, `tailCallIndirect ty target arguments`: replace the function with `f`, or with the function `target` points to, checked as `callIndirect` checks it (`[B-Tail]`).
- `ret r`: returns `r`, or nothing.
- `label l`: a position jumps may name; it does nothing.
- `jump l`, `jumpIf c l`: continue at label `l`, always or when the `u1` in `c` is 1.
- `move destination source`: copy a register. -/
inductive MInst where
  | operation (operation : Opcode) (ty : Ty) (arguments : List Reg) (immediates : List Int) (destination : Option Reg)
  | call (f : FuncId) (arguments : List Reg) (destination : Option Reg)
  | callIndirect (ty : Ty) (target : Reg) (arguments : List Reg) (destination : Option Reg)
  | tailCall (f : FuncId) (arguments : List Reg)
  | tailCallIndirect (ty : Ty) (target : Reg) (arguments : List Reg)
  | ret (r : Option Reg)
  | label (l : Nat)
  | jump (l : Nat)
  | jumpIf (c : Reg) (l : Nat)
  | move (destination source : Reg)
  deriving Repr, Inhabited, BEq

def MInst.uses : MInst → List Reg
  | .operation _ _ arguments _ _ => arguments
  | .call _ arguments _ => arguments
  | .callIndirect _ t arguments _ => t :: arguments
  | .tailCall _ arguments => arguments
  | .tailCallIndirect _ t arguments => t :: arguments
  | .ret r => r.toList
  | .jumpIf c _ => [c]
  | .move _ s => [s]
  | .label _ | .jump _ => []

def MInst.definitions : MInst → List Reg
  | .operation _ _ _ _ d | .call _ _ d | .callIndirect _ _ _ d => d.toList
  | .move d _ => [d]
  | _ => []

def MInst.render : MInst → String
  | .operation o ty arguments immediates destination =>
    (match destination with | some d => s!"r{d} = " | none => "") ++
      s!"{repr o} {repr ty} {arguments.map (s!"r{·}")} {immediates}"
  | .call f arguments destination => (match destination with | some d => s!"r{d} = " | none => "") ++ s!"call f{f} {arguments.map (s!"r{·}")}"
  | .callIndirect _ t arguments destination =>
    (match destination with | some d => s!"r{d} = " | none => "") ++ s!"call_indirect r{t} {arguments.map (s!"r{·}")}"
  | .tailCall f arguments => s!"tail_call f{f} {arguments.map (s!"r{·}")}"
  | .tailCallIndirect _ t arguments => s!"tail_call_indirect r{t} {arguments.map (s!"r{·}")}"
  | .ret r => s!"ret {r.map (s!"r{·}")}"
  | .label l => s!"L{l}:"
  | .jump l => s!"jump L{l}"
  | .jumpIf c l => s!"jump_if r{c} L{l}"
  | .move d s => s!"r{d} = r{s}"

/-- A function's machine code: its parameter registers, every register's type, and its instructions. -/
structure MFunction where
  params : List Reg
  regTys : List (Reg × Ty)
  code : Array MInst
  deriving Inhabited

/-- A machine program: the module it is the code of (its types, statics and function signatures), and each function's machine code, or `none` for a prototype the host binds (`I-Extern`). -/
structure MProgram where
  module : Module
  code : Array (Option MFunction)

/-- Where each label is. -/
def labelTable (code : Array MInst) : _root_.Std.HashMap Nat Nat :=
  code.toList.zipIdx.foldl (fun h (i, programCounter) => match i with | .label l => h.insert l programCounter | _ => h) {}

/-! ## The machine tier is Mizu's virtual code

Machine code means what the Mizu virtual code `[M-Lower]` makes from it does (`[MZ-Virtual]`): DOIR's machine tier is Mizu's instruction set over virtual registers, with calls, returns and thread starts left abstract, and the Mizu target (`[MZ-Target]`) adds register allocation and the calling convention. -/

abbrev MizuRegister := _root_.Mizu.Register
abbrev MizuInstruction := _root_.Mizu.Instruction

/-- **[M-Value] A register holds a scalar in its low bits, the rest zero.**
A pointer is its address.
Reading a register as a graph value of type `t` takes its low bits; a pointer becomes a pointer that is null exactly when the address is 0, since `[Refine]` compares pointers only by whether they are null. -/
def valueOf (t : Ty) (bits : BitVec 64) : Value :=
  match t with
  | .int w _ => .int w (BitVec.ofNat w bits.toNat)
  | .float f => .float f (BitVec.ofNat f.width bits.toNat)
  | .ptr => .ptr ⟨if bits == 0 then 0 else 1, bits.toNat⟩
  | _ => .state

def bitsOf : Value → BitVec 64
  | .int _ b => BitVec.ofNat 64 b.toNat
  | .float _ b => BitVec.ofNat 64 b.toNat
  | .ptr p => if p.block == 0 then 0 else BitVec.ofInt 64 p.offset
  | _ => 0

def isAggregate : Ty → Bool
  | .agg _ => true
  | _ => false

/-- The scalar a register of type `t` holds: a pointer is a 64-bit word. -/
def scalarOf : Ty → Option _root_.Mizu.Scalar
  | .int w s => some (.integer w s)
  | .float f => some (.float f)
  | .ptr => some _root_.Mizu.Scalar.word
  | _ => none

def tyOfScalar : _root_.Mizu.Scalar → Ty
  | .integer w s => .int w s
  | .float f => .float f

/-- What lowering one function needs: the module, its registers' types, where functions and statics are, the register holding the address an aggregate result goes to, the storage for aggregate results nobody reads, and the first label lowering may add, past every label of the machine code. -/
structure LowerContext where
  module : Module
  types : _root_.Std.HashMap Reg Ty
  functionAddresses : Array Nat
  globalAddresses : Array Nat
  resultAddress : MizuRegister
  discard : MizuRegister
  labelBase : Nat := 0

structure LowerState where
  code : Array _root_.Mizu.Virtual := #[]
  next : Nat

abbrev Lowering := StateT LowerState Check

def lowerFail {α : Type} (rule message : String) : Lowering α := StateT.lift (fail rule message)
def lowerCheck {α : Type} (c : Check α) : Lowering α := StateT.lift c

def emitVirtual (v : _root_.Mizu.Virtual) : Lowering Unit := modify fun s => { s with code := s.code.push v }
def emitMizu (i : MizuInstruction) : Lowering Unit := emitVirtual (.instruction i)
def freshRegister : Lowering MizuRegister := modifyGet fun s => (s.next, { s with next := s.next + 1 })

-- [MEM-Stack] The semantics' bound on a stack is Mizu's.
#guard threadStackBytes == _root_.Mizu.stackBytes

/-- A label no other instruction of the function uses: past the machine code's labels, numbered by a fresh register. -/
def LowerContext.freshLabel (c : LowerContext) : Lowering Nat := do pure (c.labelBase + (← freshRegister))

/-- Machine register `r` is Mizu virtual register `r + 1`, since `x0` is zero. -/
def virtual (r : Reg) : MizuRegister := r + 1

def wordModifier : _root_.Mizu.Modifier := .scalar _root_.Mizu.Scalar.word

def LowerContext.typeOf (c : LowerContext) (r : Reg) : Lowering Ty :=
  match c.types[r]? with
  | some t => pure t
  | none => lowerFail "M-Lower" s!"register r{r} has no type"

def LowerContext.scalar (_c : LowerContext) (t : Ty) : Lowering _root_.Mizu.Scalar :=
  match scalarOf t with
  | some s => pure s
  | none => lowerFail "M-Lower" s!"a {repr t} is not a scalar"

def LowerContext.bytes (c : LowerContext) (t : Ty) : Lowering Nat := lowerCheck (c.module.storageBytes t)

/-- Copy the `t` at the address in `source` to the address in `destination`. -/
def LowerContext.copy (c : LowerContext) (t : Ty) (destination source : MizuRegister) : Lowering Unit := do
  emitMizu { opcode := .copy, d := destination, a := source, immediate := ← c.bytes t }

/-- Make `r` a 64-bit word: a signed integer narrower than 64 bits is sign-extended, as a pointer offset or an index is (`[MEM-Ptr]`). -/
def LowerContext.signed64 (c : LowerContext) (r : Reg) : Lowering MizuRegister := do
  match ← c.typeOf r with
  | .int w true =>
    if w < 64 then
      let t ← freshRegister
      emitMizu { opcode := .extend, modifier := .scalar (.integer w true), d := t, a := virtual r }
      pure t
    else pure (virtual r)
  | _ => pure (virtual r)

/-- Store field `k` of aggregate type `i`, held in `value`, into the aggregate at `base`.
A packed field is masked into its bits. -/
def LowerContext.storeField (c : LowerContext) (i k : Nat) (base : MizuRegister) (value : Reg) : Lowering Unit := do
  let some d := c.module.agg? i | lowerFail "M-Lower" s!"there is no aggregate {i}"
  let layout ← lowerCheck (c.module.aggLayout i)
  let some fieldType := d.fields[k]? | lowerFail "M-Lower" "no such field"
  let some offset := layout.offsets[k]? | lowerFail "M-Lower" "no such field"
  if d.packed then
    let bytes := layout.layout.storage / 8
    let width := (← lowerCheck (c.module.layout fieldType)).size
    if bytes > 8 || isAggregate fieldType then
      lowerFail "M-Lower" "Mizu packs aggregates of scalars into at most 64 bits"
    let storage : _root_.Mizu.Modifier := .scalar (.integer (8 * bytes) false)
    let maskBits : Nat := (2 ^ 64 - 1) - (2 ^ width - 1) * 2 ^ offset
    let whole ← freshRegister
    let mask ← freshRegister
    let field ← freshRegister
    let shift ← freshRegister
    emitMizu { opcode := .load, modifier := storage, d := whole, a := base }
    emitMizu { opcode := .loadImmediate, d := mask, immediate := maskBits }
    emitMizu { opcode := .and, modifier := wordModifier, d := whole, a := whole, b := mask }
    emitMizu { opcode := .loadImmediate, d := shift, immediate := offset }
    emitMizu { opcode := .shiftLeft, modifier := wordModifier, d := field, a := virtual value, b := shift }
    emitMizu { opcode := .or, modifier := wordModifier, d := whole, a := whole, b := field }
    emitMizu { opcode := .store, modifier := storage, a := base, b := whole }
  else
    let address ← freshRegister
    emitMizu { opcode := .addImmediate, d := address, a := base, immediate := offset / 8 }
    if isAggregate fieldType then c.copy fieldType address (virtual value)
    else
      let s ← c.scalar fieldType
      emitMizu { opcode := .store, modifier := .scalar (.integer (8 * s.bytes) false), a := address, b := virtual value }

/-- The Mizu instructions of one operation. -/
def LowerContext.operation (c : LowerContext) (operation : Opcode) (ty : Ty) (arguments : List Reg)
    (immediates : List Int) (destination : Option Reg) : Lowering Unit := do
  let d := (destination.map virtual).getD _root_.Mizu.zero
  let v := virtual
  let integerArithmetic : Option _root_.Mizu.Opcode := match operation with
    | .add => some .add | .sub => some .subtract | .mul => some .multiply | .div => some .divide
    | .rem => some .remainder | .and => some .and | .or => some .or | .xor => some .xor
    | .shl => some .shiftLeft | .shr => some .shiftRight | .rotl => some .rotateLeft
    | .rotr => some .rotateRight | _ => none
  let floatArithmetic : Option _root_.Mizu.Opcode := match operation with
    | .fadd => some .floatAdd | .fsub => some .floatSubtract | .fmul => some .floatMultiply
    | .fdiv => some .floatDivide | .feq => some .floatEqual | .fne => some .floatNotEqual
    | .flt => some .floatLess | .fle => some .floatLessEqual | _ => none
  let atomic : Option _root_.Mizu.Opcode := match operation with
    | .atomicLoad => some .atomicLoad | .atomicStore => some .atomicStore | .atomicAdd => some .atomicAdd
    | .atomicSubtract => some .atomicSubtract | .atomicAnd => some .atomicAnd | .atomicOr => some .atomicOr
    | .atomicXor => some .atomicXor | .atomicExchange => some .atomicExchange
    | .atomicMinimum => some .atomicMinimum | .atomicMaximum => some .atomicMaximum
    | .atomicCompareExchange => some .atomicCompareExchange | .atomicFloatAdd => some .atomicFloatAdd
    | .atomicFloatSubtract => some .atomicFloatSubtract | _ => none
  match operation, arguments, immediates, integerArithmetic, floatArithmetic, atomic with
  | _, a :: rest, [o], _, _, some mizu =>
    let some ordering := orderingOfImmediate o | lowerFail "M-Lower" "an atomic takes an ordering"
    let s ← c.scalar ty
    let modifier : _root_.Mizu.Modifier := .atomic s ordering
    match rest with
    | [] => emitMizu { opcode := mizu, modifier, d, a := v a }
    | [b] => emitMizu { opcode := mizu, modifier, d, a := v a, b := v b }
    | [b, e] => emitMizu { opcode := mizu, modifier, d, a := v a, b := v b, c := v e }
    | _ => lowerFail "M-Lower" "an atomic takes at most three operands"
  | _, [a, b], _, some mizu, _, _ => emitMizu { opcode := mizu, modifier := .scalar (← c.scalar ty), d, a := v a, b := v b }
  | _, [a, b], _, _, some mizu, _ => emitMizu { opcode := mizu, modifier := .scalar (← c.scalar ty), d, a := v a, b := v b }
  | .iconst, [], [k], _, _, _ | .fconst, [], [k], _, _, _ =>
    let s ← c.scalar ty
    emitMizu { opcode := .loadImmediate, d, immediate := (BitVec.ofInt s.width k).toNat }
  | .nullptr, [], _, _, _, _ => emitMizu { opcode := .add, modifier := wordModifier, d }
  | .eq, [a, b], _, _, _, _ | .ne, [a, b], _, _, _, _ | .lt, [a, b], _, _, _, _ | .le, [a, b], _, _, _, _
  | .gt, [a, b], _, _, _, _ | .ge, [a, b], _, _, _, _ =>
    let modifier : _root_.Mizu.Modifier := .scalar (← c.scalar ty)
    -- `[N-Compare]`: greater is less with the operands exchanged.
    let (mizu, x, y) : _root_.Mizu.Opcode × Reg × Reg := match operation with
      | .eq => (.equal, a, b) | .ne => (.notEqual, a, b) | .lt => (.less, a, b)
      | .le => (.lessEqual, a, b) | .gt => (.less, b, a) | _ => (.lessEqual, b, a)
    emitMizu { opcode := mizu, modifier, d, a := v x, b := v y }
  | .addOverflows, [a, b], _, _, _, _ | .subOverflows, [a, b], _, _, _, _ | .mulOverflows, [a, b], _, _, _, _ =>
    let mizu : _root_.Mizu.Opcode := match operation with
      | .addOverflows => .add | .subOverflows => .subtract | _ => .multiply
    emitMizu { opcode := mizu, modifier := .scalar (← c.scalar ty), d := ← freshRegister, a := v a, b := v b, c := d }
  | .neg, [a], _, _, _, _ => emitMizu { opcode := .subtract, modifier := .scalar (← c.scalar ty), d, b := v a }
  | .not, [a], _, _, _, _ => emitMizu { opcode := .not, modifier := .scalar (← c.scalar ty), d, a := v a }
  | .fneg, [a], _, _, _, _ => emitMizu { opcode := .floatNegate, modifier := .scalar (← c.scalar ty), d, a := v a }
  | .fsqrt, [a], _, _, _, _ => emitMizu { opcode := .floatSquareRoot, modifier := .scalar (← c.scalar ty), d, a := v a }
  | .widen, [a], _, _, _, _ =>
    let source ← c.scalar (← c.typeOf a)
    let target ← c.scalar ty
    emitMizu { opcode := .extend, modifier := .scalar source, d, a := v a }
    if target.width < 64 then emitMizu { opcode := .add, modifier := .scalar target, d, a := d }
  | .truncate, [a], _, _, _, _ | .bitcast, [a], _, _, _, _ | .ptrToInt, [a], _, _, _, _
  | .intToPtr, [a], _, _, _, _ =>
    -- [MEM-Expose] Machine code has no provenance: both conversions keep the address.
    emitMizu { opcode := .add, modifier := .scalar (.integer (← c.scalar ty).width false), d, a := v a }
  | .fToI, [a], _, _, _, _ | .iToF, [a], _, _, _, _ | .fConvert, [a], _, _, _, _ =>
    let mizu : _root_.Mizu.Opcode := match operation with
      | .fToI => .floatToInteger | .iToF => .integerToFloat | _ => .floatConvert
    emitMizu { opcode := mizu, modifier := .conversion (← c.scalar (← c.typeOf a)) (← c.scalar ty), d, a := v a }
  | .select, [condition, a, b], _, _, _, _ =>
    if isAggregate ty then lowerFail "M-Lower" "Mizu selects between scalars"
    emitMizu { opcode := .select, d, a := v a, b := v b, c := v condition }
  | .alloca, [], [alignment], _, _, _ =>
    let bytes ← c.bytes ty
    let align ← if alignment != 0 then pure alignment.toNat
      else pure ((← lowerCheck (c.module.layout ty)).memAlign / 8)
    -- [MEM-Stack] No stack holds more than `threadStackBytes`.
    if bytes > threadStackBytes then emitMizu { opcode := .trap, immediate := Trap.stackOverflow.code }
    else emitMizu { opcode := .stackAllocate, modifier := .alignment align, d, immediate := bytes }
  | .alloca, [count], [alignment], _, _, _ =>
    let stride := (← lowerCheck (c.module.layout ty)).stride / 8
    let align ← if alignment != 0 then pure alignment.toNat
      else pure ((← lowerCheck (c.module.layout ty)).memAlign / 8)
    -- [MEM-Stack] `count × stride` bytes, trapping when the product overflows 64 bits or exceeds `threadStackBytes`.
    let size ← freshRegister
    let overflowed ← freshRegister
    let limit ← freshRegister
    let tooLarge ← freshRegister
    let fits ← c.freshLabel
    emitMizu { opcode := .loadImmediate, d := size, immediate := stride }
    emitMizu { opcode := .multiply, modifier := wordModifier, d := size, a := v count, b := size, c := overflowed }
    emitMizu { opcode := .loadImmediate, d := limit, immediate := threadStackBytes }
    emitMizu { opcode := .less, modifier := wordModifier, d := tooLarge, a := limit, b := size }
    emitMizu { opcode := .or, modifier := wordModifier, d := tooLarge, a := tooLarge, b := overflowed }
    emitMizu { opcode := .jumpIfNot, a := tooLarge, immediate := fits }
    emitMizu { opcode := .trap, immediate := Trap.stackOverflow.code }
    emitVirtual (.label fits)
    emitMizu { opcode := .stackAllocate, modifier := .alignment align, d, a := size }
  | .load, [p], _, _, _, _ | .loadVolatile, [p], _, _, _, _ =>
    if isAggregate ty then
      if operation == .loadVolatile then lowerFail "M-Lower" "a volatile load is of a scalar"
      if destination.isSome then c.copy ty d (v p)
    else
      let s ← c.scalar ty
      if operation == .loadVolatile then emitMizu { opcode := .loadVolatile, modifier := .scalar s, d, a := v p }
      else emitMizu { opcode := .load, modifier := .scalar (.integer (8 * s.bytes) false), d, a := v p }
  | .store, [p, x], _, _, _, _ | .storeVolatile, [p, x], _, _, _, _ =>
    if isAggregate ty then
      if operation == .storeVolatile then lowerFail "M-Lower" "a volatile store is of a scalar"
      c.copy ty (v p) (v x)
    else
      let s ← c.scalar ty
      if operation == .storeVolatile then emitMizu { opcode := .storeVolatile, modifier := .scalar s, a := v p, b := v x }
      else emitMizu { opcode := .store, modifier := .scalar (.integer (8 * s.bytes) false), a := v p, b := v x }
  | .ptrAdd, [p, o], _, _, _, _ =>
    emitMizu { opcode := .add, modifier := wordModifier, d, a := v p, b := ← c.signed64 o }
  | .ptrDiff, [p, q], _, _, _, _ => emitMizu { opcode := .subtract, modifier := wordModifier, d, a := v p, b := v q }
  | .fieldPtr, [p], [k], _, _, _ =>
    let .agg i := ty | lowerFail "M-Lower" "field_ptr names an aggregate"
    let layout ← lowerCheck (c.module.aggLayout i)
    let some offset := layout.offsets[k.toNat]? | lowerFail "M-Lower" "no such field"
    emitMizu { opcode := .addImmediate, d, a := v p, immediate := offset / 8 }
  | .elemPtr, [p, x], _, _, _, _ =>
    let stride := (← lowerCheck (c.module.layout ty)).stride / 8
    let index ← c.signed64 x
    let scaled ← freshRegister
    emitMizu { opcode := .loadImmediate, d := scaled, immediate := stride }
    emitMizu { opcode := .multiply, modifier := wordModifier, d := scaled, a := index, b := scaled }
    emitMizu { opcode := .add, modifier := wordModifier, d, a := v p, b := scaled }
  | .globalAddr, [], [g], _, _, _ =>
    let some a := c.globalAddresses[g.toNat]? | lowerFail "M-Lower" s!"there is no global {g}"
    emitMizu { opcode := .loadImmediate, d, immediate := a }
  | .funcAddr, [], [f], _, _, _ =>
    let some a := c.functionAddresses[f.toNat]? | lowerFail "M-Lower" s!"there is no function {f}"
    emitMizu { opcode := .loadImmediate, d, immediate := a }
  | .fence, [], [o], _, _, _ =>
    let some ordering := orderingOfImmediate o | lowerFail "M-Lower" "a fence takes an ordering"
    emitMizu { opcode := .fence, modifier := .ordering ordering }
  | .trap, _, _, _, _, _ => emitMizu { opcode := .trap, immediate := Trap.unreachable.code }
  | .aggMake, fields, _, _, _, _ =>
    let .agg i := ty | lowerFail "M-Lower" "agg_make makes an aggregate"
    if destination.isNone then return
    let some definition := c.module.agg? i | lowerFail "M-Lower" s!"there is no aggregate {i}"
    if definition.packed then
      let bytes := (← lowerCheck (c.module.aggLayout i)).layout.storage / 8
      emitMizu { opcode := .store, modifier := .scalar (.integer (8 * bytes) false), a := d }
    for (field, k) in fields.zipIdx do c.storeField i k d field
  | .aggGet, [a], [k], _, _, _ =>
    let .agg i ← c.typeOf a | lowerFail "M-Lower" "agg_get reads an aggregate"
    let some definition := c.module.agg? i | lowerFail "M-Lower" s!"there is no aggregate {i}"
    let layout ← lowerCheck (c.module.aggLayout i)
    let some fieldType := definition.fields[k.toNat]? | lowerFail "M-Lower" "no such field"
    let some offset := layout.offsets[k.toNat]? | lowerFail "M-Lower" "no such field"
    if destination.isNone then return
    if definition.packed then
      let width := (← lowerCheck (c.module.layout fieldType)).size
      let whole ← freshRegister
      let shift ← freshRegister
      emitMizu { opcode := .load, modifier := .scalar (.integer layout.layout.storage false), d := whole, a := v a }
      emitMizu { opcode := .loadImmediate, d := shift, immediate := offset }
      emitMizu { opcode := .shiftRight, modifier := wordModifier, d := whole, a := whole, b := shift }
      emitMizu { opcode := .add, modifier := .scalar (.integer width false), d, a := whole }
    else
      let address ← freshRegister
      emitMizu { opcode := .addImmediate, d := address, a := v a, immediate := offset / 8 }
      if isAggregate fieldType then c.copy fieldType d address
      else
        let s ← c.scalar fieldType
        emitMizu { opcode := .load, modifier := .scalar (.integer (8 * s.bytes) false), d, a := address }
  | .aggSet, [a, x], [k], _, _, _ =>
    let .agg i := ty | lowerFail "M-Lower" "agg_set makes an aggregate"
    if destination.isNone then return
    c.copy ty d (v a)
    c.storeField i k.toNat d x
  | operation, _, _, _, _, _ => lowerFail "M-Lower" s!"Mizu has no code for {repr operation} with these operands"

/-- The names of the thread functions, which are Mizu instructions rather than host calls (`[OS-Thread]`, `[MZ-Thread]`). -/
def threadFunctions : List String :=
  ["std.os.threads.start", "std.os.threads.join", "std.os.threads.wait", "std.os.threads.wake"]

/-- **[M-Lower] From the machine tier to Mizu's virtual code.**

Machine register `r` is virtual register `r + 1`.
A scalar operation is the Mizu instruction with the same meaning, its modifier the operation's type; an aggregate lives in stack storage the function allocates on entry, and its register holds the storage's address.
An aggregate argument is passed as that address, and the callee copies it into its own storage; a function returning an aggregate takes, before its arguments, the address its result goes to.
A call of `std.os.threads.start`, `join`, `wait` or `wake` is the instruction of `[MZ-Thread]`, `start` a `forkCall`; any other call stays abstract. -/
def LowerContext.lowerInstruction (c : LowerContext) : MInst → Lowering Unit
  | .operation operation ty arguments immediates destination => c.operation operation ty arguments immediates destination
  | .call f arguments destination => do
    let some callee := c.module.function? f | lowerFail "M-Lower" s!"there is no function {f}"
    let d := (destination.map virtual).getD _root_.Mizu.zero
    match callee.name, arguments with
    | "std.os.threads.start", [entry, argument] => emitVirtual (.forkCall d (virtual entry) (virtual argument))
    | "std.os.threads.join", [thread] => emitMizu { opcode := .join, d, a := virtual thread }
    | "std.os.threads.wait", [p, expected] => emitMizu { opcode := .wait, d, a := virtual p, b := virtual expected }
    | "std.os.threads.wake", [p, count] => emitMizu { opcode := .wake, d, a := virtual p, b := virtual count }
    | _, _ =>
      if isAggregate callee.result then
        emitVirtual (.call f ((destination.map virtual).getD c.discard :: arguments.map virtual) none)
      else emitVirtual (.call f (arguments.map virtual) (destination.map virtual))
  | .callIndirect ty target arguments destination =>
    if isAggregate ty then
      emitVirtual (.callIndirect (virtual target) ((destination.map virtual).getD c.discard :: arguments.map virtual) none)
    else emitVirtual (.callIndirect (virtual target) (arguments.map virtual) (destination.map virtual))
  | .tailCall f arguments => do
    for r in arguments do
      if isAggregate (← c.typeOf r) then
        lowerFail "B-Tail" "Mizu passes an aggregate argument by its address in the caller's storage, which a tail call frees"
    emitVirtual (.tailCall f ((if c.resultAddress != _root_.Mizu.zero then [c.resultAddress] else []) ++ arguments.map virtual))
  | .tailCallIndirect _ target arguments => do
    for r in arguments do
      if isAggregate (← c.typeOf r) then
        lowerFail "B-Tail" "Mizu passes an aggregate argument by its address in the caller's storage, which a tail call frees"
    emitVirtual (.tailCallIndirect (virtual target) ((if c.resultAddress != _root_.Mizu.zero then [c.resultAddress] else []) ++ arguments.map virtual))
  | .ret r => do
    match r with
    | some r =>
      let t ← c.typeOf r
      if isAggregate t then
        c.copy t c.resultAddress (virtual r)
        emitVirtual (.ret none)
      else emitVirtual (.ret (some (virtual r)))
    | none => emitVirtual (.ret none)
  | .label l => emitVirtual (.label l)
  | .jump l => emitMizu { opcode := .jump, immediate := l }
  | .jumpIf condition l => emitMizu { opcode := .jumpIf, a := virtual condition, immediate := l }
  | .move d s => do
    let t ← c.typeOf d
    if isAggregate t then c.copy t (virtual d) (virtual s)
    else emitMizu { opcode := .add, modifier := wordModifier, d := virtual d, a := virtual s }

/-- The virtual code of one machine function. -/
def lowerFunction (m : Module) (functionAddresses globalAddresses : Array Nat) (signature : Function)
    (machineFunction : MFunction) : Check _root_.Mizu.VirtualFunction := do
  let types : _root_.Std.HashMap Reg Ty := machineFunction.regTys.foldl (fun h (r, t) => h.insert r t) {}
  let top := machineFunction.regTys.foldl (fun n (r, _) => max n (virtual r + 1)) 1
  let resultAddress := if isAggregate signature.result then top else _root_.Mizu.zero
  let discard := top + 1
  let labelBase := machineFunction.code.foldl (fun n i => match i with | .label l => max n (l + 1) | _ => n) 0
  let c : LowerContext := { module := m, types, functionAddresses, globalAddresses, resultAddress, discard, labelBase }
  let body : Lowering Unit := do
    -- Storage for every aggregate register, and for aggregate results nobody reads.
    let mut largest : Nat := 0
    for i in List.range m.types.length do
      largest := max largest (← lowerCheck (m.storageBytes (.agg i)))
    if largest > 0 then
      emitMizu { opcode := .stackAllocate, modifier := .alignment 16, d := discard, immediate := largest }
    for (r, t) in machineFunction.regTys do
      if isAggregate t then
        let align := (← lowerCheck (m.layout t)).memAlign / 8
        let bytes ← c.bytes t
        if machineFunction.params.contains r then
          let own ← freshRegister
          emitMizu { opcode := .stackAllocate, modifier := .alignment align, d := own, immediate := bytes }
          c.copy t own (virtual r)
          emitMizu { opcode := .add, modifier := wordModifier, d := virtual r, a := own }
        else
          emitMizu { opcode := .stackAllocate, modifier := .alignment align, d := virtual r, immediate := bytes }
    for i in machineFunction.code do c.lowerInstruction i
  let ((), s) ← body.run { next := top + 2 }
  pure { parameters := (if resultAddress != _root_.Mizu.zero then [resultAddress] else []) ++
                        machineFunction.params.map virtual,
         code := s.code }

/-- Where `[MEM-Init]` puts each function and static, and the initial contents of memory: the same addresses the graph semantics uses, so `func_addr`, `global_addr` and `ptr_to_int` agree with it. -/
def layoutStatics (m : Module) : Check (Array Nat × Array Nat × List (Nat × UInt8)) := do
  let memory ← match initialMemory m with
    | .ok memory => pure memory
    | .error o => fail "M-Lower" s!"the statics do not lay out: {o.render}"
  let baseOf (block : Nat) : Nat := (memory.blocks[block]?.map (·.base)).getD 0
  let functionAddresses := (List.range m.functions.length).toArray.map fun f => baseOf (codeBlock f)
  let globalAddresses := (List.range m.globals.length).toArray.map fun g => baseOf (globalBlock m g)
  let image := memory.blocks.toList.flatMap fun b => match b.kind with
    | .global _ => b.bytes.toList.zipIdx.filterMap fun (byte, k) => match byte with
      | .byte v => some (b.base + k, v)
      | _ => none
    | _ => []
  pure (functionAddresses, globalAddresses, image)

/-! ## The heap on Mizu -/

/-- The words of the heap's state, at their offsets from where it is: where the next block may start, the end of the region it has grown, the bytes its live blocks hold, where the region starts, and how many blocks are live. -/
def heapNextOffset : Int := 0
def heapEndOffset : Int := 8
def heapInUseOffset : Int := 16
def heapStartOffset : Int := 24
def heapLiveOffset : Int := 32

/-- Where the heap's functions are in a Mizu program whose module has `first` functions: Mizu's `mizu.memory.grow` (`[MZ-Grow]`), then allocate, free and reallocate. -/
structure HeapFunctions where
  grow : Nat
  allocate : Nat
  free : Nat
  reallocate : Nat

def HeapFunctions.after (first : Nat) : HeapFunctions :=
  { grow := first, allocate := first + 1, free := first + 2, reallocate := first + 3 }

/-- Which of the heap's functions a prototype is, when it has the name and the parameters the reference heap answers (`[OS-Heap]`): integers for sizes and alignments, a pointer for a block. -/
def HeapFunctions.of? (functions : HeapFunctions) (name : String) (parameters : List Ty) : Option Nat :=
  let integer : Ty → Bool := fun | .int .. => true | _ => false
  match name, parameters with
  | "std.os.heap.allocate", [bits, alignment] => if integer bits && integer alignment then some functions.allocate else none
  | "std.os.heap.free", [.ptr] => some functions.free
  | "std.os.heap.reallocate", [.ptr, bits, alignment] =>
    if integer bits && integer alignment then some functions.reallocate else none
  | _, _ => none

/-- An instruction on words. -/
private def onWords (opcode : _root_.Mizu.Opcode) (d a b : MizuRegister) (c : MizuRegister := _root_.Mizu.zero) :
    _root_.Mizu.Virtual :=
  .instruction { opcode, modifier := wordModifier, d, a, b, c }

private def constant (d : MizuRegister) (value : Int) : _root_.Mizu.Virtual :=
  .instruction { opcode := .loadImmediate, d, immediate := value }

private def loadAt (s : _root_.Mizu.Scalar) (d address : MizuRegister) (offset : Int := 0) : _root_.Mizu.Virtual :=
  .instruction { opcode := .load, modifier := .scalar s, d, a := address, immediate := offset }

private def storeAt (s : _root_.Mizu.Scalar) (address value : MizuRegister) (offset : Int := 0) : _root_.Mizu.Virtual :=
  .instruction { opcode := .store, modifier := .scalar s, a := address, b := value, immediate := offset }

private def jumpTo (label : Nat) : _root_.Mizu.Virtual := .instruction { opcode := .jump, immediate := label }

private def jumpWhen (condition : MizuRegister) (label : Nat) : _root_.Mizu.Virtual :=
  .instruction { opcode := .jumpIf, a := condition, immediate := label }

private def jumpUnless (condition : MizuRegister) (label : Nat) : _root_.Mizu.Virtual :=
  .instruction { opcode := .jumpIfNot, a := condition, immediate := label }

private def byte : _root_.Mizu.Scalar := .integer 8 false

/-- `std.os.heap.allocate(bits, alignment)`, its state at `state`. -/
def heapAllocateFunction (state : Nat) (functions : HeapFunctions) : _root_.Mizu.VirtualFunction :=
  let (bits, alignmentBits, stateAt, one, three, seven, eight, capacity, refusedWord) := (1, 2, 3, 4, 5, 6, 7, 8, 9)
  let (bytes, leftoverBits, inUse, room, tooMany, alignment, alignmentZero, regionEnd, started) := (10, 11, 12, 13, 14, 15, 16, 17, 18)
  let (regionStart, refused, next, address, overflowed, size, empty, newNext, fits, needed, grown, live) :=
    (19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30)
  let (ready, place, refuse) := (0, 1, 2)
  { parameters := [bits, alignmentBits],
    code := #[
      constant stateAt state, constant one 1, constant three 3, constant seven 7, constant eight 8,
      constant capacity (Doir.heapCapacity : Int), constant refusedWord (-1),
      -- The block's bytes: the bits rounded up to whole bytes, without overflow.
      onWords .shiftRight bytes bits three, onWords .and leftoverBits bits seven, onWords .notEqual leftoverBits leftoverBits _root_.Mizu.zero,
      onWords .add bytes bytes leftoverBits,
      -- Refuse what would make the live blocks hold more than the reference heap's capacity.
      loadAt .word inUse stateAt heapInUseOffset, onWords .subtract room capacity inUse,
      onWords .less tooMany room bytes, jumpWhen tooMany refuse,
      -- The alignment in bytes, at least one.
      onWords .shiftRight alignment alignmentBits three, onWords .equal alignmentZero alignment _root_.Mizu.zero,
      .instruction { opcode := .select, d := alignment, a := one, b := alignment, c := alignmentZero },
      -- The first call finds where the region ends, which is where the heap starts.
      loadAt .word regionEnd stateAt heapEndOffset, onWords .notEqual started regionEnd _root_.Mizu.zero,
      jumpWhen started ready,
      .call functions.grow [_root_.Mizu.zero] (some regionStart),
      onWords .equal refused regionStart refusedWord, jumpWhen refused refuse,
      storeAt .word stateAt regionStart heapNextOffset, storeAt .word stateAt regionStart heapEndOffset,
      storeAt .word stateAt regionStart heapStartOffset, onWords .add regionEnd regionStart _root_.Mizu.zero,
      .label ready,
      -- The block starts at the first multiple of the alignment past a word for its size; any overflow refuses.
      loadAt .word next stateAt heapNextOffset,
      onWords .add address next eight overflowed, jumpWhen overflowed refuse,
      onWords .add address address alignment overflowed, jumpWhen overflowed refuse,
      onWords .subtract address address one, onWords .divide address address alignment,
      onWords .multiply address address alignment,
      onWords .equal empty bytes _root_.Mizu.zero,
      .instruction { opcode := .select, d := size, a := one, b := bytes, c := empty },
      onWords .add newNext address size overflowed, jumpWhen overflowed refuse,
      -- Grow the region when the block passes its end.
      onWords .lessEqual fits newNext regionEnd, jumpWhen fits place,
      onWords .subtract needed newNext regionEnd,
      .call functions.grow [needed] (some grown),
      onWords .equal refused grown refusedWord, jumpWhen refused refuse,
      storeAt .word stateAt newNext heapEndOffset,
      .label place,
      storeAt .word stateAt newNext heapNextOffset, storeAt .word address bytes (-8),
      onWords .add inUse inUse bytes, storeAt .word stateAt inUse heapInUseOffset,
      loadAt .word live stateAt heapLiveOffset, onWords .add live live one, storeAt .word stateAt live heapLiveOffset,
      .ret (some address),
      .label refuse,
      .ret (some _root_.Mizu.zero)] }

/-- `std.os.heap.free(block)`, its state at `state`. -/
def heapFreeFunction (state : Nat) : _root_.Mizu.VirtualFunction :=
  let (block, isNull, stateAt, one, size, inUse, live, someLive, regionStart) := (1, 2, 3, 4, 5, 6, 7, 8, 9)
  let done := 0
  { parameters := [block],
    code := #[
      onWords .equal isNull block _root_.Mizu.zero, jumpWhen isNull done,
      constant stateAt state, constant one 1,
      loadAt .word size block (-8),
      loadAt .word inUse stateAt heapInUseOffset, onWords .subtract inUse inUse size,
      storeAt .word stateAt inUse heapInUseOffset,
      -- With no block left live, the region is reused from its start.
      loadAt .word live stateAt heapLiveOffset, onWords .subtract live live one,
      storeAt .word stateAt live heapLiveOffset,
      onWords .notEqual someLive live _root_.Mizu.zero, jumpWhen someLive done,
      loadAt .word regionStart stateAt heapStartOffset, storeAt .word stateAt regionStart heapNextOffset,
      .label done,
      .ret none] }

/-- `std.os.heap.reallocate(block, bits, alignment)`. -/
def heapReallocateFunction (functions : HeapFunctions) : _root_.Mizu.VirtualFunction :=
  let (block, bits, alignmentBits, isNull, oldBytes, fresh, refused, newBytes, smaller, count) :=
    (1, 2, 3, 4, 5, 6, 7, 8, 9, 10)
  let (copied, one, eight, afterWord, wordFits, source, destination, value, more) := (11, 12, 13, 14, 15, 16, 17, 18, 19)
  let (existing, words, bytes, done, give) := (0, 1, 2, 3, 4)
  { parameters := [block, bits, alignmentBits],
    code := #[
      onWords .equal isNull block _root_.Mizu.zero, jumpUnless isNull existing,
      .tailCall functions.allocate [bits, alignmentBits],
      .label existing,
      loadAt .word oldBytes block (-8),
      -- The old block stays live while the new one is allocated, as the reference heap counts it.
      .call functions.allocate [bits, alignmentBits] (some fresh),
      onWords .equal refused fresh _root_.Mizu.zero, jumpWhen refused give,
      loadAt .word newBytes fresh (-8),
      onWords .less smaller newBytes oldBytes,
      .instruction { opcode := .select, d := count, a := newBytes, b := oldBytes, c := smaller },
      -- Copy a word at a time while a whole word is left, then a byte at a time.
      constant copied 0, constant one 1, constant eight 8,
      .label words,
      onWords .add afterWord copied eight, onWords .lessEqual wordFits afterWord count, jumpUnless wordFits bytes,
      onWords .add source block copied, onWords .add destination fresh copied,
      loadAt .word value source, storeAt .word destination value,
      onWords .add copied afterWord _root_.Mizu.zero, jumpTo words,
      .label bytes,
      onWords .less more copied count, jumpUnless more done,
      onWords .add source block copied, onWords .add destination fresh copied,
      loadAt byte value source, storeAt byte destination value,
      onWords .add copied copied one, jumpTo bytes,
      .label done,
      .call functions.free [block] none,
      .label give,
      .ret (some fresh)] }

/-- **[M-Heap] The heap on Mizu.**
Mizu has no heap of its own (`[MZ-Grow]`), so DOIR's Mizu backend links the reference heap (`[OS-Heap]`) into every Mizu program that declares one of its functions: `std.os.heap.allocate`, `free` and `reallocate` become Mizu virtual code, and the program gains Mizu's `mizu.memory.grow` and the heap's own functions after the module's.
The heap keeps its state in five words past the module's statics, where the graph semantics' memory would put its first stack block, which Mizu's memory keeps elsewhere.

- It refuses exactly when the reference heap does: when the bytes of the live blocks, counting the old block of a `reallocate`, would pass `heapCapacity`.
  A target may refuse elsewhere too; this heap also refuses when the region cannot grow or an address would overflow, which no worked program reaches.
- A block is the next multiple of its alignment past a word holding its size in bytes, at the end of what the heap has used, which it grows the region past with `mizu.memory.grow` when it must.
  Freeing the last live block starts the region over, so a program that frees everything it allocates never runs out of the region.
- Freeing, or reallocating, what the heap did not give is undefined (`[OS-Heap]`), and this heap does not detect it.
- Neither the heap's code nor `mizu.memory.grow` lets another thread run first, so a thread switches nowhere inside a heap call, as in the reference semantics, where a heap call is not a synchronizing operation (`[OS-Thread]`).
  That is also what makes the heap safe with threads on Lean Mizu, which switches threads only there; an engine that runs threads in parallel must run a heap call as one step, as if under a lock.
- Its accesses to its state are plain accesses of the thread that calls it, so a recording (`[MZ-Record]`) of two threads using the heap shows them racing on its state, a race the reference heap does not have.

A prototype of the heap with other arguments stays the host's, as the reference semantics leaves it. -/
def heapLibrary (state : Nat) (functions : HeapFunctions) : List _root_.Mizu.VirtualEntry :=
  [.prototype { name := "mizu.memory.grow", parameters := 1, returns := true },
   .definition (heapAllocateFunction state functions),
   .definition (heapFreeFunction state),
   .definition (heapReallocateFunction functions)]

/-- Where the heap's state goes: past the module's statics, a multiple of 16. -/
def heapState (m : Module) : Check Nat := do
  match initialMemory m with
  | .ok memory => pure (alignUp memory.nextAddress 16)
  | .error o => fail "M-Lower" s!"the statics do not lay out: {o.render}"

/-- The Mizu virtual program of a machine program (`[M-Lower]`), with the heap linked in when the module declares one of its functions (`[M-Heap]`). -/
def lower (p : MProgram) : Check _root_.Mizu.VirtualProgram := do
  let m := p.module
  let (functionAddresses, globalAddresses, image) ← layoutStatics m
  let state ← heapState m
  let heap := HeapFunctions.after p.code.size
  let mut functions : Array _root_.Mizu.VirtualEntry := #[]
  let mut usesHeap := false
  for (machineFunction?, f) in p.code.toList.zipIdx do
    let some signature := m.function? f | fail "M-Lower" s!"there is no function {f}"
    match machineFunction? with
    | some machineFunction =>
      functions := functions.push (.definition (← (lowerFunction m functionAddresses globalAddresses signature machineFunction).inFunc f))
    | none =>
      let parameters := signature.params.length
      match heap.of? signature.name signature.params with
      | some target =>
        usesHeap := true
        let arguments := (List.range parameters).map (· + 1)
        functions := functions.push (.definition { parameters := arguments, code := #[.tailCall target arguments] })
      | none =>
        functions := functions.push (.prototype
          { name := signature.name, parameters, returns := signature.result != .void })
  if !usesHeap then return { functions, addresses := functionAddresses, image }
  -- The heap's functions have addresses no function or static of the module has: one byte each past its state.
  let heapAddresses := (List.range 4).toArray.map fun k => state + 40 + k
  pure { functions := functions ++ (heapLibrary state heap).toArray, addresses := functionAddresses ++ heapAddresses, image }

/-! ## Running machine code -/

/-- A DOIR host as a Mizu host: the words are read as the prototype's parameter types, and an unwind stays an unwind (`[H-Unwind]`, `[MZ-Unwind]`). -/
def mizuHost (m : Module) (host : Host) : _root_.Mizu.Host :=
  fun name words =>
    match m.functions.find? (·.name == name) with
    | some function =>
      (host name ((function.params.zip words).map fun (t, w) => valueOf t w)).map fun
        | .returned result => .returned (result.map bitsOf)
        | .unwound => .unwound
    | none => none

/-- A Mizu event as a graph event. -/
def eventOf (m : Module) : _root_.Mizu.Event → Event
  | .host name words result =>
    match m.functions.find? (·.name == name) with
    | some function =>
      .extern name ((function.params.zip words).map fun (t, w) => valueOf t w) (result.map (valueOf function.result))
    | none => .extern name [] none
  | .volatileLoad address s value => .volatileLoad address (valueOf (tyOfScalar s) value)
  | .volatileStore address s value => .volatileStore address (valueOf (tyOfScalar s) value)

/-- The graph value of type `t` stored at `address`, laid out by `[MEM-Encode]`. -/
def readValue (m : Module) (s : _root_.Mizu.Shared) : Nat → Ty → Nat → Option Value
  | 0, _, _ => none
  | depth + 1, t, address =>
    match t with
    | .int .. | .float _ | .ptr =>
      some (valueOf t (BitVec.ofNat 64 (s.readBytes address ((scalarOf t).map (·.bytes) |>.getD 8))))
    | .agg i => do
      let d ← m.agg? i
      let layout ← (m.aggLayout i).toOption
      if d.packed then (unpackBits m t (s.readBytes address (layout.layout.storage / 8))).toOption
      else
        let fields := if d.union then d.fields.take 1 else d.fields
        let values ← (fields.zip layout.offsets).mapM fun (fieldType, offset) =>
          readValue m s depth fieldType (address + offset / 8)
        pure (.agg values)
    | _ => none

/-- Where the entry's aggregate result goes, its stack pointer, and its argument words. -/
def entrySetup (m : Module) (function : Function) (arguments : List Value) :
    Option (Nat × Nat × List (BitVec 64)) :=
  if arguments.length != function.params.length || function.params.any isAggregate then none
  else
    let resultBytes := ((m.storageBytes function.result).toOption).getD 0
    let resultAddress := (_root_.Mizu.stackTop - resultBytes) / 16 * 16
    if isAggregate function.result then
      some (resultAddress, resultAddress, BitVec.ofNat 64 resultAddress :: arguments.map bitsOf)
    else some (0, _root_.Mizu.stackTop, arguments.map bitsOf)

/-- How a Mizu run of function `function` ended, as a graph outcome with its events. -/
def outcomeOf (m : Module) (function : Function) (resultAddress : Nat)
    (ending : _root_.Mizu.Ending × _root_.Mizu.Shared) : Outcome × Array Event :=
  let (ending, shared) := ending
  let events := shared.events.map (eventOf m)
  match ending with
  | .finished bits =>
    if function.result == .void then (.returned none, events)
    else if isAggregate function.result then
      match readValue m shared (m.types.length + 1) function.result resultAddress with
      | some v => (.returned (some v), events)
      | none => (.stuck "[MZ-Run] the result does not read back", events)
    else (.returned (some (valueOf function.result bits)), events)
  | .stopped (.trapped t) => (.trapped t, events)
  | .stopped (.undefined reason) => (.undefined reason, events)
  | .stopped (.fault reason) => (.stuck reason, events)
  | .stopped .outOfSteps => (.outOfFuel, events)
  | .stopped .deadlocked => (.deadlocked, events)

/-- **[M-Run] Running machine code**: the Mizu virtual code of `[M-Lower]`, run by `[MZ-VirtualStep]` under the schedule, its results and events read back as graph values. -/
def runMachine (p : MProgram) (f : FuncId) (arguments : List Value) (fuel : Nat := 8000000)
    (host : Host := defaultHost)
    (schedule : Schedule := roundRobin) : Outcome × Array Event :=
  let m := p.module
  match lower p, m.function? f with
  | .error d, _ => (.stuck s!"{d}", #[])
  | _, none => (.stuck s!"no function {f}", #[])
  | .ok program, some function =>
    match entrySetup m function arguments with
    | none => (.stuck "[M-Run] the arguments do not fit the entry's parameters", #[])
    | some (resultAddress, stackPointer, words) =>
      outcomeOf m function resultAddress
        (program.run f words stackPointer fuel (mizuHost m host) schedule)

/-! ## What machine code must satisfy -/

def successors (code : Array MInst) (labels : _root_.Std.HashMap Nat Nat) (programCounter : Nat) : List Nat :=
  match code[programCounter]? with
  | some (.jump l) => labels[l]?.toList
  | some (.jumpIf _ l) => (programCounter + 1) :: labels[l]?.toList
  | some (.ret _) | some (.tailCall ..) | some (.tailCallIndirect ..) | some (.operation .trap ..) => []
  | some _ => [programCounter + 1]
  | none => []

/-- **[M-Term] Machine code ends in a jump, a return, a tail call or a trap**, so no path runs off its end; and every label a jump names is placed exactly once (`[B-Label]`). -/
def checkTerm (machineFunction : MFunction) : Check Unit := do
  let placed := machineFunction.code.toList.filterMap fun | .label l => some l | _ => none
  require placed.Nodup "B-Label" "a label is placed once"
  for i in machineFunction.code do
    match i with
    | .jump l | .jumpIf _ l => require (placed.contains l) "B-Label" s!"label L{l} is never placed"
    | _ => pure ()
  match machineFunction.code.back? with
  | some (.jump _) | some (.ret _) | some (.tailCall ..) | some (.tailCallIndirect ..) | some (.operation .trap ..) => pure ()
  | _ => fail "M-Term" "the last instruction must jump, return, tail-call or trap, so no path runs off the end"

/-- **[WF-Order] Every register is written before it is read, on every path.**

A register is *defined* at an instruction when every path from the function's entry to it writes the register, the parameters being written at the entry.
This is the must-defined dataflow: the defined set at an instruction is the intersection over its predecessors of what each defines after it runs.
An instruction no path reaches reads nothing. -/
def checkOrder (machineFunction : MFunction) : Check Unit := do
  let n := machineFunction.code.size
  if n == 0 then return
  let labels := labelTable machineFunction.code
  let preds : Array (List Nat) := (List.range n).foldl
    (fun ps programCounter => (successors machineFunction.code labels programCounter).foldl (fun ps s => if s < n then ps.modify s (programCounter :: ·) else ps) ps)
    (Array.replicate n [])
  -- `none` is "not yet reached": the top of the lattice.
  let mut inSets : Array (Option (List Reg)) := (Array.replicate n none).set! 0 (some machineFunction.params)
  let rounds := n * (machineFunction.regTys.length + 2) + 2
  for _ in [0:rounds] do
    let mut changed := false
    for programCounter in [0:n] do
      let outOf (q : Nat) : Option (List Reg) :=
        (inSets[q]!).map fun s => s ++ (machineFunction.code[q]!).definitions
      let incoming := preds[programCounter]!.filterMap outOf
      let entry := if programCounter == 0 then [machineFunction.params] else []
      let sets := entry ++ incoming
      let meet : Option (List Reg) := match sets with
        | [] => none
        | s :: rest => some (s.filter fun r => rest.all (·.contains r))
      if meet.map (·.eraseDups.mergeSort) != (inSets[programCounter]!).map (·.eraseDups.mergeSort) then
        inSets := inSets.set! programCounter meet
        changed := true
    if !changed then break
  for programCounter in [0:n] do
    if let some defined := inSets[programCounter]! then
      for r in (machineFunction.code[programCounter]!).uses do
        unless defined.contains r do
          fail "WF-Order" s!"instruction {programCounter} ({(machineFunction.code[programCounter]!).render}) reads r{r}, which some path reaches without writing"

def checkFunction (machineFunction : MFunction) : Check Unit := do
  checkTerm machineFunction
  checkOrder machineFunction

/-! ## The backend: from the graph to machine code -/

structure SelState where
  code : Array MInst := #[]
  nextReg : Reg
  nextLabel : Nat := 0
  types : List (Reg × Ty)

abbrev Sel := StateM SelState

def emit (i : MInst) : Sel Unit := modify fun s => { s with code := s.code.push i }

def freshLabel : Sel Nat := modifyGet fun s => (s.nextLabel, { s with nextLabel := s.nextLabel + 1 })

def freshReg (t : Ty) : Sel Reg :=
  modifyGet fun s => (s.nextReg, { s with nextReg := s.nextReg + 1, types := (s.nextReg, t) :: s.types })

/-- **[M-Select] Instruction selection.**

A function's region becomes straight code over registers, one register per graph value, the state erased:

- a simple node becomes the `operation` with the same opcode, operands and immediates, a call a `call`, and a `tail_call` or `tail_call_indirect` the same tail call;
- a γ compares its predicate with each case in turn, jumping to that case's branch when equal and to the last branch when none is; each branch moves the γ's inputs into its arguments, runs, moves its results into the γ's outputs and jumps to the join;
- a θ moves its inputs into the body's arguments and places a label; after the body it copies the next values to temporaries, then into the arguments and the outputs (a parallel move, so no next value is overwritten before it is read), and jumps back while the condition is 1;
- the function ends by returning its region's value.

This is the shape a backend has: `[X-Lower]` gave every γ and θ its inputs and outputs, so the moves are all the joins need. -/
partial def selectNodes (isState : VarId → Bool) (tyOf : VarId → Ty) (nodes : List Node) : Sel Unit := do
  let live (values : List VarId) := values.filter (!isState ·)
  let firstValue (outputs : List VarId) : Option Reg := (live outputs).head?
  for n in nodes do
    match n with
    | .simple .call _ arguments [f] outputs => emit (.call f.toNat (live arguments) (firstValue outputs))
    | .simple .callIndirect ty arguments _ outputs =>
      match live arguments with
      | t :: rest => emit (.callIndirect ty t rest (firstValue outputs))
      | [] => pure ()
    | .simple .tailCall _ arguments [f] _ => emit (.tailCall f.toNat (live arguments))
    | .simple .tailCallIndirect ty arguments _ _ =>
      match live arguments with
      | t :: rest => emit (.tailCallIndirect ty t rest)
      | [] => pure ()
    | .simple operation ty arguments immediates outputs => emit (.operation operation ty (live arguments) immediates (firstValue outputs))
    | .gamma predicate cases inputs branches outputs =>
      let predTy := tyOf predicate
      let labels ← branches.mapM fun _ => freshLabel
      let join ← freshLabel
      for (k, i) in cases.zipIdx do
        let c ← freshReg predTy
        emit (.operation .iconst predTy [] [k] (some c))
        let e ← freshReg .u1
        emit (.operation .eq predTy [predicate, c] [] (some e))
        if let some l := labels[i]? then emit (.jumpIf e l)
      if let some l := labels.getLast? then emit (.jump l)
      for (b, l) in branches.zip labels do
        let .mk arguments body results := b
        emit (.label l)
        for ((a, _), x) in arguments.zip inputs do
          unless isState a do emit (.move a x)
        selectNodes isState tyOf body
        for ((o, t), r) in outputs.zip results do
          unless t == .state do emit (.move o r)
        emit (.jump join)
      emit (.label join)
    | .theta inputs body outputs =>
      let .mk arguments nodes results := body
      for ((a, _), x) in arguments.zip inputs do
        unless isState a do emit (.move a x)
      let top ← freshLabel
      emit (.label top)
      selectNodes isState tyOf nodes
      let some cond := results.head? | pure ()
      let carried := (arguments.zip (results.drop 1)).zip outputs |>.filter fun (((a, _), _), _) => !isState a
      let mut temps : List Reg := []
      for (((_, t), next), _) in carried do
        let r ← freshReg t
        emit (.move r next)
        temps := temps ++ [r]
      for ((((a, _), _), (o, _)), r) in carried.zip temps do
        emit (.move a r)
        emit (.move o r)
      emit (.jumpIf cond top)

/-- The machine code of a function the graph defines (`[M-Select]`). -/
def selectFunction (m : Module) (function : Function) (body : Region) : MFunction :=
  let types := functionVarTys m function
  let isState (v : VarId) := types[v]? == some .state
  let tyOf (v : VarId) := types[v]?.getD .void
  let .mk arguments nodes results := body
  let top := types.fold (fun acc v _ => max acc (v + 1)) 0
  let run : Sel Unit := do
    selectNodes isState tyOf nodes
    emit (.ret (results.filter (!isState ·)).head?)
  let (_, s) := run.run { nextReg := top, types := [] }
  { params := (arguments.map (·.1)).filter (!isState ·),
    regTys := (types.toList.filter (·.2 != .state)) ++ s.types,
    code := s.code }

/-! ## Machine-tier text -/

/-- The types a machine-tier binding may have: `std`'s scalars and `std.pointer`, an address.
A register holds a scalar; aggregates live in memory. -/
def machineTy? : String → Option Ty
  | "std.pointer" => some .ptr
  | "std.f32" => some (.float .f32)
  | "std.f64" => some (.float .f64)
  | s =>
    let cs := s.toList
    match cs.take 5 with
    | ['s', 't', 'd', '.', k] =>
      if k == 'u' || k == 'i' then
        match (String.ofList (cs.drop 5)).toNat? with
        | some w => if [1, 8, 16, 32, 64].contains w then some (.int w (k == 'i')) else none
        | none => none
      else none
    | _ => none

structure TState where
  next : Reg
  regs : List (Name × Reg)
  types : List (Reg × Ty)
  labels : List (Name × Nat)
  code : Array MInst := #[]
  shares : List (Reg × Reg) := []

abbrev T := StateT TState Check

def tfail {α : Type} (rule message : String) : T α := StateT.lift (fail rule message)

def tyOfReg (r : Reg) : T Ty := do
  match (← get).types.lookup r with
  | some t => pure t
  | none => tfail "WF-Type" s!"register r{r} has no type"

def newReg (t : Ty) : T Reg :=
  modifyGet fun s => (s.next, { s with next := s.next + 1, types := (s.next, t) :: s.types })

def temit (i : MInst) : T Unit := modify fun s => { s with code := s.code.push i }

def regOf (p : Path) : T Reg := do
  match p.segs with
  | [n] => match (← get).regs.lookup n with
    | some r => pure r
    | none => tfail "R-Unqual" s!"`{n}` names no register of this function"
  | _ => tfail "T-Machine" s!"`{p}` is not a register: machine-tier code names its bindings"

def labelOf (p : Path) : T Nat := do
  match p.segs with
  | [n] => match (← get).labels.lookup n with
    | some l => pure l
    | none => tfail "B-Label" s!"`{n}` is not a label of this function"
  | _ => tfail "B-Label" s!"`{p}` is not a label"

/-- The function a call names: its path in an enclosing namespace of the caller, innermost first (`[R-Unqual]`), among the module's functions. -/
def calleeOf (m : Module) (scope : List Name) (p : Path) : Option FuncId :=
  let prefixes := (List.range (scope.length + 1)).reverse.map scope.take
  prefixes.findSome? fun pre =>
    let name := ".".intercalate (pre ++ p.segs)
    m.functions.findIdx? (·.name == name)

/-- **[T-Machine] A machine-tier body.**

A function body that places a label, jumps, or shares a register is machine-tier code (`[T-Tier]`): its lines are instructions in order, and nothing in it is staged.

- Each binding is a register of its declared type, which is one of `std`'s scalars or `std.pointer` (`machineTy?`); a constant line loads the constant, and `compiler.copy`, `compiler.move` and `compiler.stages.comptime_to_runtime` are moves.
- `l : compiler.assembler.label = compiler.assembler.place_label()` places label `l`; a jump may name a label placed later.
- `_ : void = compiler.assembler.jump_to(l)` jumps; `_ : void = compiler.assembler.jump_to_if(c, l)` jumps when the `u1` `c` is 1.
- `_ : T = compiler.assembler.share_register(a, b)` makes `a` and `b` one register, for the whole function (`[REG-Share]`); they must have the same type.
  A loop carries a value by sharing the register it starts in with the register each iteration writes.
- `compiler.return(x)`, `compiler.return(nothing)` and `compiler.unreachable()` end a path.
- Every other `std` primitive is the instruction `[STD-Prim]` names, and a call to a function of the program is a call (`compiler.calls.tail(f, x)` a tail call; a call through a `std.pointer` register an indirect call). -/
def translateLine (m : Module) (scope : List Name) (result : Ty) (d : Decl) : T Unit := do
  let .mk _ name tyExpr value := d
  let declared : Option Ty ← match tyExpr with
    | .path p =>
      let s := toString p
      if s == "void" || s == "compiler.assembler.label" then pure none
      else match machineTy? s with
        | some t => pure (some t)
        | none => tfail "T-Machine" s!"`{s}` is not a machine type: a register holds a std scalar or a std.pointer"
    | .deduce => pure none
    | _ => tfail "T-Machine" "a machine-tier binding has a std scalar type"
  let bindTo (r : Reg) : T Unit := do
    if name == "_" then return
    if (← get).regs.lookup name |>.isSome then tfail "V-Unique" s!"`{name}` is bound twice"
    modify fun s => { s with regs := (name, r) :: s.regs }
  let valueDst : T (Option Reg) := do
    match declared with
    | some t => let r ← newReg t; bindTo r; pure (some r)
    | none => pure none
  let needDst : T Reg := do
    let some r ← valueDst | tfail "WF-Type" s!"`{name}` yields a value, so it is written with its type"
    pure r
  match value with
  | none => tfail "T-Machine" "a machine-tier line computes something"
  | some (.constant lit) =>
    let some t := declared | tfail "WF-Type" "a constant has a std scalar type"
    let r ← needDst
    match lit, t with
    | .int v, .int .. => temit (.operation .iconst t [] [v] (some r))
    | .char c, .int .. => temit (.operation .iconst t [] [c] (some r))
    | .float neg mant e, .float f => temit (.operation .fconst t [] [Lower.floatBits f neg mant e] (some r))
    | .int v, .float f => temit (.operation .fconst t [] [Lower.floatBits f (v < 0) v.natAbs 0] (some r))
    | _, _ => tfail "WF-Type" s!"this constant is not a {repr t}"
  | some (.path p) =>
    let r ← regOf p
    let some t := declared | tfail "WF-Type" "an alias has the type of what it names"
    unless (← tyOfReg r) == t do tfail "WF-Type" s!"`{p}` is not a {repr t}"
    bindTo r
  | some (.call written writtenArguments) =>
    let (modifier, callee, arguments) := Lower.splitTail written writtenArguments
    let fname := toString callee
    let argTys : T (List Ty) := do
      let registers ← arguments.mapM regOf
      registers.mapM tyOfReg
    match fname, arguments with
    | "compiler.assembler.place_label", [] =>
      let some l := (← get).labels.lookup name | tfail "B-Label" "a label is bound to a name"
      temit (.label l)
    | "compiler.assembler.jump_to", [l] => temit (.jump (← labelOf l))
    | "compiler.assembler.jump_to_if", [c, l] =>
      let r ← regOf c
      unless (← tyOfReg r) == .u1 do tfail "WF-Type" "compiler.assembler.jump_to_if tests a u1"
      temit (.jumpIf r (← labelOf l))
    | "compiler.assembler.share_register", [a, b] =>
      let ra ← regOf a
      let rb ← regOf b
      unless (← tyOfReg ra) == (← tyOfReg rb) do
        tfail "REG-Share" s!"`{a}` and `{b}` have different types, so they cannot share a register"
      if let some t := declared then
        unless t == (← tyOfReg ra) do tfail "REG-Share" "the shared register has the type of the two it joins"
      modify fun s => { s with shares := (ra, rb) :: s.shares }
      bindTo ra
    | "compiler.return", [x] =>
      if x.segs == ["nothing"] then
        unless result == .void do tfail "WF-Type" "this function returns a value"
        temit (.ret none)
      else
        let r ← regOf x
        unless (← tyOfReg r) == result do tfail "WF-Type" s!"`{x}` is not of the function's result type"
        temit (.ret (some r))
    | "compiler.unreachable", [] => temit (.operation .trap .void [] [] none)
    | "compiler.copy", [x] | "compiler.move", [x] | "compiler.stages.comptime_to_runtime", [x] =>
      let s ← regOf x
      let r ← needDst
      unless (← tyOfReg s) == (← tyOfReg r) do tfail "WF-Type" s!"`{x}` is not a {repr (← tyOfReg r)}"
      temit (.move r s)
    | "std.stack.allocate", [t] =>
      let some ty := machineTy? (toString t)
        | tfail "T-Machine" s!"`{t}` is not a machine type"
      unless declared == some .ptr do tfail "WF-Type" "std.stack.allocate yields a std.pointer"
      let r ← needDst
      temit (.operation .alloca ty [] [0] (some r))
    | "std.stack.allocate", [t, count] =>
      let some ty := machineTy? (toString t)
        | tfail "T-Machine" s!"`{t}` is not a machine type"
      unless declared == some .ptr do tfail "WF-Type" "std.stack.allocate yields a std.pointer"
      let n ← regOf count
      unless (← tyOfReg n) == .u64 do tfail "WF-Type" "the element count of std.stack.allocate is a std.u64"
      let r ← needDst
      temit (.operation .alloca ty [n] [0] (some r))
    | _, _ =>
    -- [MEM-Atomic] Atomics and fences take their ordering last, as a `std.atomics` constant.
    if let (some prim, some op) := (Std.prims.lookup fname, arguments.getLast?) then
      if prim matches .fence | .atomic .. then
        let some (.ordering o) := Std.constants.lookup (toString op)
          | tfail "WF-Atomic" s!"the ordering of `{fname}` is one of std.atomics.acquire, release, acquire_release or sequentially_consistent"
        let immediate := immediateOfOrdering o
        match prim with
        | .atomic integer float =>
          let registers ← arguments.dropLast.mapM regOf
          let types ← registers.mapM tyOfReg
          let valueTy ← match types[1]?, declared with
            | some t, _ => pure t
            | none, some t => pure t
            | none, none => tfail "WF-Type" s!"`{fname}` gives the value it loads, so it is written with its type"
          let operation := match valueTy, float with
            | .float _, some f => f
            | _, _ => integer
          let destination ← if operation == .atomicStore then pure none else some <$> needDst
          return ← temit (.operation operation valueTy registers [immediate] destination)
        | _ => return ← temit (.operation .fence .void [] [immediate] none)
    match Std.prims.lookup fname with
    | some prim =>
      let registers ← arguments.mapM regOf
      let types ← argTys
      let some t0 := types.head? | tfail "WF-Type" s!"`{fname}` takes registers"
      let mut swapped := false
      let (operation, ty, immediates) : Opcode × Ty × List Int ← match prim with
        | .arith i fo swap =>
          match t0, i, fo with
          | .float _, _, some operation => swapped := swap; pure (operation, t0, [])
          | .int .., some operation, _ => pure (operation, t0, [])
          | .ptr, some operation, _ => pure (operation, t0, [])
          | _, _, _ => tfail "N-Kind" s!"`{fname}` does not take a {repr t0}"
        | .overflow operation => pure (operation, t0, [])
        | .squareRoot => pure (.fsqrt, t0, [])
        | .logicalNot => pure (.not, .u1, [])
        | .logicalAnd => pure (.and, .u1, [])
        | .convert =>
          let some dest := declared | tfail "WF-Type" "a conversion has the type it converts to"
          let operation : Opcode ← match t0, dest with
            | .int .., .int .. => pure (if fname == "std.numbers.widen" then .widen else .truncate)
            | .float _, .float _ => pure .fConvert
            | .float _, .int .. => pure .fToI
            | .int .., .float _ => pure .iToF
            | _, _ => tfail "N-Convert" s!"`{fname}` converts between numbers"
          pure (operation, dest, [])
        | .reinterpret =>
          let some dest := declared | tfail "WF-Type" "std.reinterpret_bits has the type it gives"
          pure (if t0 == .ptr then .ptrToInt else if dest == .ptr then .intToPtr else .bitcast, dest, [])
        | .load vol =>
          let some dest := declared | tfail "WF-Type" "a load has the type it loads"
          pure (if vol then .loadVolatile else .load, dest, [0])
        | .store vol =>
          let some vt := types[1]? | tfail "WF-Type" "std.pointers.store takes a pointer and a value"
          pure (if vol then .storeVolatile else .store, vt, [0])
        | .offset => pure (.ptrAdd, .ptr, [])
        | .difference => pure (.ptrDiff, .i64, [])
        | _ => tfail "T-Machine" s!"`{fname}` works on aggregates or functions, which machine-tier code does not name"
      -- `[N-Float]` has no greater-than: `a > b` is `b < a`.
      let registers := if swapped then registers.reverse else registers
      if prim matches .isNull then
        let z ← newReg .ptr
        temit (.operation .nullptr .ptr [] [] (some z))
        let r ← needDst
        temit (.operation .eq .ptr (registers ++ [z]) [] (some r))
        return
      let destination ← if [Opcode.store, .storeVolatile].contains operation then pure none
        else some <$> needDst
      temit (.operation operation ty registers immediates destination)
    | none =>
      -- A call through a pointer register, or to a function of the program.
      let regsNow := (← get).regs
      let pointerTarget : Option Reg := match callee.segs with
        | [n] => regsNow.lookup n
        | _ => none
      let registers ← arguments.mapM regOf
      match pointerTarget with
      | some t =>
        unless (← tyOfReg t) == .ptr do tfail "IR-Call" s!"`{callee}` is not a function pointer"
        if modifier == .tail then
          unless (declared.getD .void) == result do tfail "B-Tail" "a tail call returns what the function returns"
          temit (.tailCallIndirect result t registers)
        else
          let destination ← valueDst
          temit (.callIndirect (declared.getD .void) t registers destination)
      | none =>
        let some f := calleeOf m scope callee
          | tfail "I-Extern" s!"`{callee}` is not a function of this program or of the std core, or a machine-tier function"
        let some function := m.function? f | tfail "IR-Call" "no function"
        unless function.params == (← argTys) do tfail "WF-Type" s!"the arguments of `{callee}` do not match its parameters"
        if modifier == .tail then
          unless function.result == result do tfail "B-Tail" "a tail call returns what the function returns"
          temit (.tailCall f registers)
        else
          unless (declared.getD .void) == function.result do tfail "WF-Type" s!"`{callee}` returns a {repr function.result}"
          let destination ← valueDst
          temit (.call f registers destination)
  | some _ => tfail "T-Machine" "machine-tier code has no blocks, types or namespaces"

/-- Union-find over the shared registers: each register's representative. -/
def shareClasses (shares : List (Reg × Reg)) (regs : List Reg) : Reg → Reg :=
  let rec find (parent : List (Reg × Reg)) (fuel : Nat) (r : Reg) : Reg :=
    match fuel, parent.lookup r with
    | fuel + 1, some q => if q == r then r else find parent fuel q
    | _, _ => r
  let parent := shares.foldl (fun par (a, b) =>
    let ra := find par (regs.length + 1) a
    let rb := find par (regs.length + 1) b
    if ra == rb then par else (max ra rb, min ra rb) :: par) []
  find parent (regs.length + 1)

def MInst.mapRegs (f : Reg → Reg) : MInst → MInst
  | .operation o ty arguments immediates destination => .operation o ty (arguments.map f) immediates (destination.map f)
  | .call g arguments destination => .call g (arguments.map f) (destination.map f)
  | .callIndirect ty t arguments destination => .callIndirect ty (f t) (arguments.map f) (destination.map f)
  | .tailCall g arguments => .tailCall g (arguments.map f)
  | .tailCallIndirect ty t arguments => .tailCallIndirect ty (f t) (arguments.map f)
  | .ret r => .ret (r.map f)
  | .jumpIf c l => .jumpIf (f c) l
  | .move d s => .move (f d) (f s)
  | i => i

/-- Translate the machine-tier body of function `functionIndex` (`[T-Machine]`) and check it (`[WF-Order]`, `[M-Term]`). -/
def translateFunction (m : Module) (functionIndex : FuncId) (e : Lower.Entry) : Check MFunction := do
  let some function := m.function? functionIndex | fail "IR-Call" "no function"
  let .mk _ _ (.function ps _) (some (.block body)) := e.declaration
    | fail "T-Machine" s!"`{function.name}` writes its signature and body in place to be machine-tier code"
  let names := ps.map Param.name
  let regs := names.zipIdx
  let types := (List.range ps.length).zip function.params
  let labelNames := body.filterMap fun
    | .mk _ n _ (some (.call f [])) => if toString f == "compiler.assembler.place_label" then some n else none
    | _ => none
  unless labelNames.Nodup do fail "B-Label" "a label is placed once"
  let start : TState :=
    { next := ps.length, regs, types, labels := labelNames.zipIdx }
  let ((), s) ← (body.forM (translateLine m (e.path.dropLast) function.result)).run start
  let allRegs := s.types.map (·.1)
  let rep := shareClasses s.shares allRegs
  let machineFunction : MFunction :=
    { params := (List.range ps.length).map rep,
      regTys := s.types.filter (fun (r, _) => rep r == r),
      code := s.code.map (MInst.mapRegs rep) }
  checkFunction machineFunction |>.inFunc functionIndex
  pure machineFunction

/-! ## Machine programs from `.ir.doir` -/

/-- A program's machine code: `[M-Select]` for each function the graph defines, `[T-Machine]` for each machine-tier body. -/
def ofLowered (lowered : Lower.Lowered) : Check MProgram := do
  let m := lowered.module
  let mut code : Array (Option MFunction) := #[]
  for (function, i) in m.functions.zipIdx do
    match function.body, lowered.machine.lookup i with
    | some r, _ =>
      let machineFunction := selectFunction m function r
      checkFunction machineFunction |>.inFunc i
      code := code.push (some machineFunction)
    | none, some e => code := code.push (some (← translateFunction m i e))
    | none, none => code := code.push none
  pure { module := m, code }

def checkSource (source : String) : Check MProgram := do
  match Parse.parseProgram source with
  | .ok p => ofLowered (← Lower.lowerProgramFull p)
  | .error s => .error (Lower.tagged s)

def runSource (source : String) (entry : String) (arguments : List Value) : Except Diag (Outcome × Array Event) := do
  let p ← checkSource source
  match p.module.functions.findIdx? (·.name == entry) with
  | some f => pure (runMachine p f arguments)
  | none => pure (.stuck s!"no function `{entry}`", #[])

/-! ## Lockstep with the graph semantics

**[M-Refine] The machine engine refines the graph.**
For every accepted worked program, running its `[M-Select]` machine code gives an outcome and events that refine running the graph (`[Refine]`), under each schedule the program lists. -/

def lockstepCase (c : Programs.Case) : Option String :=
  match c.verdict, c.rejectRule with
  | .ok m, none =>
    match m.functions.findIdx? (·.name == c.entry) with
    | none => none
    | some f =>
      match ofLowered { module := m, table := {}, machine := [] } with
      | .error d => some s!"{c.tag}.{c.name}: no machine code: {d}"
      | .ok p =>
        -- Under each schedule the case lists, the same schedule on both (`[H-Det]`).
        c.schedules.findSome? fun schedule =>
          let specification := Doir.run m f c.arguments (host := c.host) (schedule := schedule)
          let impl := runMachine p f c.arguments (host := c.host) (schedule := schedule)
          -- `[Refine]` accepts running out of fuel against a run that overflowed, so a case stating an overflow checks the engine overflows too (`[H-Stack]`).
          if c.outcome == some (.trapped .stackOverflow) && impl.1 != .trapped .stackOverflow then
            some s!"{c.tag}.{c.name}: machine {impl.1.render}, expected a stack overflow"
          else if refines (impl.1, impl.2.toList) (specification.1, specification.2.toList) then none
          else some s!"{c.tag}.{c.name}: machine {impl.1.render}, graph {specification.1.render}"
  | _, _ => none

#guard (Programs.all.filterMap lockstepCase) == []

/-! ## Machine-tier programs -/

structure Case where
  name : String
  source : String
  entry : String := "main"
  arguments : List Value := []
  rejectRule : Option String := none
  outcome : Option Outcome := none

def Case.passes (c : Case) : Bool :=
  match runSource c.source c.entry c.arguments, c.rejectRule with
  | .error d, some r => d.rule == r
  | .error _, none => false
  | .ok _, some _ => false
  | .ok (o, _), none => match c.outcome with
    | some want => refines (o, []) (want, [])
    | none => true

/-- A loop in machine-tier code: the sum of `0 … limit-1`.
`accumulator` and `counter` each share their register with what an iteration writes, so the jump back carries them. -/
def sumSource : String := "
sum_below : (limit: std.u64) -> std.u64 = {
    accumulator : std.u64 = 0
    counter : std.u64 = 0
    one : std.u64 = 1
    top : compiler.assembler.label = compiler.assembler.place_label()
    done : std.u1 = std.integer.is_equal(counter, limit)
    _ : void = compiler.assembler.jump_to_if(done, finish)
    next_accumulator : std.u64 = std.integer.add(accumulator, counter)
    next_counter : std.u64 = std.integer.add(counter, one)
    _ : std.u64 = compiler.assembler.share_register(accumulator, next_accumulator)
    _ : std.u64 = compiler.assembler.share_register(counter, next_counter)
    _ : void = compiler.assembler.jump_to(top)
    finish : compiler.assembler.label = compiler.assembler.place_label()
    _ : _ = compiler.return(accumulator)
}
"

def sumLoop : Case :=
  { name := "loop_through_shared_registers", source := sumSource, entry := "sum_below",
    arguments := [Programs.u 64 5], outcome := some (.returned (some (Programs.u 64 10))) }

/-- Structured code calls machine-tier code like any function. -/
def callerSource : String := sumSource ++ "
main : () -> std.u64 = {
    ten_constant : std.u64 = 10
    ten : std.u64 = compiler.stages.comptime_to_runtime(ten_constant)
    result : std.u64 = sum_below(ten)
    _ : _ = compiler.return(result)
}
"

def calledFromGraph : Case :=
  { name := "graph_calls_machine_code", source := callerSource,
    outcome := some (.returned (some (Programs.u 64 45))) }

def unorderedSource : String := "
choose : (condition: std.u1) -> std.u32 = {
    _ : void = compiler.assembler.jump_to_if(condition, skip)
    value : std.u32 = 7
    skip : compiler.assembler.label = compiler.assembler.place_label()
    _ : _ = compiler.return(value)
}
"

def readBeforeWrite : Case :=
  { name := "register_read_on_a_path_that_skips_its_write", source := unorderedSource,
    entry := "choose", rejectRule := some "WF-Order" }

def fallOff : Case :=
  { name := "code_that_runs_off_its_end", entry := "spin", rejectRule := some "M-Term",
    source := "
spin : (condition: std.u1) -> std.u32 = {
    top : compiler.assembler.label = compiler.assembler.place_label()
    _ : void = compiler.assembler.jump_to_if(condition, top)
}
" }

def shareTypes : Case :=
  { name := "share_registers_of_different_types", entry := "share", rejectRule := some "REG-Share",
    source := "
share : (wide: std.u32, narrow: std.u8) -> std.u32 = {
    _ : std.u32 = compiler.assembler.share_register(wide, narrow)
    _ : _ = compiler.return(wide)
}
" }

def labelInStructured : Case :=
  { name := "label_inside_a_block", entry := "labelled", rejectRule := some "T-Tier",
    source := "
labelled : (condition: std.u1) -> std.u32 = {
    body : block = {
        inner_label : compiler.assembler.label = compiler.assembler.place_label()
        _ : _ = compiler.block_result(nothing)
    }
    _ : void = compiler.run_block(body)
    one_constant : std.u32 = 1
    one : std.u32 = compiler.stages.comptime_to_runtime(one_constant)
    _ : _ = compiler.return(one)
}
" }

/-- A run-time-sized stack buffer in machine-tier code (`[MEM-Stack]`), filled by a loop with `0 … count-1` and summed back through an address turned into a pointer (`[MEM-Expose]`). -/
def bufferSource : String := "
buffer_sum : (count: std.u64) -> std.u64 = {
    buffer : std.pointer = std.stack.allocate(std.u64, count)
    address : std.u64 = std.reinterpret_bits(buffer)
    accumulator : std.u64 = 0
    counter : std.u64 = 0
    one : std.u64 = 1
    eight : std.u64 = 8
    top : compiler.assembler.label = compiler.assembler.place_label()
    done : std.u1 = std.integer.is_equal(counter, count)
    _ : void = compiler.assembler.jump_to_if(done, finish)
    offset : std.u64 = std.integer.multiply(counter, eight)
    element_address : std.u64 = std.integer.add(address, offset)
    element : std.pointer = std.reinterpret_bits(element_address)
    _ : void = std.pointers.store(element, counter)
    stored : std.u64 = std.pointers.load(element)
    next_accumulator : std.u64 = std.integer.add(accumulator, stored)
    next_counter : std.u64 = std.integer.add(counter, one)
    _ : std.u64 = compiler.assembler.share_register(accumulator, next_accumulator)
    _ : std.u64 = compiler.assembler.share_register(counter, next_counter)
    _ : void = compiler.assembler.jump_to(top)
    finish : compiler.assembler.label = compiler.assembler.place_label()
    _ : _ = compiler.return(accumulator)
}
"

def bufferLoop : Case :=
  { name := "runtime_sized_stack_buffer", source := bufferSource, entry := "buffer_sum",
    arguments := [Programs.u 64 5], outcome := some (.returned (some (Programs.u 64 10))) }

def bufferCountType : Case :=
  { name := "stack_count_is_a_u64", entry := "buffer", rejectRule := some "WF-Type",
    source := "
buffer : (count: std.u32) -> std.u64 = {
    start : compiler.assembler.label = compiler.assembler.place_label()
    cells : std.pointer = std.stack.allocate(std.u64, count)
    zero : std.u64 = 0
    _ : _ = compiler.return(zero)
}
" }

def all : List Case :=
  [sumLoop, calledFromGraph, readBeforeWrite, fallOff, shareTypes, labelInStructured, bufferLoop, bufferCountType]

-- A function, not a constant, and kept out of closed-term extraction: a compiled program computes its constants when it starts, and these run every example.
set_option compiler.extract_closed false in
def failures (_ : Unit) : List String := (all.filter (!·.passes)).map (·.name)

#guard failures () == []

end Doir.Machine
