import MizuSpecification.«00_Numeric»
import MizuSpecification.«01_MemoryModel»

/-!
# The Graph Schema

This module is the single source of truth for the graph form of `std`-level code (an RVSDG): its types, its opcodes, its regions and nodes, functions and modules, and the pinned attribute ids of the entity store.
A program's text is the eight forms (`01_Syntax`); `05_Lower` turns its `std`-level code into this graph, which is what passes, `doir-tv` and the interpreter work on.
`lake exe emit-schema` turns it into `generated/ir_schema.h`, which the compiler is built from, so the compiler's opcode enumeration, mnemonic table and `.bin.doir` codec cannot drift from this file (`[Schema-Single]`).
-/

namespace Doir
open _root_.Mizu

/-- **[Schema-Single] One schema generates both sides.**

The opcode list, type tags, attribute ids and `.bin.doir` constants are defined once, here.
The compiler's tables are generated from them by `lake exe emit-schema`, the Lean decoder (`12_Codec`) is written against them, and CI fails when the generated file is stale.
Adding an opcode without giving it typing and semantics in this specification therefore fails `lake build` before it can reach the compiler. -/
def schemaVersion : Nat := 2

/-! ## Types -/

/-- **[IR-Type] The types of DOIR IR.**

- `int w s` is a `w`-bit integer, signed when `s` (`[S-Numeric]`).
  `u1`, the type of conditions and comparison results, is `int 1 false`.
- `float f` is an IEEE 754 binary float of format `f` (`[N-Float]`).
- `ptr` is a pointer.
  Pointers carry provenance in the abstract machine (`[MEM-Ptr]`) but their type does not name a pointee: a load or store names the type it moves.
- `agg i` is the `i`-th aggregate type declared by the module (`[S-Nominal]`).
- `state` is the type of the memory and I/O state that effectful nodes consume and produce (`[RV-State]`).
  It has no runtime representation.
- `void` is the empty type.
  It is the result of a function that returns nothing and the type operand of nodes that need none; no value has type `void`.

The surface language keeps structural `pointer(T)`, `array(T, n)` and `function` types for checking; staging erases the pointee, because nothing in the machine depends on it. -/
inductive Ty where
  | int (width : Nat) (signed : Bool)
  | float (fmt : FloatFormat)
  | ptr
  | agg (index : Nat)
  | state
  | void
  deriving DecidableEq, Repr, Hashable, Inhabited

def Ty.u1 : Ty := .int 1 false
def Ty.u8 : Ty := .int 8 false
def Ty.i32 : Ty := .int 32 true
def Ty.u32 : Ty := .int 32 false
def Ty.i64 : Ty := .int 64 true
def Ty.u64 : Ty := .int 64 false

/-- The stable tag of each type former in `.bin.doir` and in the generated header. -/
def Ty.tag : Ty → Nat
  | .int .. => 0
  | .float _ => 1
  | .ptr => 2
  | .agg _ => 3
  | .void => 4
  | .state => 5

/-- **[S-Nominal] Declared aggregates are nominal.**

An aggregate type is a numbered declaration in its module, and two aggregate types are the same type exactly when they are the same declaration.
DOIR v1 compared aggregates structurally (`S-Struct`), which made `{ a: u32, b: u32 }` and a differently-named type with the same fields interchangeable and forced every type former to be memoized to keep identities straight.
Pointers, arrays, vectors and function types stay structural in the surface language, where they are canonical constructors.

`packed` packs fields to the bit; `union` overlaps every field at offset 0; `alignBits` raises the alignment floor (`[S-Field]`). -/
structure AggDef where
  name : String
  fields : List Ty
  packed : Bool := false
  union : Bool := false
  alignBits : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-! ## The shape of DOIR IR

DOIR IR is a **regionalized value-state dependence graph** (RVSDG).
A program is not a list of blocks joined by jumps; it is a tree of *regions*.
A region is a small dataflow graph: it takes arguments, contains nodes that compute from them, and hands back results.
Control flow is a node that owns regions:

```
 module (ω)
 ├── function f (λ)                 region: arguments (params…, state) → results (ret…, state)
 │     ├── simple node   %3 = add.u32 %1, %2
 │     ├── γ node        %4, %s1 = gamma %c [%1, %s0]     -- std.if / switch / jump_table
 │     │     ├── region 0 (arguments %a, %s)  → results …
 │     │     └── region 1 (arguments %b, %t)  → results …
 │     └── θ node        %5, %s2 = theta [%4, %s1]        -- every loop
 │           └── region (arguments %i, %u) → results (%again, %i', %u')
 ├── function g (λ) …               functions reference each other by index (φ)
 └── global k (δ)
```

Values never cross a region boundary implicitly: everything a region uses comes in as one of its arguments and everything it produces goes out as one of its results (`[RV-Scope]`).
Memory and I/O are ordered by an explicit `state` value threaded through every effectful node (`[RV-State]`), so two nodes with no path of values or state between them may run in either order.

This is the shape the surface language already has.
A DOIR block is an expression with a value; `std.if` and `std.jump_table` are γ nodes whose regions yield it; every loop is a θ node (a `while` is a γ around a θ); a function body is a λ region.
A CFG exists only inside the native backend, which schedules the graph into machine blocks for register allocation.
-/

/-! ## Opcodes -/

/-- **[IR-Op] The opcodes of simple nodes.**

The core is small and frozen (`[IR-Freeze]`): it is what both execution engines implement and what the Lean semantics defines.
Everything else — heap allocation, I/O, threads, SIMD, exceptions, coroutines — is a library over these opcodes, a target's primitive bound through `I-Extern`, or a pass that rewrites into them.
Atomics are in the core, because a library cannot make an operation indivisible (`[MEM-Atomic]`). -/
inductive Opcode where
  -- constants
  | iconst | fconst | nullptr
  -- integer arithmetic (`[N-Wrap]`, `[N-Div]`, `[N-Shift]`)
  | add | sub | mul | neg | div | rem
  | and | or | xor | not | shl | shr | rotl | rotr
  -- integer and pointer comparisons (`[N-Compare]`)
  | eq | ne | lt | le | gt | ge
  -- overflow tests (`[N-Overflow]`)
  | addOverflows | subOverflows | mulOverflows
  -- conversions (`[N-Convert]`, `[N-FloatConvert]`)
  | widen | truncate | bitcast | fToI | iToF | fConvert
  -- floating point (`[N-Float]`)
  | fadd | fsub | fmul | fdiv | fneg | fsqrt | feq | fne | flt | fle
  -- selection
  | select
  -- memory (`[MEM-*]`)
  | alloca | load | store | loadVolatile | storeVolatile
  | ptrAdd | ptrDiff | ptrToInt | fieldPtr | elemPtr | globalAddr | fence
  -- the way back from an integer to a pointer (`[MEM-Expose]`), new in schema version 2
  | intToPtr
  -- aggregate values (`[TF-Construct]`)
  | aggMake | aggGet | aggSet
  -- calls (`[IR-Call]`, `[B-Tail]`)
  | call | callIndirect | funcAddr | tailCall | tailCallIndirect
  -- traps (`[Trap]`)
  | trap
  -- atomics (`[MEM-Atomic]`)
  | atomicLoad | atomicStore | atomicAdd | atomicSubtract | atomicAnd | atomicOr | atomicXor
  | atomicExchange | atomicMinimum | atomicMaximum | atomicCompareExchange
  | atomicFloatAdd | atomicFloatSubtract
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- What kind of rule types and runs an opcode. -/
inductive OpClass where
  | constant | intBinary | intUnary | compare | overflow | conversion
  | floatBinary | floatUnary | floatCompare | select | memory | aggregate | call | trap
  | atomic
  deriving DecidableEq, Repr

/-- Every opcode, in stable order.
An opcode's position in this list is its id.
Opcodes added by a later schema version go at the end, so every earlier opcode keeps its id. -/
def Opcode.all : List Opcode :=
  [.iconst, .fconst, .nullptr,
   .add, .sub, .mul, .neg, .div, .rem, .and, .or, .xor, .not, .shl, .shr, .rotl, .rotr,
   .eq, .ne, .lt, .le, .gt, .ge,
   .addOverflows, .subOverflows, .mulOverflows,
   .widen, .truncate, .bitcast, .fToI, .iToF, .fConvert,
   .fadd, .fsub, .fmul, .fdiv, .fneg, .fsqrt, .feq, .fne, .flt, .fle,
   .select,
   .alloca, .load, .store, .loadVolatile, .storeVolatile,
   .ptrAdd, .ptrDiff, .ptrToInt, .fieldPtr, .elemPtr, .globalAddr, .fence,
   .aggMake, .aggGet, .aggSet,
   .call, .callIndirect, .funcAddr, .tailCall, .tailCallIndirect,
   .trap,
   .atomicLoad, .atomicStore, .atomicAdd, .atomicSubtract, .atomicAnd, .atomicOr, .atomicXor,
   .atomicExchange, .atomicMinimum, .atomicMaximum, .atomicCompareExchange,
   .atomicFloatAdd, .atomicFloatSubtract,
   .intToPtr]

/-- The opcode's stable numeric id, used in `.bin.doir` and the generated header. -/
def Opcode.id (operation : Opcode) : Nat := Opcode.all.idxOf operation

def Opcode.ofId? (n : Nat) : Option Opcode := Opcode.all[n]?

/-- **[IR-Freeze] The opcode set is frozen.**

`frozenOpcodes v` is the opcode list of schema version `v`, written out a second time so that changing `Opcode.all` alone fails `lake build`.
The set is closed: a new operation is a library over these opcodes, a target's primitive bound through `I-Extern`, or a pass that rewrites into them (`[IR-Op]`).
Changing the set anyway means adding a new schema version here, with its list, and bumping `schemaVersion`, which every `.bin.doir` file records, so a decoder never reads one version's ids as another's.

Version 2 adds `int_to_ptr`, the way back from an integer to a pointer (`[MEM-Expose]`), at the end, so every opcode of version 1 keeps its id.
It also changes two opcodes in place: `ptr_to_int` takes and yields the state, because exposing a block is an effect, and `alloca` takes an optional run-time element count (`[MEM-Stack]`).
A version 1 file is therefore not a version 2 file with fewer opcodes, and the decoder rejects it (`[BIN-Version]`).

The freeze is of the set and the ids.
The mnemonics, the opcodes' text spellings in `.ir.doir`, are not wire format and may still be renamed without a new version. -/
def frozenOpcodes : Nat → Option (List Opcode)
  | 1 => some
    [.iconst, .fconst, .nullptr,
     .add, .sub, .mul, .neg, .div, .rem, .and, .or, .xor, .not, .shl, .shr, .rotl, .rotr,
     .eq, .ne, .lt, .le, .gt, .ge,
     .addOverflows, .subOverflows, .mulOverflows,
     .widen, .truncate, .bitcast, .fToI, .iToF, .fConvert,
     .fadd, .fsub, .fmul, .fdiv, .fneg, .fsqrt, .feq, .fne, .flt, .fle,
     .select,
     .alloca, .load, .store, .loadVolatile, .storeVolatile,
     .ptrAdd, .ptrDiff, .ptrToInt, .fieldPtr, .elemPtr, .globalAddr, .fence,
     .aggMake, .aggGet, .aggSet,
     .call, .callIndirect, .funcAddr, .tailCall, .tailCallIndirect,
     .trap,
     .atomicLoad, .atomicStore, .atomicAdd, .atomicSubtract, .atomicAnd, .atomicOr, .atomicXor,
     .atomicExchange, .atomicMinimum, .atomicMaximum, .atomicCompareExchange,
     .atomicFloatAdd, .atomicFloatSubtract]
  | 2 => some
    [.iconst, .fconst, .nullptr,
     .add, .sub, .mul, .neg, .div, .rem, .and, .or, .xor, .not, .shl, .shr, .rotl, .rotr,
     .eq, .ne, .lt, .le, .gt, .ge,
     .addOverflows, .subOverflows, .mulOverflows,
     .widen, .truncate, .bitcast, .fToI, .iToF, .fConvert,
     .fadd, .fsub, .fmul, .fdiv, .fneg, .fsqrt, .feq, .fne, .flt, .fle,
     .select,
     .alloca, .load, .store, .loadVolatile, .storeVolatile,
     .ptrAdd, .ptrDiff, .ptrToInt, .fieldPtr, .elemPtr, .globalAddr, .fence,
     .aggMake, .aggGet, .aggSet,
     .call, .callIndirect, .funcAddr, .tailCall, .tailCallIndirect,
     .trap,
     .atomicLoad, .atomicStore, .atomicAdd, .atomicSubtract, .atomicAnd, .atomicOr, .atomicXor,
     .atomicExchange, .atomicMinimum, .atomicMaximum, .atomicCompareExchange,
     .atomicFloatAdd, .atomicFloatSubtract,
     .intToPtr]
  | _ => none

#guard frozenOpcodes schemaVersion == some Opcode.all
-- 78 opcodes, each listed once, so every id names exactly one opcode.
#guard Opcode.all.length == 78 && Opcode.all.eraseDups.length == Opcode.all.length
-- Version 2 only appends to version 1, so an opcode of both has the same id in both.
#guard match frozenOpcodes 1, frozenOpcodes 2 with
  | some one, some two => one.length == 77 && two.take one.length == one
  | _, _ => false

/-- The textual mnemonic used in `.ir.doir`. -/
def Opcode.mnemonic : Opcode → String
  | .iconst => "iconst" | .fconst => "fconst" | .nullptr => "null"
  | .add => "add" | .sub => "sub" | .mul => "mul" | .neg => "neg"
  | .div => "div" | .rem => "rem" | .and => "and" | .or => "or" | .xor => "xor"
  | .not => "not" | .shl => "shl" | .shr => "shr" | .rotl => "rotl" | .rotr => "rotr"
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"
  | .addOverflows => "add_overflows" | .subOverflows => "sub_overflows"
  | .mulOverflows => "mul_overflows"
  | .widen => "widen" | .truncate => "truncate" | .bitcast => "bitcast"
  | .fToI => "f_to_i" | .iToF => "i_to_f" | .fConvert => "f_convert"
  | .fadd => "fadd" | .fsub => "fsub" | .fmul => "fmul" | .fdiv => "fdiv"
  | .fneg => "fneg" | .fsqrt => "fsqrt"
  | .feq => "feq" | .fne => "fne" | .flt => "flt" | .fle => "fle"
  | .select => "select"
  | .alloca => "alloca" | .load => "load" | .store => "store"
  | .loadVolatile => "load_volatile" | .storeVolatile => "store_volatile"
  | .ptrAdd => "ptr_add" | .ptrDiff => "ptr_diff" | .ptrToInt => "ptr_to_int"
  | .fieldPtr => "field_ptr" | .elemPtr => "elem_ptr" | .globalAddr => "global_addr"
  | .fence => "fence" | .intToPtr => "int_to_ptr"
  | .aggMake => "agg_make" | .aggGet => "agg_get" | .aggSet => "agg_set"
  | .call => "call" | .callIndirect => "call_indirect" | .funcAddr => "func_addr"
  | .tailCall => "tail_call" | .tailCallIndirect => "tail_call_indirect"
  | .trap => "trap"
  | .atomicLoad => "atomic_load" | .atomicStore => "atomic_store"
  | .atomicAdd => "atomic_add" | .atomicSubtract => "atomic_subtract"
  | .atomicAnd => "atomic_and" | .atomicOr => "atomic_or" | .atomicXor => "atomic_xor"
  | .atomicExchange => "atomic_exchange"
  | .atomicMinimum => "atomic_minimum" | .atomicMaximum => "atomic_maximum"
  | .atomicCompareExchange => "atomic_compare_exchange"
  | .atomicFloatAdd => "atomic_float_add" | .atomicFloatSubtract => "atomic_float_subtract"

def Opcode.cls : Opcode → OpClass
  | .iconst | .fconst | .nullptr => .constant
  | .add | .sub | .mul | .div | .rem | .and | .or | .xor | .shl | .shr | .rotl | .rotr =>
    .intBinary
  | .neg | .not => .intUnary
  | .eq | .ne | .lt | .le | .gt | .ge => .compare
  | .addOverflows | .subOverflows | .mulOverflows => .overflow
  | .widen | .truncate | .bitcast | .fToI | .iToF | .fConvert => .conversion
  | .fadd | .fsub | .fmul | .fdiv => .floatBinary
  | .fneg | .fsqrt => .floatUnary
  | .feq | .fne | .flt | .fle => .floatCompare
  | .select => .select
  | .alloca | .load | .store | .loadVolatile | .storeVolatile | .ptrAdd | .ptrDiff
  | .ptrToInt | .fieldPtr | .elemPtr | .globalAddr | .fence | .intToPtr => .memory
  | .aggMake | .aggGet | .aggSet => .aggregate
  | .call | .callIndirect | .funcAddr | .tailCall | .tailCallIndirect => .call
  | .trap => .trap
  | .atomicLoad | .atomicStore | .atomicAdd | .atomicSubtract | .atomicAnd | .atomicOr
  | .atomicXor | .atomicExchange | .atomicMinimum | .atomicMaximum | .atomicCompareExchange
  | .atomicFloatAdd | .atomicFloatSubtract => .atomic

/-- **[MEM-Atomic] Atomic operations.**

An atomic operation is its base operation applied indivisibly to one location: no other thread's access to the location falls between its read and its write.
Each takes the address and the state, has the value type as its type operand, and takes its memory ordering as its first immediate (`orderingOfImmediate`):

| Opcode | Operands after the address | Gives | Writes |
| --- | --- | --- | --- |
| `atomic_load` | — | the value | nothing |
| `atomic_store` | `v` | — | `v` |
| `atomic_add`, `atomic_subtract`, `atomic_and`, `atomic_or`, `atomic_xor` | `v` | the old value | old `op` `v` (`[N-Wrap]`) |
| `atomic_minimum`, `atomic_maximum` | `v` | the old value | the smaller or larger, by the type's signedness |
| `atomic_exchange` | `v` | the old value | `v` |
| `atomic_compare_exchange` | `expected`, `desired` | the old value | `desired`, if the old value is `expected` |
| `atomic_float_add`, `atomic_float_subtract` | `v` | the old value | old `fadd`/`fsub` `v` (`[N-Float]`) |

Orderings are those of Mizu's memory model (`[MM-Ordering]`), with no relaxed one: an atomic load acquires, an atomic store releases, and a read-modify-write chooses.
A failed compare-exchange only reads, and acquires, or is sequentially consistent when the operation is.
`fence` takes an ordering too.
Which types and orderings each opcode accepts is `[WF-Atomic]`; a width the hardware lacks is a compare-exchange loop, which is the target's business, not the graph's. -/
def orderingOfImmediate : Int → Option MemoryModel.Ordering
  | 1 => some .acquire
  | 2 => some .release
  | 3 => some .acquireRelease
  | 4 => some .sequentiallyConsistent
  | _ => none

/-- The immediate that encodes an ordering, the inverse of `orderingOfImmediate`. -/
def immediateOfOrdering : MemoryModel.Ordering → Int
  | .acquire => 1
  | .release => 2
  | .acquireRelease => 3
  | .sequentiallyConsistent => 4
  | .nonAtomic => 0

#guard [1, 2, 3, 4].all fun i => (orderingOfImmediate i).map immediateOfOrdering == some i
#guard orderingOfImmediate 0 == none && orderingOfImmediate 5 == none

/-- The read-modify-write opcodes whose new value is a base opcode applied to the old value and the operand. -/
def Opcode.atomicBase : Opcode → Option Opcode
  | .atomicAdd => some .add
  | .atomicSubtract => some .sub
  | .atomicAnd => some .and
  | .atomicOr => some .or
  | .atomicXor => some .xor
  | .atomicFloatAdd => some .fadd
  | .atomicFloatSubtract => some .fsub
  | _ => none

/-- **[RV-State] Effects are ordered by a state value.**

A node that touches memory, performs I/O, calls a function, or may trap takes the current `state` as its last operand and produces the next `state` as its last result.
A function receives the state as its last argument and returns it as its last result.
Each state value is used exactly once, so the effects of a region form one chain and every topological order of the region's nodes performs them in the same order.

Traps are effects: `div`, `rem` and `f_to_i` take the state because whether a program traps before or after an observable event is observable.
`ptr_to_int` takes the state because it exposes its pointer's block, and `int_to_ptr` because what it gives depends on which blocks are exposed and live (`[MEM-Expose]`): deleting an unused `ptr_to_int` would make a later `int_to_ptr` undefined.
Pure nodes take no state and may be moved, merged or deleted freely (`[IR-Pure]`). -/
def Opcode.takesState : Opcode → Bool
  | .div | .rem | .fToI => true
  | .alloca | .load | .store | .loadVolatile | .storeVolatile | .fence => true
  | .ptrToInt | .intToPtr => true
  | .call | .callIndirect | .tailCall | .tailCallIndirect | .trap => true
  | operation => operation.cls == .atomic

/-- **[IR-Pure] Pure nodes have no effect but their result.**

An unused pure node may be deleted and two identical pure nodes may be merged.
A node is pure exactly when it takes no state.
`[IR-Pure-Effect]` proves that the evaluator keeps this promise: a pure node never traps, is never undefined, and changes nothing but its result. -/
def Opcode.pure (operation : Opcode) : Bool := !operation.takesState

theorem Opcode.ids_distinct : Opcode.all.Nodup := by decide
theorem Opcode.all_complete (operation : Opcode) : operation ∈ Opcode.all := by cases operation <;> decide
theorem Opcode.mnemonics_distinct : (Opcode.all.map Opcode.mnemonic).Nodup := by decide

theorem Opcode.ofId_id (operation : Opcode) : Opcode.ofId? operation.id = some operation := by
  cases operation <;> decide

/-! ## Regions and nodes -/

/-- An SSA value's number within its function. -/
abbrev VarId := Nat
/-- A function's position in its module's function list. -/
abbrev FuncId := Nat

mutual
/-- **[RV-Region] A region is a closed dataflow graph.**

A region declares typed arguments, lists its nodes in an order where every operand is defined before it is used, and names its results.
A region refers only to its own arguments and its own nodes' outputs (`[RV-Scope]`). -/
inductive Region where
  | mk (arguments : List (VarId × Ty)) (nodes : List Node) (results : List VarId)

/-- **[RV-Node] A node is a simple operation, a γ, or a θ.**

- `simple operation ty arguments immediates outputs`: an operation with a type operand, operands, integer immediates and outputs (`[IR-Op]`).
- `gamma predicate cases inputs branches outputs`: evaluates the integer `predicate`, takes branch `i` for the first `cases[i]` equal to it, or the last branch when none is, runs that branch's region on `inputs`, and outputs its results.
  `std.if(c, t, f)` is `gamma c [1] … [t, f]`; `std.jump_table` is a γ with one case per entry.
- `theta inputs body outputs`: runs `body` on `inputs`, then again on its results after the first, for as long as its first result, a `u1`, is 1; outputs the last results after the first.
  It is a do-while loop; a while loop is a γ around a θ. -/
inductive Node where
  | simple (operation : Opcode) (ty : Ty) (arguments : List VarId) (immediates : List Int) (outputs : List VarId)
  | gamma (predicate : VarId) (cases : List Int) (inputs : List VarId) (branches : List Region)
      (outputs : List (VarId × Ty))
  | theta (inputs : List VarId) (body : Region) (outputs : List (VarId × Ty))
end

mutual
def Region.decEq : (a b : Region) → Decidable (a = b)
  | .mk a1 n1 r1, .mk a2 n2 r2 =>
    if h1 : a1 = a2 then
      if h3 : r1 = r2 then
        match Node.decEqList n1 n2 with
        | isTrue h2 => isTrue (by subst h1 h2 h3; rfl)
        | isFalse h2 => isFalse (by intro h; injection h; contradiction)
      else isFalse (by intro h; injection h; contradiction)
    else isFalse (by intro h; injection h; contradiction)

def Region.decEqList : (a b : List Region) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | x :: xs, y :: ys =>
    match Region.decEq x y, Region.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
    | isFalse h1, _ => isFalse (by intro h; injection h; contradiction)
    | _, isFalse h2 => isFalse (by intro h; injection h; contradiction)

def Node.decEq : (a b : Node) → Decidable (a = b)
  | .simple o1 t1 a1 i1 u1, .simple o2 t2 a2 i2 u2 =>
    if h : o1 = o2 ∧ t1 = t2 ∧ a1 = a2 ∧ i1 = i2 ∧ u1 = u2 then
      isTrue (by obtain ⟨h1, h2, h3, h4, h5⟩ := h; subst h1 h2 h3 h4 h5; rfl)
    else isFalse (by intro e; injection e; simp_all)
  | .gamma p1 c1 i1 b1 o1, .gamma p2 c2 i2 b2 o2 =>
    if h : p1 = p2 ∧ c1 = c2 ∧ i1 = i2 ∧ o1 = o2 then
      match Region.decEqList b1 b2 with
      | isTrue hb => isTrue (by obtain ⟨h1, h2, h3, h4⟩ := h; subst h1 h2 h3 h4 hb; rfl)
      | isFalse hb => isFalse (by intro e; injection e; contradiction)
    else isFalse (by intro e; injection e; simp_all)
  | .theta i1 b1 o1, .theta i2 b2 o2 =>
    if h : i1 = i2 ∧ o1 = o2 then
      match Region.decEq b1 b2 with
      | isTrue hb => isTrue (by obtain ⟨h1, h2⟩ := h; subst h1 h2 hb; rfl)
      | isFalse hb => isFalse (by intro e; injection e; contradiction)
    else isFalse (by intro e; injection e; simp_all)
  | .simple .., .gamma .. | .simple .., .theta .. | .gamma .., .simple ..
  | .gamma .., .theta .. | .theta .., .simple .. | .theta .., .gamma .. =>
    isFalse (by intro e; cases e)

def Node.decEqList : (a b : List Node) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | x :: xs, y :: ys =>
    match Node.decEq x y, Node.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
    | isFalse h1, _ => isFalse (by intro h; injection h; contradiction)
    | _, isFalse h2 => isFalse (by intro h; injection h; contradiction)
end

instance : DecidableEq Region := Region.decEq
instance : DecidableEq Node := Node.decEq
instance : Inhabited Region := ⟨.mk [] [] []⟩
instance : Inhabited Node := ⟨.simple .trap .void [] [] []⟩

def Region.arguments : Region → List (VarId × Ty) | .mk a _ _ => a
def Region.nodes : Region → List Node | .mk _ n _ => n
def Region.results : Region → List VarId | .mk _ _ r => r

/-- The structural node kinds, with their stable tags in `.bin.doir`. -/
def nodeKindTags : List (String × Nat) := [("simple", 0), ("gamma", 1), ("theta", 2)]

/-- **[IR-Func] A function (λ) is a signature and, unless it is a prototype, a body.**

The body is a region whose arguments are the parameters followed by the incoming `state`, and whose results are the return value (none for `void`) followed by the outgoing `state`.
A function without a body is a prototype (`I-Extern`): a call to it calls the definition the build binds to its name — a target primitive, a library, or the linker.
Functions refer to one another by index, so mutual recursion (RVSDG's φ) needs no node of its own. -/
structure Function where
  name : String
  params : List Ty := []
  result : Ty := .void
  body : Option Region := none
  deriving DecidableEq, Inhabited

/-- Static storage (`MEM-Static`, RVSDG's δ): a named, aligned object with byte contents.
Contents shorter than the type are zero-filled; `readOnly` storage may not be written. -/
structure Global where
  name : String
  ty : Ty
  init : List UInt8 := []
  readOnly : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- **[IR-Module] A module (ω) is its aggregates, globals and functions.**

Everything refers to everything else by position: `agg i` names `types[i]`, `call`'s immediate names `functions[i]`, `global_addr`'s names `globals[i]`.
Positions are what `.bin.doir` stores, so a module needs no symbol table to be read back. -/
structure Module where
  types : List AggDef := []
  globals : List Global := []
  functions : List Function := []
  deriving DecidableEq, Inhabited

def Module.function? (m : Module) (f : FuncId) : Option Function := m.functions[f]?
def Module.agg? (m : Module) (i : Nat) : Option AggDef := m.types[i]?

/-! ## Pinned attributes

The entity store holds attributes as plain-data components.
Core attributes have pinned ids so every library, pass and `.bin.doir` file agrees on them; library attributes are allocated ids from 64 upward when the library is loaded.
-/

/-- The kind of a field in an attribute payload. -/
inductive FieldKind where
  | entity | u8 | u32 | i32 | u64 | bytes
  deriving DecidableEq, Repr

/-- A pinned attribute: its id, name, payload, and whether it is keyed by target. -/
structure AttrDef where
  id : Nat
  name : String
  payload : List (String × FieldKind)
  targetKeyed : Bool := false
  deriving Repr

/-- **[AT-Core] The pinned core attributes.**

Ids 1 to 63 are reserved for the core; these are the ones defined.
Every payload is plain data: entity ids and fixed-width integers, with byte strings stored as interned ids (`bytes`).
No attribute owns memory or has a destructor, so the store can copy, hash, compare and serialize every component by reflection.

`location` carries both ends of a span (`end_line`, `end_column`), which source-based coverage needs.
`region_role` records which surface construct a region came from (`if_then`, `if_else`, `switch_case`, `loop_body`).
`extra_successor` belongs to the backend's private control-flow graph, never to DOIR IR. -/
def AttrDef.core : List AttrDef :=
  [ ⟨1, "location", [("file", .bytes), ("byte_start", .u64), ("byte_end", .u64),
      ("line", .u32), ("column", .u32), ("end_line", .u32), ("end_column", .u32)], false⟩,
    ⟨2, "flags", [("bits", .u64)], false⟩,
    ⟨3, "name", [("text", .bytes)], false⟩,
    ⟨4, "symbol_name", [("text", .bytes)], false⟩,
    ⟨5, "parent", [("region", .entity)], false⟩,
    ⟨6, "type_of", [("type_entity", .entity)], true⟩,
    ⟨7, "type_layout", [("size_bits", .u64), ("align_bits", .u64), ("stride_bits", .u64)], true⟩,
    ⟨8, "comptime_value", [("kind", .u8), ("bits", .u64), ("entity_reference", .entity)], true⟩,
    ⟨9, "lowered_from", [("source", .entity), ("region_role", .u8)], false⟩,
    ⟨10, "effect_edge", [("previous", .entity), ("kind", .u8)], false⟩,
    ⟨11, "extra_successor", [("label", .entity)], false⟩,
    ⟨12, "physical_register", [("kind", .u8), ("register_index", .u32), ("frame_offset", .i32)], true⟩,
    ⟨13, "code_span", [("section", .entity), ("start_offset", .u64), ("end_offset", .u64)], true⟩,
    ⟨14, "linker_metadata", [("binding", .u8), ("visibility", .u8), ("section_group", .bytes),
      ("initialization_priority", .i32)], false⟩,
    ⟨15, "intrinsic_id", [("id", .u32)], false⟩,
    ⟨16, "field_layout", [("offset_bits", .u64)], true⟩,
    ⟨17, "abi_override", [("abi", .entity)], false⟩,
    ⟨18, "mangler_override", [("hook", .entity), ("mode", .u8)], false⟩,
    ⟨19, "no_alias", [("scope", .entity)], false⟩,
    ⟨20, "alias_scope", [("scope", .entity)], false⟩ ]

/-- The first id a library attribute may receive. -/
def AttrDef.firstLibraryId : Nat := 64

theorem AttrDef.core_ids_distinct : (AttrDef.core.map (·.id)).Nodup := by decide
theorem AttrDef.core_ids_reserved :
    AttrDef.core.all (fun a => 0 < a.id && a.id < AttrDef.firstLibraryId) = true := by decide

/-- **[AT-Flags] Level-0 flags are language-agnostic.**

The `flags` attribute holds only flags the core itself reads.
Frontend- and ABI-specific facts (C++ constructors, member functions, complex numbers, `f80`) are library attributes, never core flags. -/
def coreFlags : List (String × Nat) :=
  [("export", 0), ("internal", 1), ("comptime", 2), ("always_comptime", 3),
   ("never_comptime", 4), ("inline", 5), ("never_inline", 6), ("flatten", 7),
   ("read_only", 8), ("no_unwind", 9), ("naked", 10), ("no_red_zone", 11),
   ("thread_local", 12)]

theorem coreFlags_bits_distinct : (coreFlags.map (·.2)).Nodup := by decide

end Doir
