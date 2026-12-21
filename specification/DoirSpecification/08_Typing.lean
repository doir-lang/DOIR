import DoirSpecification.«07_Schema»

/-!
# Layout, Well-Formedness and Target Legality

This module says which modules are DOIR IR at all.
`verifyModule` is the IR verifier: the compiler runs the same checks after the frontend, after every pass under `--verify-passes`, and before emission, and a module it rejects never reaches a backend.
`checkLegal` is `[T-Legal]`, the extra conditions a module must meet once it has been lowered for a particular target.

Every check reports a `Diag` naming the rule it enforces, so the conformance corpus can assert on the tag.
-/

namespace Doir
open _root_.Mizu

/-- A verifier diagnostic: the rule broken, a message with a hint, and where. -/
structure Diag where
  rule : String
  message : String
  func : Option FuncId := none
  /-- The offending value, when there is one. -/
  value : Option VarId := none
  deriving Repr, Inhabited, BEq

instance : ToString Diag where
  toString d :=
    let at_ := match d.func, d.value with
      | some f, some v => s!" (function {f}, at %{v})"
      | some f, none => s!" (function {f})"
      | none, some v => s!" (at %{v})"
      | none, none => ""
    s!"[{d.rule}] {d.message}{at_}"

abbrev Check := Except Diag

def fail {α : Type} (rule message : String) : Check α := .error { rule, message }

def require (cond : Bool) (rule message : String) : Check Unit :=
  if cond then pure () else fail rule message

/-- Run `k`, attaching a function to any diagnostic it reports. -/
def Check.inFunc {α : Type} (k : Check α) (f : FuncId) : Check α :=
  match k with
  | .ok a => .ok a
  | .error d => .error { d with func := d.func <|> some f }

/-- Run `k`, attaching a value to any diagnostic it reports. -/
def Check.atValue {α : Type} (k : Check α) (v : Option VarId) : Check α :=
  match k with
  | .ok a => .ok a
  | .error d => .error { d with value := d.value <|> v }

/-! ## Layout -/

/-- A type's size and alignment, in bits (`[Size-Bits]`). -/
structure Layout where
  size : Nat
  align : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Bits a value occupies when stored on its own: its size rounded up to whole bytes. -/
def Layout.storage (l : Layout) : Nat := alignUp l.size 8
/-- Alignment in memory, never below one byte. -/
def Layout.memAlign (l : Layout) : Nat := max l.align 8
/-- Distance between consecutive array elements. -/
def Layout.stride (l : Layout) : Nat := alignUp l.storage l.memAlign

/-- The least power of two that is at least `n` (and at least 1). -/
def nextPow2 (n : Nat) : Nat := go 1 n
where
  go (p : Nat) : Nat → Nat
    | 0 => p
    | fuel + 1 => if p ≥ n then p else go (2 * p) fuel

/-- An aggregate's layout and the bit offset of each field. -/
structure AggLayout where
  layout : Layout
  offsets : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- Whether `n` is a positive power of two. -/
def isPow2 (n : Nat) : Bool := n > 0 && nextPow2 n == n

mutual
/-- **[S-Layout] The layout of each type.**

An integer of `w` bits has size `w` and the alignment of its storage rounded up to a power of two, so `u1` is aligned to a byte, and `i32` to 32 bits.
`f32` and `f64` are aligned to their size.
A pointer is 64 bits on every DOIR v2 target.
`void` has size 0.
Aggregates are laid out by `[S-Field]`.

Laying out an aggregate that contains itself by value never finishes; it is the cycle `[Q-Cycle]`, reported once the nesting is deeper than the module has types. -/
def layoutOf (m : Module) : Nat → Ty → Check Layout
  | _, .int w _ => pure ⟨w, nextPow2 (alignUp w 8)⟩
  | _, .float f => pure ⟨f.width, f.width⟩
  | _, .ptr => pure ⟨64, 64⟩
  | _, .void => pure ⟨0, 8⟩
  | _, .state => pure ⟨0, 8⟩
  | fuel, .agg i => return (← aggLayout m fuel i).layout

/-- **[S-Field] Fields are laid out in order, each at the next offset its alignment allows.**

For each field, take its width and alignment: in a `packed` aggregate its exact `size` and alignment 1 bit; otherwise its whole-byte storage and its memory alignment.
The first field is at offset 0, and each next field at the previous field's end rounded up to its own alignment.
In a `union` every field is at offset 0.

The aggregate is aligned to its most-aligned field (at least a byte), raised to `alignBits` when that is given, and padded at the end to a multiple of its alignment unless it is packed.
A packed aggregate is packed to the bit: `{ a: u1, b: u2 }` packed has size 3 with `b` at bit 1.
Only the packed aggregate as a whole occupies whole bytes when stored.

A packed aggregate may hold only integers, floats and packed aggregates, because a pointer must start on a byte to keep its provenance (`[MEM-Ptr]`). -/
def aggLayout (m : Module) : Nat → Nat → Check AggLayout
  | 0, i => fail "Q-Cycle" s!"aggregate {i} contains itself by value; hold it through a pointer instead"
  | fuel + 1, i => do
    let some d := m.agg? i | fail "WF-Ty" s!"there is no aggregate type {i}; the module declares {m.types.length}"
    require (!(d.packed && d.union)) "S-Field" s!"aggregate `{d.name}` is both packed and a union; choose one"
    let fieldLayouts ← fieldLayoutsOf m fuel d.fields
    if d.packed then
      for t in d.fields do
        match t with
        | .int .. | .float _ => pure ()
        | .agg j => do
          let some dj := m.agg? j | fail "WF-Ty" s!"there is no aggregate type {j}"
          require dj.packed "S-Field" s!"packed aggregate `{d.name}` holds unpacked aggregate `{dj.name}`; pack it or hold it through a pointer"
        | _ => fail "S-Field" s!"packed aggregate `{d.name}` holds a pointer; pointers must start on a byte, so unpack the aggregate"
    let widths := fieldLayouts.map (fun l => if d.packed then (l.size, 1) else (l.storage, l.memAlign))
    let natural := widths.foldl (fun acc wa => max acc wa.2) 8
    let align ← match d.alignBits with
      | none => pure natural
      | some a => do
        require (!d.packed) "S-Field" s!"aggregate `{d.name}` is packed and cannot be over-aligned"
        require (isPow2 a && a % 8 == 0 && a ≥ natural) "S-Field"
          s!"alignment {a} for `{d.name}` must be a power-of-two multiple of 8 bits and at least its natural alignment {natural}"
        pure a
    let (offsets, endBits) :=
      if d.union then (widths.map (fun _ => 0), widths.foldl (fun acc wa => max acc wa.1) 0)
      else
        let step := fun (acc : List Nat × Nat) (wa : Nat × Nat) =>
          let o := alignUp acc.2 wa.2
          (acc.1 ++ [o], o + wa.1)
        widths.foldl step ([], 0)
    let size := if d.packed then endBits else alignUp endBits align
    pure ⟨⟨size, align⟩, offsets⟩

def fieldLayoutsOf (m : Module) (fuel : Nat) : List Ty → Check (List Layout)
  | [] => pure []
  | t :: ts => do
    require (t != .void && t != .state) "WF-Ty" "an aggregate field cannot have type void or state"
    let l ← layoutOf m fuel t
    let ls ← fieldLayoutsOf m fuel ts
    pure (l :: ls)
end

/-- Layout with enough fuel to lay out any acyclic type of the module. -/
def Module.layout (m : Module) (t : Ty) : Check Layout := layoutOf m (m.types.length + 1) t
def Module.aggLayout (m : Module) (i : Nat) : Check AggLayout := Doir.aggLayout m (m.types.length + 1) i

/-- Bytes a value of type `t` occupies in memory. -/
def Module.storageBytes (m : Module) (t : Ty) : Check Nat := do
  return (← m.layout t).storage / 8

section LayoutExamples
private def exampleTypes : Module :=
  { types := [
      { name := "pair", fields := [.u8, .u32] },
      { name := "bits", fields := [.u1, .int 2 false], packed := true },
      { name := "either", fields := [.u8, .u64], union := true },
      { name := "page", fields := [.u8], alignBits := some 32768 },
      { name := "loop", fields := [.agg 4] } ] }

#guard (exampleTypes.aggLayout 0).toOption == some ⟨⟨64, 32⟩, [0, 32]⟩
#guard (exampleTypes.aggLayout 1).toOption == some ⟨⟨3, 8⟩, [0, 1]⟩
#guard (exampleTypes.aggLayout 2).toOption == some ⟨⟨64, 64⟩, [0, 0]⟩
#guard (exampleTypes.aggLayout 3).toOption == some ⟨⟨32768, 32768⟩, [0]⟩
#guard ((exampleTypes.aggLayout 4).toOption).isNone
#guard (match exampleTypes.aggLayout 4 with | .error d => d.rule == "Q-Cycle" | .ok _ => false)
#guard (exampleTypes.layout .u1).toOption == some ⟨1, 8⟩
#guard ((exampleTypes.layout .u1).toOption.map Layout.stride) == some 8
end LayoutExamples

/-! ## Well-formed types -/

/-- **[WF-Ty] Types name real things.**

An integer is 1 to 64 bits wide; an aggregate index names a declared aggregate.
`void` is only the result of a function or the type operand of a node that takes no type: no value, argument, field or global has type `void`.
`state` values flow between nodes and regions but are never stored in memory. -/
def checkTy (m : Module) : Ty → Check Unit
  | .int w _ => require (0 < w && w ≤ 64) "WF-Ty" s!"integer width {w} is outside 1..64"
  | .agg i => require (i < m.types.length) "WF-Ty" s!"there is no aggregate type {i}"
  | _ => pure ()

def checkValueTy (m : Module) (t : Ty) : Check Unit := do
  checkTy m t
  require (t != .void) "WF-Ty" "a value cannot have type void"

/-- A type that memory can hold. -/
def checkStorableTy (m : Module) (t : Ty) : Check Unit := do
  checkValueTy m t
  require (t != .state) "RV-State" "the state has no runtime form and cannot be stored"

/-! ## Node typing -/

/-- **[WF-Result] A simple node's output types follow from its opcode, type operand and immediates alone.**

Because they never depend on the operands' types, the type of every value in a function is known after one pass over its definitions, before any operand is checked.
Nodes that take the state also output it, last (`[RV-State]`). -/
def resultTys (m : Module) (operation : Opcode) (ty : Ty) (immediates : List Int) : Check (List Ty) :=
  match operation.cls with
  | .compare | .overflow | .floatCompare => pure [.u1]
  | .trap => pure [.state]
  | _ => match operation with
    | .nullptr | .ptrAdd | .fieldPtr | .elemPtr | .globalAddr | .funcAddr => pure [.ptr]
    | .alloca | .intToPtr => pure [.ptr, .state]
    | .ptrToInt => pure [ty, .state]
    | .load | .loadVolatile | .div | .rem | .fToI => pure [ty, .state]
    | .store | .storeVolatile | .fence | .atomicStore => pure [.state]
    | .atomicLoad | .atomicAdd | .atomicSubtract | .atomicAnd | .atomicOr | .atomicXor
    | .atomicExchange | .atomicMinimum | .atomicMaximum | .atomicCompareExchange
    | .atomicFloatAdd | .atomicFloatSubtract => pure [ty, .state]
    | .aggGet => do
      let .agg a := ty | fail "WF-Type" "agg_get takes an aggregate type operand"
      let some d := m.agg? a | fail "WF-Ty" s!"there is no aggregate type {a}"
      let [k] := immediates | fail "WF-Type" "agg_get takes one immediate, the field index"
      let some t := d.fields[k.toNat]? | fail "WF-Type" s!"`{d.name}` has no field {k}"
      pure [t]
    | .call | .tailCall => do
      let [f] := immediates | fail "WF-Type" s!"`{operation.mnemonic}` takes one immediate, the callee's function index"
      let some function := m.function? f.toNat | fail "IR-Call" s!"there is no function {f}"
      pure ((if function.result == .void then [] else [function.result]) ++ [.state])
    | .callIndirect | .tailCallIndirect => pure ((if ty == .void then [] else [ty]) ++ [.state])
    | _ => pure [ty]

/-- **[V-Literal] A constant fits its type.**

An integer constant of `w` bits fits when it is in `0 .. 2^w - 1`, or, on a signed type, when it is a negative number down to `-2^(w-1)`; `0xFF` on `i8` is the bit pattern of −1.
A float constant is given as its IEEE 754 bit pattern, so it fits when it is a valid bit pattern of the format. -/
def literalFits (t : Ty) (k : Int) : Bool :=
  match t with
  | .int w s => (0 ≤ k && k < 2 ^ w) || (s && -(2 ^ (w - 1) : Int) ≤ k && k < 0)
  | .float f => 0 ≤ k && k < 2 ^ f.width
  | _ => false

/-- Whether a byte alignment immediate is 0 (natural) or a power of two. -/
def alignImmOk (a : Int) : Bool := a == 0 || (a > 0 && isPow2 a.toNat)

/-- **[WF-Atomic] Atomics take the types and orderings they can honour.**

- The ordering immediate is one of `orderingOfImmediate`'s: an atomic load acquires (`acquire` or `sequentiallyConsistent`), an atomic store releases (`release` or `sequentiallyConsistent`), and a read-modify-write or fence may take any of the four.
- `atomic_load`, `atomic_store` and `atomic_exchange` move an integer of 8, 16, 32 or 64 bits, a pointer, or a float; `atomic_compare_exchange` an integer or a pointer, since float equality is not bit equality; the integer read-modify-writes an integer; and `atomic_float_add` and `atomic_float_subtract` a float.
- The operands are the address, then the stored value, the operand, or the expected and desired values, of the type operand (`[MEM-Atomic]`).

An atomic location must be aligned to its size at run time (`[MEM-Atomic]`); a field of a packed aggregate generally is not, so atomics on packed fields are undefined rather than torn. -/
def checkAtomic (operation : Opcode) (ty : Ty) (argTys : List Ty) (immediates : List Int) :
    Check Unit := do
  let [o] := immediates | fail "WF-Atomic" s!"`{operation.mnemonic}` takes one immediate, its ordering"
  let some ordering := orderingOfImmediate o | fail "WF-Atomic" s!"{o} is not an ordering (1 to 4)"
  let integer := match ty with | .int w _ => [8, 16, 32, 64].contains w | _ => false
  let float := ty matches .float _
  let (typeFits, orderingFits, operands) : Bool × Bool × List Ty := match operation with
    | .atomicLoad => (integer || ty == .ptr || float, ordering.isAtLeastAcquire, [])
    | .atomicStore => (integer || ty == .ptr || float, ordering.isAtLeastRelease, [ty])
    | .atomicExchange => (integer || ty == .ptr || float, true, [ty])
    | .atomicCompareExchange => (integer || ty == .ptr, true, [ty, ty])
    | .atomicFloatAdd | .atomicFloatSubtract => (float, true, [ty])
    | _ => (integer, true, [ty])
  require typeFits "WF-Atomic" s!"`{operation.mnemonic}` does not work on {repr ty}"
  require orderingFits "WF-Atomic"
    s!"`{operation.mnemonic}` cannot be {repr ordering}: an atomic load acquires and an atomic store releases"
  require (argTys == .ptr :: operands) "WF-Type"
    s!"`{operation.mnemonic}` expects operands of types {repr (Ty.ptr :: operands)}, got {repr argTys}"

/-- **[WF-Type] Operands have the types their opcode requires.**

Each opcode class has one typing rule (operand types below exclude the trailing `state` of an effectful node, which is checked separately):

- integer arithmetic takes and returns its integer type operand; comparisons take two integers or two pointers and return `u1`;
- `widen` grows and `truncate` shrinks an integer to the type operand; `bitcast` relabels a scalar as another scalar of the same width;
- float operations take and return their float type operand;
- `select c a b` takes a `u1` and two values of its type operand;
- `load` and `store` move one value of the type operand through a pointer, with a byte alignment immediate (0 for natural alignment);
- `alloca` takes no operand, or one `u64`, the number of elements of its type operand it allocates (`[MEM-Stack]`), and a byte alignment immediate;
- `ptr_to_int` takes a pointer and yields a `u64`; `int_to_ptr` takes a `u64` and yields a pointer, its type operand `ptr` (`[MEM-Expose]`);
- `field_ptr` and `agg_get`/`agg_set` take a field index immediate that must exist; a union value is built, read and written through its first field only (`[TF-Construct]`), and its other members are reached through memory;
- `call` and `tail_call` take arguments matching their callee's parameters exactly;
- atomics and `fence` follow `[WF-Atomic]`. -/
def checkSimple (m : Module) (operation : Opcode) (ty : Ty) (allArgTys : List Ty) (immediates : List Int) :
    Check Unit := do
  checkTy m ty
  let argTys ← if operation.takesState then do
      require (allArgTys.getLast? == some .state) "RV-State"
        s!"`{operation.mnemonic}` is effectful and takes the current state as its last operand"
      pure allArgTys.dropLast
    else pure allArgTys
  require (!operation.takesState || !argTys.contains .state) "RV-State"
    s!"`{operation.mnemonic}` takes exactly one state operand"
  require (operation.takesState || !argTys.contains .state) "RV-State"
    s!"`{operation.mnemonic}` is pure and takes no state"
  let expect (types : List Ty) : Check Unit :=
    require (argTys == types) "WF-Type"
      s!"`{operation.mnemonic}` expects operands of types {repr types}, got {repr argTys}"
  let isInt : Ty → Bool := fun | .int .. => true | _ => false
  let isFloat : Ty → Bool := fun | .float _ => true | _ => false
  let noImms : Check Unit :=
    require immediates.isEmpty "WF-Type" s!"`{operation.mnemonic}` takes no immediates"
  match operation.cls with
  | .constant => match operation with
    | .nullptr => do expect []; noImms; require (ty == .ptr) "WF-Type" "null has type ptr"
    | _ => do
      expect []
      let [k] := immediates | fail "WF-Type" s!"`{operation.mnemonic}` takes one immediate, its value"
      require ((operation == .iconst && isInt ty) || (operation == .fconst && isFloat ty)) "WF-Type"
        s!"`{operation.mnemonic}` cannot produce a value of type {repr ty}"
      require (literalFits ty k) "V-Literal" s!"constant {k} does not fit {repr ty}"
  | .intBinary | .overflow => do
    require (isInt ty) "WF-Type" s!"`{operation.mnemonic}` works on integers; use the float form for floats"
    expect [ty, ty]; noImms
  | .intUnary => do
    require (isInt ty) "WF-Type" s!"`{operation.mnemonic}` works on integers"
    expect [ty]; noImms
  | .compare => do
    require (isInt ty || ty == .ptr) "N-Operand"
      s!"`{operation.mnemonic}` compares integers or pointers; compare floats with the f-forms and aggregates field by field"
    expect [ty, ty]; noImms
  | .floatBinary | .floatCompare => do
    require (isFloat ty) "WF-Type" s!"`{operation.mnemonic}` works on floats"
    expect [ty, ty]; noImms
  | .floatUnary => do
    require (isFloat ty) "WF-Type" s!"`{operation.mnemonic}` works on floats"
    expect [ty]; noImms
  | .conversion => do
    noImms
    let [source] := argTys | fail "WF-Type" s!"`{operation.mnemonic}` takes one operand"
    match operation, source, ty with
    | .widen, .int w _, .int m _ =>
      require (w ≤ m) "N-Convert" s!"widen goes from {w} to {m} bits; use truncate to narrow"
    | .truncate, .int w _, .int m _ =>
      require (w ≥ m) "N-Convert" s!"truncate goes from {w} to {m} bits; use widen to grow"
    | .bitcast, s, t =>
      let width : Ty → Option Nat := fun
        | .int w _ => some w | .float f => some f.width | _ => none
      require ((width s).isSome && width s == width t) "N-Convert"
        "bitcast relabels a scalar as another scalar of the same width; change width with widen or truncate"
    | .fToI, .float _, .int .. => pure ()
    | .iToF, .int .., .float _ => pure ()
    | .fConvert, .float _, .float _ => pure ()
    | operation, s, t => fail "N-Convert" s!"`{operation.mnemonic}` cannot convert {repr s} to {repr t}"
  | .select => do
    checkStorableTy m ty
    expect [.u1, ty, ty]; noImms
  | .trap => do expect []; noImms
  | .memory => match operation with
    | .alloca => do
      checkStorableTy m ty
      require (argTys == [] || argTys == [.u64]) "MEM-Stack"
        s!"alloca takes no operand, or one u64, the number of elements it allocates; got {repr argTys}"
      let [a] := immediates | fail "WF-Type" "alloca takes one immediate, its byte alignment (0 for natural)"
      require (alignImmOk a) "MEM-Stack" s!"alignment {a} is not 0 or a power of two"
    | .load | .loadVolatile => do
      checkStorableTy m ty; expect [.ptr]
      let [a] := immediates | fail "WF-Type" "load takes one immediate, its byte alignment (0 for natural)"
      require (alignImmOk a) "MEM-Access" s!"alignment {a} is not 0 or a power of two"
    | .store | .storeVolatile => do
      checkStorableTy m ty; expect [.ptr, ty]
      let [a] := immediates | fail "WF-Type" "store takes one immediate, its byte alignment (0 for natural)"
      require (alignImmOk a) "MEM-Access" s!"alignment {a} is not 0 or a power of two"
    | .ptrAdd => do
      noImms
      let [p, off] := argTys | fail "WF-Type" "ptr_add takes a pointer and a byte offset"
      require (p == .ptr && isInt off) "WF-Type" "ptr_add takes a pointer and an integer byte offset"
    | .ptrDiff => do
      noImms; expect [.ptr, .ptr]
      require (ty == .i64) "WF-Type" "ptr_diff yields an i64"
    | .ptrToInt => do
      noImms; expect [.ptr]
      require (ty == .u64) "WF-Type" "ptr_to_int yields a u64"
    | .intToPtr => do
      noImms; expect [.u64]
      require (ty == .ptr) "WF-Type" "int_to_ptr yields a ptr"
    | .fieldPtr => do
      expect [.ptr]
      let .agg a := ty | fail "WF-Type" "field_ptr takes the aggregate type the pointer points to"
      let [k] := immediates | fail "WF-Type" "field_ptr takes one immediate, the field index"
      let layout ← m.aggLayout a
      let some off := layout.offsets[k.toNat]? | fail "WF-Type" s!"aggregate {a} has no field {k}"
      require (k ≥ 0 && off % 8 == 0) "RF-FieldPtr"
        s!"field {k} starts at bit {off}, inside a byte; read it with load and agg_get instead"
    | .elemPtr => do
      checkStorableTy m ty; noImms
      let [p, index] := argTys | fail "WF-Type" "elem_ptr takes a pointer and an index"
      require (p == .ptr && isInt index) "WF-Type" "elem_ptr takes a pointer and an integer index"
    | .globalAddr => do
      expect []
      let [g] := immediates | fail "WF-Type" "global_addr takes one immediate, the global's index"
      require (0 ≤ g && g.toNat < m.globals.length) "WF-Type" s!"there is no global {g}"
    | .fence => do
      expect []
      let [o] := immediates | fail "WF-Atomic" "fence takes one immediate, its ordering"
      require (orderingOfImmediate o).isSome "WF-Atomic" s!"{o} is not an ordering (1 to 4)"
    | _ => fail "IR-Op" "unreachable opcode class"
  | .atomic => checkAtomic operation ty argTys immediates
  | .aggregate => do
    let .agg a := ty | fail "WF-Type" s!"`{operation.mnemonic}` takes an aggregate type operand"
    let some d := m.agg? a | fail "WF-Ty" s!"there is no aggregate type {a}"
    match operation with
    | .aggMake => do
      noImms
      if d.union then
        let some first := d.fields.head? | fail "TF-Construct" "an empty union has no value"
        expect [first]
      else expect d.fields
    | .aggGet => do
      expect [ty]
      let [k] := immediates | fail "WF-Type" "agg_get takes one immediate, the field index"
      require (k ≥ 0 && k.toNat < d.fields.length) "WF-Type" s!"`{d.name}` has no field {k}"
      require (!d.union || k == 0) "TF-Construct"
        s!"a union value is read through its first field; read member {k} of `{d.name}` through memory"
    | .aggSet => do
      let [k] := immediates | fail "WF-Type" "agg_set takes one immediate, the field index"
      let some t := d.fields[k.toNat]? | fail "WF-Type" s!"`{d.name}` has no field {k}"
      require (k ≥ 0) "WF-Type" "field indices are non-negative"
      require (!d.union || k == 0) "TF-Construct"
        s!"a union value is written through its first field; write member {k} of `{d.name}` through memory"
      expect [ty, t]
    | _ => fail "IR-Op" "unreachable opcode class"
  | .call => match operation with
    | .call | .tailCall => do
      let [f] := immediates | fail "WF-Type" s!"`{operation.mnemonic}` takes one immediate, the callee's function index"
      let some function := m.function? f.toNat | fail "IR-Call" s!"there is no function {f}"
      require (f ≥ 0) "IR-Call" "function indices are non-negative"
      expect function.params
    | .callIndirect | .tailCallIndirect => do
      noImms
      match argTys with
      | .ptr :: _ => pure ()
      | _ => fail "WF-Type" s!"`{operation.mnemonic}` takes a function pointer first"
    | .funcAddr => do
      expect []
      let [f] := immediates | fail "WF-Type" "func_addr takes one immediate, the function's index"
      require (0 ≤ f && f.toNat < m.functions.length) "IR-Call" s!"there is no function {f}"
    | _ => fail "IR-Op" "unreachable opcode class"

/-! ## Regions and functions -/

mutual
/-- Every value a region defines, with its type, including those of nested regions. -/
def Region.definitions (m : Module) : Region → Check (List (VarId × Ty))
  | .mk arguments nodes _ => do
    let inner ← Node.defsList m nodes
    pure (arguments ++ inner)

def Node.defsList (m : Module) : List Node → Check (List (VarId × Ty))
  | [] => pure []
  | n :: ns => do
    let a ← Node.definitions m n
    let b ← Node.defsList m ns
    pure (a ++ b)

def Node.definitions (m : Module) : Node → Check (List (VarId × Ty))
  | .simple operation ty _ immediates outputs => do
    let types ← resultTys m operation ty immediates
    require (types.length == outputs.length) "WF-Result"
      s!"`{operation.mnemonic}` has {types.length} outputs; name each one (got {outputs.length})"
    pure (outputs.zip types)
  | .gamma _ _ _ branches outputs => do
    let inner ← Region.defsList m branches
    pure (inner ++ outputs)
  | .theta _ body outputs => do
    let inner ← Region.definitions m body
    pure (inner ++ outputs)

def Region.defsList (m : Module) : List Region → Check (List (VarId × Ty))
  | [] => pure []
  | r :: registers => do
    let a ← Region.definitions m r
    let b ← Region.defsList m registers
    pure (a ++ b)
end

/-- The values a node uses directly (not inside its regions). -/
def Node.uses : Node → List VarId
  | .simple _ _ arguments _ _ => arguments
  | .gamma predicate _ inputs _ _ => predicate :: inputs
  | .theta inputs _ _ => inputs

/-- The values a node defines directly. -/
def Node.outVars : Node → List VarId
  | .simple _ _ _ _ outputs => outputs
  | .gamma _ _ _ _ outputs => outputs.map (·.1)
  | .theta _ _ outputs => outputs.map (·.1)

/-- Context threaded through region checking: the module, every value's type and the function. -/
structure RegionCtx where
  m : Module
  tyOf : VarId → Option Ty
  function : Function

def RegionCtx.typesOf (c : RegionCtx) (values : List VarId) : Check (List Ty) :=
  values.mapM fun v => match c.tyOf v with
    | some t => pure t
    | none => (fail "RV-Scope" s!"%{v} is never defined").atValue (some v)

/-- Checks of one simple node that need its surroundings: `[B-Tail]`. -/
def checkTail (c : RegionCtx) (tail : Bool) (later : List Node) (results : List VarId)
    (operation : Opcode) (ty : Ty) (immediates : List Int) (outputs : List VarId) : Check Unit := do
  require tail "B-Tail" "a tail call must be in tail position: in the function's own region, or in a branch of a gamma whose outputs are the function's results"
  require (results == outputs) "B-Tail" "a tail call's outputs must be exactly the function's results"
  let calleeResult ← if operation == .tailCallIndirect then pure ty else do
    let some f := immediates.head? | fail "WF-Type" "tail_call names its callee"
    let some callee := c.m.function? f.toNat | fail "IR-Call" s!"there is no function {f}"
    pure callee.result
  require (calleeResult == c.function.result) "B-Tail" "a tail call must return the caller's return type"
  require (later.all fun n => !(n.uses.any outputs.contains)) "B-Tail"
    "nothing may use a tail call's outputs"

/-- `[RV-State]` within one region: each state value it defines is used exactly once. -/
def checkStateLinear (c : RegionCtx) (defined : List VarId) (nodes : List Node)
    (results : List VarId) : Check Unit := do
  let allUses := nodes.flatMap Node.uses ++ results
  for v in defined.filter (c.tyOf · == some .state) do
    (require (allUses.count v == 1) "RV-State"
      s!"state %{v} is used {allUses.count v} times; thread each state into exactly one node or result").atValue (some v)

mutual
/-- **[RV-Scope] A region is closed.**

Every operand of a node, and every result of a region, is an argument of the region or an output of an earlier node of the same region.
A value of an enclosing region reaches a nested one only as an input of the γ or θ that owns it.
Listing nodes in an order where definitions come first makes the region's dataflow acyclic by construction.

**[RV-State]** also requires each `state` value a region defines to be used exactly once, as an operand or a result, so the region's effects form one chain.

**[B-Tail]** DOIR IR writes a tail call as `compiler.calls.tail(f, x)`, which lowers to `tail_call`, or to `tail_call_indirect` when `f` is a function pointer; surface `.doir` also accepts `tail f(x)`.
A `tail_call` must be in tail position: its outputs are exactly the results of its region, nothing else uses them, and the region is a function's own region or a branch of a gamma that is itself in tail position.
A gamma is in tail position when its outputs are exactly the results of a region in tail position and nothing else uses them.
So `if c { return x } else { become f(y) }` is a gamma whose second branch ends in the tail call.
A theta body is never in tail position: a loop cannot end its function.
`tail_call_indirect` is the same through a function pointer, the callee checked when it runs as `call_indirect`'s is.

A tail call is a guarantee, not an optimization: it replaces the caller's activation at every optimization level, so a chain of tail calls of any length runs in constant space.
A backend that cannot honour one refuses the program with `[B-Tail]`; it never emits an ordinary call in its place.
Tail-call-threaded interpreters such as Mizu's depend on this.
-/
def checkRegion (c : RegionCtx) (tail : Bool) (expectArgs expectResults : List Ty) :
    Region → Check Unit
  | .mk arguments nodes results => do
    require (arguments.map (·.2) == expectArgs) "RV-Region"
      s!"the region takes {repr (arguments.map (·.2))}, but is given {repr expectArgs}"
    let known ← checkNodes c tail results (arguments.map (·.1)) nodes
    for r in results do
      (require (known.contains r) "RV-Scope" s!"result %{r} is not defined in this region").atValue (some r)
    let resultTys ← c.typesOf results
    require (resultTys == expectResults) "RV-Region"
      s!"the region yields {repr resultTys}, but must yield {repr expectResults}"
    checkStateLinear c known nodes results

/-- Check nodes in order, given the values defined so far; return all values defined. -/
def checkNodes (c : RegionCtx) (tail : Bool) (results : List VarId) (known : List VarId) :
    List Node → Check (List VarId)
  | [] => pure known
  | n :: rest => do
    for u in n.uses do
      (require (known.contains u) "RV-Scope"
        s!"%{u} is not defined earlier in this region; pass it in as an input of the enclosing gamma or theta").atValue (some u)
    checkNode c tail rest results n
    checkNodes c tail results (known ++ n.outVars) rest

def checkNode (c : RegionCtx) (tail : Bool) (later : List Node) (results : List VarId) :
    Node → Check Unit
  | .simple operation ty arguments immediates outputs => do
    let opTys ← c.typesOf arguments
    (checkSimple c.m operation ty opTys immediates).atValue outputs.head?
    if operation == .tailCall || operation == .tailCallIndirect then
      (checkTail c tail later results operation ty immediates outputs).atValue outputs.head?
  | .gamma predicate cases inputs branches outputs => do
    let predTy ← c.typesOf [predicate]
    let inputTys ← c.typesOf inputs
    let first := (outputs.head?.map (·.1))
    let .int w s := predTy.headD .void
      | (fail "RV-Node" "a gamma's predicate is an integer").atValue first
    for k in cases do
      (require (literalFits (.int w s) k) "V-Literal" s!"case {k} does not fit {repr (Ty.int w s)}").atValue first
    (require cases.Nodup "RV-Node" "a gamma has a repeated case value").atValue first
    (require (branches.length == cases.length + 1) "RV-Node"
      s!"a gamma with {cases.length} cases has {cases.length + 1} branches, the last the default").atValue first
    let outVars := outputs.map (·.1)
    let branchTail := tail && results == outVars &&
      later.all fun n => !(n.uses.any outVars.contains)
    checkBranches c branchTail inputTys (outputs.map (·.2)) branches
  | .theta inputs body outputs => do
    let inputTys ← c.typesOf inputs
    (require (outputs.map (·.2) == inputTys) "RV-Node"
      "a theta's outputs have the types of its inputs, its loop variables").atValue (outputs.head?.map (·.1))
    checkRegion c false inputTys (.u1 :: inputTys) body

def checkBranches (c : RegionCtx) (tail : Bool) (inputTys outTys : List Ty) :
    List Region → Check Unit
  | [] => pure ()
  | b :: bs => do
    checkRegion c tail inputTys outTys b
    checkBranches c tail inputTys outTys bs
end

/-- **[WF-SSA] Each value is defined exactly once.**

Within a function, every region argument and every node output has its own `VarId`.
With `[RV-Scope]` this is single static assignment. -/
def checkFunction (m : Module) (functionIndex : FuncId) (function : Function) : Check Unit := do
  for t in function.params do (checkStorableTy m t).inFunc functionIndex
  checkTy m function.result |>.inFunc functionIndex
  require (function.result != .state) "RV-State" "a function returns its state implicitly, last" |>.inFunc functionIndex
  let some body := function.body | return ()
  let definitions ← (Region.definitions m body).inFunc functionIndex
  require (definitions.map (·.1)).Nodup "WF-SSA" s!"function `{function.name}` defines a value twice" |>.inFunc functionIndex
  for (_, t) in definitions do (checkValueTy m t).inFunc functionIndex
  let tyOf : VarId → Option Ty := fun v => (definitions.find? (·.1 == v)).map (·.2)
  let rets := (if function.result == .void then [] else [function.result]) ++ [.state]
  (checkRegion { m, tyOf, function } true (function.params ++ [.state]) rets body).inFunc functionIndex

/-- **[WF-Symbols] Functions and globals have distinct names.** -/
def checkNames (m : Module) : Check Unit := do
  let names := m.functions.map (·.name) ++ m.globals.map (·.name)
  require names.Nodup "WF-Symbols" "two functions or globals share a name"

/-- **[WF-Module] The IR verifier.**

A module is DOIR IR when its aggregates have finite layouts, its globals fit their types, its names are unique, and every function passes `[WF-SSA]`, `[RV-Scope]`, `[RV-State]`, `[RV-Region]`, `[WF-Type]` and `[WF-Result]`. -/
def verifyModule (m : Module) : Check Unit := do
  for (_, i) in m.types.zipIdx do
    let _ ← m.aggLayout i
  for g in m.globals do
    checkStorableTy m g.ty
    let n ← m.storageBytes g.ty
    require (g.init.length ≤ n) "MEM-Static" s!"global `{g.name}` initializes {g.init.length} bytes of a {n}-byte object"
  checkNames m
  for (function, functionIndex) in m.functions.zipIdx do
    checkFunction m functionIndex function

/-! ## Target legality -/

/-- What a target can execute without further lowering. -/
structure TargetProfile where
  name : String
  intWidths : List Nat
  floats : List FloatFormat
  /-- Whether values of aggregate type are allowed (before ABI lowering). -/
  aggregateValues : Bool
  /-- Functions whose bodies lowering has retired (`[L-Erase]`). -/
  retired : List FuncId := []

/-- The reference interpreter runs any well-formed module. -/
def TargetProfile.interpreter : TargetProfile :=
  { name := "interpreter", intWidths := (List.range 65).drop 1, floats := [.f32, .f64],
    aggregateValues := true }

/-- x86-64 after ABI lowering: machine widths only, and no aggregate values. -/
def TargetProfile.x86_64 : TargetProfile :=
  { name := "x86_64", intWidths := [1, 8, 16, 32, 64], floats := [.f32, .f64],
    aggregateValues := false }

def legalTy (p : TargetProfile) : Ty → Bool
  | .int w _ => p.intWidths.contains w
  | .float f => p.floats.contains f
  | .agg _ => p.aggregateValues
  | _ => true

mutual
def legalRegion (p : TargetProfile) (m : Module) : Region → Check Unit
  | .mk arguments nodes _ => do
    for (_, t) in arguments do
      require (legalTy p t) "T-Legal" s!"region argument of type {repr t} is not legal on {p.name}"
    legalNodes p m nodes

def legalNodes (p : TargetProfile) (m : Module) : List Node → Check Unit
  | [] => pure ()
  | n :: ns => do legalNode p m n; legalNodes p m ns

def legalRegions (p : TargetProfile) (m : Module) : List Region → Check Unit
  | [] => pure ()
  | r :: registers => do legalRegion p m r; legalRegions p m registers

def legalNode (p : TargetProfile) (m : Module) : Node → Check Unit
  | .simple operation ty _ immediates _ => do
    for t in ← resultTys m operation ty immediates do
      require (legalTy p t) "T-Legal" s!"`{operation.mnemonic}` yields {repr t}, which is not legal on {p.name}"
    require (p.aggregateValues || operation.cls != .aggregate) "T-Legal"
      s!"`{operation.mnemonic}` builds an aggregate value; {p.name} keeps aggregates in memory, so lower it first"
    if operation == .call || operation == .funcAddr || operation == .tailCall then
      if let [f] := immediates then
        require (!p.retired.contains f.toNat) "L-Erase"
          s!"`{operation.mnemonic}` refers to function {f}, which lowering for {p.name} retired"
  | .gamma _ _ _ branches outputs => do
    for (_, t) in outputs do
      require (legalTy p t) "T-Legal" s!"gamma output of type {repr t} is not legal on {p.name}"
    legalRegions p m branches
  | .theta _ body outputs => do
    for (_, t) in outputs do
      require (legalTy p t) "T-Legal" s!"theta output of type {repr t} is not legal on {p.name}"
    legalRegion p m body
end

/-- **[T-Legal] A lowered module uses only what its target executes.**

After lowering for a target, every value's type must be one the target has registers for, aggregate values must be gone if the target passes aggregates in memory, and nothing may call or take the address of a function whose body lowering retired.
That last condition is the `[L-Erase]` read barrier: once a level is lowered, an indirect path back into it is the only way to reach it again, and the verifier closes that path.

`[T-Legal]` runs after every lowering pass, so a pass that leaves an illegal type or a reference to a retired function is caught at the pass, not in emission. -/
def checkLegal (p : TargetProfile) (m : Module) : Check Unit := do
  for (function, functionIndex) in m.functions.zipIdx do
    for t in function.params ++ [function.result] do
      require (legalTy p t) "T-Legal" s!"`{function.name}` uses type {repr t}, which {p.name} cannot hold in a register" |>.inFunc functionIndex
    if let some body := function.body then
      (legalRegion p m body).inFunc functionIndex

end Doir
