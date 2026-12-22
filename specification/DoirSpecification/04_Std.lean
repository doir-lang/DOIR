import DoirSpecification.«07_Schema»

/-!
# `std`, the Common Language

`std` is the language every frontend is expected, but not required, to speak, and every backend implements.
A frontend that lowers onto `std` gets every backend for free; a backend that implements `std` runs every such frontend.
Code may also skip `std` and call a backend's own instructions or Level 0 directly: a `std`-free build, a Level-1 architecture or format, or inline assembly.
That code means whatever its backend says.

This module is the part of `std` this specification gives a meaning to: its value types, its constants, and its runtime primitives, by their `standard.doir` names.
Every name below is an ordinary declaration of `std`; what makes it special is only that the specification says what a call to it does (`[STD-Prim]`), and that every backend's implementation must refine that (`[Refine]`).

Each primitive is defined in `05_Lower` by the node of the graph form it becomes: `std.integer.add` becomes an `add` node, `std.if` a γ node, `std.while` a θ node.
The graph form is what passes, `doir-tv` and the reference interpreter work on, and its semantics is in `09_Semantics`.
-/

namespace Doir.Std
open _root_.Mizu
open Doir

/-- **[STD-Types] The value types of `std`.**

`std` re-exports its backend's machine types (`std.u32 : alias = machine.u32`), so a backend decides which widths it has (`[T-Optional]`); the reference semantics has all of them.
`pointer_sized` is 64 bits, as on every DOIR v2 target, and `byte_pointer` is the pointer to bytes.
`void` is the builtin empty type, whose one value is `nothing`. -/
def types : List (String × Ty) :=
  [("std.u1", .u1), ("std.u8", .u8), ("std.u16", .int 16 false), ("std.u32", .u32),
   ("std.u64", .u64), ("std.i8", .int 8 true), ("std.i16", .int 16 true),
   ("std.i32", .i32), ("std.i64", .i64), ("std.f32", .float .f32), ("std.f64", .float .f64),
   ("std.pointer_sized", .u64), ("std.byte", .u8), ("std.byte_pointer", .ptr),
   ("void", .void)]

/-- **[STD-Const] The constants of `std`.**
`std.true` and `std.false` are the `u1` values 1 and 0, `nothing` is the value of `void`, and `std.pointers.null` is the null pointer.
`compiler.entities.none` is the entity 0, which is none.
`std.atomics.{acquire, release, acquire_release, sequentially_consistent}` are the memory orderings, `u8` values known at compile time that the atomics take last (`[MEM-Atomic]`). -/
inductive Constant where
  | bool (b : Bool)
  | nothing
  | null
  | noEntity
  | ordering (o : MemoryModel.Ordering)
  deriving DecidableEq, Repr

def constants : List (String × Constant) :=
  [("std.true", .bool true), ("std.false", .bool false), ("nothing", .nothing),
   ("std.pointers.null", .null), ("compiler.entities.none", .noEntity),
   ("std.atomics.acquire", .ordering .acquire), ("std.atomics.release", .ordering .release),
   ("std.atomics.acquire_release", .ordering .acquireRelease),
   ("std.atomics.sequentially_consistent", .ordering .sequentiallyConsistent)]

/-- How a primitive's operands pick its node. -/
inductive Prim where
  /-- Arithmetic on integers or floats.
  The `std.integer` and `std.float` forms take one kind; the `std` wrapper takes either (`[N-Kind]`).
  A float form marked `swap` is the integer opcode's mirror, written with the operands exchanged. -/
  | arith (int : Option Opcode) (float : Option Opcode) (swap : Bool := false)
  | overflow (operation : Opcode)
  /-- `widen`, `truncate`, `float_convert`: the node follows the operand and result kinds. -/
  | convert
  | reinterpret
  | load (volatile : Bool)
  | store (volatile : Bool)
  | offset
  | difference
  | isNull
  | stackAllocate
  | fence
  /-- An atomic operation (`[MEM-Atomic]`): `float` is the opcode for a pointer to a float, when it differs. -/
  | atomic (integer : Opcode) (float : Option Opcode := none)
  | squareRoot
  | logicalNot
  | logicalAnd
  | extractField
  | insertField
  | fieldPointer
  | functionAddress
  /-- A call to a function of the operating system layer with these parameter and result types (`[OS-Thread]`). -/
  | operatingSystem (params : List Ty) (result : Ty)
  /-- `copy`, `move` and `comptime_to_runtime` hand back their operand. -/
  | identity
  deriving Repr

/-- **[STD-Prim] The primitives of `std`.**

| Name | Node |
| --- | --- |
| `std.integer.{add, subtract, multiply, divide, remainder, negate}` | `add` … `neg` (`[N-Wrap]`, `[N-Div]`) |
| `std.integer.{shift_left, shift_right, rotate_left, rotate_right}` | `shl` … `rotr` (`[N-Shift]`) |
| `std.integer.{bitwise_and, bitwise_or, bitwise_xor, bitwise_not}` | `and` … `not` |
| `std.integer.is_{equal, not_equal, less, less_equal, greater, greater_equal}` | `eq` … `ge` |
| `std.float.{add, subtract, multiply, divide, negate}`, `std.square_root` | `fadd` … `fsqrt` (`[N-Float]`) |
| `std.float.is_{equal, not_equal, less, less_equal, greater, greater_equal}` | `feq` … `fle` |
| `std.{add, subtract, …, is_greater_equal}` | the integer or float form, by the operand's kind |
| `std.would_overflow.{add, subtract, multiply}` | `add_overflows` … |
| `std.numbers.{widen, truncate, float_convert}` | `widen`, `truncate`, `f_to_i`, `i_to_f`, `f_convert` |
| `std.reinterpret_bits` | `bitcast`; `ptr_to_int` from a pointer, or `int_to_ptr` from a `std.u64` to a pointer (`[MEM-Expose]`); nothing from a pointer to a pointer |
| `std.pointers.{load, store, load_volatile, store_volatile}` | `load` … `store_volatile` |
| `std.pointers.{offset, difference, is_null}` | `ptr_add`, `ptr_diff`, `eq` with null |
| `std.types.field_pointer` | `field_ptr` |
| `std.extract_field`, `std.insert_field`, calling an aggregate type | `agg_get`, `agg_set`, `agg_make` (`[TF-Construct]`) |
| `std.stack.allocate(T)`, `std.stack.allocate(T, count)` | `alloca`, of one `T` or of a `std.u64` count of them (`[MEM-Stack]`) |
| `std.atomics.fence(ordering)` | `fence` |
| `std.atomics.{load, store, exchange, compare_exchange}(pointer, …, ordering)` | `atomic_load` … `atomic_compare_exchange` (`[MEM-Atomic]`) |
| `std.atomics.{add, subtract}(pointer, value, ordering)` | `atomic_add`, `atomic_subtract`, or for floats `atomic_float_add`, `atomic_float_subtract` |
| `std.atomics.{bitwise_and, bitwise_or, bitwise_xor, minimum, maximum}(pointer, value, ordering)` | `atomic_and` … `atomic_maximum` |
| `std.functions.address` | `func_addr` |
| `std.os.threads.{start, join, wait, wake}` | `call` of the prototype (`[OS-Thread]`) |
| `compiler.copy`, `compiler.move`, `compiler.stages.comptime_to_runtime` | no node: the operand itself (`[STD-Compiler]`) |

Structured control flow is `std.if`, `std.while`, `std.for` and `std.defer`, and the heap loops are `std.collect_while` and `std.collect_for` with `std.fat_pointers.size` and `std.fat_pointers.free`, all defined in `05_Lower` (`[B-If]`, `[B-Loop]`, `[B-Defer]`, `[B-Collect]`); the heap they use is `std.os.heap` (`[OS-Heap]`, `09_Semantics`).
Every other `std` function either has a body in `standard.doir` written over these, or is outside the part of `std` this revision formalizes. -/
def prims : List (String × Prim) :=
  let both (n : String) (i : Opcode) (f : Option Opcode) (swap : Bool := false) :=
    [(s!"std.integer.{n}", Prim.arith (some i) none), (s!"std.float.{n}", Prim.arith none f swap),
     (s!"std.{n}", Prim.arith (some i) f swap)]
  both "add" .add (some .fadd) ++ both "subtract" .sub (some .fsub) ++
  both "multiply" .mul (some .fmul) ++ both "divide" .div (some .fdiv) ++
  both "remainder" .rem none ++ both "negate" .neg (some .fneg) ++
  both "is_equal" .eq (some .feq) ++ both "is_not_equal" .ne (some .fne) ++
  both "is_less" .lt (some .flt) ++ both "is_less_equal" .le (some .fle) ++
  both "is_greater" .gt (some .flt) true ++ both "is_greater_equal" .ge (some .fle) true ++
  [("std.integer.shift_left", .arith (some .shl) none),
   ("std.integer.shift_right", .arith (some .shr) none),
   ("std.integer.rotate_left", .arith (some .rotl) none),
   ("std.integer.rotate_right", .arith (some .rotr) none),
   ("std.integer.bitwise_and", .arith (some .and) none),
   ("std.integer.bitwise_or", .arith (some .or) none),
   ("std.integer.bitwise_xor", .arith (some .xor) none),
   ("std.integer.bitwise_not", .arith (some .not) none),
   ("std.would_overflow.add", .overflow .addOverflows),
   ("std.would_overflow.subtract", .overflow .subOverflows),
   ("std.would_overflow.multiply", .overflow .mulOverflows),
   ("std.numbers.widen", .convert), ("std.numbers.truncate", .convert),
   ("std.numbers.float_convert", .convert),
   ("std.reinterpret_bits", .reinterpret),
   ("std.pointers.load", .load false), ("std.pointers.load_volatile", .load true),
   ("std.pointers.store", .store false), ("std.pointers.store_volatile", .store true),
   ("std.pointers.offset", .offset), ("std.pointers.difference", .difference),
   ("std.pointers.is_null", .isNull),
   ("std.types.field_pointer", .fieldPointer),
   ("std.extract_field", .extractField), ("std.insert_field", .insertField),
   ("std.stack.allocate", .stackAllocate),
   ("std.atomics.fence", .fence),
   ("std.atomics.load", .atomic .atomicLoad), ("std.atomics.store", .atomic .atomicStore),
   ("std.atomics.exchange", .atomic .atomicExchange),
   ("std.atomics.compare_exchange", .atomic .atomicCompareExchange),
   ("std.atomics.add", .atomic .atomicAdd (some .atomicFloatAdd)),
   ("std.atomics.subtract", .atomic .atomicSubtract (some .atomicFloatSubtract)),
   ("std.atomics.bitwise_and", .atomic .atomicAnd), ("std.atomics.bitwise_or", .atomic .atomicOr),
   ("std.atomics.bitwise_xor", .atomic .atomicXor),
   ("std.atomics.minimum", .atomic .atomicMinimum), ("std.atomics.maximum", .atomic .atomicMaximum),
   ("std.square_root", .squareRoot),
   ("std.logical_not", .logicalNot), ("std.logical_and", .logicalAnd),
   ("std.functions.address", .functionAddress),
   ("std.os.threads.start", .operatingSystem [.ptr, .ptr] .u64),
   ("std.os.threads.join", .operatingSystem [.u64] .u64),
   ("std.os.threads.wait", .operatingSystem [.ptr, .u32] .u32),
   ("std.os.threads.wake", .operatingSystem [.ptr, .u32] .u32),
   ("compiler.copy", .identity), ("compiler.move", .identity), ("compiler.stages.comptime_to_runtime", .identity)]

/-- The structured control flow of `std`. -/
def control : List String :=
  ["std.if", "std.while", "std.for", "std.defer", "std.collect_while", "std.collect_for"]

/-- The type formers a type binding may call: `compiler.types.pointer(T)` and `compiler.types.function_pointer(F)` make a pointer type, and the modifiers `compiler.types.packed(T)` and `compiler.types.union(T)` change aggregate `T` in place (`[M-Flag]`). -/
def typeFormers : List String := ["compiler.types.pointer", "compiler.types.function_pointer"]
def typeModifiers : List String := ["compiler.types.packed", "compiler.types.union"]

theorem prim_names_distinct : (prims.map (·.1)).Nodup := by decide

/-! ## `compiler`, the language core -/

/-- **[STD-Compiler] What every level has, `std` or not.**

A name belongs to `compiler` when code that does not use `std` still needs it: a backend written in machine-tier code, a GPU level, a frontend that skips `std`.
`std` is the common language of values and structured control flow; `compiler` is the language itself.
`std` does not re-export these names: one thing has one spelling.

| Group | Names | Rules |
| --- | --- | --- |
| A body's end | `compiler.{return, block_result, run_block, unreachable, halt}` | `[B-Return]`, `[B-Result]`, `[WF-Term]`, `[L-Entry]` |
| Stages | `compiler.stages.{is_comptime_evaluation, comptime_to_runtime, comptime_to_runtime_if_needed, always_comptime, never_comptime}` | `[C-ToRuntime]`, `[WF-ToRuntime]` |
| Calls | `compiler.calls.{inline, flatten, always_inline}` | `[C-Inline]` |
| Types | `compiler.types.{pointer, function_pointer, array, packed, union, is_same_type}` | `[TF-Name]`, `[M-Flag]` |
| Packs | `compiler.packs.{count, get, type_of}` | `[F-Pack]` |
| Bindings | `compiler.{copy, move}` | `[V-Move]` |
| Attributes | `compiler.meta.set_location`, `compiler.diagnostics.{assert, report}` | `[X-Location]`, `[DG-Assert]`, `[D-Assert]`, `[DG-Report]` |
| Entities | `compiler.entities.{of, this_file, none, create, declare}`, `compiler.attributes.{has, get, set, remove, count, at}`, `compiler.{types, functions}.of` | `[AT-Get]`, `[AT-Set]`, `[IR-Build]` |
| Frontends | `compiler.languages.add` | `[I-Language]` |
| Asking | `compiler.compiles`, `compiler.queries.add` | `[C-Compiles]`, `[Q-Library]` |
| Files | `compiler.{import, paste, this_file}` | `[I-Import]`, `[I-Paste]`, `[I-ThisFile]` |
| Machine tier | `compiler.assembler.{place_label, jump_to, jump_to_if, label, share_register}` | `[B-Label]`, `[REG-Share]`, `[T-Machine]` |

The scalar types are the one exception: `std.u32 : alias = machine.u32` is not a second spelling but the point where a target substitutes an emulated type (`[I-Extern]`).

`type`, `block`, `namespace`, `alias`, `pack`, `void` and `nothing` are neither: they are how a line is written, unqualified (`[WF-Marker]`). -/
def compilerNames : List String :=
  ["compiler.return", "compiler.block_result", "compiler.run_block", "compiler.unreachable",
   "compiler.halt", "compiler.stages.is_comptime_evaluation", "compiler.stages.comptime_to_runtime",
   "compiler.stages.comptime_to_runtime_if_needed", "compiler.stages.always_comptime",
   "compiler.stages.never_comptime", "compiler.calls.inline", "compiler.calls.flatten", "compiler.calls.tail",
   "compiler.calls.always_inline", "compiler.types.pointer", "compiler.types.function_pointer",
   "compiler.types.array", "compiler.types.packed", "compiler.types.union",
   "compiler.types.is_same_type", "compiler.packs.count", "compiler.packs.get",
   "compiler.packs.type_of", "compiler.copy", "compiler.move", "compiler.meta.set_location",
   "compiler.diagnostics.assert", "compiler.diagnostics.report", "compiler.compiles", "compiler.queries.add",
   "compiler.entities.of", "compiler.entities.none", "compiler.entities.create", "compiler.entities.declare",
   "compiler.attributes.has", "compiler.attributes.get", "compiler.attributes.set", "compiler.attributes.remove",
   "compiler.attributes.count", "compiler.attributes.at", "compiler.types.of", "compiler.functions.of", "compiler.entities.this_file", "compiler.languages.add",
   "compiler.import", "compiler.paste", "compiler.this_file", "compiler.assembler.place_label", "compiler.assembler.jump_to",
   "compiler.assembler.jump_to_if", "compiler.assembler.label", "compiler.assembler.share_register"]

-- Every primitive and control function is `std`'s or one the `compiler` table lists.
#guard (prims.map (·.1) ++ control).all fun n => n.startsWith "std." || compilerNames.contains n

theorem compiler_names_distinct : compilerNames.Nodup := by decide

end Doir.Std
