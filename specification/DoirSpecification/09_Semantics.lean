import DoirSpecification.«08_Typing»
import MizuSpecification.«01_MemoryModel»
import Std.Data.HashMap

/-!
# Operational Semantics

This module defines what a DOIR IR program does when it runs.
The semantics is an evaluator of regions, deterministic given a schedule of its threads (`[H-Det]`); `run` evaluates a function's region on its arguments.
`lake exe doir-reference` is this function compiled, and it is the oracle the interpreter (Engine #1) and the x86-64 backend (Engine #2) are tested against in lockstep: on every corpus program and every fuzzed one, both engines must *refine* what `run` computes (`[Refine]`).

The abstract machine is the `std` abstract machine of DOIR v1 (`STD-Machine`) made precise for the frozen core: unbounded SSA values, one byte-addressed memory with provenance, and nested evaluation of RVSDG regions.
The `state` values threaded between effectful nodes carry no data at run time: the memory and the event log are the machine's, and the state edge only fixes the order in which nodes touch them (`[RV-State]`).

Programs are not sequential.
A run is a set of threads sharing the memory (`[OS-Thread]`): each thread evaluates regions exactly as a sequential run does, and a scheduler interleaves them at their synchronizing operations.
Which interleavings are allowed, and which values a read may see, is Mizu's memory model (`01_MemoryModel`); this module runs one sequentially consistent interleaving of it, chosen by a schedule, and reports a data race as undefined (`[MEM-Race]`).
SIMD and exceptions are library and backend concerns layered on this core.
-/

namespace Doir
open _root_.Mizu

/-! ## Values and memory -/

/-- **[MEM-Ptr] A pointer is a block and an offset.**

Every allocation — a stack slot, a global, a function's code — is a separate memory block, and a pointer remembers which block it was derived from (its *provenance*) along with a byte offset into it.
Each block also has a concrete, deterministic base address, so `ptr_to_int` and pointer comparison are defined; but an address alone never gives access: only a pointer derived from a block may read or write that block, and `int_to_ptr` derives one only from a block `ptr_to_int` exposed (`[MEM-Expose]`).

Block 0 is the null block, and a pointer into it has no provenance: its offset is its address.
Null is the pointer with no provenance at address 0.
Block 0 is never live, so accessing through null, or through any pointer with no provenance, is undefined (`[MEM-UB]`). -/
structure Pointer where
  block : Nat
  offset : Int
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The null pointer: no provenance, at address 0. -/
def Pointer.null : Pointer := ⟨0, 0⟩

def Pointer.isNull (p : Pointer) : Bool := p.block == 0 && p.offset == 0

/-- A runtime value: an integer, a float (as its bits), a pointer, an aggregate, or the state token, which carries nothing. -/
inductive Value where
  | int (w : Nat) (bits : BitVec w)
  | float (fmt : FloatFormat) (bits : BitVec fmt.width)
  | ptr (p : Pointer)
  | agg (fields : List Value)
  | state
  deriving Repr, Inhabited, BEq

def Value.bool (b : Bool) : Value := .int 1 (if b then 1 else 0)

def Value.render : Value → String
  | .int w b =>
    if w > 1 && b.msb then s!"{b.toNat}:u{w} ({b.toInt}:i{w})" else s!"{b.toNat}:u{w}"
  | .float .f32 b => s!"f32:0x{String.ofList (Nat.toDigits 16 b.toNat)}"
  | .float .f64 b => s!"f64:0x{String.ofList (Nat.toDigits 16 b.toNat)}"
  | .ptr p =>
    if p.isNull then "null"
    else if p.block == 0 then s!"ptr(no provenance, address {p.offset})"
    else s!"ptr(block {p.block}, offset {p.offset})"
  | .agg fs => "{" ++ ", ".intercalate (fs.attach.map fun ⟨f, _⟩ => f.render) ++ "}"
  | .state => "state"

instance : ToString Value := ⟨Value.render⟩

/-- One byte of memory: never written, a data byte, or the `i`-th byte of a stored pointer.
Pointer bytes keep their provenance in memory, so a pointer stored and loaded back is the same pointer. -/
inductive MemByte where
  | uninit
  | byte (b : UInt8)
  | frag (p : Pointer) (i : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive BlockKind where
  | null
  | stack
  | global (readOnly : Bool)
  | code (f : FuncId)
  | heap
  deriving DecidableEq, Repr, Inhabited

/-- A block of memory: its kind, base address, size in bytes, whether it is live, its bytes, and whether `ptr_to_int` has exposed it (`[MEM-Expose]`). -/
structure MemBlock where
  kind : BlockKind
  base : Nat
  size : Nat
  live : Bool
  bytes : Array MemByte
  exposed : Bool := false
  deriving Repr, Inhabited

structure Memory where
  blocks : Array MemBlock
  nextAddress : Nat
  deriving Repr, Inhabited

/-! ## Outcomes and observable events -/

/-- **[H-Event] What a run shows the outside world.**

A run is observed through its events — every call to a function the build binds outside the module (`I-Extern`) and every volatile access — and through its outcome.
Two runs behave the same exactly when their event sequences and outcomes agree. -/
inductive Event where
  | extern (name : String) (arguments : List Value) (result : Option Value)
  | volatileLoad (address : Nat) (value : Value)
  | volatileStore (address : Nat) (value : Value)
  deriving Repr, BEq

def Event.render : Event → String
  | .extern n arguments r =>
    s!"extern {n}({", ".intercalate (arguments.map toString)})" ++
      (match r with | some v => s!" = {v}" | none => "")
  | .volatileLoad a v => s!"volatile load [{a}] = {v}"
  | .volatileStore a v => s!"volatile store [{a}] = {v}"

/-- **[MEM-UB] Undefined behaviour is confined to memory.**

A program whose run reaches an undefined operation has no meaning from that point on.
The undefined operations of DOIR IR are exactly these:

- accessing memory through null, through a pointer with no provenance (`[MEM-Expose]`), through a pointer whose block is no longer live (a stack slot of a function that has returned), or outside its block's bounds;
- an access misaligned for the alignment it states (the type's natural alignment when it states 0);
- loading bytes never written, loading a pointer's bytes as data, or loading data bytes as a pointer (convert with `ptr_to_int` and `int_to_ptr` instead);
- storing into read-only static storage;
- an indirect call through a pointer that is not the address of a function of the call's signature;
- a data race (`[MEM-Race]`);
- misusing the heap or threads as `[OS-Heap]` and `[OS-Thread]` say.

Everything else is defined or traps (`[Trap]`).
Only effectful nodes, which take the state, can be undefined or trap, so a pure node can always be evaluated, moved or deleted (`[IR-Pure]`); `ptr_diff` of pointers into different blocks is therefore defined, as the difference of their addresses.
An implementation need not detect undefined behaviour and may assume it never happens; the comptime interpreter, which executes this semantics, reports it as a compile error. -/
inductive Outcome where
  | returned (value : Option Value)
  | trapped (trap : Trap)
  | undefined (reason : String)
  /-- The program is ill-formed in a way the verifier rejects; a verified module never reaches this. -/
  | stuck (reason : String)
  | outOfFuel
  /-- Every thread is waiting for another (`[OS-Thread]`): the program would wait forever. -/
  | deadlocked
  deriving Repr, BEq

def Outcome.render : Outcome → String
  | .returned none => "returned"
  | .returned (some v) => s!"returned {v}"
  | .trapped t => s!"trapped {t.name}"
  | .undefined r => s!"undefined behaviour: {r}"
  | .stuck r => s!"stuck: {r}"
  | .outOfFuel => "out of fuel"
  | .deadlocked => "deadlocked"

abbrev Exec := Except Outcome

def ub {α : Type} (reason : String) : Exec α := .error (.undefined reason)
def stuck {α : Type} (reason : String) : Exec α := .error (.stuck reason)

def Exec.ofCheck {α : Type} : Check α → Exec α
  | .ok a => .ok a
  | .error d => .error (.stuck (toString d))

/-! ## Memory operations -/

/-- Little-endian bytes of `n`, `count` of them. -/
def leBytes (n count : Nat) : List UInt8 :=
  (List.range count).map fun k => UInt8.ofNat (n / 2 ^ (8 * k) % 256)

def ofLeBytes (bs : List UInt8) : Nat :=
  bs.zipIdx.foldl (fun acc (b, k) => acc + b.toNat * 2 ^ (8 * k)) 0

theorem ofLeBytes_leBytes_small : ofLeBytes (leBytes 0xBEEF 2) = 0xBEEF := by decide

def Memory.allocate (memory : Memory) (kind : BlockKind) (size alignBytes : Nat)
    (init : Array MemByte) : Memory × Nat :=
  let base := alignUp memory.nextAddress (max alignBytes 1)
  let block := { kind, base, size, live := true, bytes := init : MemBlock }
  ({ blocks := memory.blocks.push block, nextAddress := base + max size 1 }, memory.blocks.size)

def Pointer.address (memory : Memory) (p : Pointer) : Int :=
  match memory.blocks[p.block]? with
  | some b => if p.block == 0 then p.offset else b.base + p.offset
  | none => p.offset

/-- Check an access of `n` bytes with byte alignment `align` through `p`. -/
def Memory.checkAccess (memory : Memory) (p : Pointer) (n align : Nat) (write : Bool) :
    Exec MemBlock := do
  if p.isNull then ub "access through a null pointer"
  if p.block == 0 then ub s!"access through a pointer with no provenance, at address {p.offset}"
  let some b := memory.blocks[p.block]? | ub "access through a pointer to no allocation"
  if !b.live then ub "access through a dangling pointer (its frame has returned, or it was freed)"
  match b.kind with
  | .code _ => ub "access to a function's code as data"
  | .global true => if write then ub "store into read-only static storage"
  | _ => pure ()
  if p.offset < 0 || p.offset + n > b.size then
    ub s!"access of {n} bytes at offset {p.offset} of a {b.size}-byte allocation"
  if align > 1 && (b.base + p.offset.toNat) % align != 0 then
    ub s!"access aligned to {align} bytes at address {b.base + p.offset.toNat}"
  pure b

def Memory.readBytes (memory : Memory) (p : Pointer) (n align : Nat) : Exec (List MemByte) := do
  let b ← memory.checkAccess p n align false
  pure ((List.range n).map fun k => b.bytes[p.offset.toNat + k]?.getD .uninit)

def Memory.writeBytes (memory : Memory) (p : Pointer) (bs : List MemByte) (align : Nat) :
    Exec Memory := do
  let b ← memory.checkAccess p bs.length align true
  let bytes := bs.zipIdx.foldl (fun arr (byte, k) => arr.set! (p.offset.toNat + k) byte) b.bytes
  pure { memory with blocks := memory.blocks.set! p.block { b with bytes } }

/-! ## Encoding values in memory -/

/-- The data bytes of a scalar value of a packed aggregate, as a bit string. -/
partial def packedBits (m : Module) (t : Ty) (v : Value) : Exec Nat := do
  match t, v with
  | .int _ _, .int _ b => pure b.toNat
  | .float _, .float _ b => pure b.toNat
  | .agg i, .agg fs => do
    let some d := m.agg? i | stuck s!"no aggregate {i}"
    let layout ← Exec.ofCheck (m.aggLayout i)
    let mut acc := 0
    for ((ft, fv), off) in (d.fields.zip fs).zip layout.offsets do
      acc := acc + (← packedBits m ft fv) * 2 ^ off
    pure acc
  | _, _ => stuck "a packed aggregate field holds a value of the wrong shape"

partial def unpackBits (m : Module) (t : Ty) (bits : Nat) : Exec Value := do
  match t with
  | .int w _ => pure (.int w (BitVec.ofNat w bits))
  | .float f => pure (.float f (BitVec.ofNat f.width bits))
  | .agg i => do
    let some d := m.agg? i | stuck s!"no aggregate {i}"
    let layout ← Exec.ofCheck (m.aggLayout i)
    let fs ← (d.fields.zip layout.offsets).mapM fun (ft, off) => do
      let l ← Exec.ofCheck (m.layout ft)
      unpackBits m ft (bits / 2 ^ off % 2 ^ l.size)
    pure (.agg fs)
  | _ => stuck "a packed aggregate holds a pointer"

/-- **[MEM-Encode] How a value is laid out in memory.**

Memory is little-endian, the byte order of every DOIR v2 target.
An integer or float is the low bytes of its bits, filling its storage (`[S-Field]`).
A pointer is eight pointer bytes that keep its provenance.
An unpacked aggregate stores each field at its offset and leaves its padding unwritten; a packed aggregate stores its fields' bits at their bit offsets as one little-endian integer.
A union stores its first field. -/
partial def encodeValue (m : Module) (t : Ty) (v : Value) : Exec (List MemByte) := do
  match t, v with
  | .int w _, .int _ b => pure ((leBytes b.toNat (alignUp w 8 / 8)).map .byte)
  | .float f, .float _ b => pure ((leBytes b.toNat (f.width / 8)).map .byte)
  | .ptr, .ptr p => pure ((List.range 8).map (MemByte.frag p))
  | .agg i, .agg fs => do
    let some d := m.agg? i | stuck s!"no aggregate {i}"
    let layout ← Exec.ofCheck (m.aggLayout i)
    let size := layout.layout.storage / 8
    if d.packed then
      pure ((leBytes (← packedBits m t v) size).map .byte)
    else
      let mut out : Array MemByte := Array.replicate size .uninit
      for ((ft, fv), off) in (d.fields.zip fs).zip layout.offsets do
        let bs ← encodeValue m ft fv
        for (byte, k) in bs.zipIdx do
          out := out.set! (off / 8 + k) byte
      pure out.toList
  | _, _ => stuck "a value of the wrong shape for its type"

partial def decodeValue (m : Module) (t : Ty) (bs : List MemByte) : Exec Value := do
  let dataBytes : Exec (List UInt8) := bs.mapM fun
    | .byte b => pure b
    | .uninit => ub "load of memory that was never written"
    | .frag .. => ub "load of a pointer's bytes as data; convert it with ptr_to_int"
  match t with
  | .int w _ => pure (.int w (BitVec.ofNat w (ofLeBytes (← dataBytes))))
  | .float f => pure (.float f (BitVec.ofNat f.width (ofLeBytes (← dataBytes))))
  | .ptr =>
    match bs with
    | .frag p 0 :: _ =>
      if bs == (List.range 8).map (MemByte.frag p) then pure (.ptr p)
      else ub "load of a pointer whose bytes were partly overwritten"
    | .uninit :: _ => ub "load of memory that was never written"
    | _ => ub "load of data bytes as a pointer; convert an integer to a pointer with int_to_ptr"
  | .agg i => do
    let some d := m.agg? i | stuck s!"no aggregate {i}"
    if d.packed then unpackBits m t (ofLeBytes (← dataBytes))
    else
      let layout ← Exec.ofCheck (m.aggLayout i)
      let fields := if d.union then d.fields.take 1 else d.fields
      let values ← (fields.zip layout.offsets).mapM fun (ft, off) => do
        let n ← Exec.ofCheck (m.storageBytes ft)
        decodeValue m ft ((bs.drop (off / 8)).take n)
      pure (.agg values)
  | .void => stuck "load of void"
  | .state => stuck "load of the state"

/-! ## The machine state -/

/-- **[H-Unwind] An unwind reaching DOIR code traps.**

A host call (`I-Extern`) either returns, with its result if it has one, or unwinds, as a foreign exception or a `longjmp` past it does.
An unwind that reaches DOIR code that does not handle it traps `foreignUnwind`; DOIR has no call that handles one yet, so every unwind that reaches DOIR code traps there.
The call that unwound is no event (`[H-Event]`): it did not return, and the trap is what the run shows. -/
inductive HostAnswer where
  | returned (result : Option Value)
  | unwound
  deriving Repr, BEq

/-- A host: how the prototypes a program calls (`I-Extern`) answer, or `none` for a prototype nothing is bound to. -/
abbrev Host := String → List Value → Option HostAnswer

/-- The context a run is evaluated in: the module, each function's value types (`[WF-Result]`), and the host's definitions of prototypes (`I-Extern`). -/
structure Context where
  m : Module
  varTys : Array (Std.HashMap VarId Ty)
  host : Host

/-- The value types of a function's values, by `[WF-Result]`. -/
def functionVarTys (m : Module) (function : Function) : Std.HashMap VarId Ty :=
  match function.body with
  | none => {}
  | some r => match Region.definitions m r with
    | .ok definitions => definitions.foldl (fun e (v, t) => e.insert v t) {}
    | .error _ => {}

/-- A vector clock: for each thread, how many of its releases are known to have happened.
Thread `t`'s own entry is the number of its current epoch, starting at 1. -/
abbrev Clock := Array Nat

def Clock.at (c : Clock) (t : Nat) : Nat := c[t]?.getD 0

/-- What two clocks know together. -/
def Clock.join (a b : Clock) : Clock :=
  (Array.range (max a.size b.size)).map fun t => max (a.at t) (b.at t)

/-- The clock with thread `t`'s entry set to `n`. -/
def Clock.setAt (c : Clock) (t n : Nat) : Clock :=
  (Array.range (max c.size (t + 1))).map fun u => if u == t then n else c.at u

/-- Thread `t` starts a new epoch, after releasing what it knew. -/
def Clock.next (c : Clock) (t : Nat) : Clock := c.setAt t (c.at t + 1)

/-- One access to a byte, as race detection remembers it: the thread, its epoch, whether it wrote, and, for an atomic access, the atomic location it accessed (its address and size).
-/
structure Access where
  thread : Nat
  time : Nat
  write : Bool
  location : Option (Int × Nat)
  deriving Repr, BEq

/-- **[MEM-Record] A run as an execution of the memory model.**

A threaded run can record its memory accesses as an execution of Mizu's memory model (`[MM-Execution]`), so an engine's run and the model can be compared (`[Refine-Threads]`).
Each access is an event of its thread (the model's thread `t + 1`, since the model's thread 0 holds the initial writes) at the location of its first byte, with its ordering: a plain access is `nonAtomic`, an atomic read-modify-write that wrote is an update, and a failed compare-exchange is a read.
A read reads from the latest write to its location, and the writes to a location take effect in the order they ran, as they do in an interleaving.
The operations of `[OS-Thread]` become events on locations of their own: starting thread `n` is a release write that the new thread's first event, an acquire read, reads; a thread's end is a release write that the join that takes its result reads with an acquire read; a `wake` is a releasing update of its address that each thread it wakes reads with an acquire read; and a host call is an acquire-release update of one location all host calls share.
Recording starts when the second thread does. -/
structure Recording where
  events : Array MemoryModel.Event := #[]
  readsFrom : Std.HashMap Nat Nat := {}
  order : Std.HashMap Nat (Array Nat) := {}
  deriving Inhabited

/-- The locations of the synchronizing operations: the start and the end of thread `n`, and the host.
They are past every address. -/
def startLocation (n : Nat) : Nat := 2 ^ 64 + 2 * n
def endLocation (n : Nat) : Nat := 2 ^ 64 + 2 * n + 1
def hostLocation : Nat := 2 ^ 63

/-- Record an event of DOIR thread `thread`.
A location seen for the first time gets its initial write first. -/
def Recording.add (r : Recording) (thread : Nat) (kind : MemoryModel.Kind) (location : Nat)
    (ordering : MemoryModel.Ordering) : Recording := Id.run do
  let mut r := r
  if kind != .fence && !r.order.contains location then
    let initial := r.events.size
    r := { r with events := r.events.push { thread := 0, kind := .write, location, ordering := .nonAtomic, value := 0 },
                  order := r.order.insert location #[initial] }
  let index := r.events.size
  r := { r with events := r.events.push { thread := thread + 1, kind, location, ordering, value := 0 } }
  if kind == .read || kind == .update then
    if let some latest := (r.order[location]?.getD #[]).back? then
      r := { r with readsFrom := r.readsFrom.insert index latest }
  if kind == .write || kind == .update then
    r := { r with order := r.order.insert location ((r.order[location]?.getD #[]).push index) }
  return r

/-- The recorded execution. -/
def Recording.execution (r : Recording) : MemoryModel.Execution :=
  { events := r.events, readsFrom := fun i => r.readsFrom[i]?,
    modificationOrder := fun l => (r.order[l]?.getD #[]).toList }

/-- The machine: memory, the events so far, the remaining step budget, and the running thread: its number, its current function's values, the stack blocks that function owns, how many activations its stack holds (`[H-Stack]`), and its clock.
Once a second thread has started (`threaded`), it also keeps what race detection needs: the accesses each byte has had, the clock released by host calls, the clock released at each atomic location and each address threads wait on (`[OS-Thread]`, `[MEM-Atomic]`), and each thread's fence clocks. -/
structure Machine where
  memory : Memory
  events : Array Event
  steps : Nat
  environment : Std.HashMap VarId Value
  allocas : List Nat
  depth : Nat := 0
  thread : Nat := 0
  clock : Clock := #[1]
  threaded : Bool := false
  history : Std.HashMap (Nat × Int) (List Access) := {}
  hostClock : Clock := #[]
  addressClocks : Std.HashMap Int Clock := {}
  /-- Per thread: its clock at its last release fence, and what the atomic reads it has not yet acquired would give an acquire fence (`[MEM-Fence]`). -/
  fenceClocks : Std.HashMap Nat (Clock × Clock) := {}
  /-- The execution so far, when the run records one (`[MEM-Record]`). -/
  recording : Option Recording := none
  deriving Inhabited

/-- Record an event of the running thread, once a second thread has started. -/
def Machine.record (s : Machine) (kind : MemoryModel.Kind) (location : Nat)
    (ordering : MemoryModel.Ordering) (thread : Nat := s.thread) : Machine :=
  match s.recording with
  | some r => if s.threaded then { s with recording := some (r.add thread kind location ordering) } else s
  | none => s

/-- What a thread asks the scheduler for when it pauses (`[OS-Thread]`). -/
inductive Request where
  /-- Let another thread run: a thread yields before each synchronizing operation. -/
  | yield
  | start (f : FuncId) (argument : Value)
  | join (thread : Nat)
  | wait (address : Int)
  | wake (address : Int) (count : Nat)
  deriving Repr

/-- How far a thread's evaluation got: finished, with its result and the machine, or paused on a request, with what to do with the scheduler's answer. -/
inductive Step (α : Type) where
  | done (result : Except Outcome α) (machine : Machine)
  | pause (machine : Machine) (request : Request) (resume : Option Value → Machine → Step α)

instance {α : Type} : Inhabited (Step α) := ⟨.done (.error .outOfFuel) default⟩

def Step.bind {α β : Type} (f : Except Outcome α → Machine → Step β) : Step α → Step β
  | .done r s => f r s
  | .pause s q k => .pause s q fun v t => Step.bind f (k v t)

/-- Evaluation is a thread's computation over the machine.
It keeps the machine when it stops early, so the events before a trap or undefined operation are still observed, and it can pause, so threads interleave. -/
def Eval (α : Type) : Type := Machine → Step α

/-- Sequence two computations.
The finished cases are matched here, not in `Step.bind`, so the compiler sees through them and a loop in `Eval` runs as a loop. -/
@[inline] def Eval.bind {α β : Type} (x : Eval α) (f : α → Eval β) : Eval β := fun s =>
  match x s with
  | .done (.ok a) t => f a t
  | .done (.error e) t => .done (.error e) t
  | .pause t q k => .pause t q fun v u => (k v u).bind fun r w => match r with
    | .ok a => f a w
    | .error e => .done (.error e) w

instance : Monad Eval where
  pure a := fun s => .done (.ok a) s
  bind := Eval.bind

@[inline] instance : MonadStateOf Machine Eval where
  get := fun s => .done (.ok s) s
  set s := fun _ => .done (.ok ()) s
  modifyGet f := fun s => let (a, t) := f s; .done (.ok a) t

instance : MonadExceptOf Outcome Eval where
  throw e := fun s => .done (.error e) s
  tryCatch x h := fun s => (x s).bind fun r t => match r with
    | .ok a => .done (.ok a) t
    | .error e => h e t

/-- Pause, asking the scheduler for `q`; the answer is the result. -/
def request (q : Request) : Eval (Option Value) := fun s => .pause s q fun v t => .done (.ok v) t

def liftExec {α : Type} : Exec α → Eval α
  | .ok a => pure a
  | .error o => throw o

/-- Spend one step of the budget. -/
def tick : Eval Unit := do
  let s ← get
  if s.steps == 0 then throw .outOfFuel
  set { s with steps := s.steps - 1 }

/-- The reference host: `doir.trace` records its arguments and returns nothing. -/
def defaultHost : Host
  | "doir.trace", _ => some (.returned none)
  | _, _ => none

/-- The block index of function `f`'s code, of global `g`, in the initial memory. -/
def codeBlock (f : FuncId) : Nat := 1 + f
def globalBlock (m : Module) (g : Nat) : Nat := 1 + m.functions.length + g

/-- **[MEM-Init] The initial memory.**

Block 0 is null.
Then each function has a one-byte code block, so every function has a distinct address, and each global has a block holding its initial bytes, zero-filled to its size.
Stack blocks are allocated after these as functions run.
Addresses are assigned in this order from address 4096 upward, aligned to each block's alignment, so every run of a program sees the same addresses. -/
def initialMemory (m : Module) : Exec Memory := do
  let mut memory : Memory :=
    { blocks := #[{ kind := .null, base := 0, size := 0, live := false, bytes := #[] }],
      nextAddress := 4096 }
  for (_, f) in m.functions.zipIdx do
    memory := (memory.allocate (.code f) 1 16 #[]).1
  for g in m.globals do
    let n ← Exec.ofCheck (m.storageBytes g.ty)
    let l ← Exec.ofCheck (m.layout g.ty)
    let init := (g.init.map MemByte.byte ++ List.replicate (n - g.init.length) (MemByte.byte 0)).toArray
    memory := (memory.allocate (.global g.readOnly) n (l.memAlign / 8) init).1
  pure memory

/-! ## Exposure and the stack -/

/-- Mark block `k` exposed (`[MEM-Expose]`). -/
def Memory.expose (memory : Memory) (k : Nat) : Memory :=
  if k == 0 then memory
  else { memory with blocks := memory.blocks.modify k fun b => { b with exposed := true } }

/-- **[MEM-Expose] An integer becomes a pointer through an exposed block.**

DOIR follows PNVI-ae-udi, provenance not via integers, address exposed, user disambiguation (Memarian et al., "Exploring C semantics and pointer provenance", POPL 2019, https://doi.org/10.1145/3290380), with its one choice made deterministic:

- `ptr_to_int p` gives `p`'s address and *exposes* `p`'s block, for the rest of the run.
- `int_to_ptr a` of 0 gives null.
- Otherwise it gives a pointer at address `a` with the provenance of the live, exposed block whose extent holds `a`, if there is one.
  A block's extent is its addresses `base` to `base + max size 1`, exclusive, the addresses `[MEM-Init]` and `alloca` reserve for it, so extents never overlap and at most one block's extent holds any address; a block of size 0 holds its base.
- Failing that, it gives a pointer one past the end of the live, exposed block that ends at `a`, if there is one.
  This is the case PNVI-ae-udi leaves ambiguous, an address one past the end of one block and the start of another; DOIR resolves it for the block that starts there, where PNVI-ae-udi waits for the pointer's first use, so it is stricter: a program that steps back from such a pointer into the block before is undefined here.
- Otherwise it gives a pointer with no provenance at address `a`, which compares, offsets and converts back like any other but makes every access through it undefined (`[MEM-UB]`).

So an address never exposed, an address of a block that is no longer live, and an address in no block all give pointers that cannot be used to access memory.
`ptr_to_int` and `int_to_ptr` take the state (`[RV-State]`): exposing is an effect, and what `int_to_ptr` gives depends on which blocks are exposed and live.
Machine code has no provenance (`[M-Value]`): there both conversions are moves. -/
def Memory.provenanceOf (memory : Memory) (address : Nat) : Pointer :=
  let candidates := memory.blocks.toList.zipIdx.filter fun (b, k) => k != 0 && b.live && b.exposed
  match candidates.find? fun (b, _) => b.base ≤ address && address < b.base + max b.size 1 with
  | some (b, k) => ⟨k, address - b.base⟩
  | none =>
    match candidates.find? fun (b, _) => address == b.base + b.size with
    | some (b, k) => ⟨k, address - b.base⟩
    | none => ⟨0, address⟩

/-- Two adjacent 8-byte blocks, at 16 and 24, the second starting where the first ends; `exposeFirst` and `exposeSecond` say which `ptr_to_int` exposed. -/
private def adjacentBlocks (exposeFirst exposeSecond : Bool) : Memory :=
  let empty : Memory := { blocks := #[default], nextAddress := 16 }
  let (withFirst, first) := empty.allocate .stack 8 8 (Array.replicate 8 .uninit)
  let (withBoth, second) := withFirst.allocate .stack 8 8 (Array.replicate 8 .uninit)
  let exposedFirst := if exposeFirst then withBoth.expose first else withBoth
  if exposeSecond then exposedFirst.expose second else exposedFirst

-- 0 is null, and an address inside an exposed block gets that block.
#guard (adjacentBlocks true true).provenanceOf 0 == Pointer.null
#guard (adjacentBlocks true true).provenanceOf 20 == ⟨1, 4⟩
-- The ambiguous address, one past the first block and the start of the second, goes to the second.
#guard (adjacentBlocks true true).provenanceOf 24 == ⟨2, 0⟩
-- With the second block unexposed, it is one past the end of the first.
#guard (adjacentBlocks true false).provenanceOf 24 == ⟨1, 8⟩
-- One past the end of the last block.
#guard (adjacentBlocks true true).provenanceOf 32 == ⟨2, 8⟩
-- An address of a block never exposed, or of one no longer live, has no provenance.
#guard (adjacentBlocks false true).provenanceOf 20 == ⟨0, 20⟩
#guard
  let memory := adjacentBlocks true true
  ({ memory with blocks := memory.blocks.modify 1 fun b => { b with live := false } } : Memory).provenanceOf 20 == ⟨0, 20⟩

/-- **[MEM-Stack] Stack allocation.**

`alloca` allocates a fresh stack block for its type operand: one value of it, or, given a `u64` count, that many elements, `count × stride` bytes, the elements `elem_ptr` indexes.
Its alignment immediate is the block's byte alignment, the type's natural alignment when it is 0.
The block is uninitialized and lives until the function that allocated it returns, as every stack block does.
A count may be 0, which gives a block with no bytes, so a pointer to it may be compared and offset but not accessed.

A thread's stack holds at most `threadStackBytes` bytes, 16 MiB, the size of a thread's stack in Mizu (`stackBytes`, `03_Machine`).
An `alloca` larger than that traps `stackOverflow`, whatever the count, so a count whose byte size does not even fit 64 bits traps rather than wrapping.
A smaller `alloca` that does not fit what is left of an engine's stack traps `stackOverflow` there, as a deep recursion does (`[H-Stack]`).
The semantics has no frame sizes, so it bounds the stack by activations rather than bytes, and `[Refine]` lets an engine's stack overflow before the reference's does. -/
def threadStackBytes : Nat := 2 ^ 24

/-! ## Instructions -/

def getVal (environment : Std.HashMap VarId Value) (v : VarId) : Exec Value :=
  match environment[v]? with
  | some x => pure x
  | none => stuck s!"[RV-Scope] %{v} has no value here"

def asInt (w : Nat) : Value → Exec (BitVec w)
  | .int w' b => if h : w' = w then pure (h ▸ b) else stuck s!"[WF-Type] expected a {w}-bit integer"
  | _ => stuck s!"[WF-Type] expected a {w}-bit integer"

def asFloat (fmt : FloatFormat) : Value → Exec (BitVec fmt.width)
  | .float f b => if h : f = fmt then pure (h ▸ b) else stuck "[WF-Type] expected a float of another format"
  | _ => stuck "[WF-Type] expected a float"

def asPtr : Value → Exec Pointer
  | .ptr p => pure p
  | _ => stuck "[WF-Type] expected a pointer"

/-- A simple node's opcode, type operand, operands and immediates. -/
structure Inst where
  operation : Opcode
  ty : Ty
  arguments : List VarId
  immediates : List Int

/-- What executing one non-call node produced, apart from its state output. -/
structure InstEffect where
  value : Option Value := none
  memory : Memory
  events : List Event := []
  alloca : Option Nat := none
  /-- The bytes the node read or wrote: where, how many, and whether it wrote. -/
  access : Option (Pointer × Nat × Bool) := none

/-- The byte alignment an access uses: the immediate, or the type's natural alignment. -/
def accessAlign (m : Module) (t : Ty) (immediate : Int) : Exec Nat := do
  if immediate != 0 then pure immediate.toNat
  else return (← Exec.ofCheck (m.layout t)).memAlign / 8

/-- The new value of an atomic read-modify-write with a base opcode (`[MEM-Atomic]`). -/
def atomicCombine (base : Opcode) (t : Ty) (old operand : Value) : Exec Value := do
  match base, t with
  | .fadd, .float f | .fsub, .float f =>
    let operation := if base == .fadd then FloatBinOp.add else .sub
    pure (.float f (floatBin f operation (← asFloat f old) (← asFloat f operand)))
  | _, .int w _ =>
    let x ← asInt w old
    let y ← asInt w operand
    pure (.int w (match base with
      | .add => intAdd x y | .sub => intSub x y | .and => x &&& y | .or => x ||| y
      | _ => x ^^^ y))
  | _, _ => stuck "[WF-Atomic] an atomic operation on a type it does not take"

/-- **[IR-Exec] One simple node.**

Each simple node reads its operands' values and produces at most one value besides its state, possibly changing memory or recording an event, as its opcode's rule in Mizu's `00_Numeric` and the memory rules of this module say.
Calls are handled by `evalNode`, since they evaluate another function's region. -/
def evalInst (context : Context) (functionIndex : FuncId) (environment : Std.HashMap VarId Value) (memory : Memory)
    (i : Inst) : Exec InstEffect := do
  let m := context.m
  let i := { i with arguments := if i.operation.takesState then i.arguments.dropLast else i.arguments }
  let tyOf (v : VarId) : Ty := ((context.varTys[functionIndex]?).bind (·[v]?)).getD .void
  let arguments ← i.arguments.mapM (getVal environment)
  let ret (v : Value) : Exec InstEffect := pure { value := some v, memory }
  let intBin (f : {w : Nat} → Bool → BitVec w → BitVec w → Exec (BitVec w)) : Exec InstEffect := do
    let .int w s := i.ty | stuck "[WF-Type] integer operation on a non-integer"
    let [a, b] := arguments | stuck "[WF-Type] arity"
    ret (.int w (← f s (← asInt w a) (← asInt w b)))
  match i.operation with
  | .iconst => do
    let (.int w _, [k]) := (i.ty, i.immediates) | stuck "[WF-Type] iconst"
    ret (.int w (BitVec.ofInt w k))
  | .fconst => do
    let (.float f, [k]) := (i.ty, i.immediates) | stuck "[WF-Type] fconst"
    ret (.float f (BitVec.ofInt f.width k))
  | .nullptr => ret (.ptr ⟨0, 0⟩)
  | .add => intBin fun _ x y => pure (intAdd x y)
  | .sub => intBin fun _ x y => pure (intSub x y)
  | .mul => intBin fun _ x y => pure (intMul x y)
  | .div => intBin fun s x y => match intDiv s x y with
      | .ok r => pure r | .error t => .error (.trapped t)
  | .rem => intBin fun s x y => match intRem s x y with
      | .ok r => pure r | .error t => .error (.trapped t)
  | .and => intBin fun _ x y => pure (x &&& y)
  | .or => intBin fun _ x y => pure (x ||| y)
  | .xor => intBin fun _ x y => pure (x ^^^ y)
  | .shl => intBin fun _ x y => pure (intShl x y)
  | .shr => intBin fun s x y => pure (intShr s x y)
  | .rotl => intBin fun _ x y => pure (intRotl x y)
  | .rotr => intBin fun _ x y => pure (intRotr x y)
  | .neg | .not => do
    let (.int w _, [a]) := (i.ty, arguments) | stuck "[WF-Type] unary integer operation"
    let x ← asInt w a
    ret (.int w (if i.operation == .neg then intNeg x else ~~~x))
  | .eq | .ne | .lt | .le | .gt | .ge => do
    let [a, b] := arguments | stuck "[WF-Type] arity"
    let (x, y) : Int × Int ← match i.ty with
      | .int w s => do pure (readInt s (← asInt w a), readInt s (← asInt w b))
      | .ptr => do pure ((← asPtr a).address memory, (← asPtr b).address memory)
      | _ => stuck "[N-Operand] comparison of non-integers"
    ret (.bool (match i.operation with
      | .eq => x == y | .ne => x != y | .lt => x < y | .le => x ≤ y
      | .gt => x > y | _ => x ≥ y))
  | .addOverflows | .subOverflows | .mulOverflows => do
    let (.int w s, [a, b]) := (i.ty, arguments) | stuck "[WF-Type] overflow test"
    let x ← asInt w a
    let y ← asInt w b
    ret (.bool (match i.operation with
      | .addOverflows => addOverflows s x y
      | .subOverflows => subOverflows s x y
      | _ => mulOverflows s x y))
  | .widen | .truncate => do
    let ([a], [arg], .int m' _) := (arguments, i.arguments, i.ty) | stuck "[WF-Type] conversion"
    let .int w s := tyOf arg | stuck "[WF-Type] conversion of a non-integer"
    let x ← asInt w a
    ret (.int m' (if i.operation == .widen then intWiden m' s x else intTruncate m' x))
  | .bitcast => do
    let [a] := arguments | stuck "[WF-Type] arity"
    let bits : Nat ← match a with
      | .int _ b => pure b.toNat | .float _ b => pure b.toNat
      | _ => stuck "[N-Convert] bitcast of a non-scalar"
    match i.ty with
    | .int w _ => ret (.int w (BitVec.ofNat w bits))
    | .float f => ret (.float f (BitVec.ofNat f.width bits))
    | _ => stuck "[N-Convert] bitcast to a non-scalar"
  | .fToI => do
    let ([a], .int w s) := (arguments, i.ty) | stuck "[WF-Type] f_to_i"
    let .float f b := a | stuck "[WF-Type] f_to_i of a non-float"
    match floatToInt f ⟨w, s⟩ b with
    | .ok r => ret (.int w r)
    | .error t => .error (.trapped t)
  | .iToF => do
    let ([a], [arg], .float f) := (arguments, i.arguments, i.ty) | stuck "[WF-Type] i_to_f"
    let .int w s := tyOf arg | stuck "[WF-Type] i_to_f of a non-integer"
    ret (.float f (intToFloat f s (← asInt w a)))
  | .fConvert => do
    let ([a], .float f) := (arguments, i.ty) | stuck "[WF-Type] f_convert"
    let .float source b := a | stuck "[WF-Type] f_convert of a non-float"
    ret (.float f (floatConvert source f b))
  | .fadd | .fsub | .fmul | .fdiv => do
    let (.float f, [a, b]) := (i.ty, arguments) | stuck "[WF-Type] float operation"
    let operation := match i.operation with
      | .fadd => FloatBinOp.add | .fsub => .sub | .fmul => .mul | _ => .div
    ret (.float f (floatBin f operation (← asFloat f a) (← asFloat f b)))
  | .fneg | .fsqrt => do
    let (.float f, [a]) := (i.ty, arguments) | stuck "[WF-Type] float operation"
    let x ← asFloat f a
    ret (.float f (if i.operation == .fneg then floatNeg f x else floatSqrt f x))
  | .feq | .fne | .flt | .fle => do
    let (.float f, [a, b]) := (i.ty, arguments) | stuck "[WF-Type] float comparison"
    let operation := match i.operation with
      | .feq => FloatCmp.eq | .fne => .ne | .flt => .lt | _ => .le
    ret (.bool (floatCompare f operation (← asFloat f a) (← asFloat f b)))
  | .select => do
    let [c, a, b] := arguments | stuck "[WF-Type] select"
    ret (if (← asInt 1 c) == 1 then a else b)
  | .alloca => do
    let [immediate] := i.immediates | stuck "[WF-Type] alloca"
    let n ← match arguments with
      | [] => Exec.ofCheck (m.storageBytes i.ty)
      | [count] => do
        let stride := (← Exec.ofCheck (m.layout i.ty)).stride / 8
        pure ((← asInt 64 count).toNat * stride)
      | _ => stuck "[WF-Type] alloca takes at most one operand, its element count"
    if n > threadStackBytes then .error (.trapped .stackOverflow)
    let align ← accessAlign m i.ty immediate
    let (mem', block) := memory.allocate .stack n align (Array.replicate n .uninit)
    pure { value := some (.ptr ⟨block, 0⟩), memory := mem', alloca := some block }
  | .load | .loadVolatile => do
    let ([a], [immediate]) := (arguments, i.immediates) | stuck "[WF-Type] load"
    let p ← asPtr a
    let n ← Exec.ofCheck (m.storageBytes i.ty)
    let bs ← memory.readBytes p n (← accessAlign m i.ty immediate)
    let v ← decodeValue m i.ty bs
    let events := if i.operation == .loadVolatile then [Event.volatileLoad (p.address memory).toNat v] else []
    pure { value := some v, memory, events, access := some (p, n, false) }
  | .store | .storeVolatile => do
    let ([a, v], [immediate]) := (arguments, i.immediates) | stuck "[WF-Type] store"
    let p ← asPtr a
    let bs ← encodeValue m i.ty v
    let mem' ← memory.writeBytes p bs (← accessAlign m i.ty immediate)
    let events := if i.operation == .storeVolatile then [Event.volatileStore (p.address memory).toNat v] else []
    pure { memory := mem', events, access := some (p, bs.length, true) }
  | .ptrAdd => do
    let ([a, o], [_, oarg]) := (arguments, i.arguments) | stuck "[WF-Type] ptr_add"
    let p ← asPtr a
    let .int w s := tyOf oarg | stuck "[WF-Type] ptr_add offset"
    ret (.ptr { p with offset := p.offset + readInt s (← asInt w o) })
  | .ptrDiff => do
    let [a, b] := arguments | stuck "[WF-Type] ptr_diff"
    let p ← asPtr a
    let q ← asPtr b
    ret (.int 64 (BitVec.ofInt 64 (p.address memory - q.address memory)))
  | .ptrToInt => do
    let [a] := arguments | stuck "[WF-Type] ptr_to_int"
    let p ← asPtr a
    pure { value := some (.int 64 (BitVec.ofInt 64 (p.address memory))), memory := memory.expose p.block }
  | .intToPtr => do
    let [a] := arguments | stuck "[WF-Type] int_to_ptr"
    ret (.ptr (memory.provenanceOf (← asInt 64 a).toNat))
  | .fieldPtr => do
    let ([a], .agg ai, [k]) := (arguments, i.ty, i.immediates) | stuck "[WF-Type] field_ptr"
    let p ← asPtr a
    let layout ← Exec.ofCheck (m.aggLayout ai)
    let some off := layout.offsets[k.toNat]? | stuck "[WF-Type] field index"
    ret (.ptr { p with offset := p.offset + (off / 8 : Nat) })
  | .elemPtr => do
    let ([a, x], [_, xarg]) := (arguments, i.arguments) | stuck "[WF-Type] elem_ptr"
    let p ← asPtr a
    let .int w s := tyOf xarg | stuck "[WF-Type] elem_ptr index"
    let l ← Exec.ofCheck (m.layout i.ty)
    ret (.ptr { p with offset := p.offset + readInt s (← asInt w x) * (l.stride / 8 : Nat) })
  | .globalAddr => do
    let [g] := i.immediates | stuck "[WF-Type] global_addr"
    ret (.ptr ⟨globalBlock m g.toNat, 0⟩)
  | .fence => pure { memory }
  | .aggMake => ret (.agg arguments)
  | .aggGet => do
    let ([.agg fs], [k]) := (arguments, i.immediates) | stuck "[WF-Type] agg_get"
    let some v := fs[k.toNat]? | stuck "[WF-Type] field index"
    ret v
  | .aggSet => do
    let ([.agg fs, v], [k]) := (arguments, i.immediates) | stuck "[WF-Type] agg_set"
    ret (.agg (fs.set k.toNat v))
  | .funcAddr => do
    let [f] := i.immediates | stuck "[WF-Type] func_addr"
    ret (.ptr ⟨codeBlock f.toNat, 0⟩)
  | .atomicLoad | .atomicStore | .atomicAdd | .atomicSubtract | .atomicAnd | .atomicOr
  | .atomicXor | .atomicExchange | .atomicMinimum | .atomicMaximum | .atomicCompareExchange
  | .atomicFloatAdd | .atomicFloatSubtract => do
    let a :: operands := arguments | stuck "[WF-Type] an atomic operation takes an address"
    let p ← asPtr a
    let n ← Exec.ofCheck (m.storageBytes i.ty)
    -- [MEM-Atomic] An atomic location is aligned to its size, so no access straddles it.
    if let (.atomicStore, [v]) := (i.operation, operands) then
      let memory ← memory.writeBytes p (← encodeValue m i.ty v) n
      return { memory, access := some (p, n, true) }
    let old ← decodeValue m i.ty (← memory.readBytes p n n)
    let written : Option Value ← match i.operation, operands with
      | .atomicLoad, [] => pure none
      | .atomicExchange, [v] => pure (some v)
      | .atomicCompareExchange, [expected, desired] =>
        let same := match old, expected with
          | .ptr x, .ptr y => x.address memory == y.address memory
          | x, y => x == y
        pure (if same then some desired else none)
      | .atomicMinimum, [v] | .atomicMaximum, [v] =>
        let .int w s := i.ty | stuck "[WF-Atomic] minimum or maximum of a non-integer"
        let x := readInt s (← asInt w old)
        let y := readInt s (← asInt w v)
        let takeOperand := if i.operation == .atomicMinimum then y < x else y > x
        pure (some (if takeOperand then v else old))
      | operation, [v] =>
        let some base := operation.atomicBase | stuck "[WF-Type] atomic operands"
        pure (some (← atomicCombine base i.ty old v))
      | _, _ => stuck "[WF-Type] atomic operands"
    let value := some old
    match written with
    | none => pure { value, memory, access := some (p, n, false) }
    | some v =>
      let memory ← memory.writeBytes p (← encodeValue m i.ty v) n
      pure { value, memory, access := some (p, n, true) }
  | .call | .callIndirect | .tailCall | .tailCallIndirect => stuck "calls are executed by evalNode"
  | .trap => .error (.trapped .unreachable)

def freeBlocks (memory : Memory) (blocks : List Nat) : Memory :=
  { memory with blocks := blocks.foldl (fun bs k => bs.modify k fun b => { b with live := false }) memory.blocks }

/-! ## Regions -/

/-- How a region's evaluation ended: with its results, or, in a function's own region, by a tail call that replaces the function (`[B-Tail]`). -/
inductive RegionExit where
  | results (values : List Value)
  | tail (f : FuncId) (arguments : List Value)

def bindAll (vars : List VarId) (values : List Value) : Eval Unit := do
  if vars.length != values.length then throw (.stuck "[RV-Region] wrong number of values")
  modify fun s => { s with environment := (vars.zip values).foldl (fun e (v, x) => e.insert v x) s.environment }

def lookupAll (vars : List VarId) : Eval (List Value) := do
  let environment := (← get).environment
  liftExec (vars.mapM (getVal environment))

/-- **[MEM-Race] A data race is undefined.**

Two accesses to the same byte by different threads *conflict* when at least one writes, unless both are atomic accesses of the same atomic location (the same address and size).
Conflicting accesses race when neither happens before the other; a run in which two accesses race is undefined (`[MEM-UB]`), which is `[MM-Race]` of Mizu's memory model made operational.

*Happens before* is computed with vector clocks.
Each thread's clock counts, for every thread, the releases it has synchronized with: a thread's own entry is its current epoch, and it starts a new epoch after each release.
An access is remembered with its thread and epoch, and an earlier access by thread `u` at epoch `e` happens before the current thread's when `u` is the current thread (program order) or `e` is at most the current clock's entry for `u`.
Releases and acquires are the synchronizing operations of `[OS-Thread]` and the atomics and fences of `[MEM-Atomic]` (`[MEM-Synchronize]`).

Each byte remembers, per thread, its latest read and latest write, atomic and not; that is enough, since a thread's earlier accesses happen before whatever its latest one does.
Until a second thread starts nothing can race, so a single-threaded run remembers nothing.
-/
def recordAccess (p : Pointer) (bytes : Nat) (write atomic : Bool) : Eval Unit := do
  let (s, history) ← modifyGet fun s => ((s, s.history), { s with history := {} })
  if !s.threaded then
    modify fun t => { t with history }
    return
  let address := p.address s.memory
  let location := if atomic then some (address, bytes) else none
  let x : Access := { thread := s.thread, time := s.clock.at s.thread, write, location }
  let mut history := history
  for k in [0:bytes] do
    let key := (p.block, p.offset + k)
    let earlier := history[key]?.getD []
    for a in earlier do
      let conflict := (a.write || write) && !(a.location.isSome && a.location == location)
      if a.thread != x.thread && conflict && a.time > s.clock.at a.thread then
        modify fun t => { t with history }
        let verb := if write then "writes" else "reads"
        let earlierVerb := if a.write then "wrote" else "read"
        throw (.undefined s!"[MEM-Race] thread {x.thread} {verb} address {address + k}, which thread {a.thread} {earlierVerb} without either happening before the other")
    let kept := earlier.filter fun a =>
      !(a.thread == x.thread && a.write == write && a.location.isSome == location.isSome)
    history := history.insert key (x :: kept)
  modify fun t => { t with history }

/-- **[MEM-Synchronize] Atomics synchronize through their location's clock.**

Each atomic location keeps the clock its releases left there, as an address threads wait on does (`[OS-Thread]`); it is the same clock, so a `wait` that reads a changed `u32` acquires what the store that changed it released.
With no relaxed ordering:

- an atomic load acquires the location's clock;
- an atomic store releases: the location's clock becomes the storing thread's, which starts a new epoch.
  It replaces what was there, since a reader of this store synchronizes only with it and the stores it continues;
- a read-modify-write acquires when its ordering does, and otherwise leaves what it read for a later acquire fence; when it writes, it releases into the location's clock when its ordering does, and otherwise passes on what was there with the clock of the thread's last release fence, as the release sequence of `[MM-Synchronize]` does.
  A failed compare-exchange only reads, and acquires.

This is Mizu's memory model (`[MM-Synchronize]`) for the executions the reference semantics runs, which interleave whole operations and so are sequentially consistent.
An engine may show executions the reference never runs, such as store buffering; those are checked against the model itself, not against this run (`[Refine]`). -/
def synchronizeAtomic (operation : Opcode) (ordering : MemoryModel.Ordering) (address : Int)
    (wrote : Bool) : Eval Unit := modify fun s =>
  if !s.threaded then s
  else
  let location : Clock := s.addressClocks[address]?.getD #[]
  let ((fenceRelease : Clock), (pending : Clock)) := s.fenceClocks[s.thread]?.getD (#[], #[])
  match operation with
  | .atomicLoad => { s with clock := s.clock.join location }
  | .atomicStore =>
    { s with clock := s.clock.next s.thread, addressClocks := s.addressClocks.insert address s.clock }
  | _ =>
    let s := if ordering.isAtLeastAcquire || !wrote then { s with clock := s.clock.join location }
      else { s with fenceClocks := s.fenceClocks.insert s.thread (fenceRelease, pending.join location) }
    if !wrote then s
    else if ordering.isAtLeastRelease then
      { s with clock := s.clock.next s.thread,
               addressClocks := s.addressClocks.insert address (location.join s.clock) }
    else { s with addressClocks := s.addressClocks.insert address (location.join fenceRelease) }

/-- **[MEM-Fence] Fences.**
An acquire fence acquires what the thread's earlier atomic reads read without acquiring; a release fence remembers the thread's clock, which its later writes that do not release pass on, and starts a new epoch.
An acquire-release or sequentially consistent fence does both, acquiring first. -/
def synchronizeFence (ordering : MemoryModel.Ordering) : Eval Unit := modify fun s =>
  if !s.threaded then s
  else
  let ((fenceRelease : Clock), (pending : Clock)) := s.fenceClocks[s.thread]?.getD (#[], #[])
  let s := if ordering.isAtLeastAcquire then { s with clock := s.clock.join pending } else s
  if ordering.isAtLeastRelease then
    { s with clock := s.clock.next s.thread, fenceClocks := s.fenceClocks.insert s.thread (s.clock, pending) }
  else { s with fenceClocks := s.fenceClocks.insert s.thread (fenceRelease, pending) }

/-- Run a simple, non-call node against the machine.
An atomic operation or fence first lets another thread run, as every synchronizing operation does (`[OS-Thread]`). -/
def evalSimple (context : Context) (functionIndex : FuncId) (i : Inst) : Eval (List Value) := do
  let ordering ← if i.operation.cls == .atomic || i.operation == .fence then
      match i.immediates.head?.bind orderingOfImmediate with
      | some o => discard (request .yield); pure (some o)
      | none => throw (.stuck s!"[WF-Atomic] `{i.operation.mnemonic}` takes an ordering")
    else pure none
  let s ← get
  let effect ← liftExec (evalInst context functionIndex s.environment s.memory i)
  let location := fun (p : Pointer) => (p.address s.memory).toNat
  match ordering, effect.access with
  | some o, some (p, _, wrote) =>
    let kind : MemoryModel.Kind := match i.operation, wrote with
      | .atomicLoad, _ => .read
      | .atomicStore, _ => .write
      | _, true => .update
      | _, false => .read
    modify (·.record kind (location p) o)
  | some o, none => modify (·.record .fence 0 o)
  | none, some (p, _, write) => modify (·.record (if write then .write else .read) (location p) .nonAtomic)
  | none, none => pure ()
  match ordering, effect.access with
  | some o, some (p, n, wrote) =>
    recordAccess p n wrote true
    synchronizeAtomic i.operation o (p.address s.memory) wrote
  | some o, none => synchronizeFence o
  | none, some (p, n, write) => recordAccess p n write false
  | none, none => pure ()
  modify fun s =>
    { s with memory := effect.memory, events := s.events ++ effect.events.toArray,
             allocas := effect.alloca.toList ++ s.allocas }
  pure (effect.value.toList ++ if i.operation.takesState then [.state] else [])

/-! ## The heap -/

/-- **[OS-Heap] The reference heap.**

The heap belongs to the operating system layer, `std.os`, and every target binds it; so the semantics binds it too, as three functions a module declares as prototypes:

- `std.os.heap.allocate(bits: u64, alignment: u64) -> ptr` gives a new block of `bits` bits, rounded up to whole bytes, aligned to `alignment` bits, its bytes never written; or null when the heap refuses.
- `std.os.heap.reallocate(p, bits, alignment) -> ptr` gives a new block holding the first bytes of `p`'s block, as many as both have, and frees `p`'s block; or null, leaving `p`'s block as it was, when the heap refuses.
  A null `p` makes it `allocate`.
- `std.os.heap.free(p)` frees the block `p` points to the start of.
  Freeing null does nothing.
  Freeing anything else the heap did not give, or freeing a block twice, is undefined (`[MEM-UB]`), as is any access through a pointer into a freed block.

Calling these is not an event (`[H-Event]`): the heap is part of the program's memory.
The reference heap holds `heapCapacity` bytes and refuses a request that would make the live heap blocks larger, so a program can test what it does when the heap refuses.
A target's heap may refuse at another size; a program must not depend on when it does. -/
def heapCapacity : Nat := 65536

def Memory.heapInUse (memory : Memory) : Nat :=
  memory.blocks.foldl (fun n b => if b.kind == .heap && b.live then n + b.size else n) 0

def heapAllocate (memory : Memory) (bits alignBits : Nat) : Memory × Value :=
  let bytes := (bits + 7) / 8
  if memory.heapInUse + bytes > heapCapacity then (memory, .ptr ⟨0, 0⟩)
  else
    let (memory, block) := memory.allocate .heap bytes (max 1 (alignBits / 8)) (Array.replicate bytes .uninit)
    (memory, .ptr ⟨block, 0⟩)

/-- The heap block `p` points to the start of. -/
def heapBlock (memory : Memory) (p : Pointer) : Exec MemBlock := do
  match memory.blocks[p.block]? with
  | some b =>
    if b.kind != .heap || p.offset != 0 then ub "freeing a pointer that is not the start of a heap block"
    if !b.live then ub "freeing a heap block twice"
    pure b
  | none => ub "freeing a pointer to no allocation"

/-- The heap functions, when `name` is one: the memory after the call and its result. -/
def heapCall (memory : Memory) (name : String) (arguments : List Value) :
    Option (Exec (Memory × Option Value)) :=
  let alloc (bits align : Nat) : Memory × Option Value :=
    let (m, v) := heapAllocate memory bits align
    (m, some v)
  match name, arguments with
  | "std.os.heap.allocate", [.int _ bits, .int _ align] => some (pure (alloc bits.toNat align.toNat))
  | "std.os.heap.free", [.ptr p] => some do
    if p.isNull then return (memory, none)
    discard <| heapBlock memory p
    pure (freeBlocks memory [p.block], none)
  | "std.os.heap.reallocate", [.ptr p, .int _ bits, .int _ align] => some do
    if p.isNull then return alloc bits.toNat align.toNat
    let old ← heapBlock memory p
    match heapAllocate memory bits.toNat align.toNat with
    | (mem2, .ptr q) =>
      if q.block == 0 then return (memory, some (.ptr ⟨0, 0⟩))
      let n := min old.size ((bits.toNat + 7) / 8)
      let nb := mem2.blocks[q.block]!
      let bytes := (List.range n).foldl (fun arr k => arr.set! k (old.bytes[k]?.getD .uninit)) nb.bytes
      let mem3 := { mem2 with blocks := mem2.blocks.set! q.block { nb with bytes } }
      pure (freeBlocks mem3 [p.block], some (.ptr q))
    | _ => stuck "the heap gives pointers"
  | _, _ => none

/-! ## Threads -/

/-- **[OS-Thread] Threads.**

Threads belong to the operating system layer, `std.os`, as the heap does (`[OS-Heap]`), and the semantics binds them as four functions a module declares as prototypes:

- `std.os.threads.start(entry: ptr, argument: ptr) -> u64` starts a thread running `entry`, the address of a function `(ptr) -> u64`, on `argument`, and gives the new thread's number; or 0, the main thread's number, which never names a new thread, when the system refuses.
  Starting a thread at anything else is undefined.
- `std.os.threads.join(thread: u64) -> u64` waits for the thread to finish and gives what its function returned.
  Joining the main thread, the calling thread, a thread that does not exist, or a thread another join has waited for or is waiting for, is undefined.
- `std.os.threads.wait(address: ptr, expected: u32) -> u32` atomically reads the `u32` at `address`; if it is not `expected`, it gives 1 at once, and otherwise the thread sleeps until a `wake` of the same address wakes it, and it gives 0.
- `std.os.threads.wake(address: ptr, count: u32) -> u32` wakes up to `count` of the threads sleeping on `address`, those that slept first first, and gives how many it woke.
  The `u32` at `address` must be readable, as for `wait`.

These are the synchronizing operations, with Mizu's release and acquire edges (`[MM-Synchronize]`):

- starting a thread releases, and the new thread begins by acquiring it;
- a thread's end releases, and the join that gives its result acquires it;
- a `wake` releases at its address, and each thread it wakes acquires there; `wait`'s read is a sequentially consistent atomic access of the `u32`, acquiring at the address;
- every call to the host (`I-Extern`) that returns acquires then releases one clock all host calls share, as if the host held a lock.

A thread pauses before each synchronizing operation and the scheduler picks which thread runs next (`[IR-Run]`); between them a thread runs alone.
For a program without data races (`[MEM-Race]`) that loses nothing: an access that is not synchronizing cannot tell whether another thread ran in between.

The program ends when the main thread returns, whatever the other threads are doing.
A trap or undefined operation in any thread ends the whole program.
When every thread waits, the program is `deadlocked`.
The reference system holds `threadCapacity` threads, counting finished ones, and refuses to start more, so a program can test what it does when the system refuses.
A target may refuse at another count; a program must not depend on when it does. -/
def threadCapacity : Nat := 64

/-- Thread `t` releases at a clock: the clock learns what `t` knows, and `t` starts a new epoch. -/
def releaseInto (s : Machine) (into : Clock) : Machine × Clock :=
  ({ s with clock := s.clock.next s.thread }, into.join s.clock)

/-- A call to the host synchronizes with every other host call (`[OS-Thread]`). -/
def synchronizeWithHost : Eval Unit := modify fun s =>
  if !s.threaded then s
  else
    let s := { s with clock := s.clock.join s.hostClock }
    let (s, hostClock) := releaseInto s s.hostClock
    { s with hostClock }

/-- The function a thread starts at: `(ptr) -> u64`. -/
def threadEntry (context : Context) (p : Pointer) : Eval FuncId := do
  match (← get).memory.blocks[p.block]? with
  | some { kind := .code f, live := true, .. } =>
    match context.m.function? f with
    | some function =>
      if function.params == [.ptr] && function.result == .int 64 false && p.offset == 0 then pure f
      else throw (.undefined "[OS-Thread] starting a thread at a function that is not (ptr) -> u64")
    | none => throw (.stuck "no function")
  | _ => throw (.undefined "[OS-Thread] starting a thread at a pointer that is not a function's address")

/-- The thread functions, when `name` is one (`[OS-Thread]`). -/
def threadCall (context : Context) (name : String) (arguments : List Value) : Eval (Option (Option Value)) := do
  match name, arguments with
  | "std.os.threads.start", [.ptr entry, argument] =>
    let f ← threadEntry context entry
    return some (← request (.start f argument))
  | "std.os.threads.join", [.int 64 thread] => return some (← request (.join thread.toNat))
  | "std.os.threads.wait", [.ptr p, .int 32 expected] =>
    discard <| request .yield
    let s ← get
    let bytes ← liftExec (s.memory.readBytes p 4 4)
    let value ← liftExec (decodeValue context.m (.int 32 false) bytes)
    let address := p.address s.memory
    modify (·.record .read address.toNat .sequentiallyConsistent)
    recordAccess p 4 false true
    modify fun s => { s with clock := s.clock.join (s.addressClocks[address]?.getD #[]) }
    if value != .int 32 expected then return some (some (.int 32 1))
    discard <| request (.wait address)
    return some (some (.int 32 0))
  | "std.os.threads.wake", [.ptr p, .int 32 count] =>
    discard <| request .yield
    let s ← get
    discard <| liftExec (s.memory.checkAccess p 4 4 false)
    let address := p.address s.memory
    let (s, clock) := releaseInto s (s.addressClocks[address]?.getD #[])
    set ({ s with addressClocks := s.addressClocks.insert address clock }.record .update address.toNat .release)
    return some (← request (.wake address count.toNat))
  | name, _ =>
    if name.startsWith "std.os.threads." then
      throw (.stuck s!"[OS-Thread] `{name}` takes other arguments")
    return none

/-- Freeing a heap block writes every byte of it, for race detection (`[MEM-Race]`). -/
def recordFree (name : String) (arguments : List Value) : Eval Unit := do
  match name, arguments with
  | "std.os.heap.free", .ptr p :: _ | "std.os.heap.reallocate", .ptr p :: _ =>
    if let some { kind := .heap, live := true, size, .. } := (← get).memory.blocks[p.block]? then
      modify fun s => s.record .write (Pointer.address s.memory ⟨p.block, 0⟩).toNat .nonAtomic
      recordAccess ⟨p.block, 0⟩ size true false
  | _, _ => pure ()

/-- Call a prototype: the heap (`[OS-Heap]`), a thread function (`[OS-Thread]`), or the host, recording the event (`I-Extern`), or trapping when the host unwinds (`[H-Unwind]`). -/
def callPrototype (context : Context) (function : Function) (xs : List Value) : Eval (Option Value) := do
  if let some k := heapCall (← get).memory function.name xs then
    recordFree function.name xs
    let (memory, r) ← liftExec k
    modify fun s => { s with memory }
    return r
  if let some r ← threadCall context function.name xs then return r
  let some answer := context.host function.name xs
    | throw (.stuck s!"[I-Extern] nothing is bound to prototype `{function.name}`")
  discard <| request .yield
  let .returned r := answer | throw (.trapped .foreignUnwind)
  synchronizeWithHost
  modify (·.record .update hostLocation .acquireRelease)
  modify fun s => { s with events := s.events.push (.extern function.name xs r) }
  return r

/-- Find the function an indirect call reaches, checking its signature. -/
def indirectCallee (context : Context) (functionIndex : FuncId) (p : Pointer) (argVars : List VarId)
    (resultTy : Ty) : Eval FuncId := do
  let memory := (← get).memory
  match memory.blocks[p.block]? with
  | some { kind := .code f, live := true, .. } =>
    let argTys := argVars.map fun a => ((context.varTys[functionIndex]?).bind (·[a]?)).getD .void
    match context.m.function? f with
    | some callee =>
      if callee.params == argTys && callee.result == resultTy && p.offset == 0 then pure f
      else throw (.undefined "indirect call through a pointer to a function of another signature")
    | none => throw (.stuck "no function")
  | _ => throw (.undefined "indirect call through a pointer that is not a function's address")

/-- The gamma branch a predicate value selects: the first case equal to it, else the last branch. -/
def gammaBranch (cases : List Int) (predicate : Value) : Exec Nat :=
  match predicate with
  | .int w x => pure ((cases.findIdx? fun c => BitVec.ofInt w c == x).getD cases.length)
  | _ => stuck "[RV-Node] a gamma predicate is an integer"

/-- **[H-Stack] The stack is bounded, and overflowing it traps.**

Each call of a definition that has not returned holds an activation on its thread's stack; a tail call reuses its caller's (`[B-Tail]`), and a prototype's call holds none.
The reference stack holds `stackCapacity` activations per thread, and a call that would need one more traps `stackOverflow`.
A target's stack may overflow at another depth, deeper or shallower, as its frames and stack size make it; a program must not depend on where, only on overflowing being a trap rather than undefined behaviour.
So an engine's run that traps `stackOverflow` refines any run of the specification it agrees with so far, as one that runs out of fuel does, and a specification's run that overflowed says nothing about the program, beyond its events (`[Refine]`). -/
def stackCapacity : Nat := 1024

mutual
/-- **[RV-Eval-Region] A region.**

A region binds its arguments, evaluates its nodes in their listed order, and yields the values of its results.
Since the listed order is a topological order of the dataflow and every effectful node is on the one state chain, every topological order performs the effects in the same order, so the result does not depend on which order a pass picks.

`fuel` bounds the nesting of regions and calls; the machine's step budget bounds the total work.
Either running out is `outOfFuel`. -/
def evalRegion (context : Context) (functionIndex : FuncId) (fuel : Nat) (r : Region) (values : List Value) :
    Eval RegionExit :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let .mk arguments nodes results := r
    bindAll (arguments.map (·.1)) values
    for n in nodes do
      tick
      match n with
      | .simple .tailCall _ argVars immediates _ => do
        let [f] := immediates | throw (.stuck "[WF-Type] tail_call")
        let argVals ← lookupAll argVars.dropLast
        return .tail f.toNat argVals
      | .simple .tailCallIndirect ty argVars _ _ => do
        let values ← lookupAll argVars.dropLast
        let .ptr p :: arguments := values | throw (.stuck "[WF-Type] tail_call_indirect")
        return .tail (← indirectCallee context functionIndex p (argVars.dropLast.drop 1) ty) arguments
      | n =>
        if let some (f, xs) ← evalNode context functionIndex fuel n then return .tail f xs
    pure (.results (← lookupAll results))

/-- **[RV-Eval-Node] A node.**

A simple node evaluates by `[IR-Exec]`, or, for a call, by evaluating the callee.
A gamma evaluates the one branch its predicate selects on its inputs (`std.if c` is the gamma with the single case 1: branch 0 when `c` is 1, branch 1 otherwise).
A theta evaluates its body on its inputs, then again on the body's next values for as long as the body's first result is 1: a do-while loop whose outputs are the last values.

A gamma in tail position whose branch ended in a tail call passes the call on, so the function's region ends with it (`[B-Tail]`); that is the only way a node yields a tail call. -/
def evalNode (context : Context) (functionIndex : FuncId) (fuel : Nat) (n : Node) :
    Eval (Option (FuncId × List Value)) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match n with
  | .simple .call _ argVars immediates outputs => do
    let [f] := immediates | throw (.stuck "[WF-Type] call")
    let r ← callFunction context fuel f.toNat (← lookupAll argVars.dropLast)
    bindAll outputs (r.toList ++ [.state])
    pure none
  | .simple .callIndirect ty argVars _ outputs => do
    let values ← lookupAll argVars.dropLast
    let .ptr p :: arguments := values | throw (.stuck "[WF-Type] call_indirect")
    let f ← indirectCallee context functionIndex p (argVars.dropLast.drop 1) ty
    let r ← callFunction context fuel f arguments
    bindAll outputs (r.toList ++ [.state])
    pure none
  | .simple operation ty arguments immediates outputs => do
    let values ← evalSimple context functionIndex { operation, ty, arguments, immediates }
    bindAll outputs values
    pure none
  | .gamma predicate cases inputs branches outputs => do
    let k ← liftExec (gammaBranch cases (← lookupAll [predicate]).head!)
    let some b := branches[k]? | throw (.stuck "[RV-Node] a gamma has too few branches")
    match ← evalRegion context functionIndex fuel b (← lookupAll inputs) with
    | .results values => do bindAll (outputs.map (·.1)) values; pure none
    | .tail g xs => pure (some (g, xs))
  | .theta inputs body outputs => do
    let mut current ← lookupAll inputs
    let limit := (← get).steps + 1
    for _ in [0:limit] do
      tick
      match ← evalRegion context functionIndex fuel body current with
      | .results (.int 1 c :: next) =>
        if c == 1 then current := next
        else
          bindAll (outputs.map (·.1)) next
          return none
      | _ => throw (.stuck "[RV-Node] a theta body yields a u1 and its next values")
    throw .outOfFuel

/-- **[RV-Call] A call.**

Calling a prototype runs the heap (`[OS-Heap]`), or asks the host (`I-Extern`) and records the event; calling a definition takes an activation of the stack (`[H-Stack]`), evaluates its region on the arguments and the state, with fresh values, and frees the stack blocks it allocated when it returns.
A tail call frees them and continues with the callee in the same activation, so a chain of tail calls runs in constant space (`[B-Tail]`). -/
def callFunction (context : Context) (fuel : Nat) (f : FuncId) (arguments : List Value) :
    Eval (Option Value) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let saved ← get
    let limit := saved.steps + 1
    let mut current := (f, arguments)
    for _ in [0:limit] do
      tick
      let (g, xs) := current
      let some function := context.m.function? g | throw (.stuck s!"[IR-Call] no function {g}")
      if function.params.length != xs.length then throw (.stuck "[IR-Call] wrong number of arguments")
      match function.body with
      | none =>
        let r ← callPrototype context function xs
        modify fun s => { s with environment := saved.environment, allocas := saved.allocas, depth := saved.depth }
        return r
      | some body =>
        if saved.depth ≥ stackCapacity then throw (.trapped .stackOverflow)
        modify fun s => { s with environment := {}, allocas := [], depth := saved.depth + 1 }
        let exit ← evalRegion context g fuel body (xs ++ [.state])
        modify fun s => { s with memory := freeBlocks s.memory s.allocas, allocas := [] }
        match exit with
        | .results values =>
          modify fun s => { s with environment := saved.environment, allocas := saved.allocas, depth := saved.depth }
          return if function.result == .void then none else values.head?
        | .tail h ys => current := (h, ys)
    throw .outOfFuel
end

/-! ## Scheduling -/

/-- Where a thread is: ready to run, with the answer to its last request; waiting for a thread to finish; sleeping on an address, with its place in the queue; or finished, with its result and whether a join has taken it. -/
inductive ThreadState where
  | ready (answer : Option Value)
  | joining (thread : Nat)
  | waiting (address : Int) (ticket : Nat)
  | finished (result : Option Value) (joined : Bool)
  deriving Inhabited

/-- A thread the scheduler is not running: where it is and its part of the machine.
What it does when it runs again, its `Resume`, is kept beside it, so the scheduler's decisions read only this. -/
structure Thread where
  state : ThreadState
  environment : Std.HashMap VarId Value := {}
  allocas : List Nat := []
  depth : Nat := 0
  clock : Clock
  deriving Inhabited

/-- What a thread does when it runs again, given the answer to its last request. -/
abbrev Resume := Option Value → Machine → Step (Option Value)

/-- A schedule picks which ready thread runs: given how many times the scheduler has picked so far, the index, modulo their number, into the ready threads in order. -/
abbrev Schedule := Nat → Nat

/-- The default schedule takes the ready threads in turn. -/
def roundRobin : Schedule := id

def Thread.isReady (t : Thread) : Bool := t.state matches .ready _

/-- Whether a thread in this state is waiting for thread `t` to finish. -/
def ThreadState.joins (state : ThreadState) (t : Nat) : Bool :=
  match state with
  | .joining k => k == t
  | _ => false

/-- Run the threads until the main thread finishes, one thread fails, every thread waits, or `fuel` picks have been made.
`ticket` numbers the next sleeper; `resumes` holds each thread's `Resume`, at its index in `threads`. -/
def schedule (callEntry : FuncId → List Value → Eval (Option Value)) (choose : Schedule) :
    Nat → Nat → Nat → Array Thread → Array Resume → Machine → Outcome × Machine
  | 0, _, _, _, _, s => (.outOfFuel, s)
  | fuel + 1, picks, ticket, threads, resumes, s =>
    match threads[0]?.map (·.state) with
    | some (ThreadState.finished r _) => (.returned r, s)
    | _ =>
    let ready := (List.range threads.size).filter fun t => (threads[t]?.map Thread.isReady).getD false
    if ready.isEmpty then (.deadlocked, s)
    else
    let t := ready[choose picks % ready.length]!
    let thread := threads[t]!
    let answer := match thread.state with | .ready a => a | _ => none
    let s := { s with thread := t, environment := thread.environment, allocas := thread.allocas,
                      depth := thread.depth, clock := thread.clock }
    let park (s : Machine) (state : ThreadState) : Thread :=
      { state, environment := s.environment, allocas := s.allocas, depth := s.depth, clock := s.clock }
    let proceed (threads : Array Thread) (s : Machine) (ticket : Nat := ticket) (resumes : Array Resume := resumes) :=
      schedule callEntry choose fuel (picks + 1) ticket threads resumes s
    match resumes[t]! answer s with
    | .done (.error o) s => (o, s)
    | .done (.ok r) s =>
      -- The thread's end releases to the join that takes its result.
      let threads := threads.set! t (park s (.finished r false))
      match (List.range threads.size).find? fun j => threads[j]!.state.joins t with
      | some j =>
        let threads := threads.modify j fun w => { w with state := .ready r, clock := w.clock.join s.clock }
        let s := (s.record .write (endLocation t) .release).record .read (endLocation t) .acquire (thread := j)
        proceed (threads.modify t fun d => { d with state := .finished r true }) s
      | none => proceed threads s
    | .pause s request resume =>
      let threads := threads.set! t (park s (.ready none))
      let resumes := resumes.set! t resume
      let proceed (threads : Array Thread) (s : Machine) (ticket : Nat := ticket) (resumes : Array Resume := resumes) :=
        proceed threads s ticket resumes
      match request with
      | .yield => proceed threads s
      | .start f argument =>
        if threads.size ≥ threadCapacity then
          proceed (threads.modify t fun w => { w with state := .ready (some (.int 64 0)) }) s
        else
          let n := threads.size
          let child : Thread := { state := .ready none, clock := s.clock.setAt n 1 }
          let threads := (threads.modify t fun w =>
            { w with state := .ready (some (.int 64 (BitVec.ofNat 64 n))), clock := s.clock.next t }).push child
          let s := { s with threaded := true }
          let s := (s.record .write (startLocation n) .release).record .read (startLocation n) .acquire (thread := n)
          proceed threads s (resumes := resumes.push fun _ => callEntry f [argument])
      | .join target =>
        if target == 0 || target == t || target ≥ threads.size then
          (.undefined s!"[OS-Thread] joining thread {target}, which is the main thread, the caller or no thread", s)
        else if threads.any fun w => w.state.joins target then
          (.undefined s!"[OS-Thread] joining thread {target}, which another thread is joining", s)
        else
          match threads[target]!.state with
          | .finished _ true => (.undefined s!"[OS-Thread] joining thread {target} twice", s)
          | .finished r false =>
            let done := threads[target]!.clock
            let threads := threads.modify t fun w => { w with state := .ready r, clock := w.clock.join done }
            let s := (s.record .write (endLocation target) .release (thread := target)).record .read
              (endLocation target) .acquire
            proceed (threads.modify target fun d => { d with state := .finished r true }) s
          | _ => proceed (threads.modify t fun w => { w with state := .joining target }) s
      | .wait address =>
        proceed (threads.modify t fun w => { w with state := .waiting address ticket }) s (ticket + 1)
      | .wake address count =>
        let sleepers := ((List.range threads.size).filterMap fun j => match threads[j]!.state with
          | .waiting a k => if a == address then some (k, j) else none
          | _ => none).mergeSort (fun x y => x.1 ≤ y.1)
        let woken := (sleepers.take count).map (·.2)
        let released := s.addressClocks[address]?.getD #[]
        let threads := woken.foldl (fun ts j => ts.modify j fun w =>
          { w with state := .ready (some (.int 32 0)), clock := w.clock.join released }) threads
        let threads := threads.modify t fun w =>
          { w with state := .ready (some (.int 32 (BitVec.ofNat 32 woken.length))) }
        let s := woken.foldl (fun s j => s.record .read address.toNat .acquire (thread := j)) s
        proceed threads s

/-- Run `main` as the main thread, with `callEntry` running the functions other threads start at, from `memory`, within `fuel` steps. -/
def runThreadsRecording (callEntry : FuncId → List Value → Eval (Option Value)) (main : Eval (Option Value))
    (memory : Memory) (fuel : Nat) (choose : Schedule) (record : Bool) : Outcome × Machine :=
  let start : Machine := { memory, events := #[], steps := fuel, environment := {}, allocas := [],
                           recording := if record then some {} else none }
  let mainThread : Thread := { state := .ready none, clock := #[1] }
  -- Each step pauses at most twice, and each thread ends once.
  schedule callEntry choose (2 * fuel + threadCapacity + 2) 0 0 #[mainThread] #[fun _ => main] start

def runThreads (callEntry : FuncId → List Value → Eval (Option Value)) (main : Eval (Option Value))
    (memory : Memory) (fuel : Nat) (choose : Schedule) : Outcome × Array Event :=
  let (o, s) := runThreadsRecording callEntry main memory fuel choose false
  (o, s.events)

/-- **[IR-Run] Running a function.**

`run m f arguments` runs function `f` of module `m` on `arguments`, as the main thread, from the initial memory (`[MEM-Init]`) within a budget of `fuel` steps shared by all threads, and returns the outcome with the events the run produced.
A run that has not finished when the fuel runs out is `outOfFuel`, which says nothing about the program; the comptime interpreter reports it as a timeout.
A run that does not run out of fuel ends the same way under every larger budget (`[H-Fuel]`).

Whenever a thread pauses (`[OS-Thread]`), `schedule` picks which ready thread runs next; by default the ready threads take turns.
A program's behaviours are those of every schedule, and more: Mizu's memory model also allows outcomes no interleaving gives, which an engine on weakly ordered hardware may show. -/
def run (m : Module) (f : FuncId) (arguments : List Value) (fuel : Nat := 1000000)
    (host : Host := defaultHost)
    (schedule : Schedule := roundRobin) : Outcome × Array Event :=
  let context : Context := { m, varTys := (m.functions.map (functionVarTys m)).toArray, host }
  match initialMemory m with
  | .error o => (o, #[])
  | .ok memory =>
    runThreads (callFunction context fuel) (callFunction context fuel f arguments) memory fuel schedule

/-- `run`, also giving the execution it recorded (`[MEM-Record]`), or none for a run that never started a second thread. -/
def runRecording (m : Module) (f : FuncId) (arguments : List Value) (fuel : Nat := 1000000)
    (host : Host := defaultHost)
    (schedule : Schedule := roundRobin) : Outcome × Array Event × Option MemoryModel.Execution :=
  let context : Context := { m, varTys := (m.functions.map (functionVarTys m)).toArray, host }
  match initialMemory m with
  | .error o => (o, #[], none)
  | .ok memory =>
    let (o, s) := runThreadsRecording (callFunction context fuel) (callFunction context fuel f arguments)
      memory fuel schedule true
    (o, s.events, if s.threaded then s.recording.map (·.execution) else none)

/-! ## Refinement -/

/-- Values agree, comparing floats modulo NaN payload (`[N-NaN]`) and pointers only by whether they are null (an engine's addresses are its own). -/
def valueAgrees : Value → Value → Bool
  | .int w a, .int w' b => w == w' && a.toNat == b.toNat
  | .float f a, .float f' b =>
    f == f' && (a.toNat == b.toNat ||
      (f.isNaN a && match f' with
        | .f32 => FloatFormat.isNaN .f32 (BitVec.ofNat 32 b.toNat)
        | .f64 => FloatFormat.isNaN .f64 (BitVec.ofNat 64 b.toNat)))
  | .ptr p, .ptr q => p.isNull == q.isNull
  | .agg xs, .agg ys => xs.length == ys.length && fieldsAgree xs ys
  | .state, .state => true
  | _, _ => false
where
  fieldsAgree : List Value → List Value → Bool
    | x :: xs, y :: ys => valueAgrees x y && fieldsAgree xs ys
    | _, _ => true

def eventAgrees : Event → Event → Bool
  | .extern n a r, .extern n' a' r' =>
    n == n' && a.length == a'.length && (a.zip a').all (fun (x, y) => valueAgrees x y) &&
      (match r, r' with | some x, some y => valueAgrees x y | none, none => true | _, _ => false)
  | .volatileLoad _ v, .volatileLoad _ v' => valueAgrees v v'
  | .volatileStore _ v, .volatileStore _ v' => valueAgrees v v'
  | _, _ => false

def eventsAgree (xs ys : List Event) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (x, y) => eventAgrees x y

def isPrefix (pre xs : List Event) : Bool := eventsAgree pre (xs.take pre.length)

/-- Whether two values are the same value, bit for bit: unlike `valueAgrees`, NaN payloads and pointers' blocks and offsets must match too.
It is the test derived `==` makes, written by structural recursion: derived `==` on a nested inductive such as `Value` is opaque, so no theorem can use it, while this one is proved to be equality (`[MZ-RefineChain]`). -/
def Value.identical : Value → Value → Bool
  | .int w a, .int w' b => w == w' && a.toNat == b.toNat
  | .float f a, .float f' b => f == f' && a.toNat == b.toNat
  | .ptr p, .ptr q => p == q
  | .agg xs, .agg ys => fieldsIdentical xs ys
  | .state, .state => true
  | _, _ => false
where
  fieldsIdentical : List Value → List Value → Bool
    | [], [] => true
    | x :: xs, y :: ys => Value.identical x y && fieldsIdentical xs ys
    | _, _ => false

/-- Whether two optional values are both absent or both present and identical. -/
def Value.identicalOption : Option Value → Option Value → Bool
  | none, none => true
  | some x, some y => x.identical y
  | _, _ => false

/-- Whether two events are the same event, bit for bit. -/
def Event.identical : Event → Event → Bool
  | .extern n a r, .extern n' a' r' =>
    n == n' && Value.identical.fieldsIdentical a a' && Value.identicalOption r r'
  | .volatileLoad a v, .volatileLoad a' v' => a == a' && v.identical v'
  | .volatileStore a v, .volatileStore a' v' => a == a' && v.identical v'
  | _, _ => false

/-- Whether two outcomes are the same outcome, bit for bit. -/
def Outcome.identical : Outcome → Outcome → Bool
  | .returned v, .returned w => Value.identicalOption v w
  | .trapped t, .trapped t' => t == t'
  | .undefined r, .undefined r' => r == r'
  | .stuck r, .stuck r' => r == r'
  | .outOfFuel, .outOfFuel => true
  | .deadlocked, .deadlocked => true
  | _, _ => false

/-- Whether two runs end exactly alike: identical outcomes and identical event sequences. -/
def identicalRuns (x y : Outcome × List Event) : Bool :=
  x.1.identical y.1 && x.2.length == y.2.length && (x.2.zip y.2).all fun (e, e') => e.identical e'

/-- **[Refine] An engine refines the semantics.**

An execution engine's run `impl` refines the specification's run `specification` of the same program on the same inputs when:

- `specification` is undefined: `impl` produced at least the events `specification` produced before the undefined operation, and then anything at all;
- `specification` ran out of fuel: `impl`'s events so far are consistent with `specification`'s;
- `specification` deadlocked: `impl` deadlocked with the same events, or ran out of fuel with a prefix of them;
- `specification` overflowed its stack: as when it ran out of fuel, since a target's stack may be deeper (`[H-Stack]`);
- otherwise: `impl` has the same outcome and the same events, comparing floats modulo NaN payload.

Whatever `specification` is, unless stuck, an `impl` that overflowed its stack with a prefix of `specification`'s events refines it, since a target's stack may be shallower (`[H-Stack]`).
That makes a target that overflows at once a refinement of every program: how deep a target's stack goes is a quality of the target, not of its correctness.

The interpreter, the native x86-64 backend, and every optimization pass validated by `doir-tv` must refine this semantics. -/
def refines (impl specification : Outcome × List Event) : Bool :=
  (!(specification.1 matches .stuck _) && impl.1 == .trapped .stackOverflow && isPrefix impl.2 specification.2) ||
  match specification.1 with
  | .undefined _ => isPrefix specification.2 impl.2
  | .outOfFuel | .trapped .stackOverflow => isPrefix specification.2 impl.2 || isPrefix impl.2 specification.2
  | .stuck _ => false
  | .deadlocked =>
    (impl.1 == .deadlocked && eventsAgree impl.2 specification.2) ||
      (impl.1 == .outOfFuel && isPrefix impl.2 specification.2)
  | o =>
    eventsAgree impl.2 specification.2 &&
      match o, impl.1 with
      | .returned none, .returned none => true
      | .returned (some v), .returned (some w) => valueAgrees w v
      | .trapped t, .trapped t' => t == t'
      | _, _ => false

/-- **[Refine-Threads] A threaded run refines the memory model.**

An engine on weakly ordered hardware may run a threaded program in a way no interleaving does, so its run is not compared with one schedule's.
Instead the engine records its run as an execution of the memory model (`[MEM-Record]`), and the run refines the semantics when that execution is consistent (`[MM-Consistent]`) and either it races, so the program is undefined (`[MM-Race]`), or its outcome and events refine those of the specification under some schedule (`specifications`).
A program whose result depends on an outcome no interleaving gives, such as store buffering, is checked by its litmus test instead: the values its reads saw must be an outcome the model allows (`[MM-Litmus]`).

The reference semantics itself refines the model: every execution it records is consistent, and it reports a race exactly when the execution has one.
Single-threaded programs keep the exact lockstep of `[H-Det]`. -/
def refinesThreaded (recorded : MemoryModel.Execution) (impl : Outcome × List Event)
    (specifications : List (Outcome × List Event)) : Bool :=
  recorded.isConsistent && (recorded.hasRace || specifications.any (refines impl ·))

/-- Whether the reads of a litmus test saw values the memory model allows (`[MM-Litmus]`): `observed` lists them in thread order, then program order. -/
def litmusAllowed (locations : Nat) (threads : List (List MemoryModel.Operation))
    (observed : List Nat) : Bool :=
  (MemoryModel.readOutcomes (MemoryModel.behaviours locations threads)).contains observed

/-- **[H-Det] Every run is reproducible, given its schedule.**

The specification's run is a function of the module, the entry, the arguments, the host and the schedule, so two runs of the same program with the same schedule agree exactly.
A single-threaded run never consults its schedule.
An engine is `[H-Det]`-conforming when its runs refine this one on every input; the CI lockstep checks the interpreter, the JIT and the AOT binary against `doir-reference` on the conformance corpus and fuzzed programs. -/
def lockstep (engines : List (Outcome × List Event)) (specification : Outcome × List Event) : Bool :=
  engines.all (refines · specification)

end Doir
