import DoirSpecification.«09_Semantics»

/-!
# Pure Nodes Have No Effect

`[IR-Pure]` classes a node pure exactly when it takes no state, and promises that an unused pure node may be deleted and two identical ones merged.
This file proves what that promise needs of the evaluator (`[IR-Pure-Effect]`): evaluating a pure node never traps, is never undefined, and leaves memory, events, allocations and the rest of the machine as they were.
The only way it can fail is `stuck`, which a well-typed module never reaches (`[WF-Type]`).

Traps are effects: `div`, `rem` and `f_to_i`, the only operations that can trap on a well-typed operand, take the state, so they are not pure (`[RV-State]`).

A pure node may read memory, but only the base addresses of blocks, which a comparison of pointers, `ptr_diff` and `ptr_to_int` need (`[MEM-Ptr]`); its result depends on memory only through `Pointer.address` (`[IR-Pure-Address]`).
-/

namespace Doir

/-- An `Exec` that, if it fails, is stuck. -/
def OnlyStuck {α : Type} : Exec α → Prop
  | .ok _ => True
  | .error o => ∃ reason, o = .stuck reason

/-- The effect of a pure node: a result with the memory unchanged and nothing else, or stuck. -/
def PureEffect (memory : Memory) : Exec InstEffect → Prop
  | .ok e => e.memory = memory ∧ e.events = [] ∧ e.alloca = none ∧ e.access = none
  | .error o => ∃ reason, o = .stuck reason

theorem OnlyStuck.bind {α β : Type} {x : Exec α} {f : α → Exec β} (hx : OnlyStuck x)
    (hf : ∀ a, OnlyStuck (f a)) : OnlyStuck (x >>= f) := by
  cases x with
  | ok a => exact hf a
  | error o => exact hx

theorem PureEffect.bind {α : Type} {memory : Memory} {x : Exec α} {f : α → Exec InstEffect}
    (hx : OnlyStuck x) (hf : ∀ a, PureEffect memory (f a)) : PureEffect memory (x >>= f) := by
  cases x with
  | ok a => exact hf a
  | error o => exact hx

theorem OnlyStuck.pure {α : Type} (a : α) : OnlyStuck (pure a : Exec α) := trivial
theorem OnlyStuck.stuck {α : Type} (reason : String) : OnlyStuck (stuck reason : Exec α) := ⟨reason, rfl⟩
theorem PureEffect.stuck (memory : Memory) (reason : String) : PureEffect memory (stuck reason) := ⟨reason, rfl⟩
theorem PureEffect.ret (memory : Memory) (v : Option Value) :
    PureEffect memory (pure { value := v, memory } : Exec InstEffect) := ⟨rfl, rfl, rfl, rfl⟩

theorem OnlyStuck.getVal (environment : Std.HashMap VarId Value) (v : VarId) :
    OnlyStuck (getVal environment v) := by
  unfold Doir.getVal; split
  · trivial
  · exact ⟨_, rfl⟩

theorem OnlyStuck.mapM_getVal (environment : Std.HashMap VarId Value) (vs : List VarId) :
    OnlyStuck (vs.mapM (Doir.getVal environment)) := by
  induction vs with
  | nil => trivial
  | cons v vs induction =>
    simp only [List.mapM_cons]
    exact OnlyStuck.bind (OnlyStuck.getVal _ _) fun _ => OnlyStuck.bind induction fun _ => trivial

theorem OnlyStuck.asInt (w : Nat) (v : Value) : OnlyStuck (asInt w v) := by
  unfold Doir.asInt; split
  · split
    · trivial
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem OnlyStuck.asFloat (f : Mizu.FloatFormat) (v : Value) : OnlyStuck (asFloat f v) := by
  unfold Doir.asFloat; split
  · split
    · trivial
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem OnlyStuck.asPtr (v : Value) : OnlyStuck (asPtr v) := by
  unfold Doir.asPtr; split
  · trivial
  · exact ⟨_, rfl⟩

theorem OnlyStuck.ofCheck {α : Type} (c : Check α) : OnlyStuck (Exec.ofCheck c) := by
  unfold Exec.ofCheck; split
  · trivial
  · exact ⟨_, rfl⟩

/-- Discharge a goal `PureEffect memory x` or `OnlyStuck x` for a pure opcode's code. -/
macro "pure_effect" : tactic => `(tactic| repeat (first | exact PureEffect.ret _ _ | exact PureEffect.stuck _ _ | exact OnlyStuck.pure _ | exact OnlyStuck.stuck _ | exact OnlyStuck.mapM_getVal _ _ | exact OnlyStuck.asInt _ _ | exact OnlyStuck.asFloat _ _ | exact OnlyStuck.asPtr _ | exact OnlyStuck.ofCheck _ | apply PureEffect.bind | apply OnlyStuck.bind | intro _ | split))

/-- **[IR-Pure-Effect] A pure node has no effect but its result.**
Evaluating a node whose opcode is pure (`[IR-Pure]`) gives its value with the memory unchanged, no events, no allocation and no memory access, or is stuck; it never traps and is never undefined. -/
theorem evalInst_pure (context : Context) (functionIndex : FuncId) (environment : Std.HashMap VarId Value)
    (memory : Memory) (i : Inst) (h : i.operation.pure) :
    PureEffect memory (evalInst context functionIndex environment memory i) := by
  obtain ⟨operation, ty, arguments, immediates⟩ := i
  simp only at h
  cases operation <;> first | exact absurd h (by decide) | skip
  all_goals unfold evalInst; simp only [Opcode.takesState, Opcode.cls]; pure_effect

/-- A pure opcode is neither an atomic operation nor a fence, and takes no state. -/
theorem pure_not_synchronizing {operation : Opcode} (h : operation.pure) :
    (operation.cls == .atomic || operation == .fence) = false ∧ operation.takesState = false := by
  cases operation <;> first | exact absurd h (by decide) | decide

/-- **[IR-Pure-Effect] A pure node leaves the machine as it was.**
Run against the machine, a pure node never pauses and leaves the machine unchanged, whether it gives its values or is stuck. -/
theorem evalSimple_pure (context : Context) (functionIndex : FuncId) (i : Inst) (h : i.operation.pure) (s : Machine) :
    (∃ values, evalSimple context functionIndex i s = .done (.ok values) s) ∨
      (∃ reason, evalSimple context functionIndex i s = .done (.error (.stuck reason)) s) := by
  have effect := evalInst_pure context functionIndex s.environment s.memory i h
  obtain ⟨notSynchronizing, notState⟩ := pure_not_synchronizing h
  unfold evalSimple
  simp only [notSynchronizing, notState, Bool.false_eq_true, ↓reduceIte]
  cases result : evalInst context functionIndex s.environment s.memory i with
  | ok e =>
    rw [result] at effect
    obtain ⟨memory, events, alloca, access⟩ := effect
    left
    refine ⟨e.value.toList ++ [], ?_⟩
    simp [bind, Eval.bind, pure, get, getThe, MonadStateOf.get, liftExec, result, memory, events, alloca, access, modify, modifyGet, MonadStateOf.modifyGet]
  | error o =>
    rw [result] at effect
    obtain ⟨reason, rfl⟩ := effect
    right
    refine ⟨reason, ?_⟩
    simp [bind, Eval.bind, pure, get, getThe, MonadStateOf.get, liftExec, result, throw, throwThe, MonadExceptOf.throw]

/-- Two evaluations of a node give the same value, whatever they do to memory. -/
def SameValue (x y : Exec InstEffect) : Prop := x.map InstEffect.value = y.map InstEffect.value

theorem SameValue.bind {α : Type} {x : Exec α} {f g : α → Exec InstEffect}
    (hf : ∀ a, SameValue (f a) (g a)) : SameValue (x >>= f) (x >>= g) := by
  cases x with
  | ok a => exact hf a
  | error o => rfl

theorem SameValue.ret (v : Option Value) (memory memory' : Memory) :
    SameValue (pure { value := v, memory } : Exec InstEffect) (pure { value := v, memory := memory' }) := rfl

theorem SameValue.refl (x : Exec InstEffect) : SameValue x x := rfl

/-- **[IR-Pure-Address] A pure node reads memory only for addresses.**
Two memories that give every pointer the same address give a pure node the same value.
Every memory operation of `09_Semantics` keeps a block's base address, which `Memory.allocate` sets, so moving a pure node past stores, frees or later allocations does not change its value; that last step is by inspection, not proved here. -/
theorem evalInst_pure_address (context : Context) (functionIndex : FuncId) (environment : Std.HashMap VarId Value)
    (memory memory' : Memory) (sameAddresses : Pointer.address memory = Pointer.address memory')
    (i : Inst) (h : i.operation.pure) :
    SameValue (evalInst context functionIndex environment memory i) (evalInst context functionIndex environment memory' i) := by
  obtain ⟨operation, ty, arguments, immediates⟩ := i
  simp only at h
  cases operation <;> first | exact absurd h (by decide) | skip
  all_goals unfold evalInst; simp only [Opcode.takesState, Opcode.cls]; (try rw [sameAddresses])
  all_goals repeat (first | exact SameValue.refl _ | exact SameValue.ret _ _ _ | (apply SameValue.bind; intro _) | split)

end Doir
