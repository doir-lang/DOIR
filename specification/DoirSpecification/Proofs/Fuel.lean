import DoirSpecification.«09_Semantics»

/-!
# Fuel Only Bounds a Run

A run of the graph semantics (`[IR-Run]`) is a Lean function of its inputs, so it is deterministic by construction (`[H-Det-Run]`).
The one input that is not part of the program's meaning is `fuel`, which bounds three things at once: the steps all threads share, the nesting of regions and calls, and the scheduler's picks.
This file proves that it only cuts a run short: a run that ends in anything other than `outOfFuel` ends the same way, with the same events, under every larger budget (`[H-Fuel]`), as Mizu's `[MZ-Fuel]` does for Mizu code.

The proof is a simulation between the run with less fuel and the run with more.
Two machines are related when they differ only in the steps left, the second having at least as many (`Machine.Below`).
Two computations are related (`EvalBelow`) when, from related machines, either the first runs out of fuel, or both do the same thing: fail the same way, finish with related values, or pause with the same request and continue related.
Every computation that never reads the step count is related to itself; the `below` tactic proves it by taking the computation apart.
The loops bounded by the step count are related through `EvalBelow.forIn_range`: the shorter loop either ends as the longer one does, or runs off its end, which the code after it turns into `outOfFuel`.
An induction on the nesting fuel then relates regions, nodes and calls (`EvalBelow.evaluation`), and one on the scheduler's fuel relates the schedules (`schedule_below`).
-/

namespace Doir
open _root_.Mizu

/-- Machine `s'` is machine `s` with at least as many steps left. -/
def Machine.Below (s s' : Machine) : Prop := ∃ steps, s.steps ≤ steps ∧ s' = { s with steps }

theorem Machine.below_iff {s s' : Machine} :
    s.Below s' ↔ s.steps ≤ s'.steps ∧ { s with steps := 0 } = { s' with steps := 0 } := by
  constructor
  · intro ⟨n, le, h⟩; subst h; exact ⟨le, rfl⟩
  · intro ⟨le, h⟩
    refine ⟨s'.steps, le, ?_⟩
    cases s; cases s'; simp_all

theorem Machine.Below.refl (s : Machine) : s.Below s := ⟨s.steps, Nat.le_refl _, rfl⟩

/-- A predicate that holds of nothing. -/
def Never {α : Type} (_ : α) : Prop := False

/-- How far two threads got, from related machines: the first ran out of fuel, or stopped with a value `P` holds of, or both did the same, with results related by `R`. -/
inductive StepBelow {α : Type} (R : α → α → Prop) (P : α → Prop) : Step α → Step α → Prop
  | outOfFuel (s : Machine) (y : Step α) : StepBelow R P (.done (.error .outOfFuel) s) y
  | stop {a : α} (s : Machine) (y : Step α) : P a → StepBelow R P (.done (.ok a) s) y
  | error (e : Outcome) {s s' : Machine} : s.Below s' → StepBelow R P (.done (.error e) s) (.done (.error e) s')
  | ok {a a' : α} {s s' : Machine} : R a a' → s.Below s' → StepBelow R P (.done (.ok a) s) (.done (.ok a') s')
  | pause {s s' : Machine} (q : Request) {k k' : Option Value → Machine → Step α} : s.Below s' →
      (∀ v t t', t.Below t' → StepBelow R P (k v t) (k' v t')) → StepBelow R P (.pause s q k) (.pause s' q k')

/-- Two computations related from every pair of related machines. -/
structure EvalBelow {α : Type} (R : α → α → Prop) (P : α → Prop) (x x' : Eval α) : Prop where
  run : ∀ s s', s.Below s' → StepBelow R P (x s) (x' s')

/-- A computation that, from any machine, is related to anything: it runs out of fuel or stops. -/
structure Stops {β : Type} (S : β → β → Prop) (Q : β → Prop) (x : Eval β) : Prop where
  run : ∀ t y, StepBelow S Q (x t) y

theorem Stops.of_never {α β : Type} {S : β → β → Prop} {Q : β → Prop} {a : α} {x : Eval β} (h : Never a) :
    Stops S Q x := False.elim h

theorem Stops.outOfFuel {β : Type} {S : β → β → Prop} {Q : β → Prop} :
    Stops S Q (MonadExcept.throw .outOfFuel : Eval β) := ⟨fun _ _ => .outOfFuel _ _⟩

theorem StepBelow.bind {α β : Type} {R : α → α → Prop} {P : α → Prop} {S : β → β → Prop} {Q : β → Prop}
    {x x' : Step α} (h : StepBelow R P x x') {f f' : α → Machine → Step β}
    (hf : ∀ a a' t t', R a a' → t.Below t' → StepBelow S Q (f a t) (f' a' t'))
    (hstop : ∀ a, P a → ∀ t y, StepBelow S Q (f a t) y) :
    StepBelow S Q (x.bind fun r w => match r with | .ok a => f a w | .error e => .done (.error e) w)
      (x'.bind fun r w => match r with | .ok a => f' a w | .error e => .done (.error e) w) := by
  induction h with
  | outOfFuel s y => exact .outOfFuel _ _
  | stop s y ha => exact hstop _ ha _ _
  | error e hs => exact .error e hs
  | ok ha hs => exact hf _ _ _ _ ha hs
  | pause q hs _ induction => exact .pause q hs fun v t t' ht => induction v t t' ht

theorem EvalBelow.bind {α β : Type} {R : α → α → Prop} {P : α → Prop} {S : β → β → Prop} {Q : β → Prop}
    {x x' : Eval α} {f f' : α → Eval β} (hx : EvalBelow R P x x')
    (hf : ∀ a a', R a a' → EvalBelow S Q (f a) (f' a'))
    (hstop : ∀ a, P a → Stops S Q (f a)) :
    EvalBelow S Q (x >>= f) (x' >>= f') := by
  constructor
  intro s s' hs
  show StepBelow S Q (Eval.bind x f s) (Eval.bind x' f' s')
  have h := hx.run s s' hs
  unfold Eval.bind
  revert h; generalize x s = a; generalize x' s' = b; intro h
  cases h with
  | outOfFuel => exact .outOfFuel _ _
  | stop t y ha => exact (hstop _ ha).run _ _
  | error e ht => exact .error e ht
  | ok ha ht => exact (hf _ _ ha).run _ _ ht
  | pause q ht hk =>
    exact .pause q ht fun v t t' htt =>
      StepBelow.bind (hk v t t' htt) (fun a a' w w' ha hw => (hf a a' ha).run w w' hw) fun a ha => (hstop a ha).run

theorem EvalBelow.pure {α : Type} {R : α → α → Prop} {P : α → Prop} {a a' : α} (h : R a a') :
    EvalBelow R P (pure a) (pure a') := ⟨fun _ _ hs => .ok h hs⟩

theorem EvalBelow.throw {α : Type} {R : α → α → Prop} {P : α → Prop} (e : Outcome) :
    EvalBelow R P (MonadExcept.throw e : Eval α) (MonadExcept.throw e) := ⟨fun _ _ hs => .error e hs⟩

theorem EvalBelow.outOfFuel {α : Type} {R : α → α → Prop} {P : α → Prop} (y : Eval α) :
    EvalBelow R P (MonadExcept.throw .outOfFuel : Eval α) y := ⟨fun _ _ _ => .outOfFuel _ _⟩

theorem EvalBelow.get : EvalBelow Machine.Below Never (get : Eval Machine) get := ⟨fun _ _ hs => .ok hs hs⟩

theorem EvalBelow.set {s s' : Machine} (h : s.Below s') : EvalBelow Eq Never (set s : Eval PUnit) (set s') :=
  ⟨fun _ _ _ => .ok rfl h⟩

theorem EvalBelow.modify {f f' : Machine → Machine} (h : ∀ s s', s.Below s' → (f s).Below (f' s')) :
    EvalBelow Eq Never (modify f : Eval PUnit) (modify f') := ⟨fun _ _ hs => .ok rfl (h _ _ hs)⟩

theorem EvalBelow.request (q : Request) : EvalBelow Eq Never (request q) (request q) :=
  ⟨fun _ _ hs => .pause q hs fun _ _ _ ht => .ok rfl ht⟩

theorem EvalBelow.liftExec {α : Type} (x : Exec α) : EvalBelow Eq Never (liftExec x) (liftExec x) := by
  cases x with
  | ok a => exact EvalBelow.pure rfl
  | error e => exact EvalBelow.throw e

theorem EvalBelow.tick : EvalBelow Eq Never tick tick := by
  unfold Doir.tick
  refine EvalBelow.bind EvalBelow.get (fun a a' ha => ?_) fun _ h => Stops.of_never h
  obtain ⟨n, le, rfl⟩ := ha
  by_cases zero : a.steps = 0
  · simp only [zero, beq_self_eq_true, ↓reduceIte]
    exact EvalBelow.outOfFuel _
  · have : (n == 0) = false := by simp; omega
    simp only [this, beq_iff_eq, zero, ↓reduceIte, Bool.false_eq_true]
    exact EvalBelow.set ⟨n - 1, by simp only; omega, rfl⟩

theorem EvalBelow.modify_of {f : Machine → Machine} (keeps : ∀ s, (f s).steps = s.steps)
    (commutes : ∀ s n, f { s with steps := n } = { f s with steps := n }) :
    EvalBelow Eq Never (_root_.modify f : Eval PUnit) (_root_.modify f) :=
  EvalBelow.modify fun s s' ⟨n, le, h⟩ => ⟨n, by rw [keeps]; exact le, by subst h; rw [commutes]⟩

theorem EvalBelow.forIn_list {α β : Type} (l : List α) (init : β) {f f' : α → β → Eval (ForInStep β)}
    (h : ∀ a b, EvalBelow Eq Never (f a b) (f' a b)) : EvalBelow Eq Never (forIn l init f) (forIn l init f') := by
  induction l generalizing init with
  | nil => exact EvalBelow.pure rfl
  | cons a l induction =>
    simp only [List.forIn_cons]
    refine EvalBelow.bind (h a init) (fun x x' same => ?_) fun _ h => Stops.of_never h
    subst same
    cases x with
    | done b => exact EvalBelow.pure rfl
    | yield b => exact induction b

theorem EvalBelow.discard {α : Type} {x x' : Eval α} (h : EvalBelow Eq Never x x') :
    EvalBelow Eq Never (discard x) (discard x') :=
  EvalBelow.bind (f := fun _ => Pure.pure PUnit.unit) (f' := fun _ => Pure.pure PUnit.unit) h (fun _ _ _ => EvalBelow.pure rfl) fun _ h => Stops.of_never h

/-- A loop step that is the same in both runs and, when the loop goes on, has not returned. -/
def LoopStep {γ δ : Type} (x x' : ForInStep (Option γ × δ)) : Prop := x = x' ∧ ∀ b, x = .yield b → b.1 = none

/-- A loop state that has not returned. -/
def Unreturned {γ δ : Type} (b : Option γ × δ) : Prop := b.1 = none

theorem EvalBelow.forIn_prefix {α γ δ : Type} (l l' : List α) (hl : l.length ≤ l'.length) (init : Option γ × δ)
    (hinit : init.1 = none) {f f' : α → Option γ × δ → Eval (ForInStep (Option γ × δ))}
    (h : ∀ a a' b, EvalBelow LoopStep Never (f a b) (f' a' b)) :
    EvalBelow Eq Unreturned (forIn l init f) (forIn l' init f') := by
  induction l generalizing l' init with
  | nil => exact ⟨fun s s' _ => .stop _ _ hinit⟩
  | cons a l induction =>
    cases l' with
    | nil => simp at hl
    | cons a' l' =>
      simp only [List.forIn_cons]
      refine EvalBelow.bind (h a a' init) (fun x x' ⟨same, yields⟩ => ?_) fun _ h => Stops.of_never h
      subst same
      cases x with
      | done b => exact EvalBelow.pure rfl
      | yield b => exact induction l' (by simp at hl; omega) b (yields b rfl)

/-- A loop over `[0:a]` is related to the same loop over `[0:b]` with `b ≥ a`, until the first runs off its end without returning. -/
theorem EvalBelow.forIn_range {γ δ : Type} {a b : Nat} (le : a ≤ b) (init : Option γ × δ) (hinit : init.1 = none)
    {f f' : Nat → Option γ × δ → Eval (ForInStep (Option γ × δ))}
    (h : ∀ i i' x, EvalBelow LoopStep Never (f i x) (f' i' x)) :
    EvalBelow Eq Unreturned (forIn [:a] init f) (forIn [:b] init f') := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact EvalBelow.forIn_prefix _ _ (by simp [Std.Legacy.Range.size]; omega) init hinit h

/-- A lemma relating a named computation to itself, added to as they are proved. -/
syntax "below_leaf" : tactic

/-- Relate a computation that never reads the step count to itself. -/
macro "below" : tactic => `(tactic| repeat' ((try dsimp only); first
  | exact EvalBelow.outOfFuel _
  | exact EvalBelow.outOfFuel (P := Never) _
  | exact EvalBelow.outOfFuel (R := Eq) (P := Never) _
  | exact EvalBelow.tick
  | exact EvalBelow.request _
  | exact EvalBelow.liftExec _
  | exact EvalBelow.get
  | exact EvalBelow.throw _
  | exact EvalBelow.throw (P := Never) _
  | exact EvalBelow.throw (R := Eq) (P := Never) _
  | exact EvalBelow.pure rfl
  | exact EvalBelow.pure (P := Never) rfl
  | exact EvalBelow.pure (R := Eq) (P := Never) rfl
  | (apply EvalBelow.pure; exact ⟨rfl, by simp⟩)
  | (intro a h; simp only [Unreturned] at h; simp only [h]; exact Stops.outOfFuel)
  | (intro a h; exact Stops.of_never h)
  | (rw [Std.Legacy.Range.forIn_eq_forIn_range']; apply EvalBelow.forIn_list; intro a b)
  | (apply EvalBelow.forIn_list; intro a b)
  | apply EvalBelow.discard
  | (apply EvalBelow.set; rw [Machine.below_iff]; (try simp only [Machine.record, releaseInto]);
      repeat' (first | (simp_all; done) | split | simp_all))
  | below_leaf
  | (apply EvalBelow.modify_of <;> intro s <;> cases s <;> (try intro n) <;> (try simp only [Machine.record, releaseInto]) <;> (repeat' split) <;> first | rfl | simp_all)
  | (refine EvalBelow.bind (P := Unreturned) (EvalBelow.forIn_range (by omega) _ (by rfl) fun _ _ _ => ?_) ?_ ?_)
  | (apply EvalBelow.bind (P := Never))
  | (intro a a' h; first | subst h | (obtain ⟨n, le, h⟩ := h; subst h; dsimp only))
  | split
  | apply_assumption))

theorem EvalBelow.bindAll (vars : List VarId) (values : List Value) : EvalBelow Eq Never (bindAll vars values) (bindAll vars values) := by
  unfold Doir.bindAll; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.bindAll _ _)

theorem EvalBelow.lookupAll (vars : List VarId) : EvalBelow Eq Never (lookupAll vars) (lookupAll vars) := by
  unfold Doir.lookupAll; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.lookupAll _)

theorem EvalBelow.synchronizeAtomic (operation : Opcode) (ordering : MemoryModel.Ordering) (address : Int) (wrote : Bool) :
    EvalBelow Eq Never (synchronizeAtomic operation ordering address wrote) (synchronizeAtomic operation ordering address wrote) := by
  unfold Doir.synchronizeAtomic; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.synchronizeAtomic _ _ _ _)

theorem EvalBelow.synchronizeFence (ordering : MemoryModel.Ordering) :
    EvalBelow Eq Never (synchronizeFence ordering) (synchronizeFence ordering) := by
  unfold Doir.synchronizeFence; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.synchronizeFence _)

theorem EvalBelow.synchronizeWithHost : EvalBelow Eq Never synchronizeWithHost synchronizeWithHost := by
  unfold Doir.synchronizeWithHost; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.synchronizeWithHost)

theorem EvalBelow.threadEntry (context : Context) (p : Pointer) :
    EvalBelow Eq Never (threadEntry context p) (threadEntry context p) := by
  unfold Doir.threadEntry; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.threadEntry _ _)

theorem EvalBelow.indirectCallee (context : Context) (functionIndex : FuncId) (p : Pointer) (argVars : List VarId) (resultTy : Ty) :
    EvalBelow Eq Never (indirectCallee context functionIndex p argVars resultTy) (indirectCallee context functionIndex p argVars resultTy) := by
  unfold Doir.indirectCallee; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.indirectCallee _ _ _ _ _)

theorem EvalBelow.recordAccess (p : Pointer) (bytes : Nat) (write atomic : Bool) :
    EvalBelow Eq Never (recordAccess p bytes write atomic) (recordAccess p bytes write atomic) := by
  unfold Doir.recordAccess
  dsimp only
  refine EvalBelow.bind (R := fun x x' => x.1.Below x'.1 ∧ x.2 = x'.2) (P := Never) ?_ ?_ fun _ h => Stops.of_never h
  · constructor
    intro s s' ⟨n, le, h⟩
    subst h
    exact .ok ⟨⟨n, le, rfl⟩, rfl⟩ ⟨n, le, rfl⟩
  · intro ⟨a, history⟩ ⟨a', history'⟩ ⟨⟨n, le, h⟩, same⟩
    subst h same
    dsimp only
    below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.recordAccess _ _ _ _)

theorem EvalBelow.evalSimple (context : Context) (functionIndex : FuncId) (i : Inst) :
    EvalBelow Eq Never (evalSimple context functionIndex i) (evalSimple context functionIndex i) := by
  unfold Doir.evalSimple; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.evalSimple _ _ _)

theorem EvalBelow.threadCall (context : Context) (name : String) (arguments : List Value) :
    EvalBelow Eq Never (threadCall context name arguments) (threadCall context name arguments) := by
  unfold Doir.threadCall; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.threadCall _ _ _)

theorem EvalBelow.recordFree (name : String) (arguments : List Value) :
    EvalBelow Eq Never (recordFree name arguments) (recordFree name arguments) := by
  unfold Doir.recordFree; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.recordFree _ _)

theorem EvalBelow.callPrototype (context : Context) (function : Function) (xs : List Value) :
    EvalBelow Eq Never (callPrototype context function xs) (callPrototype context function xs) := by
  unfold Doir.callPrototype; below

macro_rules | `(tactic| below_leaf) => `(tactic| exact EvalBelow.callPrototype _ _ _)

/-- Regions, nodes and calls with less nesting fuel are related to the same with more. -/
theorem EvalBelow.evaluation (context : Context) (fuel : Nat) : ∀ more, fuel ≤ more →
    (∀ functionIndex region values, EvalBelow Eq Never (evalRegion context functionIndex fuel region values)
      (evalRegion context functionIndex more region values)) ∧
    (∀ functionIndex node, EvalBelow Eq Never (evalNode context functionIndex fuel node)
      (evalNode context functionIndex more node)) ∧
    (∀ f arguments, EvalBelow Eq Never (callFunction context fuel f arguments) (callFunction context more f arguments)) := by
  induction fuel with
  | zero =>
    intro more _
    refine ⟨fun _ _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
    · rw [evalRegion.eq_1]; exact EvalBelow.outOfFuel _
    · rw [evalNode.eq_1]; exact EvalBelow.outOfFuel _
    · rw [callFunction.eq_1]; exact EvalBelow.outOfFuel _
  | succ fuel induction =>
    intro more le
    obtain ⟨more, rfl⟩ : ∃ k, more = k + 1 := ⟨more - 1, by omega⟩
    obtain ⟨hRegion, hNode, hCall⟩ := induction more (by omega)
    refine ⟨fun functionIndex region values => ?_, fun functionIndex node => ?_, fun f arguments => ?_⟩
    · cases region
      rw [evalRegion.eq_2, evalRegion.eq_2]
      below
    · rw [evalNode.eq_def, evalNode.eq_def]
      below
    · rw [callFunction.eq_2, callFunction.eq_2]
      below

/-- A resume that, from a machine with at least as many steps, behaves the same unless the first runs out of fuel. -/
def ResumeBelow (r r' : Resume) : Prop := ∀ v t t', t.Below t' → StepBelow Eq Never (r v t) (r' v t')

/-- The resumes of the threads of two runs, related one by one. -/
structure ResumesBelow (rs rs' : Array Resume) : Prop where
  size : rs'.size = rs.size
  get : ∀ j : Nat, ResumeBelow rs[j]! rs'[j]!

theorem ResumeBelow.default : ResumeBelow default default := fun _ _ _ _ => .outOfFuel _ _

theorem ResumesBelow.get? {rs rs' : Array Resume} (h : ResumesBelow rs rs') (j : Nat) :
    match rs[j]?, rs'[j]? with
    | some r, some r' => ResumeBelow r r'
    | none, none => True
    | _, _ => False := by
  have hj := h.get j
  simp only [getElem!_def] at hj
  by_cases lt : j < rs.size
  · have lt' : j < rs'.size := h.size ▸ lt
    simp only [Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem lt'] at hj ⊢
    exact hj
  · have le : rs.size ≤ j := by omega
    have le' : rs'.size ≤ j := by rw [h.size]; exact le
    simp only [Array.getElem?_eq_none le, Array.getElem?_eq_none le']

theorem ResumesBelow.of_get? {rs rs' : Array Resume}
    (h : ∀ j : Nat, match rs[j]?, rs'[j]? with
      | some r, some r' => ResumeBelow r r'
      | none, none => True
      | _, _ => False) : ResumesBelow rs rs' := by
  constructor
  · apply Nat.le_antisymm
    · apply Nat.le_of_not_lt; intro lt
      have := h rs.size
      simp only [Array.getElem?_eq_none (Nat.le_refl _), Array.getElem?_eq_getElem lt] at this
    · apply Nat.le_of_not_lt; intro lt
      have := h rs'.size
      simp only [Array.getElem?_eq_none (Nat.le_refl _), Array.getElem?_eq_getElem lt] at this
  · intro j
    have := h j
    simp only [getElem!_def]
    split at this <;> rename_i heq heq'
    · simp only [heq, heq']; exact this
    · simp only [heq, heq']; exact ResumeBelow.default
    · exact this.elim

theorem ResumesBelow.set! {rs rs' : Array Resume} (h : ResumesBelow rs rs') (t : Nat) {r r' : Resume}
    (hr : ResumeBelow r r') : ResumesBelow (rs.set! t r) (rs'.set! t r') := by
  apply ResumesBelow.of_get?
  intro j
  have hj := h.get? j
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, h.size]
  by_cases same : t = j
  · subst same
    by_cases lt : t < rs.size
    · simp only [lt, ↓reduceIte]; exact hr
    · simp only [lt, ↓reduceIte]
  · simp only [same, ↓reduceIte]; exact hj

theorem ResumesBelow.push {rs rs' : Array Resume} (h : ResumesBelow rs rs') {r r' : Resume}
    (hr : ResumeBelow r r') : ResumesBelow (rs.push r) (rs'.push r') := by
  apply ResumesBelow.of_get?
  intro j
  have hj := h.get? j
  simp only [Array.getElem?_push, h.size]
  by_cases same : j = rs.size
  · simp only [same, ↓reduceIte]; exact hr
  · simp only [same, ↓reduceIte]; exact hj

theorem Machine.Below.record {s s' : Machine} (h : s.Below s') (kind : MemoryModel.Kind) (location : Nat)
    (ordering : MemoryModel.Ordering) (thread : Nat) :
    (s.record kind location ordering thread).Below (s'.record kind location ordering thread) := by
  obtain ⟨n, le, rfl⟩ := h
  rw [Machine.below_iff]
  unfold Machine.record
  dsimp only
  repeat' (first | (simp_all; done) | split | simp_all)

theorem Machine.Below.foldl_record {s s' : Machine} (h : s.Below s') (kind : MemoryModel.Kind) (location : Nat)
    (ordering : MemoryModel.Ordering) (threads : List Nat) :
    (threads.foldl (fun s j => s.record kind location ordering j) s).Below
      (threads.foldl (fun s j => s.record kind location ordering j) s') := by
  induction threads generalizing s s' with
  | nil => exact h
  | cons j threads induction => exact induction (h.record kind location ordering j)

/-- A scheduler result below another: unless the first ran out of fuel, the outcomes agree and the machines differ only in steps left. -/
def ScheduleBelow (small big : Outcome × Machine) : Prop :=
  small.1 ≠ .outOfFuel → big.1 = small.1 ∧ small.2.Below big.2

theorem ScheduleBelow.same (o : Outcome) {s s' : Machine} (h : s.Below s') : ScheduleBelow (o, s) (o, s') :=
  fun _ => ⟨rfl, h⟩

/-- What two related steps can be, when the first never stops early. -/
theorem StepBelow.inversion {α : Type} {x y : Step α} (h : StepBelow Eq Never x y) :
    (∃ s, x = .done (.error .outOfFuel) s) ∨
    (∃ e s s', x = .done (.error e) s ∧ y = .done (.error e) s' ∧ s.Below s') ∨
    (∃ a s s', x = .done (.ok a) s ∧ y = .done (.ok a) s' ∧ s.Below s') ∨
    (∃ s s' q k k', x = .pause s q k ∧ y = .pause s' q k' ∧ s.Below s' ∧
      ∀ v t t', t.Below t' → StepBelow Eq Never (k v t) (k' v t')) := by
  cases h with
  | outOfFuel s y => exact .inl ⟨s, rfl⟩
  | stop s y never => exact never.elim
  | error e hs => exact .inr (.inl ⟨e, _, _, rfl, rfl, hs⟩)
  | ok same hs => subst same; exact .inr (.inr (.inl ⟨_, _, _, rfl, rfl, hs⟩))
  | pause q hs hk => exact .inr (.inr (.inr ⟨_, _, q, _, _, rfl, rfl, hs, hk⟩))

/-- The scheduler with less fuel, related resumes and a related machine is below the scheduler with more. -/
theorem schedule_below {callEntry callEntry' : FuncId → List Value → Eval (Option Value)}
    (entries : ∀ f xs, EvalBelow Eq Never (callEntry f xs) (callEntry' f xs)) (choose : Schedule) (fuel : Nat) :
    ∀ more picks ticket threads resumes resumes' s s', fuel ≤ more → ResumesBelow resumes resumes' → s.Below s' →
      ScheduleBelow (schedule callEntry choose fuel picks ticket threads resumes s)
        (schedule callEntry' choose more picks ticket threads resumes' s') := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ ended; exact absurd rfl ended
  | succ fuel induction =>
    intro more picks ticket threads resumes resumes' s s' le hresumes hs
    obtain ⟨more, rfl⟩ : ∃ k, more = k + 1 := ⟨more - 1, by omega⟩
    obtain ⟨n, hn, rfl⟩ := hs
    rw [schedule.eq_2, schedule.eq_2]
    dsimp only
    split
    · exact ScheduleBelow.same _ ⟨n, hn, rfl⟩
    split
    · exact ScheduleBelow.same _ ⟨n, hn, rfl⟩
    rename_i notFinished notEmpty
    generalize hx : (resumes[(_ : Nat)]! : Resume) _ _ = x
    generalize hy : (resumes'[(_ : Nat)]! : Resume) _ _ = y
    have hstep : StepBelow Eq Never x y := by rw [← hx, ← hy]; exact hresumes.get _ _ _ _ ⟨n, hn, rfl⟩
    clear hx hy
    rcases hstep.inversion with ⟨s₂, rfl⟩ | ⟨e, s₂, s₂', rfl, rfl, hs₂⟩ | ⟨r, s₂, s₂', rfl, rfl, hs₂⟩ |
      ⟨s₂, s₂', q, k, k', rfl, rfl, hs₂, hk⟩
    · intro ended; exact absurd rfl ended
    · exact ScheduleBelow.same e hs₂
    all_goals obtain ⟨n₂, hn₂, rfl⟩ := hs₂
    all_goals dsimp only
    all_goals repeat' (first
      | exact ScheduleBelow.same _ ⟨n₂, hn₂, rfl⟩
      | (apply induction <;> first
          | omega
          | exact hresumes
          | exact ResumesBelow.set! hresumes _ hk
          | exact ResumesBelow.push (ResumesBelow.set! hresumes _ hk) fun _ t t' ht => (entries _ _).run t t' ht
          | exact Machine.Below.foldl_record ⟨n₂, hn₂, rfl⟩ _ _ _ _
          | exact (Machine.Below.record ⟨n₂, hn₂, rfl⟩ _ _ _ _).record _ _ _ _
          | exact ⟨n₂, hn₂, rfl⟩
          | (rw [Machine.below_iff]; simp only [Machine.record]; repeat' (first | (simp_all; done) | split | simp_all)))
      | split)

theorem ResumesBelow.single {r r' : Resume} (h : ResumeBelow r r') : ResumesBelow #[r] #[r'] :=
  ResumesBelow.push (rs := #[]) (rs' := #[]) (ResumesBelow.of_get? fun j => by simp) h

/-- **[H-Fuel] Fuel only bounds a run.**
If a run given `fuel` steps ends in anything other than running out of fuel, then given any `more ≥ fuel` steps it ends exactly the same way, with the same events.
So an outcome that is not `outOfFuel` is the program's, not its budget's. -/
theorem run_fuel (m : Module) (f : FuncId) (arguments : List Value) {fuel more : Nat} (enough : fuel ≤ more)
    (host : Host) (schedule : Schedule)
    (ended : (run m f arguments fuel host schedule).1 ≠ .outOfFuel) :
    run m f arguments more host schedule = run m f arguments fuel host schedule := by
  unfold run at ended ⊢
  split
  · rfl
  rename_i memory initial
  rw [initial] at ended
  simp only [runThreads, runThreadsRecording, Bool.false_eq_true, ↓reduceIte] at ended ⊢
  have evaluation := EvalBelow.evaluation { m, varTys := (m.functions.map (functionVarTys m)).toArray, host } fuel more enough
  have below := schedule_below (fun g xs => evaluation.2.2 g xs) schedule (2 * fuel + threadCapacity + 2)
    (2 * more + threadCapacity + 2) 0 0 #[{ state := .ready none, clock := #[1] }] _ _
    { memory, events := #[], steps := fuel, environment := {}, allocas := [], recording := none }
    { memory, events := #[], steps := more, environment := {}, allocas := [], recording := none } (by omega)
    (ResumesBelow.single fun _ t t' ht => (evaluation.2.2 f arguments).run t t' ht) ⟨more, enough, rfl⟩
  revert ended below
  generalize Doir.schedule _ _ (2 * fuel + threadCapacity + 2) _ _ _ _ _ = small
  generalize Doir.schedule _ _ (2 * more + threadCapacity + 2) _ _ _ _ _ = big
  intro ended below
  obtain ⟨o, s⟩ := small
  obtain ⟨o', s'⟩ := big
  obtain ⟨same, ⟨_, _, h⟩⟩ := below ended
  simp only at same h ⊢
  rw [same, h]

/-- **[H-Det-Run] A run is a function of its inputs.**
The same module, entry, arguments, fuel, host and schedule give the same outcome and events: the run is a Lean function, so this is `rfl`.
It is here to record that nothing else, such as a clock or a random source, reaches a run; the nondeterminism of real threads is the `schedule` argument. -/
theorem run_deterministic (m : Module) (f : FuncId) (arguments : List Value) (fuel : Nat)
    (host : Host) (schedule : Schedule) :
    run m f arguments fuel host schedule = run m f arguments fuel host schedule :=
  rfl

end Doir
