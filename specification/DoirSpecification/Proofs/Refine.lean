import DoirSpecification.«09_Semantics»

/-!
# Refinement Composes

`refines` (`[Refine]`) is how every engine is checked against the semantics, and the Mizu lockstep (`[MZ-Refine]`) chains it: graph, machine tier, virtual code, slot code.
This file proves what that chaining relies on: refinement is reflexive and, among runs that did not run out of fuel or overflow their stacks, transitive (`[Refine-Order]`), and `identicalRuns` is equality, so a run identical to one that refines the semantics refines it too (`[MZ-RefineChain]`).

It is not transitive in general, and the counterexamples below say why: a run that ran out of fuel or overflowed its stack (`[H-Stack]`) tells only what it did so far, so a chain through one loses what the next link needs.
-/

namespace Doir
open _root_.Mizu

theorem floatAgrees_same (f : FloatFormat) (a b : BitVec f.width) :
    valueAgrees (.float f a) (.float f b) = (a.toNat == b.toNat || (f.isNaN a && f.isNaN b)) := by
  cases f <;> simp [valueAgrees]

theorem floatAgrees_differ (f f' : FloatFormat) (a : BitVec f.width) (b : BitVec f'.width) (differ : f ≠ f') :
    valueAgrees (.float f a) (.float f' b) = false := by
  simp [valueAgrees, differ]

mutual
theorem valueAgrees_refl : ∀ v : Value, valueAgrees v v = true
  | .int _ _ => by simp [valueAgrees]
  | .float f a => by rw [floatAgrees_same]; simp
  | .ptr _ => by simp [valueAgrees]
  | .agg fs => by simp [valueAgrees, fieldsAgree_refl fs]
  | .state => rfl
theorem fieldsAgree_refl : ∀ fs : List Value, valueAgrees.fieldsAgree fs fs = true
  | [] => rfl
  | f :: fs => by simp [valueAgrees.fieldsAgree, valueAgrees_refl f, fieldsAgree_refl fs]
end

mutual
theorem valueAgrees_symm : ∀ v w : Value, valueAgrees v w = true → valueAgrees w v = true
  | .int _ _, .int _ _, h => by simp [valueAgrees] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩
  | .int _ _, .float _ _, h | .int _ _, .ptr _, h | .int _ _, .agg _, h | .int _ _, .state, h => by
    simp [valueAgrees] at h
  | .float f a, .float f' b, h => by
    by_cases same : f = f'
    · subst same
      rw [floatAgrees_same] at h ⊢
      simp at h ⊢
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h.2, h.1⟩
    · rw [floatAgrees_differ _ _ _ _ same] at h; contradiction
  | .float _ _, .int _ _, h | .float _ _, .ptr _, h | .float _ _, .agg _, h | .float _ _, .state, h => by
    simp [valueAgrees] at h
  | .ptr _, .ptr _, h => by simp [valueAgrees] at h ⊢; exact h.symm
  | .ptr _, .int _ _, h | .ptr _, .float _ _, h | .ptr _, .agg _, h | .ptr _, .state, h => by
    simp [valueAgrees] at h
  | .agg xs, .agg ys, h => by
    simp only [valueAgrees, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨h.1.symm, fieldsAgree_symm xs ys h.2⟩
  | .agg _, .int _ _, h | .agg _, .float _ _, h | .agg _, .ptr _, h | .agg _, .state, h => by
    simp [valueAgrees] at h
  | .state, .state, _ => rfl
  | .state, .int _ _, h | .state, .float _ _, h | .state, .ptr _, h | .state, .agg _, h => by
    simp [valueAgrees] at h
theorem fieldsAgree_symm : ∀ xs ys : List Value,
    valueAgrees.fieldsAgree xs ys = true → valueAgrees.fieldsAgree ys xs = true
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [valueAgrees.fieldsAgree, Bool.and_eq_true] at h ⊢
    exact ⟨valueAgrees_symm x y h.1, fieldsAgree_symm xs ys h.2⟩
end

/-- Bits agreement modulo NaN payload is transitive, whatever the NaN test. -/
theorem bitsAgree_trans {n : Nat} {nan : BitVec n → Bool} {a b c : BitVec n}
    (h : a.toNat = b.toNat ∨ nan a = true ∧ nan b = true)
    (h' : b.toNat = c.toNat ∨ nan b = true ∧ nan c = true) :
    a.toNat = c.toNat ∨ nan a = true ∧ nan c = true := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · have : a = b := BitVec.eq_of_toNat_eq h
    subst this; exact Or.inr h'
  · have : b = c := BitVec.eq_of_toNat_eq h'
    subst this; exact Or.inr h
  · exact Or.inr ⟨h.1, h'.2⟩

mutual
theorem valueAgrees_trans : ∀ u v w : Value,
    valueAgrees u v = true → valueAgrees v w = true → valueAgrees u w = true
  | u, v, w, h, h' => by
    cases u <;> cases v <;> (try simp [valueAgrees] at h) <;> cases w <;> (try simp [valueAgrees] at h')
    case int.int.int =>
      simp [valueAgrees] at h h' ⊢; exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩
    case float.float.float f _ f' _ f'' _ =>
      cases f <;> cases f' <;> cases f'' <;> simp [valueAgrees] at h h' ⊢ <;> exact bitsAgree_trans h h'
    case ptr.ptr.ptr => simp [valueAgrees] at h h' ⊢; exact h.trans h'
    case agg.agg.agg xs ys zs =>
      simp only [valueAgrees, Bool.and_eq_true, beq_iff_eq] at h h' ⊢
      exact ⟨h.1.trans h'.1, fieldsAgree_trans xs ys zs h.1 h.2 h'.2⟩
    case state.state.state => rfl
theorem fieldsAgree_trans : ∀ xs ys zs : List Value, xs.length = ys.length →
    valueAgrees.fieldsAgree xs ys = true → valueAgrees.fieldsAgree ys zs = true →
    valueAgrees.fieldsAgree xs zs = true
  | [], _, _, _, _, _ => by cases ‹List Value› <;> rfl
  | _ :: _, _, [], _, _, _ => rfl
  | _ :: _, [], _ :: _, length, _, _ => by simp at length
  | x :: xs, y :: ys, z :: zs, length, h, h' => by
    simp only [valueAgrees.fieldsAgree, Bool.and_eq_true] at h h' ⊢
    exact ⟨valueAgrees_trans x y z h.1 h'.1,
      fieldsAgree_trans xs ys zs (by simpa using length) h.2 h'.2⟩
end

/-- Two lists agree element by element under `agrees`, as `eventsAgree` and an extern call's arguments are compared. -/
def listAgrees {α : Type} (agrees : α → α → Bool) (xs ys : List α) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (x, y) => agrees x y

section
variable {α : Type} {agrees : α → α → Bool}

@[simp] theorem listAgrees_nil_nil : listAgrees agrees [] [] = true := rfl

@[simp] theorem listAgrees_nil_cons (y : α) (ys : List α) : listAgrees agrees [] (y :: ys) = false := by
  simp [listAgrees]

@[simp] theorem listAgrees_cons_nil (x : α) (xs : List α) : listAgrees agrees (x :: xs) [] = false := by
  simp [listAgrees]

@[simp] theorem listAgrees_cons_cons (x y : α) (xs ys : List α) :
    listAgrees agrees (x :: xs) (y :: ys) = (agrees x y && listAgrees agrees xs ys) := by
  simp only [listAgrees, List.length_cons, List.zip_cons_cons, List.all_cons]
  cases agrees x y <;> simp

theorem listAgrees_refl (refl : ∀ x, agrees x x = true) : ∀ xs : List α, listAgrees agrees xs xs = true
  | [] => rfl
  | x :: xs => by simp [refl x, listAgrees_refl refl xs]

theorem listAgrees_symm (symm : ∀ x y, agrees x y = true → agrees y x = true) :
    ∀ xs ys : List α, listAgrees agrees xs ys = true → listAgrees agrees ys xs = true
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [listAgrees_cons_cons, Bool.and_eq_true] at h ⊢
    exact ⟨symm x y h.1, listAgrees_symm symm xs ys h.2⟩

theorem listAgrees_trans (trans : ∀ x y z, agrees x y = true → agrees y z = true → agrees x z = true) :
    ∀ xs ys zs : List α, listAgrees agrees xs ys = true → listAgrees agrees ys zs = true →
      listAgrees agrees xs zs = true
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, z :: zs, h, h' => by
    simp only [listAgrees_cons_cons, Bool.and_eq_true] at h h' ⊢
    exact ⟨trans x y z h.1 h'.1, listAgrees_trans trans xs ys zs h.2 h'.2⟩
end

theorem fieldsAgree_iff (xs ys : List Value) :
    (xs.length == ys.length && (xs.zip ys).all fun (x, y) => valueAgrees x y) = listAgrees valueAgrees xs ys :=
  rfl

/-- Whether two optional results agree, as an extern call's are compared. -/
def optionAgrees : Option Value → Option Value → Bool
  | some x, some y => valueAgrees x y
  | none, none => true
  | _, _ => false

theorem eventAgrees_extern (n n' : String) (a a' : List Value) (r r' : Option Value) :
    eventAgrees (.extern n a r) (.extern n' a' r') =
      (n == n' && listAgrees valueAgrees a a' && optionAgrees r r') := by
  simp only [eventAgrees, listAgrees, optionAgrees, Bool.and_assoc]
  cases r <;> cases r' <;> rfl

theorem optionAgrees_refl : ∀ r, optionAgrees r r = true
  | none => rfl
  | some v => valueAgrees_refl v

theorem optionAgrees_symm : ∀ r r', optionAgrees r r' = true → optionAgrees r' r = true
  | none, none, _ => rfl
  | some v, some w, h => valueAgrees_symm v w h
  | none, some _, h | some _, none, h => by simp [optionAgrees] at h

theorem optionAgrees_trans : ∀ r r' r'', optionAgrees r r' = true → optionAgrees r' r'' = true →
    optionAgrees r r'' = true
  | none, none, none, _, _ => rfl
  | some u, some v, some w, h, h' => valueAgrees_trans u v w h h'
  | none, some _, _, h, _ | some _, none, _, h, _ => by simp [optionAgrees] at h
  | _, none, some _, _, h | _, some _, none, _, h => by simp [optionAgrees] at h

theorem eventAgrees_refl : ∀ e : Event, eventAgrees e e = true
  | .extern n a r => by
    simp [eventAgrees_extern, listAgrees_refl valueAgrees_refl a, optionAgrees_refl r]
  | .volatileLoad _ v | .volatileStore _ v => valueAgrees_refl v

theorem eventAgrees_symm : ∀ e e' : Event, eventAgrees e e' = true → eventAgrees e' e = true
  | .extern n a r, .extern n' a' r', h => by
    rw [eventAgrees_extern] at h ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨h.1.1.symm, listAgrees_symm valueAgrees_symm _ _ h.1.2⟩, optionAgrees_symm _ _ h.2⟩
  | .volatileLoad _ v, .volatileLoad _ v', h | .volatileStore _ v, .volatileStore _ v', h =>
    valueAgrees_symm v v' h
  | .extern .., .volatileLoad .., h | .extern .., .volatileStore .., h
  | .volatileLoad .., .extern .., h | .volatileLoad .., .volatileStore .., h
  | .volatileStore .., .extern .., h | .volatileStore .., .volatileLoad .., h => by
    simp [eventAgrees] at h

theorem eventAgrees_trans_extern {n n' n'' : String} {a a' a'' : List Value} {r r' r'' : Option Value}
    (h : eventAgrees (.extern n a r) (.extern n' a' r') = true)
    (h' : eventAgrees (.extern n' a' r') (.extern n'' a'' r'') = true) :
    eventAgrees (.extern n a r) (.extern n'' a'' r'') = true := by
  rw [eventAgrees_extern] at h h' ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h h' ⊢
  exact ⟨⟨h.1.1.trans h'.1.1, listAgrees_trans valueAgrees_trans _ _ _ h.1.2 h'.1.2⟩,
    optionAgrees_trans _ _ _ h.2 h'.2⟩

theorem eventAgrees_trans (e e' e'' : Event) (h : eventAgrees e e' = true) (h' : eventAgrees e' e'' = true) :
    eventAgrees e e'' = true := by
  cases e <;> cases e' <;> cases e'' <;> first
    | (simp [eventAgrees] at h; done)
    | (simp [eventAgrees] at h'; done)
    | exact eventAgrees_trans_extern h h'
    | exact valueAgrees_trans _ _ _ h h'

/-! ## Event sequences -/

theorem eventsAgree_listAgrees (xs ys : List Event) : eventsAgree xs ys = listAgrees eventAgrees xs ys := rfl

theorem eventsAgree_refl (xs : List Event) : eventsAgree xs xs = true :=
  listAgrees_refl eventAgrees_refl xs

theorem eventsAgree_symm {xs ys : List Event} (h : eventsAgree xs ys = true) : eventsAgree ys xs = true :=
  listAgrees_symm eventAgrees_symm xs ys h

theorem eventsAgree_trans {xs ys zs : List Event} (h : eventsAgree xs ys = true) (h' : eventsAgree ys zs = true) :
    eventsAgree xs zs = true :=
  listAgrees_trans eventAgrees_trans xs ys zs h h'

@[simp] theorem isPrefix_nil (xs : List Event) : isPrefix [] xs = true := by
  simp [isPrefix, eventsAgree]

@[simp] theorem isPrefix_cons_nil (p : Event) (ps : List Event) : isPrefix (p :: ps) [] = false := by
  simp [isPrefix, eventsAgree]

@[simp] theorem isPrefix_cons_cons (p x : Event) (ps xs : List Event) :
    isPrefix (p :: ps) (x :: xs) = (eventAgrees p x && isPrefix ps xs) := by
  simp only [isPrefix, List.length_cons, List.take_succ_cons, eventsAgree_listAgrees, listAgrees_cons_cons]

theorem isPrefix_of_eventsAgree : ∀ {ps xs : List Event}, eventsAgree ps xs = true → isPrefix ps xs = true
  | [], _, _ => rfl
  | _ :: _, [], h => by simp [eventsAgree_listAgrees] at h
  | p :: ps, x :: xs, h => by
    simp only [eventsAgree_listAgrees, listAgrees_cons_cons, Bool.and_eq_true] at h
    simp [h.1, isPrefix_of_eventsAgree (ps := ps) (xs := xs) h.2]

theorem isPrefix_trans : ∀ {ps qs rs : List Event}, isPrefix ps qs = true → isPrefix qs rs = true →
    isPrefix ps rs = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h' => by simp at h'
  | p :: ps, q :: qs, r :: rs, h, h' => by
    simp only [isPrefix_cons_cons, Bool.and_eq_true] at h h' ⊢
    exact ⟨eventAgrees_trans _ _ _ h.1 h'.1, isPrefix_trans h.2 h'.2⟩

/-- A prefix of a sequence is a prefix of every sequence that agrees with it. -/
theorem isPrefix_of_agrees_right : ∀ {ps qs rs : List Event}, isPrefix ps qs = true →
    eventsAgree rs qs = true → isPrefix ps rs = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h' => by simp [eventsAgree_listAgrees] at h'
  | p :: ps, q :: qs, r :: rs, h, h' => by
    simp only [isPrefix_cons_cons, eventsAgree_listAgrees, listAgrees_cons_cons, Bool.and_eq_true] at h h' ⊢
    exact ⟨eventAgrees_trans _ _ _ h.1 (eventAgrees_symm _ _ h'.1), isPrefix_of_agrees_right h.2 h'.2⟩

/-- A sequence that agrees with a prefix is a prefix too. -/
theorem isPrefix_of_agrees_left : ∀ {ps qs rs : List Event}, eventsAgree ps qs = true →
    isPrefix qs rs = true → isPrefix ps rs = true
  | _, _, _, h, h' => isPrefix_trans (isPrefix_of_eventsAgree h) h'

/-- Two prefixes of one sequence are comparable: one is a prefix of the other. -/
theorem isPrefix_comparable : ∀ {ps qs rs : List Event}, isPrefix ps rs = true → isPrefix qs rs = true →
    isPrefix ps qs = true ∨ isPrefix qs ps = true
  | [], _, _, _, _ => Or.inl (isPrefix_nil _)
  | _ :: _, [], _, _, _ => Or.inr (isPrefix_nil _)
  | _ :: _, _ :: _, [], h, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, h, h' => by
    simp only [isPrefix_cons_cons, Bool.and_eq_true] at h h' ⊢
    have agree := eventAgrees_trans _ _ _ h.1 (eventAgrees_symm _ _ h'.1)
    rcases isPrefix_comparable h.2 h'.2 with rest | rest
    · exact Or.inl ⟨agree, rest⟩
    · exact Or.inr ⟨eventAgrees_symm _ _ agree, rest⟩

/-! ## The cases of `refines` -/

/-- Whether a run's outcome is `deadlocked`, as `refines` tests it. -/
theorem beq_deadlocked : ∀ o : Outcome, (o == .deadlocked) = true ↔ o = .deadlocked
  | .deadlocked => ⟨fun _ => rfl, fun _ => rfl⟩
  | .returned v => by rw [show (Outcome.returned v == .deadlocked) = false from rfl]; simp
  | .trapped t => by rw [show (Outcome.trapped t == .deadlocked) = false from rfl]; simp
  | .undefined r => by rw [show (Outcome.undefined r == .deadlocked) = false from rfl]; simp
  | .stuck r => by rw [show (Outcome.stuck r == .deadlocked) = false from rfl]; simp
  | .outOfFuel => by rw [show (Outcome.outOfFuel == .deadlocked) = false from rfl]; simp

/-- Whether a run's outcome is `outOfFuel`, as `refines` tests it. -/
theorem beq_outOfFuel : ∀ o : Outcome, (o == .outOfFuel) = true ↔ o = .outOfFuel
  | .outOfFuel => ⟨fun _ => rfl, fun _ => rfl⟩
  | .returned v => by rw [show (Outcome.returned v == .outOfFuel) = false from rfl]; simp
  | .trapped t => by rw [show (Outcome.trapped t == .outOfFuel) = false from rfl]; simp
  | .undefined r => by rw [show (Outcome.undefined r == .outOfFuel) = false from rfl]; simp
  | .stuck r => by rw [show (Outcome.stuck r == .outOfFuel) = false from rfl]; simp
  | .deadlocked => by rw [show (Outcome.deadlocked == .outOfFuel) = false from rfl]; simp

/-- Whether a run's outcome is a stack overflow (`[H-Stack]`), as `refines` tests it. -/
theorem beq_stackOverflow : ∀ o : Outcome, (o == .trapped .stackOverflow) = true ↔ o = .trapped .stackOverflow
  | .trapped t => by
    cases t
    all_goals first
      | exact ⟨fun _ => rfl, fun _ => rfl⟩
      | exact ⟨fun h => absurd h (by decide), fun h => by injection h with h; cases h⟩
  | .returned v => by rw [show (Outcome.returned v == .trapped .stackOverflow) = false from rfl]; simp
  | .undefined r => by rw [show (Outcome.undefined r == .trapped .stackOverflow) = false from rfl]; simp
  | .stuck r => by rw [show (Outcome.stuck r == .trapped .stackOverflow) = false from rfl]; simp
  | .outOfFuel => by rw [show (Outcome.outOfFuel == .trapped .stackOverflow) = false from rfl]; simp
  | .deadlocked => by rw [show (Outcome.deadlocked == .trapped .stackOverflow) = false from rfl]; simp

section
variable (o : Outcome) (es fs : List Event)

/-- An engine's run that overflowed its stack with a prefix of the specification's events refines it, unless the specification is stuck (`[H-Stack]`). -/
theorem refines_of_stackOverflow {specification : Outcome} (notStuck : ∀ r, specification ≠ .stuck r)
    (prefix_ : isPrefix es fs = true) : refines (.trapped .stackOverflow, es) (specification, fs) = true := by
  cases specification with
  | stuck r => exact absurd rfl (notStuck r)
  | _ => simp [refines, prefix_, beq_stackOverflow]

theorem refines_undefined (r : String) : refines (o, es) (.undefined r, fs) = true ↔
    isPrefix fs es = true ∨ (o = .trapped .stackOverflow ∧ isPrefix es fs = true) := by
  simp only [refines, Bool.or_eq_true, Bool.and_eq_true, beq_stackOverflow, Bool.not_false, true_and]
  exact Or.comm

theorem refines_outOfFuel : refines (o, es) (.outOfFuel, fs) = (isPrefix fs es || isPrefix es fs) := by
  simp only [refines, Bool.not_false, Bool.true_and]
  cases isPrefix es fs <;> simp

/-- A specification that overflowed its stack says what one that ran out of fuel says: only its events so far (`[H-Stack]`). -/
theorem refines_stackOverflow :
    refines (o, es) (.trapped .stackOverflow, fs) = (isPrefix fs es || isPrefix es fs) := by
  simp only [refines, Bool.not_false, Bool.true_and]
  cases isPrefix es fs <;> simp

/-- Nothing refines a stuck run: a stuck specification is an ill-formed program, not a meaning. -/
@[simp] theorem refines_stuck (r : String) : refines (o, es) (.stuck r, fs) = false := rfl

theorem refines_deadlocked : refines (o, es) (.deadlocked, fs) = true ↔
    (o = .deadlocked ∧ eventsAgree es fs = true) ∨
      ((o = .outOfFuel ∨ o = .trapped .stackOverflow) ∧ isPrefix es fs = true) := by
  simp only [refines, Bool.or_eq_true, Bool.and_eq_true, beq_deadlocked, beq_outOfFuel, beq_stackOverflow,
    Bool.not_false, true_and]
  constructor
  · rintro (h | h | h)
    · exact Or.inr ⟨Or.inr h.1, h.2⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl h.1, h.2⟩
  · rintro (h | ⟨h | h, p⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, p⟩)
    · exact Or.inl ⟨h, p⟩

theorem refines_returned (v : Option Value) : refines (o, es) (.returned v, fs) = true ↔
    (eventsAgree es fs = true ∧ ∃ w, o = .returned w ∧ optionAgrees w v = true) ∨
      (o = .trapped .stackOverflow ∧ isPrefix es fs = true) := by
  cases o with
  | returned w => cases v <;> cases w <;> simp [refines, optionAgrees, beq_stackOverflow]
  | trapped t => cases t <;> simp [refines, beq_stackOverflow]
  | _ => simp [refines, beq_stackOverflow]

/-- A specification that trapped other than by overflowing its stack. -/
theorem refines_trapped (t : _root_.Mizu.Trap) (whole : t ≠ .stackOverflow) :
    refines (o, es) (.trapped t, fs) = true ↔
      (eventsAgree es fs = true ∧ o = .trapped t) ∨ (o = .trapped .stackOverflow ∧ isPrefix es fs = true) := by
  cases o with
  | trapped t' => cases t <;> cases t' <;> simp_all [refines, beq_stackOverflow]
  | _ => cases t <;> simp_all [refines, beq_stackOverflow]
end

/-! ## Order -/

/-- Whether a run ended with a result: it returned, or trapped other than by overflowing its stack, which says no more than running out of fuel does (`[H-Stack]`). -/
def Outcome.isFinal : Outcome → Bool
  | .returned _ => true
  | .trapped t => t != .stackOverflow
  | _ => false

/-- **[Refine-Order] Refinement is reflexive except on stuck runs, and composes along chains whose specifications did not stop at a limit.**

Every run refines itself, unless it is stuck: nothing refines a stuck run (`refines_stuck`), which is an ill-formed program rather than a meaning.
A chain of refinements composes when no run in it ran out of fuel and neither of its last two runs overflowed its stack (`refines_trans`), and, whatever the other two runs, when the middle run returned or trapped other than by overflowing (`refines_trans_through_final`).
The first run may overflow: an engine whose stack is shallower refines whatever the next run refines.
Neither weakening can be dropped: a run that ran out of fuel or overflowed its stack says only what it did so far, so a chain through one is not a refinement in general (the `#guard`s below give counterexamples). -/
theorem refines_refl (x : Outcome × List Event) (notStuck : ∀ r, x.1 ≠ .stuck r) : refines x x = true := by
  obtain ⟨o, es⟩ := x
  have same := isPrefix_of_eventsAgree (eventsAgree_refl es)
  cases o with
  | undefined r => exact (refines_undefined _ _ _ _).2 (Or.inl same)
  | outOfFuel => simp [refines_outOfFuel, same]
  | stuck r => exact absurd rfl (notStuck r)
  | deadlocked => exact (refines_deadlocked _ _ _).2 (Or.inl ⟨rfl, eventsAgree_refl es⟩)
  | returned v => exact (refines_returned _ _ _ _).2 (Or.inl ⟨eventsAgree_refl es, v, rfl, optionAgrees_refl v⟩)
  | trapped t =>
    by_cases overflow : t = .stackOverflow
    · subst overflow; exact refines_of_stackOverflow es es notStuck same
    · exact (refines_trapped _ _ _ _ overflow).2 (Or.inl ⟨eventsAgree_refl es, rfl⟩)

/-- A run that overflowed with a prefix of a sequence the undefined run's events are a prefix of refines it. -/
private theorem overflow_refines_undefined {ae be ce : List Event} (r : String)
    (first : isPrefix ae be = true) (last : isPrefix ce be = true) :
    refines (.trapped .stackOverflow, ae) (.undefined r, ce) = true :=
  (refines_undefined _ _ _ _).2 ((isPrefix_comparable first last).symm.imp id fun p => ⟨rfl, p⟩)

/-- `[Refine-Order]`: refinement composes along a chain in which no run ran out of fuel and neither specification overflowed its stack. -/
theorem refines_trans (a b c : Outcome × List Event)
    (aFinished : a.1 ≠ .outOfFuel) (bFinished : b.1 ≠ .outOfFuel) (cFinished : c.1 ≠ .outOfFuel)
    (bWhole : b.1 ≠ .trapped .stackOverflow) (cWhole : c.1 ≠ .trapped .stackOverflow)
    (h : refines a b = true) (h' : refines b c = true) : refines a c = true := by
  obtain ⟨ao, ae⟩ := a
  obtain ⟨bo, be⟩ := b
  obtain ⟨co, ce⟩ := c
  simp only at aFinished bFinished cFinished bWhole cWhole
  cases co with
  | outOfFuel => exact absurd rfl cFinished
  | stuck r => simp at h'
  | undefined r =>
    have last : isPrefix ce be = true := by
      rcases (refines_undefined _ _ _ _).1 h' with p | ⟨overflow, _⟩
      · exact p
      · exact absurd overflow bWhole
    cases bo with
    | undefined =>
      rcases (refines_undefined _ _ _ _).1 h with p | ⟨rfl, p⟩
      · exact (refines_undefined _ _ _ _).2 (Or.inl (isPrefix_trans last p))
      · exact overflow_refines_undefined r p last
    | returned v =>
      rcases (refines_returned _ _ _ _).1 h with ⟨agree, _⟩ | ⟨rfl, p⟩
      · exact (refines_undefined _ _ _ _).2 (Or.inl (isPrefix_of_agrees_right last agree))
      · exact overflow_refines_undefined r p last
    | trapped t =>
      have whole : t ≠ .stackOverflow := fun e => bWhole (e ▸ rfl)
      rcases (refines_trapped _ _ _ _ whole).1 h with ⟨agree, _⟩ | ⟨rfl, p⟩
      · exact (refines_undefined _ _ _ _).2 (Or.inl (isPrefix_of_agrees_right last agree))
      · exact overflow_refines_undefined r p last
    | deadlocked =>
      rcases (refines_deadlocked _ _ _).1 h with ⟨_, agree⟩ | ⟨outOfFuel | rfl, p⟩
      · exact (refines_undefined _ _ _ _).2 (Or.inl (isPrefix_of_agrees_right last agree))
      · exact absurd outOfFuel aFinished
      · exact overflow_refines_undefined r p last
    | stuck r => simp at h
    | outOfFuel => exact absurd rfl bFinished
  | deadlocked =>
    rcases (refines_deadlocked _ _ _).1 h' with ⟨rfl, agree'⟩ | ⟨outOfFuel | overflow, _⟩
    · rcases (refines_deadlocked _ _ _).1 h with ⟨rfl, agree⟩ | ⟨outOfFuel | rfl, p⟩
      · exact (refines_deadlocked _ _ _).2 (Or.inl ⟨rfl, eventsAgree_trans agree agree'⟩)
      · exact absurd outOfFuel aFinished
      · exact (refines_deadlocked _ _ _).2 (Or.inr ⟨Or.inr rfl, isPrefix_trans p (isPrefix_of_eventsAgree agree')⟩)
    · exact absurd outOfFuel bFinished
    · exact absurd overflow bWhole
  | returned v =>
    rcases (refines_returned _ _ _ _).1 h' with ⟨agree', w, rfl, valueAgree'⟩ | ⟨overflow, _⟩
    · rcases (refines_returned _ _ _ _).1 h with ⟨agree, u, rfl, valueAgree⟩ | ⟨rfl, p⟩
      · exact (refines_returned _ _ _ _).2
          (Or.inl ⟨eventsAgree_trans agree agree', u, rfl, optionAgrees_trans _ _ _ valueAgree valueAgree'⟩)
      · exact (refines_returned _ _ _ _).2 (Or.inr ⟨rfl, isPrefix_trans p (isPrefix_of_eventsAgree agree')⟩)
    · exact absurd overflow bWhole
  | trapped t =>
    have whole : t ≠ .stackOverflow := fun e => cWhole (e ▸ rfl)
    rcases (refines_trapped _ _ _ _ whole).1 h' with ⟨agree', rfl⟩ | ⟨overflow, _⟩
    · rcases (refines_trapped _ _ _ _ whole).1 h with ⟨agree, rfl⟩ | ⟨rfl, p⟩
      · exact (refines_trapped _ _ _ _ whole).2 (Or.inl ⟨eventsAgree_trans agree agree', rfl⟩)
      · exact (refines_trapped _ _ _ _ whole).2 (Or.inr ⟨rfl, isPrefix_trans p (isPrefix_of_eventsAgree agree')⟩)
    · exact absurd overflow bWhole

/-- A run that refines one that returned or trapped, other than by overflowing, ended the same way with agreeing events, or overflowed its stack with a prefix of them. -/
theorem refines_final {a b : Outcome × List Event} (final : b.1.isFinal = true) (h : refines a b = true) :
    (eventsAgree a.2 b.2 = true ∧
      ((∃ v w, a.1 = .returned w ∧ b.1 = .returned v ∧ optionAgrees w v = true) ∨
        ∃ t, a.1 = .trapped t ∧ b.1 = .trapped t)) ∨
      (a.1 = .trapped .stackOverflow ∧ isPrefix a.2 b.2 = true) := by
  obtain ⟨ao, ae⟩ := a
  obtain ⟨bo, be⟩ := b
  cases bo with
  | returned v =>
    rcases (refines_returned _ _ _ _).1 h with ⟨agree, w, rfl, valueAgree⟩ | overflow
    · exact Or.inl ⟨agree, Or.inl ⟨v, w, rfl, rfl, valueAgree⟩⟩
    · exact Or.inr overflow
  | trapped t =>
    have whole : t ≠ .stackOverflow := by simpa [Outcome.isFinal] using final
    rcases (refines_trapped _ _ _ _ whole).1 h with ⟨agree, rfl⟩ | overflow
    · exact Or.inl ⟨agree, Or.inr ⟨t, rfl, rfl⟩⟩
    · exact Or.inr overflow
  | _ => simp [Outcome.isFinal] at final

/-- `[Refine-Order]`: a chain whose middle run returned or trapped, other than by overflowing, composes, whatever the other two runs. -/
theorem refines_trans_through_final (a b c : Outcome × List Event) (final : b.1.isFinal = true)
    (h : refines a b = true) (h' : refines b c = true) : refines a c = true := by
  obtain ⟨ao, ae⟩ := a
  obtain ⟨bo, be⟩ := b
  obtain ⟨co, ce⟩ := c
  have bWhole : bo ≠ .trapped .stackOverflow := by rintro rfl; simp [Outcome.isFinal] at final
  rcases refines_final final h with ⟨agree, same⟩ | ⟨rfl, p⟩
  · simp only at agree same
    cases co with
    | undefined r =>
      rcases (refines_undefined _ _ _ _).1 h' with last | ⟨overflow, _⟩
      · exact (refines_undefined _ _ _ _).2 (Or.inl (isPrefix_of_agrees_right last agree))
      · exact absurd overflow bWhole
    | outOfFuel =>
      rw [refines_outOfFuel, Bool.or_eq_true] at h' ⊢
      rcases h' with h' | h'
      · exact Or.inl (isPrefix_of_agrees_right h' agree)
      · exact Or.inr (isPrefix_of_agrees_left agree h')
    | stuck r => simp at h'
    | deadlocked =>
      rcases (refines_deadlocked _ _ _).1 h' with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> simp [Outcome.isFinal] at final
    | returned v =>
      rcases (refines_returned _ _ _ _).1 h' with ⟨agree', w, rfl, valueAgree'⟩ | ⟨overflow, _⟩
      · rcases (refines_returned _ _ _ _).1 h with ⟨_, u, rfl, valueAgree⟩ | ⟨rfl, _⟩
        · exact (refines_returned _ _ _ _).2
            (Or.inl ⟨eventsAgree_trans agree agree', u, rfl, optionAgrees_trans _ _ _ valueAgree valueAgree'⟩)
        · rcases same with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> cases h
      · exact absurd overflow bWhole
    | trapped t =>
      by_cases overflow : t = .stackOverflow
      · subst overflow
        rw [refines_stackOverflow, Bool.or_eq_true] at h' ⊢
        rcases h' with h' | h'
        · exact Or.inl (isPrefix_of_agrees_right h' agree)
        · exact Or.inr (isPrefix_of_agrees_left agree h')
      · rcases (refines_trapped _ _ _ _ overflow).1 h' with ⟨agree', rfl⟩ | ⟨overflow', _⟩
        · rcases same with ⟨_, _, _, differ, _⟩ | ⟨_, rfl, same⟩
          · cases differ
          · obtain rfl := Outcome.trapped.inj same
            exact (refines_trapped _ _ _ _ overflow).2 (Or.inl ⟨eventsAgree_trans agree agree', rfl⟩)
        · exact absurd overflow' bWhole
  · -- The first run overflowed with a prefix of the middle run's events.
    simp only at p
    cases co with
    | undefined r =>
      rcases (refines_undefined _ _ _ _).1 h' with last | ⟨overflow, _⟩
      · exact overflow_refines_undefined r p last
      · exact absurd overflow bWhole
    | outOfFuel =>
      rw [refines_outOfFuel, Bool.or_eq_true] at h' ⊢
      rcases h' with last | h'
      · exact (isPrefix_comparable p last).symm
      · exact Or.inr (isPrefix_trans p h')
    | stuck r => simp at h'
    | deadlocked =>
      rcases (refines_deadlocked _ _ _).1 h' with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> simp [Outcome.isFinal] at final
    | returned v =>
      rcases (refines_returned _ _ _ _).1 h' with ⟨agree', _⟩ | ⟨overflow, _⟩
      · exact refines_of_stackOverflow ae ce (by simp) (isPrefix_trans p (isPrefix_of_eventsAgree agree'))
      · exact absurd overflow bWhole
    | trapped t =>
      by_cases overflow : t = .stackOverflow
      · subst overflow
        rw [refines_stackOverflow, Bool.or_eq_true] at h' ⊢
        rcases h' with last | h'
        · exact (isPrefix_comparable p last).symm
        · exact Or.inr (isPrefix_trans p h')
      · rcases (refines_trapped _ _ _ _ overflow).1 h' with ⟨agree', _⟩ | ⟨overflow', _⟩
        · exact refines_of_stackOverflow ae ce (by simp) (isPrefix_trans p (isPrefix_of_eventsAgree agree'))
        · exact absurd overflow' bWhole

/-- Two events that do not agree, for the counterexamples. -/
def counterexampleEvents : Event × Event :=
  (.volatileLoad 0 (.int 8 1), .volatileLoad 0 (.int 8 2))

/-- Whether `a` refines `b` and `b` refines `c` but `a` does not refine `c`: a counterexample to transitivity. -/
def breaksTransitivity (a b c : Outcome × List Event) : Bool :=
  refines a b && refines b c && !refines a c

-- The middle run ran out of fuel before the undefined operation the last run reached, and the first run stopped even earlier.
#guard breaksTransitivity (.returned none, []) (.outOfFuel, [counterexampleEvents.1]) (.undefined "", [counterexampleEvents.1])
-- The first run ran out of fuel waiting on a deadlock the middle run reached after an event the last run's undefined operation follows.
#guard breaksTransitivity (.outOfFuel, []) (.deadlocked, [counterexampleEvents.1]) (.undefined "", [counterexampleEvents.1])
-- The last run ran out of fuel, and the first run's events and its disagree after the middle run's undefined operation.
#guard breaksTransitivity (.returned none, [counterexampleEvents.2]) (.undefined "", []) (.outOfFuel, [counterexampleEvents.1])
-- The middle run overflowed its stack before any event, so it refines and is refined by runs whose events disagree.
#guard breaksTransitivity (.returned none, [counterexampleEvents.2]) (.trapped .stackOverflow, [])
  (.returned none, [counterexampleEvents.1])
-- The last run overflowed its stack, and the first run's events and its disagree after the middle run's undefined operation.
#guard breaksTransitivity (.returned none, [counterexampleEvents.2]) (.undefined "", [])
  (.trapped .stackOverflow, [counterexampleEvents.1])
-- A stuck run does not refine itself.
#guard !refines (.stuck "", []) (.stuck "", [])
-- A first run that overflowed composes: an engine whose stack overflows at once refines a run that returned.
#guard refines (.trapped .stackOverflow, []) (.returned none, [counterexampleEvents.1])

/-! ## Identical runs -/

mutual
theorem Value.identical_iff : ∀ v w : Value, v.identical w = true ↔ v = w
  | .int w a, .int w' b => by
    simp only [Value.identical, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨rfl, same⟩; rw [BitVec.eq_of_toNat_eq same]
    · intro same; cases same; exact ⟨rfl, rfl⟩
  | .float f a, .float f' b => by
    simp only [Value.identical, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨rfl, same⟩; rw [BitVec.eq_of_toNat_eq same]
    · intro same; cases same; exact ⟨rfl, rfl⟩
  | .ptr p, .ptr q => by simp [Value.identical]
  | .agg xs, .agg ys => by
    simp only [Value.identical, fieldsIdentical_iff xs ys, Value.agg.injEq]
  | .state, .state => by simp [Value.identical]
  | .int .., .float .. | .int .., .ptr .. | .int .., .agg .. | .int .., .state
  | .float .., .int .. | .float .., .ptr .. | .float .., .agg .. | .float .., .state
  | .ptr .., .int .. | .ptr .., .float .. | .ptr .., .agg .. | .ptr .., .state
  | .agg .., .int .. | .agg .., .float .. | .agg .., .ptr .. | .agg .., .state
  | .state, .int .. | .state, .float .. | .state, .ptr .. | .state, .agg .. => by simp [Value.identical]
theorem fieldsIdentical_iff : ∀ xs ys : List Value, Value.identical.fieldsIdentical xs ys = true ↔ xs = ys
  | [], [] => by simp [Value.identical.fieldsIdentical]
  | [], _ :: _ | _ :: _, [] => by simp [Value.identical.fieldsIdentical]
  | x :: xs, y :: ys => by
    simp only [Value.identical.fieldsIdentical, Bool.and_eq_true, Value.identical_iff x y,
      fieldsIdentical_iff xs ys, List.cons.injEq]
end

theorem Value.identicalOption_iff : ∀ v w : Option Value, Value.identicalOption v w = true ↔ v = w
  | none, none | none, some _ | some _, none => by simp [Value.identicalOption]
  | some v, some w => by simp [Value.identicalOption, Value.identical_iff]

theorem Event.identical_iff : ∀ e e' : Event, e.identical e' = true ↔ e = e'
  | .extern n a r, .extern n' a' r' => by
    simp [Event.identical, fieldsIdentical_iff, Value.identicalOption_iff, and_assoc]
  | .volatileLoad a v, .volatileLoad a' v' | .volatileStore a v, .volatileStore a' v' => by
    simp [Event.identical, Value.identical_iff]
  | .extern .., .volatileLoad .. | .extern .., .volatileStore ..
  | .volatileLoad .., .extern .. | .volatileLoad .., .volatileStore ..
  | .volatileStore .., .extern .. | .volatileStore .., .volatileLoad .. => by simp [Event.identical]

theorem Outcome.identical_iff : ∀ o o' : Outcome, o.identical o' = true ↔ o = o'
  | .returned v, .returned w => by simp [Outcome.identical, Value.identicalOption_iff]
  | .trapped t, .trapped t' | .undefined t, .undefined t' | .stuck t, .stuck t' => by
    simp [Outcome.identical]
  | .outOfFuel, .outOfFuel | .deadlocked, .deadlocked => by simp [Outcome.identical]
  | o, o' => by cases o <;> cases o' <;> simp [Outcome.identical, Value.identicalOption_iff]

theorem listAgrees_iff_eq {α : Type} {same : α → α → Bool} (iff : ∀ x y, same x y = true ↔ x = y) :
    ∀ xs ys : List α, listAgrees same xs ys = true ↔ xs = ys
  | [], [] => by simp
  | [], _ :: _ | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    simp only [listAgrees_cons_cons, Bool.and_eq_true, iff x y, listAgrees_iff_eq iff xs ys, List.cons.injEq]

/-- `identicalRuns` is equality: the lockstep's test that two runs ended exactly alike is sound and complete. -/
theorem identicalRuns_iff (x y : Outcome × List Event) : identicalRuns x y = true ↔ x = y := by
  obtain ⟨o, es⟩ := x
  obtain ⟨o', es'⟩ := y
  have events : (es.length == es'.length && (es.zip es').all fun (e, e') => e.identical e') =
      listAgrees Event.identical es es' := rfl
  simp only [identicalRuns, Bool.and_assoc, events, Bool.and_eq_true, Outcome.identical_iff,
    listAgrees_iff_eq Event.identical_iff, Prod.mk.injEq]

/-! ## Threaded runs -/

section
variable (recorded : MemoryModel.Execution) (impl : Outcome × List Event)
  (specifications : List (Outcome × List Event))

/-- A threaded run refines the memory model only through a consistent execution. -/
theorem refinesThreaded_consistent (h : refinesThreaded recorded impl specifications = true) :
    recorded.isConsistent = true := by
  simp only [refinesThreaded, Bool.and_eq_true] at h
  exact h.1

/-- A consistent execution that races makes the program undefined, so every run of it refines it. -/
theorem refinesThreaded_of_race (consistent : recorded.isConsistent = true) (race : recorded.hasRace = true) :
    refinesThreaded recorded impl specifications = true := by
  simp [refinesThreaded, consistent, race]

/-- A consistent execution whose run refines one schedule's run of the specification refines the memory model. -/
theorem refinesThreaded_of_refines (consistent : recorded.isConsistent = true)
    {specification : Outcome × List Event} (listed : specification ∈ specifications)
    (h : refines impl specification = true) : refinesThreaded recorded impl specifications = true := by
  simp only [refinesThreaded, consistent, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
  exact Or.inr ⟨specification, listed, h⟩

/-- Listing more schedules keeps a threaded run's refinement. -/
theorem refinesThreaded_mono {more : List (Outcome × List Event)} (included : ∀ x ∈ specifications, x ∈ more)
    (h : refinesThreaded recorded impl specifications = true) : refinesThreaded recorded impl more = true := by
  simp only [refinesThreaded, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with ⟨consistent, race | ⟨x, listed, refined⟩⟩
  · exact ⟨consistent, Or.inl race⟩
  · exact ⟨consistent, Or.inr ⟨x, included x listed, refined⟩⟩

/-- A run that refines one which returned or trapped, and whose execution is the same, refines the memory model whenever that run does. -/
theorem refinesThreaded_through_final {middle : Outcome × List Event} (final : middle.1.isFinal = true)
    (h : refines impl middle = true) (h' : refinesThreaded recorded middle specifications = true) :
    refinesThreaded recorded impl specifications = true := by
  simp only [refinesThreaded, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h' ⊢
  rcases h' with ⟨consistent, race | ⟨x, listed, refined⟩⟩
  · exact ⟨consistent, Or.inl race⟩
  · exact ⟨consistent, Or.inr ⟨x, listed, refines_trans_through_final _ _ _ final h refined⟩⟩

/-- `refinesThreaded_through_final` for a chain in which no run ran out of fuel and neither the middle run nor any specification overflowed its stack. -/
theorem refinesThreaded_trans {middle : Outcome × List Event}
    (implFinished : impl.1 ≠ .outOfFuel) (middleFinished : middle.1 ≠ .outOfFuel)
    (specificationsFinished : ∀ x ∈ specifications, x.1 ≠ .outOfFuel)
    (middleWhole : middle.1 ≠ .trapped .stackOverflow)
    (specificationsWhole : ∀ x ∈ specifications, x.1 ≠ .trapped .stackOverflow)
    (h : refines impl middle = true) (h' : refinesThreaded recorded middle specifications = true) :
    refinesThreaded recorded impl specifications = true := by
  simp only [refinesThreaded, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h' ⊢
  rcases h' with ⟨consistent, race | ⟨x, listed, refined⟩⟩
  · exact ⟨consistent, Or.inl race⟩
  · exact ⟨consistent, Or.inr ⟨x, listed,
      refines_trans _ _ _ implFinished middleFinished (specificationsFinished x listed) middleWhole
        (specificationsWhole x listed) h refined⟩⟩

/-- Runs that end exactly alike refine the memory model alike. -/
theorem refinesThreaded_identical {other : Outcome × List Event} (same : identicalRuns impl other = true) :
    refinesThreaded recorded impl specifications = refinesThreaded recorded other specifications := by
  rw [(identicalRuns_iff _ _).1 same]
end

end Doir
