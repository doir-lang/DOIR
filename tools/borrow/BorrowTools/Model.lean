import Lean.Data.Json

/-!
# The Borrow Checker

DOIR's borrow checker is a library, `std/borrow`: a bound pass over attributes that frontends write, with no borrow-checking policy in the core.
This module says what that pass must accept and reject, gives an executable reference checker (`borrow-reference`), and proves the checker sound along every path.
It is a test tool, not part of DOIR's specification, and knows nothing of DOIR's graph.

The checker works on *borrow facts*: a control-flow graph whose statements say which places a function borrows, uses, reads, writes, moves and lets go out of scope.
A frontend produces the facts from its own syntax; Creek produces them for every function, namespace, module or pointer marked `[[creek::borrow_checked]]`.
`std/borrow` and `borrow-reference` read the same facts, so they can be compared on every input (`[BC-Lockstep]`).
-/

namespace Doir.Borrow

/-! ## Places, loans and statements -/

/-- **[BC-Place] A place is a local and a field path.**

`[3]` is local 3; `[3, 0]` is field 0 of local 3.
Two places *conflict* when one is a prefix of the other: they name overlapping memory.
Fields with different indices never conflict, which is what lets a function borrow two fields of one struct at once. -/
abbrev Place := List Nat

abbrev ReferenceId := Nat

def conflicts (p q : Place) : Bool := p.isPrefixOf q || q.isPrefixOf p

theorem conflicts_comm (p q : Place) : conflicts p q = conflicts q p := by
  simp [conflicts, Bool.or_comm]

/-- A shared borrow (`const T *` in a checked Creek scope) or an exclusive one (`T *`). -/
inductive Kind where
  | shared
  | exclusive
  deriving DecidableEq, Repr

/-- A loan: the place a reference borrows and how. -/
structure Loan where
  place : Place
  kind : Kind
  deriving DecidableEq, Repr

/-- **[BC-Statement] Borrow facts.**

- `borrow r k p`: reference `r` now borrows place `p` with kind `k`.
- `use r`: the program reads or writes through `r`.
- `read p` / `write p`: the program reads or assigns `p` directly.
  Assigning a place re-initializes it, and loses the value it held; changing a value in place, as `arena->reset()` does, is an exclusive `borrow` and a `use`.
- `move p`: the program moves out of `p`.
  Calling a consuming function such as `arena->destroy()` moves its receiver.
- `kill p`: `p` goes out of scope.

Every place starts initialized, so a local declared without a value starts with a `move`.

`defer` and `error defer` blocks are lowered before the checker runs (`B-Defer`), so the cleanup they register appears as ordinary `move` facts on every exit path.
That is how the checker honours Creek's Law 2: it sees exactly the code that runs, nothing hidden. -/
inductive Statement where
  | borrow (r : ReferenceId) (k : Kind) (p : Place)
  | use (r : ReferenceId)
  | read (p : Place)
  | write (p : Place)
  | move (p : Place)
  | kill (p : Place)
  deriving DecidableEq, Repr

/-- An access to a place: *deep* accesses (writes, moves, exclusive borrows, scope ends) conflict with every loan of an overlapping place; shallow ones (reads, shared borrows) conflict only with exclusive loans. -/
structure Access where
  place : Place
  deep : Bool

def Statement.access : Statement → Option Access
  | .borrow _ .shared p => some ⟨p, false⟩
  | .borrow _ .exclusive p => some ⟨p, true⟩
  | .use _ => none
  | .read p => some ⟨p, false⟩
  | .write p => some ⟨p, true⟩
  | .move p => some ⟨p, true⟩
  | .kill p => some ⟨p, true⟩

/-- **[BC-XorMut] Aliasing XOR mutability.**

An access invalidates every loan it conflicts with: a deep access, every loan of an overlapping place; a shallow access, every exclusive loan of an overlapping place.
A reference whose loan was invalidated must never be used again. -/
def Access.invalidates (a : Access) (l : Loan) : Bool :=
  conflicts a.place l.place && (a.deep || l.kind == .exclusive)

def Statement.redefines : Statement → ReferenceId → Bool
  | .borrow r' _ _, r => r' == r
  | _, _ => false

/-! ## The dynamic semantics of borrow facts

To say what "sound" means, borrow facts get a run-time meaning: each reference holds a loan that is valid until a conflicting access invalidates it, and each place is either initialized or moved.
A run goes wrong when it uses an invalidated reference, uses a moved place, or leaves scope without consuming a linear resource.
-/

/-- The state of a run: each reference's loan and whether it is still valid, the places moved out of, and the linear places of the function (values of a linear type, which Creek spells `[[creek::must_consume]]`). -/
structure State where
  references : ReferenceId → Option Loan
  valid : ReferenceId → Bool
  moved : List Place
  linear : List Place

def State.init (linear : List Place) : State :=
  { references := fun _ => none, valid := fun _ => false, moved := [], linear }

/-- Why a run or a check failed, with the rule tag it breaks. -/
inductive Failure where
  /-- `[BC-XorMut]`: a reference is used after a conflicting access invalidated it. -/
  | useInvalid (r : ReferenceId)
  /-- `[BC-Unbound]`: a reference is used before it borrows anything. -/
  | unbound (r : ReferenceId)
  /-- `[V-Move]`: a moved place is read, borrowed or moved again. -/
  | useMoved (p : Place)
  /-- `[V-Move]`: a field of a moved place is assigned. -/
  | writeIntoMoved (p : Place)
  /-- `[BC-Consume]`: a linear resource is lost before it is consumed, at an exit, a scope's end or an assignment. -/
  | leak (p : Place)
  /-- `[BC-XorMut]`: the static checker found an access that invalidates the loan of a reference used later. -/
  | conflict (r : ReferenceId) (p : Place)
  deriving DecidableEq, Repr

def Failure.rule : Failure → String
  | .useInvalid _ | .conflict .. => "BC-XorMut"
  | .unbound _ => "BC-Unbound"
  | .useMoved _ | .writeIntoMoved _ => "V-Move"
  | .leak _ => "BC-Consume"

def Failure.render : Failure → String
  | .useInvalid r => s!"reference r{r} is used after a conflicting access"
  | .unbound r => s!"reference r{r} is used before it borrows anything"
  | .useMoved p => s!"place {p} is used after it was moved"
  | .writeIntoMoved p => s!"place {p} is assigned inside a moved value"
  | .leak p => s!"linear place {p} is lost here without being consumed; consume it first or `defer` its cleanup"
  | .conflict r p => s!"this access to {p} invalidates reference r{r}, which is used later"

def update {α : Type} (f : ReferenceId → α) (r : ReferenceId) (v : α) : ReferenceId → α :=
  fun r' => if r' = r then v else f r'

/-- Validity after an access: a reference stays valid unless the access invalidates its loan. -/
def invalidate (state : State) (a : Access) : ReferenceId → Bool :=
  fun r => state.valid r && !((state.references r).any a.invalidates)

/-- An unconsumed linear value that assigning `p`, or its scope ending, would lose. -/
def lostBy (state : State) (p : Place) : Option Place :=
  state.linear.find? fun l => p.isPrefixOf l && !state.moved.any (·.isPrefixOf l)

/-- The checks on moved and linear places every statement makes. -/
def movedCheck (state : State) : Statement → Except Failure Unit
  | .borrow _ _ p | .read p | .move p =>
    if state.moved.any (conflicts p) then .error (.useMoved p) else .ok ()
  | .write p =>
    if state.moved.any (fun q => q.isPrefixOf p && q != p) then .error (.writeIntoMoved p)
    else match lostBy state p with
    | some l => .error (.leak l)
    | none => .ok ()
  | .kill p =>
    match lostBy state p with
    | some l => .error (.leak l)
    | none => .ok ()
  | .use _ => .ok ()

/-- **[BC-Exec] One statement's effect on the state.**

Shared by the dynamic semantics and the static checker.
It never reads `valid` to decide anything; it only updates it. -/
def execute (state : State) (s : Statement) : Except Failure State := do
  movedCheck state s
  let valid := match s.access with
    | none => state.valid
    | some a => invalidate state a
  match s with
  | .borrow r k p => pure { state with references := update state.references r (some ⟨p, k⟩), valid := update valid r true }
  | .write p => pure { state with valid, moved := state.moved.filter (fun q => !p.isPrefixOf q) }
  | .move p | .kill p => pure { state with valid, moved := p :: state.moved }
  | _ => pure { state with valid }

/-- **[BC-Consume] Linear resources are consumed exactly once.**

At every exit of a function, every linear place must have been moved — consumed by a call such as `destroy()` or handed onward.
Consuming one twice is a use of a moved place (`[V-Move]`), and letting one go out of scope or assigning over it unconsumed is a leak. -/
def exitCheck (state : State) : Except Failure Unit :=
  match state.linear.find? (fun l => !state.moved.any (·.isPrefixOf l)) with
  | some l => .error (.leak l)
  | none => .ok ()

/-- A run of borrow facts along one path: it goes wrong exactly when it uses an invalidated or unbound reference, misuses a moved place, or leaks. -/
def run (state : State) : List Statement → Except Failure Unit
  | [] => exitCheck state
  | s :: rest => do
    if let .use r := s then
      if !state.valid r then throw (.useInvalid r)
    let state' ← execute state s
    run state' rest

/-! ## The checker on one path

The static checker cannot see which references are valid; it sees only what loans exist and which references the rest of the path will use.
Non-lexical lifetimes are exactly this: a loan matters only while its reference is still going to be used.
-/

/-- Whether `r` is used later on the path before being made to borrow something else. -/
def usedLater (r : ReferenceId) : List Statement → Bool
  | [] => false
  | .use r' :: rest => r' == r || usedLater r rest
  | .borrow r' _ _ :: rest => if r' == r then false else usedLater r rest
  | _ :: rest => usedLater r rest

def usedReferences : List Statement → List ReferenceId
  | [] => []
  | .use r :: rest => r :: usedReferences rest
  | _ :: rest => usedReferences rest

/-- **[BC-NLL] A loan lives until its reference's last use.**

An access is allowed unless it invalidates the loan of a reference that is used later.
A loan whose reference will not be used again does not block anything, however long the reference stays in scope. -/
def conflictFree (state : State) (s : Statement) (rest : List Statement) : Bool :=
  match s.access with
  | none => true
  | some a => (usedReferences rest).all fun r =>
      s.redefines r || !usedLater r rest || !((state.references r).any a.invalidates)

def firstConflict (state : State) (s : Statement) (rest : List Statement) : Failure :=
  match s.access with
  | none => .conflict 0 []
  | some a =>
    match (usedReferences rest).find? (fun r =>
        !(s.redefines r || !usedLater r rest || !((state.references r).any a.invalidates))) with
    | some r => .conflict r a.place
    | none => .conflict 0 a.place

/-- The checker along one path. -/
def checkPath (state : State) : List Statement → Except Failure Unit
  | [] => exitCheck state
  | s :: rest => do
    if let .use r := s then
      if (state.references r).isNone then throw (.unbound r)
    if !conflictFree state s rest then throw (firstConflict state s rest)
    let state' ← execute state s
    checkPath state' rest

/-! ## Soundness on a path -/

theorem usedLater_member {r : ReferenceId} {rest : List Statement} (h : usedLater r rest = true) :
    r ∈ usedReferences rest := by
  induction rest with
  | nil => simp [usedLater] at h
  | cons s rest ih =>
    cases s with
    | use r' =>
      simp only [usedLater, Bool.or_eq_true, beq_iff_eq] at h
      simp only [usedReferences, List.mem_cons]
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (ih h)
    | borrow r' k p =>
      simp only [usedLater] at h
      split at h
      · simp at h
      · exact ih h
    | read _ | write _ | move _ | kill _ => exact ih h

theorem usedLater_cons {r : ReferenceId} {s : Statement} {rest : List Statement}
    (hs : s.redefines r = false) (h : usedLater r rest = true) :
    usedLater r (s :: rest) = true := by
  cases s with
  | use r' => simp [usedLater, h]
  | borrow r' k p =>
    simp only [Statement.redefines, beq_eq_false_iff_ne, ne_eq] at hs
    simp [usedLater, hs, h]
  | read _ | write _ | move _ | kill _ => simp [usedLater, h]

/-- The invariant: every bound reference the rest of the path uses is still valid. -/
def Invariant (state : State) (trace : List Statement) : Prop :=
  ∀ r, usedLater r trace = true → (state.references r).isSome = true → state.valid r = true

theorem Invariant.init (linear : List Place) (trace : List Statement) : Invariant (State.init linear) trace := by
  intro r _ h
  simp [State.init] at h

/-- After a statement the checker accepts, the invariant holds for the rest of the path. -/
theorem execute_preserves {state state' : State} {s : Statement} {rest : List Statement}
    (hinv : Invariant state (s :: rest)) (hfree : conflictFree state s rest = true)
    (hexec : execute state s = .ok state') : Invariant state' rest := by
  intro r hused hbound
  have hmem := usedLater_member hused
  -- Facts about the access that every case uses.
  have keep : ∀ a, s.access = some a → s.redefines r = false →
      (state.references r).isSome = true → invalidate state a r = true := by
    intro a ha hre hb
    have hv : state.valid r = true := hinv r (usedLater_cons hre hused) hb
    simp only [conflictFree, ha] at hfree
    have hall := List.all_eq_true.mp hfree r hmem
    simp only [hre, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at hall
    simp only [invalidate, hv, Bool.true_and, Bool.not_eq_true']
    rcases hall with h | h
    · simp [hused] at h
    · exact h
  unfold execute at hexec
  cases hm : movedCheck state s with
  | error e => simp [hm] at hexec; cases hexec
  | ok u =>
    simp only [hm, bind, Except.bind] at hexec
    cases s with
    | borrow r0 k p =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec
      by_cases hr : r = r0
      · simp [update, hr]
      · have hre : (Statement.borrow r0 k p).redefines r = false := by
          simp [Statement.redefines, Ne.symm hr]
        simp only [update, hr, ↓reduceIte] at hbound ⊢
        cases k <;> exact keep _ rfl hre hbound
    | use r0 =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec
      exact hinv r (usedLater_cons rfl hused) hbound
    | read p =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec
      exact keep _ rfl rfl hbound
    | write p =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec
      exact keep _ rfl rfl hbound
    | move p =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec
      exact keep _ rfl rfl hbound
    | kill p =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec
      exact keep _ rfl rfl hbound

/-- **[BC-Sound] The checker is sound on every path.**

If the checker accepts a path from a state satisfying the invariant — in particular from the initial state — then running the path never uses an invalidated or unbound reference, never misuses a moved place, and never leaks a linear resource. -/
theorem checkPath_sound (trace : List Statement) :
    ∀ state : State, Invariant state trace → checkPath state trace = .ok () → run state trace = .ok () := by
  induction trace with
  | nil => intro state _ h; simpa [checkPath, run] using h
  | cons s rest ih =>
    intro state hinv hcheck
    simp only [checkPath] at hcheck
    -- The use check.
    have huse : ∀ r, s = .use r → state.valid r = true := by
      intro r hs
      subst hs
      simp only [bind, Except.bind] at hcheck
      split at hcheck
      · simp at hcheck
      · rename_i h
        cases hb : (state.references r).isNone with
        | true => simp [hb] at h
        | false =>
          have : (state.references r).isSome = true := by simpa using hb
          exact hinv r (by simp [usedLater]) this
    -- Strip the use check and the conflict check.
    have hrest : conflictFree state s rest = true ∧
        (match execute state s with | .ok state' => checkPath state' rest | .error e => .error e) = .ok () := by
      by_cases hf : conflictFree state s rest = true
      case neg =>
        cases s with
        | use r => simp [conflictFree, Statement.access] at hf
        | borrow r k p | read p | write p | move p | kill p =>
          simp only [bind, Except.bind] at hcheck
          simp only [Bool.not_eq_true] at hf
          simp [hf] at hcheck
      cases s with
      | use r =>
        simp only [bind, Except.bind] at hcheck
        split at hcheck
        · simp at hcheck
        · simp only [conflictFree, Statement.access] at hcheck ⊢
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
          refine ⟨trivial, ?_⟩
          split at hcheck <;> simp_all
      | borrow r k p | read p | write p | move p | kill p =>
        simp only [bind, Except.bind] at hcheck
        simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
        exact ⟨hf, by split at hcheck <;> simp_all⟩
    obtain ⟨hfree, hk⟩ := hrest
    cases hexec : execute state s with
    | error e => simp [hexec] at hk
    | ok state' =>
      simp only [hexec] at hk
      have hinv' := execute_preserves hinv hfree hexec
      have hdyn := ih state' hinv' hk
      simp only [run, bind, Except.bind]
      cases s with
      | use r =>
        simp only [huse r rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp [hexec, hdyn]
      | borrow r k p | read p | write p | move p | kill p =>
        simp [hexec, hdyn]

/-- Checking from the initial state is sound. -/
theorem checkPath_sound_init (linear : List Place) (trace : List Statement)
    (h : checkPath (State.init linear) trace = .ok ()) :
    run (State.init linear) trace = .ok () :=
  checkPath_sound trace _ (Invariant.init linear trace) h

/-! ## Exclusive loans are unaliased -/

/-- **[BC-NoAlias] A valid exclusive loan has no valid conflicting loan.**

In every state a run reaches, while a reference holds a valid exclusive loan of a place, no other reference holds a valid loan of a conflicting place.
This is what lets `std/borrow` stamp `no_alias` and `alias_scope` on exclusive references for the optimizer: within the loan, the reference is the only way to reach that memory. -/
def Exclusive (state : State) : Prop :=
  ∀ r1 r2 l1 l2, r1 ≠ r2 → state.references r1 = some l1 → state.references r2 = some l2 →
    state.valid r1 = true → state.valid r2 = true → l1.kind = .exclusive →
    conflicts l1.place l2.place = false

theorem Exclusive.init (linear : List Place) : Exclusive (State.init linear) := by
  intro r1 _ _ _ _ h
  simp [State.init] at h

theorem execute_exclusive {state state' : State} {s : Statement} (hex : Exclusive state)
    (hexec : execute state s = .ok state') : Exclusive state' := by
  unfold execute at hexec
  cases hm : movedCheck state s with
  | error e => simp [hm] at hexec; cases hexec
  | ok u =>
    simp only [hm, bind, Except.bind] at hexec
    -- For non-borrow statements: references unchanged, validity only shrinks.
    have shrink : ∀ (v : ReferenceId → Bool), (∀ r, v r = true → state.valid r = true) →
        Exclusive { state with valid := v } := by
      intro v hv r1 r2 l1 l2 hne h1 h2 hv1 hv2 hk
      exact hex r1 r2 l1 l2 hne h1 h2 (hv r1 hv1) (hv r2 hv2) hk
    have shrinkInvalidated : ∀ a r, invalidate state a r = true → state.valid r = true := by
      intro a r h
      simp only [invalidate, Bool.and_eq_true] at h
      exact h.1
    cases s with
    | use r0 =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec; exact shrink _ (fun _ h => h)
    | read p =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec; exact shrink _ (shrinkInvalidated _)
    | write p =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec
      intro r1 r2 l1 l2 hne h1 h2 hv1 hv2 hk
      exact hex r1 r2 l1 l2 hne h1 h2 (shrinkInvalidated _ _ hv1) (shrinkInvalidated _ _ hv2) hk
    | move p =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec
      intro r1 r2 l1 l2 hne h1 h2 hv1 hv2 hk
      exact hex r1 r2 l1 l2 hne h1 h2 (shrinkInvalidated _ _ hv1) (shrinkInvalidated _ _ hv2) hk
    | kill p =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec
      intro r1 r2 l1 l2 hne h1 h2 hv1 hv2 hk
      exact hex r1 r2 l1 l2 hne h1 h2 (shrinkInvalidated _ _ hv1) (shrinkInvalidated _ _ hv2) hk
    | borrow r0 k p =>
      simp only [pure, Except.pure, Except.ok.injEq] at hexec
      subst hexec
      intro r1 r2 l1 l2 hne h1 h2 hv1 hv2 hk
      simp only [update] at h1 h2 hv1 hv2
      -- The access this borrow makes.
      have hacc : ∀ r l, r ≠ r0 → state.references r = some l →
          invalidate state ⟨p, k == .exclusive⟩ r = true →
          (conflicts p l.place && ((k == .exclusive) || l.kind == .exclusive)) = false := by
        intro r l _ hl hinv
        simp only [invalidate, hl, Option.any_some, Access.invalidates, Bool.and_eq_true,
          Bool.not_eq_true'] at hinv
        exact hinv.2
      have hvalid : ∀ r, r ≠ r0 →
          (match Statement.access (.borrow r0 k p) with
            | none => state.valid | some a => invalidate state a) r = true →
          invalidate state ⟨p, k == .exclusive⟩ r = true := by
        intro r _ h
        cases k
        · have hk : (Kind.shared == Kind.exclusive) = false := by decide
          rw [hk]; simpa [Statement.access] using h
        · have hk : (Kind.exclusive == Kind.exclusive) = true := by decide
          rw [hk]; simpa [Statement.access] using h
      by_cases e1 : r1 = r0
      · -- r1 holds the new loan ⟨p, k⟩.
        have e2 : r2 ≠ r0 := by intro h; exact hne (e1.trans h.symm)
        simp only [e1, ↓reduceIte, Option.some.injEq, e2] at h1 h2 hv2
        subst h1
        have := hacc r2 l2 e2 h2 (hvalid r2 e2 hv2)
        simp only at hk
        simpa [hk] using this
      · simp only [e1, ↓reduceIte] at h1 hv1
        by_cases e2 : r2 = r0
        · -- r2 holds the new loan; r1's exclusive loan survived the access to `p`.
          simp only [e2, ↓reduceIte, Option.some.injEq] at h2
          subst h2
          have := hacc r1 l1 e1 h1 (hvalid r1 e1 hv1)
          simp only [hk, beq_self_eq_true, Bool.or_true, Bool.and_true] at this
          simpa [conflicts_comm] using this
        · simp only [e2, ↓reduceIte] at h2 hv2
          exact hex r1 r2 l1 l2 hne h1 h2 (shrinkInvalidated _ _ (hvalid r1 e1 hv1))
            (shrinkInvalidated _ _ (hvalid r2 e2 hv2)) hk

/-- Every state a dynamic run passes through keeps `[BC-NoAlias]`. -/
theorem exclusive_along (trace : List Statement) :
    ∀ state, Exclusive state → ∀ state', (trace.foldlM execute state = .ok state') → Exclusive state' := by
  induction trace with
  | nil =>
    intro state h state' hf
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at hf
    exact hf ▸ h
  | cons s rest ih =>
    intro state h state' hf
    simp only [List.foldlM, bind, Except.bind] at hf
    cases hs : execute state s with
    | error e => simp [hs] at hf
    | ok next =>
      simp only [hs] at hf
      exact ih next (execute_exclusive h hs) state' hf

/-! ## The checker on a control-flow graph

A function's borrow facts form a graph of blocks.
The checker runs three dataflow analyses over it and then checks every statement against their results:

- **liveness** (backward, may): which references some path still uses;
- **loans** (forward, may): which loan each reference may hold;
- **moves** (forward): which places some path has moved (*may-moved*) and which every path has moved (*must-moved*), and which references every path has bound.

An analysis answer at a point covers every path to that point, so whatever `checkPath` would reject on some path, `checkBody` rejects too (`[BC-CFG]`).
-/

/-- A function's borrow facts: blocks of statements with their successors, block 0 the entry, and the function's linear places.
A block without successors is an exit. -/
structure Body where
  blocks : List (List Statement × List Nat)
  linear : List Place := []
  deriving Repr

def dedup {α : Type} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def union {α : Type} [BEq α] (xs ys : List α) : List α := dedup (xs ++ ys)

/-- Backward liveness of references through one statement. -/
def liveBefore (s : Statement) (live : List ReferenceId) : List ReferenceId :=
  match s with
  | .use r => union [r] live
  | .borrow r _ _ => live.filter (· != r)
  | _ => live

def liveBeforeAll (statements : List Statement) (live : List ReferenceId) : List ReferenceId :=
  statements.foldr liveBefore live

def Body.predecessors (b : Body) (j : Nat) : List Nat :=
  (List.range b.blocks.length).filter fun k =>
    match b.blocks[k]? with
    | some (_, successors) => successors.contains j
    | none => false

/-- Liveness at the end of each block, as a least fixpoint. -/
def Body.liveOut (b : Body) : List (List ReferenceId) :=
  let n := b.blocks.length
  let stepLiveness := fun (outputs : List (List ReferenceId)) =>
    (List.range n).map fun j =>
      match b.blocks[j]? with
      | some (_, successors) => successors.foldl (fun acc k =>
          match b.blocks[k]? with
          | some (statements, _) => union acc (liveBeforeAll statements (outputs[k]?.getD []))
          | none => acc) []
      | none => []
  let references := dedup (b.blocks.flatMap fun (statements, _) => usedReferences statements)
  let rec go : Nat → List (List ReferenceId) → List (List ReferenceId)
    | 0, outputs => outputs
    | fuel + 1, outputs => let outputs' := stepLiveness outputs; if outputs' == outputs then outputs else go fuel outputs'
  go (n * (references.length + 1) + 1) ((List.range n).map fun _ => [])

/-- The forward facts at a point: possible loans, may-moved and must-moved places, and the references every path has bound.
`mustMoved` and `mustBound` are `none` for "every place" at points no path reaches yet. -/
structure Facts where
  loans : List (ReferenceId × Loan) := []
  mayMoved : List Place := []
  mustMoved : Option (List Place) := none
  mustBound : Option (List ReferenceId) := none
  deriving BEq, Repr

def intersectKnown {α : Type} [BEq α] : Option (List α) → Option (List α) → Option (List α)
  | none, y => y
  | x, none => x
  | some xs, some ys => some (xs.filter ys.contains)

def Facts.join (a b : Facts) : Facts :=
  { loans := union a.loans b.loans, mayMoved := union a.mayMoved b.mayMoved,
    mustMoved := intersectKnown a.mustMoved b.mustMoved, mustBound := intersectKnown a.mustBound b.mustBound }

def Facts.entry : Facts := { mustMoved := some [], mustBound := some [] }

/-- Forward transfer of the facts through one statement, mirroring `execute`. -/
def Facts.step (f : Facts) (s : Statement) : Facts :=
  match s with
  | .borrow r k p =>
    { f with loans := union (f.loans.filter (·.1 != r)) [(r, ⟨p, k⟩)],
             mustBound := f.mustBound.map (union [r]) }
  | .write p =>
    { f with mayMoved := f.mayMoved.filter (fun q => !p.isPrefixOf q),
             mustMoved := f.mustMoved.map (·.filter (fun q => !p.isPrefixOf q)) }
  | .move p | .kill p =>
    { f with mayMoved := union [p] f.mayMoved, mustMoved := f.mustMoved.map (union [p]) }
  | .use _ | .read _ => f

/-- The facts at the start of each block, as a fixpoint. -/
def Body.factsIn (b : Body) : List Facts :=
  let n := b.blocks.length
  let outputOf := fun (inputs : List Facts) (k : Nat) =>
    match b.blocks[k]? with
    | some (statements, _) =>
      let facts := inputs[k]?.getD {}
      -- A block no path reaches passes nothing on.
      if facts.mustMoved.isNone then facts else statements.foldl Facts.step facts
    | none => {}
  let stepFacts := fun (inputs : List Facts) =>
    (List.range n).map fun j =>
      let fromPredecessors := (b.predecessors j).foldl (fun acc k => acc.join (outputOf inputs k)) {}
      if j == 0 then Facts.entry.join fromPredecessors else fromPredecessors
  let size := (b.blocks.flatMap fun (statements, _) => statements).length + 1
  let rec go : Nat → List Facts → List Facts
    | 0, inputs => inputs
    | fuel + 1, inputs => let inputs' := stepFacts inputs; if inputs' == inputs then inputs else go fuel inputs'
  go (n * size * size + 2) ((List.range n).map fun _ => {})

/-- A checker diagnostic: the error and where it was found. -/
structure Diagnostic where
  failure : Failure
  block : Nat
  statement : Nat
  deriving Repr

def Diagnostic.render (d : Diagnostic) : String :=
  s!"[{d.failure.rule}] block {d.block}, statement {d.statement}: {d.failure.render}"

/-- Check one statement against the facts before it and the references live after it. -/
def checkStatement (linear : List Place) (f : Facts) (s : Statement) (liveAfter : List ReferenceId) :
    Option Failure :=
  let unbound := match s with
    | .use r => if (f.mustBound.getD []).contains r then none else some (Failure.unbound r)
    | _ => none
  let conflict := match s.access with
    | none => none
    | some a => (f.loans.find? fun (r, l) =>
        !s.redefines r && liveAfter.contains r && a.invalidates l).map fun (r, _) =>
          Failure.conflict r a.place
  let lost := fun (p : Place) =>
    (linear.find? fun l => p.isPrefixOf l && !(f.mustMoved.getD []).any (·.isPrefixOf l)).map Failure.leak
  let moved := match s with
    | .borrow _ _ p | .read p | .move p =>
      if f.mayMoved.any (conflicts p) then some (Failure.useMoved p) else none
    | .write p =>
      if f.mayMoved.any (fun q => q.isPrefixOf p && q != p) then some (Failure.writeIntoMoved p) else lost p
    | .kill p => lost p
    | .use _ => none
  unbound <|> conflict <|> moved

/-- **[BC-CFG] The checker on a function.**

`checkBody` reports the first statement, in block order, that some path through the function would make go wrong, or a leak at an exit some path reaches with a linear place unconsumed.
It is what `std/borrow` implements and what `borrow-reference` runs. -/
def checkBody (b : Body) : Option Diagnostic := Id.run do
  let outputs := b.liveOut
  let inputs := b.factsIn
  for ((statements, successors), blockIndex) in b.blocks.zipIdx do
    let mut f := inputs[blockIndex]?.getD {}
    -- A block no path reaches is not checked.
    if f.mustMoved.isNone then continue
    for (s, statementIndex) in statements.zipIdx do
      let liveAfter := liveBeforeAll (statements.drop (statementIndex + 1)) (outputs[blockIndex]?.getD [])
      if let some e := checkStatement b.linear f s liveAfter then
        return some { failure := e, block := blockIndex, statement := statementIndex }
      f := f.step s
    if successors.isEmpty then
      if let some l := b.linear.find? (fun l => !(f.mustMoved.getD []).any (·.isPrefixOf l)) then
        return some { failure := .leak l, block := blockIndex, statement := statements.length }
  return none

/-! ## Checking the graph checker against the path checker -/

/-- Every path from the entry to an exit visiting at most `fuel` blocks. -/
def Body.paths (b : Body) (fuel : Nat) : List (List Statement) :=
  go fuel 0
where
  go : Nat → Nat → List (List Statement)
    | 0, _ => []
    | fuel + 1, j =>
      match b.blocks[j]? with
      | none => []
      | some (statements, []) => [statements]
      | some (statements, successors) => successors.flatMap fun k => (go fuel k).map (statements ++ ·)

/-- `[BC-CFG]` agrees with `[BC-Sound]` on a function when, if the graph checker accepts, the path checker accepts every path up to `fuel` blocks long.
Since the path checker is proved sound, so is the graph checker on those paths. -/
def bodyAgreesWithPaths (b : Body) (fuel : Nat := 8) : Bool :=
  match checkBody b with
  | some _ => true
  | none => (b.paths fuel).all fun p => (checkPath (State.init b.linear) p).toBool

/-! ## Examples -/

/-- A borrow-checker example: facts and the rule the checker rejects with, if any. -/
structure Example where
  name : String
  body : Body
  rejectRule : Option String := none

def Example.passes (e : Example) : Bool :=
  (checkBody e.body).map (·.failure.rule) == e.rejectRule && bodyAgreesWithPaths e.body

def straight (statements : List Statement) (linear : List Place := []) : Body :=
  { blocks := [(statements, [])], linear }

def x : Place := [0]
def arena : Place := [1]

def examples : List Example := [
  { name := "shared_while_exclusive_is_live",
    body := straight [.borrow 1 .exclusive x, .borrow 2 .shared x, .use 1],
    rejectRule := some "BC-XorMut" },
  { name := "nll_last_use_ends_the_loan",
    body := straight [.borrow 1 .exclusive x, .use 1, .borrow 2 .shared x, .use 2] },
  { name := "two_shared_loans_coexist",
    body := straight [.borrow 1 .shared x, .borrow 2 .shared x, .use 1, .use 2, .read x] },
  { name := "move_while_borrowed",
    body := straight [.borrow 1 .shared x, .move x, .use 1], rejectRule := some "BC-XorMut" },
  { name := "use_after_move",
    body := straight [.move x, .read x], rejectRule := some "V-Move" },
  { name := "assignment_reinitializes",
    body := straight [.move x, .write x, .read x] },
  { name := "disjoint_fields_borrow_at_once",
    body := straight [.borrow 1 .exclusive [0, 0], .borrow 2 .exclusive [0, 1], .use 1, .use 2] },
  { name := "field_of_moved_value",
    body := straight [.move x, .read [0, 1]], rejectRule := some "V-Move" },
  { name := "use_before_borrow",
    body := straight [.use 1], rejectRule := some "BC-Unbound" },
  { name := "reference_outlives_its_scope",
    body := straight [.borrow 1 .shared x, .kill x, .use 1], rejectRule := some "BC-XorMut" },
  { name := "arena_allocations_coexist",
    body := straight [.borrow 1 .shared arena, .borrow 2 .shared arena, .use 1, .use 2, .move arena]
      [arena] },
  { name := "arena_reset_invalidates_allocations",
    body := straight [.borrow 1 .shared arena, .borrow 2 .exclusive arena, .use 2, .use 1, .move arena] [arena],
    rejectRule := some "BC-XorMut" },
  { name := "use_after_destroy",
    body := straight [.borrow 1 .shared arena, .move arena, .use 1] [arena],
    rejectRule := some "BC-XorMut" },
  { name := "linear_resource_leaks",
    body := straight [.read arena] [arena], rejectRule := some "BC-Consume" },
  { name := "linear_resource_consumed_twice",
    body := straight [.move arena, .move arena] [arena], rejectRule := some "V-Move" },
  { name := "linear_dropped_by_scope_end",
    body := straight [.kill arena] [arena], rejectRule := some "BC-Consume" },
  { name := "linear_overwritten",
    body := straight [.write arena, .move arena] [arena], rejectRule := some "BC-Consume" },
  { name := "linear_reassigned_after_consuming",
    body := straight [.move arena, .write arena, .move arena] [arena] },
  { name := "linear_created_after_an_early_return",
    body := { blocks := [([.move arena], [1, 2]), ([], []), ([.write arena, .move arena], [])], linear := [arena] } },
  { name := "consumed_on_one_branch_only",
    body := { blocks := [([], [1, 2]), ([.move arena], []), ([], [])], linear := [arena] },
    rejectRule := some "BC-Consume" },
  { name := "consumed_on_both_branches",
    body := { blocks := [([], [1, 2]), ([.move arena], [3]), ([.move arena], [3]), ([], [])],
              linear := [arena] } },
  { name := "deferred_cleanup_runs_on_every_exit",
    -- `defer arena->destroy()` lowered onto the early return and the normal exit.
    body := { blocks := [([.borrow 1 .shared arena], [1, 2]),
                         ([.use 1, .move arena], []),
                         ([.use 1, .use 1, .move arena], [])], linear := [arena] } },
  { name := "moved_on_one_branch_then_read",
    body := { blocks := [([], [1, 2]), ([.move x], [3]), ([], [3]), ([.read x], [])] },
    rejectRule := some "V-Move" },
  { name := "loan_dies_before_loop_exit_write",
    body := { blocks := [([.borrow 1 .exclusive x], [1]), ([.use 1], [1, 2]), ([.write x], [])] } },
  { name := "write_inside_loop_while_loan_used_next_iteration",
    body := { blocks := [([.borrow 1 .exclusive x], [1]), ([.use 1, .write x], [1, 2]), ([], [])] },
    rejectRule := some "BC-XorMut" },
  { name := "bound_on_one_branch_only",
    body := { blocks := [([], [1, 2]), ([.borrow 1 .shared x], [3]), ([], [3]), ([.use 1], [])] },
    rejectRule := some "BC-Unbound" },
  { name := "unreachable_code_changes_nothing",
    body := { blocks := [([.write x], [2]), ([.move x], [2]), ([.read x], [])] } } ]

#guard examples.all Example.passes

/-! ## Facts as JSON

`borrow-reference` and `std/borrow` exchange facts as JSON, so a frontend's facts can be checked by both and the verdicts compared (`[BC-Lockstep]`):

```
{ "linear": [[1]],
  "blocks": [ { "statements": [["borrow", 1, "shared", [1]], ["use", 1], ["move", [1]]],
                "successors": [] } ] }
```
-/

open Lean in
def statementOfJson (j : Json) : Except String Statement := do
  let elements ← j.getArr?
  let place := fun (k : Nat) => do
    let fields ← (elements[k]?.getD Json.null).getArr?
    fields.toList.mapM fun p => p.getNat?
  match elements[0]?.map (·.getStr?) with
  | some (.ok "borrow") => do
    let r ← (elements[1]?.getD Json.null).getNat?
    let k ← match (elements[2]?.getD Json.null).getStr? with
      | .ok "shared" => pure Kind.shared
      | .ok "exclusive" => pure Kind.exclusive
      | _ => throw "borrow kind must be \"shared\" or \"exclusive\""
    pure (.borrow r k (← place 3))
  | some (.ok "use") => do pure (.use (← (elements[1]?.getD Json.null).getNat?))
  | some (.ok "read") => do pure (.read (← place 1))
  | some (.ok "write") => do pure (.write (← place 1))
  | some (.ok "move") => do pure (.move (← place 1))
  | some (.ok "kill") => do pure (.kill (← place 1))
  | _ => throw s!"unknown borrow fact {j.compress}"

open Lean in
def bodyOfJson (j : Json) : Except String Body := do
  let linear ← match j.getObjVal? "linear" with
    | .ok ls => do (← ls.getArr?).toList.mapM fun l => do (← l.getArr?).toList.mapM (·.getNat?)
    | .error _ => pure []
  let blocks ← (← (← j.getObjVal? "blocks").getArr?).toList.mapM fun block => do
    let statements ← (← (← block.getObjVal? "statements").getArr?).toList.mapM statementOfJson
    let successors ← (← (← block.getObjVal? "successors").getArr?).toList.mapM (·.getNat?)
    pure (statements, successors)
  if blocks.isEmpty then throw "a body needs an entry block"
  for (_, successors) in blocks do
    if let some missing := successors.find? (blocks.length ≤ ·) then throw s!"successor {missing} is not a block"
  pure { blocks, linear }

open Lean in
#guard ((Json.parse "{\"linear\": [[1]], \"blocks\": [{\"statements\": [[\"borrow\", 1, \"shared\", [1]], [\"use\", 1], [\"move\", [1]]], \"successors\": []}]}").toOption.bind
  (bodyOfJson · |>.toOption)).any fun body => body.blocks == [([.borrow 1 .shared [1], .use 1, .move [1]], [])] && body.linear == [[1]]

end Doir.Borrow
