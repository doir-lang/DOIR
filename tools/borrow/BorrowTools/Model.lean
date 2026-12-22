import Lean.Data.Json

/-!
# The Borrow Checker

DOIR's borrow checker is a library, `std/borrow`: a bound pass over attributes that frontends write, with no borrow-checking policy in the core.
This module says what that pass must accept and reject, gives an executable reference checker (`borrow-reference`), and proves the checker sound along every path.
It is a test tool, not part of DOIR's specification, and knows nothing of DOIR's graph.

The checker works on *borrow facts*: a control-flow graph whose statements say which places a function borrows, uses, reads, writes, moves and lets go out of scope.
A frontend produces the facts from its own syntax; Creek produces them for every function, namespace, module or pointer marked `[[creek::borrow_checked]]`.
`std/borrow` and `borrow-reference` read the same facts, so they can be compared on every input (`[BC-Lockstep]`).

One function is checked at a time.
What a call does is taken from the callee's signature, and the callee is checked against the same signature.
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

/-- **[BC-Memory] Memory is a place, or what a reference points to.**

With `through := some r`, the path starts at the value reference `r` points to, so `s->a` is path `[0]` through `s`.
Memory reached through different references never conflicts here: a reference made from another one carries that one's loans, and those say when it ends (`[BC-Reborrow]`). -/
structure Memory where
  through : Option ReferenceId := none
  path : List Nat
  deriving DecidableEq, Repr

def Memory.conflicts (a b : Memory) : Bool :=
  a.through == b.through && Borrow.conflicts a.path b.path

theorem Memory.conflicts_comm (a b : Memory) : a.conflicts b = b.conflicts a := by
  have h : (a.through == b.through) = (b.through == a.through) := BEq.comm
  simp only [Memory.conflicts, Borrow.conflicts_comm a.path b.path, h]

/-- A shared borrow (`const T *` in a checked Creek scope) or an exclusive one (`T *`). -/
inductive Kind where
  | shared
  | exclusive
  deriving DecidableEq, Repr

/-- A loan: the memory a reference borrows and how. -/
structure Loan where
  memory : Memory
  kind : Kind
  deriving DecidableEq, Repr

/-- **[BC-Stmt] Borrow facts.**

- `borrow r k p`: reference `r` now borrows place `p` with kind `k`.
- `reborrow r k s path`: `r` now borrows, with kind `k`, the memory at `path` through reference `s` (`[BC-Reborrow]`).
  Copying a checked pointer is a reborrow of all it points to.
- `derive r k sources`: `r` is what a call returned, and lives no longer than the arguments `sources` its signature names (`[BC-Call]`).
- `store r sources`: the references `sources` are put into the value `r` points to or is (`[BC-Store]`).
- `use r path` / `mutate r path`: the program reads or writes the memory at `path` through `r`.
- `returned r locals`: `r` leaves the function under a signature that lets it depend on `locals` only (`[BC-Lifetime]`).
- `read p` / `write p`: the program reads or assigns `p` directly.
  Assigning a place re-initializes it, and loses the value it held; changing a value in place, as `arena->reset()` does, is an exclusive `borrow` and a `mutate`.
- `move p`: the program moves out of `p`.
  Calling a consuming function such as `arena->destroy()` moves its receiver.
- `kill p`: `p` goes out of scope.
- `raw allowed`: an operation on a raw pointer, and whether it is in an unsafe block (`[BC-Unsafe]`).

Every place starts initialized, so a local declared without a value starts with a `move`.
A parameter that is a reference starts with a `borrow` of a local of its own, which stands for the caller's memory.

`defer` and `error defer` blocks are lowered before the checker runs (`B-Defer`), so the cleanup they register appears as ordinary `move` facts on every exit path.
That is how the checker honours Creek's Law 2: it sees exactly the code that runs, nothing hidden. -/
inductive Statement where
  | borrow (r : ReferenceId) (k : Kind) (p : Place)
  | reborrow (r : ReferenceId) (k : Kind) (source : ReferenceId) (path : List Nat := [])
  | derive (r : ReferenceId) (k : Kind) (sources : List ReferenceId)
  | store (r : ReferenceId) (sources : List ReferenceId)
  | use (r : ReferenceId) (path : List Nat := [])
  | mutate (r : ReferenceId) (path : List Nat := [])
  | returned (r : ReferenceId) (locals : List Nat)
  | read (p : Place)
  | write (p : Place)
  | move (p : Place)
  | kill (p : Place)
  | raw (allowed : Bool)
  deriving DecidableEq, Repr

/-- The references a statement needs to be valid. -/
def Statement.uses : Statement → List ReferenceId
  | .reborrow _ _ s _ => [s]
  | .derive _ _ sources => sources
  | .store r sources => r :: sources
  | .use r _ | .mutate r _ | .returned r _ => [r]
  | .borrow .. | .read _ | .write _ | .move _ | .kill _ | .raw _ => []

/-- The reference a statement gives a new value. -/
def Statement.defines : Statement → Option ReferenceId
  | .borrow r .. | .reborrow r .. | .derive r .. => some r
  | _ => none

/-- An access to memory: *deep* accesses (writes, moves, exclusive borrows, scope ends) conflict with every loan of overlapping memory; shallow ones (reads, shared borrows) conflict only with exclusive loans. -/
structure Access where
  memory : Memory
  deep : Bool

def Statement.access : Statement → Option Access
  | .borrow _ k p => some ⟨⟨none, p⟩, k == .exclusive⟩
  | .reborrow _ k s path => some ⟨⟨some s, path⟩, k == .exclusive⟩
  | .use r path => some ⟨⟨some r, path⟩, false⟩
  | .mutate r path => some ⟨⟨some r, path⟩, true⟩
  | .read p => some ⟨⟨none, p⟩, false⟩
  | .write p | .move p | .kill p => some ⟨⟨none, p⟩, true⟩
  | .derive .. | .store .. | .returned .. | .raw _ => none

/-- **[BC-XorMut] Aliasing XOR mutability.**

An access invalidates every loan it conflicts with: a deep access, every loan of overlapping memory; a shallow access, every exclusive loan of overlapping memory.
A reference that carries an invalidated loan must never be used again. -/
def Access.invalidates (a : Access) (l : Loan) : Bool :=
  a.memory.conflicts l.memory && (a.deep || l.kind == .exclusive)

/-! ## The dynamic semantics of borrow facts

To say what "sound" means, borrow facts get a run-time meaning: each reference carries loans and is valid until an access conflicts with one of them, and each place is either initialized or moved.
A run goes wrong when it uses an invalidated reference, uses a moved place, or loses a linear value.
-/

/-- What a reference carries: whether it may be written through, and every loan it depends on. -/
structure Held where
  kind : Kind
  loans : List Loan
  deriving DecidableEq, Repr

/-- The state of a run: what each reference carries and whether it is still valid, the places moved out of, and the linear places of the function (values of a linear type, which Creek spells `[[creek::must_consume]]`). -/
structure State where
  references : ReferenceId → Option Held
  valid : ReferenceId → Bool
  moved : List Place
  linear : List Place

def State.init (linear : List Place) : State :=
  { references := fun _ => none, valid := fun _ => false, moved := [], linear }

/-- The loans a reference carries. -/
def State.loans (state : State) (r : ReferenceId) : List Loan :=
  match state.references r with
  | some held => held.loans
  | none => []

def State.isExclusive (state : State) (r : ReferenceId) : Bool :=
  (state.references r).any (·.kind == .exclusive)

/-- Why a run or a check failed, with the rule tag it breaks. -/
inductive Failure where
  /-- `[BC-XorMut]`: a reference is used after a conflicting access invalidated it. -/
  | useInvalid (r : ReferenceId)
  /-- `[BC-Unbound]`: a reference is used before it borrows anything, or after it was handed on. -/
  | unbound (r : ReferenceId)
  /-- `[BC-Shared]`: memory is written, or borrowed exclusively, through a shared reference. -/
  | throughShared (r : ReferenceId)
  /-- `[BC-Lifetime]`: a reference leaves the function depending on a place its signature does not name. -/
  | escapes (r : ReferenceId) (p : Place)
  /-- `[BC-Unsafe]`: a raw pointer is used outside an unsafe block. -/
  | outsideUnsafe
  /-- `[V-Move]`: a moved place is read, borrowed or moved again. -/
  | useMoved (p : Place)
  /-- `[V-Move]`: a field of a moved place is assigned. -/
  | writeIntoMoved (p : Place)
  /-- `[BC-Consume]`: a linear resource is lost before it is consumed, at an exit, a scope's end or an assignment. -/
  | leak (p : Place)
  /-- `[BC-XorMut]`: the static checker found an access that invalidates a loan of a reference used later. -/
  | conflict (r : ReferenceId) (memory : Memory)
  deriving DecidableEq, Repr

def Failure.rule : Failure → String
  | .useInvalid _ | .conflict .. => "BC-XorMut"
  | .unbound _ => "BC-Unbound"
  | .throughShared _ => "BC-Shared"
  | .escapes .. => "BC-Lifetime"
  | .outsideUnsafe => "BC-Unsafe"
  | .useMoved _ | .writeIntoMoved _ => "V-Move"
  | .leak _ => "BC-Consume"

def Memory.render (m : Memory) : String :=
  match m.through with
  | none => s!"{m.path}"
  | some r => s!"{m.path} through r{r}"

def Failure.render : Failure → String
  | .useInvalid r => s!"reference r{r} is used after a conflicting access"
  | .unbound r => s!"reference r{r} is used before it borrows anything, or after it was handed on"
  | .throughShared r => s!"reference r{r} is shared, so nothing can be changed through it"
  | .escapes r p => s!"reference r{r} leaves the function but depends on {p}, which its signature does not name"
  | .outsideUnsafe => "a raw pointer is used outside an unsafe block"
  | .useMoved p => s!"place {p} is used after it was moved"
  | .writeIntoMoved p => s!"place {p} is assigned inside a moved value"
  | .leak p => s!"linear place {p} is lost here without being consumed; consume it first or `defer` its cleanup"
  | .conflict r memory => s!"this access to {memory.render} invalidates reference r{r}, which is used later"

/-- Validity after an access: a reference stays valid unless the access invalidates a loan it carries. -/
def invalidate (state : State) (a : Access) : ReferenceId → Bool :=
  fun r => state.valid r && !(state.loans r).any a.invalidates

/-- An unconsumed linear value that assigning `p`, or its scope ending, would lose. -/
def lostBy (state : State) (p : Place) : Option Place :=
  state.linear.find? fun l => p.isPrefixOf l && !state.moved.any (·.isPrefixOf l)

/-- A loan of a place the signature does not name.
A loan through a reference is not asked about, because that reference's own loans are carried too. -/
def Loan.escapes (locals : List Nat) (l : Loan) : Bool :=
  l.memory.through.isNone && !(l.memory.path.head?.any locals.contains)

/-- The checks every statement makes that do not depend on which references are valid.

**[BC-Shared]** Nothing is written, and nothing is borrowed exclusively, through a shared reference.

**[BC-Lifetime]** A reference that leaves the function depends only on what its signature names.
A parameter's lifetime is the local standing for the caller's memory, and a function's own locals are never named, so returning a reference to one is rejected.
A structure reached through a parameter leaves too, so storing a reference to a local in it is rejected the same way.

**[BC-Unsafe]** An operation on a raw pointer has to be in an unsafe block.
An unsafe block allows only that: checked references inside it obey every other rule. -/
def requirements (state : State) : Statement → Except Failure Unit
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
  | .reborrow _ k s _ =>
    if k == .exclusive && !state.isExclusive s then .error (.throughShared s) else .ok ()
  | .mutate r _ => if state.isExclusive r then .ok () else .error (.throughShared r)
  | .returned r locals =>
    match (state.loans r).find? (·.escapes locals) with
    | some l => .error (.escapes r l.memory.path)
    | none => .ok ()
  | .raw allowed => if allowed then .ok () else .error .outsideUnsafe
  | .use .. | .derive .. | .store .. => .ok ()

/-- Forget the loans of memory reached through `r`. -/
def Held.detach (r : ReferenceId) (held : Held) : Held :=
  { held with loans := held.loans.filter (·.memory.through != some r) }

/-- Give `r` a new value.

The loans taken through its old value are forgotten: nothing reaches that memory through `r` any more, so `r` cannot end them.
This is what lets a loop walk a list with `node = &node->next`. -/
def State.define (state : State) (r : ReferenceId) (held : Held) (valid : Bool) : State :=
  { state with
    references := fun q => if q = r then some (held.detach r) else (state.references q).map (·.detach r),
    valid := fun q => if q = r then valid else state.valid q }

/-- Hand references on: an exclusive one is gone afterwards, as a moved value is, and a shared one is copied. -/
def State.handOn (state : State) (sources : List ReferenceId) : State :=
  { state with references := fun q =>
      if sources.contains q && state.isExclusive q then none else state.references q }

/-- Put more loans into what `r` carries. -/
def State.extend (state : State) (r : ReferenceId) (held : Option Held) (loans : List Loan) (valid : Bool) : State :=
  { state with
    references := fun q => if q = r then held.map fun h => { h with loans := h.loans ++ loans } else state.references q,
    valid := fun q => if q = r then state.valid q && valid else state.valid q }

/-- **[BC-Exec] One statement's effect on the state.**

Shared by the dynamic semantics and the static checker.
It never reads `valid` to decide anything; it only updates it.

**[BC-Reborrow]** A reference made through another one carries a loan of the memory it was made from and every loan of the other.
Whatever ends the other therefore ends it, and so does using the other in a conflicting way.

**[BC-Call]** What a call returns carries every loan of the arguments its lifetime names, and none of the others.
An exclusive argument is handed on, so it cannot be used beside the result; the caller passes a reborrow to keep its own reference.
The result may be exclusive although an argument is shared: that is how an arena hands out many allocations at once, and the arena's own unsafe code answers for it.
A result that names no argument depends on nothing, which only unsafe code can promise.

**[BC-Store]** A value that references are stored into carries their loans as well as its own from then on. -/
def execute (state : State) (s : Statement) : Except Failure State :=
  match requirements state s with
  | .error e => .error e
  | .ok () =>
    let after := match s.access with
      | none => state
      | some a => { state with valid := invalidate state a }
    .ok (match s with
      | .borrow r k p => after.define r ⟨k, [⟨⟨none, p⟩, k⟩]⟩ true
      | .reborrow r k s path => after.define r ⟨k, ⟨⟨some s, path⟩, k⟩ :: after.loans s⟩ (after.valid s)
      | .derive r k sources =>
        (after.handOn sources).define r ⟨k, sources.flatMap after.loans⟩ (sources.all after.valid)
      | .store r sources =>
        (after.handOn sources).extend r (after.references r) (sources.flatMap after.loans) (sources.all after.valid)
      | .write p => { after with moved := state.moved.filter (fun q => !p.isPrefixOf q) }
      | .move p | .kill p => { after with moved := p :: state.moved }
      | .use .. | .mutate .. | .returned .. | .read _ | .raw _ => after)

/-- **[BC-Consume] Linear resources are consumed exactly once.**

At every exit of a function, every linear place must have been moved — consumed by a call such as `destroy()` or handed onward.
Consuming one twice is a use of a moved place (`[V-Move]`), and letting one go out of scope or assigning over it unconsumed is a leak. -/
def exitCheck (state : State) : Except Failure Unit :=
  match state.linear.find? (fun l => !state.moved.any (·.isPrefixOf l)) with
  | some l => .error (.leak l)
  | none => .ok ()

/-- A run of borrow facts along one path: it goes wrong exactly when it uses an invalidated or unbound reference, breaks a requirement, or leaks. -/
def run (state : State) : List Statement → Except Failure Unit
  | [] => exitCheck state
  | s :: rest =>
    match s.uses.find? (!state.valid ·) with
    | some r => .error (.useInvalid r)
    | none =>
      match execute state s with
      | .error e => .error e
      | .ok next => run next rest

/-! ## The checker on one path

The static checker cannot see which references are valid; it sees only what loans exist and which references the rest of the path will use.
Non-lexical lifetimes are exactly this: a loan matters only while a reference that carries it is still going to be used.
-/

/-- Whether `r` is used later on the path before it gets a new value. -/
def usedLater (r : ReferenceId) : List Statement → Bool
  | [] => false
  | s :: rest => s.uses.contains r || (s.defines != some r && usedLater r rest)

def usedReferences (trace : List Statement) : List ReferenceId := trace.flatMap Statement.uses

/-- **[BC-NLL] A loan lives until the last use of a reference that carries it.**

An access is allowed unless it invalidates a loan of a reference that is used later.
A loan whose references will not be used again does not block anything, however long they stay in scope.
A reborrow must also leave the reference it goes through valid, since the new reference depends on it. -/
def firstConflict (state : State) (s : Statement) (rest : List Statement) : Option Failure :=
  match s.access with
  | none => none
  | some a =>
    let ended := fun r => (state.loans r).any a.invalidates
    let kept := (usedReferences rest).filter fun r => s.defines != some r && usedLater r rest
    let through := match s with | .reborrow _ _ source _ => [source] | _ => []
    ((through ++ kept).find? ended).map (.conflict · a.memory)

/-- The checker along one path. -/
def checkPath (state : State) : List Statement → Except Failure Unit
  | [] => exitCheck state
  | s :: rest =>
    match s.uses.find? fun r => (state.references r).isNone with
    | some r => .error (.unbound r)
    | none =>
      match firstConflict state s rest with
      | some e => .error e
      | none =>
        match execute state s with
        | .error e => .error e
        | .ok next => checkPath next rest

/-! ## Soundness on a path -/

theorem usedLater_member {r : ReferenceId} {rest : List Statement} (h : usedLater r rest = true) :
    r ∈ usedReferences rest := by
  induction rest with
  | nil => simp [usedLater] at h
  | cons s rest ih =>
    simp only [usedLater, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
    simp only [usedReferences, List.flatMap_cons, List.mem_append]
    exact h.imp id fun h => ih h.2

theorem handOn_bound {state : State} {sources : List ReferenceId} {q : ReferenceId}
    (h : ((state.handOn sources).references q).isSome = true) : (state.references q).isSome = true := by
  simp only [State.handOn] at h
  split at h
  · cases h
  · exact h

/-- The invariant: every bound reference the rest of the path uses is still valid. -/
def Invariant (state : State) (trace : List Statement) : Prop :=
  ∀ r, usedLater r trace = true → (state.references r).isSome = true → state.valid r = true

theorem Invariant.init (linear : List Place) (trace : List Statement) : Invariant (State.init linear) trace := by
  intro r _ h
  simp [State.init] at h

/-- After a statement the checker accepts, the invariant holds for the rest of the path. -/
theorem execute_preserves {state next : State} {s : Statement} {rest : List Statement}
    (hinv : Invariant state (s :: rest)) (hbound : ∀ q ∈ s.uses, (state.references q).isSome = true)
    (hfree : firstConflict state s rest = none) (hexec : execute state s = .ok next) :
    Invariant next rest := by
  intro r hused hsome
  have usesValid : ∀ q ∈ s.uses, state.valid q = true := fun q hq =>
    hinv q (by simp [usedLater, hq]) (hbound q hq)
  have keepValid : s.defines ≠ some r → (state.references r).isSome = true → state.valid r = true := by
    intro hd hs
    exact hinv r (by simp [usedLater, hused, hd]) hs
  have keepAfter : ∀ a, s.access = some a → s.defines ≠ some r → (state.references r).isSome = true →
      invalidate state a r = true := by
    intro a ha hd hs
    simp only [firstConflict, ha, Option.map_eq_none_iff, List.find?_eq_none] at hfree
    have := hfree r (List.mem_append_right _
      (List.mem_filter.mpr ⟨usedLater_member hused, by simp [hd, hused]⟩))
    simp only [Bool.not_eq_true] at this
    simp [invalidate, keepValid hd hs, this]
  unfold execute at hexec
  split at hexec
  · cases hexec
  simp only [Except.ok.injEq] at hexec
  subst hexec
  cases s with
  | borrow r0 k p =>
    by_cases hr : r = r0
    · simp [State.define, hr]
    · simp only [State.define, hr, ↓reduceIte, Option.isSome_map] at hsome ⊢
      exact keepAfter _ rfl (by simp [Statement.defines, Ne.symm hr]) hsome
  | reborrow r0 k source path =>
    by_cases hr : r = r0
    · simp only [State.define, hr, ↓reduceIte, Statement.access]
      simp only [firstConflict, Statement.access, Option.map_eq_none_iff, List.find?_eq_none] at hfree
      have := hfree source (by simp)
      simp only [Bool.not_eq_true] at this
      simp [invalidate, usesValid source (by simp [Statement.uses]), this]
    · simp only [State.define, hr, ↓reduceIte, Option.isSome_map] at hsome ⊢
      exact keepAfter _ rfl (by simp [Statement.defines, Ne.symm hr]) hsome
  | derive r0 k sources =>
    by_cases hr : r = r0
    · simp only [State.define, hr, ↓reduceIte, Statement.access, List.all_eq_true]
      exact usesValid
    · simp only [State.define, hr, ↓reduceIte, Option.isSome_map] at hsome ⊢
      exact keepValid (by simp [Statement.defines, Ne.symm hr]) (handOn_bound hsome)
  | store r0 sources =>
    by_cases hr : r = r0
    · simp only [State.extend, State.handOn, hr, ↓reduceIte, Statement.access, Bool.and_eq_true, List.all_eq_true]
      exact ⟨usesValid r0 (by simp [Statement.uses]), fun q hq => usesValid q (by simp [Statement.uses, hq])⟩
    · simp only [State.extend, hr, ↓reduceIte] at hsome ⊢
      exact keepValid (by simp [Statement.defines]) (handOn_bound hsome)
  | use _ _ | mutate _ _ | read _ | write _ | move _ | kill _ =>
    exact keepAfter _ rfl (by simp [Statement.defines]) hsome
  | returned _ _ | raw _ => exact keepValid (by simp [Statement.defines]) hsome

/-- **[BC-Sound] The checker is sound on every path.**

If the checker accepts a path from a state satisfying the invariant — in particular from the initial state — then running the path never uses an invalidated or unbound reference, never breaks a requirement, and never leaks a linear resource. -/
theorem checkPath_sound (trace : List Statement) :
    ∀ state : State, Invariant state trace → checkPath state trace = .ok () → run state trace = .ok () := by
  induction trace with
  | nil => intro state _ h; simpa [checkPath, run] using h
  | cons s rest ih =>
    intro state hinv hcheck
    simp only [checkPath] at hcheck
    split at hcheck
    · cases hcheck
    rename_i hfind
    have hbound : ∀ q ∈ s.uses, (state.references q).isSome = true := by
      intro q hq
      have := List.find?_eq_none.mp hfind q hq
      cases h : state.references q <;> simp_all
    split at hcheck
    · cases hcheck
    rename_i hfree
    split at hcheck
    · cases hcheck
    rename_i next hexec
    have hvalid : s.uses.find? (!state.valid ·) = none := by
      rw [List.find?_eq_none]
      intro q hq
      simp [hinv q (by simp [usedLater, hq]) (hbound q hq)]
    simp only [run, hvalid, hexec]
    exact ih next (execute_preserves hinv hbound hfree hexec) hcheck

/-- Checking from the initial state is sound. -/
theorem checkPath_sound_init (linear : List Place) (trace : List Statement)
    (h : checkPath (State.init linear) trace = .ok ()) :
    run (State.init linear) trace = .ok () :=
  checkPath_sound trace _ (Invariant.init linear trace) h

/-! ## Exclusive loans are unaliased -/

/-- **[BC-NoAlias] No other loan overlaps a valid exclusive one.**

In every state a run reaches, when a valid reference carries an exclusive loan, any loan of overlapping memory that a valid reference carries is that same loan.
So two valid references that overlap exclusively were made from one borrow, one through the other, and using the outer one ends the inner (`[BC-Reborrow]`).
This is what lets `std/borrow` stamp `no_alias` and `alias_scope` on exclusive references for the optimizer: within the loan, the reference is the only way to reach that memory.
What a call returns is only as unaliased as its signature promises (`[BC-Call]`). -/
def Separate (state : State) : Prop :=
  ∀ r1 r2 l1 l2, state.valid r1 = true → state.valid r2 = true →
    l1 ∈ state.loans r1 → l2 ∈ state.loans r2 → l1.kind = .exclusive →
    l1.memory.conflicts l2.memory = true → l1 = l2

theorem Separate.init (linear : List Place) : Separate (State.init linear) := by
  intro r1 _ _ _ h
  simp [State.init] at h

/-- A valid reference carrying `l`. -/
def State.Carries (state : State) (l : Loan) : Prop := ∃ q, state.valid q = true ∧ l ∈ state.loans q

/-- A step keeps `[BC-NoAlias]` when every loan carried after it was carried before it, or is one new loan that no conflicting loan survives. -/
theorem separate_of_carried {before next : State} (h : Separate before) (new : Loan)
    (hnew : ∀ l, before.Carries l → new.memory.conflicts l.memory = true →
      new.kind ≠ .exclusive ∧ l.kind ≠ .exclusive)
    (hcarried : ∀ l, next.Carries l → before.Carries l ∨ l = new) : Separate next := by
  intro r1 r2 l1 l2 hv1 hv2 hm1 hm2 hk hc
  rcases hcarried l1 ⟨r1, hv1, hm1⟩ with ⟨q1, hq1, hl1⟩ | rfl
  · rcases hcarried l2 ⟨r2, hv2, hm2⟩ with ⟨q2, hq2, hl2⟩ | rfl
    · exact h q1 q2 l1 l2 hq1 hq2 hl1 hl2 hk hc
    · exact absurd hk (hnew l1 ⟨q1, hq1, hl1⟩ (Memory.conflicts_comm .. ▸ hc)).2
  · rcases hcarried l2 ⟨r2, hv2, hm2⟩ with hold | rfl
    · exact absurd hk (hnew l2 hold hc).1
    · rfl

/-- The same, when nothing new is carried. -/
theorem separate_of_subset {before next : State} (h : Separate before)
    (hcarried : ∀ l, next.Carries l → before.Carries l) : Separate next := by
  intro r1 r2 l1 l2 hv1 hv2 hm1 hm2 hk hc
  obtain ⟨q1, hq1, hl1⟩ := hcarried l1 ⟨r1, hv1, hm1⟩
  obtain ⟨q2, hq2, hl2⟩ := hcarried l2 ⟨r2, hv2, hm2⟩
  exact h q1 q2 l1 l2 hq1 hq2 hl1 hl2 hk hc

theorem define_loans {state : State} {r q : ReferenceId} {held : Held} {valid : Bool} {l : Loan}
    (h : l ∈ (state.define r held valid).loans q) :
    (q = r ∧ l ∈ held.loans) ∨ (q ≠ r ∧ l ∈ state.loans q) := by
  by_cases hq : q = r
  · simp only [State.loans, State.define, hq, ↓reduceIte, Held.detach, List.mem_filter] at h
    exact .inl ⟨hq, h.1⟩
  · simp only [State.loans, State.define, hq, ↓reduceIte] at h
    refine .inr ⟨hq, ?_⟩
    simp only [State.loans]
    cases hr : state.references q with
    | none => simp [hr] at h
    | some held => simp only [hr, Option.map_some, Held.detach, List.mem_filter] at h; exact h.1

theorem handOn_loans {state : State} {sources : List ReferenceId} {q : ReferenceId} {l : Loan}
    (h : l ∈ (state.handOn sources).loans q) : l ∈ state.loans q := by
  simp only [State.loans, State.handOn] at h ⊢
  split at h
  · rename_i heq
    split at heq
    · cases heq
    · simpa [heq] using h
  · cases h

/-- Validity only shrinks through an access, and a surviving reference carries no loan the access invalidates. -/
theorem separate_invalidate {state : State} (h : Separate state) (a : Access) :
    Separate { state with valid := invalidate state a } :=
  separate_of_subset h fun l ⟨q, hv, hl⟩ => by
    simp only [invalidate, Bool.and_eq_true] at hv
    exact ⟨q, hv.1, hl⟩

theorem survivor_not_invalidated {state : State} {a : Access} {l : Loan}
    (h : ({ state with valid := invalidate state a } : State).Carries l) : a.invalidates l = false := by
  obtain ⟨q, hv, hl⟩ := h
  simp only [invalidate, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hv
  simpa using hv.2 l hl

theorem execute_separate {state next : State} {s : Statement} (h : Separate state)
    (hexec : execute state s = .ok next) : Separate next := by
  unfold execute at hexec
  split at hexec
  · cases hexec
  simp only [Except.ok.injEq] at hexec
  subst hexec
  -- A new loan's own access ended everything that conflicts with it.
  have fresh : ∀ (m : Memory) (k : Kind) l,
      ({ state with valid := invalidate state ⟨m, k == .exclusive⟩ } : State).Carries l →
      m.conflicts l.memory = true → k ≠ .exclusive ∧ l.kind ≠ .exclusive := by
    intro m k l hl hc
    have := survivor_not_invalidated hl
    simp only [Access.invalidates, hc, Bool.true_and, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
    exact this
  cases s with
  | borrow r0 k p =>
    refine separate_of_carried (separate_invalidate h _) ⟨⟨none, p⟩, k⟩ (fresh _ k) ?_
    rintro l ⟨q, hv, hl⟩
    rcases define_loans hl with ⟨_, hl⟩ | ⟨hq, hl⟩
    · exact .inr (by simpa using hl)
    · exact .inl ⟨q, by simpa [State.define, Statement.access, hq] using hv, hl⟩
  | reborrow r0 k source path =>
    refine separate_of_carried (separate_invalidate h _) ⟨⟨some source, path⟩, k⟩ (fresh _ k) ?_
    rintro l ⟨q, hv, hl⟩
    rcases define_loans hl with ⟨hq, hl⟩ | ⟨hq, hl⟩
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact .inr rfl
      · exact .inl ⟨source, by simpa [State.define, Statement.access, hq] using hv, hl⟩
    · exact .inl ⟨q, by simpa [State.define, Statement.access, hq] using hv, hl⟩
  | derive r0 k sources =>
    refine separate_of_subset h ?_
    rintro l ⟨q, hv, hl⟩
    rcases define_loans hl with ⟨hq, hl⟩ | ⟨hq, hl⟩
    · obtain ⟨source, hs, hl⟩ := List.mem_flatMap.mp hl
      simp only [State.define, hq, ↓reduceIte, List.all_eq_true] at hv
      exact ⟨source, hv source hs, hl⟩
    · exact ⟨q, by simpa [State.define, State.handOn, Statement.access, hq] using hv, handOn_loans hl⟩
  | store r0 sources =>
    refine separate_of_subset h ?_
    rintro l ⟨q, hv, hl⟩
    by_cases hq : q = r0
    · subst hq
      simp only [State.extend, State.handOn, Statement.access, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hv
      simp only [State.loans, State.extend, Statement.access, ↓reduceIte] at hl
      cases hr : state.references q with
      | none => simp [hr] at hl
      | some held =>
        simp only [hr, Option.map_some, List.mem_append] at hl
        rcases hl with hl | hl
        · exact ⟨q, hv.1, by simpa [State.loans, hr] using hl⟩
        · obtain ⟨source, hs, hl⟩ := List.mem_flatMap.mp hl
          exact ⟨source, hv.2 source hs, by simpa [State.loans] using hl⟩
    · refine ⟨q, by simpa [State.extend, State.handOn, Statement.access, hq] using hv, handOn_loans (sources := sources) ?_⟩
      simpa [State.loans, State.extend, Statement.access, hq] using hl
  | use _ _ | mutate _ _ | read _ | write _ | move _ | kill _ =>
    exact separate_of_subset (separate_invalidate h _) fun l hl => hl
  | returned _ _ | raw _ => exact h

/-- Every state a dynamic run passes through keeps `[BC-NoAlias]`. -/
theorem separate_along (trace : List Statement) :
    ∀ state, Separate state → ∀ last, trace.foldlM execute state = .ok last → Separate last := by
  induction trace with
  | nil =>
    intro state h last hf
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at hf
    exact hf ▸ h
  | cons s rest ih =>
    intro state h last hf
    simp only [List.foldlM, bind, Except.bind] at hf
    cases hs : execute state s with
    | error e => simp [hs] at hf
    | ok next =>
      simp only [hs] at hf
      exact ih next (execute_separate h hs) last hf

/-! ## The checker on a control-flow graph

A function's borrow facts form a graph of blocks.
The checker runs three dataflow analyses over it and then checks every statement against their results:

- **liveness** (backward, may): which references some path still uses;
- **loans** (forward, may): which loans, and which kinds, each reference may have;
- **moves** (forward): which places some path has moved (*may-moved*) and which every path has moved (*must-moved*), and which references every path has bound.

An analysis answer at a point covers every path to that point, so whatever `checkPath` would reject on some path, `checkBody` rejects too (`[BC-CFG]`).
When every reference always has the same kind, as a pointer's type gives it, `checkBody` rejects nothing else.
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
  union s.uses (live.filter fun r => s.defines != some r)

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

/-- The forward facts at a point: possible loans and kinds, may-moved and must-moved places, and the references every path has bound.
`mustMoved` and `mustBound` are `none` for "every place" at points no path reaches yet. -/
structure Facts where
  loans : List (ReferenceId × Loan) := []
  kinds : List (ReferenceId × Kind) := []
  mayMoved : List Place := []
  mustMoved : Option (List Place) := none
  mustBound : Option (List ReferenceId) := none
  deriving BEq, Repr

def intersectKnown {α : Type} [BEq α] : Option (List α) → Option (List α) → Option (List α)
  | none, y => y
  | x, none => x
  | some xs, some ys => some (xs.filter ys.contains)

def Facts.join (a b : Facts) : Facts :=
  { loans := union a.loans b.loans, kinds := union a.kinds b.kinds, mayMoved := union a.mayMoved b.mayMoved,
    mustMoved := intersectKnown a.mustMoved b.mustMoved, mustBound := intersectKnown a.mustBound b.mustBound }

def Facts.entry : Facts := { mustMoved := some [], mustBound := some [] }

/-- `State.define` on facts. -/
def Facts.define (f : Facts) (r : ReferenceId) (k : Kind) (loans : List Loan) : Facts :=
  { f with loans := (union (f.loans.filter (·.1 != r)) (loans.map (r, ·))).filter (·.2.memory.through != some r),
           kinds := union (f.kinds.filter (·.1 != r)) [(r, k)],
           mustBound := f.mustBound.map (union [r]) }

/-- `State.handOn` on facts: a source that may be exclusive may be gone, and one that is never shared keeps nothing. -/
def Facts.handOn (f : Facts) (sources : List ReferenceId) : Facts :=
  let gone := fun r => sources.contains r && f.kinds.contains (r, .exclusive)
  let kept := fun r => !gone r || f.kinds.contains (r, .shared)
  { f with loans := f.loans.filter (kept ·.1),
           kinds := f.kinds.filter fun (r, k) => !(sources.contains r && k == .exclusive),
           mustBound := f.mustBound.map (·.filter (!gone ·)) }

/-- Every loan the references may carry. -/
def Facts.loansOf (f : Facts) (sources : List ReferenceId) : List Loan :=
  (f.loans.filter (sources.contains ·.1)).map (·.2)

/-- Forward transfer of the facts through one statement, mirroring `execute`. -/
def Facts.step (f : Facts) (s : Statement) : Facts :=
  match s with
  | .borrow r k p => f.define r k [⟨⟨none, p⟩, k⟩]
  | .reborrow r k s path => f.define r k (⟨⟨some s, path⟩, k⟩ :: f.loansOf [s])
  | .derive r k sources => (f.handOn sources).define r k (f.loansOf sources)
  | .store r sources =>
    -- `r` itself is not handed on, even when it is stored into itself.
    let next := f.handOn (sources.filter (· != r))
    { next with loans := union next.loans ((f.loansOf sources).map (r, ·)) }
  | .write p =>
    { f with mayMoved := f.mayMoved.filter (fun q => !p.isPrefixOf q),
             mustMoved := f.mustMoved.map (·.filter (fun q => !p.isPrefixOf q)) }
  | .move p | .kill p =>
    { f with mayMoved := union [p] f.mayMoved, mustMoved := f.mustMoved.map (union [p]) }
  | .use .. | .mutate .. | .returned .. | .read _ | .raw _ => f

/-- The facts at the start of each block, as a fixpoint.

Each round joins what it finds into what is known, so possible facts only grow and certain ones only shrink. -/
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
      (b.predecessors j).foldl (fun acc k => acc.join (outputOf inputs k)) (inputs[j]?.getD {})
  let size := (b.blocks.flatMap fun (statements, _) => statements).length + 1
  let rec go : Nat → List Facts → List Facts
    | 0, inputs => inputs
    | fuel + 1, inputs => let inputs' := stepFacts inputs; if inputs' == inputs then inputs else go fuel inputs'
  go (n * (size + 5) * size + 2) ((List.range n).map fun j => if j == 0 then Facts.entry else {})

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
  let unbound := (s.uses.find? fun r => !(f.mustBound.getD []).contains r).map Failure.unbound
  let conflict := match s.access with
    | none => none
    | some a =>
      let needed := fun r => (s.defines != some r && liveAfter.contains r) ||
        (match s with | .reborrow _ _ source _ => r == source | _ => false)
      (f.loans.find? fun (r, l) => needed r && a.invalidates l).map fun (r, _) => Failure.conflict r a.memory
  let shared := fun r => if f.kinds.contains (r, .shared) then some (Failure.throughShared r) else none
  let lost := fun (p : Place) =>
    (linear.find? fun l => p.isPrefixOf l && !(f.mustMoved.getD []).any (·.isPrefixOf l)).map Failure.leak
  let required := match s with
    | .borrow _ _ p | .read p | .move p =>
      if f.mayMoved.any (conflicts p) then some (Failure.useMoved p) else none
    | .write p =>
      if f.mayMoved.any (fun q => q.isPrefixOf p && q != p) then some (Failure.writeIntoMoved p) else lost p
    | .kill p => lost p
    | .reborrow _ k s _ => if k == .exclusive then shared s else none
    | .mutate r _ => shared r
    | .returned r locals =>
      ((f.loansOf [r]).find? (·.escapes locals)).map fun l => Failure.escapes r l.memory.path
    | .raw allowed => if allowed then none else some .outsideUnsafe
    | .use .. | .derive .. | .store .. => none
  unbound <|> conflict <|> required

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
    body := straight [.borrow 1 .shared arena, .borrow 2 .exclusive arena, .mutate 2, .use 1, .move arena] [arena],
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
    body := { blocks := [([.write x], [2]), ([.move x], [2]), ([.read x], [])] } },
  -- Reborrowing.
  { name := "reborrow_then_parent_then_child",
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .exclusive 1 [0], .mutate 1, .use 2],
    rejectRule := some "BC-XorMut" },
  { name := "parent_is_usable_after_the_reborrow_ends",
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .exclusive 1 [0], .mutate 2, .mutate 1] },
  { name := "disjoint_fields_through_one_reference",
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .exclusive 1 [0], .reborrow 3 .exclusive 1 [1],
      .mutate 2, .mutate 3, .mutate 1] },
  { name := "same_field_reborrowed_twice",
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .exclusive 1 [0], .reborrow 3 .exclusive 1 [0], .mutate 2],
    rejectRule := some "BC-XorMut" },
  { name := "parent_read_beside_a_shared_reborrow",
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .shared 1, .use 1, .use 2] },
  { name := "parent_written_beside_a_shared_reborrow",
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .shared 1, .mutate 1, .use 2],
    rejectRule := some "BC-XorMut" },
  { name := "owner_written_while_a_reborrow_lives",
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .shared 1 [0], .write x, .use 2],
    rejectRule := some "BC-XorMut" },
  { name := "write_through_a_shared_reference",
    body := straight [.borrow 1 .shared x, .mutate 1], rejectRule := some "BC-Shared" },
  { name := "exclusive_reborrow_of_a_shared_reference",
    body := straight [.borrow 1 .shared x, .reborrow 2 .exclusive 1], rejectRule := some "BC-Shared" },
  { name := "reference_rebound_with_another_kind",
    body := straight [.borrow 1 .shared x, .borrow 1 .exclusive x, .mutate 1] },
  { name := "reference_holding_a_loan_of_itself",
    -- Storing a reborrow of `1` into `1` leaves `1` locked: borrowing through it again ends it.
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .exclusive 1 [0], .store 1 [2], .reborrow 3 .exclusive 1 [0]],
    rejectRule := some "BC-XorMut" },
  { name := "list_walk",
    -- `while (...) { node->value = 0; node = &node->next; }`
    body := { blocks := [([.borrow 1 .exclusive x], [1]),
                         ([.mutate 1 [0], .reborrow 1 .exclusive 1 [1]], [1, 2]),
                         ([.write x], [])] } },
  { name := "list_walk_that_keeps_the_previous_node",
    -- `previous` stays usable: `node` was made through the old `node`, and `previous` from it before.
    body := { blocks := [([.borrow 1 .exclusive x, .reborrow 2 .exclusive 1], [1]),
                         ([.reborrow 1 .exclusive 2 [1], .mutate 2 [0], .mutate 1 [0], .reborrow 2 .exclusive 1],
                          [1, 2]),
                         ([.mutate 2], [])] } },
  { name := "list_owner_written_during_the_walk",
    body := { blocks := [([.borrow 1 .exclusive x], [1]),
                         ([.write x, .reborrow 1 .exclusive 1 [1]], [1, 2]), ([], [])] },
    rejectRule := some "BC-XorMut" },
  -- Calls.
  { name := "result_lives_as_long_as_its_argument",
    body := straight [.borrow 1 .shared x, .derive 2 .shared [1], .write x, .use 2],
    rejectRule := some "BC-XorMut" },
  { name := "result_does_not_borrow_an_argument_it_does_not_name",
    body := straight [.borrow 1 .shared x, .borrow 2 .shared [2], .derive 3 .shared [1], .write [2], .use 3] },
  { name := "result_may_borrow_either_argument",
    body := straight [.borrow 1 .shared x, .borrow 2 .shared [2], .derive 3 .shared [1, 2], .write [2], .use 3],
    rejectRule := some "BC-XorMut" },
  { name := "exclusive_argument_is_handed_on",
    body := straight [.borrow 1 .exclusive x, .derive 2 .exclusive [1], .use 1],
    rejectRule := some "BC-Unbound" },
  { name := "handed_on_reference_no_longer_holds_its_loan",
    -- The write is fine; the use after handing on is what is wrong.
    body := straight [.borrow 1 .exclusive x, .derive 2 .exclusive [1], .write x, .use 1],
    rejectRule := some "BC-Unbound" },
  { name := "shared_argument_is_copied",
    body := straight [.borrow 1 .shared x, .derive 2 .shared [1], .use 1, .use 2] },
  { name := "caller_keeps_its_reference_by_reborrowing",
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .exclusive 1, .derive 3 .exclusive [2],
      .mutate 3, .mutate 1] },
  { name := "caller_uses_its_reference_while_the_result_lives",
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .exclusive 1, .derive 3 .exclusive [2],
      .mutate 1, .mutate 3], rejectRule := some "BC-XorMut" },
  -- References in values, and references that leave.
  { name := "stored_reference_outlives_its_local",
    body := straight [.borrow 1 .exclusive x, .borrow 2 .shared [2], .store 1 [2], .kill [2], .use 1],
    rejectRule := some "BC-XorMut" },
  { name := "stored_reference_ends_with_its_holder",
    body := straight [.borrow 1 .exclusive x, .borrow 2 .shared [2], .store 1 [2], .use 1, .kill [2]] },
  { name := "returns_a_reference_to_a_local",
    body := straight [.borrow 1 .shared [2], .returned 1 []], rejectRule := some "BC-Lifetime" },
  { name := "returns_a_field_of_its_parameter",
    body := straight [.borrow 1 .exclusive x, .reborrow 2 .exclusive 1 [0], .returned 2 [0]] },
  { name := "returns_a_parameter_its_signature_does_not_name",
    body := straight [.borrow 1 .shared x, .borrow 2 .shared [2], .derive 3 .shared [1, 2], .returned 3 [0]],
    rejectRule := some "BC-Lifetime" },
  { name := "returns_the_wrong_reference_on_one_branch",
    body := { blocks := [([.borrow 1 .shared x], [1, 2]), ([.borrow 1 .shared [2]], [3]), ([], [3]),
                         ([.returned 1 [0]], [])] },
    rejectRule := some "BC-Lifetime" },
  { name := "local_stored_into_the_callers_structure",
    body := straight [.borrow 1 .exclusive x, .borrow 2 .shared [2], .store 1 [2], .returned 1 [0]],
    rejectRule := some "BC-Lifetime" },
  -- Unsafe blocks.
  { name := "raw_pointer_in_an_unsafe_block", body := straight [.raw true] },
  { name := "raw_pointer_in_checked_code", body := straight [.raw false], rejectRule := some "BC-Unsafe" },
  { name := "unsafe_does_not_switch_the_other_rules_off",
    body := straight [.borrow 1 .shared x, .raw true, .write x, .use 1], rejectRule := some "BC-XorMut" },
  -- Arenas: each call borrows the arena shared and derives an exclusive allocation from that.
  { name := "arena_hands_out_exclusive_allocations",
    body := straight [.borrow 1 .shared arena, .derive 2 .exclusive [1], .borrow 3 .shared arena,
      .derive 4 .exclusive [3], .mutate 2, .mutate 4, .move arena] [arena] },
  { name := "arena_allocation_used_after_reset",
    body := straight [.borrow 1 .shared arena, .derive 2 .exclusive [1], .borrow 3 .exclusive arena, .mutate 3,
      .use 2, .move arena] [arena], rejectRule := some "BC-XorMut" },
  { name := "arena_reallocated_after_reset",
    body := straight [.borrow 1 .shared arena, .derive 2 .exclusive [1], .mutate 2, .borrow 3 .exclusive arena,
      .mutate 3, .borrow 1 .shared arena, .derive 2 .exclusive [1], .mutate 2, .move arena] [arena] },
  { name := "arena_allocation_returned_past_destroy",
    body := straight [.borrow 1 .shared arena, .derive 2 .exclusive [1], .move arena, .returned 2 []] [arena],
    rejectRule := some "BC-XorMut" },
  { name := "arena_scope_ends_its_allocations",
    -- `ArenaScope` holds an exclusive borrow of the arena, and its end is a write through it.
    body := straight [.borrow 1 .exclusive arena, .reborrow 2 .shared 1, .derive 3 .exclusive [2], .mutate 3,
      .mutate 1, .move arena] [arena] },
  { name := "arena_scope_allocation_used_after_the_scope",
    body := straight [.borrow 1 .exclusive arena, .reborrow 2 .shared 1, .derive 3 .exclusive [2],
      .mutate 1, .use 3, .move arena] [arena], rejectRule := some "BC-XorMut" } ]

#guard examples.all Example.passes

/-! ## Facts as JSON

`borrow-reference` and `std/borrow` exchange facts as JSON, so a frontend's facts can be checked by both and the verdicts compared (`[BC-Lockstep]`):

```
{ "linear": [[1]],
  "blocks": [ { "statements": [["borrow", 1, "shared", [1]], ["use", 1], ["move", [1]]],
                "successors": [] } ] }
```

The statements are `["borrow", r, kind, place]`, `["reborrow", r, kind, source, path]`, `["derive", r, kind, [sources]]`, `["store", r, [sources]]`, `["use", r, path]`, `["mutate", r, path]`, `["returned", r, [locals]]`, `["read", place]`, `["write", place]`, `["move", place]`, `["kill", place]` and `["raw", allowed]`.
The path of a `use` or a `mutate` may be left out when it is empty.
-/

open Lean in
def statementOfJson (j : Json) : Except String Statement := do
  let elements ← j.getArr?
  let element := fun (k : Nat) => elements[k]?.getD Json.null
  let numbers := fun (k : Nat) => do (← (element k).getArr?).toList.mapM (·.getNat?)
  let reference := (element 1).getNat?
  let kind := match (element 2).getStr? with
    | .ok "shared" => pure Kind.shared
    | .ok "exclusive" => pure Kind.exclusive
    | _ => throw "borrow kind must be \"shared\" or \"exclusive\""
  let path := if elements.size == 2 then pure [] else numbers 2
  let sized := fun (sizes : List Nat) (statement : Except String Statement) =>
    if sizes.contains elements.size then statement else throw s!"wrong number of parts in {j.compress}"
  match (element 0).getStr? with
  | .ok "borrow" => sized [4] do pure (.borrow (← reference) (← kind) (← numbers 3))
  | .ok "reborrow" => sized [5] do pure (.reborrow (← reference) (← kind) (← (element 3).getNat?) (← numbers 4))
  | .ok "derive" => sized [4] do pure (.derive (← reference) (← kind) (← numbers 3))
  | .ok "store" => sized [3] do pure (.store (← reference) (← numbers 2))
  | .ok "use" => sized [2, 3] do pure (.use (← reference) (← path))
  | .ok "mutate" => sized [2, 3] do pure (.mutate (← reference) (← path))
  | .ok "returned" => sized [3] do pure (.returned (← reference) (← numbers 2))
  | .ok "read" => sized [2] do pure (.read (← numbers 1))
  | .ok "write" => sized [2] do pure (.write (← numbers 1))
  | .ok "move" => sized [2] do pure (.move (← numbers 1))
  | .ok "kill" => sized [2] do pure (.kill (← numbers 1))
  | .ok "raw" => sized [2] do pure (.raw (← (element 1).getBool?))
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
/-- A statement in the form `statementOfJson` reads. -/
def statementToJson (s : Statement) : Json :=
  let numbers := fun (xs : List Nat) => toJson xs
  let kind := fun (k : Kind) => toJson (match k with | .shared => "shared" | .exclusive => "exclusive")
  .arr <| match s with
  | .borrow r k p => #["borrow", toJson r, kind k, numbers p]
  | .reborrow r k source path => #["reborrow", toJson r, kind k, toJson source, numbers path]
  | .derive r k sources => #["derive", toJson r, kind k, numbers sources]
  | .store r sources => #["store", toJson r, numbers sources]
  | .use r path => #["use", toJson r, numbers path]
  | .mutate r path => #["mutate", toJson r, numbers path]
  | .returned r locals => #["returned", toJson r, numbers locals]
  | .read p => #["read", numbers p]
  | .write p => #["write", numbers p]
  | .move p => #["move", numbers p]
  | .kill p => #["kill", numbers p]
  | .raw allowed => #["raw", toJson allowed]

open Lean in
/-- A body in the form `bodyOfJson` reads. -/
def bodyToJson (b : Body) : Json :=
  .mkObj [("linear", toJson b.linear), ("blocks", .arr (b.blocks.toArray.map fun (statements, successors) =>
    .mkObj [("statements", .arr (statements.toArray.map statementToJson)), ("successors", toJson successors)]))]

open Lean in
/-- Whether a statement's text is read as `statement`, and `statement` is written as text that reads the same. -/
def readsAs (text : String) (statement : Statement) : Bool :=
  (Json.parse text >>= statementOfJson).toOption == some statement &&
    (statementOfJson (statementToJson statement)).toOption == some statement

#guard readsAs "[\"borrow\", 1, \"shared\", [1, 0]]" (.borrow 1 .shared [1, 0])
#guard readsAs "[\"reborrow\", 2, \"exclusive\", 1, [0]]" (.reborrow 2 .exclusive 1 [0])
#guard readsAs "[\"derive\", 3, \"exclusive\", [1, 2]]" (.derive 3 .exclusive [1, 2])
#guard readsAs "[\"store\", 1, [2]]" (.store 1 [2])
#guard readsAs "[\"use\", 1]" (.use 1)
#guard readsAs "[\"use\", 1, [0]]" (.use 1 [0])
#guard readsAs "[\"mutate\", 1]" (.mutate 1)
#guard readsAs "[\"mutate\", 1, [2]]" (.mutate 1 [2])
#guard readsAs "[\"returned\", 1, [0]]" (.returned 1 [0])
#guard readsAs "[\"read\", [1]]" (.read [1])
#guard readsAs "[\"write\", [1]]" (.write [1])
#guard readsAs "[\"move\", [1]]" (.move [1])
#guard readsAs "[\"kill\", [1]]" (.kill [1])
#guard readsAs "[\"raw\", false]" (.raw false)
open Lean in
#guard (Json.parse "[\"use\", 1, [0], 3]" >>= statementOfJson).toOption.isNone

open Lean in
#guard ((Json.parse "{\"linear\": [[1]], \"blocks\": [{\"statements\": [[\"borrow\", 1, \"shared\", [1]], [\"use\", 1], [\"move\", [1]]], \"successors\": []}]}").toOption.bind
  (bodyOfJson · |>.toOption)).any fun body => body.blocks == [([.borrow 1 .shared [1], .use 1, .move [1]], [])] && body.linear == [[1]]

#guard examples.all fun e => (bodyOfJson (bodyToJson e.body)).toOption.any fun body =>
  body.blocks == e.body.blocks && body.linear == e.body.linear

end Doir.Borrow
