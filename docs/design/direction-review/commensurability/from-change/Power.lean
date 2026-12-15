import Dao.Core.Guarantee

/-!
One structure, many assignments of control. A goal may be met early.
There is no success by attempting a disabled action. Every remaining
outcome of a chosen action has to be covered, with a new decision at
the next state. Invariant goals survive all further steps.
-/
set_option autoImplicit false
namespace Change

open Dao.Core.Unfolding
open Dao.Core.Guarantee (Can)

universe u
variable {S A B : Type u} (P : Process S A)

def system : Dao.Core.Guarantee.System S A PUnit PUnit where
  move _ := P
  ask _ _ := True

def Plays (s : S) (a : A) (q : S → Prop) : Prop :=
  Enabled P s a ∧ ∀ t, P.step s a t → q t

def Win (p : S → Prop) : Nat → S → Prop
  | 0, s => p s
  | n+1, s => p s ∨ Can (system P) PUnit.unit s (Win p n)

theorem next (p : S → Prop) (s : S) (n : Nat) :
    Win P p (n+1) s ↔ p s ∨ ∃ a, Plays P s a (Win P p n) := Iff.rfl

theorem now {s : S} {p : S → Prop} (h : p s) (n : Nat) : Win P p n s := by
  cases n with
  | zero => exact h
  | succ n => exact Or.inl h

/-- Motion without control. -/
def drift (r : S → S → Prop) : Process S PUnit.{u+1} := ⟨fun s _ t => r s t⟩

/-- Control of every edge. Only existing edges are enabled. -/
def steer (r : S → S → Prop) : Process S S := ⟨fun s a t => r s a ∧ t = a⟩

/-- There is no promise about who gets to choose, given just the edges. -/
def Realises (r : S → S → Prop) := ∀ s t, stepRel P s t ↔ r s t

theorem driftEdges (r : S → S → Prop) : Realises (drift r) r :=
  fun _ _ => ⟨fun ⟨_,h⟩ => h, fun h => ⟨PUnit.unit,h⟩⟩

theorem steerEdges (r : S → S → Prop) : Realises (steer r) r := by
  intro s t
  exact ⟨fun ⟨a,h,e⟩ => e.symm ▸ h, fun h => ⟨t,h,rfl⟩⟩

variable {P} {r : S → S → Prop} {p : S → Prop} {x y : S}

theorem driftNext {n : Nat} :
    Win (drift r) p (n+1) x ↔
      p x ∨ ((∃ y, r x y) ∧ ∀ y, r x y → Win (drift r) p n y) := by
  rw [next]
  exact or_congr Iff.rfl ⟨fun ⟨_,h⟩ => h, fun h => ⟨PUnit.unit,h⟩⟩

theorem steerNext {n : Nat} :
    Win (steer r) p (n+1) x ↔ p x ∨ ∃ y, r x y ∧ Win (steer r) p n y := by
  rw [next]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨a,⟨t,e,eq⟩,h⟩
    exact ⟨a,e,h a ⟨e,rfl⟩⟩
  · rintro ⟨a,e,h⟩
    exact ⟨a,⟨a,e,rfl⟩,fun _ edge => edge.2.symm ▸ h⟩

/-- Sharp bounds for a fixed edge relation, including dead ends. -/
theorem sandwich (edges : Realises P r) (p : S → Prop) (x : S) (n : Nat) :
    (Win (drift r) p n x → Win P p n x) ∧
    (Win P p n x → Win (steer r) p n x) := by
  induction n generalizing x with
  | zero => exact ⟨id,id⟩
  | succ n ih =>
    rw [driftNext, next, steerNext]
    constructor
    · rintro (h | ⟨⟨y,e⟩,all⟩)
      · exact .inl h
      obtain ⟨a,path⟩ := (edges x y).mpr e
      exact .inr ⟨a,⟨y,path⟩,fun t st => (ih t).1 (all t ((edges x t).mp ⟨a,st⟩))⟩
    · rintro (h | ⟨a,⟨y,e⟩,all⟩)
      · exact .inl h
      exact .inr ⟨y,(edges x y).mp ⟨a,e⟩,(ih y).2 (all y e)⟩

theorem driftLater (hp : Invariant (drift r) p) (n : Nat) :
    Invariant (drift r) (Win (drift r) p n) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    intro s a t e win
    rcases driftNext.mp win with h | ⟨_,all⟩
    · exact now _ (hp s a t e h) _
    apply driftNext.mpr
    cases n with
    | zero => exact .inl (all t e)
    | succ n =>
      rcases driftNext.mp (all t e) with h | ⟨on,_⟩
      · exact .inl h
      exact .inr ⟨on, fun u tu => ih t PUnit.unit u tu (all t e)⟩

/-- An enabled action cannot cut off all predecessors of any
actual next state. This test uses only action outcomes and reach. -/
def Covered (P : Process S A) :=
  ∀ s a, Enabled P s a → ∀ t, stepRel P s t →
    ∃ u, P.step s a u ∧ Reach P u t

def Neutral (P : Process S A) :=
  ∀ p, Invariant P p → ∀ n s, Win P p n s → Win (drift (stepRel P)) p n s

theorem erasedInv {q : S → Prop} (h : Invariant P q) :
    Invariant (drift (stepRel P)) q :=
  fun s _ t ⟨a,e⟩ => h s a t e

/-- Local outcome coverage is equivalent to absence of an advantage of
control for *all* persistent goals and finite deadlines at all states.
Failure supplies a one-step witness somewhere, not necessarily at the
original start or for the original goal. -/
theorem neutralIff (P : Process S A) : Neutral P ↔ Covered P := by
  constructor
  · intro h s a on t st
    let q := fun z => ∃ u, P.step s a u ∧ Reach P u z
    have inv : Invariant P q :=
      fun _ _ _ e ⟨u,su,path⟩ => ⟨u,su,path.trans (.ofStep e)⟩
    have win : Win P q 1 s :=
      (next P q s 0).mpr (.inr ⟨a,on,fun u e => ⟨u,e,.refl _ _⟩⟩)
    rcases driftNext.mp (h q inv 1 s win) with hs | ⟨_,all⟩
    · exact erasedInv inv _ PUnit.unit _ st hs
    · exact all t st
  · intro cover p hp n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro s h
      apply driftNext.mpr
      rcases (next P p s n).mp h with present | ⟨a,on,all⟩
      · exact .inl present
      obtain ⟨v,sv⟩ := on
      refine .inr ⟨⟨v,a,sv⟩,?_⟩
      intro t st
      obtain ⟨u,su,path⟩ := cover s a ⟨v,sv⟩ t st
      have inv : Invariant P (Win (drift (stepRel P)) p n) :=
        fun i b j e => driftLater (erasedInv hp) n i PUnit.unit j ⟨b,e⟩
      exact inv.reach path (ih u (all u su))

/-- Ordered pairs in both directions. Meeting at a third state does
not suffice. No utilities, valuations, or clocks in the criterion. -/
def Siblings (r : S → S → Prop) :=
  ∀ s y z, r s y → r s z → Reach (drift r) y z

theorem graphIff (r : S → S → Prop) :
    (∀ p, Invariant (drift r) p → ∀ n s,
      Win (steer r) p n s → Win (drift r) p n s) ↔ Siblings r := by
  constructor
  · intro h s y z sy sz
    have inv : Invariant (drift r) (Reach (drift r) y) :=
      fun _ _ _ e path => path.trans (.ofStep e)
    have win := (steerNext (p := Reach (drift r) y) (n := 0) (x := s)).mpr
      (.inr ⟨y,sy,.refl _ _⟩)
    rcases driftNext.mp (h _ inv 1 s win) with hs | ⟨_,all⟩
    · exact hs.trans (.ofStep (a := PUnit.unit) sz)
    · exact all z sz
  · intro sib p hp n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro s h
      apply driftNext.mpr
      rcases steerNext.mp h with ok | ⟨y,sy,good⟩
      · exact .inl ok
      exact .inr ⟨⟨y,sy⟩,fun z sz =>
        (driftLater hp n).reach (sib s y z sy sz) (ih y good)⟩

/-- The same boundary without privileging two particular assignments
of control. -/
theorem identifiable (r : S → S → Prop) :
    (∀ (A B : Type u) (P : Process S A) (Q : Process S B),
      Realises P r → Realises Q r → ∀ p, Invariant (drift r) p → ∀ n s,
      Win P p n s ↔ Win Q p n s) ↔ Siblings r := by
  constructor
  · intro h
    exact (graphIff r).mp fun p hp n s =>
      (h _ _ _ _ (steerEdges r) (driftEdges r) p hp n s).mp
  · intro sib A B P Q ep eq p hp n s
    have mid := (graphIff r).mpr sib p hp n s
    exact ⟨fun w => (sandwich eq p s n).1 (mid ((sandwich ep p s n).2 w)),
      fun w => (sandwich ep p s n).1 (mid ((sandwich eq p s n).2 w))⟩

end Change
