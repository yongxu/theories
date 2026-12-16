import Init

/-!
# What can a successor still answer after known erasures?

The public reading survives. Each of the N other records has an identity, and the
successor knows which identities are missing. A record may itself describe a
failure or a death. Erasure removes access to that record, whatever its content.
The same erased positions apply to every question. Questions may distinguish
fewer histories than the full state would.
-/

namespace FocusHandoff

universe u v w z t
variable {N : Nat} {X : Type u} {P : Type v} {R : Type w} {Q : Type z} {A : Type t}

/-- True at a position means the record there is erased. -/
abbrev Mask (N : Nat) := Fin N → Bool

private def headIndex {n : Nat} : Fin (n+1) := ⟨0, Nat.zero_lt_succ n⟩

/-- Count each identity once, including those whose values coincide. -/
def weight : {N : Nat} → Mask N → Nat
  | 0, _ => 0
  | _+1, m => (m headIndex).toNat + weight (fun i => m i.succ)

theorem weightMono {small large : Mask N}
    (incl : ∀ i, small i = true → large i = true) : weight small ≤ weight large := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have first : (small headIndex).toNat ≤ (large headIndex).toNat := by
      cases h : small headIndex with
      | false => exact Nat.zero_le _
      | true => rw [incl headIndex h]; exact Nat.le_refl _
    exact Nat.add_le_add first (ih (small := fun i => small i.succ)
      (large := fun i => large i.succ) (fun i => incl i.succ))

def agree (m : Mask N) (a b : Fin N → R) : Prop :=
  ∀ i, m i = false → a i = b i

def differences [DecidableEq R] (a b : Fin N → R) : Mask N :=
  fun i => if a i = b i then false else true

def distance [DecidableEq R] (a b : Fin N → R) := weight (differences a b)

/-- The mask of the differences is the cheapest way to leave equal survivors. -/
theorem collisionIff [DecidableEq R] (a b : Fin N → R) (k : Nat) :
    (∃ m, weight m ≤ k ∧ agree m a b) ↔ distance a b ≤ k := by
  constructor
  · rintro ⟨m, cost, equal⟩
    refine Nat.le_trans (weightMono (small := differences a b) ?_) cost
    intro i diff
    cases h : m i with
    | true => rfl
    | false =>
      have e : differences a b i = false := if_pos (equal i h)
      exact Bool.noConfusion (e.symm.trans diff)
  · intro cost
    refine ⟨differences a b, cost, ?_⟩
    intro i kept
    by_cases e : a i = b i
    · exact e
    · have diff : differences a b i = true := if_neg e
      exact Bool.noConfusion (diff.symm.trans kept)

variable (pub : X → P) (r : X → Fin N → R) (answer : X → Q → A)

/-- A relational decoder. Its only inputs are the public reading, the position
mask, the surviving values and the question. It accepts any supported answer. -/
def possible (m : Mask N) (p : P) (seen : ∀ i, m i = false → R) (q : Q) (a : A) : Prop :=
  ∃ y, p = pub y ∧ (∀ i h, seen i h = r y i) ∧ answer y q = a

/-- On every reachable input, the decoder accepts precisely the true answer. -/
def Exact (k : Nat) : Prop :=
  ∀ m : Mask N, weight m ≤ k → ∀ x q a,
    possible pub r answer m (pub x) (fun i _ => r x i) q a ↔ answer x q = a

/-- One actual action must work on the entire surviving class. -/
def Common (ok : X → A → Prop) (k : Nat) : Prop :=
  ∀ m : Mask N, weight m ≤ k → ∀ x, ∃ a,
    ∀ y, pub x = pub y → agree m (r x) (r y) → ok y a

/-- Answering a question is the special case with a unique acceptable action. -/
theorem exactIffCommon (k : Nat) :
    Exact pub r answer k ↔ ∀ q, Common pub r (fun x a => answer x q = a) k := by
  constructor
  · intro exactRead q m cost x
    refine ⟨answer x q, ?_⟩
    intro y same kept
    exact ((exactRead m cost x q (answer y q)).mp ⟨y, same, kept, rfl⟩).symm
  · intro common m cost x q a
    constructor
    · rintro ⟨y, same, kept, truth⟩
      obtain ⟨b, good⟩ := common q m cost x
      exact (good x rfl (fun _ _ => rfl)).trans ((good y same kept).symm.trans truth)
    · exact fun truth => ⟨x, rfl, fun _ _ => rfl, truth⟩

/-- Only pairs with matching public readings and a conflicting answer matter.
The answer alphabet and the record alphabet have decidable equality. There is
no finiteness assumption on the histories, their public readings or questions. -/
theorem handoffIff [DecidableEq R] [DecidableEq A] (k : Nat) :
    Exact pub r answer k ↔ ∀ x y, pub x = pub y → ∀ q, answer x q ≠ answer y q →
      k + 1 ≤ distance (r x) (r y) := by
  constructor
  · intro exactRead x y same q conflict
    cases Nat.lt_or_ge k (distance (r x) (r y)) with
    | inl far => exact far
    | inr close =>
      obtain ⟨m, cost, kept⟩ := (collisionIff _ _ k).mpr close
      exact False.elim (conflict ((exactRead m cost x q _).mp ⟨y, same, kept, rfl⟩))
  · intro separated m cost x q a
    constructor
    · rintro ⟨y, same, kept, truth⟩
      by_cases e : answer x q = answer y q
      · exact e.trans truth
      · have close := (collisionIff (r x) (r y) k).mp ⟨m, cost, kept⟩
        exact False.elim (Nat.not_lt_of_ge close (separated x y same q e))
    · exact fun truth => ⟨x, rfl, fun _ _ => rfl, truth⟩

/-! Three possible actions. The private record identifies the one forbidden
action. The public bit alone answers the supplied questions. Losing that single
record leaves every pair with an action in common, yet the whole class has none. -/

namespace Three

abbrev Choice := Option Bool
abbrev History := Bool × Choice

def visible (x : History) := x.1
def record (x : History) (_ : Fin 1) := x.2
def ask (x : History) (q : Bool) := x.1 == q
def allowed (x : History) (a : Choice) := a ≠ x.2

theorem pairwise (x y : History) : ∃ a, allowed x a ∧ allowed y a := by
  have other (b : Bool) : some (!b) ≠ some b := by
    intro h
    cases b <;> exact Bool.noConfusion (Option.some.inj h)
  unfold allowed
  match x.2, y.2 with
  | some _, some _ => exact ⟨none, ⟨nofun, nofun⟩⟩
  | none, none => exact ⟨some true, ⟨nofun, nofun⟩⟩
  | none, some b => exact ⟨some (!b), ⟨nofun, other b⟩⟩
  | some b, none => exact ⟨some (!b), ⟨other b, nofun⟩⟩

theorem handoffSplit :
    Exact visible record ask 1 ∧ Common visible record allowed 0 ∧
    ¬ Common visible record allowed 1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply (exactIffCommon _ _ _ _).mpr
    intro q m cost x
    refine ⟨ask x q, ?_⟩
    intro y same _
    exact congrArg (fun b => b == q) same.symm
  · intro m cost x
    have first : m headIndex = false := by
      change (m headIndex).toNat + 0 ≤ 0 at cost
      cases h : m headIndex with
      | false => rfl
      | true => rw [h] at cost; exact False.elim (Nat.not_succ_le_zero _ cost)
    obtain ⟨a, good, _⟩ := pairwise x x
    refine ⟨a, ?_⟩
    intro y _ kept conflict
    exact good (conflict.trans (kept headIndex first).symm)
  · intro common
    obtain ⟨a, good⟩ := common (fun _ => true) (Nat.le_refl _) (false, none)
    exact good (false, a) rfl (fun _ h => Bool.noConfusion h) rfl

end Three

#print axioms collisionIff
#print axioms exactIffCommon
#print axioms handoffIff
#print axioms Three.pairwise
#print axioms Three.handoffSplit

end FocusHandoff
