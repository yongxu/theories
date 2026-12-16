import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

/-!
An encounter transports a reversible operation x through g. Nothing stores a graph.
The inputs are the operations, the ability to bring any two together (either direction)
and to retain each transformed operation for later use. No space or observer is derived.
-/
namespace Contact
variable {G I : Type*} [Group G]

def carry (g x : G) : G := g * x * g⁻¹

/-- Uniqueness if x must still act in the same way on all transported inputs. -/
theorem carry_iff (g x z : G) : z = carry g x ↔ z * g = g * x := by
  rw [carry, eq_mul_inv_iff_mul_eq]

theorem fixed (g x : G) : carry g x = x ↔ Commute g x := by
  rw [eq_comm, carry_iff, eq_comm]
  rfl

theorem compose (g h x : G) : carry (g * h) x = carry g (carry h x) := by
  unfold carry
  group

theorem undo (g x : G) : carry g⁻¹ (carry g x) = x := by
  rw [← compose, inv_mul_cancel]
  simp [carry]

theorem move_test (g x y : G) :
    Commute (carry g x) y ↔ Commute x (carry g⁻¹ y) := by
  change carry g x * y = y * carry g x ↔ x * carry g⁻¹ y = carry g⁻¹ y * x
  rw [← mul_right_inj g⁻¹, ← mul_left_inj g]
  simp [carry, mul_assoc]

/-- If x initially leaves y alone, only the change in x can acquire an effect. -/
theorem first_contact {x y : G} (h : Commute x y) (g : G) :
    carry (carry g x) y = carry (carry g x * x⁻¹) y := by
  rw [compose, (fixed _ _).mpr h.inv_left]

/-- Repeat the very same interaction to pass the effect to a third operation.
The relative change is an iterated group commutator. -/
def residual (x y : G) := carry x y * y⁻¹

theorem propagate (x y z : G) :
    carry (carry x y) z * (carry y z)⁻¹ = residual (residual x y) (carry y z) := by
  unfold residual carry
  group

variable [DecidableEq I]

def update (s : I → G) (i : I) (g : G) : I → G :=
  Function.update s i (carry g (s i))

/-- No restriction on the lengths or on which operations can subsequently change. -/
inductive Reach (s : I → G) : (I → G) → Prop
  | start : Reach s s
  | step {t} : Reach s t → (i j : I) → ∀ {g}, g = t j ∨ g = (t j)⁻¹ →
      Reach s (update t i g)

/-- Only operations other than i in their original states act on i. -/
inductive Solo (s : I → G) (i : I) : G → Prop
  | start : Solo s i (s i)
  | step {x} : Solo s i x → (j : I) → j ≠ i → ∀ {g}, g = s j ∨ g = (s j)⁻¹ →
      Solo s i (carry g x)

variable {s t : I → G} {i j : I} {x y g : G}

theorem Solo.realize (h : Solo s i x) : Reach s (Function.update s i x) := by
  induction h with
  | start => simpa using (Reach.start : Reach s s)
  | @step a _ k ne b dir ih =>
    have hb : b = Function.update s i a k ∨ b = (Function.update s i a k)⁻¹ := by
      simpa [ne] using dir
    simpa [update] using Reach.step ih i k hb

/-- Every operation currently available transports the protected set onto itself. -/
def Stable (P : G → Prop) (a : G) : Prop := ∀ v, P (carry a v) ↔ P v

def Silent (P : G → Prop) (a : G) : Prop := ∀ v, P v → Commute a v

variable {P : G → Prop}

theorem Stable.inv (h : Stable P g) : Stable P g⁻¹ := by
  intro v
  have e := (h (carry g⁻¹ v)).symm
  rw [← compose, mul_inv_cancel] at e
  simpa [carry] using e

theorem Stable.mul (h : Stable P g) (k : Stable P x) : Stable P (g * x) :=
  fun v => by rw [compose, h, k]

theorem Stable.shift (h : Stable P g) (k : Stable P x) : Stable P (carry g x) :=
  (h.mul k).mul h.inv

theorem Stable.silent (h : Stable P g) (k : Silent P x) : Silent P (carry g x) :=
  fun v hv => (move_test g x v).mpr (k _ ((h.inv v).mpr hv))

/-- An invariant that rules out every possible encounter history, including loops. -/
theorem preserve (h : Reach s t) (st : ∀ k, Stable P (s k))
    (left : Silent P (s i)) (right : P (s j)) :
    (∀ k, Stable P (t k)) ∧ Silent P (t i) ∧ P (t j) := by
  induction h with
  | start => exact ⟨st, left, right⟩
  | @step u _ a b g dir ih =>
    obtain ⟨all, l, r⟩ := ih
    have hg : Stable P g := dir.elim (fun e => e.symm ▸ all b) (fun e => e.symm ▸ (all b).inv)
    refine ⟨fun k => ?_, ?_, ?_⟩
    · by_cases e : k = a
      · subst k; simpa [update] using hg.shift (all a)
      · simpa [update, e] using all k
    · by_cases e : i = a
      · subst a; simpa [update] using hg.silent l
      · simpa [update, e] using l
    · by_cases e : j = a
      · subst a; simpa [update] using (hg _).mpr r
      · simpa [update, e] using r

theorem blocked (h : Reach s t) (st : ∀ k, Stable P (s k))
    (left : Silent P (s i)) (right : P (s j)) : Commute (t i) (t j) :=
  (preserve h st left right).2.1 _ (preserve h st left right).2.2

/-- The set is constructed from the initial operations, not supplied as an invariant. -/
def shield (s : I → G) (i : I) (v : G) : Prop := ∀ a, Solo s i a → Commute a v

theorem shield_stable (s : I → G) (i k : I) : Stable (shield s i) (s k) := by
  intro v
  by_cases e : k = i
  · subst k
    constructor
    · intro h
      have eq := (fixed _ _).mpr (h _ .start)
      have back := congrArg (carry (s i)⁻¹) eq
      rw [undo, undo] at back
      exact back ▸ h
    · intro h
      rwa [(fixed _ _).mpr (h _ .start)]
  · constructor
    · intro h a ha
      have q := h _ (ha.step k e (Or.inl rfl))
      rwa [move_test, undo] at q
    · intro h a ha
      have q := h _ (ha.step k e (Or.inr rfl))
      rwa [move_test, inv_inv] at q

/-- Exact reduction of every possible multi-site preparation to preparation of i alone.
There is no bound on the number of encounters and no finiteness assumption on G or I. -/
theorem possible_iff_solo (s : I → G) (ne : i ≠ j) :
    (∃ t, Reach s t ∧ ¬Commute (t i) (t j)) ↔
    ∃ a, Solo s i a ∧ ¬Commute a (s j) := by
  constructor
  · rintro ⟨t, ht, effect⟩
    by_contra none
    have right : shield s i (s j) := by
      intro a ha
      by_contra h
      exact none ⟨a, ha, h⟩
    exact effect (blocked ht (shield_stable s i) (fun _ h => h _ .start) right)
  · rintro ⟨a, ha, e⟩
    exact ⟨_, ha.realize, by simpa [ne.symm] using e⟩

/-- In particular a permanently absent interaction has a separating invariant. -/
theorem never_iff (s : I → G) (ne : i ≠ j) :
    (∀ t, Reach s t → Commute (t i) (t j)) ↔
    ∃ P, (∀ k, Stable P (s k)) ∧ Silent P (s i) ∧ P (s j) := by
  constructor
  · intro no
    refine ⟨shield s i, shield_stable s i, fun _ h => h _ .start, fun a ha => ?_⟩
    simpa [ne.symm] using no _ ha.realize
  · rintro ⟨_, st, l, r⟩ t ht
    exact blocked ht st l r

end Contact
