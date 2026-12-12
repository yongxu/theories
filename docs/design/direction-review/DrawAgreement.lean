import DrawGame

/-!
# A signed transfer using one retained reading and one current reading

The phase is public. An outside arrangement retains the tick-7 reading,
observes the tick-8 site, and enforces a transfer of divisible utility.
It never writes to the line. The arrangement, custody of the early bit and
the ability to pay even after two outward draws are supplied.
-/

namespace DrawAgreement

open JointTrace DrawGame

variable (b r s : Bool)

/-- Only the right port is sampled at tick 7. -/
def entry (x y : Bool) := !(seven b r s x y (right (!b)))

/-- At tick 8 the left port indicates recovery without a write at tick 9. -/
def clear (x y : Bool) := eight b r s x y (left b)

theorem entryExact (x y : Bool) : entry b r s x y = x :=
  (firstRead b r s x y).2

theorem clearExact (x y : Bool) : clear b r s x y = !(x && y) := by
  unfold clear
  rw [joint]
  cases b <;> cases x <;> cases y <;> rfl

theorem recoveryRead (x y : Bool) : clear b r s x y = true ↔ Recovered b r s x y := by
  refine Iff.trans ?_ (recoveryIff b r s x y).symm
  rw [clearExact]
  cases x <;> cases y <;> decide

noncomputable section

variable (g ℓ c : ℝ)

/-- Positive amounts go from left to right. The rule on two outward draws
is intentional. The two readings cannot separate them from a right-only draw. -/
def transfer (x y : Bool) : ℝ :=
  if clear b r s x y then (if entry b r s x y then c else -c) else 0

def settled (x y : Bool) : ℝ × ℝ :=
  let p := payoff b r s g ℓ x y
  let t := transfer b r s c x y
  (p.1 - t, p.2 + t)

theorem balanced (x y : Bool) :
    (settled b r s g ℓ c x y).1 + (settled b r s g ℓ c x y).2 = total b r s g ℓ x y := by
  unfold settled total
  dsimp only
  linarith

theorem settledEq (x y : Bool) :
    settled b r s g ℓ c x y =
      match x, y with
      | false, false => (c, -c)
      | true, false => (g-c, c)
      | false, true => (c, g-c)
      | true, true => (g-ℓ, g-ℓ) := by
  cases x <;> cases y <;>
    simp [settled, payoff, transfer, entryExact, clearExact, recoveryIff, sub_eq_add_neg]

def Equilibrium (x y : Bool) : Prop :=
  (∀ u, (settled b r s g ℓ c u y).1 ≤ (settled b r s g ℓ c x y).1) ∧
  (∀ v, (settled b r s g ℓ c x v).2 ≤ (settled b r s g ℓ c x y).2)

def Strict (x y : Bool) : Prop :=
  (∀ u, u ≠ x → (settled b r s g ℓ c u y).1 < (settled b r s g ℓ c x y).1) ∧
  (∀ v, v ≠ y → (settled b r s g ℓ c x v).2 < (settled b r s g ℓ c x y).2)

theorem strictWeak (x y : Bool) (h : Strict b r s g ℓ c x y) :
    Equilibrium b r s g ℓ c x y := by
  constructor
  · intro u
    by_cases e : u = x
    · exact e ▸ le_refl _
    · exact (h.1 u e).le
  · intro v
    by_cases e : v = y
    · exact e ▸ le_refl _
    · exact (h.2 v e).le

/-- Exactly the single-inward profiles are pure equilibria. Each is strict,
restores the line and improves both payoffs over the original joint draw. -/
def Agreement : Prop :=
  (∀ x y, Equilibrium b r s g ℓ c x y ↔ x ≠ y) ∧
  ∀ x y, x ≠ y → Strict b r s g ℓ c x y ∧ Recovered b r s x y ∧
    (payoff b r s g ℓ true true).1 < (settled b r s g ℓ c x y).1 ∧
    (payoff b r s g ℓ true true).2 < (settled b r s g ℓ c x y).2

theorem agreementIff (hg : 0 < g) :
    Agreement b r s g ℓ c ↔ g-ℓ < c ∧ c < g/2 := by
  constructor
  · intro h
    have single := (h.2 true false Bool.noConfusion).1
    have lo : g-ℓ < c := by
      have test := single.2 true Bool.noConfusion
      rw [settledEq, settledEq] at test
      exact test
    have hi : c < g-c := by
      have test := single.1 false Bool.noConfusion
      rw [settledEq, settledEq] at test
      exact test
    exact ⟨lo, by linarith⟩
  · rintro ⟨lo, hi⟩
    have more : c < g-c := by linarith
    have switch : -c < g-c := by linarith
    have win : g-ℓ < g-c := lo.trans more
    have good (x y : Bool) (diff : x ≠ y) : Strict b r s g ℓ c x y := by
      cases x <;> cases y <;> first | exact False.elim (diff rfl) |
        simp [Strict, settledEq, switch, more, lo]
    constructor
    · intro x y
      constructor
      · intro eq same
        subst y
        cases x with
        | false =>
          have test := eq.2 true
          rw [settledEq, settledEq] at test
          exact (not_le.mpr switch) test
        | true =>
          have test := eq.1 false
          rw [settledEq, settledEq] at test
          exact (not_le.mpr lo) test
      · exact fun diff => strictWeak b r s g ℓ c x y (good x y diff)
    · intro x y diff
      refine ⟨good x y diff, ?_⟩
      cases x <;> cases y <;> first | exact False.elim (diff rfl) |
        simp [recoveryIff, payoff, settledEq, lo, win]

theorem existsAgreement (lower : ℓ < g) (upper : g < 2*ℓ) :
    ∃ c : ℝ, 0 < c ∧ Agreement b r s g ℓ c := by
  refine ⟨((g-ℓ)+g/2)/2, by linarith, (agreementIff b r s g ℓ _ (by linarith)).mpr ?_⟩
  constructor <;> linarith

end

#print axioms entryExact
#print axioms clearExact
#print axioms recoveryRead
#print axioms balanced
#print axioms settledEq
#print axioms strictWeak
#print axioms agreementIff
#print axioms existsAgreement

end DrawAgreement
