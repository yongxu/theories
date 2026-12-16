import Lean

/-!
No external numeraire. Compare pairs of repeatable achievements.
R x y means y is judged at least as good as x. Recover a common linear
scale from an exact nonzero tie and comparisons invariant under addition.
-/
namespace Trade

abbrev Bundle := Nat × Nat

def join (x y : Bundle) : Bundle := (x.1 + y.1, x.2 + y.2)
def copies (n : Nat) (x : Bundle) : Bundle := (n * x.1, n * x.2)

structure Stable (R : Bundle → Bundle → Prop) : Prop where
  total : ∀ x y, R x y ∨ R y x
  chain : ∀ {x y z}, R x y → R y z → R x z
  background : ∀ x y z, R (join x z) (join y z) ↔ R x y
  second : ∀ a b, R (0,a) (0,b) ↔ a ≤ b

def Tie (R : Bundle → Bundle → Prop) (p q : Nat) : Prop :=
  R (p,0) (0,q) ∧ R (0,q) (p,0)

def units (p q : Nat) (x : Bundle) := q * x.1 + p * x.2

variable {R : Bundle → Bundle → Prop}

private theorem left (s : Stable R) (x y z : Bundle) :
    R (join z x) (join z y) ↔ R x y := by
  have swap : ∀ a b, join a b = join b a := by
    intro a b
    simp [join, Nat.add_comm]
  rw [swap z x, swap z y, s.background]

private theorem step (n : Nat) (x : Bundle) :
    copies (n+1) x = join (copies n x) x := by
  simp [copies, join, Nat.succ_mul]

private theorem repeatLe (s : Stable R) {x y : Bundle} (h : R x y) (n : Nat) :
    R (copies n x) (copies n y) := by
  induction n with
  | zero =>
    simp only [copies, Nat.zero_mul]
    exact (s.second 0 0).mpr (Nat.le_refl _)
  | succ n ih =>
    rw [step, step]
    exact s.chain ((s.background _ _ x).mpr ih) ((left s _ _ _).mpr h)

/-- Strict comparisons survive copying too. Removing copies in the
reverse direction uses completeness, not a price already assigned. -/
theorem repeatIff (s : Stable R) {x y : Bundle} (n : Nat) (hn : 0 < n) :
    R (copies n x) (copies n y) ↔ R x y := by
  refine ⟨?_, fun h => repeatLe s h n⟩
  induction n with
  | zero => omega
  | succ n ih =>
    intro h
    rcases s.total x y with ready | back
    · exact ready
    · cases n with
      | zero => simpa [copies] using h
      | succ n =>
        rw [step (n+1) x, step (n+1) y] at h
        exact ih (by omega) ((s.background _ _ x).mp
          (s.chain h ((left s y x _).mpr back)))

private theorem convert (s : Stable R) {p q : Nat} (tie : Tie R p q) (x : Bundle) :
    R (copies p x) (0, units p q x) ∧ R (0, units p q x) (copies p x) := by
  have lift := s.background (copies x.1 (p,0)) (copies x.1 (0,q)) (0,p * x.2)
  have back := s.background (copies x.1 (0,q)) (copies x.1 (p,0)) (0,p * x.2)
  have two := And.intro (lift.mpr (repeatLe s tie.1 x.1)) (back.mpr (repeatLe s tie.2 x.1))
  simpa [copies, join, units, Nat.mul_comm] using two

/-- p units of the first achievement tie q of the second. This fixes
one ratio. The claim is its extension to all bundles, and the converse. -/
theorem calibrated {p q : Nat} (hp : 0 < p) :
    Stable R ∧ Tie R p q ↔
      ∀ x y, R x y ↔ units p q x ≤ units p q y := by
  constructor
  · rintro ⟨s,tie⟩ x y
    have hx := convert s tie x
    have hy := convert s tie y
    rw [← repeatIff s p hp, ← s.second]
    exact ⟨fun h => s.chain hx.2 (s.chain h hy.1),
           fun h => s.chain hx.1 (s.chain h hy.2)⟩
  · intro h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y
      rw [h,h]
      exact Nat.le_total _ _
    · intro x y z xy yz
      exact (h x z).mpr (Nat.le_trans ((h x y).mp xy) ((h y z).mp yz))
    · intro x y z
      rw [h,h]
      simp only [units, join, Nat.mul_add]
      omega
    · intro a b
      rw [h]
      simp only [units, Nat.mul_zero, Nat.zero_add]
      exact ⟨fun le => Nat.le_of_mul_le_mul_left le hp, Nat.mul_le_mul_left _⟩
    · unfold Tie
      rw [h,h]
      simp [units, Nat.mul_comm]

/-- Three strict comparisons can reject even nonlinear separate scores
in any ordered additive scale. Neither a total order nor subtraction is
needed for the contradiction. -/
theorem conflict {V : Type} (add : V → V → V) (lt : V → V → Prop)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (comm : ∀ x y, add x y = add y x)
    (increase : ∀ a b c d, lt a b → lt c d → lt (add a c) (add b d))
    (asym : ∀ a b, lt a b → ¬ lt b a)
    (f g : Nat → V)
    (first : lt (add (f 0) (g 1)) (add (f 1) (g 0)))
    (second : lt (add (f 1) (g 2)) (add (f 2) (g 1)))
    (whole : lt (add (f 2) (g 0)) (add (f 0) (g 2)))
    (cancel : ∀ a b c, lt (add a c) (add b c) → lt a b) : False := by
  have cross : ∀ a b c d, add (add a b) (add c d) = add (add a d) (add c b) := by
    intro a b c d
    rw [assoc, assoc a d, ← assoc b, comm b c, assoc c, comm b d,
        ← assoc c, comm c d, assoc d]
  have sum := increase _ _ _ _ first second
  rw [cross, comm (add (f 1) (g 0)) (add (f 2) (g 1)),
      cross (f 2) (g 1) (f 1) (g 0)] at sum
  exact asym _ _ (cancel _ _ _ sum) whole

end Trade

namespace Trade

/-- A completed pair of B's with no A has an extra consequence.
Only the induced comparisons are needed to reject additive separation. -/
def joint (x : Bundle) : Nat :=
  4*x.1 + 3*x.2 + (if x.1 = 0 ∧ 2 ≤ x.2 then 3 else 0)

theorem jointIncreasing (a b : Nat) :
    joint (a,b) < joint (a+1,b) ∧ joint (a,b) < joint (a,b+1) := by
  simp only [joint]
  split <;> split <;> split <;> omega

theorem jointComparisons :
    joint (0,1) < joint (1,0) ∧ joint (1,2) < joint (2,1) ∧
    joint (2,0) < joint (0,2) := by decide

end Trade
