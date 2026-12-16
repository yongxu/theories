import ReturnSensor
import PatchControls

/-!
One read of the returned qubit, any finite POVM, arbitrary randomized
selection of the two addresses, no other signal about the old event.
Score both the answer after the repair *and* the terminal reading.
The admission guarantee applies separately to each initial event.
We optimize neither the preparation nor the subsequent test protocols.
-/
namespace AccuracyFloor

open LateRead (Fixed project)
open ContactEntry (plus)
open PatchControls (Mode bothReads delivered)
open PatchControls.Mode
open ReturnSensor
open scoped Classical
noncomputable section

variable {Y : Type} [Fintype Y]

/-- R = 35 + e, T = 20. -/
def twoRight (mode : Mode) (M : Fixed Y) (d : Switch Y) (k : ℝ) (e : Nat) (m : Bool) :=
  chance (pick M d k (e+6) m) (bothReads mode e 0 m)

def score (mode : Mode) (M : Fixed Y) (d : Switch Y) (k : ℝ) (e : Nat) :=
  (twoRight mode M d k e false + twoRight mode M d k e true) / 2

def promise (mode : Mode) (M : Fixed Y) (d : Switch Y) (k q : ℝ) (e : Nat) :=
  ∀ m, q ≤ chance (pick M d k (e+6) m) (delivered mode e 0 m)

theorem observed (mode : Mode) (M : Fixed Y) (d : Switch Y) (k : ℝ) (e : Nat) :
    twoRight mode M d k e true = pick M d k (e+6) true ∧
    twoRight mode M d k e false =
      if mode = bare then 0 else 1 - pick M d k (e+6) false := by
  classical
  cases mode <;> simp [twoRight, chance, PatchControls.faithfulIff]

theorem floorIff (mode : Mode) (M : Fixed Y) (d : Switch Y) (k q : ℝ)
    {e : Nat} (few : e < 5) (maxQ : q ≤ 1) :
    promise mode M d k q e ↔ q ≤ pick M d k (e+6) false := by
  have no : ¬ PatchControls.ready mode e 0 := by
    cases mode <;> simp [PatchControls.ready, Nat.not_le.mpr few]
  unfold promise
  rw [Bool.forall_bool]
  simp [chance, PatchControls.allowed, no, maxQ]

/-- The largest separation of the two conditional write rates, given
that the B-only history must still reach the fourth participant with
probability at least q. -/
def separation (k q : ℝ) := min 1 (2*(1-q)/(1+k))
def best (k q : ℝ) := 1/2 + k/2 * separation k q

private theorem bound {k q a b : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : b ≤ 1)
    (ok : q ≤ relay k a b false) : b-a ≤ separation k q := by
  apply le_min
  · linarith
  · apply (le_div_iff₀ (by linarith : 0 < 1+k)).mpr
    simp only [relay, Bool.false_eq_true, if_false] at ok
    linarith

private theorem choose {k q : ℝ} (hk : 0 ≤ k) (maxQ : q ≤ 1) :
    (0 ≤ 1 - separation k q ∧ 1 - separation k q ≤ 1) ∧
    q ≤ relay k (1 - separation k q) 1 false := by
  have denom : 0 < 1+k := by linarith
  have lo : 0 ≤ separation k q :=
    le_min zero_le_one (div_nonneg (mul_nonneg (by norm_num) (by linarith)) denom.le)
  have hi : separation k q ≤ 1 := min_le_left _ _
  have upper : separation k q * (1+k) ≤ 2*(1-q) :=
    (le_div_iff₀ denom).mp (min_le_right _ _)
  simp only [relay, Bool.false_eq_true, if_false]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem upper (mode : Mode) (M : Fixed Y) (d : Switch Y) {k q : ℝ}
    (hk : 0 ≤ k) (top : k ≤ 1) (maxQ : q ≤ 1) {e : Nat} (few : e < 5)
    (admit : promise mode M d k q e) :
    score mode M d k e ≤ best k q := by
  have yes := (floorIff mode M d k q few maxQ).mp admit
  rw [reduction] at yes
  have a := valid M d false
  have b := valid M d true
  have gap := bound hk a.1 b.2 yes
  have sep := mul_le_mul_of_nonneg_left gap hk
  obtain ⟨good, bad⟩ := observed mode M d k e
  unfold score best
  rw [good, bad, reduction, reduction]
  have p : relay k (rate M d false) (rate M d true) false ≤ 1 := by
    unfold relay
    simp only [Bool.false_eq_true, if_false]
    have one : 0 ≤ (1-k)/2 := by linarith
    have two : 0 ≤ 1-(1-k)/2 := by linarith
    linarith [mul_le_of_le_one_right two a.2, mul_le_of_le_one_right one b.2]
  have weak : (if mode = bare then (0 : ℝ) else 1 - relay k (rate M d false) (rate M d true) false)
      ≤ 1 - relay k (rate M d false) (rate M d true) false := by split <;> linarith
  simp only [relay, Bool.false_eq_true, if_false, if_true] at weak ⊢
  linarith

theorem attained (mode : Mode) (keep : mode ≠ bare) {k q : ℝ}
    (hk : 0 ≤ k) (maxQ : q ≤ 1) {e : Nat} (few : e < 5) :
    ∃ d : Switch Bool, promise mode (project plus) d k q e ∧
      score mode (project plus) d k e = best k q := by
  obtain ⟨range, guaranteed⟩ := choose hk maxQ
  let d := rule (1 - separation k q) 1 range ⟨zero_le_one, le_rfl⟩
  refine ⟨d, ?_, ?_⟩
  · rw [floorIff _ _ _ _ _ few maxQ]
    unfold d
    rw [realized]
    exact guaranteed
  · obtain ⟨good, bad⟩ := observed mode (project plus) d k e
    unfold score best
    rw [good, bad, if_neg keep]
    simp only [d, realized, relay, if_true, Bool.false_eq_true, if_false]
    ring

theorem landmarks :
    best 1 0 = 1 ∧ best 1 (1/2) = 3/4 ∧ best 1 1 = 1/2 ∧
    best 0 0 = 1/2 ∧ best (1/2) (1/2) = 2/3 := by
  norm_num [best, separation, min_def]

end
#print axioms observed
#print axioms floorIff
#print axioms upper
#print axioms attained
#print axioms landmarks
end AccuracyFloor
