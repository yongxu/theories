import DecisionSufficiency
import DrawGame

/-! One party drew inward and the other outward. For the value calculation
the two assignments are equally likely. Transfers are enforceable, conserve
the sum, and are functions only of the received message. A positive transfer
moves value from the left to the right. No payment in the fallback outcome.
This comparison is ex post. It does not assume participation or compliance. -/

namespace Settlement

open Dao.Analysis.Probability Dao.Analysis.ActionValue InformationGap DrawGame

noncomputable section

variable (b r s : Bool) (g ℓ : ℝ)
variable {Y : Type} [Fintype Y] (K : FinKernel Bool Y)

def fair := bernDist (1/2) (by norm_num) (by norm_num)

def Better (x : Bool) (t : ℝ) : Prop :=
  let u := payoff b r s g ℓ x (!x)
  let base := payoff b r s g ℓ true true
  base.1 < u.1 - t ∧ base.2 < u.2 + t

theorem leftIn (t : ℝ) :
    Better b r s g ℓ true t ↔ g - ℓ < t ∧ t < ℓ := by
  simp only [Better, payoff, recoveryIff, Bool.not_true, Bool.true_and,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  constructor <;> intro h <;> constructor <;> linarith

theorem rightIn (t : ℝ) :
    Better b r s g ℓ false t ↔ g - ℓ < -t ∧ -t < ℓ := by
  simp only [Better, payoff, recoveryIff, Bool.not_false, Bool.false_and,
    Bool.true_and, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  constructor <;> intro h <;> constructor <;> linarith

def sign (t : ℝ) := decide (0 < t)
def halfShare (x : Bool) := if x then g/2 else -(g/2)

theorem reveals (low : ℓ < g) {x : Bool} {t : ℝ} (h : Better b r s g ℓ x t) :
    sign t = x := by
  cases x
  · have ht := (rightIn b r s g ℓ t).mp h
    simp [sign,show ¬ 0 < t by linarith]
  · have ht := (leftIn b r s g ℓ t).mp h
    simp [sign,show 0 < t by linarith]

theorem shareIff (low : ℓ < g) (high : g < 2*ℓ) (x d : Bool) :
    Better b r s g ℓ x (halfShare g d) ↔ d = x := by
  constructor
  · intro h
    have e := reveals b r s g ℓ low h
    have hg : 0 < g / 2 := by linarith
    have eq : sign (halfShare g d) = d := by
      cases d <;> simp [sign,halfShare,hg,show ¬ 0 < -(g/2) by linarith]
    exact eq.symm.trans e
  · rintro rfl
    cases d
    · rw [rightIn]; simp only [halfShare, Bool.false_eq_true, ↓reduceIte]
      constructor <;> linarith
    · rw [leftIn]; simp only [halfShare, ↓reduceIte]
      constructor <;> linarith

def Works : Prop := ∃ t : Y → ℝ,
  ∀ y x, 0 < (K x).w y → Better b r s g ℓ x (t y)

/-- On the assignment bit, zero conditional information loss is necessary
and sufficient for strict improvement on every positive-probability edge. -/
theorem worksIff (low : ℓ < g) (high : g < 2*ℓ) :
    Works b r s g ℓ K ↔ gap fair (fun x => diracDist x) K = 0 := by
  rw [gapZeroIff]
  have pos (x : Bool) : 0 < fair.w x := by
    cases x <;> norm_num [fair, bernDist, bernWeight]
  constructor
  · rintro ⟨t, ht⟩ y x z _ a _ c
    exact congrArg diracDist ((reveals b r s g ℓ low (ht y x a)).symm.trans
      (reveals b r s g ℓ low (ht y z c)))
  · intro h
    let d (y : Y) := decide (0 < (K true).w y)
    refine ⟨fun y => halfShare g (d y), fun y x hx =>
      (shareIff b r s g ℓ low high x (d y)).mpr ?_⟩
    cases x
    · have no : ¬ 0 < (K true).w y := by
        intro hy
        have e := h y false true (pos _) hx (pos _) hy
        have w := congrArg (fun p : FinDist Bool => p.w true) e
        simp [diracDist] at w
      simp [d,no]
    · simp [d,hx]

open scoped Classical in
def rate (t : Y → ℝ) : ℝ :=
  (∑ y, ((if Better b r s g ℓ false (t y) then (K false).w y else 0) +
          (if Better b r s g ℓ true (t y) then (K true).w y else 0))) / 2

/-- Necessity follows by decoding the direction of any successful transfer.
For sufficiency implement the optimal binary decision by paying half the gain. -/
theorem optimum (low : ℓ < g) (high : g < 2*ℓ) :
    IsGreatest (Set.range (rate b r s g ℓ K))
      ((1 + tvDist (K false) (K true)) / 2) := by
  let d := choose (K false).w (K true).w
  constructor
  · refine ⟨fun y => halfShare g (d y), Eq.trans ?_ (successChoose _ _)⟩
    change _ = success (K false) (K true) d
    unfold rate success score
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [shareIff b r s g ℓ low high]
    cases d y <;> simp
  · rintro _ ⟨t,rfl⟩
    refine le_trans ?_ (successLe _ _ (fun y => sign (t y)))
    unfold rate success score
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine Finset.sum_le_sum fun y _ => ?_
    cases e : sign (t y)
    · have no : ¬ Better b r s g ℓ true (t y) :=
        fun h => Bool.noConfusion (e.symm.trans (reveals b r s g ℓ low h))
      simp [no, e]
      split
      · exact le_rfl
      · exact (K false).nonneg y
    · have no : ¬ Better b r s g ℓ false (t y) :=
        fun h => Bool.noConfusion (e.symm.trans (reveals b r s g ℓ low h))
      simp [no, e]
      split
      · exact le_rfl
      · exact (K true).nonneg y

theorem blind (low : ℓ < g) (high : g < 2*ℓ) (same : K false = K true) :
    IsGreatest (Set.range (rate b r s g ℓ K)) (1/2) := by
  have h := optimum b r s g ℓ K low high
  rwa [same,tvDistSelf,add_zero] at h

#print axioms shareIff
#print axioms worksIff
#print axioms optimum
#print axioms blind

end
end Settlement
