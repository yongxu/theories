import Dao.Analysis.Probability

/-!
Information available to a successor. At every date the living record
type can change. It can include the entire public history, or a summary
if the specified conditional law is valid for that summary. 'none' is
permanent termination. Replacing records can lose information.
-/
namespace Correction
open Dao.Analysis.Probability
noncomputable section
open Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

private def joint (p : FinDist X) (k : FinKernel X Y) : FinDist (X × Y) where
  w z := p.w z.1 * (k z.1).w z.2
  nonneg z := mul_nonneg (p.nonneg _) ((k _).nonneg _)
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, FinDist.sumEqOne, mul_one]

private theorem marginal (p : FinDist X) (k : FinKernel X Y) :
    pushMap Prod.snd (joint p k) = pushKernel k p := by
  apply FinDist.ext
  intro y
  simp [pushMap, joint, Fintype.sum_prod_type, pushKernel]

theorem mapAC (p q : FinDist X) (f : X → Y) (ac : AbsCont p q) :
    AbsCont (pushMap f p) (pushMap f q) := by
  intro y h
  have z := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun x => if f x = y then q.w x else 0)
    (fun x _ => by dsimp only; split <;> [exact q.nonneg _; exact le_rfl])).mp h
  apply Finset.sum_eq_zero
  intro x hx
  split
  · rename_i e
    exact ac x (by simpa only [if_pos e] using z x hx)
  · rfl

/-- Two different laws of the next record, with no positivity assumption
at unreachable histories. The chain rule is exact on pairs. Forgetting the
old record gives the inequality. -/
theorem stepKL (p q : FinDist X) (k l : FinKernel X Y) (ac : AbsCont p q)
    (localAC : ∀ x, p.w x ≠ 0 → AbsCont (k x) (l x)) :
    AbsCont (pushKernel k p) (pushKernel l q) ∧
    klDiv (pushKernel k p) (pushKernel l q) ≤
      klDiv p q + ∑ x, p.w x * klDiv (k x) (l x) := by
  have support : AbsCont (joint p k) (joint q l) := by
    rintro ⟨x,y⟩ h
    change q.w x * (l x).w y = 0 at h
    change p.w x * (k x).w y = 0
    by_cases empty : p.w x = 0
    · rw [empty, zero_mul]
    rcases mul_eq_zero.mp h with a | b
    · exact (empty (ac _ a)).elim
    · rw [localAC _ empty _ b, mul_zero]
  have chain : klDiv (joint p k) (joint q l) =
      klDiv p q + ∑ x, p.w x * klDiv (k x) (l x) := by
    unfold klDiv klDivFinset
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have one := (k x).sumEqOne
    calc
      _ = ∑ y, ((k x).w y * (p.w x * (Real.log (p.w x) - Real.log (q.w x))) +
          p.w x * ((k x).w y * (Real.log ((k x).w y) - Real.log ((l x).w y)))) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [joint]
        by_cases hp : p.w x = 0
        · simp [hp]
        by_cases hk : (k x).w y = 0
        · simp [hk]
        have hq : q.w x ≠ 0 := mt (ac x) hp
        have hl : (l x).w y ≠ 0 := mt (localAC x hp y) hk
        rw [Real.log_mul hp hk, Real.log_mul hq hl]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, one, one_mul, ← Finset.mul_sum]
  rw [← marginal, ← marginal, ← chain]
  exact ⟨mapAC _ _ _ support, klDivPushMapLe _ _ _ support⟩

/-- A common policy may branch on all records it has kept, but not on
the unobserved explanation i. Recorded action effects can change the
next observation law, the feasible actions and future prices. -/
structure Experiment (I A : Type) (H : ℕ → Type) [∀ t, Fintype (H t)] where
  initial : I → FinDist (Option (H 0))
  action : ∀ t, H t → A
  law : ∀ t, I → H t → A → FinDist (Option (H (t+1)))

namespace Experiment
variable {I A : Type} {H : ℕ → Type} [∀ t, Fintype (H t)] (e : Experiment I A H)

def step (t : ℕ) (i : I) : FinKernel (Option (H t)) (Option (H (t+1)))
  | none => diracDist none
  | some h => e.law t i h (e.action t h)

def records (i : I) : (t : ℕ) → FinDist (Option (H t))
  | 0 => e.initial i
  | t+1 => pushKernel (e.step t i) (records i t)

/-- Mass already stopped at the start of the horizon costs no new risk. -/
def lost (i : I) (t : ℕ) : ℝ := (e.records i t).w none

/-- The hypothesis concerns the *induced* pair of laws on histories
actually reached under i. This is a constraint to be checked, not a
consequence of partial observation. -/
structure Budget (i j : I) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  initialAC : AbsCont (e.initial i) (e.initial j)
  localBound : ∀ t h, (e.records i t).w (some h) ≠ 0 →
    AbsCont (e.step t i (some h)) (e.step t j (some h)) ∧
    klDiv (e.step t i (some h)) (e.step t j (some h)) ≤ c * (e.step t i (some h)).w none

variable {e} {i j : I} {c : ℝ}

theorem Budget.information (h : e.Budget i j c) (t : ℕ) :
    AbsCont (e.records i t) (e.records j t) ∧
    klDiv (e.records i t) (e.records j t) ≤
      klDiv (e.initial i) (e.initial j) + c * (e.lost i t - e.lost i 0) := by
  induction t with
  | zero => exact ⟨h.initialAC, by simp only [records, sub_self, mul_zero, add_zero, le_refl]⟩
  | succ t ih =>
    have ac (x : Option (H t)) (hx : (e.records i t).w x ≠ 0) :
        AbsCont (e.step t i x) (e.step t j x) := by
      cases x with
      | none => exact fun _ z => z
      | some r => exact (h.localBound t r hx).1
    obtain ⟨support, chain⟩ := stepKL _ _ _ _ ih.1 ac
    refine ⟨support, chain.trans ?_⟩
    have price : (∑ x, (e.records i t).w x * klDiv (e.step t i x) (e.step t j x)) ≤
        c * (e.lost i (t+1) - e.lost i t) := by
      have telescope : e.lost i (t+1) - e.lost i t =
          ∑ x, ((e.records i t).w x * (e.step t i x).w none -
            (if x = none then (e.records i t).w x else 0)) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rfl
      rw [telescope, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      cases x with
      | none => simp [step, klDivSelf, diracDist]
      | some r =>
        by_cases hz : (e.records i t).w (some r) = 0
        · simp [hz]
        · have u := mul_le_mul_of_nonneg_left (h.localBound t r hz).2
            ((e.records i t).nonneg (some r))
          simp only [reduceCtorEq, if_false, sub_zero]
          exact u.trans_eq (by ring)
    linarith [ih.2]

theorem Budget.uniform (h : e.Budget i j c) (t : ℕ) :
    klDiv (e.records i t) (e.records j t) ≤ klDiv (e.initial i) (e.initial j) + c := by
  have mx : e.lost i t ≤ 1 :=
    (Finset.single_le_sum (f := (e.records i t).w) (fun a _ => (e.records i t).nonneg a)
      (Finset.mem_univ none)).trans_eq (e.records i t).sumEqOne
  have mn : 0 ≤ e.lost i 0 := (e.records i 0).nonneg _
  exact (h.information t).2.trans (add_le_add_right
    (mul_le_of_le_one_right h.nonneg (by linarith : e.lost i t - e.lost i 0 ≤ 1)) _)

end Experiment
end

#print axioms mapAC
#print axioms stepKL
#print axioms Experiment.Budget.information
#print axioms Experiment.Budget.uniform

end Correction
