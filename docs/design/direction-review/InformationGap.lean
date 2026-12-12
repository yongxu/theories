import Dao.Analysis.Probability

/-!
# Preservation of a conditional law under a finite message channel

Given X, draw the target Z from P and the delivered message Y from K independently.
The gap is the conditional mutual information I(Z; X | Y) in nats.
-/

namespace InformationGap

open Dao.Analysis.Probability

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Each possible message mixes only sources with the same target law. -/
def Preserved (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X Y) : Prop :=
  ∀ y x x', 0 < μ.w x → 0 < (K x).w y → 0 < μ.w x' → 0 < (K x').w y → P x = P x'

noncomputable section

/-- Bayes' rule on positive-mass messages. Elsewhere the prior is a harmless fallback. -/
def sources (μ : FinDist X) (K : FinKernel X Y) (y : Y) : FinDist X :=
  if h : 0 < (pushKernel K μ).w y then
    { w := fun x => μ.w x * (K x).w y / (pushKernel K μ).w y
      nonneg := fun x => div_nonneg (mul_nonneg (μ.nonneg x) ((K x).nonneg y)) h.le
      sumEqOne := by
        rw [← Finset.sum_div]
        exact div_self h.ne' }
  else μ

/-- The target law conditioned on a delivered message. -/
def posterior (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X Y) (y : Y) : FinDist Z :=
  pushKernel P (sources μ K y)

def gap (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X Y) : ℝ :=
  ∑ y, ∑ x, μ.w x * (K x).w y * klDiv (P x) (posterior μ P K y)

variable (μ : FinDist X) (P : FinKernel X Z) (K : FinKernel X Y)

theorem messagePos {x : X} {y : Y} (hx : 0 < μ.w x) (hxy : 0 < (K x).w y) :
    0 < (pushKernel K μ).w y :=
  (mul_pos hx hxy).trans_le (Finset.single_le_sum
    (fun a _ => mul_nonneg (μ.nonneg a) ((K a).nonneg y)) (Finset.mem_univ x))

/-- Every actual source law is absolutely continuous with respect to the mixture.
The finite-real KL convention therefore causes no ambiguity at positive mass. -/
theorem sourceAbsCont {x : X} {y : Y} (hx : 0 < μ.w x) (hxy : 0 < (K x).w y) :
    AbsCont (P x) (posterior μ P K y) := by
  have hy := messagePos μ K hx hxy
  have hs : 0 < (sources μ K y).w x := by
    rw [sources, dif_pos hy]
    exact div_pos (mul_pos hx hxy) hy
  intro z hz
  have zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg ((sources μ K y).nonneg a) ((P a).nonneg z))).mp
    hz x (Finset.mem_univ _)
  exact (mul_eq_zero.mp zero).resolve_left hs.ne'

theorem posteriorOfPreserved (h : Preserved μ P K) {x : X} {y : Y}
    (hx : 0 < μ.w x) (hxy : 0 < (K x).w y) :
    posterior μ P K y = P x := by
  have hy := messagePos μ K hx hxy
  apply FinDist.ext
  intro z
  calc
    (posterior μ P K y).w z = ∑ a, (sources μ K y).w a * (P x).w z := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases (μ.nonneg a).eq_or_lt with ha | ha
      · simp [sources, hy, ← ha]
      rcases ((K a).nonneg y).eq_or_lt with hay | hay
      · simp [sources, hy, ← hay]
      rw [h y a x ha hay hx hxy]
    _ = (P x).w z := by rw [← Finset.sum_mul, (sources μ K y).sumEqOne, one_mul]

private theorem termNonneg (y : Y) (x : X) :
    0 ≤ μ.w x * (K x).w y * klDiv (P x) (posterior μ P K y) := by
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  rcases ((K x).nonneg y).eq_or_lt with hxy | hxy
  · rw [← hxy, mul_zero, zero_mul]
  exact mul_nonneg (mul_pos hx hxy).le (klDivNonneg _ _ (sourceAbsCont μ P K hx hxy))

theorem gapNonneg : 0 ≤ gap μ P K :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => termNonneg μ P K y x

theorem gapZeroIff : gap μ P K = 0 ↔ Preserved μ P K := by
  constructor
  · intro h
    have eq (y : Y) (x : X) (hx : 0 < μ.w x) (hxy : 0 < (K x).w y) :
        P x = posterior μ P K y := by
      have row := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => Finset.sum_nonneg fun a _ => termNonneg μ P K b a)).mp h y (Finset.mem_univ _)
      have term := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => termNonneg μ P K y a)).mp row x (Finset.mem_univ _)
      exact (klDivEqZeroIff _ _ (sourceAbsCont μ P K hx hxy)).mp
        ((mul_eq_zero.mp term).resolve_left (mul_pos hx hxy).ne')
    intro y x x' hx hxy hx' hx'y
    exact (eq y x hx hxy).trans (eq y x' hx' hx'y).symm
  · intro h
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
    rcases (μ.nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul, zero_mul]
    rcases ((K x).nonneg y).eq_or_lt with hxy | hxy
    · rw [← hxy, mul_zero, zero_mul]
    rw [posteriorOfPreserved μ P K h hx hxy, klDivSelf, mul_zero]

#print axioms gapNonneg
#print axioms gapZeroIff

end

end InformationGap
