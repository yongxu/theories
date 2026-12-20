import Dao.Analysis.Probability

/-! # 商纤维内的总变差与确定性后继 -/

namespace Dao.Analysis.QuotientLaw

open Dao.Analysis.Probability Dao.Core.Kernel.Observation
open scoped BigOperators

variable {S Q : Type*} [Fintype Q]

/-- 每条投影律都在宏观预测的 ε 球内，则同纤维的两条律相距至多 2ε。 -/
theorem fiberTvLe (q : S → Q) (law : S → FinDist Q) (macroLaw : Q → FinDist Q)
    {ε : ℝ} (h : ∀ s, tvDist (law s) (macroLaw (q s)) ≤ ε) {s t : S} (hst : q s = q t) :
    tvDist (law s) (law t) ≤ 2 * ε := by
  apply mergedReadsAlike (reads := fun center μ => tvDist μ center ≤ ε)
    (same := fun μ ν => tvDist μ ν ≤ 2 * ε) (judge := macroLaw) _ hst (h s) (h t)
  intro center μ ν hμ hν
  rw [tvDistSymm ν center] at hν
  linarith [tvDistTriangle μ center ν]

/-- 半径小于 1/2 时，同一宏观预测附近的 Dirac 后继唯一。 -/
theorem diracQuotRelFunctional (q : S → Q) (next : S → S) (macroLaw : Q → FinDist Q)
    {ε : ℝ} (h : ∀ s, tvDist (diracDist (q (next s))) (macroLaw (q s)) ≤ ε)
    (hSep : 2 * ε < 1) :
    ∀ k y z, quotRel q (fun s t => t = next s) k y →
      quotRel q (fun s t => t = next s) k z → y = z := by
  apply (quotRelFunctionalIff q _).mpr
  rintro s t hst _ _ rfl rfl
  have hPair := fiberTvLe q _ macroLaw h hst
  by_contra hne
  classical
  have hDist : tvDist (diracDist (q (next s))) (diracDist (q (next t))) = 1 := by
    unfold tvDist
    have hTerm (x : Q) :
        |(diracDist (q (next s))).w x - (diracDist (q (next t))).w x| =
          (if x = q (next s) then (1 : ℝ) else 0) + (if x = q (next t) then 1 else 0) := by
      by_cases hs : x = q (next s)
      · subst x
        simp [diracDist, hne]
      · by_cases ht : x = q (next t) <;> simp [diracDist, hs, ht, Ne.symm hne]
    simp_rw [hTerm]
    norm_num [Finset.sum_add_distrib]
  linarith

end Dao.Analysis.QuotientLaw
