import Dao.Analysis.QuantitativeLift

/-! # 确定性微观动力学的多步商关系 -/

namespace Dao.Analysis.QuotientRollout

open Dao.Core.Kernel.Observation Dao.Analysis.Probability Dao.Analysis.QuantitativeLift

variable {S Q : Type*} [Fintype S] [Fintype Q]

/-- 逐行误差至多 ε 时，从任意微观初始分布出发，投影律与宏观律的 T 步误差至多 Tε。 -/
theorem rolloutTvBound (q : S → Q) (K : FinKernel S S) (L : FinKernel Q Q) {ε : ℝ}
    (hRow : ∀ s, tvDist (pushMap q (K s)) (L (q s)) ≤ ε) (p : FinDist S) (T : ℕ) :
    tvDist (pushMap q (iterKernel K T p)) (iterKernel L T (pushMap q p)) ≤ T * ε :=
  epsqIterTvBound q K L hRow p T

/-- 微观步确定时，2Tε < 1 保证 T 步商关系有函数性。不同 Dirac 律相距 1，
因而同一纤维的两个确定后继无法同时落在宏观律的 Tε 球内。 -/
theorem rolloutQuotRelFunctional (q : S → Q) (next : S → S) (L : FinKernel Q Q) {ε : ℝ}
    (hRow : ∀ s, tvDist (diracDist (q (next s))) (L (q s)) ≤ ε) (T : ℕ)
    (hSep : 2 * (T * ε) < 1) :
    ∀ k y z, quotRel q (fun s t => t = next^[T] s) k y →
      quotRel q (fun s t => t = next^[T] s) k z → y = z := by
  let K : FinKernel S S := fun s => diracDist (next s)
  have fromPoint (n : ℕ) (s : S) : iterKernel K n (diracDist s) = diracDist (next^[n] s) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterKernel, ih, ← pushMapEqPushKernelDirac next, pushMapDirac, Function.iterate_succ_apply']
  apply QuotientLaw.diracQuotRelFunctional q (next^[T]) (fun k => iterKernel L T (diracDist k)) _ hSep
  intro s
  have row (u : S) : tvDist (pushMap q (K u)) (L (q u)) ≤ ε := by
    simpa only [K, pushMapDirac] using hRow u
  simpa only [fromPoint, pushMapDirac] using rolloutTvBound q K L row (diracDist s) T

end Dao.Analysis.QuotientRollout
