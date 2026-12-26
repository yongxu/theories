import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Quotients.QuantitativeLift

/-!
# Deterministic Multi-Step & Surgical Quotient Bridges

**Main theorem.** `rolloutTvBound`: if every single-step pushforward agrees with `L` within TV `ε`, then `T`-step iterated kernels stay within `T * ε`.

Proved inside this model:
- Merged `QuotientRollout`: `rolloutTvBound` and `rolloutQuotRelFunctional` (`2Tε < 1` forces
  functional `T`-step quotient relation).
- Merged `SurgicalQuotient`: `existsDiracZeroIffModularSurgicalQuotient`,
  `modularSurgicalQuotientOfTvLtHalf`, `identityQuotientFailsSpecifiedMacroLaw`, and
  `halfTvAllowsSplitSurgicalFiber`.

Scope:
- Merges the former micro-shards `QuotientRollout.lean` and `SurgicalQuotient.lean`.

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Quotients`).
-/

namespace Dao.Analysis.Quotients.DeterministicQuotientBridge

open Dao.Core.Kernel.Observation Dao.Core.Structure.SurgicalIntervention
open Dao.Analysis.Probability.Divergences Dao.Analysis.Quotients.QuantitativeLift

/-! ## 1. Deterministic Multi-Step Rollout Quotient Relation -/

section Rollout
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
  apply diracQuotRelFunctional q (next^[T]) (fun k => iterKernel L T (diracDist k)) _ hSep
  intro s
  have row (u : S) : tvDist (pushMap q (K u)) (L (q u)) ≤ ε := by
    simpa only [K, pushMapDirac] using hRow u
  simpa only [fromPoint, pushMapDirac] using rolloutTvBound q K L row (diracDist s) T
end Rollout

/-! ## 2. Deterministic Surgical Steps & Core Surgical Quotient -/

section Surgical
variable {S Q Idx Mech : Type*} {Val : Idx → Type*} [Fintype S] [Fintype Q]
variable (q : S → Q) (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
  (scope : Idx → Idx → Prop) (I : Idx → Mech → Prop)

/-- 这是通往 Core 定义的桥。两侧量化同一个宏观步；
`liftTwoDiracEpsZeroIffCommuting` 把 Dirac 核的零总变差化为交换方块，
`liftTwoDiracSurgicalIsolationPointwise` 与 `diracChannelMarginal` 给出通道边缘相等
与逐点写隔离的两个方向。证明直接展开 `ModularSurgicalQuotient`，无需 Core 定理。 -/
theorem existsDiracZeroIffModularSurgicalQuotient :
    (∃ reducedDo : Q → Idx → Mech → Q,
      IsEpsApproxSurgicalQuotient q M sys scope I (fun f s => diracDist (M.stepOf f s))
        (fun k i m => diracDist (reducedDo k i m)) 0) ↔
      ModularSurgicalQuotient q M sys scope I := by
  constructor
  · rintro ⟨reducedDo, h⟩
    refine ⟨⟨reducedDo, ?_⟩, h.1, ?_⟩
    · intro i m hi
      have sq := liftTwoDiracEpsZeroIffCommuting (Act := Unit) q
        (fun s _ => doStep M sys i m s) (fun k _ => reducedDo k i m)
      exact fun s => sq.mp (fun u _ => h.2.2 i m hi u) s ()
    · intro i m j s hi hj
      exact liftTwoDiracSurgicalIsolationPointwise q M sys scope I M.stepOf _ h hi hj s
  · rintro ⟨⟨reducedDo, commutes⟩, isolated⟩
    refine ⟨reducedDo, isolated.1, ?_, ?_⟩
    · intro i m j s hi hj v
      simp only [diracChannelMarginal]
      rw [show M.channel j (M.stepOf (M.override sys i m) s) = M.channel j (M.stepOf sys s)
        from isolated.2 i m j s hi hj]
    · intro i m hi s
      change tvDist (pushMap q (diracDist (doStep M sys i m s)))
        (diracDist (reducedDo (q s) i m)) ≤ 0
      rw [pushMapDirac, commutes i m hi s, tvDistSelf]

/-- 逐行总变差至多 ε 且 2ε < 1 时，同纤维的确定后继有相同的宏观值。
Core 的 `surgicalQuotientExistsIff` 由此给出精确手术商。沿用该判据的截面假设，
`q` 必为满射，因此每个宏观状态都有代表元，任何交换的宏观步在允许干预下都满足原误差界。 -/
theorem modularSurgicalQuotientOfTvLtHalf
    (sectionMap : Q → S) (hBack : ∀ k, q (sectionMap k) = k)
    (macroLaw : Q → Idx → Mech → FinDist Q) {ε : ℝ} (hSep : 2 * ε < 1)
    (h : IsEpsApproxSurgicalQuotient q M sys scope I
      (fun f s => diracDist (M.stepOf f s)) macroLaw ε) :
    ModularSurgicalQuotient q M sys scope I ∧
      ∀ reducedDo : Q → Idx → Mech → Q,
        (∀ i m, I i m → ∀ s, q (doStep M sys i m s) = reducedDo (q s) i m) →
        ∀ k i m, I i m → tvDist (diracDist (reducedDo k i m)) (macroLaw k i m) ≤ ε := by
  constructor
  · apply (surgicalQuotientExistsIff q sectionMap hBack M sys scope I).mpr
    refine ⟨?_, h.1, ?_⟩
    · intro i m hi
      apply (passiveClosedIffFiberFunctional q (doStep M sys i m)).mp
      apply diracQuotRelFunctional q _ (fun k => macroLaw k i m) _ hSep
      intro s
      simpa only [doStep, pushMapDirac] using h.2.2 i m hi s
    · intro i m j s hi hj
      exact liftTwoDiracSurgicalIsolationPointwise q M sys scope I M.stepOf macroLaw h hi hj s
  · intro reducedDo commutes k i m hi
    have row := h.2.2 i m hi (sectionMap k)
    change tvDist (pushMap q (diracDist (doStep M sys i m (sectionMap k))))
      (macroLaw (q (sectionMap k)) i m) ≤ ε at row
    simpa only [pushMapDirac, commutes i m hi, hBack] using row

/-- 反例共用的单通道系统。每次干预都执行同一个确定步。 -/
def singleChannelSystem {X : Type*} (step : X → X) : ModularSystem X Unit (fun _ => X) Unit where
  channel _ s := s
  mech _ := ()
  stepOf _ := step
  override _ _ m _ := m
  overrideEq _ _ _ := rfl
  overrideNe _ _ _ _ _ := Subsingleton.elim _ _

/-- 这个反例排除对指定 `KBarDo` 的双向等价。恒等步有恒等商，但指定恒取 δfalse
的宏观核在 true 处误差为 1。旧定理 `liftTwoZeroEpsRecoversExactQuotient` 以零误差为前提，仍然成立。 -/
theorem identityQuotientFailsSpecifiedMacroLaw :
    let M := singleChannelSystem (id : Bool → Bool)
    let macroLaw := fun (_ : Bool) (_ _ : Unit) => diracDist false
    ModularSurgicalQuotient id M M.mech (fun _ _ => True) (fun _ _ => True) ∧
      tvDist (pushMap id (diracDist (doStep M M.mech () () true))) (macroLaw true () ()) = 1 ∧
      ¬ IsEpsApproxSurgicalQuotient id M M.mech (fun _ _ => True) (fun _ _ => True)
        (fun f s => diracDist (M.stepOf f s)) macroLaw 0 := by
  have row : tvDist (pushMap id (diracDist true)) (diracDist false) = 1 := by
    rw [pushMapDirac]
    norm_num [tvDist, diracDist, Fintype.sum_bool]
  refine ⟨⟨⟨fun k _ _ => k, fun _ _ _ _ => rfl⟩, fun _ => trivial,
    fun _ _ _ _ _ hj => (hj trivial).elim⟩, row, ?_⟩
  intro h
  have bad := h.2.2 () () trivial true
  change tvDist (pushMap id (diracDist true)) (diracDist false) ≤ 0 at bad
  linarith

/-- 在 ε = 1/2 处，公平硬币与两个 Dirac 后继各相距 1/2。窗只读第一位，截面为
`k ↦ (k, false)`；交换两位后，同纤维的 (false, false) 与 (false, true) 投到两个不同后继。 -/
theorem halfTvAllowsSplitSurgicalFiber :
    let M := singleChannelSystem (Prod.swap : Bool × Bool → Bool × Bool)
    let q := (Prod.fst : Bool × Bool → Bool)
    IsEpsApproxSurgicalQuotient q M M.mech (fun _ _ => True) (fun _ _ => True)
        (fun f s => diracDist (M.stepOf f s)) (fun _ _ _ => fairBool) (1 / 2) ∧
      ¬ ModularSurgicalQuotient q M M.mech (fun _ _ => True) (fun _ _ => True) := by
  constructor
  · refine ⟨fun _ => trivial, fun _ _ _ _ _ hj => (hj trivial).elim, ?_⟩
    intro _ _ _ s
    rw [pushMapDirac]
    change tvDist (diracDist s.2) fairBool ≤ 1 / 2
    cases s.2 <;> norm_num [tvDist, diracDist, fairBool, Fintype.sum_bool]
  · rintro ⟨⟨reducedDo, commutes⟩, _⟩
    have left : false = reducedDo false () () := commutes () () trivial (false, false)
    have right : true = reducedDo false () () := commutes () () trivial (false, true)
    exact Bool.noConfusion (left.trans right.symm)
end Surgical

end Dao.Analysis.Quotients.DeterministicQuotientBridge
