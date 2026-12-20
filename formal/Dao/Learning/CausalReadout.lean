import Dao.Learning.CompressionBridge

/-! # 实值读出的容差双模拟 -/

namespace Dao.Learning.CausalReadout

open Dao.Core.Kernel.Fixpoint Dao.Core.Structure.CausalCompression Dao.Core.Structure.SurgicalIntervention
open Dao.Learning.CompressionBridge
open Filter
open scoped Topology

variable {S Q Idx Mech Out Code : Type*} {Val : Idx → Type*}

/-- 在相同的被动步和容许干预下，读数始终相差至多 ε 的最大关系。 -/
def readoutBisim (C : CausalCompressionSystem S Q Idx Val Mech Out) (pred : S → ℝ) (ε : ℝ)
    (s t : S) : Prop :=
  Gfp (fun R p => |pred p.1 - pred p.2| ≤ ε ∧
    R (passiveStep C.modular C.sys p.1, passiveStep C.modular C.sys p.2) ∧
    ∀ i m, C.interventions i m →
      R (doStep C.modular C.sys i m p.1, doStep C.modular C.sys i m p.2)) (s, t)

/-- 同纤维的两态沿共同的被动步和容许干预始终相差至多 ε。
以商码 q 为读出，Core 的精确商定理保证每一步仍同码；同码时的读数界
把这个精确双模拟送入原动力学的 ε 双模拟。 -/
theorem fiberReadoutBisim {C : CausalCompressionSystem S Q Idx Val Mech Out}
    {pred : S → ℝ} {q : S → Code} {ε : ℝ} (h : ApproxCausalQuotient C pred q ε)
    {s t : S} (hst : q s = q t) : readoutBisim C pred ε s t := by
  let codeSystem : CausalCompressionSystem S Q Idx Val Mech Code := { C with eval := q }
  have quotient : IsCausalQuotient codeSystem q :=
    ⟨fun _ _ eqCode => eqCode, h.passiveClosed, h.surgicalClosed⟩
  have sameCodes := causalQuotientRefinesCausalEquiv codeSystem q quotient hst
  apply gfpMono (F := causalBisimStep codeSystem) _ (s, t) sameCodes
  intro R p step
  exact ⟨h.readoutApprox _ _ step.1, step.2⟩

/-- 零容差时，两种双模拟的单步条件等价，故最大关系逐点相同。 -/
theorem readoutBisimZeroIff (C : CausalCompressionSystem S Q Idx Val Mech ℝ) (s t : S) :
    readoutBisim C C.eval 0 s t ↔ CausalEquiv C s t := by
  constructor
  · apply gfpMono _ (s, t)
    intro R p h
    exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp h.1), h.2⟩
  · apply gfpMono _ (s, t)
    intro R p h
    exact ⟨by simp [h.1], h.2⟩

/-- 在系统自身的读出上取零容差，同纤维两态因果等价。 -/
theorem fiberCausalEquivOfZero {C : CausalCompressionSystem S Q Idx Val Mech ℝ}
    {q : S → Code} (h : ApproxCausalQuotient C C.eval q 0) {s t : S} (hst : q s = q t) :
    CausalEquiv C s t :=
  (readoutBisimZeroIff C s t).mp (fiberReadoutBisim h hst)

/-- 读出逐点收敛、容差收敛到 ε 时，同一纤维在极限中仍满足 ε 双模拟。 -/
theorem fiberReadoutBisimOfTendsto {C : CausalCompressionSystem S Q Idx Val Mech Out}
    {q : S → Code} (pred : ℕ → S → ℝ) (predLim : S → ℝ) (err : ℕ → ℝ) {ε : ℝ}
    (hApprox : ∀ n, ApproxCausalQuotient C (pred n) q (err n))
    (hErr : Tendsto err atTop (𝓝 ε))
    (hPred : ∀ s, Tendsto (fun n => pred n s) atTop (𝓝 (predLim s)))
    {s t : S} (hst : q s = q t) : readoutBisim C predLim ε s t := by
  apply fiberReadoutBisim (q := q) _ hst
  refine ⟨fun a b hab => ?_, (hApprox 0).passiveClosed, (hApprox 0).surgicalClosed⟩
  exact le_of_tendsto_of_tendsto' ((hPred a).sub (hPred b)).abs hErr
    (fun n => (hApprox n).readoutApprox a b hab)

/-- 容差趋零且极限读出等于 C.eval 时，得到原系统 C 的同纤维因果等价。 -/
theorem fiberCausalEquivOfTendsto {C : CausalCompressionSystem S Q Idx Val Mech ℝ}
    {q : S → Code} (pred : ℕ → S → ℝ) (predLim : S → ℝ) (err : ℕ → ℝ)
    (hApprox : ∀ n, ApproxCausalQuotient C (pred n) q (err n))
    (hErr : Tendsto err atTop (𝓝 0))
    (hPred : ∀ s, Tendsto (fun n => pred n s) atTop (𝓝 (predLim s)))
    (hEval : predLim = C.eval) {s t : S} (hst : q s = q t) : CausalEquiv C s t := by
  exact fiberCausalEquivOfZero (hEval ▸ approxCausalQuotientOfTendsto pred predLim err
    hApprox hErr hPred) hst

end Dao.Learning.CausalReadout
