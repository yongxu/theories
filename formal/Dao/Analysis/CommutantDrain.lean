import Dao.Analysis.QuantumExactSlice
import Dao.Core.Kernel.Observation

/-! # 环境重置在局部偏迹窗下的纤维分裂 -/

namespace Dao.Analysis.CommutantDrain

open Dao.Analysis.QuantumExactSlice Dao.Core.Kernel.Observation

/-- 环境投影 `|1⟩⟨1|` 在联合态上的期望值为一。 -/
def envWitnessOne (ρ : QMat 4) : Prop :=
  qMatTrace (qMatMul ρ (embedCommutantB projZ1)) = QRoot2I.one

/-- 重置前后的联合态有相同的局部偏迹，只有重置前的态满足 `envWitnessOne`。 -/
theorem commutantDrainFiberSplit : FiberSplit partialTraceEnvQ envWitnessOne := by
  obtain ⟨hLocal, hBefore, hAfter⟩ := commutantDrainBlindToLocalWitness
  refine ⟨mixedAWithEnv1, _, hLocal.symm, hBefore, ?_⟩
  rw [envWitnessOne, hAfter]
  decide

/-- 任何只依赖局部偏迹的证书，都无法同时可靠且完备地判定环境投影的期望值为一。 -/
theorem commutantDrainNoLocalCert (cert : QMat 4 → Prop)
    (hLocal : Closed (fun ρ σ => partialTraceEnvQ ρ = partialTraceEnvQ σ) cert) :
    ¬ ((∀ ρ, envWitnessOne ρ → cert ρ) ∧ (∀ ρ, cert ρ → envWitnessOne ρ)) :=
  fiberSplitRefutesClosedCert commutantDrainFiberSplit cert hLocal

end Dao.Analysis.CommutantDrain
