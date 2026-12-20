import Dao.Analysis.Dynamics
import Dao.Analysis.GeometricIncrement
import Dao.Core.Dissipation.StorageEscape

/-! # 二次目标梯度步的范数球逃逸 -/

namespace Dao.Analysis.OvershootEscape

open Dao.Analysis.Operational Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Fixpoint

/-- 二次目标的一步更新将范数乘以 `|η * β - 1|`。该因子大于一时，从任一正范数
初态出发，每个有限半径都有越界时刻，初态也就落在该球的存续核之外。 -/
theorem overshootNormBallEscape {d : ℕ} {β η : ℝ} (rate : 1 < |η * β - 1|)
    (w₀ : Fin d → ℝ) (initial : 0 < eucNorm w₀) (R : ℝ) :
    let step := fun w : Fin d → ℝ => w - η • (β • w)
    let orbit := fun t : ℕ => Nat.rec w₀ (fun _ w => step w) t
    (∃ t, R < eucNorm (orbit t)) ∧
      ¬ ViabilityKernel (detProcess step) (fun w => eucNorm w ≤ R) w₀ := by
  intro step orbit
  obtain ⟨δ, hδ, gain, n, crosses⟩ :=
    Dao.Analysis.GeometricIncrement.geometricUniformIncrement initial rate R
  have scale (w : Fin d → ℝ) : eucNorm (step w) = |η * β - 1| * eucNorm w := by
    have eq : step w = (1 - η * β) • w := by
      ext i
      simp only [step, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [eq, eucNormSmul, abs_sub_comm]
  obtain ⟨⟨t, _, out⟩, escape⟩ := Dao.Core.Dissipation.StorageEscape.uniformIncrementEscape
    (P := detProcess step) realOrderedScale (fun w => eucNorm w ≤ R) eucNorm orbit δ R hδ.le
    (fun _ => Reach.ofStep (a := ()) rfl)
    (fun i _ h => (gain _ h).trans_eq (scale (orbit i)).symm)
    (fun _ h => h) ⟨n, not_le.mpr crosses⟩
  exact ⟨⟨t, lt_of_not_ge out⟩, escape⟩

open Dao.Analysis.Dynamics

/-- 从全一初态运行一维二次梯度步。在过冲区间内，每个范数球都排除此初态的存续性。 -/
theorem overshootInstabilityNotViable {β η : ℝ} (hBeta : 0 < β) (hEta : 2 / β < η) (R : ℝ) :
    ¬ ViabilityKernel (detProcess (gradStep (quadGrad β) η))
      (fun w => eucNorm w ≤ R) (fun _ => 1) := by
  have rate : 1 < |η * β - 1| := by
    have overshoot := (div_lt_iff₀ hBeta).mp hEta
    exact lt_of_lt_of_le (by linarith : 1 < η * β - 1) (le_abs_self _)
  exact (overshootNormBallEscape rate (fun _ : Fin 1 => 1) (by simp [eucNormFin1]) R).2

end Dao.Analysis.OvershootEscape
