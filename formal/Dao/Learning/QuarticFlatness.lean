import Dao.Core.Kernel.Observation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# 平方残差损失的平坦窗

令 x = θ₀。在损失族 L = a(x² − 1)² + b(x − 1)² 中，Hessian 迹为
12a x² − 4a + 2b。要使迹恒等于 x²，比较系数唯一确定 a = 1/12、b = 2/12。
选这组权重是为了复现旧窗的纤维：从损失和迹可以恢复旧窗记录的训练预测 x。
此时 Gauss–Newton 迹为 (2x² + 1)/3，恰在第一项残差 x² − 1 为零（x = ±1）时等于 Hessian 迹。

分裂本身来自 L 与 θ₁ 无关：任何这样的损失都把 `![1, 0]` 与 `![1, 1]` 放在同一观测纤维，
而两点在 θ₁ = 0 上取值相反。例如 L = (x − 1)²/2 给出更粗的窗 (L, 1, 0)，
每个正损失值都对应关于 1 对称的两个 x。
-/

namespace Dao.Learning.QuarticFlatness

open Dao.Core.Kernel.Observation

noncomputable section

/-- 两个平方残差的加权和，在 x = 1 时同时插值。 -/
def quarticLoss (θ : Fin 2 → ℝ) : ℝ :=
  ((θ 0 ^ 2 - 1) ^ 2 + 2 * (θ 0 - 1) ^ 2) / 12

/-- 读取损失、两个坐标的曲率之和，以及沿第二坐标的曲率。 -/
def lossFlatnessObs (loss : (Fin 2 → ℝ) → ℝ) (θ : Fin 2 → ℝ) : ℝ × ℝ × ℝ :=
  let h₀ := deriv (deriv (fun x : ℝ => loss ![x, θ 1])) (θ 0)
  let h₁ := deriv (deriv (fun y : ℝ => loss ![θ 0, y])) (θ 1)
  (loss θ, h₀ + h₁, h₁)

/-- 全参数空间上的计算式。沿第二坐标的切片是常函数。 -/
theorem quarticFlatnessObsEq (θ : Fin 2 → ℝ) :
    lossFlatnessObs quarticLoss θ =
      ((θ 0 ^ 4 - 4 * θ 0 + 3) / 12, θ 0 ^ 2, 0) := by
  have hSlice : (fun x : ℝ => quarticLoss ![x, θ 1]) =
      (fun x => (x ^ 4 - 4 * x + 3) / 12) := by
    funext x
    dsimp [quarticLoss]
    ring
  have hFirst : deriv (fun x : ℝ => (x ^ 4 - 4 * x + 3) / 12) =
      (fun x => (4 * x ^ 3 - 4) / 12) := by
    funext x
    rw [deriv_div_const, deriv_add_const, deriv_fun_sub (by fun_prop) (by fun_prop),
      deriv_pow_field, deriv_const_mul_id]
    norm_num
  have hSecond : deriv (fun x : ℝ => (4 * x ^ 3 - 4) / 12) (θ 0) = θ 0 ^ 2 := by
    rw [deriv_div_const, deriv_sub_const, deriv_const_mul_field, deriv_pow_field]
    norm_num
    ring
  have hFlat : (fun y : ℝ => quarticLoss ![θ 0, y]) = (fun _ => quarticLoss θ) := rfl
  simp only [lossFlatnessObs, hSlice, hFirst, hSecond, hFlat, deriv_const', deriv_const,
    add_zero]
  unfold quarticLoss
  congr 1
  ring

/-- 用损失和迹重建训练预测，保留算得的两项曲率。 -/
def predictionReadout (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((w.2.1 ^ 2 + 3 - 12 * w.1) / 4, w.2)

/-- 原窗逐点由求导所得的窗读出。 -/
theorem predictionReadoutEq (θ : Fin 2 → ℝ) :
    predictionReadout (lossFlatnessObs quarticLoss θ) = (θ 0, θ 0 ^ 2, 0) := by
  rw [quarticFlatnessObsEq]
  unfold predictionReadout
  congr 1
  ring

/-- 计算窗的纤维恰好是训练预测的等值集。 -/
theorem quarticFlatnessFiberIff (θ φ : Fin 2 → ℝ) :
    lossFlatnessObs quarticLoss θ = lossFlatnessObs quarticLoss φ ↔ θ 0 = φ 0 := by
  constructor
  · intro h
    have hPred := congrArg predictionReadout h
    rw [predictionReadoutEq, predictionReadoutEq] at hPred
    exact congrArg Prod.fst hPred
  · intro h
    rw [quarticFlatnessObsEq, quarticFlatnessObsEq, h]

/-- 同一零损失纤维上的两个插值点拆开 θ₁ = 0。对计算窗的任意读出，
Core 据此排除精确解码器与同时充分、必要的闭合证书。取恒等映射即得计算窗本身。 -/
theorem quarticFlatnessFiberSplitWall {O : Type*} (readout : ℝ × ℝ × ℝ → O) :
    let obs := readout ∘ lossFlatnessObs quarticLoss
    let deployOK := fun θ : Fin 2 → ℝ => θ 1 = 0
    obs ![1, 0] = obs ![1, 1] ∧ FiberSplit obs deployOK ∧
    (¬ ∃ dec : O → Prop, ∀ θ, deployOK θ ↔ dec (obs θ)) ∧
    (∀ cert, Closed (fun a b => obs a = obs b) cert →
      ¬ ((∀ θ, deployOK θ → cert θ) ∧ (∀ θ, cert θ → deployOK θ))) := by
  intro obs deployOK
  have hAgree : obs ![1, 0] = obs ![1, 1] := by
    apply congrArg readout
    exact (quarticFlatnessFiberIff _ _).2 rfl
  have hSplit : FiberSplit obs deployOK :=
    ⟨![1, 0], ![1, 1], hAgree, rfl, by simp [deployOK]⟩
  exact ⟨hAgree, hSplit, fiberSplitRefutesReadsOff hSplit, fiberSplitRefutesClosedCert hSplit⟩

end
end Dao.Learning.QuarticFlatness
