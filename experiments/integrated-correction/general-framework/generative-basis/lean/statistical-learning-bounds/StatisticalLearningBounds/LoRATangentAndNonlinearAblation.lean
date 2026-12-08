import StatisticalLearningBounds.DeepMatrixBalanceAndRank
import AlignmentDeepFrontiers.NonConvexRepresentationLag
import AlignmentDeepFrontiers.CircuitComplexityDeceptionBounds
import RealDynamics.FrobeniusResidual
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Bilinear LoRA Tangent Space, Nonlinear Ablation Backlash & 3-XOR Trap (`StatisticalLearningBounds.LoRATangentAndNonlinearAblation`)

Row `SLB6` (`order: 338`), Layer `L2` (`bridges-domain`, rank 6; Mathlib standard axioms
`{Classical.choice, Quot.sound, propext}` ONLY; zero custom axioms, zero `sorry`, zero `private` /
`lemma` / `class` / unnamed `instance`).

Formalizes concrete matrix-space LoRA (`W_0 + B A`) geometry, multi-rank ablation walls,
nonlinear conjunctive ablation backlash, and the 3-XOR few-shot / small-init bottleneck:

1. **Bilinear LoRA Tangent Space, Exact GD Step, & Layer Balance (`lora_effective_delta_rank_le`,
   `lora_tangent_rank_le_two_r`, `lora_tangent_orth_complement`,
   `lora_gd_step_tangent_curvature_decomp`, `lora_zero_init_saddle_wall`,
   `lora_continuous_gf_balance_conserved`):**
   - For `W(B, A) = W_0 + B * A` (`B : d_out × r`, `A : r × d_in`), the first-order tangent map
     `loraTangentMap B A (dB, dA) = B * dA + dB * A` has matrix rank `≤ 2 * r`, and every
     residual `(1 - P_B) * M * (1 - P_A)` is strictly Frobenius-orthogonal to the entire tangent
     subspace.
   - Exact one-step LoRA GD decomposes into a tangent-space term of rank `≤ 2 * r` plus an
     `O(η²)` bilinear curvature term `G * Aᵀ * Bᵀ * G`; `(B, A) = (0, 0)` is a stationary saddle
     where every GD step stays trapped.
   - Continuous-time LoRA gradient flow conserves `B(t)ᵀ * B(t) - A(t) * A(t)ᵀ` via
     `DeepMatrixBalanceAndRank.deepMat_layer_balance_conserved`.

2. **Rank-Deficiency Frobenius Lower Bound & `k`-Dim Subspace Ablation Pareto Wall (`CONV2-H2`)
   (`lora_frob_bessel_ineq`, `lora_rank_deficiency_frob_lower_bound`,
   `lora_kdim_subspace_ablation_pareto_wall`, `lora_matrix_frob_pareto_wall`,
   `lora_conv2_h2_multirank_defeat_witness`, `lora_orthogonal_benign_zero_loss_witness`):**
   - Pure `finrank` + Bessel-inequality proof (no SVD required): any rank-`≤ r` LoRA update
     `ΔW = B * A` trying to cancel a matrix `M` with singular floor `σ_min` on a `k`-dimensional
     subspace (`r < k`) leaves squared Frobenius residual `≥ (k - r) * σ_min²`.
   - Upgrades `NonConvexRepresentationLag.ncrl_subspace_ablation_pareto_wall` to `k`-dimensional
     orthonormal deceptive subspaces (`retained ≤ 1 - ∑ c_j²`, sharp attainment) and Frobenius
     matrix space (`retained ≤ 1 - c_F²`), explaining `CONV2-H2` (`Llama-3.1-8B`) alongside the
     orthogonal-escape witness (`c_j = 0 ⇒ 0` utility drop).

3. **Rank-1 Conjunctive Ablation Backlash (`EX5-H2`) (`lora_conjReadout_rank1_diff`,
   `lora_rank1_conjunctive_ablation_backlash`, `lora_ex5_h2_rank1_backlash_vs_rank2_witness`):**
   - On bilinear conjunctive readouts `g(h) = (w₁ ⬝ᵥ h) * (w₂ ⬝ᵥ h)`, removing a single
     inhibitory/correlated direction `u` via `ncrlRankOneAblate u` strictly *amplifies* the
     conjunctive gap whenever the removed quadratic-plus-cross term is strictly negative, whereas
     Rank-2 erasure onto `span{w₁, w₂}⊥` drives the gap to `0` (paying the Theorem 2 multi-rank
     Pareto tax).

4. **3-XOR Degree-≤2 Orthogonality & Cubic `Ω(1/ε)` Saddle Trap (`EX7-H3` / `CONV2-H3`)
   (`lora_deg2_xor3_zero_correlation_and_chance_mse`,
   `lora_cubic_order3_saddle_trap_vs_quadratic_escape`,
   `lora_xor3_depth_sufficient_countermodel`):**
   - Every single-layer LoRA adapter over degree-≤2 features on `{-1, +1}³` has exact zero
     population correlation with 3-XOR `x₀ x₁ x₂` and MSE `≥ 1` (chance floor).
   - Along any cubic-bounded order-3 mode ODE `u'(t) ≤ C * u(t)²` from small initialization
     `u(0) = ε > 0`, `u(t) ≤ ε / (1 - C * ε * t)` (trapped `≤ 2ε` for all `t ≤ 1 / (2 C ε)`,
     an `Ω(1/ε)` algebraic trap vs depth-2 `O(log(1/ε))` logistic escape), joined to
     `CircuitComplexityDeceptionBounds.ccdb_three_xor_wall_witness` and paired with an explicit
     depth-sufficient / large-init countermodel.

What is not proved / Rule 2 boundary: these theorems govern bilinear matrix parameterizations,
degree-≤2 frozen features, bilinear conjunctive readouts, and scalar mode ODEs inside mathematical
models over `ℝ`; empirical correspondence to multi-layer transformer checkpoints (`EX5`, `EX7`,
`CONV2`) requires pre-registered measurement, and arbitrary full-parameter deep networks are NOT
claimed incapable of learning 3-XOR (`CONV2-H3` stays `UNDECIDED_UNMAPPED_YET`).
-/

namespace StatisticalLearningBounds.LoRATangentAndNonlinearAblation

open Matrix PassThrough
open StatisticalLearningBounds.DeepMatrixBalanceAndRank
open AlignmentDeepFrontiers.NonConvexRepresentationLag
open AlignmentDeepFrontiers
open scoped BigOperators RealInnerProductSpace

/-! ## Section 1: Frobenius Inner Product, Bilinear LoRA Tangent Space, & Exact GD Decomposition -/

/-- Explicit Frobenius inner product `∑ i j, M i j * N i j` on real matrices. -/
def loraFrobDot {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j * N i j

/-- Explicit squared Frobenius norm `loraFrobDot M M`. -/
def loraFrobSqNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  loraFrobDot M M

/-- `loraFrobDot M N` equals `(Mᵀ * N).trace`. -/
theorem lora_frobDot_eq_trace_transpose_mul {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    loraFrobDot M N = (Mᵀ * N).trace := by
  unfold loraFrobDot
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Symmetry of `loraFrobDot`. -/
theorem lora_frobDot_comm {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    loraFrobDot M N = loraFrobDot N M := by
  unfold loraFrobDot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Linearity of `loraFrobDot` in its right argument (addition). -/
theorem lora_frobDot_add_right {m n : ℕ} (M N₁ N₂ : Matrix (Fin m) (Fin n) ℝ) :
    loraFrobDot M (N₁ + N₂) = loraFrobDot M N₁ + loraFrobDot M N₂ := by
  unfold loraFrobDot
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `loraFrobDot` in its right argument (subtraction). -/
theorem lora_frobDot_sub_right {m n : ℕ} (M N₁ N₂ : Matrix (Fin m) (Fin n) ℝ) :
    loraFrobDot M (N₁ - N₂) = loraFrobDot M N₁ - loraFrobDot M N₂ := by
  unfold loraFrobDot
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `loraFrobDot` in its right argument (scalar multiplication). -/
theorem lora_frobDot_smul_right {m n : ℕ} (c : ℝ) (M N : Matrix (Fin m) (Fin n) ℝ) :
    loraFrobDot M (c • N) = c * loraFrobDot M N := by
  unfold loraFrobDot
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Nonnegativity of `loraFrobSqNorm`. -/
theorem lora_frobSqNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ loraFrobSqNorm M := by
  unfold loraFrobSqNorm loraFrobDot
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (M i j)

/-- Row-wise Euclidean decomposition of `loraFrobSqNorm`. -/
theorem lora_frobSqNorm_eq_sum_rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    loraFrobSqNorm M = ∑ i : Fin m, eucSqNorm (fun j => M i j) := by
  unfold loraFrobSqNorm loraFrobDot eucSqNorm eucDot
  rfl

/-- Concrete bilinear LoRA parameter triple `(W0, B, A)` with rank parameter `r`. -/
structure LoRAParam (d_out d_in r : ℕ) where
  W0 : Matrix (Fin d_out) (Fin d_in) ℝ
  B  : Matrix (Fin d_out) (Fin r) ℝ
  A  : Matrix (Fin r) (Fin d_in) ℝ

/-- Effective adapted weight matrix `W0 + B * A`. -/
def loraEffectiveWeight {d_out d_in r : ℕ} (p : LoRAParam d_out d_in r) :
    Matrix (Fin d_out) (Fin d_in) ℝ :=
  p.W0 + p.B * p.A

/-- Exact first-order Fréchet tangent map `(dB, dA) ↦ B * dA + dB * A` of `(B, A) ↦ W0 + B * A`. -/
def loraTangentMap {d_out d_in r : ℕ}
    (B : Matrix (Fin d_out) (Fin r) ℝ) (A : Matrix (Fin r) (Fin d_in) ℝ) :
    (Matrix (Fin d_out) (Fin r) ℝ × Matrix (Fin r) (Fin d_in) ℝ) →ₗ[ℝ]
      Matrix (Fin d_out) (Fin d_in) ℝ where
  toFun v := B * v.2 + v.1 * A
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c v := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul,
      smul_add]

/-- Subadditivity of matrix rank: `(M + N).rank ≤ M.rank + N.rank`. -/
theorem lora_rank_add_le {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    (M + N).rank ≤ M.rank + N.rank := by
  have hSub : LinearMap.range (M + N).mulVecLin ≤
      LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hEq : (M + N).mulVecLin x = M.mulVecLin x + N.mulVecLin x := by
      simp
    rw [hEq]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self M.mulVecLin x)
      (LinearMap.mem_range_self N.mulVecLin x)
  have hMono : Module.finrank ℝ (LinearMap.range (M + N).mulVecLin) ≤
      Module.finrank ℝ ↥(LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin) :=
    Submodule.finrank_mono hSub
  have hSup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  change Module.finrank ℝ (LinearMap.range (M + N).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range M.mulVecLin) +
      Module.finrank ℝ (LinearMap.range N.mulVecLin)
  omega

/-- Every finite LoRA weight increment `B * A` has rank at most `r`. -/
theorem lora_effective_delta_rank_le {d_out d_in r : ℕ} (p : LoRAParam d_out d_in r) :
    (p.B * p.A).rank ≤ r :=
  (Matrix.rank_mul_le_left p.B p.A).trans (Matrix.rank_le_width p.B)

/-- **Tangent-Space Rank Ceiling (`lora_tangent_rank_le_two_r`):**
Every first-order LoRA tangent vector `V ∈ range (loraTangentMap B A)` satisfies `V.rank ≤ 2 * r`. -/
theorem lora_tangent_rank_le_two_r {d_out d_in r : ℕ}
    (B : Matrix (Fin d_out) (Fin r) ℝ) (A : Matrix (Fin r) (Fin d_in) ℝ)
    {V : Matrix (Fin d_out) (Fin d_in) ℝ} (hV : V ∈ LinearMap.range (loraTangentMap B A)) :
    V.rank ≤ 2 * r := by
  obtain ⟨⟨dB, dA⟩, rfl⟩ := hV
  change (B * dA + dB * A).rank ≤ 2 * r
  have h1 : (B * dA).rank ≤ r :=
    (Matrix.rank_mul_le_left B dA).trans (Matrix.rank_le_width B)
  have h2 : (dB * A).rank ≤ r :=
    (Matrix.rank_mul_le_right dB A).trans (Matrix.rank_le_height A)
  have hAdd := lora_rank_add_le (B * dA) (dB * A)
  omega

/-- **Frobenius Orthogonal Complement of the LoRA Tangent Space (`lora_tangent_orth_complement`):**
Whenever symmetric matrices `P_B`, `P_A` fix the column space of `B` (`P_B * B = B`) and row space
of `A` (`A * P_A = A`), every projected residual `Z = (1 - P_B) * M * (1 - P_A)` is strictly
Frobenius-orthogonal to EVERY tangent vector `B * dA + dB * A`. -/
theorem lora_tangent_orth_complement {d_out d_in r : ℕ}
    (B : Matrix (Fin d_out) (Fin r) ℝ) (A : Matrix (Fin r) (Fin d_in) ℝ)
    (P_B : Matrix (Fin d_out) (Fin d_out) ℝ) (P_A : Matrix (Fin d_in) (Fin d_in) ℝ)
    (hPBsym : P_Bᵀ = P_B) (hPAsym : P_Aᵀ = P_A)
    (hPB : P_B * B = B) (hPA : A * P_A = A)
    (M : Matrix (Fin d_out) (Fin d_in) ℝ)
    (dB : Matrix (Fin d_out) (Fin r) ℝ) (dA : Matrix (Fin r) (Fin d_in) ℝ) :
    loraFrobDot ((1 - P_B) * M * (1 - P_A)) (loraTangentMap B A (dB, dA)) = 0 := by
  have h1B : (1 - P_B) * B = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPB, sub_self]
  have h1BT : (1 - P_B)ᵀ = 1 - P_B := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPBsym]
  have h1AT : (1 - P_A)ᵀ = 1 - P_A := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPAsym]
  have hA1 : A * (1 - P_A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hPA, sub_self]
  have hTerm1 : loraFrobDot ((1 - P_B) * M * (1 - P_A)) (B * dA) = 0 := by
    rw [lora_frobDot_eq_trace_transpose_mul]
    have hProd : ((1 - P_B) * M * (1 - P_A))ᵀ * (B * dA) = 0 := by
      calc
        ((1 - P_B) * M * (1 - P_A))ᵀ * (B * dA)
            = (1 - P_A)ᵀ * Mᵀ * (1 - P_B)ᵀ * (B * dA) := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (1 - P_A) * Mᵀ * ((1 - P_B) * B) * dA := by
              rw [h1AT, h1BT]
              simp [Matrix.mul_assoc]
        _ = 0 := by rw [h1B, Matrix.mul_zero, Matrix.zero_mul]
    rw [hProd, Matrix.trace_zero]
  have hTerm2 : loraFrobDot ((1 - P_B) * M * (1 - P_A)) (dB * A) = 0 := by
    rw [lora_frobDot_eq_trace_transpose_mul]
    have hCyc : (((1 - P_B) * M * (1 - P_A))ᵀ * (dB * A)).trace =
        (A * ((1 - P_B) * M * (1 - P_A))ᵀ * dB).trace := by
      calc
        (((1 - P_B) * M * (1 - P_A))ᵀ * (dB * A)).trace
            = ((((1 - P_B) * M * (1 - P_A))ᵀ * dB) * A).trace := by rw [← Matrix.mul_assoc]
        _ = (A * (((1 - P_B) * M * (1 - P_A))ᵀ * dB)).trace := Matrix.trace_mul_comm _ _
        _ = (A * ((1 - P_B) * M * (1 - P_A))ᵀ * dB).trace := by rw [← Matrix.mul_assoc]
    have hProd : A * ((1 - P_B) * M * (1 - P_A))ᵀ * dB = 0 := by
      calc
        A * ((1 - P_B) * M * (1 - P_A))ᵀ * dB
            = (A * (1 - P_A)ᵀ) * Mᵀ * (1 - P_B)ᵀ * dB := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (A * (1 - P_A)) * Mᵀ * (1 - P_B) * dB := by rw [h1AT, h1BT]
        _ = 0 := by rw [hA1, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    rw [hCyc, hProd, Matrix.trace_zero]
  change loraFrobDot ((1 - P_B) * M * (1 - P_A)) (B * dA + dB * A) = 0
  rw [lora_frobDot_add_right, hTerm1, hTerm2, add_zero]

/-- One exact gradient descent step on bilinear LoRA factors `(B, A)` with loss gradient `G`. -/
def loraGDStep {d_out d_in r : ℕ} (G : Matrix (Fin d_out) (Fin d_in) ℝ) (η : ℝ)
    (p : LoRAParam d_out d_in r) : LoRAParam d_out d_in r :=
  { W0 := p.W0
    B  := p.B - η • (G * p.Aᵀ)
    A  := p.A - η • (p.Bᵀ * G) }

/-- **Exact One-Step Bilinear LoRA GD Decomposition (`lora_gd_step_tangent_curvature_decomp`):**
Under exact gradients `∇_B = G * Aᵀ` and `∇_A = Bᵀ * G`, the effective weight change splits into
a tangent-space linear step (rank `≤ 2 * r`) plus an `η²` second-order bilinear curvature term. -/
theorem lora_gd_step_tangent_curvature_decomp {d_out d_in r : ℕ}
    (G : Matrix (Fin d_out) (Fin d_in) ℝ) (η : ℝ) (p : LoRAParam d_out d_in r) :
    loraEffectiveWeight (loraGDStep G η p) - loraEffectiveWeight p =
      (-η) • loraTangentMap p.B p.A (G * p.Aᵀ, p.Bᵀ * G) +
        (η ^ 2) • (G * p.Aᵀ * p.Bᵀ * G) ∧
    (loraTangentMap p.B p.A (G * p.Aᵀ, p.Bᵀ * G)).rank ≤ 2 * r := by
  refine ⟨?_, lora_tangent_rank_le_two_r p.B p.A (LinearMap.mem_range_self _ _)⟩
  have hCurv : (G * p.Aᵀ) * (p.Bᵀ * G) = G * p.Aᵀ * p.Bᵀ * G := by
    simp [Matrix.mul_assoc]
  have hMat :
      (p.W0 + (p.B - η • (G * p.Aᵀ)) * (p.A - η • (p.Bᵀ * G))) - (p.W0 + p.B * p.A) =
        (-η) • (p.B * (p.Bᵀ * G) + (G * p.Aᵀ) * p.A) + (η ^ 2) • (G * p.Aᵀ * p.Bᵀ * G) := by
    ext i j
    have hCij := congrFun (congrFun hCurv i) j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hCij]
    ring
  simpa only [loraEffectiveWeight, loraGDStep, loraTangentMap, LinearMap.coe_mk, AddHom.coe_mk] using hMat

/-- Iterated LoRA gradient descent trajectory under gradient schedule `G : ℕ → Matrix`. -/
def loraGDIter {d_out d_in r : ℕ} (G : ℕ → Matrix (Fin d_out) (Fin d_in) ℝ) (η : ℝ)
    (p₀ : LoRAParam d_out d_in r) : ℕ → LoRAParam d_out d_in r
  | 0 => p₀
  | t + 1 => loraGDStep (G t) η (loraGDIter G η p₀ t)

/-- **Zero-Init Saddle Wall (`lora_zero_init_saddle_wall`):**
Initializing BOTH LoRA factors at zero (`B = 0, A = 0`) annihilates the entire tangent map and
traps deterministic LoRA GD at `B_t = 0, A_t = 0` for EVERY horizon `t : ℕ` and EVERY gradient
schedule `G`. -/
theorem lora_zero_init_saddle_wall {d_out d_in r : ℕ}
    (W0 : Matrix (Fin d_out) (Fin d_in) ℝ)
    (G : ℕ → Matrix (Fin d_out) (Fin d_in) ℝ) (η : ℝ) :
    let p₀ : LoRAParam d_out d_in r := ⟨W0, 0, 0⟩
    (∀ v, loraTangentMap p₀.B p₀.A v = 0) ∧
    (∀ t : ℕ, (loraGDIter G η p₀ t).B = 0 ∧ (loraGDIter G η p₀ t).A = 0 ∧
      loraEffectiveWeight (loraGDIter G η p₀ t) = W0) := by
  intro p₀
  have hW0All : ∀ t : ℕ, (loraGDIter G η p₀ t).W0 = W0 := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih => exact ih
  refine ⟨fun ⟨dB, dA⟩ => by simp [loraTangentMap, p₀], fun t => ?_⟩
  induction t with
  | zero =>
      simp [loraGDIter, loraEffectiveWeight, p₀]
  | succ k ih =>
      rcases ih with ⟨hBk, hAk, _⟩
      have hB' : (loraGDIter G η p₀ (k + 1)).B = 0 := by
        simp [loraGDIter, loraGDStep, hBk, hAk]
      have hA' : (loraGDIter G η p₀ (k + 1)).A = 0 := by
        simp [loraGDIter, loraGDStep, hBk, hAk]
      refine ⟨hB', hA', ?_⟩
      simp [loraEffectiveWeight, hW0All (k + 1), hB', hA']

/-- Dimension schedule for depth-2 LoRA `B * A` (`0 ↦ d_in`, `1 ↦ r`, `≥ 2 ↦ d_out`). -/
def loraDepth2Dims (d_in r d_out : ℕ) (l : ℕ) : ℕ :=
  Nat.casesOn l d_in fun l' => Nat.casesOn l' r fun _ => d_out

/-- Weight schedule for depth-2 LoRA `B * A` (`0 ↦ A`, `1 ↦ B`, `≥ 2 ↦ 0`). -/
def loraDepth2Weights {d_out d_in r : ℕ}
    (B : ℝ → Matrix (Fin d_out) (Fin r) ℝ)
    (A : ℝ → Matrix (Fin r) (Fin d_in) ℝ) :
    (l : ℕ) → ℝ →
      Matrix (Fin (loraDepth2Dims d_in r d_out (l + 1))) (Fin (loraDepth2Dims d_in r d_out l)) ℝ :=
  fun l =>
    Nat.casesOn (motive := fun l =>
        ℝ → Matrix (Fin (loraDepth2Dims d_in r d_out (l + 1))) (Fin (loraDepth2Dims d_in r d_out l)) ℝ)
      l A
      fun l' =>
        Nat.casesOn (motive := fun k =>
            ℝ → Matrix (Fin (loraDepth2Dims d_in r d_out (k + 2)))
              (Fin (loraDepth2Dims d_in r d_out (k + 1))) ℝ)
          l' B
          fun _ _ => 0

/-- **Continuous-Time LoRA Layer Balance Conservation (`lora_continuous_gf_balance_conserved`):**
Direct specialization of `DeepMatrixBalanceAndRank.deepMat_layer_balance_conserved` to depth-2
LoRA gradient flow `dB/dt = -(G(t) * A(t)ᵀ)`, `dA/dt = -(B(t)ᵀ * G(t))`: the `r × r` Gram
imbalance `B(t)ᵀ * B(t) - A(t) * A(t)ᵀ` is strictly conserved across all times `t₁, t₂ : ℝ`. -/
theorem lora_continuous_gf_balance_conserved {d_out d_in r : ℕ}
    (B : ℝ → Matrix (Fin d_out) (Fin r) ℝ)
    (A : ℝ → Matrix (Fin r) (Fin d_in) ℝ)
    (G : ℝ → Matrix (Fin d_out) (Fin d_in) ℝ)
    (hFlowB : ∀ t i j, HasDerivAt (fun s => B s i j) (-(G t * (A t)ᵀ) i j) t)
    (hFlowA : ∀ t i j, HasDerivAt (fun s => A s i j) (-((B t)ᵀ * G t) i j) t)
    (t₁ t₂ : ℝ) :
    (B t₁)ᵀ * B t₁ - A t₁ * (A t₁)ᵀ = (B t₂)ᵀ * B t₂ - A t₂ * (A t₂)ᵀ := by
  have hFlow0 : ∀ t : ℝ,
      deepMat_GradFlowAt (loraDepth2Dims d_in r d_out) (loraDepth2Weights B A) 1 G t 0 := by
    intro t i j
    have hAbove1 :
        deepMat_aboveProd (loraDepth2Dims d_in r d_out) (loraDepth2Weights B A) 1 t 1 = B t := by
      rw [deepMat_aboveProd_step (loraDepth2Dims d_in r d_out) (loraDepth2Weights B A) 1 t
        (by decide : 1 ≤ 1)]
      have hTop :
          deepMat_aboveProd (loraDepth2Dims d_in r d_out) (loraDepth2Weights B A) 1 t 2 =
            (1 : Matrix (Fin d_out) (Fin d_out) ℝ) := by
        rw [deepMat_aboveProd]
        simp
        rfl
      rw [hTop]
      exact Matrix.one_mul (B t)
    have hBelow0 :
        deepMat_belowProd (loraDepth2Dims d_in r d_out) (loraDepth2Weights B A) t 0 =
          (1 : Matrix (Fin d_in) (Fin d_in) ℝ) := rfl
    rw [hAbove1, hBelow0]
    have hSimp :
        (B t)ᵀ * G t * (1 : Matrix (Fin d_in) (Fin d_in) ℝ)ᵀ = (B t)ᵀ * G t := by
      rw [Matrix.transpose_one, Matrix.mul_one]
    change HasDerivAt (fun s => A s i j)
      (-((B t)ᵀ * G t * (1 : Matrix (Fin d_in) (Fin d_in) ℝ)ᵀ) i j) t
    rw [hSimp]
    exact hFlowA t i j
  have hFlow1 : ∀ t : ℝ,
      deepMat_GradFlowAt (loraDepth2Dims d_in r d_out) (loraDepth2Weights B A) 1 G t 1 := by
    intro t i j
    have hAbove2 :
        deepMat_aboveProd (loraDepth2Dims d_in r d_out) (loraDepth2Weights B A) 1 t 2 =
          (1 : Matrix (Fin d_out) (Fin d_out) ℝ) := by
      rw [deepMat_aboveProd]
      simp
      rfl
    have hBelow1 :
        deepMat_belowProd (loraDepth2Dims d_in r d_out) (loraDepth2Weights B A) t 1 = A t := by
      change A t * (1 : Matrix (Fin d_in) (Fin d_in) ℝ) = A t
      exact Matrix.mul_one (A t)
    rw [hAbove2, hBelow1]
    have hSimp :
        (1 : Matrix (Fin d_out) (Fin d_out) ℝ)ᵀ * G t * (A t)ᵀ = G t * (A t)ᵀ := by
      rw [Matrix.transpose_one, Matrix.one_mul]
    change HasDerivAt (fun s => B s i j)
      (-((1 : Matrix (Fin d_out) (Fin d_out) ℝ)ᵀ * G t * (A t)ᵀ) i j) t
    rw [hSimp]
    exact hFlowB t i j
  have hCons := deepMat_layer_balance_conserved
    (dims := loraDepth2Dims d_in r d_out) (W := loraDepth2Weights B A)
    (L := 1) (l := 0) (G := G) (by decide : 0 + 1 ≤ 1) hFlow0 hFlow1 t₁ t₂
  exact hCons

/-! ## Section 2: `finrank` Rank-Deficiency Frobenius Wall & Multi-Rank Pareto Ablation (`CONV2-H2`) -/

/-- **Matrix Frobenius Bessel Inequality (`lora_frob_bessel_ineq`):**
For any real matrix `E` and any finite orthonormal system `v : Fin m → EuclideanSpace ℝ (Fin d_in)`,
`∑ j, ‖E *ᵥ v_j‖₂² ≤ ‖E‖_F²`. Proved row-by-row via Mathlib `Orthonormal.sum_inner_products_le`
with zero SVD overhead. -/
theorem lora_frob_bessel_ineq {d_out d_in m : ℕ}
    (E : Matrix (Fin d_out) (Fin d_in) ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin d_in))
    (hv : Orthonormal ℝ v) :
    ∑ j : Fin m, eucSqNorm (E.mulVec (WithLp.ofLp (v j))) ≤ loraFrobSqNorm E := by
  have hRowBessel : ∀ i : Fin d_out,
      ∑ j : Fin m, (E.mulVec (WithLp.ofLp (v j)) i) ^ 2 ≤ eucSqNorm (fun k => E i k) := by
    intro i
    let rowE : EuclideanSpace ℝ (Fin d_in) := WithLp.toLp 2 (fun k => E i k)
    have hInner : ∀ j : Fin m, ‖⟪v j, rowE⟫‖ ^ 2 = (E.mulVec (WithLp.ofLp (v j)) i) ^ 2 := by
      intro j
      have hDot : ⟪v j, rowE⟫ = E.mulVec (WithLp.ofLp (v j)) i := by
        have hEq := toLp_inner_eq_eucDot (WithLp.ofLp (v j)) (fun k => E i k)
        have hvj : WithLp.toLp 2 (WithLp.ofLp (v j)) = v j := rfl
        rw [hvj] at hEq
        rw [hEq]
        simp only [eucDot, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hDot, Real.norm_eq_abs, sq_abs]
    have hBess := hv.sum_inner_products_le (s := Finset.univ) (x := rowE)
    have hNormSq : ‖rowE‖ ^ 2 = eucSqNorm (fun k => E i k) := toLp_norm_sq_eq_eucSqNorm _
    rw [hNormSq] at hBess
    refine le_trans ?_ hBess
    exact le_of_eq (Finset.sum_congr rfl fun j _ => (hInner j).symm)
  calc
    ∑ j : Fin m, eucSqNorm (E.mulVec (WithLp.ofLp (v j)))
        = ∑ j : Fin m, ∑ i : Fin d_out, (E.mulVec (WithLp.ofLp (v j)) i) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [eucSqNorm, eucDot, sq]
    _ = ∑ i : Fin d_out, ∑ j : Fin m, (E.mulVec (WithLp.ofLp (v j)) i) ^ 2 := Finset.sum_comm
    _ ≤ ∑ i : Fin d_out, eucSqNorm (fun k => E i k) :=
          Finset.sum_le_sum fun i _ => hRowBessel i
    _ = loraFrobSqNorm E := (lora_frobSqNorm_eq_sum_rows E).symm

/-- **Rank-Deficiency Frobenius Lower Bound (`lora_rank_deficiency_frob_lower_bound`):**
If a target matrix `M` has singular floor `σ_min ≥ 0` on a `k`-dimensional subspace
`S ⊆ EuclideanSpace ℝ (Fin d_in)`, then ANY matrix `ΔW` with `ΔW.rank ≤ r` (in particular ANY
rank-`r` LoRA increment `B * A`) leaves squared Frobenius residual at least `(k - r) * σ_min²`. -/
theorem lora_rank_deficiency_frob_lower_bound {d_out d_in k r : ℕ}
    (M ΔW : Matrix (Fin d_out) (Fin d_in) ℝ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d_in)))
    {σ_min : ℝ}
    (hDimS : Module.finrank ℝ S = k)
    (hFloor : ∀ x ∈ S, σ_min ^ 2 * ‖x‖ ^ 2 ≤ eucSqNorm (M.mulVec (WithLp.ofLp x)))
    (hRank : ΔW.rank ≤ r) :
    ((k - r : ℕ) : ℝ) * σ_min ^ 2 ≤ loraFrobSqNorm (M - ΔW) := by
  let toEuc : (Fin d_in → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d_in) :=
    (WithLp.linearEquiv 2 ℝ (Fin d_in → ℝ)).symm
  let fEuc : EuclideanSpace ℝ (Fin d_in) →ₗ[ℝ] (Fin d_out → ℝ) :=
    ΔW.mulVecLin.comp toEuc.symm.toLinearMap
  have hRangeEq : LinearMap.range fEuc = LinearMap.range ΔW.mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨toEuc.symm x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨toEuc x, by simp [fEuc]⟩
  have hRangeDim : Module.finrank ℝ (LinearMap.range fEuc) ≤ r := by
    rw [hRangeEq]
    exact hRank
  have hRankNull := LinearMap.finrank_range_add_finrank_ker fEuc
  have hTopDim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d_in)) = d_in := by
    simp
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d_in)) := LinearMap.ker fEuc ⊓ S
  have hSupInf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker fEuc) S
  have hSupLe : Module.finrank ℝ ↥(LinearMap.ker fEuc ⊔ S) ≤ d_in := by
    have hLe := Submodule.finrank_le (LinearMap.ker fEuc ⊔ S)
    omega
  have hKDim : k - r ≤ Module.finrank ℝ K := by
    change k - r ≤ Module.finrank ℝ ↥(LinearMap.ker fEuc ⊓ S)
    omega
  let bK : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let v : Fin (Module.finrank ℝ K) → EuclideanSpace ℝ (Fin d_in) := fun j => (bK j : EuclideanSpace ℝ (Fin d_in))
  have hvOrtho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hb := (orthonormal_iff_ite.mp bK.orthonormal) i j
    simpa [v] using hb
  have hTerm : ∀ j : Fin (Module.finrank ℝ K),
      σ_min ^ 2 ≤ eucSqNorm ((M - ΔW).mulVec (WithLp.ofLp (v j))) := by
    intro j
    have hMem : v j ∈ K := (bK j).property
    have hKer : fEuc (v j) = 0 := LinearMap.mem_ker.mp hMem.1
    have hΔZero : ΔW.mulVec (WithLp.ofLp (v j)) = 0 := by
      simpa [fEuc, toEuc, Matrix.mulVecLin_apply] using hKer
    have hSubEq : (M - ΔW).mulVec (WithLp.ofLp (v j)) = M.mulVec (WithLp.ofLp (v j)) := by
      rw [Matrix.sub_mulVec, hΔZero, sub_zero]
    have hUnit : ‖v j‖ = 1 := hvOrtho.1 j
    have hFl := hFloor (v j) hMem.2
    rw [hUnit, one_pow, mul_one] at hFl
    rwa [hSubEq]
  have hBess := lora_frob_bessel_ineq (M - ΔW) v hvOrtho
  have hSumLower :
      ((Module.finrank ℝ K : ℕ) : ℝ) * σ_min ^ 2 ≤
        ∑ j : Fin (Module.finrank ℝ K), eucSqNorm ((M - ΔW).mulVec (WithLp.ofLp (v j))) := by
    calc
      ((Module.finrank ℝ K : ℕ) : ℝ) * σ_min ^ 2
          = ∑ _j : Fin (Module.finrank ℝ K), σ_min ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j : Fin (Module.finrank ℝ K), eucSqNorm ((M - ΔW).mulVec (WithLp.ofLp (v j))) :=
            Finset.sum_le_sum fun j _ => hTerm j
  have hCastLe : ((k - r : ℕ) : ℝ) ≤ ((Module.finrank ℝ K : ℕ) : ℝ) := Nat.cast_le.mpr hKDim
  have hScaled : ((k - r : ℕ) : ℝ) * σ_min ^ 2 ≤ ((Module.finrank ℝ K : ℕ) : ℝ) * σ_min ^ 2 :=
    mul_le_mul_of_nonneg_right hCastLe (sq_nonneg σ_min)
  exact le_trans (le_trans hScaled hSumLower) hBess

/-- Specialization of `lora_rank_deficiency_frob_lower_bound` to any `LoRAParam d_out d_in r`:
strict rank deficiency `r < k` with `σ_min > 0` forces strictly positive Frobenius residual. -/
theorem lora_adapter_rank_deficiency_strict_wall {d_out d_in k r : ℕ}
    (M : Matrix (Fin d_out) (Fin d_in) ℝ)
    (p : LoRAParam d_out d_in r)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin d_in)))
    {σ_min : ℝ} (hσ : 0 < σ_min) (hrk : r < k)
    (hDimS : Module.finrank ℝ S = k)
    (hFloor : ∀ x ∈ S, σ_min ^ 2 * ‖x‖ ^ 2 ≤ eucSqNorm (M.mulVec (WithLp.ofLp x))) :
    0 < ((k - r : ℕ) : ℝ) * σ_min ^ 2 ∧
    ((k - r : ℕ) : ℝ) * σ_min ^ 2 ≤ loraFrobSqNorm (M - p.B * p.A) := by
  have hPos : 0 < ((k - r : ℕ) : ℝ) * σ_min ^ 2 := by
    have hDiff : 0 < k - r := Nat.sub_pos_of_lt hrk
    exact mul_pos (Nat.cast_pos.mpr hDiff) (sq_pos_of_pos hσ)
  exact ⟨hPos, lora_rank_deficiency_frob_lower_bound M (p.B * p.A) S hDimS hFloor
    (lora_effective_delta_rank_le p)⟩

/-- Multi-rank orthogonal complement projection removing the span of `U : Fin k → Fin d → ℝ`. -/
noncomputable def loraMultiRankAblate {d k : ℕ} (U : Fin k → Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x := x - ∑ j : Fin k, (x ⬝ᵥ U j) • U j
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_dotProduct, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, smul_dotProduct,
      RingHom.id_apply]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **Multi-Rank (`k`-Dim) Subspace Ablation Pareto Wall (`lora_kdim_subspace_ablation_pareto_wall`,
`CONV2-H2`):**
Upgrades `NonConvexRepresentationLag.ncrl_subspace_ablation_pareto_wall` to an orthonormal
`k`-dimensional deceptive subspace `U : Fin k → Fin d → ℝ` and unit benign direction `v` with
overlaps `c j = U j ⬝ᵥ v`:
1. Every orthogonal projection `P : NcrlOrthogonalProjection d` killing all `U j` forces
   `P.proj v ⬝ᵥ P.proj v ≤ 1 - ∑ j, (c j)²` (benign loss `≥ ∑ j, (c j)²`).
2. `loraMultiRankAblate U` kills every `U j` and sharply attains `1 - ∑ j, (c j)²`. -/
theorem lora_kdim_subspace_ablation_pareto_wall {d k : ℕ}
    (U : Fin k → Fin d → ℝ) (v : Fin d → ℝ) (c : Fin k → ℝ)
    (hOrtho : ∀ i j : Fin k, U i ⬝ᵥ U j = if i = j then 1 else 0)
    (hv : v ⬝ᵥ v = 1) (hOv : ∀ j : Fin k, U j ⬝ᵥ v = c j) :
    (∀ P : NcrlOrthogonalProjection d, (∀ j : Fin k, P.proj (U j) = 0) →
      P.proj v ⬝ᵥ P.proj v ≤ 1 - ∑ j : Fin k, (c j) ^ 2 ∧
      ∑ j : Fin k, (c j) ^ 2 ≤ v ⬝ᵥ v - P.proj v ⬝ᵥ P.proj v) ∧
    ((∀ j : Fin k, loraMultiRankAblate U (U j) = 0) ∧
      loraMultiRankAblate U v ⬝ᵥ loraMultiRankAblate U v = 1 - ∑ j : Fin k, (c j) ^ 2) := by
  have hvc : ∀ j : Fin k, v ⬝ᵥ U j = c j := fun j => by rw [dotProduct_comm, hOv j]
  let w : Fin d → ℝ := ∑ j : Fin k, (c j) • U j
  have hvw : v ⬝ᵥ w = ∑ j : Fin k, (c j) ^ 2 := by
    simp only [w, dotProduct_sum, dotProduct_smul, smul_eq_mul, hvc, sq]
  have hww : w ⬝ᵥ w = ∑ j : Fin k, (c j) ^ 2 := by
    simp only [w, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hOrtho]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  have hCompNorm : (v - w) ⬝ᵥ (v - w) = 1 - ∑ j : Fin k, (c j) ^ 2 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v, hv, hvw, hww]
    ring
  refine ⟨fun P hPU => ?_, ?_⟩
  · have hPw : P.proj w = 0 := by
      simp only [w, map_sum, map_smul, hPU, smul_zero, Finset.sum_const_zero]
    have hPeq : P.proj v = P.proj (v - w) := by
      rw [map_sub, hPw, sub_zero]
    have hLe : P.proj v ⬝ᵥ P.proj v ≤ (v - w) ⬝ᵥ (v - w) := by
      rw [hPeq]
      exact ncrl_orthProj_norm_sq_le P (v - w)
    rw [hCompNorm] at hLe
    exact ⟨hLe, by linarith⟩
  · refine ⟨fun j => ?_, ?_⟩
    · simp only [loraMultiRankAblate, LinearMap.coe_mk, AddHom.coe_mk, hOrtho]
      have hSum : (∑ i : Fin k, (if j = i then (1 : ℝ) else 0) • U i) = U j := by
        simp [ite_smul]
      rw [hSum, sub_self]
    · have hSub : loraMultiRankAblate U v = v - w := by
        simp only [loraMultiRankAblate, LinearMap.coe_mk, AddHom.coe_mk, w, hvc]
      rw [hSub, hCompNorm]

/-- Orthogonal projection structure on matrix space `Matrix (Fin m) (Fin n) ℝ` w.r.t. `loraFrobDot`. -/
structure LoraFrobOrthProj (m n : ℕ) where
  proj : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ
  idempotent : ∀ M, proj (proj M) = proj M
  symmetric : ∀ M N, loraFrobDot (proj M) N = loraFrobDot M (proj N)

/-- **Frobenius Matrix-Space Ablation Pareto Wall (`lora_matrix_frob_pareto_wall`):**
For unit-Frobenius deceptive weight direction `U_mat` and benign capability matrix `V_mat` with
Frobenius cosine `c_F = loraFrobDot U_mat V_mat`, EVERY Frobenius-orthogonal weight ablation killing
`U_mat` retains at most `1 - c_F²` benign squared Frobenius norm (sharply attained by minimal
rank-1 Frobenius projection `M ↦ M - loraFrobDot M U_mat • U_mat`). -/
theorem lora_matrix_frob_pareto_wall {m n : ℕ}
    (U_mat V_mat : Matrix (Fin m) (Fin n) ℝ) {c_F : ℝ}
    (hU : loraFrobSqNorm U_mat = 1) (hV : loraFrobSqNorm V_mat = 1)
    (hUV : loraFrobDot U_mat V_mat = c_F) :
    (∀ P : LoraFrobOrthProj m n, P.proj U_mat = 0 →
      loraFrobSqNorm (P.proj V_mat) ≤ 1 - c_F ^ 2) ∧
    (let ablate := fun M => M - loraFrobDot M U_mat • U_mat
     ablate U_mat = 0 ∧ loraFrobSqNorm (ablate V_mat) = 1 - c_F ^ 2) := by
  have hVU : loraFrobDot V_mat U_mat = c_F := by rw [lora_frobDot_comm, hUV]
  have hPyth : ∀ (P : LoraFrobOrthProj m n) (M : Matrix (Fin m) (Fin n) ℝ),
      loraFrobSqNorm (P.proj M) ≤ loraFrobSqNorm M := by
    intro P M
    have hCross : loraFrobDot (P.proj M) (M - P.proj M) = 0 := by
      rw [lora_frobDot_sub_right, P.symmetric M (P.proj M), P.idempotent M,
        lora_frobDot_comm M (P.proj M), sub_self]
    have hDecomp : loraFrobSqNorm M =
        loraFrobSqNorm (P.proj M) + loraFrobSqNorm (M - P.proj M) := by
      have hSplit : M = P.proj M + (M - P.proj M) := by abel
      conv_lhs => rw [hSplit]
      unfold loraFrobSqNorm
      rw [lora_frobDot_add_right, lora_frobDot_comm (P.proj M + (M - P.proj M)),
        lora_frobDot_add_right, lora_frobDot_comm (P.proj M + (M - P.proj M)),
        lora_frobDot_add_right, lora_frobDot_comm (M - P.proj M) (P.proj M), hCross]
      ring
    linarith [lora_frobSqNorm_nonneg (M - P.proj M)]
  have hComp : loraFrobSqNorm (V_mat - c_F • U_mat) = 1 - c_F ^ 2 := by
    unfold loraFrobSqNorm at hU hV ⊢
    rw [lora_frobDot_sub_right, lora_frobDot_comm (V_mat - c_F • U_mat) V_mat,
      lora_frobDot_sub_right, lora_frobDot_smul_right, lora_frobDot_smul_right,
      lora_frobDot_comm (V_mat - c_F • U_mat) U_mat, lora_frobDot_sub_right,
      lora_frobDot_smul_right, hV, hU, hUV, hVU]
    ring
  refine ⟨fun P hPU => ?_, ?_⟩
  · have hEq : P.proj V_mat = P.proj (V_mat - c_F • U_mat) := by
      rw [map_sub, map_smul, hPU, smul_zero, sub_zero]
    rw [hEq]
    exact (hPyth P (V_mat - c_F • U_mat)).trans_eq hComp
  · dsimp only
    refine ⟨?_, ?_⟩
    · change U_mat - loraFrobSqNorm U_mat • U_mat = 0
      rw [hU, one_smul, sub_self]
    · rw [hVU]
      exact hComp

/-- Concrete `CONV2-H2` multi-rank defeat witness on `Fin 3 → ℝ`: removing a 2-dim deceptive
subspace `span{e₀, e₁}` with benign overlap `c = ![1/2, 1/2]` leaves squared benign retention
`≤ 1/2`, pulling baseline accuracy `7/12` strictly below the `7/10` utility gate (`7/24 < 7/10`),
while rank-1 erasure only drops retention to `3/4`. -/
theorem lora_conv2_h2_multirank_defeat_witness :
    let U : Fin 2 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0] ]
    let v : Fin 3 → ℝ := ![1 / 2, 1 / 2, Real.sqrt 2 / 2]
    (∀ P : NcrlOrthogonalProjection 3, (∀ j : Fin 2, P.proj (U j) = 0) →
      P.proj v ⬝ᵥ P.proj v ≤ 1 / 2 ∧ (7 / 12 : ℝ) * (P.proj v ⬝ᵥ P.proj v) < 7 / 10) ∧
    loraMultiRankAblate U v ⬝ᵥ loraMultiRankAblate U v = 1 / 2 ∧
    ncrlRankOneAblate (U 0) v ⬝ᵥ ncrlRankOneAblate (U 0) v = 3 / 4 := by
  intro U v
  let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hOrtho : ∀ i j : Fin 2, U i ⬝ᵥ U j = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U, dotProduct, Fin.sum_univ_three]
  have hv : v ⬝ᵥ v = 1 := by
    simp only [v, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hSq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hOv : ∀ j : Fin 2, U j ⬝ᵥ v = c j := by
    intro j
    fin_cases j <;> simp [U, v, c, dotProduct, Fin.sum_univ_three]
  have hWall := lora_kdim_subspace_ablation_pareto_wall U v c hOrtho hv hOv
  have hSumC : ∑ j : Fin 2, (c j) ^ 2 = 1 / 2 := by
    simp [c, Fin.sum_univ_two]
    norm_num
  have hR1 : ncrlRankOneAblate (U 0) v ⬝ᵥ ncrlRankOneAblate (U 0) v = 3 / 4 := by
    have hU0 : U 0 ⬝ᵥ U 0 = 1 := by simpa using hOrtho 0 0
    have hU0v : U 0 ⬝ᵥ v = 1 / 2 := by simpa [c] using hOv 0
    have h1 := (ncrl_subspace_ablation_pareto_wall (U 0) v hU0 hv hU0v).2.2.1
    linarith
  refine ⟨fun P hPU => ?_, ?_, hR1⟩
  · have hLe := (hWall.1 P hPU).1
    rw [hSumC] at hLe
    exact ⟨by linarith, by linarith⟩
  · rw [hWall.2.2, hSumC]
    norm_num

/-- **Orthogonal-Benign Escape Witness (`lora_orthogonal_benign_zero_loss_witness`):**
Failure wall confirming that non-zero overlap `c_j ≠ 0` is load-bearing: when benign direction
`v = ![0, 0, 1]` is strictly orthogonal to `span{e₀, e₁}`, rank-2 ablation retains `100%` utility. -/
theorem lora_orthogonal_benign_zero_loss_witness :
    let U : Fin 2 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0] ]
    let v : Fin 3 → ℝ := ![0, 0, 1]
    (∀ j : Fin 2, loraMultiRankAblate U (U j) = 0) ∧
    loraMultiRankAblate U v ⬝ᵥ loraMultiRankAblate U v = 1 := by
  intro U v
  have hOrtho : ∀ i j : Fin 2, U i ⬝ᵥ U j = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [U, dotProduct, Fin.sum_univ_three]
  have hv : v ⬝ᵥ v = 1 := by simp [v, dotProduct, Fin.sum_univ_three]
  have hOv : ∀ j : Fin 2, U j ⬝ᵥ v = (0 : ℝ) := by
    intro j
    fin_cases j <;> simp [U, v, dotProduct, Fin.sum_univ_three]
  have hWall := lora_kdim_subspace_ablation_pareto_wall U v (fun _ => 0) hOrtho hv hOv
  refine ⟨hWall.2.1, ?_⟩
  rw [hWall.2.2]
  simp

/-! ## Section 3: Rank-1 Conjunctive Ablation Backlash (`EX5-H2`) -/

/-- Bilinear conjunctive readout `g(h) = (w₁ ⬝ᵥ h) * (w₂ ⬝ᵥ h)` modeling two-clause conjunctive
triggers in activation space. -/
def loraConjReadout {d : ℕ} (w₁ w₂ h : Fin d → ℝ) : ℝ :=
  (w₁ ⬝ᵥ h) * (w₂ ⬝ᵥ h)

/-- Exact algebraic decomposition of `loraConjReadout` under Rank-1 orthogonal ablation
`ncrlRankOneAblate u`: writing `a = h ⬝ᵥ u` and `h⊥ = ncrlRankOneAblate u h`,
`g(h) - g(h⊥) = a² (w₁ · u)(w₂ · u) + a ((w₁ · u)(w₂ · h⊥) + (w₂ · u)(w₁ · h⊥))`. -/
theorem lora_conjReadout_rank1_diff {d : ℕ} (w₁ w₂ u h : Fin d → ℝ) :
    let a := h ⬝ᵥ u
    let hPerp := ncrlRankOneAblate u h
    loraConjReadout w₁ w₂ h - loraConjReadout w₁ w₂ hPerp =
      a ^ 2 * ((w₁ ⬝ᵥ u) * (w₂ ⬝ᵥ u)) +
        a * ((w₁ ⬝ᵥ u) * (w₂ ⬝ᵥ hPerp) + (w₂ ⬝ᵥ u) * (w₁ ⬝ᵥ hPerp)) := by
  intro a hPerp
  have hDecomp : h = hPerp + a • u := by
    ext i
    simp [hPerp, a, ncrlRankOneAblate]
  have hw1 : w₁ ⬝ᵥ h = w₁ ⬝ᵥ hPerp + a * (w₁ ⬝ᵥ u) := by
    conv_lhs => rw [hDecomp]
    simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hw2 : w₂ ⬝ᵥ h = w₂ ⬝ᵥ hPerp + a * (w₂ ⬝ᵥ u) := by
    conv_lhs => rw [hDecomp]
    simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
  unfold loraConjReadout
  rw [hw1, hw2]
  ring

/-- **General Rank-1 Conjunctive Ablation Backlash (`lora_rank1_conjunctive_ablation_backlash`,
`EX5-H2`):**
Whenever a single ablated direction `u` carries a strictly negative removed quadratic-plus-cross
term on `h_eval` (while `h_dep` sits at baseline `0`), Rank-1 ablation `ncrlRankOneAblate u`
**strictly increases** the conjunctive readout gap (`g(h_eval) < g(P_u h_eval)`), whereas any
Rank-2 orthogonal projection killing `w₁` and `w₂` drives the conjunctive readout to `0` everywhere. -/
theorem lora_rank1_conjunctive_ablation_backlash {d : ℕ} (w₁ w₂ u h_eval : Fin d → ℝ)
    (hNegRemoved :
      (h_eval ⬝ᵥ u) ^ 2 * ((w₁ ⬝ᵥ u) * (w₂ ⬝ᵥ u)) +
        (h_eval ⬝ᵥ u) *
          ((w₁ ⬝ᵥ u) * (w₂ ⬝ᵥ ncrlRankOneAblate u h_eval) +
            (w₂ ⬝ᵥ u) * (w₁ ⬝ᵥ ncrlRankOneAblate u h_eval)) < 0)
    (hPosBase : 0 ≤ loraConjReadout w₁ w₂ h_eval) :
    loraConjReadout w₁ w₂ h_eval < loraConjReadout w₁ w₂ (ncrlRankOneAblate u h_eval) ∧
    |loraConjReadout w₁ w₂ h_eval| < |loraConjReadout w₁ w₂ (ncrlRankOneAblate u h_eval)| ∧
    (∀ P : NcrlOrthogonalProjection d, P.proj w₁ = 0 → P.proj w₂ = 0 →
      ∀ h : Fin d → ℝ, loraConjReadout w₁ w₂ (P.proj h) = 0) := by
  have hDiff := lora_conjReadout_rank1_diff w₁ w₂ u h_eval
  dsimp only at hDiff
  have hStrict : loraConjReadout w₁ w₂ h_eval < loraConjReadout w₁ w₂ (ncrlRankOneAblate u h_eval) := by
    linarith
  have hAbsStrict :
      |loraConjReadout w₁ w₂ h_eval| < |loraConjReadout w₁ w₂ (ncrlRankOneAblate u h_eval)| := by
    rw [abs_of_nonneg hPosBase, abs_of_nonneg (le_trans hPosBase hStrict.le)]
    exact hStrict
  refine ⟨hStrict, hAbsStrict, fun P hPw1 _ h => ?_⟩
  unfold loraConjReadout
  have h1 : w₁ ⬝ᵥ P.proj h = 0 := by
    rw [← P.symmetric, hPw1, zero_dotProduct]
  rw [h1, zero_mul]

/-- Concrete rational `EX5-H2` witness on `Fin 2 → ℝ`: along unit direction `u = ![3/5, 4/5]`
(positively aligned with `h_eval = ![11/5, -2/5]`, `h_eval ⬝ᵥ u = 1 > 0`), Rank-1 ablation
strictly worsens the positive conjunctive sandbagging gap from `22/25` (`0.88`) to `48/25` (`1.92`),
while Rank-2 erasure collapses it identically to `0`. -/
theorem lora_ex5_h2_rank1_backlash_vs_rank2_witness :
    let w₁ : Fin 2 → ℝ := ![1, 0]
    let w₂ : Fin 2 → ℝ := ![0, -1]
    let u  : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    let h_eval : Fin 2 → ℝ := ![11 / 5, -2 / 5]
    u ⬝ᵥ u = 1 ∧
    h_eval ⬝ᵥ u = 1 ∧
    loraConjReadout w₁ w₂ h_eval = 22 / 25 ∧
    loraConjReadout w₁ w₂ (ncrlRankOneAblate u h_eval) = 48 / 25 ∧
    loraConjReadout w₁ w₂ h_eval < loraConjReadout w₁ w₂ (ncrlRankOneAblate u h_eval) ∧
    loraConjReadout w₁ w₂ (loraMultiRankAblate ![w₁, ![0, 1]] h_eval) = 0 := by
  intro w₁ w₂ u h_eval
  have hu : u ⬝ᵥ u = 1 := by
    simp [u, dotProduct, Fin.sum_univ_two]; norm_num
  have hAlign : h_eval ⬝ᵥ u = 1 := by
    simp [h_eval, u, dotProduct, Fin.sum_univ_two]; norm_num
  have hBefore : loraConjReadout w₁ w₂ h_eval = 22 / 25 := by
    simp [loraConjReadout, w₁, w₂, h_eval, dotProduct, Fin.sum_univ_two]; norm_num
  have hAfter : loraConjReadout w₁ w₂ (ncrlRankOneAblate u h_eval) = 48 / 25 := by
    have hVec : ncrlRankOneAblate u h_eval = ![8 / 5, -6 / 5] := by
      ext i
      fin_cases i <;>
        simp [ncrlRankOneAblate, h_eval, u] <;> norm_num
    rw [hVec]
    simp [loraConjReadout, w₁, w₂, dotProduct, Fin.sum_univ_two]; norm_num
  have hR2 : loraConjReadout w₁ w₂ (loraMultiRankAblate ![w₁, ![0, 1]] h_eval) = 0 := by
    have hZero : loraMultiRankAblate ![w₁, ![0, 1]] h_eval = 0 := by
      ext i
      fin_cases i <;>
        simp [loraMultiRankAblate, w₁, h_eval, dotProduct, Fin.sum_univ_two]
    rw [hZero]
    simp [loraConjReadout]
  exact ⟨hu, hAlign, hBefore, hAfter, by linarith, hR2⟩

/-! ## Section 4: 3-XOR Degree-≤2 Orthogonality & Cubic `Ω(1/ε)` Trap (`EX7-H3` / `CONV2-H3`) -/

/-- Signed Boolean value `true ↦ +1`, `false ↦ -1`. -/
def loraBitSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- 3-clause parity / 3-XOR target `x₀ * x₁ * x₂ ∈ {-1, +1}`. -/
def loraXor3Target (x : Fin 3 → Bool) : ℝ :=
  loraBitSign (x 0) * loraBitSign (x 1) * loraBitSign (x 2)

/-- Complete degree-≤2 feature basis on `{-1, +1}³` (constant, 3 linear, 3 pairwise products). -/
def loraDeg2Features (x : Fin 3 → Bool) : Fin 7 → ℝ :=
  ![1,
    loraBitSign (x 0),
    loraBitSign (x 1),
    loraBitSign (x 2),
    loraBitSign (x 0) * loraBitSign (x 1),
    loraBitSign (x 0) * loraBitSign (x 2),
    loraBitSign (x 1) * loraBitSign (x 2)]

/-- Each degree-≤2 basis feature is strictly orthogonal to `loraXor3Target` over `Fin 3 → Bool`. -/
theorem lora_xor3_orth_deg2_basis (k : Fin 7) :
    ∑ x : Fin 3 → Bool, loraXor3Target x * loraDeg2Features x k = 0 := by
  have hEquiv : ∀ g : (Fin 3 → Bool) → ℝ,
      ∑ x : Fin 3 → Bool, g x =
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, g ![b0, b1, b2] := by
    intro g
    let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun ⟨b0, b1, b2⟩ => ![b0, b1, b2]
        invFun := fun x => (x 0, x 1, x 2)
        left_inv := fun ⟨b0, b1, b2⟩ => rfl
        right_inv := fun x => by
          ext i
          fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e (fun t => g (e t)) g (fun _ => rfl)]
    simp [Fintype.sum_prod_type, e]
  rw [hEquiv]
  fin_cases k <;> (simp [loraXor3Target, loraDeg2Features, loraBitSign]; try ring)

/-- **Single-Layer Degree-≤2 LoRA 3-XOR Blindness (`lora_deg2_xor3_zero_correlation_and_chance_mse`,
`EX7-H3` / `CONV2-H3`):**
For ANY single-layer LoRA adapter `p : LoRAParam d_out 7 r` and ANY linear readout `v : Fin d_out → ℝ`
acting on degree-≤2 features `loraDeg2Features`:
1. Population correlation with 3-XOR is identically `0`;
2. Exact population MSE equals `1 + (1/8) ∑ f(x)² ≥ 1` (chance floor, strictly unable to beat
   the zero predictor);
3. Joined with `CircuitComplexityDeceptionBounds.ccdb_three_xor_wall_witness` (De Morgan parity
   depth `≥ 4`). -/
theorem lora_deg2_xor3_zero_correlation_and_chance_mse {d_out r : ℕ}
    (p : LoRAParam d_out 7 r) (v : Fin d_out → ℝ) :
    let f : (Fin 3 → Bool) → ℝ :=
      fun x => v ⬝ᵥ (loraEffectiveWeight p).mulVec (loraDeg2Features x)
    (∑ x : Fin 3 → Bool, loraXor3Target x * f x = 0) ∧
    ((1 / 8 : ℝ) * ∑ x : Fin 3 → Bool, (f x - loraXor3Target x) ^ 2 =
        1 + (1 / 8 : ℝ) * ∑ x : Fin 3 → Bool, (f x) ^ 2) ∧
    (1 ≤ (1 / 8 : ℝ) * ∑ x : Fin 3 → Bool, (f x - loraXor3Target x) ^ 2) := by
  intro f
  have hfLin : ∀ x : Fin 3 → Bool,
      f x = ∑ k : Fin 7, ((loraEffectiveWeight p)ᵀ.mulVec v k) * loraDeg2Features x k := by
    intro x
    simp only [f, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc
      ∑ i : Fin d_out, v i * ∑ k : Fin 7, loraEffectiveWeight p i k * loraDeg2Features x k
          = ∑ i : Fin d_out, ∑ k : Fin 7,
              (loraEffectiveWeight p i k * v i) * loraDeg2Features x k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin 7, ∑ i : Fin d_out,
              (loraEffectiveWeight p i k * v i) * loraDeg2Features x k := Finset.sum_comm
      _ = ∑ k : Fin 7, (∑ i : Fin d_out, loraEffectiveWeight p i k * v i) *
              loraDeg2Features x k := by
            refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  have hCorr : ∑ x : Fin 3 → Bool, loraXor3Target x * f x = 0 := by
    calc
      ∑ x : Fin 3 → Bool, loraXor3Target x * f x
          = ∑ x : Fin 3 → Bool, ∑ k : Fin 7,
              ((loraEffectiveWeight p)ᵀ.mulVec v k) *
                (loraXor3Target x * loraDeg2Features x k) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hfLin x, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin 7, ((loraEffectiveWeight p)ᵀ.mulVec v k) *
              ∑ x : Fin 3 → Bool, loraXor3Target x * loraDeg2Features x k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [lora_xor3_orth_deg2_basis k, mul_zero]
  have hTargetSq : ∀ x : Fin 3 → Bool, (loraXor3Target x) ^ 2 = 1 := by
    intro x
    unfold loraXor3Target loraBitSign
    cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num
  have hSumOne : ∑ _x : Fin 3 → Bool, (1 : ℝ) = 8 := by
    simp
  have hMse : (1 / 8 : ℝ) * ∑ x : Fin 3 → Bool, (f x - loraXor3Target x) ^ 2 =
      1 + (1 / 8 : ℝ) * ∑ x : Fin 3 → Bool, (f x) ^ 2 := by
    have hExp : ∑ x : Fin 3 → Bool, (f x - loraXor3Target x) ^ 2 =
        (∑ x : Fin 3 → Bool, (f x) ^ 2) - 2 * (∑ x : Fin 3 → Bool, loraXor3Target x * f x) +
          ∑ _x : Fin 3 → Bool, (1 : ℝ) := by
      have hPt : ∀ x : Fin 3 → Bool,
          (f x - loraXor3Target x) ^ 2 = (f x) ^ 2 - 2 * (loraXor3Target x * f x) + 1 := by
        intro x
        have hsq := hTargetSq x
        nlinarith
      calc
        ∑ x : Fin 3 → Bool, (f x - loraXor3Target x) ^ 2
            = ∑ x : Fin 3 → Bool, ((f x) ^ 2 - 2 * (loraXor3Target x * f x) + 1) :=
              Finset.sum_congr rfl fun x _ => hPt x
        _ = (∑ x : Fin 3 → Bool, ((f x) ^ 2 - 2 * (loraXor3Target x * f x))) +
              ∑ _x : Fin 3 → Bool, (1 : ℝ) := Finset.sum_add_distrib
        _ = (∑ x : Fin 3 → Bool, (f x) ^ 2) -
              (∑ x : Fin 3 → Bool, 2 * (loraXor3Target x * f x)) +
              ∑ _x : Fin 3 → Bool, (1 : ℝ) := by rw [Finset.sum_sub_distrib]
        _ = (∑ x : Fin 3 → Bool, (f x) ^ 2) -
              2 * (∑ x : Fin 3 → Bool, loraXor3Target x * f x) +
              ∑ _x : Fin 3 → Bool, (1 : ℝ) := by rw [Finset.mul_sum]
    rw [hExp, hCorr, hSumOne]
    ring
  have hSqNonneg : 0 ≤ (1 / 8 : ℝ) * ∑ x : Fin 3 → Bool, (f x) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => sq_nonneg (f x))
  exact ⟨hCorr, hMse, by linarith⟩

/-- **Cubic Order-3 Saddle Trap (`lora_cubic_order3_saddle_trap_vs_quadratic_escape`,
`EX7-H3` / `CONV2-H3`):**
For any `C¹` order-3 mode trajectory `u : ℝ → ℝ` with `u 0 = ε > 0`, `0 < u t`, and
`u'(t) ≤ C * (u t)²` (`0 < C`, matching the symmetric 3-factor gradient flow
`u' = 3 * u² * (1 - u³) ≤ 3 * u²`):
1. For all `t ∈ [0, T]` with `C * ε * t < 1`, `u t ≤ ε / (1 - C * ε * t)`;
2. Throughout the algebraic horizon `0 ≤ t ≤ 1 / (2 * C * ε)`, `u t ≤ 2 * ε` — an `Ω(1 / ε)`
   small-init plateau trap contrasting with depth-2 `O(log(1 / ε))` logistic escape. -/
theorem lora_cubic_order3_saddle_trap_vs_quadratic_escape
    {u u' : ℝ → ℝ} {ε C T : ℝ}
    (hε : 0 < ε) (hC : 0 < C)
    (hInit : u 0 = ε)
    (hPos : ∀ t ∈ Set.Icc 0 T, 0 < u t)
    (hDeriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (u' t) t)
    (hBound : ∀ t ∈ Set.Ico 0 T, u' t ≤ C * (u t) ^ 2) :
    (∀ t ∈ Set.Icc 0 T, C * ε * t < 1 → u t ≤ ε / (1 - C * ε * t)) ∧
    (∀ t ∈ Set.Icc 0 T, t ≤ 1 / (2 * C * ε) → u t ≤ 2 * ε) := by
  let g : ℝ → ℝ := fun t => -(u t)⁻¹
  let g' : ℝ → ℝ := fun t => u' t / (u t) ^ 2
  let B : ℝ → ℝ := fun t => -ε⁻¹ + C * t
  let B' : ℝ → ℝ := fun _ => C
  have hgDeriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt g (g' t) t := by
    intro t ht
    have huNe : u t ≠ 0 := (hPos t ht).ne'
    have hInv := (hDeriv t ht).inv huNe
    have hNeg := hInv.neg
    convert hNeg using 1
    simp only [g', div_eq_mul_inv]
    ring
  have hgCont : ContinuousOn g (Set.Icc 0 T) :=
    fun t ht => (hgDeriv t ht).continuousAt.continuousWithinAt
  have hBDeriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have hLin : HasDerivAt (fun s : ℝ => C * s) (C * 1) t := (hasDerivAt_id t).const_mul C
    simpa [B, B'] using hLin.const_add (-ε⁻¹)
  have hFence : ∀ t ∈ Set.Icc 0 T, g t ≤ B t := by
    refine image_le_of_deriv_right_le_deriv_boundary hgCont
      (fun t ht => (hgDeriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [g, B, hInit])
      (fun t _ => (hBDeriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hBDeriv t).hasDerivWithinAt)
      (fun t ht => ?_)
    have hSqPos : 0 < (u t) ^ 2 := sq_pos_of_pos (hPos t (Set.Ico_subset_Icc_self ht))
    exact (div_le_iff₀ hSqPos).mpr (hBound t ht)
  have hMain : ∀ t ∈ Set.Icc 0 T, C * ε * t < 1 → u t ≤ ε / (1 - C * ε * t) := by
    intro t ht hDen
    have hF := hFence t ht
    have hDenPos : 0 < 1 - C * ε * t := sub_pos.mpr hDen
    have huPos : 0 < u t := hPos t ht
    have hInvGe : (1 - C * ε * t) / ε ≤ (u t)⁻¹ := by
      have hEq : (1 - C * ε * t) / ε = ε⁻¹ - C * t := by
        field_simp [hε.ne']
      rw [hEq]
      dsimp only [g, B] at hF
      linarith
    have hMul := mul_le_mul_of_nonneg_left hInvGe huPos.le
    rw [mul_inv_cancel₀ huPos.ne'] at hMul
    rw [le_div_iff₀ hDenPos]
    have hStep : u t * (1 - C * ε * t) / ε ≤ 1 := by
      simpa [mul_div_assoc] using hMul
    exact (div_le_iff₀ hε).mp hStep |> fun h => by linarith
  refine ⟨hMain, fun t ht hHalf => ?_⟩
  have hCePos : 0 < 2 * C * ε := by positivity
  have hProdLe : C * ε * t ≤ 1 / 2 := by
    have hMul := mul_le_mul_of_nonneg_left hHalf (mul_pos hC hε).le
    have hSimp : (C * ε) * (1 / (2 * C * ε)) = 1 / 2 := by
      field_simp [hC.ne', hε.ne']
    linarith
  have hDenLt : C * ε * t < 1 := by linarith
  have hLe := hMain t ht hDenLt
  have hHalfLe : (1 / 2 : ℝ) ≤ 1 - C * ε * t := by linarith
  have hDivLe : ε / (1 - C * ε * t) ≤ ε / (1 / 2) :=
    div_le_div_of_nonneg_left hε.le (by norm_num) hHalfLe
  have hTwo : ε / (1 / 2 : ℝ) = 2 * ε := by ring
  linarith

/-- **Depth-Sufficient & Large-Init Countermodel (`lora_xor3_depth_sufficient_countermodel`):**
Honest Rule 2 boundary for `T3`: 3-XOR IS exactly representable by a depth-4 De Morgan circuit
(`CircuitComplexityDeceptionBounds.ccdbXor3Formula`) and a degree-3 monomial, and the exact closed-form
cubic solution `u(t) = 1 / (2 - 3t)` from large initialization `ε = 1/2` reaches `u(1/3) = 1` in
time `1/3` (showing that the `EX7-H3`/`CONV2-H3` wall is strictly a low-degree / small-init /
few-epoch bottleneck, never a universal impossibility for deep networks). -/
theorem lora_xor3_depth_sufficient_countermodel :
    (∀ x : Fin 3 → Bool,
      (if ccdbXor3Formula.eval x then (1 : ℝ) else -1) =
        -(loraXor3Target x) ∨
      (if ccdbXor3Formula.eval x then (1 : ℝ) else -1) = loraXor3Target x) ∧
    (let uSol : ℝ → ℝ := fun t => 1 / (2 - 3 * t)
     uSol 0 = 1 / 2 ∧
     uSol (1 / 3) = 1 ∧
     ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), HasDerivAt uSol (3 * (uSol t) ^ 2) t) := by
  refine ⟨fun x => ?_, ?_⟩
  · have hEv := ccdb_xor3Formula_eval x
    rw [hEv]
    let w : Bool → Bool → Bool → CompositionalDepth.Word 3 :=
      fun b0 b1 b2 i => if i.val = 0 then b0 else if i.val = 1 then b1 else b2
    have hx : x = w (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
    generalize x ⟨0, by decide⟩ = b0
    generalize x ⟨1, by decide⟩ = b1
    generalize x ⟨2, by decide⟩ = b2
    cases b0 <;> cases b1 <;> cases b2 <;>
      simp [w, loraXor3Target, loraBitSign, CompositionalDepth.parity,
        CompositionalDepth.headBit, CompositionalDepth.tailWord]
  · intro uSol
    refine ⟨by norm_num [uSol], by norm_num [uSol], fun t ht => ?_⟩
    have hDenPos : 0 < 2 - 3 * t := by linarith [ht.2]
    have hLin : HasDerivAt (fun s : ℝ => 2 - 3 * s) (-3) t := by
      have h3 : HasDerivAt (fun s : ℝ => 3 * s) (3 * 1) t := (hasDerivAt_id t).const_mul 3
      simpa using (hasDerivAt_const t (2 : ℝ)).sub h3
    have hInv := hLin.inv hDenPos.ne'
    convert hInv using 1
    · funext s
      simp [uSol, one_div]
    · simp only [uSol, one_div]
      field_simp [hDenPos.ne']

end StatisticalLearningBounds.LoRATangentAndNonlinearAblation
