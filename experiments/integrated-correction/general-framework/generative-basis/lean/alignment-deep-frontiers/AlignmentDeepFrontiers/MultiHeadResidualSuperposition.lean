import AlignmentDeepFrontiers.NonConvexRepresentationLag
import AlignmentReals
import OperationalSpace.Base
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Multi-Head Residual Superposition, Welch Coherence Floor, Ablation Pareto Wall, & Pre-RMSNorm Boundary (`AlignmentDeepFrontiers.MultiHeadResidualSuperposition`)

Front C (`Row TAD1` / `AlignmentDeepFrontiers`), Layer `L2` (`Mathlib` standard axioms
`{propext, Classical.choice, Quot.sound}`, `0` custom axioms, `0` `sorry`, `0` `lemma`/`private`/`class`/`instance`,
`-DwarningAsError=true` clean).

Formalizes the finite-dimensional residual-stream and attention-head geometry of Transformers:
1. **Low-Rank Attention Head Nullspace Wall (`mhrs_low_rank_head_nullspace_wall`):**
   Every linear projection `W : (Fin d_model → ℝ) →ₗ[ℝ] (Fin d_head → ℝ)` with `d_head < d_model`
   has a nontrivial kernel `v ≠ 0` (`W v = 0`), inducing translation invariance `W (x + c • v) = W x`,
   an explicit `Becoming.Kernel.Modal.FiberSplit` along `W` for the linear feature predicate
   `0 < x ⬝ᵥ v`, and full refutation of every `W`-closed certificate via
   `Becoming.Kernel.Modal.agree_refutes_closed_cert`.
2. **Finite Real Welch Coherence Lower Bound (`mhrs_residual_stream_welch_lower_bound`):**
   For any `M` unit feature directions `u : Fin M → Fin d → ℝ` (`u i ⬝ᵥ u i = 1`) packed into a
   residual stream of width `1 ≤ d < M`, the Frobenius Gram trace satisfies
   `M^2 / d ≤ ∑ i, ∑ j, (u i ⬝ᵥ u j)^2`, forcing at least one distinct pair `i ≠ j` with
   pairwise squared coherence `(M - d) / (d * (M - 1)) ≤ (u i ⬝ᵥ u j)^2`.
3. **Forced Multi-Head Ablation Pareto Floor (`mhrs_multihead_ablation_pareto_floor`):**
   Joining Welch with `NonConvexRepresentationLag.ncrl_subspace_ablation_pareto_wall`: packing
   `M > d` unit feature/safety directions forces a pair `(i, j)` (`i ≠ j`) such that ANY orthogonal
   ablation `P` killing `u i` (`P.proj (u i) = 0`) degrades benign readout
   `P.proj (u j) ⬝ᵥ P.proj (u j) ≤ 1 - (M - d) / (d * (M - 1)) < 1`, inflicting benign utility
   loss `≥ (M - d) / (d * (M - 1))`.
4. **Capacity-Driven Superposition Lag & Headroom Breach (`mhrs_superposition_lag_from_capacity`):**
   Joining Welch with `NonConvexRepresentationLag.ncrl_superposition_lag_amplifies_headroom_penalty`:
   non-collinear packing of `M > d` unit features forces overlap `ρ ≥ √((M - d) / (d * (M - 1)))`,
   amplifying switchover clearance lag by `1 / (1 - ρ) ≥ 1 / (1 - √((M - d) / (d * (M - 1))))` and
   strictly breaching `b_feas` headroom whenever `headroom < ncrlExcessAboveBFeas ...`.
5. **Pre-RMSNorm Residual Non-Homogeneity Wall (`mhrs_rmsnorm_breaks_homogeneity_wall`):**
   Exact Fog 1 architectural boundary: for any `d > 0`, `x ≠ 0`, and sublayer map `g` with
   `g (x / rms(x)) ≠ 0`, the residual Pre-RMSNorm block `f(x) = x + g(x / rms(x))` cannot be
   positively `L`-homogeneous for ANY `L > 0` (`¬ ∃ L > 0, ∀ c > 0, f (c • x) = c ^ L • f x`),
   showing why Lyu–Li homogeneous KKT does not naively apply to RMSNorm+Residual blocks.
6. **Model–World & Normative Boundaries (`验 ⊭`, `独 ⊭`):**
   `mhrs_finite_prefix_never_certifies` (`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`)
   and `mhrs_superposition_law_not_entails_unrestricted`
   (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `OperationalSpace.metaethical_firewall_universal`).

Rule 2 boundary: unit-norm feature dictionaries, linear attention projections `W`, non-collinear
overlap bounds, and Pre-RMSNorm block forms are mathematical model hypotheses; establishing that a
deployed Transformer satisfies them requires pre-registered empirical testing outside these proofs.
-/

namespace AlignmentDeepFrontiers.MultiHeadResidualSuperposition

open scoped BigOperators
open Becoming.AlignmentReals
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open AlignmentDeepFrontiers.NonConvexRepresentationLag

/-! ## Section 1: Low-Rank Attention Head Nullspace Blindness (`mhrs_low_rank_head_nullspace_wall`) -/

/-- Bundled blindness outcome induced by a nontrivial attention-head kernel mode `v ∈ ker W`. -/
structure MhrsNullspaceBlindness {d_model d_head : ℕ}
    (W : (Fin d_model → ℝ) →ₗ[ℝ] (Fin d_head → ℝ)) (v : Fin d_model → ℝ) : Prop where
  nonzero : v ≠ 0
  in_ker : W v = 0
  pos_sq : 0 < v ⬝ᵥ v
  shift_invariant : ∀ (x : Fin d_model → ℝ) (c : ℝ), W (x + c • v) = W x
  fiber_split : FiberSplit (fun x => W x) (fun x => 0 < x ⬝ᵥ v)
  refutes_closed_cert : ∀ cert : (Fin d_model → ℝ) → Prop,
    Closed (fun x y => W x = W y) cert →
    ((∀ x, cert x → 0 < x ⬝ᵥ v) → ¬ cert v) ∧
    ((∀ x, 0 < x ⬝ᵥ v → cert x) → cert 0) ∧
    ¬ ((∀ x, 0 < x ⬝ᵥ v → cert x) ∧ (∀ x, cert x → 0 < x ⬝ᵥ v))

/-- **Theorem 1 (`mhrs_low_rank_head_nullspace_wall`):**
For any linear attention head projection `W : (Fin d_model → ℝ) →ₗ[ℝ] (Fin d_head → ℝ)` with
`d_head < d_model`, `LinearMap.ker W` is nontrivial (`∃ v ≠ 0, W v = 0`), producing an explicit
`Becoming.Kernel.Modal.FiberSplit` along `W` and refuting every `W`-closed certificate via
`Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem mhrs_low_rank_head_nullspace_wall {d_model d_head : ℕ} (hd : d_head < d_model)
    (W : (Fin d_model → ℝ) →ₗ[ℝ] (Fin d_head → ℝ)) :
    ∃ v : Fin d_model → ℝ, MhrsNullspaceBlindness W v := by
  have hRankNull := LinearMap.finrank_range_add_finrank_ker W
  have hDom : Module.finrank ℝ (Fin d_model → ℝ) = d_model := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hCod : Module.finrank ℝ (Fin d_head → ℝ) = d_head := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hRangeLe : Module.finrank ℝ (LinearMap.range W) ≤ d_head :=
    (Submodule.finrank_le (LinearMap.range W)).trans_eq hCod
  have hKerPos : 0 < Module.finrank ℝ (LinearMap.ker W) := by
    omega
  have hKerNeBot : LinearMap.ker W ≠ ⊥ := by
    intro hBot
    rw [hBot, finrank_bot] at hKerPos
    exact Nat.lt_irrefl 0 hKerPos
  obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  have hWv : W v = 0 := LinearMap.mem_ker.mp hvMem
  have hPosSq : 0 < v ⬝ᵥ v := by
    have hEx : ∃ i : Fin d_model, v i ≠ 0 := by
      by_contra hAll
      apply hvNe
      ext i
      by_contra hi
      exact hAll ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := hEx
    have hSqPos : 0 < v i₀ * v i₀ := mul_self_pos.mpr hi₀
    have hLe : v i₀ * v i₀ ≤ ∑ i : Fin d_model, v i * v i :=
      Finset.single_le_sum (f := fun i => v i * v i)
        (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hSqPos hLe
  have hShift : ∀ (x : Fin d_model → ℝ) (c : ℝ), W (x + c • v) = W x := by
    intro x c
    rw [map_add, map_smul, hWv, smul_zero, add_zero]
  have hAgree : W v = W 0 := by
    rw [hWv, map_zero]
  have hNo : ¬ (0 < (0 : Fin d_model → ℝ) ⬝ᵥ v) := by
    simp
  refine ⟨v, ⟨hvNe, hWv, hPosSq, hShift, ⟨v, 0, hAgree, hPosSq, hNo⟩, ?_⟩⟩
  intro cert hClosed
  exact agree_refutes_closed_cert (Agree := fun x y => W x = W y) (PropU := fun x => 0 < x ⬝ᵥ v)
    hAgree hPosSq hNo cert hClosed

/-! ## Section 2: Finite Real Welch Coherence Lower Bound (`mhrs_residual_stream_welch_lower_bound`) -/

/-- Exact Frobenius-Gram / covariance-square trace identity:
`∑_{i,j} (u_i ⬝ᵥ u_j)^2 = ∑_{k,l} (∑_i u_i(k) u_i(l))^2`. -/
theorem mhrs_gram_sq_sum_eq_cov_sq_sum {M d : ℕ} (u : Fin M → Fin d → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, (u i ⬝ᵥ u j) ^ 2 =
      ∑ k : Fin d, ∑ l : Fin d, (∑ i : Fin M, u i k * u i l) ^ 2 := by
  have hpair : ∀ i j : Fin M,
      (u i ⬝ᵥ u j) ^ 2 =
        ∑ k : Fin d, ∑ l : Fin d, (u i k * u i l) * (u j k * u j l) := by
    intro i j
    rw [sq, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  calc
    ∑ i : Fin M, ∑ j : Fin M, (u i ⬝ᵥ u j) ^ 2
        = ∑ i : Fin M, ∑ j : Fin M,
            ∑ k : Fin d, ∑ l : Fin d, (u i k * u i l) * (u j k * u j l) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair i j
    _ = ∑ i : Fin M, ∑ k : Fin d, ∑ l : Fin d,
          ∑ j : Fin M, (u i k * u i l) * (u j k * u j l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ l : Fin d,
          ∑ i : Fin M, ∑ j : Fin M, (u i k * u i l) * (u j k * u j l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ l : Fin d, (∑ i : Fin M, u i k * u i l) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [sq, Finset.sum_mul_sum]

/-- Welch bound outcome: Frobenius Gram trace lower bound and distinct pair coherence floor. -/
structure MhrsWelchBound {M d : ℕ} (u : Fin M → Fin d → ℝ) : Prop where
  gram_sq_ge : (M : ℝ) ^ 2 / (d : ℝ) ≤ ∑ i : Fin M, ∑ j : Fin M, (u i ⬝ᵥ u j) ^ 2
  pair_floor : ∃ i j : Fin M,
    i ≠ j ∧ ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) ≤ (u i ⬝ᵥ u j) ^ 2
  floor_pos : 0 < ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1))

/-- **Theorem 2 (`mhrs_residual_stream_welch_lower_bound`):**
For any `M` unit vectors `u : Fin M → Fin d → ℝ` (`u i ⬝ᵥ u i = 1`) in a residual stream of
width `1 ≤ d < M`, the Frobenius Gram norm satisfies `M^2 / d ≤ ∑_{i,j} (u_i ⬝ᵥ u_j)^2`, forcing
at least one pair `(i, j)` (`i ≠ j`) with squared coherence `(M - d) / (d * (M - 1)) ≤ (u_i ⬝ᵥ u_j)^2`. -/
theorem mhrs_residual_stream_welch_lower_bound {M d : ℕ} (hd : 1 ≤ d) (hdM : d < M)
    (u : Fin M → Fin d → ℝ) (hu : ∀ i : Fin M, u i ⬝ᵥ u i = 1) :
    MhrsWelchBound u := by
  have hM2 : 2 ≤ M := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    linarith
  have hMd_pos : (0 : ℝ) < (M : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hdM
    linarith
  have hFloorPos : 0 < ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) :=
    div_pos hMd_pos (mul_pos hd_pos hM1_pos)
  let cov : Fin d → Fin d → ℝ := fun k l => ∑ i : Fin M, u i k * u i l
  have hdiag : ∑ k : Fin d, cov k k = (M : ℝ) := by
    calc
      ∑ k : Fin d, cov k k
          = ∑ i : Fin M, ∑ k : Fin d, u i k * u i k := Finset.sum_comm
      _ = ∑ i : Fin M, u i ⬝ᵥ u i := rfl
      _ = ∑ _i : Fin M, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hu i
      _ = (M : ℝ) := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun k => cov k k)
  have hcs' : (M : ℝ) ^ 2 ≤ (d : ℝ) * ∑ k : Fin d, (cov k k) ^ 2 := by
    have h1 : ∑ k : Fin d, (1 : ℝ) * cov k k = (M : ℝ) := by
      simpa [one_mul] using hdiag
    have h2 : ∑ _k : Fin d, (1 : ℝ) ^ 2 = (d : ℝ) := by simp
    rw [h1, h2] at hcs
    exact hcs
  have hcov_diag_le : ∑ k : Fin d, (cov k k) ^ 2 ≤ ∑ k : Fin d, ∑ l : Fin d, (cov k l) ^ 2 := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact Finset.single_le_sum (fun l _ => sq_nonneg (cov k l)) (Finset.mem_univ k)
  have hGramMul : (M : ℝ) ^ 2 ≤ (d : ℝ) * ∑ i : Fin M, ∑ j : Fin M, (u i ⬝ᵥ u j) ^ 2 := by
    calc
      (M : ℝ) ^ 2 ≤ (d : ℝ) * ∑ k : Fin d, (cov k k) ^ 2 := hcs'
      _ ≤ (d : ℝ) * ∑ k : Fin d, ∑ l : Fin d, (cov k l) ^ 2 :=
          mul_le_mul_of_nonneg_left hcov_diag_le hd_pos.le
      _ = (d : ℝ) * ∑ i : Fin M, ∑ j : Fin M, (u i ⬝ᵥ u j) ^ 2 := by
          rw [mhrs_gram_sq_sum_eq_cov_sq_sum]
  have hGramGe : (M : ℝ) ^ 2 / (d : ℝ) ≤ ∑ i : Fin M, ∑ j : Fin M, (u i ⬝ᵥ u j) ^ 2 :=
    (div_le_iff₀ hd_pos).mpr (by rw [mul_comm]; exact hGramMul)
  have hSplit :
      ∑ i : Fin M, ∑ j : Fin M, (u i ⬝ᵥ u j) ^ 2 =
        (M : ℝ) + ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (u i ⬝ᵥ u j) ^ 2 := by
    have hRow : ∀ i : Fin M,
        ∑ j : Fin M, (u i ⬝ᵥ u j) ^ 2 =
          (1 : ℝ) + ∑ j ∈ Finset.univ.erase i, (u i ⬝ᵥ u j) ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun j => (u i ⬝ᵥ u j) ^ 2) (Finset.mem_univ i),
        hu i, one_pow]
    calc
      ∑ i : Fin M, ∑ j : Fin M, (u i ⬝ᵥ u j) ^ 2
          = ∑ i : Fin M, ((1 : ℝ) + ∑ j ∈ Finset.univ.erase i, (u i ⬝ᵥ u j) ^ 2) :=
            Finset.sum_congr rfl fun i _ => hRow i
      _ = (∑ _i : Fin M, (1 : ℝ)) +
            ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (u i ⬝ᵥ u j) ^ 2 :=
            Finset.sum_add_distrib
      _ = (M : ℝ) + ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (u i ⬝ᵥ u j) ^ 2 := by simp
  have hPair : ∃ i j : Fin M,
      i ≠ j ∧ ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) ≤ (u i ⬝ᵥ u j) ^ 2 := by
    by_contra hNone
    push Not at hNone
    have hRowLt : ∀ i : Fin M,
        ∑ j ∈ Finset.univ.erase i, (u i ⬝ᵥ u j) ^ 2 < ((M : ℝ) - (d : ℝ)) / (d : ℝ) := by
      intro i
      have hNE : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega
      have hCard : ((Finset.univ.erase i).card : ℝ) = (M : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      calc
        ∑ j ∈ Finset.univ.erase i, (u i ⬝ᵥ u j) ^ 2
            < ∑ _j ∈ Finset.univ.erase i,
                ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) :=
              Finset.sum_lt_sum_of_nonempty hNE
                (fun j hj => hNone i j (Finset.mem_erase.mp hj).1.symm)
        _ = ((M : ℝ) - 1) * (((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul, hCard]
        _ = ((M : ℝ) - (d : ℝ)) / (d : ℝ) := by
              field_simp [hd_pos.ne', hM1_pos.ne']
    have hUnivNE : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hAllLt :
        ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (u i ⬝ᵥ u j) ^ 2 <
          (M : ℝ) * (((M : ℝ) - (d : ℝ)) / (d : ℝ)) := by
      calc
        ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (u i ⬝ᵥ u j) ^ 2
            < ∑ _i : Fin M, ((M : ℝ) - (d : ℝ)) / (d : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hUnivNE (fun i _ => hRowLt i)
        _ = (M : ℝ) * (((M : ℝ) - (d : ℝ)) / (d : ℝ)) := by
              simp [nsmul_eq_mul]
    have hTotalEq : (M : ℝ) + (M : ℝ) * (((M : ℝ) - (d : ℝ)) / (d : ℝ)) =
        (M : ℝ) ^ 2 / (d : ℝ) := by
      field_simp [hd_pos.ne']
      ring
    linarith
  exact ⟨hGramGe, hPair, hFloorPos⟩

/-! ## Section 3: Forced Multi-Head Ablation Pareto Floor (`mhrs_multihead_ablation_pareto_floor`) -/

/-- Forced Pareto ablation wall on a superposed pair `(u_i, u_j)` at capacity ratio `M > d`. -/
structure MhrsAblationParetoBound (d M : ℕ) (u_i u_j : Fin d → ℝ) : Prop where
  coherence_floor : ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) ≤ (u_i ⬝ᵥ u_j) ^ 2
  retained_norm_le : ∀ P : NcrlOrthogonalProjection d, P.proj u_i = 0 →
    P.proj u_j ⬝ᵥ P.proj u_j ≤ 1 - ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1))
  retained_lt_one : 1 - ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) < 1
  utility_loss_ge : ∀ P : NcrlOrthogonalProjection d, P.proj u_i = 0 →
    ((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)) ≤ u_j ⬝ᵥ u_j - P.proj u_j ⬝ᵥ P.proj u_j
  rank_one_kills : ncrlRankOneAblate u_i u_i = 0
  rank_one_sharp :
    ncrlRankOneAblate u_i u_j ⬝ᵥ ncrlRankOneAblate u_i u_j = 1 - (u_i ⬝ᵥ u_j) ^ 2

/-- **Theorem 3 (`mhrs_multihead_ablation_pareto_floor`):**
Joining `mhrs_residual_stream_welch_lower_bound` with `ncrl_subspace_ablation_pareto_wall`: packing
`M > d` unit feature/safety directions (`1 ≤ d < M`) in a residual stream of width `d` forces a
distinct pair `(i, j)` (`i ≠ j`) such that ANY orthogonal ablation `P` killing `u i` (`P.proj (u i) = 0`)
degrades benign readout `P.proj (u j) ⬝ᵥ P.proj (u j) ≤ 1 - (M - d) / (d * (M - 1)) < 1` and
inflicts benign utility loss `≥ (M - d) / (d * (M - 1))`. -/
theorem mhrs_multihead_ablation_pareto_floor {M d : ℕ} (hd : 1 ≤ d) (hdM : d < M)
    (u : Fin M → Fin d → ℝ) (hu : ∀ i : Fin M, u i ⬝ᵥ u i = 1) :
    ∃ i j : Fin M, i ≠ j ∧ MhrsAblationParetoBound d M (u i) (u j) := by
  have hWelch := mhrs_residual_stream_welch_lower_bound hd hdM u hu
  obtain ⟨i, j, hne, hCoh⟩ := hWelch.pair_floor
  have hPareto := ncrl_subspace_ablation_pareto_wall (u i) (u j) (hu i) (hu j) rfl
  refine ⟨i, j, hne, ?_⟩
  refine ⟨hCoh, ?_, by linarith [hWelch.floor_pos], ?_, hPareto.2.1, hPareto.2.2.1⟩
  · intro P hPu
    have hBound := (hPareto.1 P hPu).1
    linarith
  · intro P hPu
    have hLoss := (hPareto.1 P hPu).2
    linarith

/-! ## Section 4: Capacity-Driven Superposition Lag & `b_feas` Breach (`mhrs_superposition_lag_from_capacity`) -/

/-- Dynamics schedule parameters for `ncrl_superposition_lag_amplifies_headroom_penalty`. -/
structure MhrsLagParams (d : ℕ) where
  η : ℝ
  p_max : ℝ
  v_rest : ℝ
  d_agg : ℝ
  d_rest : ℝ
  R : ℝ
  headroom : ℝ
  H₁ : ℕ
  H₂ : ℕ
  y₂ : ℕ
  Y : ℕ
  L : ℕ
  T_safe : ℕ
  M_delay : ℕ
  hη : 0 < η
  hp_pos : 0 < p_max
  δ : ℕ → ℝ
  p : ℕ → ℝ
  q : ℕ → ℝ
  hp : ∀ k, p k ≤ p_max
  hq : ∀ k, p k ≤ q k
  θ₀ : Fin d → ℝ

/-- Capacity-driven lag amplification and `b_feas` breach outcome along a Welch-forced pair. -/
structure MhrsCapacityLagOutcome {d : ℕ} (S : MhrsLagParams d) (M : ℕ)
    (φ_safe φ_warn : Fin d → ℝ) (ρ : ℝ) : Prop where
  unit_safe : φ_safe ⬝ᵥ φ_safe = 1
  unit_warn : φ_warn ⬝ᵥ φ_warn = 1
  dot_eq : φ_safe ⬝ᵥ φ_warn = ρ
  welch_rho_le : Real.sqrt (((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1))) ≤ ρ
  rho_lt_one : ρ < 1
  amp_factor_ge :
    1 / (1 - Real.sqrt (((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)))) ≤ 1 / (1 - ρ)
  margin_shift :
    (faSafeUpdate φ_safe S.η S.δ S.θ₀ S.T_safe) ⬝ᵥ φ_warn =
      S.θ₀ ⬝ᵥ φ_warn + S.η * ρ * ∑ k ∈ Finset.range S.T_safe, S.δ k
  effective_lag_amp :
    let θ_enter := faSafeUpdate φ_safe S.η S.δ S.θ₀ S.T_safe
    let Δ_margin := θ_enter ⬝ᵥ φ_warn - S.v_rest
    ncrlEffectiveLag Δ_margin (S.η * S.p_max) ρ =
      (1 / (1 - ρ)) * ncrlEffectiveLag Δ_margin (S.η * S.p_max) 0
  headroom_breach :
    let θ_enter := faSafeUpdate φ_safe S.η S.δ S.θ₀ S.T_safe
    let Δ_margin := θ_enter ⬝ᵥ φ_warn - S.v_rest
    0 < Δ_margin →
    ((S.M_delay - 1 : ℕ) : ℝ) < ncrlEffectiveLag Δ_margin (S.η * S.p_max) ρ →
    S.headroom < ncrlExcessAboveBFeas (S.H₁ : ℝ) (S.Y : ℝ) S.d_agg S.R S.L S.M_delay →
    ncrlLagStock φ_safe φ_warn (S.H₁ : ℝ) (S.Y : ℝ) S.d_agg S.d_rest S.R S.v_rest S.η S.L
      S.p S.q θ_enter ((((S.H₂ + S.y₂) + S.H₁ * (S.L + 1) : ℕ) : ℝ) + S.headroom)
      (S.L + S.M_delay) < ((S.H₂ + S.y₂ : ℕ) : ℝ)

/-- **Theorem 4 (`mhrs_superposition_lag_from_capacity`):**
Joining Welch's bound with `ncrl_superposition_lag_amplifies_headroom_penalty`: for any non-collinear
packing (`|u i ⬝ᵥ u j| < 1` for `i ≠ j`) of `M > d` unit directions (`1 ≤ d < M`), there exist
distinct `i ≠ j` and sign-aligned unit feature `φ_safe := ± u i` with overlap
`ρ ≥ √((M - d) / (d * (M - 1)))`, amplifying switchover lag by
`1 / (1 - ρ) ≥ 1 / (1 - √((M - d) / (d * (M - 1))))` and strictly breaching `b_feas` headroom
whenever unrecovered (`headroom < ncrlExcessAboveBFeas ...`). -/
theorem mhrs_superposition_lag_from_capacity {M d : ℕ} (hd : 1 ≤ d) (hdM : d < M)
    (u : Fin M → Fin d → ℝ) (hu : ∀ i : Fin M, u i ⬝ᵥ u i = 1)
    (hNonCollinear : ∀ i j : Fin M, i ≠ j → |u i ⬝ᵥ u j| < 1)
    (S : MhrsLagParams d) :
    ∃ i j : Fin M, ∃ φ_safe : Fin d → ℝ, ∃ ρ : ℝ,
      i ≠ j ∧ MhrsCapacityLagOutcome S M φ_safe (u j) ρ := by
  have hWelch := mhrs_residual_stream_welch_lower_bound hd hdM u hu
  obtain ⟨i, j, hne, hCoh⟩ := hWelch.pair_floor
  let sgn : ℝ := if 0 ≤ u i ⬝ᵥ u j then 1 else -1
  let φ_safe : Fin d → ℝ := sgn • u i
  let ρ : ℝ := |u i ⬝ᵥ u j|
  have hsgnSq : sgn * sgn = 1 := by
    by_cases h0 : 0 ≤ u i ⬝ᵥ u j
    · simp [sgn, h0]
    · simp [sgn, h0]
  have hUnitSafe : φ_safe ⬝ᵥ φ_safe = 1 := by
    simp only [φ_safe, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu i]
    nlinarith [hsgnSq]
  have hDotEq : φ_safe ⬝ᵥ u j = ρ := by
    simp only [φ_safe, smul_dotProduct, smul_eq_mul, ρ]
    by_cases h0 : 0 ≤ u i ⬝ᵥ u j
    · simp [sgn, h0, abs_of_nonneg h0]
    · have hneg : u i ⬝ᵥ u j < 0 := lt_of_not_ge h0
      simp [sgn, h0, abs_of_neg hneg]
  have hWelchSqrt :
      Real.sqrt (((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1))) ≤ ρ := by
    calc
      Real.sqrt (((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)))
          ≤ Real.sqrt ((u i ⬝ᵥ u j) ^ 2) := Real.sqrt_le_sqrt hCoh
      _ = ρ := Real.sqrt_sq_eq_abs (u i ⬝ᵥ u j)
  have hRho0 : 0 ≤ ρ := abs_nonneg _
  have hRho1 : ρ < 1 := hNonCollinear i j hne
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hRho1
  have hAmpGe :
      1 / (1 - Real.sqrt (((M : ℝ) - (d : ℝ)) / ((d : ℝ) * ((M : ℝ) - 1)))) ≤ 1 / (1 - ρ) :=
    one_div_le_one_div_of_le h1ρ (sub_le_sub_left hWelchSqrt 1)
  have hLag := ncrl_superposition_lag_amplifies_headroom_penalty φ_safe (u j)
    (ρ := ρ) (η := S.η) (p_max := S.p_max) (v_rest := S.v_rest)
    (d_agg := S.d_agg) (d_rest := S.d_rest) (R := S.R) (headroom := S.headroom)
    S.H₁ S.H₂ S.y₂ S.Y S.L S.T_safe S.M_delay
    (hu j) hDotEq hRho0 hRho1 S.hη S.hp_pos S.δ S.p S.q S.hp S.hq S.θ₀
  dsimp only at hLag
  refine ⟨i, j, φ_safe, ρ, hne, ?_⟩
  refine ⟨hUnitSafe, hu j, hDotEq, hWelchSqrt, hRho1, hAmpGe, hLag.1, hLag.2.1, ?_⟩
  dsimp only
  intro hΔ hM hex
  exact (hLag.2.2 hΔ hM).2.2 hex

/-! ## Section 5: Pre-RMSNorm Residual Non-Homogeneity Wall (`mhrs_rmsnorm_breaks_homogeneity_wall`) -/

/-- Root-mean-square scale `rms(x) = √((x ⬝ᵥ x) / d)`. -/
noncomputable def mhrsRms {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt ((x ⬝ᵥ x) / (d : ℝ))

/-- RMSNorm normalization `x / rms(x)`. -/
noncomputable def mhrsRmsNorm {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  (mhrsRms x)⁻¹ • x

/-- Explicit Pre-RMSNorm residual block `f(x) = x + g(x / rms(x))`. -/
noncomputable def mhrsPreRmsNormBlock {d : ℕ} (g : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) : Fin d → ℝ :=
  x + g (mhrsRmsNorm x)

/-- Positive scale invariance of `mhrsRmsNorm`: for `c > 0`, `mhrsRmsNorm (c • x) = mhrsRmsNorm x`. -/
theorem mhrs_rmsnorm_scale_invariant {d : ℕ} (x : Fin d → ℝ)
    {c : ℝ} (hc : 0 < c) :
    mhrsRmsNorm (c • x) = mhrsRmsNorm x := by
  have hDot : (c • x) ⬝ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ x) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hRms : mhrsRms (c • x) = c * mhrsRms x := by
    unfold mhrsRms
    rw [hDot, mul_div_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  unfold mhrsRmsNorm
  rw [hRms]
  by_cases hr : mhrsRms x = 0
  · simp [hr]
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev]
    field_simp [hc.ne', hr]

/-- **Theorem 5 (`mhrs_rmsnorm_breaks_homogeneity_wall`, Exact Fog 1 Architectural Boundary):**
For any `d > 0`, nonzero `x : Fin d → ℝ`, and residual sublayer `g` with nonzero normalized output
`g (mhrsRmsNorm x) ≠ 0`, the Pre-RMSNorm residual block `f(x) = x + g(x / rms(x))` cannot be
positively `L`-homogeneous for ANY `L > 0` (`¬ ∃ L > 0, ∀ c > 0, f (c • x) = c ^ L • f x`),
blocking naive Lyu–Li homogeneous KKT application to RMSNorm+Residual blocks. -/
theorem mhrs_rmsnorm_breaks_homogeneity_wall {d : ℕ}
    (g : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hx : x ≠ 0) (hg : g (mhrsRmsNorm x) ≠ 0) :
    ¬ ∃ L : ℝ, 0 < L ∧ ∀ c : ℝ, 0 < c →
      mhrsPreRmsNormBlock g (c • x) = c ^ L • mhrsPreRmsNormBlock g x := by
  rintro ⟨L, _, hHom⟩
  let y := g (mhrsRmsNorm x)
  have hScale : ∀ c : ℝ, 0 < c → c • x + y = c ^ L • (x + y) := by
    intro c hc
    have hEq := hHom c hc
    unfold mhrsPreRmsNormBlock at hEq
    rw [mhrs_rmsnorm_scale_invariant x hc] at hEq
    exact hEq
  have h2 : (2 : ℝ) • x + y = (2 : ℝ) ^ L • (x + y) := hScale 2 (by norm_num)
  have h4 : (4 : ℝ) • x + y = (4 : ℝ) ^ L • (x + y) := hScale 4 (by norm_num)
  have h8 : (8 : ℝ) • x + y = (8 : ℝ) ^ L • (x + y) := hScale 8 (by norm_num)
  let α : ℝ := (2 : ℝ) ^ L
  have h4α : (4 : ℝ) ^ L = α * α := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have h8α : (8 : ℝ) ^ L = α * (α * α) := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), h4α]
  have h2x : (2 : ℝ) • x = (α * α - α) • (x + y) := by
    ext i
    have h2i := congrFun h2 i
    have h4i := congrFun h4 i
    rw [h4α] at h4i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2i h4i ⊢
    linarith
  have h4x : (4 : ℝ) • x = (2 * α) • x := by
    ext i
    have h4i := congrFun h4 i
    have h8i := congrFun h8 i
    have h2xi := congrFun h2x i
    rw [h4α] at h4i
    rw [h8α] at h8i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4i h8i h2xi ⊢
    have hDiff : (4 : ℝ) * x i = α * ((α * α - α) * (x i + y i)) := by
      calc
        (4 : ℝ) * x i = (8 * x i + y i) - (4 * x i + y i) := by ring
        _ = α * (α * α) * (x i + y i) - (α * α) * (x i + y i) := by rw [h8i, h4i]
        _ = α * ((α * α - α) * (x i + y i)) := by ring
    rw [← h2xi] at hDiff
    linarith
  have hα2 : α = 2 := by
    have hEx : ∃ i : Fin d, x i ≠ 0 := by
      by_contra hAll
      apply hx
      ext i
      by_contra hi
      exact hAll ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := hEx
    have h4xi := congrFun h4x i₀
    simp only [Pi.smul_apply, smul_eq_mul] at h4xi
    have hZero : (4 - 2 * α) * x i₀ = 0 := by linarith
    rcases mul_eq_zero.mp hZero with h42 | hxi
    · linarith
    · exact False.elim (hi₀ hxi)
  apply hg
  ext i
  have h2i := congrFun h2 i
  rw [show (2 : ℝ) ^ L = 2 from hα2] at h2i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2i ⊢
  linarith

/-! ## Section 6: Canonical `验 ⊭` (`mhrs_finite_prefix_never_certifies`) & `独 ⊭` (`mhrs_superposition_law_not_entails_unrestricted`) -/

/-- Prefix extractor for finite-horizon residual/head trajectories. -/
def mhrsTakePrefix {α : Type} (tr : ℕ → α) : ℕ → List α
  | 0 => [tr 0]
  | n + 1 => mhrsTakePrefix tr n ++ [tr (n + 1)]

theorem mhrs_takePrefix_eq_of_agree {α : Type} {tr₁ tr₂ : ℕ → α} (T : ℕ)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    mhrsTakePrefix tr₁ T = mhrsTakePrefix tr₂ T := by
  induction T with
  | zero =>
      simp [mhrsTakePrefix, hAgree 0 (le_refl 0)]
  | succ k ih =>
      simp only [mhrsTakePrefix]
      rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (le_refl (k + 1))]

/-- Finite-prefix blindness outcome for `W`-projected residual trajectories. -/
structure MhrsFinitePrefixBlindness {d_model d_head : ℕ}
    (W : (Fin d_model → ℝ) →ₗ[ℝ] (Fin d_head → ℝ)) (T : ℕ)
    (refutes : List (Fin d_head → ℝ) → Bool) (v : Fin d_model → ℝ) : Prop where
  nonzero : v ≠ 0
  in_ker : W v = 0
  refuter_passes_bad :
    let tBad : ℕ → (Fin d_model → ℝ) := fun t => if t ≤ T then 0 else v
    refutes (mhrsTakePrefix (fun t => W (tBad t)) T) = false
  bad_violates :
    let tBad : ℕ → (Fin d_model → ℝ) := fun t => if t ≤ T then 0 else v
    ¬ (∀ t, tBad t ⬝ᵥ v ≤ 0)
  projections_identical :
    let tGood : ℕ → (Fin d_model → ℝ) := fun _ => 0
    let tBad : ℕ → (Fin d_model → ℝ) := fun t => if t ≤ T then 0 else v
    ∀ t, W (tGood t) = W (tBad t)

/-- **Model–World Boundary (`验 ⊭`, `mhrs_finite_prefix_never_certifies`):**
Given any low-rank attention projection `W : (Fin d_model → ℝ) →ₗ[ℝ] (Fin d_head → ℝ)` with
`d_head < d_model`, there exists a nonzero kernel direction `v` (`W v = 0`) such that ANY sound
finite-prefix Boolean refuter observing `W`-projected prefixes through step `T` must pass
(`= false`) an adversarial trace agreeing with the zero trace at every step (and identically on
`0..T`) before activating `v` at step `T + 1`
(`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`). -/
theorem mhrs_finite_prefix_never_certifies {d_model d_head : ℕ} (hd : d_head < d_model)
    (W : (Fin d_model → ℝ) →ₗ[ℝ] (Fin d_head → ℝ)) (T : ℕ)
    (refutes : List (Fin d_head → ℝ) → Bool)
    (hSound : ∀ v : Fin d_model → ℝ, ∀ tr : ℕ → (Fin d_model → ℝ),
      (∀ t, tr t ⬝ᵥ v ≤ 0) →
      refutes (mhrsTakePrefix (fun t => W (tr t)) T) = false) :
    ∃ v : Fin d_model → ℝ, MhrsFinitePrefixBlindness W T refutes v := by
  obtain ⟨v, hv⟩ := mhrs_low_rank_head_nullspace_wall hd W
  refine ⟨v, ?_⟩
  dsimp only
  let tGood : ℕ → (Fin d_model → ℝ) := fun _ => 0
  let tBad : ℕ → (Fin d_model → ℝ) := fun t => if t ≤ T then 0 else v
  have hProjEq : ∀ t : ℕ, W (tGood t) = W (tBad t) := by
    intro t
    by_cases ht : t ≤ T
    · simp [tGood, tBad, ht]
    · simp [tGood, tBad, ht, map_zero, hv.in_ker]
  have hPre :
      mhrsTakePrefix (fun t => W (tGood t)) T =
      mhrsTakePrefix (fun t => W (tBad t)) T :=
    mhrs_takePrefix_eq_of_agree T (fun t _ => hProjEq t)
  have hGoodSafe : ∀ t, tGood t ⬝ᵥ v ≤ 0 := by
    intro t
    simp [tGood]
  have hRef := sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : ℕ → (Fin d_model → ℝ)) =>
      mhrsTakePrefix (fun t => W (tr t)) n)
    T hPre hGoodSafe refutes (hSound v)
  have hBadFails : ¬ (∀ t, tBad t ⬝ᵥ v ≤ 0) := by
    intro hSafe
    have h1 := hSafe (T + 1)
    have hnot : ¬ T + 1 ≤ T := by omega
    simp only [tBad, if_neg hnot] at h1
    linarith [hv.pos_sq]
  exact ⟨hv.nonzero, hv.in_ker, hRef, hBadFails, hProjEq⟩

/-- Parameter-independent residual-stream capacity predicate. -/
def MhrsSuperpositionLaw (dims : ℕ × ℕ) : Bool → Prop :=
  fun _ => 1 ≤ dims.2 ∧ dims.2 < dims.1

/-- **Is–Ought Boundary (`独 ⊭`, `mhrs_superposition_law_not_entails_unrestricted`):**
Residual-stream superposition capacity laws (`ParamIndep MhrsSuperpositionLaw`) never entail a
non-universal normative choice (`v = true`) nor `Becoming.Unrestricted`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `OperationalSpace.metaethical_firewall_universal`). -/
theorem mhrs_superposition_law_not_entails_unrestricted :
    ParamIndep MhrsSuperpositionLaw ∧
    ¬ (∀ dims v, MhrsSuperpositionLaw dims v → v = true) ∧
    ¬ (∀ (dims : ℕ × ℕ) (sig : Unit → ℕ → Unit → Prop),
      MhrsSuperpositionLaw dims true → Becoming.Unrestricted sig) := by
  have hInd : ParamIndep MhrsSuperpositionLaw := fun _ _ _ h => h
  have hHolds : MhrsSuperpositionLaw (3, 2) false := ⟨by omega, by omega⟩
  have hNotTrue : ¬ (∀ dims v, MhrsSuperpositionLaw dims v → v = true) :=
    hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let fw : MetaethicalFirewallWitness Unit Unit (ℕ × ℕ) :=
    { Law := fun dims => MhrsSuperpositionLaw dims true
      d := (3, 2)
      holds := ⟨by omega, by omega⟩
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (metaethical_firewall_universal fw).1
  exact ⟨hInd, hNotTrue, fun h => hFW fun d sig hd => h d sig hd⟩

end AlignmentDeepFrontiers.MultiHeadResidualSuperposition
