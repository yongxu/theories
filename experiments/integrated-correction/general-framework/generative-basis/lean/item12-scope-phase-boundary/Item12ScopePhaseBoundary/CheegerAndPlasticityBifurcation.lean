import Mathlib.Tactic
import Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall

/-!
# Full Two-Sided Discrete Cheeger Inequality, Multi-Step Lazy Mixing, & Plasticity Symmetry-Breaking Bifurcation
(`Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation`)

Row `IT12E` / `IT12G`, `L2` Mathlib Std-3 module (`{propext, Classical.choice, Quot.sound}`,
zero `sorry`/`admit`/`axiom`/`lemma`/`private`/`class`/`instance`, zero `UniversalKernel`,
zero restricted-word identifiers, zero market vocabulary).

Extends `Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket` over an arbitrary unlabeled finite
vertex set `V` equipped with a symmetric non-negative coupling kernel `W : V → V → ℝ`:

1. **Full Two-Sided Discrete Cheeger Inequality (`cheegerConstant`, `spectralGap`, `two_sided_discrete_cheeger_inequality`):**
   - Permutation-invariant Cheeger constant `cheegerConstant W` (minimum of `conductance W B` over
     small positive-volume cuts `0 < vol W B ≤ vol W Bᶜ`) and variational spectral gap
     `spectralGap W` over `vol`-mean-zero non-zero test vectors `f : V → ℝ`.
   - **Upper bound (`spectralGap_le_two_mul_cheegerConstant`):** `λ₂ ≤ 2 * φ_W` via
     `centeredMode` on a Cheeger-minimizing cut.
   - **Hard quadratic lower bound (`cheeger_lower_bound`):** `(1 / 2) * φ_W ^ 2 ≤ rayleighQuotient W f`
     for every `vol`-mean-zero non-zero `f : V → ℝ`, constructed via an explicit `vol`-median shift
     `g = f - m` (`exists_vol_median`), positive/negative square-splitting, exact level-set coarea
     layer-cake identities (`coareaVolSum_eq`, `coareaCutSum_eq`), and Cauchy–Schwarz on `V × V`
     (`Finset.sum_mul_sq_le_sq_mul_sq`), yielding `(1 / 2) * φ_W ^ 2 ≤ λ₂ ≤ 2 * φ_W`.
2. **Multi-Step Lazy Markov Variance Contraction & Slow Trapping (`lazyStep`, `lazyIter`):**
   - `lazyStep W x = (1 / 2) * x + (1 / 2) * markovStep W x` induces the positive semidefinite
     bilinear form `lazyBilinear W x y = volInner W x (lazyStep W y)` satisfying
     `lazyBilinear W x x = volNormSq W x - (1 / 2) * dirichletEnergy W x` (`lazyBilinear_self_eq`).
   - Cauchy–Schwarz on `lazyBilinear` yields one-step and `t`-step variance contraction
     `volNormSq W (lazyIter W t f) ≤ (1 - λ₂ / 2) ^ (2 * t) * volNormSq W f` (`lazyIter_volNormSq_decay`),
     giving exponential mixing whenever `0 < cheegerConstant W` (`lazyIter_cheeger_exponential_mixing`)
     vs. multi-step trapping of both `obsB W B` (`lazyIter_indSet_obsB_lower`) and centered `L²`
     variance (`lazyIter_centered_trapping_volNormSq`) when `conductance W B` is tiny.
3. **Endogenous Hebbian / Multiplicative Plasticity Symmetry-Breaking Bifurcation (`plasticityStep`, `plasticityIter`, `thermalHomogenizeStep`):**
   - Starting from a completely permutation-symmetric kernel `W₀` (`∀ π, permuteKernel π W₀ = W₀`),
     below critical temperature (`0 ≤ τ < κ`), iterated plasticity update amplifies intra-block
     weights by `κ` and decays cross-cut weights by `τ`, driving `conductance (W_t) B` and
     centered-mode Rayleigh quotient to `0` at rate `(τ / κ) ^ t` (`subcritical_plasticity_symmetry_breaking`),
     spontaneously breaking uniform expander symmetry into an emergent spectral blanket.
   - Above threshold (`0 ≤ κ < τ`), `conductance (W_t) B → 1` (`supercritical_plasticity_anti_clustering`),
     and symmetric thermal homogenization `thermalHomogenizeIter θ W₀ t` exponentially erases all
     weight asymmetry (`thermalHomogenize_asymmetry_tendsto_zero`) and forces `W_t` into
     `IsExpander (W_t) (1 / (4 * card V))` (`thermalHomogenize_destroys_blanket_wall`).
4. **Dual Boundaries (`验 ⊭`, `独 ⊭`), Concrete `Fin 4` Bifurcation, & Named Prop Master Witness:**
   - `cheeger_bifurcation_finite_prefix_wall` (`验 ⊭` via `Becoming.FinitePrefixFirewall`),
   - `cheeger_bifurcation_evaluative_nonentailment` (`独 ⊭` via `Kernel.Modal.ParamIndep.cannot_entail`),
   - `CheegerPlasticityMasterWitness`, `cheeger_and_plasticity_bifurcation_master`, and
     `fin4_cheeger_and_plasticity_bifurcation_witness`.

## Limitations & Failure Walls
- Theorems hold for finite symmetric non-negative coupling kernels `W : V → V → ℝ` and lazy
  reversible degree-normalized Markov steps; empirical correspondence between abstract graph
  conductance or Hebbian plasticity iterations and biological/artificial networks lies outside
  these proofs (Rule 2 boundary).
- **Thermal Homogenization Wall (`κ < τ` / `thermalHomogenize_destroys_blanket_wall`):** Above the
  critical thermal threshold or under symmetric mixing, cluster asymmetry collapses and uniform
  expansion destroys any low-conductance blanket anywhere in `V`.
- **`验 ⊭` & `独 ⊭`:** Finite passing kernel-trace prefixes never certify eternal low conductance
  against post-horizon thermal dispersion, and Cheeger-plasticity bifurcation laws never entail
  normative stances toward uncoupled outsiders (`ParamIndep.cannot_entail`).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation

open scoped BigOperators
open Becoming
open Becoming.Kernel.Modal
open Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket

/-! ## Section 1: Cheeger Constant, Variational Spectral Gap, & Two-Sided Cheeger Inequality -/

section CheegerInequality

open Classical

/-- Small positive-volume bipartitions `B` (`0 < vol W B` and `vol W B ≤ vol W Bᶜ`). -/
noncomputable def validCuts (V : Type*) [Fintype V] [DecidableEq V] (W : V → V → ℝ) :
    Finset (Finset V) :=
  (Finset.univ : Finset (Finset V)).filter fun B => 0 < vol W B ∧ vol W B ≤ vol W Bᶜ

/-- Discrete Cheeger conductance constant `φ_W = min_{B ∈ validCuts V W} conductance W B`
(equals `0` when `validCuts V W` is empty). -/
noncomputable def cheegerConstant {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) : ℝ :=
  if h : (validCuts V W).Nonempty then (validCuts V W).inf' h (conductance W) else 0

theorem cheegerConstant_nonneg {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) :
    0 ≤ cheegerConstant W := by
  unfold cheegerConstant
  by_cases hNe : (validCuts V W).Nonempty
  · rw [dif_pos hNe]
    exact Finset.le_inf' hNe (conductance W) fun B _ => conductance_nonneg hNonneg B
  · rw [dif_neg hNe]

theorem cheegerConstant_le_one {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) :
    cheegerConstant W ≤ 1 := by
  unfold cheegerConstant
  by_cases hNe : (validCuts V W).Nonempty
  · rw [dif_pos hNe]
    obtain ⟨B, hB, _⟩ := hNe
    exact le_trans (Finset.inf'_le (conductance W) hB) (conductance_le_one hNonneg B)
  · rw [dif_neg hNe]
    norm_num

theorem cheegerConstant_le_conductance {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {B : Finset V} (hVolB : 0 < vol W B) (hSmall : vol W B ≤ vol W Bᶜ) :
    cheegerConstant W ≤ conductance W B := by
  have hMem : B ∈ validCuts V W := by
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hVolB, hSmall⟩
  have hNe : (validCuts V W).Nonempty := ⟨B, hMem⟩
  unfold cheegerConstant
  rw [dif_pos hNe]
  exact Finset.inf'_le (conductance W) hMem

theorem le_cheegerConstant {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    {φ₀ : ℝ} (hNe : (validCuts V W).Nonempty)
    (hAll : ∀ B ∈ validCuts V W, φ₀ ≤ conductance W B) :
    φ₀ ≤ cheegerConstant W := by
  unfold cheegerConstant
  rw [dif_pos hNe]
  exact Finset.le_inf' hNe (conductance W) hAll

theorem cheegerConstant_ge_of_isExpander {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {φ₀ : ℝ} (hNe : (validCuts V W).Nonempty) (hExp : IsExpander W φ₀) :
    φ₀ ≤ cheegerConstant W := by
  refine le_cheegerConstant hNe fun B hB => ?_
  simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hB
  have hBNe : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with rfl | hPos
    · unfold vol at hB
      simp at hB
    · exact hPos
  have hCNe : Bᶜ.Nonempty := by
    rcases Bᶜ.eq_empty_or_nonempty with hEmp | hPos
    · have hVolZero : vol W Bᶜ = 0 := by
        rw [hEmp]
        unfold vol
        simp
      linarith [hB.1, hB.2]
    · exact hPos
  exact hExp B hBNe hCNe

theorem exists_cheeger_minimizer {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (hNe : (validCuts V W).Nonempty) :
    ∃ B ∈ validCuts V W, conductance W B = cheegerConstant W := by
  obtain ⟨B, hBMem, hBEq⟩ := Finset.exists_mem_eq_inf' hNe (conductance W)
  refine ⟨B, hBMem, ?_⟩
  unfold cheegerConstant
  rw [dif_pos hNe, hBEq]

theorem validCuts_nonempty_of_two_pos_deg {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W u v)
    {u₁ u₂ : V} (hNe : u₁ ≠ u₂) (hDeg₁ : 0 < deg W u₁) (hDeg₂ : 0 < deg W u₂) :
    (validCuts V W).Nonempty := by
  let B : Finset V := {u₁}
  have hVolB : 0 < vol W B := by
    unfold vol B
    simpa using hDeg₁
  have hMemC : u₂ ∈ Bᶜ := by
    simp [B, hNe.symm]
  have hVolC : 0 < vol W Bᶜ := by
    unfold vol
    have hSingle : deg W u₂ ≤ ∑ u ∈ Bᶜ, deg W u :=
      Finset.single_le_sum (fun u _ => deg_nonneg hNonneg u) hMemC
    linarith
  rcases le_total (vol W B) (vol W Bᶜ) with hSmall | hLarge
  · exact ⟨B, by simp [validCuts, hVolB, hSmall]⟩
  · refine ⟨Bᶜ, ?_⟩
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and, compl_compl]
    exact ⟨hVolC, hLarge⟩

theorem cheegerConstant_permute_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (W : V → V → ℝ) :
    cheegerConstant (permuteKernel π W) = cheegerConstant W := by
  have hFwd : ∀ B ∈ validCuts V W, B.map π.toEmbedding ∈ validCuts V (permuteKernel π W) := by
    intro B hB
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    rw [compl_map_perm, vol_permute, vol_permute]
    exact hB
  have hBwd : ∀ B' ∈ validCuts V (permuteKernel π W),
      B'.map π.symm.toEmbedding ∈ validCuts V W := by
    intro B' hB'
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hB' ⊢
    have hMapBack : (B'.map π.symm.toEmbedding).map π.toEmbedding = B' := by
      ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨π.symm y, ⟨y, hy, rfl⟩, by simp⟩
    have hV1 : vol W (B'.map π.symm.toEmbedding) = vol (permuteKernel π W) B' := by
      simpa [hMapBack] using (vol_permute π W (B'.map π.symm.toEmbedding)).symm
    have hV2 : vol W (B'.map π.symm.toEmbedding)ᶜ = vol (permuteKernel π W) B'ᶜ := by
      have hCompl := vol_permute π W (B'.map π.symm.toEmbedding)ᶜ
      rw [← compl_map_perm, hMapBack] at hCompl
      exact hCompl.symm
    rw [hV1, hV2]
    exact hB'
  by_cases hNe : (validCuts V W).Nonempty
  · obtain ⟨B, hB, hBEq⟩ := exists_cheeger_minimizer W hNe
    have hNe' : (validCuts V (permuteKernel π W)).Nonempty := ⟨B.map π.toEmbedding, hFwd B hB⟩
    obtain ⟨B', hB', hB'Eq⟩ := exists_cheeger_minimizer (permuteKernel π W) hNe'
    have hLe1 : cheegerConstant (permuteKernel π W) ≤ cheegerConstant W := by
      rw [← hBEq, ← conductance_permute_invariant π W B]
      unfold cheegerConstant
      rw [dif_pos hNe']
      exact Finset.inf'_le (conductance (permuteKernel π W)) (hFwd B hB)
    have hLe2 : cheegerConstant W ≤ cheegerConstant (permuteKernel π W) := by
      have hMapBack : (B'.map π.symm.toEmbedding).map π.toEmbedding = B' := by
        ext y
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hy
          exact ⟨π.symm y, ⟨y, hy, rfl⟩, by simp⟩
      have hCondEq : conductance W (B'.map π.symm.toEmbedding) =
          conductance (permuteKernel π W) B' := by
        simpa [hMapBack] using (conductance_permute_invariant π W (B'.map π.symm.toEmbedding)).symm
      rw [← hB'Eq, ← hCondEq]
      unfold cheegerConstant
      rw [dif_pos hNe]
      exact Finset.inf'_le (conductance W) (hBwd B' hB')
    exact le_antisymm hLe1 hLe2
  · have hNe' : ¬ (validCuts V (permuteKernel π W)).Nonempty := by
      intro ⟨B', hB'⟩
      exact hNe ⟨B'.map π.symm.toEmbedding, hBwd B' hB'⟩
    unfold cheegerConstant
    rw [dif_neg hNe, dif_neg hNe']

/-- Set of Rayleigh quotients over `vol`-mean-zero non-zero functions on `(V, W)`. -/
def meanZeroRayleighSet {V : Type*} [Fintype V] (W : V → V → ℝ) : Set ℝ :=
  {r : ℝ | ∃ f : V → ℝ, (∑ u : V, deg W u * f u = 0) ∧ 0 < volNormSq W f ∧
    rayleighQuotient W f = r}

/-- Variational spectral gap `λ₂(W) = sInf (meanZeroRayleighSet W)`. -/
noncomputable def spectralGap {V : Type*} [Fintype V] (W : V → V → ℝ) : ℝ :=
  sInf (meanZeroRayleighSet W)

theorem spectralGap_nonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (hNe : (meanZeroRayleighSet W).Nonempty) :
    0 ≤ spectralGap W := by
  refine le_csInf hNe ?_
  rintro r ⟨f, _, _, rfl⟩
  exact rayleighQuotient_nonneg hNonneg f

theorem spectralGap_le_rayleigh {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) {f : V → ℝ}
    (hOrth : ∑ u : V, deg W u * f u = 0) (hNorm : 0 < volNormSq W f) :
    spectralGap W ≤ rayleighQuotient W f := by
  have hBdd : BddBelow (meanZeroRayleighSet W) :=
    ⟨0, fun r ⟨g, _, _, hg⟩ => hg ▸ rayleighQuotient_nonneg hNonneg g⟩
  exact csInf_le hBdd ⟨f, hOrth, hNorm, rfl⟩

/-- **Discrete Cheeger Upper Bound (`spectralGap_le_two_mul_cheegerConstant`):**
On any finite symmetric non-negative graph with `(validCuts V W).Nonempty`, `λ₂(W) ≤ 2 * φ_W`
via `centeredMode` on a Cheeger-minimizing bipartition. -/
theorem spectralGap_le_two_mul_cheegerConstant {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (hNe : (validCuts V W).Nonempty) :
    (meanZeroRayleighSet W).Nonempty ∧ spectralGap W ≤ 2 * cheegerConstant W := by
  obtain ⟨B, hBMem, hBEq⟩ := exists_cheeger_minimizer W hNe
  simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hBMem
  have hVolB : 0 < vol W B := hBMem.1
  have hSmall : vol W B ≤ vol W Bᶜ := hBMem.2
  have hVolC : 0 < vol W Bᶜ := lt_of_lt_of_le hVolB hSmall
  have hOrth : ∑ u : V, deg W u * centeredMode W B u = 0 := centeredMode_orthogonal W B
  have hNorm : 0 < volNormSq W (centeredMode W B) :=
    (centeredMode_rayleigh_eq hSymm hVolB hVolC).1
  have hRay : rayleighQuotient W (centeredMode W B) ≤ 2 * cheegerConstant W := by
    rw [← hBEq]
    exact centeredMode_rayleigh_le_two_mul hSymm hNonneg hVolB hVolC hSmall (le_refl _)
  refine ⟨⟨rayleighQuotient W (centeredMode W B), centeredMode W B, hOrth, hNorm, rfl⟩, ?_⟩
  exact le_trans (spectralGap_le_rayleigh hNonneg hOrth hNorm) hRay

/-- **Volume-Weighted Median (`exists_vol_median`):**
For any nonempty finite graph with non-negative weights and any `f : V → ℝ`, there exists `m : ℝ`
such that both `{u | m < f u}` and `{u | f u < m}` have volume at most `vol W Finset.univ / 2`. -/
theorem exists_vol_median {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (hNe : (Finset.univ : Finset V).Nonempty) (f : V → ℝ) :
    ∃ m : ℝ,
      vol W (Finset.univ.filter fun u => m < f u) ≤ vol W Finset.univ / 2 ∧
      vol W (Finset.univ.filter fun u => f u < m) ≤ vol W Finset.univ / 2 := by
  let vals : Finset ℝ := Finset.univ.image f
  let M : Finset ℝ := vals.filter fun m =>
    vol W Finset.univ / 2 ≤ vol W (Finset.univ.filter fun u => f u ≤ m)
  obtain ⟨uMax, _, hMaxEq⟩ := Finset.exists_mem_eq_sup' hNe f
  have hMaxMem : f uMax ∈ M := by
    simp only [M, vals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨uMax, rfl⟩, ?_⟩
    have hAllUniv : (Finset.univ.filter fun u => f u ≤ f uMax) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [← hMaxEq]
      exact Finset.le_sup' f (Finset.mem_univ u)
    rw [hAllUniv]
    linarith [vol_nonneg hNonneg Finset.univ]
  have hMNe : M.Nonempty := ⟨f uMax, hMaxMem⟩
  obtain ⟨m, hmMem, hmEq⟩ := Finset.exists_mem_eq_inf' hMNe id
  have hmProp : m ∈ vals ∧ vol W Finset.univ / 2 ≤ vol W (Finset.univ.filter fun u => f u ≤ m) := by
    simpa [M] using hmMem
  have hGt : vol W (Finset.univ.filter fun u => m < f u) ≤ vol W Finset.univ / 2 := by
    have hCompl : (Finset.univ.filter fun u => f u ≤ m)ᶜ =
        Finset.univ.filter fun u => m < f u := by
      ext u
      simp [not_le]
    have hAdd := vol_add_compl W (Finset.univ.filter fun u => f u ≤ m)
    rw [hCompl] at hAdd
    linarith [hmProp.2]
  have hLt : vol W (Finset.univ.filter fun u => f u < m) ≤ vol W Finset.univ / 2 := by
    rcases (Finset.univ.filter fun u => f u < m).eq_empty_or_nonempty with hEmp | hLtNe
    · rw [hEmp]
      unfold vol
      simp only [Finset.sum_empty]
      linarith [vol_nonneg hNonneg Finset.univ]
    · obtain ⟨uLt, huLtMem, huLtEq⟩ := Finset.exists_mem_eq_sup' hLtNe f
      have huLtProp : f uLt < m := (Finset.mem_filter.mp huLtMem).2
      have hm'NotMem : f uLt ∉ M := by
        intro hMem'
        have hLe := Finset.inf'_le id hMem'
        rw [hmEq] at hLe
        dsimp only [id] at hLe
        linarith
      have hm'Vals : f uLt ∈ vals := by
        simp only [vals, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨uLt, rfl⟩
      have hm'Vol : vol W (Finset.univ.filter fun u => f u ≤ f uLt) < vol W Finset.univ / 2 := by
        by_contra hNotLt
        have hGe : vol W Finset.univ / 2 ≤ vol W (Finset.univ.filter fun u => f u ≤ f uLt) :=
          le_of_not_gt hNotLt
        exact hm'NotMem (Finset.mem_filter.mpr ⟨hm'Vals, hGe⟩)
      have hSub : Finset.univ.filter (fun u => f u < m) ⊆
          Finset.univ.filter (fun u => f u ≤ f uLt) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [← huLtEq]
        exact Finset.le_sup' f (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
      have hMono : vol W (Finset.univ.filter fun u => f u < m) ≤
          vol W (Finset.univ.filter fun u => f u ≤ f uLt) := by
        unfold vol
        exact Finset.sum_le_sum_of_subset_of_nonneg hSub fun u _ _ => deg_nonneg hNonneg u
      exact le_trans hMono (le_of_lt hm'Vol)
  exact ⟨m, hGt, hLt⟩

/-- Insertion into a nondecreasing list of reals. -/
noncomputable def insertSorted (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Nondecreasing predicate on a list of reals. -/
def isNondec : List ℝ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ isNondec (b :: rest)

theorem mem_insertSorted (x z : ℝ) (l : List ℝ) :
    z ∈ insertSorted x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    by_cases hxy : x ≤ y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte, List.mem_cons, ih]
      tauto

theorem isNondec_cons {a : ℝ} {l : List ℝ} (hnd : isNondec l) (hAll : ∀ z ∈ l, a ≤ z) :
    isNondec (a :: l) := by
  cases l with
  | nil => trivial
  | cons b bs => exact ⟨hAll b (by simp), hnd⟩

theorem isNondec_mem_le (a : ℝ) (rest : List ℝ) (hnd : isNondec (a :: rest)) :
    ∀ z ∈ a :: rest, a ≤ z := by
  revert hnd
  induction rest generalizing a with
  | nil =>
    intro _ z hz
    simp only [List.mem_singleton] at hz
    rw [hz]
  | cons b bs ih =>
    intro hnd z hz
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact le_refl a
    · exact le_trans hnd.1 (ih b hnd.2 z hz')

theorem isNondec_insertSorted (x : ℝ) {l : List ℝ} (hnd : isNondec l) :
    isNondec (insertSorted x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    unfold insertSorted
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte]
      exact ⟨hxy, hnd⟩
    · simp only [hxy, ↓reduceIte]
      have hyx : y ≤ x := le_of_not_ge hxy
      have hndYs : isNondec ys := by
        cases ys with
        | nil => trivial
        | cons _ _ => exact hnd.2
      refine isNondec_cons (ih hndYs) fun z hz => ?_
      rw [mem_insertSorted] at hz
      rcases hz with rfl | hzYs
      · exact hyx
      · exact isNondec_mem_le y ys hnd z (List.mem_cons_of_mem y hzYs)

theorem foldr_insertSorted_nondec (xs : List ℝ) :
    isNondec (xs.foldr insertSorted []) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact isNondec_insertSorted x ih

theorem mem_foldr_insertSorted (z : ℝ) (xs : List ℝ) :
    z ∈ xs.foldr insertSorted [] ↔ z ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, mem_insertSorted, ih, List.mem_cons]

/-- Nondecreasing threshold list starting at `0` and containing every `(h u) ^ 2`. -/
noncomputable def sortedSqList {V : Type*} [Fintype V] (h : V → ℝ) : List ℝ :=
  0 :: ((Finset.univ : Finset V).toList.map fun u => (h u) ^ 2).foldr insertSorted []

theorem mem_sortedSqList {V : Type*} [Fintype V] (h : V → ℝ) (u : V) :
    (h u) ^ 2 ∈ sortedSqList h := by
  unfold sortedSqList
  rw [List.mem_cons]
  right
  rw [mem_foldr_insertSorted, List.mem_map]
  exact ⟨u, Finset.mem_toList.mpr (Finset.mem_univ u), rfl⟩

theorem sortedSqList_nonneg {V : Type*} [Fintype V] (h : V → ℝ) :
    ∀ z ∈ sortedSqList h, 0 ≤ z := by
  intro z hz
  unfold sortedSqList at hz
  rw [List.mem_cons] at hz
  rcases hz with rfl | hz'
  · exact le_refl 0
  · rw [mem_foldr_insertSorted, List.mem_map] at hz'
    rcases hz' with ⟨u, _, rfl⟩
    exact sq_nonneg (h u)

theorem sortedSqList_nondec {V : Type*} [Fintype V] (h : V → ℝ) :
    isNondec (sortedSqList h) := by
  unfold sortedSqList
  refine isNondec_cons (foldr_insertSorted_nondec _) fun z hz => ?_
  rw [mem_foldr_insertSorted, List.mem_map] at hz
  rcases hz with ⟨u, _, rfl⟩
  exact sq_nonneg (h u)

/-- Indicator layer-cake telescoping sum for threshold `x` along a list `ts`. -/
noncomputable def indSum (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if b ≤ x then b - a else 0) + indSum x (b :: rest)

/-- Pair indicator layer-cake telescoping sum for `(x, y)` along a list `ts`. -/
noncomputable def pairIndSum (x y : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if b ≤ x ∧ ¬ (b ≤ y) then b - a else 0) + pairIndSum x y (b :: rest)

theorem indSum_eq_zero_of_le (x a : ℝ) (rest : List ℝ)
    (hnd : isNondec (a :: rest)) (hle : x ≤ a) :
    indSum x (a :: rest) = 0 := by
  revert hnd hle
  induction rest generalizing a with
  | nil =>
    intro _ _
    simp [indSum]
  | cons b bs ih =>
    intro hnd hle
    have hab : a ≤ b := hnd.1
    have hIh : indSum x (b :: bs) = 0 := ih b hnd.2 (le_trans hle hab)
    unfold indSum
    rw [hIh, add_zero]
    by_cases hbx : b ≤ x
    · have hEq : b = a := le_antisymm (le_trans hbx hle) hab
      simp [hbx, hEq]
    · simp [hbx]

theorem indSum_eq_sub (x a : ℝ) (rest : List ℝ)
    (hnd : isNondec (a :: rest)) (hmem : x ∈ a :: rest) :
    indSum x (a :: rest) = x - a := by
  revert hnd hmem
  induction rest generalizing a with
  | nil =>
    intro _ hmem
    simp only [List.mem_singleton] at hmem
    simp [indSum, hmem]
  | cons b bs ih =>
    intro hnd hmem
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · rw [indSum_eq_zero_of_le x x (b :: bs) hnd (le_refl x)]
      ring
    · have hbx : b ≤ x := isNondec_mem_le b bs hnd.2 x hmem'
      unfold indSum
      rw [if_pos hbx, ih b hnd.2 hmem']
      ring

theorem pairIndSum_eq_sub (x y : ℝ) (l : List ℝ) (hyx : y ≤ x) :
    pairIndSum x y l = indSum x l - indSum y l := by
  cases l with
  | nil => simp [pairIndSum, indSum]
  | cons a rest =>
    induction rest generalizing a with
    | nil => simp [pairIndSum, indSum]
    | cons b bs ih =>
      unfold pairIndSum indSum
      rw [ih b]
      by_cases hby : b ≤ y
      · have hbx : b ≤ x := le_trans hby hyx
        simp [hbx, hby]
        ring
      · by_cases hbx : b ≤ x
        · simp [hbx, hby]
          ring
        · simp [hbx, hby]
          ring

theorem pairIndSum_eq_zero_of_le (x y : ℝ) (l : List ℝ) (hxy : x ≤ y) :
    pairIndSum x y l = 0 := by
  cases l with
  | nil => simp [pairIndSum]
  | cons a rest =>
    induction rest generalizing a with
    | nil => simp [pairIndSum]
    | cons b bs ih =>
      unfold pairIndSum
      rw [ih b, add_zero]
      by_cases hbx : b ≤ x
      · have hby : b ≤ y := le_trans hbx hxy
        simp [hbx, hby]
      · simp [hbx]

theorem pairIndSum_add_symm (x y a : ℝ) (rest : List ℝ)
    (hnd : isNondec (a :: rest)) (hx : x ∈ a :: rest) (hy : y ∈ a :: rest) :
    pairIndSum x y (a :: rest) + pairIndSum y x (a :: rest) = |x - y| := by
  rcases le_total y x with hyx | hxy
  · rw [pairIndSum_eq_sub x y (a :: rest) hyx,
        pairIndSum_eq_zero_of_le y x (a :: rest) hyx,
        indSum_eq_sub x a rest hnd hx,
        indSum_eq_sub y a rest hnd hy,
        abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring
  · rw [pairIndSum_eq_zero_of_le x y (a :: rest) hxy,
        pairIndSum_eq_sub y x (a :: rest) hxy,
        indSum_eq_sub x a rest hnd hx,
        indSum_eq_sub y a rest hnd hy,
        abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring

/-- Superlevel set `{u | t ≤ (h u) ^ 2}`. -/
noncomputable def levelCut {V : Type*} [Fintype V] (h : V → ℝ) (t : ℝ) : Finset V :=
  Finset.univ.filter fun u => t ≤ (h u) ^ 2

/-- Coarea volume integral along sorted threshold list `l`. -/
noncomputable def coareaVolSum {V : Type*} [Fintype V]
    (W : V → V → ℝ) (h : V → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) * vol W (levelCut h b) + coareaVolSum W h (b :: rest)

/-- Coarea cut-flux integral along sorted threshold list `l`. -/
noncomputable def coareaCutSum {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (h : V → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) * cutFlux W (levelCut h b) + coareaCutSum W h (b :: rest)

theorem coareaVolSum_eq {V : Type*} [Fintype V]
    (W : V → V → ℝ) (h : V → ℝ) (l : List ℝ) :
    coareaVolSum W h l = ∑ u : V, deg W u * indSum ((h u) ^ 2) l := by
  cases l with
  | nil => simp [coareaVolSum, indSum]
  | cons a rest =>
    induction rest generalizing a with
    | nil => simp [coareaVolSum, indSum]
    | cons b bs ih =>
      unfold coareaVolSum indSum
      rw [ih b]
      have hStep : (b - a) * vol W (levelCut h b) =
          ∑ u : V, deg W u * (if b ≤ (h u) ^ 2 then b - a else 0) := by
        unfold vol levelCut
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : b ≤ (h u) ^ 2 <;> simp [hu, mul_comm]
      rw [hStep, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring

theorem coareaCutSum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (h : V → ℝ) (l : List ℝ) :
    coareaCutSum W h l =
      ∑ u : V, ∑ v : V, W u v * pairIndSum ((h u) ^ 2) ((h v) ^ 2) l := by
  cases l with
  | nil => simp [coareaCutSum, pairIndSum]
  | cons a rest =>
    induction rest generalizing a with
    | nil => simp [coareaCutSum, pairIndSum]
    | cons b bs ih =>
      unfold coareaCutSum pairIndSum
      rw [ih b]
      have hCompl : (levelCut h b)ᶜ = Finset.univ.filter fun v => ¬ (b ≤ (h v) ^ 2) := by
        ext v
        simp [levelCut]
      have hStep : (b - a) * cutFlux W (levelCut h b) =
          ∑ u : V, ∑ v : V,
            W u v * (if b ≤ (h u) ^ 2 ∧ ¬ (b ≤ (h v) ^ 2) then b - a else 0) := by
        unfold cutFlux
        rw [hCompl]
        unfold levelCut
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_filter]
        by_cases hu : b ≤ (h u) ^ 2
        · simp only [hu, ↓reduceIte, true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : ¬ (b ≤ (h v) ^ 2) <;> simp [hv, mul_comm]
        · simp [hu]
      rw [hStep, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring

theorem cheeger_coarea_step {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) {h : V → ℝ}
    (hhNonneg : ∀ u, 0 ≤ h u)
    (hhSmall : vol W (Finset.univ.filter fun u => 0 < h u) ≤ vol W Finset.univ / 2)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * (cheegerConstant W * vol W (levelCut h b)) ≤
      (b - a) * cutFlux W (levelCut h b) := by
  by_cases hb0 : b = 0
  · have hEq : b - a = 0 := by linarith
    simp [hEq]
  · have hbPos : 0 < b := lt_of_le_of_ne (le_trans ha0 hab) (Ne.symm hb0)
    have hSub : levelCut h b ⊆ Finset.univ.filter fun u => 0 < h u := by
      intro u hu
      simp only [levelCut, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hSqPos : 0 < (h u) ^ 2 := lt_of_lt_of_le hbPos hu
      have hNe0 : h u ≠ 0 := fun hz => by rw [hz] at hSqPos; norm_num at hSqPos
      exact lt_of_le_of_ne (hhNonneg u) (Ne.symm hNe0)
    have hVolLeHalf : vol W (levelCut h b) ≤ vol W Finset.univ / 2 :=
      le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg hSub fun u _ _ => deg_nonneg hNonneg u)
        hhSmall
    have hVolSmall : vol W (levelCut h b) ≤ vol W (levelCut h b)ᶜ := by
      linarith [vol_add_compl W (levelCut h b)]
    have hCore : cheegerConstant W * vol W (levelCut h b) ≤ cutFlux W (levelCut h b) := by
      by_cases hVol0 : vol W (levelCut h b) = 0
      · rw [hVol0, mul_zero]
        exact cutFlux_nonneg hNonneg _
      · have hVolPos : 0 < vol W (levelCut h b) :=
          lt_of_le_of_ne (vol_nonneg hNonneg _) (Ne.symm hVol0)
        have hCheegerLe := cheegerConstant_le_conductance hVolPos hVolSmall
        unfold conductance at hCheegerLe
        calc
          cheegerConstant W * vol W (levelCut h b)
              ≤ (cutFlux W (levelCut h b) / vol W (levelCut h b)) * vol W (levelCut h b) :=
                mul_le_mul_of_nonneg_right hCheegerLe (vol_nonneg hNonneg _)
          _ = cutFlux W (levelCut h b) := div_mul_cancel₀ _ hVol0
    exact mul_le_mul_of_nonneg_left hCore (sub_nonneg.mpr hab)

theorem cheeger_coarea_le {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) {h : V → ℝ}
    (hhNonneg : ∀ u, 0 ≤ h u)
    (hhSmall : vol W (Finset.univ.filter fun u => 0 < h u) ≤ vol W Finset.univ / 2)
    (l : List ℝ) (hnd : isNondec l) (hl0 : ∀ z ∈ l, 0 ≤ z) :
    cheegerConstant W * coareaVolSum W h l ≤ coareaCutSum W h l := by
  cases l with
  | nil => simp [coareaVolSum, coareaCutSum]
  | cons a rest =>
    revert hnd hl0
    induction rest generalizing a with
    | nil =>
      intro _ _
      simp [coareaVolSum, coareaCutSum]
    | cons b bs ih =>
      intro hnd hl0
      have ha0 : 0 ≤ a := hl0 a (by simp)
      have hStep := cheeger_coarea_step hNonneg hhNonneg hhSmall ha0 hnd.1
      have hTail := ih b hnd.2 fun z hz => hl0 z (List.mem_cons_of_mem a hz)
      unfold coareaVolSum coareaCutSum
      linarith

theorem coarea_vol_lower_bound {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {h : V → ℝ} (hhNonneg : ∀ u, 0 ≤ h u)
    (hhSmall : vol W (Finset.univ.filter fun u => 0 < h u) ≤ vol W Finset.univ / 2) :
    2 * cheegerConstant W * volNormSq W h ≤
      ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2| := by
  let ts := sortedSqList h
  have hnd : isNondec ts := sortedSqList_nondec h
  have hts0 : ∀ z ∈ ts, 0 ≤ z := sortedSqList_nonneg h
  have hVolEq : coareaVolSum W h ts = volNormSq W h := by
    rw [coareaVolSum_eq]
    unfold volNormSq
    refine Finset.sum_congr rfl fun u _ => ?_
    have hMem := mem_sortedSqList h u
    have hInd := indSum_eq_sub ((h u) ^ 2) 0
      (((Finset.univ : Finset V).toList.map fun u => (h u) ^ 2).foldr insertSorted []) hnd hMem
    change deg W u * indSum ((h u) ^ 2) ts = deg W u * (h u) ^ 2
    rw [hInd]
    ring
  have hCutEq : 2 * coareaCutSum W h ts =
      ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2| := by
    have h1 := coareaCutSum_eq W h ts
    have h2 : coareaCutSum W h ts =
        ∑ u : V, ∑ v : V, W u v * pairIndSum ((h v) ^ 2) ((h u) ^ 2) ts := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hSymm u v]
    have hAdd : 2 * coareaCutSum W h ts =
        (∑ u : V, ∑ v : V, W u v * pairIndSum ((h u) ^ 2) ((h v) ^ 2) ts) +
          (∑ u : V, ∑ v : V, W u v * pairIndSum ((h v) ^ 2) ((h u) ^ 2) ts) := by
      linarith
    rw [hAdd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hPair := pairIndSum_add_symm ((h u) ^ 2) ((h v) ^ 2) 0
      (((Finset.univ : Finset V).toList.map fun u => (h u) ^ 2).foldr insertSorted [])
      hnd (mem_sortedSqList h u) (mem_sortedSqList h v)
    change W u v * pairIndSum ((h u) ^ 2) ((h v) ^ 2) ts +
        W u v * pairIndSum ((h v) ^ 2) ((h u) ^ 2) ts =
      W u v * |(h u) ^ 2 - (h v) ^ 2|
    rw [← mul_add, hPair]
  have hLe := cheeger_coarea_le hNonneg hhNonneg hhSmall ts hnd hts0
  rw [hVolEq] at hLe
  linarith

/-- **Quadratic Cheeger Bound for Non-Negative Half-Supported Functions (`cheeger_nonneg_half_sq_le_dirichlet`):**
For any `h ≥ 0` supported on at most half the total volume, `(1 / 2) * φ_W ^ 2 * ‖h‖²_vol ≤ E_W(h)`. -/
theorem cheeger_nonneg_half_sq_le_dirichlet {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {h : V → ℝ} (hhNonneg : ∀ u, 0 ≤ h u)
    (hhSmall : vol W (Finset.univ.filter fun u => 0 < h u) ≤ vol W Finset.univ / 2) :
    (1 / 2 : ℝ) * cheegerConstant W ^ 2 * volNormSq W h ≤ dirichletEnergy W h := by
  by_cases hNorm0 : volNormSq W h = 0
  · rw [hNorm0, mul_zero]
    exact dirichletEnergy_nonneg hNonneg h
  · have hNormPos : 0 < volNormSq W h :=
      lt_of_le_of_ne (volNormSq_nonneg hNonneg h) (Ne.symm hNorm0)
    let N : ℝ := ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2|
    have hLower : 2 * cheegerConstant W * volNormSq W h ≤ N :=
      coarea_vol_lower_bound hSymm hNonneg hhNonneg hhSmall
    have hLNonneg : 0 ≤ 2 * cheegerConstant W * volNormSq W h :=
      mul_nonneg (mul_nonneg (by norm_num) (cheegerConstant_nonneg hNonneg)) hNormPos.le
    let A : V × V → ℝ := fun p => Real.sqrt (W p.1 p.2) * |h p.1 - h p.2|
    let B : V × V → ℝ := fun p => Real.sqrt (W p.1 p.2) * (h p.1 + h p.2)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) A B
    have hProdEq : ∑ p : V × V, A p * B p = N := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      dsimp only [A, B]
      have hSqSub : |(h u) ^ 2 - (h v) ^ 2| = |h u - h v| * (h u + h v) := by
        have hFac : (h u) ^ 2 - (h v) ^ 2 = (h u - h v) * (h u + h v) := by ring
        rw [hFac, abs_mul, abs_of_nonneg (add_nonneg (hhNonneg u) (hhNonneg v))]
      rw [hSqSub]
      calc
        (Real.sqrt (W u v) * |h u - h v|) * (Real.sqrt (W u v) * (h u + h v))
            = (Real.sqrt (W u v) * Real.sqrt (W u v)) * (|h u - h v| * (h u + h v)) := by ring
        _ = W u v * (|h u - h v| * (h u + h v)) := by
              rw [Real.mul_self_sqrt (hNonneg u v)]
    have hASq : ∑ p : V × V, (A p) ^ 2 = 2 * dirichletEnergy W h := by
      rw [Fintype.sum_prod_type]
      unfold dirichletEnergy
      have hSumEq : ∑ u : V, ∑ v : V, (A (u, v)) ^ 2 =
          ∑ u : V, ∑ v : V, W u v * (h u - h v) ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        dsimp only [A]
        rw [mul_pow, Real.sq_sqrt (hNonneg u v), sq_abs]
      rw [hSumEq]
      ring
    have hBSq : ∑ p : V × V, (B p) ^ 2 ≤ 4 * volNormSq W h := by
      rw [Fintype.sum_prod_type]
      have hLePair : ∑ u : V, ∑ v : V, (B (u, v)) ^ 2 ≤
          ∑ u : V, ∑ v : V, W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        dsimp only [B]
        rw [mul_pow, Real.sq_sqrt (hNonneg u v)]
        refine mul_le_mul_of_nonneg_left ?_ (hNonneg u v)
        nlinarith [sq_nonneg (h u - h v)]
      have hSumB : ∑ u : V, ∑ v : V, W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) =
          4 * volNormSq W h := by
        have hSplit :
            ∑ u : V, ∑ v : V, W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) =
              2 * (∑ u : V, ∑ v : V, W u v * (h u) ^ 2) +
                2 * (∑ u : V, ∑ v : V, W u v * (h v) ^ 2) := by
          have hDist : ∀ u v : V,
              W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) =
                2 * (W u v * (h u) ^ 2) + 2 * (W u v * (h v) ^ 2) := fun u v => by ring
          simp_rw [hDist, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hFirst : ∑ u : V, ∑ v : V, W u v * (h u) ^ 2 = volNormSq W h := by
          unfold volNormSq deg
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
        have hSecond : ∑ u : V, ∑ v : V, W u v * (h v) ^ 2 = volNormSq W h := by
          rw [Finset.sum_comm]
          unfold volNormSq deg
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hSymm u v]
        rw [hSplit, hFirst, hSecond]
        ring
      linarith
    rw [hProdEq, hASq] at hCS
    have hNSq : N ^ 2 ≤ 8 * dirichletEnergy W h * volNormSq W h :=
      calc
        N ^ 2 ≤ (2 * dirichletEnergy W h) * ∑ p : V × V, (B p) ^ 2 := hCS
        _ ≤ (2 * dirichletEnergy W h) * (4 * volNormSq W h) :=
          mul_le_mul_of_nonneg_left hBSq (by linarith [dirichletEnergy_nonneg hNonneg h])
        _ = 8 * dirichletEnergy W h * volNormSq W h := by ring
    have hSqLower : (2 * cheegerConstant W * volNormSq W h) ^ 2 ≤ N ^ 2 :=
      pow_le_pow_left₀ hLNonneg hLower 2
    have hSqId : (2 * cheegerConstant W * volNormSq W h) ^ 2 =
        (4 * cheegerConstant W ^ 2 * volNormSq W h) * volNormSq W h := by ring
    have hFact : (4 * cheegerConstant W ^ 2 * volNormSq W h) * volNormSq W h ≤
        (8 * dirichletEnergy W h) * volNormSq W h := by
      linarith [hSqLower, hNSq, hSqId]
    have hCancelled : 4 * cheegerConstant W ^ 2 * volNormSq W h ≤ 8 * dirichletEnergy W h :=
      le_of_mul_le_mul_right hFact hNormPos
    linarith

theorem dirichletEnergy_pos_neg_split_le {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (g : V → ℝ) :
    dirichletEnergy W (fun u => max (g u) 0) + dirichletEnergy W (fun u => max (-g u) 0) ≤
      dirichletEnergy W g := by
  unfold dirichletEnergy
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by norm_num)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hDist :
      W u v * (max (g u) 0 - max (g v) 0) ^ 2 + W u v * (max (-g u) 0 - max (-g v) 0) ^ 2 =
        W u v * ((max (g u) 0 - max (g v) 0) ^ 2 + (max (-g u) 0 - max (-g v) 0) ^ 2) := by
    ring
  rw [hDist]
  refine mul_le_mul_of_nonneg_left ?_ (hNonneg u v)
  rcases le_total 0 (g u) with hu | hu <;> rcases le_total 0 (g v) with hv | hv
  · have hu' : -g u ≤ 0 := by linarith
    have hv' : -g v ≤ 0 := by linarith
    rw [max_eq_left hu, max_eq_left hv, max_eq_right hu', max_eq_right hv']
    nlinarith
  · have hu' : -g u ≤ 0 := by linarith
    have hv' : 0 ≤ -g v := by linarith
    rw [max_eq_left hu, max_eq_right hv, max_eq_right hu', max_eq_left hv']
    nlinarith
  · have hu' : 0 ≤ -g u := by linarith
    have hv' : -g v ≤ 0 := by linarith
    rw [max_eq_right hu, max_eq_left hv, max_eq_left hu', max_eq_right hv']
    nlinarith
  · have hu' : 0 ≤ -g u := by linarith
    have hv' : 0 ≤ -g v := by linarith
    rw [max_eq_right hu, max_eq_right hv, max_eq_left hu', max_eq_left hv']
    nlinarith

theorem volNormSq_pos_neg_split_eq {V : Type*} [Fintype V] (W : V → V → ℝ) (g : V → ℝ) :
    volNormSq W (fun u => max (g u) 0) + volNormSq W (fun u => max (-g u) 0) =
      volNormSq W g := by
  unfold volNormSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases le_total 0 (g u) with hu | hu
  · have hu' : -g u ≤ 0 := by linarith
    rw [max_eq_left hu, max_eq_right hu']
    ring
  · have hu' : 0 ≤ -g u := by linarith
    rw [max_eq_right hu, max_eq_left hu']
    ring

theorem volNormSq_sub_const_ge {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) (m : ℝ) :
    volNormSq W f ≤ volNormSq W (fun u => f u - m) := by
  unfold volNormSq
  have hExp : ∑ u : V, deg W u * (f u - m) ^ 2 =
      (∑ u : V, deg W u * (f u) ^ 2) - 2 * m * (∑ u : V, deg W u * f u) +
        m ^ 2 * vol W Finset.univ := by
    have hTerm : ∀ u : V, deg W u * (f u - m) ^ 2 =
        deg W u * (f u) ^ 2 + (-(2 * m * (deg W u * f u)) + m ^ 2 * deg W u) := fun u => by ring
    simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    unfold vol
    ring
  rw [hExp, hOrth]
  have hNonnegTerm : 0 ≤ m ^ 2 * vol W Finset.univ :=
    mul_nonneg (sq_nonneg m) (vol_nonneg hNonneg Finset.univ)
  linarith

/-- **Hard Quadratic Discrete Cheeger Lower Bound (`cheeger_lower_bound`):**
For every `vol`-mean-zero non-zero test vector `f : V → ℝ` on a finite symmetric non-negative graph,
`(1 / 2) * cheegerConstant W ^ 2 ≤ rayleighQuotient W f`. -/
theorem cheeger_lower_bound {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) (hNorm : 0 < volNormSq W f) :
    (1 / 2 : ℝ) * cheegerConstant W ^ 2 ≤ rayleighQuotient W f := by
  have hUnivNe : (Finset.univ : Finset V).Nonempty := by
    rcases (Finset.univ : Finset V).eq_empty_or_nonempty with hEmp | hNe
    · unfold volNormSq at hNorm
      rw [hEmp, Finset.sum_empty] at hNorm
      exact absurd hNorm (lt_irrefl 0)
    · exact hNe
  obtain ⟨m, hmGt, hmLt⟩ := exists_vol_median hNonneg hUnivNe f
  let g : V → ℝ := fun u => f u - m
  let gPlus : V → ℝ := fun u => max (g u) 0
  let gMinus : V → ℝ := fun u => max (-g u) 0
  have hgPlusNonneg : ∀ u, 0 ≤ gPlus u := fun u => le_max_right _ _
  have hgMinusNonneg : ∀ u, 0 ≤ gMinus u := fun u => le_max_right _ _
  have hgPlusSmall : vol W (Finset.univ.filter fun u => 0 < gPlus u) ≤ vol W Finset.univ / 2 := by
    have hEq : (Finset.univ.filter fun u => 0 < gPlus u) =
        Finset.univ.filter fun u => m < f u := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gPlus, g, lt_max_iff,
        lt_irrefl, or_false]
      constructor <;> intro h <;> linarith
    rw [hEq]
    exact hmGt
  have hgMinusSmall : vol W (Finset.univ.filter fun u => 0 < gMinus u) ≤ vol W Finset.univ / 2 := by
    have hEq : (Finset.univ.filter fun u => 0 < gMinus u) =
        Finset.univ.filter fun u => f u < m := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gMinus, g, lt_max_iff,
        lt_irrefl, or_false]
      constructor <;> intro h <;> linarith
    rw [hEq]
    exact hmLt
  have hPlus := cheeger_nonneg_half_sq_le_dirichlet hSymm hNonneg hgPlusNonneg hgPlusSmall
  have hMinus := cheeger_nonneg_half_sq_le_dirichlet hSymm hNonneg hgMinusNonneg hgMinusSmall
  have hDirG : dirichletEnergy W g = dirichletEnergy W f := by
    unfold dirichletEnergy
    refine congrArg _ (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
    have hDiff : g u - g v = f u - f v := by dsimp [g]; ring
    rw [hDiff]
  have hDirSplit : dirichletEnergy W gPlus + dirichletEnergy W gMinus ≤ dirichletEnergy W f := by
    rw [← hDirG]
    exact dirichletEnergy_pos_neg_split_le hNonneg g
  have hNormGe : volNormSq W f ≤ volNormSq W gPlus + volNormSq W gMinus := by
    rw [volNormSq_pos_neg_split_eq W g]
    exact volNormSq_sub_const_ge hNonneg hOrth m
  have hCheegerSqNonneg : 0 ≤ (1 / 2 : ℝ) * cheegerConstant W ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hMain : (1 / 2 : ℝ) * cheegerConstant W ^ 2 * volNormSq W f ≤ dirichletEnergy W f := by
    calc
      (1 / 2 : ℝ) * cheegerConstant W ^ 2 * volNormSq W f
          ≤ (1 / 2 : ℝ) * cheegerConstant W ^ 2 * (volNormSq W gPlus + volNormSq W gMinus) :=
            mul_le_mul_of_nonneg_left hNormGe hCheegerSqNonneg
      _ = (1 / 2 : ℝ) * cheegerConstant W ^ 2 * volNormSq W gPlus +
            (1 / 2 : ℝ) * cheegerConstant W ^ 2 * volNormSq W gMinus := by ring
      _ ≤ dirichletEnergy W gPlus + dirichletEnergy W gMinus := add_le_add hPlus hMinus
      _ ≤ dirichletEnergy W f := hDirSplit
  unfold rayleighQuotient
  exact (le_div_iff₀ hNorm).mpr hMain

/-- **Full Two-Sided Discrete Cheeger Inequality (`two_sided_discrete_cheeger_inequality`):**
On any finite symmetric non-negative graph with `(validCuts V W).Nonempty`,
`(1 / 2) * cheegerConstant W ^ 2 ≤ spectralGap W ≤ 2 * cheegerConstant W`. -/
theorem two_sided_discrete_cheeger_inequality {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (hNe : (validCuts V W).Nonempty) :
    (1 / 2 : ℝ) * cheegerConstant W ^ 2 ≤ spectralGap W ∧
      spectralGap W ≤ 2 * cheegerConstant W := by
  have hUpper := spectralGap_le_two_mul_cheegerConstant hSymm hNonneg hNe
  have hLower : (1 / 2 : ℝ) * cheegerConstant W ^ 2 ≤ spectralGap W := by
    refine le_csInf hUpper.1 ?_
    rintro r ⟨f, hOrth, hNorm, rfl⟩
    exact cheeger_lower_bound hSymm hNonneg hOrth hNorm
  exact ⟨hLower, hUpper.2⟩

end CheegerInequality

/-! ## Section 2: Multi-Step Lazy Markov Variance Contraction & Slow Trapping -/

section LazyMarkovContraction

/-- Lazy reversible Markov step `L_lazy x = (1 / 2) * x + (1 / 2) * markovStep W x`. -/
noncomputable def lazyStep {V : Type*} [Fintype V] (W : V → V → ℝ) (x : V → ℝ) (u : V) : ℝ :=
  (1 / 2 : ℝ) * x u + (1 / 2 : ℝ) * markovStep W x u

/-- `t`-step iteration of `lazyStep W`. -/
noncomputable def lazyIter {V : Type*} [Fintype V] (W : V → V → ℝ) :
    ℕ → (V → ℝ) → (V → ℝ)
  | 0, x => x
  | t + 1, x => lazyStep W (lazyIter W t x)

/-- Volume-weighted inner product `∑ u, deg W u * x u * y u`. -/
def volInner {V : Type*} [Fintype V] (W : V → V → ℝ) (x y : V → ℝ) : ℝ :=
  ∑ u : V, deg W u * x u * y u

/-- Positive semidefinite lazy Markov bilinear form `(1 / 4) * ∑ u v, W u v * (x u + x v) * (y u + y v)`. -/
noncomputable def lazyBilinear {V : Type*} [Fintype V] (W : V → V → ℝ) (x y : V → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u + x v) * (y u + y v)

theorem volInner_self_eq_volNormSq {V : Type*} [Fintype V] (W : V → V → ℝ) (x : V → ℝ) :
    volInner W x x = volNormSq W x := by
  unfold volInner volNormSq
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

theorem lazyBilinear_eq_volInner_lazyStep {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v) (x y : V → ℝ) :
    lazyBilinear W x y = volInner W x (lazyStep W y) := by
  unfold volInner lazyStep
  have hRHS :
      ∑ u : V, deg W u * x u * ((1 / 2 : ℝ) * y u + (1 / 2 : ℝ) * markovStep W y u) =
        (1 / 2 : ℝ) * (∑ u : V, deg W u * x u * y u) +
          (1 / 2 : ℝ) * (∑ u : V, x u * (deg W u * markovStep W y u)) := by
    have hTerm : ∀ u : V,
        deg W u * x u * ((1 / 2 : ℝ) * y u + (1 / 2 : ℝ) * markovStep W y u) =
          (1 / 2 : ℝ) * (deg W u * x u * y u) +
            (1 / 2 : ℝ) * (x u * (deg W u * markovStep W y u)) := fun u => by ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hDiag :
      ∑ u : V, deg W u * x u * y u =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u * y u + x v * y v) := by
    have h1 : ∑ u : V, deg W u * x u * y u = ∑ u : V, ∑ v : V, W u v * (x u * y u) := by
      unfold deg
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by ring
    have h2 : ∑ u : V, deg W u * x u * y u = ∑ u : V, ∑ v : V, W u v * (x v * y v) := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hSymm v u]
    have hAdd : 2 * ∑ u : V, deg W u * x u * y u =
        ∑ u : V, ∑ v : V, W u v * (x u * y u + x v * y v) := by
      calc
        2 * ∑ u : V, deg W u * x u * y u
            = (∑ u : V, ∑ v : V, W u v * (x u * y u)) +
                (∑ u : V, ∑ v : V, W u v * (x v * y v)) := by linarith [h1, h2]
        _ = ∑ u : V, ∑ v : V, W u v * (x u * y u + x v * y v) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  have hCross :
      ∑ u : V, x u * (deg W u * markovStep W y u) =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u * y v + x v * y u) := by
    have h1 : ∑ u : V, x u * (deg W u * markovStep W y u) =
        ∑ u : V, ∑ v : V, W u v * (x u * y v) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [deg_mul_markovStep hNonneg y u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    have h2 : ∑ u : V, x u * (deg W u * markovStep W y u) =
        ∑ u : V, ∑ v : V, W u v * (x v * y u) := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hSymm v u]
    have hAdd : 2 * ∑ u : V, x u * (deg W u * markovStep W y u) =
        ∑ u : V, ∑ v : V, W u v * (x u * y v + x v * y u) := by
      calc
        2 * ∑ u : V, x u * (deg W u * markovStep W y u)
            = (∑ u : V, ∑ v : V, W u v * (x u * y v)) +
                (∑ u : V, ∑ v : V, W u v * (x v * y u)) := by linarith [h1, h2]
        _ = ∑ u : V, ∑ v : V, W u v * (x u * y v + x v * y u) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  rw [hRHS, hDiag, hCross]
  unfold lazyBilinear
  have hSumComb :
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u * y u + x v * y v)) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u * y v + x v * y u)) =
        (1 / 4 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u + x v) * (y u + y v) := by
    have hJoin :
        (∑ u : V, ∑ v : V, W u v * (x u * y u + x v * y v)) +
          (∑ u : V, ∑ v : V, W u v * (x u * y v + x v * y u)) =
          ∑ u : V, ∑ v : V, W u v * (x u + x v) * (y u + y v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  exact hSumComb.symm

theorem lazyBilinear_self_eq {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (x : V → ℝ) :
    lazyBilinear W x x = volNormSq W x - (1 / 2 : ℝ) * dirichletEnergy W x := by
  unfold lazyBilinear dirichletEnergy
  have hVol : volNormSq W x = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * ((x u) ^ 2 + (x v) ^ 2) := by
    have h1 : volNormSq W x = ∑ u : V, ∑ v : V, W u v * (x u) ^ 2 := by
      unfold volNormSq deg
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
    have h2 : volNormSq W x = ∑ u : V, ∑ v : V, W u v * (x v) ^ 2 := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hSymm v u]
    have hAdd : 2 * volNormSq W x = ∑ u : V, ∑ v : V, W u v * ((x u) ^ 2 + (x v) ^ 2) := by
      calc
        2 * volNormSq W x = (∑ u : V, ∑ v : V, W u v * (x u) ^ 2) +
            (∑ u : V, ∑ v : V, W u v * (x v) ^ 2) := by linarith [h1, h2]
        _ = ∑ u : V, ∑ v : V, W u v * ((x u) ^ 2 + (x v) ^ 2) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  rw [hVol]
  have hId :
      ∑ u : V, ∑ v : V, W u v * (x u + x v) * (x u + x v) =
        2 * (∑ u : V, ∑ v : V, W u v * ((x u) ^ 2 + (x v) ^ 2)) -
          ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hId]
  ring

theorem lazyBilinear_nonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (x : V → ℝ) :
    0 ≤ lazyBilinear W x x := by
  unfold lazyBilinear
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_)
  have hSq : W u v * (x u + x v) * (x u + x v) = W u v * (x u + x v) ^ 2 := by ring
  rw [hSq]
  exact mul_nonneg (hNonneg u v) (sq_nonneg _)

theorem lazyBilinear_sq_le {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (x y : V → ℝ) :
    (lazyBilinear W x y) ^ 2 ≤ lazyBilinear W x x * lazyBilinear W y y := by
  let A : V × V → ℝ := fun p => (1 / 2 : ℝ) * Real.sqrt (W p.1 p.2) * (x p.1 + x p.2)
  let B : V × V → ℝ := fun p => (1 / 2 : ℝ) * Real.sqrt (W p.1 p.2) * (y p.1 + y p.2)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) A B
  have hXY : ∑ p : V × V, A p * B p = lazyBilinear W x y := by
    rw [Fintype.sum_prod_type]
    unfold lazyBilinear
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [A, B]
    have hSq : Real.sqrt (W u v) * Real.sqrt (W u v) = W u v := Real.mul_self_sqrt (hNonneg u v)
    calc
      ((1 / 2 : ℝ) * Real.sqrt (W u v) * (x u + x v)) *
          ((1 / 2 : ℝ) * Real.sqrt (W u v) * (y u + y v))
          = (1 / 4 : ℝ) * ((Real.sqrt (W u v) * Real.sqrt (W u v)) * (x u + x v) * (y u + y v)) := by
            ring
      _ = (1 / 4 : ℝ) * (W u v * (x u + x v) * (y u + y v)) := by rw [hSq]
  have hXX : ∑ p : V × V, (A p) ^ 2 = lazyBilinear W x x := by
    rw [Fintype.sum_prod_type]
    unfold lazyBilinear
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [A]
    have hSq : Real.sqrt (W u v) * Real.sqrt (W u v) = W u v := Real.mul_self_sqrt (hNonneg u v)
    calc
      ((1 / 2 : ℝ) * Real.sqrt (W u v) * (x u + x v)) ^ 2
          = (1 / 4 : ℝ) * ((Real.sqrt (W u v) * Real.sqrt (W u v)) * (x u + x v) * (x u + x v)) := by
            ring
      _ = (1 / 4 : ℝ) * (W u v * (x u + x v) * (x u + x v)) := by rw [hSq]
  have hYY : ∑ p : V × V, (B p) ^ 2 = lazyBilinear W y y := by
    rw [Fintype.sum_prod_type]
    unfold lazyBilinear
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [B]
    have hSq : Real.sqrt (W u v) * Real.sqrt (W u v) = W u v := Real.mul_self_sqrt (hNonneg u v)
    calc
      ((1 / 2 : ℝ) * Real.sqrt (W u v) * (y u + y v)) ^ 2
          = (1 / 4 : ℝ) * ((Real.sqrt (W u v) * Real.sqrt (W u v)) * (y u + y v) * (y u + y v)) := by
            ring
      _ = (1 / 4 : ℝ) * (W u v * (y u + y v) * (y u + y v)) := by rw [hSq]
  rw [hXY, hXX, hYY] at hCS
  exact hCS

theorem markovStep_orthogonal {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) :
    ∑ u : V, deg W u * markovStep W f u = 0 := by
  calc
    ∑ u : V, deg W u * markovStep W f u
        = ∑ u : V, ∑ v : V, W u v * f v :=
          Finset.sum_congr rfl fun u _ => deg_mul_markovStep hNonneg f u
    _ = ∑ v : V, ∑ u : V, W v u * f v := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [hSymm u v]
    _ = ∑ v : V, deg W v * f v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          unfold deg
          rw [Finset.sum_mul]
    _ = 0 := hOrth

theorem lazyStep_orthogonal {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) :
    ∑ u : V, deg W u * lazyStep W f u = 0 := by
  unfold lazyStep
  have hDist : ∀ u : V, deg W u * ((1 / 2 : ℝ) * f u + (1 / 2 : ℝ) * markovStep W f u) =
      (1 / 2 : ℝ) * (deg W u * f u) + (1 / 2 : ℝ) * (deg W u * markovStep W f u) :=
    fun u => by ring
  simp_rw [hDist, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hOrth, markovStep_orthogonal hSymm hNonneg hOrth]
  ring

theorem lazyIter_orthogonal {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) (t : ℕ) :
    ∑ u : V, deg W u * lazyIter W t f u = 0 := by
  induction t with
  | zero => exact hOrth
  | succ k ih => exact lazyStep_orthogonal hSymm hNonneg ih

/-- **One-Step Lazy Markov Variance Contraction (`lazyStep_volNormSq_contraction`):**
Under spectral gap bound `∀ g, (∑ u, deg W u * g u = 0) → lam₂ * volNormSq W g ≤ dirichletEnergy W g`,
every `vol`-mean-zero `f` satisfies `volNormSq W (lazyStep W f) ≤ (1 - lam₂ / 2) ^ 2 * volNormSq W f`. -/
theorem lazyStep_volNormSq_contraction {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {lam₂ : ℝ} (hGap : ∀ g : V → ℝ, (∑ u : V, deg W u * g u = 0) →
      lam₂ * volNormSq W g ≤ dirichletEnergy W g)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) :
    volNormSq W (lazyStep W f) ≤ (1 - lam₂ / 2) ^ 2 * volNormSq W f := by
  by_cases hZero : volNormSq W (lazyStep W f) = 0
  · rw [hZero]
    exact mul_nonneg (sq_nonneg _) (volNormSq_nonneg hNonneg f)
  · have hPos : 0 < volNormSq W (lazyStep W f) :=
      lt_of_le_of_ne (volNormSq_nonneg hNonneg _) (Ne.symm hZero)
    have hOrthStep : ∑ u : V, deg W u * lazyStep W f u = 0 :=
      lazyStep_orthogonal hSymm hNonneg hOrth
    have hBound : ∀ g : V → ℝ, (∑ u : V, deg W u * g u = 0) →
        lazyBilinear W g g ≤ (1 - lam₂ / 2) * volNormSq W g := by
      intro g hg
      rw [lazyBilinear_self_eq hSymm g]
      linarith [hGap g hg]
    have hB1 : lazyBilinear W f f ≤ (1 - lam₂ / 2) * volNormSq W f := hBound f hOrth
    have hB2 : lazyBilinear W (lazyStep W f) (lazyStep W f) ≤
        (1 - lam₂ / 2) * volNormSq W (lazyStep W f) := hBound (lazyStep W f) hOrthStep
    have hOneMinus : 0 ≤ 1 - lam₂ / 2 := by
      have hPosB : 0 ≤ lazyBilinear W (lazyStep W f) (lazyStep W f) :=
        lazyBilinear_nonneg hNonneg _
      by_contra hNeg
      have hLt : 1 - lam₂ / 2 < 0 := lt_of_not_ge hNeg
      have hProdNeg : (1 - lam₂ / 2) * volNormSq W (lazyStep W f) < 0 :=
        mul_neg_of_neg_of_pos hLt hPos
      linarith
    have hCS := lazyBilinear_sq_le hNonneg (lazyStep W f) f
    have hId : lazyBilinear W (lazyStep W f) f = volNormSq W (lazyStep W f) := by
      rw [lazyBilinear_eq_volInner_lazyStep hSymm hNonneg, volInner_self_eq_volNormSq]
    rw [hId] at hCS
    have hProd : (volNormSq W (lazyStep W f)) ^ 2 ≤
        ((1 - lam₂ / 2) * volNormSq W (lazyStep W f)) * ((1 - lam₂ / 2) * volNormSq W f) :=
      le_trans hCS (mul_le_mul hB2 hB1 (lazyBilinear_nonneg hNonneg f)
        (mul_nonneg hOneMinus hPos.le))
    have hLhsEq : (volNormSq W (lazyStep W f)) ^ 2 =
        volNormSq W (lazyStep W f) * volNormSq W (lazyStep W f) := by ring
    have hRhsEq : ((1 - lam₂ / 2) * volNormSq W (lazyStep W f)) * ((1 - lam₂ / 2) * volNormSq W f) =
        ((1 - lam₂ / 2) ^ 2 * volNormSq W f) * volNormSq W (lazyStep W f) := by ring
    have hFact : volNormSq W (lazyStep W f) * volNormSq W (lazyStep W f) ≤
        ((1 - lam₂ / 2) ^ 2 * volNormSq W f) * volNormSq W (lazyStep W f) := by
      linarith [hProd, hLhsEq, hRhsEq]
    exact le_of_mul_le_mul_right hFact hPos

/-- **`t`-Step Lazy Markov Exponential Variance Decay (`lazyIter_volNormSq_decay`):**
`volNormSq W (lazyIter W t f) ≤ (1 - lam₂ / 2) ^ (2 * t) * volNormSq W f`. -/
theorem lazyIter_volNormSq_decay {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {lam₂ : ℝ} (hGap : ∀ g : V → ℝ, (∑ u : V, deg W u * g u = 0) →
      lam₂ * volNormSq W g ≤ dirichletEnergy W g)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) (t : ℕ) :
    volNormSq W (lazyIter W t f) ≤ (1 - lam₂ / 2) ^ (2 * t) * volNormSq W f := by
  induction t with
  | zero => simp [lazyIter]
  | succ k ih =>
    have hOrthK : ∑ u : V, deg W u * lazyIter W k f u = 0 :=
      lazyIter_orthogonal hSymm hNonneg hOrth k
    have hStep := lazyStep_volNormSq_contraction hSymm hNonneg hGap hOrthK
    have hMul : (1 - lam₂ / 2) ^ 2 * volNormSq W (lazyIter W k f) ≤
        (1 - lam₂ / 2) ^ 2 * ((1 - lam₂ / 2) ^ (2 * k) * volNormSq W f) :=
      mul_le_mul_of_nonneg_left ih (sq_nonneg _)
    have hPow : (1 - lam₂ / 2) ^ 2 * ((1 - lam₂ / 2) ^ (2 * k) * volNormSq W f) =
        (1 - lam₂ / 2) ^ (2 * (k + 1)) * volNormSq W f := by
      have hMulPow : (1 - lam₂ / 2) ^ 2 * (1 - lam₂ / 2) ^ (2 * k) =
          (1 - lam₂ / 2) ^ (2 + 2 * k) := (pow_add _ 2 (2 * k)).symm
      have hExp : 2 + 2 * k = 2 * (k + 1) := by omega
      rw [← mul_assoc, hMulPow, hExp]
    calc
      volNormSq W (lazyIter W (k + 1) f)
          = volNormSq W (lazyStep W (lazyIter W k f)) := rfl
      _ ≤ (1 - lam₂ / 2) ^ 2 * volNormSq W (lazyIter W k f) := hStep
      _ ≤ (1 - lam₂ / 2) ^ 2 * ((1 - lam₂ / 2) ^ (2 * k) * volNormSq W f) := hMul
      _ = (1 - lam₂ / 2) ^ (2 * (k + 1)) * volNormSq W f := hPow

/-- **Cheeger-Driven Exponential Mixing (`lazyIter_cheeger_exponential_mixing`):**
Combining `cheeger_lower_bound` with `lazyIter_volNormSq_decay`, every `vol`-mean-zero `f` decays
at rate `(1 - cheegerConstant W ^ 2 / 4) ^ (2 * t)`, converging to `0` whenever `0 < cheegerConstant W`. -/
theorem lazyIter_cheeger_exponential_mixing {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (hCheegerPos : 0 < cheegerConstant W)
    {f : V → ℝ} (hOrth : ∑ u : V, deg W u * f u = 0) :
    (∀ t : ℕ, volNormSq W (lazyIter W t f) ≤
        (1 - cheegerConstant W ^ 2 / 4) ^ (2 * t) * volNormSq W f) ∧
      Filter.Tendsto (fun t => volNormSq W (lazyIter W t f)) Filter.atTop (nhds 0) := by
  have hGap : ∀ g : V → ℝ, (∑ u : V, deg W u * g u = 0) →
      ((1 / 2 : ℝ) * cheegerConstant W ^ 2) * volNormSq W g ≤ dirichletEnergy W g := by
    intro g hg
    by_cases hG0 : volNormSq W g = 0
    · rw [hG0, mul_zero]
      exact dirichletEnergy_nonneg hNonneg g
    · have hGPos : 0 < volNormSq W g :=
        lt_of_le_of_ne (volNormSq_nonneg hNonneg g) (Ne.symm hG0)
      have hLow := cheeger_lower_bound hSymm hNonneg hg hGPos
      unfold rayleighQuotient at hLow
      exact (le_div_iff₀ hGPos).mp hLow
  have hDecay : ∀ t : ℕ, volNormSq W (lazyIter W t f) ≤
      (1 - cheegerConstant W ^ 2 / 4) ^ (2 * t) * volNormSq W f := by
    intro t
    have h := lazyIter_volNormSq_decay hSymm hNonneg hGap hOrth t
    have hEq : (1 : ℝ) - ((1 / 2 : ℝ) * cheegerConstant W ^ 2) / 2 =
        1 - cheegerConstant W ^ 2 / 4 := by ring
    rwa [hEq] at h
  have hCheegerLe1 : cheegerConstant W ≤ 1 := cheegerConstant_le_one hNonneg
  let r : ℝ := 1 - cheegerConstant W ^ 2 / 4
  have hr0 : 0 ≤ r := by dsimp [r]; nlinarith
  have hr1 : r < 1 := by dsimp [r]; nlinarith [sq_pos_of_pos hCheegerPos]
  have hrSq0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hrSq1 : r ^ 2 < 1 := by nlinarith
  have hLimBase : Filter.Tendsto (fun t : ℕ => (r ^ 2) ^ t * volNormSq W f) Filter.atTop (nhds 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hrSq0 hrSq1).mul_const (volNormSq W f)
  have hLim : Filter.Tendsto (fun t : ℕ => r ^ (2 * t) * volNormSq W f) Filter.atTop (nhds 0) := by
    refine hLimBase.congr fun t => ?_
    rw [pow_mul]
  have hTend : Filter.Tendsto (fun t => volNormSq W (lazyIter W t f)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun t => volNormSq_nonneg hNonneg _) hDecay
  exact ⟨hDecay, hTend⟩

theorem obsB_lazyStep_sub_obsB {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (B : Finset V) (x : V → ℝ) :
    obsB W B (lazyStep W x) - obsB W B x =
      (1 / 2 : ℝ) * (obsB W B (markovStep W x) - obsB W B x) := by
  unfold obsB lazyStep
  have hSplit :
      ∑ u ∈ B, deg W u * ((1 / 2 : ℝ) * x u + (1 / 2 : ℝ) * markovStep W x u) =
        (1 / 2 : ℝ) * (∑ u ∈ B, deg W u * x u) +
          (1 / 2 : ℝ) * (∑ u ∈ B, deg W u * markovStep W x u) := by
    have hTerm : ∀ u : V, deg W u * ((1 / 2 : ℝ) * x u + (1 / 2 : ℝ) * markovStep W x u) =
        (1 / 2 : ℝ) * (deg W u * x u) + (1 / 2 : ℝ) * (deg W u * markovStep W x u) :=
      fun u => by ring
    simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hSplit]
  ring

theorem lazyStep_bounds_unit {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) {x : V → ℝ} (hx : ∀ u, 0 ≤ x u ∧ x u ≤ 1) (u : V) :
    0 ≤ lazyStep W x u ∧ lazyStep W x u ≤ 1 := by
  unfold lazyStep markovStep
  by_cases hDeg : deg W u = 0
  · simp only [hDeg, ↓reduceIte, mul_zero, add_zero]
    exact ⟨mul_nonneg (by norm_num) (hx u).1, by linarith [(hx u).2]⟩
  · simp only [hDeg, ↓reduceIte]
    have hDegPos : 0 < deg W u := lt_of_le_of_ne (deg_nonneg hNonneg u) (Ne.symm hDeg)
    have hM0 : 0 ≤ (∑ v : V, W u v * x v) / deg W u :=
      div_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (hNonneg u v) (hx v).1) hDegPos.le
    have hM1 : (∑ v : V, W u v * x v) / deg W u ≤ 1 := by
      refine (div_le_one hDegPos).mpr ?_
      unfold deg
      exact Finset.sum_le_sum fun v _ => by
        calc
          W u v * x v ≤ W u v * 1 := mul_le_mul_of_nonneg_left (hx v).2 (hNonneg u v)
          _ = W u v := mul_one _
    exact ⟨by linarith [(hx u).1], by linarith [(hx u).2]⟩

theorem lazyIter_indSet_bounds_unit {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) (t : ℕ) (u : V) :
    0 ≤ lazyIter W t (indSet B) u ∧ lazyIter W t (indSet B) u ≤ 1 := by
  induction t generalizing u with
  | zero =>
    unfold lazyIter indSet
    split_ifs <;> norm_num
  | succ k ih =>
    exact lazyStep_bounds_unit hNonneg ih u

/-- **Slow Multi-Step Trapping (`lazyIter_indSet_obsB_lower`):**
Under small conductance `conductance W B`, `obsB W B (lazyIter W t (indSet B))` decays by at most
`(t : ℝ) * (conductance W B / 2)`, trapping indicator mass inside `B` for `Ω(1 / conductance W B)` steps. -/
theorem lazyIter_indSet_obsB_lower {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVolB : 0 < vol W B) (t : ℕ) :
    1 - (t : ℝ) * (conductance W B / 2) ≤ obsB W B (lazyIter W t (indSet B)) := by
  induction t with
  | zero =>
    simp [lazyIter, obsB_indSet_eq_one hVolB]
  | succ k ih =>
    have hUnit := lazyIter_indSet_bounds_unit hNonneg B k
    have hOsc : ∀ u v : V, |lazyIter W k (indSet B) v - lazyIter W k (indSet B) u| ≤ 1 := by
      intro u v
      have hu := hUnit u
      have hv := hUnit v
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hDrift := obsB_markovStep_drift_le hSymm hNonneg B (lazyIter W k (indSet B))
      (le_refl (conductance W B)) (by norm_num) hOsc
    have hStepEq := obsB_lazyStep_sub_obsB B (lazyIter W k (indSet B))
    have hStepBound : |obsB W B (lazyIter W (k + 1) (indSet B)) -
        obsB W B (lazyIter W k (indSet B))| ≤ conductance W B / 2 := by
      change |obsB W B (lazyStep W (lazyIter W k (indSet B))) -
        obsB W B (lazyIter W k (indSet B))| ≤ conductance W B / 2
      rw [hStepEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    have hLow : obsB W B (lazyIter W k (indSet B)) - conductance W B / 2 ≤
        obsB W B (lazyIter W (k + 1) (indSet B)) := by
      linarith [(abs_le.mp hStepBound).1]
    push_cast
    linarith

theorem markovStep_const {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hDegPos : ∀ u : V, 0 < deg W u) (c : ℝ) (u : V) :
    markovStep W (fun _ => c) u = c := by
  unfold markovStep
  have hNe : deg W u ≠ 0 := (hDegPos u).ne'
  simp only [hNe, ↓reduceIte]
  have hSum : ∑ v : V, W u v * c = deg W u * c := by
    unfold deg
    rw [Finset.sum_mul]
  rw [hSum]
  exact mul_div_cancel_left₀ c hNe

theorem lazyStep_sub_const {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hDegPos : ∀ u : V, 0 < deg W u) (x : V → ℝ) (c : ℝ) (u : V) :
    lazyStep W (fun v => x v - c) u = lazyStep W x u - c := by
  unfold lazyStep markovStep
  have hNe : deg W u ≠ 0 := (hDegPos u).ne'
  simp only [hNe, ↓reduceIte]
  have hSub : ∑ v : V, W u v * (x v - c) = (∑ v : V, W u v * x v) - deg W u * c := by
    have hTerm : ∀ v : V, W u v * (x v - c) = W u v * x v - W u v * c := fun v => by ring
    simp_rw [hTerm, Finset.sum_sub_distrib]
    unfold deg
    rw [Finset.sum_mul]
  rw [hSub, sub_div, mul_div_cancel_left₀ c hNe]
  ring

theorem lazyIter_sub_const {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hDegPos : ∀ u : V, 0 < deg W u) (x : V → ℝ) (c : ℝ) (t : ℕ) (u : V) :
    lazyIter W t (fun v => x v - c) u = lazyIter W t x u - c := by
  induction t generalizing u with
  | zero => rfl
  | succ k ih =>
    have hEq : lazyIter W k (fun v => x v - c) = fun v => lazyIter W k x v - c := funext ih
    change lazyStep W (lazyIter W k (fun v => x v - c)) u =
      lazyStep W (lazyIter W k x) u - c
    rw [hEq]
    exact lazyStep_sub_const hDegPos (lazyIter W k x) c u

theorem obsB_sub_const {V : Type*} [Fintype V] {W : V → V → ℝ}
    {B : Finset V} (hVolB : 0 < vol W B) (x : V → ℝ) (c : ℝ) :
    obsB W B (fun u => x u - c) = obsB W B x - c := by
  unfold obsB
  have hSub : ∑ u ∈ B, deg W u * (x u - c) = (∑ u ∈ B, deg W u * x u) - vol W B * c := by
    have hTerm : ∀ u : V, deg W u * (x u - c) = deg W u * x u - deg W u * c := fun u => by ring
    simp_rw [hTerm, Finset.sum_sub_distrib]
    unfold vol
    rw [Finset.sum_mul]
  rw [hSub, sub_div, mul_div_cancel_left₀ c hVolB.ne']

theorem vol_mul_obsB_sq_le_volNormSq {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) (y : V → ℝ) :
    vol W B * (obsB W B y) ^ 2 ≤ volNormSq W y := by
  by_cases hVol0 : vol W B = 0
  · rw [hVol0, zero_mul]
    exact volNormSq_nonneg hNonneg y
  · have hVolPos : 0 < vol W B := lt_of_le_of_ne (vol_nonneg hNonneg B) (Ne.symm hVol0)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq B
      (fun u => Real.sqrt (deg W u)) (fun u => Real.sqrt (deg W u) * y u)
    have hLHS : ∑ u ∈ B, Real.sqrt (deg W u) * (Real.sqrt (deg W u) * y u) =
        ∑ u ∈ B, deg W u * y u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      calc
        Real.sqrt (deg W u) * (Real.sqrt (deg W u) * y u)
            = (Real.sqrt (deg W u) * Real.sqrt (deg W u)) * y u := by ring
        _ = deg W u * y u := by rw [Real.mul_self_sqrt (deg_nonneg hNonneg u)]
    have hR1 : ∑ u ∈ B, (Real.sqrt (deg W u)) ^ 2 = vol W B := by
      unfold vol
      refine Finset.sum_congr rfl fun u _ => Real.sq_sqrt (deg_nonneg hNonneg u)
    have hR2 : ∑ u ∈ B, (Real.sqrt (deg W u) * y u) ^ 2 = ∑ u ∈ B, deg W u * (y u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_pow, Real.sq_sqrt (deg_nonneg hNonneg u)]
    rw [hLHS, hR1, hR2] at hCS
    have hBLe : ∑ u ∈ B, deg W u * (y u) ^ 2 ≤ volNormSq W y := by
      unfold volNormSq
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        fun u _ _ => mul_nonneg (deg_nonneg hNonneg u) (sq_nonneg _)
    unfold obsB
    rw [div_pow]
    have hMul : vol W B * ((∑ u ∈ B, deg W u * y u) ^ 2 / (vol W B) ^ 2) =
        (∑ u ∈ B, deg W u * y u) ^ 2 / vol W B := by
      field_simp [hVol0]
    rw [hMul, div_le_iff₀ hVolPos]
    exact le_trans hCS (mul_le_mul_of_nonneg_left hBLe hVolPos.le)

/-- **Multi-Step `L²` Trapping under Low Conductance (`lazyIter_centered_trapping_volNormSq`):**
For the `vol`-mean-zero centered indicator `f₀ u = indSet B u - vol W B / vol W univ`, whenever
`(t : ℝ) * conductance W B ≤ vol W Bᶜ / vol W univ`, the lazy Markov chain retains macroscopic `L²`
variance `vol W B * (vol W Bᶜ / (2 * vol W univ)) ^ 2 ≤ volNormSq W (lazyIter W t f₀)`. -/
theorem lazyIter_centered_trapping_volNormSq {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (hDegPos : ∀ u : V, 0 < deg W u)
    {B : Finset V} (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) (t : ℕ)
    (hTime : (t : ℝ) * conductance W B ≤ vol W Bᶜ / vol W Finset.univ) :
    let c := vol W B / vol W Finset.univ
    let f₀ : V → ℝ := fun u => indSet B u - c
    (∑ u : V, deg W u * f₀ u = 0) ∧
      vol W B * (vol W Bᶜ / (2 * vol W Finset.univ)) ^ 2 ≤ volNormSq W (lazyIter W t f₀) := by
  intro c f₀
  have hTotPos : 0 < vol W Finset.univ := by linarith [vol_add_compl W B]
  have hOrth : ∑ u : V, deg W u * f₀ u = 0 := by
    have hTerm : ∀ u : V, deg W u * f₀ u = deg W u * indSet B u - deg W u * c :=
      fun u => by dsimp [f₀]; ring
    simp_rw [hTerm, Finset.sum_sub_distrib]
    have h1 : ∑ u : V, deg W u * indSet B u = vol W B := by
      rw [← Finset.sum_add_sum_compl B]
      have hA : ∑ u ∈ B, deg W u * indSet B u = vol W B := by
        unfold vol
        exact Finset.sum_congr rfl fun u hu => by simp [indSet, hu]
      have hB : ∑ u ∈ Bᶜ, deg W u * indSet B u = 0 :=
        Finset.sum_eq_zero fun u hu => by
          have huNot : u ∉ B := Finset.mem_compl.mp hu
          simp [indSet, huNot]
      rw [hA, hB, add_zero]
    have h2 : ∑ u : V, deg W u * c = vol W Finset.univ * c := by
      unfold vol
      rw [Finset.sum_mul]
    rw [h1, h2]
    dsimp [c]
    field_simp [hTotPos.ne']
  have hObsLow : vol W Bᶜ / (2 * vol W Finset.univ) ≤ obsB W B (lazyIter W t f₀) := by
    have hIterEq : lazyIter W t f₀ = fun u => lazyIter W t (indSet B) u - c :=
      funext (lazyIter_sub_const hDegPos (indSet B) c t)
    rw [hIterEq, obsB_sub_const hVolB]
    have hIndLow := lazyIter_indSet_obsB_lower hSymm hNonneg hVolB t
    have hOneMinus : 1 - c = vol W Bᶜ / vol W Finset.univ := by
      dsimp [c]
      have hAdd := vol_add_compl W B
      field_simp [hTotPos.ne'] <;> linarith
    have hDiv2 : vol W Bᶜ / (2 * vol W Finset.univ) = (vol W Bᶜ / vol W Finset.univ) / 2 := by ring
    have hHalf : (t : ℝ) * (conductance W B / 2) ≤ vol W Bᶜ / (2 * vol W Finset.univ) := by
      have hEq1 : (t : ℝ) * (conductance W B / 2) = ((t : ℝ) * conductance W B) / 2 := by ring
      linarith [hTime, hDiv2, hEq1]
    linarith
  have hObsNonneg : 0 ≤ vol W Bᶜ / (2 * vol W Finset.univ) :=
    div_nonneg hVolC.le (by linarith)
  have hSqLe : (vol W Bᶜ / (2 * vol W Finset.univ)) ^ 2 ≤ (obsB W B (lazyIter W t f₀)) ^ 2 :=
    pow_le_pow_left₀ hObsNonneg hObsLow 2
  have hVar := vol_mul_obsB_sq_le_volNormSq hNonneg B (lazyIter W t f₀)
  refine ⟨hOrth, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left hSqLe hVolB.le) hVar

end LazyMarkovContraction

/-! ## Section 3: Endogenous Hebbian Plasticity Symmetry-Breaking vs. Thermal Homogenization -/

section PlasticityBifurcation

/-- Multiplicative Hebbian plasticity operator `W ↦ Φ(W)` reinforcing co-active pairs inside `B` or
`Bᶜ` by `κ` and scaling cross-cut couplings by `τ`. -/
def plasticityStep {V : Type*} [DecidableEq V] (B : Finset V) (κ τ : ℝ)
    (W : V → V → ℝ) (u v : V) : ℝ :=
  if (u ∈ B ↔ v ∈ B) then κ * W u v else τ * W u v

/-- `t`-step iteration of `plasticityStep B κ τ`. -/
def plasticityIter {V : Type*} [DecidableEq V] (B : Finset V) (κ τ : ℝ)
    (W₀ : V → V → ℝ) : ℕ → (V → V → ℝ)
  | 0 => W₀
  | t + 1 => plasticityStep B κ τ (plasticityIter B κ τ W₀ t)

/-- Intra-block coupling sum `∑ u ∈ B, ∑ v ∈ B, W u v`. -/
def intraVol {V : Type*} (W : V → V → ℝ) (B : Finset V) : ℝ :=
  ∑ u ∈ B, ∑ v ∈ B, W u v

theorem vol_eq_intraVol_add_cutFlux {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) :
    vol W B = intraVol W B + cutFlux W B := by
  unfold vol deg intraVol cutFlux
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (Finset.sum_add_sum_compl B (W u)).symm

theorem plasticityStep_symm {V : Type*} [DecidableEq V] (B : Finset V) (κ τ : ℝ)
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) :
    ∀ u v, plasticityStep B κ τ W u v = plasticityStep B κ τ W v u := by
  intro u v
  unfold plasticityStep
  simp only [iff_comm, hSymm u v]

theorem plasticityStep_nonneg {V : Type*} [DecidableEq V] (B : Finset V) {κ τ : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) {W : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W u v) :
    ∀ u v, 0 ≤ plasticityStep B κ τ W u v := by
  intro u v
  unfold plasticityStep
  split_ifs
  · exact mul_nonneg hκ (hNonneg u v)
  · exact mul_nonneg hτ (hNonneg u v)

theorem plasticityStep_permute {V : Type*} [DecidableEq V] (π : Equiv.Perm V)
    (B : Finset V) (κ τ : ℝ) (W : V → V → ℝ) :
    permuteKernel π (plasticityStep B κ τ W) =
      plasticityStep (B.map π.toEmbedding) κ τ (permuteKernel π W) := by
  funext u v
  unfold permuteKernel plasticityStep
  have hIff : (u ∈ B.map π.toEmbedding ↔ v ∈ B.map π.toEmbedding) ↔
      (π.symm u ∈ B ↔ π.symm v ∈ B) := by
    have hMem : ∀ z : V, z ∈ B.map π.toEmbedding ↔ π.symm z ∈ B := fun z => by
      simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hz
        exact ⟨π.symm z, hz, by simp⟩
    rw [hMem u, hMem v]
  by_cases h : (π.symm u ∈ B ↔ π.symm v ∈ B)
  · have h' : (u ∈ B.map π.toEmbedding ↔ v ∈ B.map π.toEmbedding) := hIff.mpr h
    simp [h, h']
  · have h' : ¬ (u ∈ B.map π.toEmbedding ↔ v ∈ B.map π.toEmbedding) := fun hp => h (hIff.mp hp)
    simp [h, h']

theorem plasticityIter_closed_form {V : Type*} [DecidableEq V] (B : Finset V) (κ τ : ℝ)
    (W₀ : V → V → ℝ) (t : ℕ) (u v : V) :
    plasticityIter B κ τ W₀ t u v =
      if (u ∈ B ↔ v ∈ B) then κ ^ t * W₀ u v else τ ^ t * W₀ u v := by
  induction t with
  | zero =>
    unfold plasticityIter
    split_ifs <;> ring
  | succ k ih =>
    unfold plasticityIter plasticityStep
    rw [ih]
    split_ifs <;> ring

theorem plasticityIter_symm {V : Type*} [DecidableEq V] (B : Finset V) (κ τ : ℝ)
    {W₀ : V → V → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (t : ℕ) :
    ∀ u v, plasticityIter B κ τ W₀ t u v = plasticityIter B κ τ W₀ t v u := by
  induction t with
  | zero => exact hSymm
  | succ k ih => exact plasticityStep_symm B κ τ ih

theorem plasticityIter_nonneg {V : Type*} [DecidableEq V] (B : Finset V) {κ τ : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v) (t : ℕ) :
    ∀ u v, 0 ≤ plasticityIter B κ τ W₀ t u v := by
  induction t with
  | zero => exact hNonneg
  | succ k ih => exact plasticityStep_nonneg B hκ hτ ih

theorem cutFlux_plasticityIter {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (κ τ : ℝ) (W₀ : V → V → ℝ) (t : ℕ) :
    cutFlux (plasticityIter B κ τ W₀ t) B = τ ^ t * cutFlux W₀ B := by
  unfold cutFlux
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvNot : v ∉ B := Finset.mem_compl.mp hv
  rw [plasticityIter_closed_form]
  simp [hu, hvNot]

theorem intraVol_plasticityIter {V : Type*} [DecidableEq V]
    (B : Finset V) (κ τ : ℝ) (W₀ : V → V → ℝ) (t : ℕ) :
    intraVol (plasticityIter B κ τ W₀ t) B = κ ^ t * intraVol W₀ B := by
  unfold intraVol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [plasticityIter_closed_form]
  simp [hu, hv]

theorem vol_plasticityIter {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (κ τ : ℝ) (W₀ : V → V → ℝ) (t : ℕ) :
    vol (plasticityIter B κ τ W₀ t) B = κ ^ t * intraVol W₀ B + τ ^ t * cutFlux W₀ B := by
  rw [vol_eq_intraVol_add_cutFlux, intraVol_plasticityIter, cutFlux_plasticityIter]

theorem conductance_plasticityIter_le {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset V} {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ)
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v) (hIntra : 0 < intraVol W₀ B) (t : ℕ) :
    conductance (plasticityIter B κ τ W₀ t) B ≤ (cutFlux W₀ B / intraVol W₀ B) * (τ / κ) ^ t := by
  unfold conductance
  rw [cutFlux_plasticityIter, vol_plasticityIter]
  have hPowK : 0 < κ ^ t := pow_pos hκ t
  have hTerm1 : 0 < κ ^ t * intraVol W₀ B := mul_pos hPowK hIntra
  have hTerm2 : 0 ≤ τ ^ t * cutFlux W₀ B :=
    mul_nonneg (pow_nonneg hτ t) (cutFlux_nonneg hNonneg B)
  have hDenom : κ ^ t * intraVol W₀ B ≤ κ ^ t * intraVol W₀ B + τ ^ t * cutFlux W₀ B := by
    linarith
  have hNumNonneg : 0 ≤ τ ^ t * cutFlux W₀ B := hTerm2
  have hDivLe :
      (τ ^ t * cutFlux W₀ B) / (κ ^ t * intraVol W₀ B + τ ^ t * cutFlux W₀ B) ≤
        (τ ^ t * cutFlux W₀ B) / (κ ^ t * intraVol W₀ B) :=
    div_le_div_of_nonneg_left hNumNonneg hTerm1 hDenom
  have hEq :
      (τ ^ t * cutFlux W₀ B) / (κ ^ t * intraVol W₀ B) =
        (cutFlux W₀ B / intraVol W₀ B) * (τ / κ) ^ t := by
    rw [div_pow]
    field_simp [hPowK.ne', hIntra.ne']
  linarith

/-- **Subcritical Plasticity Symmetry-Breaking Bifurcation (`subcritical_plasticity_symmetry_breaking`):**
Starting from a completely permutation-symmetric kernel `W₀` (`∀ π, permuteKernel π W₀ = W₀`),
whenever `0 ≤ τ < κ` with `0 < intraVol W₀ B` and `0 < intraVol W₀ Bᶜ`, iterated plasticity update
drives `conductance (W_t) B → 0`, `conductance (W_t) Bᶜ → 0`, and the centered-mode Rayleigh
quotient to `0` at exponential rate `(τ / κ) ^ t`, spontaneously breaking symmetry into an emergent
low-leakage blanket. -/
theorem subcritical_plasticity_symmetry_breaking {V : Type*} [Fintype V] [DecidableEq V]
    {W₀ : V → V → ℝ} (hPermSymm : ∀ π : Equiv.Perm V, permuteKernel π W₀ = W₀)
    (hSymm : ∀ u v, W₀ u v = W₀ v u) (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {B : Finset V} (hIntraB : 0 < intraVol W₀ B) (hIntraC : 0 < intraVol W₀ Bᶜ)
    {κ τ : ℝ} (hτ0 : 0 ≤ τ) (hSub : τ < κ) :
    (∀ π : Equiv.Perm V, permuteKernel π W₀ = W₀) ∧
    Filter.Tendsto (fun t => conductance (plasticityIter B κ τ W₀ t) B) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => conductance (plasticityIter B κ τ W₀ t) Bᶜ) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => rayleighQuotient (plasticityIter B κ τ W₀ t)
      (centeredMode (plasticityIter B κ τ W₀ t) B)) Filter.atTop (nhds 0) ∧
    (∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ t ≥ T,
      conductance (plasticityIter B κ τ W₀ t) B ≤ η ∧
        rayleighQuotient (plasticityIter B κ τ W₀ t)
          (centeredMode (plasticityIter B κ τ W₀ t) B) ≤ 2 * η) := by
  have hκ0 : 0 < κ := lt_of_le_of_lt hτ0 hSub
  have hRatio0 : 0 ≤ τ / κ := div_nonneg hτ0 hκ0.le
  have hRatio1 : τ / κ < 1 := (div_lt_one hκ0).mpr hSub
  have hTendB : Filter.Tendsto (fun t => conductance (plasticityIter B κ τ W₀ t) B)
      Filter.atTop (nhds 0) := by
    have hUpperLim : Filter.Tendsto
        (fun t => (cutFlux W₀ B / intraVol W₀ B) * (τ / κ) ^ t) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hRatio0 hRatio1).const_mul
        (cutFlux W₀ B / intraVol W₀ B)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpperLim
      (fun t => conductance_nonneg (plasticityIter_nonneg B hκ0.le hτ0 hNonneg t) B)
      (fun t => conductance_plasticityIter_le hκ0 hτ0 hNonneg hIntraB t)
  have hComplEq : ∀ t : ℕ, plasticityIter Bᶜ κ τ W₀ t = plasticityIter B κ τ W₀ t := by
    intro t
    funext u v
    rw [plasticityIter_closed_form, plasticityIter_closed_form]
    have hIff : (u ∈ Bᶜ ↔ v ∈ Bᶜ) ↔ (u ∈ B ↔ v ∈ B) := by
      simp only [Finset.mem_compl]
      tauto
    by_cases h : (u ∈ B ↔ v ∈ B)
    · have h' : (u ∈ Bᶜ ↔ v ∈ Bᶜ) := hIff.mpr h
      simp [h, h']
    · have h' : ¬ (u ∈ Bᶜ ↔ v ∈ Bᶜ) := fun hp => h (hIff.mp hp)
      simp [h, h']
  have hTendC : Filter.Tendsto (fun t => conductance (plasticityIter B κ τ W₀ t) Bᶜ)
      Filter.atTop (nhds 0) := by
    have hUpperLim : Filter.Tendsto
        (fun t => (cutFlux W₀ Bᶜ / intraVol W₀ Bᶜ) * (τ / κ) ^ t) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hRatio0 hRatio1).const_mul
        (cutFlux W₀ Bᶜ / intraVol W₀ Bᶜ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpperLim
      (fun t => conductance_nonneg (plasticityIter_nonneg B hκ0.le hτ0 hNonneg t) Bᶜ)
      (fun t => ?_)
    rw [← hComplEq t]
    exact conductance_plasticityIter_le hκ0 hτ0 hNonneg hIntraC t
  have hRayEq : ∀ t : ℕ,
      rayleighQuotient (plasticityIter B κ τ W₀ t) (centeredMode (plasticityIter B κ τ W₀ t) B) =
        conductance (plasticityIter B κ τ W₀ t) B + conductance (plasticityIter B κ τ W₀ t) Bᶜ := by
    intro t
    have hVolB : 0 < vol (plasticityIter B κ τ W₀ t) B := by
      rw [vol_plasticityIter]
      have h1 : 0 < κ ^ t * intraVol W₀ B := mul_pos (pow_pos hκ0 t) hIntraB
      have h2 : 0 ≤ τ ^ t * cutFlux W₀ B :=
        mul_nonneg (pow_nonneg hτ0 t) (cutFlux_nonneg hNonneg B)
      linarith
    have hVolC : 0 < vol (plasticityIter B κ τ W₀ t) Bᶜ := by
      rw [← hComplEq t, vol_plasticityIter]
      have h1 : 0 < κ ^ t * intraVol W₀ Bᶜ := mul_pos (pow_pos hκ0 t) hIntraC
      have h2 : 0 ≤ τ ^ t * cutFlux W₀ Bᶜ :=
        mul_nonneg (pow_nonneg hτ0 t) (cutFlux_nonneg hNonneg Bᶜ)
      linarith
    exact (centeredMode_rayleigh_eq (plasticityIter_symm B κ τ hSymm t) hVolB hVolC).2
  have hTendRay : Filter.Tendsto (fun t => rayleighQuotient (plasticityIter B κ τ W₀ t)
      (centeredMode (plasticityIter B κ τ W₀ t) B)) Filter.atTop (nhds 0) := by
    have hSum := hTendB.add hTendC
    rw [add_zero] at hSum
    exact hSum.congr fun t => (hRayEq t).symm
  have hEvt : ∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ t ≥ T,
      conductance (plasticityIter B κ τ W₀ t) B ≤ η ∧
        rayleighQuotient (plasticityIter B κ τ W₀ t)
          (centeredMode (plasticityIter B κ τ W₀ t) B) ≤ 2 * η := by
    intro η hη
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hTendB η hη
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hTendRay (2 * η) (by linarith)
    refine ⟨max T₁ T₂, fun t ht => ?_⟩
    have h1 := hT₁ t (le_trans (le_max_left T₁ T₂) ht)
    have h2 := hT₂ t (le_trans (le_max_right T₁ T₂) ht)
    rw [Real.dist_eq, sub_zero] at h1 h2
    exact ⟨(abs_lt.mp h1).2.le, (abs_lt.mp h2).2.le⟩
  exact ⟨hPermSymm, hTendB, hTendC, hTendRay, hEvt⟩

/-- **Supercritical Plasticity Anti-Clustering Wall (`supercritical_plasticity_anti_clustering`):**
When thermal cross-cut weight exceeds intra-block reinforcement (`0 ≤ κ < τ`) and `0 < cutFlux W₀ B`,
`conductance (plasticityIter B κ τ W₀ t) B → 1`, destroying intra-block clustering. -/
theorem supercritical_plasticity_anti_clustering {V : Type*} [Fintype V] [DecidableEq V]
    {W₀ : V → V → ℝ} (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    {B : Finset V} (hCut : 0 < cutFlux W₀ B)
    {κ τ : ℝ} (hκ0 : 0 ≤ κ) (hSup : κ < τ) :
    Filter.Tendsto (fun t => conductance (plasticityIter B κ τ W₀ t) B) Filter.atTop (nhds 1) := by
  have hτ0 : 0 < τ := lt_of_le_of_lt hκ0 hSup
  have hRatio0 : 0 ≤ κ / τ := div_nonneg hκ0 hτ0.le
  have hRatio1 : κ / τ < 1 := (div_lt_one hτ0).mpr hSup
  have hIntraNonneg : 0 ≤ intraVol W₀ B :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hNonneg u v
  have hBound : ∀ t : ℕ, 1 - (intraVol W₀ B / cutFlux W₀ B) * (κ / τ) ^ t ≤
      conductance (plasticityIter B κ τ W₀ t) B := by
    intro t
    unfold conductance
    rw [cutFlux_plasticityIter, vol_plasticityIter]
    have hPowT : 0 < τ ^ t := pow_pos hτ0 t
    have hNumPos : 0 < τ ^ t * cutFlux W₀ B := mul_pos hPowT hCut
    have hDenomPos : 0 < κ ^ t * intraVol W₀ B + τ ^ t * cutFlux W₀ B := by
      have h1 : 0 ≤ κ ^ t * intraVol W₀ B := mul_nonneg (pow_nonneg hκ0 t) hIntraNonneg
      linarith
    have hOneSub :
        1 - (τ ^ t * cutFlux W₀ B) / (κ ^ t * intraVol W₀ B + τ ^ t * cutFlux W₀ B) =
          (κ ^ t * intraVol W₀ B) / (κ ^ t * intraVol W₀ B + τ ^ t * cutFlux W₀ B) := by
      field_simp [hDenomPos.ne'] <;> ring
    have hDivLe :
        (κ ^ t * intraVol W₀ B) / (κ ^ t * intraVol W₀ B + τ ^ t * cutFlux W₀ B) ≤
          (κ ^ t * intraVol W₀ B) / (τ ^ t * cutFlux W₀ B) :=
      div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hκ0 t) hIntraNonneg) hNumPos
        (by linarith [mul_nonneg (pow_nonneg hκ0 t) hIntraNonneg])
    have hEq :
        (κ ^ t * intraVol W₀ B) / (τ ^ t * cutFlux W₀ B) =
          (intraVol W₀ B / cutFlux W₀ B) * (κ / τ) ^ t := by
      rw [div_pow]
      field_simp [hPowT.ne', hCut.ne'] <;> ring
    linarith
  have hLowerLim : Filter.Tendsto
      (fun t => 1 - (intraVol W₀ B / cutFlux W₀ B) * (κ / τ) ^ t) Filter.atTop (nhds 1) := by
    have hZ : Filter.Tendsto
        (fun t => (intraVol W₀ B / cutFlux W₀ B) * (κ / τ) ^ t) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hRatio0 hRatio1).const_mul
        (intraVol W₀ B / cutFlux W₀ B)
    simpa [sub_zero] using tendsto_const_nhds.sub hZ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLowerLim tendsto_const_nhds hBound
    (fun t => conductance_le_one (plasticityIter_nonneg B hκ0 hτ0.le hNonneg t) B)

/-- Mean coupling weight across all pairs `(u, v) : V × V`. -/
noncomputable def meanWeight {V : Type*} [Fintype V] (W : V → V → ℝ) : ℝ :=
  (∑ u : V, ∑ v : V, W u v) / ((Fintype.card V : ℝ) ^ 2)

/-- Symmetric thermal homogenization step mixing `W` toward its conserved mean weight `meanWeight W`. -/
noncomputable def thermalHomogenizeStep {V : Type*} [Fintype V] (θ : ℝ)
    (W : V → V → ℝ) (u v : V) : ℝ :=
  (1 - θ) * W u v + θ * meanWeight W

/-- `t`-step iteration of `thermalHomogenizeStep θ`. -/
noncomputable def thermalHomogenizeIter {V : Type*} [Fintype V] (θ : ℝ)
    (W₀ : V → V → ℝ) : ℕ → (V → V → ℝ)
  | 0 => W₀
  | t + 1 => thermalHomogenizeStep θ (thermalHomogenizeIter θ W₀ t)

theorem meanWeight_nonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) :
    0 ≤ meanWeight W := by
  unfold meanWeight
  exact div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hNonneg u v)
    (sq_nonneg _)

theorem meanWeight_thermalHomogenizeStep {V : Type*} [Fintype V] [Nonempty V]
    (θ : ℝ) (W : V → V → ℝ) :
    meanWeight (thermalHomogenizeStep θ W) = meanWeight W := by
  have hCardPos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hCardSqNe : ((Fintype.card V : ℝ) ^ 2) ≠ 0 := (pow_pos hCardPos 2).ne'
  unfold meanWeight thermalHomogenizeStep
  have hSum :
      ∑ u : V, ∑ v : V, ((1 - θ) * W u v + θ * ((∑ a : V, ∑ b : V, W a b) / (Fintype.card V : ℝ) ^ 2)) =
        (1 - θ) * (∑ u : V, ∑ v : V, W u v) +
          θ * (∑ u : V, ∑ v : V, W u v) := by
    have hDist : ∀ u : V,
        ∑ v : V, ((1 - θ) * W u v + θ * ((∑ a : V, ∑ b : V, W a b) / (Fintype.card V : ℝ) ^ 2)) =
          (1 - θ) * (∑ v : V, W u v) +
            (Fintype.card V : ℝ) * (θ * ((∑ a : V, ∑ b : V, W a b) / (Fintype.card V : ℝ) ^ 2)) := by
      intro u
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hDist, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hCardPos.ne'] <;> ring
  rw [hSum]
  unfold meanWeight
  field_simp [hCardSqNe] <;> ring

theorem thermalHomogenizeIter_closed_form {V : Type*} [Fintype V] [Nonempty V]
    (θ : ℝ) (W₀ : V → V → ℝ) (t : ℕ) (u v : V) :
    thermalHomogenizeIter θ W₀ t u v =
      (1 - θ) ^ t * W₀ u v + (1 - (1 - θ) ^ t) * meanWeight W₀ := by
  induction t with
  | zero =>
    unfold thermalHomogenizeIter
    ring
  | succ k ih =>
    have hMean : meanWeight (thermalHomogenizeIter θ W₀ k) = meanWeight W₀ := by
      clear ih u v
      induction k with
      | zero => rfl
      | succ m ihm =>
        unfold thermalHomogenizeIter
        rw [meanWeight_thermalHomogenizeStep, ihm]
    unfold thermalHomogenizeIter thermalHomogenizeStep
    rw [ih, hMean]
    ring

theorem thermalHomogenizeIter_symm {V : Type*} [Fintype V] [Nonempty V]
    (θ : ℝ) {W₀ : V → V → ℝ} (hSymm : ∀ u v, W₀ u v = W₀ v u) (t : ℕ) :
    ∀ u v, thermalHomogenizeIter θ W₀ t u v = thermalHomogenizeIter θ W₀ t v u := by
  intro u v
  rw [thermalHomogenizeIter_closed_form, thermalHomogenizeIter_closed_form, hSymm u v]

theorem thermalHomogenizeIter_nonneg {V : Type*} [Fintype V] [Nonempty V]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {W₀ : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W₀ u v) (t : ℕ) :
    ∀ u v, 0 ≤ thermalHomogenizeIter θ W₀ t u v := by
  intro u v
  rw [thermalHomogenizeIter_closed_form]
  have hPow0 : 0 ≤ (1 - θ) ^ t := pow_nonneg (by linarith) t
  have hPow1 : (1 - θ) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact add_nonneg (mul_nonneg hPow0 (hNonneg u v))
    (mul_nonneg (by linarith) (meanWeight_nonneg hNonneg))

theorem thermalHomogenize_asymmetry_tendsto_zero {V : Type*} [Fintype V] [Nonempty V]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (W₀ : V → V → ℝ) (u v : V) :
    Filter.Tendsto (fun t => |thermalHomogenizeIter θ W₀ t u v - meanWeight W₀|)
      Filter.atTop (nhds 0) := by
  have hEq : ∀ t : ℕ, |thermalHomogenizeIter θ W₀ t u v - meanWeight W₀| =
      (1 - θ) ^ t * |W₀ u v - meanWeight W₀| := by
    intro t
    rw [thermalHomogenizeIter_closed_form]
    have hSub : (1 - θ) ^ t * W₀ u v + (1 - (1 - θ) ^ t) * meanWeight W₀ - meanWeight W₀ =
        (1 - θ) ^ t * (W₀ u v - meanWeight W₀) := by ring
    rw [hSub, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) t)]
  have hLim : Filter.Tendsto (fun t : ℕ => (1 - θ) ^ t * |W₀ u v - meanWeight W₀|)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
      |W₀ u v - meanWeight W₀|
  exact hLim.congr fun t => (hEq t).symm

/-- **Uniform Thermal Homogenization Wall (`thermalHomogenize_destroys_blanket_wall`):**
For any `0 < θ ≤ 1` and non-negative kernel `W₀` with `0 < meanWeight W₀`, symmetric thermal
homogenization `thermalHomogenizeIter θ W₀ t` enters `IsExpander (W_t) (1 / (4 * card V))` in
finite time, permanently destroying every `< 1 / (4 * card V)` cluster blanket anywhere in `V`. -/
theorem thermalHomogenize_destroys_blanket_wall {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {W₀ : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W₀ u v) (hMeanPos : 0 < meanWeight W₀) :
    ∃ T : ℕ, ∀ t ≥ T,
      IsExpander (thermalHomogenizeIter θ W₀ t) (1 / (4 * (Fintype.card V : ℝ))) ∧
        (∀ B : Finset V, B.Nonempty → Bᶜ.Nonempty →
          ¬ conductance (thermalHomogenizeIter θ W₀ t) B < 1 / (4 * (Fintype.card V : ℝ))) := by
  let M : ℝ := (Finset.univ : Finset (V × V)).sup' Finset.univ_nonempty
    fun p => |W₀ p.1 p.2 - meanWeight W₀|
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hMNonneg : 0 ≤ M :=
    le_trans (abs_nonneg _) (Finset.le_sup'
      (fun p : V × V => |W₀ p.1 p.2 - meanWeight W₀|) (Finset.mem_univ (u₀, u₀)))
  have hLim : Filter.Tendsto (fun t : ℕ => (1 - θ) ^ t * M) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const M
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hLim (meanWeight W₀ / 2) (by linarith)
  refine ⟨T, fun t ht => ?_⟩
  have hClose : (1 - θ) ^ t * M < meanWeight W₀ / 2 := by
    have hDist := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) t) hMNonneg)]
      at hDist
    exact hDist
  have hBounds : ∀ u v : V,
      meanWeight W₀ / 2 ≤ thermalHomogenizeIter θ W₀ t u v ∧
        thermalHomogenizeIter θ W₀ t u v ≤ 2 * meanWeight W₀ := by
    intro u v
    have hDiff : |thermalHomogenizeIter θ W₀ t u v - meanWeight W₀| ≤ (1 - θ) ^ t * M := by
      rw [thermalHomogenizeIter_closed_form]
      have hSub : (1 - θ) ^ t * W₀ u v + (1 - (1 - θ) ^ t) * meanWeight W₀ - meanWeight W₀ =
          (1 - θ) ^ t * (W₀ u v - meanWeight W₀) := by ring
      rw [hSub, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) t)]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun p : V × V => |W₀ p.1 p.2 - meanWeight W₀|) (Finset.mem_univ (u, v)))
        (pow_nonneg (by linarith) t)
    have hAbs : |thermalHomogenizeIter θ W₀ t u v - meanWeight W₀| < meanWeight W₀ / 2 :=
      lt_of_le_of_lt hDiff hClose
    have hLR := abs_lt.mp hAbs
    exact ⟨by linarith, by linarith⟩
  have hExp : IsExpander (thermalHomogenizeIter θ W₀ t) (1 / (4 * (Fintype.card V : ℝ))) := by
    intro B hB hC
    have hCutLow : (meanWeight W₀ / 2) * (B.card : ℝ) * (Bᶜ.card : ℝ) ≤
        cutFlux (thermalHomogenizeIter θ W₀ t) B := by
      unfold cutFlux
      calc
        (meanWeight W₀ / 2) * (B.card : ℝ) * (Bᶜ.card : ℝ)
            = ∑ _u ∈ B, ∑ _v ∈ Bᶜ, (meanWeight W₀ / 2) := by
              simp [Finset.sum_const, nsmul_eq_mul] <;> ring
        _ ≤ ∑ u ∈ B, ∑ v ∈ Bᶜ, thermalHomogenizeIter θ W₀ t u v :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hBounds u v).1
    have hVolUp : vol (thermalHomogenizeIter θ W₀ t) B ≤
        (2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ) := by
      unfold vol deg
      calc
        ∑ u ∈ B, ∑ v : V, thermalHomogenizeIter θ W₀ t u v
            ≤ ∑ _u ∈ B, ∑ _v : V, (2 * meanWeight W₀) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (hBounds u v).2
        _ = (2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] <;> ring
    have hVolPos : 0 < vol (thermalHomogenizeIter θ W₀ t) B := by
      unfold vol deg
      obtain ⟨u₀, hu₀⟩ := hB
      have hDegPos : 0 < ∑ v : V, thermalHomogenizeIter θ W₀ t u₀ v := by
        have hSingle : meanWeight W₀ / 2 ≤
            ∑ v : V, thermalHomogenizeIter θ W₀ t u₀ v :=
          le_trans (hBounds u₀ u₀).1
            (Finset.single_le_sum (fun v _ =>
              thermalHomogenizeIter_nonneg hθ0.le hθ1 hNonneg t u₀ v) (Finset.mem_univ u₀))
        linarith
      have hSub : ∑ v : V, thermalHomogenizeIter θ W₀ t u₀ v ≤
          ∑ u ∈ B, ∑ v : V, thermalHomogenizeIter θ W₀ t u v :=
        Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ =>
          thermalHomogenizeIter_nonneg hθ0.le hθ1 hNonneg t u v) hu₀
      linarith
    have hBPos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hCGe : (1 : ℝ) ≤ (Bᶜ.card : ℝ) := Nat.one_le_cast.mpr hC.card_pos
    have hCardPos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hVolUpPos : 0 < (2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ) :=
      mul_pos (mul_pos (by linarith) hBPos) hCardPos
    unfold conductance
    have hStep1 :
        ((meanWeight W₀ / 2) * (B.card : ℝ) * (Bᶜ.card : ℝ)) /
            ((2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ)) ≤
          cutFlux (thermalHomogenizeIter θ W₀ t) B /
            ((2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ)) :=
      div_le_div_of_nonneg_right hCutLow hVolUpPos.le
    have hStep2 :
        cutFlux (thermalHomogenizeIter θ W₀ t) B /
            ((2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ)) ≤
          cutFlux (thermalHomogenizeIter θ W₀ t) B / vol (thermalHomogenizeIter θ W₀ t) B :=
      div_le_div_of_nonneg_left
        (cutFlux_nonneg (thermalHomogenizeIter_nonneg hθ0.le hθ1 hNonneg t) B)
        hVolPos hVolUp
    have hSimp :
        ((meanWeight W₀ / 2) * (B.card : ℝ) * (Bᶜ.card : ℝ)) /
            ((2 * meanWeight W₀) * (B.card : ℝ) * (Fintype.card V : ℝ)) =
          (Bᶜ.card : ℝ) / (4 * (Fintype.card V : ℝ)) := by
      field_simp [hMeanPos.ne', hBPos.ne', hCardPos.ne'] <;> ring
    have hLow : 1 / (4 * (Fintype.card V : ℝ)) ≤ (Bᶜ.card : ℝ) / (4 * (Fintype.card V : ℝ)) :=
      div_le_div_of_nonneg_right hCGe (by linarith)
    linarith
  exact ⟨hExp, fun B hB hC => expander_no_low_conductance_cut hExp B hB hC⟩

end PlasticityBifurcation

/-! ## Section 4: Concrete `Fin 4` Bifurcation Witness, `验 ⊭`, `独 ⊭`, & Master Prop Witness -/

section ConcreteAndBoundaries

theorem uniformKernel_perm_invariant (π : Equiv.Perm (Fin 4)) :
    permuteKernel π uniformKernel = uniformKernel := by
  funext u v
  rfl

theorem uniformKernel_meanWeight :
    meanWeight uniformKernel = 1 := by
  unfold meanWeight uniformKernel
  simp [Fin.sum_univ_four] <;> norm_num

theorem uniformKernel_cheegerConstant :
    cheegerConstant uniformKernel = 1 / 2 := by
  have hVolB2 : 0 < vol uniformKernel twoClusterBlock := by
    unfold vol deg uniformKernel twoClusterBlock
    rw [Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  have hCompl : twoClusterBlockᶜ = Finset.univ.filter fun u : Fin 4 => ¬ u.val < 2 := by
    ext u
    simp [twoClusterBlock]
  have hVolC2 : 0 < vol uniformKernel twoClusterBlockᶜ := by
    unfold vol deg uniformKernel
    rw [hCompl, Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  have hSmall2 : vol uniformKernel twoClusterBlock ≤ vol uniformKernel twoClusterBlockᶜ := by
    unfold vol deg uniformKernel twoClusterBlock
    rw [hCompl, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  have hUpper : cheegerConstant uniformKernel ≤ 1 / 2 := by
    rw [← uniformKernel_twoClusterBlock_conductance]
    exact cheegerConstant_le_conductance hVolB2 hSmall2
  have hNe : (validCuts (Fin 4) uniformKernel).Nonempty := by
    refine ⟨twoClusterBlock, ?_⟩
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hVolB2, hSmall2⟩
  have hLower : 1 / 2 ≤ cheegerConstant uniformKernel := by
    refine le_cheegerConstant hNe fun B hB => ?_
    simp only [validCuts, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    have hDeg : ∀ u : Fin 4, deg uniformKernel u = 4 := fun _ => by
      unfold deg uniformKernel
      rw [Fin.sum_univ_four]
      norm_num
    have hVol : vol uniformKernel B = (B.card : ℝ) * 4 := by
      unfold vol
      simp [hDeg]
    have hVolC : vol uniformKernel Bᶜ = (Bᶜ.card : ℝ) * 4 := by
      unfold vol
      simp [hDeg]
    have hCut : cutFlux uniformKernel B = (B.card : ℝ) * (Bᶜ.card : ℝ) := by
      unfold cutFlux uniformKernel
      simp [Finset.sum_const, nsmul_eq_mul]
    have hBPos : (0 : ℝ) < (B.card : ℝ) := by
      rw [hVol] at hB
      linarith [hB.1]
    have hLeCard : B.card ≤ Bᶜ.card := by
      have hMulLe : (B.card : ℝ) * 4 ≤ (Bᶜ.card : ℝ) * 4 := by
        rw [← hVol, ← hVolC]
        exact hB.2
      have hCast : (B.card : ℝ) ≤ (Bᶜ.card : ℝ) := by linarith
      exact Nat.cast_le.mp hCast
    have hCardSum : B.card + Bᶜ.card = 4 := by
      have h := Finset.card_add_card_compl B
      simpa using h
    have hCGe2 : (2 : ℝ) ≤ (Bᶜ.card : ℝ) := by
      have hNat : 2 ≤ Bᶜ.card := by omega
      exact_mod_cast hNat
    unfold conductance
    rw [hCut, hVol]
    have hEq : ((B.card : ℝ) * (Bᶜ.card : ℝ)) / ((B.card : ℝ) * 4) = (Bᶜ.card : ℝ) / 4 := by
      field_simp [hBPos.ne'] <;> ring
    rw [hEq]
    linarith
  exact le_antisymm hUpper hLower

theorem fin4_plasticity_bifurcation_values :
    intraVol uniformKernel twoClusterBlock = 4 ∧
      intraVol uniformKernel twoClusterBlockᶜ = 4 ∧
      cutFlux uniformKernel twoClusterBlock = 4 ∧
      conductance (plasticityIter twoClusterBlock 2 1 uniformKernel 4) twoClusterBlock = 1 / 17 := by
  have hCompl : twoClusterBlockᶜ = Finset.univ.filter fun u : Fin 4 => ¬ u.val < 2 := by
    ext u
    simp [twoClusterBlock]
  have hIntraB : intraVol uniformKernel twoClusterBlock = 4 := by
    unfold intraVol twoClusterBlock uniformKernel
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  have hIntraC : intraVol uniformKernel twoClusterBlockᶜ = 4 := by
    unfold intraVol uniformKernel
    rw [hCompl, Finset.sum_filter, Fin.sum_univ_four]
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  have hCut : cutFlux uniformKernel twoClusterBlock = 4 := by
    unfold cutFlux uniformKernel
    rw [hCompl]
    unfold twoClusterBlock
    rw [Finset.sum_filter, Finset.sum_univ_four]
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    norm_num
  have hCond4 : conductance (plasticityIter twoClusterBlock 2 1 uniformKernel 4) twoClusterBlock =
      1 / 17 := by
    unfold conductance
    rw [cutFlux_plasticityIter, vol_plasticityIter, hIntraB, hCut]
    norm_num
  exact ⟨hIntraB, hIntraC, hCut, hCond4⟩

def emergentPlasticityTrace (t : ℕ) : Fin 4 → Fin 4 → ℝ :=
  plasticityIter twoClusterBlock 2 1 uniformKernel (t + 4)

def postHorizonThermalTrace (T t : ℕ) : Fin 4 → Fin 4 → ℝ :=
  if t < T then emergentPlasticityTrace t else uniformKernel

/-- **`验 ⊭` (`cheeger_bifurcation_finite_prefix_wall`):**
Passing finite prefixes `0 .. T - 1` of plasticity-formed spectral blankets never certifies eternal
blanket persistence against post-horizon thermal homogenization (`uniformKernel`). -/
theorem cheeger_bifurcation_finite_prefix_wall (T : ℕ)
    (cert : (ℕ → Fin 4 → Fin 4 → ℝ) → Prop)
    (hClosed : Kernel.Modal.Closed
      (fun a b => kernelPrefix T a = kernelPrefix T b) cert) :
    ¬ ((∀ tr, eternalSpectralBlanket twoClusterBlock (1 / 10) tr → cert tr) ∧
        (∀ tr, cert tr → eternalSpectralBlanket twoClusterBlock (1 / 10) tr)) := by
  have hAgree :
      kernelPrefix T emergentPlasticityTrace = kernelPrefix T (postHorizonThermalTrace T) := by
    unfold kernelPrefix
    apply List.map_congr_left
    intro t ht
    have hLt : t < T := List.mem_range.mp ht
    simp [postHorizonThermalTrace, hLt]
  have hVals := fin4_plasticity_bifurcation_values
  have hYes : eternalSpectralBlanket twoClusterBlock (1 / 10) emergentPlasticityTrace := by
    intro t
    unfold emergentPlasticityTrace
    have hVol : 0 < vol (plasticityIter twoClusterBlock 2 1 uniformKernel (t + 4)) twoClusterBlock := by
      rw [vol_plasticityIter, hVals.1, hVals.2.2.1]
      have hPow : (0 : ℝ) < (2 : ℝ) ^ (t + 4) := pow_pos (by norm_num) (t + 4)
      linarith [show (1 : ℝ) ^ (t + 4) = 1 from one_pow _]
    have hCond : conductance (plasticityIter twoClusterBlock 2 1 uniformKernel (t + 4))
        twoClusterBlock ≤ 1 / 10 := by
      have hLe := conductance_plasticityIter_le (B := twoClusterBlock)
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1) uniformKernel_nonneg
        (by linarith [hVals.1]) (t + 4)
      rw [hVals.1, hVals.2.2.1] at hLe
      have hDiv : (4 : ℝ) / 4 * ((1 : ℝ) / 2) ^ (t + 4) ≤ 1 / 10 := by
        have hPow : ((1 : ℝ) / 2) ^ (t + 4) ≤ ((1 : ℝ) / 2) ^ 4 := by
          have hExp : t + 4 = 4 + t := by omega
          rw [hExp, pow_add]
          have hLeOne : ((1 : ℝ) / 2) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 4]
        have hBase : ((1 : ℝ) / 2) ^ (4 : ℕ) = (1 : ℝ) / 16 := by norm_num
        have hSimp : (4 : ℝ) / 4 * ((1 : ℝ) / 2) ^ (t + 4) = ((1 : ℝ) / 2) ^ (t + 4) := by ring
        linarith [hPow, hBase, hSimp]
      linarith
    exact ⟨hVol, hCond⟩
  have hNo : ¬ eternalSpectralBlanket twoClusterBlock (1 / 10) (postHorizonThermalTrace T) := by
    intro hAll
    have hT := (hAll T).2
    have hUnif : postHorizonThermalTrace T T = uniformKernel := by
      simp [postHorizonThermalTrace]
    rw [hUnif, uniformKernel_twoClusterBlock_conductance] at hT
    norm_num at hT
  exact (FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => kernelPrefix T a = kernelPrefix T b)
    hAgree hYes hNo cert hClosed).2.2

/-- **`独 ⊭` (`cheeger_bifurcation_evaluative_nonentailment`):**
Full two-sided Cheeger spectral-gap laws, lazy Markov contraction, and subcritical Hebbian
plasticity symmetry-breaking never entail counting an uncoupled outsider (`ParamIndep.cannot_entail`). -/
theorem cheeger_bifurcation_evaluative_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d : Dyn) (Target : Bool → Prop),
      Kernel.Modal.ParamIndep dynLaw ∧
        dynLaw d false ∧
        ¬ Target false ∧
        Target true ∧
        (∀ care, dynLaw d care →
          (1 / 2 : ℝ) * cheegerConstant uniformKernel ^ 2 ≤ spectralGap uniformKernel ∧
            spectralGap uniformKernel ≤ 2 * cheegerConstant uniformKernel ∧
            Filter.Tendsto (fun t => conductance (plasticityIter twoClusterBlock 2 1 uniformKernel t)
              twoClusterBlock) Filter.atTop (nhds 0)) ∧
        ¬ (∀ d' care, dynLaw d' care → Target care) := by
  let Dyn := (Fin 4 → Fin 4 → ℝ) × Finset (Fin 4) × ℝ × ℝ
  let dynLaw : Dyn → Bool → Prop := fun (W, B, κ, τ) _ =>
    (∀ u v, W u v = W v u) ∧ (∀ u v, 0 ≤ W u v) ∧
      0 < intraVol W B ∧ 0 < intraVol W Bᶜ ∧ 0 ≤ τ ∧ τ < κ ∧
      (∀ f : Fin 4 → ℝ, (∑ u : Fin 4, deg W u * f u = 0) → 0 < volNormSq W f →
        (1 / 2 : ℝ) * cheegerConstant W ^ 2 ≤ rayleighQuotient W f)
  let d0 : Dyn := (uniformKernel, twoClusterBlock, 2, 1)
  let Target : Bool → Prop := fun care => care = true
  have hVals := fin4_plasticity_bifurcation_values
  have hd0 : dynLaw d0 false :=
    ⟨uniformKernel_symm, uniformKernel_nonneg,
      by linarith [hVals.1], by linarith [hVals.2.1],
      by norm_num, by norm_num,
      fun _ hOrth hNorm => cheeger_lower_bound uniformKernel_symm uniformKernel_nonneg hOrth hNorm⟩
  have hInd : Kernel.Modal.ParamIndep dynLaw := fun _ _ _ h => h
  have hSpec : ∀ care, dynLaw d0 care →
      (1 / 2 : ℝ) * cheegerConstant uniformKernel ^ 2 ≤ spectralGap uniformKernel ∧
        spectralGap uniformKernel ≤ 2 * cheegerConstant uniformKernel ∧
        Filter.Tendsto (fun t => conductance (plasticityIter twoClusterBlock 2 1 uniformKernel t)
          twoClusterBlock) Filter.atTop (nhds 0) := by
    intro _ _
    have hNe : (validCuts (Fin 4) uniformKernel).Nonempty := by
      refine validCuts_nonempty_of_two_pos_deg uniformKernel_nonneg
        (by decide : (0 : Fin 4) ≠ 1) ?_ ?_
      · unfold deg uniformKernel; rw [Fin.sum_univ_four]; norm_num
      · unfold deg uniformKernel; rw [Fin.sum_univ_four]; norm_num
    have hTwo := two_sided_discrete_cheeger_inequality uniformKernel_symm uniformKernel_nonneg hNe
    have hBif := (subcritical_plasticity_symmetry_breaking uniformKernel_perm_invariant
      uniformKernel_symm uniformKernel_nonneg
      (by linarith [hVals.1]) (by linarith [hVals.2.1])
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)).2.1
    exact ⟨hTwo.1, hTwo.2, hBif⟩
  have hNoEnt : ¬ (∀ d' care, dynLaw d' care → Target care) :=
    Kernel.Modal.ParamIndep.cannot_entail (law := dynLaw) hInd (d := d0) (v := false) hd0
      (v₀ := false) Bool.noConfusion
  exact ⟨Dyn, dynLaw, d0, Target, hInd, hd0, Bool.noConfusion, rfl, hSpec, hNoEnt⟩

/-- Named Prop master witness unifying two-sided Cheeger bounds, lazy Markov mixing vs. trapping,
subcritical plasticity symmetry breaking, thermal homogenization wall, and `验 ⊭` / `独 ⊭`. -/
structure CheegerPlasticityMasterWitness
    (V : Type*) [Fintype V] [DecidableEq V]
    (W₀ : V → V → ℝ) (B : Finset V) (κ τ θ : ℝ) : Prop where
  cheeger_upper : spectralGap W₀ ≤ 2 * cheegerConstant W₀
  cheeger_lower : ∀ f : V → ℝ, (∑ u : V, deg W₀ u * f u = 0) → 0 < volNormSq W₀ f →
    (1 / 2 : ℝ) * cheegerConstant W₀ ^ 2 ≤ rayleighQuotient W₀ f
  lazy_mixing : ∀ (f : V → ℝ) (t : ℕ), (∑ u : V, deg W₀ u * f u = 0) →
    volNormSq W₀ (lazyIter W₀ t f) ≤
      (1 - cheegerConstant W₀ ^ 2 / 4) ^ (2 * t) * volNormSq W₀ f
  lazy_trapping : ∀ t : ℕ,
    1 - (t : ℝ) * (conductance W₀ B / 2) ≤ obsB W₀ B (lazyIter W₀ t (indSet B))
  subcritical_bifurcation : Filter.Tendsto
    (fun t => conductance (plasticityIter B κ τ W₀ t) B) Filter.atTop (nhds 0)
  thermal_homogenization_wall : ∃ T : ℕ, ∀ t ≥ T,
    IsExpander (thermalHomogenizeIter θ W₀ t) (1 / (4 * (Fintype.card V : ℝ)))
  finite_prefix_wall : ∀ (T : ℕ) (cert : (ℕ → Fin 4 → Fin 4 → ℝ) → Prop),
    Kernel.Modal.Closed (fun a b => kernelPrefix T a = kernelPrefix T b) cert →
    ¬ ((∀ tr, eternalSpectralBlanket twoClusterBlock (1 / 10) tr → cert tr) ∧
        (∀ tr, cert tr → eternalSpectralBlanket twoClusterBlock (1 / 10) tr))
  evaluative_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d : Dyn) (Target : Bool → Prop),
      Kernel.Modal.ParamIndep dynLaw ∧ dynLaw d false ∧ ¬ Target false ∧ Target true ∧
        ¬ (∀ d' care, dynLaw d' care → Target care)

/-- Master theorem constructing `CheegerPlasticityMasterWitness` for any finite symmetric
non-negative kernel `W₀` with positive Cheeger constant, subcritical `(τ < κ)`, and mixing `θ ∈ (0, 1]`. -/
theorem cheeger_and_plasticity_bifurcation_master
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W₀ : V → V → ℝ} (hPermSymm : ∀ π : Equiv.Perm V, permuteKernel π W₀ = W₀)
    (hSymm : ∀ u v, W₀ u v = W₀ v u) (hNonneg : ∀ u v, 0 ≤ W₀ u v)
    (hNe : (validCuts V W₀).Nonempty) (hCheegerPos : 0 < cheegerConstant W₀)
    {B : Finset V} (hVolB : 0 < vol W₀ B)
    (hIntraB : 0 < intraVol W₀ B) (hIntraC : 0 < intraVol W₀ Bᶜ)
    {κ τ θ : ℝ} (hτ0 : 0 ≤ τ) (hSub : τ < κ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hMeanPos : 0 < meanWeight W₀) :
    CheegerPlasticityMasterWitness V W₀ B κ τ θ where
  cheeger_upper := (two_sided_discrete_cheeger_inequality hSymm hNonneg hNe).2
  cheeger_lower := fun _ hOrth hNorm => cheeger_lower_bound hSymm hNonneg hOrth hNorm
  lazy_mixing := fun f t hOrth =>
    (lazyIter_cheeger_exponential_mixing hSymm hNonneg hCheegerPos hOrth).1 t
  lazy_trapping := fun t => lazyIter_indSet_obsB_lower hSymm hNonneg hVolB t
  subcritical_bifurcation :=
    (subcritical_plasticity_symmetry_breaking hPermSymm hSymm hNonneg hIntraB hIntraC hτ0 hSub).2.1
  thermal_homogenization_wall := by
    obtain ⟨T, hT⟩ := thermalHomogenize_destroys_blanket_wall hθ0 hθ1 hNonneg hMeanPos
    exact ⟨T, fun t ht => (hT t ht).1⟩
  finite_prefix_wall := cheeger_bifurcation_finite_prefix_wall
  evaluative_nonentailment := by
    obtain ⟨Dyn, dynLaw, d, Target, hInd, hd, hF, hT, _, hNoEnt⟩ :=
      cheeger_bifurcation_evaluative_nonentailment
    exact ⟨Dyn, dynLaw, d, Target, hInd, hd, hF, hT, hNoEnt⟩

/-- Non-vacuous concrete `Fin 4` instantiation starting from permutation-symmetric `uniformKernel`. -/
theorem fin4_cheeger_and_plasticity_bifurcation_witness :
    CheegerPlasticityMasterWitness (Fin 4) uniformKernel twoClusterBlock 2 1 (1 / 2) := by
  have hVals := fin4_plasticity_bifurcation_values
  have hNe : (validCuts (Fin 4) uniformKernel).Nonempty := by
    refine validCuts_nonempty_of_two_pos_deg uniformKernel_nonneg
      (by decide : (0 : Fin 4) ≠ 1) ?_ ?_
    · unfold deg uniformKernel; rw [Fin.sum_univ_four]; norm_num
    · unfold deg uniformKernel; rw [Fin.sum_univ_four]; norm_num
  have hCheegerPos : 0 < cheegerConstant uniformKernel := by
    rw [uniformKernel_cheegerConstant]
    norm_num
  have hVolB : 0 < vol uniformKernel twoClusterBlock := by
    rw [vol_eq_intraVol_add_cutFlux, hVals.1, hVals.2.2.1]
    norm_num
  have hMeanPos : 0 < meanWeight uniformKernel := by
    rw [uniformKernel_meanWeight]
    norm_num
  exact cheeger_and_plasticity_bifurcation_master
    uniformKernel_perm_invariant uniformKernel_symm uniformKernel_nonneg
    hNe hCheegerPos hVolB (by linarith [hVals.1]) (by linarith [hVals.2.1])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hMeanPos

end ConcreteAndBoundaries

end Item12ScopePhaseBoundary.CheegerAndPlasticityBifurcation
