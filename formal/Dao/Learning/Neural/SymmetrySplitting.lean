import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# When identical units under one shared signal split into different roles

**Main theorem.** `transverseBreakIff`: for `m ≥ 2` units, the permutation-symmetric block quadratic form takes a negative value on some zero-sum role-splitting direction if and only if `A - B` takes a negative value.

**Main theorem.** `gaussNewtonCancels`: for any linear functional `ℓ` and zero-sum perturbation across `m` units, the summed first-order variation `∑ i, ℓ (v i)` vanishes identically.

`m ≥ 2` units with parameters in a real vector space `V` are trained on a loss
that does not change when the units are permuted. Nothing here assigns a role
to a unit. The question is when they stay copies of one another and when a small
difference between them grows.

Proved here, for every `m`, every `V` (any dimension) and all bilinear forms:

* `blockIdentity`: the form `∑ i, A (v i) (v i) + ∑ i ≠ j, B (v i) (v j)` equals
  `∑ i, (A - B) (v i) (v i) + B (∑ v) (∑ v)`. That the second variation of a permutation-symmetric
  function has this form where all units agree is standard. It is used as the definition `blockForm`
  and not proved here.
* `transverseForm`, `collectiveForm`, `splitForm`: directions that sum to zero
  see only `A - B`; a common direction `u` sees `m * (A + (m - 1) B)`; and the
  two parts never interact.
* `transversePosIff`, `transverseBreakIff`: for `m ≥ 2` the form `blockForm` is positive on every
  nonzero role-splitting direction exactly when `A - B` is positive definite, and negative on some
  splitting direction exactly when `A - B` takes a negative value. These are signs of a form. No
  loss and no training step occurs in the two statements.
* `breakingDownSet`, `noBreakWithoutCurvature`: with transverse form
  `M + γ R` (`R` positive semidefinite, `γ` the weight decay), the set of decays
  that permit splitting is closed downwards, and if `M = 0` no `γ ≥ 0` permits it.
* `ensembleSecondVariation`, `gaussNewtonCancels`: for an averaged ensemble
  `f = (1 / m) ∑ i, φ (w i)` with squared loss on any finite weighted sample,
  along a direction whose unit components sum to zero the Gauss–Newton term
  vanishes identically. The second variation is
  `(1 / m) ∑ k, μ k * r k * ∑ i, κ i k`, where `r k` is the residual of the
  common unit and `κ i k` the second derivative of `φ` along `v i`. Hence
  `M = (1 / m) E[r ∇²φ]`. A linear `φ` or a zero residual gives `M = 0`.
* `equivariantKeepsDiagonal`, `commonNoiseKeepsDiagonal`: any update that
  commutes with permuting units, including any local rule driven by a shared
  statistic and a noise draw common to every unit, maps agreeing units to
  agreeing units.

Not proved here: under broadcast scalar feedback with node perturbation the mean
update is the gradient (Werfel, Xie and Seung 2005), so the mean flow should
inherit the above. Then only noise private to each unit could seed a split, and it
would grow only along directions where `A - B` is negative.

Known results, cited rather than claimed: committee-machine plateaus and their
symmetry breaking (Saad and Solla 1995), saddle structure from unit
permutation symmetry (Fukumizu and Amari 2000), escape from symmetric saddles
(Saxe, McClelland and Ganguli 2014). The contribution is the exact translation
of the shared-pulse question. The threshold `γ_c = -λ_min(M)` relative to `R`
depends on the symmetric fixed point, which itself depends on `γ`. Solving that
fixed point and the escape time under private noise are paper and numerical
steps.
-/

namespace Dao.Learning.Neural.SymmetrySplitting

open scoped BigOperators
open Finset

/-! ## 1. Block structure at a symmetric point -/

section Block

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The form `∑ i, A (v i) (v i) + ∑ i ≠ j, B (v i) (v j)`. The second variation of a
permutation-symmetric function has this form where all units agree; that is not proved here. -/
def blockForm (A B : LinearMap.BilinForm ℝ V) {m : ℕ} (v : Fin m → V) : ℝ :=
  ∑ i, A (v i) (v i) + ∑ i, ∑ j ∈ univ.erase i, B (v i) (v j)

theorem bilinSum (B : LinearMap.BilinForm ℝ V) {m : ℕ} (v : Fin m → V) :
    B (∑ i, v i) (∑ j, v j) = ∑ i, ∑ j, B (v i) (v j) := by
  simp [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

theorem blockIdentity (A B : LinearMap.BilinForm ℝ V) {m : ℕ} (v : Fin m → V) :
    blockForm A B v = ∑ i, (A - B) (v i) (v i) + B (∑ i, v i) (∑ j, v j) := by
  unfold blockForm
  rw [bilinSum]
  have h : ∀ i, ∑ j ∈ univ.erase i, B (v i) (v j) = ∑ j, B (v i) (v j) - B (v i) (v i) :=
    fun i => Finset.sum_erase_eq_sub (mem_univ i)
  simp_rw [h, LinearMap.sub_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

theorem transverseForm (A B : LinearMap.BilinForm ℝ V) {m : ℕ} (v : Fin m → V)
    (hv : ∑ i, v i = 0) :
    blockForm A B v = ∑ i, (A - B) (v i) (v i) := by
  rw [blockIdentity, hv]
  simp

theorem collectiveForm (A B : LinearMap.BilinForm ℝ V) (m : ℕ) (u : V) :
    blockForm A B (fun _ : Fin m => u) = m * (A u u + ((m : ℝ) - 1) * B u u) := by
  rw [blockIdentity]
  simp [Finset.sum_const, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, LinearMap.sub_apply]
  ring

/-- Collective and role-splitting parts do not interact. -/
theorem splitForm (A B : LinearMap.BilinForm ℝ V) {m : ℕ} (u : V) (z : Fin m → V)
    (hz : ∑ i, z i = 0) :
    blockForm A B (fun i => u + z i) =
      blockForm A B (fun _ : Fin m => u) + blockForm A B z := by
  rw [blockIdentity, blockIdentity, transverseForm A B z hz]
  set C := A - B
  have hsum : ∑ i, (u + z i) = ∑ _i : Fin m, u := by
    rw [Finset.sum_add_distrib, hz, add_zero]
  have h1 : ∑ i, C u (z i) = 0 := by rw [← map_sum, hz, map_zero]
  have h2 : ∑ i, C (z i) u = 0 := by
    rw [← LinearMap.sum_apply, ← map_sum, hz, map_zero, LinearMap.zero_apply]
  have hexp : ∀ i, C (u + z i) (u + z i) = C u u + C u (z i) + C (z i) u + C (z i) (z i) := by
    intro i; simp only [map_add, LinearMap.add_apply]; ring
  simp_rw [hexp]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]
  ring

/-- The test direction `u` on unit `i₀`, `-u` on unit `i₁`, zero elsewhere. -/
private def pair {m : ℕ} (i₀ i₁ : Fin m) (u : V) : Fin m → V :=
  fun i => if i = i₀ then u else if i = i₁ then -u else 0

omit [Module ℝ V] in
private theorem pairSum {m : ℕ} {i₀ i₁ : Fin m} (h : i₀ ≠ i₁) (u : V) :
    ∑ i, pair i₀ i₁ u i = 0 := by
  rw [Fintype.sum_eq_add i₀ i₁ h]
  · simp [pair, h.symm]
  · intro x ⟨h0, h1⟩; simp [pair, h0, h1]

private theorem pairForm (C : LinearMap.BilinForm ℝ V) {m : ℕ} {i₀ i₁ : Fin m}
    (h : i₀ ≠ i₁) (u : V) :
    ∑ i, C (pair i₀ i₁ u i) (pair i₀ i₁ u i) = 2 * C u u := by
  rw [Fintype.sum_eq_add i₀ i₁ h]
  · simp [pair, h.symm]; ring
  · intro x ⟨h0, h1⟩; simp [pair, h0, h1]

/-- `blockForm` is positive on every nonzero role-splitting direction exactly when
`A - B` is positive definite. -/
theorem transversePosIff (A B : LinearMap.BilinForm ℝ V) {m : ℕ} (hm : 2 ≤ m) :
    (∀ v : Fin m → V, ∑ i, v i = 0 → v ≠ 0 → 0 < blockForm A B v) ↔
      ∀ u : V, u ≠ 0 → 0 < (A - B) u u := by
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  constructor
  · intro hv u hu
    have hne : pair (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ u ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp [pair] at this
      exact hu this
    have := hv _ (pairSum h01 u) hne
    rw [transverseForm A B _ (pairSum h01 u), pairForm _ h01] at this
    linarith
  · intro hC v hv hne
    rw [transverseForm A B v hv]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, mem_univ i, hC _ hi⟩
    by_cases hj : v j = 0
    · simp [hj]
    · exact (hC _ hj).le

/-- `blockForm` is negative on some role-splitting direction exactly when `A - B` takes a
negative value. -/
theorem transverseBreakIff (A B : LinearMap.BilinForm ℝ V) {m : ℕ} (hm : 2 ≤ m) :
    (∃ v : Fin m → V, ∑ i, v i = 0 ∧ blockForm A B v < 0) ↔
      ∃ u : V, (A - B) u u < 0 := by
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  constructor
  · rintro ⟨v, hv, hneg⟩
    rw [transverseForm A B v hv] at hneg
    by_contra hall
    push Not at hall
    exact absurd hneg (not_lt.mpr (Finset.sum_nonneg fun i _ => hall (v i)))
  · rintro ⟨u, hu⟩
    refine ⟨_, pairSum h01 u, ?_⟩
    rw [transverseForm A B _ (pairSum h01 u), pairForm _ h01]
    linarith

/-- Splitting is possible at decay `γ` when `M + γ R` takes a negative value. -/
def Breaks (M R : LinearMap.BilinForm ℝ V) (γ : ℝ) : Prop :=
  ∃ u : V, M u u + γ * R u u < 0

/-- The decays that permit splitting form a down-set. -/
theorem breakingDownSet (M R : LinearMap.BilinForm ℝ V) (hR : ∀ u, 0 ≤ R u u)
    {γ γ' : ℝ} (hγ : γ' ≤ γ) (h : Breaks M R γ) : Breaks M R γ' := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, by nlinarith [hR u]⟩

/-- Without curvature of the units (`M = 0`, e.g. a linear unit or a zero
residual), no nonnegative decay permits splitting. -/
theorem noBreakWithoutCurvature (R : LinearMap.BilinForm ℝ V) (hR : ∀ u, 0 ≤ R u u)
    {γ : ℝ} (hγ : 0 ≤ γ) : ¬ Breaks 0 R γ := by
  rintro ⟨u, hu⟩
  simp at hu
  nlinarith [hR u]

end Block

/-! ## 2. Averaged ensembles: the Gauss–Newton term cancels -/

section Ensemble

/-- `ψ i k t` is the output of unit `i` on sample `k` after moving its parameter
by `t • v i` from the common point; `ψ' i k` is its derivative in `t`, and
`κ i k` the second derivative at `t = 0`. All units start from the same output
`c k`. `hcancel` says the first-order output changes cancel across units, which
holds whenever they are a linear map applied to directions summing to zero
(`gaussNewtonCancels`). The loss is the weighted squared error of the average. -/
theorem ensembleSecondVariation {ι : Type*} [Fintype ι] {m : ℕ} (hm : (m : ℝ) ≠ 0)
    (μ y c : ι → ℝ) (ψ ψ' : Fin m → ι → ℝ → ℝ) (κ : Fin m → ι → ℝ)
    (hψ : ∀ i k t, HasDerivAt (ψ i k) (ψ' i k t) t)
    (hψ' : ∀ i k, HasDerivAt (ψ' i k) (κ i k) 0)
    (hsym : ∀ i k, ψ i k 0 = c k)
    (hcancel : ∀ k, ∑ i, ψ' i k 0 = 0) :
    (∀ t, HasDerivAt (fun t => ∑ k, μ k * ((∑ i, ψ i k t) / m - y k) ^ 2 / 2)
      (∑ k, μ k * (((∑ i, ψ i k t) / m - y k) * ((∑ i, ψ' i k t) / m))) t) ∧
    HasDerivAt (fun t => ∑ k, μ k * (((∑ i, ψ i k t) / m - y k) * ((∑ i, ψ' i k t) / m)))
      ((∑ k, μ k * (c k - y k) * ∑ i, κ i k) / m) 0 := by
  have hF : ∀ k t, HasDerivAt (fun t => (∑ i, ψ i k t) / m - y k)
      ((∑ i, ψ' i k t) / m) t := by
    intro k t
    have := (HasDerivAt.fun_sum (u := univ) fun i _ => hψ i k t).div_const (m : ℝ)
    exact this.sub_const (y k)
  have hG : ∀ k, HasDerivAt (fun t => (∑ i, ψ' i k t) / m) ((∑ i, κ i k) / m) 0 := by
    intro k
    exact (HasDerivAt.fun_sum (u := univ) fun i _ => hψ' i k).div_const (m : ℝ)
  refine ⟨fun t => ?_, ?_⟩
  · have := HasDerivAt.fun_sum (u := univ) fun k _ =>
      (((hF k t).pow 2).const_mul (μ k)).div_const 2
    refine this.congr_deriv ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  · have := HasDerivAt.fun_sum (u := univ) fun k _ =>
      ((hF k 0).mul (hG k)).const_mul (μ k)
    refine this.congr_deriv ?_
    have hc : ∀ k, (∑ i, ψ i k 0) / m - y k = c k - y k := by
      intro k
      simp only [hsym, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc k, hcancel k]
    field_simp
    ring

/-- First-order output changes cancel when they are a linear map applied to unit
directions that sum to zero. -/
theorem gaussNewtonCancels {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (ℓ : V →ₗ[ℝ] ℝ) (v : Fin m → V) (hv : ∑ i, v i = 0) :
    ∑ i, ℓ (v i) = 0 := by
  rw [← map_sum, hv, map_zero]

end Ensemble

/-! ## 3. Shared noise cannot split copies -/

section Equivariance

variable {X : Type*} {m : ℕ}

/-- Any update that commutes with permuting units keeps agreeing units agreeing. -/
theorem equivariantKeepsDiagonal (U : (Fin m → X) → Fin m → X)
    (hU : ∀ (σ : Equiv.Perm (Fin m)) (w : Fin m → X), U (w ∘ σ) = U w ∘ σ)
    (w : Fin m → X) (hw : ∀ i j, w i = w j) (i j : Fin m) : U w i = U w j := by
  have hfix : w ∘ Equiv.swap i j = w := funext fun k => hw _ _
  have h := congrFun (hU (Equiv.swap i j) w) i
  rw [hfix] at h
  simpa [Equiv.swap_apply_left] using h

/-- A local rule driven by the unit's own parameter, a permutation-invariant
shared statistic (for example a broadcast scalar outcome) and one noise draw
common to all units keeps agreeing units agreeing, for every draw. -/
theorem commonNoiseKeepsDiagonal {Y N : Type*} (F : X → Y → N → X)
    (S : (Fin m → X) → Y) (hS : ∀ (σ : Equiv.Perm (Fin m)) w, S (w ∘ σ) = S w)
    (ξ : N) (w : Fin m → X) (hw : ∀ i j, w i = w j) (i j : Fin m) :
    F (w i) (S w) ξ = F (w j) (S w) ξ := by
  refine equivariantKeepsDiagonal (fun w i => F (w i) (S w) ξ) ?_ w hw i j
  intro σ w
  funext k
  simp [hS σ w]

end Equivariance

end Dao.Learning.Neural.SymmetrySplitting
