import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Coordinate-Free Spectral Blanket & Expander Impossibility Wall (`Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket`)

Row `IT12` / `IT12E` (`L2` Mathlib Std-3 module: `{propext, Classical.choice, Quot.sound}`,
zero `sorry`/`admit`/`axiom`/`lemma`/`private`/`class`/`instance`, zero `UniversalKernel`,
zero restricted-word identifiers, zero market vocabulary).

Formalizes endogenous, coordinate-free boundary emergence on an unlabeled finite vertex set `V`
equipped only with a symmetric non-negative coupling kernel `W : V → V → ℝ`:
1. **Unlabeled Coupling Kernel & Exact `Equiv.Perm V` Group Action:**
   - `permuteKernel π W u v := W (π.symm u) (π.symm v)` preserves symmetry and non-negativity
     (`permuteKernel_symm`, `permuteKernel_nonneg`) and forms an `Equiv.Perm V` group action
     (`permuteKernel_refl`, `permuteKernel_mul`) with zero preset coordinates or channel tags.
2. **Endogenous Conductance / Cheeger Cut & Exact Permutation Invariance:**
   - `deg`, `vol`, `cutFlux`, `conductance W B = cutFlux W B / vol W B`, bounded in `[0, 1]`
     (`conductance_nonneg`, `conductance_le_one`), symmetric across `Bᶜ` (`cutFlux_compl`), and
     strictly invariant under every vertex relabeling `π : Equiv.Perm V`:
     `conductance (permuteKernel π W) (B.map π.toEmbedding) = conductance W B`
     (`conductance_permute_invariant`).
3. **Endogenous Macro-Observable `obsB`, Markov-Step Leakage, & Discrete Dirichlet / Rayleigh Bound:**
   - `obsB W B x := (∑ u ∈ B, deg W u * x u) / vol W B` is permutation-invariant (`obsB_permute`)
     and satisfies the exact reversible Markov-step drift identity (`obsB_markovStep_sub_obsB`):
     `obsB W B (markovStep W x) - obsB W B x = (∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (x v - x u)) / vol W B`,
     yielding uniform drift bound `|obsB W B (markovStep W x) - obsB W B x| ≤ η * M` whenever
     `conductance W B ≤ η` and `|x v - x u| ≤ M` (`obsB_markovStep_drift_le`), and exact indicator
     leakage `1 - obsB W B (markovStep W (indSet B)) = conductance W B ≤ η`
     (`indSet_leakage_eq_conductance`, `indSet_leakage_le_of_conductance_le`).
   - Discrete Dirichlet energy `dirichletEnergy W f = (1 / 2) * ∑ u, ∑ v, W u v * (f u - f v)^2 ≥ 0`
     (`dirichletEnergy_nonneg`) gives `rayleighQuotient W (indSet B) = conductance W B`
     (`rayleighQuotient_indSet`) and constructs a volume-orthogonal centered macro-mode
     `centeredMode W B` (`centeredMode_orthogonal`) with
     `rayleighQuotient W (centeredMode W B) = conductance W B + conductance W Bᶜ ≤ 2 * η`
     (`centeredMode_rayleigh_eq`, `centeredMode_rayleigh_le_two_mul`).
4. **Uniform Strong-Mixing / Expander Thermal-Dispersion Impossibility Wall:**
   - Whenever `0 < φ₀` and every proper nonempty `B : Finset V` obeys `φ₀ ≤ conductance W B`
     (`IsExpander W φ₀`), NO low-leakage (`< φ₀`) boundary can emerge anywhere in `V`
     (`expander_no_low_conductance_cut`, `expander_no_low_leakage_boundary`), and every bipartition's
     centered mode satisfies `2 * φ₀ ≤ rayleighQuotient W (centeredMode W B)`
     (`expander_centered_rayleigh_lower_bound`). Witnessed on `Fin 4` (`uniformKernel_isExpander` vs
     `twoClusterKernel_low_conductance`).
5. **Dual Permanent Boundaries (`验 ⊭`, `独 ⊭`) & Named Prop Master Witness:**
   - `spectral_blanket_finite_prefix_wall` (`验 ⊭` via `Becoming.FinitePrefixFirewall`),
   - `spectral_blanket_evaluative_nonentailment` (`独 ⊭` via `Kernel.Modal.ParamIndep.cannot_entail`),
   - `SpectralBlanketMasterWitness` & `coordinate_free_spectral_blanket_master` &
     `fin4_spectral_blanket_master_witness`.

## Limitations & Failure Walls
- Theorems hold for finite symmetric non-negative coupling kernels `W : V → V → ℝ` and reversible
  degree-normalized Markov transitions; asymmetric directed flows and infinite-state kernels remain
  outside these proofs (Rule 2 empirical correspondence is never established by formal proof).
- **Expander Dispersion Wall:** Uniform conductance `φ₀ ≤ conductance W B` forbids any `< φ₀`
  emergent blanket anywhere in `V`.
- **`验 ⊭` & `独 ⊭`:** Finite passing kernel-trace prefixes never certify eternal low conductance, and
  spectral blanket emergence never entails counting an uncoupled outsider (`ParamIndep.cannot_entail`).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket

open scoped BigOperators
open Becoming
open Becoming.Kernel.Modal

/-! ## Section 1: Unlabeled Finite Coupling Kernel & `Equiv.Perm V` Action -/

/-- Relabeling action of `π : Equiv.Perm V` on a coupling kernel `W : V → V → ℝ`. -/
def permuteKernel {V : Type*} (π : Equiv.Perm V) (W : V → V → ℝ) : V → V → ℝ :=
  fun u v => W (π.symm u) (π.symm v)

theorem permuteKernel_refl {V : Type*} (W : V → V → ℝ) :
    permuteKernel (Equiv.refl V) W = W := by
  funext u v
  rfl

theorem permuteKernel_mul {V : Type*} (π₂ π₁ : Equiv.Perm V) (W : V → V → ℝ) :
    permuteKernel (π₂ * π₁) W = permuteKernel π₂ (permuteKernel π₁ W) := by
  funext u v
  unfold permuteKernel
  have hSymm : ∀ z : V, (π₂ * π₁).symm z = π₁.symm (π₂.symm z) := by
    intro z
    apply (π₂ * π₁).injective
    simp [Equiv.Perm.mul_apply]
  rw [hSymm u, hSymm v]

theorem permuteKernel_symm {V : Type*} (π : Equiv.Perm V) {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) :
    ∀ u v, permuteKernel π W u v = permuteKernel π W v u := by
  intro u v
  exact hSymm (π.symm u) (π.symm v)

theorem permuteKernel_nonneg {V : Type*} (π : Equiv.Perm V) {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) :
    ∀ u v, 0 ≤ permuteKernel π W u v := by
  intro u v
  exact hNonneg (π.symm u) (π.symm v)

/-! ## Section 2: Endogenous Conductance / Cheeger Cut & Exact Permutation Invariance -/

/-- Weighted vertex degree `∑ v, W u v`. -/
def deg {V : Type*} [Fintype V] (W : V → V → ℝ) (u : V) : ℝ :=
  ∑ v : V, W u v

/-- Subset volume `∑ u ∈ B, deg W u`. -/
def vol {V : Type*} [Fintype V] (W : V → V → ℝ) (B : Finset V) : ℝ :=
  ∑ u ∈ B, deg W u

/-- Boundary cut flux `∑ u ∈ B, ∑ v ∈ Bᶜ, W u v`. -/
def cutFlux {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (B : Finset V) : ℝ :=
  ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v

/-- Endogenous Cheeger conductance `cutFlux W B / vol W B` (equals `0` if `vol W B = 0`). -/
noncomputable def conductance {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) : ℝ :=
  cutFlux W B / vol W B

theorem deg_nonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (u : V) :
    0 ≤ deg W u :=
  Finset.sum_nonneg fun v _ => hNonneg u v

theorem vol_nonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    0 ≤ vol W B :=
  Finset.sum_nonneg fun u _ => deg_nonneg hNonneg u

theorem vol_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) :
    vol W B + vol W Bᶜ = vol W Finset.univ := by
  unfold vol
  exact Finset.sum_add_sum_compl B (deg W)

theorem cutFlux_nonneg {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    0 ≤ cutFlux W B :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hNonneg u v

theorem cutFlux_compl {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (B : Finset V) :
    cutFlux W Bᶜ = cutFlux W B := by
  unfold cutFlux
  rw [compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  exact hSymm v u

theorem cutFlux_le_vol {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    cutFlux W B ≤ vol W B := by
  unfold cutFlux vol deg
  refine Finset.sum_le_sum fun u _ => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Bᶜ)
    (fun v _ _ => hNonneg u v)

theorem conductance_nonneg {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    0 ≤ conductance W B :=
  div_nonneg (cutFlux_nonneg hNonneg B) (vol_nonneg hNonneg B)

theorem conductance_le_one {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (B : Finset V) :
    conductance W B ≤ 1 := by
  unfold conductance
  by_cases hZero : vol W B = 0
  · rw [hZero, div_zero]
    norm_num
  · have hPos : 0 < vol W B := lt_of_le_of_ne (vol_nonneg hNonneg B) (Ne.symm hZero)
    exact (div_le_one hPos).mpr (cutFlux_le_vol hNonneg B)

theorem compl_map_perm {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (B : Finset V) :
    (B.map π.toEmbedding)ᶜ = Bᶜ.map π.toEmbedding := by
  ext y
  simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro hy
    refine ⟨π.symm y, ?_, by simp⟩
    intro hMem
    exact hy ⟨π.symm y, hMem, by simp⟩
  · rintro ⟨x, hx, rfl⟩ ⟨z, hz, hzEq⟩
    exact hx (π.injective hzEq ▸ hz)

theorem deg_permute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (u : V) :
    deg (permuteKernel π W) (π u) = deg W u := by
  unfold deg permuteKernel
  exact Fintype.sum_equiv π.symm (fun v => W (π.symm (π u)) (π.symm v)) (fun v => W u v)
    (fun v => by simp)

theorem vol_permute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (B : Finset V) :
    vol (permuteKernel π W) (B.map π.toEmbedding) = vol W B := by
  unfold vol
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  simpa [Equiv.toEmbedding_apply] using deg_permute π W u

theorem cutFlux_permute {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (B : Finset V) :
    cutFlux (permuteKernel π W) (B.map π.toEmbedding) = cutFlux W B := by
  unfold cutFlux
  rw [compl_map_perm, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [permuteKernel, Equiv.toEmbedding_apply]

/-- **Exact Coordinate-Free Permutation Invariance (`conductance_permute_invariant`):**
Relabeling `V` by ANY `π : Equiv.Perm V` leaves endogenous Cheeger conductance identically unchanged. -/
theorem conductance_permute_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (B : Finset V) :
    conductance (permuteKernel π W) (B.map π.toEmbedding) = conductance W B := by
  unfold conductance
  rw [cutFlux_permute, vol_permute]

/-! ## Section 3: Endogenous Macro-Observable `obsB`, Markov Leakage, & Dirichlet / Rayleigh Bound -/

/-- Coordinate-free volume-weighted block average observable induced by subset `B`. -/
noncomputable def obsB {V : Type*} [Fintype V]
    (W : V → V → ℝ) (B : Finset V) (x : V → ℝ) : ℝ :=
  (∑ u ∈ B, deg W u * x u) / vol W B

/-- Reversible degree-normalized Markov transition step induced by `W`. -/
noncomputable def markovStep {V : Type*} [Fintype V]
    (W : V → V → ℝ) (x : V → ℝ) (u : V) : ℝ :=
  if deg W u = 0 then 0 else (∑ v : V, W u v * x v) / deg W u

/-- Subset indicator function on `V`. -/
def indSet {V : Type*} [DecidableEq V] (B : Finset V) (u : V) : ℝ :=
  if u ∈ B then 1 else 0

theorem obsB_permute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (B : Finset V) (x : V → ℝ) :
    obsB (permuteKernel π W) (B.map π.toEmbedding) (fun v => x (π.symm v)) = obsB W B x := by
  unfold obsB
  rw [vol_permute, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Equiv.toEmbedding_apply, deg_permute, Equiv.symm_apply_apply]

theorem markovStep_permute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (x : V → ℝ) (u : V) :
    markovStep (permuteKernel π W) (fun v => x (π.symm v)) (π u) = markovStep W x u := by
  unfold markovStep
  rw [deg_permute]
  by_cases hZero : deg W u = 0
  · simp [hZero]
  · simp only [hZero, ↓reduceIte]
    congr 1
    exact Fintype.sum_equiv π.symm
      (fun v => permuteKernel π W (π u) v * x (π.symm v))
      (fun v => W u v * x v)
      (fun v => by simp [permuteKernel])

theorem deg_mul_markovStep {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (x : V → ℝ) (u : V) :
    deg W u * markovStep W x u = ∑ v : V, W u v * x v := by
  unfold markovStep
  by_cases hZero : deg W u = 0
  · simp only [hZero, ↓reduceIte, mul_zero]
    have hEachZero : ∀ v ∈ (Finset.univ : Finset V), W u v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hNonneg u v).mp hZero
    symm
    exact Finset.sum_eq_zero fun v hv => by simp [hEachZero v hv]
  · simp only [hZero, ↓reduceIte]
    exact mul_div_cancel₀ _ hZero

/-- **Exact Reversible Markov-Step Boundary Drift Identity (`obsB_markovStep_sub_obsB`):**
Interior `B × B` fluxes cancel identically by symmetry of `W`, leaving only the `B × Bᶜ` cut flux. -/
theorem obsB_markovStep_sub_obsB {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (B : Finset V) (x : V → ℝ) :
    obsB W B (markovStep W x) - obsB W B x =
      (∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (x v - x u)) / vol W B := by
  unfold obsB
  rw [← sub_div]
  congr 1
  have hStepSum :
      ∑ u ∈ B, deg W u * markovStep W x u =
        (∑ u ∈ B, ∑ v ∈ B, W u v * x v) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x v := by
    calc
      ∑ u ∈ B, deg W u * markovStep W x u
          = ∑ u ∈ B, ∑ v : V, W u v * x v :=
            Finset.sum_congr rfl fun u _ => deg_mul_markovStep hNonneg x u
      _ = ∑ u ∈ B, ((∑ v ∈ B, W u v * x v) + ∑ v ∈ Bᶜ, W u v * x v) :=
            Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl B fun v => W u v * x v).symm
      _ = (∑ u ∈ B, ∑ v ∈ B, W u v * x v) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x v :=
            Finset.sum_add_distrib
  have hOrigSum :
      ∑ u ∈ B, deg W u * x u =
        (∑ u ∈ B, ∑ v ∈ B, W u v * x u) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x u := by
    calc
      ∑ u ∈ B, deg W u * x u
          = ∑ u ∈ B, ∑ v : V, W u v * x u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            unfold deg
            rw [Finset.sum_mul]
      _ = ∑ u ∈ B, ((∑ v ∈ B, W u v * x u) + ∑ v ∈ Bᶜ, W u v * x u) :=
            Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl B fun v => W u v * x u).symm
      _ = (∑ u ∈ B, ∑ v ∈ B, W u v * x u) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x u :=
            Finset.sum_add_distrib
  have hInnerEq :
      ∑ u ∈ B, ∑ v ∈ B, W u v * x v = ∑ u ∈ B, ∑ v ∈ B, W u v * x u := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [hSymm u v]
  rw [hStepSum, hOrigSum, hInnerEq]
  have hSubCut :
      ((∑ u ∈ B, ∑ v ∈ B, W u v * x u) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x v) -
        ((∑ u ∈ B, ∑ v ∈ B, W u v * x u) + ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x u) =
        (∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x v) - ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * x u := by
    ring
  rw [hSubCut, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

/-- **Block-Average Observable Markov Screening Bound (`obsB_markovStep_drift_le`):**
Under conductance `conductance W B ≤ η`, one Markov step shifts `obsB W B x` by at most `η * M`
whenever `|x v - x u| ≤ M` (`M = 1` for `[0, 1]`-valued observables). -/
theorem obsB_markovStep_drift_le {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    (B : Finset V) (x : V → ℝ) {η M : ℝ}
    (hCond : conductance W B ≤ η) (hM : 0 ≤ M)
    (hOsc : ∀ u v, |x v - x u| ≤ M) :
    |obsB W B (markovStep W x) - obsB W B x| ≤ η * M := by
  rw [obsB_markovStep_sub_obsB hSymm hNonneg, abs_div, abs_of_nonneg (vol_nonneg hNonneg B)]
  have hNum : |∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (x v - x u)| ≤ cutFlux W B * M := by
    calc
      |∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (x v - x u)|
          ≤ ∑ u ∈ B, |∑ v ∈ Bᶜ, W u v * (x v - x u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ B, ∑ v ∈ Bᶜ, |W u v * (x v - x u)| :=
            Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * M := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            rw [abs_mul, abs_of_nonneg (hNonneg u v)]
            exact mul_le_mul_of_nonneg_left (hOsc u v) (hNonneg u v)
      _ = (∑ u ∈ B, ∑ v ∈ Bᶜ, W u v) * M := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
      _ = cutFlux W B * M := rfl
  have hDiv : |∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (x v - x u)| / vol W B ≤
      (cutFlux W B * M) / vol W B :=
    div_le_div_of_nonneg_right hNum (vol_nonneg hNonneg B)
  have hEq : (cutFlux W B * M) / vol W B = conductance W B * M := by
    unfold conductance
    ring
  have hLe : conductance W B * M ≤ η * M := mul_le_mul_of_nonneg_right hCond hM
  linarith

theorem obsB_indSet_eq_one {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    {B : Finset V} (hVol : 0 < vol W B) :
    obsB W B (indSet B) = 1 := by
  unfold obsB
  have hNum : ∑ u ∈ B, deg W u * indSet B u = vol W B := by
    unfold vol
    refine Finset.sum_congr rfl fun u hu => ?_
    simp [indSet, hu]
  rw [hNum]
  exact div_self hVol.ne'

/-- **Exact Markov-Step Leakage Identity (`indSet_leakage_eq_conductance`):**
For `0 < vol W B`, the one-step leakage `1 - obsB W B (markovStep W (indSet B))` equals
`conductance W B` identically. -/
theorem indSet_leakage_eq_conductance {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVol : 0 < vol W B) :
    1 - obsB W B (markovStep W (indSet B)) = conductance W B := by
  have hOne := obsB_indSet_eq_one hVol
  have hDiff := obsB_markovStep_sub_obsB hSymm hNonneg B (indSet B)
  have hSumNeg :
      ∑ u ∈ B, ∑ v ∈ Bᶜ, W u v * (indSet B v - indSet B u) = -cutFlux W B := by
    unfold cutFlux
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvNot : v ∉ B := Finset.mem_compl.mp hv
    simp [indSet, hu, hvNot]
  rw [hSumNeg, neg_div] at hDiff
  unfold conductance
  linarith

theorem indSet_leakage_le_of_conductance_le {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVol : 0 < vol W B) {η : ℝ} (hCond : conductance W B ≤ η) :
    1 - obsB W B (markovStep W (indSet B)) ≤ η := by
  rw [indSet_leakage_eq_conductance hSymm hNonneg hVol]
  exact hCond

/-- Discrete Dirichlet energy `(1 / 2) * ∑ u, ∑ v, W u v * (f u - f v)^2`. -/
noncomputable def dirichletEnergy {V : Type*} [Fintype V] (W : V → V → ℝ) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (f u - f v) ^ 2

/-- Volume-weighted `L²` squared norm `∑ u, deg W u * (f u)^2`. -/
def volNormSq {V : Type*} [Fintype V] (W : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ u : V, deg W u * (f u) ^ 2

/-- Rayleigh quotient `dirichletEnergy W f / volNormSq W f`. -/
noncomputable def rayleighQuotient {V : Type*} [Fintype V] (W : V → V → ℝ) (f : V → ℝ) : ℝ :=
  dirichletEnergy W f / volNormSq W f

/-- Volume-orthogonal centered bipartition mode induced by `B`. -/
def centeredMode {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) (u : V) : ℝ :=
  if u ∈ B then vol W Bᶜ else -(vol W B)

theorem dirichletEnergy_nonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (f : V → ℝ) :
    0 ≤ dirichletEnergy W f := by
  unfold dirichletEnergy
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hNonneg u v) (sq_nonneg _)

theorem volNormSq_nonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (f : V → ℝ) :
    0 ≤ volNormSq W f :=
  Finset.sum_nonneg fun u _ => mul_nonneg (deg_nonneg hNonneg u) (sq_nonneg _)

theorem rayleighQuotient_nonneg {V : Type*} [Fintype V] {W : V → V → ℝ}
    (hNonneg : ∀ u v, 0 ≤ W u v) (f : V → ℝ) :
    0 ≤ rayleighQuotient W f :=
  div_nonneg (dirichletEnergy_nonneg hNonneg f) (volNormSq_nonneg hNonneg f)

theorem dirichletEnergy_permute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (f : V → ℝ) :
    dirichletEnergy (permuteKernel π W) (fun v => f (π.symm v)) = dirichletEnergy W f := by
  unfold dirichletEnergy permuteKernel
  congr 1
  refine Fintype.sum_equiv π.symm _ _ fun u => ?_
  exact Fintype.sum_equiv π.symm _ _ fun v => rfl

theorem volNormSq_permute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (f : V → ℝ) :
    volNormSq (permuteKernel π W) (fun v => f (π.symm v)) = volNormSq W f := by
  unfold volNormSq
  refine Fintype.sum_equiv π.symm
    (fun u => deg (permuteKernel π W) u * (f (π.symm u)) ^ 2)
    (fun u => deg W u * (f u) ^ 2)
    fun u => ?_
  have hDeg : deg (permuteKernel π W) u = deg W (π.symm u) := by
    have h := deg_permute π W (π.symm u)
    simpa using h
  dsimp only
  rw [hDeg]

theorem rayleighQuotient_permute {V : Type*} [Fintype V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (f : V → ℝ) :
    rayleighQuotient (permuteKernel π W) (fun v => f (π.symm v)) = rayleighQuotient W f := by
  unfold rayleighQuotient
  rw [dirichletEnergy_permute, volNormSq_permute]

theorem dirichletEnergy_bipartition {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (B : Finset V) (a b : ℝ) :
    dirichletEnergy W (fun u => if u ∈ B then a else b) = (a - b) ^ 2 * cutFlux W B := by
  unfold dirichletEnergy
  have hSplitOuter :
      ∑ u : V, ∑ v : V, W u v *
          ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2 =
        (∑ u ∈ B, ∑ v : V, W u v *
            ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) +
          ∑ u ∈ Bᶜ, ∑ v : V, W u v *
            ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2 :=
    (Finset.sum_add_sum_compl B _).symm
  have hPartB :
      ∑ u ∈ B, ∑ v : V, W u v *
          ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2 =
        (a - b) ^ 2 * cutFlux W B := by
    calc
      ∑ u ∈ B, ∑ v : V, W u v *
          ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2
          = ∑ u ∈ B, ((∑ v ∈ B, W u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) +
              ∑ v ∈ Bᶜ, W u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) :=
            Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl B _).symm
      _ = ∑ u ∈ B, (0 + ∑ v ∈ Bᶜ, W u v * (a - b) ^ 2) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            congr 1
            · exact Finset.sum_eq_zero fun v hv => by simp [hu, hv]
            · refine Finset.sum_congr rfl fun v hv => ?_
              have hvNot : v ∉ B := Finset.mem_compl.mp hv
              simp [hu, hvNot]
      _ = (a - b) ^ 2 * cutFlux W B := by
            unfold cutFlux
            simp only [zero_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            ring
  have hPartC :
      ∑ u ∈ Bᶜ, ∑ v : V, W u v *
          ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2 =
        (a - b) ^ 2 * cutFlux W B := by
    calc
      ∑ u ∈ Bᶜ, ∑ v : V, W u v *
          ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2
          = ∑ u ∈ Bᶜ, ((∑ v ∈ B, W u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) +
              ∑ v ∈ Bᶜ, W u v * ((if u ∈ B then a else b) - (if v ∈ B then a else b)) ^ 2) :=
            Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl B _).symm
      _ = ∑ u ∈ Bᶜ, ((∑ v ∈ B, W u v * (b - a) ^ 2) + 0) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huNot : u ∉ B := Finset.mem_compl.mp hu
            congr 1
            · refine Finset.sum_congr rfl fun v hv => ?_
              simp [huNot, hv]
            · exact Finset.sum_eq_zero fun v hv => by
                have hvNot : v ∉ B := Finset.mem_compl.mp hv
                simp [huNot, hvNot]
      _ = (a - b) ^ 2 * cutFlux W Bᶜ := by
            unfold cutFlux
            rw [compl_compl]
            simp only [add_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            ring
      _ = (a - b) ^ 2 * cutFlux W B := by rw [cutFlux_compl hSymm B]
  rw [hSplitOuter, hPartB, hPartC]
  ring

theorem dirichletEnergy_indSet {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (B : Finset V) :
    dirichletEnergy W (indSet B) = cutFlux W B := by
  have hEq : indSet B = fun u => if u ∈ B then (1 : ℝ) else 0 := rfl
  rw [hEq, dirichletEnergy_bipartition hSymm B 1 0]
  ring

theorem volNormSq_indSet {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) :
    volNormSq W (indSet B) = vol W B := by
  unfold volNormSq vol
  rw [← Finset.sum_add_sum_compl B]
  have hOnB : ∑ u ∈ B, deg W u * (indSet B u) ^ 2 = ∑ u ∈ B, deg W u :=
    Finset.sum_congr rfl fun u hu => by simp [indSet, hu]
  have hOnC : ∑ u ∈ Bᶜ, deg W u * (indSet B u) ^ 2 = 0 :=
    Finset.sum_eq_zero fun u hu => by
      have huNot : u ∉ B := Finset.mem_compl.mp hu
      simp [indSet, huNot]
  rw [hOnB, hOnC, add_zero]

theorem rayleighQuotient_indSet {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (B : Finset V) :
    rayleighQuotient W (indSet B) = conductance W B := by
  unfold rayleighQuotient conductance
  rw [dirichletEnergy_indSet hSymm, volNormSq_indSet]

/-- `centeredMode W B` is strictly `deg`-orthogonal to the constant mode (`∑ u, deg W u * g u = 0`). -/
theorem centeredMode_orthogonal {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) :
    ∑ u : V, deg W u * centeredMode W B u = 0 := by
  rw [← Finset.sum_add_sum_compl B]
  have hB : ∑ u ∈ B, deg W u * centeredMode W B u = vol W B * vol W Bᶜ := by
    calc
      ∑ u ∈ B, deg W u * centeredMode W B u
          = ∑ u ∈ B, deg W u * vol W Bᶜ :=
            Finset.sum_congr rfl fun u hu => by simp [centeredMode, hu]
      _ = (∑ u ∈ B, deg W u) * vol W Bᶜ := (Finset.sum_mul B (deg W) (vol W Bᶜ)).symm
      _ = vol W B * vol W Bᶜ := rfl
  have hC : ∑ u ∈ Bᶜ, deg W u * centeredMode W B u = -(vol W Bᶜ * vol W B) := by
    calc
      ∑ u ∈ Bᶜ, deg W u * centeredMode W B u
          = ∑ u ∈ Bᶜ, deg W u * (-(vol W B)) :=
            Finset.sum_congr rfl fun u hu => by
              have huNot : u ∉ B := Finset.mem_compl.mp hu
              simp [centeredMode, huNot]
      _ = (∑ u ∈ Bᶜ, deg W u) * (-(vol W B)) := (Finset.sum_mul Bᶜ (deg W) (-(vol W B))).symm
      _ = -(vol W Bᶜ * vol W B) := by unfold vol; ring
  rw [hB, hC]
  ring

theorem dirichletEnergy_centeredMode {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (B : Finset V) :
    dirichletEnergy W (centeredMode W B) = (vol W Finset.univ) ^ 2 * cutFlux W B := by
  have hEq : centeredMode W B = fun u => if u ∈ B then vol W Bᶜ else -(vol W B) := rfl
  rw [hEq, dirichletEnergy_bipartition hSymm B (vol W Bᶜ) (-(vol W B))]
  have hSum : vol W Bᶜ - -(vol W B) = vol W Finset.univ := by
    linarith [vol_add_compl W B]
  rw [hSum]

theorem volNormSq_centeredMode {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) :
    volNormSq W (centeredMode W B) = vol W B * vol W Bᶜ * vol W Finset.univ := by
  unfold volNormSq
  rw [← Finset.sum_add_sum_compl B]
  have hB : ∑ u ∈ B, deg W u * (centeredMode W B u) ^ 2 = vol W B * (vol W Bᶜ) ^ 2 := by
    calc
      ∑ u ∈ B, deg W u * (centeredMode W B u) ^ 2
          = ∑ u ∈ B, deg W u * (vol W Bᶜ) ^ 2 :=
            Finset.sum_congr rfl fun u hu => by simp [centeredMode, hu]
      _ = (∑ u ∈ B, deg W u) * (vol W Bᶜ) ^ 2 := (Finset.sum_mul B (deg W) ((vol W Bᶜ) ^ 2)).symm
      _ = vol W B * (vol W Bᶜ) ^ 2 := rfl
  have hC : ∑ u ∈ Bᶜ, deg W u * (centeredMode W B u) ^ 2 = vol W Bᶜ * (vol W B) ^ 2 := by
    calc
      ∑ u ∈ Bᶜ, deg W u * (centeredMode W B u) ^ 2
          = ∑ u ∈ Bᶜ, deg W u * (vol W B) ^ 2 :=
            Finset.sum_congr rfl fun u hu => by
              have huNot : u ∉ B := Finset.mem_compl.mp hu
              simp [centeredMode, huNot]
      _ = (∑ u ∈ Bᶜ, deg W u) * (vol W B) ^ 2 := (Finset.sum_mul Bᶜ (deg W) ((vol W B) ^ 2)).symm
      _ = vol W Bᶜ * (vol W B) ^ 2 := rfl
  rw [hB, hC]
  have hTot : vol W B + vol W Bᶜ = vol W Finset.univ := vol_add_compl W B
  rw [← hTot]
  ring

/-- **Exact Centered-Mode Rayleigh Identity (`centeredMode_rayleigh_eq`):**
Whenever `0 < vol W B` and `0 < vol W Bᶜ`, `centeredMode W B` has strictly positive volume-weighted
norm and Rayleigh quotient identically equal to `conductance W B + conductance W Bᶜ`. -/
theorem centeredMode_rayleigh_eq {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) {B : Finset V}
    (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) :
    0 < volNormSq W (centeredMode W B) ∧
      rayleighQuotient W (centeredMode W B) = conductance W B + conductance W Bᶜ := by
  have hTot : 0 < vol W Finset.univ := by linarith [vol_add_compl W B]
  have hNormPos : 0 < volNormSq W (centeredMode W B) := by
    rw [volNormSq_centeredMode]
    exact mul_pos (mul_pos hVolB hVolC) hTot
  refine ⟨hNormPos, ?_⟩
  unfold rayleighQuotient conductance
  rw [dirichletEnergy_centeredMode hSymm, volNormSq_centeredMode, cutFlux_compl hSymm B]
  have hSum : vol W B + vol W Bᶜ = vol W Finset.univ := vol_add_compl W B
  field_simp [hVolB.ne', hVolC.ne', hTot.ne']
  rw [← hSum]
  ring

/-- **Low Conductance Induces Persistent Emergent Macro-Mode (`centeredMode_rayleigh_le_two_mul`):**
If `conductance W B ≤ η` on the smaller-volume side (`vol W B ≤ vol W Bᶜ`), the volume-orthogonal
mode `centeredMode W B` has Rayleigh quotient at most `2 * η` (discrete Cheeger upper bound). -/
theorem centeredMode_rayleigh_le_two_mul {V : Type*} [Fintype V] [DecidableEq V] {W : V → V → ℝ}
    (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v) {B : Finset V}
    (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) (hSmall : vol W B ≤ vol W Bᶜ)
    {η : ℝ} (hCut : conductance W B ≤ η) :
    rayleighQuotient W (centeredMode W B) ≤ 2 * η := by
  rw [(centeredMode_rayleigh_eq hSymm hVolB hVolC).2]
  have hComplLe : conductance W Bᶜ ≤ conductance W B := by
    unfold conductance
    rw [cutFlux_compl hSymm B]
    exact div_le_div_of_nonneg_left (cutFlux_nonneg hNonneg B) hVolB hSmall
  linarith

/-! ## Section 4: Uniform Strong-Mixing / Expander Thermal-Dispersion Impossibility Wall -/

/-- Uniform Cheeger expansion on `V`: every proper nonempty subset `B` satisfies `φ₀ ≤ conductance W B`. -/
def IsExpander {V : Type*} [Fintype V] [DecidableEq V] (W : V → V → ℝ) (φ₀ : ℝ) : Prop :=
  ∀ B : Finset V, B.Nonempty → Bᶜ.Nonempty → φ₀ ≤ conductance W B

theorem isExpander_permute {V : Type*} [Fintype V] [DecidableEq V]
    (π : Equiv.Perm V) (W : V → V → ℝ) (φ₀ : ℝ) (hExp : IsExpander W φ₀) :
    IsExpander (permuteKernel π W) φ₀ := by
  intro B' hB' hC'
  let B : Finset V := B'.map π.symm.toEmbedding
  have hB : B.Nonempty := by
    obtain ⟨y, hy⟩ := hB'
    exact ⟨π.symm y, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩
  have hC : Bᶜ.Nonempty := by
    obtain ⟨y, hy⟩ := hC'
    refine ⟨π.symm y, Finset.mem_compl.mpr ?_⟩
    intro hMem
    rw [Finset.mem_map] at hMem
    obtain ⟨z, hz, hzEq⟩ := hMem
    have hEq : z = y := π.symm.injective hzEq
    exact (Finset.mem_compl.mp hy) (hEq ▸ hz)
  have hMapBack : B.map π.toEmbedding = B' := by
    ext y
    simp only [B, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨π.symm y, ⟨y, hy, rfl⟩, by simp⟩
  have hInv := conductance_permute_invariant π W B
  rw [hMapBack] at hInv
  rw [hInv]
  exact hExp B hB hC

/-- **Expander No-Low-Conductance Wall (`expander_no_low_conductance_cut`):**
No proper nonempty subset of a `φ₀`-expander can achieve conductance `< φ₀`. -/
theorem expander_no_low_conductance_cut {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {φ₀ : ℝ} (hExp : IsExpander W φ₀)
    (B : Finset V) (hB : B.Nonempty) (hC : Bᶜ.Nonempty) :
    ¬ conductance W B < φ₀ :=
  not_lt.mpr (hExp B hB hC)

/-- **Expander Thermal-Dispersion No-Low-Leakage Wall (`expander_no_low_leakage_boundary`):**
In any `φ₀`-expander (`0 < φ₀`), EVERY proper nonempty subset `B` (`0 < vol W B`) suffers
Markov-step indicator leakage at least `φ₀` and Rayleigh quotient at least `φ₀`: no `< φ₀`
emergent boundary can form anywhere in `V`. -/
theorem expander_no_low_leakage_boundary {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {φ₀ : ℝ} (hExp : IsExpander W φ₀)
    (B : Finset V) (hB : B.Nonempty) (hC : Bᶜ.Nonempty) (hVol : 0 < vol W B) :
    φ₀ ≤ 1 - obsB W B (markovStep W (indSet B)) ∧
      φ₀ ≤ rayleighQuotient W (indSet B) := by
  have hCut : φ₀ ≤ conductance W B := hExp B hB hC
  rw [indSet_leakage_eq_conductance hSymm hNonneg hVol, rayleighQuotient_indSet hSymm B]
  exact ⟨hCut, hCut⟩

/-- **Expander Centered-Mode Spectral Gap Lower Bound (`expander_centered_rayleigh_lower_bound`):**
In any `φ₀`-expander, every bipartition's volume-orthogonal mode has Rayleigh quotient `≥ 2 * φ₀`. -/
theorem expander_centered_rayleigh_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u)
    {φ₀ : ℝ} (hExp : IsExpander W φ₀)
    (B : Finset V) (hB : B.Nonempty) (hC : Bᶜ.Nonempty)
    (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) :
    2 * φ₀ ≤ rayleighQuotient W (centeredMode W B) := by
  rw [(centeredMode_rayleigh_eq hSymm hVolB hVolC).2]
  have h1 : φ₀ ≤ conductance W B := hExp B hB hC
  have h2 : φ₀ ≤ conductance W Bᶜ := hExp Bᶜ hC (by simpa using hB)
  linarith

/-! ## Section 5: Concrete `Fin 4` Witnesses, `验 ⊭`, `独 ⊭`, & Master Prop Witness -/

/-- Uniform complete coupling kernel on `Fin 4`. -/
def uniformKernel (_u _v : Fin 4) : ℝ := 1

/-- Two-cluster coupling kernel on `Fin 4` (`{0, 1}` vs `{2, 3}`, intra `10`, cross `1`). -/
def twoClusterKernel (u v : Fin 4) : ℝ :=
  if (u.val < 2 ↔ v.val < 2) then 10 else 1

/-- Coordinate-free filter cut `{0, 1}` on `Fin 4`. -/
def twoClusterBlock : Finset (Fin 4) :=
  Finset.univ.filter fun u : Fin 4 => u.val < 2

theorem uniformKernel_symm : ∀ u v : Fin 4, uniformKernel u v = uniformKernel v u :=
  fun _ _ => rfl

theorem uniformKernel_nonneg : ∀ u v : Fin 4, 0 ≤ uniformKernel u v :=
  fun _ _ => by norm_num [uniformKernel]

theorem twoClusterKernel_symm : ∀ u v : Fin 4, twoClusterKernel u v = twoClusterKernel v u := by
  intro u v
  unfold twoClusterKernel
  simp only [iff_comm]

theorem twoClusterKernel_nonneg : ∀ u v : Fin 4, 0 ≤ twoClusterKernel u v := by
  intro u v
  unfold twoClusterKernel
  split_ifs <;> norm_num

theorem uniformKernel_isExpander : IsExpander uniformKernel (1 / 4) := by
  intro B hB hC
  have hDeg : ∀ u : Fin 4, deg uniformKernel u = 4 := fun u => by
    unfold deg uniformKernel
    rw [Fin.sum_univ_four]
    norm_num
  have hVol : vol uniformKernel B = (B.card : ℝ) * 4 := by
    unfold vol
    simp [hDeg]
  have hCut : cutFlux uniformKernel B = (B.card : ℝ) * (Bᶜ.card : ℝ) := by
    unfold cutFlux uniformKernel
    simp [Finset.sum_const, nsmul_eq_mul]
  have hBPos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hCGe : (1 : ℝ) ≤ (Bᶜ.card : ℝ) := Nat.one_le_cast.mpr hC.card_pos
  unfold conductance
  rw [hCut, hVol]
  have hEq : ((B.card : ℝ) * (Bᶜ.card : ℝ)) / ((B.card : ℝ) * 4) = (Bᶜ.card : ℝ) / 4 := by
    field_simp [hBPos.ne']
  rw [hEq]
  exact div_le_div_of_nonneg_right hCGe (by norm_num)

theorem twoClusterKernel_values :
    vol twoClusterKernel twoClusterBlock = 44 ∧
      vol twoClusterKernel twoClusterBlockᶜ = 44 ∧
      cutFlux twoClusterKernel twoClusterBlock = 4 ∧
      conductance twoClusterKernel twoClusterBlock = 1 / 11 := by
  have hDeg : ∀ u : Fin 4, deg twoClusterKernel u = 22 := by
    intro u
    unfold deg twoClusterKernel
    rw [Fin.sum_univ_four]
    fin_cases u <;> norm_num
  have hCompl : twoClusterBlockᶜ = Finset.univ.filter fun u : Fin 4 => ¬ u.val < 2 := by
    ext u
    simp [twoClusterBlock]
  have hVolB : vol twoClusterKernel twoClusterBlock = 44 := by
    unfold vol twoClusterBlock
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp only [hDeg]
    norm_num
  have hVolC : vol twoClusterKernel twoClusterBlockᶜ = 44 := by
    unfold vol
    rw [hCompl, Finset.sum_filter, Fin.sum_univ_four]
    simp only [hDeg]
    norm_num
  have hCut : cutFlux twoClusterKernel twoClusterBlock = 4 := by
    unfold cutFlux
    rw [hCompl]
    unfold twoClusterBlock
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp only [Finset.sum_filter, Fin.sum_univ_four, twoClusterKernel]
    norm_num
  have hCond : conductance twoClusterKernel twoClusterBlock = 1 / 11 := by
    unfold conductance
    rw [hCut, hVolB]
    norm_num
  exact ⟨hVolB, hVolC, hCut, hCond⟩

theorem uniformKernel_twoClusterBlock_conductance :
    conductance uniformKernel twoClusterBlock = 1 / 2 := by
  have hCompl : twoClusterBlockᶜ = Finset.univ.filter fun u : Fin 4 => ¬ u.val < 2 := by
    ext u
    simp [twoClusterBlock]
  have hDeg : ∀ u : Fin 4, deg uniformKernel u = 4 := fun _ => by
    unfold deg uniformKernel
    rw [Fin.sum_univ_four]
    norm_num
  have hVolB : vol uniformKernel twoClusterBlock = 8 := by
    unfold vol twoClusterBlock
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp only [hDeg]
    norm_num
  have hCut : cutFlux uniformKernel twoClusterBlock = 4 := by
    unfold cutFlux
    rw [hCompl]
    unfold twoClusterBlock
    rw [Finset.sum_filter, Fin.sum_univ_four]
    simp only [Finset.sum_filter, Fin.sum_univ_four, uniformKernel]
    norm_num
  unfold conductance
  rw [hCut, hVolB]
  norm_num

/-- Finite prefix of a kernel trajectory over steps `0 .. T - 1`. -/
def kernelPrefix {V : Type*} (T : ℕ) (tr : ℕ → V → V → ℝ) : List (V → V → ℝ) :=
  (List.range T).map tr

def foreverLowCutTrace (_t : ℕ) : Fin 4 → Fin 4 → ℝ :=
  twoClusterKernel

def postHorizonMixingTrace (T t : ℕ) : Fin 4 → Fin 4 → ℝ :=
  if t < T then twoClusterKernel else uniformKernel

def eternalSpectralBlanket {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (η : ℝ) (tr : ℕ → V → V → ℝ) : Prop :=
  ∀ t : ℕ, 0 < vol (tr t) B ∧ conductance (tr t) B ≤ η

/-- **`验 ⊭` (`spectral_blanket_finite_prefix_wall`):**
Passing finite prefixes `0 .. T - 1` of kernel trajectories never certifies eternal spectral-blanket
persistence against post-horizon thermal dispersion (`uniformKernel`). -/
theorem spectral_blanket_finite_prefix_wall (T : ℕ)
    (cert : (ℕ → Fin 4 → Fin 4 → ℝ) → Prop)
    (hClosed : Kernel.Modal.Closed
      (fun a b => kernelPrefix T a = kernelPrefix T b) cert) :
    ¬ ((∀ tr, eternalSpectralBlanket twoClusterBlock (1 / 10) tr → cert tr) ∧
        (∀ tr, cert tr → eternalSpectralBlanket twoClusterBlock (1 / 10) tr)) := by
  have hAgree :
      kernelPrefix T foreverLowCutTrace = kernelPrefix T (postHorizonMixingTrace T) := by
    unfold kernelPrefix
    apply List.map_congr_left
    intro t ht
    have hLt : t < T := List.mem_range.mp ht
    simp [foreverLowCutTrace, postHorizonMixingTrace, hLt]
  have hYes : eternalSpectralBlanket twoClusterBlock (1 / 10) foreverLowCutTrace := by
    intro t
    have hVals := twoClusterKernel_values
    refine ⟨?_, ?_⟩
    · simp [foreverLowCutTrace, hVals.1]
    · simp [foreverLowCutTrace, hVals.2.2.2]
      norm_num
  have hNo : ¬ eternalSpectralBlanket twoClusterBlock (1 / 10) (postHorizonMixingTrace T) := by
    intro hAll
    have hT := (hAll T).2
    have hUnif : postHorizonMixingTrace T T = uniformKernel := by
      simp [postHorizonMixingTrace]
    rw [hUnif, uniformKernel_twoClusterBlock_conductance] at hT
    norm_num at hT
  exact (FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => kernelPrefix T a = kernelPrefix T b)
    hAgree hYes hNo cert hClosed).2.2

/-- **`独 ⊭` (`spectral_blanket_evaluative_nonentailment`):**
Coordinate-free spectral blanket persistence (permutation-invariant conductance `≤ η`, Markov-step
leakage `≤ η`, and centered-mode Rayleigh quotient `≤ 2 * η`) never entails counting an uncoupled
outsider (`Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem spectral_blanket_evaluative_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d : Dyn) (Target : Bool → Prop),
      Kernel.Modal.ParamIndep dynLaw ∧
        dynLaw d false ∧
        ¬ Target false ∧
        Target true ∧
        (∀ care, dynLaw d care →
          (∀ π : Equiv.Perm (Fin 4),
            conductance (permuteKernel π twoClusterKernel) (twoClusterBlock.map π.toEmbedding) =
              conductance twoClusterKernel twoClusterBlock) ∧
          rayleighQuotient twoClusterKernel (centeredMode twoClusterKernel twoClusterBlock) ≤
            2 * (1 / 10)) ∧
        ¬ (∀ d' care, dynLaw d' care → Target care) := by
  let Dyn := (Fin 4 → Fin 4 → ℝ) × Finset (Fin 4) × ℝ
  let dynLaw : Dyn → Bool → Prop := fun (W, B, η) _ =>
    (∀ u v, W u v = W v u) ∧ (∀ u v, 0 ≤ W u v) ∧
      0 < vol W B ∧ 0 < vol W Bᶜ ∧ vol W B ≤ vol W Bᶜ ∧ conductance W B ≤ η
  let d0 : Dyn := (twoClusterKernel, twoClusterBlock, 1 / 10)
  let Target : Bool → Prop := fun care => care = true
  have hVals := twoClusterKernel_values
  have hd0 : dynLaw d0 false :=
    ⟨twoClusterKernel_symm, twoClusterKernel_nonneg,
      by linarith [hVals.1], by linarith [hVals.2.1],
      by linarith [hVals.1, hVals.2.1], by linarith [hVals.2.2.2]⟩
  have hInd : Kernel.Modal.ParamIndep dynLaw := fun _ _ _ h => h
  have hSpec : ∀ care, dynLaw d0 care →
      (∀ π : Equiv.Perm (Fin 4),
        conductance (permuteKernel π twoClusterKernel) (twoClusterBlock.map π.toEmbedding) =
          conductance twoClusterKernel twoClusterBlock) ∧
      rayleighQuotient twoClusterKernel (centeredMode twoClusterKernel twoClusterBlock) ≤
        2 * (1 / 10) := by
    intro _ _
    refine ⟨fun π => conductance_permute_invariant π twoClusterKernel twoClusterBlock, ?_⟩
    exact centeredMode_rayleigh_le_two_mul twoClusterKernel_symm twoClusterKernel_nonneg
      (by linarith [hVals.1]) (by linarith [hVals.2.1])
      (by linarith [hVals.1, hVals.2.1]) (by linarith [hVals.2.2.2])
  have hNoEnt : ¬ (∀ d' care, dynLaw d' care → Target care) :=
    Kernel.Modal.ParamIndep.cannot_entail (law := dynLaw) hInd (d := d0) (v := false) hd0
      (v₀ := false) Bool.noConfusion
  exact ⟨Dyn, dynLaw, d0, Target, hInd, hd0, Bool.noConfusion, rfl, hSpec, hNoEnt⟩

/-- Named Prop master witness packaging all five pillars of the coordinate-free spectral blanket. -/
structure SpectralBlanketMasterWitness
    (V : Type*) [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (B : Finset V) (η : ℝ) : Prop where
  perm_invariance : ∀ π : Equiv.Perm V,
    conductance (permuteKernel π W) (B.map π.toEmbedding) = conductance W B
  leakage_bound : 1 - obsB W B (markovStep W (indSet B)) ≤ η
  centered_orthogonal : ∑ u : V, deg W u * centeredMode W B u = 0
  centered_rayleigh_bound : rayleighQuotient W (centeredMode W B) ≤ 2 * η
  expander_impossibility : ∀ (Wexp : V → V → ℝ) (φ₀ : ℝ),
    (∀ u v, Wexp u v = Wexp v u) → (∀ u v, 0 ≤ Wexp u v) → 0 < φ₀ → IsExpander Wexp φ₀ →
    ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 0 < vol Wexp S →
      φ₀ ≤ 1 - obsB Wexp S (markovStep Wexp (indSet S))
  finite_prefix_wall : ∀ (T : ℕ) (cert : (ℕ → Fin 4 → Fin 4 → ℝ) → Prop),
    Kernel.Modal.Closed (fun a b => kernelPrefix T a = kernelPrefix T b) cert →
    ¬ ((∀ tr, eternalSpectralBlanket twoClusterBlock (1 / 10) tr → cert tr) ∧
        (∀ tr, cert tr → eternalSpectralBlanket twoClusterBlock (1 / 10) tr))
  evaluative_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d : Dyn) (Target : Bool → Prop),
      Kernel.Modal.ParamIndep dynLaw ∧ dynLaw d false ∧ ¬ Target false ∧ Target true ∧
        ¬ (∀ d' care, dynLaw d' care → Target care)

/-- Master theorem constructing `SpectralBlanketMasterWitness` for any unlabeled `(V, W, B, η)`. -/
theorem coordinate_free_spectral_blanket_master
    {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} (hSymm : ∀ u v, W u v = W v u) (hNonneg : ∀ u v, 0 ≤ W u v)
    {B : Finset V} (hVolB : 0 < vol W B) (hVolC : 0 < vol W Bᶜ) (hSmall : vol W B ≤ vol W Bᶜ)
    {η : ℝ} (hCut : conductance W B ≤ η) :
    SpectralBlanketMasterWitness V W B η where
  perm_invariance := fun π => conductance_permute_invariant π W B
  leakage_bound := indSet_leakage_le_of_conductance_le hSymm hNonneg hVolB hCut
  centered_orthogonal := centeredMode_orthogonal W B
  centered_rayleigh_bound :=
    centeredMode_rayleigh_le_two_mul hSymm hNonneg hVolB hVolC hSmall hCut
  expander_impossibility := fun _ _ hESymm hENonneg _ hExp S hS hSC hSVol =>
    (expander_no_low_leakage_boundary hESymm hENonneg hExp S hS hSC hSVol).1
  finite_prefix_wall := spectral_blanket_finite_prefix_wall
  evaluative_nonentailment := by
    obtain ⟨Dyn, dynLaw, d, Target, hInd, hd, hF, hT, _, hNoEnt⟩ :=
      spectral_blanket_evaluative_nonentailment
    exact ⟨Dyn, dynLaw, d, Target, hInd, hd, hF, hT, hNoEnt⟩

/-- Non-vacuous concrete `Fin 4` instantiation of `SpectralBlanketMasterWitness`. -/
theorem fin4_spectral_blanket_master_witness :
    SpectralBlanketMasterWitness (Fin 4) twoClusterKernel twoClusterBlock (1 / 10) := by
  have hVals := twoClusterKernel_values
  exact coordinate_free_spectral_blanket_master
    twoClusterKernel_symm twoClusterKernel_nonneg
    (by linarith [hVals.1]) (by linarith [hVals.2.1])
    (by linarith [hVals.1, hVals.2.1]) (by linarith [hVals.2.2.2])

end Item12ScopePhaseBoundary.CoordinateFreeSpectralBlanket
