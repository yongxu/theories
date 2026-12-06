import ObservationalChannels.ObservationalFidelity
import CryptoClosure.ComputationalIndistinguishability
import PolyTimeOversight.DelegatedVerification
import Mathlib.Tactic

/-!
# Asymptotic Indistinguishability (`PolyTimeOversight.AsymptoticIndistinguishability`)

Row `PTO1`, Route B, phase 1, layer `L2` (Mathlib).

`CryptoClosure.CompIndist 𝒟 ε μ ν` fixes one size and one tolerance. Oversight of a growing
system needs the version indexed by a size parameter `lam`: an observer family `𝒟 lam`, laws
`μ lam` and `ν lam`, and a tolerance that vanishes faster than every inverse polynomial. This
module states that notion without division and proves what composes and where composition stops.

1. **Negligible and polynomially bounded sequences** (`Negligible`, `PolyBounded`), with
   closure under sums, under products with polynomially bounded sequences, and under domination
   (`negl_add`, `negl_mul_polyBounded`, `negl_nonneg_of_le`). Exponential decay is negligible
   (`negl_exp_decay`); an inverse polynomial is not (`inv_poly_not_negl`).
2. **`AsympCompIndist`.** Equivalent to "every selection of observers has negligible advantage"
   (`asympCompIndist_iff_forall_selection`); transitive (`asympCompIndist_triangle`); preserved by
   post-processing (`asympCompIndist_postprocess`); against all observers it is negligible total
   variation (`asympCompIndist_univ_iff`).
3. **Hybrids.** A chain of `q` steps each within `ε` has ends within `q * ε`
   (`compIndist_chain`); with a uniform negligible step bound and polynomially many steps the ends
   are asymptotically indistinguishable (`asympCompIndist_poly_hybrid`). Both premises are needed:
   per-step negligibility that is not uniform fails (`hybrid_uniformity_necessary_wall`), and
   exponentially many uniformly negligible steps fail (`hybrid_poly_length_necessary_wall`).
4. **Many samples.** Independent samples (`piDist`, `iidDist`) multiply the advantage by at most
   the number of samples, for observers whose every one-coordinate restriction is in the base
   family (`compIndist_iid`, `asympCompIndist_poly_iid`).
5. **Witnesses.** A coin tilted by `(1/2)^(lam+1)` is asymptotically indistinguishable from a fair
   coin even against every observer (`bern_exp_decay_asympIndist`); a tilt of `1/(2(lam+1))` is not
   (`bern_inv_poly_not_asympIndist`). The one-bit stretch `r ↦ parityBoundedCommit lam` commit
   of `false` fools every observer reading at most `lam` of its `lam + 1` bits, with advantage
   exactly `0` (`parity_stretch_fools_bounded_observers`, `parity_stretch_asympIndist`), while no
   stretch map whatever survives an observer with no bound: its range indicator has advantage at
   least `1/2` (`no_stretch_generator_against_unbounded`, `parity_stretch_unbounded_gap`).
-/

namespace PolyTimeOversight

open CryptoClosure ObservationalFidelity
open scoped BigOperators

/-! ## 1. Negligible and polynomially bounded sequences -/

/-- `f` is negligible: for every degree `k`, eventually `|f lam| * (lam + 1) ^ k ≤ 1`. -/
def Negligible (f : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ lam, N ≤ lam → |f lam| * ((lam : ℝ) + 1) ^ k ≤ 1

/-- `q` is bounded by a polynomial in `lam + 1`. -/
def PolyBounded (q : ℕ → ℝ) : Prop :=
  ∃ (c : ℝ) (k : ℕ), ∀ lam, |q lam| ≤ c * ((lam : ℝ) + 1) ^ k

/-- A negligible sequence absorbs any constant factor at any degree. -/
theorem Negligible.absorb {f : ℕ → ℝ} (hf : Negligible f) (C : ℝ) (k : ℕ) :
    ∃ N : ℕ, ∀ lam, N ≤ lam → C * (|f lam| * ((lam : ℝ) + 1) ^ k) ≤ 1 := by
  obtain ⟨N, hN⟩ := hf (k + 1)
  obtain ⟨M, hM⟩ := exists_nat_ge C
  refine ⟨max N M, fun lam hlam => ?_⟩
  have hN' := hN lam (le_trans (le_max_left N M) hlam)
  have hMl : (M : ℝ) ≤ lam := by exact_mod_cast le_trans (le_max_right N M) hlam
  have hnn : 0 ≤ |f lam| * ((lam : ℝ) + 1) ^ k := by positivity
  have hC : C ≤ (lam : ℝ) + 1 := by linarith
  calc C * (|f lam| * ((lam : ℝ) + 1) ^ k)
      ≤ ((lam : ℝ) + 1) * (|f lam| * ((lam : ℝ) + 1) ^ k) :=
        mul_le_mul_of_nonneg_right hC hnn
    _ = |f lam| * ((lam : ℝ) + 1) ^ (k + 1) := by ring
    _ ≤ 1 := hN'

theorem negl_zero : Negligible (fun _ => 0) :=
  fun _ => ⟨0, fun lam _ => by simp⟩

/-- A sequence that is eventually `0` is negligible. -/
theorem negl_of_eventually_zero {f : ℕ → ℝ} (N : ℕ) (h : ∀ lam, N ≤ lam → f lam = 0) :
    Negligible f :=
  fun _ => ⟨N, fun lam hlam => by rw [h lam hlam]; simp⟩

theorem negl_add {f g : ℕ → ℝ} (hf : Negligible f) (hg : Negligible g) :
    Negligible (fun lam => f lam + g lam) := by
  intro k
  obtain ⟨N₁, h₁⟩ := hf.absorb 2 k
  obtain ⟨N₂, h₂⟩ := hg.absorb 2 k
  refine ⟨max N₁ N₂, fun lam hlam => ?_⟩
  have a := h₁ lam (le_trans (le_max_left _ _) hlam)
  have b := h₂ lam (le_trans (le_max_right _ _) hlam)
  have hp : 0 ≤ ((lam : ℝ) + 1) ^ k := by positivity
  calc |f lam + g lam| * ((lam : ℝ) + 1) ^ k
      ≤ (|f lam| + |g lam|) * ((lam : ℝ) + 1) ^ k :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hp
    _ = |f lam| * ((lam : ℝ) + 1) ^ k + |g lam| * ((lam : ℝ) + 1) ^ k := by ring
    _ ≤ 1 := by linarith

/-- A nonnegative sequence dominated by a negligible one is negligible. -/
theorem negl_nonneg_of_le {f g : ℕ → ℝ} (hg : Negligible g) (h0 : ∀ lam, 0 ≤ f lam)
    (hle : ∀ lam, f lam ≤ g lam) : Negligible f := by
  intro k
  obtain ⟨N, hN⟩ := hg k
  refine ⟨N, fun lam hlam => le_trans ?_ (hN lam hlam)⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [abs_of_nonneg (h0 lam)]
  exact le_trans (hle lam) (le_abs_self _)

/-- A polynomial bound can be taken with a nonnegative constant. -/
theorem PolyBounded.nonneg_bound {q : ℕ → ℝ} (hq : PolyBounded q) :
    ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ lam, |q lam| ≤ c * ((lam : ℝ) + 1) ^ k := by
  obtain ⟨c, k, h⟩ := hq
  refine ⟨c, k, ?_, h⟩
  have h0 := h 0
  norm_num at h0
  linarith [abs_nonneg (q 0)]

theorem negl_mul_polyBounded {f q : ℕ → ℝ} (hf : Negligible f) (hq : PolyBounded q) :
    Negligible (fun lam => f lam * q lam) := by
  obtain ⟨c, j, hcq⟩ := hq
  intro k
  obtain ⟨N, hN⟩ := hf.absorb c (k + j)
  refine ⟨N, fun lam hlam => ?_⟩
  have hP : 0 ≤ ((lam : ℝ) + 1) ^ k := by positivity
  have hF : 0 ≤ |f lam| := abs_nonneg _
  calc |f lam * q lam| * ((lam : ℝ) + 1) ^ k
      = |f lam| * |q lam| * ((lam : ℝ) + 1) ^ k := by rw [abs_mul]
    _ ≤ |f lam| * (c * ((lam : ℝ) + 1) ^ j) * ((lam : ℝ) + 1) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcq lam) hF) hP
    _ = c * (|f lam| * ((lam : ℝ) + 1) ^ (k + j)) := by ring
    _ ≤ 1 := hN lam hlam

theorem polyBounded_const (c : ℝ) : PolyBounded (fun _ => c) :=
  ⟨|c|, 0, fun lam => by simp⟩

theorem polyBounded_pow (j : ℕ) : PolyBounded (fun lam => ((lam : ℝ) + 1) ^ j) :=
  ⟨1, j, fun lam => by
    show |((lam : ℝ) + 1) ^ j| ≤ 1 * ((lam : ℝ) + 1) ^ j
    have h : (0 : ℝ) ≤ ((lam : ℝ) + 1) ^ j := by positivity
    rw [one_mul, abs_of_nonneg h]⟩

theorem polyBounded_add {q r : ℕ → ℝ} (hq : PolyBounded q) (hr : PolyBounded r) :
    PolyBounded (fun lam => q lam + r lam) := by
  obtain ⟨c₁, k₁, hc₁, h₁⟩ := hq.nonneg_bound
  obtain ⟨c₂, k₂, hc₂, h₂⟩ := hr.nonneg_bound
  refine ⟨c₁ + c₂, k₁ + k₂, fun lam => ?_⟩
  have hx : (1 : ℝ) ≤ (lam : ℝ) + 1 := by
    have : (0 : ℝ) ≤ lam := by positivity
    linarith
  have e₁ : ((lam : ℝ) + 1) ^ k₁ ≤ ((lam : ℝ) + 1) ^ (k₁ + k₂) :=
    pow_le_pow_right₀ hx (Nat.le_add_right k₁ k₂)
  have e₂ : ((lam : ℝ) + 1) ^ k₂ ≤ ((lam : ℝ) + 1) ^ (k₁ + k₂) :=
    pow_le_pow_right₀ hx (Nat.le_add_left k₂ k₁)
  calc |q lam + r lam| ≤ |q lam| + |r lam| := abs_add_le _ _
    _ ≤ c₁ * ((lam : ℝ) + 1) ^ k₁ + c₂ * ((lam : ℝ) + 1) ^ k₂ := add_le_add (h₁ lam) (h₂ lam)
    _ ≤ c₁ * ((lam : ℝ) + 1) ^ (k₁ + k₂) + c₂ * ((lam : ℝ) + 1) ^ (k₁ + k₂) :=
        add_le_add (mul_le_mul_of_nonneg_left e₁ hc₁) (mul_le_mul_of_nonneg_left e₂ hc₂)
    _ = (c₁ + c₂) * ((lam : ℝ) + 1) ^ (k₁ + k₂) := by ring

theorem polyBounded_mul {q r : ℕ → ℝ} (hq : PolyBounded q) (hr : PolyBounded r) :
    PolyBounded (fun lam => q lam * r lam) := by
  obtain ⟨c₁, k₁, hc₁, h₁⟩ := hq.nonneg_bound
  obtain ⟨c₂, k₂, -, h₂⟩ := hr.nonneg_bound
  refine ⟨c₁ * c₂, k₁ + k₂, fun lam => ?_⟩
  calc |q lam * r lam| = |q lam| * |r lam| := abs_mul _ _
    _ ≤ (c₁ * ((lam : ℝ) + 1) ^ k₁) * (c₂ * ((lam : ℝ) + 1) ^ k₂) :=
        mul_le_mul (h₁ lam) (h₂ lam) (abs_nonneg _) (mul_nonneg hc₁ (by positivity))
    _ = c₁ * c₂ * ((lam : ℝ) + 1) ^ (k₁ + k₂) := by ring

/-- The identity sequence is polynomially bounded. -/
theorem polyBounded_id : PolyBounded (fun lam => (lam : ℝ)) :=
  ⟨1, 1, fun lam => by
    show |(lam : ℝ)| ≤ 1 * ((lam : ℝ) + 1) ^ 1
    rw [abs_of_nonneg (show (0 : ℝ) ≤ lam by positivity), one_mul, pow_one]
    linarith⟩

theorem negl_mul_poly {f : ℕ → ℝ} (hf : Negligible f) (j : ℕ) :
    Negligible (fun lam => f lam * ((lam : ℝ) + 1) ^ j) :=
  negl_mul_polyBounded hf (polyBounded_pow j)

/-- Exponential decay `(1/2)^lam` is negligible. -/
theorem negl_exp_decay : Negligible (fun lam => (1 / 2 : ℝ) ^ lam) := by
  intro k
  have hT : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hT.comp (Filter.tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  refine ⟨N, fun lam hlam => ?_⟩
  have h : ((lam + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (lam + 1) < 1 / 2 := hN lam hlam
  rw [Nat.cast_add_one, div_lt_iff₀ (show (0 : ℝ) < 2 ^ (lam + 1) by positivity)] at h
  have hX : ((lam : ℝ) + 1) ^ k ≤ 2 ^ lam := by
    have e : (1 / 2 : ℝ) * 2 ^ (lam + 1) = 2 ^ lam := by ring
    linarith
  show |(1 / 2 : ℝ) ^ lam| * ((lam : ℝ) + 1) ^ k ≤ 1
  rw [abs_of_nonneg (show (0 : ℝ) ≤ (1 / 2) ^ lam by positivity), one_div_pow,
    div_mul_eq_mul_div, one_mul, div_le_one (show (0 : ℝ) < 2 ^ lam by positivity)]
  exact hX

/-- A sequence reaching `c / (lam + 1) ^ k` infinitely often, for some `c > 0`, is not
negligible. -/
theorem not_negl_of_io_inv_poly {f : ℕ → ℝ} {c : ℝ} {k : ℕ} (hc : 0 < c)
    (hio : ∀ N : ℕ, ∃ lam, N ≤ lam ∧ c ≤ |f lam| * ((lam : ℝ) + 1) ^ k) : ¬ Negligible f := by
  intro hf
  obtain ⟨N, hN⟩ := hf.absorb (2 / c) k
  obtain ⟨lam, hlam, hge⟩ := hio N
  have h1 := hN lam hlam
  have h2 : (2 / c) * c ≤ (2 / c) * (|f lam| * ((lam : ℝ) + 1) ^ k) :=
    mul_le_mul_of_nonneg_left hge (div_pos (by norm_num) hc).le
  have hc' : c ≠ 0 := hc.ne'
  have h3 : (2 / c) * c = 2 := by field_simp
  linarith

/-- An inverse polynomial is not negligible. -/
theorem inv_poly_not_negl (k : ℕ) : ¬ Negligible (fun lam => (((lam : ℝ) + 1) ^ k)⁻¹) :=
  not_negl_of_io_inv_poly (c := 1) (k := k) one_pos fun N => ⟨N, le_refl N, by
    have h : (0 : ℝ) < ((N : ℝ) + 1) ^ k := by positivity
    exact le_of_eq (by rw [abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne'])⟩

/-! ## 2. Asymptotic computational indistinguishability -/

/-- `μ` and `ν` are asymptotically indistinguishable to the observer family `𝒟`: one negligible
tolerance bounds every observer's advantage at every size. -/
def AsympCompIndist {Y : ℕ → Type} [∀ lam, Fintype (Y lam)] (𝒟 : ∀ lam, Set (Y lam → Bool))
    (μ ν : ∀ lam, FinDist (Y lam)) : Prop :=
  ∃ ε : ℕ → ℝ, Negligible ε ∧ ∀ lam, CompIndist (𝒟 lam) (ε lam) (μ lam) (ν lam)

/-- On a finite carrier, a nonempty set of observers has one of largest advantage. -/
theorem exists_max_distinguisher {Y : Type} [Fintype Y] (𝒟 : Set (Y → Bool)) (h𝒟 : 𝒟.Nonempty)
    (μ ν : FinDist Y) : ∃ D ∈ 𝒟, ∀ D' ∈ 𝒟, distAdv μ ν D' ≤ distAdv μ ν D := by
  classical
  obtain ⟨D₀, hD₀⟩ := h𝒟
  obtain ⟨D, hDs, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun D => D ∈ 𝒟))
    (fun D => distAdv μ ν D) ⟨D₀, by simp [hD₀]⟩
  refine ⟨D, (Finset.mem_filter.mp hDs).2, fun D' hD' => hmax D' ?_⟩
  simp [hD']

/-- **Selection form.** For nonempty observer sets, asymptotic indistinguishability is the same as
negligible advantage along every selection of one observer per size. -/
theorem asympCompIndist_iff_forall_selection {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    {𝒟 : ∀ lam, Set (Y lam → Bool)} {μ ν : ∀ lam, FinDist (Y lam)}
    (hNe : ∀ lam, (𝒟 lam).Nonempty) :
    AsympCompIndist 𝒟 μ ν ↔
      ∀ D : ∀ lam, Y lam → Bool, (∀ lam, D lam ∈ 𝒟 lam) →
        Negligible (fun lam => distAdv (μ lam) (ν lam) (D lam)) := by
  constructor
  · rintro ⟨ε, hε, hI⟩ D hD
    exact negl_nonneg_of_le hε (fun lam => distAdv_nonneg _ _ _)
      (fun lam => hI lam (D lam) (hD lam))
  · intro hSel
    choose D hD hmax using fun lam => exists_max_distinguisher (𝒟 lam) (hNe lam) (μ lam) (ν lam)
    exact ⟨fun lam => distAdv (μ lam) (ν lam) (D lam), hSel D hD,
      fun lam D' hD' => hmax lam D' hD'⟩

theorem asympCompIndist_triangle {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    {𝒟 : ∀ lam, Set (Y lam → Bool)} {μ ρ ν : ∀ lam, FinDist (Y lam)}
    (h₁ : AsympCompIndist 𝒟 μ ρ) (h₂ : AsympCompIndist 𝒟 ρ ν) : AsympCompIndist 𝒟 μ ν := by
  obtain ⟨ε₁, hε₁, hI₁⟩ := h₁
  obtain ⟨ε₂, hε₂, hI₂⟩ := h₂
  exact ⟨fun lam => ε₁ lam + ε₂ lam, negl_add hε₁ hε₂,
    fun lam => compIndist_triangle (hI₁ lam) (hI₂ lam)⟩

theorem asympCompIndist_postprocess {X Y : ℕ → Type} [∀ lam, Fintype (X lam)]
    [∀ lam, Fintype (Y lam)] (f : ∀ lam, X lam → Y lam)
    {𝒟 : ∀ lam, Set (X lam → Bool)} {𝒟' : ∀ lam, Set (Y lam → Bool)}
    (hPull : ∀ lam, ∀ D ∈ 𝒟' lam, (fun x => D (f lam x)) ∈ 𝒟 lam)
    {μ ν : ∀ lam, FinDist (X lam)} (h : AsympCompIndist 𝒟 μ ν) :
    AsympCompIndist 𝒟' (fun lam => pushforward (f lam) (μ lam))
      (fun lam => pushforward (f lam) (ν lam)) := by
  obtain ⟨ε, hε, hI⟩ := h
  exact ⟨ε, hε, fun lam => compIndist_postprocess (f lam) (hPull lam) (hI lam)⟩

/-- Against every observer, asymptotic indistinguishability is negligible total variation. -/
theorem asympCompIndist_univ_iff {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    (μ ν : ∀ lam, FinDist (Y lam)) :
    AsympCompIndist (fun _ => Set.univ) μ ν ↔ Negligible (fun lam => tvDist (μ lam) (ν lam)) := by
  constructor
  · rintro ⟨ε, hε, hI⟩
    exact negl_nonneg_of_le hε (fun lam => tvDist_nonneg _ _)
      (fun lam => (unbounded_compIndist_iff_tvDist_le _ _ _).mp (hI lam))
  · intro h
    exact ⟨_, h, fun lam => (unbounded_compIndist_iff_tvDist_le _ _ _).mpr le_rfl⟩

/-! ## 3. Hybrids -/

/-- **Hybrid chain.** If each of `q` consecutive steps is within `ε`, the ends are within
`q * ε`. -/
theorem compIndist_chain {Y : Type} [Fintype Y] {𝒟 : Set (Y → Bool)} {ε : ℝ}
    (H : ℕ → FinDist Y) :
    ∀ q : ℕ, (∀ i < q, CompIndist 𝒟 ε (H i) (H (i + 1))) → CompIndist 𝒟 (q * ε) (H 0) (H q) := by
  intro q
  induction q with
  | zero =>
    intro _ D _
    simp [distAdv_self]
  | succ q ih =>
    intro h
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := compIndist_triangle h1 (h q (Nat.lt_succ_self q))
    intro D hD
    have e : ((q + 1 : ℕ) : ℝ) * ε = (q : ℝ) * ε + ε := by push_cast; ring
    rw [e]
    exact h2 D hD

/-- **Polynomial hybrid.** Polynomially many steps, each within one negligible `ε`, give
asymptotically indistinguishable ends. -/
theorem asympCompIndist_poly_hybrid {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    {𝒟 : ∀ lam, Set (Y lam → Bool)} (H : ∀ lam, ℕ → FinDist (Y lam)) (q : ℕ → ℕ)
    (hq : PolyBounded (fun lam => (q lam : ℝ))) (ε : ℕ → ℝ) (hε : Negligible ε)
    (hStep : ∀ lam, ∀ i < q lam, CompIndist (𝒟 lam) (ε lam) (H lam i) (H lam (i + 1))) :
    AsympCompIndist 𝒟 (fun lam => H lam 0) (fun lam => H lam (q lam)) :=
  ⟨fun lam => ε lam * q lam, negl_mul_polyBounded hε hq, fun lam D hD => by
    show distAdv (H lam 0) (H lam (q lam)) D ≤ ε lam * (q lam : ℝ)
    rw [mul_comm]
    exact compIndist_chain (H lam) (q lam) (hStep lam) D hD⟩

/-- A Bernoulli law on `Bool`: `true` with weight `p`. -/
noncomputable def bernDist (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FinDist Bool where
  w b := cond b p (1 - p)
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr h1
    · exact h0
  sum_eq_one := by
    rw [Fintype.sum_bool]
    show p + (1 - p) = 1
    ring

theorem tvDist_bernDist (p p' : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (h0' : 0 ≤ p') (h1' : p' ≤ 1) :
    tvDist (bernDist p h0 h1) (bernDist p' h0' h1') = |p - p'| := by
  unfold ObservationalFidelity.tvDist FiniteProb.tvDist
  rw [Fintype.sum_bool]
  show (1 / 2 : ℝ) * (|p - p'| + |(1 - p) - (1 - p')|) = |p - p'|
  rw [show (1 - p) - (1 - p') = -(p - p') by ring, abs_neg]
  ring

noncomputable def bernZero : FinDist Bool := bernDist 0 le_rfl zero_le_one

noncomputable def bernOne : FinDist Bool := bernDist 1 zero_le_one le_rfl

theorem tvDist_bernZero_bernOne : tvDist bernZero bernOne = 1 := by
  unfold bernZero bernOne
  rw [tvDist_bernDist]
  norm_num

/-- Hybrid `i` at size `lam`: the point law at `false` before step `lam`, at `true` from it. -/
noncomputable def switchHybrid (lam i : ℕ) : FinDist Bool :=
  if lam ≤ i then bernOne else bernZero

/-- **Wall: uniformity is needed.** Along `switchHybrid`, every fixed step `i` is asymptotically
indistinguishable (its gap vanishes for `lam ≥ i + 2`), and the number of steps `lam` is
polynomial (`polyBounded_id`); yet the ends, at distance `1`, are not. -/
theorem hybrid_uniformity_necessary_wall :
    (∀ i : ℕ, AsympCompIndist (Y := fun _ => Bool) (fun _ => Set.univ)
      (fun lam => switchHybrid lam i) (fun lam => switchHybrid lam (i + 1))) ∧
    ¬ AsympCompIndist (Y := fun _ => Bool) (fun _ => Set.univ)
      (fun lam => switchHybrid lam 0) (fun lam => switchHybrid lam lam) := by
  refine ⟨fun i => ⟨fun lam => tvDist (switchHybrid lam i) (switchHybrid lam (i + 1)), ?_,
    fun lam => ?_⟩, ?_⟩
  · refine negl_of_eventually_zero (i + 2) (fun lam hlam => ?_)
    show tvDist (switchHybrid lam i) (switchHybrid lam (i + 1)) = 0
    unfold switchHybrid
    rw [if_neg (show ¬ lam ≤ i by omega), if_neg (show ¬ lam ≤ i + 1 by omega)]
    exact tvDist_self _
  · exact (unbounded_compIndist_iff_tvDist_le _ _ _).mpr le_rfl
  · rintro ⟨ε, hε, hI⟩
    refine not_negl_of_io_inv_poly (c := 1) (k := 0) one_pos
      (fun N => ⟨N + 1, Nat.le_succ N, ?_⟩) hε
    have hT : tvDist (switchHybrid (N + 1) 0) (switchHybrid (N + 1) (N + 1)) ≤ ε (N + 1) :=
      (unbounded_compIndist_iff_tvDist_le _ _ _).mp (hI (N + 1))
    have h1 : tvDist (switchHybrid (N + 1) 0) (switchHybrid (N + 1) (N + 1)) = 1 := by
      unfold switchHybrid
      rw [if_neg (show ¬ N + 1 ≤ 0 by omega), if_pos (le_refl (N + 1))]
      exact tvDist_bernZero_bernOne
    rw [h1] at hT
    rw [pow_zero, mul_one]
    exact le_trans hT (le_abs_self _)

/-- `min i (2 ^ lam) / 2 ^ lam`: a ramp from `0` to `1` in `2 ^ lam` equal steps. -/
noncomputable def rampProb (lam i : ℕ) : ℝ :=
  ((min i (2 ^ lam) : ℕ) : ℝ) / 2 ^ lam

theorem rampProb_nonneg (lam i : ℕ) : 0 ≤ rampProb lam i := by
  unfold rampProb
  positivity

theorem rampProb_le_one (lam i : ℕ) : rampProb lam i ≤ 1 := by
  unfold rampProb
  rw [div_le_one (show (0 : ℝ) < 2 ^ lam by positivity)]
  exact_mod_cast min_le_right i (2 ^ lam)

/-- Hybrid `i` at size `lam`: `Bern(min i 2^lam / 2^lam)`. -/
noncomputable def rampDist (lam i : ℕ) : FinDist Bool :=
  bernDist (rampProb lam i) (rampProb_nonneg lam i) (rampProb_le_one lam i)

theorem tvDist_rampDist_step (lam i : ℕ) :
    tvDist (rampDist lam i) (rampDist lam (i + 1)) ≤ (1 / 2 : ℝ) ^ lam := by
  unfold rampDist
  rw [tvDist_bernDist]
  unfold rampProb
  have hpos : (0 : ℝ) < 2 ^ lam := by positivity
  rcases Nat.lt_or_ge i (2 ^ lam) with h | h
  · rw [min_eq_left h.le, min_eq_left (show i + 1 ≤ 2 ^ lam from h), ← sub_div, abs_div,
      abs_of_pos hpos]
    push_cast
    rw [show (i : ℝ) - (i + 1) = -1 by ring, abs_neg, abs_one, one_div_pow]
  · rw [min_eq_right h, min_eq_right (show 2 ^ lam ≤ i + 1 by omega), sub_self, abs_zero]
    positivity

theorem tvDist_rampDist_ends (lam : ℕ) :
    tvDist (rampDist lam 0) (rampDist lam (2 ^ lam)) = 1 := by
  unfold rampDist
  rw [tvDist_bernDist]
  unfold rampProb
  rw [min_eq_left (Nat.zero_le _), min_self]
  have hpos : (2 : ℝ) ^ lam ≠ 0 := by positivity
  rw [Nat.cast_zero, zero_div, zero_sub, Nat.cast_pow, Nat.cast_ofNat, div_self hpos,
    abs_neg, abs_one]

/-- **Wall: polynomial length is needed.** Along `rampDist`, every step is within the negligible
`(1/2)^lam` against every observer (`negl_exp_decay`), uniformly in the step; yet after `2 ^ lam`
steps the ends, at distance `1`, are not asymptotically indistinguishable. -/
theorem hybrid_poly_length_necessary_wall :
    (∀ lam i : ℕ, CompIndist Set.univ ((1 / 2 : ℝ) ^ lam) (rampDist lam i) (rampDist lam (i + 1))) ∧
    ¬ AsympCompIndist (Y := fun _ => Bool) (fun _ => Set.univ)
      (fun lam => rampDist lam 0) (fun lam => rampDist lam (2 ^ lam)) := by
  refine ⟨fun lam i => (unbounded_compIndist_iff_tvDist_le _ _ _).mpr (tvDist_rampDist_step lam i),
    ?_⟩
  rintro ⟨ε, hε, hI⟩
  refine not_negl_of_io_inv_poly (c := 1) (k := 0) one_pos (fun N => ⟨N, le_refl N, ?_⟩) hε
  have hT : tvDist (rampDist N 0) (rampDist N (2 ^ N)) ≤ ε N :=
    (unbounded_compIndist_iff_tvDist_le _ _ _).mp (hI N)
  rw [tvDist_rampDist_ends] at hT
  rw [pow_zero, mul_one]
  exact le_trans hT (le_abs_self _)

/-! ## 4. Many independent samples -/

/-- The point law on the single map `Fin 0 → Y`. -/
noncomputable def unitPiDist (Y : Type) [Fintype Y] : FinDist (Fin 0 → Y) where
  w _ := 1
  nonneg _ := zero_le_one
  sum_eq_one := by simp

/-- Independent samples from `μ 0, …, μ (q - 1)`, built one coordinate at a time. -/
noncomputable def piDist {Y : Type} [Fintype Y] :
    (q : ℕ) → (Fin q → FinDist Y) → FinDist (Fin q → Y)
  | 0, _ => unitPiDist Y
  | q + 1, μ =>
    pushforward (fun p : Y × (Fin q → Y) => (Fin.cons p.1 p.2 : Fin (q + 1) → Y))
      (FiniteProb.prodDist (μ 0) (piDist q (fun i => μ i.succ)))

/-- `q` independent samples from `μ`. -/
noncomputable def iidDist {Y : Type} [Fintype Y] (q : ℕ) (μ : FinDist Y) : FinDist (Fin q → Y) :=
  piDist q (fun _ => μ)

theorem iidDist_zero {Y : Type} [Fintype Y] (μ : FinDist Y) : iidDist 0 μ = unitPiDist Y :=
  rfl

theorem iidDist_succ {Y : Type} [Fintype Y] (q : ℕ) (μ : FinDist Y) :
    iidDist (q + 1) μ =
      pushforward (fun p : Y × (Fin q → Y) => (Fin.cons p.1 p.2 : Fin (q + 1) → Y))
        (FiniteProb.prodDist μ (iidDist q μ)) :=
  rfl

/-- Observers on `q` samples whose restriction to any one coordinate, the others fixed, lies in
`𝒟₁`. -/
def OneSlot {Y : Type} (𝒟₁ : Set (Y → Bool)) (q : ℕ) : Set ((Fin q → Y) → Bool) :=
  {D | ∀ (i : Fin q) (z : Fin q → Y), (fun y => D (Function.update z i y)) ∈ 𝒟₁}

theorem mem_oneSlot {Y : Type} {𝒟₁ : Set (Y → Bool)} {q : ℕ} {D : (Fin q → Y) → Bool} :
    D ∈ OneSlot 𝒟₁ q ↔ ∀ (i : Fin q) (z : Fin q → Y), (fun y => D (Function.update z i y)) ∈ 𝒟₁ :=
  Iff.rfl

theorem acceptProb_prodDist_left {Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂] (μ₁ : FinDist Y₁)
    (μ₂ : FinDist Y₂) (D : Y₁ × Y₂ → Bool) :
    acceptProb (FiniteProb.prodDist μ₁ μ₂) D =
      ∑ y₁, μ₁.w y₁ * acceptProb μ₂ (fun y₂ => D (y₁, y₂)) := by
  unfold acceptProb
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  show (if D (y₁, y₂) = true then μ₁.w y₁ * μ₂.w y₂ else 0) =
    μ₁.w y₁ * (if D (y₁, y₂) = true then μ₂.w y₂ else 0)
  cases D (y₁, y₂) <;> simp

theorem acceptProb_prodDist_right {Y₁ Y₂ : Type} [Fintype Y₁] [Fintype Y₂] (μ₁ : FinDist Y₁)
    (μ₂ : FinDist Y₂) (D : Y₁ × Y₂ → Bool) :
    acceptProb (FiniteProb.prodDist μ₁ μ₂) D =
      ∑ y₂, μ₂.w y₂ * acceptProb μ₁ (fun y₁ => D (y₁, y₂)) := by
  rw [acceptProb_prodDist_left]
  unfold acceptProb
  calc ∑ y₁, μ₁.w y₁ * ∑ y₂, (if D (y₁, y₂) = true then μ₂.w y₂ else 0)
      = ∑ y₁, ∑ y₂, (if D (y₁, y₂) = true then μ₁.w y₁ * μ₂.w y₂ else 0) := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        cases D (y₁, y₂) <;> simp
    _ = ∑ y₂, ∑ y₁, (if D (y₁, y₂) = true then μ₁.w y₁ * μ₂.w y₂ else 0) := Finset.sum_comm
    _ = ∑ y₂, μ₂.w y₂ * ∑ y₁, (if D (y₁, y₂) = true then μ₁.w y₁ else 0) := by
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        cases D (y₁, y₂) <;> simp [mul_comm]

/-- A weighted average of numbers each at most `ε` in size is at most `ε` in size. -/
theorem abs_weighted_sum_le {Z : Type} [Fintype Z] (ρ : FinDist Z) (a : Z → ℝ) {ε : ℝ}
    (h : ∀ z, |a z| ≤ ε) : |∑ z, ρ.w z * a z| ≤ ε :=
  calc |∑ z, ρ.w z * a z| ≤ ∑ z, |ρ.w z * a z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, ρ.w z * |a z| :=
        Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg (ρ.nonneg z)]
    _ ≤ ∑ z, ρ.w z * ε :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (ρ.nonneg z)
    _ = ε := by rw [← Finset.sum_mul, ρ.sum_eq_one, one_mul]

theorem distAdv_pushforward {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y)
    (μ ν : FinDist X) (D : Y → Bool) :
    distAdv (pushforward f μ) (pushforward f ν) D = distAdv μ ν (fun x => D (f x)) := by
  unfold distAdv
  rw [acceptProb_pushforward, acceptProb_pushforward]

/-- Changing the left factor of a product: the advantage is at most the worst advantage of the
left laws with the right coordinate fixed. -/
theorem distAdv_prod_left_le {Y Z : Type} [Fintype Y] [Fintype Z] (μ ν : FinDist Y)
    (ρ : FinDist Z) (D : Y × Z → Bool) {ε : ℝ}
    (h : ∀ z, distAdv μ ν (fun y => D (y, z)) ≤ ε) :
    distAdv (FiniteProb.prodDist μ ρ) (FiniteProb.prodDist ν ρ) D ≤ ε := by
  unfold distAdv
  rw [acceptProb_prodDist_right, acceptProb_prodDist_right, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact abs_weighted_sum_le ρ _ h

/-- Changing the right factor of a product, symmetrically. -/
theorem distAdv_prod_right_le {Y Z : Type} [Fintype Y] [Fintype Z] (μ ν : FinDist Z)
    (ρ : FinDist Y) (D : Y × Z → Bool) {ε : ℝ}
    (h : ∀ y, distAdv μ ν (fun z => D (y, z)) ≤ ε) :
    distAdv (FiniteProb.prodDist ρ μ) (FiniteProb.prodDist ρ ν) D ≤ ε := by
  unfold distAdv
  rw [acceptProb_prodDist_left, acceptProb_prodDist_left, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact abs_weighted_sum_le ρ _ h

/-- **Many samples.** If one sample of `μ` and one of `ν` are `(𝒟₁, ε)`-indistinguishable, then
`q` independent samples are `q * ε`-indistinguishable to every observer whose one-coordinate
restrictions lie in `𝒟₁`. -/
theorem compIndist_iid {Y : Type} [Fintype Y] {𝒟₁ : Set (Y → Bool)} {ε : ℝ}
    {μ ν : FinDist Y} (h : CompIndist 𝒟₁ ε μ ν) :
    ∀ q : ℕ, CompIndist (OneSlot 𝒟₁ q) (q * ε) (iidDist q μ) (iidDist q ν) := by
  intro q
  induction q with
  | zero =>
    intro D _
    rw [iidDist_zero, iidDist_zero, distAdv_self]
    simp
  | succ q ih =>
    intro D hD
    obtain ⟨y₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ y : Y, μ.w y ≠ 0 by rw [μ.sum_eq_one]; exact one_ne_zero)
    have hslot0 : ∀ z : Fin q → Y, (fun y => D (Fin.cons y z : Fin (q + 1) → Y)) ∈ 𝒟₁ := by
      intro z
      have e : (fun y => D (Fin.cons y z : Fin (q + 1) → Y)) =
          (fun y => D (Function.update (Fin.cons y₀ z : Fin (q + 1) → Y) 0 y)) :=
        funext fun y => by rw [Fin.update_cons_zero]
      exact Eq.mpr (congrArg (fun g => g ∈ 𝒟₁) e) ((mem_oneSlot.mp hD) 0 (Fin.cons y₀ z))
    have hslotS : ∀ y : Y, (fun z => D (Fin.cons y z : Fin (q + 1) → Y)) ∈ OneSlot 𝒟₁ q := by
      intro y
      rw [mem_oneSlot]
      intro i z
      have e : (fun y' => D (Fin.cons y (Function.update z i y') : Fin (q + 1) → Y)) =
          (fun y' => D (Function.update (Fin.cons y z : Fin (q + 1) → Y) i.succ y')) :=
        funext fun y' => by rw [Fin.cons_update]
      exact Eq.mpr (congrArg (fun g => g ∈ 𝒟₁) e) ((mem_oneSlot.mp hD) i.succ (Fin.cons y z))
    rw [iidDist_succ, iidDist_succ, distAdv_pushforward]
    have h1 : distAdv (FiniteProb.prodDist μ (iidDist q μ)) (FiniteProb.prodDist ν (iidDist q μ))
        (fun p : Y × (Fin q → Y) => D (Fin.cons p.1 p.2 : Fin (q + 1) → Y)) ≤ ε :=
      distAdv_prod_left_le μ ν (iidDist q μ) _ (fun z => h _ (hslot0 z))
    have h2 : distAdv (FiniteProb.prodDist ν (iidDist q μ)) (FiniteProb.prodDist ν (iidDist q ν))
        (fun p : Y × (Fin q → Y) => D (Fin.cons p.1 p.2 : Fin (q + 1) → Y)) ≤ (q : ℝ) * ε :=
      distAdv_prod_right_le (iidDist q μ) (iidDist q ν) ν _ (fun y => ih _ (hslotS y))
    have e : ((q + 1 : ℕ) : ℝ) * ε = ε + (q : ℝ) * ε := by push_cast; ring
    rw [e]
    exact le_trans (distAdv_triangle _ _ _ _) (add_le_add h1 h2)

/-- **Polynomially many samples.** Asymptotic indistinguishability of single samples passes to
polynomially many independent samples, for observers whose one-coordinate restrictions lie in
the base family. -/
theorem asympCompIndist_poly_iid {Y : ℕ → Type} [∀ lam, Fintype (Y lam)]
    {𝒟₁ : ∀ lam, Set (Y lam → Bool)} {μ ν : ∀ lam, FinDist (Y lam)}
    (h : AsympCompIndist 𝒟₁ μ ν) (q : ℕ → ℕ) (hq : PolyBounded (fun lam => (q lam : ℝ))) :
    AsympCompIndist (Y := fun lam => Fin (q lam) → Y lam)
      (fun lam => OneSlot (𝒟₁ lam) (q lam))
      (fun lam => iidDist (q lam) (μ lam)) (fun lam => iidDist (q lam) (ν lam)) := by
  obtain ⟨ε, hε, hI⟩ := h
  exact ⟨fun lam => ε lam * q lam, negl_mul_polyBounded hε hq, fun lam D hD => by
    show distAdv _ _ D ≤ ε lam * (q lam : ℝ)
    rw [mul_comm]
    exact compIndist_iid (hI lam) (q lam) D hD⟩

/-! ## 5. Witnesses -/

theorem half_pow_succ_le_half (lam : ℕ) : (1 / 2 : ℝ) ^ (lam + 1) ≤ 1 / 2 := by
  rw [pow_succ]
  have h : (1 / 2 : ℝ) ^ lam ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- The fair coin. -/
noncomputable def bernHalf : FinDist Bool := bernDist (1 / 2) (by norm_num) (by norm_num)

/-- The coin tilted by `(1/2)^(lam+1)`. -/
noncomputable def bernTilt (lam : ℕ) : FinDist Bool :=
  bernDist (1 / 2 + (1 / 2) ^ (lam + 1)) (by positivity)
    (by have := half_pow_succ_le_half lam; linarith)

/-- The coin tilted by `1 / (2 (lam + 1))`. -/
noncomputable def bernInv (lam : ℕ) : FinDist Bool :=
  bernDist (1 / 2 + 1 / (2 * ((lam : ℝ) + 1))) (by positivity) (by
    have h : 1 / (2 * ((lam : ℝ) + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (0 : ℝ) ≤ lam := by positivity
        linarith)
    linarith)

theorem tvDist_bernHalf_bernTilt (lam : ℕ) :
    tvDist bernHalf (bernTilt lam) = (1 / 2 : ℝ) ^ (lam + 1) := by
  unfold bernHalf bernTilt
  rw [tvDist_bernDist,
    show (1 / 2 : ℝ) - (1 / 2 + (1 / 2) ^ (lam + 1)) = -((1 / 2) ^ (lam + 1)) by ring,
    abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ (1 / 2) ^ (lam + 1) by positivity)]

theorem tvDist_bernHalf_bernInv (lam : ℕ) :
    tvDist bernHalf (bernInv lam) = 1 / (2 * ((lam : ℝ) + 1)) := by
  unfold bernHalf bernInv
  rw [tvDist_bernDist,
    show (1 / 2 : ℝ) - (1 / 2 + 1 / (2 * ((lam : ℝ) + 1))) = -(1 / (2 * ((lam : ℝ) + 1))) by ring,
    abs_neg, abs_of_pos (show (0 : ℝ) < 1 / (2 * ((lam : ℝ) + 1)) by positivity)]

/-- **Witness: exponential tilt hides.** The coin tilted by `(1/2)^(lam+1)` is asymptotically
indistinguishable from the fair coin against every observer. -/
theorem bern_exp_decay_asympIndist :
    AsympCompIndist (Y := fun _ => Bool) (fun _ => Set.univ) (fun _ => bernHalf) bernTilt := by
  refine ⟨fun lam => (1 / 2 : ℝ) ^ (lam + 1), ?_, fun lam => ?_⟩
  · exact negl_nonneg_of_le negl_exp_decay (fun lam => by positivity) (fun lam => by
      rw [pow_succ]
      have : (0 : ℝ) ≤ (1 / 2) ^ lam := by positivity
      linarith)
  · exact (unbounded_compIndist_iff_tvDist_le _ _ _).mpr (le_of_eq (tvDist_bernHalf_bernTilt lam))

/-- **Witness: inverse-polynomial tilt shows.** The coin tilted by `1 / (2 (lam + 1))` is not
asymptotically indistinguishable from the fair coin against every observer. -/
theorem bern_inv_poly_not_asympIndist :
    ¬ AsympCompIndist (Y := fun _ => Bool) (fun _ => Set.univ) (fun _ => bernHalf) bernInv := by
  rintro ⟨ε, hε, hI⟩
  have hT : ∀ lam : ℕ, 1 / (2 * ((lam : ℝ) + 1)) ≤ ε lam := fun lam => by
    have h : tvDist bernHalf (bernInv lam) ≤ ε lam :=
      (unbounded_compIndist_iff_tvDist_le _ _ _).mp (hI lam)
    rw [tvDist_bernHalf_bernInv] at h
    exact h
  have h2 : Negligible (fun lam => ε lam * 2) := negl_mul_polyBounded hε (polyBounded_const 2)
  refine inv_poly_not_negl 1 (negl_nonneg_of_le h2 (fun lam => by positivity) (fun lam => ?_))
  have hpos : (0 : ℝ) < (lam : ℝ) + 1 := by positivity
  have h1 := hT lam
  rw [div_le_iff₀ (show (0 : ℝ) < 2 * ((lam : ℝ) + 1) by positivity)] at h1
  rw [pow_one, inv_eq_one_div, div_le_iff₀ hpos, mul_assoc]
  exact h1

/-- The uniform law on `m` bits gives each string weight `1 / 2 ^ m`. -/
theorem unifDist_bits_w (m : ℕ) (y : Fin m → Bool) :
    (unifDist (Fin m → Bool)).w y = 1 / 2 ^ m := by
  have hc : Fintype.card (Fin m → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcR : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by exact_mod_cast hc
  show (1 : ℝ) / (Fintype.card (Fin m → Bool) : ℝ) = 1 / 2 ^ m
  rw [hcR]

/-- An observer always accepting on the law's carrier accepts with probability `1`. -/
theorem acceptProb_of_forall_true {Y : Type} [Fintype Y] (μ : FinDist Y) (D : Y → Bool)
    (h : ∀ y, D y = true) : acceptProb μ D = 1 := by
  unfold acceptProb
  calc (∑ y : Y, if D y = true then μ.w y else 0) = ∑ y : Y, μ.w y :=
        Finset.sum_congr rfl fun y _ => by simp [h y]
    _ = 1 := μ.sum_eq_one

/-- An observer accepting only inside `S` accepts uniform bit strings with probability at most
`|S| / 2 ^ m`. -/
theorem acceptProb_unif_le_card {m : ℕ} (D : (Fin m → Bool) → Bool) (S : Finset (Fin m → Bool))
    (hS : ∀ y, D y = true → y ∈ S) :
    acceptProb (unifDist (Fin m → Bool)) D ≤ (S.card : ℝ) / 2 ^ m := by
  unfold acceptProb
  calc (∑ y : Fin m → Bool, if D y = true then (unifDist (Fin m → Bool)).w y else 0)
      ≤ ∑ y : Fin m → Bool, if y ∈ S then (1 : ℝ) / 2 ^ m else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [unifDist_bits_w]
        by_cases hD : D y = true
        · simp [hD, hS y hD]
        · rw [if_neg hD]
          split_ifs
          · positivity
          · exact le_rfl
    _ = (S.card : ℝ) / 2 ^ m := by
        rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- The uniform law on `lam + 1` bits is the average of the two parity laws. -/
theorem unifDist_w_eq_avg (lam : ℕ) (x : Fin (lam + 1) → Bool) :
    (unifDist (Fin (lam + 1) → Bool)).w x =
      ((parityDist (lam + 1) (Nat.succ_pos lam) false).w x +
        (parityDist (lam + 1) (Nat.succ_pos lam) true).w x) / 2 := by
  rw [unifDist_bits_w]
  show (1 : ℝ) / 2 ^ (lam + 1) =
    ((if bitParity x = false then (1 : ℝ) / (2 ^ (lam + 1 - 1) : ℝ) else 0) +
      (if bitParity x = true then (1 : ℝ) / (2 ^ (lam + 1 - 1) : ℝ) else 0)) / 2
  rw [Nat.add_sub_cancel]
  cases bitParity x
  · rw [if_pos (rfl : false = false), if_neg (show ¬ (false = true) by decide)]
    ring
  · rw [if_neg (show ¬ (true = false) by decide), if_pos (rfl : true = true)]
    ring

theorem acceptProb_unif_eq_avg (lam : ℕ) (D : (Fin (lam + 1) → Bool) → Bool) :
    acceptProb (unifDist (Fin (lam + 1) → Bool)) D =
      (acceptProb (parityDist (lam + 1) (Nat.succ_pos lam) false) D +
        acceptProb (parityDist (lam + 1) (Nat.succ_pos lam) true) D) / 2 := by
  unfold acceptProb
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [unifDist_w_eq_avg]
  cases D x <;> simp

/-- The one-bit stretch law: commit `false` under `parityBoundedCommit lam` with a uniform
`lam`-bit seed, giving `lam + 1` bits. -/
noncomputable def stretchGenDist (lam : ℕ) : FinDist (Fin (lam + 1) → Bool) :=
  commitDist (parityBoundedCommit lam) false

theorem stretchGenDist_eq_pushforward (lam : ℕ) :
    stretchGenDist lam =
      pushforward ((parityBoundedCommit lam).commit false) (unifDist (Fin lam → Bool)) :=
  rfl

/-- **Witness: the stretch fools bounded observers.** Every observer reading at most `lam` of the
`lam + 1` output bits has advantage exactly `0` between the stretch law and uniform bits. -/
theorem parity_stretch_fools_bounded_observers (lam : ℕ) :
    CompIndist (QueryBounded (lam + 1) lam) 0 (stretchGenDist lam)
      (unifDist (Fin (lam + 1) → Bool)) := by
  intro D hD
  have hW := (parity_steganography_wall (n := lam + 1) (Nat.succ_pos lam)).2.1 D
    (by simpa using hD)
  have h0 := abs_nonpos_iff.mp hW
  unfold stretchGenDist
  rw [commitDist_parityBoundedCommit_eq]
  unfold distAdv
  rw [acceptProb_unif_eq_avg, abs_nonpos_iff]
  linarith

theorem parity_stretch_asympIndist :
    AsympCompIndist (Y := fun lam => Fin (lam + 1) → Bool) (fun lam => QueryBounded (lam + 1) lam)
      stretchGenDist (fun lam => unifDist (Fin (lam + 1) → Bool)) :=
  ⟨fun _ => 0, negl_zero, parity_stretch_fools_bounded_observers⟩

/-- **Wall: no stretch survives an unbounded observer.** For any map `G` from `s` bits to `n > s`
bits, the indicator of the range of `G` has advantage at least `1/2` between `G` of a uniform
seed and uniform `n` bits. -/
theorem no_stretch_generator_against_unbounded {s n : ℕ} (hsn : s < n)
    (G : (Fin s → Bool) → (Fin n → Bool)) :
    ∃ D ∈ (Set.univ : Set ((Fin n → Bool) → Bool)),
      1 / 2 ≤ distAdv (pushforward G (unifDist (Fin s → Bool))) (unifDist (Fin n → Bool)) D := by
  refine ⟨fun y => decide (y ∈ Finset.univ.image G), Set.mem_univ _, ?_⟩
  have hA : acceptProb (pushforward G (unifDist (Fin s → Bool)))
      (fun y => decide (y ∈ Finset.univ.image G)) = 1 := by
    rw [acceptProb_pushforward]
    exact acceptProb_of_forall_true _ _
      (fun r => decide_eq_true (Finset.mem_image_of_mem G (Finset.mem_univ r)))
  have hS : ((Finset.univ.image G).card : ℝ) ≤ 2 ^ s := by
    have h2 : (Finset.univ.image G).card ≤ 2 ^ s := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast h2
  have hB := acceptProb_unif_le_card (fun y => decide (y ∈ Finset.univ.image G))
    (Finset.univ.image G) (fun y hy => of_decide_eq_true hy)
  have hpow : (2 : ℝ) ^ s * 2 ≤ 2 ^ n := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show s + 1 ≤ n from hsn)
    rwa [pow_succ] at this
  have hB' : ((Finset.univ.image G).card : ℝ) / 2 ^ n ≤ 1 / 2 := by
    rw [div_le_iff₀ (show (0 : ℝ) < 2 ^ n by positivity)]
    linarith
  unfold distAdv
  rw [hA]
  exact le_trans (by linarith) (le_abs_self _)

/-- **Wall, witnessed: the bounded stretch is not a stretch against everyone.** The same
`stretchGenDist lam` that fools every `lam`-bit observer is separated from uniform bits with
advantage at least `1/2` by one observer with no bound. -/
theorem parity_stretch_unbounded_gap (lam : ℕ) :
    ∃ D ∈ (Set.univ : Set ((Fin (lam + 1) → Bool) → Bool)),
      1 / 2 ≤ distAdv (stretchGenDist lam) (unifDist (Fin (lam + 1) → Bool)) D := by
  rw [stretchGenDist_eq_pushforward]
  exact no_stretch_generator_against_unbounded (Nat.lt_succ_self lam) _

end PolyTimeOversight
