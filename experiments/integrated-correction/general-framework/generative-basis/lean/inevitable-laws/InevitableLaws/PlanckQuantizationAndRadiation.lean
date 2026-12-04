import OperationalSpace.DonskerVaradhan
import Becoming.Kernel.Modal
import QuantumOperatorLayer
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The oscillator has equally spaced levels measured from the ground state.
The three-dimensional mode density is normalized to ω². -/

namespace InevitableLaws

noncomputable section

open Filter Set MeasureTheory
open scoped Topology BigOperators

/-- Diagonal time evolution in a frequency eigenbasis. -/
def phaseFlow {n : Type*} [DecidableEq n] (ω : n → ℝ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal fun k => Complex.exp (-Complex.I * ((ω k * t : ℝ) : ℂ))

theorem phaseFlow_isUnitary {n : Type*} [Fintype n] [DecidableEq n] (ω : n → ℝ) (t : ℝ) :
    QuantumOperatorLayer.IsUnitary (phaseFlow ω t) := by
  constructor <;>
    simp only [phaseFlow, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one] <;>
    apply congrArg Matrix.diagonal <;> funext k <;>
    simp [← Complex.exp_conj, ← Complex.exp_add]

theorem phaseFlow_add {n : Type*} [Fintype n] [DecidableEq n] (ω : n → ℝ) (s t : ℝ) :
    phaseFlow ω (s + t) = phaseFlow ω s * phaseFlow ω t := by
  simp only [phaseFlow, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext k
  simp [mul_add, Complex.exp_add]

theorem phaseFlow_hasDerivAt_zero {n : Type*} [DecidableEq n] (ω : n → ℝ) (k : n) :
    HasDerivAt (fun t => phaseFlow ω t k k) (-Complex.I * (ω k : ℂ)) (0 : ℝ) := by
  have hfreq := ((hasDerivAt_id (0 : ℝ)).const_mul (ω k)).ofReal_comp
  have hd := (hfreq.const_mul (-Complex.I)).cexp
  simpa [phaseFlow] using hd

/-- Rescaling the generator into energy preserves the flow and every frequency ratio. -/
theorem energy_proportional_to_frequency {n : Type*} [DecidableEq n] (ω : n → ℝ)
    {hbar : ℝ} (hh : 0 < hbar) (j k : n) (t : ℝ) :
    let E := fun i => hbar * ω i
    E k = hbar * ω k ∧ phaseFlow (fun i => E i / hbar) t = phaseFlow ω t ∧
      E j / E k = ω j / ω k := by
  dsimp only
  exact ⟨rfl, by simp [mul_div_cancel_left₀ _ hh.ne'],
    mul_div_mul_left _ _ hh.ne'⟩

def planckPartition (β hbar ω : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(β * hbar * ω) * (n : ℝ))

def boseEinsteinOcc (β hbar ω : ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) * Real.exp (-(β * hbar * ω) * (n : ℝ))) / planckPartition β hbar ω

def planckMeanEnergy (β hbar ω : ℝ) : ℝ := hbar * ω * boseEinsteinOcc β hbar ω

theorem planckPartition_eq {β hbar ω : ℝ} (hb : 0 < β) (hh : 0 < hbar) (hw : 0 < ω) :
    planckPartition β hbar ω = 1 / (1 - Real.exp (-(β * hbar * ω))) := by
  simp only [planckPartition, mul_comm (-(β * hbar * ω)), Real.exp_nat_mul, one_div]
  have hx := mul_pos (mul_pos hb hh) hw
  exact tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))

theorem boseEinsteinOcc_eq {β hbar ω : ℝ} (hb : 0 < β) (hh : 0 < hbar) (hw : 0 < ω) :
    boseEinsteinOcc β hbar ω = 1 / (Real.exp (β * hbar * ω) - 1) := by
  have hx : 0 < β * hbar * ω := by positivity
  have hq := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hn : ‖Real.exp (-(β * hbar * ω))‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  rw [boseEinsteinOcc, planckPartition_eq hb hh hw]
  simp only [mul_comm (-(β * hbar * ω)), Real.exp_nat_mul]
  rw [tsum_coe_mul_geometric_of_norm_lt_one hn, Real.exp_neg]
  have he := Real.one_lt_exp_iff.mpr hx
  field_simp [ne_of_gt (sub_pos.mpr he), (Real.exp_pos (β * hbar * ω)).ne']

theorem planckMeanEnergy_eq {β hbar ω : ℝ} (hb : 0 < β) (hh : 0 < hbar) (hw : 0 < ω) :
    planckMeanEnergy β hbar ω = hbar * ω / (Real.exp (β * hbar * ω) - 1) := by
  rw [planckMeanEnergy, boseEinsteinOcc_eq hb hh hw, mul_one_div]

/-- Gibbs weights for levels 0 through N, with dimensionless spacing x. -/
def truncatedGibbs (N : ℕ) (x : ℝ) (i : Fin (N + 1)) : ℝ :=
  Real.exp (-x * i.val) / ∑ j : Fin (N + 1), Real.exp (-x * j.val)

/-- Negative mean oscillator energy plus Shannon entropy divided by β. -/
def oscillatorObjective {N : ℕ} (β hbar ω : ℝ) (p : Fin (N + 1) → ℝ) : ℝ :=
  (∑ i, p i * (-(hbar * ω * i.val))) - (1 / β) * ∑ i, p i * Real.log (p i)

open OperationalSpace.DonskerVaradhan

/-- The normalized Boltzmann weights maximize the physical objective, including over
simplex boundary points. The objective gap is exactly the scaled relative entropy. -/
theorem truncated_oscillator_gibbs_unique_optimum (N : ℕ) {β : ℝ} (hb : 0 < β)
    (hbar ω : ℝ) :
    let g := truncatedGibbs N (β * hbar * ω)
    IsSimplexDist Finset.univ g ∧ ∀ p, IsSimplexDist Finset.univ p →
      oscillatorObjective β hbar ω g - oscillatorObjective β hbar ω p =
        (1 / β) * Becoming.FreeEnergy.divergence Finset.univ p g ∧
      oscillatorObjective β hbar ω p ≤ oscillatorObjective β hbar ω g ∧
      (oscillatorObjective β hbar ω p = oscillatorObjective β hbar ω g ↔ p = g) := by
  let S : Finset (Fin (N + 1)) := Finset.univ
  let c : ℝ := 1 / (N + 1 : ℝ)
  let π : Fin (N + 1) → ℝ := fun _ => c
  let ℓ : Fin (N + 1) → ℝ := fun i => -(hbar * ω * i.val)
  have hc : 0 < c := by dsimp [c]; positivity
  have hπ : IsFullSupportPrior S π := by
    refine ⟨fun _ _ => hc, ?_⟩
    simp [π, S, c, (by positivity : (N : ℝ) + 1 ≠ 0)]
  have htilt : tiltedLaw S π ℓ β = truncatedGibbs N (β * hbar * ω) := by
    funext i
    have hw (j : Fin (N + 1)) : β * ℓ j = -(β * hbar * ω) * j.val := by dsimp [ℓ]; ring
    simp only [tiltedLaw, partitionFn, S, π, hw, truncatedGibbs, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc.ne'
  have hshift (p : Fin (N + 1) → ℝ) (hp : IsSimplexDist S p) :
      dvObjective S π ℓ β p = oscillatorObjective β hbar ω p + (1 / β) * Real.log c := by
    simp only [dvObjective, Becoming.FreeEnergy.divergence, π, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hp.2, one_mul, oscillatorObjective, S, ℓ]
    ring
  have hg := tiltedLaw_isSimplexDist S π ℓ β hπ
  rw [htilt] at hg
  refine ⟨hg, fun p hp => ?_⟩
  have hmax := dvObjective_tiltedLaw S π ℓ hπ hb
  have hgap := dv_gap_eq_kl S π ℓ p hπ hp hb
  have hle := dvObjective_le_riskSensitiveValue S π ℓ p hπ hp hb
  have heq := dvObjective_eq_riskSensitiveValue_iff S π ℓ p hπ hp hb
  rw [htilt, hshift _ hg] at hmax
  rw [← hmax, hshift _ hp, htilt] at hgap
  rw [← hmax, hshift _ hp] at hle
  rw [← hmax, hshift _ hp, htilt, add_left_inj] at heq
  exact ⟨by linarith, by linarith, heq.trans (by simp [S, funext_iff])⟩

/-- Convergence of the expected energy of the same finite Gibbs distributions. -/
theorem truncated_planck_tendsto_exact {β hbar ω : ℝ} (hb : 0 < β) (hh : 0 < hbar)
    (hw : 0 < ω) :
    Tendsto (fun N : ℕ => ∑ i : Fin (N + 1),
      hbar * ω * i.val * truncatedGibbs N (β * hbar * ω) i)
      atTop (𝓝 (planckMeanEnergy β hbar ω)) := by
  let q := Real.exp (-(β * hbar * ω))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (mul_pos hb hh) hw))
  have hnorm : ‖q‖ < 1 := by simpa [q, Real.norm_eq_abs] using hq
  have hden := hasSum_geometric_of_lt_one (r := q) (Real.exp_pos _).le hq
  have hnum := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hlim := (hnum.tendsto_sum_nat.div hden.tendsto_sum_nat
    (inv_ne_zero (sub_pos.mpr hq).ne')).const_mul (hbar * ω)
  have hsucc := hlim.comp (tendsto_add_atTop_nat 1)
  have hweight (j : ℕ) : Real.exp (-(β * hbar * ω) * j) = q ^ j := by
    rw [mul_comm, Real.exp_nat_mul]
  simp only [planckMeanEnergy, boseEinsteinOcc, planckPartition, hweight, hnum.tsum_eq,
    hden.tsum_eq]
  apply hsucc.congr
  intro N
  change hbar * ω * ((∑ j ∈ Finset.range (N + 1), (j : ℝ) * q ^ j) /
    ∑ j ∈ Finset.range (N + 1), q ^ j) = _
  simp only [truncatedGibbs, hweight, ← Fin.sum_univ_eq_sum_range]
  simp only [← mul_div_assoc, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]

theorem planck_classical_equipartition_limit {β ω : ℝ} (hb : 0 < β) (hw : 0 < ω) :
    Tendsto (fun hbar => planckMeanEnergy β hbar ω) (𝓝[>] 0) (𝓝 (1 / β)) := by
  have hd : HasDerivAt (fun h : ℝ => Real.exp (h * (β * ω))) (β * ω) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (β * ω)).exp)
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (fun t (ht : 0 < t) => ht.ne'))
  have hs' : Tendsto (fun h : ℝ => (Real.exp (h * (β * ω)) - 1) / h)
      (𝓝[>] 0) (𝓝 (β * ω)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hs
  have hdlim := (tendsto_const_nhds (x := ω)).div hs' (mul_pos hb hw).ne'
  rw [show (1 / β) = ω / (β * ω) by field_simp]
  apply hdlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [planckMeanEnergy_eq hb hh hw]
  rw [Pi.div_apply, div_div_eq_mul_div, show β * h * ω = h * (β * ω) by ring]
  ring

theorem planck_strictly_below_equipartition {β hbar ω : ℝ}
    (hb : 0 < β) (hh : 0 < hbar) (hw : 0 < ω) :
    0 < planckMeanEnergy β hbar ω ∧ planckMeanEnergy β hbar ω < 1 / β := by
  have hx := mul_pos (mul_pos hb hh) hw
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  rw [planckMeanEnergy_eq hb hh hw]
  exact ⟨div_pos (mul_pos hh hw) hd, (div_lt_div_iff₀ hd hb).mpr
    (by linarith only [Real.add_one_lt_exp hx.ne'])⟩

/-- Factoring exp x at x/2 turns a Taylor lower bound into an exponential envelope. -/
theorem planck_exp_half_bound {x a : ℝ} (hx : 0 ≤ x) (ha : a ≤ Real.exp (x / 2) - 1) :
    a * Real.exp (x / 2) ≤ Real.exp x - 1 := by
  have he : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by positivity)
  have heq : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [heq]
  nlinarith only [mul_le_mul_of_nonneg_right ha (Real.exp_pos (x / 2)).le, he]

theorem planck_high_freq_exponential_suppression {β hbar ω : ℝ}
    (hb : 0 < β) (hh : 0 < hbar) (hw : 0 < ω) :
    planckMeanEnergy β hbar ω ≤ (2 / β) * Real.exp (-(β * hbar * ω) / 2) := by
  let x := β * hbar * ω
  have hx : 0 < x := mul_pos (mul_pos hb hh) hw
  have hbound := planck_exp_half_bound hx.le
    (show x / 2 ≤ Real.exp (x / 2) - 1 by linarith [Real.add_one_le_exp (x / 2)])
  rw [planckMeanEnergy_eq hb hh hw]
  change hbar * ω / (Real.exp x - 1) ≤ 2 / β * Real.exp (-x / 2)
  rw [neg_div, Real.exp_neg]
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  field_simp [hb, hd, Real.exp_pos]
  dsimp [x] at *
  linarith only [hbound]

def rayleighJeansDensity (β ω : ℝ) : ℝ := ω ^ 2 / β
def planckSpectralDensity (β hbar ω : ℝ) : ℝ := ω ^ 2 * planckMeanEnergy β hbar ω

theorem rayleighJeans_uv_catastrophe {β : ℝ} (hb : 0 < β) :
    (∀ Λ : ℝ, 0 ≤ Λ → (∫ ω in Ioc 0 Λ, rayleighJeansDensity β ω) = Λ ^ 3 / (3 * β)) ∧
    Tendsto (fun Λ => ∫ ω in Ioc 0 Λ, rayleighJeansDensity β ω) atTop atTop := by
  have formula (Λ : ℝ) (hΛ : 0 ≤ Λ) :
      (∫ ω in Ioc 0 Λ, rayleighJeansDensity β ω) = Λ ^ 3 / (3 * β) := by
    unfold rayleighJeansDensity
    rw [MeasureTheory.integral_div, ← intervalIntegral.integral_of_le hΛ, integral_pow]
    norm_num
    ring
  refine ⟨formula, Tendsto.congr' ?_ ((tendsto_pow_atTop (by decide : 3 ≠ 0)).atTop_div_const
    (show 0 < 3 * β by positivity))⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ using (formula Λ hΛ).symm

/-- The dimensionless black-body integral for the chosen mode-density normalization. -/
def stefanBoltzmannConst : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 3 / (Real.exp u - 1)

/-- A single integrable envelope holds down to zero. -/
theorem planck_cubic_exponential_envelope {u : ℝ} (hu : 0 < u) :
    0 < u ^ 3 / (Real.exp u - 1) ∧ u ^ 3 / (Real.exp u - 1) ≤ 48 * Real.exp (-u / 2) := by
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have ht := Real.sum_le_exp_of_nonneg (show 0 ≤ u / 2 by positivity) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  have hbound := planck_exp_half_bound hu.le
    (show u ^ 3 / 48 ≤ Real.exp (u / 2) - 1 by nlinarith [sq_nonneg u])
  refine ⟨by positivity, ?_⟩
  rw [neg_div, Real.exp_neg]
  field_simp [hd, Real.exp_pos]
  linarith only [hbound]

theorem planck_uv_finite_and_stefan_boltzmann_scaling :
    IntegrableOn (fun u : ℝ => u ^ 3 / (Real.exp u - 1)) (Ioi 0) ∧
    0 < stefanBoltzmannConst ∧ ∀ {β hbar : ℝ}, 0 < β → 0 < hbar →
      IntegrableOn (planckSpectralDensity β hbar) (Ioi 0) ∧
      (∫ ω in Ioi (0 : ℝ), planckSpectralDensity β hbar ω) =
        stefanBoltzmannConst / (hbar ^ 3 * β ^ 4) := by
  let f := fun u : ℝ => u ^ 3 / (Real.exp u - 1)
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have hf : IntegrableOn f (Ioi 0) := by
    have he := (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).const_mul 48
    have hm : Measurable f := by dsimp [f]; fun_prop
    apply he.mono' hm.aestronglyMeasurable
    filter_upwards [hmem] with u hu
    have h := planck_cubic_exponential_envelope hu
    change ‖u ^ 3 / (Real.exp u - 1)‖ ≤ 48 * Real.exp (-1 / 2 * u)
    rw [Real.norm_eq_abs, abs_of_pos h.1, show (-1 : ℝ) / 2 * u = -u / 2 by ring]
    exact h.2
  have hp : 0 < stefanBoltzmannConst := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (f := f) ?_ hf).mpr
    · rw [inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support f from
        fun u hu => (planck_cubic_exponential_envelope hu).1.ne')]
      exact isOpen_Ioi.measure_pos volume Set.nonempty_Ioi
    · filter_upwards [hmem] with u hu using (planck_cubic_exponential_envelope hu).1.le
  refine ⟨hf, hp, fun {β hbar} hb hh => ?_⟩
  let a := β * hbar
  let c := hbar / a ^ 3
  have ha : 0 < a := mul_pos hb hh
  have hrescale (ω : ℝ) (hw : ω ∈ Ioi 0) : planckSpectralDensity β hbar ω = c * f (a * ω) := by
    rw [planckSpectralDensity, planckMeanEnergy_eq hb hh hw]
    dsimp [c, f, a]
    have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hw))
    change 0 < Real.exp (β * hbar * ω) - 1 at hd
    field_simp [hb.ne', hh.ne', hd.ne']
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff f 0 ha).mpr (by simpa using hf)
  constructor
  · exact IntegrableOn.congr_fun (hcomp.const_mul c) (fun ω hw => (hrescale ω hw).symm)
      measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hrescale, integral_const_mul,
      integral_comp_mul_left_Ioi f 0 ha, mul_zero, smul_eq_mul]
    change c * (a⁻¹ * stefanBoltzmannConst) = _
    dsimp [c, a]
    field_simp

/-- In units of the thermal energy, x is the level spacing and β = 1.
Both the occupation and the entropy variational principle depend on x alone. -/
def dimensionlessPlanckLaws (x : ℝ) : Prop :=
  boseEinsteinOcc 1 1 x = 1 / (Real.exp x - 1) ∧ ∀ N : ℕ,
    let g := truncatedGibbs N x
    IsSimplexDist Finset.univ g ∧ ∀ p, IsSimplexDist Finset.univ p →
      oscillatorObjective 1 1 x p ≤ oscillatorObjective 1 1 x g ∧
      (oscillatorObjective 1 1 x p = oscillatorObjective 1 1 x g ↔ p = g)

theorem dimensionlessPlanckLaws_hold {x : ℝ} (hx : 0 < x) : dimensionlessPlanckLaws x := by
  refine ⟨by simpa using boseEinsteinOcc_eq zero_lt_one zero_lt_one hx, fun N => ?_⟩
  have h := truncated_oscillator_gibbs_unique_optimum N zero_lt_one 1 x
  simp only [one_mul] at h
  exact ⟨h.1, fun p hp => (h.2 p hp).2⟩

/-- The formal law uses only the dimensionless coordinate x. Its truth is independent of the positive scale parameter. -/
theorem planck_hbar_firewall (target : {h : ℝ // 0 < h}) :
    let law := fun (x : {u : ℝ // 0 < u}) (_ : {h : ℝ // 0 < h}) =>
      dimensionlessPlanckLaws x.val
    Becoming.Kernel.Modal.ParamIndep law ∧
      ¬ (∀ x h, law x h → h = target) := by
  let x : {u : ℝ // 0 < u} := ⟨1, zero_lt_one⟩
  let rival : {h : ℝ // 0 < h} := ⟨target.val + 1, by linarith [target.property]⟩
  have hind := Becoming.Kernel.Modal.paramIndep_of_dynamics
    (V := {h : ℝ // 0 < h}) (fun u : {r : ℝ // 0 < r} => dimensionlessPlanckLaws u.val)
  refine ⟨hind, Becoming.Kernel.Modal.ParamIndep.cannot_entail hind (v := target) (d := x)
    (dimensionlessPlanckLaws_hold x.property) (v₀ := rival) ?_⟩
  intro heq
  have he := congrArg Subtype.val heq
  dsimp [rival] at he
  linarith

end

end InevitableLaws
