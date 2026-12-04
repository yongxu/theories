import QuantumOperatorLayer
import OperationalSpace.Models.QuantumL3
import CausalFlowPhysics.InternalEntropyProduction
import CausalFlowPhysics.DecoherenceAndClassicality
import CausalSpaceProjection.ProjectionTaxonomy
import CausalSpaceProjection.SituationalDiscrimination
import InevitableLaws.WaveParticleComplementarity
import InevitableLaws.HorizonThermodynamicsAndGravity
import Becoming.Kernel.Modal

/-!
# Module 4: Objective Collapse Bounds, Stinespring Realization & Interpretation Firewall

Part of `QuantumOnticFoundations` (Row `CFP6` — *Seeing the Way / Beyond Copenhagen Ontic
Foundations*). Formalizes spontaneous pointer-basis localization / objective-collapse models as
explicit CPTP channels and distinguishes empirically falsifiable collapse parameters `(Γ, r_C)` from
purely verbal measurement-interpretation labels:

1. **Explicit 2-Kraus CPTP Pointer-Dephasing Collapse Channel (`collapseChannel`):**
   `K₀ = √((1 + exp(-Γ t)) / 2) · I`, `K₁ = √((1 - exp(-Γ t)) / 2) · Z`, satisfying exact
   identity at `Γ = 0 ∨ t = 0` (`collapseChannel_zero_eq_id`) and the one-parameter Markov
   semigroup law (`collapseChannel_semigroup`).
2. **Interferometric Visibility & Experimental Falsification Bounds:**
   Exact exponential coherence decay `2 * ‖ρ(t)_{0,1}‖ = exp(-Γ t)` linked to
   `InevitableLaws.WaveParticleComplementarity.fringeVisibility` (`collapse_visibility_eq_exp_neg`),
   exact trace-distance drift `traceDist (collapseApply |+⟩⟨+| Γ t) |+⟩⟨+| = (1 - exp(-Γ t)) / 2`
   (`collapse_traceDist_from_unitary`), and the empirical falsification bound
   `Γ ≤ -log v_obs / t` (`collapse_rate_upper_bound_from_visibility`).
3. **Join to `CausalFlowPhysics` (`CZ` Stinespring + Reeb–Wolf Entropy Production):**
   Realizes `collapseChannel Γ t` identically as the Stinespring local channel of the unitary
   `CZ` interaction against a biased diagonal bath `ω(Γ, t)` (`collapse_stinespring_cz_realization`),
   and proves strictly positive Reeb–Wolf entropy production `Σ > 0` for the input `|+⟩` under this
   `CZ` + `ω(Γ, t)` dilation whenever `Γ > 0, t > 0` (`collapse_entropy_production_pos`; `|0⟩` gives
   `Σ = 0` under `CZ`).
4. **Externally Stipulated 1D Heating Formula & Omitted-Parameter Firewall:**
   Defines the parametric 1D heating drift formula `collapseHeatingDrift = ℏ² Γ t / (4 m r_C²)`
   (`collapseHeating_pos`, not coupled to a spatial Hamiltonian inside `collapseChannel`) and packages
   `CollapseModelParams` joining `InevitableLaws.planckLength` with `Becoming.Kernel.Modal.ParamIndep`
   to show pure unitary structure omits and therefore never fixes `(Γ, r_C)` (`collapse_scale_paramIndep_firewall`).
5. **Pure-Label Interpretation vs. Falsifiable Collapse Dichotomy + Blindness Wall:**
   Pairs `CausalSpaceProjection.stage4_measurement_interpretation_firewall` with an explicit
   `CausalSpaceProjection.OperationalSituationSplit` separating unitary coherence from `Γ > 0`
   collapse via complementary `X`-readout (`pure_label_vs_falsifiable_collapse_dichotomy`), while
   confirming complete blindness on `Z`-pointer populations alone or `t = 0`
   (`collapse_blind_on_pointer_only_or_zero_time`).
-/

namespace QuantumOnticFoundations

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer
open QuantumMultiBody
open OperationalSpace
open OperationalSpace.Models.QuantumL3
open CausalFlowPhysics
open CausalSpaceProjection
open InevitableLaws
open Becoming.Kernel.Modal
open UmegakiDPI

/-! ## Section 1: Explicit 2-Kraus CPTP Pointer-Dephasing Collapse Channel -/

/-- Survival probability `(1 + exp(-Γ t)) / 2` of the identity Kraus branch. -/
noncomputable def collapseEnvProb (Γ t : ℝ) : ℝ :=
  (1 + Real.exp (-(Γ * t))) / 2

theorem collapseEnvProb_bounds (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    1 / 2 < collapseEnvProb Γ t ∧ collapseEnvProb Γ t ≤ 1 := by
  have hgt : 0 ≤ Γ * t := mul_nonneg hΓ ht
  have hexp_pos : 0 < Real.exp (-(Γ * t)) := Real.exp_pos _
  have hexp_le : Real.exp (-(Γ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hgt)
  unfold collapseEnvProb
  exact ⟨by linarith, by linarith⟩

theorem collapseEnvProb_lt_one (Γ t : ℝ) (hΓ : 0 < Γ) (ht : 0 < t) :
    collapseEnvProb Γ t < 1 := by
  have hgt : 0 < Γ * t := mul_pos hΓ ht
  have hexp_lt : Real.exp (-(Γ * t)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgt)
  unfold collapseEnvProb
  linarith

theorem collapse_complex_sqrt_sq {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]

/-- Explicit 2-Kraus CPTP pointer-dephasing collapse channel with rate `Γ ≥ 0` and time `t ≥ 0`. -/
noncomputable def collapseChannel (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    KrausChannel (Fin 2) (Fin 2) (Fin 2) where
  kraus
    | 0 => ((Real.sqrt ((1 + Real.exp (-(Γ * t))) / 2) : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ)
    | 1 => ((Real.sqrt ((1 - Real.exp (-(Γ * t))) / 2) : ℝ) : ℂ) • pauliZ
  tp := by
    have hbd := collapseEnvProb_bounds Γ t hΓ ht
    have h0_nn : 0 ≤ (1 + Real.exp (-(Γ * t))) / 2 := by
      unfold collapseEnvProb at hbd
      linarith
    have h1_nn : 0 ≤ (1 - Real.exp (-(Γ * t))) / 2 := by
      unfold collapseEnvProb at hbd
      linarith
    have hsq0 := collapse_complex_sqrt_sq h0_nn
    have hsq1 := collapse_complex_sqrt_sq h1_nn
    rw [Fin.sum_univ_two]
    dsimp only
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      pauliZ_isHermitian.eq, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq0,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq1,
      Matrix.one_mul, pauliZ_sq, ← add_smul, ← Complex.ofReal_add]
    have hsum : (1 + Real.exp (-(Γ * t))) / 2 + (1 - Real.exp (-(Γ * t))) / 2 = 1 := by ring
    rw [hsum, Complex.ofReal_one, one_smul]

/-- Apply `collapseChannel Γ t` to a 2-level density state. -/
noncomputable def collapseApply (ρ : DensityState (Fin 2)) (Γ t : ℝ)
    (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) : DensityState (Fin 2) :=
  (collapseChannel Γ t hΓ ht).applyDensity ρ

theorem collapseChannel_apply_entry (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (collapseChannel Γ t hΓ ht).apply X i j =
      (if i = j then 1 else ((Real.exp (-(Γ * t)) : ℝ) : ℂ)) * X i j := by
  have hbd := collapseEnvProb_bounds Γ t hΓ ht
  have h0_nn : 0 ≤ (1 + Real.exp (-(Γ * t))) / 2 := by
    unfold collapseEnvProb at hbd
    linarith
  have h1_nn : 0 ≤ (1 - Real.exp (-(Γ * t))) / 2 := by
    unfold collapseEnvProb at hbd
    linarith
  have hsq0 := collapse_complex_sqrt_sq h0_nn
  have hsq1 := collapse_complex_sqrt_sq h1_nn
  have hZ : (pauliZ * X * pauliZ) i j = (if i = j then 1 else -1) * X i j := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [pauliZ]
  simp only [KrausChannel.apply, collapseChannel, Fin.sum_univ_two, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, pauliZ_isHermitian.eq, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq0, hsq1, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hZ]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, one_mul]
    push_cast
    ring
  · simp only [if_neg hij]
    push_cast
    ring

theorem collapseChannel_diag (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t)
    (ρ : DensityState (Fin 2)) (i : Fin 2) :
    (collapseApply ρ Γ t hΓ ht).mat i i = ρ.mat i i := by
  change (collapseChannel Γ t hΓ ht).apply ρ.mat i i = ρ.mat i i
  rw [collapseChannel_apply_entry]
  simp

theorem collapseChannel_offdiag (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t)
    (ρ : DensityState (Fin 2)) {i j : Fin 2} (hij : i ≠ j) :
    (collapseApply ρ Γ t hΓ ht).mat i j = ((Real.exp (-(Γ * t)) : ℝ) : ℂ) * ρ.mat i j := by
  change (collapseChannel Γ t hΓ ht).apply ρ.mat i j = _
  rw [collapseChannel_apply_entry, if_neg hij]

/-- At `Γ = 0` or `t = 0`, `collapseChannel` acts as the exact identity on every density state. -/
theorem collapseChannel_zero_eq_id (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t)
    (hzero : Γ = 0 ∨ t = 0) (ρ : DensityState (Fin 2)) :
    collapseApply ρ Γ t hΓ ht = ρ := by
  have hexp : Real.exp (-(Γ * t)) = 1 := by
    rcases hzero with rfl | rfl <;> simp
  apply DensityState.ext
  ext i j
  change (collapseChannel Γ t hΓ ht).apply ρ.mat i j = ρ.mat i j
  rw [collapseChannel_apply_entry, hexp, Complex.ofReal_one]
  split_ifs <;> simp

/-- Markov semigroup composition law for pointer-dephasing collapse. -/
theorem collapseChannel_semigroup (Γ t₁ t₂ : ℝ) (hΓ : 0 ≤ Γ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ρ : DensityState (Fin 2)) :
    collapseApply (collapseApply ρ Γ t₁ hΓ ht₁) Γ t₂ hΓ ht₂ =
      collapseApply ρ Γ (t₁ + t₂) hΓ (add_nonneg ht₁ ht₂) := by
  apply DensityState.ext
  ext i j
  change (collapseChannel Γ t₂ hΓ ht₂).apply ((collapseChannel Γ t₁ hΓ ht₁).apply ρ.mat) i j =
    (collapseChannel Γ (t₁ + t₂) hΓ (add_nonneg ht₁ ht₂)).apply ρ.mat i j
  rw [collapseChannel_apply_entry, collapseChannel_apply_entry, collapseChannel_apply_entry]
  by_cases hij : i = j
  · simp [hij]
  · simp only [if_neg hij, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring

/-! ## Section 2: Interferometric Visibility & Experimental Falsification Bounds -/

/-- Diagonal biased environment bath `ω(Γ, t) = diag(p, 1 - p)` with `p = (1 + exp(-Γ t)) / 2`. -/
noncomputable def collapseEnvBath (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) : DensityState (Fin 2) :=
  let hbd := collapseEnvProb_bounds Γ t hΓ ht
  biasedQubitDiag (collapseEnvProb Γ t) (by linarith [hbd.1]) hbd.2

/-- Off-diagonal coherence on `|+⟩⟨+|` decays as `exp(-Γ t)`, coinciding with
`InevitableLaws.WaveParticleComplementarity.fringeVisibility` of the `CZ` biased-bath realization. -/
theorem collapse_visibility_eq_exp_neg (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    2 * ‖(collapseApply ketPlusState Γ t hΓ ht).mat 0 1‖ = Real.exp (-(Γ * t)) ∧
    fringeVisibility czFamily (collapseEnvBath Γ t hΓ ht) = Real.exp (-(Γ * t)) ∧
    2 * ‖(collapseApply ketPlusState Γ t hΓ ht).mat 0 1‖ =
      fringeVisibility czFamily (collapseEnvBath Γ t hΓ ht) := by
  have hexp_pos : 0 < Real.exp (-(Γ * t)) := Real.exp_pos _
  have hvis1 : 2 * ‖(collapseApply ketPlusState Γ t hΓ ht).mat 0 1‖ = Real.exp (-(Γ * t)) := by
    rw [collapseChannel_offdiag Γ t hΓ ht ketPlusState (by decide : (0 : Fin 2) ≠ 1),
      ketPlusState_mat_entry]
    have hmul : ((Real.exp (-(Γ * t)) : ℝ) : ℂ) * (1 / 2 : ℂ) =
        ((Real.exp (-(Γ * t)) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hmul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have hvis2 : fringeVisibility czFamily (collapseEnvBath Γ t hΓ ht) = Real.exp (-(Γ * t)) := by
    unfold fringeVisibility collapseEnvBath
    have hbd := collapseEnvProb_bounds Γ t hΓ ht
    have hfac := (czFamily_decoherenceFactor_diag (collapseEnvProb Γ t) (by linarith [hbd.1]) hbd.2).1
    rw [hfac, Complex.norm_real, Real.norm_of_nonneg]
    · unfold collapseEnvProb
      ring
    · unfold collapseEnvProb
      linarith
  exact ⟨hvis1, hvis2, hvis1.trans hvis2.symm⟩

/-- Exact trace distance between the collapsed `|+⟩⟨+|` state and the unitary reference `|+⟩⟨+|`,
which is strictly positive iff `0 < Γ ∧ 0 < t`. -/
theorem collapse_traceDist_from_unitary (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    traceDist (collapseApply ketPlusState Γ t hΓ ht) ketPlusState =
      (1 - Real.exp (-(Γ * t))) / 2 ∧
    (0 < traceDist (collapseApply ketPlusState Γ t hΓ ht) ketPlusState ↔ 0 < Γ ∧ 0 < t) := by
  let ρ := collapseApply ketPlusState Γ t hΓ ht
  let δ : ℝ := (1 - Real.exp (-(Γ * t))) / 2
  have hbd := collapseEnvProb_bounds Γ t hΓ ht
  have hδ_nn : 0 ≤ δ := by
    dsimp [δ]
    unfold collapseEnvProb at hbd
    linarith [hbd.2]
  have hdiff : ρ.mat - ketPlusState.mat = ((-δ : ℝ) : ℂ) • pauliX := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [ρ, collapseChannel_diag, pauliX]
    · change ρ.mat 0 1 - ketPlusState.mat 0 1 = ((-δ : ℝ) : ℂ) * pauliX 0 1
      rw [collapseChannel_offdiag Γ t hΓ ht ketPlusState (by decide), ketPlusState_mat_entry]
      have hp : pauliX 0 1 = 1 := rfl
      rw [hp, mul_one]
      dsimp [δ]
      push_cast
      ring
    · change ρ.mat 1 0 - ketPlusState.mat 1 0 = ((-δ : ℝ) : ℂ) * pauliX 1 0
      rw [collapseChannel_offdiag Γ t hΓ ht ketPlusState (by decide), ketPlusState_mat_entry]
      have hp : pauliX 1 0 = 1 := rfl
      rw [hp, mul_one]
      dsimp [δ]
      push_cast
      ring
    · simp [ρ, collapseChannel_diag, pauliX]
  have hsq : (ρ.mat - ketPlusState.mat) * (ρ.mat - ketPlusState.mat) =
      ((δ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hdiff, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliX_sq, ← Complex.ofReal_mul]
    congr 1
    push_cast
    ring
  have hcubic : (ρ.mat - ketPlusState.mat) * (ρ.mat - ketPlusState.mat) *
      (ρ.mat - ketPlusState.mat) = ((δ ^ 2 : ℝ) : ℂ) • (ρ.mat - ketPlusState.mat) := by
    rw [hsq, Matrix.smul_mul, Matrix.one_mul]
  have htrace : ((ρ.mat - ketPlusState.mat) * (ρ.mat - ketPlusState.mat)).trace.re =
      2 * (δ ^ 2) := by
    rw [hsq, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    simp only [Fintype.card_fin, Nat.cast_ofNat, Complex.re_ofReal_mul]
    norm_num
    ring
  have hnorm : traceNormSplit (ρ.mat - ketPlusState.mat) = 2 * δ := by
    rw [traceNormSplit_of_cubic (ρ.mat - ketPlusState.mat) (ρ.sub_isHermitian ketPlusState)
      (δ ^ 2) hcubic htrace, Real.sqrt_sq hδ_nn]
  have hdist : traceDist ρ ketPlusState = δ := by
    unfold traceDist
    rw [hnorm]
    ring
  refine ⟨hdist, ?_⟩
  rw [hdist]
  dsimp [δ]
  constructor
  · intro hpos
    have hexp_lt : Real.exp (-(Γ * t)) < 1 := by linarith
    have hmul_pos : 0 < Γ * t := by
      have hneg : -(Γ * t) < 0 := Real.exp_lt_one_iff.mp hexp_lt
      linarith
    rcases mul_pos_iff.mp hmul_pos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · linarith
  · rintro ⟨hΓ_pos, ht_pos⟩
    have hexp_lt : Real.exp (-(Γ * t)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hΓ_pos ht_pos))
    linarith

/-- Observed interferometric visibility `vObs ≤ exp(-Γ t)` bounds the collapse rate by
`Γ ≤ -log vObs / t`, and any prediction `Γ₀ > -log vObs / t` is empirically refuted. -/
theorem collapse_rate_upper_bound_from_visibility (Γ t vObs : ℝ)
    (ht : 0 < t) (hv0 : 0 < vObs) (hv1 : vObs ≤ 1)
    (hvis : vObs ≤ Real.exp (-(Γ * t))) :
    0 ≤ -Real.log vObs / t ∧
    Γ ≤ -Real.log vObs / t ∧
    ∀ Γ₀ : ℝ, -Real.log vObs / t < Γ₀ → Real.exp (-(Γ₀ * t)) < vObs := by
  have hlog_nonpos : Real.log vObs ≤ 0 := Real.log_nonpos hv0.le hv1
  have hbound_nonneg : 0 ≤ -Real.log vObs / t := div_nonneg (neg_nonneg.mpr hlog_nonpos) ht.le
  have hlog_le : Real.log vObs ≤ -(Γ * t) := by
    calc
      Real.log vObs ≤ Real.log (Real.exp (-(Γ * t))) := Real.log_le_log hv0 hvis
      _ = -(Γ * t) := Real.log_exp _
  have hrate : Γ ≤ -Real.log vObs / t := by
    rw [le_div_iff₀ ht]
    linarith
  refine ⟨hbound_nonneg, hrate, fun Γ₀ hgt => ?_⟩
  have hmul : -Real.log vObs < Γ₀ * t := (div_lt_iff₀ ht).mp hgt
  have hexp_lt : Real.exp (-(Γ₀ * t)) < Real.exp (Real.log vObs) :=
    Real.exp_lt_exp.mpr (by linarith)
  simpa only [Real.exp_log hv0] using hexp_lt

/-! ## Section 3: Join to `CausalFlowPhysics` (`CZ` Stinespring + Reeb–Wolf Entropy Production) -/

/-- Exact Stinespring realization: `collapseChannel Γ t` coincides identically with the local
`CZ`-unitary channel coupled to the biased diagonal bath `collapseEnvBath Γ t`. -/
theorem collapse_stinespring_cz_realization (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t)
    (ρ : DensityState (Fin 2)) :
    collapseApply ρ Γ t hΓ ht =
      (stinespringLocalChannel czUnitary czUnitary_isUnitary.1
        (collapseEnvBath Γ t hΓ ht)).applyDensity ρ := by
  apply DensityState.ext
  ext i j
  change (collapseChannel Γ t hΓ ht).apply ρ.mat i j =
    (stinespringLocalChannel (pointerControlledUnitary czFamily)
      (pointerControlledUnitary_isUnitary czFamily czFamily_isUnitary).1
      (collapseEnvBath Γ t hΓ ht)).apply ρ.mat i j
  rw [collapseChannel_apply_entry, pointer_decoherence_entry_law czFamily czFamily_isUnitary]
  have hbd := collapseEnvProb_bounds Γ t hΓ ht
  have hp0 : 0 ≤ collapseEnvProb Γ t := by linarith [hbd.1]
  fin_cases i <;> fin_cases j <;> dsimp only
  · rw [decoherenceFactor_diag czFamily czFamily_isUnitary, one_mul, if_pos rfl, one_mul]
  · change (if (0 : Fin 2) = 1 then 1 else ((Real.exp (-(Γ * t)) : ℝ) : ℂ)) * ρ.mat 0 1 =
      decoherenceFactor czFamily (collapseEnvBath Γ t hΓ ht) 0 1 * ρ.mat 0 1
    have hfac := (czFamily_decoherenceFactor_diag (collapseEnvProb Γ t) hp0 hbd.2).1
    have hbath : collapseEnvBath Γ t hΓ ht = biasedQubitDiag (collapseEnvProb Γ t) hp0 hbd.2 := rfl
    rw [hbath, hfac, if_neg (by decide)]
    congr 2
    unfold collapseEnvProb
    ring
  · change (if (1 : Fin 2) = 0 then 1 else ((Real.exp (-(Γ * t)) : ℝ) : ℂ)) * ρ.mat 1 0 =
      decoherenceFactor czFamily (collapseEnvBath Γ t hΓ ht) 1 0 * ρ.mat 1 0
    have hfac := (czFamily_decoherenceFactor_diag (collapseEnvProb Γ t) hp0 hbd.2).2
    have hbath : collapseEnvBath Γ t hΓ ht = biasedQubitDiag (collapseEnvProb Γ t) hp0 hbd.2 := rfl
    rw [hbath, hfac, if_neg (by decide)]
    congr 2
    unfold collapseEnvProb
    ring
  · rw [decoherenceFactor_diag czFamily czFamily_isUnitary, one_mul, if_pos rfl, one_mul]

/-- For every `Γ > 0` and `t > 0`, the `CZ` Stinespring realization of `collapseChannel Γ t` on
`|+⟩⟨+|` against the full-rank bath `collapseEnvBath Γ t` produces strictly positive Reeb–Wolf
local entropy production `Σ > 0`. -/
theorem collapse_entropy_production_pos (Γ t : ℝ) (hΓ : 0 < Γ) (ht : 0 < t) :
    let ω := collapseEnvBath Γ t hΓ.le ht.le
    let ρ' := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
      (DensityState.kronecker ketPlusState ω)
    let ρ'S := partialTraceB_density ρ'
    let ρ'E := partialTraceA_density ρ'
    0 < localEntropyProduction ketPlusState ρ'S ρ'E ω := by
  dsimp only
  let ω := collapseEnvBath Γ t hΓ.le ht.le
  let ρ' := (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).applyDensity
    (DensityState.kronecker ketPlusState ω)
  let ρ'S := partialTraceB_density ρ'
  let ρ'E := partialTraceA_density ρ'
  have hbd := collapseEnvProb_bounds Γ t hΓ.le ht.le
  have hp_pos : 0 < collapseEnvProb Γ t := by linarith [hbd.1]
  have hp_lt : collapseEnvProb Γ t < 1 := collapseEnvProb_lt_one Γ t hΓ ht
  have hω_pd : IsPosDef ω.mat := biasedQubitDiag_isPosDef hp_pos hp_lt
  have hE : SupportLe ρ'E.mat ω.mat := supportLe_of_posDef ρ'E.mat hω_pd
  have hnonneg : 0 ≤ localEntropyProduction ketPlusState ρ'S ρ'E ω :=
    (exact_quantum_entropy_production czUnitary czUnitary_isUnitary ketPlusState ω hE).2.2
  have hne : localEntropyProduction ketPlusState ρ'S ρ'E ω ≠ 0 := by
    intro hzero
    have hprod : ρ' = DensityState.kronecker ρ'S ω :=
      (exact_quantum_entropy_production_eq_zero_iff czUnitary czUnitary_isUnitary
        ketPlusState ω hE).mp hzero
    have hρ'S : ρ'S = collapseApply ketPlusState Γ t hΓ.le ht.le := by
      have hst := stinespringLocalChannel_applyDensity czUnitary czUnitary_isUnitary.1 ω ketPlusState
      exact hst.symm.trans (collapse_stinespring_cz_realization Γ t hΓ.le ht.le ketPlusState).symm
    have hentry := congrFun (congrFun (congrArg DensityState.mat hprod) (0, 0)) (1, 0)
    have hLHS : ρ'.mat (0, 0) (1, 0) = (((1 / 2 : ℝ) * collapseEnvProb Γ t : ℝ) : ℂ) := by
      change (unitaryKrausChannel czUnitary czUnitary_isUnitary.1).apply
        (ketPlusState.mat ⊗ₖ ω.mat) (0, 0) (1, 0) = _
      rw [unitaryKrausChannel_apply_eq, Matrix.mul_apply]
      rw [Finset.sum_eq_single (1, 0)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (0, 0)]
        · have hcz0 : czUnitary (0, 0) (0, 0) = 1 := by
            simp [czUnitary, pointerControlledUnitary, czFamily]
          have hcz1 : czUnitaryᴴ (1, 0) (1, 0) = 1 := by
            simp [czUnitary, pointerControlledUnitary, czFamily, bellPauliZ,
              Matrix.conjTranspose_apply]
          have hω00 : ω.mat 0 0 = (collapseEnvProb Γ t : ℂ) := by
            simp [ω, collapseEnvBath, biasedQubitDiag, diagState_mat, qubitDist]
          rw [hcz0, hcz1, one_mul, mul_one, Matrix.kronecker_apply, ketPlusState_mat_entry, hω00]
          push_cast
          ring
        · intro q _ hq
          have hcz : czUnitary (0, 0) q = 0 := by
            rcases q with ⟨a, b⟩
            fin_cases a <;> fin_cases b
            · exact absurd rfl hq
            · simp [czUnitary, pointerControlledUnitary, czFamily]
            · simp [czUnitary, pointerControlledUnitary, czFamily]
            · simp [czUnitary, pointerControlledUnitary, czFamily]
          rw [hcz, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ (0, 0)) hmem
      · intro p _ hp
        have hcz : czUnitaryᴴ p (1, 0) = 0 := by
          rcases p with ⟨c, d⟩
          fin_cases c <;> fin_cases d
          · simp [czUnitary, pointerControlledUnitary, czFamily, Matrix.conjTranspose_apply]
          · simp [czUnitary, pointerControlledUnitary, czFamily, Matrix.conjTranspose_apply]
          · exact absurd rfl hp
          · simp [czUnitary, pointerControlledUnitary, czFamily, bellPauliZ,
              Matrix.conjTranspose_apply]
        rw [hcz, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ (1, 0)) hmem
    have hRHS : (DensityState.kronecker ρ'S ω).mat (0, 0) (1, 0) =
        ((Real.exp (-(Γ * t)) * ((1 / 2 : ℝ) * collapseEnvProb Γ t) : ℝ) : ℂ) := by
      change ρ'S.mat 0 1 * ω.mat 0 0 = _
      rw [hρ'S, collapseChannel_offdiag Γ t hΓ.le ht.le ketPlusState (by decide),
        ketPlusState_mat_entry]
      have hω00 : ω.mat 0 0 = (collapseEnvProb Γ t : ℂ) := by
        simp [ω, collapseEnvBath, biasedQubitDiag, diagState_mat, qubitDist]
      rw [hω00]
      push_cast
      ring
    rw [hLHS, hRHS] at hentry
    have hre := congrArg Complex.re hentry
    simp only [Complex.ofReal_re] at hre
    have hexp_lt : Real.exp (-(Γ * t)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hΓ ht))
    nlinarith
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-! ## Section 4: Spontaneous Localization Heating Drift & Planck Scale Firewall -/

/-- Spontaneous localization energy/heating drift `ℏ² Γ t / (4 m r_C²)` over duration `t`. -/
noncomputable def collapseHeatingDrift (hbar Γ m rC t : ℝ) : ℝ :=
  hbar ^ 2 * Γ * t / (4 * m * rC ^ 2)

theorem collapseHeating_pos (hbar Γ m rC t : ℝ)
    (hhbar : 0 < hbar) (hΓ : 0 < Γ) (hm : 0 < m) (hrC : 0 < rC) (ht : 0 < t) :
    0 < collapseHeatingDrift hbar Γ m rC t := by
  unfold collapseHeatingDrift
  positivity

set_option genSizeOfSpec false in
/-- Admissible collapse-model parameter tuple joining `(Γ, r_C)` with `(ℏ, G, c)` and
`InevitableLaws.planckLength`. -/
structure CollapseModelParams where
  Γ : ℝ
  hΓ : 0 ≤ Γ
  rC : ℝ
  hrC : 0 < rC
  hbar : ℝ
  hhbar : 0 < hbar
  G : ℝ
  hG : 0 < G
  c : ℝ
  hc : 0 < c

/-- Planck length associated with a `CollapseModelParams` tuple. -/
noncomputable def CollapseModelParams.planckScale (p : CollapseModelParams) : ℝ :=
  planckLength p.hbar p.G p.c

theorem CollapseModelParams.planckScale_pos (p : CollapseModelParams) :
    0 < p.planckScale := by
  unfold CollapseModelParams.planckScale planckLength
  exact Real.sqrt_pos.mpr (div_pos (mul_pos p.hhbar p.hG) (pow_pos p.hc 3))

set_option genSizeOfSpec false in
/-- Local unitary evolution context `(U, ρ)` for the parameter firewall. -/
structure UnitaryDynamicsContext where
  U : Matrix (Fin 2) (Fin 2) ℂ
  hU : IsUnitary U
  ρ : DensityState (Fin 2)

/-- Pure unitary quantum invariants (`traceDist` preservation, von Neumann entropy invariance,
and positive Planck scale of the physical units tuple): holds uniformly for every admissible
`CollapseModelParams` because `(Γ, r_C)` are omitted from unitary dynamics. -/
def PureUnitaryStructureLaw (d : UnitaryDynamicsContext) (p : CollapseModelParams) : Prop :=
  (∀ σ : DensityState (Fin 2),
    traceDist ((unitaryKrausChannel d.U d.hU.1).applyDensity d.ρ)
      ((unitaryKrausChannel d.U d.hU.1).applyDensity σ) = traceDist d.ρ σ) ∧
  vonNeumannEnt ((unitaryKrausChannel d.U d.hU.1).applyDensity d.ρ) = vonNeumannEnt d.ρ ∧
  0 < p.planckScale

theorem pureUnitaryStructureLaw_holds (d : UnitaryDynamicsContext) (p : CollapseModelParams) :
    PureUnitaryStructureLaw d p := by
  refine ⟨fun σ => ?_, vonNeumannEnt_unitary_invariant d.U d.hU d.ρ, p.planckScale_pos⟩
  have hunit := stage1_unitary_projection_zero_loss d.U d.hU
  exact hunit.2.1 d.ρ σ

/-- **Planck-Scale Parameter Firewall (`collapse_scale_paramIndep_firewall`):**
Pure unitary structure (`PureUnitaryStructureLaw`) is strictly parameter-independent of `(Γ, r_C)`
(`Becoming.Kernel.Modal.ParamIndep`) and cannot entail any proposed empirical values `proposed.Γ`
or `proposed.rC` (nor tie `r_C` to `planckScale`). -/
theorem collapse_scale_paramIndep_firewall
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsUnitary U) (ρ : DensityState (Fin 2))
    (proposed : CollapseModelParams) :
    ParamIndep PureUnitaryStructureLaw ∧
    (¬ ∀ d p, PureUnitaryStructureLaw d p → p.Γ = proposed.Γ) ∧
    (¬ ∀ d p, PureUnitaryStructureLaw d p → p.rC = proposed.rC ∨ p.rC = p.planckScale) := by
  have hInd : ParamIndep PureUnitaryStructureLaw :=
    fun d _ p' _ => pureUnitaryStructureLaw_holds d p'
  let ctx : UnitaryDynamicsContext := ⟨U, hU, ρ⟩
  let rivalΓ : CollapseModelParams :=
    { proposed with Γ := proposed.Γ + 1, hΓ := by linarith [proposed.hΓ] }
  let rivalRC : CollapseModelParams :=
    { proposed with
        rC := proposed.rC + proposed.planckScale + 1
        hrC := by linarith [proposed.hrC, proposed.planckScale_pos] }
  refine ⟨hInd, ?_, ?_⟩
  · exact hInd.cannot_entail (d := ctx) (v := proposed) (v₀ := rivalΓ)
      (pureUnitaryStructureLaw_holds ctx proposed) (by
        change proposed.Γ + 1 ≠ proposed.Γ
        linarith)
  · exact hInd.cannot_entail (d := ctx) (v := proposed) (v₀ := rivalRC)
      (pureUnitaryStructureLaw_holds ctx proposed) (by
        change ¬ (proposed.rC + proposed.planckScale + 1 = proposed.rC ∨
          proposed.rC + proposed.planckScale + 1 = proposed.planckScale)
        have hp := proposed.planckScale_pos
        have hr := proposed.hrC
        rintro (h1 | h2) <;> linarith)

/-! ## Section 5: Pure-Label Interpretation vs. Falsifiable Collapse Dichotomy + Blindness Wall -/

theorem ketPlus_projXPlus_eval :
    projXPlusEffect.eval (densityToState ketPlusState) = 1 := by
  change (projXPlus * ketPlusState.mat).trace.re = 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, projXPlus,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ketPlusState_mat_entry]
  norm_num

theorem collapse_ketPlus_projXPlus_eval (Γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    projXPlusEffect.eval (densityToState (collapseApply ketPlusState Γ t hΓ ht)) =
      (1 + Real.exp (-(Γ * t))) / 2 := by
  change (projXPlus * (collapseApply ketPlusState Γ t hΓ ht).mat).trace.re = _
  have h00 := collapseChannel_diag Γ t hΓ ht ketPlusState 0
  have h11 := collapseChannel_diag Γ t hΓ ht ketPlusState 1
  have h01 := collapseChannel_offdiag Γ t hΓ ht ketPlusState (by decide : (0 : Fin 2) ≠ 1)
  have h10 := collapseChannel_offdiag Γ t hΓ ht ketPlusState (by decide : (1 : Fin 2) ≠ 0)
  have hmat : (projXPlus * (collapseApply ketPlusState Γ t hΓ ht).mat).trace =
      (((1 + Real.exp (-(Γ * t))) / 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, projXPlus,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h11, h01, h10,
      ketPlusState_mat_entry]
    push_cast
    ring
  rw [hmat, Complex.ofReal_re]

/-- Explicit `OperationalSituationSplit` separating unitary `|+⟩⟨+|` from `collapseApply |+⟩⟨+| Γ t`
(`Γ > 0, t > 0`): both share exact `Z`-pointer population `1/2`, while complementary `X`-readout
strictly separates `1` from `(1 + exp(-Γ t)) / 2 < 1`. -/
noncomputable def collapsePointerSplit (Γ t : ℝ) (hΓ : 0 < Γ) (ht : 0 < t) :
    OperationalSituationSplit (DensityState (Fin 2)) ℝ ℝ where
  coarse := fun ρ => (projZ0 * ρ.mat).trace.re
  wide := fun ρ => projXPlusEffect.eval (densityToState ρ)
  target := fun ρ => projXPlusEffect.eval (densityToState ρ) = 1
  left := ketPlusState
  right := collapseApply ketPlusState Γ t hΓ.le ht.le
  coarse_eq := by
    have h00 : (collapseApply ketPlusState Γ t hΓ.le ht.le).mat 0 0 = ketPlusState.mat 0 0 :=
      collapseChannel_diag Γ t hΓ.le ht.le ketPlusState 0
    simp [projZ0, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h00]
  target_left := ketPlus_projXPlus_eval
  not_target_right := by
    change projXPlusEffect.eval (densityToState (collapseApply ketPlusState Γ t hΓ.le ht.le)) ≠ 1
    rw [collapse_ketPlus_projXPlus_eval]
    have hexp_lt : Real.exp (-(Γ * t)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hΓ ht))
    linarith
  wide_ne := by
    rw [ketPlus_projXPlus_eval, collapse_ketPlus_projXPlus_eval]
    have hexp_lt : Real.exp (-(Γ * t)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hΓ ht))
    linarith

/-- **Pure-Label Interpretation vs. Falsifiable Collapse Dichotomy:**
(a) Pure-label measurement interpretations (`MeasurementInterpretation`) satisfy `ParamIndep` and
make zero operational difference (`stage4_measurement_interpretation_firewall`);
(b) Genuine objective collapse (`Γ > 0, t > 0`) agrees on `Z`-pointer populations (`1/2`)—refuting
every `Z`-only classifier—yet is strictly separated by complementary `X`-readout (`1` vs.
`(1 + exp(-Γ t)) / 2 < 1`). -/
theorem pure_label_vs_falsifiable_collapse_dichotomy (Γ t : ℝ) (hΓ : 0 < Γ) (ht : 0 < t)
    (coarseCert : ℝ → Prop) :
    (∀ target : MeasurementInterpretation,
      ¬ ∀ d interp, OperationalMeasurementLaw d interp → interp = target) ∧
    (¬ ((∀ x, (collapsePointerSplit Γ t hΓ ht).target x →
            coarseCert ((collapsePointerSplit Γ t hΓ ht).coarse x)) ∧
         (∀ x, coarseCert ((collapsePointerSplit Γ t hΓ ht).coarse x) →
            (collapsePointerSplit Γ t hΓ ht).target x))) ∧
    projXPlusEffect.eval (densityToState (collapseApply ketPlusState Γ t hΓ.le ht.le)) <
      projXPlusEffect.eval (densityToState ketPlusState) := by
  have hInterp := stage4_measurement_interpretation_firewall.2
  have hSplit := operationalSplit_refutes_coarse_and_widening_separates
    (collapsePointerSplit Γ t hΓ ht) coarseCert
  have hexp_lt : Real.exp (-(Γ * t)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hΓ ht))
  refine ⟨hInterp, hSplit.2.2.1, ?_⟩
  rw [collapse_ketPlus_projXPlus_eval, ketPlus_projXPlus_eval]
  linarith

/-- **Blindness Wall on Pointer-Only or Zero-Time Readouts:**
For every collapse rate `Γ ≥ 0`, all `Z`-pointer populations remain identically `1/2` (and arbitrary
`ρ`'s `Z`-populations remain invariant), and every `t = 0` readout equals the initial state. -/
theorem collapse_blind_on_pointer_only_or_zero_time (Γ : ℝ) (hΓ : 0 ≤ Γ) :
    (∀ (t : ℝ) (ht : 0 ≤ t) (b : Bool),
      (pauliZProj b * (collapseApply ketPlusState Γ t hΓ ht).mat).trace.re = 1 / 2) ∧
    (∀ (t : ℝ) (ht : 0 ≤ t) (ρ : DensityState (Fin 2)) (b : Bool),
      (pauliZProj b * (collapseApply ρ Γ t hΓ ht).mat).trace.re =
        (pauliZProj b * ρ.mat).trace.re) ∧
    (∀ ρ : DensityState (Fin 2), collapseApply ρ Γ 0 hΓ (le_refl 0) = ρ) := by
  refine ⟨fun t ht b => ?_, fun t ht ρ b => ?_, fun ρ => ?_⟩
  · have h00 := collapseChannel_diag Γ t hΓ ht ketPlusState 0
    have h11 := collapseChannel_diag Γ t hΓ ht ketPlusState 1
    cases b <;>
      simp only [pauliZProj, projZ0, projZ1, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, h00, h11, ketPlusState_mat_entry] <;> norm_num
  · have h00 := collapseChannel_diag Γ t hΓ ht ρ 0
    have h11 := collapseChannel_diag Γ t hΓ ht ρ 1
    cases b <;>
      simp [pauliZProj, projZ0, projZ1, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, h00, h11]
  · exact collapseChannel_zero_eq_id Γ 0 hΓ (le_refl 0) (Or.inr rfl) ρ

end QuantumOnticFoundations
