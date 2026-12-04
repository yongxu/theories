import InevitableLaws.WaveParticleComplementarity
import InevitableLaws.UncertaintyAndFourier
import InevitableLaws.PlanckQuantizationAndRadiation
import InevitableLaws.HorizonThermodynamicsAndGravity
import InevitableLaws.PrimesAndArithmeticIncompatibility
import Becoming.Kernel.Modal
import ProjectionAudit.Core
import OperationalSpace.Base

/-!
# Inevitable Laws and Unavoidable Information Loss — Root Synthesis (`CFP3`)

Unites the five domain modules with the repository's observation-factorization criterion
(`ProjectionAudit.Core`, `Becoming.Kernel.Modal`), Firewall 1 (empirical scales, spatial
dimension, and preparation in the formal models), and Firewall 2 (independence of the model laws from evaluation via
`OperationalSpace.metaethical_firewall_universal`).
-/

namespace InevitableLaws

open scoped Matrix Kronecker BigOperators
open QuantumOperatorLayer QuantumMultiBody CausalFlowPhysics

noncomputable section

/-! ## Section 1: Observation Factorization & Cross-Domain Situationality (`L6.1`–`L6.5`) -/

/-- Exact classical characterization linking observation-factorization (`VerbalInvariant`)
with absence of a split fiber (`Situational`). -/
theorem observation_exact_classifier_iff_not_situational {X Y : Type*}
    (π : X → Y) (P : X → Prop) :
    ProjectionAudit.VerbalInvariant π P ↔ ¬ ProjectionAudit.Situational π P := by
  constructor
  · exact fun hInv hSit => ProjectionAudit.situational_not_verbalInvariant hSit hInv
  · intro hNotSit
    refine (ProjectionAudit.verbalInvariant_iff_closed π P).mpr ?_
    intro x₁ h₁ x₂ hEq
    by_contra h₂
    exact hNotSit ⟨x₁, x₂, hEq, h₁, h₂⟩

/-- Acting on the detector half of `|Φ⁺⟩⟨Φ⁺|` with `Z ⊗ I` produces the orthogonal Bell state
`|Φ⁻⟩⟨Φ⁻|`, matching the two purified `CZ` detector+reference records of Countermodel 2.3. -/
theorem cz_purified_bell_action :
    (bellPauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellPhiPlus.mat *
      (bellPauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = bellPhiMinus.mat := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [bellPauliZ, bellPhiPlus, bellPhiMinus, bellPhiPlusMat, bellPhiMinusMat,
      Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

/-- **§2 Interferometry fiber split:** The two purified `CZ` detector+reference states
`|Φ⁺⟩⟨Φ⁺|` and `|Φ⁻⟩⟨Φ⁻|` have identical detector marginals `I/2`, yet unit trace distance;
hence the partial-trace detector readout is `ProjectionAudit.Situational`. -/
theorem cz_purified_records_situational_split :
    partialTraceB_density bellPhiPlus = DensityState.maxMixed (Fin 2) ∧
    partialTraceB_density bellPhiMinus = DensityState.maxMixed (Fin 2) ∧
    traceDist bellPhiPlus bellPhiMinus = 1 ∧
    ProjectionAudit.Situational (partialTraceB_density (m := Fin 2) (n := Fin 2))
      (fun ρ => ρ = bellPhiPlus) := by
  have hmPlus : partialTraceB_density bellPhiPlus = DensityState.maxMixed (Fin 2) :=
    bellPhiPlus_marginalS_eq_maxMixed
  have hmMinus : partialTraceB_density bellPhiMinus = DensityState.maxMixed (Fin 2) := by
    apply DensityState.ext
    simpa [DensityState.maxMixed] using partialTraceB_bellPhiMinus
  have hneq : bellPhiMinus ≠ bellPhiPlus := by
    intro h
    have hd : traceDist bellPhiPlus bellPhiMinus = 0 := by rw [h, traceDist_self]
    rw [bell_traceDist_eq_one] at hd
    norm_num at hd
  exact ⟨hmPlus, hmMinus, bell_traceDist_eq_one,
    ⟨bellPhiPlus, bellPhiMinus, hmPlus.trans hmMinus.symm, rfl, hneq⟩⟩

/-- **§3 Uncertainty fiber split:** `|+⟩` and `|-⟩` yield identical `Z`-basis readout `1/2`
while taking opposite deterministic `X`-basis outcomes (`1` vs `0`). -/
theorem z_readout_situational_for_x_outcome :
    (projZ0 * CausalFlowPhysics.ketPlusState.mat).trace.re =
      (projZ0 * ketMinusState.mat).trace.re ∧
    (projXPlus * CausalFlowPhysics.ketPlusState.mat).trace.re = 1 ∧
    (projXPlus * ketMinusState.mat).trace.re = 0 ∧
    ProjectionAudit.Situational
      (fun ρ : DensityState (Fin 2) => (projZ0 * ρ.mat).trace.re)
      (fun ρ => (projXPlus * ρ.mat).trace.re = 1) := by
  have hzPlus : (projZ0 * CausalFlowPhysics.ketPlusState.mat).trace.re = (1 / 2 : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re]
    norm_num [projZ0, ketPlusState_mat_entry]
  have hzMinus : (projZ0 * ketMinusState.mat).trace.re = (1 / 2 : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re]
    norm_num [projZ0, ketMinusState_mat_entry]
  have hxPlus : (projXPlus * CausalFlowPhysics.ketPlusState.mat).trace.re = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re]
    norm_num [projXPlus, ketPlusState_mat_entry]
  have hxMinus : (projXPlus * ketMinusState.mat).trace.re = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re]
    norm_num [projXPlus, ketMinusState_mat_entry]
  refine ⟨hzPlus.trans hzMinus.symm, hxPlus, hxMinus,
    ⟨CausalFlowPhysics.ketPlusState, ketMinusState, hzPlus.trans hzMinus.symm, hxPlus, ?_⟩⟩
  dsimp only
  rw [hxMinus]
  norm_num

/-- Mean energy on the first three oscillator levels `{0, 1, 2}`. -/
def simplexMeanEnergy3 (p : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (i.val : ℝ) * p i

/-- Shannon entropy on the first three oscillator levels `{0, 1, 2}`. -/
def simplexShannonEnt3 (p : Fin 3 → ℝ) : ℝ :=
  -∑ i : Fin 3, p i * Real.log (p i)

/-- **§4 Radiation fiber split:** The distributions `(0, 1, 0)` and `(1/2, 0, 1/2)` on
levels `{0, 1, 2}` share identical mean energy `1`, yet have distinct Shannon entropies
(`0` vs `log 2`); hence mean energy alone is `ProjectionAudit.Situational` for zero entropy. -/
theorem mean_energy_readout_situational_for_entropy :
    let pDet : Fin 3 → ℝ := ![0, 1, 0]
    let pMix : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    OperationalSpace.DonskerVaradhan.IsSimplexDist Finset.univ pDet ∧
    OperationalSpace.DonskerVaradhan.IsSimplexDist Finset.univ pMix ∧
    simplexMeanEnergy3 pDet = 1 ∧
    simplexMeanEnergy3 pMix = 1 ∧
    simplexShannonEnt3 pDet = 0 ∧
    simplexShannonEnt3 pMix = Real.log 2 ∧
    ProjectionAudit.Situational
      (fun p : {q : Fin 3 → ℝ // OperationalSpace.DonskerVaradhan.IsSimplexDist Finset.univ q} =>
        simplexMeanEnergy3 p.val)
      (fun p => simplexShannonEnt3 p.val = 0) := by
  let pDet : Fin 3 → ℝ := ![0, 1, 0]
  let pMix : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
  have hd0 : pDet 0 = 0 := rfl
  have hd1 : pDet 1 = 1 := rfl
  have hd2 : pDet 2 = 0 := rfl
  have hm0 : pMix 0 = 1 / 2 := rfl
  have hm1 : pMix 1 = 0 := rfl
  have hm2 : pMix 2 = 1 / 2 := rfl
  have hpDet : OperationalSpace.DonskerVaradhan.IsSimplexDist Finset.univ pDet := by
    refine ⟨fun i _ => ?_, ?_⟩
    · fin_cases i <;> simp [hd0, hd1, hd2]
    · simp only [Fin.sum_univ_three, hd0, hd1, hd2]; norm_num
  have hpMix : OperationalSpace.DonskerVaradhan.IsSimplexDist Finset.univ pMix := by
    refine ⟨fun i _ => ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ pMix 0; norm_num [hm0]
      · change 0 ≤ pMix 1; norm_num [hm1]
      · change 0 ≤ pMix 2; norm_num [hm2]
    · simp only [Fin.sum_univ_three, hm0, hm1, hm2]; norm_num
  have hMeanDet : simplexMeanEnergy3 pDet = 1 := by
    simp only [simplexMeanEnergy3, Fin.sum_univ_three, hd0, hd1, hd2]; norm_num
  have hMeanMix : simplexMeanEnergy3 pMix = 1 := by
    simp only [simplexMeanEnergy3, Fin.sum_univ_three, hm0, hm1, hm2]; norm_num
  have hEntDet : simplexShannonEnt3 pDet = 0 := by
    simp only [simplexShannonEnt3, Fin.sum_univ_three, hd0, hd1, hd2]; norm_num
  have hEntMix : simplexShannonEnt3 pMix = Real.log 2 := by
    simp only [simplexShannonEnt3, Fin.sum_univ_three, hm0, hm1, hm2, zero_mul, add_zero,
      one_div, Real.log_inv]
    ring
  have hEntMixNe : simplexShannonEnt3 pMix ≠ 0 := by
    rw [hEntMix]
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  exact ⟨hpDet, hpMix, hMeanDet, hMeanMix, hEntDet, hEntMix,
    ⟨⟨pDet, hpDet⟩, ⟨pMix, hpMix⟩, hMeanDet.trans hMeanMix.symm, hEntDet, hEntMixNe⟩⟩

/-- **§5 Horizon null-cone fiber split:** The zero tensor and `minkowskiEta` produce identical
null-cone contractions on every null vector, witnessing `ProjectionAudit.Situational` for
metric-shift multiples. -/
theorem null_readout_situational_for_metric_shift :
    ProjectionAudit.Situational
      (fun M : SpacetimeTensor => fun k : {v : Fin 4 → ℝ // IsNullVector v} => k.val ⬝ᵥ (M *ᵥ k.val))
      (fun M => M = 0) := by
  refine ⟨0, minkowskiEta, ?_, rfl, ?_⟩
  · funext k
    have hk : k.val ⬝ᵥ (minkowskiEta *ᵥ k.val) = 0 := k.property
    simp [hk]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [minkowskiEta] at h00

/-! ## Section 2: Firewall 1 — Empirical Scales, Dimension, and Preparation (`L6.6`–`L6.7`) -/

/-- Empirical dimensional scale assignment `(ℏ, G, c, Λ)` kept separate from dimensionless laws. -/
structure EmpiricalScaleAssignment where
  hbar : PositiveHorizonScale
  G : PositiveHorizonScale
  c : PositiveHorizonScale
  Λ : ℝ

/-- Joint dimensionless structural laws across Uncertainty, Planck radiation, and Horizons
evaluated at an admissible empirical scale assignment. -/
def DimensionlessCoreLaws (x : PositiveHorizonScale) (ρ : DensityState (Fin 2))
    (s : EmpiricalScaleAssignment) : Prop :=
  DimensionlessUncertaintyLaw ρ s.hbar.val ∧
  dimensionlessPlanckLaws x.val ∧
  SemiclassicalHorizonLaws s.hbar ⟨0, s.G, s.c, s.Λ⟩

theorem dimensionlessCoreLaws_hold (x : PositiveHorizonScale) (ρ : DensityState (Fin 2))
    (s : EmpiricalScaleAssignment) : DimensionlessCoreLaws x ρ s :=
  ⟨dimensionless_uncertainty_law ρ s.hbar.val,
   dimensionlessPlanckLaws_hold x.property,
   semiclassical_horizon_laws_hold s.hbar ⟨0, s.G, s.c, s.Λ⟩⟩

/-- **Unified Firewall 1 (empirical scales):** The joint dimensionless structural laws are
parameter-independent over `EmpiricalScaleAssignment` and cannot entail any fixed empirical
tuple `(ℏ, G, c, Λ)`. -/
theorem empirical_scales_firewall (target : EmpiricalScaleAssignment) :
    Becoming.Kernel.Modal.ParamIndep
      (fun (d : PositiveHorizonScale × DensityState (Fin 2)) (s : EmpiricalScaleAssignment) =>
        DimensionlessCoreLaws d.1 d.2 s) ∧
    ¬ ∀ (x : PositiveHorizonScale) (ρ : DensityState (Fin 2)) (s : EmpiricalScaleAssignment),
        DimensionlessCoreLaws x ρ s → s = target := by
  have hind : Becoming.Kernel.Modal.ParamIndep
      (fun (d : PositiveHorizonScale × DensityState (Fin 2)) (s : EmpiricalScaleAssignment) =>
        DimensionlessCoreLaws d.1 d.2 s) :=
    fun d _ s' _ => dimensionlessCoreLaws_hold d.1 d.2 s'
  let rival : EmpiricalScaleAssignment :=
    { target with hbar := ⟨target.hbar.val + 1, add_pos target.hbar.property one_pos⟩ }
  have hneq : rival ≠ target := by
    intro h
    have hv : target.hbar.val + 1 = target.hbar.val :=
      congrArg (fun a : EmpiricalScaleAssignment => a.hbar.val) h
    linarith
  refine ⟨hind, ?_⟩
  intro hall
  exact Becoming.Kernel.Modal.ParamIndep.cannot_entail hind
    (d := (⟨1, one_pos⟩, QuantumOperatorLayer.ket0State)) (v := target)
    (dimensionlessCoreLaws_hold ⟨1, one_pos⟩ QuantumOperatorLayer.ket0State target)
    (v₀ := rival) hneq (fun p s hs => hall p.1 p.2 s hs)

/-- Reduced-state admissibility law for two-qubit bipartite preparations under partial trace. -/
def ValidReducedStateLaw (_ : Unit) (ρ : DensityState (Fin 2 × Fin 2)) : Prop :=
  (partialTraceB_density ρ).mat.trace = 1 ∧ 0 ≤ vonNeumannEnt (partialTraceB_density ρ)

theorem validReducedStateLaw_hold (ρ : DensityState (Fin 2 × Fin 2)) :
    ValidReducedStateLaw () ρ :=
  ⟨(partialTraceB_density ρ).trace_one, vonNeumannEnt_nonneg (partialTraceB_density ρ)⟩

/-- **Unified Firewall 1 (spatial dimension and initial preparation):**
(1) The abstract fiber-factorization law does not entail spatial dimension `3` (rival `4`);
(2) The bipartite reduced-state admissibility law does not entail zero joint entropy
(satisfied by pure product `ket00State` and falsified by maximally mixed `I/4`). -/
theorem empirical_dimension_and_preparation_firewall :
    (¬ ∀ (_ : Unit) (dim : ℕ),
      (∀ (X Y : Type) (π : X → Y) (P : X → Prop),
        ProjectionAudit.VerbalInvariant π P ↔ ¬ ProjectionAudit.Situational π P) →
      dim = 3) ∧
    (¬ ∀ (d : Unit) (ρ : DensityState (Fin 2 × Fin 2)),
      ValidReducedStateLaw d ρ → vonNeumannEnt ρ = 0) := by
  constructor
  · let dimLaw : Unit → ℕ → Prop := fun _ _ =>
      ∀ (X Y : Type) (π : X → Y) (P : X → Prop),
        ProjectionAudit.VerbalInvariant π P ↔ ¬ ProjectionAudit.Situational π P
    have hindDim : Becoming.Kernel.Modal.ParamIndep dimLaw := fun _ _ _ h => h
    have hWitDim : dimLaw () 3 := fun X Y π P => observation_exact_classifier_iff_not_situational π P
    exact Becoming.Kernel.Modal.ParamIndep.cannot_entail hindDim
      (d := ()) (v := 3) hWitDim (v₀ := 4) (by decide)
  · have hindPrep : Becoming.Kernel.Modal.ParamIndep ValidReducedStateLaw :=
      fun _ _ ρ' _ => validReducedStateLaw_hold ρ'
    have hMixPos : vonNeumannEnt (DensityState.maxMixed (Fin 2 × Fin 2)) ≠ 0 := by
      rw [vonNeumannEnt_maxMixed]
      have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by norm_num
      rw [hcard]
      exact (Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne'
    exact Becoming.Kernel.Modal.ParamIndep.cannot_entail hindPrep
      (d := ()) (v := ket00State) (validReducedStateLaw_hold ket00State)
      (v₀ := DensityState.maxMixed (Fin 2 × Fin 2)) hMixPos

/-! ## Section 3: Firewall 2 — Evaluative Independence (`L6.8`–`L6.9`) -/

/-- Concrete system parameters spanning all five domain modules. -/
structure InevitableLawsSystem where
  bath : DensityState (Fin 2)
  qubit : DensityState (Fin 2)
  β : PositiveHorizonScale
  hbar : PositiveHorizonScale
  horizon : HorizonParameters
  modulus : ℕ
  hMod : 1 ≤ modulus

/-- Joint descriptive/structural laws across all five domains for a system configuration `d`. -/
structure InevitableLawsDomainLaws (d : InevitableLawsSystem) : Prop where
  complementarity :
    fringeVisibility czFamily d.bath ^ 2 +
      pathDistinguishability czFamily czFamily_isUnitary d.bath ^ 2 ≤ 1
  uncertainty : DimensionlessUncertaintyLaw d.qubit d.hbar.val
  planckRadiation :
    MeasureTheory.IntegrableOn (planckSpectralDensity d.β.val d.hbar.val) (Set.Ioi 0) ∧
    (∫ ω in Set.Ioi (0 : ℝ), planckSpectralDensity d.β.val d.hbar.val ω) =
      stefanBoltzmannConst / (d.hbar.val ^ 3 * d.β.val ^ 4)
  horizons : SemiclassicalHorizonLaws d.hbar d.horizon
  arithmetic :
    ProjectionAudit.Situational (fun n : ℕ => n % d.modulus) Nat.Prime ∧
    ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ K s,
      truncEulerProd S K s = truncSmoothDirichlet S K s

theorem inevitableLawsDomainLaws_hold (d : InevitableLawsSystem) :
    InevitableLawsDomainLaws d where
  complementarity := englert_wave_particle_inequality czFamily czFamily_isUnitary d.bath
  uncertainty := dimensionless_uncertainty_law d.qubit d.hbar.val
  planckRadiation := planck_uv_finite_and_stefan_boltzmann_scaling.2.2 d.β.property d.hbar.property
  horizons := semiclassical_horizon_laws_hold d.hbar d.horizon
  arithmetic := ⟨(periodic_additive_projection_blind_to_primality d.modulus d.hMod).2.1,
    finite_euler_product_exact⟩

/-- Standalone metaethical firewall witness pairing an inhabited five-domain system with an
explicit adverse evaluation falsifying `Becoming.Unrestricted`. -/
def inevitableLawsWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F InevitableLawsSystem where
  Law := InevitableLawsDomainLaws
  d := {
    bath := DensityState.maxMixed (Fin 2)
    qubit := QuantumOperatorLayer.ket0State
    β := ⟨1, one_pos⟩
    hbar := ⟨1, one_pos⟩
    horizon := ⟨0, ⟨1, one_pos⟩, ⟨1, one_pos⟩, 0⟩
    modulus := 2
    hMod := by decide }
  holds := inevitableLawsDomainLaws_hold _
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Firewall 2 (`OperationalSpace.metaethical_firewall_universal`):**
The five-domain law depends only on the modeled system. At its witness the time-zero evaluation refutes `Becoming.Unrestricted`. -/
theorem inevitable_laws_firewall_not_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := inevitableLawsWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (inevitableLawsWitness p f)

/-- **Firewall 2 (`ParamIndep.cannot_entail`):**
No arbitrary evaluative target `target : V → Prop` with an admissible counter-evaluation `v₀`
follows from the five-domain descriptive laws alone. -/
theorem inevitable_laws_cannot_entail_evaluative_target {V : Type*} (target : V → Prop)
    (v₀ : V) (fails : ¬ target v₀) :
    ¬ (∀ d v, InevitableLawsDomainLaws d → target v) :=
  Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (law := fun d (_ : V) => InevitableLawsDomainLaws d)
    (fun _ _ _ h => h) (v := v₀) (inevitableLawsWitness () ()).holds fails

end

end InevitableLaws
