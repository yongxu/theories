import Becoming.Kernel.Modal
import CausalFlowPhysics.InternalEntropyProduction
import QuantumOperatorLayer

/-!
# Entropy across a finite cut and local horizon balance

One independent Bell pair per exposed unit face gives an exact area law. In a
Minkowski tangent frame, heat and area balance on every null generator determine
a symmetric tensor up to a metric term. The conservation premise supplies that
term up to Λ. The localization bound uses the stipulated energy and radius laws.
-/

namespace InevitableLaws

open scoped Matrix Topology
open CausalFlowPhysics QuantumOperatorLayer QuantumMultiBody UmegakiDPI

noncomputable section

def cubeVolume (L : ℕ) : ℕ := L ^ 3

/-- Number of exposed unit faces of a solid lattice cube. -/
def cubeBoundaryArea (L : ℕ) : ℕ := 6 * L ^ 2

def boundaryBellEntropy (k : ℕ) : ℝ := (k : ℝ) * Real.log 2

theorem boundary_bell_pair_entropy :
    vonNeumannEnt (partialTraceB_density bellPhiPlus) = Real.log 2 := by
  rw [bellPhiPlus_marginalS_eq_maxMixed, vonNeumannEnt_maxMixed]
  norm_num

/-- The register keeps the basis together with its exterior density matrix
as the number of tensor factors changes. -/
structure ExteriorRegister where
  basis : Type
  [finiteBasis : Fintype basis]
  [decidableBasis : DecidableEq basis]
  state : DensityState basis

/-- Start with the one-dimensional tensor unit. Each cut pair contributes its
actual reduced state as an independent tensor factor. -/
def boundaryBellRegister : ℕ → ExteriorRegister
  | 0 => ⟨Fin 1, DensityState.maxMixed (Fin 1)⟩
  | k + 1 =>
    let r := boundaryBellRegister k
    letI := r.finiteBasis
    letI := r.decidableBasis
    ⟨r.basis × Fin 2, DensityState.kronecker r.state (partialTraceB_density bellPhiPlus)⟩

theorem boundary_bell_register_entropy (k : ℕ) :
    @vonNeumannEnt _ (boundaryBellRegister k).finiteBasis (boundaryBellRegister k).decidableBasis
      (boundaryBellRegister k).state = boundaryBellEntropy k := by
  induction k with
  | zero =>
    change vonNeumannEnt (DensityState.maxMixed (Fin 1)) = _
    simp [vonNeumannEnt_maxMixed, boundaryBellEntropy]
  | succ k ih =>
    let r := boundaryBellRegister k
    letI := r.finiteBasis
    letI := r.decidableBasis
    change vonNeumannEnt (DensityState.kronecker r.state (partialTraceB_density bellPhiPlus)) = _
    rw [vonNeumannEnt_kronecker, boundary_bell_pair_entropy]
    change vonNeumannEnt r.state = _ at ih
    rw [ih]
    simp [boundaryBellEntropy, add_mul]

theorem horizon_area_law_scales_below_volume :
    (∀ L : ℕ, 7 ≤ L → cubeBoundaryArea L < cubeVolume L) ∧
    Filter.Tendsto (fun L : ℕ => boundaryBellEntropy (cubeBoundaryArea L) /
      ((cubeVolume L : ℝ) * Real.log 2)) Filter.atTop (𝓝 0) := by
  constructor
  · intro L hL
    simpa only [cubeBoundaryArea, cubeVolume, pow_succ L 2, mul_comm (L ^ 2) L] using
      (Nat.mul_lt_mul_of_pos_right (show 6 < L by omega) (show 0 < L ^ 2 by positivity))
  · apply (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with L hL
    have hlog := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    simp only [boundaryBellEntropy, cubeBoundaryArea, cubeVolume, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_pow]
    field_simp [hlog, (Nat.cast_pos.mpr hL : (0 : ℝ) < L).ne']

/-- The outside system and its initially independent interior bath evolve
unitarily. The bath support condition permits the relative-entropy identity. -/
theorem horizon_crossing_positive_entropy_production {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρ : DensityState s) (ω : DensityState e)
    (hE : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))).mat ω.mat) :
    let out := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
    let bath := partialTraceA_density out
    let production := localEntropyProduction ρ (partialTraceB_density out) bath ω
    production = quantumMutualInfo out + umegakiRelEnt bath ω ∧ 0 ≤ production :=
  (CausalFlowPhysics.exact_quantum_entropy_production U hU ρ ω hE).2

abbrev SpacetimeTensor := Matrix (Fin 4) (Fin 4) ℝ

def minkowskiEta : SpacetimeTensor := Matrix.diagonal ![-1, 1, 1, 1]

def IsNullVector (k : Fin 4 → ℝ) : Prop := k ⬝ᵥ (minkowskiEta *ᵥ k) = 0

/-- Six axial null directions determine the diagonal and time-space entries.
Three 3-4-5 directions then determine the spatial cross terms. -/
theorem null_cone_vanishing_iff_proportional_eta (M : SpacetimeTensor) (hM : Mᵀ = M) :
    (∀ k : Fin 4 → ℝ, IsNullVector k → k ⬝ᵥ (M *ᵥ k) = 0) ↔
      ∃ f : ℝ, M = f • minkowskiEta := by
  constructor
  · intro vanishes
    have symmEntry (i j : Fin 4) : M j i = M i j := congrFun (congrFun hM i) j
    have test (t x y z : ℝ) (null : -t*t + x*x + y*y + z*z = 0) :
        t * (M 0 0*t + M 0 1*x + M 0 2*y + M 0 3*z) +
        x * (M 0 1*t + M 1 1*x + M 1 2*y + M 1 3*z) +
        y * (M 0 2*t + M 1 2*x + M 2 2*y + M 2 3*z) +
        z * (M 0 3*t + M 1 3*x + M 2 3*y + M 3 3*z) = 0 := by
      have onCone : IsNullVector ![t, x, y, z] := by
        simpa [IsNullVector, minkowskiEta, Matrix.mulVec_diagonal, dotProduct,
          Fin.sum_univ_four, mul_comm] using null
      have h := vanishes _ onCone
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, symmEntry 0 1, symmEntry 0 2,
        symmEntry 0 3, symmEntry 1 2, symmEntry 1 3, symmEntry 2 3] using h
    have xp := test 1 1 0 0 (by norm_num)
    have xm := test 1 (-1) 0 0 (by norm_num)
    have yp := test 1 0 1 0 (by norm_num)
    have ym := test 1 0 (-1) 0 (by norm_num)
    have zp := test 1 0 0 1 (by norm_num)
    have zm := test 1 0 0 (-1) (by norm_num)
    have xy := test 5 3 4 0 (by norm_num)
    have xz := test 5 3 0 4 (by norm_num)
    have yz := test 5 0 3 4 (by norm_num)
    norm_num at xp xm yp ym zp zm xy xz yz
    have coord : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    refine ⟨-M 0 0, ?_⟩
    ext i j
    rcases coord i with rfl | rfl | rfl | rfl <;>
      rcases coord j with rfl | rfl | rfl | rfl <;>
      first
      | change M _ _ = -M 0 0 * (-1 : ℝ)
      | change M _ _ = -M 0 0 * (1 : ℝ)
      | change M _ _ = -M 0 0 * (0 : ℝ)
    all_goals
      linarith only [xp, xm, yp, ym, zp, zm, xy, xz, yz, symmEntry 0 1, symmEntry 0 2,
        symmEntry 0 3, symmEntry 1 2, symmEntry 1 3, symmEntry 2 3]
  · rintro ⟨f, rfl⟩ k hk
    rw [Matrix.smul_mulVec, dotProduct_smul, show k ⬝ᵥ (minkowskiEta *ᵥ k) = 0 from hk,
      smul_zero]

def T_unruh (hbar κ : ℝ) : ℝ := hbar * κ / (2 * Real.pi)

/-- Pointwise local horizon heat and entropy-variation coefficients with the common
positive boost-integral factor `κ ∫ (-λ) dλ dA` factored out (leaving `1 / κ` in `deltaS`). -/
def deltaQ (T_stress : SpacetimeTensor) (k : Fin 4 → ℝ) : ℝ := k ⬝ᵥ (T_stress *ᵥ k)

def deltaS (η_S κ : ℝ) (R_ric : SpacetimeTensor) (k : Fin 4 → ℝ) : ℝ :=
  η_S * ((1 / κ) * (k ⬝ᵥ (R_ric *ᵥ k)))

/-- Pointwise balance in a local Minkowski frame, with the heat, temperature
and area response specified by the three functions above. -/
theorem jacobson_clausius_iff_einstein_form (R_ric T_stress : SpacetimeTensor)
    (hR : R_ricᵀ = R_ric) (hT : T_stressᵀ = T_stress)
    {hbar κ η_S : ℝ} (hh : 0 < hbar) (hκ : 0 < κ) (hη : 0 < η_S) :
    (∀ k, IsNullVector k → deltaQ T_stress k = T_unruh hbar κ * deltaS η_S κ R_ric k) ↔
      ∃ f : ℝ, R_ric + f • minkowskiEta = ((2 * Real.pi) / (hbar * η_S)) • T_stress := by
  let a := (2 * Real.pi) / (hbar * η_S)
  let M := a • T_stress - R_ric
  have symmM : Mᵀ = M := by simp [M, hR, hT]
  have balance (k : Fin 4 → ℝ) :
      deltaQ T_stress k = T_unruh hbar κ * deltaS η_S κ R_ric k ↔ k ⬝ᵥ (M *ᵥ k) = 0 := by
    let b := T_unruh hbar κ * η_S * (1 / κ)
    have ab : a * b = 1 := by
      dsimp [a, b, T_unruh]
      field_simp [hh.ne', hκ.ne', hη.ne', Real.pi_ne_zero]
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_eq_zero, deltaQ, deltaS, ← mul_assoc]
    change _ = b * _ ↔ a * _ = _
    constructor
    · intro h
      rw [h, ← mul_assoc, ab, one_mul]
    · intro h
      rw [← h, ← mul_assoc, mul_comm b a, ab, one_mul]
  rw [show (∀ k, IsNullVector k → deltaQ T_stress k = T_unruh hbar κ * deltaS η_S κ R_ric k) ↔
      (∀ k, IsNullVector k → k ⬝ᵥ (M *ᵥ k) = 0) from
        ⟨fun h k hk => (balance k).mp (h k hk), fun h k hk => (balance k).mpr (h k hk)⟩,
    null_cone_vanishing_iff_proportional_eta M symmM]
  exact exists_congr fun f => by
    change a • T_stress - R_ric = f • minkowskiEta ↔ R_ric + f • minkowskiEta = a • T_stress
    rw [sub_eq_iff_eq_add, add_comm]
    exact eq_comm

def minkowskiTrace (M : SpacetimeTensor) : ℝ := (minkowskiEta * M).trace

theorem minkowskiTrace_eta : minkowskiTrace minkowskiEta = 4 := by
  norm_num [minkowskiTrace, minkowskiEta, Matrix.diagonal_mul_diagonal,
    Matrix.trace, Fin.sum_univ_four]
  change (2 : ℝ) + 1 * 1 + 1 * 1 = 4
  norm_num

def einsteinTensor (R_ric : SpacetimeTensor) : SpacetimeTensor :=
  R_ric - ((1 / 2 : ℝ) * minkowskiTrace R_ric) • minkowskiEta

def horizonNewtonConstant (hbar η_S : ℝ) : ℝ := 1 / (4 * hbar * η_S)

/-- The contracted Bianchi/conservation relation enters as the scalar premise. -/
theorem jacobson_bianchi_fixes_newton_constant (R_ric T_stress : SpacetimeTensor)
    (hbar η_S f Λ : ℝ)
    (fieldEq : R_ric + f • minkowskiEta = ((2 * Real.pi) / (hbar * η_S)) • T_stress)
    (conservation : f = -(1 / 2) * minkowskiTrace R_ric + Λ) :
    einsteinTensor R_ric + Λ • minkowskiEta =
      (8 * Real.pi * horizonNewtonConstant hbar η_S) • T_stress := by
  have coeff : 8 * Real.pi * horizonNewtonConstant hbar η_S = 2 * Real.pi / (hbar * η_S) := by
    simp [horizonNewtonConstant, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [coeff, ← fieldEq, conservation, add_smul, neg_mul, neg_smul, einsteinTensor]
  abel

def planckLength (hbar G c : ℝ) : ℝ := Real.sqrt (hbar * G / c ^ 3)

def locEnergyMin (hbar c Δx : ℝ) : ℝ := hbar * c / (2 * Δx)

def schwarzschildRadius (G c E : ℝ) : ℝ := 2 * G * E / c ^ 4

theorem planck_length_localization_wall {hbar G c Δx E : ℝ}
    (hh : 0 < hbar) (hG : 0 < G) (hc : 0 < c) (hx : 0 < Δx)
    (energy : locEnergyMin hbar c Δx ≤ E) :
    (schwarzschildRadius G c E ≤ Δx → planckLength hbar G c ≤ Δx) ∧
    (Δx < planckLength hbar G c → Δx < schwarzschildRadius G c E) := by
  have bound (fits : schwarzschildRadius G c E ≤ Δx) : planckLength hbar G c ≤ Δx := by
    have sqBound : hbar * G / c ^ 3 ≤ Δx ^ 2 := calc
      hbar * G / c ^ 3 = Δx * schwarzschildRadius G c (locEnergyMin hbar c Δx) := by
        unfold schwarzschildRadius locEnergyMin
        field_simp [hc.ne', hx.ne']
      _ ≤ Δx * schwarzschildRadius G c E := by
        unfold schwarzschildRadius
        gcongr
      _ ≤ Δx ^ 2 := by simpa only [sq] using mul_le_mul_of_nonneg_left fits hx.le
    unfold planckLength
    nlinarith [Real.sq_sqrt (show 0 ≤ hbar * G / c ^ 3 by positivity)]
  exact ⟨bound, fun subPlanck => lt_of_not_ge fun fits => subPlanck.not_ge (bound fits)⟩

/-- Three labels for discrete, continuous, and emergent microscopic models. -/
abbrev MicroSpacetimeModel := Fin 3

abbrev PositiveHorizonScale := {x : ℝ // 0 < x}

structure HorizonParameters where
  micro : MicroSpacetimeModel
  G : PositiveHorizonScale
  c : PositiveHorizonScale
  Λ : ℝ

/-- The same structural laws evaluated at actual parameter values. Changing G
also changes the calibrated area entropy density and the localization scale. -/
structure SemiclassicalHorizonLaws (hbar : PositiveHorizonScale) (p : HorizonParameters) : Prop where
  cutEntropy (L : ℕ) :
    let r := boundaryBellRegister (cubeBoundaryArea L)
    @vonNeumannEnt r.basis r.finiteBasis r.decidableBasis r.state = boundaryBellEntropy (cubeBoundaryArea L)
  areaScaling :
    (∀ L : ℕ, 7 ≤ L → cubeBoundaryArea L < cubeVolume L) ∧
    Filter.Tendsto (fun L : ℕ => boundaryBellEntropy (cubeBoundaryArea L) /
      ((cubeVolume L : ℝ) * Real.log 2)) Filter.atTop (𝓝 0)
  balance (R T : SpacetimeTensor) (hR : Rᵀ = R) (hT : Tᵀ = T) (κ : PositiveHorizonScale) :
    let η := 1 / (4 * hbar.val * p.G.val)
    (∀ k, IsNullVector k → deltaQ T k = T_unruh hbar κ * deltaS η κ R k) ↔
      ∃ f : ℝ, R + f • minkowskiEta = (8 * Real.pi * p.G.val) • T
  conserved (R T : SpacetimeTensor) (f : ℝ)
      (fieldEq : R + f • minkowskiEta = (8 * Real.pi * p.G.val) • T)
      (conservation : f = -(1 / 2) * minkowskiTrace R + p.Λ) :
    einsteinTensor R + p.Λ • minkowskiEta = (8 * Real.pi * p.G.val) • T
  localization (x E : ℝ) (hx : 0 < x) (energy : locEnergyMin hbar p.c x ≤ E) :
    (schwarzschildRadius p.G p.c E ≤ x → planckLength hbar p.G p.c ≤ x) ∧
    (x < planckLength hbar p.G p.c → x < schwarzschildRadius p.G p.c E)

theorem semiclassical_horizon_laws_hold (hbar : PositiveHorizonScale) (p : HorizonParameters) :
    SemiclassicalHorizonLaws hbar p := by
  let η := 1 / (4 * hbar.val * p.G.val)
  have hη : 0 < η := div_pos one_pos (mul_pos (mul_pos (by norm_num) hbar.property) p.G.property)
  have coeff : 2 * Real.pi / (hbar.val * η) = 8 * Real.pi * p.G.val := by
    dsimp [η]
    field_simp [hbar.property.ne', p.G.property.ne']
    ring
  have calibrated : horizonNewtonConstant hbar η = p.G.val := by
    unfold horizonNewtonConstant
    dsimp [η]
    field_simp [hbar.property.ne', p.G.property.ne']
  refine ⟨fun L => boundary_bell_register_entropy (cubeBoundaryArea L),
    horizon_area_law_scales_below_volume, ?_, ?_, ?_⟩
  · intro R T hR hT κ
    exact coeff ▸ jacobson_clausius_iff_einstein_form R T hR hT hbar.property κ.property hη
  · intro R T f fieldEq conservation
    rw [← coeff] at fieldEq
    simpa only [calibrated] using
      jacobson_bianchi_fixes_newton_constant R T hbar η f p.Λ fieldEq conservation
  · intro x E hx energy
    exact planck_length_localization_wall hbar.property p.G.property p.c.property hx energy

/-- Any property falsified by an admissible assignment fails to follow from
the horizon laws. The witness satisfies the laws with its own constants. -/
theorem semiclassical_horizon_cannot_entail (target : HorizonParameters → Prop)
    (rival : HorizonParameters) (fails : ¬ target rival) :
    ¬ ∀ hbar p, SemiclassicalHorizonLaws hbar p → target p := by
  apply Becoming.Kernel.Modal.ParamIndep.cannot_entail
    (law := SemiclassicalHorizonLaws) (Target := target)
    (v₀ := rival) (v := rival) (d := ⟨1, one_pos⟩)
  · exact fun hbar _ p _ => semiclassical_horizon_laws_hold hbar p
  · exact semiclassical_horizon_laws_hold _ _
  · exact fails

/-- In the semiclassical model each parameter can vary with the other coordinates fixed.
The formal balance and localization laws hold at each assignment, including its recalibrated scales. -/
theorem quantum_gravity_open_boundary_firewall (proposed : HorizonParameters) :
    (¬ ∀ hbar p, SemiclassicalHorizonLaws hbar p → p.micro = proposed.micro) ∧
    (¬ ∀ hbar p, SemiclassicalHorizonLaws hbar p → p.G = proposed.G) ∧
    (¬ ∀ hbar p, SemiclassicalHorizonLaws hbar p → p.c = proposed.c) ∧
    (¬ ∀ hbar p, SemiclassicalHorizonLaws hbar p → p.Λ = proposed.Λ) := by
  refine ⟨semiclassical_horizon_cannot_entail _ {proposed with micro := proposed.micro + 1} ?_,
    semiclassical_horizon_cannot_entail _ {proposed with G := ⟨proposed.G.val + 1,
      add_pos proposed.G.property one_pos⟩} ?_,
    semiclassical_horizon_cannot_entail _ {proposed with c := ⟨proposed.c.val + 1,
      add_pos proposed.c.property one_pos⟩} ?_,
    semiclassical_horizon_cannot_entail _ {proposed with Λ := proposed.Λ + 1} ?_⟩
  · change proposed.micro + 1 ≠ proposed.micro
    generalize proposed.micro = i
    fin_cases i <;> decide
  · intro eqG
    have hv : proposed.G.val + 1 = proposed.G.val := congrArg Subtype.val eqG
    linarith
  · intro eqC
    have hv : proposed.c.val + 1 = proposed.c.val := congrArg Subtype.val eqC
    linarith
  · change proposed.Λ + 1 ≠ proposed.Λ
    linarith

end

end InevitableLaws
