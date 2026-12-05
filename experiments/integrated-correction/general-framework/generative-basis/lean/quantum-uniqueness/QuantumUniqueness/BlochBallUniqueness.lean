import OperationalSpace.Base
import OperationalSpace.Classicality
import ObservationalChannels.ClassicalL2
import QuantumOperatorLayer.QuantumL3
import CausalSpaceProjection.ComplexNecessity
import CausalSpaceProjection.SpaceHierarchy
import InevitableLaws.UncertaintyAndFourier
import Mathlib.Tactic

/-!
# General D-Dimensional Bloch-Ball GPTs & The D = 3 Self-Dual EPR Uniqueness Theorem

Part of `QuantumUniqueness` (`CFP5`, 4 December 2026). Formalizes:

1. **General `D`-Dimensional Euclidean Bloch-Ball GPT (`BallVec D`, `ballBaseNormSpace D`):**
   Base-norm space on `Fin (D + 1) → ℝ` with Lorentz cone `0 ≤ v 0 ∧ ∑ i, (v i.succ)^2 ≤ (v 0)^2`,
   exact split base-norm `max |v 0| (Real.sqrt (ballRadiusSq D v))`, universal separation for all
   `D : ℕ`, and exact Lorentz-cone self-duality (`ballGPT_self_dual`).
2. **Orthogonal Transitivity & Planar `SO(2)` Subgroups (`ballOrthogonalChannel`,
   `ballGPT_orthogonal_pure_transitive`, `ballPlanarRot`, `ballGPT_rotChannel`,
   `ballGPT_continuous_reversible_ge_two`):**
   General orthogonal matrices `Q : Matrix (Fin D) (Fin D) ℝ` (`Qᵀ * Q = 1`) act reversibly on
   `ballBaseNormSpace D` and act transitively on all pairs of pure Bloch-sphere states via
   Householder reflections; for `D ≥ 2`, `ballPlanarRot` gives a continuous 1-parameter `SO(2)`
   subgroup rotating coordinates `(1, 2)` and sending `e₁` to `e₂` at `θ = π/2`.
3. **Exact Isometric Identifications for `D = 1, 2, 3`:**
   - `ballGPT_one_iso_classicalBit`: `ballBaseNormSpace 1 ≃ classicalBaseNormSpace (Fin 2)`.
   - `ballGPT_two_iso_realRebit`: `ballBaseNormSpace 2 ≃ realQuantumBaseNormSpace (Fin 2)`.
   - `ballGPT_three_iso_complexQubit`: `ballBaseNormSpace 3 ≃ quantumBaseNormSpace (Fin 2)`.
4. **The `D = 3` Self-Dual EPR Uniqueness Theorem (`BallBip`, `ballBip_pairing_unique`,
   `ballEPRMat_self_pairing`, `selfDual_ballBip_epr_forces_D_eq_three`,
   `IsSelfDualAnsatzEPRCandidate`, `selfDual_ansatz_epr_candidate_forces_D_eq_three`,
   `ballBip_D3_bell_basis_orthonormal`, `ballBip_D3_chiral_exclusion`):**
   Assuming local tomography (`BallBip D` of dimension `(D + 1)^2`), unit-sphere pure states span
   `BallVec D`, uniquely fixing the bipartite pairing reproducing product Born rules to
   `ballBipInner D`. Evaluating an orthogonal correlation ansatz `ballEPRMat D O` against itself
   yields `(1 + D) / 4`, which equals `1` if and only if `D = 3`, exceeds `1` for `D ≥ 4`, and
   falls below `1` for `D ≤ 2`. At `D = 3`, four `det = -1` diagonal reflections are mutually
   orthonormal in `BallBip 3` under `ballBipInner 3`, while `1` (`det = +1`) and `-1` (`det = -1`)
   pair negatively (`-1/2 < 0`).
-/

namespace QuantumUniqueness

open scoped BigOperators Matrix
open OperationalSpace OperationalSpace.Models.ClassicalL2 OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer CausalSpaceProjection

/-! ## Section 0: Channel Extensionality & Universal Isometric Channel Helper -/

theorem operationalChannel_ext {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    {Φ Ψ : OperationalChannel B₁ B₂} (h : Φ.map = Ψ.map) : Φ = Ψ := by
  cases Φ
  cases Ψ
  cases h
  rfl

theorem operationalChannel_iso_baseNorm {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : OperationalChannel B₁ B₂) (Ψ : OperationalChannel B₂ B₁)
    (hinv : ∀ x : V₁, Ψ.map (Φ.map x) = x) (x : V₁) :
    B₂.baseSeminorm (Φ.map x) = B₁.baseSeminorm x := by
  apply le_antisymm (Φ.baseSeminorm_dpi x)
  calc
    B₁.baseSeminorm x = B₁.baseSeminorm (Ψ.map (Φ.map x)) := by rw [hinv x]
    _ ≤ B₂.baseSeminorm (Φ.map x) := Ψ.baseSeminorm_dpi (Φ.map x)

theorem operationalChannel_iso_baseDist {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {B₁ : BaseNormSpace V₁} {B₂ : BaseNormSpace V₂}
    (Φ : OperationalChannel B₁ B₂) (Ψ : OperationalChannel B₂ B₁)
    (hinv : ∀ x : V₁, Ψ.map (Φ.map x) = x) (x y : V₁) :
    B₂.baseDist (Φ.map x) (Φ.map y) = B₁.baseDist x y := by
  unfold BaseNormSpace.baseDist
  rw [← map_sub, operationalChannel_iso_baseNorm Φ Ψ hinv (x - y)]

/-! ## Section 1: General D-Dimensional Euclidean Bloch-Ball GPT -/

/-- Carrier vector space `ℝ^(D+1)` for a `D`-dimensional Euclidean Bloch-ball GPT. -/
abbrev BallVec (D : ℕ) : Type := Fin (D + 1) → ℝ

/-- Squared Euclidean radius of the spatial coordinates `1 .. D`. -/
def ballRadiusSq (D : ℕ) (v : BallVec D) : ℝ :=
  ∑ i : Fin D, (v i.succ) ^ 2

/-- Unit linear functional projecting onto the time coordinate `0`. -/
def ballUnit (D : ℕ) : BallVec D →ₗ[ℝ] ℝ :=
  LinearMap.proj 0

theorem ballUnit_apply (D : ℕ) (v : BallVec D) : ballUnit D v = v 0 :=
  rfl

/-- Unit-sphere predicate `∑ i : Fin D, (u i)^2 = 1`. -/
def IsUnitVec (D : ℕ) (u : Fin D → ℝ) : Prop :=
  ∑ i : Fin D, (u i) ^ 2 = 1

/-- Pure Bloch-ball state vector `(1, u)` in `BallVec D`. -/
def ballPureVec (D : ℕ) (u : Fin D → ℝ) : BallVec D :=
  Fin.cons 1 u

theorem ballRadiusSq_nonneg (D : ℕ) (v : BallVec D) : 0 ≤ ballRadiusSq D v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ballRadiusSq_smul (D : ℕ) (c : ℝ) (v : BallVec D) :
    ballRadiusSq D (c • v) = c ^ 2 * ballRadiusSq D v := by
  unfold ballRadiusSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (c * v i.succ) ^ 2 = c ^ 2 * (v i.succ) ^ 2
  ring

theorem ballRadiusSq_add (D : ℕ) (x y : BallVec D) :
    ballRadiusSq D (x + y) =
      ballRadiusSq D x + 2 * (∑ i : Fin D, x i.succ * y i.succ) + ballRadiusSq D y := by
  unfold ballRadiusSq
  have hexp : ∀ i : Fin D, (x i.succ + y i.succ) ^ 2 =
      (x i.succ) ^ 2 + 2 * (x i.succ * y i.succ) + (y i.succ) ^ 2 := fun i => by ring
  simp_rw [Pi.add_apply, hexp, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem ballRadiusSq_sub (D : ℕ) (x y : BallVec D) :
    ballRadiusSq D (x - y) =
      ballRadiusSq D x - 2 * (∑ i : Fin D, x i.succ * y i.succ) + ballRadiusSq D y := by
  unfold ballRadiusSq
  have hexp : ∀ i : Fin D, (x i.succ - y i.succ) ^ 2 =
      (x i.succ) ^ 2 - 2 * (x i.succ * y i.succ) + (y i.succ) ^ 2 := fun i => by ring
  simp_rw [Pi.sub_apply, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem ball_spatial_inner_abs_le (D : ℕ) (x y : BallVec D)
    (hx0 : 0 ≤ x 0) (hx : ballRadiusSq D x ≤ (x 0) ^ 2)
    (hy0 : 0 ≤ y 0) (hy : ballRadiusSq D y ≤ (y 0) ^ 2) :
    |∑ i : Fin D, x i.succ * y i.succ| ≤ x 0 * y 0 := by
  have hcs : (∑ i : Fin D, x i.succ * y i.succ) ^ 2 ≤ ballRadiusSq D x * ballRadiusSq D y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin D => x i.succ) (fun i : Fin D => y i.succ)
  have hmul : ballRadiusSq D x * ballRadiusSq D y ≤ (x 0 * y 0) ^ 2 := by
    calc
      ballRadiusSq D x * ballRadiusSq D y
          ≤ (x 0) ^ 2 * (y 0) ^ 2 :=
        mul_le_mul hx hy (ballRadiusSq_nonneg D y) (sq_nonneg (x 0))
      _ = (x 0 * y 0) ^ 2 := by ring
  have hsq : (∑ i : Fin D, x i.succ * y i.succ) ^ 2 ≤ (x 0 * y 0) ^ 2 := hcs.trans hmul
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (mul_nonneg hx0 hy0))

/-- Optimal positive/negative Lorentz-cone split vector `p` with `unit p = (r + v 0) / 2`. -/
noncomputable def ballPosPart (D : ℕ) (v : BallVec D) : BallVec D :=
  let r := max |v 0| (Real.sqrt (ballRadiusSq D v))
  if r = 0 then 0
  else Fin.cons ((r + v 0) / 2) (fun i => ((r + v 0) / (2 * r)) * v i.succ)

/-- Optimal negative Lorentz-cone split vector `q` with `unit q = (r - v 0) / 2`. -/
noncomputable def ballNegPart (D : ℕ) (v : BallVec D) : BallVec D :=
  let r := max |v 0| (Real.sqrt (ballRadiusSq D v))
  if r = 0 then 0
  else Fin.cons ((r - v 0) / 2) (fun i => -(((r - v 0) / (2 * r)) * v i.succ))

theorem ballPosPart_pos (D : ℕ) (v : BallVec D) :
    0 ≤ (ballPosPart D v) 0 ∧ ballRadiusSq D (ballPosPart D v) ≤ ((ballPosPart D v) 0) ^ 2 := by
  dsimp only [ballPosPart]
  set r := max |v 0| (Real.sqrt (ballRadiusSq D v))
  by_cases hr : r = 0
  · simp [hr, ballRadiusSq]
  · simp only [hr, ↓reduceIte, Fin.cons_zero]
    refine ⟨by linarith [(abs_le.mp (le_max_left |v 0| (Real.sqrt (ballRadiusSq D v)))).1], ?_⟩
    have hsqrt_le : Real.sqrt (ballRadiusSq D v) ≤ r := le_max_right _ _
    have hrad_le : ballRadiusSq D v ≤ r ^ 2 := by
      rw [← Real.sq_sqrt (ballRadiusSq_nonneg D v)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    unfold ballRadiusSq
    simp only [Fin.cons_succ]
    have hsum : (∑ i : Fin D, (((r + v 0) / (2 * r)) * v i.succ) ^ 2) =
        ((r + v 0) / (2 * r)) ^ 2 * ballRadiusSq D v := by
      unfold ballRadiusSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    have hmul := mul_le_mul_of_nonneg_left hrad_le (sq_nonneg ((r + v 0) / (2 * r)))
    have hid : ((r + v 0) / (2 * r)) ^ 2 * r ^ 2 = ((r + v 0) / 2) ^ 2 := by
      field_simp [hr]
    exact hmul.trans_eq hid

theorem ballNegPart_pos (D : ℕ) (v : BallVec D) :
    0 ≤ (ballNegPart D v) 0 ∧ ballRadiusSq D (ballNegPart D v) ≤ ((ballNegPart D v) 0) ^ 2 := by
  dsimp only [ballNegPart]
  set r := max |v 0| (Real.sqrt (ballRadiusSq D v))
  by_cases hr : r = 0
  · simp [hr, ballRadiusSq]
  · simp only [hr, ↓reduceIte, Fin.cons_zero]
    have hv0_le : |v 0| ≤ r := le_max_left _ _
    have hsqrt_le : Real.sqrt (ballRadiusSq D v) ≤ r := le_max_right _ _
    have hv0_pos : v 0 ≤ r := (abs_le.mp hv0_le).2
    have hrad_le : ballRadiusSq D v ≤ r ^ 2 := by
      rw [← Real.sq_sqrt (ballRadiusSq_nonneg D v)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    refine ⟨by linarith, ?_⟩
    unfold ballRadiusSq
    simp only [Fin.cons_succ]
    have hsum : (∑ i : Fin D, (-(((r - v 0) / (2 * r)) * v i.succ)) ^ 2) =
        ((r - v 0) / (2 * r)) ^ 2 * ballRadiusSq D v := by
      unfold ballRadiusSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    have hmul := mul_le_mul_of_nonneg_left hrad_le (sq_nonneg ((r - v 0) / (2 * r)))
    have hid : ((r - v 0) / (2 * r)) ^ 2 * r ^ 2 = ((r - v 0) / 2) ^ 2 := by
      field_simp [hr]
    exact hmul.trans_eq hid

theorem ballPosPart_sub_ballNegPart (D : ℕ) (v : BallVec D) :
    v = ballPosPart D v - ballNegPart D v := by
  dsimp only [ballPosPart, ballNegPart]
  set r := max |v 0| (Real.sqrt (ballRadiusSq D v))
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte, sub_zero]
    have hv0_le : |v 0| ≤ 0 := hr ▸ le_max_left _ _
    have hv0 : v 0 = 0 := abs_eq_zero.mp (le_antisymm hv0_le (abs_nonneg _))
    have hsqrt_le : Real.sqrt (ballRadiusSq D v) ≤ 0 := hr ▸ le_max_right _ _
    have hrad0 : ballRadiusSq D v = 0 := by
      have hsq : Real.sqrt (ballRadiusSq D v) = 0 :=
        le_antisymm hsqrt_le (Real.sqrt_nonneg _)
      rw [← Real.sq_sqrt (ballRadiusSq_nonneg D v), hsq, sq, mul_zero]
    have hsucc : ∀ i : Fin D, v i.succ = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i.succ)).mp hrad0
      intro i
      exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
    funext k
    refine Fin.cases hv0 (fun i => hsucc i) k
  · simp only [hr, ↓reduceIte]
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [Pi.sub_apply, Fin.cons_zero]
      ring
    · simp only [Pi.sub_apply, Fin.cons_succ]
      field_simp [hr]
      ring

theorem ballPosPart_add_ballNegPart_unit (D : ℕ) (v : BallVec D) :
    ballUnit D (ballPosPart D v) + ballUnit D (ballNegPart D v) =
      max |v 0| (Real.sqrt (ballRadiusSq D v)) := by
  dsimp only [ballPosPart, ballNegPart, ballUnit_apply]
  set r := max |v 0| (Real.sqrt (ballRadiusSq D v))
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte, Fin.cons_zero]
    ring

/-- General `D`-dimensional Euclidean Bloch-ball `BaseNormSpace` on `Fin (D + 1) → ℝ`. -/
noncomputable def ballBaseNormSpace (D : ℕ) : BaseNormSpace (BallVec D) where
  cone v := 0 ≤ v 0 ∧ ballRadiusSq D v ≤ (v 0) ^ 2
  cone_zero := ⟨le_rfl, by simp [ballRadiusSq]⟩
  cone_add := fun {x y} hx hy => by
    refine ⟨add_nonneg hx.1 hy.1, ?_⟩
    rw [ballRadiusSq_add]
    have hle := (abs_le.mp (ball_spatial_inner_abs_le D x y hx.1 hx.2 hy.1 hy.2)).2
    have hquad : ballRadiusSq D x + 2 * (∑ i : Fin D, x i.succ * y i.succ) + ballRadiusSq D y ≤
        (x 0) ^ 2 + 2 * (x 0 * y 0) + (y 0) ^ 2 := by
      linarith [hx.2, hy.2]
    have hrhs : (x 0) ^ 2 + 2 * (x 0 * y 0) + (y 0) ^ 2 = ((x + y) 0) ^ 2 := by
      change (x 0) ^ 2 + 2 * (x 0 * y 0) + (y 0) ^ 2 = (x 0 + y 0) ^ 2
      ring
    exact hquad.trans_eq hrhs
  cone_smul := fun {c x} hc hx => by
    refine ⟨mul_nonneg hc hx.1, ?_⟩
    rw [ballRadiusSq_smul]
    change c ^ 2 * ballRadiusSq D x ≤ (c * x 0) ^ 2
    calc
      c ^ 2 * ballRadiusSq D x ≤ c ^ 2 * (x 0) ^ 2 := mul_le_mul_of_nonneg_left hx.2 (sq_nonneg c)
      _ = (c * x 0) ^ 2 := by ring
  generating v :=
    ⟨ballPosPart D v, ballNegPart D v, ballPosPart_pos D v, ballNegPart_pos D v,
      ballPosPart_sub_ballNegPart D v⟩
  trace := ballUnit D
  trace_nonneg := fun hx => hx.1

/-- **Exact Bloch-Ball Base-Norm Formula (`ball_baseNorm_eq`):**
For every `D : ℕ` and `v : BallVec D`, `baseNorm v = max |v 0| (Real.sqrt (ballRadiusSq D v))`. -/
theorem ball_baseNorm_eq (D : ℕ) (v : BallVec D) :
    (ballBaseNormSpace D).baseSeminorm v = max |v 0| (Real.sqrt (ballRadiusSq D v)) := by
  apply le_antisymm
  · have hle := (ballBaseNormSpace D).baseSeminorm_le_of_split
      (ballPosPart_pos D v) (ballNegPart_pos D v) (ballPosPart_sub_ballNegPart D v)
    simpa [ballBaseNormSpace, ballPosPart_add_ballNegPart_unit] using hle
  · refine (ballBaseNormSpace D).le_baseSeminorm fun p q hp hq hEq => ?_
    change max |v 0| (Real.sqrt (ballRadiusSq D v)) ≤ p 0 + q 0
    have hv0 : |v 0| ≤ p 0 + q 0 := by
      have h0 : v 0 = p 0 - q 0 := congrFun hEq 0
      rw [h0]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hp.1, abs_of_nonneg hq.1])
    have hrad : Real.sqrt (ballRadiusSq D v) ≤ p 0 + q 0 := by
      have hrad_sq : ballRadiusSq D v ≤ (p 0 + q 0) ^ 2 := by
        rw [hEq, ballRadiusSq_sub]
        have hinner := (abs_le.mp (ball_spatial_inner_abs_le D p q hp.1 hp.2 hq.1 hq.2)).1
        have hsum : ballRadiusSq D p - 2 * (∑ i : Fin D, p i.succ * q i.succ) + ballRadiusSq D q ≤
            (p 0) ^ 2 + 2 * (p 0 * q 0) + (q 0) ^ 2 := by
          linarith [hp.2, hq.2]
        exact hsum.trans_eq (by ring)
      calc
        Real.sqrt (ballRadiusSq D v) ≤ Real.sqrt ((p 0 + q 0) ^ 2) := Real.sqrt_le_sqrt hrad_sq
        _ = p 0 + q 0 := Real.sqrt_sq (add_nonneg hp.1 hq.1)
    exact max_le hv0 hrad

/-- `ballBaseNormSpace D` is separated (`baseNorm v = 0 → v = 0`) for ALL `D : ℕ`. -/
theorem ball_isSeparated (D : ℕ) : (ballBaseNormSpace D).IsSeparated := by
  intro v hv
  rw [ball_baseNorm_eq] at hv
  have hv0 : v 0 = 0 :=
    abs_eq_zero.mp (le_antisymm (hv ▸ le_max_left _ _) (abs_nonneg _))
  have hsqrt0 : Real.sqrt (ballRadiusSq D v) = 0 :=
    le_antisymm (hv ▸ le_max_right _ _) (Real.sqrt_nonneg _)
  have hrad0 : ballRadiusSq D v = 0 := by
    rw [← Real.sq_sqrt (ballRadiusSq_nonneg D v), hsqrt0, sq, mul_zero]
  have hsucc : ∀ i : Fin D, v i.succ = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i.succ)).mp hrad0
    intro i
    exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  funext k
  exact Fin.cases hv0 hsucc k

/-- **Lorentz-Cone Self-Duality (`ballGPT_self_dual`):**
For every `D : ℕ`, the Lorentz cone `Pos` of `ballBaseNormSpace D` equals its own Euclidean dual cone. -/
theorem ballGPT_self_dual (D : ℕ) (w : BallVec D) :
    (∀ v : BallVec D, (ballBaseNormSpace D).cone v →
      0 ≤ w 0 * v 0 + ∑ i : Fin D, w i.succ * v i.succ) ↔
    (ballBaseNormSpace D).cone w := by
  constructor
  · intro h
    let v₀ : BallVec D := Fin.cons 1 (fun _ => 0)
    have hv₀ : (ballBaseNormSpace D).cone v₀ := by
      refine ⟨by simp [v₀], ?_⟩
      simp [v₀, ballRadiusSq]
    have hw0 : 0 ≤ w 0 := by
      have h0 := h v₀ hv₀
      simpa [v₀] using h0
    let r := Real.sqrt (ballRadiusSq D w)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = ballRadiusSq D w := Real.sq_sqrt (ballRadiusSq_nonneg D w)
    let v₁ : BallVec D := Fin.cons r (fun i => -w i.succ)
    have hv₁ : (ballBaseNormSpace D).cone v₁ := by
      refine ⟨hr_nonneg, ?_⟩
      change (∑ i : Fin D, (-w i.succ) ^ 2) ≤ r ^ 2
      rw [hr_sq]
      unfold ballRadiusSq
      refine le_of_eq (Finset.sum_congr rfl fun i _ => by ring)
    have h1 := h v₁ hv₁
    have hcalc : w 0 * r - ballRadiusSq D w =
        w 0 * v₁ 0 + ∑ i : Fin D, w i.succ * v₁ i.succ := by
      simp only [v₁, Fin.cons_zero, Fin.cons_succ, mul_neg, Finset.sum_neg_distrib]
      unfold ballRadiusSq
      ring_nf
    rw [← hcalc, ← hr_sq] at h1
    refine ⟨hw0, ?_⟩
    rw [← hr_sq]
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
    · rw [← hr0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg (w 0)
    · have hle : r ≤ w 0 := by nlinarith
      exact pow_le_pow_left₀ hr_nonneg hle 2
  · intro hw v hv
    have hcs := (abs_le.mp (ball_spatial_inner_abs_le D w v hw.1 hw.2 hv.1 hv.2)).1
    linarith

/-! ## Section 2: Planar `SO(2)` Continuity & All-Pairs Orthogonal `O(D)` Transitivity -/

/-- Orthogonal matrix linear map on `BallVec D` acting on spatial coordinates `1 .. D`. -/
def ballOrthogonalMap (D : ℕ) (Q : Matrix (Fin D) (Fin D) ℝ) : BallVec D →ₗ[ℝ] BallVec D where
  toFun v := Fin.cons (v 0) (Q *ᵥ (fun i : Fin D => v i.succ))
  map_add' x y := by
    funext k
    refine Fin.cases (by simp) (fun i => ?_) k
    simpa [Fin.cons_succ] using
      congrFun (Matrix.mulVec_add Q (fun j : Fin D => x j.succ) (fun j : Fin D => y j.succ)) i
  map_smul' c x := by
    funext k
    refine Fin.cases (by simp) (fun i => ?_) k
    simpa [Fin.cons_succ] using
      congrFun (Matrix.mulVec_smul Q c (fun j : Fin D => x j.succ)) i

theorem ballOrthogonalMap_unit (D : ℕ) (Q : Matrix (Fin D) (Fin D) ℝ) (v : BallVec D) :
    ballUnit D (ballOrthogonalMap D Q v) = ballUnit D v := by
  simp [ballUnit_apply, ballOrthogonalMap]

theorem ballOrthogonalMap_radiusSq (D : ℕ) (Q : Matrix (Fin D) (Fin D) ℝ)
    (hQ : Qᵀ * Q = 1) (v : BallVec D) :
    ballRadiusSq D (ballOrthogonalMap D Q v) = ballRadiusSq D v := by
  let u : Fin D → ℝ := fun i => v i.succ
  have hnorm : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ u := by
    calc
      (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = ((Q *ᵥ u) ᵥ* Q) ⬝ᵥ u := Matrix.dotProduct_mulVec (Q *ᵥ u) Q u
      _ = (Qᵀ *ᵥ (Q *ᵥ u)) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = ((Qᵀ * Q) *ᵥ u) ⬝ᵥ u := by rw [Matrix.mulVec_mulVec]
      _ = ((1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ u) ⬝ᵥ u := by rw [hQ]
      _ = u ⬝ᵥ u := by rw [Matrix.one_mulVec]
  unfold ballRadiusSq
  simp only [ballOrthogonalMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ]
  simpa only [dotProduct, ← sq, u] using hnorm

/-- Every orthogonal matrix `Q` (`Qᵀ * Q = 1`) induces an `OperationalChannel` on `ballBaseNormSpace D`. -/
noncomputable def ballOrthogonalChannel (D : ℕ) (Q : Matrix (Fin D) (Fin D) ℝ)
    (hQ : Qᵀ * Q = 1) : OperationalChannel (ballBaseNormSpace D) (ballBaseNormSpace D) where
  map := ballOrthogonalMap D Q
  maps_cone := fun {v} hv => by
    refine ⟨?_, ?_⟩
    · simpa [ballOrthogonalMap] using hv.1
    · rw [ballOrthogonalMap_radiusSq D Q hQ v]
      simpa [ballOrthogonalMap] using hv.2
  preserves_trace := fun v => ballOrthogonalMap_unit D Q v

theorem ballOrthogonalChannel_inv (D : ℕ) (Q : Matrix (Fin D) (Fin D) ℝ)
    (hQ1 : Qᵀ * Q = 1) :
    (ballOrthogonalChannel D Qᵀ (by simpa using mul_eq_one_comm.mp hQ1)).comp
        (ballOrthogonalChannel D Q hQ1) =
      PositiveUnitMap.id (ballBaseNormSpace D) ∧
    (ballOrthogonalChannel D Q hQ1).comp
        (ballOrthogonalChannel D Qᵀ (by simpa using mul_eq_one_comm.mp hQ1)) =
      PositiveUnitMap.id (ballBaseNormSpace D) := by
  have hQ2 : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ1
  constructor <;>
  · apply operationalChannel_ext
    refine LinearMap.ext fun v => funext fun k => ?_
    refine Fin.cases (by simp [PositiveUnitMap.comp, PositiveUnitMap.id, ballOrthogonalChannel,
      ballOrthogonalMap]) (fun i => ?_) k
    simp only [PositiveUnitMap.comp, PositiveUnitMap.id, ballOrthogonalChannel,
      LinearMap.comp_apply, LinearMap.id_apply, ballOrthogonalMap, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.cons_succ]
    rw [Matrix.mulVec_mulVec]
    first
    | rw [hQ1, Matrix.one_mulVec]
    | rw [hQ2, Matrix.one_mulVec]

/-- **All-Pairs Pure-State Orthogonal Transitivity (`ballGPT_orthogonal_pure_transitive`):**
For any `D : ℕ` and any two unit-sphere vectors `u, v : Fin D → ℝ`, there exists an orthogonal
matrix `O` (`Oᵀ * O = 1`, constructed as `1` when `u = v` and as the Householder reflection across
`u - v` otherwise) whose operational channel maps `ballPureVec D u` to `ballPureVec D v`. -/
theorem ballGPT_orthogonal_pure_transitive (D : ℕ) (u v : Fin D → ℝ)
    (hu : IsUnitVec D u) (hv : IsUnitVec D v) :
    ∃ (O : Matrix (Fin D) (Fin D) ℝ) (hO : Oᵀ * O = 1),
      (ballOrthogonalChannel D O hO).map (ballPureVec D u) = ballPureVec D v := by
  by_cases huv : u = v
  · refine ⟨1, by simp, ?_⟩
    subst huv
    funext k
    refine Fin.cases (by simp [ballOrthogonalChannel, ballOrthogonalMap, ballPureVec])
      (fun i => ?_) k
    simp [ballOrthogonalChannel, ballOrthogonalMap, ballPureVec]
  · let w : Fin D → ℝ := fun i => u i - v i
    let s : ℝ := ∑ i : Fin D, (w i) ^ 2
    have hs_ne : s ≠ 0 := by
      intro hs0
      apply huv
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).mp hs0
      funext i
      have hwi : w i = 0 := sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
      exact sub_eq_zero.mp hwi
    let O : Matrix (Fin D) (Fin D) ℝ :=
      Matrix.of (fun i j => (if i = j then (1 : ℝ) else 0) - 2 * w i * w j / s)
    have hO : Oᵀ * O = 1 := by
      ext i j
      simp only [O, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      have hterm (k : Fin D) :
          ((if k = i then (1 : ℝ) else 0) - 2 * w k * w i / s) *
            ((if k = j then (1 : ℝ) else 0) - 2 * w k * w j / s) =
          (if k = i ∧ k = j then (1 : ℝ) else 0) -
            (2 * w j / s) * (if k = i then w k else 0) -
            (2 * w i / s) * (if k = j then w k else 0) +
            (4 * w i * w j / s ^ 2) * (w k) ^ 2 := by
        by_cases hki : k = i <;> by_cases hkj : k = j
        · rw [← hki, ← hkj]
          simp
          ring
        · rw [← hki]
          simp [hkj]
          ring
        · rw [← hkj]
          simp [hki]
          ring
        · simp [hki, hkj]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum1 :
          (∑ k : Fin D, if k = i ∧ k = j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · rw [if_pos hij, Finset.sum_eq_single i]
          · simp [hij]
          · intro k _ hk; simp [hk]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        · rw [if_neg hij]
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnot : ¬ (k = i ∧ k = j) := fun h => hij (h.1.symm.trans h.2)
          simp [hnot]
      have hsum2 : (∑ k : Fin D, if k = i then w k else 0) = w i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      have hsum3 : (∑ k : Fin D, if k = j then w k else 0) = w j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hsum4 : (∑ k : Fin D, (w k) ^ 2) = s := rfl
      rw [hsum1, hsum2, hsum3, hsum4]
      field_simp [hs_ne]
      ring
    refine ⟨O, hO, ?_⟩
    funext k
    refine Fin.cases (by simp [ballOrthogonalChannel, ballOrthogonalMap, ballPureVec])
      (fun i => ?_) k
    simp only [ballOrthogonalChannel, ballOrthogonalMap, LinearMap.coe_mk, AddHom.coe_mk,
      ballPureVec, Fin.cons_succ]
    have hwu : 2 * (∑ j : Fin D, w j * u j) = s := by
      have h1 : (∑ j : Fin D, (w j) ^ 2) =
          (∑ j : Fin D, (u j) ^ 2) - 2 * (∑ j : Fin D, u j * v j) + (∑ j : Fin D, (v j) ^ 2) := by
        have hexp (j : Fin D) : (w j) ^ 2 = (u j) ^ 2 - 2 * (u j * v j) + (v j) ^ 2 := by
          dsimp [w]; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h2 : (∑ j : Fin D, w j * u j) =
          (∑ j : Fin D, (u j) ^ 2) - (∑ j : Fin D, u j * v j) := by
        have hexp (j : Fin D) : w j * u j = (u j) ^ 2 - u j * v j := by dsimp [w]; ring
        simp_rw [hexp, Finset.sum_sub_distrib]
      have hu' : ∑ j : Fin D, (u j) ^ 2 = 1 := hu
      have hv' : ∑ j : Fin D, (v j) ^ 2 = 1 := hv
      change 2 * (∑ j : Fin D, w j * u j) = ∑ j : Fin D, (w j) ^ 2
      linarith
    simp only [O, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have htermO (j : Fin D) :
        ((if i = j then (1 : ℝ) else 0) - 2 * w i * w j / s) * u j =
          (if i = j then u j else 0) - (2 * w i / s) * (w j * u j) := by
      by_cases hij : i = j <;> simp [hij] <;> ring
    simp_rw [htermO, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_u : (∑ j : Fin D, if i = j then u j else 0) = u i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hsum_u]
    have hmul : (2 * w i / s) * (∑ j : Fin D, w j * u j) = w i := by
      have hhalf : ∑ j : Fin D, w j * u j = s / 2 := by linarith
      rw [hhalf]
      calc
        (2 * w i / s) * (s / 2) = (w i * s) / s := by ring
        _ = w i := mul_div_cancel_right₀ (w i) hs_ne
    rw [hmul]
    dsimp [w]
    ring

/-- Planar rotation in the fixed coordinate pair `(1, 2)` of `BallVec D` (a continuous `SO(2)`
subgroup for `D ≥ 2`, fixing coordinates `0` and `≥ 3`; identity for `D < 2`). -/
noncomputable def ballPlanarRot (D : ℕ) (θ : ℝ) : BallVec D →ₗ[ℝ] BallVec D where
  toFun v k :=
    if k.val = 0 then v 0
    else if hD : 2 ≤ D then
      if k.val = 1 then Real.cos θ * v ⟨1, by omega⟩ - Real.sin θ * v ⟨2, by omega⟩
      else if k.val = 2 then Real.sin θ * v ⟨1, by omega⟩ + Real.cos θ * v ⟨2, by omega⟩
      else v k
    else v k
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem ballPlanarRot_unit (D : ℕ) (θ : ℝ) (v : BallVec D) :
    ballUnit D (ballPlanarRot D θ v) = ballUnit D v := by
  simp [ballUnit_apply, ballPlanarRot]

theorem ballPlanarRot_radiusSq (D : ℕ) (θ : ℝ) (v : BallVec D) :
    ballRadiusSq D (ballPlanarRot D θ v) = ballRadiusSq D v := by
  by_cases hD : 2 ≤ D
  · unfold ballRadiusSq
    let i0 : Fin D := ⟨0, by omega⟩
    let i1 : Fin D := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsplit (f : Fin D → ℝ) :
        (∑ i : Fin D, f i) =
          f i0 + f i1 + ∑ i ∈ (Finset.univ.erase i0).erase i1, f i := by
      have hi0 : i0 ∈ (Finset.univ : Finset (Fin D)) := Finset.mem_univ i0
      have hi1 : i1 ∈ (Finset.univ : Finset (Fin D)).erase i0 :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
      rw [← Finset.add_sum_erase Finset.univ f hi0,
        ← Finset.add_sum_erase (Finset.univ.erase i0) f hi1]
      ring
    rw [hsplit, hsplit (fun i => (v i.succ) ^ 2)]
    have htail :
        (∑ i ∈ (Finset.univ.erase i0).erase i1, (ballPlanarRot D θ v i.succ) ^ 2) =
          ∑ i ∈ (Finset.univ.erase i0).erase i1, (v i.succ) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
      have hs0 : (i.succ).val ≠ 0 := by simp [Fin.val_succ]
      have hs1 : (i.succ).val ≠ 1 := by simp [Fin.val_succ]; omega
      have hs2 : (i.succ).val ≠ 2 := by simp [Fin.val_succ]; omega
      simp only [ballPlanarRot, LinearMap.coe_mk, AddHom.coe_mk, hs0, hs1, hs2, hD,
        ↓reduceIte, ↓reduceDIte]
    rw [htail]
    have h0val : ballPlanarRot D θ v i0.succ =
        Real.cos θ * v ⟨1, by omega⟩ - Real.sin θ * v ⟨2, by omega⟩ := by
      simp [ballPlanarRot, hD, i0]
    have h1val : ballPlanarRot D θ v i1.succ =
        Real.sin θ * v ⟨1, by omega⟩ + Real.cos θ * v ⟨2, by omega⟩ := by
      simp [ballPlanarRot, hD, i1]
    have hi0s : i0.succ = ⟨1, by omega⟩ := Fin.ext rfl
    have hi1s : i1.succ = ⟨2, by omega⟩ := Fin.ext rfl
    rw [h0val, h1val, hi0s, hi1s]
    have htrig := Real.sin_sq_add_cos_sq θ
    nlinarith [sq (v ⟨1, by omega⟩), sq (v ⟨2, by omega⟩)]
  · unfold ballRadiusSq
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs0 : (i.succ).val ≠ 0 := by simp [Fin.val_succ]
    simp only [ballPlanarRot, LinearMap.coe_mk, AddHom.coe_mk, hs0, hD, ↓reduceIte, ↓reduceDIte]

/-- Planar rotation channel on `ballBaseNormSpace D`. -/
noncomputable def ballGPT_rotChannel (D : ℕ) (θ : ℝ) :
    OperationalChannel (ballBaseNormSpace D) (ballBaseNormSpace D) where
  map := ballPlanarRot D θ
  maps_cone := fun {v} hv => by
    refine ⟨?_, ?_⟩
    · simpa [ballPlanarRot] using hv.1
    · rw [ballPlanarRot_radiusSq D θ v]
      simpa [ballPlanarRot] using hv.2
  preserves_trace := fun v => ballPlanarRot_unit D θ v

theorem ballGPT_rotChannel_zero (D : ℕ) :
    ballGPT_rotChannel D 0 = PositiveUnitMap.id (ballBaseNormSpace D) := by
  apply operationalChannel_ext
  refine LinearMap.ext fun v => funext fun k => ?_
  simp only [PositiveUnitMap.id, LinearMap.id_apply, ballGPT_rotChannel, ballPlanarRot,
    LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hk0 hD hk1 hk2
  · have hk : k = 0 := Fin.ext hk0
    subst hk
    rfl
  · have hk : k = ⟨1, by omega⟩ := Fin.ext hk1
    simp [hk]
  · have hk : k = ⟨2, by omega⟩ := Fin.ext hk2
    simp [hk]
  · rfl
  · rfl

theorem ballGPT_rotChannel_comp_neg (D : ℕ) (θ : ℝ) :
    (ballGPT_rotChannel D (-θ)).comp (ballGPT_rotChannel D θ) =
      PositiveUnitMap.id (ballBaseNormSpace D) := by
  apply operationalChannel_ext
  refine LinearMap.ext fun v => funext fun k => ?_
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext hk0
    subst hk
    simp [PositiveUnitMap.comp, PositiveUnitMap.id, ballGPT_rotChannel, ballPlanarRot]
  · by_cases hD : 2 ≤ D
    · have hv1 : ballPlanarRot D θ v ⟨1, by omega⟩ =
          Real.cos θ * v ⟨1, by omega⟩ - Real.sin θ * v ⟨2, by omega⟩ := by
        simp [ballPlanarRot, hD]
      have hv2 : ballPlanarRot D θ v ⟨2, by omega⟩ =
          Real.sin θ * v ⟨1, by omega⟩ + Real.cos θ * v ⟨2, by omega⟩ := by
        simp [ballPlanarRot, hD]
      by_cases hk1 : k.val = 1
      · have hk : k = ⟨1, by omega⟩ := Fin.ext hk1
        rw [hk]
        change ballPlanarRot D (-θ) (ballPlanarRot D θ v) ⟨1, by omega⟩ = v ⟨1, by omega⟩
        have houter : ballPlanarRot D (-θ) (ballPlanarRot D θ v) ⟨1, by omega⟩ =
            Real.cos (-θ) * (ballPlanarRot D θ v) ⟨1, by omega⟩ -
              Real.sin (-θ) * (ballPlanarRot D θ v) ⟨2, by omega⟩ := by
          simp [ballPlanarRot, hD]
        rw [houter, hv1, hv2, Real.cos_neg, Real.sin_neg]
        have htrig := Real.sin_sq_add_cos_sq θ
        linear_combination v ⟨1, by omega⟩ * htrig
      · by_cases hk2 : k.val = 2
        · have hk : k = ⟨2, by omega⟩ := Fin.ext hk2
          rw [hk]
          change ballPlanarRot D (-θ) (ballPlanarRot D θ v) ⟨2, by omega⟩ = v ⟨2, by omega⟩
          have houter : ballPlanarRot D (-θ) (ballPlanarRot D θ v) ⟨2, by omega⟩ =
              Real.sin (-θ) * (ballPlanarRot D θ v) ⟨1, by omega⟩ +
                Real.cos (-θ) * (ballPlanarRot D θ v) ⟨2, by omega⟩ := by
            simp [ballPlanarRot, hD]
          rw [houter, hv1, hv2, Real.cos_neg, Real.sin_neg]
          have htrig := Real.sin_sq_add_cos_sq θ
          linear_combination v ⟨2, by omega⟩ * htrig
        · simp only [PositiveUnitMap.comp, PositiveUnitMap.id, ballGPT_rotChannel,
            ballPlanarRot, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
            AddHom.coe_mk, hk0, hD, hk1, hk2, ↓reduceIte, ↓reduceDIte]
    · simp only [PositiveUnitMap.comp, PositiveUnitMap.id, ballGPT_rotChannel,
        ballPlanarRot, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
        AddHom.coe_mk, hk0, hD, ↓reduceIte, ↓reduceDIte]

theorem ballGPT_rotChannel_neg_comp (D : ℕ) (θ : ℝ) :
    (ballGPT_rotChannel D θ).comp (ballGPT_rotChannel D (-θ)) =
      PositiveUnitMap.id (ballBaseNormSpace D) := by
  simpa using ballGPT_rotChannel_comp_neg D (-θ)

theorem ballGPT_rotChannel_continuous (D : ℕ) (v : BallVec D) :
    Continuous (fun θ : ℝ => (ballGPT_rotChannel D θ).map v) := by
  apply continuous_pi
  intro k
  simp only [ballGPT_rotChannel, ballPlanarRot, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> fun_prop

/-- **Continuous `SO(2)` Planar Reversibility (`ballGPT_continuous_reversible_ge_two`):**
For every `D ≥ 2`, `ballGPT_rotChannel D θ` gives a continuous one-parameter reversible `SO(2)`
subgroup rotating coordinates `(1, 2)` (while leaving `0` and `≥ 3` fixed) and mapping `e₁`
`(1, 1, 0, ...)` to `e₂` `(1, 0, 1, 0, ...)` at `θ = π / 2`; full all-pairs pure-state
transitivity across arbitrary axes is proved in `ballGPT_orthogonal_pure_transitive`. -/
theorem ballGPT_continuous_reversible_ge_two {D : ℕ} (hD : 2 ≤ D) :
    (∀ θ : ℝ, (ballGPT_rotChannel D (-θ)).comp (ballGPT_rotChannel D θ) =
      PositiveUnitMap.id (ballBaseNormSpace D)) ∧
    (∀ θ : ℝ, (ballGPT_rotChannel D θ).comp (ballGPT_rotChannel D (-θ)) =
      PositiveUnitMap.id (ballBaseNormSpace D)) ∧
    ballGPT_rotChannel D 0 = PositiveUnitMap.id (ballBaseNormSpace D) ∧
    (∀ v : BallVec D, Continuous (fun θ : ℝ => (ballGPT_rotChannel D θ).map v)) ∧
    (∃ x y : State (ballBaseNormSpace D),
      x.val = Fin.cons 1 (fun i => if i.val = 0 then 1 else 0) ∧
      y.val = Fin.cons 1 (fun i => if i.val = 1 then 1 else 0) ∧
      (ballGPT_rotChannel D (Real.pi / 2)).applyState x = y) := by
  refine ⟨ballGPT_rotChannel_comp_neg D, ballGPT_rotChannel_neg_comp D,
    ballGPT_rotChannel_zero D, ballGPT_rotChannel_continuous D, ?_⟩
  let xVec : BallVec D := Fin.cons 1 (fun i => if i.val = 0 then 1 else 0)
  let yVec : BallVec D := Fin.cons 1 (fun i => if i.val = 1 then 1 else 0)
  have hx_pos : (ballBaseNormSpace D).cone xVec := by
    refine ⟨by norm_num [xVec], ?_⟩
    change (∑ i : Fin D, (xVec i.succ) ^ 2) ≤ 1 ^ 2
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · have h0 : xVec (Fin.succ ⟨0, by omega⟩) = 1 := by
        simp only [xVec, Fin.cons_succ]
        simp
      rw [h0]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [xVec, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hy_pos : (ballBaseNormSpace D).cone yVec := by
    refine ⟨by norm_num [yVec], ?_⟩
    change (∑ i : Fin D, (yVec i.succ) ^ 2) ≤ 1 ^ 2
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · have h1 : yVec (Fin.succ ⟨1, by omega⟩) = 1 := by
        simp only [yVec, Fin.cons_succ]
        simp
      rw [h1]
    · intro i _ hi
      have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
      simp [yVec, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let x : State (ballBaseNormSpace D) := ⟨xVec, hx_pos, rfl⟩
  let y : State (ballBaseNormSpace D) := ⟨yVec, hy_pos, rfl⟩
  refine ⟨x, y, rfl, rfl, State.ext ?_⟩
  funext k
  have hx1 : xVec ⟨1, by omega⟩ = 1 := by
    change xVec (Fin.succ ⟨0, by omega⟩) = 1
    simp only [xVec, Fin.cons_succ]
    simp
  have hx2 : xVec ⟨2, by omega⟩ = 0 := by
    change xVec (Fin.succ ⟨1, by omega⟩) = 0
    simp only [xVec, Fin.cons_succ]
    simp
  have hy1 : yVec ⟨1, by omega⟩ = 0 := by
    change yVec (Fin.succ ⟨0, by omega⟩) = 0
    simp only [yVec, Fin.cons_succ]
    simp
  have hy2 : yVec ⟨2, by omega⟩ = 1 := by
    change yVec (Fin.succ ⟨1, by omega⟩) = 1
    simp only [yVec, Fin.cons_succ]
    simp
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext hk0
    rw [hk]
    simp [PositiveUnitMap.applyState, ballGPT_rotChannel, ballPlanarRot, x, y, xVec, yVec]
  · by_cases hk1 : k.val = 1
    · have hk : k = ⟨1, by omega⟩ := Fin.ext hk1
      rw [hk]
      change ballPlanarRot D (Real.pi / 2) xVec ⟨1, by omega⟩ = yVec ⟨1, by omega⟩
      have hrot : ballPlanarRot D (Real.pi / 2) xVec ⟨1, by omega⟩ =
          Real.cos (Real.pi / 2) * xVec ⟨1, by omega⟩ -
            Real.sin (Real.pi / 2) * xVec ⟨2, by omega⟩ := by
        simp [ballPlanarRot, hD]
      rw [hrot, hx1, hx2, hy1, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    · by_cases hk2 : k.val = 2
      · have hk : k = ⟨2, by omega⟩ := Fin.ext hk2
        rw [hk]
        change ballPlanarRot D (Real.pi / 2) xVec ⟨2, by omega⟩ = yVec ⟨2, by omega⟩
        have hrot : ballPlanarRot D (Real.pi / 2) xVec ⟨2, by omega⟩ =
            Real.sin (Real.pi / 2) * xVec ⟨1, by omega⟩ +
              Real.cos (Real.pi / 2) * xVec ⟨2, by omega⟩ := by
          simp [ballPlanarRot, hD]
        rw [hrot, hx1, hx2, hy2, Real.cos_pi_div_two, Real.sin_pi_div_two]
        norm_num
      · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_val_ne hk0)
        have hi0 : i.val ≠ 0 := by simp [Fin.val_succ] at hk1; omega
        have hi1 : i.val ≠ 1 := by simp [Fin.val_succ] at hk2; omega
        have hs0 : (i.succ).val ≠ 0 := by simp [Fin.val_succ]
        have hs1 : (i.succ).val ≠ 1 := by simp [Fin.val_succ]; omega
        have hs2 : (i.succ).val ≠ 2 := by simp [Fin.val_succ]; omega
        change ballPlanarRot D (Real.pi / 2) xVec i.succ = yVec i.succ
        have hrot : ballPlanarRot D (Real.pi / 2) xVec i.succ = xVec i.succ := by
          simp only [ballPlanarRot, LinearMap.coe_mk, AddHom.coe_mk, hs0, hs1, hs2, hD,
            ↓reduceIte, ↓reduceDIte]
        rw [hrot]
        simp [xVec, yVec, hi0, hi1]

/-! ## Section 3: Exact Isometric Identifications for `D = 1, 2, 3` -/

/-! ### 3A. `D = 1` vs Classical Bit (`classicalBaseNormSpace (Fin 2)`) -/

noncomputable def ballOneToBitMap : BallVec 1 →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![(v 0 + v 1) / 2, (v 0 - v 1) / 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp <;> ring

noncomputable def bitToBallOneMap : (Fin 2 → ℝ) →ₗ[ℝ] BallVec 1 where
  toFun p := ![p 0 + p 1, p 0 - p 1]
  map_add' p q := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    funext i
    fin_cases i <;> simp <;> ring

noncomputable def ballOneToBitChannel :
    OperationalChannel (ballBaseNormSpace 1) (classicalBaseNormSpace (Fin 2)) where
  map := ballOneToBitMap
  maps_cone := fun {v} hv => by
    have hv0 : 0 ≤ v 0 := hv.1
    have hv1 : (v 1) ^ 2 ≤ (v 0) ^ 2 := by simpa [ballRadiusSq] using hv.2
    have hle : |v 1| ≤ v 0 := (sq_le_sq.mp hv1).trans_eq (abs_of_nonneg hv0)
    have hbounds := abs_le.mp hle
    intro i
    fin_cases i
    · change 0 ≤ (v 0 + v 1) / 2; linarith
    · change 0 ≤ (v 0 - v 1) / 2; linarith
  preserves_trace := fun v => by
    simp [classicalBaseNormSpace, classicalUnit, Fin.sum_univ_two, ballOneToBitMap,
      ballBaseNormSpace, ballUnit]
    ring

noncomputable def bitToBallOneChannel :
    OperationalChannel (classicalBaseNormSpace (Fin 2)) (ballBaseNormSpace 1) where
  map := bitToBallOneMap
  maps_cone := fun {p} hp => by
    refine ⟨add_nonneg (hp 0) (hp 1), ?_⟩
    simp [ballRadiusSq, bitToBallOneMap]
    nlinarith [hp 0, hp 1]
  preserves_trace := fun p => by
    simp [ballBaseNormSpace, ballUnit, classicalBaseNormSpace, classicalUnit,
      Fin.sum_univ_two, bitToBallOneMap]

theorem ballGPT_one_iso_classicalBit :
    (bitToBallOneChannel.comp ballOneToBitChannel =
      PositiveUnitMap.id (ballBaseNormSpace 1)) ∧
    (ballOneToBitChannel.comp bitToBallOneChannel =
      PositiveUnitMap.id (classicalBaseNormSpace (Fin 2))) ∧
    (∀ v : BallVec 1,
      (classicalBaseNormSpace (Fin 2)).baseSeminorm (ballOneToBitChannel.map v) =
        (ballBaseNormSpace 1).baseSeminorm v) ∧
    (∀ u v : BallVec 1,
      (classicalBaseNormSpace (Fin 2)).baseDist (ballOneToBitChannel.map u)
          (ballOneToBitChannel.map v) =
        (ballBaseNormSpace 1).baseDist u v) := by
  have h1 : ∀ v : BallVec 1, bitToBallOneChannel.map (ballOneToBitChannel.map v) = v := by
    intro v
    funext i
    fin_cases i <;> simp [bitToBallOneChannel, ballOneToBitChannel, bitToBallOneMap,
      ballOneToBitMap] <;> ring
  have h2 : ∀ p : Fin 2 → ℝ, ballOneToBitChannel.map (bitToBallOneChannel.map p) = p := by
    intro p
    funext i
    fin_cases i <;>
      simp [bitToBallOneChannel, ballOneToBitChannel, bitToBallOneMap, ballOneToBitMap]
  refine ⟨operationalChannel_ext (LinearMap.ext h1), operationalChannel_ext (LinearMap.ext h2),
    fun v => operationalChannel_iso_baseNorm ballOneToBitChannel bitToBallOneChannel h1 v,
    fun u v => operationalChannel_iso_baseDist ballOneToBitChannel bitToBallOneChannel h1 u v⟩

/-! ### 3B. `D = 2` vs Real Rebit (`realQuantumBaseNormSpace (Fin 2)`) -/

noncomputable def ballTwoToRealRebitMap : BallVec 2 →ₗ[ℝ] RealSymMat (Fin 2) where
  toFun v :=
    ⟨(1 / 2 : ℝ) • !![v 0 + v 2, v 1; v 1, v 0 - v 2], by
      ext i j
      fin_cases i <;> fin_cases j <;> simp⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pi.add_apply] <;> ring
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

def realRebitToBallTwoMap : RealSymMat (Fin 2) →ₗ[ℝ] BallVec 2 where
  toFun A := ![A.1 0 0 + A.1 1 1, 2 * A.1 0 1, A.1 0 0 - A.1 1 1]
  map_add' A B := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c A := by
    funext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring

theorem realRebit_psd_iff_ballTwo_pos (A : RealSymMat (Fin 2)) :
    RealIsPosSemidef A.1 ↔ (ballBaseNormSpace 2).cone (realRebitToBallTwoMap A) := by
  have hsym : A.1 1 0 = A.1 0 1 := congrFun (congrFun A.2 0) 1
  have hdiff : (A.1 0 0 + A.1 1 1) ^ 2 -
      ((2 * A.1 0 1) ^ 2 + (A.1 0 0 - A.1 1 1) ^ 2) =
      4 * (A.1 0 0 * A.1 1 1 - (A.1 0 1) ^ 2) := by ring
  constructor
  · intro hA
    have ha0 : 0 ≤ A.1 0 0 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hA.2 ![1, 0]
    have hd0 : 0 ≤ A.1 1 1 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hA.2 ![0, 1]
    have hdet : 0 ≤ A.1 0 0 * A.1 1 1 - (A.1 0 1) ^ 2 := by
      by_cases ha : A.1 0 0 = 0
      · have hzero : A.1 0 1 = 0 := by
          by_contra hne
          let s : ℝ := -(A.1 1 1 + 1) / (2 * A.1 0 1)
          have hq := hA.2 ![s, 1]
          have hval : ![s, 1] ⬝ᵥ (A.1 *ᵥ ![s, 1]) = 2 * s * A.1 0 1 + A.1 1 1 := by
            simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, ha, hsym]
            ring
          rw [hval] at hq
          have h2s : 2 * s * A.1 0 1 = -(A.1 1 1 + 1) := by
            dsimp [s]
            field_simp [hne]
          linarith
        simp [ha, hzero]
      · have hapos : 0 < A.1 0 0 := lt_of_le_of_ne ha0 (Ne.symm ha)
        have hq := hA.2 ![A.1 0 1, -A.1 0 0]
        have hval : ![A.1 0 1, -A.1 0 0] ⬝ᵥ (A.1 *ᵥ ![A.1 0 1, -A.1 0 0]) =
            A.1 0 0 * (A.1 0 0 * A.1 1 1 - (A.1 0 1) ^ 2) := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, hsym]
          ring
        rw [hval] at hq
        nlinarith
    refine ⟨add_nonneg ha0 hd0, ?_⟩
    simp [ballRadiusSq, Fin.sum_univ_two, realRebitToBallTwoMap]
    linarith only [hdiff, hdet]
  · intro hv
    have htr : 0 ≤ A.1 0 0 + A.1 1 1 := hv.1
    have hrad : (2 * A.1 0 1) ^ 2 + (A.1 0 0 - A.1 1 1) ^ 2 ≤ (A.1 0 0 + A.1 1 1) ^ 2 := by
      simpa [ballRadiusSq, Fin.sum_univ_two, realRebitToBallTwoMap] using hv.2
    have hdet : 0 ≤ A.1 0 0 * A.1 1 1 - (A.1 0 1) ^ 2 := by linarith
    have had : 0 ≤ A.1 0 0 * A.1 1 1 := by nlinarith [sq_nonneg (A.1 0 1)]
    have ha0 : 0 ≤ A.1 0 0 := by nlinarith
    have hd0 : 0 ≤ A.1 1 1 := by nlinarith
    refine ⟨A.2, fun u => ?_⟩
    have hq : u ⬝ᵥ (A.1 *ᵥ u) =
        A.1 0 0 * (u 0) ^ 2 + 2 * A.1 0 1 * u 0 * u 1 + A.1 1 1 * (u 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]
      ring
    rw [hq]
    by_cases ha : A.1 0 0 = 0
    · have hb : A.1 0 1 = 0 := by nlinarith [ha, hdet, sq_nonneg (A.1 0 1)]
      rw [ha, hb]
      nlinarith [hd0, sq_nonneg (u 1)]
    · have hapos : 0 < A.1 0 0 := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hmul : 0 ≤ A.1 0 0 *
          (A.1 0 0 * (u 0) ^ 2 + 2 * A.1 0 1 * u 0 * u 1 + A.1 1 1 * (u 1) ^ 2) := by
        have hid : A.1 0 0 *
            (A.1 0 0 * (u 0) ^ 2 + 2 * A.1 0 1 * u 0 * u 1 + A.1 1 1 * (u 1) ^ 2) =
            (A.1 0 0 * u 0 + A.1 0 1 * u 1) ^ 2 +
              (A.1 0 0 * A.1 1 1 - (A.1 0 1) ^ 2) * (u 1) ^ 2 := by ring
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
      nlinarith

theorem realRebitToBallTwo_ballTwoToRealRebit (v : BallVec 2) :
    realRebitToBallTwoMap (ballTwoToRealRebitMap v) = v := by
  funext i
  fin_cases i <;> simp [realRebitToBallTwoMap, ballTwoToRealRebitMap] <;> ring

theorem ballTwoToRealRebit_realRebitToBallTwo (A : RealSymMat (Fin 2)) :
    ballTwoToRealRebitMap (realRebitToBallTwoMap A) = A := by
  have hsym : A.1 1 0 = A.1 0 1 := congrFun (congrFun A.2 0) 1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ballTwoToRealRebitMap, realRebitToBallTwoMap, hsym] <;> ring

noncomputable def ballTwoToRealRebitChannel :
    OperationalChannel (ballBaseNormSpace 2) (realQuantumBaseNormSpace (Fin 2)) where
  map := ballTwoToRealRebitMap
  maps_cone := fun {v} hv => by
    refine (realRebit_psd_iff_ballTwo_pos (ballTwoToRealRebitMap v)).mpr ?_
    rwa [realRebitToBallTwo_ballTwoToRealRebit v]
  preserves_trace := fun v => by
    change ((1 / 2 : ℝ) • !![v 0 + v 2, v 1; v 1, v 0 - v 2]).trace = v 0
    simp [Matrix.trace, Fin.sum_univ_two]
    ring

noncomputable def realRebitToBallTwoChannel :
    OperationalChannel (realQuantumBaseNormSpace (Fin 2)) (ballBaseNormSpace 2) where
  map := realRebitToBallTwoMap
  maps_cone := fun {A} hA => (realRebit_psd_iff_ballTwo_pos A).mp hA
  preserves_trace := fun A => by
    change A.1 0 0 + A.1 1 1 = A.1.trace
    simp [Matrix.trace, Fin.sum_univ_two]

theorem ballGPT_two_iso_realRebit :
    (realRebitToBallTwoChannel.comp ballTwoToRealRebitChannel =
      PositiveUnitMap.id (ballBaseNormSpace 2)) ∧
    (ballTwoToRealRebitChannel.comp realRebitToBallTwoChannel =
      PositiveUnitMap.id (realQuantumBaseNormSpace (Fin 2))) ∧
    (∀ v : BallVec 2,
      (realQuantumBaseNormSpace (Fin 2)).cone (ballTwoToRealRebitChannel.map v) ↔
        (ballBaseNormSpace 2).cone v) ∧
    (∀ v : BallVec 2,
      (realQuantumBaseNormSpace (Fin 2)).baseSeminorm (ballTwoToRealRebitChannel.map v) =
        (ballBaseNormSpace 2).baseSeminorm v) ∧
    (∀ u v : BallVec 2,
      (realQuantumBaseNormSpace (Fin 2)).baseDist (ballTwoToRealRebitChannel.map u)
          (ballTwoToRealRebitChannel.map v) =
        (ballBaseNormSpace 2).baseDist u v) := by
  refine ⟨operationalChannel_ext (LinearMap.ext realRebitToBallTwo_ballTwoToRealRebit),
    operationalChannel_ext (LinearMap.ext ballTwoToRealRebit_realRebitToBallTwo), ?_,
    fun v => operationalChannel_iso_baseNorm ballTwoToRealRebitChannel realRebitToBallTwoChannel
      realRebitToBallTwo_ballTwoToRealRebit v,
    fun u v => operationalChannel_iso_baseDist ballTwoToRealRebitChannel realRebitToBallTwoChannel
      realRebitToBallTwo_ballTwoToRealRebit u v⟩
  intro v
  constructor
  · intro h
    simpa [realRebitToBallTwo_ballTwoToRealRebit] using
      (realRebit_psd_iff_ballTwo_pos (ballTwoToRealRebitMap v)).mp h
  · exact ballTwoToRealRebitChannel.maps_cone

/-! ### 3C. `D = 3` vs Complex Qubit (`quantumBaseNormSpace (Fin 2)`) -/

noncomputable def ballThreeToQubitMap : BallVec 3 →ₗ[ℝ] HermMat (Fin 2) where
  toFun v :=
    ⟨((1 / 2 : ℝ) : ℂ) • !![((v 0 + v 3 : ℝ) : ℂ), ⟨v 1, -v 2⟩;
      ⟨v 1, v 2⟩, ((v 0 - v 3 : ℝ) : ℂ)], by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Pi.add_apply] <;> ring
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Pi.smul_apply, smul_eq_mul] <;> ring

noncomputable def qubitToBallThreeMap : HermMat (Fin 2) →ₗ[ℝ] BallVec 3 where
  toFun X := ![(X.1 0 0).re + (X.1 1 1).re, 2 * (X.1 1 0).re,
    2 * (X.1 1 0).im, (X.1 0 0).re - (X.1 1 1).re]
  map_add' X Y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c X := by
    funext i
    fin_cases i <;> simp <;> ring

theorem qubitToBallThree_ballThreeToQubit (v : BallVec 3) :
    qubitToBallThreeMap (ballThreeToQubitMap v) = v := by
  funext i
  fin_cases i <;> simp [qubitToBallThreeMap, ballThreeToQubitMap] <;> ring

theorem ballThreeToQubit_qubitToBallThree (X : HermMat (Fin 2)) :
    ballThreeToQubitMap (qubitToBallThreeMap X) = X := by
  have h00 : (X.1 0 0).im = 0 := (herm_isHermitian X).diag_im_zero 0
  have h11 : (X.1 1 1).im = 0 := (herm_isHermitian X).diag_im_zero 1
  have hconj : X.1 0 1 = star (X.1 1 0) := (herm_isHermitian X).apply_conj 1 0
  have h01re : (X.1 0 1).re = (X.1 1 0).re := by rw [hconj]; simp
  have h01im : (X.1 0 1).im = -(X.1 1 0).im := by rw [hconj]; simp
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [ballThreeToQubitMap, qubitToBallThreeMap, h00, h11, h01re, h01im] <;>
    ring

theorem qubit_psd_iff_ballThree_pos (X : HermMat (Fin 2)) :
    IsPosSemidef X.1 ↔ (ballBaseNormSpace 3).cone (qubitToBallThreeMap X) := by
  have h00 : (X.1 0 0).im = 0 := (herm_isHermitian X).diag_im_zero 0
  have h11 : (X.1 1 1).im = 0 := (herm_isHermitian X).diag_im_zero 1
  have hconj : X.1 0 1 = star (X.1 1 0) := (herm_isHermitian X).apply_conj 1 0
  have h01re : (X.1 0 1).re = (X.1 1 0).re := by rw [hconj]; simp
  have h01im : (X.1 0 1).im = -(X.1 1 0).im := by rw [hconj]; simp
  set a : ℝ := (X.1 0 0).re
  set d : ℝ := (X.1 1 1).re
  set b : ℂ := X.1 0 1
  have hb_norm : b.re ^ 2 + b.im ^ 2 = (X.1 1 0).re ^ 2 + (X.1 1 0).im ^ 2 := by
    simp [b, h01re, h01im]
  have hdiff : (a + d) ^ 2 -
      ((2 * (X.1 1 0).re) ^ 2 + (2 * (X.1 1 0).im) ^ 2 + (a - d) ^ 2) =
      4 * (a * d - (b.re ^ 2 + b.im ^ 2)) := by
    linear_combination 4 * hb_norm
  constructor
  · intro hX
    have ha0 : 0 ≤ a := hX.diag_nonneg 0
    have hd0 : 0 ≤ d := hX.diag_nonneg 1
    have hdet : 0 ≤ a * d - (b.re ^ 2 + b.im ^ 2) := by
      by_cases ha : a = 0
      · have h01 : b = 0 := (hX.apply_eq_zero_of_diag_zero (i := 0) ha 1).1
        simp [ha, h01]
      · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
        let u : Fin 2 → ℂ := ![-b, (a : ℂ)]
        have hq := hX.2 u
        have hX00 : X.1 0 0 = (a : ℂ) := Complex.ext rfl h00
        have hX11 : X.1 1 1 = (d : ℂ) := Complex.ext rfl h11
        have hX10 : X.1 1 0 = star b := by rw [hconj, star_star]
        have hval : (star u ⬝ᵥ (X.1 *ᵥ u)).re = a * (a * d - (b.re ^ 2 + b.im ^ 2)) := by
          simp only [u, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.star_apply, Complex.star_def, hX00, hX11, hX10]
          change ((starRingEnd ℂ (-b) * ((a : ℂ) * -b + b * (a : ℂ))) +
            (starRingEnd ℂ (a : ℂ) * (starRingEnd ℂ b * -b + (d : ℂ) * (a : ℂ)))).re = _
          simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        rw [hval] at hq
        nlinarith only [hq, hapos]
    refine ⟨add_nonneg ha0 hd0, ?_⟩
    simp only [ballRadiusSq, Fin.sum_univ_three, qubitToBallThreeMap, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    change (2 * (X.1 1 0).re) ^ 2 + (2 * (X.1 1 0).im) ^ 2 + (a - d) ^ 2 ≤ (a + d) ^ 2
    linarith only [hdiff, hdet]
  · intro hv
    have htr : 0 ≤ a + d := hv.1
    have hrad : (2 * (X.1 1 0).re) ^ 2 + (2 * (X.1 1 0).im) ^ 2 + (a - d) ^ 2 ≤ (a + d) ^ 2 := by
      simpa [ballRadiusSq, Fin.sum_univ_three, qubitToBallThreeMap, a, d] using hv.2
    have hdet : 0 ≤ a * d - (b.re ^ 2 + b.im ^ 2) := by linarith only [hdiff, hrad]
    have had : 0 ≤ a * d := by nlinarith only [hdet, sq_nonneg b.re, sq_nonneg b.im]
    have ha0 : 0 ≤ a := by nlinarith only [htr, had]
    have hd0 : 0 ≤ d := by nlinarith only [htr, had]
    refine ⟨X.2, fun u => ?_⟩
    have hX00 : X.1 0 0 = (a : ℂ) := Complex.ext rfl h00
    have hX11 : X.1 1 1 = (d : ℂ) := Complex.ext rfl h11
    have hX01 : X.1 0 1 = b := rfl
    have hX10 : X.1 1 0 = star b := by rw [hconj, star_star]
    have hquad : (star u ⬝ᵥ (X.1 *ᵥ u)).re =
        a * ((u 0).re ^ 2 + (u 0).im ^ 2) + d * ((u 1).re ^ 2 + (u 1).im ^ 2) +
          2 * (b.re * ((u 0).re * (u 1).re + (u 0).im * (u 1).im) +
            b.im * ((u 0).im * (u 1).re - (u 0).re * (u 1).im)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
        hX00, hX11, hX01, hX10]
      simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [hquad]
    by_cases ha : a = 0
    · have hb0 : b.re ^ 2 + b.im ^ 2 ≤ 0 := by
        rw [ha, zero_mul, zero_sub] at hdet
        linarith only [hdet]
      have hbre : b.re = 0 := by nlinarith only [hb0, sq_nonneg b.re, sq_nonneg b.im]
      have hbim : b.im = 0 := by nlinarith only [hb0, sq_nonneg b.re, sq_nonneg b.im]
      rw [ha, hbre, hbim]
      simp only [zero_mul, zero_add, mul_zero, add_zero]
      exact mul_nonneg hd0 (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hid : a * (a * ((u 0).re ^ 2 + (u 0).im ^ 2) + d * ((u 1).re ^ 2 + (u 1).im ^ 2) +
            2 * (b.re * ((u 0).re * (u 1).re + (u 0).im * (u 1).im) +
              b.im * ((u 0).im * (u 1).re - (u 0).re * (u 1).im))) =
          (a * (u 0).re + b.re * (u 1).re - b.im * (u 1).im) ^ 2 +
          (a * (u 0).im + b.re * (u 1).im + b.im * (u 1).re) ^ 2 +
          (a * d - (b.re ^ 2 + b.im ^ 2)) * ((u 1).re ^ 2 + (u 1).im ^ 2) := by
        ring
      have hmul : 0 ≤ a * (a * ((u 0).re ^ 2 + (u 0).im ^ 2) + d * ((u 1).re ^ 2 + (u 1).im ^ 2) +
            2 * (b.re * ((u 0).re * (u 1).re + (u 0).im * (u 1).im) +
              b.im * ((u 0).im * (u 1).re - (u 0).re * (u 1).im))) := by
        rw [hid]
        exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (mul_nonneg hdet (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      nlinarith only [hmul, hapos]

noncomputable def ballThreeToQubitChannel :
    OperationalChannel (ballBaseNormSpace 3) (quantumBaseNormSpace (Fin 2)) where
  map := ballThreeToQubitMap
  maps_cone := fun {v} hv => by
    refine (qubit_psd_iff_ballThree_pos (ballThreeToQubitMap v)).mpr ?_
    rwa [qubitToBallThree_ballThreeToQubit v]
  preserves_trace := fun v => by
    change (ballThreeToQubitMap v).1.trace.re = v 0
    simp [ballThreeToQubitMap, Matrix.trace, Fin.sum_univ_two]
    ring

noncomputable def qubitToBallThreeChannel :
    OperationalChannel (quantumBaseNormSpace (Fin 2)) (ballBaseNormSpace 3) where
  map := qubitToBallThreeMap
  maps_cone := fun {X} hX => (qubit_psd_iff_ballThree_pos X).mp hX
  preserves_trace := fun X => by
    change (X.1 0 0).re + (X.1 1 1).re = X.1.trace.re
    simp [Matrix.trace, Fin.sum_univ_two]

theorem ballGPT_three_iso_complexQubit :
    (qubitToBallThreeChannel.comp ballThreeToQubitChannel =
      PositiveUnitMap.id (ballBaseNormSpace 3)) ∧
    (ballThreeToQubitChannel.comp qubitToBallThreeChannel =
      PositiveUnitMap.id (quantumBaseNormSpace (Fin 2))) ∧
    (∀ v : BallVec 3,
      (quantumBaseNormSpace (Fin 2)).cone (ballThreeToQubitChannel.map v) ↔
        (ballBaseNormSpace 3).cone v) ∧
    (∀ v : BallVec 3,
      (quantumBaseNormSpace (Fin 2)).baseSeminorm (ballThreeToQubitChannel.map v) =
        (ballBaseNormSpace 3).baseSeminorm v) ∧
    (∀ u v : BallVec 3,
      (quantumBaseNormSpace (Fin 2)).baseDist (ballThreeToQubitChannel.map u)
          (ballThreeToQubitChannel.map v) =
        (ballBaseNormSpace 3).baseDist u v) := by
  refine ⟨operationalChannel_ext (LinearMap.ext qubitToBallThree_ballThreeToQubit),
    operationalChannel_ext (LinearMap.ext ballThreeToQubit_qubitToBallThree), ?_,
    fun v => operationalChannel_iso_baseNorm ballThreeToQubitChannel qubitToBallThreeChannel
      qubitToBallThree_ballThreeToQubit v,
    fun u v => operationalChannel_iso_baseDist ballThreeToQubitChannel qubitToBallThreeChannel
      qubitToBallThree_ballThreeToQubit u v⟩
  intro v
  constructor
  · intro h
    simpa [qubitToBallThree_ballThreeToQubit] using
      (qubit_psd_iff_ballThree_pos (ballThreeToQubitMap v)).mp h
  · exact ballThreeToQubitChannel.maps_cone

/-! ## Section 4: The `D = 3` Self-Dual EPR Uniqueness Theorem (Locally Tomographic Ansatz)

Following Masanes–Müller (2011) and Masanes, Müller, Augusiak & Pérez-García (2014)
(*Entanglement and the three-dimensionality of the Bloch ball*, J. Math. Phys. 55, 122203,
`arXiv:1111.4060`), `BallBip D` models a locally tomographic bipartite correlation space
(`dim = (D + 1)^2`), which already rules out non-locally-tomographic composites such as the
10-dimensional two-rebit real quantum space vs `3 × 3 = 9`. Within `BallBip D`, product Born
probabilities uniquely fix the pairing to `ballBipInner D`; the sharp self-dual EPR normalization
`ballBipInner D E E = 1` is an explicit ansatz condition inside this inner-product space (rather
than a derived operational bipartite cone construction) and selects `D = 3` uniquely.
Note on sign conventions: `ballEPRMat 3 1` uses the reflected local Bloch convention (`O = 1`,
`det = +1`), whereas `ballBellRefl i` (`det = -1`) gives the standard same-orientation EPR matrices;
`IsSelfDualAnsatzEPRCandidate` admits both orientations. -/

/-- Locally tomographic bipartite `(D + 1) × (D + 1)` real correlation matrix space (`dim = (D + 1)^2`)
for two `D`-dimensional Bloch balls. -/
abbrev BallBip (D : ℕ) : Type := Fin (D + 1) → Fin (D + 1) → ℝ

/-- Outer product `(1, a) ⊗ (1, b)` in `BallBip D`. -/
def ballProdMat (D : ℕ) (a b : Fin D → ℝ) : BallBip D :=
  fun i j => ballPureVec D a i * ballPureVec D b j

/-- General bilinear outer product `u ⊗ v` in `BallBip D`. -/
def ballOuterBilinear (D : ℕ) : BallVec D →ₗ[ℝ] BallVec D →ₗ[ℝ] BallBip D where
  toFun u :=
    { toFun := fun v i j => u i * v j
      map_add' := fun v₁ v₂ => by funext i j; simp [mul_add]
      map_smul' := fun c v => by funext i j; simp [smul_eq_mul]; ring }
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun v => funext fun i => funext fun j => ?_
    simp [add_mul]
  map_smul' c u := by
    refine LinearMap.ext fun v => funext fun i => funext fun j => ?_
    simp [smul_eq_mul]
    ring

/-- Canonical self-dual bipartite inner product `(1 / 4) * ∑ i j, M i j * N i j` on the locally
tomographic correlation space `BallBip D`. -/
noncomputable def ballBipInner (D : ℕ) (M N : BallBip D) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin (D + 1), ∑ j : Fin (D + 1), M i j * N i j

/-- Bilinear-map packaging of `ballBipInner D`. -/
noncomputable def ballBipInnerBilinear (D : ℕ) : BallBip D →ₗ[ℝ] BallBip D →ₗ[ℝ] ℝ where
  toFun M :=
    { toFun := fun N => ballBipInner D M N
      map_add' := fun N₁ N₂ => by
        unfold ballBipInner
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c N => by
        unfold ballBipInner
        simp_rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm (M _ _) c,
          ← Finset.mul_sum]
        ring }
  map_add' M₁ M₂ := by
    refine LinearMap.ext fun N => ?_
    change ballBipInner D (M₁ + M₂) N = ballBipInner D M₁ N + ballBipInner D M₂ N
    unfold ballBipInner
    simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c M := by
    refine LinearMap.ext fun N => ?_
    change ballBipInner D (c • M) N = c * ballBipInner D M N
    unfold ballBipInner
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring

theorem ballBipInner_prodMat (D : ℕ) (a b c d : Fin D → ℝ) :
    ballBipInner D (ballProdMat D a b) (ballProdMat D c d) =
      ((1 + ∑ k : Fin D, a k * c k) / 2) * ((1 + ∑ k : Fin D, b k * d k) / 2) := by
  unfold ballBipInner ballProdMat ballPureVec
  have hsum : (∑ i : Fin (D + 1), ∑ j : Fin (D + 1),
        ((Fin.cons 1 a : BallVec D) i * (Fin.cons 1 b : BallVec D) j) *
          ((Fin.cons 1 c : BallVec D) i * (Fin.cons 1 d : BallVec D) j)) =
      (∑ i : Fin (D + 1), (Fin.cons 1 a : BallVec D) i * (Fin.cons 1 c : BallVec D) i) *
        (∑ j : Fin (D + 1), (Fin.cons 1 b : BallVec D) j * (Fin.cons 1 d : BallVec D) j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_one]
  ring

theorem single_isUnitVec (D : ℕ) (k : Fin D) : IsUnitVec D (Pi.single k (1 : ℝ)) := by
  unfold IsUnitVec
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hm; exact absurd (Finset.mem_univ k) hm

theorem neg_single_isUnitVec (D : ℕ) (k : Fin D) : IsUnitVec D (-(Pi.single k (1 : ℝ))) := by
  unfold IsUnitVec
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hm; exact absurd (Finset.mem_univ k) hm

theorem unit_basis_zero_eq {D : ℕ} (hD : 1 ≤ D) :
    (Pi.single 0 (1 : ℝ) : BallVec D) =
      (1 / 2 : ℝ) • (ballPureVec D (Pi.single ⟨0, hD⟩ 1) +
        ballPureVec D (-(Pi.single ⟨0, hD⟩ 1))) := by
  funext k
  refine Fin.cases (by simp [ballPureVec]; norm_num) (fun i => ?_) k
  simp [ballPureVec]

theorem unit_basis_succ_eq (D : ℕ) (j : Fin D) :
    (Pi.single j.succ (1 : ℝ) : BallVec D) =
      (1 / 2 : ℝ) • (ballPureVec D (Pi.single j 1) -
        ballPureVec D (-(Pi.single j 1))) := by
  funext k
  refine Fin.cases (by simp [ballPureVec]) (fun i => ?_) k
  simp only [ballPureVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Fin.cons_succ, Pi.neg_apply, Pi.single_apply, Fin.succ_inj]
  split_ifs <;> ring

/-- **Bipartite Pairing Uniqueness (`ballBip_pairing_unique`):**
For every `D ≥ 1`, any bilinear form `B` on `BallBip D` reproducing single-system product
probabilities on unit-sphere pure states must equal `ballBipInner D` identically. -/
theorem ballBip_pairing_unique {D : ℕ} (hD : 1 ≤ D)
    (B : BallBip D →ₗ[ℝ] BallBip D →ₗ[ℝ] ℝ)
    (hB : ∀ a b c d : Fin D → ℝ,
      IsUnitVec D a → IsUnitVec D b → IsUnitVec D c → IsUnitVec D d →
      B (ballProdMat D a b) (ballProdMat D c d) =
        ((1 + ∑ k : Fin D, a k * c k) / 2) * ((1 + ∑ k : Fin D, b k * d k) / 2)) :
    ∀ M N : BallBip D, B M N = ballBipInner D M N := by
  let Δ : BallBip D →ₗ[ℝ] BallBip D →ₗ[ℝ] ℝ := B - ballBipInnerBilinear D
  have hΔ_prod : ∀ a b c d : Fin D → ℝ,
      IsUnitVec D a → IsUnitVec D b → IsUnitVec D c → IsUnitVec D d →
      Δ (ballProdMat D a b) (ballProdMat D c d) = 0 := by
    intro a b c d ha hb hc hd
    change B (ballProdMat D a b) (ballProdMat D c d) -
      ballBipInner D (ballProdMat D a b) (ballProdMat D c d) = 0
    rw [hB a b c d ha hb hc hd, ballBipInner_prodMat, sub_self]
  have basis_decomp : ∀ i : Fin (D + 1), ∃ a₁ a₂ : Fin D → ℝ, ∃ s : ℝ,
      IsUnitVec D a₁ ∧ IsUnitVec D a₂ ∧
      (Pi.single i (1 : ℝ) : BallVec D) =
        (1 / 2 : ℝ) • (ballPureVec D a₁ + s • ballPureVec D a₂) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨Pi.single ⟨0, hD⟩ 1, -(Pi.single ⟨0, hD⟩ 1), 1,
        single_isUnitVec D ⟨0, hD⟩, neg_single_isUnitVec D ⟨0, hD⟩,
        by simpa using unit_basis_zero_eq hD⟩
    · exact ⟨Pi.single j 1, -(Pi.single j 1), -1,
        single_isUnitVec D j, neg_single_isUnitVec D j,
        by simpa [sub_eq_add_neg] using unit_basis_succ_eq D j⟩
  have hΔ_left_right_prod : ∀ (i j : Fin (D + 1)) (c d : Fin D → ℝ),
      IsUnitVec D c → IsUnitVec D d →
      Δ (ballOuterBilinear D (Pi.single i 1) (Pi.single j 1)) (ballProdMat D c d) = 0 := by
    intro i j c d hc hd
    obtain ⟨a₁, a₂, s₁, ha₁, ha₂, hi⟩ := basis_decomp i
    obtain ⟨b₁, b₂, s₂, hb₁, hb₂, hj⟩ := basis_decomp j
    rw [hi, hj]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    have h11 : Δ (ballOuterBilinear D (ballPureVec D a₁) (ballPureVec D b₁)) (ballProdMat D c d) = 0 :=
      hΔ_prod a₁ b₁ c d ha₁ hb₁ hc hd
    have h12 : Δ (ballOuterBilinear D (ballPureVec D a₁) (ballPureVec D b₂)) (ballProdMat D c d) = 0 :=
      hΔ_prod a₁ b₂ c d ha₁ hb₂ hc hd
    have h21 : Δ (ballOuterBilinear D (ballPureVec D a₂) (ballPureVec D b₁)) (ballProdMat D c d) = 0 :=
      hΔ_prod a₂ b₁ c d ha₂ hb₁ hc hd
    have h22 : Δ (ballOuterBilinear D (ballPureVec D a₂) (ballPureVec D b₂)) (ballProdMat D c d) = 0 :=
      hΔ_prod a₂ b₂ c d ha₂ hb₂ hc hd
    rw [h11, h12, h21, h22]
    ring
  have hΔ_basis : ∀ i j k l : Fin (D + 1),
      Δ (ballOuterBilinear D (Pi.single i 1) (Pi.single j 1))
        (ballOuterBilinear D (Pi.single k 1) (Pi.single l 1)) = 0 := by
    intro i j k l
    obtain ⟨c₁, c₂, s₁, hc₁, hc₂, hk⟩ := basis_decomp k
    obtain ⟨d₁, d₂, s₂, hd₁, hd₂, hl⟩ := basis_decomp l
    rw [hk, hl]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    have h11 : Δ (ballOuterBilinear D (Pi.single i 1) (Pi.single j 1)) (ballProdMat D c₁ d₁) = 0 :=
      hΔ_left_right_prod i j c₁ d₁ hc₁ hd₁
    have h12 : Δ (ballOuterBilinear D (Pi.single i 1) (Pi.single j 1)) (ballProdMat D c₁ d₂) = 0 :=
      hΔ_left_right_prod i j c₁ d₂ hc₁ hd₂
    have h21 : Δ (ballOuterBilinear D (Pi.single i 1) (Pi.single j 1)) (ballProdMat D c₂ d₁) = 0 :=
      hΔ_left_right_prod i j c₂ d₁ hc₂ hd₁
    have h22 : Δ (ballOuterBilinear D (Pi.single i 1) (Pi.single j 1)) (ballProdMat D c₂ d₂) = 0 :=
      hΔ_left_right_prod i j c₂ d₂ hc₂ hd₂
    have e11 : ballOuterBilinear D (ballPureVec D c₁) (ballPureVec D d₁) = ballProdMat D c₁ d₁ := rfl
    have e12 : ballOuterBilinear D (ballPureVec D c₁) (ballPureVec D d₂) = ballProdMat D c₁ d₂ := rfl
    have e21 : ballOuterBilinear D (ballPureVec D c₂) (ballPureVec D d₁) = ballProdMat D c₂ d₁ := rfl
    have e22 : ballOuterBilinear D (ballPureVec D c₂) (ballPureVec D d₂) = ballProdMat D c₂ d₂ := rfl
    rw [e11, e12, e21, e22, h11, h12, h21, h22]
    ring
  have expand_mat : ∀ X : BallBip D,
      X = ∑ i : Fin (D + 1), ∑ j : Fin (D + 1),
        X i j • ballOuterBilinear D (Pi.single i 1) (Pi.single j 1) := by
    intro X
    funext p q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ballOuterBilinear,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ q) hm
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Ne.symm hi]
    · intro hm; exact absurd (Finset.mem_univ p) hm
  intro M N
  have hΔMN : Δ M N = 0 := by
    conv_lhs => rw [expand_mat M, expand_mat N]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hΔ_basis, mul_zero, Finset.sum_const_zero]
  have hsub : B M N - ballBipInner D M N = 0 := hΔMN
  exact sub_eq_zero.mp hsub

/-- EPR-type correlation matrix `diag(1, O)` in `BallBip D` associated with an orthogonal matrix `O`. -/
def ballEPRMat (D : ℕ) (O : Matrix (Fin D) (Fin D) ℝ) : BallBip D :=
  fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun a => Fin.cases 0 (fun b => O a b) j) i

theorem ballEPRMat_prod_bounds (D : ℕ) (O : Matrix (Fin D) (Fin D) ℝ)
    (hO : Oᵀ * O = 1) (a b : Fin D → ℝ) (ha : IsUnitVec D a) (hb : IsUnitVec D b) :
    0 ≤ ballBipInner D (ballEPRMat D O) (ballProdMat D a b) ∧
      ballBipInner D (ballEPRMat D O) (ballProdMat D a b) ≤ 1 / 2 := by
  have hval : ballBipInner D (ballEPRMat D O) (ballProdMat D a b) =
      (1 / 4 : ℝ) * (1 + ∑ i : Fin D, a i * (O *ᵥ b) i) := by
    unfold ballBipInner ballEPRMat ballProdMat ballPureVec
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    congr 2
    funext i
    refine Finset.sum_congr rfl fun j _ => by ring
  have hOb_sq : (∑ i : Fin D, ((O *ᵥ b) i) ^ 2) = 1 := by
    have hbb : b ⬝ᵥ b = 1 := by simpa only [dotProduct, ← sq] using hb
    have hdot : (O *ᵥ b) ⬝ᵥ (O *ᵥ b) = b ⬝ᵥ b := by
      calc
        (O *ᵥ b) ⬝ᵥ (O *ᵥ b) = ((O *ᵥ b) ᵥ* O) ⬝ᵥ b := Matrix.dotProduct_mulVec (O *ᵥ b) O b
        _ = (Oᵀ *ᵥ (O *ᵥ b)) ⬝ᵥ b := by rw [Matrix.mulVec_transpose]
        _ = ((Oᵀ * O) *ᵥ b) ⬝ᵥ b := by rw [Matrix.mulVec_mulVec]
        _ = ((1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ b) ⬝ᵥ b := by rw [hO]
        _ = b ⬝ᵥ b := by rw [Matrix.one_mulVec]
    simpa only [dotProduct, ← sq] using hdot.trans hbb
  have hcs : (∑ i : Fin D, a i * (O *ᵥ b) i) ^ 2 ≤
      (∑ i : Fin D, (a i) ^ 2) * (∑ i : Fin D, ((O *ᵥ b) i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (O *ᵥ b)
  rw [ha, hOb_sq, mul_one] at hcs
  have habs : |∑ i : Fin D, a i * (O *ᵥ b) i| ≤ 1 := by
    have h := sq_le_sq.mp (hcs.trans_eq (one_pow 2).symm)
    simpa using h
  have hbounds := abs_le.mp habs
  rw [hval]
  constructor <;> linarith

/-- **EPR Self-Pairing Identity (`ballEPRMat_self_pairing`):**
For any `D : ℕ` and orthogonal `O : Matrix (Fin D) (Fin D) ℝ` (`Oᵀ * O = 1`),
`ballBipInner D (ballEPRMat D O) (ballEPRMat D O) = (1 + (D : ℝ)) / 4`. -/
theorem ballEPRMat_self_pairing (D : ℕ) (O : Matrix (Fin D) (Fin D) ℝ) (hO : Oᵀ * O = 1) :
    ballBipInner D (ballEPRMat D O) (ballEPRMat D O) = (1 + (D : ℝ)) / 4 := by
  have htrace : (∑ i : Fin D, ∑ j : Fin D, O i j * O i j) = (D : ℝ) := by
    have htr1 : (Oᵀ * O).trace = (D : ℝ) := by
      rw [hO, Matrix.trace_one, Fintype.card_fin]
    rw [← htr1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  unfold ballBipInner ballEPRMat
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
  have hsub : (∑ i : Fin D, ∑ j : Fin (D + 1),
      (Fin.cases (0 : ℝ) (fun b => O i b) j) * (Fin.cases (0 : ℝ) (fun b => O i b) j)) = (D : ℝ) := by
    calc
      (∑ i : Fin D, ∑ j : Fin (D + 1),
          (Fin.cases (0 : ℝ) (fun b => O i b) j) * (Fin.cases (0 : ℝ) (fun b => O i b) j))
          = ∑ i : Fin D, ∑ j : Fin D, O i j * O i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_succ]
        simp
      _ = (D : ℝ) := htrace
  rw [hsub]
  ring

/-- **The `D = 3` Self-Dual EPR Uniqueness Theorem (`selfDual_ballBip_epr_forces_D_eq_three`):**
Within the locally tomographic inner-product space `(BallBip D, ballBipInner D)`, an orthogonal EPR
correlation matrix `ballEPRMat D O` satisfies the sharp self-dual normalization ansatz
`ballBipInner D (ballEPRMat D O) (ballEPRMat D O) = 1` if and only if `D = 3`; `D ≥ 4` overshoots `1`
(`> 1`, violating probability bounds under self-duality) and `D ≤ 2` undershoots `1` (`< 1`).
(Local tomography `dim = (D + 1)^2` and self-dual norm-1 purity are explicit ansatz inputs.) -/
theorem selfDual_ballBip_epr_forces_D_eq_three (D : ℕ) (O : Matrix (Fin D) (Fin D) ℝ)
    (hO : Oᵀ * O = 1) :
    (ballBipInner D (ballEPRMat D O) (ballEPRMat D O) = 1 ↔ D = 3) ∧
    (4 ≤ D → 1 < ballBipInner D (ballEPRMat D O) (ballEPRMat D O)) ∧
    (D ≤ 2 → ballBipInner D (ballEPRMat D O) (ballEPRMat D O) < 1) := by
  have hself := ballEPRMat_self_pairing D O hO
  refine ⟨?_, ?_, ?_⟩
  · rw [hself]
    constructor
    · intro h
      have hD : (D : ℝ) = 3 := by linarith
      exact_mod_cast hD
    · intro h
      subst h
      norm_num
  · intro hD
    rw [hself]
    have hDc : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  · intro hD
    rw [hself]
    have hDc : (D : ℝ) ≤ 2 := by exact_mod_cast hD
    linarith

/-- Ansatz predicate for a candidate bipartite EPR state `E` in the locally tomographic
inner-product space `BallBip D`: `E` is an orthogonal correlation matrix `ballEPRMat D O`
yielding valid product-state Born probabilities in `[0, 1 / 2]` and satisfying the sharp
self-dual normalization criterion `ballBipInner D E E = 1`. -/
def IsSelfDualAnsatzEPRCandidate (D : ℕ) (E : BallBip D) : Prop :=
  (∃ O : Matrix (Fin D) (Fin D) ℝ, Oᵀ * O = 1 ∧ E = ballEPRMat D O) ∧
  (∀ a b : Fin D → ℝ, IsUnitVec D a → IsUnitVec D b →
    0 ≤ ballBipInner D E (ballProdMat D a b) ∧
      ballBipInner D E (ballProdMat D a b) ≤ 1 / 2) ∧
  ballBipInner D E E = 1

/-- Any `IsSelfDualAnsatzEPRCandidate` forces `D = 3`. -/
theorem selfDual_ansatz_epr_candidate_forces_D_eq_three {D : ℕ} {E : BallBip D}
    (hE : IsSelfDualAnsatzEPRCandidate D E) : D = 3 := by
  rcases hE with ⟨⟨O, hO, rfl⟩, _, hself⟩
  exact (selfDual_ballBip_epr_forces_D_eq_three D O hO).1.mp hself

/-- Combined uniqueness + EPR ansatz theorem for `D ≥ 1`: any bilinear pairing `B` on `BallBip D`
reproducing product Born rules on unit-sphere states forces `D = 3` whenever an orthogonal EPR
correlation matrix `ballEPRMat D O` satisfies `B (ballEPRMat D O) (ballEPRMat D O) = 1`. -/
theorem selfDual_bilinear_epr_forces_D_eq_three {D : ℕ} (hD : 1 ≤ D)
    (B : BallBip D →ₗ[ℝ] BallBip D →ₗ[ℝ] ℝ)
    (hB : ∀ a b c d : Fin D → ℝ,
      IsUnitVec D a → IsUnitVec D b → IsUnitVec D c → IsUnitVec D d →
      B (ballProdMat D a b) (ballProdMat D c d) =
        ((1 + ∑ k : Fin D, a k * c k) / 2) * ((1 + ∑ k : Fin D, b k * d k) / 2))
    (O : Matrix (Fin D) (Fin D) ℝ) (hO : Oᵀ * O = 1)
    (hself : B (ballEPRMat D O) (ballEPRMat D O) = 1) : D = 3 := by
  rw [ballBip_pairing_unique hD B hB] at hself
  exact (selfDual_ballBip_epr_forces_D_eq_three D O hO).1.mp hself

/-- At `D = 3`, `ballEPRMat 3 1` is a valid `IsSelfDualAnsatzEPRCandidate`. It uses the reflected
local Bloch convention (`O = 1`, `det = +1`), while `ballBellRefl i` (`det = -1`) yields standard
same-orientation EPR matrices (`IsSelfDualAnsatzEPRCandidate` admits both orientations). -/
theorem ballEPRMat_D3_is_selfDual_ansatz_candidate :
    IsSelfDualAnsatzEPRCandidate 3 (ballEPRMat 3 1) := by
  refine ⟨⟨1, by simp, rfl⟩, ?_, ?_⟩
  · intro a b ha hb
    exact ballEPRMat_prod_bounds 3 1 (by simp) a b ha hb
  · exact (selfDual_ballBip_epr_forces_D_eq_three 3 1 (by simp)).1.mpr rfl

/-- Four `det = -1` diagonal reflections at `D = 3` corresponding to the four qubit Bell states. -/
def ballBellRefl (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  match i with
  | 0 => Matrix.diagonal ![-1, -1, -1]
  | 1 => Matrix.diagonal ![1, -1, 1]
  | 2 => Matrix.diagonal ![-1, 1, 1]
  | 3 => Matrix.diagonal ![1, 1, -1]

theorem ballBellRefl_orthogonal_det_neg_one (i : Fin 4) :
    (ballBellRefl i)ᵀ * ballBellRefl i = 1 ∧ (ballBellRefl i).det = -1 := by
  fin_cases i <;>
  · constructor
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [ballBellRefl]
    · simp [ballBellRefl, Matrix.det_diagonal, Fin.prod_univ_three]

theorem ballEPRMat_zero_zero (D : ℕ) (O : Matrix (Fin D) (Fin D) ℝ) :
    ballEPRMat D O 0 0 = 1 := rfl

theorem ballEPRMat_zero_succ (D : ℕ) (O : Matrix (Fin D) (Fin D) ℝ) (j : Fin D) :
    ballEPRMat D O 0 j.succ = 0 := rfl

theorem ballEPRMat_succ_zero (D : ℕ) (O : Matrix (Fin D) (Fin D) ℝ) (i : Fin D) :
    ballEPRMat D O i.succ 0 = 0 := rfl

theorem ballEPRMat_succ_succ (D : ℕ) (O : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    ballEPRMat D O i.succ j.succ = O i j := rfl

theorem ballBipInner_epr_epr (D : ℕ) (A B : Matrix (Fin D) (Fin D) ℝ) :
    ballBipInner D (ballEPRMat D A) (ballEPRMat D B) =
      (1 / 4 : ℝ) * (1 + ∑ i : Fin D, ∑ j : Fin D, A i j * B i j) := by
  unfold ballBipInner
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [ballEPRMat_zero_zero, ballEPRMat_zero_succ, mul_one, mul_zero,
    Finset.sum_const_zero, add_zero]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [ballEPRMat_succ_zero, ballEPRMat_succ_succ, mul_zero, zero_add]

/-- **`D = 3` Bell-Basis Orthonormality (`ballBip_D3_bell_basis_orthonormal`):**
At `D = 3`, the four `det = -1` diagonal reflection matrices are mutually orthonormal in
16-dimensional `BallBip 3` under `ballBipInner 3` (projector completeness in `ℂ² ⊗ ℂ²` is
external). -/
theorem ballBip_D3_bell_basis_orthonormal (i j : Fin 4) :
    ballBipInner 3 (ballEPRMat 3 (ballBellRefl i)) (ballEPRMat 3 (ballBellRefl j)) =
      if i = j then 1 else 0 := by
  rw [ballBipInner_epr_epr]
  fin_cases i <;> fin_cases j <;> simp [ballBellRefl, Fin.sum_univ_three]
  all_goals norm_num

/-- **Chiral Exclusion (`ballBip_D3_chiral_exclusion`):**
At `D = 3`, the specific pair `O₁ = 1` (`det = +1`) and `O₂ = -1` (`det = -1`) pairs negatively
(`-1 / 2 < 0`) under `ballBipInner 3`. (Other mixed-sign pairs such as `diag(1, 1, -1)` pair to
`+1 / 2` and require symmetry/orbit extension to exclude as a sector.) -/
theorem ballBip_D3_chiral_exclusion :
    ballBipInner 3 (ballEPRMat 3 1) (ballEPRMat 3 (-1)) = -1 / 2 ∧
      ballBipInner 3 (ballEPRMat 3 1) (ballEPRMat 3 (-1)) < 0 := by
  have hval : ballBipInner 3 (ballEPRMat 3 1) (ballEPRMat 3 (-1)) = -1 / 2 := by
    rw [ballBipInner_epr_epr]
    simp [Fin.sum_univ_three]
    norm_num
  exact ⟨hval, by linarith⟩

end QuantumUniqueness
