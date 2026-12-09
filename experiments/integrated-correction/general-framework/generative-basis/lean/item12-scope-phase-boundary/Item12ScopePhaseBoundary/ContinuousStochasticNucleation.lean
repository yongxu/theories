import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Continuous Stochastic Nucleation & Living Noise Window (`Item12ScopePhaseBoundary.ContinuousStochasticNucleation`)

Row `IT12E`, Pillar 2/3. `L2` Mathlib Std-3 module (`{propext, Classical.choice, Quot.sound}`,
zero `sorry`/`admit`/`axiom`/`lemma`/`private`/`class`/`instance`, zero restricted-word
identifiers, zero market vocabulary).

Formalizes continuous `d`-dimensional Classical Nucleation Theory (CNT) and Freidlin–Wentzell
Arrhenius escape dynamics over `ℝ`:
1. **`d`-Dimensional CNT Free-Energy Functional (`cntFreeEnergy`, `critRadius`, `barrierHeight`):**
   - `F(R) = σ * R ^ (d - 1) - Δf * R ^ d` (`d ≥ 2`, `σ > 0`, `Δf > 0`).
   - Exact critical radius `R* = ((d - 1) / d) * (σ / Δf) > 0` (`critRadius_pos`), positive barrier
     `ΔF* = F(R*) = (σ / d) * R* ^ (d - 1) > 0` (`barrierHeight_eq`, `barrierHeight_pos`).
   - Exact derivative formula (`cntFreeEnergy_hasDerivAt`, `cntFreeEnergy_deriv_factored`), vanishing
     at `R*` (`cntFreeEnergy_deriv_at_critRadius`), strict positive slope on `(0, R*)`
     (`cntFreeEnergy_deriv_pos_subcritical`, subcritical shrink + `StrictMonoOn`), and strict
     negative slope on `(R*, ∞)` (`cntFreeEnergy_deriv_neg_supercritical`, supercritical spontaneous
     growth into the relational basin + `StrictAntiOn`, turning strictly negative past `σ / Δf`).
2. **Arrhenius / Freidlin–Wentzell Escape Rate & Two-Sided Living Noise Window:**
   - `arrheniusRate ΔF ε = Real.exp (-ΔF / ε)` and `retentionProb W_ret ε = 1 - arrheniusRate W_ret ε`.
   - **Frozen-`同` wall:** As `ε → 0+`, escape rate falls below any positive threshold `η > 0`
     (`frozen_wall_below_threshold`, `frozen_wall_tendsto_zero`) and stays at or below `p_nuc`
     whenever `ε ≤ nucleationNoiseFloor ΔF* p_nuc` (`frozen_wall_traps_subfloor`).
   - **Chaos-`乱` wall & two-sided living noise window (`ε_min < ε < ε_max`):** Above
     `disruptionNoiseCeiling W_ret p_disrupt`, post-nucleation disruption reaches `p_disrupt` and
     retention drops below `1 - p_disrupt` (`chaos_wall_breaches_retention`); inside
     `ε_min < ε < ε_max`, both nucleation and retention hold (`living_noise_window_iff`,
     `living_noise_window_nonempty_iff`).
   - **Semipermeable membrane tension reduction (`σ₂ < σ₁`):** Strictly lowers `R*`
     (`membrane_tension_reduction_lowers_radius`), lowers `ΔF*`
     (`membrane_tension_reduction_lowers_barrier`), strictly raises escape rate
     (`membrane_tension_reduction_raises_escape`), and opens a viable living noise window when an
     unshielded high-tension boundary has an empty window (`membrane_tension_reduction_opens_living_window`).
   - **Mean-field unshielded exposure collapse wall:** When unshielded environmental exposure
     cancels bulk driving (`Δf₀ ≤ exposure`), `F(R) > 0` and `deriv F R > 0` for all `R > 0`,
     eliminating the supercritical basin (`mean_field_unshielded_exposure_collapse_wall`).
3. **Dual Boundaries (`验 ⊭`, `独 ⊭`) & Named `Prop` Master Witness:**
   - `nucleation_finite_prefix_noncertification` (`验 ⊭` via `Becoming.FinitePrefixFirewall`).
   - `nucleation_paramIndep_nonentailment` (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`).
   - `NucleationPhaseBoundaryWitness`, `nucleation_phase_boundary_master`, and concrete 3D witness
     `nucleation_concrete_3d_witness`.

## Limitations & Failure Walls
All theorems hold inside the explicit `d`-dimensional CNT free-energy and Freidlin–Wentzell escape
models; empirical correspondence with physical lipid membranes, neural attractors, or real-world
multi-agent ecosystems remains outside these formal proofs (Rule 2). Finite passing prefixes never
certify eternal supercritical retention (`验 ⊭`), and dynamical nucleation inside the living noise
window never entails normative concern toward zero-return outsiders (`独 ⊭`).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.ContinuousStochasticNucleation

open Becoming
open Becoming.Kernel.Modal

/-! ## Section 1: `d`-Dimensional CNT Free-Energy Functional & Critical Barrier -/

/-- `d`-dimensional Classical Nucleation Theory free-energy functional
`F(R) = σ * R ^ (d - 1) - Δf * R ^ d`. -/
def cntFreeEnergy (d : ℕ) (σ Δf R : ℝ) : ℝ :=
  σ * R ^ (d - 1) - Δf * R ^ d

/-- Exact critical radius `R* = ((d - 1) / d) * (σ / Δf)`. -/
noncomputable def critRadius (d : ℕ) (σ Δf : ℝ) : ℝ :=
  (((d : ℝ) - 1) / (d : ℝ)) * (σ / Δf)

/-- Nucleation free-energy barrier `ΔF* = F(R*)`. -/
noncomputable def barrierHeight (d : ℕ) (σ Δf : ℝ) : ℝ :=
  cntFreeEnergy d σ Δf (critRadius d σ Δf)

theorem critRadius_pos {d : ℕ} {σ Δf : ℝ} (hd : 2 ≤ d) (hσ : 0 < σ) (hΔf : 0 < Δf) :
    0 < critRadius d σ Δf := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hNum : 0 < (d : ℝ) - 1 := by linarith
  have hdPos : 0 < (d : ℝ) := by linarith
  exact mul_pos (div_pos hNum hdPos) (div_pos hσ hΔf)

theorem cntFreeEnergy_continuous (d : ℕ) (σ Δf : ℝ) : Continuous (cntFreeEnergy d σ Δf) := by
  unfold cntFreeEnergy
  fun_prop

theorem cntFreeEnergy_hasDerivAt {d : ℕ} (hd : 2 ≤ d) (σ Δf R : ℝ) :
    HasDerivAt (cntFreeEnergy d σ Δf) (R ^ (d - 2) * (σ * ((d : ℝ) - 1) - Δf * (d : ℝ) * R)) R := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (d - 1)) (((d - 1 : ℕ) : ℝ) * R ^ (d - 1 - 1)) R :=
    hasDerivAt_pow (d - 1) R
  have h2 : HasDerivAt (fun x : ℝ => x ^ d) ((d : ℝ) * R ^ (d - 1)) R :=
    hasDerivAt_pow d R
  have hSub := (h1.const_mul σ).sub (h2.const_mul Δf)
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hd2 : d - 1 - 1 = d - 2 := by omega
  have hPow : R ^ (d - 1) = R ^ (d - 2) * R := by
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
  rw [hd1, hd2, hPow] at hSub
  convert hSub using 1
  ring

theorem cntFreeEnergy_deriv_eq {d : ℕ} (hd : 2 ≤ d) (σ Δf R : ℝ) :
    deriv (cntFreeEnergy d σ Δf) R = R ^ (d - 2) * (σ * ((d : ℝ) - 1) - Δf * (d : ℝ) * R) :=
  (cntFreeEnergy_hasDerivAt hd σ Δf R).deriv

theorem cntFreeEnergy_deriv_factored {d : ℕ} (hd : 2 ≤ d) (σ Δf R : ℝ) (hΔf : Δf ≠ 0) :
    deriv (cntFreeEnergy d σ Δf) R = R ^ (d - 2) * ((d : ℝ) * Δf * (critRadius d σ Δf - R)) := by
  rw [cntFreeEnergy_deriv_eq hd σ Δf R]
  have hdPos : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  unfold critRadius
  field_simp [hdPos, hΔf]

/-- The derivative of `cntFreeEnergy` vanishes identically at `critRadius`. -/
theorem cntFreeEnergy_deriv_at_critRadius {d : ℕ} (hd : 2 ≤ d) (σ Δf : ℝ) (hΔf : Δf ≠ 0) :
    deriv (cntFreeEnergy d σ Δf) (critRadius d σ Δf) = 0 := by
  rw [cntFreeEnergy_deriv_factored hd σ Δf (critRadius d σ Δf) hΔf, sub_self, mul_zero, mul_zero]

/-- **Subcritical Shrink Slope (`0 < R < R* → deriv F R > 0`):**
Below the critical radius, free energy increases strictly with `R`, pushing subcritical clusters
back toward dissolution (`R = 0`). -/
theorem cntFreeEnergy_deriv_pos_subcritical {d : ℕ} {σ Δf R : ℝ}
    (hd : 2 ≤ d) (hΔf : 0 < Δf) (hR0 : 0 < R) (hRLt : R < critRadius d σ Δf) :
    0 < deriv (cntFreeEnergy d σ Δf) R := by
  rw [cntFreeEnergy_deriv_factored hd σ Δf R (ne_of_gt hΔf)]
  have hdPos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  exact mul_pos (pow_pos hR0 (d - 2)) (mul_pos (mul_pos hdPos hΔf) (sub_pos.mpr hRLt))

/-- **Supercritical Growth Slope (`R > R* → deriv F R < 0`):**
Above the critical radius, free energy decreases strictly with `R`, driving spontaneous growth
into the supercritical relational basin. -/
theorem cntFreeEnergy_deriv_neg_supercritical {d : ℕ} {σ Δf R : ℝ}
    (hd : 2 ≤ d) (hσ : 0 < σ) (hΔf : 0 < Δf) (hRGt : critRadius d σ Δf < R) :
    deriv (cntFreeEnergy d σ Δf) R < 0 := by
  rw [cntFreeEnergy_deriv_factored hd σ Δf R (ne_of_gt hΔf)]
  have hR0 : 0 < R := lt_trans (critRadius_pos hd hσ hΔf) hRGt
  have hdPos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  exact mul_neg_of_pos_of_neg (pow_pos hR0 (d - 2))
    (mul_neg_of_pos_of_neg (mul_pos hdPos hΔf) (sub_neg.mpr hRGt))

/-- Closed-form nucleation barrier `ΔF* = (σ / d) * R* ^ (d - 1)`. -/
theorem barrierHeight_eq {d : ℕ} (hd : 2 ≤ d) (σ Δf : ℝ) (hΔf : Δf ≠ 0) :
    barrierHeight d σ Δf = (σ / (d : ℝ)) * (critRadius d σ Δf) ^ (d - 1) := by
  unfold barrierHeight cntFreeEnergy
  have hdPos : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have hPow : (critRadius d σ Δf) ^ d = (critRadius d σ Δf) ^ (d - 1) * critRadius d σ Δf := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  rw [hPow]
  have hFactor : σ * (critRadius d σ Δf) ^ (d - 1) -
      Δf * ((critRadius d σ Δf) ^ (d - 1) * critRadius d σ Δf) =
      (critRadius d σ Δf) ^ (d - 1) * (σ - Δf * critRadius d σ Δf) := by ring
  rw [hFactor]
  have hDiff : σ - Δf * critRadius d σ Δf = σ / (d : ℝ) := by
    unfold critRadius
    field_simp [hdPos, hΔf]
    ring
  rw [hDiff]
  ring

/-- **Positive Nucleation Barrier (`ΔF* = F(R*) > 0`):** -/
theorem barrierHeight_pos {d : ℕ} {σ Δf : ℝ} (hd : 2 ≤ d) (hσ : 0 < σ) (hΔf : 0 < Δf) :
    0 < barrierHeight d σ Δf := by
  rw [barrierHeight_eq hd σ Δf (ne_of_gt hΔf)]
  have hdPos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  exact mul_pos (div_pos hσ hdPos) (pow_pos (critRadius_pos hd hσ hΔf) (d - 1))

/-- `cntFreeEnergy` is strictly increasing on the subcritical interval `[0, R*]`. -/
theorem cntFreeEnergy_strictMonoOn_subcritical {d : ℕ} {σ Δf : ℝ}
    (hd : 2 ≤ d) (hΔf : 0 < Δf) :
    StrictMonoOn (cntFreeEnergy d σ Δf) (Set.Icc 0 (critRadius d σ Δf)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (critRadius d σ Δf))
    (cntFreeEnergy_continuous d σ Δf).continuousOn ?_
  intro R hR
  rw [interior_Icc] at hR
  exact cntFreeEnergy_deriv_pos_subcritical hd hΔf hR.1 hR.2

/-- `cntFreeEnergy` is strictly decreasing on the supercritical basin `[R*, ∞)`. -/
theorem cntFreeEnergy_strictAntiOn_supercritical {d : ℕ} {σ Δf : ℝ}
    (hd : 2 ≤ d) (hσ : 0 < σ) (hΔf : 0 < Δf) :
    StrictAntiOn (cntFreeEnergy d σ Δf) (Set.Ici (critRadius d σ Δf)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (critRadius d σ Δf))
    (cntFreeEnergy_continuous d σ Δf).continuousOn ?_
  intro R hR
  rw [interior_Ici] at hR
  exact cntFreeEnergy_deriv_neg_supercritical hd hσ hΔf hR

/-- Past the crossover radius `σ / Δf`, the supercritical free energy is strictly negative. -/
theorem cntFreeEnergy_supercritical_neg_past_crossing {d : ℕ} {σ Δf R : ℝ}
    (hd : 2 ≤ d) (hσ : 0 < σ) (hΔf : 0 < Δf) (hPast : σ / Δf < R) :
    cntFreeEnergy d σ Δf R < 0 := by
  have hRPos : 0 < R := lt_trans (div_pos hσ hΔf) hPast
  have hPow : R ^ d = R ^ (d - 1) * R := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  unfold cntFreeEnergy
  rw [hPow]
  have hEq : σ * R ^ (d - 1) - Δf * (R ^ (d - 1) * R) = R ^ (d - 1) * (σ - Δf * R) := by ring
  rw [hEq]
  have hMul : σ < Δf * R := (div_lt_iff₀' hΔf).mp hPast
  exact mul_neg_of_pos_of_neg (pow_pos hRPos (d - 1)) (sub_neg.mpr hMul)

/-! ## Section 2: Arrhenius Escape, Living Noise Window, Membrane Reduction & Exposure Wall -/

/-- Arrhenius / Freidlin–Wentzell escape rate `Real.exp (-ΔF / ε)`. -/
noncomputable def arrheniusRate (ΔF ε : ℝ) : ℝ :=
  Real.exp (-ΔF / ε)

/-- Post-nucleation retention probability `1 - Real.exp (-W_ret / ε)` against dissolution out of a
metastable relational basin of depth `W_ret`. -/
noncomputable def retentionProb (W_ret ε : ℝ) : ℝ :=
  1 - arrheniusRate W_ret ε

/-- Minimum noise level `ε_min = ΔF* / (-Real.log p_nuc)` required for nucleation rate `> p_nuc`. -/
noncomputable def nucleationNoiseFloor (ΔF p_nuc : ℝ) : ℝ :=
  ΔF / (-Real.log p_nuc)

/-- Maximum noise level `ε_max = W_ret / (-Real.log p_disrupt)` permitting retention above `1 - p_disrupt`. -/
noncomputable def disruptionNoiseCeiling (W_ret p_disrupt : ℝ) : ℝ :=
  W_ret / (-Real.log p_disrupt)

theorem arrheniusRate_pos (ΔF ε : ℝ) : 0 < arrheniusRate ΔF ε :=
  Real.exp_pos _

theorem nucleationNoiseFloor_pos {ΔF p_nuc : ℝ} (hΔF : 0 < ΔF) (hp0 : 0 < p_nuc) (hp1 : p_nuc < 1) :
    0 < nucleationNoiseFloor ΔF p_nuc :=
  div_pos hΔF (neg_pos.mpr (Real.log_neg hp0 hp1))

theorem disruptionNoiseCeiling_pos {W_ret p_disrupt : ℝ}
    (hW : 0 < W_ret) (hp0 : 0 < p_disrupt) (hp1 : p_disrupt < 1) :
    0 < disruptionNoiseCeiling W_ret p_disrupt :=
  div_pos hW (neg_pos.mpr (Real.log_neg hp0 hp1))

theorem arrheniusRate_strictMono_noise {ΔF ε₁ ε₂ : ℝ}
    (hΔF : 0 < ΔF) (hε₁ : 0 < ε₁) (hLt : ε₁ < ε₂) :
    arrheniusRate ΔF ε₁ < arrheniusRate ΔF ε₂ := by
  unfold arrheniusRate
  refine Real.exp_lt_exp.mpr ?_
  have hDiv : ΔF / ε₂ < ΔF / ε₁ := div_lt_div_of_pos_left hΔF hε₁ hLt
  linarith [show -ΔF / ε₁ = -(ΔF / ε₁) by ring, show -ΔF / ε₂ = -(ΔF / ε₂) by ring]

theorem arrheniusRate_strictAnti_barrier {ΔF₁ ΔF₂ ε : ℝ} (hε : 0 < ε) (hLt : ΔF₂ < ΔF₁) :
    arrheniusRate ΔF₁ ε < arrheniusRate ΔF₂ ε := by
  unfold arrheniusRate
  refine Real.exp_lt_exp.mpr ?_
  exact div_lt_div_of_pos_right (neg_lt_neg hLt) hε

/-- **Frozen-`同` Wall (Explicit Threshold):**
For any positive barrier `ΔF > 0` and any positive rate threshold `η > 0`, sufficiently small noise
`0 < ε < ε_f` drives the Arrhenius escape rate strictly below `η`. -/
theorem frozen_wall_below_threshold {ΔF η : ℝ} (hΔF : 0 < ΔF) (hη : 0 < η) :
    ∃ ε_f : ℝ, 0 < ε_f ∧ ∀ ε : ℝ, 0 < ε → ε < ε_f → arrheniusRate ΔF ε < η := by
  by_cases hGe : 1 ≤ η
  · refine ⟨1, zero_lt_one, fun ε hε _ => ?_⟩
    have hNeg : -ΔF / ε < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hΔF) hε
    have hLt1 : arrheniusRate ΔF ε < 1 := Real.exp_lt_one_iff.mpr hNeg
    exact lt_of_lt_of_le hLt1 hGe
  · have hηLt1 : η < 1 := lt_of_not_ge hGe
    have hNegLog : 0 < -Real.log η := neg_pos.mpr (Real.log_neg hη hηLt1)
    refine ⟨ΔF / (-Real.log η), div_pos hΔF hNegLog, fun ε hε hEpsLt => ?_⟩
    have hMul : ε * (-Real.log η) < ΔF := (lt_div_iff₀ hNegLog).mp hEpsLt
    have hDiv : -Real.log η < ΔF / ε := (lt_div_iff₀ hε).mpr (by linarith)
    have hExpArg : -ΔF / ε < Real.log η := by
      linarith [show -ΔF / ε = -(ΔF / ε) by ring]
    calc arrheniusRate ΔF ε = Real.exp (-ΔF / ε) := rfl
      _ < Real.exp (Real.log η) := Real.exp_lt_exp.mpr hExpArg
      _ = η := Real.exp_log hη

/-- **Frozen-`同` Wall (`ε → 0+`):**
The Arrhenius escape rate tends to `0` as `ε → 0` within `(0, ∞)`. -/
theorem frozen_wall_tendsto_zero {ΔF : ℝ} (hΔF : 0 < ΔF) :
    Filter.Tendsto (arrheniusRate ΔF) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hBound⟩ := frozen_wall_below_threshold hΔF hη
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun {ε} hDist hPos => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (arrheniusRate_pos ΔF ε)]
  rw [Real.dist_eq, sub_zero, abs_of_pos hPos] at hDist
  exact hBound ε hPos hDist

/-- Exact noise-floor characterization for surpassing nucleation threshold `p_nuc ∈ (0, 1)`. -/
theorem nucleation_above_floor_iff {ΔF p_nuc ε : ℝ}
    (hp0 : 0 < p_nuc) (hp1 : p_nuc < 1) (hε : 0 < ε) :
    p_nuc < arrheniusRate ΔF ε ↔ nucleationNoiseFloor ΔF p_nuc < ε := by
  have hNegLog : 0 < -Real.log p_nuc := neg_pos.mpr (Real.log_neg hp0 hp1)
  unfold arrheniusRate nucleationNoiseFloor
  rw [← Real.exp_log hp0, Real.exp_lt_exp, Real.exp_log hp0]
  have hEq : -ΔF / ε = -(ΔF / ε) := by ring
  rw [hEq]
  constructor
  · intro hLt
    have hDiv : ΔF / ε < -Real.log p_nuc := by linarith
    have hMul : ΔF < (-Real.log p_nuc) * ε := (div_lt_iff₀ hε).mp hDiv
    exact (div_lt_iff₀ hNegLog).mpr (by linarith)
  · intro hFloor
    have hMul : ΔF < (-Real.log p_nuc) * ε := by
      have := (div_lt_iff₀ hNegLog).mp hFloor
      linarith
    have hDiv : ΔF / ε < -Real.log p_nuc := (div_lt_iff₀ hε).mpr hMul
    linarith

/-- **Frozen-`同` Trap:** For `0 < ε ≤ ε_min`, nucleation never exceeds `p_nuc`. -/
theorem frozen_wall_traps_subfloor {ΔF p_nuc ε : ℝ}
    (hp0 : 0 < p_nuc) (hp1 : p_nuc < 1) (hε : 0 < ε)
    (hLe : ε ≤ nucleationNoiseFloor ΔF p_nuc) :
    arrheniusRate ΔF ε ≤ p_nuc := by
  by_contra hGt
  push Not at hGt
  have hFloor := (nucleation_above_floor_iff hp0 hp1 hε).mp hGt
  linarith

/-- Exact noise-ceiling characterization for maintaining disruption below `p_disrupt ∈ (0, 1)`. -/
theorem disruption_below_ceiling_iff {W_ret p_disrupt ε : ℝ}
    (hp0 : 0 < p_disrupt) (hp1 : p_disrupt < 1) (hε : 0 < ε) :
    arrheniusRate W_ret ε < p_disrupt ↔ ε < disruptionNoiseCeiling W_ret p_disrupt := by
  have hNegLog : 0 < -Real.log p_disrupt := neg_pos.mpr (Real.log_neg hp0 hp1)
  unfold arrheniusRate disruptionNoiseCeiling
  rw [← Real.exp_log hp0, Real.exp_lt_exp, Real.exp_log hp0]
  have hEq : -W_ret / ε = -(W_ret / ε) := by ring
  rw [hEq]
  constructor
  · intro hLt
    have hDiv : -Real.log p_disrupt < W_ret / ε := by linarith
    have hMul : (-Real.log p_disrupt) * ε < W_ret := (lt_div_iff₀ hε).mp hDiv
    exact (lt_div_iff₀ hNegLog).mpr (by linarith)
  · intro hCeil
    have hMul : ε * (-Real.log p_disrupt) < W_ret := (lt_div_iff₀ hNegLog).mp hCeil
    have hDiv : -Real.log p_disrupt < W_ret / ε := (lt_div_iff₀ hε).mpr (by linarith)
    linarith

/-- **Chaos-`乱` Wall (`ε ≥ ε_max` breaches post-nucleation retention):**
Whenever noise meets or exceeds `disruptionNoiseCeiling W_ret p_disrupt`, the dissolution rate
reaches `p_disrupt` and post-nucleation retention drops to at most `1 - p_disrupt`. -/
theorem chaos_wall_breaches_retention {W_ret p_disrupt ε : ℝ}
    (hp0 : 0 < p_disrupt) (hp1 : p_disrupt < 1) (hε : 0 < ε)
    (hGe : disruptionNoiseCeiling W_ret p_disrupt ≤ ε) :
    p_disrupt ≤ arrheniusRate W_ret ε ∧ retentionProb W_ret ε ≤ 1 - p_disrupt := by
  have hRate : p_disrupt ≤ arrheniusRate W_ret ε := by
    by_contra hLt
    push Not at hLt
    have hCeil := (disruption_below_ceiling_iff hp0 hp1 hε).mp hLt
    linarith
  exact ⟨hRate, by unfold retentionProb; linarith⟩

/-- **Two-Sided Living Noise Window (`ε_min < ε < ε_max`):**
Simultaneous nucleation above `p_nuc` and post-nucleation retention above `1 - p_disrupt` hold
at noise `ε > 0` if and only if `ε` lies strictly inside `(ε_min, ε_max)`. -/
theorem living_noise_window_iff {ΔF W_ret p_nuc p_disrupt ε : ℝ}
    (hpn0 : 0 < p_nuc) (hpn1 : p_nuc < 1) (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1)
    (hε : 0 < ε) :
    (p_nuc < arrheniusRate ΔF ε ∧ arrheniusRate W_ret ε < p_disrupt) ↔
      (nucleationNoiseFloor ΔF p_nuc < ε ∧ ε < disruptionNoiseCeiling W_ret p_disrupt) :=
  and_congr
    (nucleation_above_floor_iff hpn0 hpn1 hε)
    (disruption_below_ceiling_iff hpd0 hpd1 hε)

/-- The living noise window is inhabited by a positive `ε` if and only if `ε_min < ε_max`. -/
theorem living_noise_window_nonempty_iff {d : ℕ} {σ Δf W_ret p_nuc p_disrupt : ℝ}
    (hd : 2 ≤ d) (hσ : 0 < σ) (hΔf : 0 < Δf)
    (hpn0 : 0 < p_nuc) (hpn1 : p_nuc < 1) (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1) :
    (∃ ε : ℝ, 0 < ε ∧
        p_nuc < arrheniusRate (barrierHeight d σ Δf) ε ∧ arrheniusRate W_ret ε < p_disrupt) ↔
      nucleationNoiseFloor (barrierHeight d σ Δf) p_nuc < disruptionNoiseCeiling W_ret p_disrupt := by
  have hBarPos := barrierHeight_pos hd hσ hΔf
  have hMinPos := nucleationNoiseFloor_pos hBarPos hpn0 hpn1
  constructor
  · intro ⟨ε, hε, hNuc, hRet⟩
    have hWin := (living_noise_window_iff hpn0 hpn1 hpd0 hpd1 hε).mp ⟨hNuc, hRet⟩
    exact lt_trans hWin.1 hWin.2
  · intro hWinLt
    let ε := (nucleationNoiseFloor (barrierHeight d σ Δf) p_nuc +
      disruptionNoiseCeiling W_ret p_disrupt) / 2
    have hεPos : 0 < ε := by dsimp [ε]; linarith
    refine ⟨ε, hεPos, (living_noise_window_iff hpn0 hpn1 hpd0 hpd1 hεPos).mpr ?_⟩
    dsimp [ε]
    exact ⟨by linarith, by linarith⟩

/-- **Semipermeable Membrane Tension Reduction — Critical Radius:**
Reducing surface tension (`σ₂ < σ₁`) strictly lowers the critical radius `R*`. -/
theorem membrane_tension_reduction_lowers_radius {d : ℕ} {σ₁ σ₂ Δf : ℝ}
    (hd : 2 ≤ d) (hΔf : 0 < Δf) (hLt : σ₂ < σ₁) :
    critRadius d σ₂ Δf < critRadius d σ₁ Δf := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hCoeff : 0 < ((d : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) (by linarith)
  unfold critRadius
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hLt hΔf) hCoeff

/-- **Semipermeable Membrane Tension Reduction — Nucleation Barrier:**
Reducing surface tension (`0 < σ₂ < σ₁`) strictly lowers the nucleation barrier `ΔF*`. -/
theorem membrane_tension_reduction_lowers_barrier {d : ℕ} {σ₁ σ₂ Δf : ℝ}
    (hd : 2 ≤ d) (hσ₂ : 0 < σ₂) (hΔf : 0 < Δf) (hLt : σ₂ < σ₁) :
    barrierHeight d σ₂ Δf < barrierHeight d σ₁ Δf := by
  have hσ₁ : 0 < σ₁ := lt_trans hσ₂ hLt
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hdPos : 0 < (d : ℝ) := by linarith
  rw [barrierHeight_eq hd σ₂ Δf (ne_of_gt hΔf), barrierHeight_eq hd σ₁ Δf (ne_of_gt hΔf)]
  have hFac1 : σ₂ / (d : ℝ) < σ₁ / (d : ℝ) := div_lt_div_of_pos_right hLt hdPos
  have hFac2 : (critRadius d σ₂ Δf) ^ (d - 1) < (critRadius d σ₁ Δf) ^ (d - 1) :=
    pow_lt_pow_left₀ (membrane_tension_reduction_lowers_radius hd hΔf hLt)
      (le_of_lt (critRadius_pos hd hσ₂ hΔf)) (by omega)
  exact mul_lt_mul'' hFac1 hFac2
    (le_of_lt (div_pos hσ₂ hdPos)) (le_of_lt (pow_pos (critRadius_pos hd hσ₂ hΔf) (d - 1)))

/-- **Semipermeable Membrane Tension Reduction — Escape Rate Boost:**
Reducing surface tension (`0 < σ₂ < σ₁`) strictly raises the Arrhenius nucleation escape rate at
any positive noise `ε > 0`. -/
theorem membrane_tension_reduction_raises_escape {d : ℕ} {σ₁ σ₂ Δf ε : ℝ}
    (hd : 2 ≤ d) (hσ₂ : 0 < σ₂) (hΔf : 0 < Δf) (hε : 0 < ε) (hLt : σ₂ < σ₁) :
    arrheniusRate (barrierHeight d σ₁ Δf) ε < arrheniusRate (barrierHeight d σ₂ Δf) ε :=
  arrheniusRate_strictAnti_barrier hε (membrane_tension_reduction_lowers_barrier hd hσ₂ hΔf hLt)

/-- **Membrane Opens the Living Noise Window:**
When high unshielded tension `σ₁` squeezes the living noise window shut (`ε_max ≤ ε_min(σ₁)`),
reducing surface tension to `σ₂ < σ₁` with `ε_min(σ₂) < ε_max` unlocks a nonempty living noise
window while unshielded `σ₁` admits no viable `ε > 0`. -/
theorem membrane_tension_reduction_opens_living_window
    {d : ℕ} {σ₁ σ₂ Δf W_ret p_nuc p_disrupt : ℝ}
    (hd : 2 ≤ d) (hσ₂ : 0 < σ₂) (hσLt : σ₂ < σ₁) (hΔf : 0 < Δf)
    (hpn0 : 0 < p_nuc) (hpn1 : p_nuc < 1) (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1)
    (hClosed1 : disruptionNoiseCeiling W_ret p_disrupt ≤
      nucleationNoiseFloor (barrierHeight d σ₁ Δf) p_nuc)
    (hOpen2 : nucleationNoiseFloor (barrierHeight d σ₂ Δf) p_nuc <
      disruptionNoiseCeiling W_ret p_disrupt) :
    (∀ ε : ℝ, 0 < ε →
      ¬ (p_nuc < arrheniusRate (barrierHeight d σ₁ Δf) ε ∧ arrheniusRate W_ret ε < p_disrupt)) ∧
    (∃ ε : ℝ, 0 < ε ∧
      p_nuc < arrheniusRate (barrierHeight d σ₂ Δf) ε ∧ arrheniusRate W_ret ε < p_disrupt) := by
  have hσ₁ : 0 < σ₁ := lt_trans hσ₂ hσLt
  refine ⟨fun ε hε hBoth => ?_, ?_⟩
  · have hEmpty := (living_noise_window_nonempty_iff hd hσ₁ hΔf hpn0 hpn1 hpd0 hpd1).not.mpr
      (not_lt_of_ge hClosed1)
    exact hEmpty ⟨ε, hε, hBoth⟩
  · exact (living_noise_window_nonempty_iff hd hσ₂ hΔf hpn0 hpn1 hpd0 hpd1).mpr hOpen2

/-- **Mean-Field Unshielded Exposure Collapse Wall:**
When unshielded environmental exposure cancels or overwhelms the bulk driving force
(`Δf₀ ≤ exposure`), the effective free energy `F(R) = σ R^(d-1) - (Δf₀ - exposure) R^d` and its
derivative `deriv F R` remain strictly positive for EVERY `R > 0`, collapsing all droplets back to
zero with no supercritical basin. -/
theorem mean_field_unshielded_exposure_collapse_wall {d : ℕ} {σ Δf₀ exposure R : ℝ}
    (hd : 2 ≤ d) (hσ : 0 < σ) (hExp : Δf₀ ≤ exposure) (hR : 0 < R) :
    0 < cntFreeEnergy d σ (Δf₀ - exposure) R ∧
      0 < deriv (cntFreeEnergy d σ (Δf₀ - exposure)) R := by
  have hEffLe : Δf₀ - exposure ≤ 0 := sub_nonpos.mpr hExp
  have hPow1Pos : 0 < R ^ (d - 1) := pow_pos hR (d - 1)
  have hPow2Pos : 0 < R ^ (d - 2) := pow_pos hR (d - 2)
  have hPowdPos : 0 < R ^ d := pow_pos hR d
  have hF : 0 < cntFreeEnergy d σ (Δf₀ - exposure) R := by
    unfold cntFreeEnergy
    have hNonpos : (Δf₀ - exposure) * R ^ d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hEffLe (le_of_lt hPowdPos)
    have hTerm1 : 0 < σ * R ^ (d - 1) := mul_pos hσ hPow1Pos
    linarith
  have hDeriv : 0 < deriv (cntFreeEnergy d σ (Δf₀ - exposure)) R := by
    rw [cntFreeEnergy_deriv_eq hd σ (Δf₀ - exposure) R]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    have hDm1Pos : 0 < (d : ℝ) - 1 := by linarith
    have hdPos : 0 < (d : ℝ) := by linarith
    have hTerm1 : 0 < σ * ((d : ℝ) - 1) := mul_pos hσ hDm1Pos
    have hTerm2Nonpos : (Δf₀ - exposure) * (d : ℝ) * R ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hEffLe (le_of_lt hdPos)) (le_of_lt hR)
    exact mul_pos hPow2Pos (by linarith)
  exact ⟨hF, hDeriv⟩

/-! ## Section 3: Dual Boundaries (`验 ⊭`, `独 ⊭`) & Named `Prop` Master Witness -/

/-- Finite-prefix observation of a nucleation trajectory `(R_t, σ_t)` over steps `0 .. T - 1`. -/
def nucleationPrefix (T : ℕ) (tr : ℕ → ℝ × ℝ) : List (ℝ × ℝ) :=
  (List.range T).map tr

/-- Eternal supercritical nucleation and membrane tension cap along `(R_t, σ_t)`. -/
def eternalNucleusRetained (RStar σCap : ℝ) (tr : ℕ → ℝ × ℝ) : Prop :=
  ∀ t : ℕ, RStar < (tr t).1 ∧ (tr t).2 ≤ σCap

/-- Eternally supercritical and membrane-shielded trajectory `(R* + 1, σLow)`. -/
def steadySupercriticalTrace (RStar σLow : ℝ) (_ : ℕ) : ℝ × ℝ :=
  (RStar + 1, σLow)

/-- Trajectory matching `steadySupercriticalTrace` for `t < T` and collapsing subcritically
`(R* / 2, σHigh)` at `t ≥ T`. -/
noncomputable def postHorizonDissolutionTrace (RStar σLow σHigh : ℝ) (T t : ℕ) : ℝ × ℝ :=
  if t < T then (RStar + 1, σLow) else (RStar / 2, σHigh)

theorem nucleationPrefix_agree_before (RStar σLow σHigh : ℝ) (T : ℕ) :
    nucleationPrefix T (steadySupercriticalTrace RStar σLow) =
      nucleationPrefix T (postHorizonDissolutionTrace RStar σLow σHigh T) := by
  unfold nucleationPrefix
  apply List.map_congr_left
  intro t ht
  have hLt : t < T := List.mem_range.mp ht
  simp [steadySupercriticalTrace, postHorizonDissolutionTrace, hLt]

/-- **`验 ⊭` (`nucleation_finite_prefix_noncertification`):**
No classifier closed under `T`-step prefix equality certifies eternal supercritical retention
against post-horizon subcritical collapse (`Becoming.FinitePrefixFirewall`). -/
theorem nucleation_finite_prefix_noncertification {RStar σLow σHigh : ℝ}
    (hR : 0 < RStar) (T : ℕ) (cert : (ℕ → ℝ × ℝ) → Prop)
    (hClosed : Kernel.Modal.Closed (fun a b => nucleationPrefix T a = nucleationPrefix T b) cert) :
    ¬ ((∀ tr, eternalNucleusRetained RStar σLow tr → cert tr) ∧
      (∀ tr, cert tr → eternalNucleusRetained RStar σLow tr)) := by
  have hAgree := nucleationPrefix_agree_before RStar σLow σHigh T
  have hYes : eternalNucleusRetained RStar σLow (steadySupercriticalTrace RStar σLow) :=
    fun _ => ⟨by simp [steadySupercriticalTrace], le_rfl⟩
  have hNo : ¬ eternalNucleusRetained RStar σLow (postHorizonDissolutionTrace RStar σLow σHigh T) := by
    intro hAll
    have hT := (hAll T).1
    simp [postHorizonDissolutionTrace] at hT
    linarith
  exact (FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => nucleationPrefix T a = nucleationPrefix T b)
    hAgree hYes hNo cert hClosed).2.2

/-- Dynamical parameter bundle for `独 ⊭` non-entailment of one-way outsider concern. -/
structure NucleationDynamicsParams where
  d : ℕ
  σ : ℝ
  Δf : ℝ
  W_ret : ℝ
  p_nuc : ℝ
  p_disrupt : ℝ
  ε : ℝ

/-- Dynamical law encoding CNT nucleation and retention inside the living noise window,
independent of `care : Bool`. -/
def nucleationWindowDynamicsLaw (p : NucleationDynamicsParams) (_ : Bool) : Prop :=
  2 ≤ p.d ∧ 0 < p.σ ∧ 0 < p.Δf ∧ 0 < p.W_ret ∧
    0 < p.p_nuc ∧ p.p_nuc < 1 ∧ 0 < p.p_disrupt ∧ p.p_disrupt < 1 ∧ 0 < p.ε ∧
    p.p_nuc < arrheniusRate (barrierHeight p.d p.σ p.Δf) p.ε ∧
    arrheniusRate p.W_ret p.ε < p.p_disrupt

noncomputable def concrete3dShieldedParams : NucleationDynamicsParams where
  d := 3
  σ := 1
  Δf := 1
  W_ret := 2
  p_nuc := Real.exp (-1)
  p_disrupt := Real.exp (-2)
  ε := 1 / 2

theorem concrete3dShieldedParams_in_window :
    nucleationWindowDynamicsLaw concrete3dShieldedParams false := by
  have hBar : barrierHeight 3 1 1 = 4 / 27 := by
    rw [barrierHeight_eq (by decide) 1 1 (by norm_num)]
    unfold critRadius
    norm_num
  have hNuc : Real.exp (-1) < arrheniusRate (barrierHeight 3 1 1) (1 / 2) := by
    rw [hBar]
    unfold arrheniusRate
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hRet : arrheniusRate 2 (1 / 2) < Real.exp (-2) := by
    unfold arrheniusRate
    exact Real.exp_lt_exp.mpr (by norm_num)
  refine ⟨by decide, by norm_num [concrete3dShieldedParams], by norm_num [concrete3dShieldedParams],
    by norm_num [concrete3dShieldedParams], Real.exp_pos _, ?_, Real.exp_pos _, ?_,
    by norm_num [concrete3dShieldedParams], hNuc, hRet⟩
  · exact Real.exp_lt_one_iff.mpr (by norm_num)
  · exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- **`独 ⊭` (`nucleation_paramIndep_nonentailment`):**
Satisfying all CNT barrier, nucleation, and post-nucleation retention conditions inside the living
noise window is `Becoming.Kernel.Modal.ParamIndep` with respect to evaluative inclusion of
uncoupled one-way outsiders (`care : Bool`), hence by `ParamIndep.cannot_entail` never entails
counting one-way outsiders. -/
theorem nucleation_paramIndep_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d₀ : Dyn) (Target : Bool → Prop),
      Kernel.Modal.ParamIndep dynLaw ∧
        dynLaw d₀ false ∧
        ¬ Target false ∧
        Target true ∧
        ¬ (∀ d' care, dynLaw d' care → Target care) := by
  let Target : Bool → Prop := fun care => care = true
  have hInd : Kernel.Modal.ParamIndep nucleationWindowDynamicsLaw := fun _ _ _ h => h
  have hHold : nucleationWindowDynamicsLaw concrete3dShieldedParams false :=
    concrete3dShieldedParams_in_window
  have hNoEnt : ¬ (∀ d' care, nucleationWindowDynamicsLaw d' care → Target care) :=
    Kernel.Modal.ParamIndep.cannot_entail (law := nucleationWindowDynamicsLaw) hInd
      (d := concrete3dShieldedParams) (v := false) hHold (v₀ := false) Bool.noConfusion
  exact ⟨NucleationDynamicsParams, nucleationWindowDynamicsLaw, concrete3dShieldedParams,
    Target, hInd, hHold, Bool.noConfusion, rfl, hNoEnt⟩

/-- Named `Prop` witness unifying CNT barrier geometry, living noise window, frozen-`同` and
chaos-`乱` walls, semipermeable membrane tension reduction, mean-field unshielded exposure
collapse, and `验 ⊭` / `独 ⊭` boundaries. -/
structure NucleationPhaseBoundaryWitness
    (d : ℕ) (σ₁ σ₂ Δf W_ret p_nuc p_disrupt ε_live : ℝ) : Prop where
  barrier_pos : 0 < barrierHeight d σ₂ Δf
  subcritical_shrink : ∀ R, 0 < R → R < critRadius d σ₂ Δf → 0 < deriv (cntFreeEnergy d σ₂ Δf) R
  supercritical_growth : ∀ R, critRadius d σ₂ Δf < R → deriv (cntFreeEnergy d σ₂ Δf) R < 0
  membrane_lowers_radius : critRadius d σ₂ Δf < critRadius d σ₁ Δf
  membrane_lowers_barrier : barrierHeight d σ₂ Δf < barrierHeight d σ₁ Δf
  membrane_raises_escape :
    arrheniusRate (barrierHeight d σ₁ Δf) ε_live < arrheniusRate (barrierHeight d σ₂ Δf) ε_live
  living_window_nucleates : p_nuc < arrheniusRate (barrierHeight d σ₂ Δf) ε_live
  living_window_retains : arrheniusRate W_ret ε_live < p_disrupt
  frozen_wall : ∀ η, 0 < η → ∃ ε_f, 0 < ε_f ∧
    ∀ ε, 0 < ε → ε < ε_f → arrheniusRate (barrierHeight d σ₂ Δf) ε < η
  chaos_wall : ∀ ε, disruptionNoiseCeiling W_ret p_disrupt ≤ ε →
    p_disrupt ≤ arrheniusRate W_ret ε ∧ retentionProb W_ret ε ≤ 1 - p_disrupt
  mean_field_collapse : ∀ expAmt, Δf ≤ expAmt → ∀ R, 0 < R →
    0 < cntFreeEnergy d σ₂ (Δf - expAmt) R ∧ 0 < deriv (cntFreeEnergy d σ₂ (Δf - expAmt)) R
  prefix_noncert : ∀ T cert,
    Kernel.Modal.Closed (fun a b => nucleationPrefix T a = nucleationPrefix T b) cert →
    ¬ ((∀ tr, eternalNucleusRetained (critRadius d σ₂ Δf) σ₂ tr → cert tr) ∧
      (∀ tr, cert tr → eternalNucleusRetained (critRadius d σ₂ Δf) σ₂ tr))
  paramIndep_nonentail :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d₀ : Dyn) (Target : Bool → Prop),
      Kernel.Modal.ParamIndep dynLaw ∧ dynLaw d₀ false ∧ ¬ Target false ∧ Target true ∧
      ¬ (∀ d' care, dynLaw d' care → Target care)

/-- Master theorem constructing `NucleationPhaseBoundaryWitness` for any valid parameter tuple
lying inside the living noise window under membrane tension reduction `σ₂ < σ₁`. -/
theorem nucleation_phase_boundary_master
    {d : ℕ} {σ₁ σ₂ Δf W_ret p_nuc p_disrupt ε_live : ℝ}
    (hd : 2 ≤ d) (hσ₂ : 0 < σ₂) (hσLt : σ₂ < σ₁) (hΔf : 0 < Δf) (hW : 0 < W_ret)
    (hpn0 : 0 < p_nuc) (hpn1 : p_nuc < 1) (hpd0 : 0 < p_disrupt) (hpd1 : p_disrupt < 1)
    (hεPos : 0 < ε_live)
    (hFloor : nucleationNoiseFloor (barrierHeight d σ₂ Δf) p_nuc < ε_live)
    (hCeil : ε_live < disruptionNoiseCeiling W_ret p_disrupt) :
    NucleationPhaseBoundaryWitness d σ₁ σ₂ Δf W_ret p_nuc p_disrupt ε_live := by
  have hBarPos := barrierHeight_pos hd hσ₂ hΔf
  have hRadPos := critRadius_pos hd hσ₂ hΔf
  have hWin := (living_noise_window_iff hpn0 hpn1 hpd0 hpd1 hεPos).mpr ⟨hFloor, hCeil⟩
  have hCeilPos := disruptionNoiseCeiling_pos hW hpd0 hpd1
  exact {
    barrier_pos := hBarPos
    subcritical_shrink := fun _ hR0 hRLt => cntFreeEnergy_deriv_pos_subcritical hd hΔf hR0 hRLt
    supercritical_growth := fun _ hRGt => cntFreeEnergy_deriv_neg_supercritical hd hσ₂ hΔf hRGt
    membrane_lowers_radius := membrane_tension_reduction_lowers_radius hd hΔf hσLt
    membrane_lowers_barrier := membrane_tension_reduction_lowers_barrier hd hσ₂ hΔf hσLt
    membrane_raises_escape := membrane_tension_reduction_raises_escape hd hσ₂ hΔf hεPos hσLt
    living_window_nucleates := hWin.1
    living_window_retains := hWin.2
    frozen_wall := fun _ hη => frozen_wall_below_threshold hBarPos hη
    chaos_wall := fun ε hGe =>
      chaos_wall_breaches_retention hpd0 hpd1 (lt_of_lt_of_le hCeilPos hGe) hGe
    mean_field_collapse := fun _ hExp _ hR =>
      mean_field_unshielded_exposure_collapse_wall hd hσ₂ hExp hR
    prefix_noncert := fun T cert hClosed =>
      nucleation_finite_prefix_noncertification (σHigh := σ₁) hRadPos T cert hClosed
    paramIndep_nonentail := nucleation_paramIndep_nonentailment
  }

/-- **Concrete 3D Witness (`d = 3`, `σ₁ = 2`, `σ₂ = 1`, `Δf = 1`, `W_ret = 2`):**
At `σ₁ = 2`, unshielded tension shuts the living noise window (`ε_max = 1 < 32 / 27 = ε_min(σ₁)`),
whereas semipermeable membrane tension reduction to `σ₂ = 1` opens `(4 / 27, 1)` around
`ε_live = 1 / 2` and realizes the full `NucleationPhaseBoundaryWitness`. -/
theorem nucleation_concrete_3d_witness :
    NucleationPhaseBoundaryWitness 3 2 1 1 2 (Real.exp (-1)) (Real.exp (-2)) (1 / 2) ∧
    (∀ ε : ℝ, 0 < ε →
      ¬ (Real.exp (-1) < arrheniusRate (barrierHeight 3 2 1) ε ∧
        arrheniusRate 2 ε < Real.exp (-2))) := by
  have hBar1 : barrierHeight 3 2 1 = 32 / 27 := by
    rw [barrierHeight_eq (by decide) 2 1 (by norm_num)]
    unfold critRadius
    norm_num
  have hBar2 : barrierHeight 3 1 1 = 4 / 27 := by
    rw [barrierHeight_eq (by decide) 1 1 (by norm_num)]
    unfold critRadius
    norm_num
  have hFloor2 : nucleationNoiseFloor (barrierHeight 3 1 1) (Real.exp (-1)) = 4 / 27 := by
    rw [hBar2]
    unfold nucleationNoiseFloor
    rw [Real.log_exp]
    norm_num
  have hFloor1 : nucleationNoiseFloor (barrierHeight 3 2 1) (Real.exp (-1)) = 32 / 27 := by
    rw [hBar1]
    unfold nucleationNoiseFloor
    rw [Real.log_exp]
    norm_num
  have hCeil : disruptionNoiseCeiling 2 (Real.exp (-2)) = 1 := by
    unfold disruptionNoiseCeiling
    rw [Real.log_exp]
    norm_num
  have hpn1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpd1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hMaster := nucleation_phase_boundary_master (d := 3) (σ₁ := 2) (σ₂ := 1) (Δf := 1)
    (W_ret := 2) (p_nuc := Real.exp (-1)) (p_disrupt := Real.exp (-2)) (ε_live := 1 / 2)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Real.exp_pos _) hpn1 (Real.exp_pos _) hpd1 (by norm_num)
    (by rw [hFloor2]; norm_num) (by rw [hCeil]; norm_num)
  have hOpen := membrane_tension_reduction_opens_living_window (d := 3) (σ₁ := 2) (σ₂ := 1)
    (Δf := 1) (W_ret := 2) (p_nuc := Real.exp (-1)) (p_disrupt := Real.exp (-2))
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (Real.exp_pos _) hpn1 (Real.exp_pos _) hpd1
    (by rw [hFloor1, hCeil]; norm_num) (by rw [hFloor2, hCeil]; norm_num)
  exact ⟨hMaster, hOpen.1⟩

end Item12ScopePhaseBoundary.ContinuousStochasticNucleation
