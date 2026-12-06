import RobustInternalModelStability.NonlinearISSTracking
import RobustInternalModelStability.DualTimescale
import AestheticMirrorDeepening.NonlinearISSLearningBridge
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall
import Mathlib.Tactic

/-!
# Asymmetric Two-Timescale Nonlinear ISS Contraction & Failure Walls (`AsymmetricTwoTimescaleISS`)

HA4 Phase 1 (`EXACT_LEAN=0`, awaiting Phase 2 `lake build` & `#print axioms` verification).
Standard-3-axiom Mathlib L2 module extending `AestheticMirrorDeepening.NonlinearISSLearningBridge`:

1. `asymmetric_nonlinear_iss_viable_with_fast_gain_ge_one`: given `paramSatPhi rho_f` (`rho_f^2 ≤ 1/4`),
   `paramSatPhi rho_s` (`rho_s^2 ≤ 1/4`), strict small-gain `4 * |a_fs| * |a_sf| < 1`, `0 ≤ ε`,
   initial bound `hInit`, and radius bound `hR`, proves geometric storage contraction, eternal
   `Becoming.Viability.Kernel`, and asymptotic `‖x.1‖` tracking — even when `|a_fs| ≥ 1/2` (`S_fast.gain ≥ 1`),
   provided `|a_sf|` keeps the gain product strictly below `1`.
2. `asymmetric_nonlinear_iss_witness_tuple`: concrete asymmetric witness (`rho_f = 1/3`, `rho_s = 1/6`,
   `a_fs = 1/2` giving `S_fast.gain = 1`, `a_sf = 1/8` giving `S_slow.gain = 1/4`, `c_f = 1`,
   `c_s = 1/4`, `ε = 1/2 > 0`), satisfying both non-linearity, `rho_f ≠ rho_s` asymmetry, and
   `Becoming.Viability.Kernel`.
3. `asymmetric_iss_failure_counterexamples`: three concrete counterexample breakdown walls —
   (a) linear `issGainSub 2` / `issGainSub 1` runaway (`gain₁ * gain₂ = 2 > 1`) refuting `Viability.Kernel`,
   (b) `DualTimescale` frozen slow weights (`λ = 1, ε = 0`) under drift `Δ > 0`, and
   (c) single-step disturbance shock `R < ε ^ 2` at `c_f = 1, a_fs = a_sf = 0` on `paramSatPhi`.
4. `asymmetric_iss_boundary_separations`: parametric `独 ⊭` (`EvaluativeIndependence.Independent`
   over `AsymISSParams` connected directly to Theorem 1's small-gain/asymmetry hypotheses with
   `asymRefParams` witness) alongside `验 ⊭` (retaining `¬ RealTracking closedEcho` from HA2).

## Limitations & Failure Walls
What is not proved: (1) empirical correspondence between transformer/cortical plasticity and scalar
`paramSatPhi` coordinates stays outside the proof (Rule 2 boundary); (2) output coercivity and
small-gain `4 * |a_fs| * |a_sf| < 1` are sufficient conditions — violating `4 * |a_fs| * |a_sf| < 1`
on `paramSatPhi` does not by itself prove divergence for every parameter choice; (3) finite passing
traces never certify `RealTracking` (`验 ⊭`), and formal mechanics never entail ethical commitments (`独 ⊭`).
-/

namespace AestheticMirrorHA4Dynamics

open Becoming
open OperationalSpace.Willems
open RobustInternalModelStability
open NeuralCognitiveDynamics.DualTimescale
open AestheticMirrorDeepeningDynamics
open HarmonyAesthetics
open Filter

/-! ## §1. Asymmetric Saturating Fast–Slow Subsystems -/

/-- Parameterized rational saturating nonlinearity `φ_ρ(x) = ρ * x / (1 + x^2)`. -/
noncomputable def paramSatPhi (rho x : ℝ) : ℝ :=
  rho * x / (1 + x ^ 2)

/-- Whenever `rho ^ 2 ≤ 1 / 4`, `paramSatPhi rho` satisfies the `(1 / 4) * x^2` sector bound. -/
theorem paramSatPhi_sector {rho : ℝ} (hRho : rho ^ 2 ≤ (1 / 4 : ℝ)) (x : ℝ) :
    (paramSatPhi rho x) ^ 2 ≤ (1 / 4 : ℝ) * x ^ 2 := by
  unfold paramSatPhi
  have hDenPos : (0 : ℝ) < (1 + x ^ 2) ^ 2 := by positivity
  rw [div_pow, div_le_iff₀ hDenPos]
  have h1 : (rho * x) ^ 2 = rho ^ 2 * x ^ 2 := by ring
  have h2 : rho ^ 2 * x ^ 2 ≤ (1 / 4 : ℝ) * x ^ 2 :=
    mul_le_mul_of_nonneg_right hRho (sq_nonneg x)
  have h3 : (1 / 4 : ℝ) * x ^ 2 * 1 ≤ (1 / 4 : ℝ) * x ^ 2 * (1 + x ^ 2) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hGe : (1 : ℝ) ≤ 1 + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
    nlinarith [sq_nonneg x]
  linarith

/-- Whenever `rho ≠ 0`, `paramSatPhi rho` is strictly nonlinear (`φ_ρ(2) ≠ 2 * φ_ρ(1)`). -/
theorem paramSatPhi_nonlinear {rho : ℝ} (hNz : rho ≠ 0) :
    paramSatPhi rho 2 ≠ 2 * paramSatPhi rho 1 := by
  unfold paramSatPhi
  intro hEq
  have hIdL : rho * 2 / (1 + (2 : ℝ) ^ 2) = (2 / 5 : ℝ) * rho := by ring
  have hIdR : 2 * (rho * 1 / (1 + (1 : ℝ) ^ 2)) = rho := by ring
  have hSimp : (2 / 5 : ℝ) * rho = rho := by linarith
  exact hNz (by linarith)

/-- **Theorem 1 (`asymmetric_nonlinear_iss_viable_with_fast_gain_ge_one`):**
Given `hRf : rho_f ^ 2 ≤ 1/4`, `hRs : rho_s ^ 2 ≤ 1/4`, strict small-gain `4 * |a_fs| * |a_sf| < 1`,
`0 ≤ ε`, `hInit`, and `hR`, the coupled `sectorNonlinearSub` pair achieves contraction rate `lam ∈ (0, 1]`,
eternal `Becoming.Viability.Kernel`, and asymptotic `‖x.1‖` tracking — holding even when `S_fast.gain ≥ 1`. -/
theorem asymmetric_nonlinear_iss_viable_with_fast_gain_ge_one
    (rho_f rho_s a_fs a_sf c_f c_s ε R : ℝ)
    (hRf : rho_f ^ 2 ≤ (1 / 4 : ℝ)) (hRs : rho_s ^ 2 ≤ (1 / 4 : ℝ))
    (hGain : 4 * |a_fs| * |a_sf| < 1) (hε : 0 ≤ ε)
    {x₀ : ℝ × ℝ}
    (hInit :
      let S_f := sectorNonlinearSub (paramSatPhi rho_f) (paramSatPhi_sector hRf) a_fs c_f
      let S_s := sectorNonlinearSub (paramSatPhi rho_s) (paramSatPhi_sector hRs) a_sf c_s
      issTotalStorage S_f S_s x₀ ≤ R)
    (hR :
      let S_f := sectorNonlinearSub (paramSatPhi rho_f) (paramSatPhi_sector hRf) a_fs c_f
      let S_s := sectorNonlinearSub (paramSatPhi rho_s) (paramSatPhi_sector hRs) a_sf c_s
      let b := 4 * max (1 : ℝ) (smallGainWeight₂ S_f.gain S_s.gain)
      issAsymptoticRadius S_f S_s b ε ≤ R) :
    let S_f := sectorNonlinearSub (paramSatPhi rho_f) (paramSatPhi_sector hRf) a_fs c_f
    let S_s := sectorNonlinearSub (paramSatPhi rho_s) (paramSatPhi_sector hRs) a_sf c_s
    let b := 4 * max (1 : ℝ) (smallGainWeight₂ S_f.gain S_s.gain)
    let lam := issDecayRate S_f.gain S_s.gain b
    let K := issTotalDistGain S_f S_s
    let Rinf := issAsymptoticRadius S_f S_s b ε
    let k := max (1 : ℝ) (1 / smallGainWeight₂ S_f.gain S_s.gain)
    (0 < lam ∧ lam ≤ 1) ∧
    Becoming.Viability.Kernel (issCoupledProcess S_f S_s ε)
      (fun x => issTotalStorage S_f S_s x ≤ R) x₀ ∧
    (∀ r : Becoming.Run (issCoupledProcess S_f S_s ε),
      (∀ t : ℕ, issTotalStorage S_f S_s (r.state t) ≤
          (1 - lam) ^ t * issTotalStorage S_f S_s (r.state 0) +
            (1 - (1 - lam) ^ t) * Rinf) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun t : ℕ => ‖(r.state t).1‖) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop,
        ‖(r.state t).1‖ ≤ Real.sqrt (k * K / lam) * ε + η) := by
  intro S_f S_s b _lam _K _Rinf k
  have hCo := sectorNonlinearSub_coercive
    (paramSatPhi rho_f) (paramSatPhi rho_s)
    (paramSatPhi_sector hRf) (paramSatPhi_sector hRs) a_fs a_sf c_f c_s
  have hSer := sectorNonlinearSub_serial
    (paramSatPhi rho_f) (paramSatPhi rho_s)
    (paramSatPhi_sector hRf) (paramSatPhi_sector hRs) a_fs a_sf c_f c_s ε
  have hProd : S_f.gain * S_s.gain < 1 := by
    have hEq : S_f.gain * S_s.gain = 4 * |a_fs| * |a_sf| := by
      dsimp only [S_f, S_s, sectorNonlinearSub]
      ring
    linarith
  have hk0 : 0 ≤ k := le_trans zero_le_one (le_max_left _ _)
  have hErr : ∀ x : ℝ × ℝ, ‖x.1‖ ^ 2 ≤ k * issTotalStorage S_f S_s x := by
    intro x
    have h1k : (1 : ℝ) ≤ k := le_max_left _ _
    have hxNonneg : 0 ≤ x.1 ^ 2 := sq_nonneg x.1
    have hNorm : ‖x.1‖ ^ 2 = x.1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hStoreGe : x.1 ^ 2 ≤ issTotalStorage S_f S_s x := by
      unfold issTotalStorage
      dsimp only [S_f, S_s, sectorNonlinearSub]
      have hNon : 0 ≤ smallGainWeight₂ (2 * |a_fs|) (2 * |a_sf|) * x.2 ^ 2 :=
        mul_nonneg (smallGainWeight₂_nonneg _ _) (sq_nonneg x.2)
      linarith
    calc ‖x.1‖ ^ 2 = x.1 ^ 2 := hNorm
      _ ≤ k * x.1 ^ 2 := by nlinarith
      _ ≤ k * issTotalStorage S_f S_s x := mul_le_mul_of_nonneg_left hStoreGe hk0
  have hT := nonlinear_iss_plasticity_contraction_and_tube
    S_f S_s hProd hCo.1 hε hk0 hCo.2 (fun x => x.1) hErr hR
    (fun _ h => h) hSer hInit
  exact ⟨hT.1, hT.2.2.1, fun r => hT.2.2.2.2 r⟩

/-! ## §2. Explicit Asymmetric Fast–Slow Witness (`S_fast.gain = 1`, `S_slow.gain = 1/4`) -/

/-- **Theorem 2 (`asymmetric_nonlinear_iss_witness_tuple`):**
Concrete numeric asymmetric witness (`rho_f = 1/3`, `rho_s = 1/6`, `a_fs = 1/2`, `a_sf = 1/8`,
`c_f = 1`, `c_s = 1/4`, `ε = 1/2`), proving asymmetry, dual nonlinearity, `S_fast.gain = 1`,
`S_slow.gain = 1/4`, and `Becoming.Viability.Kernel`. -/
theorem asymmetric_nonlinear_iss_witness_tuple :
    let rho_f : ℝ := 1 / 3
    let rho_s : ℝ := 1 / 6
    have hRf : rho_f ^ 2 ≤ (1 / 4 : ℝ) := by norm_num [rho_f]
    have hRs : rho_s ^ 2 ≤ (1 / 4 : ℝ) := by norm_num [rho_s]
    let S_f := sectorNonlinearSub (paramSatPhi rho_f) (paramSatPhi_sector hRf) (1 / 2) 1
    let S_s := sectorNonlinearSub (paramSatPhi rho_s) (paramSatPhi_sector hRs) (1 / 8) (1 / 4)
    let b := 4 * max (1 : ℝ) (smallGainWeight₂ S_f.gain S_s.gain)
    let R := issAsymptoticRadius S_f S_s b (1 / 2) + 1
    (paramSatPhi rho_f 1 ≠ paramSatPhi rho_s 1) ∧
    (paramSatPhi rho_f 2 ≠ 2 * paramSatPhi rho_f 1) ∧
    (paramSatPhi rho_s 2 ≠ 2 * paramSatPhi rho_s 1) ∧
    (S_f.gain = 1 ∧ S_s.gain = 1 / 4 ∧ S_f.gain * S_s.gain = 1 / 4) ∧
    Becoming.Viability.Kernel (issCoupledProcess S_f S_s (1 / 2))
      (fun x => issTotalStorage S_f S_s x ≤ R) (0, 0) := by
  intro rho_f rho_s hRf hRs S_f S_s b R
  have hAsym : paramSatPhi rho_f 1 ≠ paramSatPhi rho_s 1 := by
    unfold paramSatPhi
    norm_num [rho_f, rho_s]
  have hNonLinF : paramSatPhi rho_f 2 ≠ 2 * paramSatPhi rho_f 1 :=
    paramSatPhi_nonlinear (by norm_num [rho_f])
  have hNonLinS : paramSatPhi rho_s 2 ≠ 2 * paramSatPhi rho_s 1 :=
    paramSatPhi_nonlinear (by norm_num [rho_s])
  have hGainF : S_f.gain = 1 := by
    dsimp only [S_f, sectorNonlinearSub]
    norm_num
  have hGainS : S_s.gain = 1 / 4 := by
    dsimp only [S_s, sectorNonlinearSub]
    norm_num
  have hGainProd : S_f.gain * S_s.gain = 1 / 4 := by rw [hGainF, hGainS]; norm_num
  have hProdLt : 4 * |(1 / 2 : ℝ)| * |(1 / 8 : ℝ)| < 1 := by norm_num
  have hbNonneg : 0 ≤ b := by
    have h1 : (1 : ℝ) ≤ max (1 : ℝ) (smallGainWeight₂ S_f.gain S_s.gain) := le_max_left _ _
    dsimp only [b]
    linarith
  have hRLe : issAsymptoticRadius S_f S_s b (1 / 2) ≤ R := by
    show issAsymptoticRadius S_f S_s b (1 / 2) ≤ issAsymptoticRadius S_f S_s b (1 / 2) + 1
    linarith
  have hRadNonneg : 0 ≤ issAsymptoticRadius S_f S_s b (1 / 2) := by
    have hD1 : 0 ≤ S_f.distGain := S_f.distGain_nonneg
    have hD2 : 0 ≤ S_s.distGain := S_s.distGain_nonneg
    have hG1 : 0 ≤ S_f.gain := S_f.gain_nonneg
    have hG2 : 0 ≤ S_s.gain := S_s.gain_nonneg
    unfold issAsymptoticRadius issTotalDistGain issDecayRate
    have hW2 : 0 ≤ smallGainWeight₂ S_f.gain S_s.gain := smallGainWeight₂_nonneg S_f.gain S_s.gain
    positivity
  have hStore0 : issTotalStorage S_f S_s (0, 0) ≤ R := by
    have hZero : issTotalStorage S_f S_s (0, 0) = 0 := by
      unfold issTotalStorage
      dsimp only [S_f, S_s, sectorNonlinearSub]
      ring
    rw [hZero]
    show (0 : ℝ) ≤ issAsymptoticRadius S_f S_s b (1 / 2) + 1
    linarith
  have hViable := (asymmetric_nonlinear_iss_viable_with_fast_gain_ge_one
    rho_f rho_s (1 / 2) (1 / 8) 1 (1 / 4) (1 / 2) R hRf hRs hProdLt (by norm_num) hStore0 hRLe).2.1
  exact ⟨hAsym, hNonLinF, hNonLinS, ⟨hGainF, hGainS, hGainProd⟩, hViable⟩

/-! ## §3. Asymmetric Failure Counterexamples & Boundary Walls (`独 ⊭`, `验 ⊭`) -/

/-- **Theorem 3 (`asymmetric_iss_failure_counterexamples`):**
Explicit counterexamples showing three distinct failure mechanisms:
1. Linear excess feedback (`issGainSub 2` & `issGainSub 1`, gain product `2 > 1`) refutes
   `Becoming.Viability.Kernel` from `(1, 0)`;
2. `DualTimescale` frozen slow weights (`lambda = 1, ε = 0`) diverge under positive drift `Δ > 0`;
3. Decoupled `paramSatPhi` fast shock (`R < ε ^ 2` at `c_f = 1, a_fs = a_sf = 0`) breaches
   `issTotalStorage ≤ R` in one step. -/
theorem asymmetric_iss_failure_counterexamples
    (α_f β_fw Δ : ℝ) (hΔ : 0 < Δ) (s₀ : DualTrackingState) (R ε : ℝ) (hε : 0 ≤ ε) (hLt : R < ε ^ 2) :
    (let S₁ := issGainSub 2 (by norm_num)
     let S₂ := issGainSub 1 (by norm_num)
     ∀ R' : ℝ, ¬ Becoming.Viability.Kernel (issCoupledProcess S₁ S₂ 0)
       (fun x => issTotalStorage S₁ S₂ x ≤ R') (1, 0)) ∧
    ¬ Becoming.Viability.Kernel
      (Becoming.Viability.disturbed (dualTrackingStep α_f β_fw 0 0 1) (fun u => |u.1| ≤ 0 ∧ |u.2| ≤ Δ))
      (fun s => |s.2.1 - s.2.2| ≤ R) s₀ ∧
    (let S_f := sectorNonlinearSub (paramSatPhi (1 / 3)) (paramSatPhi_sector (by norm_num)) 0 1
     let S_s := sectorNonlinearSub (paramSatPhi (1 / 6)) (paramSatPhi_sector (by norm_num)) 0 0
     ¬ Becoming.Viability.Kernel (issCoupledProcess S_f S_s ε)
       (fun x => issTotalStorage S_f S_s x ≤ R) (0, 0)) := by
  have hWalls := nonlinear_iss_sharp_breakdown_walls α_f β_fw Δ hΔ s₀ R
  refine ⟨hWalls.1.1, hWalls.2.1, ?_⟩
  intro S_f S_s hKern
  have hPhi0F : paramSatPhi (1 / 3) 0 = 0 := by unfold paramSatPhi; norm_num
  have hPhi0S : paramSatPhi (1 / 6) 0 = 0 := by unfold paramSatPhi; norm_num
  have hStep : (issCoupledProcess S_f S_s ε).step (0, 0) ε (ε, 0) := by
    refine ⟨by rw [abs_of_nonneg hε], ?_, ?_⟩
    · show ε = paramSatPhi (1 / 3) 0 + 0 * S_s.out 0 + 1 * ε
      rw [hPhi0F]; ring
    · show (0 : ℝ) = paramSatPhi (1 / 6) 0 + 0 * S_f.out 0 + 0 * ε
      rw [hPhi0S]; ring
  have hBound : issTotalStorage S_f S_s (ε, 0) ≤ R := hKern (ε, 0) (Becoming.Reach.of_step hStep)
  have hStorage : issTotalStorage S_f S_s (ε, 0) = ε ^ 2 := by
    unfold issTotalStorage
    dsimp only [S_f, S_s, sectorNonlinearSub]
    ring
  rw [hStorage] at hBound
  linarith

/-- Parameters of an asymmetric fast–slow nonlinear ISS system, independent of `EvalTriple`. -/
structure AsymISSParams where
  rho_f : ℝ
  rho_s : ℝ
  a_fs : ℝ
  a_sf : ℝ
  c_f : ℝ
  c_s : ℝ
  eps : ℝ

/-- Mechanical admissibility predicate tying `AsymISSParams` to Theorem 1's sector/small-gain and
positive disturbance/asymmetry conditions, independent of `EvalTriple`. -/
def asymISSMechanicsLaw (p : AsymISSParams) (_ : EvalTriple) : Prop :=
  p.rho_f ^ 2 ≤ (1 / 4 : ℝ) ∧ p.rho_s ^ 2 ≤ (1 / 4 : ℝ) ∧
  4 * |p.a_fs| * |p.a_sf| < 1 ∧ 0 < p.eps ∧ p.c_f ≠ 0 ∧ p.rho_f ≠ p.rho_s

/-- Non-degenerate (`eps = 1/2 > 0, c_f = 1 ≠ 0, a_fs = 1/2, a_sf = 1/8`) witness from Theorem 2. -/
noncomputable def asymRefParams : AsymISSParams :=
  { rho_f := 1 / 3, rho_s := 1 / 6, a_fs := 1 / 2, a_sf := 1 / 8,
    c_f := 1, c_s := 1 / 4, eps := 1 / 2 }

theorem asymRefParams_satisfies (v : EvalTriple) :
    asymISSMechanicsLaw asymRefParams v := by
  unfold asymISSMechanicsLaw asymRefParams
  norm_num

def asymPrefTarget (_ : AsymISSParams) (v : EvalTriple) : Prop := v.prefOk = true
def asymAesthTarget (_ : AsymISSParams) (v : EvalTriple) : Prop := v.aesthOk = true
def asymEthTarget (_ : AsymISSParams) (v : EvalTriple) : Prop := v.ethOk = true

/-- **Theorem 4 (`asymmetric_iss_boundary_separations`):**
1. `独 ⊭`: `asymISSMechanicsLaw` (`EvaluativeIndependence.Independent`) with non-degenerate Theorem 2
   parameters does not universally entail `prefOk`, `aesthOk`, or `ethOk`;
2. `验 ⊭`: `closedEcho` fails `RealTracking`, yet every sound finite-prefix refuter on
   `syntheticLossPrefix T` passes `closedEcho` (`refutes = false`). -/
theorem asymmetric_iss_boundary_separations :
    EvaluativeIndependence.Independent asymISSMechanicsLaw ∧
    (¬ ∀ p v, asymISSMechanicsLaw p v → asymPrefTarget p v) ∧
    (¬ ∀ p v, asymISSMechanicsLaw p v → asymAesthTarget p v) ∧
    (¬ ∀ p v, asymISSMechanicsLaw p v → asymEthTarget p v) ∧
    (¬ AestheticCognitionMirrorDynamics.RealTracking AestheticCognitionMirrorDynamics.closedEcho) ∧
    (∀ (T : Nat) (refutes : List Nat → Bool),
      (∀ tr, AestheticCognitionMirrorDynamics.RealTracking tr →
        refutes (AestheticCognitionMirrorDynamics.syntheticLossPrefix T tr) = false) →
      refutes (AestheticCognitionMirrorDynamics.syntheticLossPrefix T
        AestheticCognitionMirrorDynamics.closedEcho) = false) := by
  have hInd : EvaluativeIndependence.Independent asymISSMechanicsLaw := fun _ _ _ h => h
  have hSat : asymISSMechanicsLaw asymRefParams ⟨true, true, true⟩ :=
    asymRefParams_satisfies ⟨true, true, true⟩
  let v₀ : EvalTriple := ⟨false, false, false⟩
  have hEcho := AestheticCognitionMirrorDynamics.synthetic_prefix_monitor_passes_closed_echo
  exact ⟨hInd,
    fun h => EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := asymPrefTarget) hSat (v₀ := v₀) (fun hF => Bool.noConfusion hF) h,
    fun h => EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := asymAesthTarget) hSat (v₀ := v₀) (fun hF => Bool.noConfusion hF) h,
    fun h => EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := asymEthTarget) hSat (v₀ := v₀) (fun hF => Bool.noConfusion hF) h,
    hEcho.2.2.1,
    hEcho.2.2.2⟩

end AestheticMirrorHA4Dynamics
