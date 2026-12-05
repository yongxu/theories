import OperationalSpace.WillemsDissipative
import Mathlib.Tactic

/-!
# Primitive 1: Dual-Timescale Plasticity & Homeostasis (`NeuralCognitiveDynamics.DualTimescalePlasticity`)

Continuous (`Mathlib`, standard 3 axioms `{propext, Classical.choice, Quot.sound}`) formalization
of coupled fast-activity / in-context activation (`x`) × slow-plasticity / homeostatic scaling /
CLS consolidation (`w`), bridging STDP + Turrigiano homeostatic scaling, hippocampal + neocortical
CLS, and Transformer ICL + slow weight updates:
1. **Willems M-Matrix Small-Gain Kernel (`dualTimescale_willems_kernel`):**
   Instantiates `OperationalSpace.Willems.nNode_small_gain_certifies_kernel` on the 2-timescale
   coupled `(fast, slow)` network under the sharp small-gain condition
   `|β_fw| * (ε * |c|) ≤ (1 - |α_f|) * (1 - λ)`.
2. **Exponential Perturbation Decay (`dualTimescale_exp_decay_run`):**
   Instantiates `OperationalSpace.Willems.CyclicNetwork.totalStorage_exp_decay_run` whenever
   a strict dissipation margin `δ ∈ (0, 1]` holds.
3. **Moving-Target Tracking Viability Tube (`dualTimescale_moving_target_tracking_tube`):**
   Certifies `Becoming.Viability.Certificate` and eternal `Becoming.Viability.Kernel` under
   moving environmental target drift `Δ` and bounded fast disturbance `b_f`.
4. **Runaway Positive-Feedback Escape Wall (`dualTimescale_runaway_escape_wall`):**
   Instantiates `OperationalSpace.Willems.small_gain_gt_one_escapes_parametric`: whenever loop
   gain exceeds `1`, every nonzero state escapes every finite storage cap `R` in finite time.
5. **`λ = 1` Frozen-Plasticity Wall (`dualTimescale_frozen_plasticity_wall`):**
   When slow retention locks at `λ = 1` with `ε = 0`, any positive world drift `Δ > 0` drives the
   tracking error past every finite radius `R`, falsifying `Becoming.Viability.Kernel`.
-/

namespace NeuralCognitiveDynamics.DualTimescale

open Becoming
open OperationalSpace.Willems

/-! ## §1. Coupled Fast–Slow Willems Dissipative Network -/

/-- Dissipative linear unit with `L₁` storage `|x|`, step `x' = a * x + b * u`, and supply rate
`|a| * |x| + |b| * |u| - |x|`. -/
noncomputable def absCoupledComp (a b : ℝ) : RelDissipative ℝ ℝ ℝ :=
  RelDissipative.ofDet
    (fun x u => a * x + b * u)
    (fun x _ => x)
    (fun x => |x|)
    (fun u y => |a| * |y| + |b| * |u| - |y|)
    (fun x u => by
      have htri : |a * x + b * u| ≤ |a * x| + |b * u| := abs_add_le _ _
      rw [abs_mul, abs_mul] at htri
      linarith)

/-- 2-node coupling gain matrix for `(fast, slow)` with fast self-gain `α_f`, slow-to-fast
feedback `β_fw`, timescale ratio `ε > 0`, fast-to-slow coupling `c`, and slow retention `λ`. -/
noncomputable def dualGainMatrix (α_f β_fw ε c lam : ℝ) : Fin 2 → Fin 2 → ℝ
  | 0, 0 => |α_f|
  | 0, 1 => |β_fw|
  | 1, 0 => ε * |c|
  | 1, 1 => |lam|

/-- Helper 2-component family `Fin 2 → RelDissipative ℝ ℝ ℝ` for `(fast, slow)`. -/
noncomputable def dualCompFamily (α_f β_fw ε c lam : ℝ) (i : Fin 2) :
    RelDissipative ℝ ℝ ℝ :=
  if i = 0 then absCoupledComp α_f β_fw else absCoupledComp lam (ε * c)

private theorem dualSupplyLe (α_f β_fw ε c lam : ℝ) (hε : 0 ≤ ε)
    (x u : Fin 2 → ℝ) (hAllow : u 0 = x 1 ∧ u 1 = x 0) (i : Fin 2) :
    (dualCompFamily α_f β_fw ε c lam i).supplyRate (u i)
      ((dualCompFamily α_f β_fw ε c lam i).out (x i) (u i)) ≤
    (∑ j : Fin 2, dualGainMatrix α_f β_fw ε c lam i j *
      |(dualCompFamily α_f β_fw ε c lam j).out (x j) (u j)|) -
      |(dualCompFamily α_f β_fw ε c lam i).out (x i) (u i)| := by
  obtain ⟨hu0, hu1⟩ := hAllow
  fin_cases i
  · simp [dualCompFamily, absCoupledComp, RelDissipative.ofDet, dualGainMatrix,
      Fin.sum_univ_two, hu0]
  · simp [dualCompFamily, absCoupledComp, RelDissipative.ofDet, dualGainMatrix,
      Fin.sum_univ_two, hu1, abs_mul, abs_of_nonneg hε]
    linarith

/-- Explicit 2-node `CyclicNetwork (Fin 2)` for the coupled `(fast, slow)` system. -/
noncomputable abbrev dualTimescaleNetwork
    (α_f β_fw ε c lam : ℝ) (hε : 0 ≤ ε)
    (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hCol : ∀ j : Fin 2, ∑ i : Fin 2, v i * dualGainMatrix α_f β_fw ε c lam i j ≤ v j) :
    CyclicNetwork (Fin 2) where
  X := fun _ => ℝ
  U := fun _ => ℝ
  Y := fun _ => ℝ
  comp := dualCompFamily α_f β_fw ε c lam
  Allowed := fun x u => u 0 = x 1 ∧ u 1 = x 0
  weight := v
  weight_nonneg := hv
  neutral_supply := fun x u hAllow => by
    have hBound :
        ∑ i : Fin 2, v i * (dualCompFamily α_f β_fw ε c lam i).supplyRate (u i)
          ((dualCompFamily α_f β_fw ε c lam i).out (x i) (u i)) ≤
        ∑ i : Fin 2, v i *
          ((∑ j : Fin 2, dualGainMatrix α_f β_fw ε c lam i j *
            |(dualCompFamily α_f β_fw ε c lam j).out (x j) (u j)|) -
            |(dualCompFamily α_f β_fw ε c lam i).out (x i) (u i)|) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (dualSupplyLe α_f β_fw ε c lam hε x u hAllow i) (hv i)
    have hZero := nNode_mMatrix_supply_le (dualGainMatrix α_f β_fw ε c lam) v
      (fun j => |(dualCompFamily α_f β_fw ε c lam j).out (x j) (u j)|) 0
      (fun _ => abs_nonneg _) (fun j => by simpa using hCol j)
    simpa using le_trans hBound hZero

/-- **Dual-Timescale Willems Small-Gain Viability Kernel (`dualTimescale_willems_kernel`):**
Under `|α_f| < 1`, `0 ≤ λ < 1`, `0 ≤ ε`, and small-gain coupling
`|β_fw| * (ε * |c|) ≤ (1 - |α_f|) * (1 - λ)`, choosing Lyapunov weights
`v 0 = 1 - λ` and `v 1 = |β_fw|` satisfies the M-matrix column condition and certifies eternal
`Becoming.Viability.Kernel` via `OperationalSpace.Willems.CyclicNetwork.sublevel_certifies_kernel`
and `nNode_mMatrix_supply_le`. -/
theorem dualTimescale_willems_kernel
    {α_f β_fw ε c lam R : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hε : 0 ≤ ε)
    (hSmallGain : |β_fw| * (ε * |c|) ≤ (1 - |α_f|) * (1 - lam))
    (x : Fin 2 → ℝ)
    (hx : (1 - lam) * |x 0| + |β_fw| * |x 1| ≤ R) :
    let v : Fin 2 → ℝ := fun i => if i = 0 then 1 - lam else |β_fw|
    have hv : ∀ i, 0 ≤ v i := fun i => by
      fin_cases i
      · simp [v]; linarith
      · simp [v]
    have hCol : ∀ j : Fin 2, ∑ i : Fin 2, v i * dualGainMatrix α_f β_fw ε c lam i j ≤ v j := by
      intro j
      fin_cases j
      · simp [Fin.sum_univ_two, v, dualGainMatrix]
        nlinarith [hSmallGain]
      · simp [Fin.sum_univ_two, v, dualGainMatrix, abs_of_nonneg hlam0]
        ring_nf
        exact le_rfl
    Becoming.Viability.Kernel
      (dualTimescaleNetwork α_f β_fw ε c lam hε v hv hCol).networkProcess
      (fun z => (1 - lam) * |z 0| + |β_fw| * |z 1| ≤ R) x := by
  intro v hv hCol
  refine (dualTimescaleNetwork α_f β_fw ε c lam hε v hv hCol).sublevel_certifies_kernel R
    (fun z hz => by
      have hEq : (dualTimescaleNetwork α_f β_fw ε c lam hε v hv hCol).totalStorage z =
          (1 - lam) * |z 0| + |β_fw| * |z 1| := by
        unfold CyclicNetwork.totalStorage
        simp [Fin.sum_univ_two, v, dualCompFamily, absCoupledComp, RelDissipative.ofDet]
      linarith)
    (by
      have hEq : (dualTimescaleNetwork α_f β_fw ε c lam hε v hv hCol).totalStorage x =
          (1 - lam) * |x 0| + |β_fw| * |x 1| := by
        unfold CyclicNetwork.totalStorage
        simp [Fin.sum_univ_two, v, dualCompFamily, absCoupledComp, RelDissipative.ofDet]
      linarith)

private theorem dualColOfStrict {α_f β_fw ε c lam δ : ℝ} (hδ0 : 0 ≤ δ)
    (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hColStrict : ∀ j : Fin 2,
      ∑ i : Fin 2, v i * dualGainMatrix α_f β_fw ε c lam i j ≤ (1 - δ) * v j) :
    ∀ j : Fin 2, ∑ i : Fin 2, v i * dualGainMatrix α_f β_fw ε c lam i j ≤ v j :=
  fun j => le_trans (hColStrict j) (by nlinarith [hv j])

/-- **Exponential Decay Under Strict Dual-Timescale Contraction Margin (`dualTimescale_exp_decay_run`):**
If weights `v ≥ 0` satisfy the strict M-matrix margin `∑ i, v i * G i j ≤ (1 - δ) * v j` with
`0 ≤ δ ≤ 1`, aggregate storage decays geometrically at rate `(1 - δ) ^ n` along every network run. -/
theorem dualTimescale_exp_decay_run
    {α_f β_fw ε c lam δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hColStrict : ∀ j : Fin 2,
      ∑ i : Fin 2, v i * dualGainMatrix α_f β_fw ε c lam i j ≤ (1 - δ) * v j)
    (r : Becoming.Run
      (dualTimescaleNetwork α_f β_fw ε c lam hε v hv
        (dualColOfStrict hδ0 v hv hColStrict)).networkProcess)
    (n : ℕ) :
    (dualTimescaleNetwork α_f β_fw ε c lam hε v hv
        (dualColOfStrict hδ0 v hv hColStrict)).totalStorage (r.state n) ≤
      (1 - δ) ^ n *
      (dualTimescaleNetwork α_f β_fw ε c lam hε v hv
        (dualColOfStrict hδ0 v hv hColStrict)).totalStorage (r.state 0) := by
  refine CyclicNetwork.totalStorage_exp_decay_run _ hδ1 ?_ r n
  intro x u hAllow
  have hSup :
      ∑ i : Fin 2, v i * (dualCompFamily α_f β_fw ε c lam i).supplyRate (u i)
        ((dualCompFamily α_f β_fw ε c lam i).out (x i) (u i)) ≤
      ∑ i : Fin 2, v i *
        ((∑ j : Fin 2, dualGainMatrix α_f β_fw ε c lam i j *
          |(dualCompFamily α_f β_fw ε c lam j).out (x j) (u j)|) -
          |(dualCompFamily α_f β_fw ε c lam i).out (x i) (u i)|) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (dualSupplyLe α_f β_fw ε c lam hε x u hAllow i) (hv i)
  have hMat := nNode_mMatrix_supply_le (dualGainMatrix α_f β_fw ε c lam) v
    (fun j => |(dualCompFamily α_f β_fw ε c lam j).out (x j) (u j)|) δ
    (fun _ => abs_nonneg _) hColStrict
  have hTot : (dualTimescaleNetwork α_f β_fw ε c lam hε v hv
      (dualColOfStrict hδ0 v hv hColStrict)).totalStorage x =
      ∑ j : Fin 2, v j * |(dualCompFamily α_f β_fw ε c lam j).out (x j) (u j)| := by
    unfold CyclicNetwork.totalStorage
    refine Finset.sum_congr rfl fun j _ => ?_
    fin_cases j <;> simp [dualCompFamily, absCoupledComp, RelDissipative.ofDet]
  rw [hTot]
  exact le_trans hSup hMat

/-! ## §2. Coupled Moving-Target Dual-Timescale Tracking Viability Tube -/

/-- State `(x, w, wStar)` of the coupled fast-activity × slow-plasticity moving-target system. -/
abbrev DualTrackingState := ℝ × ℝ × ℝ

/-- Coupled moving-target transition driven by disturbance `(d_fast, d_target)`. -/
def dualTrackingStep (α_f β_fw ε c lam : ℝ) (s : DualTrackingState) (u : ℝ × ℝ) :
    DualTrackingState :=
  (α_f * s.1 + β_fw * (s.2.1 - s.2.2) + u.1,
   lam * s.2.1 + (1 - lam) * s.2.2 + ε * c * s.1,
   s.2.2 + u.2)

/-- Weighted Lyapunov tracking energy `v_f * |x| + v_s * |w - w*|`. -/
def dualTrackingEnergy (v_f v_s : ℝ) (s : DualTrackingState) : ℝ :=
  v_f * |s.1| + v_s * |s.2.1 - s.2.2|

/-- **Coupled Moving-Target Tracking Tube (`dualTimescale_moving_target_tracking_tube`):**
If `v_f, v_s ≥ 0` satisfy `v_f * |α_f| + v_s * (ε * |c|) ≤ q * v_f` and
`v_f * |β_fw| + v_s * |lam| ≤ q * v_s` for contraction `0 ≤ q < 1`, then for any bounded fast
disturbance `|d_f| ≤ b_f`, target drift `|Δw*| ≤ Δ`, and tube radius
`R ≥ (v_f * b_f + v_s * Δ) / (1 - q)`, the tracking tube `dualTrackingEnergy v_f v_s s ≤ R`
constructively forms a `Becoming.Viability.Certificate` and lies inside eternal
`Becoming.Viability.Kernel`. -/
theorem dualTimescale_moving_target_tracking_tube
    {α_f β_fw ε c lam v_f v_s q b_f Δ R : ℝ}
    (hvf : 0 ≤ v_f) (hvs : 0 ≤ v_s) (hε : 0 ≤ ε)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc0 : v_f * |α_f| + v_s * (ε * |c|) ≤ q * v_f)
    (hc1 : v_f * |β_fw| + v_s * |lam| ≤ q * v_s)
    (hR : (v_f * b_f + v_s * Δ) / (1 - q) ≤ R) :
    let proc := Becoming.Viability.disturbed (dualTrackingStep α_f β_fw ε c lam)
      (fun u : ℝ × ℝ => |u.1| ≤ b_f ∧ |u.2| ≤ Δ)
    let guard := fun s : DualTrackingState => dualTrackingEnergy v_f v_s s ≤ R
    Becoming.Viability.Certificate proc guard guard ∧
    (∀ s, guard s → Becoming.Viability.Kernel proc guard s) := by
  intro proc guard
  have hgap : 0 < 1 - q := sub_pos.mpr hq1
  have hBall : q * R + (v_f * b_f + v_s * Δ) ≤ R := by
    have hmul := (div_le_iff₀ hgap).mp hR
    linarith
  have hCert : Becoming.Viability.Certificate proc guard guard := by
    rw [Becoming.Viability.certificate_disturbed_iff]
    refine ⟨fun _ hs => hs, fun s u hadm hs => ?_⟩
    obtain ⟨hbf, hΔ⟩ := hadm
    dsimp only [guard, dualTrackingEnergy, dualTrackingStep] at hs ⊢
    have hFast : |α_f * s.1 + β_fw * (s.2.1 - s.2.2) + u.1| ≤
        |α_f| * |s.1| + |β_fw| * |s.2.1 - s.2.2| + b_f := by
      have h1 : |α_f * s.1 + β_fw * (s.2.1 - s.2.2) + u.1| ≤
          |α_f * s.1 + β_fw * (s.2.1 - s.2.2)| + |u.1| := abs_add_le _ _
      have h2 : |α_f * s.1 + β_fw * (s.2.1 - s.2.2)| ≤
          |α_f * s.1| + |β_fw * (s.2.1 - s.2.2)| := abs_add_le _ _
      rw [abs_mul, abs_mul] at h2
      linarith
    have hSlowEq :
        (lam * s.2.1 + (1 - lam) * s.2.2 + ε * c * s.1) - (s.2.2 + u.2) =
          lam * (s.2.1 - s.2.2) + ε * c * s.1 + (-u.2) := by ring
    have hSlow : |(lam * s.2.1 + (1 - lam) * s.2.2 + ε * c * s.1) - (s.2.2 + u.2)| ≤
        |lam| * |s.2.1 - s.2.2| + (ε * |c|) * |s.1| + Δ := by
      rw [hSlowEq]
      have h1 : |lam * (s.2.1 - s.2.2) + ε * c * s.1 + (-u.2)| ≤
          |lam * (s.2.1 - s.2.2) + ε * c * s.1| + |-u.2| := abs_add_le _ _
      have h2 : |lam * (s.2.1 - s.2.2) + ε * c * s.1| ≤
          |lam * (s.2.1 - s.2.2)| + |ε * c * s.1| := abs_add_le _ _
      rw [abs_neg] at h1
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε] at h2
      linarith
    have hMulFast := mul_le_mul_of_nonneg_left hFast hvf
    have hMulSlow := mul_le_mul_of_nonneg_left hSlow hvs
    have hComb :
        v_f * (|α_f| * |s.1| + |β_fw| * |s.2.1 - s.2.2| + b_f) +
        v_s * (|lam| * |s.2.1 - s.2.2| + (ε * |c|) * |s.1| + Δ) =
        (v_f * |α_f| + v_s * (ε * |c|)) * |s.1| +
        (v_f * |β_fw| + v_s * |lam|) * |s.2.1 - s.2.2| + (v_f * b_f + v_s * Δ) := by ring
    have hTerm1 : (v_f * |α_f| + v_s * (ε * |c|)) * |s.1| ≤ (q * v_f) * |s.1| :=
      mul_le_mul_of_nonneg_right hc0 (abs_nonneg _)
    have hTerm2 : (v_f * |β_fw| + v_s * |lam|) * |s.2.1 - s.2.2| ≤ (q * v_s) * |s.2.1 - s.2.2| :=
      mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
    have hqE : q * (v_f * |s.1| + v_s * |s.2.1 - s.2.2|) ≤ q * R :=
      mul_le_mul_of_nonneg_left hs hq0
    linarith
  exact ⟨hCert, fun _ hs => hCert.kernel hs⟩

/-! ## §3. Explicit Failure Walls: Runaway Positive Feedback & `λ = 1` Frozen Plasticity -/

/-- **Runaway Positive-Feedback Escape Wall (`dualTimescale_runaway_escape_wall`):**
When positive STDP/ICL feedback drives the coupled loop gain `γ_fast * γ_slow > 1`, every
nonzero initial state `(x₀, w₀)` escapes every finite weighted storage cap `R` in finitely many
steps and falsifies `Becoming.Viability.Kernel` (via `OperationalSpace.Willems.small_gain_gt_one_escapes_parametric`). -/
theorem dualTimescale_runaway_escape_wall
    {γ_fast γ_slow : ℝ} (hf : 0 < γ_fast) (hs : 0 < γ_slow) (hProd : 1 < γ_fast * γ_slow)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0))
    {v_f v_s : ℝ} (hvf : 0 < v_f) (hvs : 0 < v_s) (R : ℝ) :
    (∃ k : ℕ,
      Becoming.Reach (crossFeedbackProcess (gainComp γ_fast) (gainComp γ_slow)) x₀
        ((gainLoopRun γ_fast γ_slow x₀).state (2 * k)) ∧
      R < v_f * (gainComp γ_fast).storage ((gainLoopRun γ_fast γ_slow x₀).state (2 * k)).1 +
          v_s * (gainComp γ_slow).storage ((gainLoopRun γ_fast γ_slow x₀).state (2 * k)).2) ∧
    ¬ Becoming.Viability.Kernel (crossFeedbackProcess (gainComp γ_fast) (gainComp γ_slow))
        (fun x => v_f * (gainComp γ_fast).storage x.1 + v_s * (gainComp γ_slow).storage x.2 ≤ R) x₀ :=
  small_gain_gt_one_escapes_parametric hf hs hProd hx₀ hvf hvs R

private theorem frozen_history_eq (α_f β_fw : ℝ) (s₀ : DualTrackingState)
    (d : ℕ → ℝ × ℝ) :
    ∀ t : ℕ,
      (Becoming.Viability.history (dualTrackingStep α_f β_fw 0 0 1) s₀ d t).2.1 = s₀.2.1 := by
  intro t
  induction t with
  | zero => rfl
  | succ k ih =>
    change 1 * (Becoming.Viability.history (dualTrackingStep α_f β_fw 0 0 1) s₀ d k).2.1 +
        (1 - 1) * (Becoming.Viability.history (dualTrackingStep α_f β_fw 0 0 1) s₀ d k).2.2 +
        0 * 0 * (Becoming.Viability.history (dualTrackingStep α_f β_fw 0 0 1) s₀ d k).1 = s₀.2.1
    rw [ih]
    ring

private theorem const_drift_history_target (α_f β_fw Δ : ℝ) (s₀ : DualTrackingState) :
    ∀ t : ℕ,
      (Becoming.Viability.history (dualTrackingStep α_f β_fw 0 0 1) s₀ (fun _ => (0, Δ)) t).2.2 =
        s₀.2.2 + (t : ℝ) * Δ := by
  intro t
  induction t with
  | zero => simp [Becoming.Viability.history, Becoming.obsStreamState]
  | succ k ih =>
    change (Becoming.Viability.history (dualTrackingStep α_f β_fw 0 0 1) s₀ (fun _ => (0, Δ)) k).2.2 + Δ =
      s₀.2.2 + ((k + 1 : ℕ) : ℝ) * Δ
    rw [ih]
    push_cast
    ring

/-- **`λ = 1` Frozen-Plasticity Wall (`dualTimescale_frozen_plasticity_wall`):**
When slow retention locks at `λ = 1` with `ε = 0` (`dualTrackingStep α_f β_fw 0 0 1`), the slow
weight stays frozen at `w₀` forever. Under any constant positive world drift `Δ > 0`, the tracking
error `|w_t - w*_t|` exceeds any finite bound `R` in finitely many steps, falsifying
`Becoming.Viability.Kernel`. -/
theorem dualTimescale_frozen_plasticity_wall
    {α_f β_fw Δ : ℝ} (hΔ : 0 < Δ) (s₀ : DualTrackingState) (R : ℝ) :
    (∃ t : ℕ,
      R < |(Becoming.Viability.history (dualTrackingStep α_f β_fw 0 0 1) s₀ (fun _ => (0, Δ)) t).2.1 -
           (Becoming.Viability.history (dualTrackingStep α_f β_fw 0 0 1) s₀ (fun _ => (0, Δ)) t).2.2|) ∧
    ¬ Becoming.Viability.Kernel
      (Becoming.Viability.disturbed (dualTrackingStep α_f β_fw 0 0 1)
        (fun u : ℝ × ℝ => |u.1| ≤ 0 ∧ |u.2| ≤ Δ))
      (fun s : DualTrackingState => |s.2.1 - s.2.2| ≤ R) s₀ := by
  let proc := Becoming.Viability.disturbed (dualTrackingStep α_f β_fw 0 0 1)
    (fun u : ℝ × ℝ => |u.1| ≤ 0 ∧ |u.2| ≤ Δ)
  let d : ℕ → ℝ × ℝ := fun _ => (0, Δ)
  have hAdm : ∀ t : ℕ, |(d t).1| ≤ 0 ∧ |(d t).2| ≤ Δ := fun _ => by
    simp [d, abs_of_pos hΔ]
  obtain ⟨t, ht⟩ := exists_nat_gt ((R + |s₀.2.1 - s₀.2.2|) / Δ)
  have htMul : R + |s₀.2.1 - s₀.2.2| < (t : ℝ) * Δ := (div_lt_iff₀ hΔ).mp ht
  have hw := frozen_history_eq α_f β_fw s₀ d t
  have htar := const_drift_history_target α_f β_fw Δ s₀ t
  have hErr :
      R < |(Becoming.Viability.history (dualTrackingStep α_f β_fw 0 0 1) s₀ d t).2.1 -
           (Becoming.Viability.history (dualTrackingStep α_f β_fw 0 0 1) s₀ d t).2.2| := by
    rw [hw, htar]
    have hSub : s₀.2.1 - (s₀.2.2 + (t : ℝ) * Δ) = (s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ := by ring
    rw [hSub]
    have hTri : (t : ℝ) * Δ - |s₀.2.1 - s₀.2.2| ≤ |(s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ| := by
      have h1 := abs_sub (s₀.2.1 - s₀.2.2) ((s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ)
      have h2 : (s₀.2.1 - s₀.2.2) - ((s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ) = (t : ℝ) * Δ := by ring
      rw [h2, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) hΔ.le)] at h1
      linarith
    linarith
  refine ⟨⟨t, hErr⟩, fun hKern => ?_⟩
  have hReach := Becoming.Viability.history_reach (f := dualTrackingStep α_f β_fw 0 0 1)
    (adm := fun u : ℝ × ℝ => |u.1| ≤ 0 ∧ |u.2| ≤ Δ) (s := s₀) (d := d) hAdm t
  have hBound := hKern _ hReach
  linarith

end NeuralCognitiveDynamics.DualTimescale
