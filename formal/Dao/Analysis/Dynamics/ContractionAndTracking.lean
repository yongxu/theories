import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unfolding
import Dao.Core.Meta
import Dao.Analysis.Dynamics.DescentAndInvariance
import Dao.Analysis.Dynamics.Envelopes
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Probability.Divergences
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Dobrushin Contraction, Discrete Grönwall & Tracking Balls

**Main theorem.** `dobrushinContraction`: a Markov kernel with pairwise row TV distance at most `ρ` contracts total variation distance by `ρ` in one step and by `ρ ^ n` after `n` iterations.

Proved inside this model:
- Exact Dobrushin coefficient `dobrushinCoeff` and Markov kernel TV contraction.
- Discrete Grönwall inequality, `twoTimescaleDecouplingBound`, and contractive tracking ball
  `ViabilityKernel` preservation.

Scope:
- Split from the former `Dynamics.lean` (§§3–5).

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Dynamics`).
-/

namespace Dao.Analysis.Dynamics.ContractionAndTracking

open scoped BigOperators Topology
open Classical
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Analysis.Geometry.EuclideanProjection
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Dynamics.DescentAndInvariance

/-! ## 3. Dobrushin Markov Contraction -/

/-- Exact Dobrushin ergodicity coefficient `sup_{a, a'} tvDist (K a) (K a')` of a finite Markov kernel. -/
noncomputable def dobrushinCoeff {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (K : FinKernel α β) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : α × α => tvDist (K p.1) (K p.2))

theorem tvDistLeDobrushinCoeff {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (K : FinKernel α β) (a a' : α) :
    tvDist (K a) (K a') ≤ dobrushinCoeff K :=
  Finset.le_sup' (fun p : α × α => tvDist (K p.1) (K p.2)) (Finset.mem_univ (a, a'))

theorem dobrushinCoeffNonneg {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (K : FinKernel α β) : 0 ≤ dobrushinCoeff K := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact le_trans (tvDistNonneg (K a₀) (K a₀)) (tvDistLeDobrushinCoeff K a₀ a₀)

theorem dobrushinCoeffLeOne {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    (K : FinKernel α β) : dobrushinCoeff K ≤ 1 :=
  Finset.sup'_le _ _ fun p _ => tvDistLeOne (K p.1) (K p.2)

/-- Time-inhomogeneous distribution evolution along a sequence of finite Markov kernels `K : ℕ → FinKernel α α`. -/
noncomputable def evolveNonstat {α : Type*} [Fintype α]
    (K : ℕ → FinKernel α α) (μ₀ : FinDist α) : ℕ → FinDist α
  | 0 => μ₀
  | t + 1 => pushKernel (K t) (evolveNonstat K μ₀ t)

/-- **Dobrushin Markov Contraction (`dobrushinContraction`, P2 construction):**
1. One-step contraction for any finite Markov kernel `K : FinKernel α β`:
   `tvDist (pushKernel K μ) (pushKernel K ν) ≤ ρ * tvDist μ ν` whenever `∀ a a', tvDist (K a) (K a') ≤ ρ`.
2. Multi-step geometric contraction for any endokernel `K : FinKernel α α` (`0 ≤ ρ`):
   `tvDist (iterKernel K n μ₀) (iterKernel K n ν₀) ≤ ρ ^ n * tvDist μ₀ ν₀`.
3. Non-stationary tracking bound along time-varying kernels `K : ℕ → FinKernel α α` with
   instantaneous equilibria `π t` drifting by `tvDist (π (t + 1)) (π t) ≤ δ`:
   `tvDist (evolveNonstat K μ₀ t) (π t) ≤ ρ ^ t * tvDist μ₀ (π 0) + δ * (1 - ρ ^ t) / (1 - ρ)`. -/
@[pillar P2 construction]
theorem dobrushinContraction :
    (∀ {α β : Type*} [Fintype α] [Fintype β] (K : FinKernel α β) {ρ : ℝ},
      (∀ a a', tvDist (K a) (K a') ≤ ρ) → ∀ μ ν : FinDist α,
      tvDist (pushKernel K μ) (pushKernel K ν) ≤ ρ * tvDist μ ν) ∧
    (∀ {α : Type*} [Fintype α] (K : FinKernel α α) {ρ : ℝ},
      0 ≤ ρ → (∀ a a', tvDist (K a) (K a') ≤ ρ) →
      ∀ (n : ℕ) (μ₀ ν₀ : FinDist α),
        tvDist (iterKernel K n μ₀) (iterKernel K n ν₀) ≤ ρ ^ n * tvDist μ₀ ν₀) ∧
    (∀ {α : Type*} [Fintype α] (K : ℕ → FinKernel α α) (π : ℕ → FinDist α) {ρ δ : ℝ},
      0 ≤ ρ → ρ < 1 →
      (∀ t, pushKernel (K t) (π t) = π t) →
      (∀ t a a', tvDist (K t a) (K t a') ≤ ρ) →
      (∀ t, tvDist (π (t + 1)) (π t) ≤ δ) →
      ∀ (μ₀ : FinDist α) (t : ℕ),
        tvDist (evolveNonstat K μ₀ t) (π t) ≤
          ρ ^ t * tvDist μ₀ (π 0) + δ * (1 - ρ ^ t) / (1 - ρ)) := by
  refine ⟨fun {_ _} _ _ K {_} hρ μ ν => tvDistPushKernelDobrushin K hρ μ ν, ?_, ?_⟩
  · intro α _ K ρ hρ0 hρ n μ₀ ν₀
    let push := detProcess (pushKernel K)
    let pairState := fun t => (iterKernel K t μ₀, iterKernel K t ν₀)
    apply Dao.Analysis.Dynamics.Envelopes.geometricEnvelopeRun (fun _ => productProcess push push)
      (fun _ p => tvDist p.1 p.2) hρ0 _ pairState (fun _ => ()) (fun _ => ⟨rfl, rfl⟩) n
    intro _ p _ p' step
    change p'.1 = pushKernel K p.1 ∧ p'.2 = pushKernel K p.2 at step
    change tvDist p'.1 p'.2 ≤ ρ * tvDist p.1 p.2
    rw [step.1, step.2]
    exact tvDistPushKernelDobrushin K hρ p.1 p.2
  · intro α _ K π ρ δ hρ0 hρ1 hFix hDob hDrift μ₀ t
    let P := fun n => detProcess (pushKernel (K n))
    have stepBound (n : ℕ) (μ : FinDist α) :
        tvDist (pushKernel (K n) μ) (π (n + 1)) ≤ ρ * tvDist μ (π n) + δ := by
      have h := tvDistPushKernelDobrushin (K n) (hDob n) μ (π n)
      rw [hFix n] at h
      exact (tvDistTriangle _ (π n) _).trans (add_le_add h ((tvDistSymm _ _).trans_le (hDrift n)))
    have bound := Dao.Analysis.Dynamics.Envelopes.affineEnvelopeRun P (fun n μ => tvDist μ (π n)) hρ0
      (fun n μ _ μ' step => (show μ' = pushKernel (K n) μ from step).symm ▸ stepBound n μ)
      (evolveNonstat K μ₀) (fun _ => ()) (fun _ => rfl) t
    have sumEq := (eq_div_iff (sub_pos.mpr hρ1).ne').mpr (geom_sum_mul_neg ρ t)
    simpa only [evolveNonstat, sumEq, mul_div_assoc'] using bound

/-! ## 4. Discrete Grönwall Product Inequality -/

/-- Exact closed-form Grönwall product envelope
`initial * ∏_{i < n} factor i + ∑_{k < n} defect k * ∏_{k < i < n} factor i`. -/
def gronwallProdBound (initial : ℝ) (factor defect : ℕ → ℝ) (n : ℕ) : ℝ :=
  initial * ∏ i ∈ Finset.Ico 0 n, factor i +
    ∑ k ∈ Finset.Ico 0 n, defect k * ∏ i ∈ Finset.Ico (k + 1) n, factor i

/-- Exact linear recurrence `E (k + 1) = factor k * E k + defect k` starting from `initial`. -/
def linearRecurrenceSeq (initial : ℝ) (factor defect : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | k + 1 => factor k * linearRecurrenceSeq initial factor defect k + defect k

/-- **Discrete Grönwall Product Inequality (`discreteGronwallLe`):**
wrapping `Mathlib.Analysis.ODE.DiscreteGronwall.discrete_gronwall_prod_general`, every sequence
obeying `E (k + 1) ≤ factor k * E k + defect k` with `0 ≤ factor k` satisfies
`E n ≤ gronwallProdBound (E 0) factor defect n`. -/
theorem discreteGronwallLe (E factor defect : ℕ → ℝ)
    (hStep : ∀ k : ℕ, E (k + 1) ≤ factor k * E k + defect k)
    (hFactor : ∀ k : ℕ, 0 ≤ factor k) (n : ℕ) :
    E n ≤ gronwallProdBound (E 0) factor defect n :=
  discrete_gronwall_prod_general (fun k _ => hStep k) (fun k _ => hFactor k) (Nat.zero_le n)

/-- **Sharpness / Attainment of Discrete Grönwall (`discreteGronwallAttained`):**
the exact linear recurrence `linearRecurrenceSeq initial factor defect` attains equality in
`gronwallProdBound initial factor defect` at every step `n : ℕ`. -/
theorem discreteGronwallAttained (initial : ℝ) (factor defect : ℕ → ℝ) (n : ℕ) :
    linearRecurrenceSeq initial factor defect n = gronwallProdBound initial factor defect n := by
  induction n with
  | zero =>
    simp [linearRecurrenceSeq, gronwallProdBound]
  | succ k ih =>
    rw [linearRecurrenceSeq, ih]
    unfold gronwallProdBound
    have h0k : 0 ≤ k := Nat.zero_le k
    have hEqSum :
        factor k * ∑ j ∈ Finset.Ico 0 k, defect j * ∏ i ∈ Finset.Ico (j + 1) k, factor i + defect k =
          ∑ j ∈ Finset.Ico 0 (k + 1), defect j * ∏ i ∈ Finset.Ico (j + 1) (k + 1), factor i := by
      rw [Finset.sum_Ico_succ_top h0k, Finset.mul_sum, Finset.Ico_self, Finset.prod_empty, mul_one]
      refine congr_arg (· + defect k) (Finset.sum_congr rfl fun j hj => ?_)
      have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_Ico.mp hj).2
      rw [Finset.prod_Ico_succ_top hjk]
      ring
    have hProd : factor k * (initial * ∏ i ∈ Finset.Ico 0 k, factor i) =
        initial * ∏ i ∈ Finset.Ico 0 (k + 1), factor i := by
      rw [Finset.prod_Ico_succ_top h0k]
      ring
    rw [mul_add, add_assoc, hEqSum, hProd]

/-! ## 5. Two-Timescale Decoupling & Contractive Tracking Ball Viability Kernel -/

/-- State `(fast, slow, target)` of a coupled two-timescale tracking system. -/
abbrev DualTrackingState := ℝ × ℝ × ℝ

/-- Coupled two-timescale transition driven by disturbance `(dFast, dTarget)`. -/
def dualTrackingStep (αFast βFeedback ε coupling lam : ℝ)
    (s : DualTrackingState) (u : ℝ × ℝ) : DualTrackingState :=
  (αFast * s.1 + βFeedback * (s.2.1 - s.2.2) + u.1,
   lam * s.2.1 + (1 - lam) * s.2.2 + ε * coupling * s.1,
   s.2.2 + u.2)

/-- Weighted Lyapunov tracking energy `vFast * |fast| + vSlow * |slow - target|`. -/
def dualTrackingEnergy (vFast vSlow : ℝ) (s : DualTrackingState) : ℝ :=
  vFast * |s.1| + vSlow * |s.2.1 - s.2.2|

/-- Disturbed deterministic transition process `s' = stepFn s u` with admissible input predicate `adm u`. -/
def disturbedProcess {S : Type*} {U : Type*} (stepFn : S → U → S) (adm : U → Prop) :
    Process S U where
  step s u s' := adm u ∧ s' = stepFn s u

/-- Trajectory state after `t` disturbed steps starting at `s₀`. -/
def historyState {S : Type*} {U : Type*} (stepFn : S → U → S) (s₀ : S) (u : ℕ → U) : ℕ → S
  | 0 => s₀
  | t + 1 => stepFn (historyState stepFn s₀ u t) (u t)

theorem historyStateReach {S : Type*} {U : Type*} {stepFn : S → U → S} {adm : U → Prop}
    {s₀ : S} {u : ℕ → U} (hAdm : ∀ t, adm (u t)) :
    ∀ t : ℕ, Reach (disturbedProcess stepFn adm) s₀ (historyState stepFn s₀ u t)
  | 0 => Reach.refl _ _
  | t + 1 =>
    Reach.trans (historyStateReach hAdm t)
      (Reach.ofStep (a := u t) ⟨hAdm t, rfl⟩)

theorem frozenRetentionHistoryEq (αFast βFeedback : ℝ) (s₀ : DualTrackingState)
    (d : ℕ → ℝ × ℝ) :
    ∀ t : ℕ, (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d t).2.1 = s₀.2.1
  | 0 => rfl
  | k + 1 => by
    change 1 * (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d k).2.1 +
        (1 - 1) * (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d k).2.2 +
        0 * 0 * (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d k).1 = s₀.2.1
    rw [frozenRetentionHistoryEq αFast βFeedback s₀ d k]
    ring

theorem constDriftHistoryTarget (αFast βFeedback Δ : ℝ) (s₀ : DualTrackingState) :
    ∀ t : ℕ,
      (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ (fun _ => (0, Δ)) t).2.2 =
        s₀.2.2 + (t : ℝ) * Δ
  | 0 => by simp [historyState]
  | k + 1 => by
    change (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ (fun _ => (0, Δ)) k).2.2 + Δ =
      s₀.2.2 + ((k + 1 : ℕ) : ℝ) * Δ
    rw [constDriftHistoryTarget αFast βFeedback Δ s₀ k]
    push_cast
    ring

/-- **Two-Timescale Decoupling Bound & a Frozen Example (`twoTimescaleDecouplingBound`):**
1. Whenever weighted couplings satisfy `vFast * |αFast| + vSlow * (ε * |coupling|) ≤ q * vFast`
   and `vFast * |βFeedback| + vSlow * |lam| ≤ q * vSlow` with `0 ≤ q < 1`, any radius
   `R ≥ (vFast * bFast + vSlow * Δ) / (1 - q)` certifies a `ViabilityCert`, eternal
   `ViabilityKernel`, and `Gfp` viability for `dualTrackingEnergy vFast vSlow s ≤ R`.
2. As an example, when slow retention locks at `lam = 1` with `ε = 0`, any positive target drift
   `0 < Δ` drives `|w_t - wTarget_t|` past every finite radius `R` in finitely many steps,
   refuting `ViabilityKernel`. -/
theorem twoTimescaleDecouplingBound :
    (∀ {αFast βFeedback ε coupling lam vFast vSlow q bFast Δ R : ℝ},
      0 ≤ vFast → 0 ≤ vSlow → 0 ≤ ε → 0 ≤ q → q < 1 →
      vFast * |αFast| + vSlow * (ε * |coupling|) ≤ q * vFast →
      vFast * |βFeedback| + vSlow * |lam| ≤ q * vSlow →
      (vFast * bFast + vSlow * Δ) / (1 - q) ≤ R →
      let proc := disturbedProcess (dualTrackingStep αFast βFeedback ε coupling lam)
        (fun u : ℝ × ℝ => |u.1| ≤ bFast ∧ |u.2| ≤ Δ)
      let guard := fun s : DualTrackingState => dualTrackingEnergy vFast vSlow s ≤ R
      ViabilityCert proc guard guard ∧
      (∀ s, guard s → ViabilityKernel proc guard s ∧
        Gfp (guardBoxOp (stepRel proc) guard) s)) ∧
    (∀ {αFast βFeedback Δ : ℝ}, 0 < Δ →
      ∀ (s₀ : DualTrackingState) (R : ℝ),
      (∃ t : ℕ,
        R < |(historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ (fun _ => (0, Δ)) t).2.1 -
             (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ (fun _ => (0, Δ)) t).2.2|) ∧
      ¬ ViabilityKernel
        (disturbedProcess (dualTrackingStep αFast βFeedback 0 0 1)
          (fun u : ℝ × ℝ => |u.1| ≤ 0 ∧ |u.2| ≤ Δ))
        (fun s : DualTrackingState => |s.2.1 - s.2.2| ≤ R) s₀) := by
  refine ⟨?_, ?_⟩
  · intro αFast βFeedback ε coupling lam vFast vSlow q bFast Δ R
      hvf hvs hε hq0 hq1 hc0 hc1 hR proc guard
    have hGap : 0 < 1 - q := sub_pos.mpr hq1
    have hBall : q * R + (vFast * bFast + vSlow * Δ) ≤ R := by
      have hMul := (div_le_iff₀ hGap).mp hR
      linarith
    have hCert : ViabilityCert proc guard guard := by
      refine ⟨fun _ hs => hs, fun s u s' hStep hs => ?_⟩
      rcases hStep with ⟨⟨hbf, hΔ⟩, rfl⟩
      dsimp only [guard, dualTrackingEnergy, dualTrackingStep] at hs ⊢
      have hFast : |αFast * s.1 + βFeedback * (s.2.1 - s.2.2) + u.1| ≤
          |αFast| * |s.1| + |βFeedback| * |s.2.1 - s.2.2| + bFast := by
        have h1 : |αFast * s.1 + βFeedback * (s.2.1 - s.2.2) + u.1| ≤
            |αFast * s.1 + βFeedback * (s.2.1 - s.2.2)| + |u.1| := abs_add_le _ _
        have h2 : |αFast * s.1 + βFeedback * (s.2.1 - s.2.2)| ≤
            |αFast * s.1| + |βFeedback * (s.2.1 - s.2.2)| := abs_add_le _ _
        rw [abs_mul, abs_mul] at h2
        linarith
      have hSlowEq :
          (lam * s.2.1 + (1 - lam) * s.2.2 + ε * coupling * s.1) - (s.2.2 + u.2) =
            lam * (s.2.1 - s.2.2) + ε * coupling * s.1 + (-u.2) := by ring
      have hSlow : |(lam * s.2.1 + (1 - lam) * s.2.2 + ε * coupling * s.1) - (s.2.2 + u.2)| ≤
          |lam| * |s.2.1 - s.2.2| + (ε * |coupling|) * |s.1| + Δ := by
        rw [hSlowEq]
        have h1 : |lam * (s.2.1 - s.2.2) + ε * coupling * s.1 + (-u.2)| ≤
            |lam * (s.2.1 - s.2.2) + ε * coupling * s.1| + |-u.2| := abs_add_le _ _
        have h2 : |lam * (s.2.1 - s.2.2) + ε * coupling * s.1| ≤
            |lam * (s.2.1 - s.2.2)| + |ε * coupling * s.1| := abs_add_le _ _
        rw [abs_neg] at h1
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hε] at h2
        linarith
      have hMulFast := mul_le_mul_of_nonneg_left hFast hvf
      have hMulSlow := mul_le_mul_of_nonneg_left hSlow hvs
      have hComb :
          vFast * (|αFast| * |s.1| + |βFeedback| * |s.2.1 - s.2.2| + bFast) +
          vSlow * (|lam| * |s.2.1 - s.2.2| + (ε * |coupling|) * |s.1| + Δ) =
          (vFast * |αFast| + vSlow * (ε * |coupling|)) * |s.1| +
          (vFast * |βFeedback| + vSlow * |lam|) * |s.2.1 - s.2.2| +
            (vFast * bFast + vSlow * Δ) := by ring
      have hTerm1 : (vFast * |αFast| + vSlow * (ε * |coupling|)) * |s.1| ≤ (q * vFast) * |s.1| :=
        mul_le_mul_of_nonneg_right hc0 (abs_nonneg _)
      have hTerm2 : (vFast * |βFeedback| + vSlow * |lam|) * |s.2.1 - s.2.2| ≤
          (q * vSlow) * |s.2.1 - s.2.2| :=
        mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      have hqE : q * (vFast * |s.1| + vSlow * |s.2.1 - s.2.2|) ≤ q * R :=
        mul_le_mul_of_nonneg_left hs hq0
      have hDist : (q * vFast) * |s.1| + (q * vSlow) * |s.2.1 - s.2.2| =
          q * (vFast * |s.1| + vSlow * |s.2.1 - s.2.2|) := by ring
      linarith
    refine ⟨hCert, fun s hs => ?_⟩
    have hKern : ViabilityKernel proc guard s := hCert.kernel hs
    exact ⟨hKern, kernelIffGfp.mp hKern⟩
  · intro αFast βFeedback Δ hΔ s₀ R
    let d : ℕ → ℝ × ℝ := fun _ => (0, Δ)
    have hAdm : ∀ t : ℕ, |(d t).1| ≤ 0 ∧ |(d t).2| ≤ Δ := fun _ => by
      simp [d, abs_of_pos hΔ]
    obtain ⟨t, ht⟩ := exists_nat_gt ((R + |s₀.2.1 - s₀.2.2|) / Δ)
    have htMul : R + |s₀.2.1 - s₀.2.2| < (t : ℝ) * Δ := (div_lt_iff₀ hΔ).mp ht
    have hw := frozenRetentionHistoryEq αFast βFeedback s₀ d t
    have hTar := constDriftHistoryTarget αFast βFeedback Δ s₀ t
    have hErr :
        R < |(historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d t).2.1 -
             (historyState (dualTrackingStep αFast βFeedback 0 0 1) s₀ d t).2.2| := by
      rw [hw, hTar]
      have hSub : s₀.2.1 - (s₀.2.2 + (t : ℝ) * Δ) = (s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ := by ring
      rw [hSub]
      have hTri : (t : ℝ) * Δ - |s₀.2.1 - s₀.2.2| ≤ |(s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ| := by
        have h1 := abs_sub (s₀.2.1 - s₀.2.2) ((s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ)
        have h2 : (s₀.2.1 - s₀.2.2) - ((s₀.2.1 - s₀.2.2) - (t : ℝ) * Δ) = (t : ℝ) * Δ := by ring
        rw [h2, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) hΔ.le)] at h1
        linarith
      linarith
    refine ⟨⟨t, hErr⟩, fun hKern => ?_⟩
    have hReach := historyStateReach (stepFn := dualTrackingStep αFast βFeedback 0 0 1)
      (adm := fun u : ℝ × ℝ => |u.1| ≤ 0 ∧ |u.2| ≤ Δ) hAdm t (s₀ := s₀)
    have hBound := hKern _ hReach
    linarith

/-- Star (one-point) `μ`-`L` cocoercivity anchored at equilibrium `wStar`. -/
def IsStarCocoercive {d : ℕ} (μ L : ℝ)
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) (wStar : Fin d → ℝ) : Prop :=
  ∀ w : Fin d → ℝ,
    eucNorm (grad w - ((L + μ) / 2) • (w - wStar)) ≤ ((L - μ) / 2) * eucNorm (w - wStar)

/-- Exact contraction factor `max |1 - η * μ| |1 - η * L|` for step size `η`. -/
def contractRate (μ L η : ℝ) : ℝ :=
  max |1 - η * μ| |1 - η * L|

theorem contractRateNonneg (μ L η : ℝ) : 0 ≤ contractRate μ L η :=
  le_trans (abs_nonneg _) (le_max_left _ _)

theorem absAddEqMaxAbs (a b : ℝ) (hb : 0 ≤ b) :
    |a| + b = max |a + b| |a - b| := by
  rcases le_total 0 a with ha | ha
  · have h1 : |a| = a := abs_of_nonneg ha
    have h2 : |a + b| = a + b := abs_of_nonneg (by linarith)
    have h3 : |a - b| ≤ a + b := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h1, max_eq_left (by linarith [h2, h3]), h2]
  · have h1 : |a| = -a := abs_of_nonpos ha
    have h2 : |a - b| = b - a := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have h3 : |a + b| ≤ b - a := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h1, max_eq_right (by linarith [h2, h3]), h2]
    ring

theorem cocoerciveGradStepContraction {d : ℕ} {μ L η : ℝ}
    (hμL : μ ≤ L) {grad : (Fin d → ℝ) → (Fin d → ℝ)} {wStar : Fin d → ℝ}
    (hcoco : IsStarCocoercive μ L grad wStar) (w : Fin d → ℝ) :
    eucNorm ((w - η • grad w) - wStar) ≤ contractRate μ L η * eucNorm (w - wStar) := by
  let e : Fin d → ℝ := w - wStar
  let mid : ℝ := (L + μ) / 2
  let rad : ℝ := (L - μ) / 2
  have hDecomp : (w - η • grad w) - wStar =
      (1 - η * mid) • e + (-η) • (grad w - mid • e) := by
    funext i
    simp only [e, mid, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hTri : eucNorm ((w - η • grad w) - wStar) ≤
      |1 - η * mid| * eucNorm e + |η| * eucNorm (grad w - mid • e) := by
    rw [hDecomp]
    calc eucNorm ((1 - η * mid) • e + (-η) • (grad w - mid • e))
        ≤ eucNorm ((1 - η * mid) • e) + eucNorm ((-η) • (grad w - mid • e)) :=
          eucNormAddLe _ _
      _ = |1 - η * mid| * eucNorm e + |-η| * eucNorm (grad w - mid • e) := by
          rw [eucNormSmul, eucNormSmul]
      _ = |1 - η * mid| * eucNorm e + |η| * eucNorm (grad w - mid • e) := by
          rw [abs_neg]
  have hStep : eucNorm ((w - η • grad w) - wStar) ≤
      (|1 - η * mid| + |η| * rad) * eucNorm e := by
    have hc : |η| * eucNorm (grad w - mid • e) ≤ |η| * (rad * eucNorm e) :=
      mul_le_mul_of_nonneg_left (hcoco w) (abs_nonneg η)
    linarith
  have hRate : |1 - η * mid| + |η| * rad = contractRate μ L η := by
    have hRadNonneg : 0 ≤ rad := by simp only [rad]; linarith
    have hbNonneg : 0 ≤ |η| * rad := mul_nonneg (abs_nonneg η) hRadNonneg
    rw [absAddEqMaxAbs (1 - η * mid) (|η| * rad) hbNonneg]
    rcases le_total 0 η with hη | hη
    · rw [abs_of_nonneg hη]
      unfold contractRate
      have hPlus : 1 - η * mid + η * rad = 1 - η * μ := by simp only [mid, rad]; ring
      have hMinus : 1 - η * mid - η * rad = 1 - η * L := by simp only [mid, rad]; ring
      rw [hPlus, hMinus]
    · rw [abs_of_nonpos hη]
      unfold contractRate
      have hPlus : 1 - η * mid + -η * rad = 1 - η * L := by simp only [mid, rad]; ring
      have hMinus : 1 - η * mid - -η * rad = 1 - η * μ := by simp only [mid, rad]; ring
      rw [hPlus, hMinus, max_comm]
  rw [hRate] at hStep
  exact hStep

theorem contractRateLtOne {μ L η : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L) :
    0 ≤ contractRate μ L η ∧ contractRate μ L η < 1 := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hηL2 : η * L < 2 := (lt_div_iff₀ hL).mp hηL
  have hημ0 : 0 < η * μ := mul_pos hη0 hμ
  have hημL : η * μ ≤ η * L := mul_le_mul_of_nonneg_left hμL hη0.le
  refine ⟨contractRateNonneg μ L η, ?_⟩
  unfold contractRate
  exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Discrete Cauchy–Schwarz Jensen inequality for square root under a finite law `ν`. -/
theorem finDistSumSqrtLeSqrtSum {Ξ : Type} [Fintype Ξ]
    (ν : FinDist Ξ) (f : Ξ → ℝ) (hf : ∀ ξ, 0 ≤ f ξ) :
    ∑ ξ : Ξ, ν.w ξ * Real.sqrt (f ξ) ≤ Real.sqrt (∑ ξ : Ξ, ν.w ξ * f ξ) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset Ξ))
    (f := fun ξ => Real.sqrt (ν.w ξ))
    (g := fun ξ => Real.sqrt (ν.w ξ) * Real.sqrt (f ξ))
  have hLhs : ∑ ξ : Ξ, Real.sqrt (ν.w ξ) * (Real.sqrt (ν.w ξ) * Real.sqrt (f ξ)) =
      ∑ ξ : Ξ, ν.w ξ * Real.sqrt (f ξ) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (ν.nonneg ξ)]
  have hRhs1 : ∑ ξ : Ξ, Real.sqrt (ν.w ξ) ^ 2 = 1 := by
    calc ∑ ξ : Ξ, Real.sqrt (ν.w ξ) ^ 2 = ∑ ξ : Ξ, ν.w ξ :=
          Finset.sum_congr rfl fun ξ _ => Real.sq_sqrt (ν.nonneg ξ)
      _ = 1 := ν.sumEqOne
  have hRhs2 : ∑ ξ : Ξ, (Real.sqrt (ν.w ξ) * Real.sqrt (f ξ)) ^ 2 =
      ∑ ξ : Ξ, ν.w ξ * f ξ := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_pow, Real.sq_sqrt (ν.nonneg ξ), Real.sq_sqrt (hf ξ)]
  rw [hLhs, hRhs1, hRhs2, one_mul] at hCS
  have hSumNonneg : 0 ≤ ∑ ξ : Ξ, ν.w ξ * Real.sqrt (f ξ) :=
    Finset.sum_nonneg fun ξ _ => mul_nonneg (ν.nonneg ξ) (Real.sqrt_nonneg _)
  have hSqrt := Real.sqrt_le_sqrt hCS
  rwa [Real.sqrt_sq hSumNonneg] at hSqrt

theorem finDistAffineSqrtSqLe {Ξ : Type} [Fintype Ξ]
    (ν : FinDist Ξ) (f : Ξ → ℝ) (hf : ∀ ξ, 0 ≤ f ξ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ ξ : Ξ, ν.w ξ * (a * Real.sqrt (f ξ) + b) ^ 2 ≤
      (a * Real.sqrt (∑ ξ : Ξ, ν.w ξ * f ξ) + b) ^ 2 := by
  have hExpand : ∀ ξ : Ξ,
      ν.w ξ * (a * Real.sqrt (f ξ) + b) ^ 2 =
        a ^ 2 * (ν.w ξ * f ξ) + (2 * a * b) * (ν.w ξ * Real.sqrt (f ξ)) + b ^ 2 * ν.w ξ := by
    intro ξ
    have hsq : Real.sqrt (f ξ) ^ 2 = f ξ := Real.sq_sqrt (hf ξ)
    calc ν.w ξ * (a * Real.sqrt (f ξ) + b) ^ 2
        = a ^ 2 * (ν.w ξ * Real.sqrt (f ξ) ^ 2) +
            (2 * a * b) * (ν.w ξ * Real.sqrt (f ξ)) + b ^ 2 * ν.w ξ := by ring
      _ = a ^ 2 * (ν.w ξ * f ξ) +
            (2 * a * b) * (ν.w ξ * Real.sqrt (f ξ)) + b ^ 2 * ν.w ξ := by rw [hsq]
  rw [Finset.sum_congr rfl fun ξ _ => hExpand ξ, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ν.sumEqOne, mul_one]
  have hSumNonneg : 0 ≤ ∑ ξ : Ξ, ν.w ξ * f ξ :=
    Finset.sum_nonneg fun ξ _ => mul_nonneg (ν.nonneg ξ) (hf ξ)
  have hSqrtSq : Real.sqrt (∑ ξ : Ξ, ν.w ξ * f ξ) ^ 2 = ∑ ξ : Ξ, ν.w ξ * f ξ :=
    Real.sq_sqrt hSumNonneg
  have hJen := finDistSumSqrtLeSqrtSum ν f hf
  have h2ab : 0 ≤ 2 * a * b := by positivity
  have hCross := mul_le_mul_of_nonneg_left hJen h2ab
  nlinarith [hSqrtSq, hCross]

/-- Exact `n`-step stochastic tree expected squared tracking error `E[‖w_{t+n} - w*_{t+n}‖₂²]`. -/
noncomputable def rmsTreeSqErr {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ)) (η : ℝ)
    (ν : ℕ → FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ))
    (t : ℕ) (w : Fin d → ℝ) : ℕ → ℝ
  | 0 => eucSqNorm (w - wStar t)
  | n + 1 =>
      ∑ ξ : Ξ, (ν t).w ξ *
        rmsTreeSqErr gradAt wStar η ν noise (t + 1)
          (noisyGradStep (gradAt t) η w (noise t ξ)) n

theorem rmsTreeSqErrNonneg {d : ℕ} {Ξ : Type} [Fintype Ξ]
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ)) (η : ℝ)
    (ν : ℕ → FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ)) :
    ∀ (n t : ℕ) (w : Fin d → ℝ),
      0 ≤ rmsTreeSqErr gradAt wStar η ν noise t w n
  | 0, t, w => eucSqNormNonneg (w - wStar t)
  | n + 1, t, _ =>
      Finset.sum_nonneg fun ξ _ =>
        mul_nonneg ((ν t).nonneg ξ) (rmsTreeSqErrNonneg gradAt wStar η ν noise n (t + 1) _)

theorem stochasticRmsLinearStep {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η σ δ : ℝ} (hμL : μ ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ)
    {grad : (Fin d → ℝ) → (Fin d → ℝ)} {w wStar wStarNext : Fin d → ℝ}
    (hcoco : IsStarCocoercive μ L grad wStar)
    (ν : FinDist Ξ) (noise : Ξ → (Fin d → ℝ))
    (hMean : ∑ ξ : Ξ, ν.w ξ • noise ξ = 0)
    (hVar : ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ σ ^ 2)
    (hDrift : eucNorm (wStarNext - wStar) ≤ δ) :
    Real.sqrt (∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext)) ≤
      contractRate μ L η * eucNorm (w - wStar) + η * σ + δ := by
  let detErr : Fin d → ℝ := (w - η • grad w) - wStar
  let driftVec : Fin d → ℝ := wStar - wStarNext
  let A : ℝ := Real.sqrt (contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2)
  have hRew : ∀ ξ : Ξ,
      noisyGradStep grad η w (noise ξ) - wStarNext = (detErr + driftVec) - η • noise ξ := by
    intro ξ
    funext i
    simp only [noisyGradStep, detErr, driftVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hPyth :
      ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext) =
        eucSqNorm (detErr + driftVec) + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) := by
    have hCongr :
        ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext) =
          ∑ ξ : Ξ, ν.w ξ * eucSqNorm ((detErr + driftVec) - η • noise ξ) :=
      Finset.sum_congr rfl fun ξ _ => by rw [hRew ξ]
    rw [hCongr]
    exact expectedSqNormZeroMeanNoise ν noise hMean (detErr + driftVec) η
  have hDetNorm : eucNorm detErr ≤ contractRate μ L η * eucNorm (w - wStar) :=
    cocoerciveGradStepContraction (η := η) hμL hcoco w
  have hDetSq : eucSqNorm detErr ≤ contractRate μ L η ^ 2 * eucSqNorm (w - wStar) := by
    have hsq := pow_le_pow_left₀ (eucNormNonneg detErr) hDetNorm 2
    rw [eucNormSq, mul_pow, eucNormSq] at hsq
    exact hsq
  have hDetLeA : eucNorm detErr ≤ A := by
    have hNonneg : 0 ≤ η ^ 2 * σ ^ 2 := mul_nonneg (sq_nonneg η) (sq_nonneg σ)
    have hLe : eucSqNorm detErr ≤
        contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2 := by linarith
    exact Real.sqrt_le_sqrt hLe
  have hDriftNorm : eucNorm driftVec ≤ δ := by
    simpa [driftVec, eucNormSubComm] using hDrift
  have hASq : A ^ 2 = contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2 :=
    Real.sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg _) (eucSqNormNonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hVarScaled : η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ η ^ 2 * σ ^ 2 :=
    mul_le_mul_of_nonneg_left hVar (sq_nonneg η)
  have hSumSq :
      eucSqNorm (detErr + driftVec) + η ^ 2 * ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤
        (A + δ) ^ 2 := by
    rw [eucSqNormAdd]
    have hCS := eucDotLeMulEucNorm detErr driftVec
    have hDriftSq : eucSqNorm driftVec ≤ δ ^ 2 := by
      have hsq := pow_le_pow_left₀ (eucNormNonneg driftVec) hDriftNorm 2
      rwa [eucNormSq] at hsq
    have hCrossLe : eucNorm detErr * eucNorm driftVec ≤ A * δ :=
      mul_le_mul hDetLeA hDriftNorm (eucNormNonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hRhsNonneg : 0 ≤ A + δ := add_nonneg (Real.sqrt_nonneg _) hδ
  have hRoot :
      Real.sqrt (∑ ξ : Ξ, ν.w ξ * eucSqNorm (noisyGradStep grad η w (noise ξ) - wStarNext)) ≤
        A + δ := by
    rw [hPyth]
    have h := Real.sqrt_le_sqrt hSumSq
    rwa [Real.sqrt_sq hRhsNonneg] at h
  have haNonneg : 0 ≤ contractRate μ L η * eucNorm (w - wStar) :=
    mul_nonneg (contractRateNonneg μ L η) (eucNormNonneg _)
  have hbNonneg : 0 ≤ η * σ := mul_nonneg hη hσ
  have hSq : contractRate μ L η ^ 2 * eucSqNorm (w - wStar) + η ^ 2 * σ ^ 2 ≤
      (contractRate μ L η * eucNorm (w - wStar) + η * σ) ^ 2 := by
    have hnorm := eucNormSq (w - wStar)
    nlinarith
  have hSqrt : A ≤ contractRate μ L η * eucNorm (w - wStar) + η * σ := by
    have h1 := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq (add_nonneg haNonneg hbNonneg)] at h1
  linarith

/-- Multi-step iterated stochastic RMS tracking recursion over arbitrary horizon `n : ℕ`. -/
theorem rmsMultistepRecursion {d : ℕ} {Ξ : Type} [Fintype Ξ]
    {μ L η σ δ : ℝ} (hμL : μ ≤ L) (hη : 0 ≤ η) (hσ : 0 ≤ σ) (hδ : 0 ≤ δ)
    (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (wStar : ℕ → (Fin d → ℝ))
    (ν : ℕ → FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ))
    (hcoco : ∀ t, IsStarCocoercive μ L (gradAt t) (wStar t))
    (hMean : ∀ t, ∑ ξ : Ξ, (ν t).w ξ • noise t ξ = 0)
    (hVar : ∀ t, ∑ ξ : Ξ, (ν t).w ξ * eucSqNorm (noise t ξ) ≤ σ ^ 2)
    (hDrift : ∀ t, eucNorm (wStar (t + 1) - wStar t) ≤ δ) :
    ∀ (n t : ℕ) (w : Fin d → ℝ),
      Real.sqrt (rmsTreeSqErr gradAt wStar η ν noise t w n) ≤
        contractRate μ L η ^ n * eucNorm (w - wStar t) +
          (∑ k ∈ Finset.range n, contractRate μ L η ^ k) * (η * σ + δ)
  | 0, t, w => by
      simp [rmsTreeSqErr, eucNorm]
  | n + 1, t, w => by
      let q : ℝ := contractRate μ L η
      have hqNonneg : 0 ≤ q := contractRateNonneg μ L η
      let c : ℝ := (∑ k ∈ Finset.range n, q ^ k) * (η * σ + δ)
      have hcNonneg : 0 ≤ c :=
        mul_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg hqNonneg k)
          (add_nonneg (mul_nonneg hη hσ) hδ)
      have hqnNonneg : 0 ≤ q ^ n := pow_nonneg hqNonneg n
      have hChild : ∀ ξ : Ξ,
          rmsTreeSqErr gradAt wStar η ν noise (t + 1)
            (noisyGradStep (gradAt t) η w (noise t ξ)) n ≤
          (q ^ n * Real.sqrt (eucSqNorm
              (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 := by
        intro ξ
        have ih := rmsMultistepRecursion hμL hη hσ hδ
          gradAt wStar ν noise hcoco hMean hVar hDrift n (t + 1)
          (noisyGradStep (gradAt t) η w (noise t ξ))
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ih 2
        rw [Real.sq_sqrt (rmsTreeSqErrNonneg gradAt wStar η ν noise n (t + 1) _)] at hsq
        exact hsq
      have hStep1 :
          rmsTreeSqErr gradAt wStar η ν noise t w (n + 1) ≤
            (q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
                eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 := by
        calc rmsTreeSqErr gradAt wStar η ν noise t w (n + 1)
            = ∑ ξ : Ξ, (ν t).w ξ *
                rmsTreeSqErr gradAt wStar η ν noise (t + 1)
                  (noisyGradStep (gradAt t) η w (noise t ξ)) n := rfl
          _ ≤ ∑ ξ : Ξ, (ν t).w ξ *
                (q ^ n * Real.sqrt (eucSqNorm
                  (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 :=
              Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hChild ξ) ((ν t).nonneg ξ)
          _ ≤ (q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
                  eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c) ^ 2 :=
              finDistAffineSqrtSqLe (ν t)
                (fun ξ => eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1)))
                (fun ξ => eucSqNormNonneg _) hqnNonneg hcNonneg
      have hRhsNonneg : 0 ≤ q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
          eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c :=
        add_nonneg (mul_nonneg hqnNonneg (Real.sqrt_nonneg _)) hcNonneg
      have hRoot :
          Real.sqrt (rmsTreeSqErr gradAt wStar η ν noise t w (n + 1)) ≤
            q ^ n * Real.sqrt (∑ ξ : Ξ, (ν t).w ξ *
              eucSqNorm (noisyGradStep (gradAt t) η w (noise t ξ) - wStar (t + 1))) + c := by
        have h := Real.sqrt_le_sqrt hStep1
        rwa [Real.sqrt_sq hRhsNonneg] at h
      have hOne := stochasticRmsLinearStep (w := w) hμL hη hσ hδ
        (hcoco t) (ν t) (noise t) (hMean t) (hVar t) (hDrift t)
      have hMul := mul_le_mul_of_nonneg_left hOne hqnNonneg
      have hGeom : q ^ (n + 1) * eucNorm (w - wStar t) +
          (∑ k ∈ Finset.range (n + 1), q ^ k) * (η * σ + δ) =
          q ^ n * (q * eucNorm (w - wStar t) + η * σ + δ) + c := by
        rw [Finset.sum_range_succ, pow_succ]
        dsimp only [c]
        ring
      linarith

/-- **Contractive Moving-Target Ball Invariance (`rmsTrackingBallInvariant`, P2 construction):**
refines `Dao.Core.Kernel.Fixpoint.gfpStepViability`:
1. For any contraction rate `ρ ∈ [0, 1)`, disturbance bound `δ ≥ 0`, and radius `R ≥ δ / (1 - ρ)`,
   any process on `(Fin d → ℝ) × (Fin d → ℝ)` whose step satisfies
   `eucNorm (s'.1 - s'.2) ≤ ρ * eucNorm (s.1 - s.2) + δ` preserves the closed `R`-ball
   `ballGuard R s := eucNorm (s.1 - s.2) ≤ R` inside `Dao.Core.Kernel.Fixpoint.Gfp`, certifying both
   every finite trace via `gfpStepViability` and every infinite `Run`.
2. For any `IsStarCocoercive μ L` family with zero-mean variance-`≤ σ²` finite noise and target
   drift `≤ δ`, whenever `contractRate μ L η * R + η * σ + δ ≤ R` and `eucNorm (w₀ - wStar 0) ≤ R`,
   the full multi-step RMS tracking error satisfies `√(rmsTreeSqErr ... 0 w₀ T) ≤ R` for all `T`. -/
@[pillar P2 construction, refines Dao.Core.Kernel.Fixpoint.gfpStepViability]
theorem rmsTrackingBallInvariant :
    (∀ {d : ℕ} {A : Type*} (P : Process ((Fin d → ℝ) × (Fin d → ℝ)) A)
      {ρ δ R : ℝ}, 0 ≤ ρ → ρ < 1 → δ / (1 - ρ) ≤ R →
      (∀ s a s', P.step s a s' → eucNorm (s'.1 - s'.2) ≤ ρ * eucNorm (s.1 - s.2) + δ) →
      let ballGuard : ((Fin d → ℝ) × (Fin d → ℝ)) → Prop := fun s => eucNorm (s.1 - s.2) ≤ R
      ∀ s₀, ballGuard s₀ →
        Gfp (guardBoxOp (stepRel P) ballGuard) s₀ ∧
        (∀ t, (∃ as, Trace P s₀ as t) → ballGuard t) ∧
        (∀ r : Run P, r.state 0 = s₀ → ∀ n : ℕ, ballGuard (r.state n))) ∧
    (∀ {d : ℕ} {Ξ : Type} [Fintype Ξ]
      {μ L η σ δ R : ℝ}, μ ≤ L → 0 ≤ η → 0 ≤ σ → 0 ≤ δ →
      ∀ (gradAt : ℕ → (Fin d → ℝ) → (Fin d → ℝ)) (wStar : ℕ → (Fin d → ℝ))
        (ν : ℕ → FinDist Ξ) (noise : ℕ → Ξ → (Fin d → ℝ)),
      (∀ t, IsStarCocoercive μ L (gradAt t) (wStar t)) →
      (∀ t, ∑ ξ : Ξ, (ν t).w ξ • noise t ξ = 0) →
      (∀ t, ∑ ξ : Ξ, (ν t).w ξ * eucSqNorm (noise t ξ) ≤ σ ^ 2) →
      (∀ t, eucNorm (wStar (t + 1) - wStar t) ≤ δ) →
      ∀ {w₀ : Fin d → ℝ}, eucNorm (w₀ - wStar 0) ≤ R →
      contractRate μ L η * R + η * σ + δ ≤ R →
      ∀ T : ℕ, Real.sqrt (rmsTreeSqErr gradAt wStar η ν noise 0 w₀ T) ≤ R) := by
  refine ⟨?_, ?_⟩
  · intro d A P ρ δ R hρ0 hρ1 hR hContract ballGuard s₀ hs₀
    have hGap : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hAbsorb : ρ * R + δ ≤ R := by
      have hMul := (div_le_iff₀ hGap).mp hR
      linarith
    have hPost : PostFixed (guardBoxOp (stepRel P) ballGuard) ballGuard := by
      intro s hs
      refine ⟨hs, ?_⟩
      rintro s' ⟨a, hStep⟩
      have h1 := hContract s a s' hStep
      have h2 : ρ * eucNorm (s.1 - s.2) ≤ ρ * R := mul_le_mul_of_nonneg_left hs hρ0
      dsimp only [ballGuard]
      linarith
    have hGfp : Gfp (guardBoxOp (stepRel P) ballGuard) s₀ :=
      gfpGreatest hPost s₀ hs₀
    have hTrace : ∀ t, (∃ as, Trace P s₀ as t) → ballGuard t :=
      (gfpStepViability P ballGuard s₀).mp hGfp
    have hRun : ∀ r : Run P, r.state 0 = s₀ → ∀ n : ℕ, ballGuard (r.state n) := by
      intro r hr0 n
      have hTr := r.windowTrace n 0
      rw [hr0, Nat.zero_add] at hTr
      exact hTrace (r.state n) ⟨r.window 0 n, hTr⟩
    exact ⟨hGfp, hTrace, hRun⟩
  · intro d Ξ _ μ L η σ δ R hμL hη hσ hδ gradAt wStar ν noise
      hcoco hMean hVar hDrift w₀ hInit hBall T
    let q : ℝ := contractRate μ L η
    have hqNonneg : 0 ≤ q := contractRateNonneg μ L η
    have hRec := rmsMultistepRecursion hμL hη hσ hδ
      gradAt wStar ν noise hcoco hMean hVar hDrift T 0 w₀
    have hGeomLe : ∀ n : ℕ, q ^ n * R + (∑ k ∈ Finset.range n, q ^ k) * (η * σ + δ) ≤ R := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hAlg : q ^ (k + 1) * R + (∑ j ∈ Finset.range (k + 1), q ^ j) * (η * σ + δ) =
            q ^ k * (q * R + (η * σ + δ)) + (∑ j ∈ Finset.range k, q ^ j) * (η * σ + δ) := by
          rw [Finset.sum_range_succ, pow_succ]
          ring
        have hStep : q ^ k * (q * R + (η * σ + δ)) ≤ q ^ k * R :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hqNonneg k)
        linarith
    have hMulInit : q ^ T * eucNorm (w₀ - wStar 0) ≤ q ^ T * R :=
      mul_le_mul_of_nonneg_left hInit (pow_nonneg hqNonneg T)
    linarith [hGeomLe T]


end Dao.Analysis.Dynamics.ContractionAndTracking
