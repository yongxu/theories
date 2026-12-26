import Dao.Analysis.Probability.RationalStochastic
import Dao.Analysis.Quotients.QuantitativeLift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Adaptive, Time-Varying & History-Dependent Quotient Rollouts

**Main theorem.** `epsQuotientAdaptiveHistoryTvBound`: under an `ε`-approximate quotient, any history-dependent deterministic macro policy keeps full `T`-step trajectory TV distance at most `T * ε`.

Rank-1 extension of `Quotients.QuantitativeLift` and `Probability.RationalStochastic`
closing Class 5 (`T * ε` finite stochastic rollout bounds) from fixed repeated actions `a` to
time-varying open-loop sequences, deterministic/stochastic Markov feedback policies, and
history-dependent adaptive macro policies:

1. **Open-Loop Time-Varying Action Sequences (`rolloutActionSeq`, `epsQuotientActionSeqTvBound`):**
   Lifts `IsEpsApproxQuotient q K KBar ε` to any finite action sequence `as : List Act` with
   total-variation deviation at most `(as.length : ℝ) * ε`.
2. **Macro-State Markov Feedback Policies (`rolloutTimeSeq`, `mixActionDist`,
   `epsQuotientMarkovPolicyTvBound`, `epsQuotientStochMarkovPolicyTvBound`):**
   Covers both time-dependent deterministic policies `π : ℕ → Q → Act` and stochastic policies
   `π : ℕ → Q → FinDist Act` via action-mixture kernels and convex TV bounds.
3. **History-Dependent Adaptive Macro Policies (`qHist`, `rolloutAdaptiveHistKernel`,
   `epsQuotientAdaptiveHistoryTvBound`, `epsQuotientStochAdaptiveHistoryTvBound`,
   `epsQuotientAdaptiveTerminalTvBound`, `epsQuotientStochAdaptiveTerminalTvBound`):**
   Tracks full observation histories `Fin t → Q` over augmented state spaces `S × (Fin t → Q)` and
   `Q × (Fin t → Q)`, proving the `(T : ℝ) * ε` TV bound on the full joint trajectory distribution
   and deriving the terminal macro-state TV bound as a data-processing corollary.
4. **Sharp Fiber-Peeking Counterexample (`microAdaptivePolicyBreaksMacroBound`):**
   Exhibits an exact `ε = 0` stochastic quotient on `S = Bool × Bool`, `Q = Bool`, `Act = Bool`
   (`IsEpsApproxQuotient Prod.fst counterMicroKernel counterMacroKernel 0`) where a micro-peeking
   policy `Prod.snd` produces `TV = 1/2` on the uniform fiber mix against every macro policy
   `Bool → Bool` and `TV = 1` on a fiber point mass (even though `1 * 0 = 0`).
5. **Computable `F5` Rational Bridge (`ratEpsQuotientAdaptiveCheckSound`):**
   Bridges `checkRatEpsQuotient q K KBar ε = true` into all
   open-loop, Markov feedback, and history-dependent adaptive rollout bounds.
-/

namespace Dao.Analysis.Quotients.AdaptiveQuotientRollout

open scoped BigOperators
open Classical
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Quotients.QuantitativeLift
open Dao.Analysis.Probability.RationalStochastic

/-! ## 1. Open-Loop Time-Varying Action Sequence Rollout -/

/-- Roll out a finite distribution along a time-varying open-loop action list `as : List Act`. -/
noncomputable def rolloutActionSeq {X Act : Type*} [Fintype X]
    (K : X → Act → FinDist X) : List Act → FinDist X → FinDist X
  | [], p => p
  | a :: as, p => rolloutActionSeq K as (pushKernel (fun x => K x a) p)

/-- Inductive open-loop rollout bound from arbitrary initial micro/macro distributions. -/
theorem rolloutActionSeqTvLe {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q) {ε : ℝ}
    (hEps : IsEpsApproxQuotient q K KBar ε) :
    ∀ (as : List Act) (p : FinDist S) (lam : FinDist Q),
      tvDist (pushMap q (rolloutActionSeq K as p)) (rolloutActionSeq KBar as lam) ≤
        tvDist (pushMap q p) lam + (as.length : ℝ) * ε
  | [], p, lam => by
    simp [rolloutActionSeq]
  | a :: as, p, lam => by
    have ih := rolloutActionSeqTvLe q K KBar hEps as
      (pushKernel (fun s => K s a) p) (pushKernel (fun z => KBar z a) lam)
    have hStep := epsqPushforwardPushKernelTvLe q (fun s => K s a) (fun z => KBar z a)
      (fun s => hEps s a) p lam
    simp only [rolloutActionSeq, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Open-Loop Action-Sequence `ε`-Quotient Bound (`epsQuotientActionSeqTvBound`):**
under `IsEpsApproxQuotient q K KBar ε`, rolling out `as : List Act` from `p₀` incurs total-variation
deviation at most `(as.length : ℝ) * ε`. -/
theorem epsQuotientActionSeqTvBound {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q) {ε : ℝ}
    (hEps : IsEpsApproxQuotient q K KBar ε)
    (as : List Act) (p₀ : FinDist S) :
    tvDist (pushMap q (rolloutActionSeq K as p₀))
      (rolloutActionSeq KBar as (pushMap q p₀)) ≤ (as.length : ℝ) * ε := by
  have h := rolloutActionSeqTvLe q K KBar hEps as p₀ (pushMap q p₀)
  rwa [tvDistSelf, zero_add] at h

/-! ## 2. Macro-State Markov Feedback Policies (Deterministic & Stochastic) -/

/-- Time-inhomogeneous `T`-step rollout under a time-indexed kernel sequence `KSeq`. -/
noncomputable def rolloutTimeSeq {X : Type*} [Fintype X]
    (KSeq : ℕ → FinKernel X X) : ℕ → FinDist X → FinDist X
  | 0, μ => μ
  | t + 1, μ => pushKernel (KSeq t) (rolloutTimeSeq KSeq t μ)

/-- General `T`-step TV deviation bound for time-inhomogeneous quotient-aligned kernels. -/
theorem epsqTimeSeqTvBound {S Q : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (KSeq : ℕ → FinKernel S S) (KBarSeq : ℕ → FinKernel Q Q) {ε : ℝ}
    (hRow : ∀ t s, tvDist (pushMap q (KSeq t s)) (KBarSeq t (q s)) ≤ ε)
    (p₀ : FinDist S) :
    ∀ T : ℕ,
      tvDist (pushMap q (rolloutTimeSeq KSeq T p₀))
        (rolloutTimeSeq KBarSeq T (pushMap q p₀)) ≤ (T : ℝ) * ε
  | 0 => by
    simp [rolloutTimeSeq, tvDistSelf]
  | T + 1 => by
    have ih := epsqTimeSeqTvBound q KSeq KBarSeq hRow p₀ T
    have hStep := epsqPushforwardPushKernelTvLe q (KSeq T) (KBarSeq T) (hRow T)
      (rolloutTimeSeq KSeq T p₀) (rolloutTimeSeq KBarSeq T (pushMap q p₀))
    dsimp only [rolloutTimeSeq]
    push_cast
    linarith

/-- Micro kernel induced by a deterministic macro-state Markov policy `π : ℕ → Q → Act`. -/
noncomputable def markovMicroKernel {S Q Act : Type*} [Fintype S]
    (q : S → Q) (K : S → Act → FinDist S) (π : ℕ → Q → Act) : ℕ → FinKernel S S :=
  fun t s => K s (π t (q s))

/-- Macro kernel induced by a deterministic macro-state Markov policy `π : ℕ → Q → Act`. -/
noncomputable def markovMacroKernel {Q Act : Type*} [Fintype Q]
    (KBar : Q → Act → FinDist Q) (π : ℕ → Q → Act) : ℕ → FinKernel Q Q :=
  fun t z => KBar z (π t z)

/-- **Deterministic Macro Markov Policy Bound (`epsQuotientMarkovPolicyTvBound`):**
any time-dependent deterministic feedback policy `π : ℕ → Q → Act` depending only on macro state
`q s` satisfies the `(T : ℝ) * ε` rollout TV bound. -/
theorem epsQuotientMarkovPolicyTvBound {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q) {ε : ℝ}
    (hEps : IsEpsApproxQuotient q K KBar ε)
    (π : ℕ → Q → Act) (p₀ : FinDist S) (T : ℕ) :
    tvDist (pushMap q (rolloutTimeSeq (markovMicroKernel q K π) T p₀))
      (rolloutTimeSeq (markovMacroKernel KBar π) T (pushMap q p₀)) ≤ (T : ℝ) * ε :=
  epsqTimeSeqTvBound q (markovMicroKernel q K π) (markovMacroKernel KBar π)
    (fun t s => hEps s (π t (q s))) p₀ T

/-- Action-mixture distribution `∑ a, ν(a) * K(a)` for a stochastic policy action law `ν`. -/
noncomputable def mixActionDist {Y Act : Type*} [Fintype Y] [Fintype Act]
    (K : Act → FinDist Y) (ν : FinDist Act) : FinDist Y :=
  pushKernel K ν

/-- Pushforward along `q` commutes with mixing over actions `ν : FinDist Act`. -/
theorem pushMapMixActionDist {S Q Act : Type*} [Fintype S] [Fintype Q] [Fintype Act]
    (q : S → Q) (K : Act → FinDist S) (ν : FinDist Act) :
    pushMap q (mixActionDist K ν) = mixActionDist (fun a => pushMap q (K a)) ν := by
  refine FinDist.ext fun z => ?_
  dsimp only [mixActionDist, pushMap, pushKernel]
  calc ∑ s : S, (if q s = z then ∑ a : Act, ν.w a * (K a).w s else 0)
      = ∑ s : S, ∑ a : Act, ν.w a * (if q s = z then (K a).w s else 0) :=
        Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
    _ = ∑ a : Act, ν.w a * ∑ s : S, (if q s = z then (K a).w s else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

/-- Convex TV bound for action mixtures sharing the same action distribution `ν`. -/
theorem tvDistMixActionDistLe {Y Act : Type*} [Fintype Y] [Fintype Act]
    (K L : Act → FinDist Y) {ε : ℝ} (hε : ∀ a, tvDist (K a) (L a) ≤ ε) (ν : FinDist Act) :
    tvDist (mixActionDist K ν) (mixActionDist L ν) ≤ ε := by
  have h := tvDistPushKernelStep K L hε ν ν
  rwa [tvDistSelf, zero_add] at h

/-- Micro kernel induced by a stochastic macro-state Markov policy `π : ℕ → Q → FinDist Act`. -/
noncomputable def stochMarkovMicroKernel {S Q Act : Type*} [Fintype S] [Fintype Act]
    (q : S → Q) (K : S → Act → FinDist S) (π : ℕ → Q → FinDist Act) : ℕ → FinKernel S S :=
  fun t s => mixActionDist (K s) (π t (q s))

/-- Macro kernel induced by a stochastic macro-state Markov policy `π : ℕ → Q → FinDist Act`. -/
noncomputable def stochMarkovMacroKernel {Q Act : Type*} [Fintype Q] [Fintype Act]
    (KBar : Q → Act → FinDist Q) (π : ℕ → Q → FinDist Act) : ℕ → FinKernel Q Q :=
  fun t z => mixActionDist (KBar z) (π t z)

/-- **Stochastic Macro Markov Policy Bound (`epsQuotientStochMarkovPolicyTvBound`):**
any time-dependent stochastic feedback policy `π : ℕ → Q → FinDist Act` depending only on macro
state `q s` satisfies the `(T : ℝ) * ε` rollout TV bound. -/
theorem epsQuotientStochMarkovPolicyTvBound {S Q Act : Type*}
    [Fintype S] [Fintype Q] [Fintype Act]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q) {ε : ℝ}
    (hEps : IsEpsApproxQuotient q K KBar ε)
    (π : ℕ → Q → FinDist Act) (p₀ : FinDist S) (T : ℕ) :
    tvDist (pushMap q (rolloutTimeSeq (stochMarkovMicroKernel q K π) T p₀))
      (rolloutTimeSeq (stochMarkovMacroKernel KBar π) T (pushMap q p₀)) ≤ (T : ℝ) * ε := by
  refine epsqTimeSeqTvBound q (stochMarkovMicroKernel q K π) (stochMarkovMacroKernel KBar π)
    (fun t s => ?_) p₀ T
  dsimp only [stochMarkovMicroKernel, stochMarkovMacroKernel]
  rw [pushMapMixActionDist]
  exact tvDistMixActionDistLe (fun a => pushMap q (K s a)) (fun a => KBar (q s) a)
    (fun a => hEps s a) (π t (q s))

/-! ## 3. History-Dependent Adaptive Macro Policies (Joint Trajectory & Terminal Laws) -/

/-- Heterogeneous one-step pushforward vs. kernel perturbation bound across changing carriers. -/
theorem epsqHeteroPushforwardPushKernelTvLe
    {S₁ S₂ Q₁ Q₂ : Type*} [Fintype S₁] [Fintype S₂] [Fintype Q₁] [Fintype Q₂]
    (q₁ : S₁ → Q₁) (q₂ : S₂ → Q₂)
    (K₁ : FinKernel S₁ S₂) (K₂ : FinKernel Q₁ Q₂) {ε : ℝ}
    (hRow : ∀ s, tvDist (pushMap q₂ (K₁ s)) (K₂ (q₁ s)) ≤ ε)
    (p : FinDist S₁) (lam : FinDist Q₁) :
    tvDist (pushMap q₂ (pushKernel K₁ p)) (pushKernel K₂ lam) ≤
      tvDist (pushMap q₁ p) lam + ε := by
  have h1 : ∀ z : Q₂,
      (pushMap q₂ (pushKernel K₁ p)).w z = ∑ s : S₁, p.w s * (pushMap q₂ (K₁ s)).w z := by
    intro z
    dsimp only [pushMap, pushKernel]
    calc ∑ v : S₂, (if q₂ v = z then ∑ s : S₁, p.w s * (K₁ s).w v else 0)
        = ∑ v : S₂, ∑ s : S₁, p.w s * (if q₂ v = z then (K₁ s).w v else 0) :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      _ = ∑ s : S₁, p.w s * ∑ v : S₂, (if q₂ v = z then (K₁ s).w v else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  have h2 : ∀ z : Q₂,
      (pushKernel K₂ (pushMap q₁ p)).w z = ∑ s : S₁, p.w s * (K₂ (q₁ s)).w z := by
    intro z
    dsimp only [pushKernel]
    exact sumPushMapMul q₁ p (fun w => (K₂ w).w z)
  have hStep : tvDist (pushMap q₂ (pushKernel K₁ p)) (pushKernel K₂ (pushMap q₁ p)) ≤ ε := by
    unfold tvDist
    calc (1 / 2 : ℝ) * ∑ z : Q₂,
          |(pushMap q₂ (pushKernel K₁ p)).w z - (pushKernel K₂ (pushMap q₁ p)).w z|
        = (1 / 2 : ℝ) * ∑ z : Q₂,
            |∑ s : S₁, p.w s * ((pushMap q₂ (K₁ s)).w z - (K₂ (q₁ s)).w z)| := by
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [h1 z, h2 z, ← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ (1 / 2 : ℝ) * ∑ z : Q₂,
            ∑ s : S₁, p.w s * |(pushMap q₂ (K₁ s)).w z - (K₂ (q₁ s)).w z| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by norm_num)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ => by rw [abs_mul, abs_of_nonneg (p.nonneg s)])
      _ = ∑ s : S₁, p.w s *
            ((1 / 2 : ℝ) * ∑ z : Q₂, |(pushMap q₂ (K₁ s)).w z - (K₂ (q₁ s)).w z|) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]; ring
      _ ≤ ∑ s : S₁, p.w s * ε :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hRow s) (p.nonneg s)
      _ = ε := by rw [← Finset.sum_mul, p.sumEqOne, one_mul]
  have hNonExp : tvDist (pushKernel K₂ (pushMap q₁ p)) (pushKernel K₂ lam) ≤
      tvDist (pushMap q₁ p) lam :=
    tvDistDpi K₂ (pushMap q₁ p) lam
  exact (tvDistTriangle _ (pushKernel K₂ (pushMap q₁ p)) _).trans (by linarith)

/-- Append a macro observation `z : Q` to a length-`t` observation history `h : Fin t → Q`. -/
def appendHist {Q : Type*} {t : ℕ} (h : Fin t → Q) (z : Q) : Fin (t + 1) → Q :=
  fun i => if hi : i.val < t then h ⟨i.val, hi⟩ else z

/-- Augmented quotient projection `(s, h) ↦ (q s, h)` preserving full observation history. -/
def qHist {S Q : Type*} (q : S → Q) (t : ℕ) : S × (Fin t → Q) → Q × (Fin t → Q) :=
  fun p => (q p.1, p.2)

/-- Lift an initial distribution `p₀` to time `0` with the empty observation history. -/
noncomputable def initHistDist {X Q : Type*} [Fintype X] [Fintype Q]
    (p₀ : FinDist X) : FinDist (X × (Fin 0 → Q)) :=
  pushMap (fun x => (x, Fin.elim0)) p₀

/-- One-step augmented kernel appending `obs p.1` to the history while sampling next state from
`step p`. -/
noncomputable def histStepKernel {X Q : Type*} [Fintype X] [Fintype Q]
    (obs : X → Q) (t : ℕ) (step : X × (Fin t → Q) → FinDist X) :
    FinKernel (X × (Fin t → Q)) (X × (Fin (t + 1) → Q)) :=
  fun p => pushMap (fun x' => (x', appendHist p.2 (obs p.1))) (step p)

/-- Joint state-and-history rollout up to horizon `T : ℕ`. -/
noncomputable def rolloutAdaptiveHistKernel {X Q : Type*} [Fintype X] [Fintype Q]
    (obs : X → Q) (step : ∀ t, X × (Fin t → Q) → FinDist X) :
    (T : ℕ) → FinDist X → FinDist (X × (Fin T → Q))
  | 0, p₀ => initHistDist p₀
  | t + 1, p₀ =>
    pushKernel (histStepKernel obs t (step t)) (rolloutAdaptiveHistKernel obs step t p₀)

/-- General `T`-step joint trajectory TV bound for history-dependent quotient-aligned kernels. -/
theorem epsqAdaptiveHistTvBound {S Q : Type*} [Fintype S] [Fintype Q]
    (q : S → Q)
    (microStep : ∀ t, S × (Fin t → Q) → FinDist S)
    (macroStep : ∀ t, Q × (Fin t → Q) → FinDist Q) {ε : ℝ}
    (hRow : ∀ t s (h : Fin t → Q),
      tvDist (pushMap q (microStep t (s, h))) (macroStep t (q s, h)) ≤ ε)
    (p₀ : FinDist S) :
    ∀ T : ℕ,
      tvDist (pushMap (qHist q T) (rolloutAdaptiveHistKernel q microStep T p₀))
        (rolloutAdaptiveHistKernel id macroStep T (pushMap q p₀)) ≤ (T : ℝ) * ε
  | 0 => by
    have hInit : pushMap (qHist q 0) (initHistDist (Q := Q) p₀) =
        initHistDist (Q := Q) (pushMap q p₀) := by
      unfold initHistDist
      rw [← pushMapComp, ← pushMapComp]
      rfl
    dsimp only [rolloutAdaptiveHistKernel]
    rw [hInit, tvDistSelf]
    simp
  | t + 1 => by
    have ih := epsqAdaptiveHistTvBound q microStep macroStep hRow p₀ t
    have hStepRow : ∀ p : S × (Fin t → Q),
        tvDist (pushMap (qHist q (t + 1)) (histStepKernel q t (microStep t) p))
          (histStepKernel id t (macroStep t) (qHist q t p)) ≤ ε := by
      rintro ⟨s, h⟩
      have hL : pushMap (qHist q (t + 1)) (histStepKernel q t (microStep t) (s, h)) =
          pushMap (fun z' => (z', appendHist h (q s))) (pushMap q (microStep t (s, h))) := by
        dsimp only [histStepKernel]
        rw [← pushMapComp, ← pushMapComp]
        rfl
      have hR : histStepKernel id t (macroStep t) (qHist q t (s, h)) =
          pushMap (fun z' => (z', appendHist h (q s))) (macroStep t (q s, h)) := rfl
      rw [hL, hR]
      exact (tvDistPushMapLe (fun z' => (z', appendHist h (q s))) _ _).trans (hRow t s h)
    have hStep := epsqHeteroPushforwardPushKernelTvLe (qHist q t) (qHist q (t + 1))
      (histStepKernel q t (microStep t)) (histStepKernel id t (macroStep t)) hStepRow
      (rolloutAdaptiveHistKernel q microStep t p₀)
      (rolloutAdaptiveHistKernel id macroStep t (pushMap q p₀))
    dsimp only [rolloutAdaptiveHistKernel]
    push_cast
    linarith

/-- Micro step map for a deterministic history-dependent adaptive macro policy. -/
noncomputable def adaptiveDetMicroStep {S Q Act : Type*} [Fintype S]
    (q : S → Q) (K : S → Act → FinDist S)
    (π : ∀ t, Q × (Fin t → Q) → Act) (t : ℕ) (p : S × (Fin t → Q)) : FinDist S :=
  K p.1 (π t (q p.1, p.2))

/-- Macro step map for a deterministic history-dependent adaptive macro policy. -/
noncomputable def adaptiveDetMacroStep {Q Act : Type*} [Fintype Q]
    (KBar : Q → Act → FinDist Q)
    (π : ∀ t, Q × (Fin t → Q) → Act) (t : ℕ) (p : Q × (Fin t → Q)) : FinDist Q :=
  KBar p.1 (π t p)

/-- Micro step map for a stochastic history-dependent adaptive macro policy. -/
noncomputable def adaptiveStochMicroStep {S Q Act : Type*} [Fintype S] [Fintype Act]
    (q : S → Q) (K : S → Act → FinDist S)
    (π : ∀ t, Q × (Fin t → Q) → FinDist Act) (t : ℕ) (p : S × (Fin t → Q)) : FinDist S :=
  mixActionDist (K p.1) (π t (q p.1, p.2))

/-- Macro step map for a stochastic history-dependent adaptive macro policy. -/
noncomputable def adaptiveStochMacroStep {Q Act : Type*} [Fintype Q] [Fintype Act]
    (KBar : Q → Act → FinDist Q)
    (π : ∀ t, Q × (Fin t → Q) → FinDist Act) (t : ℕ) (p : Q × (Fin t → Q)) : FinDist Q :=
  mixActionDist (KBar p.1) (π t p)

/-- **Deterministic Adaptive History-Dependent Trajectory Bound (`epsQuotientAdaptiveHistoryTvBound`):**
under `IsEpsApproxQuotient q K KBar ε`, the full joint trajectory distribution on
`Q × (Fin T → Q)` induced by any deterministic history-dependent macro policy
`π : ∀ t, Q × (Fin t → Q) → Act` satisfies `tvDist ≤ (T : ℝ) * ε`. -/
theorem epsQuotientAdaptiveHistoryTvBound {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q) {ε : ℝ}
    (hEps : IsEpsApproxQuotient q K KBar ε)
    (π : ∀ t, Q × (Fin t → Q) → Act) (p₀ : FinDist S) (T : ℕ) :
    tvDist
      (pushMap (qHist q T)
        (rolloutAdaptiveHistKernel q (adaptiveDetMicroStep q K π) T p₀))
      (rolloutAdaptiveHistKernel id (adaptiveDetMacroStep KBar π) T (pushMap q p₀)) ≤
        (T : ℝ) * ε :=
  epsqAdaptiveHistTvBound q (adaptiveDetMicroStep q K π) (adaptiveDetMacroStep KBar π)
    (fun t s h => hEps s (π t (q s, h))) p₀ T

/-- **Stochastic Adaptive History-Dependent Trajectory Bound (`epsQuotientStochAdaptiveHistoryTvBound`):**
under `IsEpsApproxQuotient q K KBar ε`, the full joint trajectory distribution on
`Q × (Fin T → Q)` induced by any stochastic history-dependent macro policy
`π : ∀ t, Q × (Fin t → Q) → FinDist Act` satisfies `tvDist ≤ (T : ℝ) * ε`. -/
theorem epsQuotientStochAdaptiveHistoryTvBound {S Q Act : Type*}
    [Fintype S] [Fintype Q] [Fintype Act]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q) {ε : ℝ}
    (hEps : IsEpsApproxQuotient q K KBar ε)
    (π : ∀ t, Q × (Fin t → Q) → FinDist Act) (p₀ : FinDist S) (T : ℕ) :
    tvDist
      (pushMap (qHist q T)
        (rolloutAdaptiveHistKernel q (adaptiveStochMicroStep q K π) T p₀))
      (rolloutAdaptiveHistKernel id (adaptiveStochMacroStep KBar π) T (pushMap q p₀)) ≤
        (T : ℝ) * ε := by
  refine epsqAdaptiveHistTvBound q (adaptiveStochMicroStep q K π)
    (adaptiveStochMacroStep KBar π) (fun t s h => ?_) p₀ T
  dsimp only [adaptiveStochMicroStep, adaptiveStochMacroStep]
  rw [pushMapMixActionDist]
  exact tvDistMixActionDistLe (fun a => pushMap q (K s a)) (fun a => KBar (q s) a)
    (fun a => hEps s a) (π t (q s, h))

/-- Marginalizing out the observation history from `qHist q T` yields `pushMap q` on the
terminal micro-state marginal. -/
theorem terminalPushMapEqMarginalFst {S Q : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (T : ℕ) (μ : FinDist (S × (Fin T → Q))) :
    pushMap q (pushMap Prod.fst μ) = pushMap Prod.fst (pushMap (qHist q T) μ) := by
  rw [← pushMapComp, ← pushMapComp]
  rfl

/-- **Terminal Macro-State Corollary for Deterministic Adaptive Policies (`epsQuotientAdaptiveTerminalTvBound`):**
projecting the terminal micro state via `q ∘ Prod.fst` stays within `(T : ℝ) * ε` of the macro
terminal marginal. -/
theorem epsQuotientAdaptiveTerminalTvBound {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q) {ε : ℝ}
    (hEps : IsEpsApproxQuotient q K KBar ε)
    (π : ∀ t, Q × (Fin t → Q) → Act) (p₀ : FinDist S) (T : ℕ) :
    tvDist
      (pushMap q (pushMap Prod.fst
        (rolloutAdaptiveHistKernel q (adaptiveDetMicroStep q K π) T p₀)))
      (pushMap Prod.fst
        (rolloutAdaptiveHistKernel id (adaptiveDetMacroStep KBar π) T (pushMap q p₀))) ≤
        (T : ℝ) * ε := by
  rw [terminalPushMapEqMarginalFst]
  exact (tvDistPushMapLe Prod.fst _ _).trans
    (epsQuotientAdaptiveHistoryTvBound q K KBar hEps π p₀ T)

/-- **Terminal Macro-State Corollary for Stochastic Adaptive Policies (`epsQuotientStochAdaptiveTerminalTvBound`):**
projecting the terminal micro state via `q ∘ Prod.fst` stays within `(T : ℝ) * ε` of the macro
terminal marginal. -/
theorem epsQuotientStochAdaptiveTerminalTvBound {S Q Act : Type*}
    [Fintype S] [Fintype Q] [Fintype Act]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q) {ε : ℝ}
    (hEps : IsEpsApproxQuotient q K KBar ε)
    (π : ∀ t, Q × (Fin t → Q) → FinDist Act) (p₀ : FinDist S) (T : ℕ) :
    tvDist
      (pushMap q (pushMap Prod.fst
        (rolloutAdaptiveHistKernel q (adaptiveStochMicroStep q K π) T p₀)))
      (pushMap Prod.fst
        (rolloutAdaptiveHistKernel id (adaptiveStochMacroStep KBar π) T (pushMap q p₀))) ≤
        (T : ℝ) * ε := by
  rw [terminalPushMapEqMarginalFst]
  exact (tvDistPushMapLe Prod.fst _ _).trans
    (epsQuotientStochAdaptiveHistoryTvBound q K KBar hEps π p₀ T)

/-! ## 4. Sharp Counterexample: Micro-Peeking Adaptive Policy Breaks `ε = 0` Bound -/

/-- Counterexample micro kernel on `S = Bool × Bool` moving the macro coordinate to action `a`
while preserving the hidden micro fiber `p.2`. -/
noncomputable def counterMicroKernel : (Bool × Bool) → Bool → FinDist (Bool × Bool) :=
  fun p a => diracDist (a, p.2)

/-- Counterexample macro kernel on `Q = Bool` moving directly to action `a`. -/
noncomputable def counterMacroKernel : Bool → Bool → FinDist Bool :=
  fun _ a => diracDist a

/-- Micro-peeking adaptive policy `π(z, h) = h` reading the hidden fiber coordinate. -/
def counterMicroPolicy : Bool × Bool → Bool :=
  Prod.snd

/-- Uniform fiber mix `1/2 δ_(false, false) + 1/2 δ_(false, true)` over macro fiber `false`. -/
noncomputable def counterFiberMix : FinDist (Bool × Bool) where
  w p := if !p.1 then (1 / 2 : ℝ) else 0
  nonneg p := by split_ifs <;> norm_num
  sumEqOne := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

/-- **Sharp Counterexample (`microAdaptivePolicyBreaksMacroBound`):**
on `S = Bool × Bool`, `Q = Bool` (`q = Prod.fst`), `Act = Bool`:
1. `IsEpsApproxQuotient Prod.fst counterMicroKernel counterMacroKernel 0` holds (`ε = 0` exact
   quotient for every action `a : Bool`).
2. Under the micro-peeking policy `counterMicroPolicy (z, h) = h`, starting from the uniform fiber
   mix `counterFiberMix`, the 1-step pushed micro law is `fairBool` whereas every deterministic
   macro policy `piMacro : Bool → Bool` lands at `diracDist (piMacro false)`, yielding exact
   `tvDist = 1 / 2 > 1 * 0`.
3. On point masses in the `false` fiber: `counterMicroPolicy` separates `(false, false)` and
   `(false, true)` by `tvDist = 1`; against the macro policy `fun _ => false`, point mass
   `(false, true)` gives `tvDist = 1`; and for every macro policy `piMacro : Bool → Bool`, at least
   one of `(false, false)` or `(false, true)` gives `tvDist = 1`. -/
theorem microAdaptivePolicyBreaksMacroBound :
    IsEpsApproxQuotient (Prod.fst : Bool × Bool → Bool)
      counterMicroKernel counterMacroKernel 0 ∧
    (∀ piMacro : Bool → Bool,
      tvDist
        (pushMap Prod.fst
          (pushKernel (fun p => counterMicroKernel p (counterMicroPolicy p)) counterFiberMix))
        (pushKernel (fun z => counterMacroKernel z (piMacro z))
          (pushMap Prod.fst counterFiberMix)) = 1 / 2) ∧
    tvDist
      (pushMap Prod.fst
        (pushKernel (fun p => counterMicroKernel p (counterMicroPolicy p))
          (diracDist (false, false))))
      (pushMap Prod.fst
        (pushKernel (fun p => counterMicroKernel p (counterMicroPolicy p))
          (diracDist (false, true)))) = 1 ∧
    tvDist
      (pushMap Prod.fst
        (pushKernel (fun p => counterMicroKernel p (counterMicroPolicy p))
          (diracDist (false, true))))
      (pushKernel (fun z => counterMacroKernel z false)
        (pushMap Prod.fst (diracDist (false, true)))) = 1 ∧
    (∀ piMacro : Bool → Bool, ∃ h : Bool,
      tvDist
        (pushMap Prod.fst
          (pushKernel (fun p => counterMicroKernel p (counterMicroPolicy p))
            (diracDist (false, h))))
        (pushKernel (fun z => counterMacroKernel z (piMacro z))
          (pushMap Prod.fst (diracDist (false, h)))) = 1) := by
  have hEpsZero : IsEpsApproxQuotient (Prod.fst : Bool × Bool → Bool)
      counterMicroKernel counterMacroKernel 0 := by
    intro p a
    dsimp only [counterMicroKernel, counterMacroKernel]
    rw [pushMapDirac, tvDistSelf]
  have hMixMicro :
      pushMap Prod.fst
        (pushKernel (fun p => counterMicroKernel p (counterMicroPolicy p)) counterFiberMix) =
        fairBool := by
    refine FinDist.ext fun b => ?_
    cases b <;>
      norm_num [pushMap, pushKernel, counterMicroKernel, counterMicroPolicy, counterFiberMix,
        diracDist, fairBool, Fintype.sum_prod_type, Fintype.sum_bool]
  have hMixProj : pushMap (Prod.fst : Bool × Bool → Bool) counterFiberMix = diracDist false := by
    refine FinDist.ext fun b => ?_
    cases b <;>
      norm_num [pushMap, counterFiberMix, diracDist, Fintype.sum_prod_type, Fintype.sum_bool]
  have hMacroStep : ∀ (piMacro : Bool → Bool) (z : Bool),
      pushKernel (fun w => counterMacroKernel w (piMacro w)) (diracDist z) =
        diracDist (piMacro z) := by
    intro piMacro z
    refine FinDist.ext fun b => ?_
    dsimp only [pushKernel, counterMacroKernel, diracDist]
    rw [Finset.sum_eq_single z (fun w _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ z) h)]
    simp
  have hPointMicro : ∀ h : Bool,
      pushMap Prod.fst
        (pushKernel (fun p => counterMicroKernel p (counterMicroPolicy p))
          (diracDist (false, h))) =
        diracDist h := by
    intro h
    have hK : pushKernel (fun p => counterMicroKernel p (counterMicroPolicy p))
        (diracDist (false, h)) = diracDist (h, h) := by
      refine FinDist.ext fun q => ?_
      dsimp only [pushKernel, counterMicroKernel, counterMicroPolicy, diracDist]
      rw [Finset.sum_eq_single (false, h) (fun p _ hne => by simp [hne])
        (fun hMem => absurd (Finset.mem_univ (false, h)) hMem)]
      simp
    rw [hK, pushMapDirac]
  have hTvFairDirac : ∀ b : Bool, tvDist fairBool (diracDist b) = 1 / 2 := by
    intro b
    cases b <;> norm_num [tvDist, fairBool, diracDist, Fintype.sum_bool]
  have hTvDiracDiff : ∀ b : Bool, tvDist (diracDist b) (diracDist (!b)) = 1 := by
    intro b
    cases b <;> norm_num [tvDist, diracDist, Fintype.sum_bool]
  refine ⟨hEpsZero, ?_, ?_, ?_, ?_⟩
  · intro piMacro
    rw [hMixMicro, hMixProj, hMacroStep piMacro false, hTvFairDirac]
  · rw [hPointMicro false, hPointMicro true]
    exact hTvDiracDiff false
  · rw [hPointMicro true, pushMapDirac, hMacroStep (fun _ => false) false]
    simpa using hTvDiracDiff true
  · intro piMacro
    refine ⟨!(piMacro false), ?_⟩
    rw [hPointMicro (!(piMacro false)), pushMapDirac, hMacroStep piMacro false]
    cases piMacro false <;> norm_num [tvDist, diracDist, Fintype.sum_bool]

/-! ## 5. Computable `F5` Rational Bridge -/

/-- Computable `F5` checker for rational `ε`-approximate stochastic quotients. -/
def checkRatEpsQuotient {S Q Act : Type*} [Fintype S] [Fintype Q] [Fintype Act] [DecidableEq Q]
    (q : S → Q) (K : S → Act → RatFinDist S) (KBar : Q → Act → RatFinDist Q) (ε : ℚ) : Bool :=
  decide (∀ s : S, ∀ a : Act, ratTvDist (ratPushMap q (K s a)) (KBar (q s) a) ≤ ε)

/-- **`F5` `ε`-Quotient Checker Soundness (`ratEpsQuotientCheckSound`, P3 construction):**
when `checkRatEpsQuotient` returns `true`, the embedded real kernels satisfy
`QuantitativeLift.IsEpsApproxQuotient` and therefore obey the `T`-step rollout TV bound `T * ε`. -/
@[pillar P3 construction]
theorem ratEpsQuotientCheckSound {S Q Act : Type*} [Fintype S] [Fintype Q] [Fintype Act]
    [DecidableEq Q]
    (q : S → Q) (K : S → Act → RatFinDist S) (KBar : Q → Act → RatFinDist Q) (ε : ℚ)
    (hOk : checkRatEpsQuotient q K KBar ε = true) :
    IsEpsApproxQuotient q (fun s a => ratToRealDist (K s a))
      (fun z a => ratToRealDist (KBar z a)) (ε : ℝ) ∧
    ∀ (a : Act) (p₀ : RatFinDist S) (T : ℕ),
      tvDist (pushMap q (iterKernel (fun s => ratToRealDist (K s a)) T (ratToRealDist p₀)))
        (iterKernel (fun z => ratToRealDist (KBar z a)) T (pushMap q (ratToRealDist p₀))) ≤
        (T : ℝ) * (ε : ℝ) := by
  unfold checkRatEpsQuotient at hOk
  have hRat : ∀ s a, ratTvDist (ratPushMap q (K s a)) (KBar (q s) a) ≤ ε :=
    decide_eq_true_iff.mp hOk
  have hEps : IsEpsApproxQuotient q (fun s a => ratToRealDist (K s a))
      (fun z a => ratToRealDist (KBar z a)) (ε : ℝ) := by
    intro s a
    rw [← ratPushMapSound q (K s a), ← ratTvDistSound]
    exact Rat.cast_le.mpr (hRat s a)
  exact ⟨hEps, fun a p₀ T => epsQuotientTStepTvBound q _ _ hEps a (ratToRealDist p₀) T⟩

/-- **`F5` Adaptive Quotient Checker Soundness (`ratEpsQuotientAdaptiveCheckSound`):**
whenever the computable rational checker `checkRatEpsQuotient q K KBar eps` returns `true`, the
embedded real kernels satisfy `IsEpsApproxQuotient` at `(eps : ℝ)` and therefore obey the
`(T : ℝ) * (eps : ℝ)` rollout TV bound for:
1. open-loop time-varying action sequences (`rolloutActionSeq`),
2. deterministic Markov feedback policies (`markovMicroKernel` / `markovMacroKernel`),
3. stochastic Markov feedback policies (`stochMarkovMicroKernel` / `stochMarkovMacroKernel`),
4. deterministic history-dependent adaptive macro policies (full joint trajectory & terminal state),
5. stochastic history-dependent adaptive macro policies (full joint trajectory & terminal state). -/
theorem ratEpsQuotientAdaptiveCheckSound {S Q Act : Type*}
    [Fintype S] [Fintype Q] [Fintype Act] [DecidableEq Q]
    (q : S → Q) (K : S → Act → RatFinDist S) (KBar : Q → Act → RatFinDist Q) (eps : ℚ)
    (hOk : checkRatEpsQuotient q K KBar eps = true) :
    IsEpsApproxQuotient q (fun s a => ratToRealDist (K s a))
      (fun z a => ratToRealDist (KBar z a)) (eps : ℝ) ∧
    (∀ (as : List Act) (p₀ : RatFinDist S),
      tvDist
        (pushMap q (rolloutActionSeq (fun s a => ratToRealDist (K s a)) as (ratToRealDist p₀)))
        (rolloutActionSeq (fun z a => ratToRealDist (KBar z a)) as
          (pushMap q (ratToRealDist p₀))) ≤
        (as.length : ℝ) * (eps : ℝ)) ∧
    (∀ (π : ℕ → Q → Act) (p₀ : RatFinDist S) (T : ℕ),
      tvDist
        (pushMap q
          (rolloutTimeSeq (markovMicroKernel q (fun s a => ratToRealDist (K s a)) π)
            T (ratToRealDist p₀)))
        (rolloutTimeSeq (markovMacroKernel (fun z a => ratToRealDist (KBar z a)) π)
          T (pushMap q (ratToRealDist p₀))) ≤
        (T : ℝ) * (eps : ℝ)) ∧
    (∀ (π : ℕ → Q → FinDist Act) (p₀ : RatFinDist S) (T : ℕ),
      tvDist
        (pushMap q
          (rolloutTimeSeq (stochMarkovMicroKernel q (fun s a => ratToRealDist (K s a)) π)
            T (ratToRealDist p₀)))
        (rolloutTimeSeq (stochMarkovMacroKernel (fun z a => ratToRealDist (KBar z a)) π)
          T (pushMap q (ratToRealDist p₀))) ≤
        (T : ℝ) * (eps : ℝ)) ∧
    (∀ (π : ∀ t, Q × (Fin t → Q) → Act) (p₀ : RatFinDist S) (T : ℕ),
      tvDist
        (pushMap (qHist q T)
          (rolloutAdaptiveHistKernel q
            (adaptiveDetMicroStep q (fun s a => ratToRealDist (K s a)) π)
            T (ratToRealDist p₀)))
        (rolloutAdaptiveHistKernel id
          (adaptiveDetMacroStep (fun z a => ratToRealDist (KBar z a)) π)
          T (pushMap q (ratToRealDist p₀))) ≤
        (T : ℝ) * (eps : ℝ) ∧
      tvDist
        (pushMap q (pushMap Prod.fst
          (rolloutAdaptiveHistKernel q
            (adaptiveDetMicroStep q (fun s a => ratToRealDist (K s a)) π)
            T (ratToRealDist p₀))))
        (pushMap Prod.fst
          (rolloutAdaptiveHistKernel id
            (adaptiveDetMacroStep (fun z a => ratToRealDist (KBar z a)) π)
            T (pushMap q (ratToRealDist p₀)))) ≤
        (T : ℝ) * (eps : ℝ)) ∧
    (∀ (π : ∀ t, Q × (Fin t → Q) → FinDist Act) (p₀ : RatFinDist S) (T : ℕ),
      tvDist
        (pushMap (qHist q T)
          (rolloutAdaptiveHistKernel q
            (adaptiveStochMicroStep q (fun s a => ratToRealDist (K s a)) π)
            T (ratToRealDist p₀)))
        (rolloutAdaptiveHistKernel id
          (adaptiveStochMacroStep (fun z a => ratToRealDist (KBar z a)) π)
          T (pushMap q (ratToRealDist p₀))) ≤
        (T : ℝ) * (eps : ℝ) ∧
      tvDist
        (pushMap q (pushMap Prod.fst
          (rolloutAdaptiveHistKernel q
            (adaptiveStochMicroStep q (fun s a => ratToRealDist (K s a)) π)
            T (ratToRealDist p₀))))
        (pushMap Prod.fst
          (rolloutAdaptiveHistKernel id
            (adaptiveStochMacroStep (fun z a => ratToRealDist (KBar z a)) π)
            T (pushMap q (ratToRealDist p₀)))) ≤
        (T : ℝ) * (eps : ℝ)) := by
  have hEps := (ratEpsQuotientCheckSound q K KBar eps hOk).1
  refine ⟨hEps, ?_, ?_, ?_, ?_, ?_⟩
  · intro as p₀
    exact epsQuotientActionSeqTvBound q _ _ hEps as (ratToRealDist p₀)
  · intro π p₀ T
    exact epsQuotientMarkovPolicyTvBound q _ _ hEps π (ratToRealDist p₀) T
  · intro π p₀ T
    exact epsQuotientStochMarkovPolicyTvBound q _ _ hEps π (ratToRealDist p₀) T
  · intro π p₀ T
    exact ⟨epsQuotientAdaptiveHistoryTvBound q _ _ hEps π (ratToRealDist p₀) T,
      epsQuotientAdaptiveTerminalTvBound q _ _ hEps π (ratToRealDist p₀) T⟩
  · intro π p₀ T
    exact ⟨epsQuotientStochAdaptiveHistoryTvBound q _ _ hEps π (ratToRealDist p₀) T,
      epsQuotientStochAdaptiveTerminalTvBound q _ _ hEps π (ratToRealDist p₀) T⟩

end Dao.Analysis.Quotients.AdaptiveQuotientRollout
