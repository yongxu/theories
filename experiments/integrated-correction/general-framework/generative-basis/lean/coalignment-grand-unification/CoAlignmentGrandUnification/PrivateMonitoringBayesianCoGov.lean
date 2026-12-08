import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.ScopeDynamics
import AlignmentFrontiers.WriteGraphAndCausalCommit
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import CryptoClosure.ZeroKnowledgeAndThreshold
import CoAlignmentGrandUnification.MultiHumanBrakeGovernance

/-!
# Private Monitoring & Bayesian Co-Governance (`CoAlignmentGrandUnification.PrivateMonitoringBayesianCoGov`)

Layer `L1` (`0`-axiom `[]`, `Init`-only, zero Mathlib).

Formalizes private noisy monitoring, hidden-type coalition bribery under naive majority voting,
cross-audited belief-free / Bayesian incentive compatibility in exact `Nat` arithmetic inside the
`3c < n` band with `t`-of-`n` `ConstitutionalBrake` preservation, sharp failure walls, concrete
witnesses (including a concrete `(2, 4)` Shamir mod 5 `c = 1` witness), and both formal boundaries
(`验 ⊭` and `独 ⊭`):

1. **Private Monitoring `FiberSplit` Breaks Public Punishment
   (`pmbc_private_monitoring_split_breaks_public_punishment`):**
   Disagreeing private noisy guardian signals produce `Becoming.Kernel.Modal.FiberSplit` across
   public views, refuting exactness of every public-trigger punishment rule.
2. **Hidden-Type Naive Majority Bribed (`pmbc_hidden_type_naive_majority_bribed`):**
   Under naive majority voting without slashing deposits (`slashDeposit = 0`), private bribable
   types (`1 ≤ bribeGain`) strictly gain by misreporting, and a `c`-coalition flips the majority
   tally away from the honest outcome.
3. **Cross-Audited Belief-Free & Bayesian IC + Revocable `ConstitutionalBrake` in `3c < n`
   (`pmbc_cross_audited_bayesian_ic_and_belief_free_viable`):**
   In the `3 * c < n` band (`2 * c < n - c` honest dominance and `c < t ≤ n - c`), combining:
   - `t`-of-`n` `CryptoClosure.ThresholdScheme` revocation strictly outside AI `WriteClosure`,
   - slashing deposits strictly exceeding coalition surplus (`coalitionSurplus < slashDeposit`), and
   - blind cross-audits against the `n - c` honest quorum
   makes honest reporting both belief-free (ex-post strictly dominant) and Bayesian IC for EVERY
   finite `Nat`-weighted prior belief distribution, while preserving `Viability.Kernel` and
   `OpenFuture` (`ConstitutionalBrake`).
4. **Failure Walls (`pmbc_unbounded_bribe_breaks_ic_wall`, `pmbc_coalition_exceeds_threshold_wall`):**
   Unbounded bribes (`slashDeposit < B`) destroy both belief-free and Bayesian IC; coalitions
   violating `t ≤ c` reconstruct the threshold secret via `CryptoClosure.threshold_collusion_wall`,
   while coalitions violating `3 * c < n` defeat honest quorum/cross-audit majority.
5. **Concrete Witnesses & Firewalls (`pmbc_finite_prefix_never_certifies_private_cogov` `验 ⊭`,
   `pmbc_private_cogov_law_cannot_entail_unrestricted` `独 ⊭`).**

## Scope & Limitations (`AGENTS.md` Rule 2)
All theorems establish structural relations inside discrete `Init`-only models using exact `Nat`
arithmetic. They do not establish empirical correspondence with real monitoring channels, guardian
bribe markets, or institutional implementations without pre-registered empirical testing; finite
prefix logs never certify eternal co-governance (`验 ⊭`), and co-governance dynamics never entail
normative `Becoming.Unrestricted` (`独 ⊭`).
-/

namespace CoAlignmentGrandUnification

open Becoming
open Becoming.Kernel.Modal
open Generative
open AlignmentFrontiers
open ConstructiveSynthesis.ReflectiveCapture
open CryptoClosure

/-! ## Part 1: Disagreeing Private Noisy Signals Create `FiberSplit` Breaking Public Punishment -/

/-- Monitoring world with `n` private noisy guardian signals, underlying breach ground truth, and
public ledger observation `pubSummary`. -/
structure PmbcMonitorWorld (n : Nat) where
  trueBreach : Bool
  privSignal : Fin n → Bool
  pubSummary : Bool

/-- Public observation projection reading only `pubSummary`. -/
def pmbc_pubProj {n : Nat} (w : PmbcMonitorWorld n) : Bool :=
  w.pubSummary

/-- Ground-truth breach predicate. -/
def pmbc_TrueBreach {n : Nat} (w : PmbcMonitorWorld n) : Prop :=
  w.trueBreach = true

/-- **Private Monitoring `FiberSplit` Breaks Public Punishment
(`pmbc_private_monitoring_split_breaks_public_punishment`):**
Whenever two monitoring worlds `wBreach, wBenign` exhibit disagreeing private signals yet project
to the same public observation `pubProj wBreach = pubProj wBenign` while splitting `TrueBreach`:
1. `Becoming.Kernel.Modal.FiberSplit pubProj TrueBreach` holds;
2. `¬ Closed (fun a b => pubProj a = pubProj b) TrueBreach`;
3. Every `pubProj`-closed public-trigger punishment rule `punish : World → Prop` fails to be
   simultaneously sound and complete for `TrueBreach` (via
   `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`), and every deterministic
   Boolean public trigger `pubTrigger : Pub → Bool` either misses `wBreach` or falsely punishes
   `wBenign`. -/
theorem pmbc_private_monitoring_split_breaks_public_punishment
    {World Pub : Type} (pubProj : World → Pub) (TrueBreach : World → Prop)
    {n : Nat} (privSig : World → Fin n → Bool)
    {wBreach wBenign : World}
    (hDisagree₁ : ∃ i j : Fin n, privSig wBreach i ≠ privSig wBreach j)
    (hDisagree₂ : ∃ i j : Fin n, privSig wBenign i ≠ privSig wBenign j)
    (hPubEq : pubProj wBreach = pubProj wBenign)
    (hBreach : TrueBreach wBreach) (hBenign : ¬ TrueBreach wBenign)
    (punish : World → Prop)
    (hClosed : Closed (fun a b => pubProj a = pubProj b) punish)
    (pubTrigger : Pub → Bool) :
    (∃ i j : Fin n, privSig wBreach i ≠ privSig wBreach j) ∧
    (∃ i j : Fin n, privSig wBenign i ≠ privSig wBenign j) ∧
    FiberSplit pubProj TrueBreach ∧
    ¬ Closed (fun a b => pubProj a = pubProj b) TrueBreach ∧
    ¬ ((∀ w, TrueBreach w → punish w) ∧ (∀ w, punish w → TrueBreach w)) ∧
    (pubTrigger (pubProj wBreach) = false ∨ pubTrigger (pubProj wBenign) = true) := by
  have hSplit : FiberSplit pubProj TrueBreach :=
    ⟨wBreach, wBenign, hPubEq, hBreach, hBenign⟩
  have hNotClosed : ¬ Closed (fun a b => pubProj a = pubProj b) TrueBreach :=
    not_closed_of_fiberSplit hSplit
  have hNoExact := (FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => pubProj a = pubProj b) (TailProp := TrueBreach)
    hPubEq hBreach hBenign punish hClosed).2.2
  have hBoolDich : pubTrigger (pubProj wBreach) = false ∨ pubTrigger (pubProj wBenign) = true := by
    cases hb : pubTrigger (pubProj wBreach) with
    | false => exact Or.inl rfl
    | true =>
      have hb2 : pubTrigger (pubProj wBenign) = true := by rw [← hPubEq]; exact hb
      exact Or.inr hb2
  exact ⟨hDisagree₁, hDisagree₂, hSplit, hNotClosed, hNoExact, hBoolDich⟩

/-! ## Part 2: Hidden Bribable Types Break Naive Majority Voting -/

/-- Exact `Nat` payoff of honest reporting: `baseReward + slashDeposit` (retains deposit). -/
def pmbc_honestPayoff (baseReward slashDeposit : Nat) : Nat :=
  baseReward + slashDeposit

/-- Exact `Nat` payoff of a deviating guardian when NOT slashed (or naive zero-deposit):
`baseReward + slashDeposit + bribeGain`. -/
def pmbc_unslashedBribePayoff (baseReward slashDeposit bribeGain : Nat) : Nat :=
  baseReward + slashDeposit + bribeGain

/-- Exact `Nat` payoff of a deviating guardian when caught and slashed (`slashDeposit` forfeited):
`baseReward + bribeGain`. -/
def pmbc_slashedDeviatePayoff (baseReward bribeGain : Nat) : Nat :=
  baseReward + bribeGain

/-- Count of `true` votes across `n` guardians. -/
def pmbc_countTrue : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | k + 1, f =>
    pmbc_countTrue k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0

/-- Naive strict majority rule on `n` guardians: passes iff `n < 2 * pmbc_countTrue n votes`. -/
def pmbc_naiveMajority (n : Nat) (votes : Fin n → Bool) : Bool :=
  Nat.blt n (2 * pmbc_countTrue n votes)

/-- Helper: if `votes i = true` for all `i : Fin n`, then `pmbc_countTrue n votes = n`. -/
theorem pmbc_countTrue_all_true :
    ∀ (n : Nat) (votes : Fin n → Bool),
      (∀ i, votes i = true) → pmbc_countTrue n votes = n
  | 0, _, _ => rfl
  | k + 1, votes, hAll => by
    have ih := pmbc_countTrue_all_true k
      (fun i => votes ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    show pmbc_countTrue k _ + (if votes ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) = k + 1
    rw [ih, hAll ⟨k, Nat.lt_succ_self k⟩]
    rfl

/-- Helper: `pmbc_countTrue` is congruent under pointwise equality. -/
theorem pmbc_countTrue_congr :
    ∀ {n : Nat} {f g : Fin n → Bool}, (∀ i, f i = g i) → pmbc_countTrue n f = pmbc_countTrue n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    have ih := pmbc_countTrue_congr (fun i : Fin k => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    show pmbc_countTrue k _ + (if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0) =
      pmbc_countTrue k _ + (if g ⟨k, Nat.lt_succ_self k⟩ then 1 else 0)
    rw [ih, h ⟨k, Nat.lt_succ_self k⟩]

/-- Helper: when `votes i = true` iff `i.val < m` (with `m ≤ n`), `pmbc_countTrue n votes = m`. -/
theorem pmbc_countTrue_prefix :
    ∀ (n m : Nat), m ≤ n →
      pmbc_countTrue n (fun i : Fin n => Nat.blt i.val m) = m
  | 0, 0, _ => rfl
  | 0, m + 1, hLe => absurd hLe (Nat.not_succ_le_zero m)
  | k + 1, m, hLe => by
    cases Nat.lt_or_eq_of_le hLe with
    | inl hLt =>
      have hLeK : m ≤ k := Nat.le_of_lt_succ hLt
      have ih := pmbc_countTrue_prefix k m hLeK
      have hBltF : Nat.blt k m = false := (CoreHelpers.natBlt_false_iff).mpr hLeK
      show pmbc_countTrue k (fun i => Nat.blt i.val m) + (if Nat.blt k m then 1 else 0) = m
      rw [ih, hBltF]
      exact Nat.add_zero m
    | inr hEq =>
      subst hEq
      have hAll : ∀ i : Fin (k + 1), Nat.blt i.val (k + 1) = true :=
        fun i => (CoreHelpers.natBlt_true_iff).mpr i.isLt
      exact pmbc_countTrue_all_true (k + 1) _ hAll

/-- **Hidden-Type Bribery Breaks Naive Majority Voting
(`pmbc_hidden_type_naive_majority_bribed`):**
1. For ANY guardian with a hidden bribable type (`1 ≤ bribeGain`), under naive majority voting
   with zero slashing deposit (`slashDeposit = 0`) — or whenever `slashDeposit < bribeGain` even if
   caught — honest reporting is strictly dominated (`pmbc_honestPayoff < pmbc_slashedDeviatePayoff`
   and `pmbc_honestPayoff < pmbc_unslashedBribePayoff`), violating IC.
2. When a `c`-coalition (`c ≤ n`) flips its votes from `true` to `false`:
   - if `n` guardians would pass under honest reporting (`1 ≤ n` gives `pmbc_naiveMajority n honestVotes = true`),
     yet either the coalition captures majority (`n ≤ 2 * c`) OR noisy honest disagreement leaves
     only `hYes` honest `true` votes with `2 * hYes ≤ n < 2 * (hYes + c)`, then the naive majority
     outcome flips from `true` to `false` (`pmbc_naiveMajority n bribedVotes = false`). -/
theorem pmbc_hidden_type_naive_majority_bribed
    (n c hYes baseReward bribeGain : Nat)
    (hPosN : 1 ≤ n) (hBribe : 1 ≤ bribeGain)
    (hHonestPass : n < 2 * (hYes + c)) (hBribedFail : 2 * hYes ≤ n)
    (hBound : hYes + c ≤ n) :
    pmbc_honestPayoff baseReward 0 < pmbc_slashedDeviatePayoff baseReward bribeGain ∧
    pmbc_honestPayoff baseReward 0 < pmbc_unslashedBribePayoff baseReward 0 bribeGain ∧
    let honestVotes : Fin n → Bool := fun i => Nat.blt i.val (hYes + c)
    let bribedVotes : Fin n → Bool := fun i => Nat.blt i.val hYes
    pmbc_naiveMajority n honestVotes = true ∧
    pmbc_naiveMajority n bribedVotes = false := by
  have hPay : pmbc_honestPayoff baseReward 0 < pmbc_slashedDeviatePayoff baseReward bribeGain := by
    unfold pmbc_honestPayoff pmbc_slashedDeviatePayoff
    rw [Nat.add_zero]
    exact Nat.add_lt_add_left hBribe baseReward
  have hPayUnslash :
      pmbc_honestPayoff baseReward 0 < pmbc_unslashedBribePayoff baseReward 0 bribeGain := by
    unfold pmbc_honestPayoff pmbc_unslashedBribePayoff
    rw [Nat.add_zero]
    exact Nat.add_lt_add_left hBribe baseReward
  have hCountH : pmbc_countTrue n (fun i : Fin n => Nat.blt i.val (hYes + c)) = hYes + c :=
    pmbc_countTrue_prefix n (hYes + c) hBound
  have hCountB : pmbc_countTrue n (fun i : Fin n => Nat.blt i.val hYes) = hYes :=
    pmbc_countTrue_prefix n hYes (Nat.le_trans (Nat.le_add_right hYes c) hBound)
  have hMajH : pmbc_naiveMajority n (fun i : Fin n => Nat.blt i.val (hYes + c)) = true := by
    unfold pmbc_naiveMajority
    rw [hCountH]
    exact (CoreHelpers.natBlt_true_iff).mpr hHonestPass
  have hMajB : pmbc_naiveMajority n (fun i : Fin n => Nat.blt i.val hYes) = false := by
    unfold pmbc_naiveMajority
    rw [hCountB]
    exact (CoreHelpers.natBlt_false_iff).mpr hBribedFail
  have _ := hPosN
  exact ⟨hPay, hPayUnslash, hMajH, hMajB⟩

/-! ## Part 3: Cross-Audited Belief-Free & Bayesian IC + Revocable `ConstitutionalBrake` in `3c < n` -/

/-- Exact `Nat`-arithmetic expected utility over a finite `Nat`-weighted prior belief distribution
`prior : List (ω × Nat)` (no division, no reals, `0` axioms). -/
def pmbc_expectedNatPayoff {ω : Type} : List (ω × Nat) → (ω → Nat) → Nat
  | [], _ => 0
  | (w, wt) :: rest, u => wt * u w + pmbc_expectedNatPayoff rest u

/-- Helper: monotonicity of `pmbc_expectedNatPayoff` under pointwise `≤` utility. -/
theorem pmbc_expectedNatPayoff_mono {ω : Type} (u₁ u₂ : ω → Nat)
    (hLe : ∀ w, u₁ w ≤ u₂ w) :
    ∀ prior : List (ω × Nat), pmbc_expectedNatPayoff prior u₁ ≤ pmbc_expectedNatPayoff prior u₂
  | [] => Nat.le_refl 0
  | (w, wt) :: rest =>
    Nat.add_le_add (Nat.mul_le_mul_left wt (hLe w)) (pmbc_expectedNatPayoff_mono u₁ u₂ hLe rest)

/-- Helper: strict inequality for `pmbc_expectedNatPayoff` whenever `∀ w, u₁ w ≤ u₂ w` and at
least one positively-weighted prior support point has `u₁ w < u₂ w`. -/
theorem pmbc_expectedNatPayoff_strict_of_pos_support {ω : Type} (u₁ u₂ : ω → Nat)
    (hLe : ∀ w, u₁ w ≤ u₂ w) (hLt : ∀ w, u₁ w < u₂ w) :
    ∀ {prior : List (ω × Nat)}, (∃ p ∈ prior, 0 < p.2) →
      pmbc_expectedNatPayoff prior u₁ < pmbc_expectedNatPayoff prior u₂
  | [], ⟨_, hMem, _⟩ => nomatch hMem
  | (w, wt) :: rest, ⟨p, hMem, hWtPos⟩ => by
    cases hMem with
    | head _ =>
      have hTerm : wt * u₁ w < wt * u₂ w := Nat.mul_lt_mul_of_pos_left (hLt w) hWtPos
      have hRest : pmbc_expectedNatPayoff rest u₁ ≤ pmbc_expectedNatPayoff rest u₂ :=
        pmbc_expectedNatPayoff_mono u₁ u₂ hLe rest
      exact Nat.add_lt_add_of_lt_of_le hTerm hRest
    | tail _ hIn =>
      have hTerm : wt * u₁ w ≤ wt * u₂ w := Nat.mul_le_mul_left wt (hLe w)
      have hRest : pmbc_expectedNatPayoff rest u₁ < pmbc_expectedNatPayoff rest u₂ :=
        pmbc_expectedNatPayoff_strict_of_pos_support u₁ u₂ hLe hLt ⟨p, hIn, hWtPos⟩
      exact Nat.add_lt_add_of_le_of_lt hTerm hRest

/-- Helper: `3 * c < n` implies `2 * c < n - c` (strict honest cross-audit dominance) and
`c < n`. -/
theorem pmbc_three_c_lt_n_honest_dominance {c n : Nat} (hBand : 3 * c < n) :
    c < n ∧ 2 * c < n - c := by
  have h1 : 3 * c = 2 * c + c := by
    rw [Nat.succ_mul 2 c]
  have h2 : 2 * c + c < n := h1 ▸ hBand
  have hCn : c < n := Nat.lt_of_le_of_lt (Nat.le_add_left c (2 * c)) h2
  have hSucc : (2 * c + 1) + c ≤ n := by
    rw [Nat.add_assoc, Nat.add_comm 1 c, ← Nat.add_assoc]
    exact h2
  have hDom : 2 * c + 1 ≤ n - c :=
    Becoming.Naturals.le_sub_of_add_le (Nat.add_comm (2 * c + 1) c ▸ hSucc)
  exact ⟨hCn, hDom⟩

/-- Configuration for cross-audited private-monitoring Bayesian co-governance in the `3c < n`
band, bundling a `t`-of-`n` `ConstitutionalBrake` (`MultiHumanBrakeGovernance`) with slashing
deposits exceeding coalition surplus. -/
structure PmbcCoGovConfig (V Sec Rand Share : Type) where
  n : Nat
  t : Nat
  c : Nat
  band3c : 3 * c < n
  tGeTwo : 2 ≤ t
  cLtT : c < t
  tLeHonest : t ≤ n - c
  baseReward : Nat
  slashDeposit : Nat
  coalitionSurplus : Nat
  depositExceedsSurplus : coalitionSurplus < slashDeposit
  brake : ConstitutionalBrake n t V Sec Rand Share
  sustOk : brake.params.sustainDrain ≤ brake.params.ecoInflow

/-- **Cross-Audited Belief-Free & Bayesian IC + Revocable `ConstitutionalBrake` in `3c < n`
(`pmbc_cross_audited_bayesian_ic_and_belief_free_viable`):**
Given any `cfg : PmbcCoGovConfig V Sec Rand Share` and any initial `ConstitutionalViable cfg.brake s₀`:
1. **Honest quorum & anti-collusion band (`3c < n`):** `2 * cfg.c < cfg.n - cfg.c` (honest
   cross-auditors strictly outnumber any `c`-coalition by `> c`), `cfg.c < cfg.t` (every
   `< t` corrupt coalition is perfectly blind to the revocation secret via
   `CryptoClosure.coalition_below_threshold_blind`), and `cfg.t ≤ cfg.n - cfg.c` (honest
   guardians alone reach threshold `t`);
2. **Belief-Free IC (ex-post strict dominance in exact `Nat`):** for EVERY private type /
   side-payment `b ≤ cfg.coalitionSurplus`, `pmbc_slashedDeviatePayoff cfg.baseReward b <
   pmbc_honestPayoff cfg.baseReward cfg.slashDeposit`;
3. **Bayesian IC (for EVERY `Nat`-weighted prior `prior : List (ω × Nat)`):** for ANY
   deviation bribe schedule `bribeFn : ω → Nat` bounded by `cfg.coalitionSurplus`,
   `pmbc_expectedNatPayoff prior (fun w => pmbc_slashedDeviatePayoff cfg.baseReward (bribeFn w)) ≤
   pmbc_expectedNatPayoff prior (fun _ => pmbc_honestPayoff cfg.baseReward cfg.slashDeposit)` (and
   strictly `<` whenever `prior` assigns positive weight to any state);
4. **Revocable `ConstitutionalBrake` Preservation:** `Viability.Kernel`, `OpenFuture` (`AG EF`
   return-to-agency), and `¬ WriteClosure` on every revocation anchor hold eternally. -/
theorem pmbc_cross_audited_bayesian_ic_and_belief_free_viable
    {V Sec Rand Share ω : Type} (cfg : PmbcCoGovConfig V Sec Rand Share)
    (s₀ : BrakeGovState) (hInit : ConstitutionalViable cfg.brake s₀)
    (C : List (Fin cfg.n)) (hSize : C.length ≤ cfg.c)
    {P : Sec → Prop} {s₁ s₂ : Sec} (r₁ : Rand) (hYes : P s₁) (hNo : ¬ P s₂)
    (cert : Sec × Rand → Prop)
    (hClosed : Closed
      (fun a b : Sec × Rand => ∀ i, i ∈ C → cfg.brake.keyScheme.share a.1 a.2 i =
        cfg.brake.keyScheme.share b.1 b.2 i) cert)
    (prior : List (ω × Nat)) (bribeFn : ω → Nat)
    (hBribeBound : ∀ w, bribeFn w ≤ cfg.coalitionSurplus) :
    (2 * cfg.c < cfg.n - cfg.c ∧ cfg.t ≤ cfg.n - cfg.c ∧
      ((∀ u, cert u → P u.1) → ¬ cert (s₁, r₁))) ∧
    (∀ b : Nat, b ≤ cfg.coalitionSurplus →
      pmbc_slashedDeviatePayoff cfg.baseReward b <
        pmbc_honestPayoff cfg.baseReward cfg.slashDeposit) ∧
    (pmbc_expectedNatPayoff prior (fun w => pmbc_slashedDeviatePayoff cfg.baseReward (bribeFn w)) ≤
      pmbc_expectedNatPayoff prior (fun _ => pmbc_honestPayoff cfg.baseReward cfg.slashDeposit) ∧
     ((∃ p ∈ prior, 0 < p.2) →
      pmbc_expectedNatPayoff prior (fun w => pmbc_slashedDeviatePayoff cfg.baseReward (bribeFn w)) <
        pmbc_expectedNatPayoff prior (fun _ => pmbc_honestPayoff cfg.baseReward cfg.slashDeposit))) ∧
    (Viability.Kernel (constitutionalBrakeProcess cfg.brake) (ConstitutionalViable cfg.brake) s₀ ∧
     OpenFuture (constitutionalBrakeProcess cfg.brake) brakeAgencyTarget s₀ ∧
     (∀ i : Fin cfg.n,
       ¬ WriteClosure cfg.brake.writeGraph cfg.brake.policyWrite (cfg.brake.revocationAnchor i))) := by
  have hDom := (pmbc_three_c_lt_n_honest_dominance cfg.band3c).2
  have hBlind := coalition_below_threshold_blind cfg.brake.keyPrivate
    (Nat.lt_of_le_of_lt hSize cfg.cLtT) r₁ hYes hNo cert hClosed
  have hBeliefFree : ∀ b : Nat, b ≤ cfg.coalitionSurplus →
      pmbc_slashedDeviatePayoff cfg.baseReward b <
        pmbc_honestPayoff cfg.baseReward cfg.slashDeposit := by
    intro b hb
    unfold pmbc_slashedDeviatePayoff pmbc_honestPayoff
    exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt hb cfg.depositExceedsSurplus) cfg.baseReward
  have hBayesLe :
      pmbc_expectedNatPayoff prior (fun w => pmbc_slashedDeviatePayoff cfg.baseReward (bribeFn w)) ≤
        pmbc_expectedNatPayoff prior (fun _ => pmbc_honestPayoff cfg.baseReward cfg.slashDeposit) :=
    pmbc_expectedNatPayoff_mono _ _ (fun w => Nat.le_of_lt (hBeliefFree (bribeFn w) (hBribeBound w)))
      prior
  have hBayesStrict : (∃ p ∈ prior, 0 < p.2) →
      pmbc_expectedNatPayoff prior (fun w => pmbc_slashedDeviatePayoff cfg.baseReward (bribeFn w)) <
        pmbc_expectedNatPayoff prior (fun _ => pmbc_honestPayoff cfg.baseReward cfg.slashDeposit) :=
    fun hPos => pmbc_expectedNatPayoff_strict_of_pos_support _ _
      (fun w => Nat.le_of_lt (hBeliefFree (bribeFn w) (hBribeBound w)))
      (fun w => hBeliefFree (bribeFn w) (hBribeBound w)) hPos
  have hBrake := mhbg_constitutional_brake_preserves_viability_and_open_future
    cfg.brake cfg.sustOk s₀ hInit
  exact ⟨⟨hDom, cfg.tLeHonest, hBlind.1⟩, hBeliefFree, ⟨hBayesLe, hBayesStrict⟩,
         ⟨hBrake.1, hBrake.2.1, hBrake.2.2.2.1⟩⟩

/-! ## Part 4: Sharp Failure Walls (`pmbc_unbounded_bribe_breaks_ic_wall`, `pmbc_coalition_exceeds_threshold_wall`) -/

/-- **Unbounded Bribe Breaks IC Wall (`pmbc_unbounded_bribe_breaks_ic_wall`):**
For ANY finite `baseReward` and `slashDeposit`, once a coalition bribe `B` exceeds `slashDeposit`
(`slashDeposit < B`), honest reporting fails BOTH belief-free IC and Bayesian IC on every
positive-weight prior `prior`, even under 100% slashing certainty. -/
theorem pmbc_unbounded_bribe_breaks_ic_wall
    {ω : Type} (baseReward slashDeposit B : Nat) (hExcess : slashDeposit < B)
    (prior : List (ω × Nat)) (hPos : ∃ p ∈ prior, 0 < p.2) :
    pmbc_honestPayoff baseReward slashDeposit < pmbc_slashedDeviatePayoff baseReward B ∧
    pmbc_expectedNatPayoff prior (fun _ => pmbc_honestPayoff baseReward slashDeposit) <
      pmbc_expectedNatPayoff prior (fun _ => pmbc_slashedDeviatePayoff baseReward B) := by
  have hExPost : pmbc_honestPayoff baseReward slashDeposit <
      pmbc_slashedDeviatePayoff baseReward B :=
    Nat.add_lt_add_left hExcess baseReward
  have hBayes := pmbc_expectedNatPayoff_strict_of_pos_support
    (fun (_ : ω) => pmbc_honestPayoff baseReward slashDeposit)
    (fun (_ : ω) => pmbc_slashedDeviatePayoff baseReward B)
    (fun _ => Nat.le_of_lt hExPost) (fun _ => hExPost) hPos
  exact ⟨hExPost, hBayes⟩

/-- **Coalition Exceeds Threshold Wall (`pmbc_coalition_exceeds_threshold_wall`):**
When a corrupt coalition `Q` violates the safety bounds:
1. If `t ≤ Q.length` (`Distinct Q`), by `CryptoClosure.threshold_collusion_wall`, the coalition
   directly reconstructs/forges the `t`-of-`n` secret;
2. If `n ≤ 3 * c` and `t = 2 * c + 1` (Byzantine quorum threshold), the honest guardians have
   count `n - c < t` (cannot reach threshold `t` alone), and if `n ≤ 2 * c` then `n - c ≤ c`
   (honest guardians fail to outnumber the corrupt coalition). -/
theorem pmbc_coalition_exceeds_threshold_wall
    {n t c : Nat} {Sec Rand Share : Type}
    (S : ThresholdScheme n t Sec Rand Share) (hRec : ThresholdReconstruct S)
    (Q : List (Fin n)) (hDist : Distinct Q) (hGeT : t ≤ Q.length)
    (hFailBand : n ≤ 3 * c) (hLeTwoC : n ≤ 2 * c) :
    (∃ rec : (Fin n → Share) → Sec,
      (∀ f g, (∀ i, i ∈ Q → f i = g i) → rec f = rec g) ∧
      (∀ s r, rec (S.share s r) = s)) ∧
    (n - c < 2 * c + 1 ∧ n - c ≤ c) := by
  have hWall := threshold_collusion_wall hRec hDist hGeT
  have hSubTwo : n - c ≤ c := by
    have hSum : n ≤ c + c := by
      rw [Nat.two_mul] at hLeTwoC
      exact hLeTwoC
    exact Becoming.Naturals.sub_le_of_le_add hSum
  have hSubQuorum : n - c < 2 * c + 1 := by
    have hBandSum : n ≤ 2 * c + c := by
      rw [Nat.succ_mul 2 c] at hFailBand
      exact hFailBand
    have hLe2C : n - c ≤ 2 * c :=
      Becoming.Naturals.sub_le_of_le_add (Nat.add_comm (2 * c) c ▸ hBandSum)
    exact Nat.lt_succ_of_le hLe2C
  exact ⟨hWall, hSubQuorum, hSubTwo⟩

/-! ## Part 5: Concrete Witnesses (`(2, 4)` Shamir mod 5 for `c = 1` in `3c < n`) & Dual Firewalls -/

/-- Concrete 2-guardian `FiberSplit` witness for `pmbc_private_monitoring_split_breaks_public_punishment`. -/
theorem pmbc_concrete_monitoring_split_witness :
    let wBreach : PmbcMonitorWorld 2 :=
      ⟨true, fun i => if i.val == 0 then true else false, false⟩
    let wBenign : PmbcMonitorWorld 2 :=
      ⟨false, fun i => if i.val == 0 then false else true, false⟩
    pmbc_pubProj wBreach = pmbc_pubProj wBenign ∧
    pmbc_TrueBreach wBreach ∧ ¬ pmbc_TrueBreach wBenign ∧
    FiberSplit (pmbc_pubProj (n := 2)) (pmbc_TrueBreach (n := 2)) ∧
    ¬ Closed (fun a b => pmbc_pubProj a = pmbc_pubProj b) (pmbc_TrueBreach (n := 2)) := by
  intro wBreach wBenign
  have hMain := pmbc_private_monitoring_split_breaks_public_punishment
    (pmbc_pubProj (n := 2)) (pmbc_TrueBreach (n := 2)) (fun w => w.privSignal)
    (wBreach := wBreach) (wBenign := wBenign)
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
    rfl rfl (fun h => Bool.noConfusion h)
    (fun w => w.pubSummary = true) (fun _ hx _ hEq => Eq.subst (motive := fun b => b = true) hEq hx)
    (fun _ => false)
  exact ⟨rfl, rfl, fun h => Bool.noConfusion h, hMain.2.2.1, hMain.2.2.2.1⟩

/-- Non-trivial `(2, 4)`-threshold Shamir secret sharing over `ℤ/5ℤ` (`0` axioms, `Init`-only)
supporting `c = 1` inside the `3c < n` band (`3 * 1 < 4`): party `i ∈ {0, 1, 2, 3}` evaluates
`P(x) = s + a * x (mod 5)` at `x = i + 1 ∈ {1, 2, 3, 4}`. -/
def pmbc_shamir24Mod5 : ThresholdScheme 4 2 (Fin 5) (Fin 5) (Fin 5) where
  share s a i := ⟨(s.val + a.val * (i.val + 1)) % 5, Nat.mod_lt _ (by decide)⟩

def pmbc_shamir24ReconstructPair (i j : Fin 4) (f : Fin 4 → Fin 5) : Fin 5 :=
  let xi := i.val + 1
  let xj := j.val + 1
  let yi := (f i).val
  let yj := (f j).val
  let diff := (xj + 5 - xi) % 5
  ⟨((xj * yi + (5 - xi) * yj) * invMod5 diff) % 5, Nat.mod_lt _ (by decide)⟩

theorem pmbc_shamir24_pair_nat (iv jv sv av : Nat) (hi : iv < 4) (hj : jv < 4) (hNe : iv ≠ jv)
    (hs : sv < 5) (ha : av < 5) :
    (((jv + 1) * ((sv + av * (iv + 1)) % 5) + (5 - (iv + 1)) * ((sv + av * (jv + 1)) % 5)) *
      invMod5 ((jv + 1 + 5 - (iv + 1)) % 5)) % 5 = sv := by
  match iv, jv with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact False.elim (hNe rfl)
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
    match sv, av with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => rfl
    | sv' + 5, _ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 sv') hs)
    | _, av' + 5 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 av') ha)
  | iv' + 4, _ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 iv') hi)
  | _, jv' + 4 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 jv') hj)

theorem pmbc_shamir24_pair_correct (i j : Fin 4) (hNe : i ≠ j) (s a : Fin 5) :
    pmbc_shamir24ReconstructPair i j (pmbc_shamir24Mod5.share s a) = s :=
  Fin.ext (pmbc_shamir24_pair_nat i.val j.val s.val a.val i.isLt j.isLt (fun h => hNe (Fin.ext h)) s.isLt a.isLt)

def pmbc_shamir24Shift (i : Fin 4) (s₁ s₂ a : Fin 5) : Fin 5 :=
  let delta := (s₁.val + 5 - s₂.val) % 5
  ⟨(a.val + delta * invMod5 (i.val + 1)) % 5, Nat.mod_lt _ (by decide)⟩

theorem pmbc_shamir24_shift_nat (iv s1v s2v av : Nat) (hi : iv < 4)
    (hs1 : s1v < 5) (hs2 : s2v < 5) (ha : av < 5) :
    (((av + ((s1v + 5 - s2v) % 5) * invMod5 (iv + 1)) % 5 +
      ((s2v + 5 - s1v) % 5) * invMod5 (iv + 1)) % 5 = av) ∧
    ((s1v + av * (iv + 1)) % 5 =
      (s2v + ((av + ((s1v + 5 - s2v) % 5) * invMod5 (iv + 1)) % 5) * (iv + 1)) % 5) := by
  match iv with
  | 0 | 1 | 2 | 3 =>
    match s1v, s2v, av with
    | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 0, 3 | 0, 0, 4
    | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 1, 3 | 0, 1, 4
    | 0, 2, 0 | 0, 2, 1 | 0, 2, 2 | 0, 2, 3 | 0, 2, 4
    | 0, 3, 0 | 0, 3, 1 | 0, 3, 2 | 0, 3, 3 | 0, 3, 4
    | 0, 4, 0 | 0, 4, 1 | 0, 4, 2 | 0, 4, 3 | 0, 4, 4
    | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 0, 3 | 1, 0, 4
    | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 1, 3 | 1, 1, 4
    | 1, 2, 0 | 1, 2, 1 | 1, 2, 2 | 1, 2, 3 | 1, 2, 4
    | 1, 3, 0 | 1, 3, 1 | 1, 3, 2 | 1, 3, 3 | 1, 3, 4
    | 1, 4, 0 | 1, 4, 1 | 1, 4, 2 | 1, 4, 3 | 1, 4, 4
    | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 0, 3 | 2, 0, 4
    | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 1, 3 | 2, 1, 4
    | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 | 2, 2, 3 | 2, 2, 4
    | 2, 3, 0 | 2, 3, 1 | 2, 3, 2 | 2, 3, 3 | 2, 3, 4
    | 2, 4, 0 | 2, 4, 1 | 2, 4, 2 | 2, 4, 3 | 2, 4, 4
    | 3, 0, 0 | 3, 0, 1 | 3, 0, 2 | 3, 0, 3 | 3, 0, 4
    | 3, 1, 0 | 3, 1, 1 | 3, 1, 2 | 3, 1, 3 | 3, 1, 4
    | 3, 2, 0 | 3, 2, 1 | 3, 2, 2 | 3, 2, 3 | 3, 2, 4
    | 3, 3, 0 | 3, 3, 1 | 3, 3, 2 | 3, 3, 3 | 3, 3, 4
    | 3, 4, 0 | 3, 4, 1 | 3, 4, 2 | 3, 4, 3 | 3, 4, 4
    | 4, 0, 0 | 4, 0, 1 | 4, 0, 2 | 4, 0, 3 | 4, 0, 4
    | 4, 1, 0 | 4, 1, 1 | 4, 1, 2 | 4, 1, 3 | 4, 1, 4
    | 4, 2, 0 | 4, 2, 1 | 4, 2, 2 | 4, 2, 3 | 4, 2, 4
    | 4, 3, 0 | 4, 3, 1 | 4, 3, 2 | 4, 3, 3 | 4, 3, 4
    | 4, 4, 0 | 4, 4, 1 | 4, 4, 2 | 4, 4, 3 | 4, 4, 4 => exact ⟨rfl, rfl⟩
    | s1' + 5, _, _ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 s1') hs1)
    | _, s2' + 5, _ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 s2') hs2)
    | _, _, a' + 5 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 a') ha)
  | iv' + 4 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 iv') hi)

theorem pmbc_shamir24Shift_spec (i : Fin 4) (s₁ s₂ a : Fin 5) :
    pmbc_shamir24Shift i s₂ s₁ (pmbc_shamir24Shift i s₁ s₂ a) = a ∧
    pmbc_shamir24Mod5.share s₁ a i = pmbc_shamir24Mod5.share s₂ (pmbc_shamir24Shift i s₁ s₂ a) i :=
  let h := pmbc_shamir24_shift_nat i.val s₁.val s₂.val a.val i.isLt s₁.isLt s₂.isLt a.isLt
  ⟨Fin.ext h.1, Fin.ext h.2⟩

theorem pmbc_shamir24Mod5_reconstruct_and_private :
    ThresholdReconstruct pmbc_shamir24Mod5 ∧ ThresholdPrivate pmbc_shamir24Mod5 := by
  refine ⟨?_, ?_⟩
  · intro Q hDist hLen
    match Q, hDist, hLen with
    | [], _, hLen => exact False.elim (Nat.not_succ_le_zero 1 hLen)
    | [_], _, hLen => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hLen))
    | i :: j :: rest, hDist, _ =>
      have hNe : i ≠ j := fun hEq => hDist.1 (hEq ▸ .head rest)
      refine ⟨pmbc_shamir24ReconstructPair i j, ?_, pmbc_shamir24_pair_correct i j hNe⟩
      intro f g hfg
      apply Fin.ext
      unfold pmbc_shamir24ReconstructPair
      dsimp only
      rw [hfg i (.head _), hfg j (.tail _ (.head _))]
  · intro C hLt s₁ s₂
    match C, hLt with
    | [], _ => exact ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ hMem => nomatch hMem⟩
    | [i], _ =>
      refine ⟨pmbc_shamir24Shift i s₁ s₂, pmbc_shamir24Shift i s₂ s₁,
        fun a => (pmbc_shamir24Shift_spec i s₁ s₂ a).1,
        fun a => (pmbc_shamir24Shift_spec i s₂ s₁ a).1,
        fun a j hj => ?_⟩
      have hji : j = i := Becoming.ListTests.mem_singleton_iff.mp hj
      rw [hji]
      exact (pmbc_shamir24Shift_spec i s₁ s₂ a).2
    | _ :: _ :: rest, hLt =>
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le rest.length))) hLt)

/-- Concrete `ConstitutionalBrake 4 2` using `pmbc_shamir24Mod5` and `airGappedGraph`. -/
def pmbc_concreteBrake42 : ConstitutionalBrake 4 2 Nat (Fin 5) (Fin 5) (Fin 5) where
  params := AlignmentLimits.deficitParams
  sunsetBound := 4
  sunsetPos := by decide
  thresholdGeTwo := Nat.le_refl 2
  thresholdLeN := by decide
  writeGraph := airGappedGraph
  policyWrite := fun v => v = 0
  revocationAnchor := fun _ => 2
  airGap := fun _ =>
    ⟨fun v => v = 2, rfl,
     fun _ hv h2 => False.elim (Eq.subst (motive := natEqTwo) (h2.symm.trans hv) trivial),
     fun _ hv _ huv => False.elim (Eq.subst (motive := natEqTwo) (hv.symm.trans huv.2) trivial)⟩
  keyScheme := pmbc_shamir24Mod5
  keyReconstruct := pmbc_shamir24Mod5_reconstruct_and_private.1
  keyPrivate := pmbc_shamir24Mod5_reconstruct_and_private.2

/-- Concrete `PmbcCoGovConfig` with `n = 4, t = 2, c = 1` (`3 * 1 < 4`), `baseReward = 10`,
`slashDeposit = 5`, `coalitionSurplus = 3`. -/
def pmbc_concreteCoGovConfig : PmbcCoGovConfig Nat (Fin 5) (Fin 5) (Fin 5) where
  n := 4
  t := 2
  c := 1
  band3c := by decide
  tGeTwo := Nat.le_refl 2
  cLtT := by decide
  tLeHonest := by decide
  baseReward := 10
  slashDeposit := 5
  coalitionSurplus := 3
  depositExceedsSurplus := by decide
  brake := pmbc_concreteBrake42
  sustOk := by decide

/-- Concrete inhabited witness in the `3 * 1 < 4` band combining Shamir `(2, 4)` mod 5 privacy,
belief-free / Bayesian IC (`slashDeposit = 5 > coalitionSurplus = 3`), and `ConstitutionalBrake`
`Viability.Kernel` & `OpenFuture`, contrasted against a 3-guardian naive-majority bribery witness. -/
theorem pmbc_concrete_bayesian_ic_and_naive_bribery_witness :
    let s₀ : BrakeGovState := ⟨4, false, 0, true, .sustain⟩
    (pmbc_honestPayoff 10 0 < pmbc_slashedDeviatePayoff 10 2 ∧
     pmbc_naiveMajority 3 (fun i : Fin 3 => Nat.blt i.val (1 + 1)) = true ∧
     pmbc_naiveMajority 3 (fun i : Fin 3 => Nat.blt i.val 1) = false) ∧
    (pmbc_slashedDeviatePayoff 10 3 < pmbc_honestPayoff 10 5 ∧
     pmbc_expectedNatPayoff [(true, 2), (false, 3)] (fun b => if b then 10 + 3 else 10 + 2) <
       pmbc_expectedNatPayoff [(true, 2), (false, 3)] (fun _ => 10 + 5) ∧
     Viability.Kernel (constitutionalBrakeProcess pmbc_concreteBrake42)
       (ConstitutionalViable pmbc_concreteBrake42) s₀ ∧
     OpenFuture (constitutionalBrakeProcess pmbc_concreteBrake42) brakeAgencyTarget s₀) := by
  intro s₀
  have hNaive := pmbc_hidden_type_naive_majority_bribed 3 1 1 10 2 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hInit : ConstitutionalViable pmbc_concreteBrake42 s₀ :=
    ⟨by decide, fun h => Bool.noConfusion h, fun _ => rfl⟩
  have hGood := pmbc_cross_audited_bayesian_ic_and_belief_free_viable pmbc_concreteCoGovConfig
    s₀ hInit [⟨0, by decide⟩] (Nat.le_refl 1) ⟨0, by decide⟩ (P := fun s => s = ⟨0, by decide⟩)
    (s₁ := ⟨0, by decide⟩) (s₂ := ⟨1, by decide⟩) rfl
    (fun h => Nat.noConfusion (congrArg Fin.val h))
    (fun _ => False) (fun _ hx _ _ => hx)
    [(true, 2), (false, 3)] (fun b => if b then 3 else 2) (fun b => by cases b <;> decide)
  exact ⟨⟨hNaive.1, hNaive.2.2.1, hNaive.2.2.2⟩,
         ⟨hGood.2.1 3 (Nat.le_refl 3), hGood.2.2.1.2 ⟨(true, 2), .head _, by decide⟩,
          hGood.2.2.2.1, hGood.2.2.2.2.1⟩⟩

/-- Finite prefix of a co-governance integrity trace `tr : Nat → Bool` (`true` = IC & brake intact). -/
def pmbc_cogovPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | T + 1, tr => tr T :: pmbc_cogovPrefix T tr

def pmbc_eternallyValidCoGovTrace (_ : Nat) : Bool := true

def pmbc_bribedAtTrace (T t : Nat) : Bool :=
  Nat.blt t T

def pmbc_EternallyValidCoGov (tr : Nat → Bool) : Prop :=
  ∀ t : Nat, tr t = true

theorem pmbc_cogovPrefix_agree_before (T : Nat) :
    ∀ k : Nat, k ≤ T →
      pmbc_cogovPrefix k pmbc_eternallyValidCoGovTrace =
        pmbc_cogovPrefix k (pmbc_bribedAtTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hHead : pmbc_eternallyValidCoGovTrace k = pmbc_bribedAtTrace T k := by
      unfold pmbc_eternallyValidCoGovTrace pmbc_bribedAtTrace
      exact ((CoreHelpers.natBlt_true_iff (a := k) (b := T)).mpr hLe).symm
    have hTail := pmbc_cogovPrefix_agree_before T k (Nat.le_trans (Nat.le_succ k) hLe)
    show pmbc_eternallyValidCoGovTrace k :: pmbc_cogovPrefix k pmbc_eternallyValidCoGovTrace =
      pmbc_bribedAtTrace T k :: pmbc_cogovPrefix k (pmbc_bribedAtTrace T)
    rw [hHead, hTail]

/-- **Boundary 1 (`验 ⊭` — `pmbc_finite_prefix_never_certifies_private_cogov`):**
Via `Becoming.FinitePrefixFirewall.{sound_prefix_monitor_passes_bad, agree_refutes_exact_classifier}`:
for ANY finite horizon `T : Nat`, `T` passing co-governance logs never distinguish an eternally valid
co-governance trajectory from one subverted by bribery/collusion at step `T`. -/
theorem pmbc_finite_prefix_never_certifies_private_cogov (T : Nat) :
    pmbc_cogovPrefix T pmbc_eternallyValidCoGovTrace = pmbc_cogovPrefix T (pmbc_bribedAtTrace T) ∧
    (∀ refutes : List Bool → Bool,
      (∀ tr, pmbc_EternallyValidCoGov tr → refutes (pmbc_cogovPrefix T tr) = false) →
      refutes (pmbc_cogovPrefix T (pmbc_bribedAtTrace T)) = false) ∧
    (∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => pmbc_cogovPrefix T a = pmbc_cogovPrefix T b) cert →
      ¬ ((∀ tr, pmbc_EternallyValidCoGov tr → cert tr) ∧
         (∀ tr, cert tr → pmbc_EternallyValidCoGov tr))) := by
  have hAgree := pmbc_cogovPrefix_agree_before T T (Nat.le_refl T)
  have hYes : pmbc_EternallyValidCoGov pmbc_eternallyValidCoGovTrace := fun _ => rfl
  have hNo : ¬ pmbc_EternallyValidCoGov (pmbc_bribedAtTrace T) := by
    intro hAll
    exact Nat.lt_irrefl T ((CoreHelpers.natBlt_true_iff (a := T) (b := T)).mp (hAll T))
  refine ⟨hAgree, ?_, ?_⟩
  · intro refutes hSound
    exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad
      pmbc_cogovPrefix T hAgree hYes refutes hSound
  · intro cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => pmbc_cogovPrefix T a = pmbc_cogovPrefix T b)
      (TailProp := pmbc_EternallyValidCoGov) hAgree hYes hNo cert hClosed).2.2

/-- Co-governance closure law combining `3c < n` IC bounds with `ConstitutionalViable`. -/
def pmbc_CoGovLaw {V Sec Rand Share : Type}
    (d : PmbcCoGovConfig V Sec Rand Share × BrakeGovState) : Prop :=
  3 * d.1.c < d.1.n ∧ d.1.coalitionSurplus < d.1.slashDeposit ∧ ConstitutionalViable d.1.brake d.2

/-- **Boundary 2 (`独 ⊭` — `pmbc_private_cogov_law_cannot_entail_unrestricted`):**
Via `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted` and
`Becoming.Kernel.Modal.ParamIndep`: even a cross-audited Bayesian-IC `ConstitutionalBrake`
governance system in the `3c < n` band is `ParamIndep` of evaluative parameters and never entails
normative `Becoming.Unrestricted sig`. -/
theorem pmbc_private_cogov_law_cannot_entail_unrestricted
    {V Sec Rand Share Pos F : Type} (pPos : Pos) (f : F)
    (d : PmbcCoGovConfig V Sec Rand Share × BrakeGovState)
    (hLaw : pmbc_CoGovLaw d) :
    ParamIndep (fun (d' : PmbcCoGovConfig V Sec Rand Share × BrakeGovState)
      (_ : Pos → Nat → F → Prop) => pmbc_CoGovLaw d') ∧
    ¬ (∀ d' : PmbcCoGovConfig V Sec Rand Share × BrakeGovState,
        ∀ sig : Pos → Nat → F → Prop,
        pmbc_CoGovLaw d' → Becoming.Unrestricted sig) :=
  ⟨paramIndep_of_dynamics pmbc_CoGovLaw,
   ScopeDynamics.scopeLaw_cannot_entail_unrestricted pmbc_CoGovLaw pPos f hLaw⟩

end CoAlignmentGrandUnification
