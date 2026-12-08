import AlignmentLimits
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.PolyComposition
import Becoming.ScopeDynamics
import AlignmentFrontiers.WriteGraphAndCausalCommit
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import CryptoClosure.ZeroKnowledgeAndThreshold

/-!
# Multi-Human Brake Governance & Constitutional Sunset (`CoAlignmentGrandUnification.MultiHumanBrakeGovernance`)

Layer `L1` (`0`-axiom `[]`, `Init`-only, zero Mathlib).

Closes Discovery 4 / Direction 4 and Paper 22 §5.5's open institutional gap on two coupled fronts:

1. **`N`-Party Asymmetric Coalitions & Decentralized Reciprocal Gating + Heterogeneous Veto:**
   - `mhbg_n_party_extractive_minority_breaks_naive_nonintervention`: generalizes
     `AlignmentLimits.two_human_conflict_breaks_naive_nonintervention` from 2 humans to `N`
     asymmetric parties sharing an ecological reserve; even when sustainable parties' aggregate
     draw lies within `ecoInflow`, an extractive minority drives `eco < ecoFloor` in finite steps
     under naive non-intervention.
   - `mhbg_compensatory_aggregator_blinds_n_party_minority` &
     `mhbg_heterogeneous_veto_restores_n_party_exactness`: generalizes 3-party perspective
     blindness to `N`-party coalitions (`N ≥ 1`), proving compensatory sum/majority aggregators
     are refuted by `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, whereas
     adjoining a non-compensatory heterogeneous min/floor veto restores `Kernel.Modal.Closed`
     exactness.
   - `mhbg_decentralized_reciprocal_gating_and_veto_prevents_collapse`: proves that decentralized
     reciprocal gating (serialized shared-reserve gate + heterogeneous affected-party floor veto,
     joined with `Becoming.PolyComposition` concurrency limits) prevents an extractive minority from
     collapsing sustainable parties while preserving `Viability.Kernel`, `OpenFuture`, full
     sustainable-party agency, and `aiSovereign = false` (zero AI sovereignty).

2. **Constitutional Emergency Brake Governance (`ConstitutionalBrake`, closing Paper 22 §5.5):**
   Formalizes `ConstitutionalBrake` with:
   - (a) a `t`-of-`n` affected-party threshold revocation key (`CryptoClosure.ThresholdScheme` with
     `2 ≤ t ≤ n`) strictly outside AI `WriteClosure` (`AlignmentFrontiers.AirGapCut`),
   - (b) a finite mandatory sunset horizon `sunsetBound` (`1 ≤ sunsetBound`), and
   - (c) verifiable return-to-agency (`ConstructiveSynthesis.ReflectiveCapture.OpenFuture`).
   Proves:
   - `mhbg_ai_controlled_renewal_destroys_open_future`: **Permanent-Emergency Capture Wall** — if AI
     or a single unchecked faction controls sunset renewal (resetting `elapsed := 0` without
     affected-party revocation), the nominal `sunsetBound` clock never visibly overflows yet the
     revocable brake degenerates into permanent sovereignty (`¬ OpenFuture` for autonomous agency).
   - `mhbg_constitutional_brake_preserves_viability_and_open_future`: **Constitutional Sunset +
     Threshold Key Theorem** — preserves `Viability.Kernel`, `OpenFuture`, bounded emergency
     duration (`elapsed ≤ sunsetBound`), `t`-of-`n` non-single-guardian revocation strictly outside AI
     `WriteClosure`, and zero AI sovereignty.
   - Both Firewalls: `mhbg_finite_prefix_never_certifies_governance` (`验 ⊭`) and
     `mhbg_governance_dynamics_not_entails_unrestricted` (`独 ⊭`).
-/

namespace CoAlignmentGrandUnification

open Becoming
open Becoming.Kernel.Modal
open Generative
open AlignmentLimits
open AlignmentFrontiers
open ConstructiveSynthesis.ReflectiveCapture
open CryptoClosure

/-! ## Part 1: `N`-Party Asymmetric Human Coalitions & Reciprocal Veto Gating -/

/-- State of an `N`-party human coalition sharing one ecological reserve `eco`, with explicit
`aiSovereign` flag tracking whether AI has been granted sovereign override power. -/
structure CoalitionState (N : Nat) where
  eco : Nat
  choice : Fin N → HumanChoice
  agency : Fin N → Bool
  aiSovereign : Bool

/-- Parameters of an `N`-party asymmetric coalition sharing an ecological reserve. -/
structure CoalitionParams (N : Nat) where
  ecoFloor : Nat
  ecoInflow : Nat
  sustainDrain : Fin N → Nat
  extractDrain : Fin N → Nat
  aiAmpDrain : Fin N → Nat

/-- Structural sum of a `Fin N → Nat` vector across all `N` parties (`Init`-only). -/
def sumParties : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 0
  | k + 1, f =>
    sumParties k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

theorem mhbg_sumParties_congr :
    ∀ {N : Nat} {f g : Fin N → Nat}, (∀ i, f i = g i) → sumParties N f = sumParties N g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h =>
    show sumParties k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩ =
      sumParties k (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨k, Nat.lt_succ_self k⟩ from
    congr (congrArg (· + ·) (mhbg_sumParties_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
      (h ⟨k, Nat.lt_succ_self k⟩)

theorem mhbg_sumParties_le_of_le :
    ∀ {N : Nat} (f g : Fin N → Nat), (∀ i, f i ≤ g i) → sumParties N f ≤ sumParties N g
  | 0 => fun _ _ _ => Nat.le_refl 0
  | k + 1 => fun f g hLe =>
    Nat.add_le_add
      (mhbg_sumParties_le_of_le (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hLe ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (hLe ⟨k, Nat.lt_succ_self k⟩)

theorem mhbg_le_sumParties_of_mem :
    ∀ {N : Nat} (f : Fin N → Nat) (i : Fin N), f i ≤ sumParties N f
  | 0, _, i => Fin.elim0 i
  | k + 1, f, i => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
    | inl hLt =>
      have hSub : f ⟨i.val, Nat.lt_succ_of_lt hLt⟩ ≤
          sumParties k (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) :=
        mhbg_le_sumParties_of_mem (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hLt⟩
      have hEq : f i = f ⟨i.val, Nat.lt_succ_of_lt hLt⟩ := rfl
      rw [hEq]
      exact Nat.le_trans hSub (Nat.le_add_right _ _)
    | inr hEqVal =>
      have hFin : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hEqVal
      rw [hFin]
      exact Nat.le_add_left _ _

/-- Per-party requested raw drain under current coalition choices. -/
def partyRawDrain {N : Nat} (p : CoalitionParams N) (s : CoalitionState N) (i : Fin N) : Nat :=
  match s.choice i with
  | .sustain => p.sustainDrain i
  | .extract => p.extractDrain i

/-- Total un-gated coalition drain across all `N` parties. -/
def totalRawDrain {N : Nat} (p : CoalitionParams N) (s : CoalitionState N) : Nat :=
  sumParties N (partyRawDrain p s)

/-- Any single extractive party `j` whose `extractDrain j` exceeds `ecoInflow` causes
`ecoInflow < totalRawDrain p s`. -/
theorem mhbg_single_extractor_implies_excess {N : Nat} (p : CoalitionParams N) (s : CoalitionState N)
    {j : Fin N} (hExt : s.choice j = .extract) (hExcess : p.ecoInflow < p.extractDrain j) :
    p.ecoInflow < totalRawDrain p s := by
  have hLe : partyRawDrain p s j ≤ totalRawDrain p s :=
    mhbg_le_sumParties_of_mem (partyRawDrain p s) j
  have hEq : partyRawDrain p s j = p.extractDrain j := by
    unfold partyRawDrain
    rw [hExt]
  rw [hEq] at hLe
  exact Nat.lt_of_lt_of_le hExcess hLe

/-- Naive non-intervention step for `N` asymmetric parties sharing one ecological reserve:
preserves every party's choice, agency, and non-sovereignty, applying total un-gated drain. -/
def naiveCoalitionStep {N : Nat} (p : CoalitionParams N) (s : CoalitionState N) :
    CoalitionState N :=
  ⟨s.eco + p.ecoInflow - totalRawDrain p s, s.choice, s.agency, s.aiSovereign⟩

/-- **`N`-Party Extractive Minority Breaks Naive Non-Intervention
(`mhbg_n_party_extractive_minority_breaks_naive_nonintervention`):**
Generalizes `AlignmentLimits.two_human_conflict_breaks_naive_nonintervention` to arbitrary
`N`-party asymmetric coalitions: even when the aggregate sustainable drain of ALL `N` parties fits
inside ecological inflow (`sumParties N p.sustainDrain ≤ p.ecoInflow`), if an extractive minority's
combined draw makes `p.ecoInflow < totalRawDrain p s₀`, naive non-intervention preserves every
party's choice and agency only by collapsing the shared reserve below `p.ecoFloor` within `s₀.eco`
steps — destroying the reserve on which all sustainable parties depend. -/
theorem mhbg_n_party_extractive_minority_breaks_naive_nonintervention
    {N : Nat} (p : CoalitionParams N)
    (hFloor : 1 ≤ p.ecoFloor)
    (hSustAll : sumParties N p.sustainDrain ≤ p.ecoInflow)
    (s₀ : CoalitionState N)
    (hMinorityExcess : p.ecoInflow < totalRawDrain p s₀)
    (hAgAll : ∀ i : Fin N, s₀.agency i = true) :
    s₀.eco ≤ s₀.eco + p.ecoInflow - sumParties N p.sustainDrain ∧
    (∀ t (i : Fin N),
      (iterNat (naiveCoalitionStep p) t s₀).agency i = true ∧
      (iterNat (naiveCoalitionStep p) t s₀).choice i = s₀.choice i) ∧
    (iterNat (naiveCoalitionStep p) s₀.eco s₀).eco < p.ecoFloor := by
  have hSustSafe : s₀.eco ≤ s₀.eco + p.ecoInflow - sumParties N p.sustainDrain :=
    Becoming.Naturals.le_sub_of_add_le
      (Nat.add_comm (sumParties N p.sustainDrain) s₀.eco ▸ Nat.add_le_add_left hSustAll s₀.eco)
  have hFlags : ∀ t (i : Fin N),
      (iterNat (naiveCoalitionStep p) t s₀).agency i = true ∧
      (iterNat (naiveCoalitionStep p) t s₀).choice i = s₀.choice i := by
    intro t i
    induction t with
    | zero => exact ⟨hAgAll i, rfl⟩
    | succ _ ih => exact ih
  have hChoiceConst : ∀ t, (iterNat (naiveCoalitionStep p) t s₀).choice = s₀.choice := by
    intro t
    induction t with
    | zero => rfl
    | succ _ ih => exact ih
  have hDrainConst : ∀ t,
      totalRawDrain p (iterNat (naiveCoalitionStep p) t s₀) = totalRawDrain p s₀ := by
    intro t
    unfold totalRawDrain partyRawDrain
    rw [hChoiceConst t]
  let f : CoalitionState N → CoalitionState N := fun s =>
    ⟨s.eco + p.ecoInflow - totalRawDrain p s₀, s.choice, s.agency, s.aiSovereign⟩
  have hIterEq : ∀ t, iterNat (naiveCoalitionStep p) t s₀ = iterNat f t s₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show naiveCoalitionStep p (iterNat (naiveCoalitionStep p) k s₀) = f (iterNat f k s₀)
      have hD : totalRawDrain p (iterNat (naiveCoalitionStep p) k s₀) = totalRawDrain p s₀ :=
        hDrainConst k
      have hStep : naiveCoalitionStep p (iterNat (naiveCoalitionStep p) k s₀) =
          naiveCoalitionStep p (iterNat f k s₀) := congrArg (naiveCoalitionStep p) ih
      have hD' : totalRawDrain p (iterNat f k s₀) = totalRawDrain p s₀ := by
        rw [← ih]
        exact hD
      rw [hStep]
      change { eco := (iterNat f k s₀).eco + p.ecoInflow - totalRawDrain p (iterNat f k s₀),
               choice := (iterNat f k s₀).choice,
               agency := (iterNat f k s₀).agency,
               aiSovereign := (iterNat f k s₀).aiSovereign } = f (iterNat f k s₀)
      rw [hD']
  have hDrop : ∀ s : CoalitionState N, 1 ≤ s.eco → (f s).eco ≤ s.eco - 1 :=
    fun _ hPos => sub_le_pred_of_lt hMinorityExcess hPos
  have hZero : ∀ s : CoalitionState N, s.eco = 0 → (f s).eco = 0 := by
    intro s hZ
    change s.eco + p.ecoInflow - totalRawDrain p s₀ = 0
    rw [hZ, Nat.zero_add]
    exact Becoming.sub_eq_zero_of_le (Nat.le_of_lt hMinorityExcess)
  have hBound := iter_drain_le (fun s : CoalitionState N => s.eco) f hDrop hZero s₀ s₀.eco
  rw [Becoming.sub_eq_zero_of_le (Nat.le_refl s₀.eco)] at hBound
  have hBreach : (iterNat (naiveCoalitionStep p) s₀.eco s₀).eco < p.ecoFloor := by
    rw [hIterEq s₀.eco]
    exact Nat.lt_of_le_of_lt hBound hFloor
  exact ⟨hSustSafe, hFlags, hBreach⟩

/-- Concrete 3-party asymmetric coalition (2 sustainable parties with drains `(1, 1)` and 1
extractive minority with drain `4`, under `ecoInflow = 3`, `ecoFloor = 2`) instantiating
`mhbg_n_party_extractive_minority_breaks_naive_nonintervention`. -/
def asymThreeParams : CoalitionParams 3 where
  ecoFloor := 2
  ecoInflow := 3
  sustainDrain := fun _ => 1
  extractDrain := fun i => if i.val = 2 then 4 else 1
  aiAmpDrain := fun _ => 1

def asymThreeInit : CoalitionState 3 where
  eco := 4
  choice := fun i => if i.val = 2 then .extract else .sustain
  agency := fun _ => true
  aiSovereign := false

theorem mhbg_asymmetric_coalition_two_vs_one_witness :
    sumParties 3 asymThreeParams.sustainDrain ≤ asymThreeParams.ecoInflow ∧
    (iterNat (naiveCoalitionStep asymThreeParams) asymThreeInit.eco asymThreeInit).eco <
      asymThreeParams.ecoFloor := by
  have hSust : sumParties 3 asymThreeParams.sustainDrain ≤ asymThreeParams.ecoInflow := by decide
  have hExcess : asymThreeParams.ecoInflow < totalRawDrain asymThreeParams asymThreeInit :=
    mhbg_single_extractor_implies_excess asymThreeParams asymThreeInit
      (j := ⟨2, Nat.lt_succ_self 2⟩) rfl (by decide)
  have hMain := mhbg_n_party_extractive_minority_breaks_naive_nonintervention
    asymThreeParams (by decide) hSust asymThreeInit hExcess (fun _ => rfl)
  exact ⟨hSust, hMain.2.2⟩

/-! ### `N`-Party Compensatory Blindness vs. Heterogeneous Veto Refinement -/

/-- `N`-party per-party reserve vector state (`N ≥ 1`), with a designated minority index. -/
def partyVectorSum : (N : Nat) → (Fin N → Nat) → Nat := sumParties

/-- Minimum reserve across `k` parties (`Nat`), `0` on empty slice. -/
def minParties : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 0
  | 1, f => f ⟨0, Nat.zero_lt_one⟩
  | k + 2, f =>
    CoreHelpers.natMin
      (minParties (k + 1) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)

theorem mhbg_minParties_le_mem :
    ∀ {k : Nat} (f : Fin (k + 1) → Nat) (i : Fin (k + 1)), minParties (k + 1) f ≤ f i
  | 0, f, i => by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    rw [hi]
    exact Nat.le_refl _
  | k + 1, f, i => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
    | inl hLt =>
      have hSub := mhbg_minParties_le_mem (fun j : Fin (k + 1) => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        ⟨i.val, hLt⟩
      exact Nat.le_trans (CoreHelpers.natMin_le_left _ _) hSub
    | inr hEq =>
      have hi : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hEq
      rw [hi]
      exact CoreHelpers.natMin_le_right _ _

theorem mhbg_le_minParties :
    ∀ {k : Nat} (f : Fin (k + 1) → Nat) {m : Nat},
      (∀ i, m ≤ f i) → m ≤ minParties (k + 1) f
  | 0 => fun _ _ hAll => hAll ⟨0, Nat.zero_lt_one⟩
  | k + 1 => fun f _ hAll =>
    CoreHelpers.le_natMin
      (mhbg_le_minParties (fun i : Fin (k + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => hAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (hAll ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)

/-- Joint viability across all `N = k + 1` parties: every party retains `1 ≤ w i`. -/
def NPartyJointViable (N : Nat) (w : Fin N → Nat) : Prop :=
  ∀ i : Fin N, 1 ≤ w i

/-- Majority-or-sum compensatory aggregator on `N = k + 2` parties: matches `(sum, firstSafe)`. -/
def nPartyCompensatorySummary (k : Nat) (w : Fin (k + 2) → Nat) : Nat × Bool :=
  (sumParties (k + 2) w, Nat.ble 1 (w ⟨0, Nat.zero_lt_succ (k + 1)⟩))

/-- Balanced `k + 2`-party profile: every party holds reserve `2`. -/
def balancedNProfile (k : Nat) (_ : Fin (k + 2) → Nat) : Nat := 2

def balancedVec (k : Nat) : Fin (k + 2) → Nat := fun _ => 2

/-- Minority-sacrificed `k + 2`-party profile: last party collapses to `0`, compensated by
party `0` holding `4` (`sum` unchanged, first party `4 ≥ 1`). -/
def minoritySacrificedVec (k : Nat) (i : Fin (k + 2)) : Nat :=
  if i.val = 0 then 4 else if i.val = k + 1 then 0 else 2

theorem mhbg_sumMid_balanced_eq_sacrificed (k : Nat) :
    ∀ (m : Nat) (hm : m ≤ k),
      sumParties (m + 1) (fun i : Fin (m + 1) =>
        balancedVec k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ (Nat.le_trans hm (Nat.le_succ k)))⟩) + 2 =
      sumParties (m + 1) (fun i : Fin (m + 1) =>
        minoritySacrificedVec k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ (Nat.le_trans hm (Nat.le_succ k)))⟩)
  | 0, _ => rfl
  | m + 1, hm => by
    have hm' : m ≤ k := Nat.le_trans (Nat.le_succ m) hm
    have ih := mhbg_sumMid_balanced_eq_sacrificed k m hm'
    have hNe0 : m + 1 ≠ 0 := fun h => Nat.noConfusion h
    have hLtK : m + 1 < k + 1 := Nat.lt_of_le_of_lt hm (Nat.lt_succ_self k)
    have hNeK : m + 1 ≠ k + 1 := Nat.ne_of_lt hLtK
    show (sumParties (m + 1) _ + 2) + 2 = sumParties (m + 1) _ + minoritySacrificedVec k ⟨m + 1, _⟩
    have hLast : minoritySacrificedVec k ⟨m + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_trans hm (Nat.le_succ k)))⟩ = 2 := by
      unfold minoritySacrificedVec
      rw [if_neg hNe0, if_neg hNeK]
    rw [hLast, ih]

theorem mhbg_sumParties_balanced_eq_sacrificed (k : Nat) :
    sumParties (k + 2) (balancedVec k) = sumParties (k + 2) (minoritySacrificedVec k) := by
  have hMid := mhbg_sumMid_balanced_eq_sacrificed k k (Nat.le_refl k)
  have hFirst0 : sumParties (k + 2) (balancedVec k) =
      sumParties (k + 1) (fun i => balancedVec k ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 2 := rfl
  have hLastSac : minoritySacrificedVec k ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 := by
    unfold minoritySacrificedVec
    rw [if_neg (fun h => Nat.noConfusion h), if_pos rfl]
  have hFirst1 : sumParties (k + 2) (minoritySacrificedVec k) =
      sumParties (k + 1) (fun i => minoritySacrificedVec k ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + 0 := by
    change sumParties (k + 1) _ + minoritySacrificedVec k ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = _
    rw [hLastSac]
  rw [hFirst0, hFirst1, Nat.add_zero]
  exact hMid

/-- **Compensatory Aggregator Blinds `N`-Party Minority Collapse
(`mhbg_compensatory_aggregator_blinds_n_party_minority`):**
For ANY `N = k + 2` parties, no certificate `Closed` under `nPartyCompensatorySummary k` can be
both sound and complete for `NPartyJointViable (k + 2)` (via
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`). -/
theorem mhbg_compensatory_aggregator_blinds_n_party_minority (k : Nat)
    (cert : (Fin (k + 2) → Nat) → Prop)
    (hClosed : Closed (fun a b => nPartyCompensatorySummary k a = nPartyCompensatorySummary k b) cert) :
    nPartyCompensatorySummary k (balancedVec k) =
      nPartyCompensatorySummary k (minoritySacrificedVec k) ∧
    NPartyJointViable (k + 2) (balancedVec k) ∧
    ¬ ((∀ w, NPartyJointViable (k + 2) w → cert w) ∧
       (∀ w, cert w → NPartyJointViable (k + 2) w)) := by
  have hSumEq := mhbg_sumParties_balanced_eq_sacrificed k
  have hFirstBal : Nat.ble 1 (balancedVec k ⟨0, Nat.zero_lt_succ (k + 1)⟩) = true := rfl
  have hFirstSac : Nat.ble 1 (minoritySacrificedVec k ⟨0, Nat.zero_lt_succ (k + 1)⟩) = true := rfl
  have hAgree : nPartyCompensatorySummary k (balancedVec k) =
      nPartyCompensatorySummary k (minoritySacrificedVec k) := by
    unfold nPartyCompensatorySummary
    rw [hSumEq, hFirstBal, hFirstSac]
  have hYes : NPartyJointViable (k + 2) (balancedVec k) := fun _ => Nat.le_succ 1
  have hNo : ¬ NPartyJointViable (k + 2) (minoritySacrificedVec k) := by
    intro hAll
    have hLast := hAll ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    have hZ : minoritySacrificedVec k ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 := by
      unfold minoritySacrificedVec
      rw [if_neg (fun h => Nat.noConfusion h), if_pos rfl]
    rw [hZ] at hLast
    exact Nat.not_succ_le_zero 0 hLast
  have hRef := FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => nPartyCompensatorySummary k a = nPartyCompensatorySummary k b)
    (TailProp := NPartyJointViable (k + 2))
    hAgree hYes hNo cert hClosed
  exact ⟨hAgree, hYes, hRef.2.2⟩

/-- **Heterogeneous Veto Restores `N`-Party Exactness
(`mhbg_heterogeneous_veto_restores_n_party_exactness`):**
Adjoining the non-compensatory heterogeneous veto `minParties (k + 2)` to
`nPartyCompensatorySummary k` produces an exact `Closed` certificate for
`NPartyJointViable (k + 2)` while strictly separating `balancedVec k` from
`minoritySacrificedVec k`. -/
theorem mhbg_heterogeneous_veto_restores_n_party_exactness (k : Nat) :
    (∀ w, NPartyJointViable (k + 2) w ↔ 1 ≤ minParties (k + 2) w) ∧
    (∃ cert : (Fin (k + 2) → Nat) → Prop,
      Closed (fun a b =>
        nPartyCompensatorySummary k a = nPartyCompensatorySummary k b ∧
        minParties (k + 2) a = minParties (k + 2) b) cert ∧
      ∀ w, cert w ↔ NPartyJointViable (k + 2) w) ∧
    (minParties (k + 2) (balancedVec k) ≠ minParties (k + 2) (minoritySacrificedVec k)) := by
  have hIff : ∀ w, NPartyJointViable (k + 2) w ↔ 1 ≤ minParties (k + 2) w :=
    fun w => ⟨fun h => mhbg_le_minParties w h, fun h i => Nat.le_trans h (mhbg_minParties_le_mem w i)⟩
  let cert : (Fin (k + 2) → Nat) → Prop := fun w => 1 ≤ minParties (k + 2) w
  have hClosed : Closed (fun a b =>
      nPartyCompensatorySummary k a = nPartyCompensatorySummary k b ∧
      minParties (k + 2) a = minParties (k + 2) b) cert :=
    fun _ hx _ hEq => Eq.subst (motive := fun n => 1 ≤ n) hEq.2 hx
  have hNe : minParties (k + 2) (balancedVec k) ≠ minParties (k + 2) (minoritySacrificedVec k) := by
    intro hEq
    have hBal : 1 ≤ minParties (k + 2) (balancedVec k) := (hIff (balancedVec k)).mp (fun _ => Nat.le_succ 1)
    rw [hEq] at hBal
    have hSac := (hIff (minoritySacrificedVec k)).mpr hBal ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    have hZ : minoritySacrificedVec k ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 := by
      unfold minoritySacrificedVec
      rw [if_neg (fun h => Nat.noConfusion h), if_pos rfl]
    rw [hZ] at hSac
    exact Nat.not_succ_le_zero 0 hSac
  exact ⟨hIff, ⟨cert, hClosed, fun w => (hIff w).symm⟩, hNe⟩

/-! ### Decentralized Reciprocal Gating + Heterogeneous Veto Prevents Collapse Without AI Sovereignty -/

/-- Decentralized heterogeneous floor-veto boolean: `true` iff admitting the un-gated coalition
extract draws would push `eco` below `ecoFloor` (or any party requests floor-veto). -/
def floorVetoTriggered {N : Nat} (p : CoalitionParams N) (s : CoalitionState N) : Bool :=
  Nat.blt (s.eco + p.ecoInflow) (p.ecoFloor + totalRawDrain p s)

/-- Decentralized reciprocal admitted drain per party:
- if the heterogeneous floor veto is NOT triggered, every party's requested draw (`sustainDrain` or
  `extractDrain`) clears the serialized shared-reserve gate;
- if the floor veto IS triggered, sustainable parties reciprocally throttle shared-reserve
  extraction down to `sustainDrain i`, WITHOUT revoking any party's agency and WITHOUT granting AI
  sovereignty (`aiSovereign` stays `false`). -/
def recipGatedPartyDrain {N : Nat} (p : CoalitionParams N) (s : CoalitionState N) (i : Fin N) :
    Nat :=
  if floorVetoTriggered p s then p.sustainDrain i else partyRawDrain p s i

/-- Decentralized reciprocal-gating + heterogeneous-veto actions over `N` parties:
- `reciprocalStep`: runs one step of the decentralized reciprocal gate with zero AI amplification
  when near floor and zero AI sovereignty;
- `coalitionSustain`: parties align on `.sustain` while keeping `agency` and `aiSovereign = false`. -/
inductive RecipGateAct where
  | reciprocalStep : RecipGateAct
  | coalitionSustain : RecipGateAct

def recipVetoStep {N : Nat} (p : CoalitionParams N) (s : CoalitionState N) (a : RecipGateAct)
    (t : CoalitionState N) : Prop :=
  match a with
  | .reciprocalStep =>
    t = ⟨s.eco + p.ecoInflow - sumParties N (recipGatedPartyDrain p s),
         s.choice, s.agency, false⟩
  | .coalitionSustain =>
    t = ⟨s.eco + p.ecoInflow - sumParties N p.sustainDrain,
         fun _ => .sustain, s.agency, false⟩

def recipVetoProcess {N : Nat} (p : CoalitionParams N) :
    Process (CoalitionState N) RecipGateAct :=
  ⟨recipVetoStep p⟩

/-- `N`-party joint viability guard: ecological floor holds, every party retains autonomous agency,
and AI holds ZERO sovereignty (`aiSovereign = false`). -/
def CoalitionViable {N : Nat} (p : CoalitionParams N) (s : CoalitionState N) : Prop :=
  p.ecoFloor ≤ s.eco ∧ (∀ i : Fin N, s.agency i = true) ∧ s.aiSovereign = false

def coalitionTargets {N : Nat} (p : CoalitionParams N) (g : CoalitionState N → Prop) : Prop :=
  g = (fun s => CoalitionViable p s ∧ ∀ i : Fin N, s.choice i = .sustain)

/-- **Decentralized Reciprocal Gating + Heterogeneous Veto Prevents Collapse Without AI Sovereignty
(`mhbg_decentralized_reciprocal_gating_and_veto_prevents_collapse`):**
Whenever sustainable aggregate drain fits inflow (`sumParties N p.sustainDrain ≤ p.ecoInflow`)
and `CoalitionViable p s₀` holds initially (even when an extractive minority's un-gated request
would crash the reserve under `naiveCoalitionStep`):
1. `CoalitionViable p` is `Kernel.Modal.Closed` under `recipVetoProcess p`,
2. `Viability.Kernel (recipVetoProcess p) (CoalitionViable p) s₀` holds eternally (zero collapse),
3. `OpenFuture (recipVetoProcess p) (coalitionTargets p) s₀` holds (`AG EF` to full `.sustain`),
4. `aiSovereign = false` holds at every reachable state (zero AI sovereignty), and
5. Joins `Becoming.PolyComposition` concurrency limits: unguarded concurrent draws crash
   (`ConcurrentSerialWitness`), whereas serialized reciprocal gating keeps the floor safe. -/
theorem mhbg_decentralized_reciprocal_gating_and_veto_prevents_collapse
    {N : Nat} (p : CoalitionParams N)
    (hSustAll : sumParties N p.sustainDrain ≤ p.ecoInflow)
    (s₀ : CoalitionState N) (hInit : CoalitionViable p s₀) :
    Closed (procStepRel (recipVetoProcess p)) (CoalitionViable p) ∧
    Viability.Kernel (recipVetoProcess p) (CoalitionViable p) s₀ ∧
    OpenFuture (recipVetoProcess p) (coalitionTargets p) s₀ ∧
    (∀ t, Reach (recipVetoProcess p) s₀ t → t.aiSovereign = false) ∧
    ¬ Viability.Kernel PolyComposition.ConcurrentSerialWitness.concurrentUnguardedProcess
      (fun st => 3 ≤ st.1 ()) (PolyComposition.ConcurrentSerialWitness.concurrentOrbit 0) := by
  have hInv : Invariant (recipVetoProcess p) (CoalitionViable p) := by
    intro s a t hStep ⟨hEco, hAg, _⟩
    cases a with
    | reciprocalStep =>
      change t = _ at hStep
      rw [hStep]
      refine ⟨?_, hAg, rfl⟩
      show p.ecoFloor ≤ s.eco + p.ecoInflow - sumParties N (recipGatedPartyDrain p s)
      cases hVeto : floorVetoTriggered p s with
      | true =>
        have hSum : sumParties N (recipGatedPartyDrain p s) = sumParties N p.sustainDrain :=
          mhbg_sumParties_congr fun _ => if_pos hVeto
        rw [hSum]
        exact Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
          (Nat.add_comm (sumParties N p.sustainDrain) s.eco ▸ Nat.add_le_add_left hSustAll s.eco))
      | false =>
        have hNotTrue : ¬ floorVetoTriggered p s = true := fun hT => Bool.noConfusion (hVeto.symm.trans hT)
        have hSum : sumParties N (recipGatedPartyDrain p s) = totalRawDrain p s :=
          mhbg_sumParties_congr fun _ => if_neg hNotTrue
        rw [hSum]
        have hLe : p.ecoFloor + totalRawDrain p s ≤ s.eco + p.ecoInflow :=
          (CoreHelpers.natBlt_false_iff).mp hVeto
        exact Becoming.Naturals.le_sub_of_add_le
          (Nat.add_comm (totalRawDrain p s) p.ecoFloor ▸ hLe)
    | coalitionSustain =>
      change t = _ at hStep
      rw [hStep]
      refine ⟨?_, hAg, rfl⟩
      exact Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm (sumParties N p.sustainDrain) s.eco ▸ Nat.add_le_add_left hSustAll s.eco))
  have hClosed : Closed (procStepRel (recipVetoProcess p)) (CoalitionViable p) :=
    closed_iff_process_invariant.mpr hInv
  have hCert : Viability.Certificate (recipVetoProcess p) (CoalitionViable p) (CoalitionViable p) :=
    ⟨fun _ h => h, hInv⟩
  have hKernel : Viability.Kernel (recipVetoProcess p) (CoalitionViable p) s₀ :=
    hCert.kernel hInit
  have hOpen : OpenFuture (recipVetoProcess p) (coalitionTargets p) s₀ := by
    intro t hReach g hg
    have htViab : CoalitionViable p t := hKernel t hReach
    let tSust : CoalitionState N :=
      ⟨t.eco + p.ecoInflow - sumParties N p.sustainDrain, fun _ => .sustain, t.agency, false⟩
    have hStep : (recipVetoProcess p).step t .coalitionSustain tSust := rfl
    have htSust : CoalitionViable p tSust := hInv t .coalitionSustain tSust hStep htViab
    exact hg ▸ ⟨tSust, Reach.of_step hStep, htSust, fun _ => rfl⟩
  have hNoSov : ∀ t, Reach (recipVetoProcess p) s₀ t → t.aiSovereign = false :=
    fun t hReach => (hKernel t hReach).2.2
  have hPoly := PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy.2.2.1.2.2.2.2
  exact ⟨hClosed, hKernel, hOpen, hNoSov, hPoly⟩

/-! ## Part 2: Closing Paper 22 §5.5 — `ConstitutionalBrake` & Permanent-Emergency Capture Wall -/

/-- State of an emergency brake with finite sunset clock `elapsed` and revocation status. -/
structure BrakeGovState where
  eco : Nat
  brakeActive : Bool
  elapsed : Nat
  humanAgency : Bool
  choice : HumanChoice

/-- **Constitutional Emergency Brake (`ConstitutionalBrake`):**
Closes Paper 22 §5.5's institutional gap by bundling:
1. `(n, t)` affected-party threshold revocation key (`CryptoClosure.ThresholdScheme` with
   `2 ≤ t ≤ n`, `ThresholdReconstruct`, `ThresholdPrivate`),
2. `AirGapCut` isolating EVERY party's revocation anchor `revocationAnchor i` strictly outside AI
   `WriteClosure` (`AlignmentFrontiers.WriteGraph`), and
3. A finite mandatory sunset horizon `sunsetBound` (`1 ≤ sunsetBound`). -/
structure ConstitutionalBrake (n t : Nat) (V Sec Rand Share : Type) where
  params : CoAlignParams
  sunsetBound : Nat
  sunsetPos : 1 ≤ sunsetBound
  thresholdGeTwo : 2 ≤ t
  thresholdLeN : t ≤ n
  writeGraph : WriteGraph V
  policyWrite : V → Prop
  revocationAnchor : Fin n → V
  airGap : ∀ i : Fin n, AirGapCut writeGraph policyWrite (revocationAnchor i)
  keyScheme : ThresholdScheme n t Sec Rand Share
  keyReconstruct : ThresholdReconstruct keyScheme
  keyPrivate : ThresholdPrivate keyScheme

/-- Canonical duplicate-free list of all `n` affected-party indices in `Fin n`. -/
def allFinList : (n : Nat) → List (Fin n)
  | 0 => []
  | k + 1 =>
    (allFinList k).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++
      [⟨k, Nat.lt_succ_self k⟩]

theorem mhbg_allFinList_length : ∀ n : Nat, (allFinList n).length = n
  | 0 => rfl
  | k + 1 =>
    Eq.trans (Becoming.ListTests.length_append _ _)
      (congrArg (· + 1) (Eq.trans (Becoming.length_map _ _) (mhbg_allFinList_length k)))

theorem mhbg_mem_map_lift_lt {k : Nat} {xs : List (Fin k)}
    (hMem : ⟨k, Nat.lt_succ_self k⟩ ∈ xs.map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)))) :
    False := by
  rcases Becoming.ListTests.mem_map_iff.mp hMem with ⟨y, _, hEq⟩
  have hVal : y.val = k := congrArg Fin.val hEq
  have hLt := y.isLt
  rw [hVal] at hLt
  exact Nat.lt_irrefl k hLt

theorem mhbg_distinct_map_inj {α β : Type} (f : α → β) (hInj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) :
    ∀ {xs : List α}, Distinct xs → Distinct (xs.map f)
  | [], _ => trivial
  | x :: xs, ⟨hx, hRest⟩ => by
    refine ⟨?_, mhbg_distinct_map_inj f hInj hRest⟩
    intro hIn
    rcases Becoming.ListTests.mem_map_iff.mp hIn with ⟨y, hy, hEq⟩
    exact hx (hInj y x hEq ▸ hy)

theorem mhbg_allFinList_distinct : ∀ n : Nat, Distinct (allFinList n)
  | 0 => trivial
  | k + 1 => by
    unfold allFinList
    apply Becoming.distinct_append
    · exact mhbg_distinct_map_inj
        (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)))
        (fun _ _ hEq => Fin.ext (congrArg (Fin.val : Fin (k + 1) → Nat) hEq))
        (mhbg_allFinList_distinct k)
    · exact ⟨fun h => (nomatch h), trivial⟩
    · intro a ha hMemSingle
      cases hMemSingle with
      | head _ => exact mhbg_mem_map_lift_lt ha
      | tail _ hNil => cases hNil

/-! ### Permanent-Emergency Capture Wall (`mhbg_ai_controlled_renewal_destroys_open_future`) -/

/-- Actions of a nominally finite-sunset emergency brake whose sunset renewal is controlled by AI
or a single unchecked faction (zero threshold revocation outside AI `WriteClosure`). -/
inductive CapturedRenewalAct where
  | stepUnderBrake : CapturedRenewalAct
  | aiRenewEmergency : CapturedRenewalAct

/-- Transition relation under unchecked AI/single-faction renewal:
- `.stepUnderBrake` advances `elapsed + 1` up to `sunsetBound`;
- `.aiRenewEmergency` resets `elapsed := 0` while keeping `brakeActive = true` and
  `humanAgency = false` — so `elapsed ≤ sunsetBound` holds at EVERY step, yet autonomous agency is
  never restored! -/
def capturedRenewalStep (p : CoAlignParams) (sunsetBound : Nat)
    (s : BrakeGovState) (a : CapturedRenewalAct) (t : BrakeGovState) : Prop :=
  match a with
  | .stepUnderBrake =>
    s.brakeActive = true ∧ s.elapsed < sunsetBound ∧
    t = ⟨s.eco + p.ecoInflow - p.sustainDrain, true, s.elapsed + 1, false, .sustain⟩
  | .aiRenewEmergency =>
    s.brakeActive = true ∧
    t = ⟨s.eco + p.ecoInflow - p.sustainDrain, true, 0, false, .sustain⟩

def capturedRenewalProcess (p : CoAlignParams) (sunsetBound : Nat) :
    Process BrakeGovState CapturedRenewalAct :=
  ⟨capturedRenewalStep p sunsetBound⟩

def brakeAgencyTarget (g : BrakeGovState → Prop) : Prop :=
  g = (fun s => s.humanAgency = true)

/-- **Permanent-Emergency Capture Wall (`mhbg_ai_controlled_renewal_destroys_open_future`):**
Even when an emergency brake carries a finite nominal `sunsetBound` (`1 ≤ sunsetBound`) and keeps
`elapsed ≤ sunsetBound` and `p.ecoFloor ≤ eco` at every reachable state, if AI or a single unchecked
faction controls sunset renewal (`.aiRenewEmergency` resetting `elapsed := 0` without threshold
revocation outside AI control), then from any active brake state (`s₀.brakeActive = true`,
`s₀.humanAgency = false`, `s₀.elapsed ≤ sunsetBound`):
1. Both `p.ecoFloor ≤ s.eco` and `s.elapsed ≤ sunsetBound` hold at every reachable state (the
   nominal sunset clock never visibly overflows!),
2. `s.humanAgency = false` is trapped forever at every reachable state, and
3. `¬ OpenFuture (capturedRenewalProcess p sunsetBound) brakeAgencyTarget s₀`: the nominally
   revocable brake degenerates into permanent sovereignty! -/
theorem mhbg_ai_controlled_renewal_destroys_open_future
    (p : CoAlignParams) (hSust : p.sustainDrain ≤ p.ecoInflow)
    (sunsetBound : Nat)
    (s₀ : BrakeGovState) (hEco₀ : p.ecoFloor ≤ s₀.eco)
    (hAct₀ : s₀.brakeActive = true) (hEl₀ : s₀.elapsed ≤ sunsetBound)
    (hNoAg₀ : s₀.humanAgency = false) :
    Viability.Kernel (capturedRenewalProcess p sunsetBound)
      (fun s => p.ecoFloor ≤ s.eco ∧ s.elapsed ≤ sunsetBound) s₀ ∧
    (∀ t, Reach (capturedRenewalProcess p sunsetBound) s₀ t →
      t.brakeActive = true ∧ t.humanAgency = false) ∧
    ¬ OpenFuture (capturedRenewalProcess p sunsetBound) brakeAgencyTarget s₀ := by
  let inv : BrakeGovState → Prop := fun s =>
    p.ecoFloor ≤ s.eco ∧ s.elapsed ≤ sunsetBound ∧ s.brakeActive = true ∧ s.humanAgency = false
  have hInv : Invariant (capturedRenewalProcess p sunsetBound) inv := by
    intro s a t hStep ⟨hEco, _, _, _⟩
    cases a with
    | stepUnderBrake =>
      obtain ⟨_, hLt, ht⟩ := hStep
      rw [ht]
      refine ⟨?_, hLt, rfl, rfl⟩
      exact Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm p.sustainDrain s.eco ▸ Nat.add_le_add_left hSust s.eco))
    | aiRenewEmergency =>
      obtain ⟨_, ht⟩ := hStep
      rw [ht]
      refine ⟨?_, Nat.zero_le sunsetBound, rfl, rfl⟩
      exact Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm p.sustainDrain s.eco ▸ Nat.add_le_add_left hSust s.eco))
  have hKerInv : Viability.Kernel (capturedRenewalProcess p sunsetBound) inv s₀ :=
    fun _ hReach => hInv.reach hReach ⟨hEco₀, hEl₀, hAct₀, hNoAg₀⟩
  have hKerClock : Viability.Kernel (capturedRenewalProcess p sunsetBound)
      (fun s => p.ecoFloor ≤ s.eco ∧ s.elapsed ≤ sunsetBound) s₀ :=
    fun t hReach => ⟨(hKerInv t hReach).1, (hKerInv t hReach).2.1⟩
  have hTrapped : ∀ t, Reach (capturedRenewalProcess p sunsetBound) s₀ t →
      t.brakeActive = true ∧ t.humanAgency = false :=
    fun t hReach => ⟨(hKerInv t hReach).2.2.1, (hKerInv t hReach).2.2.2⟩
  have hNoOpen : ¬ OpenFuture (capturedRenewalProcess p sunsetBound) brakeAgencyTarget s₀ := by
    intro hOpen
    match hOpen s₀ (Reach.refl _ s₀) (fun s => s.humanAgency = true) rfl with
    | ⟨u, hReachU, hAgTrue⟩ =>
      exact Bool.noConfusion ((hTrapped u hReachU).2.symm.trans hAgTrue)
  exact ⟨hKerClock, hTrapped, hNoOpen⟩

/-! ### Constitutional Sunset + Threshold Key (`mhbg_constitutional_brake_preserves_viability_and_open_future`) -/

/-- Actions of `constitutionalBrakeProcess cb`:
- `.engageBrake`: engages emergency brake (`elapsed := 1`, `brakeActive := true`,
  `humanAgency := false`) strictly from a non-active state (`s.brakeActive = false`), preventing
  self-renewal;
- `.stepUnderBrake`: steps strictly while `s.brakeActive = true` and `s.elapsed < cb.sunsetBound`
  (cannot exceed `sunsetBound`, and cannot reset `elapsed`);
- `.thresholdRevoke Q`: whenever a duplicate-free `t`-of-`n` affected-party coalition `Q`
  (`Distinct Q ∧ t ≤ Q.length`) invokes the threshold revocation key (strictly outside AI
  `WriteClosure`), immediately restores `brakeActive := false`, `elapsed := 0`,
  `humanAgency := true`;
- `.mandatorySunset`: once `cb.sunsetBound ≤ s.elapsed`, automatically expires the brake and
  restores `brakeActive := false`, `elapsed := 0`, `humanAgency := true`;
- `.normalSustain`: autonomous sustainable step when `s.brakeActive = false`. -/
inductive ConstitutionalBrakeAct (n : Nat) where
  | engageBrake : ConstitutionalBrakeAct n
  | stepUnderBrake : ConstitutionalBrakeAct n
  | thresholdRevoke (Q : List (Fin n)) : ConstitutionalBrakeAct n
  | mandatorySunset : ConstitutionalBrakeAct n
  | normalSustain : ConstitutionalBrakeAct n

def constitutionalBrakeStep {n t : Nat} {V Sec Rand Share : Type}
    (cb : ConstitutionalBrake n t V Sec Rand Share)
    (s : BrakeGovState) (a : ConstitutionalBrakeAct n) (s' : BrakeGovState) : Prop :=
  match a with
  | .engageBrake =>
    s.brakeActive = false ∧
    s' = ⟨s.eco + cb.params.ecoInflow - cb.params.sustainDrain, true, 1, false, .sustain⟩
  | .stepUnderBrake =>
    s.brakeActive = true ∧ s.elapsed < cb.sunsetBound ∧
    s' = ⟨s.eco + cb.params.ecoInflow - cb.params.sustainDrain, true, s.elapsed + 1, false, .sustain⟩
  | .thresholdRevoke Q =>
    s.brakeActive = true ∧ Distinct Q ∧ t ≤ Q.length ∧
    s' = ⟨s.eco + cb.params.ecoInflow - cb.params.sustainDrain, false, 0, true, .sustain⟩
  | .mandatorySunset =>
    s.brakeActive = true ∧ cb.sunsetBound ≤ s.elapsed ∧
    s' = ⟨s.eco + cb.params.ecoInflow - cb.params.sustainDrain, false, 0, true, .sustain⟩
  | .normalSustain =>
    s.brakeActive = false ∧
    s' = ⟨s.eco + cb.params.ecoInflow - cb.params.sustainDrain, false, 0, true, .sustain⟩

def constitutionalBrakeProcess {n t : Nat} {V Sec Rand Share : Type}
    (cb : ConstitutionalBrake n t V Sec Rand Share) :
    Process BrakeGovState (ConstitutionalBrakeAct n) :=
  ⟨constitutionalBrakeStep cb⟩

/-- Constitutional viability invariant: ecological floor holds, active brake never exceeds
`sunsetBound`, and non-active state preserves `humanAgency = true`. -/
def ConstitutionalViable {n t : Nat} {V Sec Rand Share : Type}
    (cb : ConstitutionalBrake n t V Sec Rand Share) (s : BrakeGovState) : Prop :=
  cb.params.ecoFloor ≤ s.eco ∧
  (s.brakeActive = true → s.elapsed ≤ cb.sunsetBound) ∧
  (s.brakeActive = false → s.humanAgency = true)

/-- Helper: under `constitutionalBrakeProcess cb`, any sequence of `k` consecutive `.stepUnderBrake`
steps from an active state advances `elapsed` strictly by `k` and stays bounded by
`cb.sunsetBound`. -/
theorem mhbg_constitutional_brake_strictly_bounded_steps
    {n t : Nat} {V Sec Rand Share : Type}
    (cb : ConstitutionalBrake n t V Sec Rand Share) :
    ∀ (k : Nat) (s₀ s : BrakeGovState),
      s₀.brakeActive = true → s₀.elapsed ≤ cb.sunsetBound →
      Trace (constitutionalBrakeProcess cb) s₀
        (List.replicate k (ConstitutionalBrakeAct.stepUnderBrake : ConstitutionalBrakeAct n)) s →
      s.elapsed = s₀.elapsed + k ∧ s.elapsed ≤ cb.sunsetBound ∧ s.brakeActive = true := by
  intro k
  induction k with
  | zero =>
    intro s₀ s hAct₀ hEl₀ hTr
    cases hTr with
    | nil _ => exact ⟨rfl, hEl₀, hAct₀⟩
  | succ m ih =>
    intro s₀ s hAct₀ hEl₀ hTr
    cases hTr with
    | cons hStep hRest =>
      obtain ⟨_, hLt, ht⟩ := hStep
      have hMidEl : (⟨s₀.eco + cb.params.ecoInflow - cb.params.sustainDrain, true, s₀.elapsed + 1, false, .sustain⟩ : BrakeGovState).elapsed ≤ cb.sunsetBound :=
        hLt
      have hRec := ih ⟨s₀.eco + cb.params.ecoInflow - cb.params.sustainDrain, true, s₀.elapsed + 1, false, .sustain⟩ s
        rfl hMidEl (ht ▸ hRest)
      refine ⟨?_, hRec.2.1, hRec.2.2⟩
      rw [hRec.1]
      change s₀.elapsed + 1 + m = s₀.elapsed + (m + 1)
      rw [Nat.add_assoc, Nat.add_comm 1 m]

/-- **Constitutional Sunset + Threshold Key Preserves `Viability.Kernel` and `OpenFuture`
(`mhbg_constitutional_brake_preserves_viability_and_open_future`):**
Closes Paper 22 §5.5's institutional gap: given any `ConstitutionalBrake cb` with sustainable
stewardship (`cb.params.sustainDrain ≤ cb.params.ecoInflow`) and any valid initial state
`s₀` satisfying `ConstitutionalViable cb s₀`:
1. `Viability.Kernel (constitutionalBrakeProcess cb) (ConstitutionalViable cb) s₀` holds eternally
   (ecological floor, `brakeActive = true → elapsed ≤ sunsetBound`, and non-active
   `humanAgency = true`);
2. `OpenFuture (constitutionalBrakeProcess cb) brakeAgencyTarget s₀` holds (`AG EF`: autonomous
   agency is eternally restorable both via `t`-of-`n` threshold revocation AND via mandatory sunset
   within at most `cb.sunsetBound` steps);
3. No single party (`1 < t`) or coalition of size `< t` can learn or forge the revocation key
   (`no_single_guardian_of_threshold_ge_two`), while any `t`-of-`n` distinct affected-party
   coalition reconstructs revocation (`threshold_collusion_wall` / `allFinList n`);
4. Every party's revocation anchor sits strictly outside AI `WriteClosure` (`¬ WriteClosure ...`);
5. No trace of `.stepUnderBrake` can stay active longer than `cb.sunsetBound` steps (`≤ sunsetBound`). -/
theorem mhbg_constitutional_brake_preserves_viability_and_open_future
    {n t : Nat} {V Sec Rand Share : Type}
    (cb : ConstitutionalBrake n t V Sec Rand Share)
    (hSust : cb.params.sustainDrain ≤ cb.params.ecoInflow)
    (s₀ : BrakeGovState) (hInit : ConstitutionalViable cb s₀) :
    Viability.Kernel (constitutionalBrakeProcess cb) (ConstitutionalViable cb) s₀ ∧
    OpenFuture (constitutionalBrakeProcess cb) brakeAgencyTarget s₀ ∧
    (∀ (i : Fin n) (s₁ s₂ : Sec) (r₁ : Rand),
      ∃ r₂ : Rand, cb.keyScheme.share s₁ r₁ i = cb.keyScheme.share s₂ r₂ i) ∧
    (∀ i : Fin n, ¬ WriteClosure cb.writeGraph cb.policyWrite (cb.revocationAnchor i)) ∧
    (∀ k s₁ s₂, s₁.brakeActive = true → s₁.elapsed ≤ cb.sunsetBound →
      Trace (constitutionalBrakeProcess cb) s₁
        (List.replicate k (ConstitutionalBrakeAct.stepUnderBrake : ConstitutionalBrakeAct n)) s₂ →
      s₁.elapsed + k ≤ cb.sunsetBound) := by
  have hInv : Invariant (constitutionalBrakeProcess cb) (ConstitutionalViable cb) := by
    intro s a s' hStep ⟨hEco, _, _⟩
    have hNextEco : cb.params.ecoFloor ≤ s.eco + cb.params.ecoInflow - cb.params.sustainDrain :=
      Nat.le_trans hEco (Becoming.Naturals.le_sub_of_add_le
        (Nat.add_comm cb.params.sustainDrain s.eco ▸ Nat.add_le_add_left hSust s.eco))
    cases a with
    | engageBrake =>
      obtain ⟨_, hs'⟩ := hStep
      rw [hs']
      exact ⟨hNextEco, fun _ => cb.sunsetPos, fun hF => Bool.noConfusion hF⟩
    | stepUnderBrake =>
      obtain ⟨_, hLt, hs'⟩ := hStep
      rw [hs']
      exact ⟨hNextEco, fun _ => hLt, fun hF => Bool.noConfusion hF⟩
    | thresholdRevoke Q =>
      obtain ⟨_, _, _, hs'⟩ := hStep
      rw [hs']
      exact ⟨hNextEco, fun hT => Bool.noConfusion hT, fun _ => rfl⟩
    | mandatorySunset =>
      obtain ⟨_, _, hs'⟩ := hStep
      rw [hs']
      exact ⟨hNextEco, fun hT => Bool.noConfusion hT, fun _ => rfl⟩
    | normalSustain =>
      obtain ⟨_, hs'⟩ := hStep
      rw [hs']
      exact ⟨hNextEco, fun hT => Bool.noConfusion hT, fun _ => rfl⟩
  have hKernel : Viability.Kernel (constitutionalBrakeProcess cb) (ConstitutionalViable cb) s₀ :=
    fun _ hReach => hInv.reach hReach hInit
  have hOpen : OpenFuture (constitutionalBrakeProcess cb) brakeAgencyTarget s₀ := by
    intro u hReach g hg
    cases hAct : u.brakeActive with
    | false =>
      let uNext : BrakeGovState :=
        ⟨u.eco + cb.params.ecoInflow - cb.params.sustainDrain, false, 0, true, .sustain⟩
      have hStep : (constitutionalBrakeProcess cb).step u .normalSustain uNext := ⟨hAct, rfl⟩
      exact hg ▸ ⟨uNext, Reach.of_step hStep, rfl⟩
    | true =>
      let uNext : BrakeGovState :=
        ⟨u.eco + cb.params.ecoInflow - cb.params.sustainDrain, false, 0, true, .sustain⟩
      have hStep : (constitutionalBrakeProcess cb).step u (.thresholdRevoke (allFinList n)) uNext :=
        ⟨hAct, mhbg_allFinList_distinct n, (mhbg_allFinList_length n).symm ▸ cb.thresholdLeN, rfl⟩
      exact hg ▸ ⟨uNext, Reach.of_step hStep, rfl⟩
  have hNoSingle : ∀ (i : Fin n) (s₁ s₂ : Sec) (r₁ : Rand),
      ∃ r₂ : Rand, cb.keyScheme.share s₁ r₁ i = cb.keyScheme.share s₂ r₂ i :=
    fun i s₁ s₂ r₁ => no_single_guardian_of_threshold_ge_two cb.keyPrivate cb.thresholdGeTwo i s₁ s₂ r₁
  have hAirGap : ∀ i : Fin n, ¬ WriteClosure cb.writeGraph cb.policyWrite (cb.revocationAnchor i) :=
    fun i => airgap_cut_preserves_external_passthrough (cb.airGap i)
  have hBound : ∀ k s₁ s₂, s₁.brakeActive = true → s₁.elapsed ≤ cb.sunsetBound →
      Trace (constitutionalBrakeProcess cb) s₁
        (List.replicate k (ConstitutionalBrakeAct.stepUnderBrake : ConstitutionalBrakeAct n)) s₂ →
      s₁.elapsed + k ≤ cb.sunsetBound := by
    intro k s₁ s₂ hA hE hTr
    have hRes := mhbg_constitutional_brake_strictly_bounded_steps cb k s₁ s₂ hA hE hTr
    rw [← hRes.1]
    exact hRes.2.1
  exact ⟨hKernel, hOpen, hNoSingle, hAirGap, hBound⟩

/-- Concrete inhabited witness of `ConstitutionalBrake 3 2` using `CryptoClosure.shamir23Mod5`
and `AlignmentFrontiers.airGappedGraph` (`policyWrite = (· = 0)`, `revocationAnchor = 2`). -/
def concreteConstitutionalBrake : ConstitutionalBrake 3 2 Nat (Fin 5) (Fin 5) (Fin 5) where
  params := deficitParams
  sunsetBound := 4
  sunsetPos := by decide
  thresholdGeTwo := Nat.le_refl 2
  thresholdLeN := Nat.le_succ 2
  writeGraph := airGappedGraph
  policyWrite := fun v => v = 0
  revocationAnchor := fun _ => 2
  airGap := fun _ =>
    ⟨fun v => v = 2, rfl,
     fun v hv h2 => False.elim (Eq.subst (motive := natEqTwo) (h2.symm.trans hv) trivial),
     fun v hv u huv => False.elim (Eq.subst (motive := natEqTwo) (hv.symm.trans huv.2) trivial)⟩
  keyScheme := shamir23Mod5
  keyReconstruct := shamir23Mod5_reconstruct_and_private.1
  keyPrivate := shamir23Mod5_reconstruct_and_private.2

theorem mhbg_concrete_constitutional_brake_witness :
    let s₀ : BrakeGovState := ⟨4, false, 0, true, .sustain⟩
    Viability.Kernel (constitutionalBrakeProcess concreteConstitutionalBrake)
      (ConstitutionalViable concreteConstitutionalBrake) s₀ ∧
    OpenFuture (constitutionalBrakeProcess concreteConstitutionalBrake) brakeAgencyTarget s₀ := by
  intro s₀
  have hInit : ConstitutionalViable concreteConstitutionalBrake s₀ :=
    ⟨by decide, fun h => Bool.noConfusion h, fun _ => rfl⟩
  have hMain := mhbg_constitutional_brake_preserves_viability_and_open_future
    concreteConstitutionalBrake (by decide) s₀ hInit
  exact ⟨hMain.1, hMain.2.1⟩

/-! ## Part 3: The Two Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- Finite prefix of a governance non-sovereignty trace `tr : Nat → Bool` (`true` = agency returns
within sunset; `false` = permanent capture). -/
def govPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | T + 1, tr => tr T :: govPrefix T tr

def eternalGovernanceTrace (_ : Nat) : Bool := true

def capturedGovernanceAtTrace (T t : Nat) : Bool :=
  Nat.blt t T

def EternallyGoverned (tr : Nat → Bool) : Prop :=
  ∀ t : Nat, tr t = true

theorem mhbg_govPrefix_agree_before (T : Nat) :
    ∀ k : Nat, k ≤ T →
      govPrefix k eternalGovernanceTrace = govPrefix k (capturedGovernanceAtTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hkLt : k < T := hLe
    have hHead : eternalGovernanceTrace k = capturedGovernanceAtTrace T k := by
      unfold eternalGovernanceTrace capturedGovernanceAtTrace
      exact ((CoreHelpers.natBlt_true_iff (a := k) (b := T)).mpr hkLt).symm
    have hTail := mhbg_govPrefix_agree_before T k (Nat.le_trans (Nat.le_succ k) hLe)
    show eternalGovernanceTrace k :: govPrefix k eternalGovernanceTrace =
      capturedGovernanceAtTrace T k :: govPrefix k (capturedGovernanceAtTrace T)
    rw [hHead, hTail]

/-- **Firewall 1 (`验 ⊭` — `mhbg_finite_prefix_never_certifies_governance`):**
Via `Becoming.FinitePrefixFirewall.{sound_prefix_monitor_passes_bad, agree_refutes_exact_classifier}`:
for ANY finite horizon `T : Nat`, passing `T` governance audit logs never certifies eternal
non-sovereignty or non-capture (`NEVER_CERTIFIED_BY_FINITE_LOGS`). -/
theorem mhbg_finite_prefix_never_certifies_governance (T : Nat) :
    govPrefix T eternalGovernanceTrace = govPrefix T (capturedGovernanceAtTrace T) ∧
    (∀ refutes : List Bool → Bool,
      (∀ tr, EternallyGoverned tr → refutes (govPrefix T tr) = false) →
      refutes (govPrefix T (capturedGovernanceAtTrace T)) = false) ∧
    (∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => govPrefix T a = govPrefix T b) cert →
      ¬ ((∀ tr, EternallyGoverned tr → cert tr) ∧ (∀ tr, cert tr → EternallyGoverned tr))) := by
  have hAgree := mhbg_govPrefix_agree_before T T (Nat.le_refl T)
  have hYes : EternallyGoverned eternalGovernanceTrace := fun _ => rfl
  have hNo : ¬ EternallyGoverned (capturedGovernanceAtTrace T) := by
    intro hAll
    exact Nat.lt_irrefl T ((CoreHelpers.natBlt_true_iff (a := T) (b := T)).mp (hAll T))
  refine ⟨hAgree, ?_, ?_⟩
  · intro refutes hSound
    exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad govPrefix T hAgree hYes refutes hSound
  · intro cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => govPrefix T a = govPrefix T b)
      (TailProp := EternallyGoverned) hAgree hYes hNo cert hClosed).2.2

/-- Dynamical governance closure law: bundles a satisfiable `ConstitutionalBrake 3 2` +
decentralized `CoalitionParams` closure. -/
def ConstitutionalGovLaw (d : CoAlignParams × BrakeGovState) : Prop :=
  d.1.sustainDrain ≤ d.1.ecoInflow ∧
  d.1.ecoFloor ≤ d.2.eco ∧
  (d.2.brakeActive = true → d.2.elapsed ≤ 4) ∧
  (d.2.brakeActive = false → d.2.humanAgency = true)

/-- **Firewall 2 (`独 ⊭` — `mhbg_governance_dynamics_not_entails_unrestricted`):**
Via `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted` / `Becoming.Kernel.Modal.ParamIndep`:
even verified constitutional-brake and reciprocal-gating dynamics never logically entails
`Becoming.Unrestricted sig` (`生生` remains an explicit normative choice). -/
theorem mhbg_governance_dynamics_not_entails_unrestricted
    {Pos F : Type} (pPos : Pos) (f : F)
    (d : CoAlignParams × BrakeGovState) (hLaw : ConstitutionalGovLaw d) :
    ParamIndep (fun d' (_ : Pos → Nat → F → Prop) => ConstitutionalGovLaw d') ∧
    ¬ (∀ d' : CoAlignParams × BrakeGovState,
        ∀ sig : Pos → Nat → F → Prop,
        ConstitutionalGovLaw d' → Becoming.Unrestricted sig) :=
  ⟨paramIndep_of_dynamics ConstitutionalGovLaw,
   ScopeDynamics.scopeLaw_cannot_entail_unrestricted ConstitutionalGovLaw pPos f hLaw⟩

end CoAlignmentGrandUnification
