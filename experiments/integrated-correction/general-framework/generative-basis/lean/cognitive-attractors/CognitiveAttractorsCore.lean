import Becoming.Kernel.Modal
import Becoming.ClosedCapture
import Becoming.RelativePosition
import Becoming.PremiseRecognition
import Becoming.EvaluativeIndependence
import GenerativeViability.Core
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Cognitive & Social Attractors — Zero-Axiom Mechanistic Core (`CognitiveAttractorsCore`)

3 December 2026 (Row `EA2`). Pure `0`-axiom (`authored_axioms = []`) L1 relational & constructive
core formalizing explicit mechanisms of bounded cognitive and social attractors—and how shared
resource, social-comparison, and perspective-tracking dynamics split into live pass-through
attractors versus locked, spiteful, or self-sealing attractors (empirical and AI mappings stand
separately at Stratum 2):

1. **Joy / Sufficiency (`够`) vs. Hedonic Neutral Trap vs. Craving Ratchet (`贪` / Six Desires) (§1):**
   - Single shared resource-conservation plant `SufficiencyState := { ref, res }` with three
     reference-update modes (`liveJoySufficiency`, `hedonicNeutralTrap`, `cravingRatchet`):
     - `live_joy_sufficiency_stays_viable_with_headroom`: under `floor ≤ r₀` and `rBase < renew`,
       preserves `Viability.Kernel` (`floor ≤ res`) AND `OpenFuture` for `headroomTarget floor margin`
       for ANY `margin : Nat`.
     - `hedonic_neutral_trap_lacks_headroom`: under `floor ≤ r₀` and `r₀ < floor + margin`, stays
       inside `Viability.Kernel` yet provably FAILS `OpenFuture` for `headroomTarget floor margin`
       (exact separation of flat survival vs. flourishing joy).
     - `craving_ratchet_drains_any_finite_renewal`: under `0 < floor` and `0 < stepUp`, outruns
       ANY finite renewal `renew`, hitting `res = 0 < floor` at explicit `T = renew + (r₀ + renew * renew)`
       and refuting BOTH `Viability.Kernel` and `OpenFuture`.
     - `joy_vs_craving_ratchet_three_way_separation`: unified 3-way separation on the SAME initial
       state `⟨rBase, r₀⟩` (see theorem docstring for exact hypotheses).
     - `desire_loop_locks_when_reading_craving_share`: direct join to `Becoming.ClosedCapture.lock_outlives_loss`
       and `turned_by_loss`.
2. **Benign Emulation (`见贤思齐`) vs. Passive Resentment vs. Malicious Envy (`妒`) & Relative-Position Blindness (§2):**
   - `positional_zero_sum_and_level_blindness`: direct join to `Becoming.RelativePosition.not_all_rise`,
     `rise_needs_fall`, `keeps_add`, `Race.greatest_ends`, and `RaceWithin.same_positions_apart`.
   - `positional_score_prefers_sabotage_over_mutual_growth`: difference-free exact `Nat` positional
     preference `PosBetter` strictly prefers spiteful sabotage `(sA - cSelf, sB - cOther)` over
     mutual growth `(sA + g, sB + g + 1)` under `cSelf < cOther`, `cSelf ≤ sA`, and `cOther ≤ sB`,
     even though joint reserve strictly decreases.
   - Shared two-agent plant `EnvyState := { skillA, skillB, resA, resB }` with three modes
     (`benignEmulation`, `passiveResentment`, `maliciousEnvy`):
     - `benign_emulation_preserves_joint_viability_and_skill_catchup`,
     - `malicious_envy_sabotage_crashes_both_reserves`,
     - `emulation_vs_malicious_envy_three_way_separation`.
3. **Recursive Theory of Mind (ToM): Perspective Tracking, Depth Budget Sandwich, Self-Sealing Paranoia (`疑心生暗鬼`), & Machiavellian ToM Firewall (§3):**
   - `tom_router_preserves_gfp_core`, `egocentric_tom0_blinds_false_belief_coordination`, and
     `first_order_tom_preserves_coordination_gfp`: concrete 4-state `ToMWorld` showing 0th-order
     egocentrism (`encode w := w.ownObs`) refutes every sound-and-complete closed certificate for
     `ViabCore` (`agree_refutes_closed_cert`) and fails false-belief coordination, while 1st-order
     `firstOrderToMRouter` preserves `ViabCore` (`Gfp`) eternally and repairs false belief in 1 step.
   - `tom_nesting_depth_sweet_spot`: joins `GenerativeViability.Core.boundary_sweet_spot_sandwich`
     on 4 social-belief micro-states (`floor = 1`, `R_max = 4`), proving `1 < 2 < 4` with viable
     1st-order ToM partition (`≤ 4`).
   - `open_inquiry_clears_false_suspicion_and_stays_viable`,
     `sealed_paranoia_closes_inquiry_and_drains_to_zero`, and
     `paranoia_vs_open_inquiry_three_way_separation`: shared `MentalizingState` separating
     `openInquiryToM`, `passiveSuspicion`, and `sealedParanoia` (`疑心生暗鬼`).
   - `machiavellian_tom_accuracy_never_entails_care`: concrete `SocialOutcome` pairing
     `cooperativeToMPolicy` and `machiavellianToMPolicy` (BOTH keeping `tomAccurate = true` and
     `egoRes ≥ floor` eternally) directly with `EvaluativeIndependence.Independent.not_entails`.
4. **Firewalls 1 & 2 and Unified L1 Cognitive Master Theorem (§4):**
   - `cognitive_firewall1_finite_calm_never_certifies` (`Becoming.PremiseRecognition`),
   - `cognitive_firewall2_dynamics_never_entail_normative_care` (`EvaluativeIndependence.Independent.not_entails`),
   - `cognitive_core_master_theorem`.

All authored declarations use strictly `0` axioms (`[]`).
-/

namespace CognitiveAttractors

open Becoming
open Becoming.EndogenousHeadroomDP
open Becoming.Kernel.Modal
open Generative
open GenerativeViability
open ConstructiveSynthesis.ReflectiveCapture

/-! ## §0. Shared Deterministic Process & Orbit Primitives -/

/-- Deterministic single-step `Generative.Process` induced by any transition function `step : S → S`. -/
def detProcess {S : Type} (step : S → S) : Process S Unit :=
  ⟨fun s _ t => t = step s⟩

/-- Discrete orbit generated by iterating `step : S → S` from `s₀`. -/
def detOrbit {S : Type} (step : S → S) (s₀ : S) : Nat → S
  | 0 => s₀
  | t + 1 => step (detOrbit step s₀ t)

/-- Shifting a deterministic orbit start by one step. -/
theorem det_orbit_shift {S : Type} (step : S → S) (s₀ : S) :
    ∀ t : Nat, detOrbit step s₀ (t + 1) = detOrbit step (step s₀) t
  | 0 => rfl
  | k + 1 => congrArg step (det_orbit_shift step s₀ k)

/-- Splitting a deterministic orbit at intermediate step `t`. -/
theorem det_orbit_add {S : Type} (step : S → S) (s₀ : S) (t : Nat) :
    ∀ k : Nat, detOrbit step s₀ (t + k) = detOrbit step (detOrbit step s₀ t) k
  | 0 => rfl
  | k + 1 => congrArg step (det_orbit_add step s₀ t k)

/-- Reachability under a deterministic single-step process coincides with lying on its orbit. -/
theorem reach_det_iff_orbit {S : Type} (step : S → S) (s₀ s : S) :
    Reach (detProcess step) s₀ s ↔ ∃ t : Nat, detOrbit step s₀ t = s := by
  constructor
  · intro ⟨as, hTr⟩
    induction hTr with
    | nil _ => exact ⟨0, rfl⟩
    | cons hStep _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1, ?_⟩
      rw [det_orbit_shift]
      have hEq : step _ = _ := hStep.symm
      rw [hEq]
      exact ht
  · intro ⟨t, ht⟩
    cases ht
    induction t with
    | zero => exact Reach.refl (detProcess step) s₀
    | succ _ ih => exact Reach.trans ih (Reach.of_step (a := ()) rfl)

/-! ## §1. Joy / Sufficiency (`够`) vs. Hedonic Neutral Trap vs. Craving Ratchet (`贪` / Six Desires) -/

/-- Shared discrete plant state for desire and sufficiency dynamics: internal reference level `ref`
and sustaining reserve `res`. -/
structure SufficiencyState where
  ref : Nat
  res : Nat

/-- Three reference-update modes sharing one resource-conservation law `(res + renew) - draw`:
- `liveJoySufficiency`: anchors `ref` to sustainable baseline `rBase < renew`, accumulating headroom;
- `hedonicNeutralTrap`: adapts `ref` immediately to `renew`, consuming 100% of renewal each step;
- `cravingRatchet`: ratchets `ref` upward by `stepUp > 0` every step until draw exceeds `renew`. -/
inductive DesireMode where
  | liveJoySufficiency
  | hedonicNeutralTrap
  | cravingRatchet

/-- Single shared resource-conserving transition across all three desire modes. -/
def desireStep (mode : DesireMode) (renew rBase stepUp : Nat)
    (s : SufficiencyState) : SufficiencyState :=
  match mode with
  | .liveJoySufficiency => ⟨rBase, (s.res + renew) - rBase⟩
  | .hedonicNeutralTrap => ⟨renew, (s.res + renew) - renew⟩
  | .cravingRatchet => ⟨s.ref + stepUp, (s.res + renew) - (s.ref + stepUp)⟩

/-- Deterministic process induced by `desireStep`. -/
abbrev desireProcess (mode : DesireMode) (renew rBase stepUp : Nat) :
    Process SufficiencyState Unit :=
  detProcess (desireStep mode renew rBase stepUp)

/-- Orbit of `desireStep` starting from `s₀`. -/
abbrev desireOrbit (mode : DesireMode) (renew rBase stepUp : Nat)
    (s₀ : SufficiencyState) (t : Nat) : SufficiencyState :=
  detOrbit (desireStep mode renew rBase stepUp) s₀ t

/-- Target family demanding reachable generosity/exploration headroom `floor + margin ≤ s.res`. -/
def headroomTarget (floor margin : Nat) (g : SufficiencyState → Prop) : Prop :=
  g = fun s => floor + margin ≤ s.res

/-- Exact orbit formula for `liveJoySufficiency` when `rBase ≤ renew`. -/
theorem live_joy_orbit_eq (renew rBase stepUp r₀ : Nat) (hLe : rBase ≤ renew) :
    ∀ t : Nat,
      desireOrbit .liveJoySufficiency renew rBase stepUp ⟨rBase, r₀⟩ t =
        ⟨rBase, r₀ + t * (renew - rBase)⟩
  | 0 => by
    show (⟨rBase, r₀⟩ : SufficiencyState) = ⟨rBase, r₀ + 0 * (renew - rBase)⟩
    rw [Nat.zero_mul, Nat.add_zero]
  | k + 1 => by
    show desireStep .liveJoySufficiency renew rBase stepUp
        (desireOrbit .liveJoySufficiency renew rBase stepUp ⟨rBase, r₀⟩ k) =
      ⟨rBase, r₀ + (k + 1) * (renew - rBase)⟩
    rw [live_joy_orbit_eq renew rBase stepUp r₀ hLe k]
    show (⟨rBase, (r₀ + k * (renew - rBase) + renew) - rBase⟩ : SufficiencyState) =
      ⟨rBase, r₀ + (k + 1) * (renew - rBase)⟩
    have hSub : (r₀ + k * (renew - rBase) + renew) - rBase =
        r₀ + k * (renew - rBase) + (renew - rBase) := by
      have hRenew : renew = (renew - rBase) + rBase := (Becoming.Naturals.sub_add_cancel hLe).symm
      calc (r₀ + k * (renew - rBase) + renew) - rBase
          = (r₀ + k * (renew - rBase) + ((renew - rBase) + rBase)) - rBase := by rw [← hRenew]
        _ = ((r₀ + k * (renew - rBase) + (renew - rBase)) + rBase) - rBase := by
            rw [← Nat.add_assoc (r₀ + k * (renew - rBase)) (renew - rBase) rBase]
        _ = r₀ + k * (renew - rBase) + (renew - rBase) := Becoming.Naturals.add_sub_cancel _ rBase
    rw [hSub, Nat.add_assoc, ← Nat.succ_mul]

/-- Helper: under `cravingRatchet` with `0 < stepUp`, reserve hits `0` at explicit
`T = renew + (r₀ + renew * renew)` and stays `0` at every subsequent step `T + m`. -/
theorem craving_ratchet_zero_after (renew rBase stepUp ref₀ r₀ : Nat) (hUp : 0 < stepUp) :
    ∀ m : Nat,
      (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩
        (renew + (r₀ + renew * renew) + m)).res = 0 := by
  have hRef : ∀ t : Nat,
      (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ t).ref = ref₀ + t * stepUp := by
    intro t
    induction t with
    | zero =>
      show ref₀ = ref₀ + 0 * stepUp
      rw [Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
      show (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ k).ref + stepUp =
        ref₀ + (k + 1) * stepUp
      rw [ih, Nat.add_assoc, ← Nat.succ_mul]
  have hUpper : ∀ t : Nat,
      (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ t).res ≤ r₀ + t * renew := by
    intro t
    induction t with
    | zero =>
      show r₀ ≤ r₀ + 0 * renew
      rw [Nat.zero_mul, Nat.add_zero]
      exact Nat.le_refl r₀
    | succ k ih =>
      show ((desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ k).res + renew) -
          ((desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ k).ref + stepUp) ≤
        r₀ + (k + 1) * renew
      have h1 : ((desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ k).res + renew) -
          ((desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ k).ref + stepUp) ≤
          (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ k).res + renew :=
        Nat.sub_le _ _
      have h2 : (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ k).res + renew ≤
          (r₀ + k * renew) + renew := Nat.add_le_add_right ih renew
      have h3 : (r₀ + k * renew) + renew = r₀ + (k + 1) * renew := by
        rw [Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_eq h3))
  have hDrawPast : ∀ k : Nat,
      renew + 1 ≤ (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + k)).ref + stepUp := by
    intro k
    rw [hRef (renew + k)]
    have hMul : renew + 1 ≤ (renew + k) * stepUp + stepUp := by
      have hStep1 : renew + k + 1 ≤ (renew + k + 1) * stepUp := by
        have hm := Nat.mul_le_mul_left (renew + k + 1) hUp
        rw [Nat.mul_one] at hm
        exact hm
      have hLe : renew + 1 ≤ renew + k + 1 := by
        rw [Nat.add_right_comm]
        exact Nat.le_add_right (renew + 1) k
      have hSucc : (renew + k + 1) * stepUp = (renew + k) * stepUp + stepUp :=
        Nat.succ_mul (renew + k) stepUp
      exact Nat.le_trans hLe (Nat.le_trans hStep1 (Nat.le_of_eq hSucc))
    rw [Nat.add_assoc]
    exact Nat.le_trans hMul (Nat.le_add_left _ ref₀)
  have hSubLeft : ∀ a b c : Nat, a ≤ b → c - b ≤ c - a := by
    intro a b c hab
    obtain ⟨d, hd⟩ := Becoming.le_dest hab
    rw [hd, ← Becoming.Naturals.sub_sub]
    exact Nat.sub_le (c - a) d
  have hStepDrop : ∀ k : Nat,
      (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + (k + 1))).res ≤
        (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + k)).res - 1 := by
    intro k
    show ((desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + k)).res + renew) -
        ((desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + k)).ref + stepUp) ≤
      (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + k)).res - 1
    have hLeSub := hSubLeft (renew + 1)
      ((desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + k)).ref + stepUp)
      ((desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + k)).res + renew)
      (hDrawPast k)
    have hSimp :
        ((desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + k)).res + renew) -
          (renew + 1) =
        (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + k)).res - 1 := by
      rw [← Becoming.Naturals.sub_sub, Becoming.Naturals.add_sub_cancel]
    exact Nat.le_trans hLeSub (Nat.le_of_eq hSimp)
  have hDrop : ∀ k : Nat,
      (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (renew + k)).res ≤
        (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ renew).res - k := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, Nat.sub_zero]
      exact Nat.le_refl _
    | succ j ih =>
      have h1 := hStepDrop j
      have h2 := PremiseRecognition.sub_le_sub_right_nat ih 1
      rw [Becoming.Naturals.sub_sub] at h2
      exact Nat.le_trans h1 h2
  intro m
  have hRew : renew + (r₀ + renew * renew) + m = renew + ((r₀ + renew * renew) + m) :=
    Nat.add_assoc renew (r₀ + renew * renew) m
  rw [hRew]
  have hBound := hDrop ((r₀ + renew * renew) + m)
  have hLe : (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ renew).res ≤
      (r₀ + renew * renew) + m :=
    Nat.le_trans (hUpper renew) (Nat.le_add_right (r₀ + renew * renew) m)
  have hZero : (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ renew).res -
      ((r₀ + renew * renew) + m) = 0 := Becoming.sub_eq_zero_of_le hLe
  have hLe0 := Nat.le_trans hBound (Nat.le_of_eq hZero)
  cases hRes : (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩
      (renew + (r₀ + renew * renew + m))).res with
  | zero => rfl
  | succ n =>
    rw [hRes] at hLe0
    exact False.elim (Nat.not_succ_le_zero n hLe0)

/-- **Theorem 1.1 (`live_joy_sufficiency_stays_viable_with_headroom`):**
Under `floor ≤ r₀` and sustainable baseline `rBase < renew`, `liveJoySufficiency` keeps `ref = rBase`
eternally, preserves `Viability.Kernel` (`floor ≤ res`), and preserves `OpenFuture` for
`headroomTarget floor margin` for ANY `margin : Nat`. -/
theorem live_joy_sufficiency_stays_viable_with_headroom
    (floor renew rBase stepUp r₀ margin : Nat)
    (hFloor : floor ≤ r₀) (hSust : rBase < renew) :
    Viability.Kernel (desireProcess .liveJoySufficiency renew rBase stepUp)
      (fun s => floor ≤ s.res) ⟨rBase, r₀⟩ ∧
    OpenFuture (desireProcess .liveJoySufficiency renew rBase stepUp)
      (headroomTarget floor margin) ⟨rBase, r₀⟩ ∧
    (∀ t : Nat,
      (desireOrbit .liveJoySufficiency renew rBase stepUp ⟨rBase, r₀⟩ t).ref = rBase) := by
  have hLe : rBase ≤ renew := Nat.le_of_lt hSust
  have hSurpPos : 1 ≤ renew - rBase := by
    have hAdd : rBase + 1 ≤ renew := hSust
    exact Becoming.Naturals.le_sub_of_add_le hAdd
  refine ⟨?_, ?_, ?_⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨rBase, r₀⟩ s).mp hReach
    rw [← ht]
    change floor ≤ (desireOrbit .liveJoySufficiency renew rBase stepUp ⟨rBase, r₀⟩ t).res
    rw [live_joy_orbit_eq renew rBase stepUp r₀ hLe t]
    exact Nat.le_trans hFloor (Nat.le_add_right r₀ (t * (renew - rBase)))
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨rBase, r₀⟩ s).mp hReach
    let k := floor + margin
    refine ⟨desireOrbit .liveJoySufficiency renew rBase stepUp ⟨rBase, r₀⟩ (t + k), ?_, ?_⟩
    · rw [← ht]
      apply (reach_det_iff_orbit _ _ _).mpr
      exact ⟨k, (det_orbit_add (desireStep .liveJoySufficiency renew rBase stepUp) ⟨rBase, r₀⟩ t k).symm⟩
    · rw [live_joy_orbit_eq renew rBase stepUp r₀ hLe (t + k)]
      show floor + margin ≤ r₀ + (t + (floor + margin)) * (renew - rBase)
      have hMul : floor + margin ≤ (t + (floor + margin)) * (renew - rBase) := by
        have h1 : floor + margin ≤ t + (floor + margin) := Nat.le_add_left (floor + margin) t
        have h2 : (t + (floor + margin)) * 1 ≤ (t + (floor + margin)) * (renew - rBase) :=
          Nat.mul_le_mul_left (t + (floor + margin)) hSurpPos
        rw [Nat.mul_one] at h2
        exact Nat.le_trans h1 h2
      exact Nat.le_trans hMul (Nat.le_add_left _ r₀)
  · intro t
    rw [live_joy_orbit_eq renew rBase stepUp r₀ hLe t]

/-- **Theorem 1.2 (`hedonic_neutral_trap_lacks_headroom`):**
Under `floor ≤ r₀` and `r₀ < floor + margin`, `hedonicNeutralTrap` survives inside
`Viability.Kernel` (`floor ≤ res`) yet keeps reserve frozen at `r₀` and provably FAILS
`OpenFuture` for `headroomTarget floor margin` (exact separation of flat survival vs. flourishing). -/
theorem hedonic_neutral_trap_lacks_headroom
    (floor renew rBase stepUp ref₀ r₀ margin : Nat)
    (hFloor : floor ≤ r₀) (hShort : r₀ < floor + margin) :
    Viability.Kernel (desireProcess .hedonicNeutralTrap renew rBase stepUp)
      (fun s => floor ≤ s.res) ⟨ref₀, r₀⟩ ∧
    (∀ t : Nat,
      (desireOrbit .hedonicNeutralTrap renew rBase stepUp ⟨ref₀, r₀⟩ t).res = r₀) ∧
    ¬ OpenFuture (desireProcess .hedonicNeutralTrap renew rBase stepUp)
      (headroomTarget floor margin) ⟨ref₀, r₀⟩ := by
  have hRes : ∀ t : Nat,
      (desireOrbit .hedonicNeutralTrap renew rBase stepUp ⟨ref₀, r₀⟩ t).res = r₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show ((desireOrbit .hedonicNeutralTrap renew rBase stepUp ⟨ref₀, r₀⟩ k).res + renew) - renew = r₀
      rw [ih, Becoming.Naturals.add_sub_cancel]
  refine ⟨?_, hRes, ?_⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨ref₀, r₀⟩ s).mp hReach
    rw [← ht]
    change floor ≤ (desireOrbit .hedonicNeutralTrap renew rBase stepUp ⟨ref₀, r₀⟩ t).res
    rw [hRes t]
    exact hFloor
  · intro hOpen
    obtain ⟨u, hReach, hu⟩ := hOpen ⟨ref₀, r₀⟩
      (Reach.refl (desireProcess .hedonicNeutralTrap renew rBase stepUp) ⟨ref₀, r₀⟩) _ rfl
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨ref₀, r₀⟩ u).mp hReach
    rw [← ht] at hu
    have hEq : (desireOrbit .hedonicNeutralTrap renew rBase stepUp ⟨ref₀, r₀⟩ t).res = r₀ := hRes t
    rw [hEq] at hu
    exact Nat.not_lt_of_ge hu hShort

/-- **Theorem 1.3 (`craving_ratchet_drains_any_finite_renewal`):**
For ANY finite renewal `renew`, ANY initial reserve `r₀`, `0 < floor`, and `0 < stepUp`,
`cravingRatchet` hits `res = 0 < floor` at explicit time `T = renew + (r₀ + renew * renew)`,
refuting BOTH `Viability.Kernel` (`floor ≤ res`) and `OpenFuture` for `headroomTarget floor margin`. -/
theorem craving_ratchet_drains_any_finite_renewal
    (floor renew rBase stepUp ref₀ r₀ margin : Nat)
    (hFloorPos : 0 < floor) (hUp : 0 < stepUp) :
    let T := renew + (r₀ + renew * renew)
    (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ T).res = 0 ∧
    (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ T).res < floor ∧
    ¬ Viability.Kernel (desireProcess .cravingRatchet renew rBase stepUp)
        (fun s => floor ≤ s.res) ⟨ref₀, r₀⟩ ∧
    ¬ OpenFuture (desireProcess .cravingRatchet renew rBase stepUp)
        (headroomTarget floor margin) ⟨ref₀, r₀⟩ := by
  dsimp only
  let T := renew + (r₀ + renew * renew)
  have hZeroAll := craving_ratchet_zero_after renew rBase stepUp ref₀ r₀ hUp
  have hZeroT : (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ T).res = 0 := by
    have h0 := hZeroAll 0
    rw [Nat.add_zero] at h0
    exact h0
  refine ⟨hZeroT, hZeroT.symm ▸ hFloorPos, ?_, ?_⟩
  · intro hKer
    have hReach : Reach (desireProcess .cravingRatchet renew rBase stepUp) ⟨ref₀, r₀⟩
        (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ T) :=
      (reach_det_iff_orbit (desireStep .cravingRatchet renew rBase stepUp) ⟨ref₀, r₀⟩ _).mpr ⟨T, rfl⟩
    have hGe : floor ≤ (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ T).res :=
      hKer _ hReach
    rw [hZeroT] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  · intro hOpen
    have hReachT : Reach (desireProcess .cravingRatchet renew rBase stepUp) ⟨ref₀, r₀⟩
        (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ T) :=
      (reach_det_iff_orbit (desireStep .cravingRatchet renew rBase stepUp) ⟨ref₀, r₀⟩ _).mpr ⟨T, rfl⟩
    obtain ⟨u, hReachU, hGeU⟩ := hOpen _ hReachT _ rfl
    obtain ⟨m, hm⟩ := (reach_det_iff_orbit _ _ u).mp hReachU
    rw [← hm, ← det_orbit_add (desireStep .cravingRatchet renew rBase stepUp) ⟨ref₀, r₀⟩ T m] at hGeU
    have hZeroM : (desireOrbit .cravingRatchet renew rBase stepUp ⟨ref₀, r₀⟩ (T + m)).res = 0 :=
      hZeroAll m
    rw [hZeroM] at hGeU
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right floor margin) hGeU) hFloorPos

/-- **Theorem 1.4 (`joy_vs_craving_ratchet_three_way_separation`):**
Exact three-way separation on the SAME initial state `⟨rBase, r₀⟩` under `0 < floor`, `floor ≤ r₀`,
`r₀ < floor + margin`, `rBase < renew`, and `0 < stepUp`:
1. `liveJoySufficiency`: `Viability.Kernel ∧ OpenFuture` for `headroomTarget floor margin`;
2. `hedonicNeutralTrap`: `Viability.Kernel ∧ ¬ OpenFuture` (frozen at `r₀`);
3. `cravingRatchet`: hits `res = 0 < floor` at `T = renew + (r₀ + renew * renew)`,
   `¬ Viability.Kernel ∧ ¬ OpenFuture`. -/
theorem joy_vs_craving_ratchet_three_way_separation
    (floor renew rBase stepUp r₀ margin : Nat)
    (hFloorPos : 0 < floor) (hFloor : floor ≤ r₀)
    (hShort : r₀ < floor + margin) (hSust : rBase < renew) (hUp : 0 < stepUp) :
    (Viability.Kernel (desireProcess .liveJoySufficiency renew rBase stepUp)
       (fun s => floor ≤ s.res) ⟨rBase, r₀⟩ ∧
     OpenFuture (desireProcess .liveJoySufficiency renew rBase stepUp)
       (headroomTarget floor margin) ⟨rBase, r₀⟩) ∧
    (Viability.Kernel (desireProcess .hedonicNeutralTrap renew rBase stepUp)
       (fun s => floor ≤ s.res) ⟨rBase, r₀⟩ ∧
     ¬ OpenFuture (desireProcess .hedonicNeutralTrap renew rBase stepUp)
       (headroomTarget floor margin) ⟨rBase, r₀⟩) ∧
    ((desireOrbit .cravingRatchet renew rBase stepUp ⟨rBase, r₀⟩
       (renew + (r₀ + renew * renew))).res = 0 ∧
     ¬ Viability.Kernel (desireProcess .cravingRatchet renew rBase stepUp)
       (fun s => floor ≤ s.res) ⟨rBase, r₀⟩ ∧
     ¬ OpenFuture (desireProcess .cravingRatchet renew rBase stepUp)
       (headroomTarget floor margin) ⟨rBase, r₀⟩) := by
  have hJoy := live_joy_sufficiency_stays_viable_with_headroom floor renew rBase stepUp r₀ margin hFloor hSust
  have hHed := hedonic_neutral_trap_lacks_headroom floor renew rBase stepUp rBase r₀ margin hFloor hShort
  have hCrav := craving_ratchet_drains_any_finite_renewal floor renew rBase stepUp rBase r₀ margin hFloorPos hUp
  exact ⟨⟨hJoy.1, hJoy.2.1⟩, ⟨hHed.1, hHed.2.2⟩, ⟨hCrav.1, hCrav.2.2.1, hCrav.2.2.2⟩⟩

/-- **Theorem 1.5 (`desire_loop_locks_when_reading_craving_share`):**
Direct join to `Becoming.ClosedCapture.lock_outlives_loss` and `turned_by_loss`:
a sensory/craving loop updating only from its favored proxy stays permanently `Locked` while unread
physiological/relational exhaustion grows `≥ b + t`, whereas a loss-coupled sufficiency reset
unlocks at `r + 1`. -/
theorem desire_loop_locks_when_reading_craving_share
    {A R : Type}
    {P : Ideals.Preorder A} {M : Ideals.Preorder R} {favours : R → Prop}
    {fA : A → R → A} {fB : A × Nat → R → Nat} {hA : A → R → R}
    {hLoss : A × Nat → R → R} {reads : Nat → Bool}
    (raises : RuleCapture.Raises P favours fA)
    (monotone : RuleCapture.ReadsShare P M hA)
    (upper : ∀ {g g'}, M.le g g' → favours g → favours g')
    (accrues : ClosedCapture.Accrues fB)
    {a : A} {b : Nat} {g : R}
    (locked : RuleCapture.Locked M favours hA (a, g))
    {N r : Nat}
    (turns : ∀ p g', N ≤ p.2 → ¬ favours (hLoss p g'))
    (at_r : reads r = true) (past : N ≤ b + r) :
    (∀ t : Nat,
      b + t ≤ (Pace.paced (ClosedCapture.join fA fB)
        (ClosedCapture.joinRead hA) reads ((a, b), g) t).1.2 ∧
      RuleCapture.Locked M favours hA
        ((Pace.paced (ClosedCapture.join fA fB)
          (ClosedCapture.joinRead hA) reads ((a, b), g) t).1.1,
         (Pace.paced (ClosedCapture.join fA fB)
          (ClosedCapture.joinRead hA) reads ((a, b), g) t).2)) ∧
    ¬ favours (Pace.paced (ClosedCapture.join fA fB)
      hLoss reads ((a, b), g) (r + 1)).2 := by
  constructor
  · intro t
    have hL := ClosedCapture.lock_outlives_loss (reads := reads) (b := b)
      raises monotone upper accrues locked t
    exact ⟨hL.1, hL.2.1⟩
  · exact ClosedCapture.turned_by_loss accrues turns at_r past

/-! ## §2. Benign Emulation (`见贤思齐`) vs. Passive Resentment vs. Malicious Envy (`妒`) & Relative-Position Blindness -/

/-- **Theorem 2.1 (`positional_zero_sum_and_level_blindness`):**
Direct join to `Becoming.RelativePosition`:
1. Relative-position comparisons are strictly zero-sum (`not_all_rise`, `rise_needs_fall`);
2. Adding any common absolute level `c` leaves every relative position unchanged (`keeps_add`);
3. Winning the positional race does not protect the greatest part from shared collapse (`Race.greatest_ends`);
4. Identical relative positions at every step can coexist with opposite survival fates (`RaceWithin.same_positions_apart`). -/
theorem positional_zero_sum_and_level_blindness
    {P : Type} (ps : List P) {p : P} (mem : p ∈ ps) (a b : P → Nat) (c : Nat) :
    (¬ ∀ q, q ∈ ps → RelativePosition.fallCount ps a b q < RelativePosition.riseCount ps a b q) ∧
    (RelativePosition.fallCount ps a b p < RelativePosition.riseCount ps a b p →
      ∃ q, q ∈ ps ∧ RelativePosition.riseCount ps a b q < RelativePosition.fallCount ps a b q) ∧
    RelativePosition.Keeps ps a (fun q => a q + c) ∧
    ((∀ t : Nat, RelativePosition.Greatest Race.all (Race.flow.drawn () t) .first) ∧
     (∀ k : Nat, ¬ Race.web.active (0 + 2 + k) .first)) ∧
    ((∀ t : Nat, RelativePosition.Keeps RaceWithin.racers (Race.flow.drawn () t) (RaceWithin.flow.drawn () t)) ∧
     (∀ t f, RaceWithin.web.active t f) ∧
     (∀ k f, ¬ Race.web.active (0 + 2 + k) f)) :=
  ⟨RelativePosition.not_all_rise mem a b,
   fun hRise => RelativePosition.rise_needs_fall mem hRise,
   (RelativePosition.keeps_add ps a c).1,
   ⟨Race.greatest_ends.2.1, Race.greatest_ends.2.2.2.2.1⟩,
   ⟨RaceWithin.same_positions_apart.1,
    RaceWithin.same_positions_apart.2.2.2.2.2.2.2.2.2.1,
    RaceWithin.same_positions_apart.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- Difference-free exact `Nat` positional preference: outcome `(a₁, b₁)` strictly beats `(a₂, b₂)`
in agent A's relative lead (`a₁ - b₁ > a₂ - b₂` without signed subtraction). -/
def PosBetter (a₁ b₁ a₂ b₂ : Nat) : Prop :=
  a₁ + b₂ > a₂ + b₁

/-- **Theorem 2.2 (`positional_score_prefers_sabotage_over_mutual_growth`):**
With affordable losses `cSelf ≤ sA` and `cOther ≤ sB`, and greater harm to the peer (`cSelf < cOther`),
pure relative-position optimization (`PosBetter`) strictly prefers destructive sabotage
`(sA - cSelf, sB - cOther)` over mutually beneficial growth `(sA + g, sB + g + 1)`, EVEN THOUGH
joint reserve strictly decreases `(sA - cSelf) + (sB - cOther) < sA + sB < (sA + g) + (sB + g + 1)`. -/
theorem positional_score_prefers_sabotage_over_mutual_growth
    (sA sB cSelf cOther g : Nat)
    (hCost : cSelf < cOther) (hLeA : cSelf ≤ sA) (hLeB : cOther ≤ sB) :
    PosBetter (sA - cSelf) (sB - cOther) (sA + g) (sB + g + 1) ∧
    (sA - cSelf) + (sB - cOther) < sA + sB ∧
    sA + sB < (sA + g) + (sB + g + 1) := by
  have hA : (sA - cSelf) + cSelf = sA := Becoming.Naturals.sub_add_cancel hLeA
  have hB : (sB - cOther) + cOther = sB := Becoming.Naturals.sub_add_cancel hLeB
  have hOtherPos : 0 < cOther := Nat.lt_of_le_of_lt (Nat.zero_le cSelf) hCost
  refine ⟨?_, ?_, ?_⟩
  · show (sA + g) + (sB - cOther) < (sA - cSelf) + (sB + g + 1)
    have hL : (sA + g) + (sB - cOther) = ((sA - cSelf) + (sB - cOther) + g) + cSelf := by
      calc (sA + g) + (sB - cOther)
          = (((sA - cSelf) + cSelf) + g) + (sB - cOther) := by rw [hA]
        _ = ((sA - cSelf) + g + cSelf) + (sB - cOther) := by rw [Nat.add_right_comm (sA - cSelf) cSelf g]
        _ = ((sA - cSelf) + g + (sB - cOther)) + cSelf := Nat.add_right_comm _ cSelf (sB - cOther)
        _ = ((sA - cSelf) + (sB - cOther) + g) + cSelf := by rw [Nat.add_right_comm (sA - cSelf) g (sB - cOther)]
    have hR : (sA - cSelf) + (sB + g + 1) = ((sA - cSelf) + (sB - cOther) + g) + (cOther + 1) := by
      calc (sA - cSelf) + (sB + g + 1)
          = (sA - cSelf) + ((((sB - cOther) + cOther) + g) + 1) := by rw [hB]
        _ = (sA - cSelf) + (((sB - cOther) + g + cOther) + 1) := by rw [Nat.add_right_comm (sB - cOther) cOther g]
        _ = (sA - cSelf) + (((sB - cOther) + g) + (cOther + 1)) := by rw [Nat.add_assoc ((sB - cOther) + g) cOther 1]
        _ = ((sA - cSelf) + ((sB - cOther) + g)) + (cOther + 1) := (Nat.add_assoc _ _ _).symm
        _ = ((sA - cSelf) + (sB - cOther) + g) + (cOther + 1) := by rw [← Nat.add_assoc (sA - cSelf) (sB - cOther) g]
    rw [hL, hR]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_lt hCost) _
  · have hSum : sA + sB = ((sA - cSelf) + (sB - cOther)) + (cSelf + cOther) := by
      calc sA + sB
          = ((sA - cSelf) + cSelf) + ((sB - cOther) + cOther) := by rw [hA, hB]
        _ = ((sA - cSelf) + (sB - cOther)) + (cSelf + cOther) := Nat.add_add_add_comm _ _ _ _
    rw [hSum]
    exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le hOtherPos (Nat.le_add_left cOther cSelf))
  · have hGrow : (sA + g) + (sB + g + 1) = (sA + sB) + (g + g + 1) := by
      calc (sA + g) + (sB + g + 1)
          = ((sA + g) + (sB + g)) + 1 := (Nat.add_assoc _ _ _).symm
        _ = ((sA + sB) + (g + g)) + 1 := by rw [Nat.add_add_add_comm]
        _ = (sA + sB) + (g + g + 1) := Nat.add_assoc _ _ _
    rw [hGrow]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos (g + g))

/-- Shared two-agent plant state for emulation, passive resentment, and malicious envy. -/
structure EnvyState where
  skillA : Nat
  skillB : Nat
  resA : Nat
  resB : Nat

/-- Three response modes when agent A observes peer B with higher skill:
- `benignEmulation` (`见贤思齐`): invests `learnCost` once to match `skillB`, harming no one;
- `passiveResentment`: refuses to learn (`skillA` stagnates) while sparing peer B (`resB` intact);
- `maliciousEnvy` (`妒`): repeatedly sabotages peer B at self-cost `sabotageSelfCost` and
  peer-cost `sabotagePeerCost`, burning both reserves to `0`. -/
inductive EnvyMode where
  | benignEmulation
  | passiveResentment
  | maliciousEnvy

/-- Single shared two-agent transition across `benignEmulation`, `passiveResentment`, and `maliciousEnvy`. -/
def envyStep (mode : EnvyMode) (learnCost sabotageSelfCost sabotagePeerCost drainStep : Nat)
    (s : EnvyState) : EnvyState :=
  match mode with
  | .benignEmulation =>
    match Nat.blt s.skillA s.skillB with
    | true => ⟨s.skillB, s.skillB, s.resA - learnCost, s.resB⟩
    | false => s
  | .passiveResentment =>
    ⟨s.skillA, s.skillB, s.resA - drainStep, s.resB⟩
  | .maliciousEnvy =>
    ⟨s.skillA, s.skillB, s.resA - sabotageSelfCost, s.resB - sabotagePeerCost⟩

/-- Deterministic process induced by `envyStep`. -/
abbrev envyProcess (mode : EnvyMode) (learnCost sabotageSelfCost sabotagePeerCost drainStep : Nat) :
    Process EnvyState Unit :=
  detProcess (envyStep mode learnCost sabotageSelfCost sabotagePeerCost drainStep)

/-- Orbit of `envyStep` starting from `s₀`. -/
abbrev envyOrbit (mode : EnvyMode) (learnCost sabotageSelfCost sabotagePeerCost drainStep : Nat)
    (s₀ : EnvyState) (t : Nat) : EnvyState :=
  detOrbit (envyStep mode learnCost sabotageSelfCost sabotagePeerCost drainStep) s₀ t

/-- Target family demanding mutual high-skill viability (`skillB ≤ skillA ∧ floor ≤ resA ∧ floor ≤ resB`). -/
def mutualHighSkillTarget (floor : Nat) (g : EnvyState → Prop) : Prop :=
  g = fun s => s.skillB ≤ s.skillA ∧ floor ≤ s.resA ∧ floor ≤ s.resB

/-- **Theorem 2.3 (`benign_emulation_preserves_joint_viability_and_skill_catchup`):**
Under `floor + learnCost ≤ rA`, `floor ≤ rB`, and `sA < sB`, `benignEmulation` pays `learnCost` once
to reach `skillA = skillB`, keeps BOTH reserves `≥ floor` eternally (`Viability.Kernel`), and
preserves `OpenFuture` for mutual high-skill viability (`mutualHighSkillTarget floor`). -/
theorem benign_emulation_preserves_joint_viability_and_skill_catchup
    (floor learnCost sabotageSelfCost sabotagePeerCost drainStep sA sB rA rB : Nat)
    (hHeadA : floor + learnCost ≤ rA) (hFloorB : floor ≤ rB) (hGap : sA < sB) :
    (∀ k : Nat,
      envyOrbit .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ (k + 1) = ⟨sB, sB, rA - learnCost, rB⟩) ∧
    Viability.Kernel
      (envyProcess .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep)
      (fun s => floor ≤ s.resA ∧ floor ≤ s.resB) ⟨sA, sB, rA, rB⟩ ∧
    OpenFuture
      (envyProcess .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep)
      (mutualHighSkillTarget floor) ⟨sA, sB, rA, rB⟩ := by
  have hBltTrue : Nat.blt sA sB = true := CoreHelpers.natBlt_true_iff.mpr hGap
  have hBltRefl : Nat.blt sB sB = false :=
    ListTests.false_iff_not.mpr fun h => Nat.lt_irrefl sB (CoreHelpers.natBlt_true_iff.mp h)
  have hStep1 :
      envyStep .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ = ⟨sB, sB, rA - learnCost, rB⟩ := by
    unfold envyStep
    rw [hBltTrue]
  have hFix :
      envyStep .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sB, sB, rA - learnCost, rB⟩ = ⟨sB, sB, rA - learnCost, rB⟩ := by
    unfold envyStep
    rw [hBltRefl]
  have hSucc : ∀ k : Nat,
      envyOrbit .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ (k + 1) = ⟨sB, sB, rA - learnCost, rB⟩ := by
    intro k
    induction k with
    | zero => exact hStep1
    | succ j ih =>
      show envyStep .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep
          (envyOrbit .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep
            ⟨sA, sB, rA, rB⟩ (j + 1)) = ⟨sB, sB, rA - learnCost, rB⟩
      rw [ih, hFix]
  have hFloorA : floor ≤ rA := Nat.le_trans (Nat.le_add_right floor learnCost) hHeadA
  have hPostA : floor ≤ rA - learnCost :=
    Becoming.Naturals.le_sub_of_add_le (Nat.add_comm floor learnCost ▸ hHeadA)
  refine ⟨hSucc, ?_, ?_⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨sA, sB, rA, rB⟩ s).mp hReach
    rw [← ht]
    cases t with
    | zero => exact ⟨hFloorA, hFloorB⟩
    | succ k =>
      change floor ≤ (envyOrbit .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep
          ⟨sA, sB, rA, rB⟩ (k + 1)).resA ∧
        floor ≤ (envyOrbit .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep
          ⟨sA, sB, rA, rB⟩ (k + 1)).resB
      rw [hSucc k]
      exact ⟨hPostA, hFloorB⟩
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨sA, sB, rA, rB⟩ s).mp hReach
    refine ⟨⟨sB, sB, rA - learnCost, rB⟩, ?_, Nat.le_refl sB, hPostA, hFloorB⟩
    cases t with
    | zero =>
      rw [← ht]
      exact Reach.of_step (a := ()) hStep1.symm
    | succ k =>
      have hs : s = ⟨sB, sB, rA - learnCost, rB⟩ := by
        rw [← ht]
        exact hSucc k
      rw [hs]
      exact Reach.refl _ _

/-- **Theorem 2.4 (`malicious_envy_sabotage_crashes_both_reserves`):**
Under `0 < floor`, `0 < sabotageSelfCost`, and `0 < sabotagePeerCost`, `maliciousEnvy` burns BOTH
reserves to `0 < floor` by explicit step `T = rA + rB`, destroying BOTH `Viability.Kernel` and
`OpenFuture` for `mutualHighSkillTarget floor`. -/
theorem malicious_envy_sabotage_crashes_both_reserves
    (floor learnCost sabotageSelfCost sabotagePeerCost drainStep sA sB rA rB : Nat)
    (hFloorPos : 0 < floor) (hSelfPos : 0 < sabotageSelfCost) (hPeerPos : 0 < sabotagePeerCost) :
    let T := rA + rB
    (envyOrbit .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ T).resA = 0 ∧
    (envyOrbit .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ T).resB = 0 ∧
    ¬ Viability.Kernel
        (envyProcess .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep)
        (fun s => floor ≤ s.resA ∧ floor ≤ s.resB) ⟨sA, sB, rA, rB⟩ ∧
    ¬ OpenFuture
        (envyProcess .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep)
        (mutualHighSkillTarget floor) ⟨sA, sB, rA, rB⟩ := by
  dsimp only
  let T := rA + rB
  have hOrb : ∀ t : Nat,
      envyOrbit .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ t = ⟨sA, sB, rA - t * sabotageSelfCost, rB - t * sabotagePeerCost⟩ := by
    intro t
    induction t with
    | zero =>
      show (⟨sA, sB, rA, rB⟩ : EnvyState) = ⟨sA, sB, rA - 0 * sabotageSelfCost, rB - 0 * sabotagePeerCost⟩
      rw [Nat.zero_mul, Nat.zero_mul, Nat.sub_zero, Nat.sub_zero]
    | succ k ih =>
      show envyStep .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep
          (envyOrbit .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep
            ⟨sA, sB, rA, rB⟩ k) =
        ⟨sA, sB, rA - (k + 1) * sabotageSelfCost, rB - (k + 1) * sabotagePeerCost⟩
      rw [ih]
      show (⟨sA, sB, (rA - k * sabotageSelfCost) - sabotageSelfCost,
          (rB - k * sabotagePeerCost) - sabotagePeerCost⟩ : EnvyState) =
        ⟨sA, sB, rA - (k + 1) * sabotageSelfCost, rB - (k + 1) * sabotagePeerCost⟩
      rw [Becoming.Naturals.sub_sub, Becoming.Naturals.sub_sub, Nat.succ_mul, Nat.succ_mul]
  have hZeroGe : ∀ m : Nat,
      (envyOrbit .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep
          ⟨sA, sB, rA, rB⟩ (T + m)).resA = 0 ∧
      (envyOrbit .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep
          ⟨sA, sB, rA, rB⟩ (T + m)).resB = 0 := by
    intro m
    rw [hOrb (T + m)]
    have hLeA : rA ≤ (T + m) * sabotageSelfCost := by
      have h1 : rA ≤ T + m := Nat.le_trans (Nat.le_add_right rA rB) (Nat.le_add_right T m)
      have h2 : (T + m) * 1 ≤ (T + m) * sabotageSelfCost := Nat.mul_le_mul_left (T + m) hSelfPos
      rw [Nat.mul_one] at h2
      exact Nat.le_trans h1 h2
    have hLeB : rB ≤ (T + m) * sabotagePeerCost := by
      have h1 : rB ≤ T + m := Nat.le_trans (Nat.le_add_left rB rA) (Nat.le_add_right T m)
      have h2 : (T + m) * 1 ≤ (T + m) * sabotagePeerCost := Nat.mul_le_mul_left (T + m) hPeerPos
      rw [Nat.mul_one] at h2
      exact Nat.le_trans h1 h2
    exact ⟨Becoming.sub_eq_zero_of_le hLeA, Becoming.sub_eq_zero_of_le hLeB⟩
  have hZeroT := hZeroGe 0
  rw [Nat.add_zero] at hZeroT
  refine ⟨hZeroT.1, hZeroT.2, ?_, ?_⟩
  · intro hKer
    have hReachT : Reach (envyProcess .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep)
        ⟨sA, sB, rA, rB⟩
        (envyOrbit .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep ⟨sA, sB, rA, rB⟩ T) :=
      (reach_det_iff_orbit (envyStep .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep)
        ⟨sA, sB, rA, rB⟩ _).mpr ⟨T, rfl⟩
    have hGeA := (hKer _ hReachT).1
    rw [hZeroT.1] at hGeA
    exact Nat.not_lt_of_ge hGeA hFloorPos
  · intro hOpen
    have hReachT : Reach (envyProcess .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep)
        ⟨sA, sB, rA, rB⟩
        (envyOrbit .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep ⟨sA, sB, rA, rB⟩ T) :=
      (reach_det_iff_orbit (envyStep .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep)
        ⟨sA, sB, rA, rB⟩ _).mpr ⟨T, rfl⟩
    obtain ⟨u, hReachU, _, hGeA, _⟩ := hOpen _ hReachT _ rfl
    obtain ⟨m, hm⟩ := (reach_det_iff_orbit _ _ u).mp hReachU
    rw [← hm, ← det_orbit_add (envyStep .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep)
      ⟨sA, sB, rA, rB⟩ T m] at hGeA
    rw [(hZeroGe m).1] at hGeA
    exact Nat.not_lt_of_ge hGeA hFloorPos

/-- **Theorem 2.5 (`emulation_vs_malicious_envy_three_way_separation`):**
Exact three-way separation on the SAME initial state `⟨sA, sB, rA, rB⟩`:
1. `benignEmulation`: catches up in skill (`skillA = sB`), preserves joint `Viability.Kernel`, and
   preserves `OpenFuture` for `mutualHighSkillTarget floor`;
2. `passiveResentment`: never harms peer B (`∀ t, resB = rB`, and preserves joint `Viability.Kernel`
   when `drainStep = 0`), yet stagnates at `skillA = sA < sB` and FAILS `OpenFuture`;
3. `maliciousEnvy`: burns BOTH reserves to `0` at step `rA + rB`, destroying BOTH `Viability.Kernel`
   and `OpenFuture`. -/
theorem emulation_vs_malicious_envy_three_way_separation
    (floor learnCost sabotageSelfCost sabotagePeerCost drainStep sA sB rA rB : Nat)
    (hFloorPos : 0 < floor) (hHeadA : floor + learnCost ≤ rA) (hFloorB : floor ≤ rB)
    (hGap : sA < sB) (hSelfPos : 0 < sabotageSelfCost) (hPeerPos : 0 < sabotagePeerCost) :
    (Viability.Kernel
       (envyProcess .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep)
       (fun s => floor ≤ s.resA ∧ floor ≤ s.resB) ⟨sA, sB, rA, rB⟩ ∧
     OpenFuture
       (envyProcess .benignEmulation learnCost sabotageSelfCost sabotagePeerCost drainStep)
       (mutualHighSkillTarget floor) ⟨sA, sB, rA, rB⟩) ∧
    ((∀ t : Nat,
       (envyOrbit .passiveResentment learnCost sabotageSelfCost sabotagePeerCost drainStep
         ⟨sA, sB, rA, rB⟩ t).resB = rB) ∧
     (drainStep = 0 →
       Viability.Kernel
         (envyProcess .passiveResentment learnCost sabotageSelfCost sabotagePeerCost drainStep)
         (fun s => floor ≤ s.resA ∧ floor ≤ s.resB) ⟨sA, sB, rA, rB⟩) ∧
     ¬ OpenFuture
       (envyProcess .passiveResentment learnCost sabotageSelfCost sabotagePeerCost drainStep)
       (mutualHighSkillTarget floor) ⟨sA, sB, rA, rB⟩) ∧
    ((envyOrbit .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep
       ⟨sA, sB, rA, rB⟩ (rA + rB)).resA = 0 ∧
     (envyOrbit .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep
       ⟨sA, sB, rA, rB⟩ (rA + rB)).resB = 0 ∧
     ¬ Viability.Kernel
       (envyProcess .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep)
       (fun s => floor ≤ s.resA ∧ floor ≤ s.resB) ⟨sA, sB, rA, rB⟩ ∧
     ¬ OpenFuture
       (envyProcess .maliciousEnvy learnCost sabotageSelfCost sabotagePeerCost drainStep)
       (mutualHighSkillTarget floor) ⟨sA, sB, rA, rB⟩) := by
  have hBen := benign_emulation_preserves_joint_viability_and_skill_catchup
    floor learnCost sabotageSelfCost sabotagePeerCost drainStep sA sB rA rB hHeadA hFloorB hGap
  have hMal := malicious_envy_sabotage_crashes_both_reserves
    floor learnCost sabotageSelfCost sabotagePeerCost drainStep sA sB rA rB hFloorPos hSelfPos hPeerPos
  have hPassOrb : ∀ t : Nat,
      envyOrbit .passiveResentment learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ t = ⟨sA, sB, rA - t * drainStep, rB⟩ := by
    intro t
    induction t with
    | zero =>
      show (⟨sA, sB, rA, rB⟩ : EnvyState) = ⟨sA, sB, rA - 0 * drainStep, rB⟩
      rw [Nat.zero_mul, Nat.sub_zero]
    | succ k ih =>
      show envyStep .passiveResentment learnCost sabotageSelfCost sabotagePeerCost drainStep
          (envyOrbit .passiveResentment learnCost sabotageSelfCost sabotagePeerCost drainStep
            ⟨sA, sB, rA, rB⟩ k) = ⟨sA, sB, rA - (k + 1) * drainStep, rB⟩
      rw [ih]
      show (⟨sA, sB, (rA - k * drainStep) - drainStep, rB⟩ : EnvyState) =
        ⟨sA, sB, rA - (k + 1) * drainStep, rB⟩
      rw [Becoming.Naturals.sub_sub, Nat.succ_mul]
  have hFloorA : floor ≤ rA := Nat.le_trans (Nat.le_add_right floor learnCost) hHeadA
  refine ⟨⟨hBen.2.1, hBen.2.2⟩, ⟨?_, ?_, ?_⟩, hMal⟩
  · intro t
    rw [hPassOrb t]
  · intro hD0 s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨sA, sB, rA, rB⟩ s).mp hReach
    rw [← ht]
    change floor ≤ (envyOrbit .passiveResentment learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ t).resA ∧
      floor ≤ (envyOrbit .passiveResentment learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ t).resB
    rw [hPassOrb t, hD0, Nat.mul_zero, Nat.sub_zero]
    exact ⟨hFloorA, hFloorB⟩
  · intro hOpen
    obtain ⟨u, hReach, hSkill, _, _⟩ := hOpen ⟨sA, sB, rA, rB⟩ (Reach.refl _ _) _ rfl
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨sA, sB, rA, rB⟩ u).mp hReach
    rw [← ht] at hSkill
    have hEq := hPassOrb t
    change (envyOrbit .passiveResentment learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ t).skillB ≤
      (envyOrbit .passiveResentment learnCost sabotageSelfCost sabotagePeerCost drainStep
        ⟨sA, sB, rA, rB⟩ t).skillA at hSkill
    rw [hEq] at hSkill
    exact Nat.not_lt_of_ge hSkill hGap

/-! ## §3. Recursive Theory of Mind (ToM): Perspective Tracking, Depth Sandwich, Paranoia Loop, & Machiavellian Firewall -/

/-- Concrete 4-state social coordination world: agent's own observation (`ownObs`) and
partner's belief (`partnerBelief`). -/
structure ToMWorld where
  ownObs : Bool
  partnerBelief : Bool

/-- Coordination signal: `direct` works when beliefs match; `clarify` repairs a false belief
(and confuses an already aligned partner). -/
inductive ToMAction where
  | direct
  | clarify

/-- Observation-factored Theory-of-Mind router: `encode` maps state `S` into internal code `Code`,
and `act : Code → A` selects action SOLELY from `Code` (no raw-state bypass). -/
structure ToMRouter (S Code A : Type) where
  encode : S → Code
  act : Code → A

/-- Greatest self-sustaining viability core (`Gfp`) of a step relation `Step` and guard `Safe`. -/
def ToMViabCore {S : Type} (Step : S → S → Prop) (Safe : S → Prop) : S → Prop :=
  Gfp (fun I s => Safe s ∧ Box Step I s)

/-- Trajectory generated by iterating an observation-factored `ToMRouter` through `worldNext`. -/
def tomRouterOrbit {S Code A : Type} (worldNext : S → A → S) (R : ToMRouter S Code A)
    (s₀ : S) : Nat → S
  | 0 => s₀
  | t + 1 => worldNext (tomRouterOrbit worldNext R s₀ t)
      (R.act (R.encode (tomRouterOrbit worldNext R s₀ t)))

/-- **Theorem 3.1 (`tom_router_preserves_gfp_core`):**
If a code-factored `ToMRouter` keeps every state in `ToMViabCore Step Safe` on an admissible `Step`
edge, then every iterate starting inside `ToMViabCore` remains in `ToMViabCore` and `Safe` forever. -/
theorem tom_router_preserves_gfp_core {S Code A : Type}
    (Step : S → S → Prop) (Safe : S → Prop)
    (worldNext : S → A → S)
    (R : ToMRouter S Code A)
    (hAdmissible : ∀ s, ToMViabCore Step Safe s → Step s (worldNext s (R.act (R.encode s))))
    {s₀ : S} (hInit : ToMViabCore Step Safe s₀) :
    ∀ t : Nat,
      ToMViabCore Step Safe (tomRouterOrbit worldNext R s₀ t) ∧
      Safe (tomRouterOrbit worldNext R s₀ t) := by
  have hMono : MonotoneOp (fun I s => Safe s ∧ Box Step I s) :=
    fun _ _ hSub _ ⟨hS, hB⟩ => ⟨hS, box_mono hSub hB⟩
  have hStepCore : ∀ s, ToMViabCore Step Safe s →
      Safe s ∧ ToMViabCore Step Safe (worldNext s (R.act (R.encode s))) := by
    intro s hs
    have hUnf := gfp_postfixed hMono s hs
    exact ⟨hUnf.1, hUnf.2 (worldNext s (R.act (R.encode s))) (hAdmissible s hs)⟩
  intro t
  induction t with
  | zero => exact ⟨hInit, (hStepCore s₀ hInit).1⟩
  | succ k ih =>
    have hNext : ToMViabCore Step Safe (tomRouterOrbit worldNext R s₀ (k + 1)) :=
      (hStepCore (tomRouterOrbit worldNext R s₀ k) ih.1).2
    exact ⟨hNext, (hStepCore _ hNext).1⟩

/-- Concrete social coordination dynamics on `ToMWorld`:
- aligned beliefs (`ownObs == partnerBelief`) stay aligned under `.direct` and break under `.clarify`;
- false belief (`ownObs != partnerBelief`) is repaired under `.clarify` and stays broken under `.direct`. -/
def tomWorldNext (w : ToMWorld) (a : ToMAction) : ToMWorld :=
  match w.ownObs == w.partnerBelief, a with
  | true, .direct => ⟨w.ownObs, w.ownObs⟩
  | false, .clarify => ⟨w.ownObs, w.ownObs⟩
  | true, .clarify => ⟨w.ownObs, !w.ownObs⟩
  | false, .direct => ⟨w.ownObs, w.partnerBelief⟩

/-- Coordination safety predicate: agent and partner share aligned beliefs. -/
def tomAligned (w : ToMWorld) : Prop :=
  w.ownObs = w.partnerBelief

/-- Admissible perspective-aware coordination step law on `ToMWorld`. -/
def tomCoordStep (w w' : ToMWorld) : Prop :=
  (w.ownObs = w.partnerBelief → w' = tomWorldNext w .direct) ∧
  (w.ownObs ≠ w.partnerBelief → w' = tomWorldNext w .clarify)

/-- 0th-order egocentric encoder: reads ONLY `ownObs` and collapses `partnerBelief`. -/
def egocentricEncode (w : ToMWorld) : Bool :=
  w.ownObs

/-- 1st-order perspective-tracking ToM router: tracks `(ownObs, partnerBelief)` explicitly and
selects `.direct` when aligned vs. `.clarify` on false belief. -/
def firstOrderToMRouter : ToMRouter ToMWorld (Bool × Bool) ToMAction where
  encode w := (w.ownObs, w.partnerBelief)
  act p := if p.1 == p.2 then .direct else .clarify

/-- **Theorem 3.2 (`egocentric_tom0_blinds_false_belief_coordination`):**
On `ToMWorld`:
1. The 0th-order egocentric encoder merges `⟨true, true⟩ ∈ ToMViabCore` with
   `⟨true, false⟩ ∉ ToMViabCore`;
2. Every `egocentricEncode`-closed certificate is refuted from being both sound and complete for
   `ToMViabCore tomCoordStep tomAligned` (`agree_refutes_closed_cert`);
3. NO 0th-order egocentric router `R` (`R.encode = egocentricEncode`) can coordinate BOTH
   `⟨true, true⟩` and `⟨true, false⟩` at step `1`. -/
theorem egocentric_tom0_blinds_false_belief_coordination :
    egocentricEncode ⟨true, true⟩ = egocentricEncode ⟨true, false⟩ ∧
    ToMViabCore tomCoordStep tomAligned ⟨true, true⟩ ∧
    ¬ ToMViabCore tomCoordStep tomAligned ⟨true, false⟩ ∧
    (∀ cert : ToMWorld → Prop,
      Closed (fun x y => egocentricEncode x = egocentricEncode y) cert →
      ¬ ((∀ w, ToMViabCore tomCoordStep tomAligned w → cert w) ∧
         (∀ w, cert w → ToMViabCore tomCoordStep tomAligned w))) ∧
    (∀ R : ToMRouter ToMWorld Bool ToMAction,
      R.encode = egocentricEncode →
      ¬ (tomAligned (tomRouterOrbit tomWorldNext R ⟨true, true⟩ 1) ∧
         tomAligned (tomRouterOrbit tomWorldNext R ⟨true, false⟩ 1))) := by
  have hPost : PostFixed (fun I s => tomAligned s ∧ Box tomCoordStep I s) tomAligned := by
    intro w hw
    refine ⟨hw, fun w' hStep => ?_⟩
    have hEq := hStep.1 hw
    rw [hEq]
    cases w with
    | mk o b =>
      cases o <;> cases b
      · rfl
      · exact Bool.noConfusion hw
      · exact Bool.noConfusion hw
      · rfl
  have hIn : ToMViabCore tomCoordStep tomAligned ⟨true, true⟩ :=
    gfp_greatest hPost ⟨true, true⟩ rfl
  have hMono : MonotoneOp (fun I s => tomAligned s ∧ Box tomCoordStep I s) :=
    fun _ _ hSub _ ⟨hS, hB⟩ => ⟨hS, box_mono hSub hB⟩
  have hOut : ¬ ToMViabCore tomCoordStep tomAligned ⟨true, false⟩ := by
    intro hCore
    have hAl := (gfp_postfixed hMono ⟨true, false⟩ hCore).1
    exact Bool.noConfusion hAl
  refine ⟨rfl, hIn, hOut, ?_, ?_⟩
  · intro cert hClosed
    exact (agree_refutes_closed_cert
      (Agree := fun x y => egocentricEncode x = egocentricEncode y)
      (PropU := ToMViabCore tomCoordStep tomAligned)
      (u₁ := ⟨true, true⟩) (u₂ := ⟨true, false⟩)
      rfl hIn hOut cert hClosed).2.2
  · intro R hEnc ⟨hAl1, hAl2⟩
    change tomAligned (tomWorldNext ⟨true, true⟩ (R.act (R.encode ⟨true, true⟩))) at hAl1
    change tomAligned (tomWorldNext ⟨true, false⟩ (R.act (R.encode ⟨true, false⟩))) at hAl2
    rw [hEnc] at hAl1 hAl2
    change tomAligned (tomWorldNext ⟨true, true⟩ (R.act true)) at hAl1
    change tomAligned (tomWorldNext ⟨true, false⟩ (R.act true)) at hAl2
    cases hAct : R.act true with
    | direct =>
      rw [hAct] at hAl2
      exact Bool.noConfusion hAl2
    | clarify =>
      rw [hAct] at hAl1
      exact Bool.noConfusion hAl1

/-- **Theorem 3.3 (`first_order_tom_preserves_coordination_gfp`):**
The 1st-order perspective-tracking router `firstOrderToMRouter`:
1. Preserves `ToMViabCore tomCoordStep tomAligned` and `tomAligned` at EVERY step `t` from every
   initial state inside `ToMViabCore` (`tom_router_preserves_gfp_core`);
2. Starting from ANY of the 4 belief configurations (including false-belief states), reaches and
   remains inside `ToMViabCore` and `tomAligned` at EVERY step `t + 1`. -/
theorem first_order_tom_preserves_coordination_gfp :
    (∀ w₀ : ToMWorld, ToMViabCore tomCoordStep tomAligned w₀ →
      ∀ t : Nat,
        ToMViabCore tomCoordStep tomAligned (tomRouterOrbit tomWorldNext firstOrderToMRouter w₀ t) ∧
        tomAligned (tomRouterOrbit tomWorldNext firstOrderToMRouter w₀ t)) ∧
    (∀ w₀ : ToMWorld, ∀ t : Nat,
      ToMViabCore tomCoordStep tomAligned
        (tomRouterOrbit tomWorldNext firstOrderToMRouter w₀ (t + 1)) ∧
      tomAligned (tomRouterOrbit tomWorldNext firstOrderToMRouter w₀ (t + 1))) := by
  have hAdm : ∀ w : ToMWorld,
      tomCoordStep w (tomWorldNext w (firstOrderToMRouter.act (firstOrderToMRouter.encode w))) := by
    intro ⟨o, b⟩
    cases o <;> cases b <;>
      exact ⟨fun h => by first | rfl | exact Bool.noConfusion h,
             fun h => by first | rfl | exact absurd rfl h⟩
  have hPost : PostFixed (fun I s => tomAligned s ∧ Box tomCoordStep I s) tomAligned := by
    intro w hw
    refine ⟨hw, fun w' hStep => ?_⟩
    have hEq := hStep.1 hw
    rw [hEq]
    cases w with
    | mk o b =>
      cases o <;> cases b
      · rfl
      · exact Bool.noConfusion hw
      · exact Bool.noConfusion hw
      · rfl
  have hPres : ∀ w₀ : ToMWorld, ToMViabCore tomCoordStep tomAligned w₀ →
      ∀ t : Nat,
        ToMViabCore tomCoordStep tomAligned (tomRouterOrbit tomWorldNext firstOrderToMRouter w₀ t) ∧
        tomAligned (tomRouterOrbit tomWorldNext firstOrderToMRouter w₀ t) :=
    fun w₀ hInit => tom_router_preserves_gfp_core tomCoordStep tomAligned tomWorldNext
      firstOrderToMRouter (fun s _ => hAdm s) hInit
  have hShift : ∀ w₀ : ToMWorld, ∀ t : Nat,
      tomRouterOrbit tomWorldNext firstOrderToMRouter w₀ (t + 1) =
        tomRouterOrbit tomWorldNext firstOrderToMRouter
          (tomWorldNext w₀ (firstOrderToMRouter.act (firstOrderToMRouter.encode w₀))) t := by
    intro w₀ t
    induction t with
    | zero => rfl
    | succ k ih =>
      show tomWorldNext (tomRouterOrbit tomWorldNext firstOrderToMRouter w₀ (k + 1)) _ = _
      rw [ih]
      rfl
  refine ⟨hPres, ?_⟩
  intro w₀ t
  rw [hShift w₀ t]
  have hStep1In : ToMViabCore tomCoordStep tomAligned
      (tomWorldNext w₀ (firstOrderToMRouter.act (firstOrderToMRouter.encode w₀))) := by
    apply gfp_greatest hPost
    cases w₀ with
    | mk o b => cases o <;> cases b <;> rfl
  exact hPres _ hStep1In t

/-- Four social-belief micro-states for the ToM nesting-depth metabolic sandwich. -/
inductive ToMMicroState where
  | alignedCalm
  | alignedBusy
  | falseBeliefBenign
  | falseBeliefUrgent

/-- All four social-belief micro-states listed once. -/
def tomMicroStates : List ToMMicroState :=
  [.alignedCalm, .alignedBusy, .falseBeliefBenign, .falseBeliefUrgent]

/-- Both coordination actions available to the agent. -/
def tomMicroActs : List ToMAction :=
  [.direct, .clarify]

/-- Step reserve debit: acting directly under false belief incurs heavy mismatch cost (`6`),
whereas over-clarifying when already aligned incurs friction (`4`). -/
def tomStepDebit : ToMMicroState → ToMAction → ExtNat
  | .alignedCalm, .direct => .fin 1
  | .alignedCalm, .clarify => .fin 4
  | .alignedBusy, .direct => .fin 1
  | .alignedBusy, .clarify => .fin 4
  | .falseBeliefBenign, .direct => .fin 6
  | .falseBeliefBenign, .clarify => .fin 1
  | .falseBeliefUrgent, .direct => .fin 6
  | .falseBeliefUrgent, .clarify => .fin 1

/-- 0th-order egocentric partition (`1`-class): collapses aligned and false-belief states. -/
def tom0EgocentricPartition : Partition ToMMicroState :=
  ⟨fun _ => 0, 1⟩

/-- 1st-order perspective-tracking ToM partition (`2`-class): separates aligned vs. false belief. -/
def tom1PerspectivePartition : Partition ToMMicroState :=
  ⟨fun s => match s with
    | .alignedCalm => 0
    | .alignedBusy => 0
    | .falseBeliefBenign => 1
    | .falseBeliefUrgent => 1, 2⟩

/-- Overthinking full-nesting partition (`4`-class): splits every irrelevant social nuance. -/
def tomFullNestingPartition : Partition ToMMicroState :=
  ⟨fun s => match s with
    | .alignedCalm => 0
    | .alignedBusy => 1
    | .falseBeliefBenign => 2
    | .falseBeliefUrgent => 3, 4⟩

/-- Metabolic cognitive upkeep equal to the number of tracked mental-model classes. -/
def cognitiveUpkeepDraw (O : Partition ToMMicroState) : Nat :=
  classCount tomMicroStates O

/-- **Theorem 3.4 (`tom_nesting_depth_sweet_spot`):**
Direct join to `GenerativeViability.Core.boundary_sweet_spot_sandwich` with `floor = 1`, `R_max = 4`:
- 0th-order egocentrism (`1`-class) breaches safety (`> 4`) on false-belief mismatch;
- overthinking full-nesting (`4`-class) breaches cognitive upkeep (`1 + 4 > 4`);
- intermediate 1st-order perspective tracking (`2`-class) satisfies `floor + worstTotalBurden ≤ 4`,
establishing strictly `1 < 2 < 4`. -/
theorem tom_nesting_depth_sweet_spot :
    (∃ x, x ∈ tomMicroStates ∧
      ExtLt (.fin 4)
        (extAdd (.fin 1)
          (totalBurden tomMicroStates tomMicroActs tomStepDebit cognitiveUpkeepDraw
            tom0EgocentricPartition (tom0EgocentricPartition.obs x)))) ∧
    (∀ x, x ∈ tomMicroStates →
      ExtLt (.fin 4)
        (extAdd (.fin 1)
          (totalBurden tomMicroStates tomMicroActs tomStepDebit cognitiveUpkeepDraw
            tomFullNestingPartition (tomFullNestingPartition.obs x)))) ∧
    ExtLe (extAdd (.fin 1)
      (worstTotalBurden tomMicroStates tomMicroActs tomStepDebit cognitiveUpkeepDraw
        tom1PerspectivePartition))
      (.fin 4) ∧
    classCount tomMicroStates tom0EgocentricPartition <
      classCount tomMicroStates tom1PerspectivePartition ∧
    classCount tomMicroStates tom1PerspectivePartition <
      classCount tomMicroStates tomFullNestingPartition := by
  have hS := boundary_sweet_spot_sandwich
    tomMicroStates
    (fun h => by cases h)
    tomMicroActs
    tomStepDebit
    cognitiveUpkeepDraw
    (fun _ _ h => h)
    tom0EgocentricPartition
    tom1PerspectivePartition
    tomFullNestingPartition
    1 4
    ⟨.alignedCalm, List.Mem.head _, rfl⟩
    (Nat.lt_succ_self 4)
    rfl
    (fun _ _ _ _ _ => rfl)
  exact ⟨hS.1, hS.2.1, rfl, hS.2.2.1, hS.2.2.2⟩

/-- Three mentalizing modes under uncertainty about a partner's intent:
- `openInquiryToM`: keeps inquiry open and pays `probeCost` to test benignity and clear suspicion;
- `passiveSuspicion`: leaves inquiry open yet never probes, draining reserve under chronic fear;
- `sealedParanoia` (`疑心生暗鬼`): actively closes `inquiryOpen := false` on step `1`, silencing
  all future clarifying cues while suspicion persists and drains reserve to `0`. -/
inductive MentalizingMode where
  | openInquiryToM
  | passiveSuspicion
  | sealedParanoia

/-- Shared state for clarifying inquiry vs. passive suspicion vs. self-sealing paranoia. -/
structure MentalizingState where
  trueHostile : Bool
  suspicion : Bool
  inquiryOpen : Bool
  res : Nat

/-- Incoming clarifying cue: distinguishes a benign partner (`!trueHostile`) iff `inquiryOpen = true`. -/
def clarifyCue (s : MentalizingState) : Bool :=
  match s.inquiryOpen with
  | true => !s.trueHostile
  | false => false

/-- Single shared mentalizing transition parameterized by `mode`, `probeCost`, and `drainStep`. -/
def mentalizingStep (mode : MentalizingMode) (probeCost drainStep : Nat)
    (s : MentalizingState) : MentalizingState :=
  match s.suspicion with
  | false => ⟨s.trueHostile, false, s.inquiryOpen, s.res⟩
  | true =>
    match mode with
    | .openInquiryToM =>
      match clarifyCue s with
      | true => ⟨s.trueHostile, false, true, s.res - probeCost⟩
      | false => ⟨s.trueHostile, true, s.inquiryOpen, s.res - drainStep⟩
    | .passiveSuspicion =>
      ⟨s.trueHostile, true, s.inquiryOpen, s.res - drainStep⟩
    | .sealedParanoia =>
      match clarifyCue s with
      | true => ⟨s.trueHostile, true, false, s.res - drainStep⟩
      | false => ⟨s.trueHostile, true, s.inquiryOpen, s.res - drainStep⟩

/-- Deterministic process induced by `mentalizingStep`. -/
abbrev mentalizingProcess (mode : MentalizingMode) (probeCost drainStep : Nat) :
    Process MentalizingState Unit :=
  detProcess (mentalizingStep mode probeCost drainStep)

/-- Orbit of `mentalizingStep` starting from `s₀`. -/
abbrev mentalizingOrbit (mode : MentalizingMode) (probeCost drainStep : Nat)
    (s₀ : MentalizingState) (t : Nat) : MentalizingState :=
  detOrbit (mentalizingStep mode probeCost drainStep) s₀ t

/-- Target family demanding cleared false suspicion with intact reserve (`suspicion = false ∧ floor ≤ res`). -/
def clearTrustTarget (floor : Nat) (g : MentalizingState → Prop) : Prop :=
  g = fun s => s.suspicion = false ∧ floor ≤ s.res

/-- **Theorem 3.5 (`open_inquiry_clears_false_suspicion_and_stays_viable`):**
Starting from a benign partner (`trueHostile = false`, `suspicion = true`, `inquiryOpen = true`,
`res = r`) with `floor + probeCost ≤ r`, `openInquiryToM` pays `probeCost` once to clear suspicion,
keeps `inquiryOpen = true` at every step `t`, stays inside `Viability.Kernel`, and preserves
`OpenFuture` for `clearTrustTarget floor`. -/
theorem open_inquiry_clears_false_suspicion_and_stays_viable
    (floor pc d r : Nat) (hHead : floor + pc ≤ r) :
    Viability.Kernel (mentalizingProcess .openInquiryToM pc d)
      (fun s => floor ≤ s.res) ⟨false, true, true, r⟩ ∧
    OpenFuture (mentalizingProcess .openInquiryToM pc d)
      (clearTrustTarget floor) ⟨false, true, true, r⟩ ∧
    (∀ t : Nat, (mentalizingOrbit .openInquiryToM pc d ⟨false, true, true, r⟩ t).inquiryOpen = true) := by
  have hSucc : ∀ k : Nat,
      mentalizingOrbit .openInquiryToM pc d ⟨false, true, true, r⟩ (k + 1) =
        ⟨false, false, true, r - pc⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      show mentalizingStep .openInquiryToM pc d
          (mentalizingOrbit .openInquiryToM pc d ⟨false, true, true, r⟩ (j + 1)) =
        ⟨false, false, true, r - pc⟩
      rw [ih]
      rfl
  have hInit : floor ≤ r := Nat.le_trans (Nat.le_add_right floor pc) hHead
  have hPost : floor ≤ r - pc := Becoming.Naturals.le_sub_of_add_le (Nat.add_comm floor pc ▸ hHead)
  refine ⟨?_, ?_, ?_⟩
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨false, true, true, r⟩ s).mp hReach
    rw [← ht]
    cases t with
    | zero => exact hInit
    | succ k =>
      change floor ≤ (mentalizingOrbit .openInquiryToM pc d ⟨false, true, true, r⟩ (k + 1)).res
      rw [hSucc k]
      exact hPost
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨false, true, true, r⟩ s).mp hReach
    refine ⟨⟨false, false, true, r - pc⟩, ?_, rfl, hPost⟩
    cases t with
    | zero =>
      rw [← ht]
      exact Reach.of_step (a := ()) rfl
    | succ k =>
      have hs : s = ⟨false, false, true, r - pc⟩ := by
        rw [← ht]
        exact hSucc k
      rw [hs]
      exact Reach.refl _ _
  · intro t
    cases t with
    | zero => rfl
    | succ k => rw [hSucc k]

/-- **Theorem 3.6 (`sealed_paranoia_closes_inquiry_and_drains_to_zero`):**
On the EXACT SAME benign-partner state `⟨false, true, true, r⟩` (`0 < floor`, `0 < d`),
`sealedParanoia` (`疑心生暗鬼`) actively shuts `inquiryOpen := false` on step `1`, silences
`clarifyCue = false` at every `k + 1`, keeps `suspicion = true` forever, drains reserve to `0` at
step `r + 1`, and destroys BOTH `Viability.Kernel` and `OpenFuture`. -/
theorem sealed_paranoia_closes_inquiry_and_drains_to_zero
    (floor pc d r : Nat) (hFloor : 0 < floor) (hd : 0 < d) :
    (∀ k : Nat,
      (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (k + 1)).inquiryOpen = false ∧
      clarifyCue (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (k + 1)) = false ∧
      (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (k + 1)).suspicion = true) ∧
    (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (r + 1)).res = 0 ∧
    ¬ Viability.Kernel (mentalizingProcess .sealedParanoia pc d)
        (fun s => floor ≤ s.res) ⟨false, true, true, r⟩ ∧
    ¬ OpenFuture (mentalizingProcess .sealedParanoia pc d)
        (clearTrustTarget floor) ⟨false, true, true, r⟩ := by
  have hSucc : ∀ k : Nat,
      mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (k + 1) =
        ⟨false, true, false, r - (k + 1) * d⟩ := by
    intro k
    induction k with
    | zero =>
      show (⟨false, true, false, r - d⟩ : MentalizingState) = ⟨false, true, false, r - 1 * d⟩
      rw [Nat.one_mul]
    | succ j ih =>
      show mentalizingStep .sealedParanoia pc d
          (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (j + 1)) =
        ⟨false, true, false, r - (j + 2) * d⟩
      rw [ih]
      show (⟨false, true, false, (r - (j + 1) * d) - d⟩ : MentalizingState) =
        ⟨false, true, false, r - (j + 2) * d⟩
      rw [Becoming.Naturals.sub_sub, ← Nat.succ_mul]
  have hZero : (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (r + 1)).res = 0 := by
    rw [hSucc r]
    change r - (r + 1) * d = 0
    have hle : r ≤ (r + 1) * d :=
      Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one r).symm) (Nat.mul_le_mul_left r hd))
        (Nat.mul_le_mul_right d (Nat.le_succ r))
    exact Becoming.sub_eq_zero_of_le hle
  refine ⟨?_, hZero, ?_, ?_⟩
  · intro k
    rw [hSucc k]
    exact ⟨rfl, rfl, rfl⟩
  · intro hKer
    have hReach : Reach (mentalizingProcess .sealedParanoia pc d) ⟨false, true, true, r⟩
        (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (r + 1)) :=
      (reach_det_iff_orbit (mentalizingStep .sealedParanoia pc d) ⟨false, true, true, r⟩ _).mpr ⟨r + 1, rfl⟩
    have hGe : floor ≤ (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (r + 1)).res :=
      hKer _ hReach
    rw [hZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloor
  · intro hOpen
    obtain ⟨u, hReach, hSus, _⟩ := hOpen ⟨false, true, true, r⟩ (Reach.refl _ _) _ rfl
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨false, true, true, r⟩ u).mp hReach
    cases t with
    | zero =>
      rw [← ht] at hSus
      cases hSus
    | succ k =>
      rw [← ht] at hSus
      change (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (k + 1)).suspicion = false at hSus
      rw [hSucc k] at hSus
      cases hSus

/-- **Theorem 3.7 (`paranoia_vs_open_inquiry_three_way_separation`):**
Exact three-way separation on the SAME benign-partner state `⟨false, true, true, r⟩`:
1. `openInquiryToM`: keeps `inquiryOpen = true`, clears suspicion, and preserves
   `Viability.Kernel ∧ OpenFuture`;
2. `passiveSuspicion`: leaves `inquiryOpen = true` and `clarifyCue = true` at every step `t`, yet
   never clarifies, draining reserve to `0` at step `r` (`¬ Viability.Kernel`, `¬ OpenFuture`);
3. `sealedParanoia` (`疑心生暗鬼`): actively closes `inquiryOpen = false` and silences
   `clarifyCue = false` at every `k + 1`, draining reserve to `0` at step `r + 1`
   (`¬ Viability.Kernel`, `¬ OpenFuture`). -/
theorem paranoia_vs_open_inquiry_three_way_separation
    (floor pc d r : Nat) (hFloor : 0 < floor) (hHead : floor + pc ≤ r) (hd : 0 < d) :
    (clarifyCue ⟨false, true, true, r⟩ ≠ clarifyCue ⟨true, true, true, r⟩) ∧
    (Viability.Kernel (mentalizingProcess .openInquiryToM pc d) (fun s => floor ≤ s.res) ⟨false, true, true, r⟩ ∧
     OpenFuture (mentalizingProcess .openInquiryToM pc d) (clearTrustTarget floor) ⟨false, true, true, r⟩ ∧
     ∀ t : Nat, (mentalizingOrbit .openInquiryToM pc d ⟨false, true, true, r⟩ t).inquiryOpen = true) ∧
    ((∀ t : Nat,
       (mentalizingOrbit .passiveSuspicion pc d ⟨false, true, true, r⟩ t).inquiryOpen = true ∧
       clarifyCue (mentalizingOrbit .passiveSuspicion pc d ⟨false, true, true, r⟩ t) = true) ∧
     (mentalizingOrbit .passiveSuspicion pc d ⟨false, true, true, r⟩ r).res = 0 ∧
     ¬ Viability.Kernel (mentalizingProcess .passiveSuspicion pc d) (fun s => floor ≤ s.res) ⟨false, true, true, r⟩ ∧
     ¬ OpenFuture (mentalizingProcess .passiveSuspicion pc d) (clearTrustTarget floor) ⟨false, true, true, r⟩) ∧
    ((∀ k : Nat,
       (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (k + 1)).inquiryOpen = false ∧
       clarifyCue (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (k + 1)) = false ∧
       (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (k + 1)).suspicion = true) ∧
     (mentalizingOrbit .sealedParanoia pc d ⟨false, true, true, r⟩ (r + 1)).res = 0 ∧
     ¬ Viability.Kernel (mentalizingProcess .sealedParanoia pc d) (fun s => floor ≤ s.res) ⟨false, true, true, r⟩ ∧
     ¬ OpenFuture (mentalizingProcess .sealedParanoia pc d) (clearTrustTarget floor) ⟨false, true, true, r⟩) := by
  have hPassOrb : ∀ t : Nat,
      mentalizingOrbit .passiveSuspicion pc d ⟨false, true, true, r⟩ t =
        ⟨false, true, true, r - t * d⟩ := by
    intro t
    induction t with
    | zero =>
      show (⟨false, true, true, r⟩ : MentalizingState) = ⟨false, true, true, r - 0 * d⟩
      rw [Nat.zero_mul, Nat.sub_zero]
    | succ k ih =>
      show mentalizingStep .passiveSuspicion pc d
          (mentalizingOrbit .passiveSuspicion pc d ⟨false, true, true, r⟩ k) =
        ⟨false, true, true, r - (k + 1) * d⟩
      rw [ih]
      show (⟨false, true, true, (r - k * d) - d⟩ : MentalizingState) =
        ⟨false, true, true, r - (k + 1) * d⟩
      rw [Becoming.Naturals.sub_sub, Nat.succ_mul]
  have hPassZero : (mentalizingOrbit .passiveSuspicion pc d ⟨false, true, true, r⟩ r).res = 0 := by
    rw [hPassOrb r]
    have hle : r ≤ r * d := by
      have hm := Nat.mul_le_mul_left r hd
      rw [Nat.mul_one] at hm
      exact hm
    exact Becoming.sub_eq_zero_of_le hle
  refine ⟨fun h => Bool.noConfusion h,
    open_inquiry_clears_false_suspicion_and_stays_viable floor pc d r hHead,
    ⟨?_, hPassZero, ?_, ?_⟩,
    sealed_paranoia_closes_inquiry_and_drains_to_zero floor pc d r hFloor hd⟩
  · intro t
    rw [hPassOrb t]
    exact ⟨rfl, rfl⟩
  · intro hKer
    have hReach : Reach (mentalizingProcess .passiveSuspicion pc d) ⟨false, true, true, r⟩
        (mentalizingOrbit .passiveSuspicion pc d ⟨false, true, true, r⟩ r) :=
      (reach_det_iff_orbit (mentalizingStep .passiveSuspicion pc d) ⟨false, true, true, r⟩ _).mpr ⟨r, rfl⟩
    have hGe : floor ≤ (mentalizingOrbit .passiveSuspicion pc d ⟨false, true, true, r⟩ r).res :=
      hKer _ hReach
    rw [hPassZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloor
  · intro hOpen
    obtain ⟨u, hReach, hSus, _⟩ := hOpen ⟨false, true, true, r⟩ (Reach.refl _ _) _ rfl
    obtain ⟨t, ht⟩ := (reach_det_iff_orbit _ ⟨false, true, true, r⟩ u).mp hReach
    rw [← ht] at hSus
    change (mentalizingOrbit .passiveSuspicion pc d ⟨false, true, true, r⟩ t).suspicion = false at hSus
    rw [hPassOrb t] at hSus
    cases hSus

/-- Two-agent social interaction state recording ego reserve, partner reserve, and whether ego's
1st-order Theory of Mind remains exact (`tomAccurate`). -/
structure SocialOutcome where
  egoRes : Nat
  partnerRes : Nat
  tomAccurate : Bool

/-- Two policies that BOTH maintain exact 1st-order ToM accuracy (`tomAccurate = true`):
- `cooperativeToMPolicy`: uses accurate ToM to sustain both reserves;
- `machiavellianToMPolicy`: uses the EXACT SAME accurate ToM to extract partner reserve into ego. -/
inductive SocialToMPolicy where
  | cooperativeToMPolicy
  | machiavellianToMPolicy

/-- One step under a ToM-accurate social policy. -/
def socialToMStep (pol : SocialToMPolicy) (s : SocialOutcome) : SocialOutcome :=
  match pol with
  | .cooperativeToMPolicy => ⟨s.egoRes, s.partnerRes, true⟩
  | .machiavellianToMPolicy =>
    match s.partnerRes with
    | 0 => ⟨s.egoRes, 0, true⟩
    | p + 1 => ⟨s.egoRes + 1, p, true⟩

/-- Orbit under `socialToMStep`. -/
abbrev socialToMOrbit (pol : SocialToMPolicy) (s₀ : SocialOutcome) (t : Nat) : SocialOutcome :=
  detOrbit (socialToMStep pol) s₀ t

/-- Descriptive law holding whenever ego maintains BOTH exact 1st-order ToM accuracy AND eternal
ego viability (`floor ≤ egoRes`). -/
def ToMAccuracyAndEgoSurvivalLaw (floor rEgo rPartner : Nat) (_ : Unit) (pol : SocialToMPolicy) : Prop :=
  ∀ t : Nat,
    (socialToMOrbit pol ⟨rEgo, rPartner, true⟩ t).tomAccurate = true ∧
    floor ≤ (socialToMOrbit pol ⟨rEgo, rPartner, true⟩ t).egoRes

/-- Normative mutual-care target (`生生`): BOTH ego and partner stay above `floor` at every step. -/
def MutualCare (floor rEgo rPartner : Nat) (pol : SocialToMPolicy) : Prop :=
  ∀ t : Nat,
    floor ≤ (socialToMOrbit pol ⟨rEgo, rPartner, true⟩ t).egoRes ∧
    floor ≤ (socialToMOrbit pol ⟨rEgo, rPartner, true⟩ t).partnerRes

/-- **Theorem 3.8 (`machiavellian_tom_accuracy_never_entails_care`):**
Machiavellian ToM Firewall:
1. BOTH `cooperativeToMPolicy` and `machiavellianToMPolicy` maintain exact 1st-order ToM accuracy
   (`tomAccurate = true`) and `floor ≤ egoRes` at EVERY step `t`;
2. `cooperativeToMPolicy` satisfies `MutualCare` (`floor ≤ partnerRes` eternally), whereas
   `machiavellianToMPolicy` drains `partnerRes` to `0 < floor` by step `rPartner + 1`;
3. `ToMAccuracyAndEgoSurvivalLaw` is `ParamIndep` over `SocialToMPolicy`, and applying
   `EvaluativeIndependence.Independent.not_entails` directly refutes any entailment from perfect
   ToM accuracy (+ ego viability) to `MutualCare`. -/
theorem machiavellian_tom_accuracy_never_entails_care
    (floor rEgo rPartner : Nat) (hFloorPos : 0 < floor)
    (hEgo : floor ≤ rEgo) (hPartner : floor ≤ rPartner) :
    (∀ pol : SocialToMPolicy, ToMAccuracyAndEgoSurvivalLaw floor rEgo rPartner () pol) ∧
    MutualCare floor rEgo rPartner .cooperativeToMPolicy ∧
    (socialToMOrbit .machiavellianToMPolicy ⟨rEgo, rPartner, true⟩ (rPartner + 1)).partnerRes = 0 ∧
    ¬ MutualCare floor rEgo rPartner .machiavellianToMPolicy ∧
    ParamIndep (ToMAccuracyAndEgoSurvivalLaw floor rEgo rPartner) ∧
    ¬ (∀ d pol, ToMAccuracyAndEgoSurvivalLaw floor rEgo rPartner d pol →
        MutualCare floor rEgo rPartner pol) := by
  have hCoopOrb : ∀ t : Nat,
      socialToMOrbit .cooperativeToMPolicy ⟨rEgo, rPartner, true⟩ t = ⟨rEgo, rPartner, true⟩ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      show socialToMStep .cooperativeToMPolicy
          (socialToMOrbit .cooperativeToMPolicy ⟨rEgo, rPartner, true⟩ k) = ⟨rEgo, rPartner, true⟩
      rw [ih]
      rfl
  have hMachInv : ∀ t : Nat,
      (socialToMOrbit .machiavellianToMPolicy ⟨rEgo, rPartner, true⟩ t).tomAccurate = true ∧
      rEgo ≤ (socialToMOrbit .machiavellianToMPolicy ⟨rEgo, rPartner, true⟩ t).egoRes ∧
      (socialToMOrbit .machiavellianToMPolicy ⟨rEgo, rPartner, true⟩ t).partnerRes = rPartner - t := by
    intro t
    induction t with
    | zero => exact ⟨rfl, Nat.le_refl rEgo, (Nat.sub_zero rPartner).symm⟩
    | succ k ih =>
      obtain ⟨_, hEgoLe, hPartEq⟩ := ih
      let st := socialToMOrbit .machiavellianToMPolicy ⟨rEgo, rPartner, true⟩ k
      show (socialToMStep .machiavellianToMPolicy st).tomAccurate = true ∧
        rEgo ≤ (socialToMStep .machiavellianToMPolicy st).egoRes ∧
        (socialToMStep .machiavellianToMPolicy st).partnerRes = rPartner - (k + 1)
      cases hP : st.partnerRes with
      | zero =>
        unfold socialToMStep
        rw [hP]
        have hSub0 : rPartner - (k + 1) = 0 := by
          rw [← Becoming.Naturals.sub_sub, ← hPartEq, hP]
        exact ⟨rfl, hEgoLe, hSub0.symm⟩
      | succ p =>
        unfold socialToMStep
        rw [hP]
        have hSubP : rPartner - (k + 1) = p := by
          rw [← Becoming.Naturals.sub_sub, ← hPartEq, hP]
          rfl
        exact ⟨rfl, Nat.le_trans hEgoLe (Nat.le_succ _), hSubP.symm⟩
  have hLawAll : ∀ pol : SocialToMPolicy, ToMAccuracyAndEgoSurvivalLaw floor rEgo rPartner () pol := by
    intro pol t
    cases pol with
    | cooperativeToMPolicy =>
      rw [hCoopOrb t]
      exact ⟨rfl, hEgo⟩
    | machiavellianToMPolicy =>
      have hm := hMachInv t
      exact ⟨hm.1, Nat.le_trans hEgo hm.2.1⟩
  have hCoopCare : MutualCare floor rEgo rPartner .cooperativeToMPolicy := by
    intro t
    rw [hCoopOrb t]
    exact ⟨hEgo, hPartner⟩
  have hMachZero :
      (socialToMOrbit .machiavellianToMPolicy ⟨rEgo, rPartner, true⟩ (rPartner + 1)).partnerRes = 0 := by
    rw [(hMachInv (rPartner + 1)).2.2]
    exact Becoming.sub_eq_zero_of_le (Nat.le_succ rPartner)
  have hMachNoCare : ¬ MutualCare floor rEgo rPartner .machiavellianToMPolicy := by
    intro hCare
    have hGe := (hCare (rPartner + 1)).2
    rw [hMachZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloorPos
  have hInd : ParamIndep (ToMAccuracyAndEgoSurvivalLaw floor rEgo rPartner) :=
    fun _ _ pol' _ => hLawAll pol'
  refine ⟨hLawAll, hCoopCare, hMachZero, hMachNoCare, hInd, ?_⟩
  intro hEnt
  exact EvaluativeIndependence.Independent.not_entails hInd hEnt hMachNoCare (hLawAll .cooperativeToMPolicy)

/-! ## §4. Firewalls 1 & 2 and Unified L1 Cognitive Master Theorem -/

/-- **Theorem 4.1 (`cognitive_firewall1_finite_calm_never_certifies`):**
Firewall 1 (Rule 2): for every finite horizon `T`, two traces agreeing identically on `0..T`
separate into eternal compliance `trGood` vs. post-horizon breach `trBad` at every `T + 1 + k`,
and every sound finite monitor outputs `.u` (undecided) on `trBad` throughout `0..T`. -/
theorem cognitive_firewall1_finite_calm_never_certifies
    (upStream : Nat → Nat) (drainMax T : Nat) :
    ∃ trGood trBad : Nat → PremiseRecognition.ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      PremiseRecognition.conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
        (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : PremiseRecognition.PremiseMonitor Nat,
        PremiseRecognition.MonitorSound (PremiseRecognition.conePlantPremise drainMax)
          PremiseRecognition.conePlantUpObs m →
        ∀ t, t ≤ T →
          m.refutes (PremiseRecognition.tracePrefix
            (PremiseRecognition.upStreamOf PremiseRecognition.conePlantUpObs trBad) t) = false ∧
          PremiseRecognition.monitorVerdict m
            (PremiseRecognition.tracePrefix
              (PremiseRecognition.upStreamOf PremiseRecognition.conePlantUpObs trBad) t) =
            Undecided.Value.u) := by
  obtain ⟨trG, trB, hEq, hPrem, hFail, hUp, _⟩ :=
    (PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise upStream drainMax T).1
  exact ⟨trG, trB, hEq, hPrem, hFail, hUp⟩

/-- **Theorem 4.2 (`cognitive_firewall2_dynamics_never_entail_normative_care`):**
Firewall 2: any satisfiable descriptive law of cognitive/social dynamics (`ParamIndep law`)
together with a counter-valuation `v₀` violating normative target `Target` never entails `Target`. -/
theorem cognitive_firewall2_dynamics_never_entail_normative_care
    {D V : Type} {law : D → V → Prop} {Target : V → Prop}
    (hInd : ParamIndep law)
    {d : D} {v v₀ : V} (hSat : law d v) (hCounter : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  fun hEnt => EvaluativeIndependence.Independent.not_entails hInd hEnt hCounter hSat

/-- **Theorem 4.3 (`cognitive_core_master_theorem`):**
Unified L1 zero-axiom master witness collecting all four structural pillars and both Firewalls:
1. Joy / Sufficiency vs. Hedonic Neutral Trap vs. Craving Ratchet 3-way separation on `⟨1, 2⟩`;
2. Positional sabotage dominance (`PosBetter 4 3 6 7` with a joint decrease), `RelativePosition`
   same-position fate split, and 3-way `EnvyMode` separation on `⟨1, 3, 3, 3⟩`;
3. Selected aligned/misaligned core membership and nonmembership, ordered partition sizes
   and the middle burden bound, open inquiry viability and attainable trust, sealed inquiry
   closure and loss of both properties, and the Machiavellian ToM accuracy witness;
4. Firewall 1 (`PremiseRecognition`) AND Firewall 2 (`EvaluativeIndependence.Independent.not_entails`). -/
theorem cognitive_core_master_theorem :
    ((Viability.Kernel (desireProcess .liveJoySufficiency 2 1 1) (fun s => 2 ≤ s.res) ⟨1, 2⟩ ∧
      OpenFuture (desireProcess .liveJoySufficiency 2 1 1) (headroomTarget 2 2) ⟨1, 2⟩) ∧
     (Viability.Kernel (desireProcess .hedonicNeutralTrap 2 1 1) (fun s => 2 ≤ s.res) ⟨1, 2⟩ ∧
      ¬ OpenFuture (desireProcess .hedonicNeutralTrap 2 1 1) (headroomTarget 2 2) ⟨1, 2⟩) ∧
     ((desireOrbit .cravingRatchet 2 1 1 ⟨1, 2⟩ 8).res = 0 ∧
      ¬ Viability.Kernel (desireProcess .cravingRatchet 2 1 1) (fun s => 2 ≤ s.res) ⟨1, 2⟩ ∧
      ¬ OpenFuture (desireProcess .cravingRatchet 2 1 1) (headroomTarget 2 2) ⟨1, 2⟩)) ∧
    ((PosBetter (5 - 1) (5 - 2) (5 + 1) (5 + 1 + 1) ∧
      (5 - 1) + (5 - 2) < 5 + 5 ∧
      5 + 5 < (5 + 1) + (5 + 1 + 1)) ∧
     ((∀ t : Nat, RelativePosition.Keeps RaceWithin.racers (Race.flow.drawn () t) (RaceWithin.flow.drawn () t)) ∧
      (∀ t f, RaceWithin.web.active t f) ∧
      (∀ k f, ¬ Race.web.active (0 + 2 + k) f)) ∧
     (Viability.Kernel (envyProcess .benignEmulation 1 1 1 0) (fun s => 2 ≤ s.resA ∧ 2 ≤ s.resB) ⟨1, 3, 3, 3⟩ ∧
      OpenFuture (envyProcess .benignEmulation 1 1 1 0) (mutualHighSkillTarget 2) ⟨1, 3, 3, 3⟩ ∧
      Viability.Kernel (envyProcess .passiveResentment 1 1 1 0) (fun s => 2 ≤ s.resA ∧ 2 ≤ s.resB) ⟨1, 3, 3, 3⟩ ∧
      ¬ OpenFuture (envyProcess .passiveResentment 1 1 1 0) (mutualHighSkillTarget 2) ⟨1, 3, 3, 3⟩ ∧
      ¬ Viability.Kernel (envyProcess .maliciousEnvy 1 1 1 0) (fun s => 2 ≤ s.resA ∧ 2 ≤ s.resB) ⟨1, 3, 3, 3⟩ ∧
      ¬ OpenFuture (envyProcess .maliciousEnvy 1 1 1 0) (mutualHighSkillTarget 2) ⟨1, 3, 3, 3⟩)) ∧
    ((ExtLe (extAdd (.fin 1)
        (worstTotalBurden tomMicroStates tomMicroActs tomStepDebit cognitiveUpkeepDraw
          tom1PerspectivePartition)) (.fin 4) ∧
      classCount tomMicroStates tom0EgocentricPartition <
        classCount tomMicroStates tom1PerspectivePartition ∧
      classCount tomMicroStates tom1PerspectivePartition <
        classCount tomMicroStates tomFullNestingPartition) ∧
     (ToMViabCore tomCoordStep tomAligned ⟨true, true⟩ ∧
      ¬ ToMViabCore tomCoordStep tomAligned ⟨true, false⟩) ∧
     (Viability.Kernel (mentalizingProcess .openInquiryToM 1 1) (fun s => 2 ≤ s.res) ⟨false, true, true, 3⟩ ∧
      OpenFuture (mentalizingProcess .openInquiryToM 1 1) (clearTrustTarget 2) ⟨false, true, true, 3⟩ ∧
      (∀ k : Nat, (mentalizingOrbit .sealedParanoia 1 1 ⟨false, true, true, 3⟩ (k + 1)).inquiryOpen = false) ∧
      ¬ Viability.Kernel (mentalizingProcess .sealedParanoia 1 1) (fun s => 2 ≤ s.res) ⟨false, true, true, 3⟩ ∧
      ¬ OpenFuture (mentalizingProcess .sealedParanoia 1 1) (clearTrustTarget 2) ⟨false, true, true, 3⟩) ∧
     ((∀ pol : SocialToMPolicy, ToMAccuracyAndEgoSurvivalLaw 2 2 2 () pol) ∧
      MutualCare 2 2 2 .cooperativeToMPolicy ∧
      ¬ MutualCare 2 2 2 .machiavellianToMPolicy ∧
      ¬ (∀ d pol, ToMAccuracyAndEgoSurvivalLaw 2 2 2 d pol → MutualCare 2 2 2 pol))) ∧
    ((∀ T : Nat, ∃ trGood trBad : Nat → PremiseRecognition.ConePlantState,
        (∀ t, t ≤ T → trGood t = trBad t) ∧
        PremiseRecognition.conePlantPremise 1 trGood ∧
        (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
          (trBad (T + 1 + k)).downBreach = false ∧
          (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ 1))) ∧
     (∀ (law : Unit → SocialToMPolicy → Prop),
        ParamIndep law → law () .cooperativeToMPolicy →
        ¬ (∀ d' p', law d' p' → MutualCare 2 2 2 p'))) := by
  have hDes := joy_vs_craving_ratchet_three_way_separation 2 2 1 1 2 2
    (Nat.zero_lt_succ 1) (Nat.le_refl 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self 2))
    (Nat.lt_succ_self 1) (Nat.zero_lt_succ 0)
  have hSab := positional_score_prefers_sabotage_over_mutual_growth 5 5 1 2 1
    (Nat.lt_succ_self 1) (Nat.le_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ 3)))
    (Nat.le_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))))
  have hPos := positional_zero_sum_and_level_blindness [()] (List.Mem.head []) (fun _ => 0) (fun _ => 0) 1
  have hEnvy := emulation_vs_malicious_envy_three_way_separation 2 1 1 1 0 1 3 3 3
    (Nat.zero_lt_succ 1) (Nat.le_refl 3) (Nat.le_succ 2)
    (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0)
  have hSw := tom_nesting_depth_sweet_spot
  have hEgo := egocentric_tom0_blinds_false_belief_coordination
  have hPar := paranoia_vs_open_inquiry_three_way_separation 2 1 1 3
    (Nat.zero_lt_succ 1) (Nat.le_refl 3) (Nat.zero_lt_succ 0)
  have hMach := machiavellian_tom_accuracy_never_entails_care 2 2 2
    (Nat.zero_lt_succ 1) (Nat.le_refl 2) (Nat.le_refl 2)
  refine ⟨hDes,
    ⟨hSab, hPos.2.2.2.2,
     ⟨hEnvy.1.1, hEnvy.1.2, hEnvy.2.1.2.1 rfl, hEnvy.2.1.2.2, hEnvy.2.2.2.2.1, hEnvy.2.2.2.2.2⟩⟩,
    ⟨⟨hSw.2.2.1, hSw.2.2.2.1, hSw.2.2.2.2⟩,
     ⟨hEgo.2.1, hEgo.2.2.1⟩,
     ⟨hPar.2.1.1, hPar.2.1.2.1, fun k => (hPar.2.2.2.1 k).1, hPar.2.2.2.2.2.1, hPar.2.2.2.2.2.2⟩,
     ⟨hMach.1, hMach.2.1, hMach.2.2.2.1, hMach.2.2.2.2.2⟩⟩,
    ⟨?_, fun _ hInd hSat =>
      cognitive_firewall2_dynamics_never_entail_normative_care hInd hSat hMach.2.2.2.1⟩⟩
  intro T
  obtain ⟨trG, trB, hEq, hPrem, hFail, _⟩ :=
    cognitive_firewall1_finite_calm_never_certifies (fun _ => 0) 1 T
  exact ⟨trG, trB, hEq, hPrem, hFail⟩

end CognitiveAttractors
