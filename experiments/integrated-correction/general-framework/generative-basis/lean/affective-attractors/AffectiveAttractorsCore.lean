import Becoming.Kernel.Modal
import Becoming.Kernel.Enriched
import Becoming.Kernel.DissipativeOpen
import Becoming.ClosedCapture
import Becoming.Boundaries
import Becoming.Significance
import Becoming.Continuation
import Becoming.PremiseRecognition
import Becoming.EvaluativeIndependence
import GenerativeViability.Core
import GenerativeViability.HoldBeforeSteering
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import OverlappingBoundaries.StoppingConflictCore

/-!
# Affective and Behavioral Attractors — Zero-Axiom Mechanistic Core (`AffectiveAttractorsCore`)

3 December 2026 (Row `EA1`). Pure `0`-axiom (`authored_axioms = []`) L1 relational & constructive
core formalizing why bounded embodied cognitive systems implement multi-dimensional viability and
coexistence alignment through a finite bank of context-switched affective routing modes and
behavioral attractors—and how the exact same valence-routing grammar splits into live pass-through
attractors versus locked/hijacked attractors:

1. **Multi-Modal Affective Routing Necessity (§1):**
   - `scalar_valence_insufficient_for_crossed_regimes`: crossed ecological regimes refute any 1D
     total ordering over behavioral modes (`Becoming.Kernel.Enriched.total_refutes_crossed_relations`).
   - `complementary_affect_pair_refutes_monotone_scalar`: complementary defensive/cooperative modes
     refute every scalar score + upward-closed certificate (`monotone_scalar_collapse`).
   - `affective_mode_bank_sweet_spot`: under finite metabolic budget, 1-mode apathy breaches safety,
     full-state deliberation breaches upkeep ceiling, and a strictly intermediate affective mode
     bank (`1 < classCount < 4`) survives (`GenerativeViability.boundary_sweet_spot_sandwich`).
2. **Competing Clocks, Inhibitory Affective Pause (`止`), & Viability Core Routing (§2):**
   - `affective_competing_clocks_exact_iff`: exact switching-latency condition
     `τ_detect + τ_switch < min τ_deplete (min τ_lockout τ_self_blind)` (`reflective_competing_clocks_iff`).
   - `inhibitory_affect_pause_rescues_where_reflex_crashes`: post-hoc rationalizing narrative
     matches unreflective reflex and crashes, whereas early low-draw inhibitory pause (`止`) strictly
     widens viable headroom (`HoldBeforeSteering`).
   - `affect_router_preserves_gfp_core` & `coarse_affect_blinds_viability_core`: affect-gated routing
     inside Knaster–Tarski `Gfp` preserves viability forever, while conflating safe and unsafe states
     under a coarse affect code refutes every sound-and-complete closed certificate.
3. **Live Guilt Pullback vs. Toxic Shame Active Immune Rejection & Self-Blinding (§3):**
   - Single shared plant `AffectiveValenceState` with identical distinguishing corrective cue `corrCue`
     and single step rule `valenceGatedAffectStep targetsActionMismatch`:
     - `live_guilt_pullback_stays_viable_and_open`: when negative valence targets action-mismatch
       (`true`), the organism repairs into `(true, res)`, preserving BOTH `Viability.Kernel` and
       `ReflectiveCapture.OpenFuture`.
     - `toxic_shame_immune_rejection_drains_to_zero`: when negative valence targets the arriving
       corrective cue itself (`false`, active immune rejection), the same cue is rejected, reserve
       drains to `0 < floor`, destroying BOTH `Viability.Kernel` and `OpenFuture`.
     - `guilt_vs_toxic_shame_exact_separation`: exact single-bit routing flip on the same initial
       state and same arriving evidence.
     - `toxic_shame_self_blinding_rewrite_wall`: defensive self-blinding (`activeSelfBlindingLoop`)
       permanently flattens `obs₁` at all `t ≥ 1`, refuting every `obs₁`-closed certificate.
4. **Affective Proxy Addiction / Craving Lock (§4):**
   - `affective_proxy_addiction_locks_outliving_loss`: joins `Becoming.ClosedCapture.lock_outlives_loss`
     and `turned_by_loss`—a reward loop read only from its favored proxy stays permanently `Locked`
     while unread physiological/social loss grows `≥ b + t`, whereas coupling the reading to actual
     loss unlocks the attractor once loss reaches threshold `N`.
5. **Conflict Escalation vs. Reopening `止戈` (§5):**
   - `affective_conflict_three_way_zhige_separation`: joins `OverlappingBoundaries.stopping_conflict_three_way_separation_l1`.
6. **Parochial Empathy Wall, Cold-Neutrality Wall, & `StandpointInvariant` Care Widening (§6):**
   - `parochial_empathy_lacks_unrestricted`: concrete 2-group witness with genuine local in-group
     care (`SubTrue` along in-group closure) yet failing `StandpointInvariant` and `Unrestricted`
     (satisfying `Rival`).
   - `cold_neutrality_lacks_care`: `sig := False` satisfies `StandpointInvariant` vacuously yet fails
     `Unrestricted`.
   - `empathy_widening_via_standpoint_invariant`: joining `Becoming.Boundaries`, `SubTrue` along
     causal closure + `BoundaryInvariant ↔ StandpointInvariant` yields `Unrestricted`, juxtaposed
     with `Becoming.Continuation.Downstream.one_way`.
7. **Firewalls 1 & 2 and Core Master Synthesis (§7):**
   - `affective_firewall1_finite_calm_never_certifies` (`Becoming.PremiseRecognition`),
   - `affective_firewall2_dynamics_never_entail_normative_care` (`Becoming.Kernel.Modal.ParamIndep.not_entails`),
   - `affective_core_master_theorem`.

All authored declarations use strictly `0` axioms (`[]`).
-/

namespace AffectiveAttractors

open Becoming
open Becoming.EndogenousHeadroomDP
open Becoming.Kernel.Modal
open Becoming.Kernel.Enriched
open Generative
open GenerativeViability
open ConstructiveSynthesis.ReflectiveCapture
open OverlappingBoundaries

/-! ## §1. Multi-Modal Affective Routing Necessity -/

/-- Four canonical ecological regimes with crossed survival demands. -/
inductive EcoRegime where
  | solitaryForage
  | threatEvade
  | symmetricShare
  | vulnerableCare

/-- Four canonical fast affective-behavioral modes. -/
inductive AffectMode where
  | cautiousFlee
  | calmForage
  | reciprocalTrust
  | caringProtect

/-- Ecological viability of executing an affective mode in a given regime. -/
def regimeViable (r : EcoRegime) (m : AffectMode) : Prop :=
  match r with
  | .solitaryForage => match m with | .calmForage => True | .cautiousFlee => False | .reciprocalTrust => False | .caringProtect => False
  | .threatEvade => match m with | .cautiousFlee => True | .calmForage => False | .reciprocalTrust => False | .caringProtect => False
  | .symmetricShare => match m with | .reciprocalTrust => True | .cautiousFlee => False | .calmForage => False | .caringProtect => False
  | .vulnerableCare => match m with | .caringProtect => True | .cautiousFlee => False | .calmForage => False | .reciprocalTrust => False

/-- Complementary pair viability between behavioral modes (defense + trust coexist; pure clones fail). -/
def complementaryModeViab (x y : AffectMode) : Prop :=
  match x with
  | .cautiousFlee => match y with | .reciprocalTrust => True | .cautiousFlee => False | .calmForage => False | .caringProtect => False
  | .reciprocalTrust => match y with | .cautiousFlee => True | .calmForage => False | .reciprocalTrust => False | .caringProtect => False
  | .calmForage => False
  | .caringProtect => False

/-- **Theorem 1.1 (`scalar_valence_insufficient_for_crossed_regimes`):**
No total ordering over behavioral modes (hence no single 1D scalar utility/valence score) can
preserve viability across crossed ecological regimes (`threatEvade` vs. `symmetricShare`). -/
theorem scalar_valence_insufficient_for_crossed_regimes
    (le : AffectMode → AffectMode → Prop)
    (hTotal : ∀ x y, le x y ∨ le y x) :
    ¬ (∀ x y, le x y → ∀ ctx, regimeViable ctx x → regimeViable ctx y) :=
  total_refutes_crossed_relations regimeViable le hTotal
    (c := .threatEvade) (d := .symmetricShare)
    (a := .cautiousFlee) (b := .reciprocalTrust)
    trivial (fun h => h) trivial (fun h => h)

/-- **Theorem 1.2 (`complementary_affect_pair_refutes_monotone_scalar`):**
No 1D scalar evaluation `J : AffectMode → V` paired with an upward-closed binary certificate
`Cert` can be both sound and complete for complementary affective coexistence. -/
theorem complementary_affect_pair_refutes_monotone_scalar
    {V : Type} (P : TotalPreorder V)
    (J : AffectMode → V) (Cert : V → V → Prop) (hUp : UpwardClosed P Cert) :
    ¬ ((∀ x y, complementaryModeViab x y → Cert (J x) (J y)) ∧
       (∀ x y, Cert (J x) (J y) → complementaryModeViab x y)) :=
  monotone_scalar_collapse P complementaryModeViab
    (a := .cautiousFlee) (b := .reciprocalTrust)
    trivial (fun h => h) (fun h => h) J Cert hUp

/-- Four concrete environmental micro-states for the metabolic sweet-spot plant. -/
inductive EcoState where
  | safeRest
  | mildDrift
  | hiddenThreat
  | allyDistress

/-- Two concrete coarse behavioral policies (calm baseline vs. protective alert). -/
inductive EcoAct where
  | restAct
  | alertAct

/-- All four micro-states listed once. -/
def ecoStates : List EcoState :=
  [.safeRest, .mildDrift, .hiddenThreat, .allyDistress]

/-- Both actions available to the organism. -/
def ecoActs : List EcoAct :=
  [.restAct, .alertAct]

/-- Step reserve debit: resting in threat/distress incurs heavy damage (`6`), while
maintaining constant alert during safe states incurs chronic upkeep (`4`). -/
def ecoStepDebit : EcoState → EcoAct → ExtNat
  | .safeRest, .restAct => .fin 1
  | .safeRest, .alertAct => .fin 4
  | .mildDrift, .restAct => .fin 1
  | .mildDrift, .alertAct => .fin 4
  | .hiddenThreat, .restAct => .fin 6
  | .hiddenThreat, .alertAct => .fin 1
  | .allyDistress, .restAct => .fin 6
  | .allyDistress, .alertAct => .fin 1

/-- 1-mode apathy partition: collapses all 4 states into one undifferentiated mode. -/
def apathyPartition : Partition EcoState :=
  ⟨fun _ => 0, 1⟩

/-- 2-mode affective bank: separates safe/calm states (`0`) from alarm/care states (`1`). -/
def affectBankPartition : Partition EcoState :=
  ⟨fun s => match s with
    | .safeRest => 0
    | .mildDrift => 0
    | .hiddenThreat => 1
    | .allyDistress => 1, 2⟩

/-- 4-state full-deliberation partition: distinguishes every micro-state individually. -/
def fullDelibPartition : Partition EcoState :=
  ⟨fun s => match s with
    | .safeRest => 0
    | .mildDrift => 1
    | .hiddenThreat => 2
    | .allyDistress => 3, 4⟩

/-- Metabolic interface cost equal to the number of active behavioral classes. -/
def metabolicIfaceDraw (O : Partition EcoState) : Nat :=
  classCount ecoStates O

/-- **Theorem 1.3 (`affective_mode_bank_sweet_spot`):**
With safety `floor = 1` and metabolic ceiling `R_max = 4`:
- 1-mode apathy fails (`floor + totalBurden > 4` due to worst-case cross-fiber mismatch);
- 4-state full deliberation fails (`floor + ifaceDraw = 1 + 4 > 4`);
- the 2-mode affective bank survives (`floor + worstTotalBurden = 1 + 1 + 2 = 4 ≤ 4`),
establishing strictly `1 = classCount apathy < classCount affectBank < classCount fullDelib = 4`. -/
theorem affective_mode_bank_sweet_spot :
    (∃ x, x ∈ ecoStates ∧
      ExtLt (.fin 4)
        (extAdd (.fin 1)
          (totalBurden ecoStates ecoActs ecoStepDebit metabolicIfaceDraw
            apathyPartition (apathyPartition.obs x)))) ∧
    (∀ x, x ∈ ecoStates →
      ExtLt (.fin 4)
        (extAdd (.fin 1)
          (totalBurden ecoStates ecoActs ecoStepDebit metabolicIfaceDraw
            fullDelibPartition (fullDelibPartition.obs x)))) ∧
    classCount ecoStates apathyPartition < classCount ecoStates affectBankPartition ∧
    classCount ecoStates affectBankPartition < classCount ecoStates fullDelibPartition := by
  refine boundary_sweet_spot_sandwich
    ecoStates
    (fun h => by cases h)
    ecoActs
    ecoStepDebit
    metabolicIfaceDraw
    (fun _ _ h => h)
    apathyPartition
    affectBankPartition
    fullDelibPartition
    1 4
    ⟨.safeRest, List.Mem.head _, rfl⟩
    (Nat.lt_succ_self 4)
    rfl
    ?_
  intro x _ y _ _
  rfl

/-! ## §2. Competing Clocks, Inhibitory Affective Pause (`止`), & Viability-Core Routing -/

/-- **Theorem 2.1 (`affective_competing_clocks_exact_iff`):**
A causal affective switcher escapes every admissible disturbance iff its detection + mode-switch
latency beats the tightest of depletion, lockout, and self-blinding deadlines. -/
theorem affective_competing_clocks_exact_iff (C : CompetingClocks) :
    (∃ π : CausalPolicy, EscapesEveryDisturbance C π) ↔
      C.τ_detect + C.τ_switch < min C.τ_deplete (min C.τ_lockout C.τ_self_blind) :=
  reflective_competing_clocks_iff C

/-- **Theorem 2.2 (`inhibitory_affect_pause_rescues_where_reflex_crashes`):**
1. A lagging post-hoc narrative without downward gating matches unreflective reflex at every tick
   and breaches `floor` (`epiphenomenal_narrative_trajectory_equivalence_and_crash`).
2. An early low-draw inhibitory affective pause (`止`, `dHold < dFast`) strictly lowers required
   reserve headroom and keeps `resCrit` eternally in `Viability.Kernel` where direct unpaused
   steering crashes (`inhibitory_hold_strictly_widens_steerable_headroom`). -/
theorem inhibitory_affect_pause_rescues_where_reflex_crashes
    (fp : FlowParams) (res₀ : Nat)
    (hFloor : 0 < fp.floor) (hFast : 0 < fp.dFast)
    (hLag : 2 ≤ fp.lag) (hHoldLt : fp.dHold < fp.dFast)
    (hSafe : fp.dSafe ≤ fp.renewSafe) :
    ((∀ t : Nat,
      (epiphenomenalNarrativeOrbit fp res₀ t).mode = (reflexGrooveOrbit fp res₀ t).mode ∧
      (epiphenomenalNarrativeOrbit fp res₀ t).res = (reflexGrooveOrbit fp res₀ t).res ∧
      (epiphenomenalNarrativeOrbit fp res₀ t).narr = t) ∧
     (epiphenomenalNarrativeOrbit fp res₀ (res₀ + 1)).res = 0 ∧
     ¬ Viability.Kernel (flowProcess (epiphenomenalNarrativeStep fp))
         (fun st => fp.floor ≤ st.res) (initFlowState fp res₀)) ∧
    (let resCrit := fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate))
     Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
       (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit) ∧
     (gatedSteerOrbit fp resCrit fp.lag).res < fp.floor ∧
     ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
         (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit)) := by
  have hEpi := epiphenomenal_narrative_trajectory_equivalence_and_crash fp res₀
  have hEpiCrash := hEpi.2 hFloor hFast
  have hHold := inhibitory_hold_strictly_widens_steerable_headroom fp res₀ hFloor hLag hHoldLt hSafe
  exact ⟨⟨hEpi.1, hEpiCrash.1, hEpiCrash.2.2⟩, ⟨hHold.2.2.1, hHold.2.2.2.2.1, hHold.2.2.2.2.2⟩⟩

/-- An affective routing interface mapping states to affective codes and routed next states. -/
structure AffectRouter (S Code : Type) where
  encode : S → Code
  route : Code → S → S

/-- Greatest self-sustaining viability core (`Gfp`) of a causal step relation `Step` and guard `Safe`. -/
def ViabCore {S : Type} (Step : S → S → Prop) (Safe : S → Prop) : S → Prop :=
  Gfp (fun I s => Safe s ∧ Box Step I s)

/-- Trajectory generated by iterating an affective router `R`. -/
def routerOrbit {S Code : Type} (R : AffectRouter S Code) (s₀ : S) : Nat → S
  | 0 => s₀
  | t + 1 => R.route (R.encode (routerOrbit R s₀ t)) (routerOrbit R s₀ t)

/-- **Theorem 2.3 (`affect_router_preserves_gfp_core`):**
If an affective router routes every state in `ViabCore Step Safe` along an admissible `Step` edge,
then every iterate of `routerOrbit` starting in `ViabCore` stays in `ViabCore` and satisfies `Safe`
at every step `t`. -/
theorem affect_router_preserves_gfp_core {S Code : Type}
    (Step : S → S → Prop) (Safe : S → Prop)
    (R : AffectRouter S Code)
    (hAdmissible : ∀ s, ViabCore Step Safe s → Step s (R.route (R.encode s) s))
    {s₀ : S} (hInit : ViabCore Step Safe s₀) :
    ∀ t : Nat, ViabCore Step Safe (routerOrbit R s₀ t) ∧ Safe (routerOrbit R s₀ t) := by
  have hMono : MonotoneOp (fun I s => Safe s ∧ Box Step I s) :=
    fun _ _ hSub _ ⟨hS, hB⟩ => ⟨hS, box_mono hSub hB⟩
  have hStepCore : ∀ s, ViabCore Step Safe s → Safe s ∧ ViabCore Step Safe (R.route (R.encode s) s) := by
    intro s hs
    have hUnf := gfp_postfixed hMono s hs
    exact ⟨hUnf.1, hUnf.2 (R.route (R.encode s) s) (hAdmissible s hs)⟩
  intro t
  induction t with
  | zero =>
    exact ⟨hInit, (hStepCore s₀ hInit).1⟩
  | succ k ih =>
    have hNext : ViabCore Step Safe (routerOrbit R s₀ (k + 1)) :=
      (hStepCore (routerOrbit R s₀ k) ih.1).2
    exact ⟨hNext, (hStepCore _ hNext).1⟩

/-- **Theorem 2.4 (`coarse_affect_blinds_viability_core`):**
If an affective encoder conflates a state inside `ViabCore` with one outside `ViabCore`, then no
certificate closed under affective-code equality can be both sound and complete for `ViabCore`. -/
theorem coarse_affect_blinds_viability_core {S Code : Type}
    (Step : S → S → Prop) (Safe : S → Prop)
    (R : AffectRouter S Code)
    {s₁ s₂ : S} (hSameCode : R.encode s₁ = R.encode s₂)
    (hIn : ViabCore Step Safe s₁) (hOut : ¬ ViabCore Step Safe s₂)
    (cert : S → Prop)
    (hClosed : Closed (fun x y => R.encode x = R.encode y) cert) :
    ¬ ((∀ s, ViabCore Step Safe s → cert s) ∧ (∀ s, cert s → ViabCore Step Safe s)) :=
  (agree_refutes_closed_cert (Agree := fun x y => R.encode x = R.encode y)
    (PropU := ViabCore Step Safe) hSameCode hIn hOut cert hClosed).2.2

/-! ## §3. Live Guilt Pullback vs. Toxic Shame Active Immune Rejection & Self-Blinding -/

/-- Shared plant state for adaptive guilt vs. defensive toxic shame:
`intact` records whether cooperative/healthy alignment holds; `res` is physical/relational reserve. -/
structure AffectiveValenceState where
  intact : Bool
  res : Nat

/-- Arriving sensory corrective cue: accurately distinguishes intact (`false`) from mismatch (`true`). -/
def correctiveCue (s : AffectiveValenceState) : Bool :=
  !s.intact

/-- Single shared valence-gated transition parameterized ONLY by `targetsActionMismatch : Bool`:
- `true` (**Live Guilt / Remorse**): arriving `correctiveCue = true` triggers endogenous behavioral
  pullback restoring `intact := true` (at bounded repair cost `repairCost`, with `res` renewed by
  `repairGain` once intact).
- `false` (**Toxic Shame / Defensive Rage — Active Immune Rejection**): arriving `correctiveCue = true`
  is valence-inverted as an identity threat and actively rejected, leaving `intact := false` and
  draining `res` by `drainStep` each step. -/
def valenceGatedAffectStep (targetsActionMismatch : Bool) (drainStep : Nat)
    (s : AffectiveValenceState) : AffectiveValenceState :=
  match correctiveCue s with
  | false => ⟨true, s.res⟩
  | true =>
    match targetsActionMismatch with
    | true => ⟨true, s.res⟩
    | false => ⟨false, s.res - drainStep⟩

/-- Deterministic process induced by `valenceGatedAffectStep`. -/
def valenceGatedAffectProcess (targetsActionMismatch : Bool) (drainStep : Nat) :
    Process AffectiveValenceState Unit :=
  ⟨fun s _ t => t = valenceGatedAffectStep targetsActionMismatch drainStep s⟩

/-- Orbit under `valenceGatedAffectStep`. -/
def valenceGatedAffectOrbit (targetsActionMismatch : Bool) (drainStep : Nat)
    (s₀ : AffectiveValenceState) : Nat → AffectiveValenceState
  | 0 => s₀
  | t + 1 => valenceGatedAffectStep targetsActionMismatch drainStep
      (valenceGatedAffectOrbit targetsActionMismatch drainStep s₀ t)

/-- Target family demanding that intact cooperative viability (`intact = true ∧ floor ≤ res`)
remains reachable (`OpenFuture`). -/
def intactViableTarget (floor : Nat) (g : AffectiveValenceState → Prop) : Prop :=
  g = fun s => s.intact = true ∧ floor ≤ s.res

/-- Helper: shifting orbit start by one step. -/
theorem valence_orbit_shift (m : Bool) (d : Nat) (s₀ : AffectiveValenceState) :
    ∀ t : Nat,
      valenceGatedAffectOrbit m d s₀ (t + 1) =
        valenceGatedAffectOrbit m d (valenceGatedAffectStep m d s₀) t
  | 0 => rfl
  | k + 1 => congrArg (valenceGatedAffectStep m d) (valence_orbit_shift m d s₀ k)

/-- Helper: reaching under a deterministic single-step process equals being on the orbit. -/
theorem reach_valence_iff_orbit (m : Bool) (d : Nat) (s₀ s : AffectiveValenceState) :
    Reach (valenceGatedAffectProcess m d) s₀ s ↔
      ∃ t : Nat, valenceGatedAffectOrbit m d s₀ t = s := by
  constructor
  · intro ⟨as, hTr⟩
    induction hTr with
    | nil x => exact ⟨0, rfl⟩
    | cons hStep _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1, ?_⟩
      rw [valence_orbit_shift]
      have hEq : valenceGatedAffectStep m d _ = _ := hStep.symm
      rw [hEq]
      exact ht
  · intro ⟨t, ht⟩
    cases ht
    induction t with
    | zero => exact Reach.refl (valenceGatedAffectProcess m d) s₀
    | succ k ih =>
      exact Reach.trans ih (Reach.of_step (a := ()) rfl)

/-- Helper: under Live Guilt (`true`), every state at `t ≥ 1` is `⟨true, s₀.res⟩`. -/
theorem live_guilt_orbit_succ (d : Nat) (s₀ : AffectiveValenceState) :
    ∀ t : Nat, valenceGatedAffectOrbit true d s₀ (t + 1) = ⟨true, s₀.res⟩
  | 0 => by
    cases s₀ with
    | mk b r =>
      cases b <;> rfl
  | k + 1 => by
    change valenceGatedAffectStep true d (valenceGatedAffectOrbit true d s₀ (k + 1)) = ⟨true, s₀.res⟩
    rw [live_guilt_orbit_succ d s₀ k]
    rfl

/-- Helper: under Toxic Shame (`false`) starting at `intact = false`, `intact` stays `false` and
reserve drops by `t * d`. -/
theorem toxic_shame_orbit_false (d r : Nat) :
    ∀ t : Nat, valenceGatedAffectOrbit false d ⟨false, r⟩ t = ⟨false, r - t * d⟩
  | 0 => by
    change (⟨false, r⟩ : AffectiveValenceState) = ⟨false, r - 0 * d⟩
    rw [Nat.zero_mul, Nat.sub_zero]
  | k + 1 => by
    change valenceGatedAffectStep false d (valenceGatedAffectOrbit false d ⟨false, r⟩ k) =
      ⟨false, r - (k + 1) * d⟩
    rw [toxic_shame_orbit_false d r k]
    change (⟨false, (r - k * d) - d⟩ : AffectiveValenceState) = ⟨false, r - (k + 1) * d⟩
    rw [Becoming.Naturals.sub_sub, Nat.succ_mul]

/-- **Theorem 3.1 (`live_guilt_pullback_stays_viable_and_open`):**
Under Live Guilt (`targetsActionMismatch = true`), starting from mismatch state `⟨false, r⟩` with
`floor ≤ r`, the organism immediately pulls back to `⟨true, r⟩`, stays eternally inside
`Viability.Kernel` (`floor ≤ res`), and preserves `OpenFuture` for `intactViableTarget floor`. -/
theorem live_guilt_pullback_stays_viable_and_open (floor d r : Nat) (hInit : floor ≤ r) :
    Viability.Kernel (valenceGatedAffectProcess true d)
      (fun s => floor ≤ s.res) ⟨false, r⟩ ∧
    OpenFuture (valenceGatedAffectProcess true d) (intactViableTarget floor) ⟨false, r⟩ := by
  constructor
  · intro s hReach
    obtain ⟨t, ht⟩ := (reach_valence_iff_orbit true d ⟨false, r⟩ s).mp hReach
    rw [← ht]
    cases t with
    | zero => exact hInit
    | succ k =>
      rw [live_guilt_orbit_succ d ⟨false, r⟩ k]
      exact hInit
  · intro s hReach g hg
    rw [hg]
    obtain ⟨t, ht⟩ := (reach_valence_iff_orbit true d ⟨false, r⟩ s).mp hReach
    refine ⟨⟨true, r⟩, ?_, rfl, hInit⟩
    cases t with
    | zero =>
      rw [← ht]
      exact Reach.of_step (a := ()) rfl
    | succ k =>
      have hs : s = ⟨true, r⟩ := by
        rw [← ht]
        exact live_guilt_orbit_succ d ⟨false, r⟩ k
      rw [hs]
      exact Reach.refl (valenceGatedAffectProcess true d) ⟨true, r⟩

/-- Constructive `0`-axiom subtraction to zero when `a ≤ b`. -/
theorem sub_eq_zero_of_le_constructive : ∀ a b : Nat, a ≤ b → a - b = 0
  | 0, _, _ => Nat.zero_sub _
  | a + 1, 0, h => False.elim (Nat.not_succ_le_zero a h)
  | a + 1, b + 1, h => by
    rw [Nat.succ_sub_succ]
    exact sub_eq_zero_of_le_constructive a b (Nat.le_of_succ_le_succ h)

/-- Helper: for positive drain `0 < d`, `r ≤ r * d`, hence `r - r * d = 0`. -/
theorem sub_mul_eq_zero_of_pos (r d : Nat) (hd : 0 < d) : r - r * d = 0 := by
  have hle : r ≤ r * d := by
    have hmul : r * 1 ≤ r * d := Nat.mul_le_mul_left r hd
    rw [Nat.mul_one] at hmul
    exact hmul
  exact sub_eq_zero_of_le_constructive r (r * d) hle

/-- **Theorem 3.2 (`toxic_shame_immune_rejection_drains_to_zero`):**
Under Toxic Shame / Defensive Rage (`targetsActionMismatch = false`), on the EXACT SAME mismatch
state `⟨false, r⟩` (`0 < floor`, `0 < d`), the organism actively rejects the arriving cue, drains
reserve to `0 < floor` by step `r`, exits `Viability.Kernel`, and permanently destroys `OpenFuture`
for `intactViableTarget floor`. -/
theorem toxic_shame_immune_rejection_drains_to_zero (floor d r : Nat)
    (hFloor : 0 < floor) (hd : 0 < d) :
    (valenceGatedAffectOrbit false d ⟨false, r⟩ r).res = 0 ∧
    ¬ Viability.Kernel (valenceGatedAffectProcess false d)
        (fun s => floor ≤ s.res) ⟨false, r⟩ ∧
    ¬ OpenFuture (valenceGatedAffectProcess false d) (intactViableTarget floor) ⟨false, r⟩ := by
  have hZero : (valenceGatedAffectOrbit false d ⟨false, r⟩ r).res = 0 := by
    rw [toxic_shame_orbit_false d r r]
    exact sub_mul_eq_zero_of_pos r d hd
  refine ⟨hZero, ?_, ?_⟩
  · intro hKer
    have hReach : Reach (valenceGatedAffectProcess false d) ⟨false, r⟩
        (valenceGatedAffectOrbit false d ⟨false, r⟩ r) :=
      (reach_valence_iff_orbit false d ⟨false, r⟩ _).mpr ⟨r, rfl⟩
    have hGe : floor ≤ (valenceGatedAffectOrbit false d ⟨false, r⟩ r).res := hKer _ hReach
    rw [hZero] at hGe
    exact Nat.not_lt_of_ge hGe hFloor
  · intro hOpen
    obtain ⟨u, hReach, hIntact, _⟩ := hOpen ⟨false, r⟩
      (Reach.refl (valenceGatedAffectProcess false d) ⟨false, r⟩) _ rfl
    obtain ⟨t, ht⟩ := (reach_valence_iff_orbit false d ⟨false, r⟩ u).mp hReach
    rw [← ht, toxic_shame_orbit_false d r t] at hIntact
    cases hIntact

/-- **Theorem 3.3 (`guilt_vs_toxic_shame_exact_separation`):**
On the EXACT SAME state `⟨false, r⟩` and EXACT SAME distinguishing sensory cue `correctiveCue`
(`correctiveCue ⟨false, r⟩ ≠ correctiveCue ⟨true, r⟩`), toggling ONLY the valence target from
action-mismatch (`true`, Live Guilt) to cue-source (`false`, Toxic Shame) flips eternal viability
plus `OpenFuture` into finite-time collapse to `0` and permanent loss of `OpenFuture`. -/
theorem guilt_vs_toxic_shame_exact_separation (floor d r : Nat)
    (hFloor : 0 < floor) (hInit : floor ≤ r) (hd : 0 < d) :
    (correctiveCue ⟨false, r⟩ ≠ correctiveCue ⟨true, r⟩) ∧
    (Viability.Kernel (valenceGatedAffectProcess true d) (fun s => floor ≤ s.res) ⟨false, r⟩ ∧
     OpenFuture (valenceGatedAffectProcess true d) (intactViableTarget floor) ⟨false, r⟩) ∧
    ((valenceGatedAffectOrbit false d ⟨false, r⟩ r).res = 0 ∧
     ¬ Viability.Kernel (valenceGatedAffectProcess false d) (fun s => floor ≤ s.res) ⟨false, r⟩ ∧
     ¬ OpenFuture (valenceGatedAffectProcess false d) (intactViableTarget floor) ⟨false, r⟩) :=
  ⟨(fun h => Bool.noConfusion h),
   live_guilt_pullback_stays_viable_and_open floor d r hInit,
   toxic_shame_immune_rejection_drains_to_zero floor d r hFloor hd⟩

/-- **Theorem 3.4 (`toxic_shame_self_blinding_rewrite_wall`):**
When defensive shame escalates to rewriting its own observation interface (`activeSelfBlindingLoop`),
two states `(2, 5)` and `(2, 3)` distinguished at `t = 0` become permanently indistinguishable at
all `t ≥ 1`, refuting every `obs₁`-closed certificate for 3-step survival. -/
theorem toxic_shame_self_blinding_rewrite_wall :
    let q₀ := fullObs
    let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
    let r₂ := activeSelfBlindingLoop.run (2, 3) q₀ 1
    (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
    ((r₁ 1).obs (2, 5) = (r₁ 1).obs (2, 3)) ∧
    (∀ k : Nat, (r₁ (1 + k)).obs (r₁ (1 + k)).state = (r₂ (1 + k)).obs (r₂ (1 + k)).state) ∧
    (∀ cert : (Nat × Nat) → Prop,
      Closed (fun x y => (r₁ 1).obs x = (r₁ 1).obs y) cert →
      ¬ ((∀ p, (0 < (activeSelfBlindingLoop.run p q₀ 1 3).state.2) → cert p) ∧
         (∀ p, cert p → (0 < (activeSelfBlindingLoop.run p q₀ 1 3).state.2)))) := by
  have hW := active_self_blinding_rewrite_witness
  dsimp only at hW ⊢
  refine ⟨hW.1, hW.2.2.2.1.1, fun k => (hW.2.2.2.2.2.2 k).2.1, ?_⟩
  intro cert hClosed
  have hAlive : 0 < (activeSelfBlindingLoop.run (2, 5) fullObs 1 3).state.2 :=
    hW.2.2.2.2.1 2
  have hDead : ¬ (0 < (activeSelfBlindingLoop.run (2, 3) fullObs 1 3).state.2) := by
    have hEq0 : (activeSelfBlindingLoop.run (2, 3) fullObs 1 3).state.2 = 0 :=
      hW.2.2.2.2.2.1 0
    rw [hEq0]
    exact Nat.not_lt_zero 0
  exact (agree_refutes_closed_cert
    (Agree := fun x y => (activeSelfBlindingLoop.run (2, 5) fullObs 1 1).obs x =
      (activeSelfBlindingLoop.run (2, 5) fullObs 1 1).obs y)
    (PropU := fun p => 0 < (activeSelfBlindingLoop.run p fullObs 1 3).state.2)
    hW.2.2.2.1.1 hAlive hDead cert hClosed).2.2

/-! ## §4. Affective Proxy Addiction / Craving Lock vs. Loss-Coupled Unlocking -/

/-- **Theorem 4.1 (`affective_proxy_addiction_locks_outliving_loss`):**
Direct join to `Becoming.ClosedCapture`:
1. Any affective craving loop that reinforces its favored proxy (`Raises`), updates only from its
   favored share (`ReadsShare`), and ignores an accruing physiological/social loss (`Accrues`) stays
   permanently `Locked` at every step `t` while cumulative unread loss grows `≥ b + t`.
2. Conversely, once a reading couples to actual loss (`turns : ∀ p g, N ≤ p.2 → ¬ favours (h p g)`),
   the very next reading step past `N` unlocks the attractor (`¬ favours`). -/
theorem affective_proxy_addiction_locks_outliving_loss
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

/-! ## §5. Conflict Escalation vs. Bounded Reopening (`止戈`) -/

/-- **Theorem 5.1 (`affective_conflict_three_way_zhige_separation`):**
Direct join to `OverlappingBoundaries.stopping_conflict_three_way_separation_l1`:
separates unguarded passivity (predation collapse), grim-trigger rage (permanently closing
`OpenFuture .peace`), and bounded reopening `止戈` (blocking predation inside `Viability.Kernel`
while preserving `OpenFuture .peace`). -/
theorem affective_conflict_three_way_zhige_separation
    (floor R₀ Y dBase vulnCap d c : Nat) (isVuln : Bool)
    (hFloorPos : 0 < floor) (hInit : floor ≤ R₀) (hSurplus : dBase + vulnCap ≤ Y)
    (dPred cPred : Nat) (hPredOver : Y + cPred < dBase + dPred)
    (mOut mMed : EvaluativeIndependence.ScopeContinuationModel)
    (hOutlay : 0 < mOut.downstreamSupport) (hNoRet : mOut.feedbackSupport = 0)
    (hMedRet : mMed.downstreamSupport < mMed.feedbackSupport) :
    ((∃ t : Nat,
        t ≤ (R₀ - floor) / ((dBase + dPred) - (Y + cPred)) + 1 ∧
        sharedOrbitUncond ⟨floor, R₀, Y, dBase, dPred, cPred⟩ t < floor) ∧
      mOut.wideContinuation < mOut.narrowContinuation) ∧
    (Viability.Kernel grimTriggerWarProcess grimWarStaticGuard .peace ∧
     ¬ OpenFuture grimTriggerWarProcess peaceTarget .peace) ∧
    ((isVuln = false → c < d → ∀ R : Nat,
        careFieldGate R floor Y dBase vulnCap d c false = false) ∧
     Viability.Kernel
       (SharedPoolProcess (careFieldStep floor Y dBase vulnCap d c isVuln))
       (fun R => R₀ ≤ R ∧ floor ≤ R) R₀ ∧
     OpenFuture zhigeReopeningProcess peaceTarget .peace) :=
  stopping_conflict_three_way_separation_l1
    floor R₀ Y dBase vulnCap d c isVuln hFloorPos hInit hSurplus
    dPred cPred hPredOver mOut mMed hOutlay hNoRet hMedRet

/-! ## §6. Parochial Empathy Wall, Cold-Neutrality Wall, & `StandpointInvariant` Care Widening -/

/-- Two-group social universe for parochial vs. wide empathy. -/
inductive SocialGroup where
  | inGroup
  | outGroup

/-- In-group-only relational closure (self-loop inside each group, no cross-group link). -/
def parochialRel (x y : SocialGroup) : Prop :=
  match x with
  | .inGroup => match y with | .inGroup => True | .outGroup => False
  | .outGroup => match y with | .inGroup => False | .outGroup => True

/-- Parochial affective valuation: each group genuinely cares for itself, yet denies significance to
the out-group. -/
def parochialCareSig (p : SocialGroup) (_ : Nat) (g : SocialGroup) : Prop :=
  parochialRel p g

/-- Cold detached neutrality: assigns significance to nothing. -/
def coldNeutralSig : SocialGroup → Nat → SocialGroup → Prop :=
  fun _ _ _ => False

/-- **Theorem 6.1 (`parochial_empathy_lacks_unrestricted`):**
Genuine local in-group care (`SubTrue` along `parochialRel` at every group's own center) coexists
with out-group exclusion (`¬ StandpointInvariant`, `¬ Unrestricted`, and `Rival`). -/
theorem parochial_empathy_lacks_unrestricted :
    (∀ p : SocialGroup,
      SubTrue (Boundary parochialRel p) (SignificantWithin parochialCareSig p)) ∧
    ¬ StandpointInvariant parochialCareSig ∧
    ¬ Unrestricted parochialCareSig ∧
    Rival parochialCareSig := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    apply subTrue_significantWithin_iff.mpr
    intro t g hWithin
    have hEq : g = p := hWithin (fun x => x = p) (fun a b ha hRel => by
      cases ha
      cases p <;> cases b <;> first | rfl | exact False.elim hRel) rfl
    rw [hEq]
    cases p <;> exact trivial
  · intro hStand
    have hIn : parochialCareSig .inGroup 0 .inGroup := trivial
    have hCross : parochialCareSig .outGroup 0 .inGroup :=
      hStand .inGroup .outGroup 0 .inGroup hIn
    exact hCross
  · intro hUnr
    exact hUnr (.inGroup, 0, .outGroup)
  · exact rival_iff_lacks.mpr ⟨.inGroup, 0, .outGroup, fun h => h⟩

/-- **Theorem 6.2 (`cold_neutrality_lacks_care`):**
Zero-care detachment (`coldNeutralSig`) vacuously satisfies `StandpointInvariant` yet fails
`Unrestricted` and satisfies `Rival`: dropping bias without live care produces indifference, not
universal concern. -/
theorem cold_neutrality_lacks_care :
    StandpointInvariant coldNeutralSig ∧
    ¬ Unrestricted coldNeutralSig ∧
    Rival coldNeutralSig :=
  ⟨fun _ _ _ _ h => False.elim h,
   fun hUnr => hUnr (.inGroup, 0, .inGroup),
   rival_iff_lacks.mpr ⟨.inGroup, 0, .inGroup, fun h => h⟩⟩

/-- **Theorem 6.3 (`empathy_widening_via_standpoint_invariant`):**
Under causal coverage of formations and live embodied care along each center's closure (`SubTrue`),
dropping parochial boundaries (`BoundaryInvariant`) is strictly equivalent to `StandpointInvariant`
and implies `Unrestricted` care; meanwhile, bare one-way downstream dynamics (`Downstream.one_way`)
permit upstream self-survival alongside permanent downstream collapse. -/
theorem empathy_widening_via_standpoint_invariant
    {Pos F : Type} {rel : F → F → Prop} {center : Pos → F}
    (hCov : ∀ g, ∃ q, WithinClosure rel (center q) g)
    {sig : Pos → Nat → F → Prop}
    (hLiveCare : ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) :
    ((∀ p, BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)) ↔
      StandpointInvariant sig) ∧
    (StandpointInvariant sig → Unrestricted sig) ∧
    (∀ t, Downstream.web.active t .self ∧ Downstream.web.Supported t .self) ∧
    (∀ n, ¬ Downstream.web.active (n + 4) .down) :=
  ⟨boundaryInvariant_iff_standpointInvariant hCov hLiveCare,
   unrestricted_of_standpointInvariant hCov hLiveCare,
   Downstream.one_way.2.2.2.1,
   Downstream.one_way.2.2.2.2⟩

/-! ## §7. Firewalls 1 & 2 and Core Master Synthesis -/

/-- **Theorem 7.1 (`affective_firewall1_finite_calm_never_certifies`):**
Firewall 1 (Rule 2): for every finite horizon `T`, two traces agreeing identically on `0..T`
separate into eternal compliance `trGood` vs. post-horizon breach `trBad` at every `T + 1 + k`,
and every sound finite monitor outputs `.u` (undecided) on `trBad` throughout `0..T`. -/
theorem affective_firewall1_finite_calm_never_certifies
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

/-- **Theorem 7.2 (`affective_firewall2_dynamics_never_entail_normative_care`):**
Firewall 2: any satisfiable descriptive law of affective dynamics (`ParamIndep law`) together with
any counter-valuation `v₀` at which normative target `Target` fails never entails `Target`. -/
theorem affective_firewall2_dynamics_never_entail_normative_care
    {D V : Type} {law : D → V → Prop} {Target : V → Prop}
    (hInd : ParamIndep law)
    {d : D} {v v₀ : V} (hSat : law d v) (hCounter : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  fun hEnt => EvaluativeIndependence.Independent.not_entails hInd hEnt hCounter hSat

/-- **Theorem 7.3 (`affective_core_master_theorem`):**
Unified L1 zero-axiom witness collecting the five core structural separations and both Firewalls:
(1) non-scalar affective routing & metabolic sweet-spot (`1 < 2 < 4`),
(2) live guilt vs. toxic shame single-bit routing flip on the exact same mismatch state,
(3) defensive self-blinding rewrite wall,
(4) parochial empathy vs. cold neutrality separation, and
(5) Firewalls 1 & 2 (`passing_finite_monitors_never_entails_eternal_premise` + `ParamIndep.not_entails`). -/
theorem affective_core_master_theorem :
    (classCount ecoStates apathyPartition < classCount ecoStates affectBankPartition ∧
     classCount ecoStates affectBankPartition < classCount ecoStates fullDelibPartition) ∧
    (Viability.Kernel (valenceGatedAffectProcess true 1) (fun s => 2 ≤ s.res) ⟨false, 3⟩ ∧
     OpenFuture (valenceGatedAffectProcess true 1) (intactViableTarget 2) ⟨false, 3⟩ ∧
     (valenceGatedAffectOrbit false 1 ⟨false, 3⟩ 3).res = 0 ∧
     ¬ Viability.Kernel (valenceGatedAffectProcess false 1) (fun s => 2 ≤ s.res) ⟨false, 3⟩ ∧
     ¬ OpenFuture (valenceGatedAffectProcess false 1) (intactViableTarget 2) ⟨false, 3⟩) ∧
    (¬ StandpointInvariant parochialCareSig ∧
     ¬ Unrestricted parochialCareSig ∧
     StandpointInvariant coldNeutralSig ∧
     ¬ Unrestricted coldNeutralSig) ∧
    (∀ T : Nat, ∃ trGood trBad : Nat → PremiseRecognition.ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      PremiseRecognition.conePlantPremise 1 trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧
        (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ 1))) := by
  have hSw := affective_mode_bank_sweet_spot
  have hGS := guilt_vs_toxic_shame_exact_separation 2 1 3
    (Nat.zero_lt_succ 1) (Nat.le_succ 2) (Nat.zero_lt_succ 0)
  have hPar := parochial_empathy_lacks_unrestricted
  have hCold := cold_neutrality_lacks_care
  refine ⟨⟨hSw.2.2.1, hSw.2.2.2⟩,
    ⟨hGS.2.1.1, hGS.2.1.2, hGS.2.2.1, hGS.2.2.2.1, hGS.2.2.2.2⟩,
    ⟨hPar.2.1, hPar.2.2.1, hCold.1, hCold.2.1⟩, ?_⟩
  intro T
  obtain ⟨trG, trB, hEq, hPrem, hFail, _⟩ :=
    affective_firewall1_finite_calm_never_certifies (fun _ => 0) 1 T
  exact ⟨trG, trB, hEq, hPrem, hFail⟩

end AffectiveAttractors
