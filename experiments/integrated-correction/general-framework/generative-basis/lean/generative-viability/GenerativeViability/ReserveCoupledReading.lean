import Becoming.ReadingSchedule
import Becoming.ChoiceCountCapture
import Becoming.Diagonal
import Becoming.OpenedCorrection
import Becoming.EvaluativeIndependence
import Becoming.PacedStock
import Becoming.Prelude
import GenerativeViability.Core

/-!
# Reserve-Coupled Reading: the Hold Before Steering & Refined Partitions (`GenerativeViability.ReserveCoupledReading`)

27 November 2026 on branch `feat/cognitive-flow-20261127`.
Zero Mathlib imports (`Init` + frozen `Becoming.*` + `GenerativeViability.Core` only),
strictly zero axioms (`#print axioms` empty on every declaration), zero `sorry`/`admit`,
and zero `MARKET_WORDS` in declaration names.

Proves three L1 groups in which reading, holding and refining draw on the reserve that acting
draws on (read, not proved, as metabolic support, concurrent thought, multi-timescale adjustment
and meta-cognition):

1. **Pillar I — Material Structure & Inner Ecology of Thoughts:**
   - `concurrent_thoughts_metabolic_overload_breaches` & `concurrent_thought_overload_witness`:
     thought streams that are each metabolically sustainable alone breach the shared substrate
     floor when run concurrently above renewal (`sharedPool_uncond_breaches` specialization).
   - `attentional_pinwheel_blocks_abundant_substrate`: even when material reserve is abundant
     forever (`Viability.Kernel`) and average attentional load leaves idle room (`7 ≤ M`),
     single-focus attention cannot service windows `(2, 3, M)` (`ReadingSchedule.no_two_three`).
   - `constructive_inner_ecology_viable`: under joint metabolic balance, dyadic attentional
     density `≤ 1/2` (`ReadingSchedule.half_suffices`), and drift–window margins, both substrate
     `Viability.Kernel` and `ReadingSchedule.Keeps` hold constructively across all balanced flows.
   - `sensitized_habit_hijacks_attention_and_starves_rival` &
     `desensitized_habit_releases_attention_to_rival`: count-sensitized habit (`ChoiceCountCapture`)
     monopolizes attention at every step, leaving rival streams `Unread` across every horizon while
     unread loss accrues unboundedly—even when external standing worth favors the rival (`κc < κo`).

2. **Pillar II — Multi-Timescale Flow, Confabulation vs. Inhibitory Hold (`止`):**
   - `epiphenomenal_narrative_trajectory_equivalence_and_crash`: a lagging post-hoc narrative
     without downward gating authority produces the exact same `(mode, res)` trajectory as
     unreflective habit and crashes below `floor`.
   - `direct_flow_steering_viable_iff_headroom`: exact three-way `↔` between `Viability.Kernel`,
     all-time orbit safety, and `floor + (lag * dFast + dGate) ≤ res₀`.
   - `inhibitory_hold_strictly_widens_steerable_headroom` & `inhibitory_hold_joins_heldForReading`:
     an early low-draw inhibitory hold (`止`, `dHold < dFast`) yields the exact three-way `↔`
     `floor + (dFast + ((lag - 1) * dHold + dGate)) ≤ res₀`, strictly saves
     `(lag - 1) * (dFast - dHold) > 0` reserve, rescues states where unpaused reflection crashes,
     and joins to `HeldForReading` (`観`) where refining partitions lowers decision `shortfall`.

3. **Pillar III — Refining the Reading Partition (read as meta-cognition) & Evaluative Firewall:**
   - `metacognitive_diagonal_tower_breaches_cone`: chasing complete self-transparency along
     `Diagonal.unfolding_open` breaches every finite material ceiling `R_max`, whereas interior
     sweet-spot self-reflection (`c1_coarse_viable_fine_sandwich`) stays viable by leaving diagonal
     knots open.
   - `self_sealing_metacog_worsens_burden_and_opens_nothing`: a meta-cognitive partition refined by
     the object partition (`Refines xs O_obj O_meta`) gives zero headroom gain, strictly worsens
     total burden for positive overhead, and satisfies `¬ OpenedCorrection.OpensAlong`.
   - `flow_tension_metacog_births_concept_and_opens_correction`: dynamical post-step reserve
     divergence inside one coarse concept triggers `splitBy`, witnesses `OpenedCorrection.OpensAlong`
     directly on `closedLoopProcess`, and certifies `Viability.Kernel`.
   - `reserveCoupledReading_evaluative_firewall`: inhabited `HoldKeepsFloorSteerFalls` (`witnessFlowParams`)
     admits bounded rivals and never entails `Unrestricted`, `NonWindowMyopic`, `BothSupported`
     preference, or risk attitude (`Becoming.EvaluativeIndependence`).

4. **Wave 2 — Four Open Frontiers (`L1`, `0` axioms):**
   - **Frontier 1 (Precision-Calibrated `止` Under False Alarms):**
     `chronic_false_alarms_exhaust_rescue_headroom` proves the exact multi-phase `↔` threshold
     `floor + (alarmCount * dHold + holdDraw) ≤ res₀` and the `CF2` hyper-vigilant crash wall,
     while `calibrated_hold_cap_and_two_tick_confirm_rescue` proves allowance-capped and 2-tick
     confirmation-gated holding preserve the rescue band across arbitrary / isolated false alarms.
   - **Frontier 2 (Endogenous Interoceptive Salience vs. Panic Cascade):**
     `interoceptive_salience_preempts_silent_breach` derives attentional window compression from
     dwindling material margin `level - floor`, while `unbounded_salience_panic_vs_graded_triage`
     separates ungraded 3-way panic pinwheel lock `(2, 3, M)` from viable graded triage `(4, 8, 8)`.
   - **Frontier 3 (Constructive Feature Synthesis Beyond Pre-Wired Probe Banks):**
     `endogenous_residual_synthesis_splits_without_probe_bank` constructs behavioral `(next-class,
     stepDraw)` probes with zero external probe bank, and
     `interaction_synthesis_escapes_xor_stall_and_opens_correction` synthesizes relational probes
     `synthesizeInteractionProbe` to escape the 1-probe XOR stall and open `OpensAlong`.
   - **Frontier 4 (Inter-Mind Co-Regulation & Revocable Scaffolding):**
     `dyadic_coregulation_scaffolds_and_withdraws_cleanly` proves solo lock and premature-withdrawal
     relapse vs. `K`-step external scaffolding followed by complete withdrawal into autonomous
     healthy selection, guarded against parasitic drain by `strictNonDrainGate`.

5. **Wave 3 — Closing the Full Cycle (`観 → 習`, Guardian-Free Mutual Unlock & `k`-Step Synthesis):**
   - **Downward Skill Compilation vs. Ossification (`観 → 習 → 止`):**
     `skill_compilation_amortizes_deliberation_and_tripwire_prevents_ossification` proves that
     uncompiled conscious deliberation drains reserve when `renewal < delibUpkeep`, ossified
     fast compilation crashes upon regime shift (`renewal < compiledUpkeep + mismatchDraw`), and
     tripwire-guarded compilation sustains stationary viability across arbitrary horizons `T` and
     re-enters `止` (`inhibitoryHoldStep`) across the shift.
   - **Guardian-Free Mutual Co-Regulation:**
     `guardian_free_mutual_coregulation_echo_vs_bootstrap` proves without any external uncaptured
     teacher that aligned peer blind spots lock forever (`peerCanUnlock = false` for all `K`),
     whereas complementary uncaptured margins bootstrap both peers into autonomous freedom.
   - **Multi-Step `k`-Horizon Trajectory Synthesis (Delayed Traps):**
     `multi_step_trajectory_synthesis_resolves_delayed_trap` defines `trajectorySignature` and
     `synthesizeTrajectoryProbe`, proving 1-step residual blindness on `delayedTrapPlant` vs.
     2-step trajectory separation, `OpensAlong`, and lookahead-depth reserve bounds.

6. **Wave 4 — Collective `N`-Agent Wisdom Propagation vs. Flat Majority Lock (`L1`, `0` axioms):**
   - **Distributed Wisdom Yet Undifferentiated Majority Lock (`pooledSocietyCounts`) vs. Domain-Scoped Multi-Hop Co-Regulation (`networkUnlockedAt`):**
     `distributed_wisdom_majority_locks_while_scoped_network_propagates` proves on an `N`-agent
     network that even when uncaptured wisdom exists in the society on *every* domain, flat
     count-pooling (`pooledSocietyCounts`) lets sensitized majorities outvote the lone uncaptured
     specialist and locks collective attention onto habit across 100% of domains, whereas
     domain-scoped multi-hop peer co-regulation (`networkUnlockedAt` along `ringAdj3`) propagates
     uncaptured sensitivity across `hops = 2` and withdraws into autonomous post-handoff freedom
     for every member on every domain (while `hops = 1` leaves 2-hop members locked).

7. **Wave 5 — Counterfactual Imagination, Delusion vs. Reality-Anchored Dreaming (`P̂ ≠ P`), and Macro-Action / Option Synthesis (`L1`, `0` axioms):**
   - **Offline Counterfactual Imagination vs. Self-Consistent Delusion:**
     `offline_imagination_safe_transfer` proves that any multi-step plan safe inside an imperfect
     internal world-model `Phat` with slack `plan.length * (εDraw + εRen)` transfers safely to
     reality `P`; `imagination_transfer_creative_leap_and_delusion_wall` contrasts myopic trial
     collapse and arbitrarily deep internally self-consistent delusion (`delusionalCliffModel`)
     against reality-anchored creative leap planning (`boundedCliffModel`) and single-step residual
     delusion detection (`modelResidualMismatch`).
   - **Macro-Action / Option Synthesis (Inventing What Can Be Done):**
     `option_synthesis_certifies_macro_viability_kernel` lifts multi-step primitive sequences
     `ω : List Act` into `Viability.Kernel` preserving micro-step floor safety, and
     `macro_option_synthesis_rescues_perfect_observation_deadlock` shows that even under perfect
     state observation where every constant primitive move fails (`twoStepOptionPlant`), composing
     `[false, true]` (*prepare → leap*) certifies eternal viability—while depleted valley headroom
     (`res = 1`) still blocks the option honestly.

8. **Parametric Cross-Substrate & Coupled M1–M2 Core (`OrderedEcologySpec`, `OrderedFlowSpec`,
   `CoupledEcologyState`, `inhibitory_hold_buys_reading_and_avoids_debit`, `ThreePhasePlant`):**
   - Generalizes Pillar I and Pillar II over `Becoming.Viability.OrderedScale V`, couples `止`
     (`inhibitoryHoldStep`) directly with `観` (`HeldForReading`) and mismatch debit `V_O`,
     couples material reserve `res` and attentional schedule `s : Nat → Option X` bidirectionally,
     specializes `Becoming.PacedStock.ThreePhasePlant` / `Becoming.SeamLoop.ThreePhaseBridge`,
     derives `Diagonal` covering-stock reserve growth, and lifts `splitBy` tension birth universally.
-/

namespace GenerativeViability

open Becoming
open Becoming.EndogenousHeadroomDP

theorem extLe_of_lt : ∀ {x y : ExtNat}, ExtLt x y → ExtLe x y
  | .fin _, .fin _, h => (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_of_lt (CoreHelpers.natBlt_true_iff.mp h))
  | .fin _, .inf, _ => rfl
  | .inf, _, h => Bool.noConfusion h

/-! ## 1. Material Structure & Inner Ecology of Thoughts -/

structure ThoughtStream where
  metabolicDraw : Nat
  driftPerStep : Nat
  errorMargin : Nat
  attnWindow : Nat

def totalMetabolicDraw (streams : List ThoughtStream) : Nat :=
  total streams ThoughtStream.metabolicDraw

def innerMetabolicStep (renewal draw res : Nat) : Nat :=
  (res + renewal) - draw

def innerMetabolicOrbit (res₀ renewal draw : Nat) : Nat → Nat
  | 0 => res₀
  | t + 1 => innerMetabolicStep renewal draw (innerMetabolicOrbit res₀ renewal draw t)

theorem innerMetabolicOrbit_eq_sharedOrbitUncond (floor res₀ renewal draw : Nat) :
    ∀ t : Nat,
      innerMetabolicOrbit res₀ renewal draw t =
        sharedOrbitUncond ⟨floor, res₀, renewal, draw, 0, 0⟩ t
  | 0 => rfl
  | t + 1 => by
    unfold innerMetabolicOrbit innerMetabolicStep sharedOrbitUncond
    rw [innerMetabolicOrbit_eq_sharedOrbitUncond floor res₀ renewal draw t]
    rfl

theorem innerMetabolic_viable_of_within_renewal (floor res₀ renewal draw : Nat)
    (hInit : floor ≤ res₀) (hBal : draw ≤ renewal) :
    Viability.Kernel (SharedPoolProcess (innerMetabolicStep renewal draw))
      (fun r => res₀ ≤ r ∧ floor ≤ r) res₀ ∧
    (∀ t : Nat, res₀ ≤ innerMetabolicOrbit res₀ renewal draw t ∧
      floor ≤ innerMetabolicOrbit res₀ renewal draw t) := by
  have hMono : ∀ r : Nat, res₀ ≤ r → res₀ ≤ innerMetabolicStep renewal draw r := fun r hr =>
    Naturals.le_sub_of_add_le (Nat.add_comm res₀ draw ▸ Nat.add_le_add hr hBal)
  have hCert : Viability.Certificate
      (SharedPoolProcess (innerMetabolicStep renewal draw))
      (fun r => res₀ ≤ r ∧ floor ≤ r) (fun r => res₀ ≤ r ∧ floor ≤ r) :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun r _ _ ⟨hr, _⟩ =>
        let hNext := hMono r hr
        ⟨hNext, Nat.le_trans hInit hNext⟩⟩
  have hOrb : ∀ t : Nat,
      res₀ ≤ innerMetabolicOrbit res₀ renewal draw t ∧
      floor ≤ innerMetabolicOrbit res₀ renewal draw t := by
    intro t
    induction t with
    | zero => exact ⟨Nat.le_refl _, hInit⟩
    | succ t ih =>
      have hNext := hMono (innerMetabolicOrbit res₀ renewal draw t) ih.1
      exact ⟨hNext, Nat.le_trans hInit hNext⟩
  exact ⟨hCert.kernel ⟨Nat.le_refl _, hInit⟩, hOrb⟩

theorem concurrent_thoughts_metabolic_overload_breaches
    (streams : List ThoughtStream) (floor res₀ renewal : Nat)
    (hFloor : 0 < floor) (hInit : floor ≤ res₀)
    (hEachSolo : ∀ s, s ∈ streams → s.metabolicDraw ≤ renewal)
    (hJointOverload : renewal < totalMetabolicDraw streams) :
    (∀ s, s ∈ streams → ∀ t : Nat, floor ≤ innerMetabolicOrbit res₀ renewal s.metabolicDraw t) ∧
    (∃ t : Nat,
      t ≤ (res₀ - floor) / (totalMetabolicDraw streams - renewal) + 1 ∧
      innerMetabolicOrbit res₀ renewal (totalMetabolicDraw streams) t < floor) := by
  refine ⟨fun s hs t =>
    ((innerMetabolic_viable_of_within_renewal floor res₀ renewal s.metabolicDraw
      hInit (hEachSolo s hs)).2 t).2, ?_⟩
  let sp : SharedPoolParams := ⟨floor, res₀, renewal, totalMetabolicDraw streams, 0, 0⟩
  obtain ⟨t, htLe, htBreach⟩ := sharedPool_uncond_breaches sp hFloor hJointOverload
  refine ⟨t, htLe, ?_⟩
  rw [innerMetabolicOrbit_eq_sharedOrbitUncond floor res₀ renewal (totalMetabolicDraw streams) t]
  exact htBreach

theorem concurrent_thought_overload_witness :
    let s₁ : ThoughtStream := ⟨2, 1, 4, 2⟩
    let s₂ : ThoughtStream := ⟨2, 1, 4, 2⟩
    s₁.metabolicDraw ≤ 3 ∧
    s₂.metabolicDraw ≤ 3 ∧
    (∀ t : Nat, 2 ≤ innerMetabolicOrbit 5 3 s₁.metabolicDraw t) ∧
    innerMetabolicOrbit 5 3 (totalMetabolicDraw [s₁, s₂]) 4 = 1 ∧
    innerMetabolicOrbit 5 3 (totalMetabolicDraw [s₁, s₂]) 4 < 2 := by
  refine ⟨by decide, by decide, ?_, rfl, by decide⟩
  intro t
  exact ((innerMetabolic_viable_of_within_renewal 2 5 3 2 (by decide) (by decide)).2 t).2

theorem attentional_pinwheel_blocks_abundant_substrate {X : Type} {x y z : X}
    (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z) (M : Nat) (hLarge : 7 ≤ M)
    (floor res₀ renewal draw : Nat) (hInit : floor ≤ res₀) (hAbundant : draw ≤ renewal) :
    (Viability.Kernel (SharedPoolProcess (innerMetabolicStep renewal draw))
      (fun r => res₀ ≤ r ∧ floor ≤ r) res₀ ∧
      ∀ t : Nat, floor ≤ innerMetabolicOrbit res₀ renewal draw t) ∧
    (3 * M + 2 * M + 6 < 6 * M) ∧
    (∀ s : Nat → X, ¬ (ReadingSchedule.Within s x 2 ∧ ReadingSchedule.Within s y 3 ∧
      ReadingSchedule.Within s z M)) := by
  have hMet := innerMetabolic_viable_of_within_renewal floor res₀ renewal draw hInit hAbundant
  exact ⟨⟨hMet.1, fun t => (hMet.2 t).2⟩,
    (ReadingSchedule.two_three_room hLarge).2.2.2,
    fun s => ReadingSchedule.no_two_three xy zy xz M⟩

theorem constructive_inner_ecology_viable {X : Type} [DecidableEq X]
    (cs : List X) (streamOf : X → ThoughtStream) (q : X → Nat)
    (D lag floor res₀ renewal : Nat)
    (hInit : floor ≤ res₀)
    (hMetab : total cs (fun c => (streamOf c).metabolicDraw) ≤ renewal)
    (hPosWin : ∀ c, c ∈ cs → 0 < (streamOf c).attnWindow)
    (hWeights : ∀ c, c ∈ cs → 2 ^ (D + 1) ≤ q c * (streamOf c).attnWindow)
    (hHalf : total cs q ≤ 2 ^ D)
    (hDriftMargin : ∀ c, c ∈ cs →
      ((streamOf c).attnWindow + lag) * (streamOf c).driftPerStep ≤ (streamOf c).errorMargin) :
    Viability.Kernel
      (SharedPoolProcess
        (innerMetabolicStep renewal (total cs (fun c => (streamOf c).metabolicDraw))))
      (fun r => res₀ ≤ r ∧ floor ≤ r) res₀ ∧
    (∃ s : Nat → Option X,
      (∀ c, c ∈ cs → ReadingSchedule.Within s (some c) (streamOf c).attnWindow) ∧
      (∀ c, c ∈ cs →
        ReadingSchedule.Keeps s some c lag (streamOf c).driftPerStep (streamOf c).errorMargin)) := by
  have hMet := innerMetabolic_viable_of_within_renewal floor res₀ renewal
    (total cs (fun c => (streamOf c).metabolicDraw)) hInit hMetab
  obtain ⟨s, hs⟩ := ReadingSchedule.half_suffices hPosWin hWeights hHalf
  exact ⟨hMet.1, s, hs, fun c hc => ReadingSchedule.keeps_of_within (hs c hc) (hDriftMargin c hc)⟩

def habitFocus (κc κo : Nat) (pos : 0 < κo) (x : RuleCapture.CarrierCounts)
    (reads : Nat → Bool) (t : Nat) : Bool :=
  Nat.ble
    (Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
      (x, ChoiceCountCapture.weighted κc κo pos x x) t).2.other
    (Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
      (x, ChoiceCountCapture.weighted κc κo pos x x) t).2.carrier

theorem sensitized_habit_hijacks_attention_and_starves_rival
    {κc κo : Nat} (pos : 0 < κo) {x : RuleCapture.CarrierCounts}
    (above : κo * x.other ≤ κc * x.carrier) (reads : Nat → Bool) :
    (∀ t : Nat, habitFocus κc κo pos x reads t = true) ∧
    ReadingSchedule.Within (habitFocus κc κo pos x reads) true 1 ∧
    (∀ T k : Nat, ReadingSchedule.Unread (habitFocus κc κo pos x reads) false T k) ∧
    (∀ a : Nat, ¬ ReadingSchedule.Within (habitFocus κc κo pos x reads) false a) ∧
    (∀ {fB : RuleCapture.CarrierCounts × Nat → RuleCapture.CarrierCounts → Nat},
      ClosedCapture.Accrues fB → ∀ b t : Nat,
        b + t ≤ (Pace.paced (ClosedCapture.join ChoiceCountCapture.choose fB)
          (ClosedCapture.joinRead (ChoiceCountCapture.weighted κc κo pos))
          reads ((x, b), ChoiceCountCapture.weighted κc κo pos x x) t).1.2) := by
  have hAllTrue : ∀ t : Nat, habitFocus κc κo pos x reads t = true := fun t =>
    (CoreHelpers.natBle_true_iff _ _).mpr
      (ChoiceCountCapture.counted_locks (pos := pos) above reads t).1.1
  refine ⟨hAllTrue, fun T => ⟨0, Nat.zero_lt_one, hAllTrue (T + 0)⟩,
    fun T k j _ hEq => Bool.noConfusion ((hAllTrue (T + j)).symm.trans hEq),
    fun a hW => match hW 0 with | ⟨j, _, hEq⟩ => Bool.noConfusion ((hAllTrue (0 + j)).symm.trans hEq),
    fun hAcc b t => (ChoiceCountCapture.counted_outlives_loss (pos := pos) hAcc above reads t).1⟩

theorem desensitized_habit_releases_attention_to_rival
    {κc κo : Nat} (pos : 0 < κo) {x : RuleCapture.CarrierCounts}
    (below : κc * x.carrier < κo * x.other) (reads : Nat → Bool) :
    (∀ t : Nat, habitFocus κc κo pos x reads t = false) ∧
    ReadingSchedule.Within (habitFocus κc κo pos x reads) false 1 ∧
    (∀ (s : Nat) (y : RuleCapture.CarrierCounts),
      0 < s → 0 < y.carrier → κc < κo → ∀ n : Nat,
        (Law.orbit (fun z => RuleCapture.CarrierCounts.select z (ChoiceCountCapture.byScore κc κo s pos)) y (n + 1)).carrier *
          (Law.orbit (fun z => RuleCapture.CarrierCounts.select z (ChoiceCountCapture.byScore κc κo s pos)) y n).other <
        (Law.orbit (fun z => RuleCapture.CarrierCounts.select z (ChoiceCountCapture.byScore κc κo s pos)) y n).carrier *
          (Law.orbit (fun z => RuleCapture.CarrierCounts.select z (ChoiceCountCapture.byScore κc κo s pos)) y (n + 1)).other) := by
  have hAllFalse : ∀ t : Nat, habitFocus κc κo pos x reads t = false := fun t =>
    (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := pos) below reads t).1
  exact ⟨hAllFalse, fun T => ⟨0, Nat.zero_lt_one, hAllFalse (T + 0)⟩,
    fun s y hs hy hScore n =>
      ChoiceCountCapture.posterior_course_falls (pos := pos) (x := y) hs hy hScore n⟩

/-! ### Bidirectional Material–Attentional Ecology Coupling (`res ↔ s : Nat → Option X`) -/

def interoceptiveSalience (warnMargin floor level : Nat) : Bool :=
  Nat.ble level (floor + warnMargin)

def effectiveAttnWindow (routineWin urgentWin warnMargin floor level : Nat) : Nat :=
  if interoceptiveSalience warnMargin floor level then urgentWin else routineWin

def eqOpt {X : Type} [DecidableEq X] (o : Option X) (c : X) : Bool :=
  match o with
  | none => false
  | some y => match decEq y c with | isTrue _ => true | isFalse _ => false

theorem eqOpt_true_iff {X : Type} [DecidableEq X] (o : Option X) (c : X) :
    eqOpt o c = true ↔ o = some c := by
  cases o with
  | none => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | some y =>
    change (match decEq y c with | isTrue _ => true | isFalse _ => false) = true ↔ some y = some c
    cases hD : decEq y c with
    | isTrue hEq => exact ⟨fun _ => congrArg some hEq, fun _ => rfl⟩
    | isFalse hNe =>
      exact ⟨fun h => Bool.noConfusion h, fun hSome => absurd (Option.some.inj hSome) hNe⟩

theorem eqOpt_false_iff {X : Type} [DecidableEq X] (o : Option X) (c : X) :
    eqOpt o c = false ↔ o ≠ some c := by
  cases h : eqOpt o c with
  | false => exact ⟨fun _ hEq => Bool.noConfusion ((eqOpt_true_iff o c).mpr hEq ▸ h), fun _ => rfl⟩
  | true => exact ⟨fun ht => Bool.noConfusion ht, fun hNe => absurd ((eqOpt_true_iff o c).mp h) hNe⟩

structure CoupledEcologyParams (X : Type) where
  cs : List X
  streamOf : X → ThoughtStream
  floor : Nat
  renewal : Nat
  warnMargin : Nat
  urgentWindow : X → Nat
  grace : X → Nat
  driftPenalty : X → Nat
  hiCap : Nat

structure CoupledEcologyState (X : Type) where
  res : Nat
  unreadAge : X → Nat
  time : Nat

def initCoupledEcologyState {X : Type} (res₀ : Nat) : CoupledEcologyState X :=
  ⟨res₀, fun _ => 0, 0⟩

def attnWindowOf {X : Type} (p : CoupledEcologyParams X) (res : Nat) (c : X) : Nat :=
  effectiveAttnWindow (p.streamOf c).attnWindow (p.urgentWindow c) p.warnMargin p.floor res

def poolCapOf {X : Type} (p : CoupledEcologyParams X) (res : Nat) : Nat :=
  if interoceptiveSalience p.warnMargin p.floor res then 1 else p.hiCap

def streamUnhandledDrift {X : Type} (p : CoupledEcologyParams X) (age : X → Nat) (c : X) : Nat :=
  if p.grace c ≤ age c then p.driftPenalty c else 0

def totalUnhandledDrift {X : Type} (p : CoupledEcologyParams X) (age : X → Nat) : Nat :=
  total p.cs (streamUnhandledDrift p age)

def coupledEcologyStep {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (st : CoupledEcologyState X) (obs : Option X) : CoupledEcologyState X :=
  let age' := fun c => if eqOpt obs c then 0 else st.unreadAge c + 1
  let metab := totalMetabolicDraw (p.cs.map p.streamOf)
  let draw := metab + totalUnhandledDrift p age'
  ⟨(st.res + p.renewal) - draw, age', st.time + 1⟩

def coupledEcologyProcess {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) : Generative.Process (CoupledEcologyState X) Unit :=
  Viability.disturbed (fun st (_ : Unit) => coupledEcologyStep p st (s st.time)) (fun _ => True)

def coupledEcologyOrbit {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (res₀ : Nat) : Nat → CoupledEcologyState X
  | 0 => initCoupledEcologyState res₀
  | t + 1 => coupledEcologyStep p (coupledEcologyOrbit p s res₀ t) (s t)

theorem coupledEcologyOrbit_time {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (res₀ : Nat) :
    ∀ t : Nat, (coupledEcologyOrbit p s res₀ t).time = t
  | 0 => rfl
  | t + 1 => congrArg Nat.succ (coupledEcologyOrbit_time p s res₀ t)

def coupledEcologyOrbitFrom {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (st₀ : CoupledEcologyState X) : Nat → CoupledEcologyState X
  | 0 => st₀
  | t + 1 => coupledEcologyStep p (coupledEcologyOrbitFrom p s st₀ t)
      (s (coupledEcologyOrbitFrom p s st₀ t).time)

theorem coupledEcologyOrbitFrom_shift {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (st₀ : CoupledEcologyState X) :
    ∀ t : Nat,
      coupledEcologyOrbitFrom p s st₀ (t + 1) =
        coupledEcologyOrbitFrom p s (coupledEcologyStep p st₀ (s st₀.time)) t
  | 0 => rfl
  | t + 1 => by
    change coupledEcologyStep p (coupledEcologyOrbitFrom p s st₀ (t + 1))
        (s (coupledEcologyOrbitFrom p s st₀ (t + 1)).time) =
      coupledEcologyStep p (coupledEcologyOrbitFrom p s (coupledEcologyStep p st₀ (s st₀.time)) t)
        (s (coupledEcologyOrbitFrom p s (coupledEcologyStep p st₀ (s st₀.time)) t).time)
    rw [coupledEcologyOrbitFrom_shift p s st₀ t]

theorem coupledEcologyOrbit_eq_from {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (res₀ : Nat) :
    ∀ t : Nat,
      coupledEcologyOrbit p s res₀ t =
        coupledEcologyOrbitFrom p s (initCoupledEcologyState res₀) t
  | 0 => rfl
  | t + 1 => by
    change coupledEcologyStep p (coupledEcologyOrbit p s res₀ t) (s t) =
      coupledEcologyStep p (coupledEcologyOrbitFrom p s (initCoupledEcologyState res₀) t)
        (s (coupledEcologyOrbitFrom p s (initCoupledEcologyState res₀) t).time)
    rw [← coupledEcologyOrbit_eq_from p s res₀ t, coupledEcologyOrbit_time]

theorem kernel_coupledEcologyOrbitFrom {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (guard : CoupledEcologyState X → Prop) :
    ∀ (t : Nat) (st₀ : CoupledEcologyState X),
      Viability.Kernel (coupledEcologyProcess p s) guard st₀ →
      guard (coupledEcologyOrbitFrom p s st₀ t)
  | 0, _, hK => (Viability.kernel_step_iff.mp hK).1
  | t + 1, st₀, hK => by
    rw [coupledEcologyOrbitFrom_shift]
    exact kernel_coupledEcologyOrbitFrom p s guard t (coupledEcologyStep p st₀ (s st₀.time))
      ((Viability.kernel_step_iff.mp hK).2 () _ ⟨trivial, rfl⟩)

theorem kernel_coupledEcologyOrbit {X : Type} [DecidableEq X] (p : CoupledEcologyParams X)
    (s : Nat → Option X) (guard : CoupledEcologyState X → Prop) (res₀ : Nat)
    (hK : Viability.Kernel (coupledEcologyProcess p s) guard (initCoupledEcologyState res₀)) :
    ∀ t : Nat, guard (coupledEcologyOrbit p s res₀ t) := by
  intro t
  rw [coupledEcologyOrbit_eq_from]
  exact kernel_coupledEcologyOrbitFrom p s guard t (initCoupledEcologyState res₀) hK

theorem coupledEcologyOrbit_age_le_of_last_read {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X) :
    ∀ (T d : Nat), s T = some c →
      (coupledEcologyOrbit p s res₀ (T + 1 + d)).unreadAge c ≤ d
  | T, 0, hRead => by
    change (if eqOpt (s T) c then 0 else (coupledEcologyOrbit p s res₀ T).unreadAge c + 1) ≤ 0
    rw [(eqOpt_true_iff (s T) c).mpr hRead, if_pos rfl]
    exact Nat.le_refl 0
  | T, d + 1, hRead => by
    have hPrev := coupledEcologyOrbit_age_le_of_last_read p s res₀ c T d hRead
    show (if eqOpt (s (T + 1 + d)) c then 0 else
      (coupledEcologyOrbit p s res₀ (T + 1 + d)).unreadAge c + 1) ≤ d + 1
    cases hEq : eqOpt (s (T + 1 + d)) c with
    | true => rw [if_pos rfl]; exact Nat.zero_le _
    | false => rw [if_neg (fun ht => Bool.noConfusion ht)]; exact Nat.succ_le_succ hPrev

theorem coupledEcologyOrbit_age_le_time {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X) :
    ∀ t : Nat, (coupledEcologyOrbit p s res₀ t).unreadAge c ≤ t
  | 0 => Nat.le_refl 0
  | t + 1 => by
    show (if eqOpt (s t) c then 0 else (coupledEcologyOrbit p s res₀ t).unreadAge c + 1) ≤ t + 1
    cases eqOpt (s t) c with
    | true => rw [if_pos rfl]; exact Nat.zero_le _
    | false => rw [if_neg (fun ht => Bool.noConfusion ht)]; exact Nat.succ_le_succ (coupledEcologyOrbit_age_le_time p s res₀ c t)

theorem unreadAge_lt_of_within {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X) (a : Nat)
    (hPos : 0 < a) (hW : ReadingSchedule.Within s (some c) a) :
    ∀ t : Nat, (coupledEcologyOrbit p s res₀ t).unreadAge c < a := by
  have _ := hPos
  intro t
  cases Nat.lt_or_ge t a with
  | inl hLt => exact Nat.lt_of_le_of_lt (coupledEcologyOrbit_age_le_time p s res₀ c t) hLt
  | inr hGe =>
    obtain ⟨j, hj, hRead⟩ := hW (t - a)
    have hjSucc : j + 1 ≤ a := hj
    have hSub : t - a + (j + 1) ≤ t := by
      have h1 : t - a + (j + 1) ≤ t - a + a := Nat.add_le_add_left hjSucc (t - a)
      rwa [Naturals.sub_add_cancel hGe] at h1
    obtain ⟨d, hd⟩ := le_dest hSub
    have hdSum : (t - a + j) + 1 + d = t := by
      rw [Nat.add_assoc (t - a) j 1]
      exact hd.symm
    have hDlt : d < a := by
      have h1 : t - a + a = t := Naturals.sub_add_cancel hGe
      have h2 : (t - a + (j + 1)) + d = t - a + a := by
        rw [Nat.add_assoc (t - a) j 1] at hdSum
        exact hdSum.trans h1.symm
      rw [Nat.add_assoc] at h2
      have h3 : j + 1 + d = a := Naturals.add_left_cancel h2
      rw [← h3]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self d)
        (Nat.le_add_left (d + 1) j)) (by
          have hEq : j + (d + 1) = j + 1 + d := by rw [Nat.add_comm d 1, ← Nat.add_assoc]
          exact Nat.le_of_eq hEq)
    have hRead' : s (t - a + j) = some c := hRead
    have hAge := coupledEcologyOrbit_age_le_of_last_read p s res₀ c (t - a + j) d hRead'
    rw [hdSum] at hAge
    exact Nat.lt_of_le_of_lt hAge hDlt

theorem totalUnhandledDrift_zero_of_within {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (t : Nat)
    (hW : ∀ c, c ∈ p.cs → 0 < p.grace c ∧ ReadingSchedule.Within s (some c) (p.grace c)) :
    totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge = 0 := by
  unfold totalUnhandledDrift
  refine total_eq_zero fun c hc => ?_
  have hAge := unreadAge_lt_of_within p s res₀ c (p.grace c) (hW c hc).1 (hW c hc).2 (t + 1)
  unfold streamUnhandledDrift
  exact if_neg (Nat.not_le_of_lt hAge)

theorem unreadAge_ge_of_unread {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X) (T k : Nat)
    (hUn : ReadingSchedule.Unread s (some c) T k) :
    ∀ i : Nat, i ≤ k → i ≤ (coupledEcologyOrbit p s res₀ (T + i)).unreadAge c
  | 0, _ => Nat.zero_le _
  | i + 1, hi => by
    have hiLe : i ≤ k := Nat.le_trans (Nat.le_succ i) hi
    have hPrev := unreadAge_ge_of_unread p s res₀ c T k hUn i hiLe
    have hNe : s (T + i) ≠ some c := hUn i (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi)
    show i + 1 ≤ (if eqOpt (s (T + i)) c then 0 else
      (coupledEcologyOrbit p s res₀ (T + i)).unreadAge c + 1)
    rw [(eqOpt_false_iff (s (T + i)) c).mpr hNe, if_neg (fun ht => Bool.noConfusion ht)]
    exact Nat.succ_le_succ hPrev

def hasReadWithin {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X) (T : Nat) : Nat → Bool
  | 0 => false
  | a + 1 => hasReadWithin s c T a || eqOpt (s (T + a)) c

def allReadUpTo {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X) (Tmax a : Nat) : Bool :=
  match Tmax with
  | 0 => hasReadWithin s c 0 a
  | T + 1 => allReadUpTo s c T a && hasReadWithin s c (T + 1) a

theorem hasReadWithin_true_iff {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X) (T : Nat) :
    ∀ a : Nat, hasReadWithin s c T a = true ↔ ∃ j, j < a ∧ s (T + j) = some c
  | 0 => ⟨fun h => Bool.noConfusion h, fun ⟨_, hLt, _⟩ => absurd hLt (Nat.not_lt_zero _)⟩
  | a + 1 => by
    change (hasReadWithin s c T a || eqOpt (s (T + a)) c) = true ↔
      ∃ j, j < a + 1 ∧ s (T + j) = some c
    refine ListTests.or_true_iff.trans ?_
    refine ⟨fun h => h.elim
      (fun h1 => let ⟨j, hj, hr⟩ := (hasReadWithin_true_iff s c T a).mp h1; ⟨j, Nat.lt_succ_of_lt hj, hr⟩)
      (fun h2 => ⟨a, Nat.lt_succ_self a, (eqOpt_true_iff _ _).mp h2⟩),
     fun ⟨j, hj, hr⟩ => ?_⟩
    cases Nat.lt_or_ge j a with
    | inl hLt => exact .inl ((hasReadWithin_true_iff s c T a).mpr ⟨j, hLt, hr⟩)
    | inr hGe =>
      have hEq : j = a := Nat.le_antisymm (Nat.le_of_lt_succ hj) hGe
      exact .inr ((eqOpt_true_iff _ _).mpr (hEq ▸ hr))

theorem hasReadWithin_false_iff {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X) (T a : Nat) :
    hasReadWithin s c T a = false ↔ ReadingSchedule.Unread s (some c) T a := by
  cases h : hasReadWithin s c T a with
  | false =>
    exact ⟨fun _ j hj hRead =>
      Bool.noConfusion ((hasReadWithin_true_iff s c T a).mpr ⟨j, hj, hRead⟩ ▸ h), fun _ => rfl⟩
  | true =>
    exact ⟨fun ht => Bool.noConfusion ht, fun hUn =>
      let ⟨j, hj, hRead⟩ := (hasReadWithin_true_iff s c T a).mp h
      absurd hRead (hUn j hj)⟩

theorem allReadUpTo_true_iff {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X)
    (Tmax a : Nat) :
    allReadUpTo s c Tmax a = true ↔ ∀ T, T ≤ Tmax → ∃ j, j < a ∧ s (T + j) = some c := by
  induction Tmax with
  | zero =>
    change hasReadWithin s c 0 a = true ↔ ∀ T, T ≤ 0 → ∃ j, j < a ∧ s (T + j) = some c
    exact (hasReadWithin_true_iff s c 0 a).trans
      ⟨fun h T hT => (Nat.le_zero.mp hT) ▸ h, fun h => h 0 (Nat.le_refl 0)⟩
  | succ T ih =>
    change (allReadUpTo s c T a && hasReadWithin s c (T + 1) a) = true ↔
      ∀ T', T' ≤ T + 1 → ∃ j, j < a ∧ s (T' + j) = some c
    refine ListTests.and_true_iff.trans ?_
    refine ⟨fun ⟨h1, h2⟩ T' hT' => ?_, fun h => ?_⟩
    · cases Nat.lt_or_ge T' (T + 1) with
      | inl hLt => exact ih.mp h1 T' (Nat.le_of_lt_succ hLt)
      | inr hGe =>
        have hEq : T' = T + 1 := Nat.le_antisymm hT' hGe
        exact hEq ▸ (hasReadWithin_true_iff s c (T + 1) a).mp h2
    · exact ⟨ih.mpr fun T' hT' => h T' (Nat.le_trans hT' (Nat.le_succ T)),
        (hasReadWithin_true_iff s c (T + 1) a).mpr (h (T + 1) (Nat.le_refl _))⟩

theorem allReadUpTo_false_exists {X : Type} [DecidableEq X] (s : Nat → Option X) (c : X)
    (a : Nat) : ∀ Tmax : Nat, allReadUpTo s c Tmax a = false →
    ∃ T, T ≤ Tmax ∧ ReadingSchedule.Unread s (some c) T a
  | 0, hF => ⟨0, Nat.le_refl 0, (hasReadWithin_false_iff s c 0 a).mp hF⟩
  | T + 1, hF => by
    change (allReadUpTo s c T a && hasReadWithin s c (T + 1) a) = false at hF
    cases h1 : allReadUpTo s c T a with
    | false =>
      obtain ⟨T', hT', hUn⟩ := allReadUpTo_false_exists s c a T h1
      exact ⟨T', Nat.le_trans hT' (Nat.le_succ T), hUn⟩
    | true =>
      rw [h1] at hF
      cases h2 : hasReadWithin s c (T + 1) a with
      | false => exact ⟨T + 1, Nat.le_refl _, (hasReadWithin_false_iff s c (T + 1) a).mp h2⟩
      | true => rw [h2] at hF; exact Bool.noConfusion hF

theorem no_two_three_finite_miss {X : Type} [DecidableEq X] (s : Nat → Option X)
    {x y z : X} (xy : x ≠ y) (zy : z ≠ y) (xz : x ≠ z) (M : Nat) :
    (∃ T, T ≤ M + 1 ∧ ReadingSchedule.Unread s (some x) T 2) ∨
    (∃ T, T ≤ M + 1 ∧ ReadingSchedule.Unread s (some y) T 3) ∨
    (∃ T, T ≤ M + 1 ∧ ReadingSchedule.Unread s (some z) T M) := by
  cases hx : allReadUpTo s x (M + 1) 2 with
  | false => exact .inl (allReadUpTo_false_exists s x 2 (M + 1) hx)
  | true =>
    cases hy : allReadUpTo s y (M + 1) 3 with
    | false => exact .inr (.inl (allReadUpTo_false_exists s y 3 (M + 1) hy))
    | true =>
      cases hz : allReadUpTo s z (M + 1) M with
      | false => exact .inr (.inr (allReadUpTo_false_exists s z M (M + 1) hz))
      | true =>
        have hxAll := (allReadUpTo_true_iff s x (M + 1) 2).mp hx
        have hyAll := (allReadUpTo_true_iff s y (M + 1) 3).mp hy
        have hzAll := (allReadUpTo_true_iff s z (M + 1) M).mp hz
        obtain ⟨j, hj, hzRead⟩ := hzAll 1 (Nat.succ_le_succ (Nat.zero_le M))
        have mid : s (j + 1) = some z := (Nat.add_comm 1 j) ▸ hzRead
        have hjLe : j ≤ M + 1 := Nat.le_trans (Nat.le_of_lt hj) (Nat.le_succ M)
        have hj1Le : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (Nat.lt_succ_of_lt hj)
        have before : s j = some x := match hxAll j hjLe with
          | ⟨0, _, read⟩ => read
          | ⟨1, _, read⟩ => absurd (Option.some.inj (read.symm.trans mid)) xz
          | ⟨_ + 2, lt, _⟩ =>
            absurd lt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)
        have after : s (j + 2) = some x := match hxAll (j + 1) hj1Le with
          | ⟨0, _, read⟩ => absurd (Option.some.inj (read.symm.trans mid)) xz
          | ⟨1, _, read⟩ => read
          | ⟨_ + 2, lt, _⟩ =>
            absurd lt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)
        exact False.elim (match hyAll j hjLe with
          | ⟨0, _, read⟩ => xy (Option.some.inj (before.symm.trans read))
          | ⟨1, _, read⟩ => zy (Option.some.inj (mid.symm.trans read))
          | ⟨2, _, read⟩ => xy (Option.some.inj (after.symm.trans read))
          | ⟨_ + 3, lt, _⟩ =>
            absurd lt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ))

theorem coupledEcologyOrbit_res_ge_of_within {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat)
    (hBal : totalMetabolicDraw (p.cs.map p.streamOf) ≤ p.renewal)
    (hW : ∀ c, c ∈ p.cs → 0 < p.grace c ∧ ReadingSchedule.Within s (some c) (p.grace c)) :
    ∀ t : Nat, res₀ ≤ (coupledEcologyOrbit p s res₀ t).res
  | 0 => Nat.le_refl res₀
  | t + 1 => by
    have hPrev := coupledEcologyOrbit_res_ge_of_within p s res₀ hBal hW t
    have hDrift : totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge = 0 :=
      totalUnhandledDrift_zero_of_within p s res₀ t hW
    show res₀ ≤ ((coupledEcologyOrbit p s res₀ t).res + p.renewal) -
        (totalMetabolicDraw (p.cs.map p.streamOf) +
          totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge)
    change totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge = 0 at hDrift
    rw [hDrift, Nat.add_zero]
    exact Naturals.le_sub_of_add_le
      (Nat.add_comm res₀ (totalMetabolicDraw (p.cs.map p.streamOf)) ▸ Nat.add_le_add hPrev hBal)

theorem coupledEcologyOrbit_unread_breach_aux {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X)
    (hc : c ∈ p.cs) (hFloor : 0 < p.floor) (hGracePos : 0 < p.grace c)
    (hDrain : p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c) :
    ∀ (m t₀ : Nat),
      ReadingSchedule.Unread s (some c) t₀ m →
      p.grace c - 1 ≤ (coupledEcologyOrbit p s res₀ t₀).unreadAge c →
      (coupledEcologyOrbit p s res₀ t₀).res <
        p.floor + m * (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c - p.renewal) →
      ∃ t : Nat, t ≤ t₀ + m ∧ (coupledEcologyOrbit p s res₀ t).res < p.floor
  | 0, t₀, _, _, hLt => by
    rw [Nat.zero_mul, Nat.add_zero] at hLt
    exact ⟨t₀, Nat.le_refl t₀, hLt⟩
  | m + 1, t₀, hUn, hAge, hLt => by
    let metab := totalMetabolicDraw (p.cs.map p.streamOf)
    let Δ := (metab + p.driftPenalty c) - p.renewal
    cases Nat.lt_or_ge (coupledEcologyOrbit p s res₀ t₀).res p.floor with
    | inl hNow => exact ⟨t₀, Nat.le_add_right t₀ (m + 1), hNow⟩
    | inr _ =>
      cases Nat.lt_or_ge (coupledEcologyOrbit p s res₀ (t₀ + 1)).res p.floor with
      | inl hNext => exact ⟨t₀ + 1, Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) t₀, hNext⟩
      | inr hNextGe =>
        have hNe : s t₀ ≠ some c := hUn 0 (Nat.succ_pos m)
        have hAgeNext : p.grace c ≤ (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge c := by
          show p.grace c ≤ if eqOpt (s t₀) c then 0 else (coupledEcologyOrbit p s res₀ t₀).unreadAge c + 1
          rw [(eqOpt_false_iff (s t₀) c).mpr hNe, if_neg (fun ht => Bool.noConfusion ht)]
          have h1 : p.grace c ≤ (p.grace c - 1) + 1 :=
            Nat.le_of_eq (Naturals.sub_add_cancel hGracePos).symm
          exact Nat.le_trans h1 (Nat.succ_le_succ hAge)
        have hDriftGe : p.driftPenalty c ≤
            totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge := by
          have hS : streamUnhandledDrift p (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge c =
              p.driftPenalty c := if_pos hAgeNext
          unfold totalUnhandledDrift
          exact hS ▸ le_total_of_mem hc
        have hDrawGe : metab + p.driftPenalty c ≤
            metab + totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge :=
          Nat.add_le_add_left hDriftGe metab
        let draw := metab + totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge
        let r₀ := (coupledEcologyOrbit p s res₀ t₀).res
        let r₁ := (coupledEcologyOrbit p s res₀ (t₀ + 1)).res
        have hR₁Eq : r₁ = (r₀ + p.renewal) - draw := rfl
        have hPosR₁ : 0 < r₁ := Nat.lt_of_lt_of_le hFloor hNextGe
        have hDrawLe : draw ≤ r₀ + p.renewal := by
          cases Nat.lt_or_ge (r₀ + p.renewal) draw with
          | inl hSmall =>
            have hZ : r₁ = 0 := hR₁Eq ▸ sub_eq_zero_of_le (Nat.le_of_lt hSmall)
            rw [hZ] at hPosR₁
            exact absurd hPosR₁ (Nat.lt_irrefl 0)
          | inr hOk => exact hOk
        have hR₁Le : r₁ ≤ (r₀ + p.renewal) - (metab + p.driftPenalty c) := by
          have hSub : ∀ a b₁ b₂ : Nat, b₁ ≤ b₂ → a - b₂ ≤ a - b₁ := by
            intro a b₁ b₂ hB
            cases Nat.lt_or_ge a b₂ with
            | inl hLtA =>
              rw [sub_eq_zero_of_le (Nat.le_of_lt hLtA)]
              exact Nat.zero_le _
            | inr hGeA =>
              have hSum : (a - b₂) + b₁ ≤ (a - b₂) + b₂ := Nat.add_le_add_left hB (a - b₂)
              rw [Naturals.sub_add_cancel hGeA] at hSum
              exact Naturals.le_sub_of_add_le (Nat.add_comm (a - b₂) b₁ ▸ hSum)
          exact hR₁Eq ▸ hSub (r₀ + p.renewal) (metab + p.driftPenalty c) draw hDrawGe
        have hSumLe : metab + p.driftPenalty c ≤ r₀ + p.renewal :=
          Nat.le_trans hDrawGe hDrawLe
        have hStepLe : ((r₀ + p.renewal) - (metab + p.driftPenalty c)) + Δ = r₀ := by
          have h1 : ((r₀ + p.renewal) - (metab + p.driftPenalty c)) + (metab + p.driftPenalty c) =
              r₀ + p.renewal := Naturals.sub_add_cancel hSumLe
          have h2 : (((r₀ + p.renewal) - (metab + p.driftPenalty c)) + Δ) + p.renewal =
              r₀ + p.renewal := by
            rw [Nat.add_right_comm _ Δ p.renewal, Nat.add_assoc,
                Naturals.add_sub_of_le (Nat.le_of_lt hDrain)]
            exact h1
          exact add_right_cancel p.renewal h2
        have hR₁Delta : r₁ + Δ ≤ r₀ :=
          Nat.le_trans (Nat.add_le_add_right hR₁Le Δ) (Nat.le_of_eq hStepLe)
        have hLtNext : r₁ < p.floor + m * Δ := by
          have hRhs : p.floor + (m + 1) * Δ = (p.floor + m * Δ) + Δ := by
            rw [Nat.succ_mul, Nat.add_assoc]
          have h1 : r₁ + Δ < (p.floor + m * Δ) + Δ :=
            Nat.lt_of_le_of_lt hR₁Delta (hRhs ▸ hLt)
          exact le_of_add_le_add_right Δ (Nat.add_right_comm r₁ Δ 1 ▸ h1)
        have hUnNext : ReadingSchedule.Unread s (some c) (t₀ + 1) m := by
          intro j hj
          have hJ : s (t₀ + (j + 1)) ≠ some c := hUn (j + 1) (Nat.succ_lt_succ hj)
          have hEqIdx : (t₀ + 1) + j = t₀ + (j + 1) := by
            rw [Nat.add_assoc t₀ 1 j, Nat.add_comm 1 j]
          exact hEqIdx ▸ hJ
        have hAgeSub : p.grace c - 1 ≤ (coupledEcologyOrbit p s res₀ (t₀ + 1)).unreadAge c :=
          Nat.le_trans (Nat.sub_le (p.grace c) 1) hAgeNext
        obtain ⟨t, htLe, htBreach⟩ :=
          coupledEcologyOrbit_unread_breach_aux p s res₀ c hc hFloor hGracePos hDrain
            m (t₀ + 1) hUnNext hAgeSub hLtNext
        refine ⟨t, Nat.le_trans htLe ?_, htBreach⟩
        have hAssoc : (t₀ + 1) + m = t₀ + (m + 1) := by
          rw [Nat.add_assoc t₀ 1 m, Nat.add_comm 1 m]
        exact Nat.le_of_eq hAssoc

theorem coupledEcologyOrbit_unread_breach {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat) (c : X)
    (hc : c ∈ p.cs) (hFloor : 0 < p.floor) (hGracePos : 0 < p.grace c)
    (hDrain : p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c)
    (T m : Nat) (hUn : ReadingSchedule.Unread s (some c) T ((p.grace c - 1) + m))
    (hSmall : (coupledEcologyOrbit p s res₀ (T + (p.grace c - 1))).res <
      p.floor + m * (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c - p.renewal)) :
    (∃ t : Nat, t ≤ T + (p.grace c - 1) + m ∧ (coupledEcologyOrbit p s res₀ t).res < p.floor) ∧
    ¬ Viability.Kernel (coupledEcologyProcess p s) (fun st => p.floor ≤ st.res)
        (initCoupledEcologyState res₀) := by
  have hUn1 : ReadingSchedule.Unread s (some c) T (p.grace c - 1) :=
    fun j hj => hUn j (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ m))
  have hAge := unreadAge_ge_of_unread p s res₀ c T (p.grace c - 1) hUn1 (p.grace c - 1) (Nat.le_refl _)
  have hUn2 : ReadingSchedule.Unread s (some c) (T + (p.grace c - 1)) m := by
    intro j hj
    rw [Nat.add_assoc]
    exact hUn ((p.grace c - 1) + j) (Nat.add_lt_add_left hj (p.grace c - 1))
  obtain ⟨t, htLe, htBreach⟩ :=
    coupledEcologyOrbit_unread_breach_aux p s res₀ c hc hFloor hGracePos hDrain m
      (T + (p.grace c - 1)) hUn2 hAge hSmall
  exact ⟨⟨t, htLe, htBreach⟩, fun hK =>
    Nat.not_lt_of_le (kernel_coupledEcologyOrbit p s (fun st => p.floor ≤ st.res) res₀ hK t) htBreach⟩

theorem coupledEcologyOrbit_res_le_of_le_metab {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (s : Nat → Option X) (res₀ : Nat)
    (hGe : p.renewal ≤ totalMetabolicDraw (p.cs.map p.streamOf)) :
    ∀ t : Nat, (coupledEcologyOrbit p s res₀ t).res ≤ res₀
  | 0 => Nat.le_refl res₀
  | t + 1 => by
    have hPrev := coupledEcologyOrbit_res_le_of_le_metab p s res₀ hGe t
    let metab := totalMetabolicDraw (p.cs.map p.streamOf)
    let drift := totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge
    have hStep : ((coupledEcologyOrbit p s res₀ t).res + p.renewal) - (metab + drift) ≤
        (coupledEcologyOrbit p s res₀ t).res :=
      Naturals.sub_le_of_le_add
        (Nat.add_comm (metab + drift) _ ▸
          Nat.add_le_add_left (Nat.le_trans hGe (Nat.le_add_right metab drift)) _)
    exact Nat.le_trans hStep hPrev

theorem bidirectional_material_attentional_coupling {X : Type} [DecidableEq X]
    (p : CoupledEcologyParams X) (hFloor : 0 < p.floor)
    (hBal : totalMetabolicDraw (p.cs.map p.streamOf) ≤ p.renewal) :
    -- Direction A1: Attentional sufficiency inside grace preserves res Viability.Kernel and Keeps:
    (∀ (s : Nat → Option X) (res₀ lag : Nat),
      p.floor ≤ res₀ →
      p.floor + p.warnMargin < res₀ →
      (∀ c, c ∈ p.cs →
        0 < attnWindowOf p res₀ c ∧
        attnWindowOf p res₀ c ≤ p.grace c ∧
        ReadingSchedule.Within s (some c) (attnWindowOf p res₀ c) ∧
        (attnWindowOf p res₀ c + lag) * (p.streamOf c).driftPerStep ≤ (p.streamOf c).errorMargin) →
      (∀ t : Nat,
        totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge = 0 ∧
        res₀ ≤ (coupledEcologyOrbit p s res₀ t).res ∧
        (∀ c, c ∈ p.cs → attnWindowOf p (coupledEcologyOrbit p s res₀ t).res c = attnWindowOf p res₀ c)) ∧
      Viability.Kernel (coupledEcologyProcess p s) (fun st => p.floor ≤ st.res)
        (initCoupledEcologyState res₀) ∧
      (∀ c, c ∈ p.cs →
        ReadingSchedule.Keeps s some c lag (p.streamOf c).driftPerStep (p.streamOf c).errorMargin)) ∧
    -- Direction A2: Missed window feeds unhandled drift into res and crashes despite metab ≤ renewal:
    (∀ (s : Nat → Option X) (res₀ : Nat) (c : X),
      c ∈ p.cs → 0 < p.grace c →
      p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c →
      ∀ (T m : Nat),
        ReadingSchedule.Unread s (some c) T ((p.grace c - 1) + m) →
        (coupledEcologyOrbit p s res₀ (T + (p.grace c - 1))).res <
          p.floor + m * (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty c - p.renewal) →
        (∃ t : Nat, t ≤ T + (p.grace c - 1) + m ∧ (coupledEcologyOrbit p s res₀ t).res < p.floor) ∧
        ¬ Viability.Kernel (coupledEcologyProcess p s) (fun st => p.floor ≤ st.res)
            (initCoupledEcologyState res₀)) ∧
    -- Direction B1: Low reserve drops poolCapOf to 1, blocking multi-stream pools above rate 1:
    (∀ (res : Nat) (q : X → Nat) (P : Nat),
      res ≤ p.floor + p.warnMargin →
      Distinct (p.cs.map some) →
      (∀ c, c ∈ p.cs → q c * attnWindowOf p res c ≤ P) →
      P < total p.cs q →
      poolCapOf p res = 1 ∧
      ¬ ∃ r : Nat → List (Option X),
        (∀ t, (r t).length ≤ poolCapOf p res) ∧
        (∀ c, c ∈ p.cs → ReadingSchedule.PoolWithin r (some c) (attnWindowOf p res c))) ∧
    -- Direction B2: Low reserve tightening to (2, 3, M) causes universal miss + drift crash:
    (∀ (res₀ M : Nat) (x y z : X),
      res₀ ≤ p.floor + p.warnMargin →
      x ∈ p.cs → y ∈ p.cs → z ∈ p.cs →
      x ≠ y → z ≠ y → x ≠ z →
      attnWindowOf p res₀ x = 2 →
      attnWindowOf p res₀ y = 3 →
      attnWindowOf p res₀ z = M →
      (¬ ∃ s : Nat → Option X,
        ReadingSchedule.Within s (some x) (attnWindowOf p res₀ x) ∧
        ReadingSchedule.Within s (some y) (attnWindowOf p res₀ y) ∧
        ReadingSchedule.Within s (some z) (attnWindowOf p res₀ z)) ∧
      (p.renewal ≤ totalMetabolicDraw (p.cs.map p.streamOf) →
       0 < p.grace x → p.grace x ≤ 2 →
       0 < p.grace y → p.grace y ≤ 3 →
       0 < p.grace z → p.grace z ≤ M →
       p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty x →
       p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty y →
       p.renewal < totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty z →
       res₀ < p.floor + (2 - (p.grace x - 1)) *
         (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty x - p.renewal) →
       res₀ < p.floor + (3 - (p.grace y - 1)) *
         (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty y - p.renewal) →
       res₀ < p.floor + (M - (p.grace z - 1)) *
         (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty z - p.renewal) →
       ∀ s : Nat → Option X,
         (∃ t : Nat, (coupledEcologyOrbit p s res₀ t).res < p.floor) ∧
         ¬ Viability.Kernel (coupledEcologyProcess p s) (fun st => p.floor ≤ st.res)
             (initCoupledEcologyState res₀))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s res₀ lag hResFloor hAbove hAll
    have hWithinGrace : ∀ c, c ∈ p.cs →
        0 < p.grace c ∧ ReadingSchedule.Within s (some c) (p.grace c) := fun c hc =>
      let ⟨hPos, hLe, hW, _⟩ := hAll c hc
      ⟨Nat.lt_of_lt_of_le hPos hLe, hW.mono hLe⟩
    have hOrbitSafe : ∀ t : Nat,
        totalUnhandledDrift p (coupledEcologyOrbit p s res₀ (t + 1)).unreadAge = 0 ∧
        res₀ ≤ (coupledEcologyOrbit p s res₀ t).res ∧
        (∀ c, c ∈ p.cs → attnWindowOf p (coupledEcologyOrbit p s res₀ t).res c = attnWindowOf p res₀ c) := by
      intro t
      have hDrift := totalUnhandledDrift_zero_of_within p s res₀ t hWithinGrace
      have hResGe := coupledEcologyOrbit_res_ge_of_within p s res₀ hBal hWithinGrace t
      refine ⟨hDrift, hResGe, fun c _ => ?_⟩
      have hSal0 : interoceptiveSalience p.warnMargin p.floor res₀ = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr hAbove
      have hSalT : interoceptiveSalience p.warnMargin p.floor (coupledEcologyOrbit p s res₀ t).res = false :=
        (CoreHelpers.natBle_false_iff _ _).mpr (Nat.lt_of_lt_of_le hAbove hResGe)
      unfold attnWindowOf effectiveAttnWindow
      rw [hSal0, hSalT]
    let Inv : CoupledEcologyState X → Prop := fun st => ∃ t : Nat, st = coupledEcologyOrbit p s res₀ t
    let cert : Viability.Certificate (coupledEcologyProcess p s)
        (fun st => p.floor ≤ st.res) Inv :=
      ⟨fun _ ⟨t, ht⟩ => ht ▸ Nat.le_trans hResFloor (hOrbitSafe t).2.1,
       fun _ _ st' hStep ⟨t, ht⟩ => by
         refine ⟨t + 1, ?_⟩
         have hEq : coupledEcologyStep p (coupledEcologyOrbit p s res₀ t)
             (s (coupledEcologyOrbit p s res₀ t).time) =
             coupledEcologyOrbit p s res₀ (t + 1) := by
           rw [coupledEcologyOrbit_time]
           rfl
         have hStepEq : st' = coupledEcologyStep p (coupledEcologyOrbit p s res₀ t)
             (s (coupledEcologyOrbit p s res₀ t).time) := by
           have hS := hStep.2
           rw [ht] at hS
           exact hS
         exact hStepEq.trans hEq⟩
    exact ⟨hOrbitSafe, cert.kernel ⟨0, rfl⟩, fun c hc =>
      ReadingSchedule.keeps_of_within (hAll c hc).2.2.1 (hAll c hc).2.2.2⟩
  · intro s res₀ c hc hGracePos hDrain T m hUn hSmall
    exact coupledEcologyOrbit_unread_breach p s res₀ c hc hFloor hGracePos hDrain T m hUn hSmall
  · intro res q P hWarn hDist hFits hOver
    have hSal : interoceptiveSalience p.warnMargin p.floor res = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr hWarn
    have hCap : poolCapOf p res = 1 := by
      unfold poolCapOf
      rw [hSal]
      rfl
    refine ⟨hCap, fun ⟨r, hrCap, hrPool⟩ => ?_⟩
    have hDens := ReadingSchedule.pool_density (r := r) (k := 1)
      (fun t => hCap ▸ hrCap t) hDist hrPool hFits
    rw [Nat.mul_one] at hDens
    exact Nat.not_lt_of_le hDens hOver
  · intro res₀ M x y z hWarn hxMem hyMem hzMem hxy hzy hxz hWx hWy hWz
    refine ⟨fun ⟨s, hsx, hsy, hsz⟩ => ?_, ?_⟩
    · rw [hWx] at hsx; rw [hWy] at hsy; rw [hWz] at hsz
      exact ReadingSchedule.no_two_three (fun h => hxy (Option.some.inj h))
        (fun h => hzy (Option.some.inj h)) (fun h => hxz (Option.some.inj h)) M ⟨hsx, hsy, hsz⟩
    · intro hExact gxPos gxLe gyPos gyLe gzPos gzLe hDx hDy hDz hSx hSy hSz s
      have hMiss := no_two_three_finite_miss s hxy hzy hxz M
      rcases hMiss with ⟨T, _, hUnX⟩ | ⟨T, _, hUnY⟩ | ⟨T, _, hUnZ⟩
      · have hEq2 : (p.grace x - 1) + (2 - (p.grace x - 1)) = 2 := by
          have h1 : p.grace x - 1 ≤ 2 := Nat.le_trans (Nat.sub_le _ 1) gxLe
          exact Naturals.add_sub_of_le h1
        have hSmall : (coupledEcologyOrbit p s res₀ (T + (p.grace x - 1))).res <
            p.floor + (2 - (p.grace x - 1)) *
              (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty x - p.renewal) :=
          Nat.lt_of_le_of_lt (coupledEcologyOrbit_res_le_of_le_metab p s res₀ hExact _) hSx
        have hBr := coupledEcologyOrbit_unread_breach p s res₀ x hxMem hFloor gxPos hDx T
          (2 - (p.grace x - 1)) (hEq2.symm ▸ hUnX) hSmall
        let ⟨t, _, hLt⟩ := hBr.1
        exact ⟨⟨t, hLt⟩, hBr.2⟩
      · have hEq3 : (p.grace y - 1) + (3 - (p.grace y - 1)) = 3 := by
          have h1 : p.grace y - 1 ≤ 3 := Nat.le_trans (Nat.sub_le _ 1) gyLe
          exact Naturals.add_sub_of_le h1
        have hSmall : (coupledEcologyOrbit p s res₀ (T + (p.grace y - 1))).res <
            p.floor + (3 - (p.grace y - 1)) *
              (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty y - p.renewal) :=
          Nat.lt_of_le_of_lt (coupledEcologyOrbit_res_le_of_le_metab p s res₀ hExact _) hSy
        have hBr := coupledEcologyOrbit_unread_breach p s res₀ y hyMem hFloor gyPos hDy T
          (3 - (p.grace y - 1)) (hEq3.symm ▸ hUnY) hSmall
        let ⟨t, _, hLt⟩ := hBr.1
        exact ⟨⟨t, hLt⟩, hBr.2⟩
      · have hEqM : (p.grace z - 1) + (M - (p.grace z - 1)) = M := by
          have h1 : p.grace z - 1 ≤ M := Nat.le_trans (Nat.sub_le _ 1) gzLe
          exact Naturals.add_sub_of_le h1
        have hSmall : (coupledEcologyOrbit p s res₀ (T + (p.grace z - 1))).res <
            p.floor + (M - (p.grace z - 1)) *
              (totalMetabolicDraw (p.cs.map p.streamOf) + p.driftPenalty z - p.renewal) :=
          Nat.lt_of_le_of_lt (coupledEcologyOrbit_res_le_of_le_metab p s res₀ hExact _) hSz
        have hBr := coupledEcologyOrbit_unread_breach p s res₀ z hzMem hFloor gzPos hDz T
          (M - (p.grace z - 1)) (hEqM.symm ▸ hUnZ) hSmall
        let ⟨t, _, hLt⟩ := hBr.1
        exact ⟨⟨t, hLt⟩, hBr.2⟩

theorem coupledEcology_fin3_witness :
    let streamOf : Fin 3 → ThoughtStream := fun c =>
      match c.val with
      | 0 => ⟨1, 1, 5, 4⟩
      | 1 => ⟨1, 1, 9, 8⟩
      | _ => ⟨1, 1, 9, 8⟩
    let p : CoupledEcologyParams (Fin 3) :=
      ⟨xs3, streamOf, 2, 3, 2,
        fun c => match c.val with | 0 => 2 | 1 => 3 | _ => 7,
        fun c => match c.val with | 0 => 4 | _ => 8,
        fun _ => 3, 2⟩
    let pTight : CoupledEcologyParams (Fin 3) :=
      ⟨xs3, streamOf, 2, 3, 2,
        fun c => match c.val with | 0 => 2 | 1 => 3 | _ => 7,
        fun c => match c.val with | 0 => 2 | 1 => 3 | _ => 7,
        fun _ => 3, 2⟩
    -- At high reserve res₀ = 6 (> 2 + 2 = 4), constructive schedule preserves Viability.Kernel & Keeps:
    (∃ s_good : Nat → Option (Fin 3),
      Viability.Kernel (coupledEcologyProcess p s_good) (fun st => p.floor ≤ st.res)
        (initCoupledEcologyState 6) ∧
      (∀ c, c ∈ p.cs → ReadingSchedule.Keeps s_good some c 1
        (p.streamOf c).driftPerStep (p.streamOf c).errorMargin)) ∧
    -- At low reserve res₀ = 4 (≤ 4), poolCapOf drops to 1 and (2, 3, 7) is unschedulable:
    (poolCapOf p 4 = 1 ∧
     (¬ ∃ s : Nat → Option (Fin 3),
       ReadingSchedule.Within s (some f3_0) (attnWindowOf p 4 f3_0) ∧
       ReadingSchedule.Within s (some f3_1) (attnWindowOf p 4 f3_1) ∧
       ReadingSchedule.Within s (some f3_2) (attnWindowOf p 4 f3_2)) ∧
     -- Any missed schedule feeds unhandled drift and crashes res < floor:
     (coupledEcologyOrbit p (fun _ => some f3_0) 4 8).res = 0 ∧
     (coupledEcologyOrbit p (fun _ => some f3_0) 4 8).res < p.floor ∧
     -- Under tight grace (2, 3, 7), EVERY single-reader schedule crashes:
     (∀ s : Nat → Option (Fin 3),
       (∃ t : Nat, (coupledEcologyOrbit pTight s 4 t).res < pTight.floor) ∧
       ¬ Viability.Kernel (coupledEcologyProcess pTight s) (fun st => pTight.floor ≤ st.res)
           (initCoupledEcologyState 4))) := by
  intro streamOf p pTight
  have hCoup := bidirectional_material_attentional_coupling p (by decide) (by decide)
  let q : Fin 3 → Nat := fun c => match c.val with | 0 => 2 | _ => 1
  have hHalf := ReadingSchedule.half_suffices (cs := xs3) (a := attnWindowOf p 6) (q := q) (D := 2)
    (fun c hc => by
      rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide)
    (fun c hc => by
      rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide)
    (by decide)
  obtain ⟨s_good, hs_good⟩ := hHalf
  have hA1 := hCoup.1 s_good 6 1 (by decide) (by decide) (fun c hc => by
    refine ⟨?_, ?_, hs_good c hc, ?_⟩
    · rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide
    · rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide
    · rcases ListTests.mem_cons_iff.mp hc with rfl | h1
      · decide
      · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
        · decide
        · rw [ListTests.mem_singleton_iff.mp h2]; decide)
  have hB2 := hCoup.2.2.2 4 7 f3_0 f3_1 f3_2 (by decide) (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (by decide) (by decide) (by decide) rfl rfl rfl
  have hTightCoup := bidirectional_material_attentional_coupling pTight (by decide) (by decide)
  have hTightB2 := (hTightCoup.2.2.2 4 7 f3_0 f3_1 f3_2 (by decide) (.head _) (.tail _ (.head _))
    (.tail _ (.tail _ (.head _))) (by decide) (by decide) (by decide) rfl rfl rfl).2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨⟨s_good, hA1.2.1, hA1.2.2⟩, rfl, hB2.1, by decide, by decide, hTightB2⟩

/-! ## 2. Autonomous Multi-Timescale Flow, Confabulation vs. Inhibitory Hold (`止`) -/

abbrev FlowParams := Becoming.PacedStock.ThreePhaseParams
abbrev FlowState := Becoming.PacedStock.ThreePhaseState
abbrev flowProcess := Becoming.PacedStock.threePhaseProcess
abbrev flowOrbit := Becoming.PacedStock.threePhaseOrbit

theorem flowOrbit_shift (step : FlowState → FlowState) (s₀ : FlowState) :
    ∀ t : Nat, flowOrbit step s₀ (t + 1) = flowOrbit step (step s₀) t :=
  Becoming.PacedStock.threePhaseOrbit_shift step s₀

theorem kernel_flowOrbit (step : FlowState → FlowState) (guard : FlowState → Prop) :
    ∀ (t : Nat) (s₀ : FlowState),
      Viability.Kernel (flowProcess step) guard s₀ → guard (flowOrbit step s₀ t) :=
  Becoming.PacedStock.kernel_threePhaseOrbit step guard

theorem sub_sub_eq (a b : Nat) : ∀ c : Nat, (a - b) - c = a - (b + c) :=
  Becoming.Naturals.sub_sub a b

theorem add_le_of_pos_le_sub {floor d res : Nat} (hPos : 0 < floor) (hLe : floor ≤ res - d) :
    floor + d ≤ res :=
  Becoming.PacedStock.threePhase_add_le_of_pos_le_sub hPos hLe

abbrev initFlowState := Becoming.PacedStock.initThreePhaseState
abbrev reflexGrooveStep := Becoming.PacedStock.threePhaseReflexStep
abbrev epiphenomenalNarrativeStep := Becoming.PacedStock.threePhaseEpiphenomenalStep
abbrev reflexGrooveOrbit := Becoming.PacedStock.threePhaseReflexOrbit
abbrev epiphenomenalNarrativeOrbit := Becoming.PacedStock.threePhaseEpiphenomenalOrbit

theorem epiphenomenal_narrative_trajectory_equivalence_and_crash
    (fp : FlowParams) (res₀ : Nat) :
    (∀ t : Nat,
      (epiphenomenalNarrativeOrbit fp res₀ t).mode = (reflexGrooveOrbit fp res₀ t).mode ∧
      (epiphenomenalNarrativeOrbit fp res₀ t).res = (reflexGrooveOrbit fp res₀ t).res ∧
      (epiphenomenalNarrativeOrbit fp res₀ t).narr = t) ∧
    (0 < fp.floor → 0 < fp.dFast →
      (epiphenomenalNarrativeOrbit fp res₀ (res₀ + 1)).res = 0 ∧
      (epiphenomenalNarrativeOrbit fp res₀ (res₀ + 1)).res < fp.floor ∧
      ¬ Viability.Kernel (flowProcess (epiphenomenalNarrativeStep fp))
          (fun st => fp.floor ≤ st.res) (initFlowState fp res₀)) :=
  Becoming.PacedStock.threePhase_epiphenomenal_breaches fp res₀

abbrev gatedSteerStep (fp : FlowParams) := Becoming.PacedStock.threePhaseStep fp false
abbrev gatedSteerOrbit (fp : FlowParams) (res₀ : Nat) :=
  Becoming.PacedStock.threePhaseOrbit (gatedSteerStep fp) (initFlowState fp res₀)
abbrev steerRequired (fp : FlowParams) := Becoming.PacedStock.threePhaseRequired fp false
abbrev steerInv (fp : FlowParams) := Becoming.PacedStock.threePhaseInv fp false

theorem steerInv_certificate (fp : FlowParams) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    Viability.Certificate (flowProcess (gatedSteerStep fp))
      (fun st => fp.floor ≤ st.res) (steerInv fp) :=
  Becoming.PacedStock.threePhaseInv_certificate fp false hSafe

theorem flowOrbit_gatedSteer_at_lag (fp : FlowParams) :
    ∀ (k narr res : Nat),
      (flowOrbit (gatedSteerStep fp) ⟨f3_0, k + 1, narr, res⟩ (k + 1)).res =
        res - ((k + 1) * fp.dFast + fp.dGate) ∧
      (flowOrbit (gatedSteerStep fp) ⟨f3_0, k + 1, narr, res⟩ (k + 1)).mode = f3_2 :=
  Becoming.PacedStock.threePhase_steer_at_lag fp

theorem direct_flow_steering_viable_iff_headroom
    (fp : FlowParams) (res₀ : Nat)
    (hFloor : 0 < fp.floor) (hLag : 1 ≤ fp.lag) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    (Viability.Kernel (flowProcess (gatedSteerStep fp))
      (fun st => fp.floor ≤ st.res) (initFlowState fp res₀) ↔
      fp.floor + (fp.lag * fp.dFast + fp.dGate) ≤ res₀) ∧
    ((∀ t : Nat, fp.floor ≤ (gatedSteerOrbit fp res₀ t).res) ↔
      fp.floor + (fp.lag * fp.dFast + fp.dGate) ≤ res₀) :=
  Becoming.PacedStock.threePhase_steer_viable_iff fp res₀ hFloor hLag hSafe

abbrev inhibitoryHoldStep (fp : FlowParams) := Becoming.PacedStock.threePhaseStep fp true
abbrev inhibitoryHoldOrbit (fp : FlowParams) (res₀ : Nat) :=
  Becoming.PacedStock.threePhaseOrbit (inhibitoryHoldStep fp) (initFlowState fp res₀)
abbrev holdRequired (fp : FlowParams) := Becoming.PacedStock.threePhaseRequired fp true
abbrev holdInv (fp : FlowParams) := Becoming.PacedStock.threePhaseInv fp true

theorem holdInv_certificate (fp : FlowParams) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    Viability.Certificate (flowProcess (inhibitoryHoldStep fp))
      (fun st => fp.floor ≤ st.res) (holdInv fp) :=
  Becoming.PacedStock.threePhaseInv_certificate fp true hSafe

theorem flowOrbit_holdPhase_at_lag (fp : FlowParams) :
    ∀ (k narr res : Nat),
      (flowOrbit (inhibitoryHoldStep fp) ⟨f3_1, k + 1, narr, res⟩ (k + 1)).res =
        res - ((k + 1) * fp.dHold + fp.dGate) ∧
      (flowOrbit (inhibitoryHoldStep fp) ⟨f3_1, k + 1, narr, res⟩ (k + 1)).mode = f3_2 :=
  Becoming.PacedStock.threePhase_holdPhase_at_lag fp

theorem inhibitory_hold_strictly_widens_steerable_headroom
    (fp : FlowParams) (res₀ : Nat)
    (hFloor : 0 < fp.floor) (hLag : 2 ≤ fp.lag)
    (hHoldLt : fp.dHold < fp.dFast) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    ((Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
        (fun st => fp.floor ≤ st.res) (initFlowState fp res₀) ↔
        fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)) ≤ res₀) ∧
      ((∀ t : Nat, fp.floor ≤ (inhibitoryHoldOrbit fp res₀ t).res) ↔
        fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)) ≤ res₀)) ∧
    (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate) < fp.lag * fp.dFast + fp.dGate) ∧
    (let resCrit := fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate))
     Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
       (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit) ∧
     (∀ t : Nat, fp.floor ≤ (inhibitoryHoldOrbit fp resCrit t).res) ∧
     (gatedSteerOrbit fp resCrit fp.lag).res < fp.floor ∧
     ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
         (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit)) :=
  Becoming.PacedStock.threePhase_hold_widens_viability fp res₀ hFloor hLag hHoldLt hSafe

theorem inhibitory_hold_joins_heldForReading {X : Type}
    (m : HeldForReading.Model X) (gain loss : X → Nat)
    (O O' : Partition X) (hRef : Refines m.listed O' O) :
    ((m.committed (HeldForReading.shifted gain loss) .go <
        m.after (HeldForReading.shifted gain loss) (HeldForReading.byReading gain loss) ∧
      m.committed (HeldForReading.shifted gain loss) .off <
        m.after (HeldForReading.shifted gain loss) (HeldForReading.byReading gain loss)) ↔
      (∃ c, c ∈ m.listed ∧ 0 < m.weight c ∧ gain c < loss c) ∧
      (∃ c, c ∈ m.listed ∧ 0 < m.weight c ∧ loss c < gain c)) ∧
    HeldForReading.shortfall m gain loss
      (fun c => HeldForReading.leastThrough m gain loss O'.obs (O'.obs c)) ≤
    HeldForReading.shortfall m gain loss
      (fun c => HeldForReading.leastThrough m gain loss O.obs (O.obs c)) :=
  ⟨HeldForReading.held_gains_iff m gain loss,
   (partition_leastThrough_optimal_and_monotone m gain loss O O' hRef).2⟩

/-! ### Causal Coupling of `止` (`inhibitoryHoldStep`) × `観` (`HeldForReading`) + `V_O` Avoidance -/

def holdPhaseDraw (fp : FlowParams) : Nat :=
  fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)

def steerPhaseDraw (fp : FlowParams) : Nat :=
  fp.lag * fp.dFast + fp.dGate

def refineByProbes {X : Type} (O : Partition X) : List (Probe X) → Partition X
  | [] => O
  | p :: ps => refineByProbes (splitBy O p) ps

def probeChainDraw {X : Type} : List (Probe X) → Nat
  | [] => 0
  | p :: ps => p.probeDraw + probeChainDraw ps

def AdmissibleProbeChain {X Act : Type} (xs : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat)
    (floor : Nat) : Partition X → Nat → List (Probe X) → Prop
  | _, _, [] => True
  | O, resAvail, p :: ps =>
      RefineAdmissible xs acts stepDebit ifaceDraw floor O resAvail p ∧
      AdmissibleProbeChain xs acts stepDebit ifaceDraw floor (splitBy O p) (resAvail - p.probeDraw) ps

structure HoldInquiryState (X : Type) where
  flow : FlowState
  world : X
  obsPart : Partition X
  pendingProbes : List (Probe X)

def initHoldInquiryState {X : Type} (fp : FlowParams) (x₀ : X) (O₀ : Partition X)
    (probes : List (Probe X)) (res₀ : Nat) : HoldInquiryState X :=
  ⟨initFlowState fp res₀, x₀, O₀, probes⟩

def holdInquiryStep {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (fallback : Act) (fp : FlowParams)
    (st : HoldInquiryState X) : HoldInquiryState X :=
  let safeNext :=
    let a := selectAction xs acts P.stepDebit st.obsPart (st.obsPart.obs st.world) fallback
    let x' := P.next st.world a
    let res' := (st.flow.res + P.renewal st.world a) - (P.stepDraw st.world a + ifaceDraw st.obsPart)
    ⟨⟨f3_2, 0, st.flow.narr + 1, res'⟩, x', st.obsPart, st.pendingProbes⟩
  match st.flow.mode.val with
  | 0 =>
    match st.flow.remLag with
    | 0 => safeNext
    | 1 => ⟨⟨f3_2, 0, st.flow.narr + 1, st.flow.res - (fp.dFast + fp.dGate)⟩,
        st.world, st.obsPart, st.pendingProbes⟩
    | k + 2 => ⟨⟨f3_1, k + 1, st.flow.narr + 1, st.flow.res - fp.dFast⟩,
        st.world, st.obsPart, st.pendingProbes⟩
  | 1 =>
    match st.flow.remLag with
    | 0 => safeNext
    | 1 =>
      match st.pendingProbes with
      | [] => ⟨⟨f3_2, 0, st.flow.narr + 1, st.flow.res - (fp.dHold + fp.dGate)⟩,
          st.world, st.obsPart, []⟩
      | p :: ps => ⟨⟨f3_2, 0, st.flow.narr + 1, st.flow.res - (fp.dHold + p.probeDraw + fp.dGate)⟩,
          st.world, splitBy st.obsPart p, ps⟩
    | k + 2 =>
      match st.pendingProbes with
      | [] => ⟨⟨f3_1, k + 1, st.flow.narr + 1, st.flow.res - fp.dHold⟩,
          st.world, st.obsPart, []⟩
      | p :: ps => ⟨⟨f3_1, k + 1, st.flow.narr + 1, st.flow.res - (fp.dHold + p.probeDraw)⟩,
          st.world, splitBy st.obsPart p, ps⟩
  | _ => safeNext

def holdInquiryProcess {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (fallback : Act) (fp : FlowParams) :
    Generative.Process (HoldInquiryState X) Unit :=
  Viability.disturbed (fun st (_ : Unit) => holdInquiryStep P xs acts ifaceDraw fallback fp st)
    (fun _ => True)

def holdInquiryOrbit {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (fallback : Act) (fp : FlowParams)
    (s₀ : HoldInquiryState X) : Nat → HoldInquiryState X
  | 0 => s₀
  | t + 1 => holdInquiryStep P xs acts ifaceDraw fallback fp
      (holdInquiryOrbit P xs acts ifaceDraw fallback fp s₀ t)

theorem holdInquiryOrbit_shift {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (fallback : Act) (fp : FlowParams)
    (s₀ : HoldInquiryState X) :
    ∀ t : Nat,
      holdInquiryOrbit P xs acts ifaceDraw fallback fp s₀ (t + 1) =
        holdInquiryOrbit P xs acts ifaceDraw fallback fp
          (holdInquiryStep P xs acts ifaceDraw fallback fp s₀) t
  | 0 => rfl
  | t + 1 => congrArg (holdInquiryStep P xs acts ifaceDraw fallback fp)
      (holdInquiryOrbit_shift P xs acts ifaceDraw fallback fp s₀ t)

theorem kernel_holdInquiryOrbit {X Act : Type} (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (fallback : Act) (fp : FlowParams)
    (guard : HoldInquiryState X → Prop) :
    ∀ (t : Nat) (s₀ : HoldInquiryState X),
      Viability.Kernel (holdInquiryProcess P xs acts ifaceDraw fallback fp) guard s₀ →
      guard (holdInquiryOrbit P xs acts ifaceDraw fallback fp s₀ t)
  | 0, _, hK => (Viability.kernel_step_iff.mp hK).1
  | t + 1, s₀, hK => by
    rw [holdInquiryOrbit_shift]
    exact kernel_holdInquiryOrbit P xs acts ifaceDraw fallback fp guard t
      (holdInquiryStep P xs acts ifaceDraw fallback fp s₀)
      ((Viability.kernel_step_iff.mp hK).2 () _ ⟨trivial, rfl⟩)

theorem refines_trans {X : Type} (xs : List X) {O₂ O₁ O₀ : Partition X}
    (h21 : Refines xs O₂ O₁) (h10 : Refines xs O₁ O₀) : Refines xs O₂ O₀ :=
  fun x hx y hy hEq => h10 x hx y hy (h21 x hx y hy hEq)

theorem refineByProbes_refines {X : Type} (xs : List X) :
    ∀ (O : Partition X) (ps : List (Probe X)), Refines xs (refineByProbes O ps) O
  | _, [] => fun _ _ _ _ h => h
  | O, p :: ps => refines_trans xs
      (refineByProbes_refines xs (splitBy O p) ps) (splitBy_refines xs O p)

theorem admissibleProbeChain_properties {X Act : Type} (xs : List X) (acts : List Act)
    (stepDebit : X → Act → ExtNat) (ifaceDraw : Partition X → Nat) (floor : Nat) :
    ∀ (ps : List (Probe X)) (O : Partition X) (resAvail : Nat),
      ps ≠ [] →
      AdmissibleProbeChain xs acts stepDebit ifaceDraw floor O resAvail ps →
      classCount xs O < classCount xs (refineByProbes O ps) ∧
      ExtLt (worstTotalBurden xs acts stepDebit ifaceDraw (refineByProbes O ps))
            (worstTotalBurden xs acts stepDebit ifaceDraw O)
  | [], _, _, hNe, _ => absurd rfl hNe
  | _ :: [], _O, _, _, ⟨hAdm, _⟩ => ⟨hAdm.1, hAdm.2.1⟩
  | p :: q :: ps, O, resAvail, _, ⟨hAdm, hRest⟩ =>
    have hRec := admissibleProbeChain_properties xs acts stepDebit ifaceDraw floor
      (q :: ps) (splitBy O p) (resAvail - p.probeDraw) (fun h => nomatch h) hRest
    ⟨Nat.lt_trans hAdm.1 hRec.1,
     extLt_of_lt_le hRec.2 (extLe_of_lt hAdm.2.1)⟩

theorem selectAction_stepDebit_le_fiberHeadroom {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act) (hActs : acts ≠ [])
    (O : Partition X) (fallback : Act) {y : X} (hy : y ∈ xs) :
    let a := selectAction xs acts P.stepDebit O (O.obs y) fallback
    ExtLe (P.stepDebit y a) (fiberHeadroom xs acts P.stepDebit O (O.obs y)) := by
  dsimp only [selectAction]
  have hPick : ExtLe (foldExtMax (fiber xs O (O.obs y))
      (fun z => P.stepDebit z (pickMin (fun act => foldExtMax (fiber xs O (O.obs y))
        (fun w => P.stepDebit w act)) fallback acts)))
      (fiberHeadroom xs acts P.stepDebit O (O.obs y)) := by
    rw [fiberHeadroom_eq_foldExtMin]
    exact pickMin_le (fun act => foldExtMax (fiber xs O (O.obs y)) (fun w => P.stepDebit w act))
      fallback hActs
  exact extLe_trans (le_foldExtMax_of_mem (f := fun z => P.stepDebit z _)
    (mem_fiber_iff.mpr ⟨hy, rfl⟩)) hPick

theorem holdInquiry_holdPhase_at_lag {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (fallback : Act) (fp : FlowParams) :
    ∀ (k narr res : Nat) (x : X) (O : Partition X) (ps : List (Probe X)),
      ps.length ≤ k + 1 →
      let st1 := holdInquiryOrbit P xs acts ifaceDraw fallback fp
        ⟨⟨f3_1, k + 1, narr, res⟩, x, O, ps⟩ (k + 1)
      st1.flow.mode = f3_2 ∧
      st1.flow.remLag = 0 ∧
      st1.world = x ∧
      st1.obsPart = refineByProbes O ps ∧
      st1.pendingProbes = [] ∧
      st1.flow.res = res - ((k + 1) * fp.dHold + probeChainDraw ps + fp.dGate)
  | 0, narr, res, x, O, [], _ => by
    show (holdInquiryStep P xs acts ifaceDraw fallback fp
        ⟨⟨f3_1, 1, narr, res⟩, x, O, []⟩).flow.mode = f3_2 ∧ _
    rw [Nat.one_mul, Nat.add_zero]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 0, narr, res, x, O, p :: [], _ => by
    show (holdInquiryStep P xs acts ifaceDraw fallback fp
        ⟨⟨f3_1, 1, narr, res⟩, x, O, [p]⟩).flow.mode = f3_2 ∧ _
    rw [Nat.one_mul]
    have hEq : p.probeDraw + 0 = p.probeDraw := Nat.add_zero _
    change f3_2 = f3_2 ∧ 0 = 0 ∧ x = x ∧ splitBy O p = splitBy O p ∧ [] = [] ∧
      res - (fp.dHold + p.probeDraw + fp.dGate) =
        res - (fp.dHold + (p.probeDraw + 0) + fp.dGate)
    rw [hEq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | 0, _, _, _, _, _ :: _ :: _, hLen =>
    False.elim (Nat.not_lt_of_le hLen (Nat.succ_lt_succ (Nat.succ_pos _)))
  | m + 1, narr, res, x, O, [], _ => by
    rw [holdInquiryOrbit_shift]
    have hStepEq : holdInquiryStep P xs acts ifaceDraw fallback fp
        ⟨⟨f3_1, m + 1 + 1, narr, res⟩, x, O, []⟩ =
        ⟨⟨f3_1, m + 1, narr + 1, res - fp.dHold⟩, x, O, []⟩ := rfl
    rw [hStepEq]
    have hRec := holdInquiry_holdPhase_at_lag P xs acts ifaceDraw fallback fp
      m (narr + 1) (res - fp.dHold) x O [] (Nat.zero_le _)
    refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1, ?_⟩
    rw [hRec.2.2.2.2.2, sub_sub_eq]
    have hEq : fp.dHold + ((m + 1) * fp.dHold + 0 + fp.dGate) =
        (m + 2) * fp.dHold + 0 + fp.dGate := by
      have h1 : (m + 1) * fp.dHold + 0 = (m + 1) * fp.dHold := Nat.add_zero _
      have h2 : (m + 2) * fp.dHold + 0 = (m + 2) * fp.dHold := Nat.add_zero _
      rw [h1, h2, Nat.succ_mul (m + 1) fp.dHold,
          Nat.add_comm ((m + 1) * fp.dHold) fp.dHold, Nat.add_assoc]
    change res - (fp.dHold + ((m + 1) * fp.dHold + fp.dGate)) =
      res - ((m + 2) * fp.dHold + 0 + fp.dGate)
    have hEq2 : fp.dHold + ((m + 1) * fp.dHold + fp.dGate) = (m + 2) * fp.dHold + 0 + fp.dGate := by
      have h1 : (m + 1) * fp.dHold + 0 = (m + 1) * fp.dHold := Nat.add_zero _
      rw [h1] at hEq
      exact hEq
    rw [hEq2]
  | m + 1, narr, res, x, O, p :: ps, hLen => by
    rw [holdInquiryOrbit_shift]
    have hStepEq : holdInquiryStep P xs acts ifaceDraw fallback fp
        ⟨⟨f3_1, m + 1 + 1, narr, res⟩, x, O, p :: ps⟩ =
        ⟨⟨f3_1, m + 1, narr + 1, res - (fp.dHold + p.probeDraw)⟩, x, splitBy O p, ps⟩ := rfl
    rw [hStepEq]
    have hLen' : ps.length ≤ m + 1 := Nat.le_of_succ_le_succ hLen
    have hRec := holdInquiry_holdPhase_at_lag P xs acts ifaceDraw fallback fp
      m (narr + 1) (res - (fp.dHold + p.probeDraw)) x (splitBy O p) ps hLen'
    refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1, ?_⟩
    rw [hRec.2.2.2.2.2, sub_sub_eq]
    have hEq : fp.dHold + p.probeDraw + ((m + 1) * fp.dHold + probeChainDraw ps + fp.dGate) =
        (m + 2) * fp.dHold + (p.probeDraw + probeChainDraw ps) + fp.dGate := by
      rw [Nat.succ_mul (m + 1) fp.dHold,
          Nat.add_comm ((m + 1) * fp.dHold) fp.dHold,
          Nat.add_assoc fp.dHold ((m + 1) * fp.dHold) (p.probeDraw + probeChainDraw ps),
          Nat.add_left_comm ((m + 1) * fp.dHold) p.probeDraw (probeChainDraw ps),
          ← Nat.add_assoc fp.dHold p.probeDraw _,
          Nat.add_assoc (fp.dHold + p.probeDraw) ((m + 1) * fp.dHold + probeChainDraw ps) fp.dGate]
    change res - (fp.dHold + p.probeDraw + ((m + 1) * fp.dHold + probeChainDraw ps + fp.dGate)) =
      res - ((m + 2) * fp.dHold + (p.probeDraw + probeChainDraw ps) + fp.dGate)
    rw [hEq]

def holdInquiryRequired {X : Type} (fp : FlowParams) (st : HoldInquiryState X) : Nat :=
  match st.flow.mode.val with
  | 0 => match st.flow.remLag with
    | 0 => 0
    | 1 => fp.dFast + fp.dGate
    | k + 2 => fp.dFast + ((k + 1) * fp.dHold + probeChainDraw st.pendingProbes + fp.dGate)
  | 1 => match st.flow.remLag with
    | 0 => 0
    | k + 1 => (k + 1) * fp.dHold + probeChainDraw st.pendingProbes + fp.dGate
  | _ => 0

def holdInquiryInv {X : Type} (xs : List X) (O' : Partition X) (fp : FlowParams)
    (st : HoldInquiryState X) : Prop :=
  st.world ∈ xs ∧
  fp.floor + holdInquiryRequired fp st ≤ st.flow.res ∧
  ((st.flow.mode = f3_0 ∧ st.pendingProbes.length ≤ st.flow.remLag - 1 ∧
     refineByProbes st.obsPart st.pendingProbes = O') ∨
   (st.flow.mode = f3_1 ∧ st.pendingProbes.length ≤ st.flow.remLag ∧
     refineByProbes st.obsPart st.pendingProbes = O') ∨
   (st.flow.mode = f3_2 ∧ st.obsPart = O' ∧ st.pendingProbes = []))

theorem holdInquiryInv_certificate {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act) (hActs : acts ≠ [])
    (fallback : Act) (ifaceDraw : Partition X → Nat) (fp : FlowParams) (O' : Partition X)
    (hSafeO' : ∀ y, y ∈ xs →
      let a := selectAction xs acts P.stepDebit O' (O'.obs y) fallback
      P.next y a ∈ xs ∧
      ExtLe (totalBurden xs acts P.stepDebit ifaceDraw O' (O'.obs y)) (.fin (P.renewal y a))) :
    Viability.Certificate (holdInquiryProcess P xs acts ifaceDraw fallback fp)
      (fun st => fp.floor ≤ st.flow.res) (holdInquiryInv xs O' fp) := by
  refine Viability.certificate_disturbed_iff.mpr ⟨fun st hInv => ?_, fun st _ _ hInv => ?_⟩
  · exact Nat.le_trans (Nat.le_add_right fp.floor (holdInquiryRequired fp st)) hInv.2.1
  · rcases st with ⟨⟨mode, remLag, narr, res⟩, world, obsPart, pendingProbes⟩
    obtain ⟨hWorld, hReq, hBranch⟩ := hInv
    dsimp only at hWorld hReq hBranch
    have hSafeStep : obsPart = O' → fp.floor ≤ res →
        let a := selectAction xs acts P.stepDebit obsPart (obsPart.obs world) fallback
        let x' := P.next world a
        let res' := (res + P.renewal world a) - (P.stepDraw world a + ifaceDraw obsPart)
        x' ∈ xs ∧ fp.floor ≤ res' := by
      intro hO hFl
      subst hO
      obtain ⟨hNext, hTb⟩ := hSafeO' world hWorld
      have hSd := selectAction_stepDebit_le_fiberHeadroom P xs acts hActs obsPart fallback hWorld
      have hExtLe : ExtLe (extAdd (P.stepDebit world
          (selectAction xs acts P.stepDebit obsPart (obsPart.obs world) fallback))
          (.fin (ifaceDraw obsPart))) (.fin (P.renewal world
          (selectAction xs acts P.stepDebit obsPart (obsPart.obs world) fallback))) :=
        extLe_trans (extAdd_mono hSd (extLe_refl _)) hTb
      have hInf : P.infeasible world
          (selectAction xs acts P.stepDebit obsPart (obsPart.obs world) fallback) = false := by
        cases hB : P.infeasible world
            (selectAction xs acts P.stepDebit obsPart (obsPart.obs world) fallback) with
        | false => rfl
        | true =>
          have hIsInf : P.stepDebit world
              (selectAction xs acts P.stepDebit obsPart (obsPart.obs world) fallback) = .inf :=
            if_pos hB
          rw [hIsInf, extAdd_inf_left] at hExtLe
          exact Bool.noConfusion hExtLe
      have hSDFin : P.stepDebit world
          (selectAction xs acts P.stepDebit obsPart (obsPart.obs world) fallback) =
          .fin (P.stepDraw world
            (selectAction xs acts P.stepDebit obsPart (obsPart.obs world) fallback)) :=
        if_neg (fun ht => Bool.noConfusion (ht.symm.trans hInf))
      rw [hSDFin] at hExtLe
      have hDrawLe : P.stepDraw world
          (selectAction xs acts P.stepDebit obsPart (obsPart.obs world) fallback) +
          ifaceDraw obsPart ≤ P.renewal world
          (selectAction xs acts P.stepDebit obsPart (obsPart.obs world) fallback) :=
        (CoreHelpers.natBle_true_iff _ _).mp hExtLe
      refine ⟨hNext, Naturals.le_sub_of_add_le ?_⟩
      exact Nat.add_comm fp.floor _ ▸ Nat.add_le_add hFl hDrawLe
    rcases hBranch with ⟨hM0, hLen, hRef⟩ | ⟨hM1, hLen, hRef⟩ | ⟨hM2, hOEq, hEmpty⟩
    · have hMV : mode.val = 0 := congrArg Fin.val hM0
      unfold holdInquiryStep holdInquiryInv
      dsimp only
      rw [hMV]
      cases remLag with
      | zero =>
        have hLen0 : pendingProbes = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hLen)
        have hOEq : obsPart = O' := by rw [hLen0] at hRef; exact hRef
        have hReq0 : fp.floor ≤ res := by
          unfold holdInquiryRequired at hReq; rw [hMV] at hReq; exact hReq
        obtain ⟨hN, hR⟩ := hSafeStep hOEq hReq0
        exact ⟨hN, hR, .inr (.inr ⟨rfl, hOEq, hLen0⟩)⟩
      | succ rem1 =>
        cases rem1 with
        | zero =>
          have hLen0 : pendingProbes = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hLen)
          have hOEq : obsPart = O' := by rw [hLen0] at hRef; exact hRef
          have hReq1 : fp.floor + (fp.dFast + fp.dGate) ≤ res := by
            unfold holdInquiryRequired at hReq; rw [hMV] at hReq; exact hReq
          refine ⟨hWorld, ?_, .inr (.inr ⟨rfl, hOEq, hLen0⟩)⟩
          show fp.floor ≤ res - (fp.dFast + fp.dGate)
          exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor _ ▸ hReq1)
        | succ k =>
          have hReq2 : fp.floor + (fp.dFast + ((k + 1) * fp.dHold + probeChainDraw pendingProbes + fp.dGate)) ≤ res := by
            unfold holdInquiryRequired at hReq; rw [hMV] at hReq; exact hReq
          have hSplit : fp.dFast + (fp.floor + ((k + 1) * fp.dHold + probeChainDraw pendingProbes + fp.dGate)) ≤ res := by
            rw [← Nat.add_assoc fp.floor, Nat.add_comm fp.floor fp.dFast, Nat.add_assoc] at hReq2
            exact hReq2
          refine ⟨hWorld, ?_, .inr (.inl ⟨rfl, hLen, hRef⟩)⟩
          show fp.floor + ((k + 1) * fp.dHold + probeChainDraw pendingProbes + fp.dGate) ≤ res - fp.dFast
          exact Naturals.le_sub_of_add_le hSplit
    · have hMV : mode.val = 1 := congrArg Fin.val hM1
      unfold holdInquiryStep holdInquiryInv
      dsimp only
      rw [hMV]
      cases remLag with
      | zero =>
        have hLen0 : pendingProbes = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hLen)
        have hOEq : obsPart = O' := by rw [hLen0] at hRef; exact hRef
        have hReq0 : fp.floor ≤ res := by
          unfold holdInquiryRequired at hReq; rw [hMV] at hReq; exact hReq
        obtain ⟨hN, hR⟩ := hSafeStep hOEq hReq0
        exact ⟨hN, hR, .inr (.inr ⟨rfl, hOEq, hLen0⟩)⟩
      | succ rem1 =>
        cases rem1 with
        | zero =>
          cases pendingProbes with
          | nil =>
            have hReq1 : fp.floor + (1 * fp.dHold + 0 + fp.dGate) ≤ res := by
              unfold holdInquiryRequired at hReq; rw [hMV] at hReq; exact hReq
            rw [Nat.one_mul, Nat.add_zero] at hReq1
            refine ⟨hWorld, ?_, .inr (.inr ⟨rfl, hRef, rfl⟩)⟩
            show fp.floor ≤ res - (fp.dHold + fp.dGate)
            exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor _ ▸ hReq1)
          | cons p ps =>
            have hPsNil : ps = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_succ_le_succ hLen))
            subst hPsNil
            have hReq1 : fp.floor + (1 * fp.dHold + (p.probeDraw + 0) + fp.dGate) ≤ res := by
              unfold holdInquiryRequired at hReq; rw [hMV] at hReq; exact hReq
            rw [Nat.one_mul, Nat.add_zero] at hReq1
            refine ⟨hWorld, ?_, .inr (.inr ⟨rfl, hRef, rfl⟩)⟩
            show fp.floor ≤ res - (fp.dHold + p.probeDraw + fp.dGate)
            exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor _ ▸ hReq1)
        | succ k =>
          cases pendingProbes with
          | nil =>
            have hReq2 : fp.floor + ((k + 2) * fp.dHold + 0 + fp.dGate) ≤ res := by
              unfold holdInquiryRequired at hReq; rw [hMV] at hReq; exact hReq
            have hSplit : fp.dHold + (fp.floor + ((k + 1) * fp.dHold + 0 + fp.dGate)) ≤ res := by
              rw [Nat.add_zero] at hReq2 ⊢
              rw [Nat.succ_mul (k + 1) fp.dHold, Nat.add_right_comm ((k + 1) * fp.dHold) fp.dHold fp.dGate,
                  ← Nat.add_assoc fp.floor, Nat.add_right_comm fp.floor _ fp.dHold,
                  Nat.add_comm _ fp.dHold, Nat.add_assoc fp.dHold fp.floor] at hReq2
              exact hReq2
            refine ⟨hWorld, ?_, .inr (.inl ⟨rfl, Nat.zero_le _, hRef⟩)⟩
            show fp.floor + ((k + 1) * fp.dHold + 0 + fp.dGate) ≤ res - fp.dHold
            exact Naturals.le_sub_of_add_le hSplit
          | cons p ps =>
            have hReq2 : fp.floor + ((k + 2) * fp.dHold + (p.probeDraw + probeChainDraw ps) + fp.dGate) ≤ res := by
              unfold holdInquiryRequired at hReq; rw [hMV] at hReq; exact hReq
            have hSplit : (fp.dHold + p.probeDraw) +
                (fp.floor + ((k + 1) * fp.dHold + probeChainDraw ps + fp.dGate)) ≤ res := by
              have hEqSum : fp.floor + ((k + 2) * fp.dHold + (p.probeDraw + probeChainDraw ps) + fp.dGate) =
                  (fp.dHold + p.probeDraw) +
                    (fp.floor + ((k + 1) * fp.dHold + probeChainDraw ps + fp.dGate)) := by
                rw [Nat.succ_mul (k + 1) fp.dHold,
                    Nat.add_comm ((k + 1) * fp.dHold) fp.dHold,
                    Nat.add_assoc fp.dHold ((k + 1) * fp.dHold) (p.probeDraw + probeChainDraw ps),
                    Nat.add_left_comm ((k + 1) * fp.dHold) p.probeDraw (probeChainDraw ps),
                    ← Nat.add_assoc fp.dHold p.probeDraw _,
                    Nat.add_assoc (fp.dHold + p.probeDraw) ((k + 1) * fp.dHold + probeChainDraw ps) fp.dGate,
                    Nat.add_left_comm fp.floor (fp.dHold + p.probeDraw) _]
              exact hEqSum ▸ hReq2
            refine ⟨hWorld, ?_, .inr (.inl ⟨rfl, Nat.le_of_succ_le_succ hLen, hRef⟩)⟩
            show fp.floor + ((k + 1) * fp.dHold + probeChainDraw ps + fp.dGate) ≤ res - (fp.dHold + p.probeDraw)
            exact Naturals.le_sub_of_add_le hSplit
    · have hMV : mode.val = 2 := congrArg Fin.val hM2
      unfold holdInquiryStep holdInquiryInv
      dsimp only
      rw [hMV]
      have hReq2 : fp.floor ≤ res := by
        unfold holdInquiryRequired at hReq; rw [hMV] at hReq; exact hReq
      obtain ⟨hN, hR⟩ := hSafeStep hOEq hReq2
      exact ⟨hN, hR, .inr (.inr ⟨rfl, hOEq, hEmpty⟩)⟩

theorem extLt_foldExtMin_of_all {α : Type} {f : α → ExtNat} {c : ExtNat} :
    ∀ {l : List α}, l ≠ [] → (∀ a, a ∈ l → ExtLt c (f a)) → ExtLt c (foldExtMin l f)
  | [], hNe, _ => absurd rfl hNe
  | [a], _, hAll => by
    have hCmp : extLe (f a) .inf = true := by cases f a <;> rfl
    change ExtLt c (if extLe (f a) .inf then f a else .inf)
    rw [hCmp, if_pos rfl]
    exact hAll a (.head _)
  | a :: b :: rest, _, hAll => by
    have hTail : ExtLt c (foldExtMin (b :: rest) f) :=
      extLt_foldExtMin_of_all (fun h => nomatch h) (fun x hx => hAll x (.tail a hx))
    change ExtLt c (if extLe (f a) (foldExtMin (b :: rest) f) then f a else foldExtMin (b :: rest) f)
    cases hCmp : extLe (f a) (foldExtMin (b :: rest) f) with
    | true => rw [if_pos rfl]; exact hAll a (.head _)
    | false => rw [if_neg (fun ht => Bool.noConfusion ht)]; exact hTail

theorem inhibitory_hold_buys_reading_and_avoids_debit {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act) (hActs : acts ≠ [])
    (fallback : Act) (ifaceDraw : Partition X → Nat)
    (fp : FlowParams) (O₀ : Partition X) (probes : List (Probe X))
    (x₀ : X) (hx₀ : x₀ ∈ xs) (res₀ : Nat)
    (m : HeldForReading.Model X) (hModel : m.listed = xs)
    (a_go a_off : Act) (_ha_go : a_go ∈ acts) (_ha_off : a_off ∈ acts)
    (hFloor : 0 < fp.floor) (hLag : 2 ≤ fp.lag)
    (hHoldLt : fp.dHold < fp.dFast) (hSafe : fp.dSafe ≤ fp.renewSafe)
    (hWindow : probes.length ≤ fp.lag - 1)
    (hSafeO' : ∀ y, y ∈ xs →
      let O' := refineByProbes O₀ probes
      let a := selectAction xs acts P.stepDebit O' (O'.obs y) fallback
      P.next y a ∈ xs ∧
      ExtLe (totalBurden xs acts P.stepDebit ifaceDraw O' (O'.obs y)) (.fin (P.renewal y a)))
    (hHeadroom : fp.floor + (holdPhaseDraw fp + probeChainDraw probes) ≤ res₀) :
    let O' := refineByProbes O₀ probes
    let st₀ := initHoldInquiryState fp x₀ O₀ probes res₀
    let orb := holdInquiryOrbit P xs acts ifaceDraw fallback fp st₀
    let gain : X → Nat := fun c => P.stepDraw c a_off
    let loss : X → Nat := fun c => P.stepDraw c a_go
    -- (1) Hold reserve saving vs unpaused gatedSteerStep:
    (holdPhaseDraw fp + (fp.lag - 1) * (fp.dFast - fp.dHold) = steerPhaseDraw fp ∧
     (probeChainDraw probes < (fp.lag - 1) * (fp.dFast - fp.dHold) →
       holdPhaseDraw fp + probeChainDraw probes < steerPhaseDraw fp)) ∧
    -- (2) Hold window runs probes, refines O₀ → O', and stays in Viability.Kernel:
    ((orb fp.lag).flow.mode = f3_2 ∧
     (orb fp.lag).obsPart = O' ∧
     (orb fp.lag).flow.res = res₀ - (holdPhaseDraw fp + probeChainDraw probes) ∧
     Refines xs O' O₀ ∧
     Viability.Kernel (holdInquiryProcess P xs acts ifaceDraw fallback fp)
       (fun st => fp.floor ≤ st.flow.res) st₀ ∧
     (∀ t : Nat, fp.floor ≤ (orb t).flow.res)) ∧
    -- (3) V_O mismatch debit avoidance & coarse gatedSteerStep breach in the rescue band:
    ((∀ y, y ∈ xs →
       ExtLe (fiberHeadroom xs acts P.stepDebit O' (O'.obs y))
             (fiberHeadroom xs acts P.stepDebit O₀ (O₀.obs y))) ∧
     (∀ (a' : Act) (v' : Nat), a' ∈ acts →
       (∀ z, z ∈ fiber xs O' (O'.obs x₀) → ExtLe (P.stepDebit z a') (.fin v')) →
       (∀ a, a ∈ acts → ∃ y, y ∈ fiber xs O₀ (O₀.obs x₀) ∧ ExtLt (.fin v') (P.stepDebit y a)) →
       (∃ y_sep, y_sep ∈ fiber xs O₀ (O₀.obs x₀) ∧
         O'.obs y_sep ≠ O'.obs x₀ ∧ ExtLt (.fin v') (P.stepDebit y_sep a')) ∧
       classCount xs O₀ < classCount xs O' ∧
       ExtLt (fiberHeadroom xs acts P.stepDebit O' (O'.obs x₀))
             (fiberHeadroom xs acts P.stepDebit O₀ (O₀.obs x₀))) ∧
     (res₀ < fp.floor + steerPhaseDraw fp →
       (gatedSteerOrbit fp res₀ fp.lag).res < fp.floor ∧
       ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
           (fun st => fp.floor ≤ st.res) (initFlowState fp res₀))) ∧
    -- (4) 観 (HeldForReading) value gain above fixed-act groove commitment:
    (HeldForReading.shortfall m gain loss
       (fun c => HeldForReading.leastThrough m gain loss O'.obs (O'.obs c)) ≤
     HeldForReading.shortfall m gain loss
       (fun c => HeldForReading.leastThrough m gain loss O₀.obs (O₀.obs c)) ∧
     ∀ forgone : Nat,
       (HeldForReading.shortfall m gain loss
          (fun c => HeldForReading.leastThrough m gain loss O'.obs (O'.obs c)) + forgone ≤
            HeldForReading.offExcess m gain loss ∧
        HeldForReading.shortfall m gain loss
          (fun c => HeldForReading.leastThrough m gain loss O'.obs (O'.obs c)) + forgone ≤
            HeldForReading.goExcess m gain loss) →
       ∃ s : Nat → Bool,
         m.committed (HeldForReading.shifted gain loss) .go + forgone ≤
           m.after (HeldForReading.shifted gain loss) (HeldForReading.byRule fun c => s (O'.obs c)) ∧
         m.committed (HeldForReading.shifted gain loss) .off + forgone ≤
           m.after (HeldForReading.shifted gain loss) (HeldForReading.byRule fun c => s (O'.obs c))) := by
  intro O' st₀ orb gain loss
  obtain ⟨mLag, hmLag⟩ := le_dest hLag
  have hLagEq : fp.lag = mLag + 2 := hmLag.trans (Nat.add_comm 2 mLag)
  have hLagSub : fp.lag - 1 = mLag + 1 := by rw [hLagEq]; rfl
  have hSaveEq : holdPhaseDraw fp + (fp.lag - 1) * (fp.dFast - fp.dHold) = steerPhaseDraw fp := by
    unfold holdPhaseDraw steerPhaseDraw
    have hD : fp.dHold + (fp.dFast - fp.dHold) = fp.dFast :=
      Naturals.add_sub_of_le (Nat.le_of_lt hHoldLt)
    have hMul : (fp.lag - 1) * fp.dHold + (fp.lag - 1) * (fp.dFast - fp.dHold) =
        (fp.lag - 1) * fp.dFast := by
      rw [← CoreHelpers.mul_add_nat, hD]
    have hLagSucc : fp.lag = (fp.lag - 1) + 1 := by rw [hLagSub, hLagEq]
    have hMulFast : fp.dFast + (fp.lag - 1) * fp.dFast = fp.lag * fp.dFast := by
      conv => rhs; rw [hLagSucc]
      rw [Nat.succ_mul, Nat.add_comm]
    rw [← Nat.add_assoc fp.dFast ((fp.lag - 1) * fp.dHold) fp.dGate,
        Nat.add_right_comm (fp.dFast + (fp.lag - 1) * fp.dHold) fp.dGate ((fp.lag - 1) * (fp.dFast - fp.dHold)),
        Nat.add_assoc fp.dFast ((fp.lag - 1) * fp.dHold) ((fp.lag - 1) * (fp.dFast - fp.dHold)),
        hMul, hMulFast]
  have hSaveLt : probeChainDraw probes < (fp.lag - 1) * (fp.dFast - fp.dHold) →
      holdPhaseDraw fp + probeChainDraw probes < steerPhaseDraw fp := by
    intro hLt
    rw [← hSaveEq]
    exact Nat.add_lt_add_left hLt (holdPhaseDraw fp)
  have hAtLag : (orb fp.lag).flow.mode = f3_2 ∧ (orb fp.lag).obsPart = O' ∧
      (orb fp.lag).flow.res = res₀ - (holdPhaseDraw fp + probeChainDraw probes) := by
    have hLen : probes.length ≤ mLag + 1 := hLagSub ▸ hWindow
    have hStep0 : holdInquiryStep P xs acts ifaceDraw fallback fp st₀ =
        ⟨⟨f3_1, mLag + 1, 1, res₀ - fp.dFast⟩, x₀, O₀, probes⟩ := by
      unfold holdInquiryStep
      dsimp only [st₀, initHoldInquiryState, initFlowState, Becoming.PacedStock.initThreePhaseState, f3_0]
      rw [hLagEq]
      rfl
    have hOrbLag : orb fp.lag =
        holdInquiryOrbit P xs acts ifaceDraw fallback fp
          ⟨⟨f3_1, mLag + 1, 1, res₀ - fp.dFast⟩, x₀, O₀, probes⟩ (mLag + 1) := by
      change holdInquiryOrbit P xs acts ifaceDraw fallback fp st₀ fp.lag = _
      rw [hLagEq, holdInquiryOrbit_shift, hStep0]
    have hHold := holdInquiry_holdPhase_at_lag P xs acts ifaceDraw fallback fp
      mLag 1 (res₀ - fp.dFast) x₀ O₀ probes hLen
    rw [hOrbLag]
    refine ⟨hHold.1, hHold.2.2.2.1, ?_⟩
    rw [hHold.2.2.2.2.2, sub_sub_eq]
    have hDrawEq : fp.dFast + ((mLag + 1) * fp.dHold + probeChainDraw probes + fp.dGate) =
        holdPhaseDraw fp + probeChainDraw probes := by
      unfold holdPhaseDraw
      rw [hLagSub,
          Nat.add_assoc ((mLag + 1) * fp.dHold) (probeChainDraw probes) fp.dGate,
          Nat.add_comm (probeChainDraw probes) fp.dGate,
          ← Nat.add_assoc ((mLag + 1) * fp.dHold) fp.dGate (probeChainDraw probes),
          ← Nat.add_assoc fp.dFast ((mLag + 1) * fp.dHold + fp.dGate) (probeChainDraw probes)]
    rw [hDrawEq]
  have hRef : Refines xs O' O₀ := refineByProbes_refines xs O₀ probes
  have hInitInv : holdInquiryInv xs O' fp st₀ := by
    refine ⟨hx₀, ?_, .inl ⟨rfl, hWindow, rfl⟩⟩
    unfold holdInquiryRequired
    dsimp only [st₀, initHoldInquiryState, initFlowState, Becoming.PacedStock.initThreePhaseState, f3_0]
    rw [hLagEq]
    have hHeadEq : holdPhaseDraw fp + probeChainDraw probes =
        fp.dFast + ((mLag + 1) * fp.dHold + probeChainDraw probes + fp.dGate) := by
      unfold holdPhaseDraw
      rw [hLagSub,
          Nat.add_assoc fp.dFast ((mLag + 1) * fp.dHold + fp.dGate) (probeChainDraw probes),
          Nat.add_assoc ((mLag + 1) * fp.dHold) fp.dGate (probeChainDraw probes),
          Nat.add_comm fp.dGate (probeChainDraw probes),
          ← Nat.add_assoc ((mLag + 1) * fp.dHold) (probeChainDraw probes) fp.dGate]
    show fp.floor + (fp.dFast + ((mLag + 1) * fp.dHold + probeChainDraw probes + fp.dGate)) ≤ res₀
    rw [← hHeadEq]
    exact hHeadroom
  have hCert := holdInquiryInv_certificate P xs acts hActs fallback ifaceDraw fp O' hSafeO'
  have hKern : Viability.Kernel (holdInquiryProcess P xs acts ifaceDraw fallback fp)
      (fun st => fp.floor ≤ st.flow.res) st₀ := hCert.kernel hInitInv
  have hOrbFloor : ∀ t : Nat, fp.floor ≤ (orb t).flow.res :=
    fun t => kernel_holdInquiryOrbit P xs acts ifaceDraw fallback fp
      (fun st => fp.floor ≤ st.flow.res) t st₀ hKern
  have hSteerCrash : res₀ < fp.floor + steerPhaseDraw fp →
      (gatedSteerOrbit fp res₀ fp.lag).res < fp.floor ∧
      ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
          (fun st => fp.floor ≤ st.res) (initFlowState fp res₀) := by
    intro hLt
    have hLag1 : 1 ≤ fp.lag := Nat.le_trans (by decide : 1 ≤ 2) hLag
    have hSteerIff := direct_flow_steering_viable_iff_headroom fp res₀ hFloor hLag1 hSafe
    have hNotK : ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
        (fun st => fp.floor ≤ st.res) (initFlowState fp res₀) :=
      fun hK => Nat.not_le_of_lt hLt (hSteerIff.1.mp hK)
    have hCrash : (gatedSteerOrbit fp res₀ fp.lag).res < fp.floor := by
      cases Nat.lt_or_ge (gatedSteerOrbit fp res₀ fp.lag).res fp.floor with
      | inl hL => exact hL
      | inr hGe =>
        have hAt : (gatedSteerOrbit fp res₀ fp.lag).res = res₀ - steerPhaseDraw fp := by
          dsimp only [gatedSteerOrbit, initFlowState, Becoming.PacedStock.initThreePhaseState,
            steerPhaseDraw, f3_0]
          rw [hLagEq]
          exact (flowOrbit_gatedSteer_at_lag fp (mLag + 1) 0 res₀).1
        rw [hAt] at hGe
        exact absurd (add_le_of_pos_le_sub hFloor hGe) (Nat.not_le_of_lt hLt)
    exact ⟨hCrash, hNotK⟩
  have hHeld := partition_leastThrough_optimal_and_monotone m gain loss O₀ O' (hModel ▸ hRef)
  let zs' := dedupNat (m.listed.map O'.obs)
  have hOnce' : List.Pairwise (fun a b => a ≠ b) zs' := distinct_to_pairwise_ne (distinct_dedupNat _)
  have hCov' : ∀ c, c ∈ m.listed → O'.obs c ∈ zs' :=
    fun c hc => mem_dedupNat_iff.mpr (ListTests.mem_map_of hc)
  have hStrictDrop :
      ∀ (a' : Act) (v' : Nat), a' ∈ acts →
        (∀ z, z ∈ fiber xs O' (O'.obs x₀) → ExtLe (P.stepDebit z a') (.fin v')) →
        (∀ a, a ∈ acts → ∃ y, y ∈ fiber xs O₀ (O₀.obs x₀) ∧ ExtLt (.fin v') (P.stepDebit y a)) →
        (∃ y_sep, y_sep ∈ fiber xs O₀ (O₀.obs x₀) ∧
          O'.obs y_sep ≠ O'.obs x₀ ∧ ExtLt (.fin v') (P.stepDebit y_sep a')) ∧
        classCount xs O₀ < classCount xs O' ∧
        ExtLt (fiberHeadroom xs acts P.stepDebit O' (O'.obs x₀))
              (fiberHeadroom xs acts P.stepDebit O₀ (O₀.obs x₀)) := by
    intro a' v' ha' hZ hAll
    obtain ⟨y_sep, hySepFib, hySepLt⟩ := hAll a' ha'
    obtain ⟨hySepXs, hySepO0⟩ := mem_fiber_iff.mp hySepFib
    have hObsNe : O'.obs y_sep ≠ O'.obs x₀ := by
      intro hEq
      have hySepFib' : y_sep ∈ fiber xs O' (O'.obs x₀) := mem_fiber_iff.mpr ⟨hySepXs, hEq⟩
      exact extLt_not_le hySepLt (hZ y_sep hySepFib')
    have hClassLt : classCount xs O₀ < classCount xs O' :=
      classCount_lt_of_refines_split hRef hySepXs hx₀ hySepO0 hObsNe
    have hMax' : ExtLe (foldExtMax (fiber xs O' (O'.obs x₀)) (fun z => P.stepDebit z a')) (.fin v') :=
      foldExtMax_le_of_all (extLe_fin_zero (.fin v')) hZ
    have hHead' : ExtLe (fiberHeadroom xs acts P.stepDebit O' (O'.obs x₀)) (.fin v') := by
      rw [fiberHeadroom_eq_foldExtMin]
      exact extLe_trans (foldExtMin_le_of_mem ha') hMax'
    have hHead0 : ExtLt (.fin v') (fiberHeadroom xs acts P.stepDebit O₀ (O₀.obs x₀)) := by
      rw [fiberHeadroom_eq_foldExtMin]
      refine extLt_foldExtMin_of_all hActs fun a ha => ?_
      obtain ⟨y, hyFib, hyLt⟩ := hAll a ha
      exact extLt_of_lt_le hyLt (le_foldExtMax_of_mem (f := fun w => P.stepDebit w a) hyFib)
    exact ⟨⟨y_sep, hySepFib, hObsNe, hySepLt⟩, hClassLt, extLt_of_le_lt hHead' hHead0⟩
  refine ⟨⟨hSaveEq, hSaveLt⟩, ⟨hAtLag.1, hAtLag.2.1, hAtLag.2.2, hRef, hKern, hOrbFloor⟩,
    ⟨fun y hy => fiberHeadroom_mono_of_refines xs acts P.stepDebit O₀ O' hRef y hy,
     hStrictDrop,
     hSteerCrash⟩,
    hHeld.2, fun forgone hForg =>
      (HeldForReading.through_threshold_iff m gain loss O'.obs hOnce' hCov' forgone).mpr hForg⟩

theorem inhibitory_hold_admissible_chain_strict_debit_drop {X Act : Type}
    (P : Plant X Act) (xs : List X) (acts : List Act)
    (ifaceDraw : Partition X → Nat) (floor resAvail : Nat)
    (O₀ : Partition X) (probes : List (Probe X)) (hNe : probes ≠ [])
    (hChain : AdmissibleProbeChain xs acts P.stepDebit ifaceDraw floor O₀ resAvail probes) :
    let O' := refineByProbes O₀ probes
    classCount xs O₀ < classCount xs O' ∧
    ExtLt (worstTotalBurden xs acts P.stepDebit ifaceDraw O')
          (worstTotalBurden xs acts P.stepDebit ifaceDraw O₀) :=
  admissibleProbeChain_properties xs acts P.stepDebit ifaceDraw floor probes O₀ resAvail hNe hChain

theorem inhibitory_hold_buys_reading_witness :
    let xs : List Bool := [false, true]
    let acts : List Bool := [false, true]
    let P : Plant Bool Bool :=
      ⟨fun w _ => w, fun w a => match CoreHelpers.boolEq w a with | true => 0 | false => 4,
       fun _ _ => 5, fun _ _ => false, 1⟩
    let ifaceDraw : Partition Bool → Nat :=
      fun O => if Nat.ble (classCount xs O) 1 then 0 else 1
    let fp : FlowParams := ⟨1, 3, 3, 1, 1, 1, 1⟩
    let O₀ : Partition Bool := ⟨fun _ => 0, 1⟩
    let probe : Probe Bool := ⟨fun w => match w with | true => 1 | false => 0, 1⟩
    let O' := refineByProbes O₀ [probe]
    let m : HeldForReading.Model Bool := ⟨xs, fun _ => 1⟩
    let gain : Bool → Nat := fun c => P.stepDraw c true
    let loss : Bool → Nat := fun c => P.stepDraw c false
    let forgone : Nat := (fp.lag - 1) * fp.dHold + probeChainDraw [probe]
    Viability.Kernel (holdInquiryProcess P xs acts ifaceDraw false fp)
      (fun st => fp.floor ≤ st.flow.res) (initHoldInquiryState fp false O₀ [probe] 8) ∧
    (gatedSteerOrbit fp 8 fp.lag).res < fp.floor ∧
    ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
        (fun st => fp.floor ≤ st.res) (initFlowState fp 8) ∧
    fiberHeadroom xs acts P.stepDebit O₀ (O₀.obs false) = .fin 4 ∧
    fiberHeadroom xs acts P.stepDebit O' (O'.obs false) = .fin 0 ∧
    (∃ s : Nat → Bool,
      m.committed (HeldForReading.shifted gain loss) .go + forgone ≤
        m.after (HeldForReading.shifted gain loss) (HeldForReading.byRule fun c => s (O'.obs c)) ∧
      m.committed (HeldForReading.shifted gain loss) .off + forgone ≤
        m.after (HeldForReading.shifted gain loss) (HeldForReading.byRule fun c => s (O'.obs c))) ∧
    ¬ (HeldForReading.shortfall m gain loss
        (fun c => HeldForReading.leastThrough m gain loss O₀.obs (O₀.obs c)) + forgone ≤
          HeldForReading.goExcess m gain loss) := by
  intro xs acts P ifaceDraw fp O₀ probe O' m gain loss forgone
  have hCoup := inhibitory_hold_buys_reading_and_avoids_debit P xs acts (by decide) false
    ifaceDraw fp O₀ [probe] false (.head _) 8 m rfl false true (.head _) (.tail _ (.head _))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun y hy => by
      rcases ListTests.mem_cons_iff.mp hy with rfl | h1
      · exact ⟨.head _, by decide⟩
      · rw [ListTests.mem_singleton_iff.mp h1]; exact ⟨.tail _ (.head _), by decide⟩)
    (by decide)
  have hCrash := hCoup.2.2.1.2.2 (by decide)
  have _hDrop := hCoup.2.2.1.2.1 false 0 (.head _)
    (fun z hz => by
      have hzObs := (mem_fiber_iff.mp hz).2
      cases z
      · exact extLe_refl (.fin 0)
      · exact absurd hzObs (by decide))
    (fun a ha => by
      rcases ListTests.mem_cons_iff.mp ha with rfl | ha1
      · exact ⟨true, mem_fiber_iff.mpr ⟨.tail _ (.head _), rfl⟩, by decide⟩
      · rw [ListTests.mem_singleton_iff.mp ha1]
        exact ⟨false, mem_fiber_iff.mpr ⟨.head _, rfl⟩, by decide⟩)
  have hGain := hCoup.2.2.2.2 forgone ⟨by decide, by decide⟩
  have hHeadO0 : fiberHeadroom xs acts P.stepDebit O₀ (O₀.obs false) = .fin 4 := rfl
  have hHeadO' : fiberHeadroom xs acts P.stepDebit O' (O'.obs false) = .fin 0 := by
    dsimp only [xs, acts, P, O', O₀, probe, refineByProbes, splitBy]
    rfl
  exact ⟨hCoup.2.1.2.2.2.2.1, hCrash.1, hCrash.2, hHeadO0, hHeadO', hGain, by decide⟩

/-! ## 3. Refining the Reading Partition (read as meta-cognition) & Evaluative Firewall -/

theorem metacognitive_diagonal_tower_breaches_cone
    {Idx : Type} (read : Idx → Nat → Bool) (rep : Nat → List Idx)
    (hCov : ∀ n k, k < n →
      ∃ idx, idx ∈ rep n ∧ ∀ x, read idx x = Diagonal.gap (fun b => !b) (Diagonal.unfolding k) x)
    (stepMetaDraw : Nat) (entryDraw : Idx → Nat)
    (hPos : 0 < stepMetaDraw) (hEntry : ∀ n idx, idx ∈ rep n → stepMetaDraw ≤ entryDraw idx)
    (floor R_max L : Nat) (stock : Nat → Nat → Bool) :
    ((∀ n, ¬ Diagonal.Says Eq (Diagonal.unfolding n)
        (Diagonal.gap (fun b => !b) (Diagonal.unfolding n))) ∧
      (∀ n k, ¬ ∀ g, Diagonal.Says Eq (Diagonal.unfolding (n + 1 + k)) g →
        Diagonal.Says Eq (Diagonal.unfolding n) g) ∧
      ¬ ∀ n, ∃ i, i < L ∧ ∀ x, stock i x = Diagonal.gap (fun b => !b) (Diagonal.unfolding n) x) ∧
    (∀ n, n ≤ (rep n).length) ∧
    (∀ n, n * stepMetaDraw ≤ total (rep n) entryDraw) ∧
    (∃ n : Nat, R_max < floor + total (rep n) entryDraw) ∧
    (classCount xs3 c1OCoarse < classCount xs3 c1OStar ∧
      classCount xs3 c1OStar < classCount xs3 c1OFine ∧
      Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
        (worstTotalBurden xs3 acts2 c1Debit c1Iface c1OStar) = .fin 3) := by
  have hDraw : ∀ n,
      n ≤ (rep n).length ∧
      n * stepMetaDraw ≤ (rep n).length * stepMetaDraw ∧
      n * stepMetaDraw ≤ total (rep n) entryDraw := fun n =>
    Becoming.PacedStock.diagonal_covering_draw_ge Diagonal.unfolding_unfolds Diagonal.flip_moves
      (fun _ _ e => e.symm) (fun _ _ _ e₁ e₂ => e₁.trans e₂)
      read (rep n) n stepMetaDraw entryDraw (hEntry n) (hCov n)
  have hExceed : R_max < floor + total (rep (R_max + 1)) entryDraw := by
    have h1 : R_max + 1 ≤ (R_max + 1) * stepMetaDraw :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one (R_max + 1)).symm)
        (Nat.mul_le_mul_left (R_max + 1) hPos)
    have h2 : R_max + 1 ≤ total (rep (R_max + 1)) entryDraw :=
      Nat.le_trans h1 (hDraw (R_max + 1)).2.2
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self R_max)
      (Nat.le_trans h2 (Nat.le_add_left _ floor))
  have hSweet := c1_coarse_viable_fine_sandwich
  exact ⟨Diagonal.unfolding_open L stock,
    fun n => (hDraw n).1,
    fun n => (hDraw n).2.2,
    ⟨R_max + 1, hExceed⟩,
    ⟨hSweet.2.2.1, hSweet.2.2.2.1, hSweet.2.2.2.2⟩⟩

theorem metacognitive_diagonal_tower_witness
    (stepMetaDraw floor R_max L : Nat) (hPos : 0 < stepMetaDraw) (stock : Nat → Nat → Bool) :
    (∀ n, n ≤ (Undecided.upto n).length) ∧
    (∀ n, n * stepMetaDraw ≤ total (Undecided.upto n) (fun _ => stepMetaDraw)) ∧
    (∃ n : Nat, R_max < floor + total (Undecided.upto n) (fun _ => stepMetaDraw)) :=
  let h := metacognitive_diagonal_tower_breaches_cone
    (fun k => Diagonal.gap (fun b => !b) (Diagonal.unfolding k))
    Undecided.upto (fun _ _ hk => ⟨_, Undecided.mem_upto hk, fun _ => rfl⟩)
    stepMetaDraw (fun _ => stepMetaDraw) hPos (fun _ _ _ => Nat.le_refl _)
    floor R_max L stock
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem self_sealing_metacog_worsens_burden_and_opens_nothing {X Act Z B S : Type}
    (xs : List X) (acts : List Act)
    (stepDebit : X → Act → Becoming.EndogenousHeadroomDP.ExtNat)
    (ifaceDraw : Partition X → Nat) (metaOverhead : Nat)
    (O_obj O_meta : Partition X) (hRedundant : Refines xs O_obj O_meta)
    {x : X} (hx : x ∈ xs)
    (P : Generative.Process Z B) (reading : Z → S → Nat)
    (acceptable : S → Act → Prop) (executable : Z → Act → Prop)
    {z z' : Z} (forget : Nat → Nat)
    (hCoarser : ∀ s, forget (reading z s) = reading z' s)
    (hNoExecGain : ∀ a, executable z' a → executable z a) :
    fiberHeadroom xs acts stepDebit (prodOnt O_obj O_meta) ((prodOnt O_obj O_meta).obs x) =
      fiberHeadroom xs acts stepDebit O_obj (O_obj.obs x) ∧
    (∀ v₁ : Nat, fiberHeadroom xs acts stepDebit O_obj (O_obj.obs x) = .fin v₁ →
      0 < metaOverhead →
      ExtLt (totalBurden xs acts stepDebit ifaceDraw O_obj (O_obj.obs x))
            (totalBurden xs acts stepDebit (fun _ => ifaceDraw O_obj + metaOverhead)
              (prodOnt O_obj O_meta) ((prodOnt O_obj O_meta).obs x))) ∧
    ¬ OpenedCorrection.OpensAlong P reading acceptable executable z z' := by
  have hRed := redundant_witness_worsens_burden xs acts stepDebit ifaceDraw metaOverhead
    O_obj O_meta hRedundant x hx
  exact ⟨hRed.1, hRed.2.2, OpenedCorrection.coarser_opens_nothing forget hCoarser hNoExecGain⟩

def cogXs : List Bool := [false, true]
def cogActs : List Bool := [false, true]

def cogTensionPlant : Plant Bool Bool where
  next w _ := w
  stepDraw w a := if CoreHelpers.boolEq w a then 0 else 3
  renewal _ _ := 1
  infeasible _ _ := false
  floor := 1

def cogO₀ : Partition Bool := ⟨fun _ => 0, 1⟩
def cogProbe : Probe Bool := ⟨fun w => if w then 1 else 0, 1⟩
def cogOFine : Partition Bool := splitBy cogO₀ cogProbe

def cogIface (O : Partition Bool) : Nat :=
  if Nat.ble (classCount cogXs O) 1 then 0 else 1

def cogReading (st : ClosedState Bool) (s : Bool) : Nat := st.O.obs s
def cogAcceptable (s a : Bool) : Prop := s = a
def cogExecutable (st : ClosedState Bool) (_ : Bool) : Prop := cogTensionPlant.floor ≤ st.res

def cogInv (st : ClosedState Bool) : Prop :=
  (st.O = cogO₀ ∧ 4 ≤ st.res ∧ st.hist = [⟨0, st.res, none⟩]) ∨
  (st.O = cogOFine ∧ 3 ≤ st.res ∧
    ∃ tail, st.hist = ⟨cogOFine.obs st.x, st.res, none⟩ :: tail)

theorem cog_probe_some_at_0 (r : Nat) (hr : 3 ≤ r) :
    selectProbe cogXs cogActs cogTensionPlant.stepDebit cogIface cogTensionPlant.floor
      cogO₀ [cogProbe] [⟨0, r, none⟩] = some (0, cogProbe) := by
  have hBle : Nat.ble 3 r = true := (CoreHelpers.natBle_true_iff 3 r).mpr hr
  change (if true && true && Nat.ble 3 r then some (0, cogProbe) else none) = some (0, cogProbe)
  rw [hBle]
  rfl

theorem cog_probe_none_at_fine (w : Bool) (r : Nat) (tail : ReceiptHistory) :
    selectProbe cogXs cogActs cogTensionPlant.stepDebit cogIface cogTensionPlant.floor
      cogOFine [cogProbe] (⟨cogOFine.obs w, r, none⟩ :: tail) = none := by
  cases w <;> rfl

theorem cogInv_inductive :
    InductiveRenewSafe cogTensionPlant cogXs cogActs cogIface [cogProbe] false cogInv := by
  have hSplit : splitBy cogO₀ cogProbe = cogOFine := rfl
  have hCodeF : pairCode 0 (cogProbe.read false) = cogOFine.obs false := rfl
  have hCodeT : pairCode 0 (cogProbe.read true) = cogOFine.obs true := rfl
  have hActF : selectAction cogXs cogActs cogTensionPlant.stepDebit
      cogOFine (cogOFine.obs false) false = false := rfl
  have hActT : selectAction cogXs cogActs cogTensionPlant.stepDebit
      cogOFine (cogOFine.obs true) false = true := rfl
  have hIfaceFine : cogIface cogOFine = 1 := rfl
  refine ⟨fun st hInv => ?_, fun st hInv => ?_, fun st hInv => ?_⟩
  · rcases hInv with ⟨hO, hRes, hH⟩ | ⟨hO, hRes, tail, hH⟩
    · unfold SafeConfigSet
      rw [hO, hH]
      cases st.x
      · exact ⟨.head _, rfl, rfl, (CoreHelpers.natBle_true_iff 4 st.res).mpr hRes⟩
      · exact ⟨.tail _ (.head _), rfl, rfl, (CoreHelpers.natBle_true_iff 4 st.res).mpr hRes⟩
    · unfold SafeConfigSet
      rw [hO, hH]
      cases st.x
      · exact ⟨.head _, rfl, rfl,
          (CoreHelpers.natBle_true_iff 2 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
      · exact ⟨.tail _ (.head _), rfl, rfl,
          (CoreHelpers.natBle_true_iff 2 st.res).mpr (Nat.le_trans (by decide) hRes)⟩
  · rcases st with ⟨x, res, O, hist, splits⟩
    rcases hInv with ⟨hO, hRes, hH⟩ | ⟨hO, hRes, tail, hH⟩
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := cog_probe_some_at_0 res (Nat.le_trans (by decide : 3 ≤ 4) hRes)
      rw [hSel]
      dsimp only [latestObsClass, probeDebitOf]
      cases x
      · rw [hSplit, hCodeF, hActF, hIfaceFine]
        exact ⟨rfl, Nat.le_trans (by decide : 3 ≤ 4) hRes⟩
      · rw [hSplit, hCodeT, hActT, hIfaceFine]
        exact ⟨rfl, Nat.le_trans (by decide : 3 ≤ 4) hRes⟩
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := cog_probe_none_at_fine x res tail
      rw [hSel]
      dsimp only [latestObsClass, probeDebitOf]
      cases x
      · rw [hActF, hIfaceFine]
        exact ⟨rfl, Nat.le_trans (by decide : 2 ≤ 3) hRes⟩
      · rw [hActT, hIfaceFine]
        exact ⟨rfl, Nat.le_trans (by decide : 2 ≤ 3) hRes⟩
  · rcases st with ⟨x, res, O, hist, splits⟩
    rcases hInv with ⟨hO, hRes, hH⟩ | ⟨hO, hRes, tail, hH⟩
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := cog_probe_some_at_0 res (Nat.le_trans (by decide : 3 ≤ 4) hRes)
      unfold closedLoopStep
      dsimp only
      rw [hSel]
      dsimp only [latestObsClass]
      cases x
      · rw [hSplit, hCodeF, hActF, hIfaceFine]
        refine .inr ⟨rfl, ?_, _, rfl⟩
        change 3 ≤ (res - (1 + 0 + 1)) + 1
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 1
      · rw [hSplit, hCodeT, hActT, hIfaceFine]
        refine .inr ⟨rfl, ?_, _, rfl⟩
        change 3 ≤ (res - (1 + 0 + 1)) + 1
        exact Nat.add_le_add_right (Naturals.le_sub_of_add_le hRes) 1
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := cog_probe_none_at_fine x res tail
      unfold closedLoopStep
      dsimp only
      rw [hSel]
      dsimp only [latestObsClass]
      cases x
      · rw [hActF, hIfaceFine]
        refine .inr ⟨rfl, ?_, _, rfl⟩
        change 3 ≤ (res - (0 + 1)) + 1
        exact Nat.add_le_add_right
          (Naturals.le_sub_of_add_le (Nat.add_comm 2 1 ▸ hRes)) 1
      · rw [hActT, hIfaceFine]
        refine .inr ⟨rfl, ?_, _, rfl⟩
        change 3 ≤ (res - (0 + 1)) + 1
        exact Nat.add_le_add_right
          (Naturals.le_sub_of_add_le (Nat.add_comm 2 1 ▸ hRes)) 1

theorem flow_tension_metacog_births_concept_and_opens_correction :
    let st₀ := initClosedState cogO₀ false 5
    let st₁ := closedLoopStep cogTensionPlant cogXs cogActs cogIface [cogProbe] false st₀
    (∃ p ∈ [cogProbe],
      CandidateSplitProposal cogO₀ p false true ∧
      classCount cogXs cogO₀ < classCount cogXs (splitBy cogO₀ p)) ∧
    OpenedCorrection.OpensAlong
      (closedLoopProcess cogTensionPlant cogXs cogActs cogIface [cogProbe] false)
      cogReading cogAcceptable cogExecutable st₀ st₁ ∧
    (∀ w₀ : Bool,
      Viability.Kernel
        (closedLoopProcess cogTensionPlant cogXs cogActs cogIface [cogProbe] false)
        (fun st => cogTensionPlant.floor ≤ st.res)
        (initClosedState cogO₀ w₀ 5)) := by
  intro st₀ st₁
  have hResidualSplit := empirical_residual_triggers_split_proposal
    cogTensionPlant cogXs cogActs cogIface [cogProbe] false cogO₀ 0 2
    (x₁ := false) (x₂ := true)
    (mem_fiber_iff.mpr ⟨.head _, rfl⟩)
    (mem_fiber_iff.mpr ⟨.tail _ (.head _), rfl⟩)
    (by decide)
    (fun y₁ _ y₂ _ hNe => ⟨cogProbe, .head _, by
      cases y₁ <;> cases y₂
      · exact absurd rfl hNe
      · decide
      · decide
      · exact absurd rfl hNe⟩)
  have hProposal : ∃ p ∈ [cogProbe],
      CandidateSplitProposal cogO₀ p false true ∧
      classCount cogXs cogO₀ < classCount cogXs (splitBy cogO₀ p) :=
    hResidualSplit.2
  have hAdm : RefineAdmissible (compatible cogXs cogO₀ (initClosedState cogO₀ false 5).hist)
      cogActs cogTensionPlant.stepDebit cogIface cogTensionPlant.floor cogO₀ 5 cogProbe :=
    (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mp rfl
  have hOpen := universal_tension_split_opens_correction cogTensionPlant cogXs cogActs cogIface
    cogO₀ [cogProbe] false false 5 cogProbe cogAcceptable (.head _) (by decide) (.head [])
    hAdm (fun q hq _ => ListTests.mem_singleton_iff.mp hq)
    ⟨false, true, rfl, fun a ⟨h1, h2⟩ => by
      dsimp only [cogAcceptable] at h1 h2
      exact Bool.noConfusion (h1.trans h2.symm)⟩
    ⟨fun o => Nat.beq o 2, fun s => by cases s <;> rfl⟩
  refine ⟨hProposal, hOpen.2.2.2, fun w₀ => ?_⟩
  have hInit : cogInv (initClosedState cogO₀ w₀ 5) := by
    cases w₀ <;> exact .inl ⟨rfl, by decide, rfl⟩
  exact (headroom_gated_refinement_bound_and_kernel cogTensionPlant cogXs cogActs cogIface
    [cogProbe] cogO₀ w₀ 5 false cogInv cogInv_inductive hInit).2.2

def witnessFlowParams : FlowParams := ⟨1, 3, 3, 1, 1, 1, 1⟩

def HoldKeepsFloorSteerFalls (fp : FlowParams) (res₀ : Nat) : Prop :=
  0 < fp.floor ∧
  2 ≤ fp.lag ∧
  fp.dHold < fp.dFast ∧
  fp.dSafe ≤ fp.renewSafe ∧
  Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
    (fun st => fp.floor ≤ st.res) (initFlowState fp res₀) ∧
  ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
      (fun st => fp.floor ≤ st.res) (initFlowState fp res₀)

theorem holdKeepsFloorSteerFalls_witness :
    HoldKeepsFloorSteerFalls witnessFlowParams 7 := by
  have hMain := inhibitory_hold_strictly_widens_steerable_headroom
    witnessFlowParams 7 (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide, by decide, by decide, by decide, hMain.2.2.1, hMain.2.2.2.2.2⟩

theorem reserveCoupledReading_evaluative_firewall {F Pos : Type}
    (p : Pos) (f : F) (region : Pos → F → Prop) (outside : ∃ p' f', ¬ region p' f')
    (T N K : Nat) :
    (HoldKeepsFloorSteerFalls witnessFlowParams 7 ∧
      Rival (Pos := Pos) (F := F) (bounded region) ∧
      ¬ Unrestricted (Pos := Pos) (F := F) (bounded region)) ∧
    ¬ (∀ (pr : FlowParams × Nat),
        HoldKeepsFloorSteerFalls pr.1 pr.2 → ∀ sig : Pos → Nat → F → Prop, Unrestricted sig) ∧
    ¬ (∀ (pr : FlowParams × Nat) (w : Pos → Nat → F → Nat),
        HoldKeepsFloorSteerFalls pr.1 pr.2 →
        EvaluativeIndependence.PositiveWeight w →
        EvaluativeIndependence.NonWindowMyopic w T N K) ∧
    ¬ (∀ (pr : FlowParams × Nat)
         (ord : EvaluativeIndependence.TwoPartyProfile → EvaluativeIndependence.TwoPartyProfile → Prop),
        HoldKeepsFloorSteerFalls pr.1 pr.2 →
        EvaluativeIndependence.StrictOrder ord →
        EvaluativeIndependence.StrictParetoMonotone ord →
        ∀ a b, EvaluativeIndependence.BothSupported b → ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
    (¬ (∀ (pr : FlowParams × Nat)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        HoldKeepsFloorSteerFalls pr.1 pr.2 →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
     ¬ (∀ (pr : FlowParams × Nat)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        HoldKeepsFloorSteerFalls pr.1 pr.2 →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) := by
  have hInh : HoldKeepsFloorSteerFalls (witnessFlowParams, 7).1 (witnessFlowParams, 7).2 :=
    holdKeepsFloorSteerFalls_witness
  exact ⟨Becoming.dynamicsLaw_admits_rival (law := fun pr : FlowParams × Nat => HoldKeepsFloorSteerFalls pr.1 pr.2) hInh outside,
    Becoming.dynamicsLaw_cannot_entail_unrestricted (law := fun pr : FlowParams × Nat => HoldKeepsFloorSteerFalls pr.1 pr.2) hInh p f,
    EvaluativeIndependence.nonWindowMyopic_not_entails (law := fun pr : FlowParams × Nat => HoldKeepsFloorSteerFalls pr.1 pr.2) hInh T N K,
    (EvaluativeIndependence.bothSupported_preference_not_entails (law := fun pr : FlowParams × Nat => HoldKeepsFloorSteerFalls pr.1 pr.2) hInh).2,
    EvaluativeIndependence.risk_attitude_not_entails_both (law := fun pr : FlowParams × Nat => HoldKeepsFloorSteerFalls pr.1 pr.2) hInh⟩

/-! ## 4. Frontier 1 — Precision-Calibrated Inhibitory Hold (`止`) Under Pre-Hazard False Alarms -/

theorem nat_pred_le : ∀ n : Nat, Nat.pred n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_succ n

theorem nat_pred_mono : ∀ {a b : Nat}, a ≤ b → Nat.pred a ≤ Nat.pred b
  | _, _, .refl => Nat.le_refl _
  | _, b + 1, .step h => Nat.le_trans (nat_pred_mono h) (nat_pred_le b)

theorem nat_sub_le (a : Nat) : ∀ b : Nat, a - b ≤ a
  | 0 => Nat.le_refl a
  | b + 1 => Nat.le_trans (nat_pred_le (a - b)) (nat_sub_le a b)

theorem nat_sub_mono_left {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a - k ≤ b - k
  | 0 => h
  | k + 1 => nat_pred_mono (nat_sub_mono_left h k)

theorem add_sub_self_right (a d : Nat) : (a + d) - d = a :=
  Nat.add_comm a d ▸ Naturals.add_sub_cancel_left d a

def alarmCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + alarmCount bs

def preHoldReserve (fp : FlowParams) (res : Nat) : List Bool → Nat
  | [] => res
  | b :: bs =>
    let nextRes := if b then res - fp.dHold else (res + fp.renewSafe) - fp.dSafe
    preHoldReserve fp nextRes bs

theorem preHoldReserve_balanced_eq (fp : FlowParams) (hBal : fp.renewSafe = fp.dSafe) :
    ∀ (alarms : List Bool) (res : Nat),
      preHoldReserve fp res alarms = res - alarmCount alarms * fp.dHold
  | [], res => by
    unfold preHoldReserve alarmCount
    rw [Nat.zero_mul, Nat.sub_zero]
  | false :: bs, res => by
    show preHoldReserve fp ((res + fp.renewSafe) - fp.dSafe) bs =
      res - (0 + alarmCount bs) * fp.dHold
    rw [hBal, add_sub_self_right res fp.dSafe, Nat.zero_add]
    exact preHoldReserve_balanced_eq fp hBal bs res
  | true :: bs, res => by
    show preHoldReserve fp (res - fp.dHold) bs =
      res - (1 + alarmCount bs) * fp.dHold
    rw [preHoldReserve_balanced_eq fp hBal bs (res - fp.dHold), sub_sub_eq]
    have hMul : fp.dHold + alarmCount bs * fp.dHold = (1 + alarmCount bs) * fp.dHold := by
      rw [Nat.add_comm 1 (alarmCount bs), Nat.succ_mul, Nat.add_comm]
    rw [hMul]

theorem chronic_false_alarms_exhaust_rescue_headroom
    (fp : FlowParams) (res₀ : Nat) (alarms : List Bool)
    (hFloor : 0 < fp.floor) (hLag : 2 ≤ fp.lag)
    (hHoldLt : fp.dHold < fp.dFast) (hBal : fp.renewSafe = fp.dSafe) :
    let holdDraw := fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)
    (Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
      (fun st => fp.floor ≤ st.res) (initFlowState fp (preHoldReserve fp res₀ alarms)) ↔
      fp.floor + (alarmCount alarms * fp.dHold + holdDraw) ≤ res₀) ∧
    (res₀ < fp.floor + (alarmCount alarms * fp.dHold + holdDraw) →
      ¬ Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
          (fun st => fp.floor ≤ st.res) (initFlowState fp (preHoldReserve fp res₀ alarms))) ∧
    (let cf2Alarms := [true, false, true, false, true, false]
     Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
       (fun st => witnessFlowParams.floor ≤ st.res) (initFlowState witnessFlowParams 8) ∧
     ¬ Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
         (fun st => witnessFlowParams.floor ≤ st.res)
         (initFlowState witnessFlowParams (preHoldReserve witnessFlowParams 8 cf2Alarms))) := by
  intro holdDraw
  have hSafe : fp.dSafe ≤ fp.renewSafe := Nat.le_of_eq hBal.symm
  have hBase := (inhibitory_hold_strictly_widens_steerable_headroom fp
    (preHoldReserve fp res₀ alarms) hFloor hLag hHoldLt hSafe).1.1
  have hPreEq := preHoldReserve_balanced_eq fp hBal alarms res₀
  have hPos : 0 < fp.floor + holdDraw := Nat.lt_of_lt_of_le hFloor (Nat.le_add_right _ _)
  have hArith : fp.floor + holdDraw ≤ res₀ - alarmCount alarms * fp.dHold ↔
      fp.floor + (alarmCount alarms * fp.dHold + holdDraw) ≤ res₀ := by
    refine ⟨fun hLe => ?_, fun hLe => ?_⟩
    · have h1 := add_le_of_pos_le_sub hPos hLe
      rw [Nat.add_assoc fp.floor holdDraw (alarmCount alarms * fp.dHold),
          Nat.add_comm holdDraw (alarmCount alarms * fp.dHold)] at h1
      exact h1
    · have h1 : alarmCount alarms * fp.dHold + (fp.floor + holdDraw) ≤ res₀ := by
        rw [← Nat.add_assoc fp.floor (alarmCount alarms * fp.dHold) holdDraw,
            Nat.add_comm fp.floor (alarmCount alarms * fp.dHold),
            Nat.add_assoc] at hLe
        exact hLe
      exact Naturals.le_sub_of_add_le (Nat.add_comm (fp.floor + holdDraw) _ ▸ h1)
  have hMainIff : Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
      (fun st => fp.floor ≤ st.res) (initFlowState fp (preHoldReserve fp res₀ alarms)) ↔
      fp.floor + (alarmCount alarms * fp.dHold + holdDraw) ≤ res₀ := by
    refine hBase.trans ?_
    rw [hPreEq]
    exact hArith
  refine ⟨hMainIff, fun hLt hK => Nat.not_le_of_lt hLt (hMainIff.mp hK), ?_⟩
  have hClean8 := ((inhibitory_hold_strictly_widens_steerable_headroom witnessFlowParams 8
    (by decide) (by decide) (by decide) (by decide)).1.1).mpr (by decide)
  have hCrash8 : ¬ Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
      (fun st => witnessFlowParams.floor ≤ st.res)
      (initFlowState witnessFlowParams
        (preHoldReserve witnessFlowParams 8 [true, false, true, false, true, false])) := by
    intro hK
    have hPreW := ((inhibitory_hold_strictly_widens_steerable_headroom witnessFlowParams
      (preHoldReserve witnessFlowParams 8 [true, false, true, false, true, false])
      (by decide) (by decide) (by decide) (by decide)).1.1).mp hK
    exact absurd hPreW (by decide)
  exact ⟨hClean8, hCrash8⟩

def cappedPreHoldReserve (fp : FlowParams) (cap res : Nat) : List Bool → Nat
  | [] => res
  | b :: bs =>
    match b with
    | false => cappedPreHoldReserve fp cap ((res + fp.renewSafe) - fp.dSafe) bs
    | true =>
      match cap with
      | 0 => cappedPreHoldReserve fp 0 ((res + fp.renewSafe) - fp.dSafe) bs
      | c + 1 => cappedPreHoldReserve fp c (res - fp.dHold) bs

theorem cappedPreHoldReserve_ge (fp : FlowParams) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    ∀ (alarms : List Bool) (cap res : Nat),
      res - cap * fp.dHold ≤ cappedPreHoldReserve fp cap res alarms
  | [], cap, res => nat_sub_le res (cap * fp.dHold)
  | false :: bs, cap, res => by
    unfold cappedPreHoldReserve
    have hGrow : res ≤ (res + fp.renewSafe) - fp.dSafe :=
      Naturals.le_sub_of_add_le (Nat.add_comm res fp.dSafe ▸ Nat.add_le_add (Nat.le_refl res) hSafe)
    exact Nat.le_trans (nat_sub_mono_left hGrow (cap * fp.dHold))
      (cappedPreHoldReserve_ge fp hSafe bs cap ((res + fp.renewSafe) - fp.dSafe))
  | true :: bs, 0, res => by
    unfold cappedPreHoldReserve
    have hGrow : res ≤ (res + fp.renewSafe) - fp.dSafe :=
      Naturals.le_sub_of_add_le (Nat.add_comm res fp.dSafe ▸ Nat.add_le_add (Nat.le_refl res) hSafe)
    exact Nat.le_trans (nat_sub_mono_left hGrow (0 * fp.dHold))
      (cappedPreHoldReserve_ge fp hSafe bs 0 ((res + fp.renewSafe) - fp.dSafe))
  | true :: bs, c + 1, res => by
    unfold cappedPreHoldReserve
    have hih := cappedPreHoldReserve_ge fp hSafe bs c (res - fp.dHold)
    rw [sub_sub_eq] at hih
    have hEq : fp.dHold + c * fp.dHold = (c + 1) * fp.dHold := by
      rw [Nat.succ_mul, Nat.add_comm]
    rwa [hEq] at hih

def isolatedAlarms : Bool → List Bool → Bool
  | _, [] => true
  | prev, b :: bs => (!(prev && b)) && isolatedAlarms b bs

def confirmPreHoldReserve (fp : FlowParams) (prev : Bool) (res : Nat) : List Bool → Nat
  | [] => res
  | b :: bs =>
    let nextRes := if prev && b then res - fp.dHold else (res + fp.renewSafe) - fp.dSafe
    confirmPreHoldReserve fp b nextRes bs

theorem confirmPreHoldReserve_isolated_ge (fp : FlowParams) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    ∀ (alarms : List Bool) (prev : Bool) (res : Nat),
      isolatedAlarms prev alarms = true →
      res ≤ confirmPreHoldReserve fp prev res alarms
  | [], _, res, _ => Nat.le_refl res
  | b :: bs, prev, res, hIso => by
    unfold isolatedAlarms at hIso
    obtain ⟨hNotBoth, hRest⟩ := ListTests.and_true_iff.mp hIso
    have hFalse : (prev && b) = false := ListTests.not_true_iff.mp hNotBoth
    unfold confirmPreHoldReserve
    dsimp only
    rw [hFalse, if_neg (fun ht => Bool.noConfusion ht)]
    have hGrow : res ≤ (res + fp.renewSafe) - fp.dSafe :=
      Naturals.le_sub_of_add_le (Nat.add_comm res fp.dSafe ▸ Nat.add_le_add (Nat.le_refl res) hSafe)
    exact Nat.le_trans hGrow
      (confirmPreHoldReserve_isolated_ge fp hSafe bs b ((res + fp.renewSafe) - fp.dSafe) hRest)

theorem calibrated_hold_cap_and_two_tick_confirm_rescue
    (fp : FlowParams) (cap res₀ : Nat)
    (hFloor : 0 < fp.floor) (hLag : 2 ≤ fp.lag)
    (hHoldLt : fp.dHold < fp.dFast) (hSafe : fp.dSafe ≤ fp.renewSafe)
    (hCapHead : fp.floor + (cap * fp.dHold + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate))) ≤ res₀) :
    (∀ alarms : List Bool,
      Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
        (fun st => fp.floor ≤ st.res)
        (initFlowState fp (cappedPreHoldReserve fp cap res₀ alarms))) ∧
    (∀ (alarms : List Bool) (prev : Bool) (r₀ : Nat),
      isolatedAlarms prev alarms = true →
      fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)) ≤ r₀ →
      Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
        (fun st => fp.floor ≤ st.res)
        (initFlowState fp (confirmPreHoldReserve fp prev r₀ alarms))) ∧
    (let cf2Alarms := [true, false, true, false, true, false]
     Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
       (fun st => witnessFlowParams.floor ≤ st.res)
       (initFlowState witnessFlowParams (cappedPreHoldReserve witnessFlowParams 1 8 cf2Alarms)) ∧
     Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
       (fun st => witnessFlowParams.floor ≤ st.res)
       (initFlowState witnessFlowParams (confirmPreHoldReserve witnessFlowParams false 7 cf2Alarms))) := by
  let holdDraw := fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)
  have hSubHead : fp.floor + holdDraw ≤ res₀ - cap * fp.dHold := by
    have h1 : cap * fp.dHold + (fp.floor + holdDraw) ≤ res₀ := by
      change fp.floor + (cap * fp.dHold + holdDraw) ≤ res₀ at hCapHead
      rw [← Nat.add_assoc fp.floor (cap * fp.dHold) holdDraw,
          Nat.add_comm fp.floor (cap * fp.dHold), Nat.add_assoc] at hCapHead
      exact hCapHead
    exact Naturals.le_sub_of_add_le (Nat.add_comm (fp.floor + holdDraw) _ ▸ h1)
  refine ⟨fun alarms => ?_, fun alarms prev r₀ hIso hHead => ?_, ?_⟩
  · have hGe := Nat.le_trans hSubHead (cappedPreHoldReserve_ge fp hSafe alarms cap res₀)
    exact ((inhibitory_hold_strictly_widens_steerable_headroom fp
      (cappedPreHoldReserve fp cap res₀ alarms) hFloor hLag hHoldLt hSafe).1.1).mpr hGe
  · have hGe := Nat.le_trans hHead (confirmPreHoldReserve_isolated_ge fp hSafe alarms prev r₀ hIso)
    exact ((inhibitory_hold_strictly_widens_steerable_headroom fp
      (confirmPreHoldReserve fp prev r₀ alarms) hFloor hLag hHoldLt hSafe).1.1).mpr hGe
  · have hCap8 := ((inhibitory_hold_strictly_widens_steerable_headroom witnessFlowParams
      (cappedPreHoldReserve witnessFlowParams 1 8 [true, false, true, false, true, false])
      (by decide) (by decide) (by decide) (by decide)).1.1).mpr (by decide)
    have hConf7 := ((inhibitory_hold_strictly_widens_steerable_headroom witnessFlowParams
      (confirmPreHoldReserve witnessFlowParams false 7 [true, false, true, false, true, false])
      (by decide) (by decide) (by decide) (by decide)).1.1).mpr (by decide)
    exact ⟨hCap8, hConf7⟩

/-! ## 5. Frontier 2 — Endogenous Interoceptive Salience vs. Panic Cascade -/

theorem interoceptive_salience_preempts_silent_breach
    (routineWin urgentWin warnMargin floor level₀ routineGap lag drift : Nat)
    (hFloor : 0 < floor)
    (hWarn : level₀ ≤ floor + warnMargin)
    (hRoutineMiss : level₀ < floor + (routineGap + lag) * drift)
    (hUrgentMargin : floor + (urgentWin + lag) * drift ≤ level₀) :
    interoceptiveSalience warnMargin floor level₀ = true ∧
    effectiveAttnWindow routineWin urgentWin warnMargin floor level₀ = urgentWin ∧
    level₀ - (routineGap + lag) * drift < floor ∧
    (∀ j : Nat, j ≤ effectiveAttnWindow routineWin urgentWin warnMargin floor level₀ →
      floor ≤ level₀ - (j + lag) * drift) := by
  have hSal : interoceptiveSalience warnMargin floor level₀ = true :=
    (CoreHelpers.natBle_true_iff _ _).mpr hWarn
  have hEff : effectiveAttnWindow routineWin urgentWin warnMargin floor level₀ = urgentWin := by
    unfold effectiveAttnWindow
    rw [hSal, if_pos rfl]
  have hBreach : level₀ - (routineGap + lag) * drift < floor := by
    cases Nat.lt_or_ge (level₀ - (routineGap + lag) * drift) floor with
    | inl hLt => exact hLt
    | inr hGe => exact absurd (add_le_of_pos_le_sub hFloor hGe) (Nat.not_le_of_lt hRoutineMiss)
  refine ⟨hSal, hEff, hBreach, fun j hj => ?_⟩
  rw [hEff] at hj
  have hMul : (j + lag) * drift ≤ (urgentWin + lag) * drift :=
    Nat.mul_le_mul_right drift (Nat.add_le_add_right hj lag)
  have hSum : floor + (j + lag) * drift ≤ level₀ :=
    Nat.le_trans (Nat.add_le_add_left hMul floor) hUrgentMargin
  exact Naturals.le_sub_of_add_le (Nat.add_comm floor _ ▸ hSum)

theorem unbounded_salience_panic_vs_graded_triage (M : Nat) (hLarge : 7 ≤ M) :
    ((3 * M + 2 * M + 6 < 6 * M) ∧
      ∀ s : Nat → Fin 3,
        ¬ (ReadingSchedule.Within s f3_0 (effectiveAttnWindow 8 2 10 2 5) ∧
           ReadingSchedule.Within s f3_1 (effectiveAttnWindow 8 3 10 2 6) ∧
           ReadingSchedule.Within s f3_2 (effectiveAttnWindow 16 M 10 2 9))) ∧
    (let streamOf : Fin 3 → ThoughtStream := fun c =>
       match c.val with
       | 0 => ⟨1, 1, 5, effectiveAttnWindow 8 4 3 2 5⟩
       | 1 => ⟨1, 1, 9, effectiveAttnWindow 8 3 3 2 6⟩
       | _ => ⟨1, 1, 9, effectiveAttnWindow 8 M 3 2 9⟩
     Viability.Kernel
       (SharedPoolProcess
         (innerMetabolicStep 4 (total xs3 (fun c => (streamOf c).metabolicDraw))))
       (fun r => 6 ≤ r ∧ 2 ≤ r) 6 ∧
     ∃ s : Nat → Option (Fin 3),
       (∀ c, c ∈ xs3 → ReadingSchedule.Within s (some c) (streamOf c).attnWindow) ∧
       (∀ c, c ∈ xs3 →
         ReadingSchedule.Keeps s some c 1 (streamOf c).driftPerStep (streamOf c).errorMargin)) := by
  have hPanic0 : effectiveAttnWindow 8 2 10 2 5 = 2 := rfl
  have hPanic1 : effectiveAttnWindow 8 3 10 2 6 = 3 := rfl
  have hPanic2 : effectiveAttnWindow 16 M 10 2 9 = M := rfl
  refine ⟨⟨(ReadingSchedule.two_three_room hLarge).2.2.2, fun s => ?_⟩, ?_⟩
  · rw [hPanic0, hPanic1, hPanic2]
    exact ReadingSchedule.no_two_three (s := s) (x := f3_0) (y := f3_1) (z := f3_2)
      (by decide) (by decide) (by decide) M
  · let streamClean : Fin 3 → ThoughtStream := fun c =>
      match c.val with
      | 0 => ⟨1, 1, 5, 4⟩
      | 1 => ⟨1, 1, 9, 8⟩
      | _ => ⟨1, 1, 9, 8⟩
    let q : Fin 3 → Nat := fun c => match c.val with | 0 => 2 | _ => 1
    change Viability.Kernel
        (SharedPoolProcess
          (innerMetabolicStep 4 (total xs3 (fun c => (streamClean c).metabolicDraw))))
        (fun r => 6 ≤ r ∧ 2 ≤ r) 6 ∧
      ∃ s : Nat → Option (Fin 3),
        (∀ c, c ∈ xs3 → ReadingSchedule.Within s (some c) (streamClean c).attnWindow) ∧
        (∀ c, c ∈ xs3 →
          ReadingSchedule.Keeps s some c 1 (streamClean c).driftPerStep (streamClean c).errorMargin)
    refine constructive_inner_ecology_viable xs3 streamClean q 2 1 2 6 4
      (by decide) (by decide) ?_ ?_ (by decide) ?_
    · intro c hc
      rcases ListTests.mem_cons_iff.mp hc with rfl | hc1
      · decide
      · rcases ListTests.mem_cons_iff.mp hc1 with rfl | hc2
        · decide
        · rw [ListTests.mem_singleton_iff.mp hc2]; decide
    · intro c hc
      rcases ListTests.mem_cons_iff.mp hc with rfl | hc1
      · decide
      · rcases ListTests.mem_cons_iff.mp hc1 with rfl | hc2
        · decide
        · rw [ListTests.mem_singleton_iff.mp hc2]; decide
    · intro c hc
      rcases ListTests.mem_cons_iff.mp hc with rfl | hc1
      · decide
      · rcases ListTests.mem_cons_iff.mp hc1 with rfl | hc2
        · decide
        · rw [ListTests.mem_singleton_iff.mp hc2]; decide

/-! ## 6. Frontier 3 — Constructive Feature Synthesis Beyond Pre-Wired Probe Banks -/

def synthesizeInteractionProbe {X : Type} (p₁ p₂ : Probe X) : Probe X :=
  ⟨fun x => pairCode (p₁.read x) (p₂.read x), p₁.probeDraw + p₂.probeDraw⟩

def cogSynthProbe : Probe Bool := synthesizeResidualProbe cogTensionPlant cogO₀ false 1

theorem endogenous_residual_synthesis_splits_without_probe_bank {X Act : Type}
    (P : Plant X Act) (xs : List X) (O₀ : Partition X) (a : Act) (probeDraw : Nat)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ xs)
    (hSameObs : O₀.obs x₁ = O₀.obs x₂)
    (hBehavDiv : O₀.obs (P.next x₁ a) ≠ O₀.obs (P.next x₂ a) ∨
      P.stepDraw x₁ a ≠ P.stepDraw x₂ a) :
    CandidateSplitProposal O₀ (synthesizeResidualProbe P O₀ a probeDraw) x₁ x₂ ∧
    classCount xs O₀ < classCount xs (splitBy O₀ (synthesizeResidualProbe P O₀ a probeDraw)) ∧
    RefineAdmissible cogXs cogActs cogTensionPlant.stepDebit cogIface
      cogTensionPlant.floor cogO₀ 5 cogSynthProbe ∧
    OpenedCorrection.OpensAlong
      (closedLoopProcess cogTensionPlant cogXs cogActs cogIface [cogSynthProbe] false)
      cogReading cogAcceptable cogExecutable
      (initClosedState cogO₀ false 5)
      (closedLoopStep cogTensionPlant cogXs cogActs cogIface [cogSynthProbe] false
        (initClosedState cogO₀ false 5)) := by
  have hSep := synthesizeResidualProbe_separates P xs O₀ a probeDraw hx₁ hx₂ hSameObs hBehavDiv
  have hUniv := universal_residual_synthesis_opens_correction cogTensionPlant cogXs cogActs cogIface
    cogO₀ false 1 false false 5 (x₁ := false) (x₂ := true) cogAcceptable
    (.head _) (by decide)
    (mem_fiber_iff.mpr ⟨.head _, rfl⟩) (mem_fiber_iff.mpr ⟨.tail _ (.head _), rfl⟩)
    (.inr (by decide)) (by decide) (by decide)
    ⟨false, true, rfl, fun a ⟨h1, h2⟩ => by
      dsimp only [cogAcceptable] at h1 h2
      exact Bool.noConfusion (h1.trans h2.symm)⟩
    ⟨fun o => !(Nat.beq o 0), fun s => by cases s <;> rfl⟩
  exact ⟨hSep.1, hSep.2, hUniv.2.2.1, hUniv.2.2.2.2.2⟩

def xorPlant : Plant (Bool × Bool) Bool where
  next w _ := w
  stepDraw w a := if Bool.xor (Bool.xor w.1 w.2) a then 4 else 0
  renewal _ _ := 2
  infeasible _ _ := false
  floor := 1

def pXorJoint : Probe (Bool × Bool) := synthesizeInteractionProbe pXor1 pXor2
def oXorFine : Partition (Bool × Bool) := splitBy oConstXor pXorJoint

def xorReading (st : ClosedState (Bool × Bool)) (s : Bool × Bool) : Nat := st.O.obs s
def xorAcceptable (s : Bool × Bool) (a : Bool) : Prop := Bool.xor s.1 s.2 = a
def xorExecutable (st : ClosedState (Bool × Bool)) (_ : Bool) : Prop := xorPlant.floor ≤ st.res

theorem interaction_synthesis_escapes_xor_stall_and_opens_correction :
    let st₀ := initClosedState oConstXor (false, false) 5
    let st₁ := closedLoopStep xorPlant xsXor actsXor ifaceZeroXor [pXorJoint] false st₀
    selectProbe xsXor actsXor xorPlant.stepDebit ifaceZeroXor 1 oConstXor
      [pXor1, pXor2] [⟨0, 5, none⟩] = none ∧
    RefineAdmissible xsXor actsXor xorPlant.stepDebit ifaceZeroXor 1 oConstXor 5 pXorJoint ∧
    classCount xsXor oConstXor = 1 ∧
    classCount xsXor oXorFine = 4 ∧
    worstTotalBurden xsXor actsXor xorPlant.stepDebit ifaceZeroXor oXorFine = .fin 0 ∧
    OpenedCorrection.OpensAlong
      (closedLoopProcess xorPlant xsXor actsXor ifaceZeroXor [pXorJoint] false)
      xorReading xorAcceptable xorExecutable st₀ st₁ := by
  intro st₀ st₁
  have hAdm : RefineAdmissible xsXor actsXor xorPlant.stepDebit ifaceZeroXor 1 oConstXor 5 pXorJoint :=
    (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mp rfl
  have hOpen := universal_tension_split_opens_correction xorPlant xsXor actsXor ifaceZeroXor
    oConstXor [pXorJoint] false (false, false) 5 pXorJoint xorAcceptable (.head _) (by decide)
    (.head []) hAdm (fun q hq _ => ListTests.mem_singleton_iff.mp hq)
    ⟨(false, false), (false, true), rfl, fun a ⟨h1, h2⟩ => by
      dsimp only [xorAcceptable] at h1 h2
      exact Bool.noConfusion (h1.trans h2.symm)⟩
    ⟨fun o => Nat.beq o (oXorFine.obs (false, true)) || Nat.beq o (oXorFine.obs (true, false)),
      fun s => by rcases s with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl⟩
  exact ⟨rfl, hAdm, rfl, rfl, rfl, hOpen.2.2.2⟩

/-! ## 7. Frontier 4 — Inter-Mind Co-Regulation & Revocable Scaffolding -/

def scaffoldCounts (x : RuleCapture.CarrierCounts) (K : Nat) : RuleCapture.CarrierCounts :=
  ⟨x.carrier, x.other + K, Nat.lt_of_lt_of_le x.other_pos (Nat.le_add_right x.other K)⟩

def coregTrajectory (κc κo : Nat) (pos : 0 < κo) (x : RuleCapture.CarrierCounts)
    (K : Nat) (reads : Nat → Bool) (t : Nat) :
    RuleCapture.CarrierCounts × RuleCapture.CarrierCounts :=
  if Nat.blt t K then
    let x_t := scaffoldCounts x t
    (x_t, ChoiceCountCapture.weighted κc κo pos x_t x_t)
  else
    let x_K := scaffoldCounts x K
    Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
      (x_K, ChoiceCountCapture.weighted κc κo pos x_K x_K) (t - K)

def coregFocus (κc κo : Nat) (pos : 0 < κo) (x : RuleCapture.CarrierCounts)
    (K : Nat) (reads : Nat → Bool) (t : Nat) : Bool :=
  Nat.ble (coregTrajectory κc κo pos x K reads t).2.other
          (coregTrajectory κc κo pos x K reads t).2.carrier

theorem natBlt_add_self_false (K u : Nat) : Nat.blt (K + u) K = false := by
  cases h : Nat.blt (K + u) K with
  | false => rfl
  | true =>
    exact absurd (CoreHelpers.natBlt_true_iff.mp h) (Nat.not_lt_of_le (Nat.le_add_right K u))

theorem coregTrajectory_after_withdrawal (κc κo : Nat) (pos : 0 < κo)
    (x : RuleCapture.CarrierCounts) (K : Nat) (reads : Nat → Bool) (u : Nat) :
    coregTrajectory κc κo pos x K reads (K + u) =
      let x_K := scaffoldCounts x K
      Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
        (x_K, ChoiceCountCapture.weighted κc κo pos x_K x_K) u := by
  unfold coregTrajectory
  rw [natBlt_add_self_false K u, if_neg (fun ht => Bool.noConfusion ht),
      Naturals.add_sub_cancel_left K u]

def deepLockedCounts : RuleCapture.CarrierCounts := ⟨5, 1, Nat.zero_lt_one⟩

theorem dyadic_coregulation_scaffolds_and_withdraws_cleanly
    {κc κo : Nat} (pos : 0 < κo) {x : RuleCapture.CarrierCounts}
    (K : Nat) (reads : Nat → Bool)
    (hCrossed : κc * x.carrier < κo * (x.other + K))
    (sp : SharedPoolParams) (hInit : sp.floor ≤ sp.R₀) (hSolo : sp.d₁ ≤ sp.Y) :
    (∀ t : Nat, coregFocus κc κo pos x 0 reads t = habitFocus κc κo pos x reads t) ∧
    (∀ K_short : Nat, κo * (x.other + K_short) ≤ κc * x.carrier →
      ∀ u : Nat, coregFocus κc κo pos x K_short reads (K_short + u) = true) ∧
    (∀ u : Nat,
      coregTrajectory κc κo pos x K reads (K + u) =
        Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
          (scaffoldCounts x K,
           ChoiceCountCapture.weighted κc κo pos (scaffoldCounts x K) (scaffoldCounts x K)) u ∧
      coregFocus κc κo pos x K reads (K + u) = false) ∧
    ReadingSchedule.Within (fun u => coregFocus κc κo pos x K reads (K + u)) false 1 ∧
    ((sp.c₂ < sp.d₂ → ∀ R, strictNonDrainGate R sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂ = false) ∧
      Viability.Kernel
        (SharedPoolProcess (strictNonDrainPoolStep sp.floor sp.Y sp.d₁ sp.d₂ sp.c₂))
        (fun R => sp.R₀ ≤ R ∧ sp.floor ≤ R) sp.R₀) ∧
    ((∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 0 reads u = true) ∧
     (∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 1 reads (1 + u) = true) ∧
     (∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 2 reads (2 + u) = false)) := by
  have hZero : ∀ t : Nat, coregFocus κc κo pos x 0 reads t = habitFocus κc κo pos x reads t := by
    intro t
    have hTr := coregTrajectory_after_withdrawal κc κo pos x 0 reads t
    rw [Nat.zero_add] at hTr
    unfold coregFocus habitFocus
    rw [hTr]
    rfl
  have hRelapse : ∀ K_short : Nat, κo * (x.other + K_short) ≤ κc * x.carrier →
      ∀ u : Nat, coregFocus κc κo pos x K_short reads (K_short + u) = true := by
    intro K_short hShort u
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_true_iff _ _).mpr
      (ChoiceCountCapture.counted_locks (pos := pos) (x := scaffoldCounts x K_short)
        hShort reads u).1.1
  have hPost : ∀ u : Nat,
      coregTrajectory κc κo pos x K reads (K + u) =
        Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
          (scaffoldCounts x K,
           ChoiceCountCapture.weighted κc κo pos (scaffoldCounts x K) (scaffoldCounts x K)) u ∧
      coregFocus κc κo pos x K reads (K + u) = false := by
    intro u
    have hEq := coregTrajectory_after_withdrawal κc κo pos x K reads u
    refine ⟨hEq, ?_⟩
    unfold coregFocus
    rw [hEq]
    exact (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := pos) (x := scaffoldCounts x K)
        hCrossed reads u).1
  have hGate := strictNonDrainGate_rejects_net_drain sp hInit hSolo
  have hW0 : ∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 0 reads u = true := by
    intro u
    rw [← Nat.zero_add u]
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_true_iff _ _).mpr
      (ChoiceCountCapture.counted_locks (pos := Nat.two_pos)
        (x := scaffoldCounts deepLockedCounts 0) (show 2 * 1 ≤ 1 * 5 by decide) reads u).1.1
  have hW1 : ∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 1 reads (1 + u) = true := by
    intro u
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_true_iff _ _).mpr
      (ChoiceCountCapture.counted_locks (pos := Nat.two_pos)
        (x := scaffoldCounts deepLockedCounts 1) (show 2 * 2 ≤ 1 * 5 by decide) reads u).1.1
  have hW2 : ∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 2 reads (2 + u) = false := by
    intro u
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := Nat.two_pos)
        (x := scaffoldCounts deepLockedCounts 2) (show 1 * 5 < 2 * 3 by decide) reads u).1
  exact ⟨hZero, hRelapse, hPost,
    fun T => ⟨0, Nat.zero_lt_one, (hPost (T + 0)).2⟩,
    ⟨fun hDr R => (hGate.2.1 hDr R).1, hGate.2.2.1⟩,
    ⟨hW0, hW1, hW2⟩⟩

/-! ## 8. Parametric Cross-Substrate Pillar I & Pillar II Laws (`OrderedEcologySpec`, `OrderedFlowSpec`) -/

section ParametricCrossSubstrate

structure OrderedEcologySpec (V : Type) where
  scale : Viability.OrderedScale V
  floor : V
  renewal : V
  metabDraw : V
  driftDraw : V
  stepRes : V → V → V → V
  iterAdd : Nat → V → V
  add_comm : ∀ a b : V, scale.add a b = scale.add b a
  add_assoc : ∀ a b c : V, scale.add (scale.add a b) c = scale.add a (scale.add b c)
  iterAdd_zero : ∀ d : V, iterAdd 0 d = scale.zero
  iterAdd_succ : ∀ n : Nat, ∀ d : V, iterAdd (n + 1) d = scale.add (iterAdd n d) d
  step_preserves : ∀ r b renew draw : V,
    scale.le draw renew → scale.le b r → scale.le b (stepRes r renew draw)
  step_drain_bound : ∀ r renew draw delta : V,
    scale.le floor (stepRes r renew draw) →
    scale.le (scale.add renew delta) draw →
    scale.le (scale.add (stepRes r renew draw) delta) r
  archimedean_breach : ∀ res₀ delta : V,
    ¬ scale.le delta scale.zero →
    ∃ n : Nat, ¬ scale.le (scale.add floor (iterAdd n delta)) res₀

def ecologyStep {V : Type} (spec : OrderedEcologySpec V) (r : V) : V :=
  spec.stepRes r spec.renewal (spec.scale.add spec.metabDraw spec.driftDraw)

def ecologyProcess {V : Type} (spec : OrderedEcologySpec V) : Generative.Process V Unit :=
  Viability.disturbed (fun r (_ : Unit) => ecologyStep spec r) (fun _ => True)

def ecologyOrbit {V : Type} (spec : OrderedEcologySpec V) (res₀ : V) : Nat → V
  | 0 => res₀
  | t + 1 => ecologyStep spec (ecologyOrbit spec res₀ t)

theorem ecologyOrbit_shift {V : Type} (spec : OrderedEcologySpec V) (res₀ : V) :
    ∀ t : Nat, ecologyOrbit spec res₀ (t + 1) = ecologyOrbit spec (ecologyStep spec res₀) t
  | 0 => rfl
  | t + 1 => congrArg (ecologyStep spec) (ecologyOrbit_shift spec res₀ t)

theorem kernel_ecologyOrbit {V : Type} (spec : OrderedEcologySpec V) (guard : V → Prop) :
    ∀ (t : Nat) (res₀ : V),
      Viability.Kernel (ecologyProcess spec) guard res₀ →
      guard (ecologyOrbit spec res₀ t)
  | 0, _, hK => (Viability.kernel_step_iff.mp hK).1
  | t + 1, res₀, hK => by
    rw [ecologyOrbit_shift]
    exact kernel_ecologyOrbit spec guard t (ecologyStep spec res₀)
      ((Viability.kernel_step_iff.mp hK).2 () _ ⟨trivial, rfl⟩)

theorem scale_ecology_viable_kernel {V : Type} (spec : OrderedEcologySpec V) (res₀ : V)
    (hInit : spec.scale.le spec.floor res₀)
    (hBal : spec.scale.le (spec.scale.add spec.metabDraw spec.driftDraw) spec.renewal) :
    Viability.Kernel (ecologyProcess spec) (fun r => spec.scale.le spec.floor r) res₀ ∧
    (∀ t : Nat, spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) := by
  let cert : Viability.Certificate (ecologyProcess spec)
      (fun r => spec.scale.le spec.floor r) (fun r => spec.scale.le spec.floor r) :=
    ⟨fun _ hr => hr, fun r _ _ hStep hr => by
      rcases hStep with ⟨_, rfl⟩
      exact spec.step_preserves r spec.floor spec.renewal
        (spec.scale.add spec.metabDraw spec.driftDraw) hBal hr⟩
  have hK := cert.kernel hInit
  exact ⟨hK, fun t => kernel_ecologyOrbit spec (fun r => spec.scale.le spec.floor r) t res₀ hK⟩

theorem scale_ecology_drain_accumulates {V : Type} (spec : OrderedEcologySpec V) (res₀ delta : V)
    (hDrain : spec.scale.le (spec.scale.add spec.renewal delta)
      (spec.scale.add spec.metabDraw spec.driftDraw)) :
    ∀ n : Nat,
      (∀ t : Nat, t ≤ n → spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) →
      spec.scale.le (spec.scale.add (ecologyOrbit spec res₀ n) (spec.iterAdd n delta)) res₀
  | 0, _ => by
    rw [spec.iterAdd_zero, spec.scale.add_zero]
    exact spec.scale.le_refl res₀
  | n + 1, hAll => by
    have hPrev := scale_ecology_drain_accumulates spec res₀ delta hDrain n
      (fun t ht => hAll t (Nat.le_trans ht (Nat.le_succ n)))
    have hStepBound : spec.scale.le
        (spec.scale.add (ecologyOrbit spec res₀ (n + 1)) delta)
        (ecologyOrbit spec res₀ n) :=
      spec.step_drain_bound (ecologyOrbit spec res₀ n) spec.renewal
        (spec.scale.add spec.metabDraw spec.driftDraw) delta
        (hAll (n + 1) (Nat.le_refl _)) hDrain
    have hAssoc : spec.scale.add (ecologyOrbit spec res₀ (n + 1)) (spec.iterAdd (n + 1) delta) =
        spec.scale.add (spec.scale.add (ecologyOrbit spec res₀ (n + 1)) delta) (spec.iterAdd n delta) := by
      rw [spec.iterAdd_succ, spec.add_comm (spec.iterAdd n delta) delta, ← spec.add_assoc]
    rw [hAssoc]
    exact spec.scale.le_trans
      (spec.scale.add_le_add hStepBound (spec.scale.le_refl (spec.iterAdd n delta))) hPrev

theorem scale_ecology_overload_breaches {V : Type} (spec : OrderedEcologySpec V)
    (res₀ delta : V) (hPos : ¬ spec.scale.le delta spec.scale.zero)
    (hDrain : spec.scale.le (spec.scale.add spec.renewal delta)
      (spec.scale.add spec.metabDraw spec.driftDraw)) :
    ¬ (∀ t : Nat, spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) ∧
    ¬ Viability.Kernel (ecologyProcess spec) (fun r => spec.scale.le spec.floor r) res₀ := by
  have hNotAll : ¬ (∀ t : Nat, spec.scale.le spec.floor (ecologyOrbit spec res₀ t)) := by
    intro hAll
    obtain ⟨n, hn⟩ := spec.archimedean_breach res₀ delta hPos
    have hAcc := scale_ecology_drain_accumulates spec res₀ delta hDrain n (fun t _ => hAll t)
    have hFl := spec.scale.le_trans
      (spec.scale.add_le_add (hAll n) (spec.scale.le_refl (spec.iterAdd n delta))) hAcc
    exact hn hFl
  exact ⟨hNotAll, fun hK => hNotAll (fun t =>
    kernel_ecologyOrbit spec (fun r => spec.scale.le spec.floor r) t res₀ hK)⟩

def findScaleBreachAux {V : Type} (spec : OrderedEcologySpec V) (leBool : V → V → Bool)
    (res₀ : V) : Nat → Option Nat
  | 0 => if leBool spec.floor res₀ then none else some 0
  | n + 1 =>
    match findScaleBreachAux spec leBool res₀ n with
    | some t => some t
    | none => if leBool spec.floor (ecologyOrbit spec res₀ (n + 1)) then none else some (n + 1)

theorem findScaleBreachAux_some {V : Type} (spec : OrderedEcologySpec V)
    (leBool : V → V → Bool) (hLeBool : ∀ a b, leBool a b = true ↔ spec.scale.le a b)
    (res₀ : V) :
    ∀ n t : Nat, findScaleBreachAux spec leBool res₀ n = some t →
      t ≤ n ∧ ¬ spec.scale.le spec.floor (ecologyOrbit spec res₀ t)
  | 0, t, h => by
    unfold findScaleBreachAux at h
    cases hB : leBool spec.floor res₀ with
    | true => rw [hB, if_pos rfl] at h; exact nomatch h
    | false =>
      rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h
      have ht0 : 0 = t := Option.some.inj h
      subst ht0
      exact ⟨Nat.le_refl 0, fun hLe => Bool.noConfusion ((hLeBool _ _).mpr hLe ▸ hB)⟩
  | n + 1, t, h => by
    unfold findScaleBreachAux at h
    cases hPrev : findScaleBreachAux spec leBool res₀ n with
    | some t0 =>
      rw [hPrev] at h
      have htEq : t0 = t := Option.some.inj h
      subst htEq
      have hRec := findScaleBreachAux_some spec leBool hLeBool res₀ n t0 hPrev
      exact ⟨Nat.le_trans hRec.1 (Nat.le_succ n), hRec.2⟩
    | none =>
      rw [hPrev] at h
      cases hB : leBool spec.floor (ecologyOrbit spec res₀ (n + 1)) with
      | true => rw [hB, if_pos rfl] at h; exact nomatch h
      | false =>
        rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h
        have htEq : n + 1 = t := Option.some.inj h
        subst htEq
        exact ⟨Nat.le_refl _, fun hLe => Bool.noConfusion ((hLeBool _ _).mpr hLe ▸ hB)⟩

theorem findScaleBreachAux_none {V : Type} (spec : OrderedEcologySpec V)
    (leBool : V → V → Bool) (hLeBool : ∀ a b, leBool a b = true ↔ spec.scale.le a b)
    (res₀ : V) :
    ∀ n : Nat, findScaleBreachAux spec leBool res₀ n = none →
      ∀ t : Nat, t ≤ n → spec.scale.le spec.floor (ecologyOrbit spec res₀ t)
  | 0, h, t, ht => by
    unfold findScaleBreachAux at h
    cases hB : leBool spec.floor res₀ with
    | false => rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h; exact nomatch h
    | true =>
      have ht0 : t = 0 := Nat.le_zero.mp ht
      subst ht0
      exact (hLeBool _ _).mp hB
  | n + 1, h, t, ht => by
    unfold findScaleBreachAux at h
    cases hPrev : findScaleBreachAux spec leBool res₀ n with
    | some t0 => rw [hPrev] at h; exact nomatch h
    | none =>
      rw [hPrev] at h
      cases hB : leBool spec.floor (ecologyOrbit spec res₀ (n + 1)) with
      | false => rw [hB, if_neg (fun ht => Bool.noConfusion ht)] at h; exact nomatch h
      | true =>
        cases Nat.lt_or_ge t (n + 1) with
        | inl hLt =>
          exact findScaleBreachAux_none spec leBool hLeBool res₀ n hPrev t (Nat.le_of_lt_succ hLt)
        | inr hGe =>
          have htEq : t = n + 1 := Nat.le_antisymm ht hGe
          subst htEq
          exact (hLeBool _ _).mp hB

theorem scale_ecology_overload_breaches_within {V : Type} (spec : OrderedEcologySpec V)
    (leBool : V → V → Bool) (hLeBool : ∀ a b, leBool a b = true ↔ spec.scale.le a b)
    (res₀ delta : V) (n : Nat)
    (hN : ¬ spec.scale.le (spec.scale.add spec.floor (spec.iterAdd n delta)) res₀)
    (hDrain : spec.scale.le (spec.scale.add spec.renewal delta)
      (spec.scale.add spec.metabDraw spec.driftDraw)) :
    ∃ t : Nat, t ≤ n ∧ ¬ spec.scale.le spec.floor (ecologyOrbit spec res₀ t) := by
  cases hF : findScaleBreachAux spec leBool res₀ n with
  | some t => exact ⟨t, findScaleBreachAux_some spec leBool hLeBool res₀ n t hF⟩
  | none =>
    have hAll := findScaleBreachAux_none spec leBool hLeBool res₀ n hF
    have hAcc := scale_ecology_drain_accumulates spec res₀ delta hDrain n hAll
    exact absurd (spec.scale.le_trans
      (spec.scale.add_le_add (hAll n (Nat.le_refl n)) (spec.scale.le_refl (spec.iterAdd n delta)))
      hAcc) hN

def natEcologySpec (floor renewal metabDraw driftDraw : Nat) (hFloor : 0 < floor) :
    OrderedEcologySpec Nat where
  scale := Viability.natOrderedScale
  floor := floor
  renewal := renewal
  metabDraw := metabDraw
  driftDraw := driftDraw
  stepRes r renew draw := (r + renew) - draw
  iterAdd n d := n * d
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  iterAdd_zero d := Nat.zero_mul d
  iterAdd_succ n d := Nat.succ_mul n d
  step_preserves r b renew draw hBal hb :=
    Naturals.le_sub_of_add_le (Nat.add_comm b draw ▸ Nat.add_le_add hb hBal)
  step_drain_bound r renew draw delta hFl hDr := by
    have hPos : 0 < (r + renew) - draw := Nat.lt_of_lt_of_le hFloor hFl
    have hDrawLe : draw ≤ r + renew := by
      cases Nat.lt_or_ge (r + renew) draw with
      | inl hLt =>
        rw [sub_eq_zero_of_le (Nat.le_of_lt hLt)] at hPos
        exact absurd hPos (Nat.lt_irrefl 0)
      | inr hOk => exact hOk
    have hSum : ((r + renew) - draw + delta) + renew ≤ r + renew := by
      rw [Nat.add_assoc ((r + renew) - draw) delta renew, Nat.add_comm delta renew]
      exact Nat.le_trans (Nat.add_le_add_left hDr ((r + renew) - draw))
        (Nat.le_of_eq (Naturals.sub_add_cancel hDrawLe))
    have hCancel : ∀ a b k : Nat, a + k ≤ b + k → a ≤ b := by
      intro a b k h
      induction k with
      | zero => exact h
      | succ k ih => exact ih (Nat.le_of_succ_le_succ h)
    exact hCancel _ _ renew hSum
  archimedean_breach res₀ delta hPos := by
    have hDeltaPos : 0 < delta := by
      cases Nat.lt_or_ge 0 delta with
      | inl hLt => exact hLt
      | inr hGe => exact absurd hGe hPos
    refine ⟨res₀ + 1, fun hLe => ?_⟩
    have hMul : res₀ + 1 ≤ (res₀ + 1) * delta :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one (res₀ + 1)).symm)
        (Nat.mul_le_mul_left (res₀ + 1) hDeltaPos)
    have hLt : res₀ < floor + (res₀ + 1) * delta :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self res₀) (Nat.le_trans hMul (Nat.le_add_left _ floor))
    exact Nat.not_le_of_lt hLt hLe

theorem nat_ecology_via_ordered_spec
    (floor res₀ renewal metabDraw driftDraw : Nat) (hFloor : 0 < floor) :
    let spec := natEcologySpec floor renewal metabDraw driftDraw hFloor
    (floor ≤ res₀ → metabDraw + driftDraw ≤ renewal →
      Viability.Kernel (ecologyProcess spec) (fun r => floor ≤ r) res₀ ∧
      ∀ t : Nat, floor ≤ ecologyOrbit spec res₀ t) ∧
    (renewal < metabDraw + driftDraw →
      ¬ (∀ t : Nat, floor ≤ ecologyOrbit spec res₀ t) ∧
      ¬ Viability.Kernel (ecologyProcess spec) (fun r => floor ≤ r) res₀) := by
  intro spec
  refine ⟨fun hInit hBal => scale_ecology_viable_kernel spec res₀ hInit hBal,
    fun hDrain => ?_⟩
  let delta := (metabDraw + driftDraw) - renewal
  have hPos : 0 < delta := SupportGated.sub_pos_of_lt hDrain
  have hNotLe : ¬ (delta ≤ 0) := Nat.not_le_of_gt hPos
  have hEq : renewal + delta = metabDraw + driftDraw :=
    Naturals.add_sub_of_le (Nat.le_of_lt hDrain)
  exact scale_ecology_overload_breaches spec res₀ delta hNotLe (Nat.le_of_eq hEq)

structure OrderedFlowSpec (V : Type) where
  scale : Viability.OrderedScale V
  floor : V
  lag : Nat
  dFast : V
  dHold : V
  dSafe : V
  dGate : V
  renewSafe : V
  obsBurden : V
  ifaceDraw : V
  disturbDraw : V
  stepRes : V → V → V → V
  iterAdd : Nat → V → V
  add_comm : ∀ a b : V, scale.add a b = scale.add b a
  add_assoc : ∀ a b c : V, scale.add (scale.add a b) c = scale.add a (scale.add b c)
  iterAdd_zero : ∀ d : V, iterAdd 0 d = scale.zero
  iterAdd_succ : ∀ n : Nat, ∀ d : V, iterAdd (n + 1) d = scale.add (iterAdd n d) d
  iterAdd_add_le : ∀ n : Nat, ∀ a b : V,
    scale.le (scale.add (iterAdd n a) (iterAdd n b)) (iterAdd n (scale.add a b))
  iterAdd_mono : ∀ n : Nat, ∀ {a b : V}, scale.le a b → scale.le (iterAdd n a) (iterAdd n b)
  step_preserves : ∀ r b renew draw : V,
    scale.le draw renew → scale.le b r → scale.le b (stepRes r renew draw)
  step_consume : ∀ r rem d : V,
    scale.le (scale.add rem d) r → scale.le rem (stepRes r scale.zero d)
  dFast_nonneg : scale.le scale.zero dFast
  dHold_nonneg : scale.le scale.zero dHold
  dGate_nonneg : scale.le scale.zero dGate
  obs_nonneg : scale.le scale.zero obsBurden
  iface_nonneg : scale.le scale.zero ifaceDraw
  disturb_nonneg : scale.le scale.zero disturbDraw

structure ScaleFlowState (V : Type) where
  mode : Fin 3
  remLag : Nat
  res : V

def scaleTotalObsTerm {V : Type} (spec : OrderedFlowSpec V) : V :=
  spec.scale.add spec.obsBurden (spec.scale.add spec.ifaceDraw spec.disturbDraw)

def scaleHoldTotalDraw {V : Type} (spec : OrderedFlowSpec V) : V :=
  spec.scale.add
    (spec.scale.add spec.dFast (spec.scale.add (spec.iterAdd (spec.lag - 1) spec.dHold) spec.dGate))
    (scaleTotalObsTerm spec)

def scaleSteerTotalDraw {V : Type} (spec : OrderedFlowSpec V) : V :=
  spec.scale.add
    (spec.scale.add (spec.iterAdd spec.lag spec.dFast) spec.dGate)
    (scaleTotalObsTerm spec)

def scaleHoldStep {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : ScaleFlowState V :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => ⟨f3_2, 0, spec.stepRes st.res spec.renewSafe spec.dSafe⟩
    | 1 => ⟨f3_2, 0, spec.stepRes st.res spec.scale.zero
        (spec.scale.add (spec.scale.add spec.dFast spec.dGate) (scaleTotalObsTerm spec))⟩
    | k + 2 => ⟨f3_1, k + 1, spec.stepRes st.res spec.scale.zero spec.dFast⟩
  | 1 =>
    match st.remLag with
    | 0 => ⟨f3_2, 0, spec.stepRes st.res spec.renewSafe spec.dSafe⟩
    | 1 => ⟨f3_2, 0, spec.stepRes st.res spec.scale.zero
        (spec.scale.add (spec.scale.add spec.dHold spec.dGate) (scaleTotalObsTerm spec))⟩
    | k + 2 => ⟨f3_1, k + 1, spec.stepRes st.res spec.scale.zero spec.dHold⟩
  | _ => ⟨f3_2, 0, spec.stepRes st.res spec.renewSafe spec.dSafe⟩

def scaleSteerStep {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : ScaleFlowState V :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => ⟨f3_2, 0, spec.stepRes st.res spec.renewSafe spec.dSafe⟩
    | 1 => ⟨f3_2, 0, spec.stepRes st.res spec.scale.zero
        (spec.scale.add (spec.scale.add spec.dFast spec.dGate) (scaleTotalObsTerm spec))⟩
    | k + 2 => ⟨f3_0, k + 1, spec.stepRes st.res spec.scale.zero spec.dFast⟩
  | _ => ⟨f3_2, 0, spec.stepRes st.res spec.renewSafe spec.dSafe⟩

def scaleFlowProcess {V : Type} (step : ScaleFlowState V → ScaleFlowState V) :
    Generative.Process (ScaleFlowState V) Unit :=
  Viability.disturbed (fun st (_ : Unit) => step st) (fun _ => True)

def scaleFlowOrbit {V : Type} (step : ScaleFlowState V → ScaleFlowState V)
    (s₀ : ScaleFlowState V) : Nat → ScaleFlowState V
  | 0 => s₀
  | t + 1 => step (scaleFlowOrbit step s₀ t)

theorem scaleFlowOrbit_shift {V : Type} (step : ScaleFlowState V → ScaleFlowState V)
    (s₀ : ScaleFlowState V) :
    ∀ t : Nat, scaleFlowOrbit step s₀ (t + 1) = scaleFlowOrbit step (step s₀) t
  | 0 => rfl
  | t + 1 => congrArg step (scaleFlowOrbit_shift step s₀ t)

theorem kernel_scaleFlowOrbit {V : Type} (step : ScaleFlowState V → ScaleFlowState V)
    (guard : ScaleFlowState V → Prop) :
    ∀ (t : Nat) (s₀ : ScaleFlowState V),
      Viability.Kernel (scaleFlowProcess step) guard s₀ →
      guard (scaleFlowOrbit step s₀ t)
  | 0, _, hK => (Viability.kernel_step_iff.mp hK).1
  | t + 1, s₀, hK => by
    rw [scaleFlowOrbit_shift]
    exact kernel_scaleFlowOrbit step guard t (step s₀)
      ((Viability.kernel_step_iff.mp hK).2 () _ ⟨trivial, rfl⟩)

def scaleHoldRequired {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : V :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => spec.scale.zero
    | 1 => spec.scale.add (spec.scale.add spec.dFast spec.dGate) (scaleTotalObsTerm spec)
    | k + 2 => spec.scale.add
        (spec.scale.add spec.dFast (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate))
        (scaleTotalObsTerm spec)
  | 1 =>
    match st.remLag with
    | 0 => spec.scale.zero
    | k + 1 => spec.scale.add
        (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
        (scaleTotalObsTerm spec)
  | _ => spec.scale.zero

def scaleHoldInv {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : Prop :=
  spec.scale.le (spec.scale.add spec.floor (scaleHoldRequired spec st)) st.res

def scaleSteerRequired {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : V :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => spec.scale.zero
    | k + 1 => spec.scale.add
        (spec.scale.add (spec.iterAdd (k + 1) spec.dFast) spec.dGate)
        (scaleTotalObsTerm spec)
  | _ => spec.scale.zero

def scaleSteerInv {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) : Prop :=
  spec.scale.le (spec.scale.add spec.floor (scaleSteerRequired spec st)) st.res

theorem scale_add_nonneg {V : Type} (M : Viability.OrderedScale V) {a b : V}
    (ha : M.le M.zero a) (hb : M.le M.zero b) : M.le M.zero (M.add a b) := by
  have h := M.add_le_add ha hb
  rwa [M.zero_add] at h

theorem scale_iterAdd_nonneg {V : Type} (spec : OrderedFlowSpec V) {d : V}
    (hd : spec.scale.le spec.scale.zero d) :
    ∀ n : Nat, spec.scale.le spec.scale.zero (spec.iterAdd n d)
  | 0 => by rw [spec.iterAdd_zero]; exact spec.scale.le_refl _
  | n + 1 => by
    rw [spec.iterAdd_succ]
    exact scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec hd n) hd

theorem scaleTotalObsTerm_nonneg {V : Type} (spec : OrderedFlowSpec V) :
    spec.scale.le spec.scale.zero (scaleTotalObsTerm spec) :=
  scale_add_nonneg spec.scale spec.obs_nonneg
    (scale_add_nonneg spec.scale spec.iface_nonneg spec.disturb_nonneg)

theorem scaleHoldRequired_nonneg {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) :
    spec.scale.le spec.scale.zero (scaleHoldRequired spec st) := by
  unfold scaleHoldRequired
  cases st.mode.val with
  | zero =>
    cases st.remLag with
    | zero => exact spec.scale.le_refl _
    | succ r1 =>
      cases r1 with
      | zero =>
        exact scale_add_nonneg spec.scale
          (scale_add_nonneg spec.scale spec.dFast_nonneg spec.dGate_nonneg)
          (scaleTotalObsTerm_nonneg spec)
      | succ k =>
        exact scale_add_nonneg spec.scale
          (scale_add_nonneg spec.scale spec.dFast_nonneg
            (scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec spec.dHold_nonneg (k + 1)) spec.dGate_nonneg))
          (scaleTotalObsTerm_nonneg spec)
  | succ m1 =>
    cases m1 with
    | zero =>
      cases st.remLag with
      | zero => exact spec.scale.le_refl _
      | succ k =>
        exact scale_add_nonneg spec.scale
          (scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec spec.dHold_nonneg (k + 1)) spec.dGate_nonneg)
          (scaleTotalObsTerm_nonneg spec)
    | succ _ => exact spec.scale.le_refl _

theorem scaleSteerRequired_nonneg {V : Type} (spec : OrderedFlowSpec V) (st : ScaleFlowState V) :
    spec.scale.le spec.scale.zero (scaleSteerRequired spec st) := by
  unfold scaleSteerRequired
  cases st.mode.val with
  | zero =>
    cases st.remLag with
    | zero => exact spec.scale.le_refl _
    | succ k =>
      exact scale_add_nonneg spec.scale
        (scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec spec.dFast_nonneg (k + 1)) spec.dGate_nonneg)
        (scaleTotalObsTerm_nonneg spec)
  | succ _ => exact spec.scale.le_refl _

theorem scaleHoldInv_certificate {V : Type} (spec : OrderedFlowSpec V)
    (hSafe : spec.scale.le spec.dSafe spec.renewSafe) :
    Viability.Certificate (scaleFlowProcess (scaleHoldStep spec))
      (fun st => spec.scale.le spec.floor st.res) (scaleHoldInv spec) := by
  refine ⟨fun st hInv => ?_, fun st _ st' hStep hInv => ?_⟩
  · have hGe : spec.scale.le spec.floor (spec.scale.add spec.floor (scaleHoldRequired spec st)) := by
      have h := spec.scale.add_le_add (spec.scale.le_refl spec.floor) (scaleHoldRequired_nonneg spec st)
      rwa [spec.scale.add_zero] at h
    exact spec.scale.le_trans hGe hInv
  · rcases hStep with ⟨_, rfl⟩
    rcases st with ⟨mode, remLag, res⟩
    unfold scaleHoldInv scaleHoldRequired at hInv
    unfold scaleHoldInv scaleHoldRequired scaleHoldStep
    dsimp only at hInv ⊢
    cases hm : mode.val with
    | zero =>
      rw [hm] at hInv
      cases remLag with
      | zero =>
        dsimp only [scaleHoldRequired, f3_2] at hInv ⊢
        rw [spec.scale.add_zero] at hInv ⊢
        exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv
      | succ rem1 =>
        cases rem1 with
        | zero =>
          dsimp only [scaleHoldRequired, f3_2] at hInv ⊢
          rw [spec.scale.add_zero]
          exact spec.step_consume res spec.floor
            (spec.scale.add (spec.scale.add spec.dFast spec.dGate) (scaleTotalObsTerm spec)) hInv
        | succ k =>
          dsimp only [scaleHoldRequired, f3_1] at hInv ⊢
          have hRearr : spec.scale.add
              (spec.scale.add spec.floor
                (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
                  (scaleTotalObsTerm spec)))
              spec.dFast =
              spec.scale.add spec.floor
                (spec.scale.add
                  (spec.scale.add spec.dFast
                    (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate))
                  (scaleTotalObsTerm spec)) := by
            rw [spec.add_assoc spec.floor _ spec.dFast,
                spec.add_comm _ spec.dFast,
                ← spec.add_assoc spec.dFast _ (scaleTotalObsTerm spec),
                ← spec.add_assoc]
          exact spec.step_consume res _ spec.dFast (hRearr.symm ▸ hInv)
    | succ m1 =>
      cases m1 with
      | zero =>
        rw [hm] at hInv
        cases remLag with
        | zero =>
          dsimp only [scaleHoldRequired, f3_2] at hInv ⊢
          rw [spec.scale.add_zero] at hInv ⊢
          exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv
        | succ rem1 =>
          cases rem1 with
          | zero =>
            dsimp only [scaleHoldRequired, f3_2] at hInv ⊢
            rw [spec.scale.add_zero]
            have h1 : spec.iterAdd 1 spec.dHold = spec.dHold := by
              rw [spec.iterAdd_succ 0 spec.dHold, spec.iterAdd_zero, spec.scale.zero_add]
            rw [h1] at hInv
            exact spec.step_consume res spec.floor
              (spec.scale.add (spec.scale.add spec.dHold spec.dGate) (scaleTotalObsTerm spec)) hInv
          | succ k =>
            dsimp only [scaleHoldRequired, f3_1] at hInv ⊢
            have hRearr : spec.scale.add
                (spec.scale.add spec.floor
                  (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
                    (scaleTotalObsTerm spec)))
                spec.dHold =
                spec.scale.add spec.floor
                  (spec.scale.add
                    (spec.scale.add (spec.iterAdd (k + 2) spec.dHold) spec.dGate)
                    (scaleTotalObsTerm spec)) := by
              rw [spec.add_assoc spec.floor _ spec.dHold,
                  spec.add_assoc _ (scaleTotalObsTerm spec) spec.dHold,
                  spec.add_comm (scaleTotalObsTerm spec) spec.dHold,
                  ← spec.add_assoc _ spec.dHold (scaleTotalObsTerm spec),
                  spec.add_assoc (spec.iterAdd (k + 1) spec.dHold) spec.dGate spec.dHold,
                  spec.add_comm spec.dGate spec.dHold,
                  ← spec.add_assoc (spec.iterAdd (k + 1) spec.dHold) spec.dHold spec.dGate,
                  ← spec.iterAdd_succ (k + 1) spec.dHold]
            exact spec.step_consume res _ spec.dHold (hRearr.symm ▸ hInv)
      | succ m2 =>
        have hm2 : mode = f3_2 := Fin.ext (by
          have hLt := mode.isLt
          rw [hm] at hLt
          have hZ : m2 = 0 := by
            cases m2 with
            | zero => rfl
            | succ k => exact absurd hLt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))))
          rw [hm, hZ]
          rfl)
        subst hm2
        change spec.scale.le (spec.scale.add spec.floor spec.scale.zero) res at hInv
        change spec.scale.le (spec.scale.add spec.floor spec.scale.zero)
          (spec.stepRes res spec.renewSafe spec.dSafe)
        rw [spec.scale.add_zero] at hInv ⊢
        exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv

theorem scaleSteerInv_certificate {V : Type} (spec : OrderedFlowSpec V)
    (hSafe : spec.scale.le spec.dSafe spec.renewSafe) :
    Viability.Certificate (scaleFlowProcess (scaleSteerStep spec))
      (fun st => spec.scale.le spec.floor st.res) (scaleSteerInv spec) := by
  refine ⟨fun st hInv => ?_, fun st _ st' hStep hInv => ?_⟩
  · have hGe : spec.scale.le spec.floor (spec.scale.add spec.floor (scaleSteerRequired spec st)) := by
      have h := spec.scale.add_le_add (spec.scale.le_refl spec.floor) (scaleSteerRequired_nonneg spec st)
      rwa [spec.scale.add_zero] at h
    exact spec.scale.le_trans hGe hInv
  · rcases hStep with ⟨_, rfl⟩
    rcases st with ⟨mode, remLag, res⟩
    unfold scaleSteerInv scaleSteerRequired at hInv
    unfold scaleSteerInv scaleSteerRequired scaleSteerStep
    dsimp only at hInv ⊢
    cases hm : mode.val with
    | zero =>
      rw [hm] at hInv
      cases remLag with
      | zero =>
        dsimp only [scaleSteerRequired, f3_2] at hInv ⊢
        rw [spec.scale.add_zero] at hInv ⊢
        exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv
      | succ rem1 =>
        cases rem1 with
        | zero =>
          dsimp only [scaleSteerRequired, f3_2] at hInv ⊢
          rw [spec.scale.add_zero]
          have h1 : spec.iterAdd 1 spec.dFast = spec.dFast := by
            rw [spec.iterAdd_succ 0 spec.dFast, spec.iterAdd_zero, spec.scale.zero_add]
          rw [h1] at hInv
          exact spec.step_consume res spec.floor
            (spec.scale.add (spec.scale.add spec.dFast spec.dGate) (scaleTotalObsTerm spec)) hInv
        | succ k =>
          dsimp only [scaleSteerRequired, f3_0] at hInv ⊢
          have hRearr : spec.scale.add
              (spec.scale.add spec.floor
                (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dFast) spec.dGate)
                  (scaleTotalObsTerm spec)))
              spec.dFast =
              spec.scale.add spec.floor
                (spec.scale.add
                  (spec.scale.add (spec.iterAdd (k + 2) spec.dFast) spec.dGate)
                  (scaleTotalObsTerm spec)) := by
            rw [spec.add_assoc spec.floor _ spec.dFast,
                spec.add_assoc _ (scaleTotalObsTerm spec) spec.dFast,
                spec.add_comm (scaleTotalObsTerm spec) spec.dFast,
                ← spec.add_assoc _ spec.dFast (scaleTotalObsTerm spec),
                spec.add_assoc (spec.iterAdd (k + 1) spec.dFast) spec.dGate spec.dFast,
                spec.add_comm spec.dGate spec.dFast,
                ← spec.add_assoc (spec.iterAdd (k + 1) spec.dFast) spec.dFast spec.dGate,
                ← spec.iterAdd_succ (k + 1) spec.dFast]
          exact spec.step_consume res _ spec.dFast (hRearr.symm ▸ hInv)
    | succ m1 =>
      have hm12 : mode = f3_1 ∨ mode = f3_2 := by
        cases m1 with
        | zero => exact .inl (Fin.ext (by rw [hm]; rfl))
        | succ m2 =>
          have hLt := mode.isLt
          rw [hm] at hLt
          have hZ : m2 = 0 := by
            cases m2 with
            | zero => rfl
            | succ k => exact absurd hLt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))))
          exact .inr (Fin.ext (by rw [hm, hZ]; rfl))
      rcases hm12 with rfl | rfl
      · change spec.scale.le (spec.scale.add spec.floor spec.scale.zero) res at hInv
        change spec.scale.le (spec.scale.add spec.floor spec.scale.zero)
          (spec.stepRes res spec.renewSafe spec.dSafe)
        rw [spec.scale.add_zero] at hInv ⊢
        exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv
      · change spec.scale.le (spec.scale.add spec.floor spec.scale.zero) res at hInv
        change spec.scale.le (spec.scale.add spec.floor spec.scale.zero)
          (spec.stepRes res spec.renewSafe spec.dSafe)
        rw [spec.scale.add_zero] at hInv ⊢
        exact spec.step_preserves res spec.floor spec.renewSafe spec.dSafe hSafe hInv

theorem scale_inhibitory_hold_widens_headroom {V : Type} (spec : OrderedFlowSpec V) (res₀ : V)
    (hLag : 2 ≤ spec.lag) (hSafe : spec.scale.le spec.dSafe spec.renewSafe)
    (hHoldHead : spec.scale.le (spec.scale.add spec.floor (scaleHoldTotalDraw spec)) res₀) :
    Viability.Kernel (scaleFlowProcess (scaleHoldStep spec))
      (fun st => spec.scale.le spec.floor st.res) ⟨f3_0, spec.lag, res₀⟩ ∧
    (∀ t : Nat, spec.scale.le spec.floor
      (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, spec.lag, res₀⟩ t).res) ∧
    (∀ delta : V, spec.scale.le (spec.scale.add spec.dHold delta) spec.dFast →
      spec.scale.le (spec.scale.add (scaleHoldTotalDraw spec) (spec.iterAdd (spec.lag - 1) delta))
        (scaleSteerTotalDraw spec)) ∧
    (∀ spec_alt : OrderedFlowSpec V,
      spec_alt.scale = spec.scale →
      spec_alt.floor = spec.floor →
      spec_alt.lag = spec.lag →
      spec_alt.dFast = spec.dFast →
      spec_alt.dHold = spec.dHold →
      spec_alt.dGate = spec.dGate →
      spec_alt.iterAdd = spec.iterAdd →
      ∀ excess : V,
        spec.scale.le (spec.scale.add (scaleTotalObsTerm spec) excess) (scaleTotalObsTerm spec_alt) →
        spec.scale.le (spec.scale.add (scaleHoldTotalDraw spec) excess) (scaleHoldTotalDraw spec_alt)) := by
  obtain ⟨mLag, hmLag⟩ := le_dest hLag
  have hLagEq : spec.lag = mLag + 2 := hmLag.trans (Nat.add_comm 2 mLag)
  have hLagSub : spec.lag - 1 = mLag + 1 := by rw [hLagEq]; rfl
  have hInitInv : scaleHoldInv spec ⟨f3_0, spec.lag, res₀⟩ := by
    unfold scaleHoldInv scaleHoldRequired
    dsimp only [f3_0]
    rw [hLagEq]
    have hEq : scaleHoldRequired spec ⟨f3_0, mLag + 2, res₀⟩ = scaleHoldTotalDraw spec := by
      unfold scaleHoldRequired scaleHoldTotalDraw
      dsimp only [f3_0]
      rw [hLagSub]
    change spec.scale.le (spec.scale.add spec.floor
      (spec.scale.add (spec.scale.add spec.dFast
        (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate))
        (scaleTotalObsTerm spec))) res₀
    rw [← hLagSub]
    exact hHoldHead
  have hCert := scaleHoldInv_certificate spec hSafe
  have hKern := hCert.kernel hInitInv
  have hOrb : ∀ t : Nat, spec.scale.le spec.floor
      (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, spec.lag, res₀⟩ t).res :=
    fun t => kernel_scaleFlowOrbit (scaleHoldStep spec)
      (fun st => spec.scale.le spec.floor st.res) t ⟨f3_0, spec.lag, res₀⟩ hKern
  have hSave : ∀ delta : V, spec.scale.le (spec.scale.add spec.dHold delta) spec.dFast →
      spec.scale.le (spec.scale.add (scaleHoldTotalDraw spec) (spec.iterAdd (spec.lag - 1) delta))
        (scaleSteerTotalDraw spec) := by
    intro delta hDelta
    unfold scaleHoldTotalDraw scaleSteerTotalDraw
    rw [hLagSub, hLagEq]
    have hRearr : spec.scale.add
        (spec.scale.add
          (spec.scale.add spec.dFast
            (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate))
          (scaleTotalObsTerm spec))
        (spec.iterAdd (mLag + 1) delta) =
        spec.scale.add
          (spec.scale.add
            (spec.scale.add spec.dFast
              (spec.scale.add
                (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold)
                  (spec.iterAdd (mLag + 1) delta))
                spec.dGate))
            (scaleTotalObsTerm spec))
          spec.scale.zero := by
      rw [spec.scale.add_zero]
      rw [spec.add_assoc _ (scaleTotalObsTerm spec) (spec.iterAdd (mLag + 1) delta),
          spec.add_comm (scaleTotalObsTerm spec) (spec.iterAdd (mLag + 1) delta),
          ← spec.add_assoc _ (spec.iterAdd (mLag + 1) delta) (scaleTotalObsTerm spec),
          spec.add_assoc spec.dFast _ (spec.iterAdd (mLag + 1) delta),
          spec.add_assoc (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate (spec.iterAdd (mLag + 1) delta),
          spec.add_comm spec.dGate (spec.iterAdd (mLag + 1) delta),
          ← spec.add_assoc (spec.iterAdd (mLag + 1) spec.dHold) (spec.iterAdd (mLag + 1) delta) spec.dGate]
    rw [hRearr, spec.scale.add_zero]
    have hSumIter := spec.scale.le_trans
      (spec.iterAdd_add_le (mLag + 1) spec.dHold delta)
      (spec.iterAdd_mono (mLag + 1) hDelta)
    have hFastIter : spec.scale.le
        (spec.scale.add spec.dFast
          (spec.scale.add
            (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold)
              (spec.iterAdd (mLag + 1) delta))
            spec.dGate))
        (spec.scale.add (spec.iterAdd (mLag + 2) spec.dFast) spec.dGate) := by
      have h1 := spec.scale.add_le_add (spec.scale.le_refl spec.dFast)
        (spec.scale.add_le_add hSumIter (spec.scale.le_refl spec.dGate))
      have hEqFast : spec.scale.add spec.dFast
          (spec.scale.add (spec.iterAdd (mLag + 1) spec.dFast) spec.dGate) =
          spec.scale.add (spec.iterAdd (mLag + 2) spec.dFast) spec.dGate := by
        rw [← spec.add_assoc, spec.add_comm spec.dFast (spec.iterAdd (mLag + 1) spec.dFast),
            ← spec.iterAdd_succ (mLag + 1) spec.dFast]
      exact hEqFast ▸ h1
    exact spec.scale.add_le_add hFastIter (spec.scale.le_refl (scaleTotalObsTerm spec))
  refine ⟨hKern, hOrb, hSave, ?_⟩
  intro spec_alt hSc hFl hLg hDf hDh hDg hIa excess hObs
  rcases spec with ⟨scale, floor, lag, dFast, dHold, dSafe, dGate, renewSafe,
    obsBurden, ifaceDraw, disturbDraw, stepRes, iterAdd, add_comm, add_assoc,
    iterAdd_zero, iterAdd_succ, iterAdd_add_le, iterAdd_mono, step_preserves, step_consume,
    dFast_nn, dHold_nn, dGate_nn, obs_nn, iface_nn, disturb_nn⟩
  rcases spec_alt with ⟨scale', floor', lag', dFast', dHold', dGate', renewSafe',
    obsBurden', ifaceDraw', disturbDraw', stepRes', iterAdd', add_comm', add_assoc',
    iterAdd_zero', iterAdd_succ', iterAdd_add_le', iterAdd_mono', step_preserves', step_consume',
    dFast_nn', dHold_nn', dGate_nn', obs_nn', iface_nn', disturb_nn'⟩
  dsimp only at hSc hFl hLg hDf hDh hDg hIa
  subst hSc hFl hLg hDf hDh hDg hIa
  dsimp only [scaleHoldTotalDraw] at hObs ⊢
  rw [add_assoc]
  exact scale'.add_le_add (scale'.le_refl _) hObs

theorem scaleHoldTotalDraw_mono_of_obs {V : Type} (spec spec_alt : OrderedFlowSpec V)
    (excess : V)
    (hSc : spec_alt.scale = spec.scale)
    (hLg : spec_alt.lag = spec.lag) (hDf : spec_alt.dFast = spec.dFast)
    (hDh : spec_alt.dHold = spec.dHold) (hDg : spec_alt.dGate = spec.dGate)
    (hIa : spec_alt.iterAdd = spec.iterAdd)
    (hObs : spec.scale.le (spec.scale.add (scaleTotalObsTerm spec) excess) (scaleTotalObsTerm spec_alt)) :
    spec.scale.le (spec.scale.add (scaleHoldTotalDraw spec) excess) (scaleHoldTotalDraw spec_alt) := by
  have hPref :
      spec_alt.scale.add
        (spec_alt.scale.add spec_alt.dFast
          (spec_alt.scale.add (spec_alt.iterAdd (spec_alt.lag - 1) spec_alt.dHold) spec_alt.dGate))
        (scaleTotalObsTerm spec_alt) =
      spec.scale.add
        (spec.scale.add spec.dFast
          (spec.scale.add (spec.iterAdd (spec.lag - 1) spec.dHold) spec.dGate))
        (scaleTotalObsTerm spec_alt) := by
    rw [hSc, hLg, hDf, hDh, hDg, hIa]
  change spec.scale.le (spec.scale.add (scaleHoldTotalDraw spec) excess)
    (spec_alt.scale.add
      (spec_alt.scale.add spec_alt.dFast
        (spec_alt.scale.add (spec_alt.iterAdd (spec_alt.lag - 1) spec_alt.dHold) spec_alt.dGate))
      (scaleTotalObsTerm spec_alt))
  rw [hPref]
  change spec.scale.le
    (spec.scale.add
      (spec.scale.add
        (spec.scale.add spec.dFast
          (spec.scale.add (spec.iterAdd (spec.lag - 1) spec.dHold) spec.dGate))
        (scaleTotalObsTerm spec))
      excess)
    (spec.scale.add
      (spec.scale.add spec.dFast
        (spec.scale.add (spec.iterAdd (spec.lag - 1) spec.dHold) spec.dGate))
      (scaleTotalObsTerm spec_alt))
  rw [spec.add_assoc]
  exact spec.scale.add_le_add (spec.scale.le_refl _) hObs

theorem scale_floor_le_add_nonneg {V : Type} (spec : OrderedFlowSpec V) {rem : V}
    (hRem : spec.scale.le spec.scale.zero rem) :
    spec.scale.le spec.floor (spec.scale.add spec.floor rem) := by
  have h := spec.scale.add_le_add (spec.scale.le_refl spec.floor) hRem
  rwa [spec.scale.add_zero] at h

theorem scaleHoldPhase_at_lag_drain {V : Type} (spec : OrderedFlowSpec V)
    (hConsumeRev : ∀ r b d : V,
      spec.scale.le spec.floor b →
      spec.scale.le b (spec.stepRes r spec.scale.zero d) →
      spec.scale.le (spec.scale.add b d) r) :
    ∀ (k : Nat) (res : V),
      spec.scale.le spec.floor
        (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_1, k + 1, res⟩ (k + 1)).res →
      spec.scale.le
        (spec.scale.add spec.floor
          (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
            (scaleTotalObsTerm spec)))
        res
  | 0, res, hFl => by
    have hStep : (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_1, 1, res⟩ 1).res =
        spec.stepRes res spec.scale.zero
          (spec.scale.add (spec.scale.add spec.dHold spec.dGate) (scaleTotalObsTerm spec)) := rfl
    rw [hStep] at hFl
    have h1 : spec.iterAdd 1 spec.dHold = spec.dHold := by
      rw [spec.iterAdd_succ 0 spec.dHold, spec.iterAdd_zero, spec.scale.zero_add]
    rw [h1]
    exact hConsumeRev res spec.floor
      (spec.scale.add (spec.scale.add spec.dHold spec.dGate) (scaleTotalObsTerm spec))
      (spec.scale.le_refl spec.floor) hFl
  | k + 1, res, hFl => by
    rw [scaleFlowOrbit_shift] at hFl
    have hStepEq : scaleHoldStep spec ⟨f3_1, k + 2, res⟩ =
        ⟨f3_1, k + 1, spec.stepRes res spec.scale.zero spec.dHold⟩ := rfl
    rw [hStepEq] at hFl
    have hRec := scaleHoldPhase_at_lag_drain spec hConsumeRev k
      (spec.stepRes res spec.scale.zero spec.dHold) hFl
    have hRemNN : spec.scale.le spec.scale.zero
        (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
          (scaleTotalObsTerm spec)) :=
      scale_add_nonneg spec.scale
        (scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec spec.dHold_nonneg (k + 1)) spec.dGate_nonneg)
        (scaleTotalObsTerm_nonneg spec)
    have hBound := hConsumeRev res
      (spec.scale.add spec.floor
        (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
          (scaleTotalObsTerm spec)))
      spec.dHold (scale_floor_le_add_nonneg spec hRemNN) hRec
    have hRearr : spec.scale.add
        (spec.scale.add spec.floor
          (spec.scale.add (spec.scale.add (spec.iterAdd (k + 1) spec.dHold) spec.dGate)
            (scaleTotalObsTerm spec)))
        spec.dHold =
        spec.scale.add spec.floor
          (spec.scale.add
            (spec.scale.add (spec.iterAdd (k + 2) spec.dHold) spec.dGate)
            (scaleTotalObsTerm spec)) := by
      rw [spec.add_assoc spec.floor _ spec.dHold,
          spec.add_assoc _ (scaleTotalObsTerm spec) spec.dHold,
          spec.add_comm (scaleTotalObsTerm spec) spec.dHold,
          ← spec.add_assoc _ spec.dHold (scaleTotalObsTerm spec),
          spec.add_assoc (spec.iterAdd (k + 1) spec.dHold) spec.dGate spec.dHold,
          spec.add_comm spec.dGate spec.dHold,
          ← spec.add_assoc (spec.iterAdd (k + 1) spec.dHold) spec.dHold spec.dGate,
          ← spec.iterAdd_succ (k + 1) spec.dHold]
    exact hRearr ▸ hBound

theorem scaleHold_at_lag_breach {V : Type} (spec : OrderedFlowSpec V) (res₀ : V)
    (hLag : 2 ≤ spec.lag)
    (hConsumeRev : ∀ r b d : V,
      spec.scale.le spec.floor b →
      spec.scale.le b (spec.stepRes r spec.scale.zero d) →
      spec.scale.le (spec.scale.add b d) r)
    (hNotHead : ¬ spec.scale.le (spec.scale.add spec.floor (scaleHoldTotalDraw spec)) res₀) :
    ¬ spec.scale.le spec.floor
        (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, spec.lag, res₀⟩ spec.lag).res ∧
    ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec))
        (fun st => spec.scale.le spec.floor st.res) ⟨f3_0, spec.lag, res₀⟩ := by
  obtain ⟨mLag, hmLag⟩ := le_dest hLag
  have hLagEq : spec.lag = mLag + 2 := hmLag.trans (Nat.add_comm 2 mLag)
  have hLagSub : spec.lag - 1 = mLag + 1 := by rw [hLagEq]; rfl
  have hNotOrb : ¬ spec.scale.le spec.floor
      (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, spec.lag, res₀⟩ spec.lag).res := by
    intro hFl
    rw [hLagEq, scaleFlowOrbit_shift] at hFl
    have hStep0 : scaleHoldStep spec ⟨f3_0, mLag + 2, res₀⟩ =
        ⟨f3_1, mLag + 1, spec.stepRes res₀ spec.scale.zero spec.dFast⟩ := rfl
    rw [hStep0] at hFl
    have hRec := scaleHoldPhase_at_lag_drain spec hConsumeRev mLag
      (spec.stepRes res₀ spec.scale.zero spec.dFast) hFl
    have hRemNN : spec.scale.le spec.scale.zero
        (spec.scale.add (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate)
          (scaleTotalObsTerm spec)) :=
      scale_add_nonneg spec.scale
        (scale_add_nonneg spec.scale (scale_iterAdd_nonneg spec spec.dHold_nonneg (mLag + 1)) spec.dGate_nonneg)
        (scaleTotalObsTerm_nonneg spec)
    have hBound := hConsumeRev res₀
      (spec.scale.add spec.floor
        (spec.scale.add (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate)
          (scaleTotalObsTerm spec)))
      spec.dFast (scale_floor_le_add_nonneg spec hRemNN) hRec
    have hRearr : spec.scale.add
        (spec.scale.add spec.floor
          (spec.scale.add (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate)
            (scaleTotalObsTerm spec)))
        spec.dFast =
        spec.scale.add spec.floor (scaleHoldTotalDraw spec) := by
      change spec.scale.add
          (spec.scale.add spec.floor
            (spec.scale.add (spec.scale.add (spec.iterAdd (mLag + 1) spec.dHold) spec.dGate)
              (scaleTotalObsTerm spec)))
          spec.dFast =
        spec.scale.add spec.floor
          (spec.scale.add
            (spec.scale.add spec.dFast
              (spec.scale.add (spec.iterAdd (spec.lag - 1) spec.dHold) spec.dGate))
            (scaleTotalObsTerm spec))
      rw [hLagSub,
          spec.add_assoc spec.floor _ spec.dFast,
          spec.add_comm _ spec.dFast,
          ← spec.add_assoc spec.dFast _ (scaleTotalObsTerm spec),
          ← spec.add_assoc]
    exact hNotHead (hRearr ▸ hBound)
  exact ⟨hNotOrb, fun hK => hNotOrb (kernel_scaleFlowOrbit (scaleHoldStep spec)
    (fun st => spec.scale.le spec.floor st.res) spec.lag ⟨f3_0, spec.lag, res₀⟩ hK)⟩

theorem scale_disturbance_breaks_headroom {V : Type} (spec spec_alt : OrderedFlowSpec V) (res₀ : V)
    (excess : V)
    (hLag : 2 ≤ spec.lag)
    (hSc : spec_alt.scale = spec.scale) (hFl : spec_alt.floor = spec.floor)
    (hLg : spec_alt.lag = spec.lag) (hDf : spec_alt.dFast = spec.dFast)
    (hDh : spec_alt.dHold = spec.dHold) (hDg : spec_alt.dGate = spec.dGate)
    (hIa : spec_alt.iterAdd = spec.iterAdd)
    (hObs : spec.scale.le (spec.scale.add (scaleTotalObsTerm spec) excess) (scaleTotalObsTerm spec_alt))
    (hConsumeRev : ∀ r b d : V,
      spec_alt.scale.le spec_alt.floor b →
      spec_alt.scale.le b (spec_alt.stepRes r spec_alt.scale.zero d) →
      spec_alt.scale.le (spec_alt.scale.add b d) r)
    (hBreak : ¬ spec.scale.le (spec.scale.add spec.floor (spec.scale.add (scaleHoldTotalDraw spec) excess)) res₀) :
    ¬ spec_alt.scale.le (spec_alt.scale.add spec_alt.floor (scaleHoldTotalDraw spec_alt)) res₀ ∧
    ¬ spec_alt.scale.le spec_alt.floor
        (scaleFlowOrbit (scaleHoldStep spec_alt) ⟨f3_0, spec_alt.lag, res₀⟩ spec_alt.lag).res ∧
    ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_alt))
        (fun st => spec_alt.scale.le spec_alt.floor st.res) ⟨f3_0, spec_alt.lag, res₀⟩ := by
  have hDrawMono := scaleHoldTotalDraw_mono_of_obs spec spec_alt excess hSc hLg hDf hDh hDg hIa hObs
  have hNotAltHead :
      ¬ spec_alt.scale.le (spec_alt.scale.add spec_alt.floor (scaleHoldTotalDraw spec_alt)) res₀ := by
    intro hOk
    rw [hSc, hFl] at hOk
    have hLe : spec.scale.le (spec.scale.add spec.floor (spec.scale.add (scaleHoldTotalDraw spec) excess)) res₀ :=
      spec.scale.le_trans (spec.scale.add_le_add (spec.scale.le_refl spec.floor) hDrawMono) hOk
    exact hBreak hLe
  have hLagAlt : 2 ≤ spec_alt.lag := hLg.symm ▸ hLag
  obtain ⟨hOrbBreach, hNotKern⟩ := scaleHold_at_lag_breach spec_alt res₀ hLagAlt hConsumeRev hNotAltHead
  exact ⟨hNotAltHead, hOrbBreach, hNotKern⟩

def natFlowSpec (fp : FlowParams) (obsBurden ifaceDraw disturbDraw : Nat) : OrderedFlowSpec Nat where
  scale := Viability.natOrderedScale
  floor := fp.floor
  lag := fp.lag
  dFast := fp.dFast
  dHold := fp.dHold
  dSafe := fp.dSafe
  dGate := fp.dGate
  renewSafe := fp.renewSafe
  obsBurden := obsBurden
  ifaceDraw := ifaceDraw
  disturbDraw := disturbDraw
  stepRes r renew draw := (r + renew) - draw
  iterAdd n d := n * d
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  iterAdd_zero d := Nat.zero_mul d
  iterAdd_succ n d := Nat.succ_mul n d
  iterAdd_add_le n a b := Nat.le_of_eq (CoreHelpers.mul_add_nat n a b).symm
  iterAdd_mono n {_ _} hab := Nat.mul_le_mul_left n hab
  step_preserves _r b _renew draw hBal hb :=
    Naturals.le_sub_of_add_le (Nat.add_comm b draw ▸ Nat.add_le_add hb hBal)
  step_consume _r rem d hSum :=
    Naturals.le_sub_of_add_le (Nat.add_comm rem d ▸ hSum)
  dFast_nonneg := Nat.zero_le _
  dHold_nonneg := Nat.zero_le _
  dGate_nonneg := Nat.zero_le _
  obs_nonneg := Nat.zero_le _
  iface_nonneg := Nat.zero_le _
  disturb_nonneg := Nat.zero_le _

theorem natFlowSpec_consumeRev (fp : FlowParams) (obsBurden ifaceDraw disturbDraw : Nat)
    (hFloor : 0 < fp.floor) :
    let spec := natFlowSpec fp obsBurden ifaceDraw disturbDraw
    ∀ r b d : Nat, spec.scale.le spec.floor b →
      spec.scale.le b (spec.stepRes r spec.scale.zero d) →
      spec.scale.le (spec.scale.add b d) r := by
  intro spec r b d hb hStep
  exact add_le_of_pos_le_sub (Nat.lt_of_lt_of_le hFloor hb) hStep

theorem nat_flow_via_ordered_spec (fp : FlowParams) (res₀ obsBurden ifaceDraw disturbDraw : Nat)
    (hLag : 2 ≤ fp.lag) (hSafe : fp.dSafe ≤ fp.renewSafe)
    (hHoldLt : fp.dHold < fp.dFast)
    (hHead : fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate) +
      (obsBurden + (ifaceDraw + disturbDraw))) ≤ res₀) :
    let spec := natFlowSpec fp obsBurden ifaceDraw disturbDraw
    Viability.Kernel (scaleFlowProcess (scaleHoldStep spec))
      (fun st => fp.floor ≤ st.res) ⟨f3_0, fp.lag, res₀⟩ ∧
    (∀ t : Nat, fp.floor ≤
      (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, fp.lag, res₀⟩ t).res) ∧
    scaleHoldTotalDraw spec + (fp.lag - 1) * (fp.dFast - fp.dHold) ≤
      scaleSteerTotalDraw spec := by
  intro spec
  have hMain := scale_inhibitory_hold_widens_headroom spec res₀ hLag hSafe hHead
  have hDelta : fp.dHold + (fp.dFast - fp.dHold) ≤ fp.dFast :=
    Nat.le_of_eq (Naturals.add_sub_of_le (Nat.le_of_lt hHoldLt))
  exact ⟨hMain.1, hMain.2.1, hMain.2.2.1 (fp.dFast - fp.dHold) hDelta⟩

end ParametricCrossSubstrate

/-! ## 9. Wave 3A — Downward Skill Compilation (`観 → 習`) vs. Ossification -/

theorem skill_compilation_amortizes_deliberation_and_tripwire_prevents_ossification
    (fpShift : FlowParams) (res₀ renewal delibUpkeep compiledUpkeep tripwireUpkeep
      compileOutlay mismatchDraw : Nat)
    (hFloor : 0 < fpShift.floor)
    (hLag : 2 ≤ fpShift.lag)
    (hHoldLt : fpShift.dHold < fpShift.dFast)
    (hSafe : fpShift.dSafe ≤ fpShift.renewSafe)
    (hDelibDrain : renewal < delibUpkeep)
    (hTripwireBal : compiledUpkeep + tripwireUpkeep ≤ renewal)
    (hShiftCrash : renewal < compiledUpkeep + mismatchDraw)
    (hCompileHead :
      fpShift.floor + (compileOutlay + (fpShift.dFast + ((fpShift.lag - 1) * fpShift.dHold + fpShift.dGate))) ≤ res₀) :
    (∃ t : Nat,
      t ≤ (res₀ - fpShift.floor) / (delibUpkeep - renewal) + 1 ∧
      innerMetabolicOrbit res₀ renewal delibUpkeep t < fpShift.floor) ∧
    (∀ T : Nat,
      res₀ - compileOutlay ≤
        innerMetabolicOrbit (res₀ - compileOutlay) renewal (compiledUpkeep + tripwireUpkeep) T ∧
      fpShift.floor ≤
        innerMetabolicOrbit (res₀ - compileOutlay) renewal (compiledUpkeep + tripwireUpkeep) T) ∧
    (∃ t : Nat,
      t ≤ ((res₀ - compileOutlay) - fpShift.floor) / ((compiledUpkeep + mismatchDraw) - renewal) + 1 ∧
      innerMetabolicOrbit (res₀ - compileOutlay) renewal (compiledUpkeep + mismatchDraw) t < fpShift.floor) ∧
    (∀ T : Nat,
      let rAtShift :=
        innerMetabolicOrbit (res₀ - compileOutlay) renewal (compiledUpkeep + tripwireUpkeep) T
      Viability.Kernel (flowProcess (inhibitoryHoldStep fpShift))
        (fun st => fpShift.floor ≤ st.res) (initFlowState fpShift rAtShift)) := by
  let holdDraw := fpShift.dFast + ((fpShift.lag - 1) * fpShift.dHold + fpShift.dGate)
  have hPostCompileHead : fpShift.floor + holdDraw ≤ res₀ - compileOutlay := by
    have h1 : compileOutlay + (fpShift.floor + holdDraw) ≤ res₀ := by
      change fpShift.floor + (compileOutlay + holdDraw) ≤ res₀ at hCompileHead
      rw [← Nat.add_assoc fpShift.floor compileOutlay holdDraw,
          Nat.add_comm fpShift.floor compileOutlay, Nat.add_assoc] at hCompileHead
      exact hCompileHead
    exact Naturals.le_sub_of_add_le (Nat.add_comm (fpShift.floor + holdDraw) _ ▸ h1)
  have hFloorPost : fpShift.floor ≤ res₀ - compileOutlay :=
    Nat.le_trans (Nat.le_add_right fpShift.floor holdDraw) hPostCompileHead
  have hStationary := innerMetabolic_viable_of_within_renewal fpShift.floor (res₀ - compileOutlay)
    renewal (compiledUpkeep + tripwireUpkeep) hFloorPost hTripwireBal
  obtain ⟨tDelib, htDelibLe, htDelibLt⟩ :=
    sharedPool_uncond_breaches ⟨fpShift.floor, res₀, renewal, delibUpkeep, 0, 0⟩ hFloor hDelibDrain
  rw [← innerMetabolicOrbit_eq_sharedOrbitUncond fpShift.floor res₀ renewal delibUpkeep tDelib] at htDelibLt
  obtain ⟨tOss, htOssLe, htOssLt⟩ :=
    sharedPool_uncond_breaches
      ⟨fpShift.floor, res₀ - compileOutlay, renewal, compiledUpkeep + mismatchDraw, 0, 0⟩
      hFloor hShiftCrash
  rw [← innerMetabolicOrbit_eq_sharedOrbitUncond fpShift.floor (res₀ - compileOutlay)
      renewal (compiledUpkeep + mismatchDraw) tOss] at htOssLt
  refine ⟨⟨tDelib, htDelibLe, htDelibLt⟩, hStationary.2, ⟨tOss, htOssLe, htOssLt⟩, fun T => ?_⟩
  have hGe := Nat.le_trans hPostCompileHead (hStationary.2 T).1
  exact ((inhibitory_hold_strictly_widens_steerable_headroom fpShift
    (innerMetabolicOrbit (res₀ - compileOutlay) renewal (compiledUpkeep + tripwireUpkeep) T)
    hFloor hLag hHoldLt hSafe).1.1).mpr hGe

/-! ## 10. Wave 3B — Guardian-Free Mutual Co-Regulation (Echo Chamber vs. Bootstrap) -/

def peerCanUnlock (κc κo : Nat) (pos : 0 < κo) (xPeer : RuleCapture.CarrierCounts) : Bool :=
  !(Nat.ble (ChoiceCountCapture.weighted κc κo pos xPeer xPeer).other
            (ChoiceCountCapture.weighted κc κo pos xPeer xPeer).carrier)

def peerCoregTrajectory (κc κo : Nat) (pos : 0 < κo)
    (xSelf xPeer : RuleCapture.CarrierCounts) (K : Nat) (reads : Nat → Bool) (t : Nat) :
    RuleCapture.CarrierCounts × RuleCapture.CarrierCounts :=
  if peerCanUnlock κc κo pos xPeer then
    coregTrajectory κc κo pos xSelf K reads t
  else
    Pace.paced ChoiceCountCapture.choose (ChoiceCountCapture.weighted κc κo pos) reads
      (xSelf, ChoiceCountCapture.weighted κc κo pos xSelf xSelf) t

def peerCoregFocus (κc κo : Nat) (pos : 0 < κo)
    (xSelf xPeer : RuleCapture.CarrierCounts) (K : Nat) (reads : Nat → Bool) (t : Nat) : Bool :=
  Nat.ble (peerCoregTrajectory κc κo pos xSelf xPeer K reads t).2.other
          (peerCoregTrajectory κc κo pos xSelf xPeer K reads t).2.carrier

theorem guardian_free_mutual_coregulation_echo_vs_bootstrap
    {κc κo : Nat} (pos : 0 < κo)
    {xA1 xA2 xB1 xB2 : RuleCapture.CarrierCounts}
    (hA1Lock : κo * xA1.other ≤ κc * xA1.carrier)
    (hA2Free : κc * xA2.carrier < κo * xA2.other)
    (hB1Free : κc * xB1.carrier < κo * xB1.other)
    (hB2Lock : κo * xB2.other ≤ κc * xB2.carrier)
    (K : Nat) (readsA readsB : Nat → Bool)
    (hCrossA1 : κc * xA1.carrier < κo * (xA1.other + K))
    (hCrossB2 : κc * xB2.carrier < κo * (xB2.other + K)) :
    (∀ (y1 y2 : RuleCapture.CarrierCounts),
      κo * y1.other ≤ κc * y1.carrier →
      κo * y2.other ≤ κc * y2.carrier →
      ∀ (K_any t : Nat),
        peerCoregFocus κc κo pos y1 y2 K_any readsA t = true ∧
        peerCoregFocus κc κo pos y2 y1 K_any readsB t = true) ∧
    (∀ t : Nat,
      habitFocus κc κo pos xA1 readsA t = true ∧
      habitFocus κc κo pos xB2 readsB t = true) ∧
    (∀ u : Nat,
      peerCoregFocus κc κo pos xA1 xB1 K readsA (K + u) = false ∧
      habitFocus κc κo pos xB1 readsB u = false ∧
      habitFocus κc κo pos xA2 readsA u = false ∧
      peerCoregFocus κc κo pos xB2 xA2 K readsB (K + u) = false) := by
  have hEcho : ∀ (y1 y2 : RuleCapture.CarrierCounts),
      κo * y1.other ≤ κc * y1.carrier →
      κo * y2.other ≤ κc * y2.carrier →
      ∀ (K_any t : Nat),
        peerCoregFocus κc κo pos y1 y2 K_any readsA t = true ∧
        peerCoregFocus κc κo pos y2 y1 K_any readsB t = true := by
    intro y1 y2 hy1 hy2 K_any t
    have hBle2 : Nat.ble (ChoiceCountCapture.weighted κc κo pos y2 y2).other
        (ChoiceCountCapture.weighted κc κo pos y2 y2).carrier = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr hy2
    have hNoUnlock2 : peerCanUnlock κc κo pos y2 = false := by
      unfold peerCanUnlock
      rw [hBle2]
      rfl
    have hBle1 : Nat.ble (ChoiceCountCapture.weighted κc κo pos y1 y1).other
        (ChoiceCountCapture.weighted κc κo pos y1 y1).carrier = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr hy1
    have hNoUnlock1 : peerCanUnlock κc κo pos y1 = false := by
      unfold peerCanUnlock
      rw [hBle1]
      rfl
    refine ⟨?_, ?_⟩
    · unfold peerCoregFocus peerCoregTrajectory
      rw [hNoUnlock2, if_neg (fun ht => Bool.noConfusion ht)]
      exact (sensitized_habit_hijacks_attention_and_starves_rival pos hy1 readsA).1 t
    · unfold peerCoregFocus peerCoregTrajectory
      rw [hNoUnlock1, if_neg (fun ht => Bool.noConfusion ht)]
      exact (sensitized_habit_hijacks_attention_and_starves_rival pos hy2 readsB).1 t
  have hSolo : ∀ t : Nat,
      habitFocus κc κo pos xA1 readsA t = true ∧
      habitFocus κc κo pos xB2 readsB t = true :=
    fun t => ⟨(sensitized_habit_hijacks_attention_and_starves_rival pos hA1Lock readsA).1 t,
              (sensitized_habit_hijacks_attention_and_starves_rival pos hB2Lock readsB).1 t⟩
  have hUnlockB1 : peerCanUnlock κc κo pos xB1 = true := by
    unfold peerCanUnlock ChoiceCountCapture.weighted
    dsimp only
    rw [(CoreHelpers.natBle_false_iff _ _).mpr hB1Free]
    rfl
  have hUnlockA2 : peerCanUnlock κc κo pos xA2 = true := by
    unfold peerCanUnlock ChoiceCountCapture.weighted
    dsimp only
    rw [(CoreHelpers.natBle_false_iff _ _).mpr hA2Free]
    rfl
  refine ⟨hEcho, hSolo, fun u => ?_⟩
  have hA1Post : peerCoregFocus κc κo pos xA1 xB1 K readsA (K + u) = false := by
    unfold peerCoregFocus peerCoregTrajectory
    rw [hUnlockB1, if_pos rfl]
    change coregFocus κc κo pos xA1 K readsA (K + u) = false
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := pos) (x := scaffoldCounts xA1 K)
        hCrossA1 readsA u).1
  have hB2Post : peerCoregFocus κc κo pos xB2 xA2 K readsB (K + u) = false := by
    unfold peerCoregFocus peerCoregTrajectory
    rw [hUnlockA2, if_pos rfl]
    change coregFocus κc κo pos xB2 K readsB (K + u) = false
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := pos) (x := scaffoldCounts xB2 K)
        hCrossB2 readsB u).1
  exact ⟨hA1Post,
    (desensitized_habit_releases_attention_to_rival pos hB1Free readsB).1 u,
    (desensitized_habit_releases_attention_to_rival pos hA2Free readsA).1 u,
    hB2Post⟩

/-! ## 11. Wave 3C — Multi-Step `k`-Horizon Trajectory Synthesis (Delayed Traps) -/

def trajectorySignature {X Act : Type} (P : Plant X Act) (O : Partition X) :
    List Act → X → Nat
  | [], x => O.obs x
  | a :: as, x =>
    pairCode (pairCode (O.obs x) (P.stepDraw x a))
             (trajectorySignature P O as (P.next x a))

def synthesizeTrajectoryProbe {X Act : Type} (P : Plant X Act) (O : Partition X)
    (word : List Act) (perStepDraw : Nat) : Probe X :=
  ⟨trajectorySignature P O word, word.length * perStepDraw⟩

def delayedTrapPlant : Plant (Fin 3) Bool where
  next x a :=
    match x.val with
    | 0 => f3_0
    | 1 =>
      match a with
      | false => f3_2
      | true => f3_1
    | _ => f3_2
  stepDraw x a :=
    match x.val with
    | 0 =>
      match a with
      | false => 0
      | true => 1
    | 1 =>
      match a with
      | false => 0
      | true => 0
    | _ =>
      match a with
      | false => 1
      | true => 0
  renewal _ _ := 2
  infeasible _ _ := false
  floor := 1

def delayedO₀ : Partition (Fin 3) := ⟨fun _ => 0, 1⟩
def delayedIfaceZero : Partition (Fin 3) → Nat := fun _ => 0
def pDelayed1 : Probe (Fin 3) := synthesizeResidualProbe delayedTrapPlant delayedO₀ false 1
def pDelayed2 : Probe (Fin 3) := synthesizeTrajectoryProbe delayedTrapPlant delayedO₀ [false, false] 1
def oDelayedFine : Partition (Fin 3) := splitBy delayedO₀ pDelayed2

def delayedReading (st : ClosedState (Fin 3)) (s : Fin 3) : Nat := st.O.obs s
def delayedAcceptable (s : Fin 3) (a : Bool) : Prop :=
  (match s.val with | 0 => false | _ => true) = a
def delayedExecutable (st : ClosedState (Fin 3)) (_ : Bool) : Prop :=
  delayedTrapPlant.floor ≤ st.res

theorem multi_step_trajectory_synthesis_resolves_delayed_trap {X Act : Type}
    (P : Plant X Act) (xs : List X) (O₀ : Partition X)
    (word : List Act) (perStepDraw : Nat)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ xs)
    (hSameObs : O₀.obs x₁ = O₀.obs x₂)
    (hTrajDiv : trajectorySignature P O₀ word x₁ ≠ trajectorySignature P O₀ word x₂) :
    CandidateSplitProposal O₀ (synthesizeTrajectoryProbe P O₀ word perStepDraw) x₁ x₂ ∧
    classCount xs O₀ < classCount xs (splitBy O₀ (synthesizeTrajectoryProbe P O₀ word perStepDraw)) ∧
    (pDelayed1.read f3_0 = pDelayed1.read f3_1 ∧
     pDelayed2.read f3_0 ≠ pDelayed2.read f3_1 ∧
     RefineAdmissible xs3 acts2 delayedTrapPlant.stepDebit delayedIfaceZero 1 delayedO₀ 4 pDelayed2 ∧
     ¬ RefineAdmissible xs3 acts2 delayedTrapPlant.stepDebit delayedIfaceZero 1 delayedO₀ 2 pDelayed2 ∧
     OpenedCorrection.OpensAlong
       (closedLoopProcess delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false)
       delayedReading delayedAcceptable delayedExecutable
       (initClosedState delayedO₀ f3_1 4)
       (closedLoopStep delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false
         (initClosedState delayedO₀ f3_1 4))) := by
  let p := synthesizeTrajectoryProbe P O₀ word perStepDraw
  have hDiffO : (splitBy O₀ p).obs x₁ ≠ (splitBy O₀ p).obs x₂ :=
    fun hEq => hTrajDiv (pairCode_inj hEq).2
  have hCount := classCount_lt_of_refines_split (splitBy_refines xs O₀ p) hx₁ hx₂ hSameObs hDiffO
  have hAdm4 : RefineAdmissible xs3 acts2 delayedTrapPlant.stepDebit delayedIfaceZero 1 delayedO₀ 4 pDelayed2 :=
    (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mp (by decide)
  have hNotAdm2 : ¬ RefineAdmissible xs3 acts2 delayedTrapPlant.stepDebit delayedIfaceZero 1 delayedO₀ 2 pDelayed2 := by
    intro hAdm
    have hT := (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mpr hAdm
    exact absurd hT (by decide)
  let st₀ := initClosedState delayedO₀ f3_1 4
  let st₁ := closedLoopStep delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false st₀
  have hUncorr : ¬ OpenedCorrection.Correctable delayedReading delayedAcceptable delayedExecutable st₀ := by
    intro ⟨π, hFits⟩
    have h0 : false = π 0 := (hFits f3_0).1
    have h1 : true = π 0 := (hFits f3_1).1
    exact Bool.noConfusion (h0.trans h1.symm)
  have hSt1Eq : st₁.O = oDelayedFine ∧ st₁.res = 4 := by
    have hObs0 : delayedO₀.obs f3_1 = 0 := rfl
    have hSel : selectProbe xs3 acts2 delayedTrapPlant.stepDebit delayedIfaceZero
        delayedTrapPlant.floor delayedO₀ [pDelayed2] [⟨0, 4, none⟩] = some (0, pDelayed2) := rfl
    show (closedLoopStep delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false
      (initClosedState delayedO₀ f3_1 4)).O = oDelayedFine ∧
      (closedLoopStep delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false
        (initClosedState delayedO₀ f3_1 4)).res = 4
    unfold closedLoopStep initClosedState
    rw [hObs0]
    dsimp only [latestObsClass]
    rw [hSel]
    exact ⟨rfl, by decide⟩
  have hCorr : OpenedCorrection.Correctable delayedReading delayedAcceptable delayedExecutable st₁ := by
    refine ⟨fun o => !(Nat.beq o 0), fun s => ?_⟩
    unfold delayedReading delayedAcceptable delayedExecutable
    rw [hSt1Eq.1, hSt1Eq.2]
    rcases s with ⟨v, hv⟩
    cases v with
    | zero =>
      change (match f3_0.val with | 0 => false | _ => true) = !(Nat.beq (oDelayedFine.obs f3_0) 0) ∧
        delayedTrapPlant.floor ≤ 4
      exact ⟨by decide, by decide⟩
    | succ v1 =>
      cases v1 with
      | zero =>
        change (match f3_1.val with | 0 => false | _ => true) = !(Nat.beq (oDelayedFine.obs f3_1) 0) ∧
          delayedTrapPlant.floor ≤ 4
        exact ⟨by decide, by decide⟩
      | succ v2 =>
        cases v2 with
        | zero =>
          change (match f3_2.val with | 0 => false | _ => true) = !(Nat.beq (oDelayedFine.obs f3_2) 0) ∧
            delayedTrapPlant.floor ≤ 4
          exact ⟨by decide, by decide⟩
        | succ v3 =>
          exact absurd hv (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le v3)))))
  have hTrace : Generative.Trace
      (closedLoopProcess delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false)
      st₀ [()] st₁ :=
    .cons ⟨trivial, rfl⟩ (.nil st₁)
  exact ⟨⟨hSameObs, hTrajDiv⟩, hCount,
    ⟨rfl, by decide, hAdm4, hNotAdm2, ⟨[()], hTrace⟩, hUncorr, hCorr⟩⟩

/-! ## 12. Wave 4 — Collective Network Wisdom Propagation vs. Flat Majority Lock -/

def pooledSocietyCounts (x₀ : RuleCapture.CarrierCounts)
    (rest : List RuleCapture.CarrierCounts) : RuleCapture.CarrierCounts :=
  ⟨x₀.carrier + total rest RuleCapture.CarrierCounts.carrier,
   x₀.other + total rest RuleCapture.CarrierCounts.other,
   Nat.lt_of_lt_of_le x₀.other_pos (Nat.le_add_right x₀.other _)⟩

def anyNode : List Nat → (Nat → Bool) → Bool
  | [] => fun _ => false
  | u :: us => fun p => p u || anyNode us p

theorem anyNode_true_of_mem (p : Nat → Bool) (xs : List Nat) {u : Nat}
    (hMem : u ∈ xs) (hp : p u = true) : anyNode xs p = true := by
  induction xs with
  | nil => cases hMem
  | cons x tail ih =>
    unfold anyNode
    rcases ListTests.mem_cons_iff.mp hMem with rfl | hTail
    · rw [hp]
      rfl
    · rw [ih hTail]
      cases p x <;> rfl

def networkUnlockedAt (adj : Nat → List Nat) (seed : Nat → Bool) : Nat → Nat → Bool
  | 0 => seed
  | d + 1 => fun v =>
    networkUnlockedAt adj seed d v ||
      anyNode (adj v) (fun u => networkUnlockedAt adj seed d u)

theorem networkUnlockedAt_mono (adj : Nat → List Nat) (seed : Nat → Bool)
    (d v : Nat) (h : networkUnlockedAt adj seed d v = true) :
    networkUnlockedAt adj seed (d + 1) v = true := by
  unfold networkUnlockedAt
  rw [h]
  rfl

theorem networkUnlockedAt_step_edge (adj : Nat → List Nat) (seed : Nat → Bool)
    (d u v : Nat) (hInAdj : u ∈ adj v) (hU : networkUnlockedAt adj seed d u = true) :
    networkUnlockedAt adj seed (d + 1) v = true := by
  unfold networkUnlockedAt
  have hAny : anyNode (adj v) (fun w => networkUnlockedAt adj seed d w) = true :=
    anyNode_true_of_mem (fun w => networkUnlockedAt adj seed d w) (adj v) hInAdj hU
  rw [hAny]
  cases networkUnlockedAt adj seed d v <;> rfl

def networkNodeFocus (κc κo : Nat) (pos : 0 < κo)
    (adj : Nat → List Nat) (xOf : Nat → RuleCapture.CarrierCounts)
    (K hops v : Nat) (reads : Nat → Bool) (t : Nat) : Bool :=
  if networkUnlockedAt adj (fun u => peerCanUnlock κc κo pos (xOf u)) hops v then
    coregFocus κc κo pos (xOf v) K reads t
  else
    habitFocus κc κo pos (xOf v) reads t

def ringAdj3 (v : Nat) : List Nat :=
  match v with
  | 0 => [2]
  | 1 => [0]
  | _ + 2 => [1]

def specialistCounts3 (dom v : Nat) : RuleCapture.CarrierCounts :=
  if Nat.beq dom v then ChoiceCountCapture.Witness.even else deepLockedCounts

def societyNodes3 : List Nat := [0, 1, 2]

theorem distributed_wisdom_majority_locks_while_scoped_network_propagates
    {κc κo : Nat} (pos : 0 < κo)
    (adj : Nat → List Nat) (xOf : Nat → RuleCapture.CarrierCounts)
    (d u v K : Nat) (reads : Nat → Bool)
    (hEdge : u ∈ adj v)
    (hUUnlocked : networkUnlockedAt adj (fun w => peerCanUnlock κc κo pos (xOf w)) d u = true)
    (hVCross : κc * (xOf v).carrier < κo * ((xOf v).other + K)) :
    (networkUnlockedAt adj (fun w => peerCanUnlock κc κo pos (xOf w)) (d + 1) v = true ∧
      ∀ t : Nat,
        networkNodeFocus κc κo pos adj xOf K (d + 1) v reads (K + t) = false) ∧
    (∀ (x₀ : RuleCapture.CarrierCounts) (rest : List RuleCapture.CarrierCounts),
      κo * (pooledSocietyCounts x₀ rest).other ≤ κc * (pooledSocietyCounts x₀ rest).carrier →
      ∀ t : Nat, habitFocus κc κo pos (pooledSocietyCounts x₀ rest) reads t = true) ∧
    ((∀ dom : Nat, dom ∈ societyNodes3 →
        anyNode societyNodes3
          (fun w => peerCanUnlock 1 2 Nat.two_pos (specialistCounts3 dom w)) = true) ∧
     (∀ dom : Nat, dom ∈ societyNodes3 →
        ∀ t : Nat,
          habitFocus 1 2 Nat.two_pos
            (pooledSocietyCounts (specialistCounts3 dom 0)
              [specialistCounts3 dom 1, specialistCounts3 dom 2]) reads t = true) ∧
     (networkUnlockedAt ringAdj3
        (fun w => peerCanUnlock 1 2 Nat.two_pos (specialistCounts3 0 w)) 1 2 = false ∧
      ∀ t : Nat,
        networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 0) 2 1 2 reads t = true) ∧
     (∀ dom : Nat, dom ∈ societyNodes3 →
        ∀ w : Nat, w ∈ societyNodes3 →
          ∀ t : Nat,
            networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 dom)
              2 2 w reads (2 + t) = false)) := by
  have hStepV :
      networkUnlockedAt adj (fun w => peerCanUnlock κc κo pos (xOf w)) (d + 1) v = true :=
    networkUnlockedAt_step_edge adj (fun w => peerCanUnlock κc κo pos (xOf w)) d u v hEdge hUUnlocked
  have hPostV : ∀ t : Nat,
      networkNodeFocus κc κo pos adj xOf K (d + 1) v reads (K + t) = false := by
    intro t
    unfold networkNodeFocus
    rw [hStepV, if_pos rfl]
    unfold coregFocus
    rw [coregTrajectory_after_withdrawal]
    exact (CoreHelpers.natBle_false_iff _ _).mpr
      (ChoiceCountCapture.counted_locks_down (pos := pos) (x := scaffoldCounts (xOf v) K)
        hVCross reads t).1
  have hPoolLock : ∀ (x₀ : RuleCapture.CarrierCounts) (rest : List RuleCapture.CarrierCounts),
      κo * (pooledSocietyCounts x₀ rest).other ≤ κc * (pooledSocietyCounts x₀ rest).carrier →
      ∀ t : Nat, habitFocus κc κo pos (pooledSocietyCounts x₀ rest) reads t = true :=
    fun _ _ hAbove t =>
      (sensitized_habit_hijacks_attention_and_starves_rival pos hAbove reads).1 t
  have hWisdomExists : ∀ dom : Nat, dom ∈ societyNodes3 →
      anyNode societyNodes3
        (fun w => peerCanUnlock 1 2 Nat.two_pos (specialistCounts3 dom w)) = true := by
    intro dom hDom
    rcases ListTests.mem_cons_iff.mp hDom with rfl | h1
    · decide
    · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
      · decide
      · rw [ListTests.mem_singleton_iff.mp h2]
        decide
  have hSocPoolLocks : ∀ dom : Nat, dom ∈ societyNodes3 →
      ∀ t : Nat,
        habitFocus 1 2 Nat.two_pos
          (pooledSocietyCounts (specialistCounts3 dom 0)
            [specialistCounts3 dom 1, specialistCounts3 dom 2]) reads t = true := by
    intro dom hDom t
    rcases ListTests.mem_cons_iff.mp hDom with rfl | h1
    · exact (sensitized_habit_hijacks_attention_and_starves_rival Nat.two_pos
        (show 2 * (pooledSocietyCounts (specialistCounts3 0 0)
          [specialistCounts3 0 1, specialistCounts3 0 2]).other ≤
          1 * (pooledSocietyCounts (specialistCounts3 0 0)
            [specialistCounts3 0 1, specialistCounts3 0 2]).carrier by decide) reads).1 t
    · rcases ListTests.mem_cons_iff.mp h1 with rfl | h2
      · exact (sensitized_habit_hijacks_attention_and_starves_rival Nat.two_pos
          (show 2 * (pooledSocietyCounts (specialistCounts3 1 0)
            [specialistCounts3 1 1, specialistCounts3 1 2]).other ≤
            1 * (pooledSocietyCounts (specialistCounts3 1 0)
              [specialistCounts3 1 1, specialistCounts3 1 2]).carrier by decide) reads).1 t
      · rw [ListTests.mem_singleton_iff.mp h2]
        exact (sensitized_habit_hijacks_attention_and_starves_rival Nat.two_pos
          (show 2 * (pooledSocietyCounts (specialistCounts3 2 0)
            [specialistCounts3 2 1, specialistCounts3 2 2]).other ≤
            1 * (pooledSocietyCounts (specialistCounts3 2 0)
              [specialistCounts3 2 1, specialistCounts3 2 2]).carrier by decide) reads).1 t
  have hShortHopFalse :
      networkUnlockedAt ringAdj3
        (fun w => peerCanUnlock 1 2 Nat.two_pos (specialistCounts3 0 w)) 1 2 = false := by
    decide
  have hShortHopLocked : ∀ t : Nat,
      networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 0) 2 1 2 reads t = true := by
    intro t
    unfold networkNodeFocus
    rw [hShortHopFalse, if_neg (fun ht => Bool.noConfusion ht)]
    exact (sensitized_habit_hijacks_attention_and_starves_rival Nat.two_pos
      (show 2 * (specialistCounts3 0 2).other ≤ 1 * (specialistCounts3 0 2).carrier by decide)
      reads).1 t
  have hRingPropagates : ∀ dom : Nat, dom ∈ societyNodes3 →
      ∀ w : Nat, w ∈ societyNodes3 →
        ∀ t : Nat,
          networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 dom)
            2 2 w reads (2 + t) = false := by
    have hCell : ∀ (dom w : Nat),
        networkUnlockedAt ringAdj3
          (fun z => peerCanUnlock 1 2 Nat.two_pos (specialistCounts3 dom z)) 2 w = true →
        1 * (specialistCounts3 dom w).carrier < 2 * ((specialistCounts3 dom w).other + 2) →
        ∀ t : Nat,
          networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 dom)
            2 2 w reads (2 + t) = false := by
      intro dom w hUnl hCr t
      unfold networkNodeFocus
      rw [hUnl, if_pos rfl]
      unfold coregFocus
      rw [coregTrajectory_after_withdrawal]
      exact (CoreHelpers.natBle_false_iff _ _).mpr
        (ChoiceCountCapture.counted_locks_down (pos := Nat.two_pos)
          (x := scaffoldCounts (specialistCounts3 dom w) 2) hCr reads t).1
    intro dom hDom w hW t
    rcases ListTests.mem_cons_iff.mp hDom with rfl | hDom1
    · rcases ListTests.mem_cons_iff.mp hW with rfl | hW1
      · exact hCell 0 0 (by decide) (by decide) t
      · rcases ListTests.mem_cons_iff.mp hW1 with rfl | hW2
        · exact hCell 0 1 (by decide) (by decide) t
        · rw [ListTests.mem_singleton_iff.mp hW2]
          exact hCell 0 2 (by decide) (by decide) t
    · rcases ListTests.mem_cons_iff.mp hDom1 with rfl | hDom2
      · rcases ListTests.mem_cons_iff.mp hW with rfl | hW1
        · exact hCell 1 0 (by decide) (by decide) t
        · rcases ListTests.mem_cons_iff.mp hW1 with rfl | hW2
          · exact hCell 1 1 (by decide) (by decide) t
          · rw [ListTests.mem_singleton_iff.mp hW2]
            exact hCell 1 2 (by decide) (by decide) t
      · rw [ListTests.mem_singleton_iff.mp hDom2]
        rcases ListTests.mem_cons_iff.mp hW with rfl | hW1
        · exact hCell 2 0 (by decide) (by decide) t
        · rcases ListTests.mem_cons_iff.mp hW1 with rfl | hW2
          · exact hCell 2 1 (by decide) (by decide) t
          · rw [ListTests.mem_singleton_iff.mp hW2]
            exact hCell 2 2 (by decide) (by decide) t
  exact ⟨⟨hStepV, hPostV⟩, hPoolLock,
    ⟨hWisdomExists, hSocPoolLocks, ⟨hShortHopFalse, hShortHopLocked⟩, hRingPropagates⟩⟩

/-! ## 13. Wave 5A — Counterfactual Imagination vs. Self-Consistent Delusion (`P̂ ≠ P`) -/

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + b ≤ c + b) : a ≤ c := by
  induction b with
  | zero => exact h
  | succ k ih => exact ih (nat_pred_mono h)

theorem nat_succ_sub_succ (n k : Nat) : (n + 1) - (k + 1) = n - k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.pred ih

theorem nat_sub_add_cancel {m n : Nat} (h : m ≤ n) : (n - m) + m = n := by
  induction m generalizing n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => cases h
    | succ n' =>
      rw [nat_succ_sub_succ n' k]
      exact congrArg Nat.succ (ih (nat_pred_mono h))

theorem nat_beq_refl (n : Nat) : Nat.beq n n = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

def planPreSafe {X Act : Type} (P : Plant X Act) : List Act → X → Nat → Bool
  | [] => fun _ res => Nat.ble P.floor res
  | a :: as => fun x res =>
    Nat.ble (P.floor + P.stepDraw x a) res &&
      planPreSafe P as (P.next x a) ((res - P.stepDraw x a) + P.renewal x a)

def planFinalState {X Act : Type} (P : Plant X Act) : List Act → X → X
  | [] => fun x => x
  | a :: as => fun x => planFinalState P as (P.next x a)

def planFinalReserve {X Act : Type} (P : Plant X Act) : List Act → X → Nat → Nat
  | [] => fun _ res => res
  | a :: as => fun x res =>
    planFinalReserve P as (P.next x a) ((res - P.stepDraw x a) + P.renewal x a)

def ModelErrorOnPlan {X Act : Type} (P Phat : Plant X Act) (εDraw εRen : Nat) :
    List Act → X → Prop
  | [] => fun _ => P.floor ≤ Phat.floor
  | a :: as => fun x =>
    P.floor ≤ Phat.floor ∧
    Phat.next x a = P.next x a ∧
    P.stepDraw x a ≤ Phat.stepDraw x a + εDraw ∧
    Phat.renewal x a ≤ P.renewal x a + εRen ∧
    ModelErrorOnPlan P Phat εDraw εRen as (P.next x a)

theorem offline_imagination_safe_transfer {X Act : Type}
    (P Phat : Plant X Act) (εDraw εRen : Nat)
    (plan : List Act) (x : X) (resHat resReal : Nat)
    (hModelErr : ModelErrorOnPlan P Phat εDraw εRen plan x)
    (hGap : resHat + plan.length * (εDraw + εRen) ≤ resReal)
    (hSafeHat : planPreSafe Phat plan x resHat = true) :
    planPreSafe P plan x resReal = true := by
  induction plan generalizing x resHat resReal with
  | nil =>
    unfold planPreSafe at hSafeHat ⊢
    unfold ModelErrorOnPlan at hModelErr
    have hResHat : Phat.floor ≤ resHat := (CoreHelpers.natBle_true_iff _ _).mp hSafeHat
    have hLe : resHat ≤ resReal := Nat.le_trans (Nat.le_add_right resHat _) hGap
    exact (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans hModelErr (Nat.le_trans hResHat hLe))
  | cons a as ih =>
    unfold ModelErrorOnPlan at hModelErr
    obtain ⟨hFloor, hNextEq, hDrawLe, hRenLe, hErrTail⟩ := hModelErr
    unfold planPreSafe at hSafeHat ⊢
    obtain ⟨hStepHat, hTailHat⟩ := ListTests.and_true_iff.mp hSafeHat
    have hStepHatLe : Phat.floor + Phat.stepDraw x a ≤ resHat :=
      (CoreHelpers.natBle_true_iff _ _).mp hStepHat
    have hLen : (a :: as).length * (εDraw + εRen) =
        (εDraw + εRen) + as.length * (εDraw + εRen) := by
      show (as.length + 1) * (εDraw + εRen) = (εDraw + εRen) + as.length * (εDraw + εRen)
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hLen] at hGap
    have hDrawRealLeRes : P.floor + P.stepDraw x a ≤ resReal := by
      have h1 : P.floor + P.stepDraw x a ≤ Phat.floor + (Phat.stepDraw x a + εDraw) :=
        Nat.add_le_add hFloor hDrawLe
      have h2 : Phat.floor + (Phat.stepDraw x a + εDraw) =
          (Phat.floor + Phat.stepDraw x a) + εDraw :=
        (Nat.add_assoc _ _ _).symm
      have h3 : (Phat.floor + Phat.stepDraw x a) + εDraw ≤ resHat + εDraw :=
        Nat.add_le_add_right hStepHatLe εDraw
      have h4 : resHat + εDraw ≤ resHat + ((εDraw + εRen) + as.length * (εDraw + εRen)) :=
        Nat.add_le_add_left
          (Nat.le_trans (Nat.le_add_right εDraw εRen) (Nat.le_add_right _ _)) resHat
      exact Nat.le_trans h1 (h2 ▸ Nat.le_trans h3 (Nat.le_trans h4 hGap))
    have hDhatLe : Phat.stepDraw x a ≤ resHat :=
      Nat.le_trans (Nat.le_add_left _ _) hStepHatLe
    have hDrealLe : P.stepDraw x a ≤ resReal :=
      Nat.le_trans (Nat.le_add_left _ _) hDrawRealLeRes
    have hNextGap :
        ((resHat - Phat.stepDraw x a) + Phat.renewal x a) + as.length * (εDraw + εRen) ≤
          (resReal - P.stepDraw x a) + P.renewal x a := by
      apply nat_le_of_add_le_add_right (b := P.stepDraw x a)
      have hRhs : ((resReal - P.stepDraw x a) + P.renewal x a) + P.stepDraw x a =
          resReal + P.renewal x a := by
        rw [Nat.add_assoc, Nat.add_comm (P.renewal x a) (P.stepDraw x a), ← Nat.add_assoc,
            nat_sub_add_cancel hDrealLe]
      rw [hRhs]
      have hL1 :
          (((resHat - Phat.stepDraw x a) + Phat.renewal x a) + as.length * (εDraw + εRen)) +
            P.stepDraw x a ≤
          (((resHat - Phat.stepDraw x a) + (P.renewal x a + εRen)) + as.length * (εDraw + εRen)) +
            (Phat.stepDraw x a + εDraw) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hRenLe _) _) hDrawLe
      let a₀ := resHat - Phat.stepDraw x a
      let dh := Phat.stepDraw x a
      let rr := P.renewal x a
      let T := as.length * (εDraw + εRen)
      have hReord :
          (((a₀ + (rr + εRen)) + T) + (dh + εDraw)) =
          (resHat + ((εDraw + εRen) + T)) + rr :=
        calc
          ((a₀ + (rr + εRen)) + T) + (dh + εDraw)
            = ((a₀ + (rr + εRen)) + T + dh) + εDraw := (Nat.add_assoc _ dh εDraw).symm
          _ = ((a₀ + (rr + εRen)) + dh + T) + εDraw := by rw [Nat.add_right_comm _ T dh]
          _ = ((a₀ + dh + (rr + εRen)) + T) + εDraw := by rw [Nat.add_right_comm a₀ (rr + εRen) dh]
          _ = ((resHat + (rr + εRen)) + T) + εDraw := by rw [nat_sub_add_cancel hDhatLe]
          _ = resHat + (((rr + εRen) + T) + εDraw) := by
            rw [Nat.add_assoc resHat (rr + εRen) T, Nat.add_assoc resHat ((rr + εRen) + T) εDraw]
          _ = resHat + ((rr + (εRen + T)) + εDraw) := by rw [Nat.add_assoc rr εRen T]
          _ = resHat + (rr + ((εRen + T) + εDraw)) := by rw [Nat.add_assoc rr (εRen + T) εDraw]
          _ = resHat + (((εRen + T) + εDraw) + rr) := by rw [Nat.add_comm rr ((εRen + T) + εDraw)]
          _ = (resHat + ((εRen + T) + εDraw)) + rr := (Nat.add_assoc _ _ _).symm
          _ = (resHat + (εDraw + (εRen + T))) + rr := by rw [Nat.add_comm (εRen + T) εDraw]
          _ = (resHat + ((εDraw + εRen) + T)) + rr := by rw [← Nat.add_assoc εDraw εRen T]
      exact Nat.le_trans hL1 (hReord ▸ Nat.add_le_add_right hGap rr)
    rw [hNextEq] at hTailHat
    exact ListTests.and_true_iff.mpr
      ⟨(CoreHelpers.natBle_true_iff _ _).mpr hDrawRealLeRes,
       ih (P.next x a)
         ((resHat - Phat.stepDraw x a) + Phat.renewal x a)
         ((resReal - P.stepDraw x a) + P.renewal x a)
         hErrTail hNextGap hTailHat⟩

def modelResidualMismatch {X Act : Type} (P Phat : Plant X Act) (O : Partition X)
    (x : X) (a : Act) : Bool :=
  !(Nat.beq (O.obs (P.next x a)) (O.obs (Phat.next x a))) ||
    !(Nat.beq (P.stepDraw x a) (Phat.stepDraw x a))

theorem modelResidualMismatch_sound {X Act : Type} (P Phat : Plant X Act) (O : Partition X)
    (x : X) (a : Act) (hMis : modelResidualMismatch P Phat O x a = true) :
    P.next x a ≠ Phat.next x a ∨ P.stepDraw x a ≠ Phat.stepDraw x a := by
  unfold modelResidualMismatch at hMis
  cases hObs : Nat.beq (O.obs (P.next x a)) (O.obs (Phat.next x a)) with
  | false =>
    left
    intro hEq
    rw [hEq, nat_beq_refl] at hObs
    exact Bool.noConfusion hObs
  | true =>
    rw [hObs] at hMis
    right
    intro hEq
    rw [hEq, nat_beq_refl] at hMis
    exact Bool.noConfusion hMis

def cliffPlant : Plant (Fin 3) Bool where
  next x a :=
    match x.val with
    | 0 => match a with | false => f3_2 | true => f3_1
    | 1 => f3_1
    | _ + 2 => f3_2
  stepDraw x a :=
    match x.val with
    | 0 => match a with | false => 0 | true => 2
    | 1 => 1
    | _ + 2 => 4
  renewal x a :=
    match x.val with
    | 0 => match a with | false => 0 | true => 1
    | 1 => match a with | false => 1 | true => 3
    | _ + 2 => 0
  infeasible _ _ := false
  floor := 1

def boundedCliffModel : Plant (Fin 3) Bool where
  next := cliffPlant.next
  stepDraw x a :=
    match x.val with
    | 0 => match a with | false => 0 | true => 1
    | 1 => 0
    | _ + 2 => 3
  renewal := cliffPlant.renewal
  infeasible _ _ := false
  floor := 1

def delusionalCliffModel : Plant (Fin 3) Bool where
  next _ _ := f3_0
  stepDraw _ _ := 0
  renewal _ _ := 1
  infeasible _ _ := false
  floor := 1

def cliffObs : Partition (Fin 3) := ⟨fun x => x.val, 3⟩

def repeatAct : Nat → Bool → List Bool
  | 0 => fun _ => []
  | n + 1 => fun a => a :: repeatAct n a

theorem delusionalCliffModel_always_self_consistent (n : Nat) :
    ∀ r : Nat, 1 ≤ r →
      planPreSafe delusionalCliffModel (repeatAct n false) f3_0 r = true := by
  induction n with
  | zero =>
    intro r hr
    unfold repeatAct planPreSafe
    exact (CoreHelpers.natBle_true_iff _ _).mpr hr
  | succ k ih =>
    intro r hr
    unfold repeatAct planPreSafe
    have hStep : Nat.ble (delusionalCliffModel.floor + delusionalCliffModel.stepDraw f3_0 false) r = true :=
      (CoreHelpers.natBle_true_iff _ _).mpr (by
        change 1 + 0 ≤ r
        rw [Nat.add_zero]
        exact hr)
    have hNextGe : 1 ≤ (r - delusionalCliffModel.stepDraw f3_0 false) +
        delusionalCliffModel.renewal f3_0 false := by
      change 1 ≤ (r - 0) + 1
      exact Nat.le_add_left 1 (r - 0)
    exact ListTests.and_true_iff.mpr ⟨hStep, ih _ hNextGe⟩

theorem imagination_transfer_creative_leap_and_delusion_wall :
    ModelErrorOnPlan cliffPlant boundedCliffModel 1 0 [true, true] f3_0 ∧
    planPreSafe boundedCliffModel [true, true] f3_0 2 = true ∧
    planPreSafe cliffPlant [true, true] f3_0 4 = true ∧
    planPreSafe cliffPlant [false, false] f3_0 4 = false ∧
    (∀ n r : Nat, 1 ≤ r →
      planPreSafe delusionalCliffModel (repeatAct n false) f3_0 r = true) ∧
    (modelResidualMismatch cliffPlant delusionalCliffModel cliffObs f3_0 false = true ∧
      (cliffPlant.next f3_0 false ≠ delusionalCliffModel.next f3_0 false ∨
       cliffPlant.stepDraw f3_0 false ≠ delusionalCliffModel.stepDraw f3_0 false)) := by
  have hErr : ModelErrorOnPlan cliffPlant boundedCliffModel 1 0 [true, true] f3_0 :=
    ⟨by decide, rfl, by decide, by decide,
     ⟨by decide, rfl, by decide, by decide, Nat.le_refl 1⟩⟩
  have hHatSafe : planPreSafe boundedCliffModel [true, true] f3_0 2 = true := by decide
  have hRealSafe : planPreSafe cliffPlant [true, true] f3_0 4 = true :=
    offline_imagination_safe_transfer cliffPlant boundedCliffModel 1 0 [true, true] f3_0 2 4
      hErr (by decide) hHatSafe
  have hMis : modelResidualMismatch cliffPlant delusionalCliffModel cliffObs f3_0 false = true := by
    decide
  exact ⟨hErr, hHatSafe, hRealSafe, by decide,
    delusionalCliffModel_always_self_consistent,
    ⟨hMis, modelResidualMismatch_sound cliffPlant delusionalCliffModel cliffObs f3_0 false hMis⟩⟩

/-! ## 14. Wave 5B — Macro-Action / Option Synthesis (Inventing What Can Be Done) -/

def optionStep {X Act : Type} (P : Plant X Act) (ω : List Act) (st : X × Nat) : X × Nat :=
  (planFinalState P ω st.1, planFinalReserve P ω st.1 st.2)

def optionProcess {X Act : Type} (P : Plant X Act) (ω : List Act) :
    Generative.Process (X × Nat) Unit :=
  Viability.disturbed (fun st (_ : Unit) => optionStep P ω st) (fun _ => True)

theorem option_synthesis_certifies_macro_viability_kernel {X Act : Type}
    (P : Plant X Act) (ω : List Act) (x₀ : X) (r₀ : Nat)
    (hMicroSafe : ∀ r : Nat, r₀ ≤ r → planPreSafe P ω x₀ r = true)
    (hStateCycle : planFinalState P ω x₀ = x₀)
    (hMacroRenew : ∀ r : Nat, r₀ ≤ r → r ≤ planFinalReserve P ω x₀ r) :
    Viability.Kernel (optionProcess P ω)
      (fun st => st.1 = x₀ ∧ r₀ ≤ st.2 ∧ planPreSafe P ω st.1 st.2 = true) (x₀, r₀) := by
  let Inv : X × Nat → Prop := fun st => st.1 = x₀ ∧ r₀ ≤ st.2 ∧ planPreSafe P ω st.1 st.2 = true
  have hCert : Viability.Certificate (optionProcess P ω) Inv Inv :=
    Viability.certificate_disturbed_iff.mpr
      ⟨fun _ h => h, fun st _ _ ⟨hX, hR, _⟩ => by
        dsimp only [Inv, optionStep]
        rw [hX]
        have hNextR : r₀ ≤ planFinalReserve P ω x₀ st.2 :=
          Nat.le_trans hR (hMacroRenew st.2 hR)
        rw [hStateCycle]
        exact ⟨rfl, hNextR, hMicroSafe (planFinalReserve P ω x₀ st.2) hNextR⟩⟩
  exact hCert.kernel ⟨rfl, Nat.le_refl r₀, hMicroSafe r₀ (Nat.le_refl r₀)⟩

def twoStepOptionPlant : Plant Bool Bool where
  next x a :=
    match x with
    | false => match a with | false => true | true => false
    | true => match a with | false => true | true => false
  stepDraw x a :=
    match x with
    | false => match a with | false => 1 | true => 3
    | true => 1
  renewal x a :=
    match x with
    | false => 0
    | true => match a with | false => 0 | true => 3
  infeasible _ _ := false
  floor := 1

def optionPrepareLeap : List Bool := [false, true]

def perfectBoolObs : Partition Bool := ⟨fun b => if b then 1 else 0, 2⟩

theorem macro_option_synthesis_rescues_perfect_observation_deadlock :
    perfectBoolObs.obs false ≠ perfectBoolObs.obs true ∧
    planPreSafe twoStepOptionPlant [false, false, false] false 3 = false ∧
    planPreSafe twoStepOptionPlant [true] false 3 = false ∧
    planPreSafe twoStepOptionPlant optionPrepareLeap false 1 = false ∧
    Viability.Kernel (optionProcess twoStepOptionPlant optionPrepareLeap)
      (fun st => st.1 = false ∧ 3 ≤ st.2 ∧
        planPreSafe twoStepOptionPlant optionPrepareLeap st.1 st.2 = true) (false, 3) := by
  have hMicro : ∀ r : Nat, 3 ≤ r → planPreSafe twoStepOptionPlant optionPrepareLeap false r = true := by
    intro r hr
    cases r with
    | zero => exact absurd hr (by decide)
    | succ r1 =>
      cases r1 with
      | zero => exact absurd hr (by decide)
      | succ r2 =>
        cases r2 with
        | zero => exact absurd hr (by decide)
        | succ k =>
          change Nat.ble (1 + 1) (k + 3) &&
            (Nat.ble (1 + 1) (((k + 3) - 1) + 0) &&
              Nat.ble 1 (((((k + 3) - 1) + 0) - 1) + 3)) = true
          have h1 : Nat.ble 2 (k + 3) = true :=
            (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans (by decide) (Nat.le_add_left 3 k))
          have h2 : Nat.ble 2 (k + 2) = true :=
            (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans (by decide) (Nat.le_add_left 2 k))
          have h3 : Nat.ble 1 (k + 4) = true :=
            (CoreHelpers.natBle_true_iff _ _).mpr (Nat.le_trans (by decide) (Nat.le_add_left 4 k))
          exact ListTests.and_true_iff.mpr ⟨h1, ListTests.and_true_iff.mpr ⟨h2, h3⟩⟩
  have hRenew : ∀ r : Nat, 3 ≤ r → r ≤ planFinalReserve twoStepOptionPlant optionPrepareLeap false r := by
    intro r hr
    cases r with
    | zero => exact absurd hr (by decide)
    | succ r1 =>
      cases r1 with
      | zero => exact absurd hr (by decide)
      | succ r2 =>
        cases r2 with
        | zero => exact absurd hr (by decide)
        | succ k =>
          change k + 3 ≤ ((((k + 3) - 1) + 0) - 1) + 3
          exact Nat.le_succ (k + 3)
  exact ⟨by decide, by decide, by decide, by decide,
    option_synthesis_certifies_macro_viability_kernel
      twoStepOptionPlant optionPrepareLeap false 3 hMicro rfl hRenew⟩

end GenerativeViability
