import Becoming.ReadingSchedule
import Becoming.ChoiceCountCapture
import Becoming.Diagonal
import Becoming.OpenedCorrection
import Becoming.EvaluativeIndependence
import GenerativeViability.Core

/-!
# Material–Cognitive Flow, Inhibitory Steering & Meta-Cognition (`GenerativeViability.CognitiveFlow`)

AI-written (27 November 2026) on branch `feat/cognitive-flow-20261127`.
Zero Mathlib imports (`Init` + frozen `Becoming.*` + `GenerativeViability.Core` only),
strictly zero axioms (`#print axioms` empty on every declaration), zero `sorry`/`admit`,
and zero `MARKET_WORDS` in declaration names.

Formalizes the three L1 pillars connecting physical/metabolic support, concurrent streams of
thought, autonomous multi-timescale flow adjustment (beyond dualist `Intention → Action`),
and cognition about cognition (meta-cognition):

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

3. **Pillar III — Cognition About Cognition (Meta-Cognition) & Evaluative Firewall:**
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
   - `cognitiveFlow_evaluative_firewall`: inhabited `GenuineCognitiveFlowLaw` (`witnessFlowParams`)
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
-/

namespace GenerativeViability

open Becoming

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

/-! ## 2. Autonomous Multi-Timescale Flow, Confabulation vs. Inhibitory Hold (`止`) -/

structure FlowParams where
  floor : Nat
  lag : Nat
  dFast : Nat
  dHold : Nat
  dSafe : Nat
  dGate : Nat
  renewSafe : Nat

structure FlowState where
  mode : Fin 3
  remLag : Nat
  narr : Nat
  res : Nat

def flowProcess (step : FlowState → FlowState) : Generative.Process FlowState Unit :=
  Viability.disturbed (fun st (_ : Unit) => step st) (fun _ => True)

def flowOrbit (step : FlowState → FlowState) (s₀ : FlowState) : Nat → FlowState
  | 0 => s₀
  | t + 1 => step (flowOrbit step s₀ t)

theorem flowOrbit_shift (step : FlowState → FlowState) (s₀ : FlowState) :
    ∀ t : Nat, flowOrbit step s₀ (t + 1) = flowOrbit step (step s₀) t
  | 0 => rfl
  | t + 1 => congrArg step (flowOrbit_shift step s₀ t)

theorem kernel_flowOrbit (step : FlowState → FlowState) (guard : FlowState → Prop) :
    ∀ (t : Nat) (s₀ : FlowState),
      Viability.Kernel (flowProcess step) guard s₀ → guard (flowOrbit step s₀ t)
  | 0, _, hK => (Viability.kernel_step_iff.mp hK).1
  | t + 1, s₀, hK => by
    rw [flowOrbit_shift]
    exact kernel_flowOrbit step guard t (step s₀)
      ((Viability.kernel_step_iff.mp hK).2 () (step s₀) ⟨trivial, rfl⟩)

theorem sub_sub_eq (a b : Nat) : ∀ c : Nat, (a - b) - c = a - (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.pred (sub_sub_eq a b c)

theorem add_le_of_pos_le_sub {floor d res : Nat} (hPos : 0 < floor) (hLe : floor ≤ res - d) :
    floor + d ≤ res := by
  cases Nat.lt_or_ge res d with
  | inl hLt =>
    have hZero : res - d = 0 := sub_eq_zero_of_le (Nat.le_of_lt hLt)
    rw [hZero] at hLe
    exact absurd (Nat.lt_of_lt_of_le hPos hLe) (Nat.lt_irrefl 0)
  | inr hGe =>
    have hAdd := Nat.add_le_add_right hLe d
    rwa [Naturals.sub_add_cancel hGe] at hAdd

def initFlowState (fp : FlowParams) (res₀ : Nat) : FlowState :=
  ⟨f3_0, fp.lag, 0, res₀⟩

def reflexGrooveStep (fp : FlowParams) (st : FlowState) : FlowState :=
  ⟨f3_0, st.remLag - 1, 0, st.res - fp.dFast⟩

def epiphenomenalNarrativeStep (fp : FlowParams) (st : FlowState) : FlowState :=
  ⟨f3_0, st.remLag - 1, st.narr + st.mode.val + 1, st.res - fp.dFast⟩

def reflexGrooveOrbit (fp : FlowParams) (res₀ : Nat) : Nat → FlowState :=
  flowOrbit (reflexGrooveStep fp) (initFlowState fp res₀)

def epiphenomenalNarrativeOrbit (fp : FlowParams) (res₀ : Nat) : Nat → FlowState :=
  flowOrbit (epiphenomenalNarrativeStep fp) (initFlowState fp res₀)

theorem reflex_and_epiphenomenal_closed_form (fp : FlowParams) (res₀ : Nat) :
    ∀ t : Nat,
      (reflexGrooveOrbit fp res₀ t).mode = f3_0 ∧
      (reflexGrooveOrbit fp res₀ t).res = res₀ - t * fp.dFast ∧
      (epiphenomenalNarrativeOrbit fp res₀ t).mode = f3_0 ∧
      (epiphenomenalNarrativeOrbit fp res₀ t).narr = t ∧
      (epiphenomenalNarrativeOrbit fp res₀ t).res = res₀ - t * fp.dFast
  | 0 => by
    rw [Nat.zero_mul, Nat.sub_zero]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hRm, hRr, hEm, hEn, hEr⟩ := reflex_and_epiphenomenal_closed_form fp res₀ t
    have hSub : (res₀ - t * fp.dFast) - fp.dFast = res₀ - (t + 1) * fp.dFast := by
      rw [sub_sub_eq, ← Nat.succ_mul]
    refine ⟨rfl, ?_, rfl, ?_, ?_⟩
    · show (reflexGrooveOrbit fp res₀ t).res - fp.dFast = res₀ - (t + 1) * fp.dFast
      rw [hRr, hSub]
    · show (epiphenomenalNarrativeOrbit fp res₀ t).narr +
        (epiphenomenalNarrativeOrbit fp res₀ t).mode.val + 1 = t + 1
      rw [hEn, hEm]
      rfl
    · show (epiphenomenalNarrativeOrbit fp res₀ t).res - fp.dFast = res₀ - (t + 1) * fp.dFast
      rw [hEr, hSub]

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
          (fun st => fp.floor ≤ st.res) (initFlowState fp res₀)) := by
  refine ⟨fun t => ?_, fun hFloor hFast => ?_⟩
  · obtain ⟨hRm, hRr, hEm, hEn, hEr⟩ := reflex_and_epiphenomenal_closed_form fp res₀ t
    exact ⟨hEm.trans hRm.symm, hEr.trans hRr.symm, hEn⟩
  · have hForm := (reflex_and_epiphenomenal_closed_form fp res₀ (res₀ + 1)).2.2.2.2
    have hGe : res₀ ≤ (res₀ + 1) * fp.dFast :=
      Nat.le_trans (Nat.le_succ res₀)
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (res₀ + 1)).symm)
          (Nat.mul_le_mul_left (res₀ + 1) hFast))
    have hZero : (epiphenomenalNarrativeOrbit fp res₀ (res₀ + 1)).res = 0 := by
      rw [hForm]
      exact sub_eq_zero_of_le hGe
    refine ⟨hZero, hZero.symm ▸ hFloor, fun hK => ?_⟩
    have hSafe : fp.floor ≤ (epiphenomenalNarrativeOrbit fp res₀ (res₀ + 1)).res :=
      kernel_flowOrbit (epiphenomenalNarrativeStep fp)
        (fun st => fp.floor ≤ st.res) (res₀ + 1) (initFlowState fp res₀) hK
    rw [hZero] at hSafe
    exact absurd (Nat.lt_of_lt_of_le hFloor hSafe) (Nat.lt_irrefl 0)

def gatedSteerStep (fp : FlowParams) (st : FlowState) : FlowState :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => ⟨f3_2, 0, st.narr + 1, (st.res + fp.renewSafe) - fp.dSafe⟩
    | 1 => ⟨f3_2, 0, st.narr + 1, st.res - (fp.dFast + fp.dGate)⟩
    | k + 2 => ⟨f3_0, k + 1, st.narr + 1, st.res - fp.dFast⟩
  | _ => ⟨f3_2, 0, st.narr + 1, (st.res + fp.renewSafe) - fp.dSafe⟩

def gatedSteerOrbit (fp : FlowParams) (res₀ : Nat) : Nat → FlowState :=
  flowOrbit (gatedSteerStep fp) (initFlowState fp res₀)

def steerRequired (fp : FlowParams) (st : FlowState) : Nat :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => 0
    | k + 1 => (k + 1) * fp.dFast + fp.dGate
  | _ => 0

def steerInv (fp : FlowParams) (st : FlowState) : Prop :=
  fp.floor + steerRequired fp st ≤ st.res

theorem steerInv_certificate (fp : FlowParams) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    Viability.Certificate (flowProcess (gatedSteerStep fp))
      (fun st => fp.floor ≤ st.res) (steerInv fp) := by
  refine Viability.certificate_disturbed_iff.mpr ⟨fun st hInv => ?_, fun st _ _ hInv => ?_⟩
  · exact Nat.le_trans (Nat.le_add_right fp.floor (steerRequired fp st)) hInv
  · rcases st with ⟨mode, remLag, narr, res⟩
    unfold steerInv steerRequired at hInv
    unfold steerInv steerRequired gatedSteerStep
    dsimp only at hInv ⊢
    cases hm : mode.val with
    | zero =>
      rw [hm] at hInv
      cases remLag with
      | zero =>
        dsimp only [steerRequired, f3_2] at hInv ⊢
        exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor fp.dSafe ▸ Nat.add_le_add hInv hSafe)
      | succ rem1 =>
        cases rem1 with
        | zero =>
          dsimp only [steerRequired, f3_2] at hInv ⊢
          rw [Nat.one_mul] at hInv
          exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor _ ▸ hInv)
        | succ k =>
          dsimp only [steerRequired, f3_0] at hInv ⊢
          have hSplit : fp.dFast + (fp.floor + ((k + 1) * fp.dFast + fp.dGate)) ≤ res := by
            rw [Nat.succ_mul (k + 1) fp.dFast, Nat.add_right_comm ((k + 1) * fp.dFast) fp.dFast fp.dGate,
                ← Nat.add_assoc fp.floor, Nat.add_right_comm fp.floor _ fp.dFast,
                Nat.add_comm _ fp.dFast, Nat.add_assoc fp.dFast fp.floor] at hInv
            exact hInv
          exact Naturals.le_sub_of_add_le hSplit
    | succ m =>
      rw [hm] at hInv
      dsimp only [f3_2]
      exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor fp.dSafe ▸ Nat.add_le_add hInv hSafe)

theorem flowOrbit_gatedSteer_at_lag (fp : FlowParams) :
    ∀ (k narr res : Nat),
      (flowOrbit (gatedSteerStep fp) ⟨f3_0, k + 1, narr, res⟩ (k + 1)).res =
        res - ((k + 1) * fp.dFast + fp.dGate) ∧
      (flowOrbit (gatedSteerStep fp) ⟨f3_0, k + 1, narr, res⟩ (k + 1)).mode = f3_2
  | 0, narr, res => by
    show (gatedSteerStep fp ⟨f3_0, 1, narr, res⟩).res = res - (1 * fp.dFast + fp.dGate) ∧
      (gatedSteerStep fp ⟨f3_0, 1, narr, res⟩).mode = f3_2
    rw [Nat.one_mul]
    exact ⟨rfl, rfl⟩
  | m + 1, narr, res => by
    rw [flowOrbit_shift]
    change (flowOrbit (gatedSteerStep fp) ⟨f3_0, m + 1, narr + 1, res - fp.dFast⟩ (m + 1)).res =
        res - ((m + 2) * fp.dFast + fp.dGate) ∧
      (flowOrbit (gatedSteerStep fp) ⟨f3_0, m + 1, narr + 1, res - fp.dFast⟩ (m + 1)).mode = f3_2
    obtain ⟨hRes, hMode⟩ := flowOrbit_gatedSteer_at_lag fp m (narr + 1) (res - fp.dFast)
    refine ⟨?_, hMode⟩
    rw [hRes, sub_sub_eq]
    have hEq : fp.dFast + ((m + 1) * fp.dFast + fp.dGate) = (m + 2) * fp.dFast + fp.dGate := by
      rw [Nat.succ_mul (m + 1) fp.dFast, Nat.add_comm ((m + 1) * fp.dFast) fp.dFast, Nat.add_assoc]
    rw [hEq]

theorem direct_flow_steering_viable_iff_headroom
    (fp : FlowParams) (res₀ : Nat)
    (hFloor : 0 < fp.floor) (hLag : 1 ≤ fp.lag) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    (Viability.Kernel (flowProcess (gatedSteerStep fp))
      (fun st => fp.floor ≤ st.res) (initFlowState fp res₀) ↔
      fp.floor + (fp.lag * fp.dFast + fp.dGate) ≤ res₀) ∧
    ((∀ t : Nat, fp.floor ≤ (gatedSteerOrbit fp res₀ t).res) ↔
      fp.floor + (fp.lag * fp.dFast + fp.dGate) ≤ res₀) := by
  obtain ⟨k, hk⟩ := le_dest hLag
  have hLagEq : fp.lag = k + 1 := hk.trans (Nat.add_comm 1 k)
  have hInitInv : fp.floor + (fp.lag * fp.dFast + fp.dGate) ≤ res₀ →
      steerInv fp (initFlowState fp res₀) := by
    intro hHead
    unfold steerInv initFlowState steerRequired
    dsimp only [f3_0]
    rw [hLagEq] at hHead ⊢
    exact hHead
  have hAtLag : (gatedSteerOrbit fp res₀ fp.lag).res =
      res₀ - (fp.lag * fp.dFast + fp.dGate) := by
    unfold gatedSteerOrbit initFlowState
    rw [hLagEq]
    exact (flowOrbit_gatedSteer_at_lag fp k 0 res₀).1
  have hFromOrb : (∀ t : Nat, fp.floor ≤ (gatedSteerOrbit fp res₀ t).res) →
      fp.floor + (fp.lag * fp.dFast + fp.dGate) ≤ res₀ := by
    intro hAll
    have hL := hAll fp.lag
    rw [hAtLag] at hL
    exact add_le_of_pos_le_sub hFloor hL
  have hToKernel : fp.floor + (fp.lag * fp.dFast + fp.dGate) ≤ res₀ →
      Viability.Kernel (flowProcess (gatedSteerStep fp))
        (fun st => fp.floor ≤ st.res) (initFlowState fp res₀) :=
    fun hHead => (steerInv_certificate fp hSafe).kernel (hInitInv hHead)
  have hKernelToOrb : Viability.Kernel (flowProcess (gatedSteerStep fp))
        (fun st => fp.floor ≤ st.res) (initFlowState fp res₀) →
      ∀ t : Nat, fp.floor ≤ (gatedSteerOrbit fp res₀ t).res :=
    fun hK t => kernel_flowOrbit (gatedSteerStep fp) (fun st => fp.floor ≤ st.res) t
      (initFlowState fp res₀) hK
  exact ⟨⟨fun hK => hFromOrb (hKernelToOrb hK), hToKernel⟩,
    ⟨hFromOrb, fun hHead => hKernelToOrb (hToKernel hHead)⟩⟩

def inhibitoryHoldStep (fp : FlowParams) (st : FlowState) : FlowState :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => ⟨f3_2, 0, st.narr + 1, (st.res + fp.renewSafe) - fp.dSafe⟩
    | 1 => ⟨f3_2, 0, st.narr + 1, st.res - (fp.dFast + fp.dGate)⟩
    | k + 2 => ⟨f3_1, k + 1, st.narr + 1, st.res - fp.dFast⟩
  | 1 =>
    match st.remLag with
    | 0 => ⟨f3_2, 0, st.narr + 1, (st.res + fp.renewSafe) - fp.dSafe⟩
    | 1 => ⟨f3_2, 0, st.narr + 1, st.res - (fp.dHold + fp.dGate)⟩
    | k + 2 => ⟨f3_1, k + 1, st.narr + 1, st.res - fp.dHold⟩
  | _ => ⟨f3_2, 0, st.narr + 1, (st.res + fp.renewSafe) - fp.dSafe⟩

def inhibitoryHoldOrbit (fp : FlowParams) (res₀ : Nat) : Nat → FlowState :=
  flowOrbit (inhibitoryHoldStep fp) (initFlowState fp res₀)

def holdRequired (fp : FlowParams) (st : FlowState) : Nat :=
  match st.mode.val with
  | 0 =>
    match st.remLag with
    | 0 => 0
    | 1 => fp.dFast + fp.dGate
    | k + 2 => fp.dFast + ((k + 1) * fp.dHold + fp.dGate)
  | 1 =>
    match st.remLag with
    | 0 => 0
    | k + 1 => (k + 1) * fp.dHold + fp.dGate
  | _ => 0

def holdInv (fp : FlowParams) (st : FlowState) : Prop :=
  fp.floor + holdRequired fp st ≤ st.res

theorem holdInv_certificate (fp : FlowParams) (hSafe : fp.dSafe ≤ fp.renewSafe) :
    Viability.Certificate (flowProcess (inhibitoryHoldStep fp))
      (fun st => fp.floor ≤ st.res) (holdInv fp) := by
  refine Viability.certificate_disturbed_iff.mpr ⟨fun st hInv => ?_, fun st _ _ hInv => ?_⟩
  · exact Nat.le_trans (Nat.le_add_right fp.floor (holdRequired fp st)) hInv
  · rcases st with ⟨mode, remLag, narr, res⟩
    unfold holdInv holdRequired at hInv
    unfold holdInv holdRequired inhibitoryHoldStep
    dsimp only at hInv ⊢
    cases hm : mode.val with
    | zero =>
      rw [hm] at hInv
      cases remLag with
      | zero =>
        dsimp only [holdRequired, f3_2] at hInv ⊢
        exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor fp.dSafe ▸ Nat.add_le_add hInv hSafe)
      | succ rem1 =>
        cases rem1 with
        | zero =>
          dsimp only [holdRequired, f3_2] at hInv ⊢
          exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor _ ▸ hInv)
        | succ k =>
          dsimp only [holdRequired, f3_1] at hInv ⊢
          have hSplit : fp.dFast + (fp.floor + ((k + 1) * fp.dHold + fp.dGate)) ≤ res := by
            rw [← Nat.add_assoc fp.floor, Nat.add_comm fp.floor fp.dFast, Nat.add_assoc] at hInv
            exact hInv
          exact Naturals.le_sub_of_add_le hSplit
    | succ m1 =>
      cases m1 with
      | zero =>
        rw [hm] at hInv
        cases remLag with
        | zero =>
          dsimp only [holdRequired, f3_2] at hInv ⊢
          exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor fp.dSafe ▸ Nat.add_le_add hInv hSafe)
        | succ rem1 =>
          cases rem1 with
          | zero =>
            dsimp only [holdRequired, f3_2] at hInv ⊢
            rw [Nat.one_mul] at hInv
            exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor _ ▸ hInv)
          | succ k =>
            dsimp only [holdRequired, f3_1] at hInv ⊢
            have hSplit : fp.dHold + (fp.floor + ((k + 1) * fp.dHold + fp.dGate)) ≤ res := by
              rw [Nat.succ_mul (k + 1) fp.dHold, Nat.add_right_comm ((k + 1) * fp.dHold) fp.dHold fp.dGate,
                  ← Nat.add_assoc fp.floor, Nat.add_right_comm fp.floor _ fp.dHold,
                  Nat.add_comm _ fp.dHold, Nat.add_assoc fp.dHold fp.floor] at hInv
              exact hInv
            exact Naturals.le_sub_of_add_le hSplit
      | succ m2 =>
        rw [hm] at hInv
        dsimp only [f3_2]
        exact Naturals.le_sub_of_add_le (Nat.add_comm fp.floor fp.dSafe ▸ Nat.add_le_add hInv hSafe)

theorem flowOrbit_holdPhase_at_lag (fp : FlowParams) :
    ∀ (k narr res : Nat),
      (flowOrbit (inhibitoryHoldStep fp) ⟨f3_1, k + 1, narr, res⟩ (k + 1)).res =
        res - ((k + 1) * fp.dHold + fp.dGate) ∧
      (flowOrbit (inhibitoryHoldStep fp) ⟨f3_1, k + 1, narr, res⟩ (k + 1)).mode = f3_2
  | 0, narr, res => by
    show (inhibitoryHoldStep fp ⟨f3_1, 1, narr, res⟩).res = res - (1 * fp.dHold + fp.dGate) ∧
      (inhibitoryHoldStep fp ⟨f3_1, 1, narr, res⟩).mode = f3_2
    rw [Nat.one_mul]
    exact ⟨rfl, rfl⟩
  | m + 1, narr, res => by
    rw [flowOrbit_shift]
    change (flowOrbit (inhibitoryHoldStep fp) ⟨f3_1, m + 1, narr + 1, res - fp.dHold⟩ (m + 1)).res =
        res - ((m + 2) * fp.dHold + fp.dGate) ∧
      (flowOrbit (inhibitoryHoldStep fp) ⟨f3_1, m + 1, narr + 1, res - fp.dHold⟩ (m + 1)).mode = f3_2
    obtain ⟨hRes, hMode⟩ := flowOrbit_holdPhase_at_lag fp m (narr + 1) (res - fp.dHold)
    refine ⟨?_, hMode⟩
    rw [hRes, sub_sub_eq]
    have hEq : fp.dHold + ((m + 1) * fp.dHold + fp.dGate) = (m + 2) * fp.dHold + fp.dGate := by
      rw [Nat.succ_mul (m + 1) fp.dHold, Nat.add_comm ((m + 1) * fp.dHold) fp.dHold, Nat.add_assoc]
    rw [hEq]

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
         (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit)) := by
  obtain ⟨m, hm⟩ := le_dest hLag
  have hLagEq : fp.lag = m + 2 := hm.trans (Nat.add_comm 2 m)
  have hLagSub : fp.lag - 1 = m + 1 := by
    rw [hLagEq]
    rfl
  have hIffOf : ∀ r₀ : Nat,
      (Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
        (fun st => fp.floor ≤ st.res) (initFlowState fp r₀) ↔
        fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)) ≤ r₀) ∧
      ((∀ t : Nat, fp.floor ≤ (inhibitoryHoldOrbit fp r₀ t).res) ↔
        fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)) ≤ r₀) := by
    intro r₀
    have hInitInv : fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)) ≤ r₀ →
        holdInv fp (initFlowState fp r₀) := by
      intro hHead
      unfold holdInv initFlowState holdRequired
      dsimp only [f3_0]
      rw [hLagSub] at hHead
      rw [hLagEq]
      exact hHead
    have hAtLag : (inhibitoryHoldOrbit fp r₀ fp.lag).res =
        r₀ - (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)) := by
      unfold inhibitoryHoldOrbit initFlowState
      rw [hLagSub, hLagEq, flowOrbit_shift]
      change (flowOrbit (inhibitoryHoldStep fp) ⟨f3_1, m + 1, 1, r₀ - fp.dFast⟩ (m + 1)).res =
        r₀ - (fp.dFast + ((m + 1) * fp.dHold + fp.dGate))
      rw [(flowOrbit_holdPhase_at_lag fp m 1 (r₀ - fp.dFast)).1, sub_sub_eq]
    have hFromOrb : (∀ t : Nat, fp.floor ≤ (inhibitoryHoldOrbit fp r₀ t).res) →
        fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)) ≤ r₀ := by
      intro hAll
      have hL := hAll fp.lag
      rw [hAtLag] at hL
      exact add_le_of_pos_le_sub hFloor hL
    have hToKernel : fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate)) ≤ r₀ →
        Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
          (fun st => fp.floor ≤ st.res) (initFlowState fp r₀) :=
      fun hHead => (holdInv_certificate fp hSafe).kernel (hInitInv hHead)
    have hKernelToOrb : Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
          (fun st => fp.floor ≤ st.res) (initFlowState fp r₀) →
        ∀ t : Nat, fp.floor ≤ (inhibitoryHoldOrbit fp r₀ t).res :=
      fun hK t => kernel_flowOrbit (inhibitoryHoldStep fp) (fun st => fp.floor ≤ st.res) t
        (initFlowState fp r₀) hK
    exact ⟨⟨fun hK => hFromOrb (hKernelToOrb hK), hToKernel⟩,
      ⟨hFromOrb, fun hHead => hKernelToOrb (hToKernel hHead)⟩⟩
  have hSaving : fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate) <
      fp.lag * fp.dFast + fp.dGate := by
    rw [hLagSub, hLagEq]
    have hMulLt : (m + 1) * fp.dHold < (m + 1) * fp.dFast :=
      ReadingSchedule.mul_lt_mul_left' hHoldLt (Nat.succ_pos m)
    have hAdd1 : (m + 1) * fp.dHold + fp.dGate < (m + 1) * fp.dFast + fp.dGate :=
      Nat.add_lt_add_right hMulLt fp.dGate
    have hAdd2 : fp.dFast + ((m + 1) * fp.dHold + fp.dGate) <
        fp.dFast + ((m + 1) * fp.dFast + fp.dGate) :=
      Nat.add_lt_add_left hAdd1 fp.dFast
    have hRhs : fp.dFast + ((m + 1) * fp.dFast + fp.dGate) = (m + 2) * fp.dFast + fp.dGate := by
      rw [Nat.succ_mul (m + 1) fp.dFast, Nat.add_comm ((m + 1) * fp.dFast) fp.dFast, Nat.add_assoc]
    rwa [hRhs] at hAdd2
  refine ⟨hIffOf res₀, hSaving, ?_⟩
  let resCrit := fp.floor + (fp.dFast + ((fp.lag - 1) * fp.dHold + fp.dGate))
  have hCritHold := hIffOf resCrit
  have hLag1 : 1 ≤ fp.lag := Nat.le_trans (by decide : 1 ≤ 2) hLag
  have hSteerIff := direct_flow_steering_viable_iff_headroom fp resCrit hFloor hLag1 hSafe
  have hNotSteerHead : ¬ (fp.floor + (fp.lag * fp.dFast + fp.dGate) ≤ resCrit) :=
    Nat.not_le_of_lt (Nat.add_lt_add_left hSaving fp.floor)
  have hNotSteerK : ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
      (fun st => fp.floor ≤ st.res) (initFlowState fp resCrit) :=
    fun hK => hNotSteerHead (hSteerIff.1.mp hK)
  have hCrashAtLag : (gatedSteerOrbit fp resCrit fp.lag).res < fp.floor := by
    cases Nat.lt_or_ge (gatedSteerOrbit fp resCrit fp.lag).res fp.floor with
    | inl hLt => exact hLt
    | inr hGe =>
      have hSteerAtLag : (gatedSteerOrbit fp resCrit fp.lag).res =
          resCrit - (fp.lag * fp.dFast + fp.dGate) := by
        unfold gatedSteerOrbit initFlowState
        rw [hLagEq]
        exact (flowOrbit_gatedSteer_at_lag fp (m + 1) 0 resCrit).1
      rw [hSteerAtLag] at hGe
      exact absurd (add_le_of_pos_le_sub hFloor hGe) hNotSteerHead
  exact ⟨hCritHold.1.mpr (Nat.le_refl resCrit), hCritHold.2.mpr (Nat.le_refl resCrit),
    hCrashAtLag, hNotSteerK⟩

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

/-! ## 3. Cognition About Cognition (Meta-Cognition) & Evaluative Firewall -/

theorem metacognitive_diagonal_tower_breaches_cone
    (metaTowerDraw : Nat → Nat) (stepMetaDraw : Nat)
    (hPos : 0 < stepMetaDraw) (hTower : ∀ n : Nat, n * stepMetaDraw ≤ metaTowerDraw n)
    (floor R_max L : Nat) (stock : Nat → Nat → Bool) :
    ((∀ n, ¬ Diagonal.Says Eq (Diagonal.unfolding n)
        (Diagonal.gap (fun b => !b) (Diagonal.unfolding n))) ∧
      (∀ n k, ¬ ∀ g, Diagonal.Says Eq (Diagonal.unfolding (n + 1 + k)) g →
        Diagonal.Says Eq (Diagonal.unfolding n) g) ∧
      ¬ ∀ n, ∃ i, i < L ∧ ∀ x, stock i x = Diagonal.gap (fun b => !b) (Diagonal.unfolding n) x) ∧
    (∃ n : Nat, R_max < floor + metaTowerDraw n) ∧
    (classCount xs3 c1OCoarse < classCount xs3 c1OStar ∧
      classCount xs3 c1OStar < classCount xs3 c1OFine ∧
      Becoming.EndogenousHeadroomDP.extAdd (.fin 1)
        (worstTotalBurden xs3 acts2 c1Debit c1Iface c1OStar) = .fin 3) := by
  have hExceed : R_max < floor + metaTowerDraw (R_max + 1) := by
    have h1 : R_max + 1 ≤ (R_max + 1) * stepMetaDraw :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one (R_max + 1)).symm)
        (Nat.mul_le_mul_left (R_max + 1) hPos)
    have h2 : R_max + 1 ≤ metaTowerDraw (R_max + 1) :=
      Nat.le_trans h1 (hTower (R_max + 1))
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self R_max)
      (Nat.le_trans h2 (Nat.le_add_left _ floor))
  have hSweet := c1_coarse_viable_fine_sandwich
  exact ⟨Diagonal.unfolding_open L stock, ⟨R_max + 1, hExceed⟩,
    ⟨hSweet.2.2.1, hSweet.2.2.2.1, hSweet.2.2.2.2⟩⟩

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
  have hUncorr : ¬ OpenedCorrection.Correctable cogReading cogAcceptable cogExecutable st₀ := by
    intro ⟨π, hFits⟩
    have hF : false = π 0 := (hFits false).1
    have hT : true = π 0 := (hFits true).1
    exact Bool.noConfusion (hF.trans hT.symm)
  have hSt1Eq : st₁.O = cogOFine ∧ st₁.res = 4 := by
    have hObs0 : cogO₀.obs false = 0 := rfl
    change (closedLoopStep cogTensionPlant cogXs cogActs cogIface [cogProbe] false
      (initClosedState cogO₀ false 5)).O = cogOFine ∧
      (closedLoopStep cogTensionPlant cogXs cogActs cogIface [cogProbe] false
        (initClosedState cogO₀ false 5)).res = 4
    unfold closedLoopStep initClosedState
    rw [hObs0]
    dsimp only [latestObsClass]
    rw [cog_probe_some_at_0 5 (by decide)]
    exact ⟨rfl, by decide⟩
  have hCorr : OpenedCorrection.Correctable cogReading cogAcceptable cogExecutable st₁ := by
    refine ⟨fun o => Nat.beq o 2, fun s => ?_⟩
    unfold cogReading cogAcceptable cogExecutable
    rw [hSt1Eq.1, hSt1Eq.2]
    cases s
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, by decide⟩
  have hTrace : Generative.Trace
      (closedLoopProcess cogTensionPlant cogXs cogActs cogIface [cogProbe] false)
      st₀ [()] st₁ :=
    .cons ⟨trivial, rfl⟩ (.nil st₁)
  refine ⟨hProposal, ⟨⟨[()], hTrace⟩, hUncorr, hCorr⟩, fun w₀ => ?_⟩
  have hInit : cogInv (initClosedState cogO₀ w₀ 5) := by
    cases w₀ <;> exact .inl ⟨rfl, by decide, rfl⟩
  exact (headroom_gated_refinement_bound_and_kernel cogTensionPlant cogXs cogActs cogIface
    [cogProbe] cogO₀ w₀ 5 false cogInv cogInv_inductive hInit).2.2

def witnessFlowParams : FlowParams := ⟨1, 3, 3, 1, 1, 1, 1⟩

def GenuineCognitiveFlowLaw (fp : FlowParams) (res₀ : Nat) : Prop :=
  0 < fp.floor ∧
  2 ≤ fp.lag ∧
  fp.dHold < fp.dFast ∧
  fp.dSafe ≤ fp.renewSafe ∧
  Viability.Kernel (flowProcess (inhibitoryHoldStep fp))
    (fun st => fp.floor ≤ st.res) (initFlowState fp res₀) ∧
  ¬ Viability.Kernel (flowProcess (gatedSteerStep fp))
      (fun st => fp.floor ≤ st.res) (initFlowState fp res₀)

theorem genuineCognitiveFlowLaw_inhabited :
    GenuineCognitiveFlowLaw witnessFlowParams 7 := by
  have hMain := inhibitory_hold_strictly_widens_steerable_headroom
    witnessFlowParams 7 (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide, by decide, by decide, by decide, hMain.2.2.1, hMain.2.2.2.2.2⟩

theorem cognitiveFlow_evaluative_firewall {F Pos : Type}
    (p : Pos) (f : F) (region : Pos → F → Prop) (outside : ∃ p' f', ¬ region p' f')
    (T N K : Nat) :
    (GenuineCognitiveFlowLaw witnessFlowParams 7 ∧
      Rival (Pos := Pos) (F := F) (bounded region) ∧
      ¬ Unrestricted (Pos := Pos) (F := F) (bounded region)) ∧
    ¬ (∀ (pr : FlowParams × Nat),
        GenuineCognitiveFlowLaw pr.1 pr.2 → ∀ sig : Pos → Nat → F → Prop, Unrestricted sig) ∧
    ¬ (∀ (pr : FlowParams × Nat) (w : Pos → Nat → F → Nat),
        GenuineCognitiveFlowLaw pr.1 pr.2 →
        EvaluativeIndependence.PositiveWeight w →
        EvaluativeIndependence.NonWindowMyopic w T N K) ∧
    ¬ (∀ (pr : FlowParams × Nat)
         (ord : EvaluativeIndependence.TwoPartyProfile → EvaluativeIndependence.TwoPartyProfile → Prop),
        GenuineCognitiveFlowLaw pr.1 pr.2 →
        EvaluativeIndependence.StrictOrder ord →
        EvaluativeIndependence.StrictParetoMonotone ord →
        ∀ a b, EvaluativeIndependence.BothSupported b → ¬ EvaluativeIndependence.BothSupported a → ord b a) ∧
    (¬ (∀ (pr : FlowParams × Nat)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        GenuineCognitiveFlowLaw pr.1 pr.2 →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.riskyLottery EvaluativeIndependence.safeLottery) ∧
     ¬ (∀ (pr : FlowParams × Nat)
          (pref : EvaluativeIndependence.TwoOutcomeLottery → EvaluativeIndependence.TwoOutcomeLottery → Prop),
        GenuineCognitiveFlowLaw pr.1 pr.2 →
        EvaluativeIndependence.StrictOrder pref →
        EvaluativeIndependence.SwapInvariant pref →
        EvaluativeIndependence.StochasticDominanceMonotone pref →
        pref EvaluativeIndependence.safeLottery EvaluativeIndependence.riskyLottery)) := by
  have hInh : GenuineCognitiveFlowLaw (witnessFlowParams, 7).1 (witnessFlowParams, 7).2 :=
    genuineCognitiveFlowLaw_inhabited
  exact ⟨Becoming.dynamicsLaw_admits_rival (law := fun pr : FlowParams × Nat => GenuineCognitiveFlowLaw pr.1 pr.2) hInh outside,
    Becoming.dynamicsLaw_cannot_entail_unrestricted (law := fun pr : FlowParams × Nat => GenuineCognitiveFlowLaw pr.1 pr.2) hInh p f,
    EvaluativeIndependence.nonWindowMyopic_not_entails (law := fun pr : FlowParams × Nat => GenuineCognitiveFlowLaw pr.1 pr.2) hInh T N K,
    (EvaluativeIndependence.bothSupported_preference_not_entails (law := fun pr : FlowParams × Nat => GenuineCognitiveFlowLaw pr.1 pr.2) hInh).2,
    EvaluativeIndependence.risk_attitude_not_entails_both (law := fun pr : FlowParams × Nat => GenuineCognitiveFlowLaw pr.1 pr.2) hInh⟩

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

def interoceptiveSalience (warnMargin floor level : Nat) : Bool :=
  Nat.ble level (floor + warnMargin)

def effectiveAttnWindow (routineWin urgentWin warnMargin floor level : Nat) : Nat :=
  if interoceptiveSalience warnMargin floor level then urgentWin else routineWin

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

def synthesizeResidualProbe {X Act : Type} (P : Plant X Act) (O : Partition X)
    (a : Act) (probeDraw : Nat) : Probe X :=
  ⟨fun x => pairCode (O.obs (P.next x a)) (P.stepDraw x a), probeDraw⟩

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
  let p := synthesizeResidualProbe P O₀ a probeDraw
  have hSep : p.read x₁ ≠ p.read x₂ := by
    intro hEq
    obtain ⟨hN, hD⟩ := pairCode_inj hEq
    exact hBehavDiv.elim (fun h => h hN) (fun h => h hD)
  have hDiffO : (splitBy O₀ p).obs x₁ ≠ (splitBy O₀ p).obs x₂ :=
    fun hEq => hSep (pairCode_inj hEq).2
  have hCount := classCount_lt_of_refines_split (splitBy_refines xs O₀ p) hx₁ hx₂ hSameObs hDiffO
  have hAdm : RefineAdmissible cogXs cogActs cogTensionPlant.stepDebit cogIface
      cogTensionPlant.floor cogO₀ 5 cogSynthProbe :=
    (refineAdmissibleBool_true_iff _ _ _ _ _ _ _ _).mp rfl
  let st₀ := initClosedState cogO₀ false 5
  let st₁ := closedLoopStep cogTensionPlant cogXs cogActs cogIface [cogSynthProbe] false st₀
  have hUncorr : ¬ OpenedCorrection.Correctable cogReading cogAcceptable cogExecutable st₀ := by
    intro ⟨π, hFits⟩
    have hF : false = π 0 := (hFits false).1
    have hT : true = π 0 := (hFits true).1
    exact Bool.noConfusion (hF.trans hT.symm)
  have hSt1Eq : st₁.O = splitBy cogO₀ cogSynthProbe ∧ st₁.res = 4 := by
    have hObs0 : cogO₀.obs false = 0 := rfl
    have hSel : selectProbe cogXs cogActs cogTensionPlant.stepDebit cogIface
        cogTensionPlant.floor cogO₀ [cogSynthProbe] [⟨0, 5, none⟩] = some (0, cogSynthProbe) := rfl
    show (closedLoopStep cogTensionPlant cogXs cogActs cogIface [cogSynthProbe] false
      (initClosedState cogO₀ false 5)).O = splitBy cogO₀ cogSynthProbe ∧
      (closedLoopStep cogTensionPlant cogXs cogActs cogIface [cogSynthProbe] false
        (initClosedState cogO₀ false 5)).res = 4
    unfold closedLoopStep initClosedState
    rw [hObs0]
    dsimp only [latestObsClass]
    rw [hSel]
    exact ⟨rfl, by decide⟩
  have hCorr : OpenedCorrection.Correctable cogReading cogAcceptable cogExecutable st₁ := by
    refine ⟨fun o => !(Nat.beq o 0), fun s => ?_⟩
    unfold cogReading cogAcceptable cogExecutable
    rw [hSt1Eq.1, hSt1Eq.2]
    cases s
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, by decide⟩
  have hTrace : Generative.Trace
      (closedLoopProcess cogTensionPlant cogXs cogActs cogIface [cogSynthProbe] false)
      st₀ [()] st₁ :=
    .cons ⟨trivial, rfl⟩ (.nil st₁)
  exact ⟨⟨hSameObs, hSep⟩, hCount, hAdm, ⟨[()], hTrace⟩, hUncorr, hCorr⟩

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
  have hUncorr : ¬ OpenedCorrection.Correctable xorReading xorAcceptable xorExecutable st₀ := by
    intro ⟨π, hFits⟩
    have hFF : false = π 0 := (hFits (false, false)).1
    have hFT : true = π 0 := (hFits (false, true)).1
    exact Bool.noConfusion (hFF.trans hFT.symm)
  have hSt1Eq : st₁.O = oXorFine ∧ st₁.res = 5 := by
    have hObs0 : oConstXor.obs (false, false) = 0 := rfl
    have hSel : selectProbe xsXor actsXor xorPlant.stepDebit ifaceZeroXor xorPlant.floor oConstXor
        [pXorJoint] [⟨0, 5, none⟩] = some (0, pXorJoint) := rfl
    show (closedLoopStep xorPlant xsXor actsXor ifaceZeroXor [pXorJoint] false
      (initClosedState oConstXor (false, false) 5)).O = oXorFine ∧
      (closedLoopStep xorPlant xsXor actsXor ifaceZeroXor [pXorJoint] false
        (initClosedState oConstXor (false, false) 5)).res = 5
    unfold closedLoopStep initClosedState
    rw [hObs0]
    dsimp only [latestObsClass]
    rw [hSel]
    exact ⟨rfl, by decide⟩
  have hCorr : OpenedCorrection.Correctable xorReading xorAcceptable xorExecutable st₁ := by
    refine ⟨fun o => Nat.beq o (oXorFine.obs (false, true)) || Nat.beq o (oXorFine.obs (true, false)),
      fun s => ?_⟩
    unfold xorReading xorAcceptable xorExecutable
    rw [hSt1Eq.1, hSt1Eq.2]
    rcases s with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> exact ⟨rfl, by decide⟩
  have hTrace : Generative.Trace
      (closedLoopProcess xorPlant xsXor actsXor ifaceZeroXor [pXorJoint] false)
      st₀ [()] st₁ :=
    .cons ⟨trivial, rfl⟩ (.nil st₁)
  exact ⟨rfl, hAdm, rfl, rfl, rfl, ⟨[()], hTrace⟩, hUncorr, hCorr⟩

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

/-! ## 8. Wave 3A — Downward Skill Compilation (`観 → 習`) vs. Ossification -/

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

/-! ## 9. Wave 3B — Guardian-Free Mutual Co-Regulation (Echo Chamber vs. Bootstrap) -/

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

/-! ## 10. Wave 3C — Multi-Step `k`-Horizon Trajectory Synthesis (Delayed Traps) -/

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

/-! ## 11. Wave 4 — Collective Network Wisdom Propagation vs. Flat Majority Lock -/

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

/-! ## 12. Wave 5A — Counterfactual Imagination vs. Self-Consistent Delusion (`P̂ ≠ P`) -/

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

/-! ## 13. Wave 5B — Macro-Action / Option Synthesis (Inventing What Can Be Done) -/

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
