import GenerativeViability.ReserveCoupledReading

/-!
# The Hold Before Steering (`GenerativeViability.HoldBeforeSteering`)

27 November 2026 in `GenerativeViability.ReserveCoupledReading`; split out on 30 November 2026
(row NPF), statements and proofs unchanged.
Zero Mathlib imports (`Init` + frozen `Becoming.*` + `GenerativeViability.Core` +
`GenerativeViability.ReserveCoupledReading` only), strictly zero axioms.

Proves L1 laws of a multi-timescale flow in which an early low-draw hold (`止`) keeps the floor
where steering at once falls (read, not proved, as inhibitory hold, confabulation and skill):

1. **Flow, narrative and hold (§2):**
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
   - `inhibitory_hold_buys_reading_and_avoids_debit`: the hold (`inhibitoryHoldStep`) coupled
     with `HeldForReading` and the mismatch debit `V_O` along admissible probe chains.
2. **The hold witness:** `HoldKeepsFloorSteerFalls` holds at `witnessFlowParams`
   (`holdKeepsFloorSteerFalls_witness`); that witness is what the core `not_entails` schemas
   (`Becoming.dynamicsLaw_admits_rival`, `dynamicsLaw_cannot_entail_unrestricted`,
   `EvaluativeIndependence.nonWindowMyopic_not_entails`, `bothSupported_preference_not_entails`,
   `risk_attitude_not_entails_both`) take.
3. **Hold under false alarms (§4):** `chronic_false_alarms_exhaust_rescue_headroom` proves the exact
   multi-phase `↔` threshold `floor + (alarmCount * dHold + holdDraw) ≤ res₀` and the `CF2`
   hyper-vigilant crash wall, while `calibrated_hold_cap_and_two_tick_confirm_rescue` proves
   allowance-capped and 2-tick confirmation-gated holding preserve the rescue band across
   arbitrary / isolated false alarms.
4. **Over any ordered scale (§8b, `OrderedFlowSpec`):** the flow and hold laws generalized over
   `Becoming.Viability.OrderedScale V` (`scale_inhibitory_hold_widens_headroom`,
   `scaleHold_at_lag_breach`, `scale_disturbance_breaks_headroom`), with the `Nat` case recovered
   (`nat_flow_via_ordered_spec`).
5. **Skill compilation (§9):**
   `skill_compilation_amortizes_deliberation_and_tripwire_prevents_ossification` proves that
   uncompiled deliberation drains reserve when `renewal < delibUpkeep`, ossified fast compilation
   crashes upon regime shift (`renewal < compiledUpkeep + mismatchDraw`), and tripwire-guarded
   compilation sustains stationary viability across arbitrary horizons `T` and re-enters `止`
   (`inhibitoryHoldStep`) across the shift.
-/

namespace GenerativeViability.HoldBeforeSteering

open Becoming
open Becoming.EndogenousHeadroomDP
open GenerativeViability.Core
open GenerativeViability.ReserveCoupledReading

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
      (fun c => HeldForReading.leastThrough m gain loss O.obs (O.obs c)) := by
  have hGains := HeldForReading.held_gains_iff m gain loss
  have hMono := (partition_leastThrough_optimal_and_monotone m gain loss O O' hRef).2
  exact ⟨hGains, hMono⟩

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
    (a_go a_off : Act)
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


end GenerativeViability.HoldBeforeSteering
