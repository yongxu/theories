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

namespace GenerativeViability

open Becoming
open Becoming.EndogenousHeadroomDP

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

/-! ## The Hold Witness -/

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

/-! ## 8b. Parametric Cross-Substrate Pillar II (`OrderedFlowSpec`) -/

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

end GenerativeViability
