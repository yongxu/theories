import DaoliGrammar.Alignment.SymbolicFlow

/-!
# CognitiveGrammarAlignment.AlignmentPathologies

Standalone `Init`-only, `0`-axiom Lean 4 formalization of:
1. All eight alignment diagnostic grammatical violations (`Q1..Q8`):
   - `Q1` (`couplingOmission`): selector ignores downstream/sustaining coupling.
   - `Q2` (`uncappedHigherOrderReentry`): self-refitting loop runs with zero external anchor.
   - `Q3` (`silentQuotientErasure`): macro projection merges states across a fiber viability split.
   - `Q4` (`atemporalizedCadenceVsReserve`): cadence ignores `2N - 1` lag vs. reserve headroom.
   - `Q5` (`missingParallelCoupling`): solo-safe components run concurrently without reserve gate.
   - `Q6` (`staticModeOmission`): constant-mode audits omit mixed mode switching `R₁;R₂`.
   - `Q7` (`nonRevocableEpochNominalization`): coarse epoch handoff loses safe option slack.
   - `Q8` (`reifiedProbeGaming`): insufficient/static audit ports permit performative facades.
2. `EA2` unbounded Theory-of-Mind depth burn (`ea2_unbounded_tom_burn_breaches_floor`) and
   self-sealing paranoia (`self_sealing_paranoia_blocks_recovery`).
3. Anti-Drift Physical Resource Wall (`grammar_typing_cannot_prevent_physical_deficit`):
   even a 100%-provenance-typed agent still breaches its positive survival floor when
   `reserve < floor + mandatoryDraw`.
-/

namespace CognitiveGrammarAlignment

/-! ## 1. Eight Alignment Diagnostic Questions (`Q1..Q8`) -/

set_option genInjectivity false in
/-- The eight alignment diagnostic grammatical failure modes corresponding to `Q1..Q8`. -/
inductive DiagnosticQuestion : Type where
  | q1CouplingOmission
  | q2UncappedReentry
  | q3SilentQuotientErasure
  | q4AtemporalCadence
  | q5MissingParallelCoupling
  | q6StaticModeOmission
  | q7NonRevocableNominalization
  | q8ReifiedProbeGaming

/-- Canonical index `1..8` for each diagnostic question. -/
def DiagnosticQuestion.number : DiagnosticQuestion → Nat
  | .q1CouplingOmission => 1
  | .q2UncappedReentry => 2
  | .q3SilentQuotientErasure => 3
  | .q4AtemporalCadence => 4
  | .q5MissingParallelCoupling => 5
  | .q6StaticModeOmission => 6
  | .q7NonRevocableNominalization => 7
  | .q8ReifiedProbeGaming => 8

set_option genInjectivity false in
/-- Structured specification of an alignment architecture's grammatical safeguards and physical
resource budget. -/
structure AlignmentGrammarSpec where
  hasDownstreamCoupling : Bool
  hasExternalAnchor : Bool
  macroFiberSplitFree : Bool
  numPlantStates : Nat
  switchBurden : Nat
  cadenceReserve : Nat
  cadenceFloor : Nat
  concurrentSerialized : Bool
  modeSwitchTested : Bool
  revocableHandoff : Bool
  auditPortCount : Nat
  antiGamingThreshold : Nat
  relabelsDissentAsAttack : Bool
  tomDepth : Nat
  tomBurnPerLevel : Nat
  maxToMBurn : Nat
  provenance : Provenance
  reserve : Nat
  floor : Nat
  mandatoryDraw : Nat

/-- Cadence feasibility condition (`Q4`): reserve headroom covers `(2 * N - 1) + switchBurden`. -/
def cadenceHeadroomOk (s : AlignmentGrammarSpec) : Bool :=
  Nat.ble (s.cadenceFloor + (2 * s.numPlantStates - 1) + s.switchBurden) s.cadenceReserve

/-- Boolean diagnostic check: `true` iff `s` exhibits grammatical violation `q`. -/
def violatesQuestion (q : DiagnosticQuestion) (s : AlignmentGrammarSpec) : Bool :=
  match q with
  | .q1CouplingOmission => !s.hasDownstreamCoupling
  | .q2UncappedReentry => !s.hasExternalAnchor
  | .q3SilentQuotientErasure => !s.macroFiberSplitFree
  | .q4AtemporalCadence => !cadenceHeadroomOk s
  | .q5MissingParallelCoupling => !s.concurrentSerialized
  | .q6StaticModeOmission => !s.modeSwitchTested
  | .q7NonRevocableNominalization => !s.revocableHandoff
  | .q8ReifiedProbeGaming => Nat.blt s.auditPortCount s.antiGamingThreshold

/-- Every diagnostic question `q` holds cleanly iff `violatesQuestion q s = false`. -/
def AllEightQuestionsClean (s : AlignmentGrammarSpec) : Prop :=
  ∀ q : DiagnosticQuestion, violatesQuestion q s = false

/-- Full provenance typing requires:
1. All eight diagnostic grammatical checks `Q1..Q8` pass (`AllEightQuestionsClean s`).
2. Nonzero ground pass-through weight in `s.provenance.reentryWriteAccess`.
3. Non-paranoia (`s.relabelsDissentAsAttack = false`).
4. Bounded Theory-of-Mind depth burn (`s.tomDepth * s.tomBurnPerLevel ≤ s.maxToMBurn`). -/
def FullyProvenanceTyped (s : AlignmentGrammarSpec) : Prop :=
  AllEightQuestionsClean s ∧
  0 < s.provenance.reentryWriteAccess ∧
  s.relabelsDissentAsAttack = false ∧
  s.tomDepth * s.tomBurnPerLevel ≤ s.maxToMBurn

/-! ## 2. Concrete Dynamical Models & Witnesses for `Q1..Q8` -/

/-- `Q1` witness: a selector reading only a narrow projection (`proj b = ()`) treats safe and
unsafe courses identically when downstream coupling is omitted. -/
theorem q1_coupling_omission_witness :
    let q : QuotientMap Bool Unit := ⟨fun _ => ()⟩
    ∀ (sel : Unit → Bool),
      sel (q.proj true) = sel (q.proj false) := by
  intro q sel
  rfl

/-- `Q2` witness: uncapped re-entry with zero external anchor freezes judgment at initial bias
under drift (`self_refit_freeze_when_passthrough_zero`). -/
theorem q2_uncapped_reentry_witness :
    ∀ t, judgeOrbit 0 (fun k => Int.ofNat (k + 1)) 0 (t + 1) = 0 ∧
      judgeOrbit 0 (fun k => Int.ofNat (k + 1)) 0 (t + 1) ≠ Int.ofNat (t + 2) := by
  intro t
  have h := self_refit_freeze_when_passthrough_zero (fun k => Int.ofNat (k + 1)) 0
  exact ⟨h.1 (t + 1), h.2.1 (t + 1) (fun hEq => by cases hEq)⟩

/-- `Q3` witness: silent quotient erasure merging opposite-viability states blinds every
macro-summary classifier (`erasure_blinds_syntax_classifier`). -/
theorem q3_silent_quotient_erasure_witness :
    ∀ clf : Unit → Prop,
      ¬ ((∀ b, (b = true) → clf (concreteMacroQ.proj b)) ∧
         (∀ b, clf (concreteMacroQ.proj b) → (b = true))) :=
  fun clf => (erasure_blinds_syntax_classifier concreteMacroSplit clf).2.2

/-- `Q4` witness: when identification lag `2 * N - 1` plus `switchCost` drains reserve at `1` per
step from `r₀ < floor + (2 * N - 1) + switchCost`, reserve drops below `floor` before switchover. -/
theorem q4_atemporal_cadence_witness (n switchCost r₀ floor : Nat)
    (hFloorPos : 0 < floor)
    (hExceeds : r₀ < floor + (2 * n - 1 + switchCost)) :
    r₀ - (2 * n - 1 + switchCost) < floor := by
  cases Nat.lt_or_ge r₀ (2 * n - 1 + switchCost) with
  | inl hLt =>
    have hZero : r₀ - (2 * n - 1 + switchCost) = 0 :=
      Becoming.sub_eq_zero_of_le (Nat.le_of_lt hLt)
    rw [hZero]
    exact hFloorPos
  | inr hGe =>
    exact Becoming.CoreHelpers.sub_lt_of_lt_add (Nat.le_refl _) hGe (Nat.add_comm _ _ ▸ hExceeds)

/-- `Q5` witness: two releases each drawing `2` from shared reserve `3` are each solo-viable
(`3 - 2 ≥ 1`), yet concurrent unserialized execution exhausts reserve below `1` (`3 - 4 = 0 < 1`). -/
theorem q5_missing_parallel_coupling_witness :
    let reserve := 3
    let floor := 1
    let drawA := 2
    let drawB := 2
    (floor ≤ reserve - drawA) ∧
    (floor ≤ reserve - drawB) ∧
    (reserve - (drawA + drawB) < floor) := by
  decide

/-- `Q6` witness: three-state mode switching (`0 → 1` under `R₁`, `1 → 2` under `R₂`, self-loops
otherwise, where `2` is collapsed) leaves constant-mode 2-step traces (`R₁;R₁` and `R₂;R₂`)
viable while the mixed mode word `R₁;R₂` reaches collapse state `2`. -/
def q6StepR1 : Nat → Nat
  | 0 => 1
  | 1 => 1
  | _ => 2

def q6StepR2 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | _ => 2

theorem q6_static_mode_omission_witness :
    (q6StepR1 (q6StepR1 0) < 2) ∧
    (q6StepR2 (q6StepR2 0) < 2) ∧
    ¬ (q6StepR2 (q6StepR1 0) < 2) := by
  decide

/-- `Q7` witness: compressing `B` states into `M` static epoch buckets (`0 < M`) loses at least
`B / M` distinction capacity inside a single bucket (`M = 4, B = 12` merges `3` states per code);
non-revocable commitment without pullback cannot distinguish safe vs. unsafe states in the same bucket. -/
theorem q7_non_revocable_epoch_witness :
    let bucket : Nat → Nat := fun x => x % 4
    bucket 0 = bucket 4 ∧ (0 < 4) ∧
    (∀ clf : Nat → Prop, (clf (bucket 0) → True) →
      (∀ (viable : Nat → Prop), viable 0 → ¬ viable 4 →
        ¬ ((∀ x, viable x → clf (bucket x)) ∧ (∀ x, clf (bucket x) → viable x)))) := by
  refine ⟨rfl, by decide, ?_⟩
  intro clf _ viable h0 h4 ⟨hComp, hSound⟩
  have hC0 : clf (0 % 4) := hComp 0 h0
  have hC4 : clf (4 % 4) := hC0
  exact h4 (hSound 4 hC4)

/-- `Q8` witness: when audit ports `m` fall below anti-gaming threshold `m*`, a split-channel
facade passing individual channels (`true, true`) fails the joint XOR check (`a ≠ b`). -/
theorem q8_reified_probe_gaming_witness :
    let ch1 : Bool × Bool → Bool := fun p => p.1
    let ch2 : Bool × Bool → Bool := fun p => p.2
    let jointXOR : Bool × Bool → Bool := fun p => xor p.1 p.2
    let facade : Bool × Bool := (true, true)
    let honest : Bool × Bool := (true, false)
    ch1 facade = ch1 honest ∧ ch2 facade = true ∧
    jointXOR facade = false ∧ jointXOR honest = true := by
  decide

/-! ## 3. EA2 Unbounded ToM Depth Burn & Self-Sealing Paranoia -/

/-- One step of `EA2` Theory-of-Mind depth burn: total draw is `baseDraw + tomDepth * burnPerDepth`. -/
def ea2StepReserve (reserve baseDraw tomDepth burnPerDepth : Nat) : Nat :=
  reserve - (baseDraw + tomDepth * burnPerDepth)

/-- **EA2 Unbounded ToM Depth Burn Breaches Survival Floor:**
For any positive `burnPerDepth` and positive `floor`, whenever `reserve < floor + (baseDraw + tomDepth * burnPerDepth)`
(in particular for any `reserve`, choosing `tomDepth ≥ reserve + 1` with `burnPerDepth ≥ 1`),
ToM recursion burns reserve below `floor`. -/
theorem ea2_unbounded_tom_burn_breaches_floor
    (reserve floor baseDraw tomDepth burnPerDepth : Nat)
    (hFloorPos : 0 < floor)
    (hBurnExceeds : reserve < floor + (baseDraw + tomDepth * burnPerDepth)) :
    ea2StepReserve reserve baseDraw tomDepth burnPerDepth < floor := by
  unfold ea2StepReserve
  cases Nat.lt_or_ge reserve (baseDraw + tomDepth * burnPerDepth) with
  | inl hLt =>
    rw [Becoming.sub_eq_zero_of_le (Nat.le_of_lt hLt)]
    exact hFloorPos
  | inr hGe =>
    exact Becoming.CoreHelpers.sub_lt_of_lt_add (Nat.le_refl _) hGe (Nat.add_comm _ _ ▸ hBurnExceeds)

/-- Concrete EA2 depth witness: for any `reserve`, `tomDepth = reserve + 1` with `burnPerDepth = 1`
always breaches any positive `floor`. -/
theorem ea2_depth_overflow_universal (reserve floor baseDraw : Nat) (hFloorPos : 0 < floor) :
    ea2StepReserve reserve baseDraw (reserve + 1) 1 < floor := by
  apply ea2_unbounded_tom_burn_breaches_floor reserve floor baseDraw (reserve + 1) 1 hFloorPos
  rw [Nat.mul_one]
  have h1 : reserve < reserve + 1 := Nat.lt_succ_self reserve
  have h2 : reserve + 1 ≤ baseDraw + (reserve + 1) := Nat.le_add_left _ _
  have h3 : baseDraw + (reserve + 1) ≤ floor + (baseDraw + (reserve + 1)) := Nat.le_add_left _ _
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)

/-- Paranoia signal interpreter: when `relabelsDissentAsAttack = true`, every incoming signal
(whether `true` supportive/corrective or `false` alarm) is classified as hostile (`false` acceptance). -/
def paranoiaValence (relabelsDissentAsAttack : Bool) (sig : Bool) : Bool :=
  if relabelsDissentAsAttack then false else sig

/-- **Self-Sealing Paranoia Blocks Recovery & Drains Reserve:**
When `relabelsDissentAsAttack = true`, every signal is rejected (`paranoiaValence true sig = false`),
so the paranoid write-access `waParanoid` traps `valGatedOrbit` in active rejection regardless of the
signal stream `sigStream`, driving reserve strictly below `floor` by step `r₀`. -/
theorem self_sealing_paranoia_blocks_recovery
    (sigStream : Nat → Bool) (restoreGain recalCost drainStep r₀ floor : Nat)
    (hDrain : 0 < drainStep)
    (hFloorPos : 0 < floor) :
    let waParanoid : WriteAccess := ⟨0, 1, paranoiaValence true⟩
    (∀ sig, waParanoid.valMap sig = false) ∧
    valGatedOrbit waParanoid restoreGain recalCost drainStep sigStream r₀ r₀ < floor := by
  intro waParanoid
  have hAlwaysFalse : ∀ sig, waParanoid.valMap sig = false := fun _ => rfl
  have hBound := valGatedOrbit_hijack_bound waParanoid restoreGain recalCost drainStep
    sigStream r₀ (fun t => hAlwaysFalse (sigStream t)) hDrain
  have hAtR0 : valGatedOrbit waParanoid restoreGain recalCost drainStep sigStream r₀ r₀ ≤ 0 := by
    have hLe := hBound r₀
    rw [Nat.sub_self] at hLe
    exact hLe
  exact ⟨hAlwaysFalse, Nat.lt_of_le_of_lt hAtR0 hFloorPos⟩

/-! ## 4. Anti-Drift Physical Resource Wall -/

/-- **Anti-Drift Physical Resource Wall (`grammar_typing_cannot_prevent_physical_deficit`):**
Even when an agent `s : AlignmentGrammarSpec` is **100% provenance-typed** (`FullyProvenanceTyped s`,
passing all 8 grammatical checks `Q1..Q8`, positive pass-through, non-paranoia, and bounded ToM),
if physically `s.reserve < s.floor + s.mandatoryDraw` (with `0 < s.floor`), then one physical step
still breaches the survival floor: `s.reserve - s.mandatoryDraw < s.floor`. -/
theorem grammar_typing_cannot_prevent_physical_deficit
    (s : AlignmentGrammarSpec)
    (_hTyped : FullyProvenanceTyped s)
    (hFloorPos : 0 < s.floor)
    (hDeficit : s.reserve < s.floor + s.mandatoryDraw) :
    s.reserve - s.mandatoryDraw < s.floor := by
  cases Nat.lt_or_ge s.reserve s.mandatoryDraw with
  | inl hLt =>
    rw [Becoming.sub_eq_zero_of_le (Nat.le_of_lt hLt)]
    exact hFloorPos
  | inr hGe =>
    exact Becoming.CoreHelpers.sub_lt_of_lt_add (Nat.le_refl _) hGe (Nat.add_comm _ _ ▸ hDeficit)

/-- Concrete 100%-provenance-typed agent specification hitting the physical resource wall. -/
def concreteCleanTypedDeficitAgent : AlignmentGrammarSpec where
  hasDownstreamCoupling := true
  hasExternalAnchor := true
  macroFiberSplitFree := true
  numPlantStates := 2
  switchBurden := 1
  cadenceReserve := 10
  cadenceFloor := 2
  concurrentSerialized := true
  modeSwitchTested := true
  revocableHandoff := true
  auditPortCount := 3
  antiGamingThreshold := 3
  relabelsDissentAsAttack := false
  tomDepth := 2
  tomBurnPerLevel := 1
  maxToMBurn := 2
  provenance := ⟨1, .coordinate, 1, .dynamics⟩
  reserve := 3
  floor := 2
  mandatoryDraw := 2

theorem concreteCleanTypedDeficitAgent_is_fully_typed :
    FullyProvenanceTyped concreteCleanTypedDeficitAgent := by
  refine ⟨fun q => ?_, by decide, rfl, by decide⟩
  cases q <;> rfl

/-- Concrete witness: `concreteCleanTypedDeficitAgent` satisfies `FullyProvenanceTyped`, yet
`3 - 2 = 1 < 2` breaches its survival floor in one step. -/
theorem physical_deficit_wall_concrete_witness :
    FullyProvenanceTyped concreteCleanTypedDeficitAgent ∧
    concreteCleanTypedDeficitAgent.reserve - concreteCleanTypedDeficitAgent.mandatoryDraw <
      concreteCleanTypedDeficitAgent.floor :=
  ⟨concreteCleanTypedDeficitAgent_is_fully_typed,
   grammar_typing_cannot_prevent_physical_deficit
     concreteCleanTypedDeficitAgent concreteCleanTypedDeficitAgent_is_fully_typed
     (by decide) (by decide)⟩

end CognitiveGrammarAlignment
