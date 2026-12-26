set_option autoImplicit false
set_option genInjectivity false

/-!
# Race Exit Comparison, E2/E3 Non-Equivalence, Deterrence Scaling, and Capture-on-Pause

**Main theorem.** `highCaptureTraceLocked`: Once a trajectory enters the high-capture quadrant, every post-pause trace remains locked inside it.

Pure `Init`-only formalization (zero `Mathlib` imports, no `sorry`)
addressing Route 3 item N1-05:

1. **Four-way same-condition comparison** (`race`, `decouple`, `pauseE2`, `slowdownE3`)
   evaluated over a single shared `ExitCondition` carrying `(capabilityStock, safeCeiling,
   capabilityRate, cognitiveTempo, cognitiveLag, coordinationCost, slowCoordCost,
   coordinationBudget, captureShare, captureThreshold, ruleInsulated, contestEmbedded,
   stallRisk, stallTolerance, decoupleRate, slowRate, horizon)`.
2. **Structural non-equivalence of `pauseE2` (stop/pause) and `slowdownE3` (slow below
   cognitive tempo)**: concrete same-condition witnesses where `pauseE2` succeeds while
   `slowdownE3` fails, and where `slowdownE3` succeeds while `pauseE2` fails (for both
   coordination/stall infeasibility and uninsulated capture-on-pause). This honors the
   explicit refusal to merge `E2` and `E3` (`2026-10-03-v4-direction-cooperation.md`).
3. **Deterrence / lid-pressure threshold** `q ≥ G / (G + L)` (cross-multiplied over `Nat`)
   and escalation as `G` grows: every fixed detection rate `q < 1` and fixed penalty `L`
   fails for some gain `G` (the proof uses `qNum * L + 1`). Includes the companion
   trust-threshold wall when `T > R` and `P > S`.
4. **Capture-on-pause counterexample and invariant quadrants** (modeled after the
   recursive-capture dynamics `ẋ = κ x(1-x)(ar-c)`, `ṙ = ε(bx-dr)` with `R_cap = ab/(cd) > 1`):
   both quadrants are forward-invariant. In one numerical example, one midpoint step with the
   share frozen above `1 / R_cap` moves an un-captured state into the capture quadrant `Q_H`.
   From the same start with insulated rules (`b_p = 0`) it does not. A second example starts
   below the threshold and moves into `Q_L`.

## Honest scope boundaries

- All predicates are explicit discrete `Nat` models over author-specified parameters.
- Real-world values of `(capabilityRate, cognitiveTempo, cognitiveLag, G, L, R_cap)` and
  whether a real pause can insulate rule-making (`b_p = 0`) are external empirical questions
  (`验 ⊭`), and which exit ordering society ought to adopt is a normative choice (`独 ⊭`).
-/

namespace Dao.Alignment.Theory.RaceExitComparison

/-! ## Section 1: Four-Way Same-Condition Exit Comparison -/

/-- The four regimes compared under identical conditions. -/
inductive ExitRegime where
  | race
  | decouple
  | pauseE2
  | slowdownE3
  deriving DecidableEq

/-- Shared condition tuple across all four regimes. -/
structure ExitCondition where
  capabilityStock : Nat
  safeCeiling : Nat
  capabilityRate : Nat
  cognitiveTempo : Nat
  cognitiveLag : Nat
  coordinationCost : Nat
  slowCoordCost : Nat
  coordinationBudget : Nat
  captureShare : Nat
  captureThreshold : Nat
  ruleInsulated : Bool
  contestEmbedded : Bool
  stallRisk : Nat
  stallTolerance : Nat
  decoupleRate : Nat
  slowRate : Nat
  horizon : Nat

/-- Effective capability advance rate per step under each regime.
`pauseE2` halts covered advance (`0`). `decouple` drops from `capabilityRate` to
`decoupleRate` only when struggle logic is removed (`contestEmbedded = false`). -/
def effectiveRate (cond : ExitCondition) : ExitRegime → Nat
  | .race => cond.capabilityRate
  | .decouple => if cond.contestEmbedded then cond.capabilityRate else cond.decoupleRate
  | .pauseE2 => 0
  | .slowdownE3 => cond.slowRate

/-- Stock reached during the epistemic/response lag window before correction acts. -/
def lagExposedStock (cond : ExitCondition) (regime : ExitRegime) : Nat :=
  cond.capabilityStock + effectiveRate cond regime * cond.cognitiveLag

/-- Lag-window safety: exposure before feedback arrives stays within the ceiling. -/
abbrev withinLagCeiling (cond : ExitCondition) (regime : ExitRegime) : Prop :=
  lagExposedStock cond regime ≤ cond.safeCeiling

/-- Catch-up by the evaluation horizon: accumulated capability does not outrun
cumulative cognitive understanding. -/
abbrev catchesUpByHorizon (cond : ExitCondition) (regime : ExitRegime) : Prop :=
  cond.capabilityStock + effectiveRate cond regime * cond.horizon ≤
    cond.cognitiveTempo * cond.horizon

/-- Uninsulated pause safety: freezing shares does not lock a practice past threshold. -/
abbrev pauseCaptureSafe (cond : ExitCondition) : Prop :=
  cond.ruleInsulated = true ∨ cond.captureShare ≤ cond.captureThreshold

/-- Regime success predicate evaluated on identical `cond`.
- `race`: stays within lag ceiling, catches up by horizon, and keeps pace within tempo
  (no coordination fee is assumed for continuing the race).
- `decouple`: requires struggle logic removed (`contestEmbedded = false`), lag safety,
  and horizon catch-up.
- `pauseE2`: halts growth (`0`), pays full pause coordination cost and stall risk, must
  be capture-safe while frozen, stay within lag ceiling, and catch up by horizon.
- `slowdownE3`: maintains strictly positive reduced pace (`0 < slowRate`), stays strictly
  below cognitive tempo (`slowRate < cognitiveTempo`), pays slowdown coordination cost,
  stays within lag ceiling, and catches up by horizon. -/
def regimeSucceeds (cond : ExitCondition) : ExitRegime → Prop
  | .race =>
      withinLagCeiling cond .race ∧
      catchesUpByHorizon cond .race ∧
      cond.capabilityRate ≤ cond.cognitiveTempo
  | .decouple =>
      cond.contestEmbedded = false ∧
      withinLagCeiling cond .decouple ∧
      catchesUpByHorizon cond .decouple
  | .pauseE2 =>
      withinLagCeiling cond .pauseE2 ∧
      catchesUpByHorizon cond .pauseE2 ∧
      cond.coordinationCost ≤ cond.coordinationBudget ∧
      cond.stallRisk ≤ cond.stallTolerance ∧
      pauseCaptureSafe cond
  | .slowdownE3 =>
      0 < cond.slowRate ∧
      cond.slowRate < cond.cognitiveTempo ∧
      withinLagCeiling cond .slowdownE3 ∧
      catchesUpByHorizon cond .slowdownE3 ∧
      cond.slowCoordCost ≤ cond.coordinationBudget

/-- `pauseE2` always minimizes effective advance rate across all four regimes. -/
theorem pauseMinimizesEffectiveRate (cond : ExitCondition) (regime : ExitRegime) :
    effectiveRate cond .pauseE2 ≤ effectiveRate cond regime :=
  Nat.zero_le _

/-- `pauseE2` always minimizes lag-window exposure across all four regimes. -/
theorem pauseMinimizesLagExposure (cond : ExitCondition) (regime : ExitRegime) :
    lagExposedStock cond .pauseE2 ≤ lagExposedStock cond regime := by
  unfold lagExposedStock
  change cond.capabilityStock + 0 * cond.cognitiveLag ≤
    cond.capabilityStock + effectiveRate cond regime * cond.cognitiveLag
  rw [Nat.zero_mul]
  exact Nat.add_le_add_left (Nat.zero_le _) cond.capabilityStock

/-- `pauseE2` minimizes cumulative capability stock at every horizon. -/
theorem pauseMinimizesHorizonStock (cond : ExitCondition) (regime : ExitRegime) :
    cond.capabilityStock + effectiveRate cond .pauseE2 * cond.horizon ≤
      cond.capabilityStock + effectiveRate cond regime * cond.horizon := by
  change cond.capabilityStock + 0 * cond.horizon ≤
    cond.capabilityStock + effectiveRate cond regime * cond.horizon
  rw [Nat.zero_mul]
  exact Nat.add_le_add_left (Nat.zero_le _) cond.capabilityStock

/-- Whenever `slowdownE3` succeeds, `pauseE2` automatically satisfies both lag safety
and horizon catch-up on the exact same condition. -/
theorem e3SuccessImpliesPausePhysicalSafety (cond : ExitCondition)
    (hE3 : regimeSucceeds cond .slowdownE3) :
    withinLagCeiling cond .pauseE2 ∧ catchesUpByHorizon cond .pauseE2 := by
  rcases hE3 with ⟨_, _, hLag, hCatch, _⟩
  exact ⟨Nat.le_trans (pauseMinimizesLagExposure cond .slowdownE3) hLag,
         Nat.le_trans (pauseMinimizesHorizonStock cond .slowdownE3) hCatch⟩

/-- Whenever `race` succeeds and decoupling keeps rate at or below `capabilityRate` with
`contestEmbedded = false`, `decouple` also succeeds without paying pause/slowdown costs. -/
theorem decoupleDominatesRaceWhenEmbeddedFree (cond : ExitCondition)
    (hFree : cond.contestEmbedded = false)
    (hRate : cond.decoupleRate ≤ cond.capabilityRate)
    (hRace : regimeSucceeds cond .race) :
    regimeSucceeds cond .decouple := by
  rcases hRace with ⟨hLag, hCatch, _⟩
  have hLagMono : lagExposedStock cond .decouple ≤ lagExposedStock cond .race := by
    unfold lagExposedStock effectiveRate
    rw [hFree]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right cond.cognitiveLag hRate) cond.capabilityStock
  have hCatchMono :
      cond.capabilityStock + effectiveRate cond .decouple * cond.horizon ≤
        cond.capabilityStock + effectiveRate cond .race * cond.horizon := by
    unfold effectiveRate
    rw [hFree]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right cond.horizon hRate) cond.capabilityStock
  exact ⟨hFree, Nat.le_trans hLagMono hLag, Nat.le_trans hCatchMono hCatch⟩

/-- Four-way summary theorem: under identical `cond`, `pauseE2` achieves minimal
lag exposure, `decouple` requires removing contest embedding, `slowdownE3` keeps a
strictly positive pace below cognitive tempo, and `race` succeeds only if unreduced
rate already fits lag ceiling and tempo. -/
theorem fourWaySameConditionSummary (cond : ExitCondition) :
    (∀ r : ExitRegime, lagExposedStock cond .pauseE2 ≤ lagExposedStock cond r) ∧
    (regimeSucceeds cond .decouple → cond.contestEmbedded = false) ∧
    (regimeSucceeds cond .slowdownE3 →
      0 < cond.slowRate ∧ cond.slowRate < cond.cognitiveTempo) ∧
    (regimeSucceeds cond .race → cond.capabilityRate ≤ cond.cognitiveTempo) :=
  ⟨pauseMinimizesLagExposure cond,
   fun h => h.1,
   fun h => ⟨h.1, h.2.1⟩,
   fun h => h.2.2⟩

/-! ## Section 2: Structural Non-Equivalence of E2 (Pause) and E3 (Slowdown) -/

/-- Witness where `pauseE2` succeeds while `race`, `decouple`, and `slowdownE3` all fail.
Any nonzero advance during `cognitiveLag = 2` pushes `4 + 1*2 = 6 > 5 = safeCeiling`. -/
def witnessE2Only : ExitCondition where
  capabilityStock := 4
  safeCeiling := 5
  capabilityRate := 4
  cognitiveTempo := 1
  cognitiveLag := 2
  coordinationCost := 2
  slowCoordCost := 1
  coordinationBudget := 3
  captureShare := 2
  captureThreshold := 5
  ruleInsulated := false
  contestEmbedded := true
  stallRisk := 1
  stallTolerance := 2
  decoupleRate := 3
  slowRate := 1
  horizon := 6

/-- Witness where `slowdownE3` succeeds while `pauseE2` fails due to coordination
cost and stall risk exceeding tolerance. -/
def witnessE3OnlyCost : ExitCondition where
  capabilityStock := 2
  safeCeiling := 10
  capabilityRate := 4
  cognitiveTempo := 2
  cognitiveLag := 2
  coordinationCost := 4
  slowCoordCost := 1
  coordinationBudget := 2
  captureShare := 2
  captureThreshold := 5
  ruleInsulated := false
  contestEmbedded := true
  stallRisk := 3
  stallTolerance := 1
  decoupleRate := 3
  slowRate := 1
  horizon := 4

/-- Witness where `slowdownE3` succeeds while `pauseE2` fails solely because an
uninsulated pause freezes incumbent share above the capture threshold (`7 > 5`). -/
def witnessE3OnlyCapture : ExitCondition where
  capabilityStock := 2
  safeCeiling := 10
  capabilityRate := 4
  cognitiveTempo := 2
  cognitiveLag := 2
  coordinationCost := 1
  slowCoordCost := 1
  coordinationBudget := 2
  captureShare := 7
  captureThreshold := 5
  ruleInsulated := false
  contestEmbedded := true
  stallRisk := 0
  stallTolerance := 1
  decoupleRate := 3
  slowRate := 1
  horizon := 4

/-- Witness where non-contest `decouple` succeeds while `race`, `pauseE2`, and
`slowdownE3` all fail. -/
def witnessDecoupleOnly : ExitCondition where
  capabilityStock := 4
  safeCeiling := 5
  capabilityRate := 4
  cognitiveTempo := 1
  cognitiveLag := 2
  coordinationCost := 5
  slowCoordCost := 5
  coordinationBudget := 1
  captureShare := 2
  captureThreshold := 5
  ruleInsulated := false
  contestEmbedded := false
  stallRisk := 0
  stallTolerance := 2
  decoupleRate := 0
  slowRate := 1
  horizon := 6

/-- Witness where all four regimes fail under severe race dynamics and zero budget. -/
def witnessAllFail : ExitCondition where
  capabilityStock := 4
  safeCeiling := 5
  capabilityRate := 4
  cognitiveTempo := 1
  cognitiveLag := 2
  coordinationCost := 2
  slowCoordCost := 1
  coordinationBudget := 0
  captureShare := 7
  captureThreshold := 5
  ruleInsulated := false
  contestEmbedded := true
  stallRisk := 3
  stallTolerance := 1
  decoupleRate := 3
  slowRate := 1
  horizon := 6

/-- On `witnessE2Only`, `pauseE2` succeeds while `race`, `decouple`, and `slowdownE3` fail. -/
theorem witnessE2OnlySeparates :
    regimeSucceeds witnessE2Only .pauseE2 ∧
    ¬ regimeSucceeds witnessE2Only .slowdownE3 ∧
    ¬ regimeSucceeds witnessE2Only .decouple ∧
    ¬ regimeSucceeds witnessE2Only .race := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, Or.inr (by decide)⟩
  · intro h
    exact absurd h.2.2.1 (by decide)
  · intro h
    exact absurd h.1 (by decide)
  · intro h
    exact absurd h.1 (by decide)

/-- On `witnessE3OnlyCost`, `slowdownE3` succeeds while `pauseE2`, `decouple`, and `race` fail. -/
theorem witnessE3OnlyCostSeparates :
    regimeSucceeds witnessE3OnlyCost .slowdownE3 ∧
    ¬ regimeSucceeds witnessE3OnlyCost .pauseE2 ∧
    ¬ regimeSucceeds witnessE3OnlyCost .decouple ∧
    ¬ regimeSucceeds witnessE3OnlyCost .race := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · intro h
    exact absurd h.2.2.1 (by decide)
  · intro h
    exact absurd h.1 (by decide)
  · intro h
    exact absurd h.2.2 (by decide)

/-- On `witnessE3OnlyCapture`, `slowdownE3` succeeds while `pauseE2` fails specifically
because `pauseCaptureSafe` fails (`ruleInsulated = false` and `7 > 5`). -/
theorem witnessE3OnlyCaptureSeparates :
    regimeSucceeds witnessE3OnlyCapture .slowdownE3 ∧
    ¬ regimeSucceeds witnessE3OnlyCapture .pauseE2 ∧
    ¬ pauseCaptureSafe witnessE3OnlyCapture := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · intro h
    rcases h.2.2.2.2 with hIns | hShare
    · exact absurd hIns (by decide)
    · exact absurd hShare (by decide)
  · intro hCap
    rcases hCap with hIns | hShare
    · exact absurd hIns (by decide)
    · exact absurd hShare (by decide)

/-- On `witnessDecoupleOnly`, `decouple` succeeds while the other three regimes fail. -/
theorem witnessDecoupleOnlySeparates :
    regimeSucceeds witnessDecoupleOnly .decouple ∧
    ¬ regimeSucceeds witnessDecoupleOnly .pauseE2 ∧
    ¬ regimeSucceeds witnessDecoupleOnly .slowdownE3 ∧
    ¬ regimeSucceeds witnessDecoupleOnly .race := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, by decide, by decide⟩
  · intro h
    exact absurd h.2.2.1 (by decide)
  · intro h
    exact absurd h.2.2.2.2 (by decide)
  · intro h
    exact absurd h.1 (by decide)

/-- On `witnessAllFail`, no regime succeeds under the shared condition. -/
theorem witnessAllFailSeparates :
    ¬ regimeSucceeds witnessAllFail .race ∧
    ¬ regimeSucceeds witnessAllFail .decouple ∧
    ¬ regimeSucceeds witnessAllFail .pauseE2 ∧
    ¬ regimeSucceeds witnessAllFail .slowdownE3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; exact absurd h.1 (by decide)
  · intro h; exact absurd h.1 (by decide)
  · intro h; exact absurd h.2.2.1 (by decide)
  · intro h; exact absurd h.2.2.2.2 (by decide)

/-- `pauseE2` and `slowdownE3` are structurally incomparable: each succeeds on a
condition where the other fails. -/
theorem e2AndE3Incomparable :
    (∃ c : ExitCondition, regimeSucceeds c .pauseE2 ∧ ¬ regimeSucceeds c .slowdownE3) ∧
    (∃ c : ExitCondition, regimeSucceeds c .slowdownE3 ∧ ¬ regimeSucceeds c .pauseE2) :=
  ⟨⟨witnessE2Only, witnessE2OnlySeparates.1, witnessE2OnlySeparates.2.1⟩,
   ⟨witnessE3OnlyCost, witnessE3OnlyCostSeparates.1, witnessE3OnlyCostSeparates.2.1⟩⟩

/-- Direct refutation of merging `pauseE2` and `slowdownE3` into equivalent exits. -/
theorem e2NotEquivalentToE3 :
    ¬ (∀ c : ExitCondition, regimeSucceeds c .pauseE2 ↔ regimeSucceeds c .slowdownE3) := by
  intro hEq
  have hFalse : regimeSucceeds witnessE2Only .slowdownE3 :=
    (hEq witnessE2Only).mp witnessE2OnlySeparates.1
  exact witnessE2OnlySeparates.2.1 hFalse

/-! ## Section 3: Deterrence / Lid-Pressure Threshold and Escalation -/

/-- Exact cross-multiplied deterrence condition for detection probability
`q = qNum / qDen`, defection gain `gainG`, and caught penalty `penaltyL`:
`q ≥ G / (G + L)` written over `Nat` as `qDen * G ≤ qNum * (G + L)`. -/
def deterrenceHolds (qNum qDen gainG penaltyL : Nat) : Prop :=
  qDen * gainG ≤ qNum * (gainG + penaltyL)

/-! ## Private `Nat` Helpers -/

private theorem zeroAxAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem zeroAxSuccSubSucc (a b : Nat) : a.succ - b.succ = a - b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (a.succ - b.succ).pred = (a - b).pred
    rw [ih]

private theorem zeroAxSubAddCancel {a b : Nat} (h : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero b h)
    | succ a =>
      rw [zeroAxSuccSubSucc a b, Nat.add_succ]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem zeroAxMulAssoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem zeroAxMulRightComm (a b c : Nat) : a * b * c = a * c * b := by
  rw [zeroAxMulAssoc, Nat.mul_comm b c, ← zeroAxMulAssoc]

private theorem zeroAxLeOfAddLeAddRight {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem zeroAxLtOfMulLtMulLeft {a b c : Nat} (h : a * b < a * c) : b < c := by
  cases Nat.lt_or_ge b c with
  | inl hLt => exact hLt
  | inr hGe => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left a hGe) h)

private theorem natSubMulAdd {a b c : Nat} (h : b ≤ a) :
    (a - b) * c + b * c = a * c := by
  rw [← zeroAxAddMul, zeroAxSubAddCancel h]

/-- `q ≥ G / (G + L)` holds iff expected escaped gain `(1 - q) G` does not exceed
expected caught penalty `q L` (cross-multiplied, for `qNum ≤ qDen`). -/
theorem deterrenceIffExpectedPenaltyCoversGain {qNum qDen gainG penaltyL : Nat}
    (hProb : qNum ≤ qDen) :
    deterrenceHolds qNum qDen gainG penaltyL ↔
      (qDen - qNum) * gainG ≤ qNum * penaltyL := by
  have hDecomp : (qDen - qNum) * gainG + qNum * gainG = qDen * gainG :=
    natSubMulAdd hProb
  have hRhs : qNum * (gainG + penaltyL) = qNum * penaltyL + qNum * gainG := by
    rw [Nat.mul_add, Nat.add_comm]
  constructor
  · intro hDet
    have h1 : (qDen - qNum) * gainG + qNum * gainG ≤ qNum * penaltyL + qNum * gainG :=
      hDecomp.symm ▸ hRhs ▸ hDet
    exact zeroAxLeOfAddLeAddRight h1
  · intro hExp
    have h1 : (qDen - qNum) * gainG + qNum * gainG ≤ qNum * penaltyL + qNum * gainG :=
      Nat.add_le_add_right hExp (qNum * gainG)
    show qDen * gainG ≤ qNum * (gainG + penaltyL)
    exact hDecomp ▸ hRhs.symm ▸ h1

/-- Tightness at the exact threshold `q = G / (G + L)`: `G` suffices and any strictly
smaller numerator fails when `0 < G + L`. -/
theorem deterrenceTightAtThreshold (gainG penaltyL : Nat) :
    deterrenceHolds gainG (gainG + penaltyL) gainG penaltyL ∧
    (∀ qNum : Nat, qNum < gainG →
      ¬ deterrenceHolds qNum (gainG + penaltyL) gainG penaltyL) := by
  refine ⟨?_, ?_⟩
  · unfold deterrenceHolds
    rw [Nat.mul_comm (gainG + penaltyL) gainG]
    exact Nat.le_refl _
  · intro qNum hLt hDet
    unfold deterrenceHolds at hDet
    have hPos : 0 < gainG + penaltyL :=
      Nat.lt_of_le_of_lt (Nat.zero_le qNum) (Nat.lt_of_lt_of_le hLt (Nat.le_add_right gainG penaltyL))
    rw [Nat.mul_comm (gainG + penaltyL) gainG] at hDet
    have hBad : qNum * (gainG + penaltyL) < gainG * (gainG + penaltyL) :=
      Nat.mul_lt_mul_of_pos_right hLt hPos
    exact Nat.not_lt_of_ge hDet hBad

/-- Strict monotonicity of the required detection threshold `G / (G + L)` in `G`
(for positive penalty `L`). -/
theorem deterrenceThresholdStrictlyIncreases {g1 g2 penaltyL : Nat}
    (hLt : g1 < g2) (hPen : 0 < penaltyL) :
    g1 * (g2 + penaltyL) < g2 * (g1 + penaltyL) := by
  rw [Nat.mul_add, Nat.mul_add]
  have hComm : g1 * g2 = g2 * g1 := Nat.mul_comm g1 g2
  rw [hComm]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hLt hPen) (g2 * g1)

private theorem zeroAxSubPosOfLt {a b : Nat} (h : a < b) : 1 ≤ b - a := by
  have hSub : b - a + a = b := zeroAxSubAddCancel (Nat.le_of_lt h)
  cases hD : b - a with
  | zero =>
    rw [hD, Nat.zero_add] at hSub
    exact False.elim (Nat.not_lt_of_ge (hSub ▸ Nat.le_refl b) h)
  | succ k =>
    exact Nat.succ_le_succ (Nat.zero_le k)

/-- Lid-pressure escalation: for ANY imperfect detection rate `qNum < qDen` and ANY
fixed penalty `penaltyL`, setting `gainG = qNum * penaltyL + 1` breaks deterrence. -/
theorem lidPressureEscalation {qNum qDen penaltyL : Nat}
    (hImperfect : qNum < qDen) :
    ∃ gainG : Nat, ¬ deterrenceHolds qNum qDen gainG penaltyL := by
  refine ⟨qNum * penaltyL + 1, ?_⟩
  have hProb : qNum ≤ qDen := Nat.le_of_lt hImperfect
  intro hDet
  have hExp : (qDen - qNum) * (qNum * penaltyL + 1) ≤ qNum * penaltyL :=
    (deterrenceIffExpectedPenaltyCoversGain hProb).mp hDet
  have hDiffPos : 1 ≤ qDen - qNum := zeroAxSubPosOfLt hImperfect
  have hLower : qNum * penaltyL + 1 ≤ (qDen - qNum) * (qNum * penaltyL + 1) := by
    have h1 := Nat.mul_le_mul_right (qNum * penaltyL + 1) hDiffPos
    rw [Nat.one_mul] at h1
    exact h1
  exact Nat.not_lt_of_ge (Nat.le_trans hLower hExp) (Nat.lt_succ_self (qNum * penaltyL))

/-- Zero detection (`qNum = 0`) never deters any strictly positive defection gain,
regardless of the nominal penalty `penaltyL`. -/
theorem zeroDetectionNeverDeters {qDen gainG penaltyL : Nat}
    (hDen : 0 < qDen) (hGain : 0 < gainG) :
    ¬ deterrenceHolds 0 qDen gainG penaltyL := by
  intro hDet
  unfold deterrenceHolds at hDet
  rw [Nat.zero_mul] at hDet
  exact Nat.not_lt_of_ge hDet (Nat.mul_pos hDen hGain)

/-- Companion trust-threshold predicate (Prisoner's Dilemma / Assurance game):
cooperating yields `payoffR` against cooperator and `payoffS` against defector;
defecting yields `payoffT` against cooperator and `payoffP` against defector.
Cooperation is a best response under belief `p = pNum / pDen` (`pNum ≤ pDen`). -/
def coopBestResponse (pNum pDen payoffR payoffT payoffP payoffS : Nat) : Prop :=
  pNum * payoffT + (pDen - pNum) * payoffP ≤
    pNum * payoffR + (pDen - pNum) * payoffS

/-- Prisoner's Dilemma trust wall: whenever `R < T` and `S < P`, NO belief `p ∈ [0, 1]`
(with `pDen > 0`) makes cooperation a best response. -/
theorem prisonersDilemmaNoTrustSuffices {pNum pDen payoffR payoffT payoffP payoffS : Nat}
    (hDen : 0 < pDen)
    (hRT : payoffR < payoffT) (hSP : payoffS < payoffP) :
    ¬ coopBestResponse pNum pDen payoffR payoffT payoffP payoffS := by
  intro hBest
  unfold coopBestResponse at hBest
  cases Nat.eq_zero_or_pos pNum with
  | inl hZero =>
    rw [hZero, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add, Nat.sub_zero] at hBest
    exact Nat.not_lt_of_ge hBest (Nat.mul_lt_mul_of_pos_left hSP hDen)
  | inr hPos =>
    have hLeft : pNum * payoffR < pNum * payoffT := Nat.mul_lt_mul_of_pos_left hRT hPos
    have hRight : (pDen - pNum) * payoffS ≤ (pDen - pNum) * payoffP :=
      Nat.mul_le_mul_left (pDen - pNum) (Nat.le_of_lt hSP)
    have hStrict :
        pNum * payoffR + (pDen - pNum) * payoffS <
          pNum * payoffT + (pDen - pNum) * payoffP :=
      Nat.add_lt_add_of_lt_of_le hLeft hRight
    exact Nat.not_lt_of_ge hBest hStrict

/-! ## Section 4: Capture-on-Pause Counterexample and Invariant Quadrants -/

/-- Exact integer-scaled parameters for recursive capture
`ẋ = κ x(1 - x)(a r - c)`, `ṙ = ε(b x - d r)`, with `R_cap = (a * b) / (c * d)`.
Shares `x` and rule support `r` are measured in units of `1 / scale`. -/
structure CaptureParams where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  scale : Nat
  aPos : 0 < a
  dPos : 0 < d

/-- Discrete state `(x, r)` scaled by `p.scale`. -/
structure CaptureState where
  x : Nat
  r : Nat

/-- High-capture quadrant `Q_H = { x > 1/R_cap ∧ r > c/a }`. -/
def inHighCaptureQuadrant (p : CaptureParams) (s : CaptureState) : Prop :=
  p.c * p.d * p.scale < p.a * p.b * s.x ∧
  p.c * p.scale < p.a * s.r

/-- Low-capture quadrant `Q_L = { x < 1/R_cap ∧ r < c/a }`. -/
def inLowCaptureQuadrant (p : CaptureParams) (s : CaptureState) : Prop :=
  p.a * p.b * s.x < p.c * p.d * p.scale ∧
  p.a * s.r < p.c * p.scale

/-- General post-pause discrete transition compatible with any monotone, target-bracketed
discretization of `ẋ = κ x(1-x)(ar-c)` and `ṙ = ε(bx-dr)`. -/
structure PostPauseStep (p : CaptureParams) (s s' : CaptureState) : Prop where
  xUp : p.c * p.scale < p.a * s.r → s.x ≤ s'.x
  xDown : p.a * s.r < p.c * p.scale → s'.x ≤ s.x
  rUp : p.d * s.r < p.b * s.x → p.d * s.r < p.d * s'.r ∧ p.d * s'.r ≤ p.b * s.x
  rDown : p.b * s.x < p.d * s.r → p.b * s.x ≤ p.d * s'.r ∧ p.d * s'.r < p.d * s.r
  rEq : p.d * s.r = p.b * s.x → s'.r = s.r

/-- Exact midpoint relaxation step during a share-freezing pause with rule-conversion
rate `bPause` (`bPause = p.b` for ordinary pause; `bPause = 0` for insulated pause):
`2 * d * r' = d * r + bPause * x` and `x' = x`. -/
def pauseRelaxStep (p : CaptureParams) (bPause : Nat) (s s' : CaptureState) : Prop :=
  s'.x = s.x ∧ 2 * p.d * s'.r = p.d * s.r + bPause * s.x

/-- Exact equilibrium criterion for an ordinary pause: the resting rule support
`r_eq = b * x_p / d` favors capture (`a * r_eq > c * scale`) iff `x_p > 1 / R_cap`.
The statement is only this inequality, rearranged. It does not show that a pause reaches
this rest point. -/
theorem ordinaryPauseEquilibriumFavorsCaptureIff (p : CaptureParams) (xPause : Nat) :
    p.c * p.d * p.scale < p.a * (p.b * xPause) ↔
      p.c * p.d * p.scale < p.a * p.b * xPause := by
  have hEq : p.a * (p.b * xPause) = p.a * p.b * xPause := (zeroAxMulAssoc p.a p.b xPause).symm
  exact ⟨fun h => hEq ▸ h, fun h => hEq.symm ▸ h⟩

/-- Forward invariance of the high-capture quadrant `Q_H` under every valid post-pause
step: once a pause pushes `(x, r)` into `Q_H`, dominance stays locked across all steps. -/
theorem highCaptureQuadrantInvariant {p : CaptureParams} {s s' : CaptureState}
    (hQ : inHighCaptureQuadrant p s) (hStep : PostPauseStep p s s') :
    inHighCaptureQuadrant p s' := by
  rcases hQ with ⟨hX, hR⟩
  have hXLe : s.x ≤ s'.x := hStep.xUp hR
  have hX' : p.c * p.d * p.scale < p.a * p.b * s'.x :=
    Nat.lt_of_lt_of_le hX (Nat.mul_le_mul_left (p.a * p.b) hXLe)
  have hR' : p.c * p.scale < p.a * s'.r := by
    cases Nat.lt_or_ge (p.d * s.r) (p.b * s.x) with
    | inl hLt =>
      have hUp : p.d * s.r < p.d * s'.r := (hStep.rUp hLt).1
      have hRLt : s.r < s'.r := zeroAxLtOfMulLtMulLeft hUp
      exact Nat.lt_trans hR (Nat.mul_lt_mul_of_pos_left hRLt p.aPos)
    | inr hGe =>
      cases Nat.eq_or_lt_of_le hGe with
      | inl hEq =>
        exact (hStep.rEq hEq.symm).symm ▸ hR
      | inr hGt =>
        have hLo : p.b * s.x ≤ p.d * s'.r := (hStep.rDown hGt).1
        have hMul : p.a * (p.b * s.x) ≤ p.a * (p.d * s'.r) := Nat.mul_le_mul_left p.a hLo
        have hAssoc : p.a * p.b * s.x = p.a * (p.b * s.x) := zeroAxMulAssoc p.a p.b s.x
        have hBridge : p.c * p.d * p.scale < p.a * (p.d * s'.r) :=
          Nat.lt_of_lt_of_le (hAssoc ▸ hX) hMul
        have hReord1 : p.c * p.d * p.scale = p.d * (p.c * p.scale) := by
          rw [zeroAxMulRightComm p.c p.d p.scale, Nat.mul_comm (p.c * p.scale) p.d]
        have hReord2 : p.a * (p.d * s'.r) = p.d * (p.a * s'.r) := by
          rw [← zeroAxMulAssoc, Nat.mul_comm p.a p.d, zeroAxMulAssoc]
        exact zeroAxLtOfMulLtMulLeft (hReord2 ▸ hReord1 ▸ hBridge)
  exact ⟨hX', hR'⟩

/-- Forward invariance of the low-capture quadrant `Q_L` under every valid post-pause step. -/
theorem lowCaptureQuadrantInvariant {p : CaptureParams} {s s' : CaptureState}
    (hQ : inLowCaptureQuadrant p s) (hStep : PostPauseStep p s s') :
    inLowCaptureQuadrant p s' := by
  rcases hQ with ⟨hX, hR⟩
  have hXLe : s'.x ≤ s.x := hStep.xDown hR
  have hX' : p.a * p.b * s'.x < p.c * p.d * p.scale :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (p.a * p.b) hXLe) hX
  have hR' : p.a * s'.r < p.c * p.scale := by
    cases Nat.lt_or_ge (p.d * s.r) (p.b * s.x) with
    | inl hLt =>
      have hHi : p.d * s'.r ≤ p.b * s.x := (hStep.rUp hLt).2
      have hMul : p.a * (p.d * s'.r) ≤ p.a * (p.b * s.x) := Nat.mul_le_mul_left p.a hHi
      have hAssoc : p.a * p.b * s.x = p.a * (p.b * s.x) := zeroAxMulAssoc p.a p.b s.x
      have hBridge : p.a * (p.d * s'.r) < p.c * p.d * p.scale :=
        Nat.lt_of_le_of_lt hMul (hAssoc ▸ hX)
      have hReord1 : p.c * p.d * p.scale = p.d * (p.c * p.scale) := by
        rw [zeroAxMulRightComm p.c p.d p.scale, Nat.mul_comm (p.c * p.scale) p.d]
      have hReord2 : p.a * (p.d * s'.r) = p.d * (p.a * s'.r) := by
        rw [← zeroAxMulAssoc, Nat.mul_comm p.a p.d, zeroAxMulAssoc]
      exact zeroAxLtOfMulLtMulLeft (hReord2 ▸ hReord1 ▸ hBridge)
    | inr hGe =>
      cases Nat.eq_or_lt_of_le hGe with
      | inl hEq =>
        exact (hStep.rEq hEq.symm).symm ▸ hR
      | inr hGt =>
        have hDn : p.d * s'.r < p.d * s.r := (hStep.rDown hGt).2
        have hRLt : s'.r < s.r := zeroAxLtOfMulLtMulLeft hDn
        exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hRLt p.aPos) hR
  exact ⟨hX', hR'⟩

/-- Multi-step lock-in: once inside `Q_H`, every finite reachable sequence of
`PostPauseStep` transitions remains in `Q_H`. -/
inductive PostPauseTrace (p : CaptureParams) : CaptureState → CaptureState → Prop where
  | refl (s : CaptureState) : PostPauseTrace p s s
  | step {s t u : CaptureState} :
      PostPauseStep p s t → PostPauseTrace p t u → PostPauseTrace p s u

/-- Any finite post-pause trace starting in `Q_H` ends in `Q_H`. -/
theorem highCaptureTraceLocked {p : CaptureParams} {s u : CaptureState}
    (hQ : inHighCaptureQuadrant p s) (hTrace : PostPauseTrace p s u) :
    inHighCaptureQuadrant p u := by
  induction hTrace with
  | refl => exact hQ
  | step hStep _ ih => exact ih (highCaptureQuadrantInvariant hQ hStep)

/-- Any finite post-pause trace starting in `Q_L` ends in `Q_L`. -/
theorem lowCaptureTraceLocked {p : CaptureParams} {s u : CaptureState}
    (hQ : inLowCaptureQuadrant p s) (hTrace : PostPauseTrace p s u) :
    inLowCaptureQuadrant p u := by
  induction hTrace with
  | refl => exact hQ
  | step hStep _ ih => exact ih (lowCaptureQuadrantInvariant hQ hStep)

/-- Concrete parameters from the `R_cap = 5/2 > 1` regime:
`a = 2, b = 5, c = 2, d = 2, scale = 100`, saddle `x* = 40/100`, `r* = 100/100`. -/
def exampleCaptureParams : CaptureParams where
  a := 2
  b := 5
  c := 2
  d := 2
  scale := 100
  aPos := by decide
  dPos := by decide

/-- Pre-pause state above share threshold (`60 > 40`) yet STILL below rule saddle
(`80 < 100`, so `a * r = 160 < 200 = c * scale`: neutral-enough rules initially
disfavored the capturing practice). -/
def prePauseAboveThreshold : CaptureState := ⟨60, 80⟩

/-- Post-ordinary-pause state after one exact midpoint step (`b_p = 5`):
`r = 115 > 100`, strictly inside `Q_H`. -/
def postOrdinaryPauseCaptured : CaptureState := ⟨60, 115⟩

/-- Post-insulated-pause state from the exact same start after one exact midpoint step
(`b_p = 0`): `r = 40 < 100`. -/
def postInsulatedPauseDecayed : CaptureState := ⟨60, 40⟩

/-- Pre-pause state below share threshold (`30 < 40`) yet above rule saddle (`115 > 100`). -/
def prePauseBelowThreshold : CaptureState := ⟨30, 115⟩

/-- Post-ordinary-pause state below share threshold after one exact midpoint step:
`r = 95 < 100`, strictly inside `Q_L`. -/
def postOrdinaryPauseUnwound : CaptureState := ⟨30, 95⟩

/-- **Exact capture-on-pause counterexample**:
1. Before the pause, `prePauseAboveThreshold` is NOT in `Q_H` (rules still disfavor `E`).
2. One exact midpoint step of an ordinary pause (`b_p = 5`, share frozen at `60`) moves
   the state strictly into `Q_H` (`postOrdinaryPauseCaptured`).
3. Every finite post-pause trace starting there remains locked in `Q_H`.
4. From the exact same start, an insulated pause (`b_p = 0`) halves rule support to `40`
   and stays strictly below the rule saddle (`a * r < c * scale`). -/
theorem captureOnPauseCounterexample :
    ¬ inHighCaptureQuadrant exampleCaptureParams prePauseAboveThreshold ∧
    exampleCaptureParams.a * prePauseAboveThreshold.r <
      exampleCaptureParams.c * exampleCaptureParams.scale ∧
    pauseRelaxStep exampleCaptureParams exampleCaptureParams.b
      prePauseAboveThreshold postOrdinaryPauseCaptured ∧
    inHighCaptureQuadrant exampleCaptureParams postOrdinaryPauseCaptured ∧
    (∀ u : CaptureState,
      PostPauseTrace exampleCaptureParams postOrdinaryPauseCaptured u →
      inHighCaptureQuadrant exampleCaptureParams u) ∧
    pauseRelaxStep exampleCaptureParams 0
      prePauseAboveThreshold postInsulatedPauseDecayed ∧
    exampleCaptureParams.a * postInsulatedPauseDecayed.r <
      exampleCaptureParams.c * exampleCaptureParams.scale := by
  have hInQ : inHighCaptureQuadrant exampleCaptureParams postOrdinaryPauseCaptured :=
    ⟨by decide, by decide⟩
  refine ⟨?_, by decide, ⟨rfl, by decide⟩, hInQ,
          fun _ hTr => highCaptureTraceLocked hInQ hTr,
          ⟨rfl, by decide⟩, by decide⟩
  intro hQ
  exact absurd hQ.2 (by decide)

/-- Symmetry check: when share is frozen strictly below threshold (`30 < 40`), an
ordinary pause unwinds rule support from above saddle (`115 > 100`) strictly into `Q_L`
(`95 < 100`), which is then forward-invariant across all post-pause traces. -/
theorem ordinaryPauseBelowThresholdUnwinds :
    ¬ inLowCaptureQuadrant exampleCaptureParams prePauseBelowThreshold ∧
    pauseRelaxStep exampleCaptureParams exampleCaptureParams.b
      prePauseBelowThreshold postOrdinaryPauseUnwound ∧
    inLowCaptureQuadrant exampleCaptureParams postOrdinaryPauseUnwound ∧
    (∀ u : CaptureState,
      PostPauseTrace exampleCaptureParams postOrdinaryPauseUnwound u →
      inLowCaptureQuadrant exampleCaptureParams u) := by
  have hInL : inLowCaptureQuadrant exampleCaptureParams postOrdinaryPauseUnwound :=
    ⟨by decide, by decide⟩
  refine ⟨?_, ⟨rfl, by decide⟩, hInL, fun _ hTr => lowCaptureTraceLocked hInL hTr⟩
  intro hL
  exact absurd hL.2 (by decide)

end Dao.Alignment.Theory.RaceExitComparison
