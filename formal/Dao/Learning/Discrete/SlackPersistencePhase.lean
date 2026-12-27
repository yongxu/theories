import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Continuation
import Dao.Core.Structure.EncounterSediment
import Dao.Learning.Discrete.OpenCompositionalGenesis
import Dao.Learning.Discrete.FiniteBudgetGenesis

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Phase Boundaries for Slack Persistence and Stepping-Stone Survival

Formalizes two discrete mechanisms governing whether a neutral depth-1 stepping-stone survives
long enough to enable depth-2 compositional assembly (matching the structural pattern of `Step7`
and `FiberSplit` in `Dao.Learning.Discrete.FiniteBudgetGenesis`), together with a dumb-baseline
dual check and a normative independence boundary:

1. **Two-compartment isolation vs. mixing-arbitrage `m`:** a stepping-stone lives in an isolated
   refuge compartment with local replenishment `g` and mixing-arbitrage leakage `m` into a dominant
   pool where immediate-payoff selection evicts low-immediate-payoff variants.
   - **Main theorem.** `compartmentIsolationPreservesSteppingStone`: when `m * H < r₀ + g * H`,
     refuge count stays positive through horizon `H` while the dominant pool evicts the
     stepping-stone, enabling exact stage-2 assembly of `meet u₁ c` to break `StageSame 1`.
   - **Main theorem.** `mixingArbitrageEvictsSteppingStone`: when `r₀ + g * H ≤ m * H`, mixing
     drains the refuge to `0` within `H` steps while the dominant pool also evicts `u₁`, keeping
     exact stage-2 composition zero outside `Gen 1` and trapping every subsequent
     `SupportPreserving` run in `FiberSplit` with no decoder.
   - **Main theorem.** `twoCompPhaseBoundaryIff`: exact cross-multiplied persistence boundary
     `0 < refugeRun g m r₀ H ↔ m * H < r₀ + g * H` (for `0 < r₀`).

2. **Non-stationary shock period `T_shock` vs. eviction deadline `T_evict`:** a discrete countdown
   model where stationary steps age the stepping-stone lineage toward irreversible eviction while
   periodic shocks reset the age to `0` if the lineage is still alive.
   - **Main theorem.** `shockPeriodVsEvictionPhaseBoundary`: for `0 < T_shock`, eternal survival
     holds if and only if `T_shock ≤ T_evict`, whereas extinction occurs by time `T_shock` if and
     only if `T_evict < T_shock`, with matching depth-2 assembly reachability vs. `FiberSplit`
     lockout.

3. **Recurrence-invariance check, budgeted active-choice comparison, and normative boundary:**
   - **Main theorem.** `fixedParameterTrajectoryOracleInvariant`: under identical fixed compartment
     and periodic-shock transition parameters (`twoCompStep` and `shockStep`), any trajectory
     parameterized by `oracle : Nat → Bool` that obeys the same initial state and step law equals
     `twoCompRun` / `shockRun` identically (a trivial recurrence-invariance check, not a claim
     about active planners).
   - **Main theorem.** `budgetedActiveReallocationComparison`: compares passive bet-hedging
     `⟨r₀, d₀⟩` against a budget-constrained active planner that may pay a reallocation/barrier
     fee `fee` from `d₀` to shift `shift` units into the refuge (`shift + fee ≤ d₀`), reduce
     mixing leakage `m` by `mixCut`, and pay per-step isolation upkeep `upkeep` reducing `g` to
     `g - upkeep` — showing exact two-sided tradeoffs (active beats passive in the marginal-drain
     regime while paying `fee` + `upkeep`; passive retains strictly larger dominant/total pool when
     already safe; over-taxed active loses to passive).
   - **Main theorem.** `persistenceDynamicsCannotEntailPreference`: invokes
     `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` to show that persistence dynamics laws
     alone do not entail a normative preference over safety versus exploration.

## Source -> Transformation -> Cost Ledger and Honest Scope

- **Sources (exogenous inputs, not derived internally):** encounter algebra `(U, meet, obs, G₀)`,
  initial refuge count `r₀`, local refuge replenishment `g`, mixing-arbitrage leakage `m`, assembly
  horizon `H`, shock period `T_shock`, eviction deadline `T_evict`, and normative target `Ought`.
- **Transformation:** discrete per-step refuge leakage and dominant eviction (`twoCompStep`),
  periodic shock age-reset with irreversible extinction (`shockStep`), and exact stage-2
  composition (`StageTwoExactCompose`) into depth-2 partner readout.
- **Costs and honest scope:**
  - Compartment isolation pays local replenishment `g` and forfeits dominant-pool pooling; periodic
    shocks do not resurrect already extinct lineages (`shockStepExtinctAbsorbing`).
  - `fixedParameterTrajectoryOracleInvariant` is strictly a fixed-parameter recurrence-invariance
    check: it constrains the `oracle`-indexed trajectory to the exact same `(g, m, r₀, d₀, H)` and
    `(T_shock, T_evict)` step law. For an active planner allowed to reallocate budget or alter
    mixing/replenishment at explicit cost, see `budgetedActiveReallocationComparison`.
  - `shockPeriodVsEvictionPhaseBoundary` proves persistence across shocks, not that a surviving
    lineage automatically learns a new concept after an environmental shift.
  - `persistenceDynamicsCannotEntailPreference` applies to laws independent of
    `SafetyExplorationPref`; evaluative choices over safety versus exploration remain outside
    descriptive dynamics.
  - All theorems are discrete finite-horizon/periodic models; they do not make empirical claims
    about real biological, neural, or organizational frequencies.
-/

namespace Dao.Learning.Discrete.SlackPersistencePhase

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Continuation
open Dao.Core.Structure.EncounterSediment
open Dao.Learning.Discrete.OpenCompositionalGenesis
open Dao.Learning.Discrete.FiniteBudgetGenesis

universe u v

/-! ## 1. Mechanism 1: Two-Compartment Isolation vs. Mixing-Arbitrage `m` -/

/-- Two-compartment state tracking one stepping-stone lineage across an isolated refuge compartment
and a dominant immediate-payoff compartment. -/
structure TwoCompState where
  refuge   : Nat
  dominant : Nat

/-- Single refuge-compartment step with local replenishment `g` (only when occupied, preserving
zero support) and mixing-arbitrage leakage `m`. -/
def refugeStep (g m r : Nat) : Nat :=
  if r = 0 then 0 else (r + g) - m

/-- Iterated refuge count after `t` steps starting from initial refuge count `r₀`. -/
def refugeRun (g m r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => refugeStep g m (refugeRun g m r₀ t)

/-- Coupled two-compartment step:
1. If `st.refuge = 0`, no replenishment or leakage occurs; the dominant pool applies `domEvict`.
2. If `0 < st.refuge`, the refuge generates `g` units locally, mixing transfers
   `leak := natMin (st.refuge + g) m` units into the dominant pool, and the dominant pool applies
   `domEvict` to `st.dominant + leak`. -/
def twoCompStep (g m : Nat) (domEvict : Nat → Nat) (st : TwoCompState) : TwoCompState :=
  if st.refuge = 0 then
    ⟨0, domEvict st.dominant⟩
  else
    ⟨(st.refuge + g) - natMin (st.refuge + g) m,
      domEvict (st.dominant + natMin (st.refuge + g) m)⟩

/-- Iterated coupled two-compartment dynamics for `t` steps. -/
def twoCompRun (g m : Nat) (domEvict : Nat → Nat) : Nat → TwoCompState → TwoCompState
  | 0, st => st
  | t + 1, st => twoCompStep g m domEvict (twoCompRun g m domEvict t st)

/-- Pre-eviction conservation of mass across the two compartments: transferring `leak` from
`refuge + g` to `dominant` preserves the total pool `st.refuge + g + st.dominant`. -/
theorem twoCompTransferConservesMass (g m : Nat) (st : TwoCompState) (hPos : 0 < st.refuge) :
    let pool := st.refuge + g
    let leak := natMin pool m
    (pool - leak) + (st.dominant + leak) = st.refuge + g + st.dominant := by
  intro pool leak
  have _ := hPos
  have hLeakLe : leak ≤ pool := natMinLeLeft pool m
  calc (pool - leak) + (st.dominant + leak)
      = (pool - leak) + (leak + st.dominant) := by rw [Nat.add_comm st.dominant leak]
    _ = ((pool - leak) + leak) + st.dominant := (Nat.add_assoc (pool - leak) leak st.dominant).symm
    _ = pool + st.dominant := by rw [subAddCancel hLeakLe]

/-- The refuge projection of `twoCompRun` matches `refugeRun` identically, regardless of the
dominant eviction rule `domEvict`. -/
theorem twoCompRunRefugeEq (g m : Nat) (domEvict : Nat → Nat) (st : TwoCompState) :
    ∀ t : Nat, (twoCompRun g m domEvict t st).refuge = refugeRun g m st.refuge t
  | 0 => rfl
  | t + 1 => by
    unfold twoCompRun refugeRun twoCompStep refugeStep
    have ih := twoCompRunRefugeEq g m domEvict st t
    rw [ih]
    match Nat.decEq (refugeRun g m st.refuge t) 0 with
    | isTrue h0 => rw [if_pos h0, if_pos h0]
    | isFalse hNe =>
      rw [if_neg hNe, if_neg hNe]
      change (refugeRun g m st.refuge t + g) - natMin (refugeRun g m st.refuge t + g) m =
        (refugeRun g m st.refuge t + g) - m
      rw [Nat.add_comm]
      have hMinComm : natMin (g + refugeRun g m st.refuge t) m =
          natMin m (g + refugeRun g m st.refuge t) := by
        unfold natMin
        match Nat.decLe (g + refugeRun g m st.refuge t) m,
              Nat.decLe m (g + refugeRun g m st.refuge t) with
        | isTrue h1, isTrue h2 => rw [if_pos h1, if_pos h2]; exact Nat.le_antisymm h1 h2
        | isTrue h1, isFalse _ => rw [if_pos h1, if_neg ‹_›]
        | isFalse _, isTrue h2 => rw [if_neg ‹_›, if_pos h2]
        | isFalse h1, isFalse h2 =>
          exact False.elim (h2 (Nat.le_of_lt (Nat.gt_of_not_le h1)))
      rw [hMinComm]
      exact subNatMinRight (g + refugeRun g m st.refuge t) m

/-- Under strict immediate-payoff eviction `domEvict := fun _ => 0`, the dominant compartment
holds `0` units of the stepping-stone after every positive step. -/
theorem twoCompRunDominantZero (g m : Nat) (st : TwoCompState) :
    ∀ t : Nat, 0 < t → (twoCompRun g m (fun _ => 0) t st).dominant = 0
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | t + 1, _ => by
    unfold twoCompRun twoCompStep
    match Nat.decEq (twoCompRun g m (fun _ => 0) t st).refuge 0 with
    | isTrue h0 => rw [if_pos h0]
    | isFalse hNe => rw [if_neg hNe]

/-- Closed form in the low-mixing regime `m ≤ g`: an occupied refuge grows linearly by `g - m`. -/
theorem refugeRunClosedFormGe {g m r₀ : Nat} (hLe : m ≤ g) (hPos : 0 < r₀) :
    ∀ t : Nat, refugeRun g m r₀ t = r₀ + t * (g - m)
  | 0 => by
    unfold refugeRun
    rw [Nat.zero_mul, Nat.add_zero]
  | t + 1 => by
    unfold refugeRun refugeStep
    have ih := refugeRunClosedFormGe hLe hPos t
    rw [ih]
    have hNe : r₀ + t * (g - m) ≠ 0 := by
      intro h0
      have hGt : 0 < r₀ + t * (g - m) := Nat.lt_of_lt_of_le hPos (Nat.le_add_right r₀ _)
      exact Nat.lt_irrefl 0 (h0 ▸ hGt)
    rw [if_neg hNe]
    have hG : g = (g - m) + m := (subAddCancel hLe).symm
    calc (r₀ + t * (g - m) + g) - m
        = (r₀ + t * (g - m) + ((g - m) + m)) - m := by conv => lhs; arg 1; arg 2; rw [hG]
      _ = ((r₀ + t * (g - m) + (g - m)) + m) - m := by
            rw [Nat.add_assoc (r₀ + t * (g - m)) (g - m) m]
      _ = r₀ + t * (g - m) + (g - m) := addSubCancel _ m
      _ = r₀ + (t * (g - m) + (g - m)) := Nat.add_assoc r₀ (t * (g - m)) (g - m)
      _ = r₀ + (t + 1) * (g - m) := by rw [← Nat.succ_mul]

/-- Closed form in the high-mixing regime `g < m`: refuge count decays linearly by `m - g` until
hitting `0` (absorbing). -/
theorem refugeRunClosedFormLt {g m r₀ : Nat} (hLt : g < m) :
    ∀ t : Nat, refugeRun g m r₀ t = r₀ - t * (m - g)
  | 0 => by
    unfold refugeRun
    rw [Nat.zero_mul, Nat.sub_zero]
  | t + 1 => by
    unfold refugeRun refugeStep
    have ih := refugeRunClosedFormLt (r₀ := r₀) hLt t
    rw [ih]
    have hM : m = (m - g) + g := (subAddCancel (Nat.le_of_lt hLt)).symm
    match Nat.decEq (r₀ - t * (m - g)) 0 with
    | isTrue h0 =>
      rw [if_pos h0]
      have hStep : r₀ - (t + 1) * (m - g) = (r₀ - t * (m - g)) - (m - g) := by
        rw [Nat.succ_mul, subSub]
      rw [hStep, h0, Nat.zero_sub]
    | isFalse hNe =>
      rw [if_neg hNe]
      have hStep : r₀ - (t + 1) * (m - g) = (r₀ - t * (m - g)) - (m - g) := by
        rw [Nat.succ_mul, subSub]
      rw [hStep]
      calc (r₀ - t * (m - g) + g) - m
          = (r₀ - t * (m - g) + g) - ((m - g) + g) := by conv => lhs; arg 2; rw [hM]
        _ = (r₀ - t * (m - g)) - (m - g) := natAddSubAddRight (r₀ - t * (m - g)) (m - g) g

/-- Exact cross-multiplied phase boundary for refuge persistence through horizon `H` (zero division,
zero floats, zero truncating subtraction on the threshold):
for `0 < r₀`, `0 < refugeRun g m r₀ H ↔ m * H < r₀ + g * H`. -/
theorem twoCompPhaseBoundaryIff {g m r₀ H : Nat} (hPos : 0 < r₀) :
    0 < refugeRun g m r₀ H ↔ m * H < r₀ + g * H := by
  cases Nat.lt_or_ge g m with
  | inr hLe =>
    rw [refugeRunClosedFormGe hLe hPos H]
    refine ⟨fun _ => ?_, fun _ => Nat.lt_of_lt_of_le hPos (Nat.le_add_right r₀ _)⟩
    have hMulLe : m * H ≤ g * H := Nat.mul_le_mul_right H hLe
    exact Nat.lt_of_le_of_lt hMulLe (Nat.lt_add_of_pos_left hPos)
  | inl hLt =>
    rw [refugeRunClosedFormLt hLt H]
    have hSplit : m * H = (m - g) * H + g * H := by
      calc m * H = ((m - g) + g) * H := by rw [subAddCancel (Nat.le_of_lt hLt)]
        _ = (m - g) * H + g * H := addMulSplit (m - g) g H
    constructor
    · intro hRemPos
      have hLtR0 : H * (m - g) < r₀ := by
        cases Nat.lt_or_ge (H * (m - g)) r₀ with
        | inl h => exact h
        | inr hGe =>
          exact False.elim (Nat.lt_irrefl 0 ((subEqZeroOfLe hGe) ▸ hRemPos))
      have hMulLt : (m - g) * H < r₀ := by rwa [Nat.mul_comm]
      rw [hSplit]
      exact Nat.add_lt_add_right hMulLt (g * H)
    · intro hThresh
      rw [hSplit] at hThresh
      have hMulLt : (m - g) * H < r₀ := by
        have h1 : g * H + (m - g) * H < g * H + r₀ := by
          rw [Nat.add_comm (g * H) ((m - g) * H), Nat.add_comm (g * H) r₀]
          exact hThresh
        exact ltOfAddLtAddLeft h1
      rw [Nat.mul_comm] at hMulLt
      exact subPosOfLt hMulLt

/-- Exact phase boundary stated directly on the coupled two-compartment dynamics `twoCompRun` with
strict dominant eviction. -/
theorem twoCompRunPhaseBoundaryIff {g m r₀ d₀ H : Nat} (hPos : 0 < r₀) :
    0 < (twoCompRun g m (fun _ => 0) H ⟨r₀, d₀⟩).refuge ↔ m * H < r₀ + g * H := by
  rw [twoCompRunRefugeEq]
  exact twoCompPhaseBoundaryIff hPos

/-- Merged population count exposed to stage-2 assembly from a two-compartment system:
- the stepping-stone `u₁` combines its surviving refuge count and dominant-pool count;
- every other variant carries `basePop`. -/
def twoCompPop {U : Type u} [DecidableEq U]
    (u₁ : U) (st : TwoCompState) (basePop : U → Nat) (u : U) : Nat :=
  if u = u₁ then st.refuge + st.dominant else basePop u

/-- **Mechanism 1 (Isolation Preserves Stepping-Stone):**
on any staged encounter algebra where `(s₁, s₂)` stay indistinguishable through stage 1 and
depth-2 partner `meet u₁ c` breaks them, if mixing-arbitrage stays below the exact phase threshold
`m * H < r₀ + g * H`, then:
1. the dominant compartment evicts `u₁` (`dominant = 0` for `0 < H`);
2. the refuge keeps `u₁` strictly positive through horizon `H`;
3. exact stage-2 composition deposits positive count on `meet u₁ c`, breaking `StageSame 1`. -/
theorem compartmentIsolationPreservesSteppingStone {U : Type u} {O : Type v} [DecidableEq U]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop)
    {s₁ s₂ u₁ c : U} (hNeCU1 : c ≠ u₁)
    (hU1Gen : Gen meet G₀ 1 u₁) (hCGen : Gen meet G₀ 0 c)
    (hTargetSep : partnerReadout meet obs (meet u₁ c) s₁ ≠
      partnerReadout meet obs (meet u₁ c) s₂)
    {g m r₀ d₀ H : Nat} (hR0 : 0 < r₀) (hH : 0 < H)
    (hBelow : m * H < r₀ + g * H)
    (basePop : U → Nat) (hBaseC : 0 < basePop c)
    (compose : (U → Nat) → (U → Nat))
    (hComp : StageTwoExactCompose meet G₀ compose) :
    let stH := twoCompRun g m (fun _ => 0) H ⟨r₀, d₀⟩
    let popH := twoCompPop u₁ stH basePop
    stH.dominant = 0 ∧
    0 < stH.refuge ∧
    0 < popH u₁ ∧
    0 < compose popH (meet u₁ c) ∧
    partnerReadout meet obs (meet u₁ c) s₁ ≠ partnerReadout meet obs (meet u₁ c) s₂ := by
  intro stH popH
  have hDom0 : stH.dominant = 0 := twoCompRunDominantZero g m ⟨r₀, d₀⟩ H hH
  have hRefPos : 0 < stH.refuge := (twoCompRunPhaseBoundaryIff (d₀ := d₀) hR0).mpr hBelow
  have hPopU1 : 0 < popH u₁ := by
    show 0 < (if u₁ = u₁ then stH.refuge + stH.dominant else basePop u₁)
    rw [if_pos rfl, hDom0, Nat.add_zero]
    exact hRefPos
  have hPopC : 0 < popH c := by
    show 0 < (if c = u₁ then stH.refuge + stH.dominant else basePop c)
    rw [if_neg hNeCU1]
    exact hBaseC
  exact ⟨hDom0, hRefPos, hPopU1, hComp.2 popH u₁ c hU1Gen (Or.inl hCGen) hPopU1 hPopC, hTargetSep⟩

/-- **Mechanism 1 (Mixing-Arbitrage Evicts Stepping-Stone):**
when mixing-arbitrage reaches or exceeds the exact threshold `r₀ + g * H ≤ m * H`, the refuge is
drained to `0` by horizon `H` while the dominant pool evicts `u₁`. Provided `basePop` holds zero
outside `G₀ ∪ {u₁}`, exact stage-2 composition stays `0` outside `Gen 1`, locking every subsequent
`SupportPreserving` run inside `FiberSplit` with no decoder. -/
theorem mixingArbitrageEvictsSteppingStone {U : Type u} {O : Type v}
    [DecidableEq U] [DecidableEq O]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) [hSeedDec : ∀ u, Decidable (G₀ u)]
    (Novel : U → Prop) {s₁ s₂ u₁ : U}
    (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    (hStage1 : StageSame meet obs G₀ 1 s₁ s₂)
    {g m r₀ d₀ H : Nat} (hR0 : 0 < r₀) (hH : 0 < H)
    (hAbove : r₀ + g * H ≤ m * H)
    (basePop : U → Nat) (hBaseOnlySeed : ∀ u, ¬ G₀ u → basePop u = 0)
    (compose : (U → Nat) → (U → Nat))
    (hComp : StageTwoExactCompose meet G₀ compose)
    (sels : List ((U → Nat) → (U → Nat)))
    (hSelsPres : ∀ sel, sel ∈ sels → SupportPreserving sel) :
    let stH := twoCompRun g m (fun _ => 0) H ⟨r₀, d₀⟩
    let popH := twoCompPop u₁ stH basePop
    stH.refuge = 0 ∧
    stH.dominant = 0 ∧
    popH u₁ = 0 ∧
    (∀ u, ¬ Gen meet G₀ 1 u → compose popH u = 0) ∧
    (∀ u, 0 < selRun sels (compose popH) u →
      partnerReadout meet obs u s₁ = partnerReadout meet obs u s₂ ∧
      FiberSplit (partnerReadout meet obs u) Novel ∧
      ¬ ∃ d : O → Prop, ∀ s, Novel s ↔ d (partnerReadout meet obs u s)) := by
  intro stH popH
  have hRef0 : stH.refuge = 0 := by
    match Nat.decEq stH.refuge 0 with
    | isTrue h => exact h
    | isFalse hNe =>
      have hPos : 0 < stH.refuge := Nat.pos_of_ne_zero hNe
      have hLt := (twoCompRunPhaseBoundaryIff (d₀ := d₀) hR0).mp hPos
      exact False.elim (Nat.not_lt_of_ge hAbove hLt)
  have hDom0 : stH.dominant = 0 := twoCompRunDominantZero g m ⟨r₀, d₀⟩ H hH
  have hPopU1Zero : popH u₁ = 0 := by
    show (if u₁ = u₁ then stH.refuge + stH.dominant else basePop u₁) = 0
    rw [if_pos rfl, hRef0, hDom0]
  have hZeroOutside1 : ∀ u, ¬ Gen meet G₀ 1 u → compose popH u = 0 := by
    intro u hNot1
    refine hComp.1 popH u hNot1 (fun a b _ _ hEq => ?_)
    have hNonSeedZero : ∀ x, ¬ G₀ x → popH x = 0 := fun x hx => by
      show (if x = u₁ then stH.refuge + stH.dominant else basePop x) = 0
      match decEq x u₁ with
      | isTrue hX => rw [if_pos hX, hRef0, hDom0]
      | isFalse hX => rw [if_neg hX]; exact hBaseOnlySeed x hx
    match hSeedDec a with
    | isFalse hNotGA => exact Or.inl (hNonSeedZero a hNotGA)
    | isTrue hGA =>
      match hSeedDec b with
      | isFalse hNotGB => exact Or.inr (hNonSeedZero b hNotGB)
      | isTrue hGB => exact False.elim (hNot1 (Or.inr ⟨a, b, hGA, hGB, hEq.symm⟩))
  have hNo := noOriginOutsideStageSupport meet obs G₀ 1 Novel hN₁ hN₂ hStage1
    sels hSelsPres (compose popH) hZeroOutside1
  exact ⟨hRef0, hDom0, hPopU1Zero, hZeroOutside1, hNo.2⟩

/-- Exact two-compartment phase dichotomy separating preservation from eviction at `m * H = r₀ + g * H`. -/
theorem twoCompDichotomy {g m r₀ d₀ H : Nat} (hR0 : 0 < r₀) :
    (m * H < r₀ + g * H ∧ 0 < (twoCompRun g m (fun _ => 0) H ⟨r₀, d₀⟩).refuge) ∨
    (r₀ + g * H ≤ m * H ∧ (twoCompRun g m (fun _ => 0) H ⟨r₀, d₀⟩).refuge = 0) := by
  cases Nat.lt_or_ge (m * H) (r₀ + g * H) with
  | inl hLt =>
    exact Or.inl ⟨hLt, (twoCompRunPhaseBoundaryIff (d₀ := d₀) hR0).mpr hLt⟩
  | inr hGe =>
    refine Or.inr ⟨hGe, ?_⟩
    match Nat.decEq (twoCompRun g m (fun _ => 0) H ⟨r₀, d₀⟩).refuge 0 with
    | isTrue h0 => exact h0
    | isFalse hNe =>
      have hLt := (twoCompRunPhaseBoundaryIff (d₀ := d₀) hR0).mp (Nat.pos_of_ne_zero hNe)
      exact False.elim (Nat.not_lt_of_ge hGe hLt)

/-! ## 2. Mechanism 2: Non-Stationary Shock Period `T_shock` vs. Eviction Time `T_evict` -/

/-- State of a stepping-stone lineage under periodic environmental shocks:
`age` counts consecutive stationary steps elapsed since the last shock; `extinct` records
irreversible eviction (support-preserving: shocks cannot resurrect an extinct lineage). -/
structure ShockState where
  age     : Nat
  extinct : Bool

/-- Single discrete step under periodic shock interval `T_shock` and eviction deadline `T_evict`:
- Once extinct, the lineage stays extinct forever.
- If `T_evict < s.age + 1`, eviction fires before the shock can replenish it.
- Otherwise, if `0 < T_shock` and `(t + 1) % T_shock = 0`, the shock resets `age` to `0`.
- Otherwise, stationary aging increments `age` by `1`. -/
def shockStep (T_shock T_evict t : Nat) (s : ShockState) : ShockState :=
  match s.extinct with
  | true => s
  | false =>
    match Nat.decLt T_evict (s.age + 1) with
    | isTrue _ => ⟨s.age + 1, true⟩
    | isFalse _ =>
      match Nat.decLt 0 T_shock, Nat.decEq ((t + 1) % T_shock) 0 with
      | isTrue _, isTrue _ => ⟨0, false⟩
      | _, _ => ⟨s.age + 1, false⟩

/-- Iterated periodic-shock trajectory starting alive at `age = 0`. -/
def shockRun (T_shock T_evict : Nat) : Nat → ShockState
  | 0 => ⟨0, false⟩
  | t + 1 => shockStep T_shock T_evict t (shockRun T_shock T_evict t)

/-- Extinction is absorbing: once wiped out, no later shock can resurrect the lineage. -/
theorem shockStepExtinctAbsorbing (T_shock T_evict t : Nat) (s : ShockState)
    (hExt : s.extinct = true) : (shockStep T_shock T_evict t s).extinct = true := by
  unfold shockStep
  rw [hExt]
  exact hExt

private theorem modSuccEqZeroOrSucc {p t : Nat} (hp : 0 < p) :
    ((t + 1) % p = 0) ∨ ((t + 1) % p = t % p + 1 ∧ t % p + 1 < p) := by
  have hModLt : t % p < p := (divModDecomp hp t).2
  cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hModLt) with
  | inl hEq =>
    left
    have hDecomp : t = (t / p) * p + t % p := (divModDecomp hp t).1
    have hNext : t + 1 = (t / p) * p + p := by
      calc t + 1 = ((t / p) * p + t % p) + 1 := congrArg (· + 1) hDecomp
        _ = (t / p) * p + (t % p + 1) := Nat.add_assoc _ _ _
        _ = (t / p) * p + p := congrArg ((t / p) * p + ·) hEq
    rw [hNext, modAddSelf p hp ((t / p) * p)]
    have hZero : ((t / p) * p) % p = 0 := by
      have h := modMulAddSelf hp 0 (t / p)
      rw [Nat.add_zero] at h
      exact h
    exact hZero
  | inr hLt =>
    right
    refine ⟨?_, hLt⟩
    have hDecomp : t = (t / p) * p + t % p := (divModDecomp hp t).1
    have hNext : t + 1 = p * (t / p) + (t % p + 1) := by
      calc t + 1 = ((t / p) * p + t % p) + 1 := congrArg (· + 1) hDecomp
        _ = (t / p) * p + (t % p + 1) := Nat.add_assoc _ _ _
        _ = p * (t / p) + (t % p + 1) := by rw [Nat.mul_comm (t / p) p]
    rw [hNext]
    exact modMulAddOfLt hp hLt (t / p)

/-- Closed form when `T_shock ≤ T_evict` (and `0 < T_shock`): the lineage never goes extinct and
its age cycles cleanly as `t % T_shock`. -/
theorem shockRunSurvivesClosedForm {T_shock T_evict : Nat}
    (hPos : 0 < T_shock) (hLe : T_shock ≤ T_evict) :
    ∀ t : Nat, shockRun T_shock T_evict t = ⟨t % T_shock, false⟩
  | 0 => by
    unfold shockRun
    have h0 : 0 % T_shock = 0 := modEqSelfOfLt hPos hPos
    rw [h0]
  | t + 1 => by
    unfold shockRun shockStep
    rw [shockRunSurvivesClosedForm hPos hLe t]
    have hAgeLe : t % T_shock + 1 ≤ T_evict :=
      Nat.le_trans (Nat.succ_le_of_lt (divModDecomp hPos t).2) hLe
    dsimp only
    match Nat.decLt T_evict (t % T_shock + 1) with
    | isTrue hBad => exact False.elim (Nat.not_lt_of_ge hAgeLe hBad)
    | isFalse _ =>
      match Nat.decLt 0 T_shock with
      | isFalse hBad => exact False.elim (hBad hPos)
      | isTrue _ =>
        match Nat.decEq ((t + 1) % T_shock) 0 with
        | isTrue hMod0 => exact congrArg (fun a => ShockState.mk a false) hMod0.symm
        | isFalse hModNe =>
          cases modSuccEqZeroOrSucc (t := t) hPos with
          | inl h0 => exact False.elim (hModNe h0)
          | inr hSucc => exact congrArg (fun a => ShockState.mk a false) hSucc.1.symm

/-- Before eviction hits (`t ≤ T_evict < T_shock`), the lineage ages strictly step-by-step. -/
private theorem shockRunBeforeEviction {T_shock T_evict : Nat}
    (hPos : 0 < T_shock) (hLt : T_evict < T_shock) :
    ∀ t : Nat, t ≤ T_evict → shockRun T_shock T_evict t = ⟨t, false⟩
  | 0, _ => rfl
  | t + 1, hLe => by
    unfold shockRun shockStep
    have ih := shockRunBeforeEviction hPos hLt t (Nat.le_trans (Nat.le_succ t) hLe)
    rw [ih]
    dsimp only
    match Nat.decLt T_evict (t + 1) with
    | isTrue hBad => exact False.elim (Nat.not_lt_of_ge hLe hBad)
    | isFalse _ =>
      match Nat.decLt 0 T_shock with
      | isFalse hBad => exact False.elim (hBad hPos)
      | isTrue _ =>
        have hModSelf : (t + 1) % T_shock = t + 1 :=
          modEqSelfOfLt hPos (Nat.lt_of_le_of_lt hLe hLt)
        match Nat.decEq ((t + 1) % T_shock) 0 with
        | isTrue h0 => exact False.elim (succNeZero t (hModSelf.symm.trans h0))
        | isFalse _ => rfl

/-- When `T_evict < T_shock`, eviction fires at step `T_evict + 1` (at or before the first shock
at `T_shock`) and stays permanently extinct for every `t ≥ T_evict + 1`. -/
theorem shockRunEvictedBeforeShock {T_shock T_evict : Nat}
    (hPos : 0 < T_shock) (hLt : T_evict < T_shock) :
    ∀ t : Nat, T_evict + 1 ≤ t → (shockRun T_shock T_evict t).extinct = true
  | 0, h => False.elim (Nat.not_succ_le_zero T_evict h)
  | t + 1, hLe => by
    cases Nat.eq_or_lt_of_le hLe with
    | inl hEq =>
      have ht : t = T_evict := Nat.succ.inj hEq.symm
      rw [ht]
      unfold shockRun shockStep
      rw [shockRunBeforeEviction hPos hLt T_evict (Nat.le_refl T_evict)]
      dsimp only
      match Nat.decLt T_evict (T_evict + 1) with
      | isTrue _ => rfl
      | isFalse hBad => exact False.elim (hBad (Nat.lt_succ_self T_evict))
    | inr hGt =>
      unfold shockRun
      exact shockStepExtinctAbsorbing T_shock T_evict t (shockRun T_shock T_evict t)
        (shockRunEvictedBeforeShock hPos hLt t (Nat.le_of_succ_le_succ hGt))

/-- Population adapter turning a `ShockState` into a stepping-stone count (`1` while alive, `0`
once extinct). -/
def shockPop {U : Type u} [DecidableEq U]
    (u₁ : U) (s : ShockState) (basePop : U → Nat) (u : U) : Nat :=
  if u = u₁ then (if s.extinct then 0 else 1) else basePop u

/-- **Mechanism 2 (Exact `T_shock` vs. `T_evict` Phase Boundary):**
for any positive shock period `0 < T_shock`:
1. eternal survival holds if and only if `T_shock ≤ T_evict`;
2. extinction at time `T_shock` holds if and only if `T_evict < T_shock`;
3. exact dichotomy: either the lineage survives all times `t` (enabling depth-2 assembly of
   `meet u₁ c` to break `StageSame 1`) or it is permanently wiped out at `T_evict + 1 ≤ T_shock`
   (locking stage-2 composition inside `FiberSplit`). -/
theorem shockPeriodVsEvictionPhaseBoundary {U : Type u} {O : Type v}
    [DecidableEq U] [DecidableEq O]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) [hSeedDec : ∀ u, Decidable (G₀ u)]
    (Novel : U → Prop) {s₁ s₂ u₁ c : U}
    (hNeCU1 : c ≠ u₁) (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    (hStage1 : StageSame meet obs G₀ 1 s₁ s₂)
    (hU1Gen : Gen meet G₀ 1 u₁) (hCGen : Gen meet G₀ 0 c)
    (hTargetSep : partnerReadout meet obs (meet u₁ c) s₁ ≠
      partnerReadout meet obs (meet u₁ c) s₂)
    {T_shock T_evict : Nat} (hPos : 0 < T_shock)
    (basePop : U → Nat) (hBaseC : 0 < basePop c)
    (hBaseOnlySeed : ∀ u, ¬ G₀ u → basePop u = 0)
    (compose : (U → Nat) → (U → Nat))
    (hComp : StageTwoExactCompose meet G₀ compose)
    (sels : List ((U → Nat) → (U → Nat)))
    (hSelsPres : ∀ sel, sel ∈ sels → SupportPreserving sel) :
    ((∀ t : Nat, (shockRun T_shock T_evict t).extinct = false) ↔ T_shock ≤ T_evict) ∧
    ((shockRun T_shock T_evict T_shock).extinct = true ↔ T_evict < T_shock) ∧
    ((T_shock ≤ T_evict ∧
      ∀ t : Nat,
        0 < compose (shockPop u₁ (shockRun T_shock T_evict t) basePop) (meet u₁ c) ∧
        partnerReadout meet obs (meet u₁ c) s₁ ≠ partnerReadout meet obs (meet u₁ c) s₂) ∨
     (T_evict < T_shock ∧
      ∀ t : Nat, T_evict + 1 ≤ t →
        (shockRun T_shock T_evict t).extinct = true ∧
        ∀ u, 0 < selRun sels (compose (shockPop u₁ (shockRun T_shock T_evict t) basePop)) u →
          FiberSplit (partnerReadout meet obs u) Novel ∧
          ¬ ∃ d : O → Prop, ∀ s, Novel s ↔ d (partnerReadout meet obs u s))) := by
  have hSurvIff : (∀ t : Nat, (shockRun T_shock T_evict t).extinct = false) ↔ T_shock ≤ T_evict := by
    constructor
    · intro hAll
      cases Nat.lt_or_ge T_evict T_shock with
      | inr hLe => exact hLe
      | inl hLt =>
        have hTrue := shockRunEvictedBeforeShock hPos hLt T_shock (Nat.succ_le_of_lt hLt)
        exact False.elim (Bool.noConfusion ((hAll T_shock).symm.trans hTrue))
    · intro hLe t
      rw [shockRunSurvivesClosedForm hPos hLe t]
  have hExtIff : (shockRun T_shock T_evict T_shock).extinct = true ↔ T_evict < T_shock := by
    constructor
    · intro hTrue
      cases Nat.lt_or_ge T_evict T_shock with
      | inr hLe =>
        rw [shockRunSurvivesClosedForm hPos hLe T_shock] at hTrue
        exact False.elim (Bool.noConfusion hTrue)
      | inl hLt => exact hLt
    · intro hLt
      exact shockRunEvictedBeforeShock hPos hLt T_shock (Nat.succ_le_of_lt hLt)
  refine ⟨hSurvIff, hExtIff, ?_⟩
  cases Nat.lt_or_ge T_evict T_shock with
  | inr hLe =>
    left
    refine ⟨hLe, fun t => ?_⟩
    have hAlive : (shockRun T_shock T_evict t).extinct = false :=
      by rw [shockRunSurvivesClosedForm hPos hLe t]
    have hPopU1 : 0 < shockPop u₁ (shockRun T_shock T_evict t) basePop u₁ := by
      unfold shockPop
      rw [if_pos rfl, hAlive, if_neg Bool.noConfusion]
      exact Nat.succ_pos 0
    have hPopC : 0 < shockPop u₁ (shockRun T_shock T_evict t) basePop c := by
      unfold shockPop
      rw [if_neg hNeCU1]
      exact hBaseC
    exact ⟨hComp.2 _ u₁ c hU1Gen (Or.inl hCGen) hPopU1 hPopC, hTargetSep⟩
  | inl hLt =>
    right
    refine ⟨hLt, fun t ht => ?_⟩
    have hExt : (shockRun T_shock T_evict t).extinct = true :=
      shockRunEvictedBeforeShock hPos hLt t ht
    have hZeroOutside1 : ∀ u, ¬ Gen meet G₀ 1 u →
        compose (shockPop u₁ (shockRun T_shock T_evict t) basePop) u = 0 := by
      intro u hNot1
      refine hComp.1 _ u hNot1 (fun a b _ _ hEq => ?_)
      have hNonSeedZero : ∀ x, ¬ G₀ x →
          shockPop u₁ (shockRun T_shock T_evict t) basePop x = 0 := fun x hx => by
        unfold shockPop
        match decEq x u₁ with
        | isTrue hX => rw [if_pos hX, hExt, if_pos rfl]
        | isFalse hX => rw [if_neg hX]; exact hBaseOnlySeed x hx
      match hSeedDec a with
      | isFalse hNotGA => exact Or.inl (hNonSeedZero a hNotGA)
      | isTrue hGA =>
        match hSeedDec b with
        | isFalse hNotGB => exact Or.inr (hNonSeedZero b hNotGB)
        | isTrue hGB => exact False.elim (hNot1 (Or.inr ⟨a, b, hGA, hGB, hEq.symm⟩))
    have hNo := noOriginOutsideStageSupport meet obs G₀ 1 Novel hN₁ hN₂ hStage1
      sels hSelsPres (compose (shockPop u₁ (shockRun T_shock T_evict t) basePop)) hZeroOutside1
    exact ⟨hExt, fun u hPosU => ⟨(hNo.2 u hPosU).2.1, (hNo.2 u hPosU).2.2⟩⟩

/-! ## 3. Recurrence Invariance, Budgeted Active Comparison, and Normative Boundary -/

/-- **Fixed-Parameter Recurrence Invariance (`fixedParameterTrajectoryOracleInvariant`):**
a trivial induction check showing that any trajectory parameterized by `oracle : Nat → Bool` that
is constrained to the **exact same** initial state and transition parameters `(g, m, r₀, d₀)` /
`(T_shock, T_evict)` as `twoCompStep` and `shockStep` coincides identically with `twoCompRun` /
`shockRun`. This does **not** constrain an active planner allowed to pay cost to reallocate `r₀`
or alter mixing/replenishment; see `budgetedActiveReallocationComparison` for that non-trivial
comparison. -/
theorem fixedParameterTrajectoryOracleInvariant {U : Type u} {O : Type v} [DecidableEq U]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop)
    {s₁ s₂ u₁ c : U} (hNeCU1 : c ≠ u₁)
    (hU1Gen : Gen meet G₀ 1 u₁) (hCGen : Gen meet G₀ 0 c)
    (hTargetSep : partnerReadout meet obs (meet u₁ c) s₁ ≠
      partnerReadout meet obs (meet u₁ c) s₂)
    (g m r₀ d₀ H T_shock T_evict : Nat) (hR0 : 0 < r₀) (hT : 0 < T_shock)
    (basePop : U → Nat) (hBaseC : 0 < basePop c)
    (compose : (U → Nat) → (U → Nat))
    (hComp : StageTwoExactCompose meet G₀ compose)
    (activeCompTraj : (Nat → Bool) → Nat → TwoCompState)
    (hCompInit : ∀ oracle, activeCompTraj oracle 0 = ⟨r₀, d₀⟩)
    (hCompStep : ∀ oracle t, activeCompTraj oracle (t + 1) =
      twoCompStep g m (fun _ => 0) (activeCompTraj oracle t))
    (activeShockTraj : (Nat → Bool) → Nat → ShockState)
    (hShockInit : ∀ oracle, activeShockTraj oracle 0 = ⟨0, false⟩)
    (hShockStep : ∀ oracle t, activeShockTraj oracle (t + 1) =
      shockStep T_shock T_evict t (activeShockTraj oracle t))
    (oracle : Nat → Bool) :
    let passiveComp := twoCompRun g m (fun _ => 0) H ⟨r₀, d₀⟩
    let passiveShock := shockRun T_shock T_evict H
    ((activeCompTraj oracle H).refuge = passiveComp.refuge ∧
      (0 < (activeCompTraj oracle H).refuge ↔ 0 < passiveComp.refuge)) ∧
    ((activeShockTraj oracle H).extinct = passiveShock.extinct) ∧
    (m * H < r₀ + g * H → T_shock ≤ T_evict →
      0 < compose (twoCompPop u₁ passiveComp basePop) (meet u₁ c) ∧
      0 < compose (twoCompPop u₁ (activeCompTraj oracle H) basePop) (meet u₁ c) ∧
      0 < compose (shockPop u₁ passiveShock basePop) (meet u₁ c) ∧
      0 < compose (shockPop u₁ (activeShockTraj oracle H) basePop) (meet u₁ c) ∧
      partnerReadout meet obs (meet u₁ c) s₁ ≠ partnerReadout meet obs (meet u₁ c) s₂) := by
  intro passiveComp passiveShock
  have hCompEq : activeCompTraj oracle H = passiveComp :=
    let rec goComp : ∀ t, activeCompTraj oracle t = twoCompRun g m (fun _ => 0) t ⟨r₀, d₀⟩
      | 0 => hCompInit oracle
      | t + 1 => by rw [hCompStep oracle t, goComp t]; rfl
    goComp H
  have hShockEq : activeShockTraj oracle H = passiveShock :=
    let rec goShock : ∀ t, activeShockTraj oracle t = shockRun T_shock T_evict t
      | 0 => hShockInit oracle
      | t + 1 => by rw [hShockStep oracle t, goShock t]; rfl
    goShock H
  refine ⟨⟨congrArg TwoCompState.refuge hCompEq, by rw [hCompEq]⟩,
    congrArg ShockState.extinct hShockEq, ?_⟩
  intro hBelow hShockLe
  have hRefPos : 0 < passiveComp.refuge :=
    (twoCompRunPhaseBoundaryIff (d₀ := d₀) hR0).mpr hBelow
  have hCompU1 : 0 < twoCompPop u₁ passiveComp basePop u₁ := by
    unfold twoCompPop
    rw [if_pos rfl]
    exact Nat.lt_of_lt_of_le hRefPos (Nat.le_add_right _ _)
  have hCompC : 0 < twoCompPop u₁ passiveComp basePop c := by
    unfold twoCompPop
    rw [if_neg hNeCU1]
    exact hBaseC
  have hCompHit : 0 < compose (twoCompPop u₁ passiveComp basePop) (meet u₁ c) :=
    hComp.2 _ u₁ c hU1Gen (Or.inl hCGen) hCompU1 hCompC
  have hAlive : passiveShock.extinct = false := by
    change (shockRun T_shock T_evict H).extinct = false
    rw [shockRunSurvivesClosedForm hT hShockLe H]
  have hShockU1 : 0 < shockPop u₁ passiveShock basePop u₁ := by
    unfold shockPop
    rw [if_pos rfl, hAlive, if_neg Bool.noConfusion]
    exact Nat.succ_pos 0
  have hShockC : 0 < shockPop u₁ passiveShock basePop c := by
    unfold shockPop
    rw [if_neg hNeCU1]
    exact hBaseC
  have hShockHit : 0 < compose (shockPop u₁ passiveShock basePop) (meet u₁ c) :=
    hComp.2 _ u₁ c hU1Gen (Or.inl hCGen) hShockU1 hShockC
  exact ⟨hCompHit, hCompEq.symm ▸ hCompHit, hShockHit, hShockEq.symm ▸ hShockHit, hTargetSep⟩

/-- Budgeted active allocation parameters relative to a passive baseline `(r₀, d₀, g, m)`:
the active planner reallocates `shift` units from the dominant pool `d₀` into the refuge at a
one-time barrier/reallocation fee `fee` (`shift + fee ≤ d₀`), reduces mixing leakage `m` by
`mixCut`, and pays per-step upkeep `upkeep` out of local replenishment `g`. -/
structure ActiveAllocPlan where
  shift  : Nat
  fee    : Nat
  mixCut : Nat
  upkeep : Nat

/-- **Budgeted Active-Choice Comparison (`budgetedActiveReallocationComparison`):**
non-strawman two-sided comparison on the same initial total pool `r₀ + d₀` between passive
bet-hedging `⟨r₀, d₀⟩` under `(g, m)` and a budgeted active planner applying `plan : ActiveAllocPlan`
(starting at `⟨r₀ + plan.shift, d₀ - (plan.shift + plan.fee)⟩` under `(g - plan.upkeep, m - plan.mixCut)`):
1. **Exact budget accounting:** active's initial pool plus `plan.fee` equals passive's initial pool
   `r₀ + d₀` (so `plan.fee` is paid out of real budget, never conjured).
2. **Exact survival boundary for active:** `0 < activeH.refuge ↔ mAct * H < rAct + gAct * H`.
3. **Active beats passive in the marginal-drain regime:** if passive drains (`r₀ + g * H ≤ m * H`)
   while active stays below its threshold (`mAct * H < rAct + gAct * H`), then passive evicts `u₁`
   and traps stage-2 composition in `FiberSplit`, whereas active keeps `u₁` positive and assembles
   `meet u₁ c` to break `StageSame 1` (at explicit cost `plan.fee` and per-step `plan.upkeep`).
4. **Passive preserves more pool when already safe:** whenever passive survives
   (`m * H < r₀ + g * H`), paying any positive `plan.fee` or `plan.shift` leaves active with
   strictly less initial dominant allocation (`dAct < d₀`, and `rAct + dAct < r₀ + d₀` when
   `0 < plan.fee`).
5. **Over-taxed active loses to passive:** if passive survives (`m * H < r₀ + g * H`) while
   active's upkeep pushes it to or past eviction (`rAct + gAct * H ≤ mAct * H`), active drains to
   `0` and locks stage-2 in `FiberSplit` while passive survives and breaks `StageSame 1`. -/
theorem budgetedActiveReallocationComparison {U : Type u} {O : Type v}
    [DecidableEq U] [DecidableEq O]
    (meet : U → U → U) (obs : U → O) (G₀ : U → Prop) [hSeedDec : ∀ u, Decidable (G₀ u)]
    (Novel : U → Prop) {s₁ s₂ u₁ c : U}
    (hNeCU1 : c ≠ u₁) (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    (hStage1 : StageSame meet obs G₀ 1 s₁ s₂)
    (hU1Gen : Gen meet G₀ 1 u₁) (hCGen : Gen meet G₀ 0 c)
    (hTargetSep : partnerReadout meet obs (meet u₁ c) s₁ ≠
      partnerReadout meet obs (meet u₁ c) s₂)
    {g m r₀ d₀ H : Nat} (hR0 : 0 < r₀) (hH : 0 < H)
    (plan : ActiveAllocPlan) (hBudget : plan.shift + plan.fee ≤ d₀)
    (basePop : U → Nat) (hBaseC : 0 < basePop c)
    (hBaseOnlySeed : ∀ u, ¬ G₀ u → basePop u = 0)
    (compose : (U → Nat) → (U → Nat))
    (hComp : StageTwoExactCompose meet G₀ compose)
    (sels : List ((U → Nat) → (U → Nat)))
    (hSelsPres : ∀ sel, sel ∈ sels → SupportPreserving sel) :
    let rAct := r₀ + plan.shift
    let dAct := d₀ - (plan.shift + plan.fee)
    let gAct := g - plan.upkeep
    let mAct := m - plan.mixCut
    let passiveH := twoCompRun g m (fun _ => 0) H ⟨r₀, d₀⟩
    let activeH := twoCompRun gAct mAct (fun _ => 0) H ⟨rAct, dAct⟩
    (rAct + dAct + plan.fee = r₀ + d₀) ∧
    (0 < activeH.refuge ↔ mAct * H < rAct + gAct * H) ∧
    (r₀ + g * H ≤ m * H → mAct * H < rAct + gAct * H →
      passiveH.refuge = 0 ∧
      0 < activeH.refuge ∧
      0 < compose (twoCompPop u₁ activeH basePop) (meet u₁ c) ∧
      partnerReadout meet obs (meet u₁ c) s₁ ≠ partnerReadout meet obs (meet u₁ c) s₂ ∧
      (∀ u, 0 < selRun sels (compose (twoCompPop u₁ passiveH basePop)) u →
        FiberSplit (partnerReadout meet obs u) Novel ∧
        ¬ ∃ d : O → Prop, ∀ s, Novel s ↔ d (partnerReadout meet obs u s))) ∧
    (m * H < r₀ + g * H →
      0 < passiveH.refuge ∧
      0 < compose (twoCompPop u₁ passiveH basePop) (meet u₁ c) ∧
      (0 < plan.shift + plan.fee → dAct < d₀) ∧
      (0 < plan.fee → rAct + dAct < r₀ + d₀)) ∧
    (m * H < r₀ + g * H → rAct + gAct * H ≤ mAct * H →
      0 < passiveH.refuge ∧
      activeH.refuge = 0 ∧
      (∀ u, 0 < selRun sels (compose (twoCompPop u₁ activeH basePop)) u →
        FiberSplit (partnerReadout meet obs u) Novel ∧
        ¬ ∃ d : O → Prop, ∀ s, Novel s ↔ d (partnerReadout meet obs u s))) := by
  intro rAct dAct gAct mAct passiveH activeH
  have hRActPos : 0 < rAct := Nat.lt_of_lt_of_le hR0 (Nat.le_add_right r₀ plan.shift)
  have hMass : rAct + dAct + plan.fee = r₀ + d₀ := by
    show (r₀ + plan.shift) + (d₀ - (plan.shift + plan.fee)) + plan.fee = r₀ + d₀
    calc (r₀ + plan.shift) + (d₀ - (plan.shift + plan.fee)) + plan.fee
        = r₀ + (plan.shift + (d₀ - (plan.shift + plan.fee)) + plan.fee) := by
            rw [Nat.add_assoc r₀ plan.shift (d₀ - (plan.shift + plan.fee)),
                Nat.add_assoc r₀ (plan.shift + (d₀ - (plan.shift + plan.fee))) plan.fee]
      _ = r₀ + ((d₀ - (plan.shift + plan.fee)) + (plan.shift + plan.fee)) := by
            apply congrArg (r₀ + ·)
            calc plan.shift + (d₀ - (plan.shift + plan.fee)) + plan.fee
                = (d₀ - (plan.shift + plan.fee)) + plan.shift + plan.fee := by
                    rw [Nat.add_comm plan.shift (d₀ - (plan.shift + plan.fee))]
              _ = (d₀ - (plan.shift + plan.fee)) + (plan.shift + plan.fee) :=
                    Nat.add_assoc _ plan.shift plan.fee
      _ = r₀ + d₀ := by rw [subAddCancel hBudget]
  have hActIff : 0 < activeH.refuge ↔ mAct * H < rAct + gAct * H :=
    twoCompRunPhaseBoundaryIff (d₀ := dAct) hRActPos
  refine ⟨hMass, hActIff, ?_, ?_, ?_⟩
  · intro hPassDrain hActSurv
    have hPassEv := mixingArbitrageEvictsSteppingStone meet obs G₀ Novel
      (s₁ := s₁) (s₂ := s₂) (u₁ := u₁) hN₁ hN₂ hStage1
      (g := g) (m := m) (r₀ := r₀) (d₀ := d₀) (H := H)
      hR0 hH hPassDrain basePop hBaseOnlySeed compose hComp sels hSelsPres
    have hActIso := compartmentIsolationPreservesSteppingStone meet obs G₀
      (s₁ := s₁) (s₂ := s₂) (u₁ := u₁) (c := c) hNeCU1 hU1Gen hCGen hTargetSep
      (g := gAct) (m := mAct) (r₀ := rAct) (d₀ := dAct) (H := H)
      hRActPos hH hActSurv basePop hBaseC compose hComp
    exact ⟨hPassEv.1, hActIso.2.1, hActIso.2.2.2.1, hActIso.2.2.2.2,
      fun u hu => ⟨(hPassEv.2.2.2.2 u hu).2.1, (hPassEv.2.2.2.2 u hu).2.2⟩⟩
  · intro hPassSurv
    have hPassIso := compartmentIsolationPreservesSteppingStone meet obs G₀
      (s₁ := s₁) (s₂ := s₂) (u₁ := u₁) (c := c) hNeCU1 hU1Gen hCGen hTargetSep
      (g := g) (m := m) (r₀ := r₀) (d₀ := d₀) (H := H)
      hR0 hH hPassSurv basePop hBaseC compose hComp
    refine ⟨hPassIso.2.1, hPassIso.2.2.2.1, ?_, ?_⟩
    · intro hPosCost
      have hAddLt : dAct + (plan.shift + plan.fee) = d₀ := subAddCancel hBudget
      have hLt : dAct < dAct + (plan.shift + plan.fee) := Nat.lt_add_of_pos_right hPosCost
      rwa [hAddLt] at hLt
    · intro hPosFee
      have hLt : rAct + dAct < rAct + dAct + plan.fee := Nat.lt_add_of_pos_right hPosFee
      rwa [hMass] at hLt
  · intro hPassSurv hActDrain
    have hPassIso := compartmentIsolationPreservesSteppingStone meet obs G₀
      (s₁ := s₁) (s₂ := s₂) (u₁ := u₁) (c := c) hNeCU1 hU1Gen hCGen hTargetSep
      (g := g) (m := m) (r₀ := r₀) (d₀ := d₀) (H := H)
      hR0 hH hPassSurv basePop hBaseC compose hComp
    have hActEv := mixingArbitrageEvictsSteppingStone meet obs G₀ Novel
      (s₁ := s₁) (s₂ := s₂) (u₁ := u₁) hN₁ hN₂ hStage1
      (g := gAct) (m := mAct) (r₀ := rAct) (d₀ := dAct) (H := H)
      hRActPos hH hActDrain basePop hBaseOnlySeed compose hComp sels hSelsPres
    exact ⟨hPassIso.2.1, hActEv.1,
      fun u hu => ⟨(hActEv.2.2.2.2 u hu).2.1, (hActEv.2.2.2.2 u hu).2.2⟩⟩

/-- Normative preference parameter between immediate safety/efficiency and retaining exploratory
slack. -/
inductive SafetyExplorationPref where
  | prioritizeSafety
  | prioritizeExploration
  deriving DecidableEq

/-- Parameter bundle characterizing a two-compartment and periodic-shock persistence regime. -/
structure PhaseSpec where
  g       : Nat
  m       : Nat
  r0      : Nat
  H       : Nat
  T_shock : Nat
  T_evict : Nat

/-- Descriptive persistence law: holds whenever the two-compartment refuge persists through `H`
and the periodic shock regime keeps the lineage alive eternally (independent of normative
preference `SafetyExplorationPref`). -/
def phasePersistenceLaw (spec : PhaseSpec) (_pref : SafetyExplorationPref) : Prop :=
  0 < spec.r0 ∧ 0 < spec.T_shock ∧
  0 < refugeRun spec.g spec.m spec.r0 spec.H ∧
  ∀ t : Nat, (shockRun spec.T_shock spec.T_evict t).extinct = false

/-- **Normative Boundary (`persistenceDynamicsCannotEntailPreference`):**
invokes `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` (and `paramIndepRefutesClosedCert`)
showing that persistence dynamics laws independent of `SafetyExplorationPref` cannot entail any
normative preference `Ought` that accepts one value and rejects another. -/
theorem persistenceDynamicsCannotEntailPreference
    {Ought : SafetyExplorationPref → Prop}
    {spec : PhaseSpec} {pYes pNo : SafetyExplorationPref}
    (hHolds : phasePersistenceLaw spec pYes)
    (hYes : Ought pYes) (hNo : ¬ Ought pNo) :
    (¬ ∀ s p, phasePersistenceLaw s p → Ought p) ∧
    ¬ ((∀ q : PhaseSpec × SafetyExplorationPref, Ought q.2 → phasePersistenceLaw q.1 q.2) ∧
       (∀ q : PhaseSpec × SafetyExplorationPref, phasePersistenceLaw q.1 q.2 → Ought q.2)) := by
  have hIndep : ParamIndep phasePersistenceLaw :=
    paramIndepOfDynamics (fun s : PhaseSpec =>
      0 < s.r0 ∧ 0 < s.T_shock ∧
      0 < refugeRun s.g s.m s.r0 s.H ∧
      ∀ t : Nat, (shockRun s.T_shock s.T_evict t).extinct = false)
  exact ⟨Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail hIndep hHolds hNo,
    (paramIndepRefutesClosedCert (d := spec) hIndep hYes hNo).2.2⟩

/-! ## 4. Concrete `Step7` Witnesses for Both Mechanisms and Normative Boundary -/

private def step7BasePop : Step7 → Nat
  | .c => 1
  | _  => 0

private def step7Compose (pop : Step7 → Nat) : Step7 → Nat
  | .u2 => pop .u1 * pop .c
  | .u1 => pop .c * pop .c
  | .c  => pop .c + pop .u1
  | _   => 0

private theorem step7Gen1Classify {u : Step7} (hu : Gen stepMeet stepSeed 1 u) :
    u = .c ∨ u = .u1 := by
  rcases hu with h0 | ⟨a, b, ha, hb, heq⟩
  · exact Or.inl h0
  · cases ha; cases hb; exact Or.inr heq

private theorem step7ExactCompose : StageTwoExactCompose stepMeet stepSeed step7Compose := by
  refine ⟨?_, ?_⟩
  · intro pop u hNot1 hZeroPair
    cases u with
    | c => exact False.elim (hNot1 (Or.inl rfl))
    | u1 => exact False.elim (hNot1 (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩))
    | u2 =>
      have hP := hZeroPair .u1 .c (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) (Or.inl rfl) rfl
      show pop .u1 * pop .c = 0
      rcases hP with h0 | h0
      · rw [h0, Nat.zero_mul]
      · rw [h0, Nat.mul_zero]
    | s1 | s2 | aux | hit => rfl
  · intro pop a b ha hb hPa hPb
    rcases step7Gen1Classify ha with rfl | rfl <;>
      rcases step7Gen1Classify hb with rfl | rfl
    · exact Nat.mul_pos hPa hPb
    · exact Nat.lt_of_lt_of_le hPa (Nat.le_add_right _ _)
    · exact Nat.mul_pos hPa hPb
    · exact Nat.lt_of_lt_of_le hPa (Nat.le_add_left _ _)

private theorem step7Stage1Same : StageSame stepMeet stepObs stepSeed 1 .s1 .s2 := by
  refine sameOfClosed
    (fun (x y : Step7) => x = y ∨ (x = .s1 ∧ y = .s2) ∨ (x = .s2 ∧ y = .s1))
    ?_ ?_ .s1 .s2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · intro x y h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
    · intro _; exact Iff.rfl
  · intro x y h act
    rcases act with ⟨u, hu⟩ | ⟨u, hu⟩
    · rcases step7Gen1Classify hu with rfl | rfl <;>
        rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl
    · rcases step7Gen1Classify hu with rfl | rfl <;>
        rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl

/-- Concrete `Step7` witnesses for Mechanism 1 on both sides of the exact mixing-arbitrage
threshold:
- **Isolated / low-mixing (`g = 1, m = 0, r₀ = 3, H = 3`)**: `0 < refuge` and `.u2` assembles,
  breaking `(.s1, .s2)`.
- **Below threshold (`g = 1, m = 2, r₀ = 4, H = 3`, `6 < 7`)**: still persists.
- **At exact eviction threshold (`g = 1, m = 2, r₀ = 3, H = 3`, `6 = 6`)**: drains refuge to `0`
  and locks stage 2 in `FiberSplit`. -/
theorem step7TwoCompWitness :
    let Novel : Step7 → Prop := fun x => x = .s1
    (0 < (twoCompRun 1 0 (fun _ => 0) 3 ⟨3, 2⟩).refuge ∧
      (twoCompRun 1 0 (fun _ => 0) 3 ⟨3, 2⟩).dominant = 0 ∧
      0 < step7Compose (twoCompPop .u1 (twoCompRun 1 0 (fun _ => 0) 3 ⟨3, 2⟩) step7BasePop) .u2) ∧
    (0 < (twoCompRun 1 2 (fun _ => 0) 3 ⟨4, 2⟩).refuge ∧
      0 < step7Compose (twoCompPop .u1 (twoCompRun 1 2 (fun _ => 0) 3 ⟨4, 2⟩) step7BasePop) .u2) ∧
    ((twoCompRun 1 2 (fun _ => 0) 3 ⟨3, 2⟩).refuge = 0 ∧
      step7Compose (twoCompPop .u1 (twoCompRun 1 2 (fun _ => 0) 3 ⟨3, 2⟩) step7BasePop) .u2 = 0 ∧
      ∀ u, 0 < step7Compose (twoCompPop .u1 (twoCompRun 1 2 (fun _ => 0) 3 ⟨3, 2⟩) step7BasePop) u →
        FiberSplit (partnerReadout stepMeet stepObs u) Novel) := by
  intro Novel
  letI : ∀ u : Step7, Decidable (stepSeed u) := fun u => decEq u .c
  have hIso := compartmentIsolationPreservesSteppingStone stepMeet stepObs stepSeed
    (s₁ := .s1) (s₂ := .s2) (u₁ := .u1) (c := .c)
    (fun h => Step7.noConfusion h)
    (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) rfl Bool.noConfusion
    (g := 1) (m := 0) (r₀ := 3) (d₀ := 2) (H := 3)
    (Nat.succ_pos 2) (Nat.succ_pos 2) (by decide)
    step7BasePop (Nat.succ_pos 0) step7Compose step7ExactCompose
  have hSub := compartmentIsolationPreservesSteppingStone stepMeet stepObs stepSeed
    (s₁ := .s1) (s₂ := .s2) (u₁ := .u1) (c := .c)
    (fun h => Step7.noConfusion h)
    (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) rfl Bool.noConfusion
    (g := 1) (m := 2) (r₀ := 4) (d₀ := 2) (H := 3)
    (Nat.succ_pos 3) (Nat.succ_pos 2) (by decide)
    step7BasePop (Nat.succ_pos 0) step7Compose step7ExactCompose
  have hBaseSeed : ∀ u, ¬ stepSeed u → step7BasePop u = 0 := fun u hu => by
    cases u with
    | c => exact False.elim (hu rfl)
    | u1 | u2 | s1 | s2 | aux | hit => rfl
  have hEvict := mixingArbitrageEvictsSteppingStone stepMeet stepObs stepSeed Novel
    (s₁ := .s1) (s₂ := .s2) (u₁ := .u1)
    rfl (fun h => Step7.noConfusion h) step7Stage1Same
    (g := 1) (m := 2) (r₀ := 3) (d₀ := 2) (H := 3)
    (Nat.succ_pos 2) (Nat.succ_pos 2) (by decide)
    step7BasePop hBaseSeed step7Compose step7ExactCompose [] (fun _ h => nomatch h)
  exact ⟨⟨hIso.2.1, hIso.1, hIso.2.2.2.1⟩,
    ⟨hSub.2.1, hSub.2.2.2.1⟩,
    ⟨hEvict.1, hEvict.2.2.2.1 .u2 (fun h => by
        rcases step7Gen1Classify h with h | h <;> exact Step7.noConfusion h),
      fun u hPos => (hEvict.2.2.2.2 u hPos).2.1⟩⟩

/-- Concrete `Step7` witnesses for Mechanism 2 on both sides of `T_shock ≤ T_evict`:
- **Exact boundary survival (`T_shock = 3, T_evict = 3`)**: never goes extinct and keeps `.u2`
  assembly reachable at every time `t`.
- **Eviction just before shock (`T_shock = 4, T_evict = 3`)**: wipes `.u1` at `t = 4` (before the
  shock can reset it) and traps stage 2 in `FiberSplit`. -/
theorem step7ShockWitness :
    let Novel : Step7 → Prop := fun x => x = .s1
    (∀ t : Nat,
      (shockRun 3 3 t).extinct = false ∧
      0 < step7Compose (shockPop .u1 (shockRun 3 3 t) step7BasePop) .u2) ∧
    ((shockRun 4 3 4).extinct = true ∧
      ∀ u, 0 < step7Compose (shockPop .u1 (shockRun 4 3 4) step7BasePop) u →
        FiberSplit (partnerReadout stepMeet stepObs u) Novel) := by
  intro Novel
  letI : ∀ u : Step7, Decidable (stepSeed u) := fun u => decEq u .c
  have hBaseSeed : ∀ u, ¬ stepSeed u → step7BasePop u = 0 := fun u hu => by
    cases u with
    | c => exact False.elim (hu rfl)
    | u1 | u2 | s1 | s2 | aux | hit => rfl
  have hSurv := shockPeriodVsEvictionPhaseBoundary stepMeet stepObs stepSeed Novel
    (s₁ := .s1) (s₂ := .s2) (u₁ := .u1) (c := .c)
    (fun h => Step7.noConfusion h) rfl (fun h => Step7.noConfusion h) step7Stage1Same
    (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) rfl Bool.noConfusion
    (T_shock := 3) (T_evict := 3) (Nat.succ_pos 2)
    step7BasePop (Nat.succ_pos 0) hBaseSeed step7Compose step7ExactCompose [] (fun _ h => nomatch h)
  have hExt := shockPeriodVsEvictionPhaseBoundary stepMeet stepObs stepSeed Novel
    (s₁ := .s1) (s₂ := .s2) (u₁ := .u1) (c := .c)
    (fun h => Step7.noConfusion h) rfl (fun h => Step7.noConfusion h) step7Stage1Same
    (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) rfl Bool.noConfusion
    (T_shock := 4) (T_evict := 3) (Nat.succ_pos 3)
    step7BasePop (Nat.succ_pos 0) hBaseSeed step7Compose step7ExactCompose [] (fun _ h => nomatch h)
  refine ⟨fun t => ⟨hSurv.1.mpr (Nat.le_refl 3) t, ?_⟩,
    ⟨hExt.2.1.mpr (Nat.lt_succ_self 3), ?_⟩⟩
  · cases hSurv.2.2 with
    | inl h => exact (h.2 t).1
    | inr h => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 3) h.1)
  · intro u hPos
    cases hExt.2.2 with
    | inl h => exact False.elim (Nat.not_le_of_gt (Nat.lt_succ_self 3) h.1)
    | inr h => exact ((h.2 4 (Nat.le_refl 4)).2 u hPos).1

/-- Concrete witness instantiating `persistenceDynamicsCannotEntailPreference` for both normative
directions (`prioritizeExploration` and `prioritizeSafety`). -/
theorem phasePersistencePreferenceWitness :
    let spec : PhaseSpec := ⟨1, 0, 3, 3, 3, 3⟩
    phasePersistenceLaw spec .prioritizeExploration ∧
    phasePersistenceLaw spec .prioritizeSafety ∧
    (¬ ∀ s p, phasePersistenceLaw s p → p = .prioritizeExploration) ∧
    (¬ ∀ s p, phasePersistenceLaw s p → p = .prioritizeSafety) := by
  intro spec
  have hHolds : ∀ p : SafetyExplorationPref, phasePersistenceLaw spec p := fun _ =>
    ⟨Nat.succ_pos 2, Nat.succ_pos 2,
      (twoCompPhaseBoundaryIff (g := 1) (m := 0) (r₀ := 3) (H := 3) (Nat.succ_pos 2)).mpr (by decide),
      fun t => by rw [shockRunSurvivesClosedForm (Nat.succ_pos 2) (Nat.le_refl 3) t]⟩
  have hNoExp := (persistenceDynamicsCannotEntailPreference
    (Ought := fun p => p = .prioritizeExploration)
    (spec := spec) (pYes := .prioritizeExploration) (pNo := .prioritizeSafety)
    (hHolds .prioritizeExploration) rfl (fun h => SafetyExplorationPref.noConfusion h)).1
  have hNoSaf := (persistenceDynamicsCannotEntailPreference
    (Ought := fun p => p = .prioritizeSafety)
    (spec := spec) (pYes := .prioritizeSafety) (pNo := .prioritizeExploration)
    (hHolds .prioritizeSafety) rfl (fun h => SafetyExplorationPref.noConfusion h)).1
  exact ⟨hHolds .prioritizeExploration, hHolds .prioritizeSafety, hNoExp, hNoSaf⟩

/-- Concrete `Step7` witnesses for `budgetedActiveReallocationComparison` across all three regimes:
1. **Active saves stepping-stone in drain regime (`r₀ = 3, d₀ = 4, g = 1, m = 2, H = 3`,
   `shift = 1, fee = 1`)**: passive drains to `0`, active survives and assembles `.u2`, paying
   exact fee `1` (`4 + 2 + 1 = 3 + 4`).
2. **Passive retains more pool when already safe (`r₀ = 4, d₀ = 4, g = 2, m = 2, H = 3`,
   `shift = 0, fee = 1, upkeep = 1`)**: passive survives with strictly larger dominant (`3 < 4`)
   and total initial pool (`7 < 8`).
3. **Over-taxed active loses to passive (`r₀ = 3, d₀ = 4, g = 2, m = 2, H = 3`,
   `shift = 0, fee = 1, upkeep = 1`)**: passive survives while active's upkeep drains it to `0`
   and traps stage-2 in `FiberSplit`. -/
theorem step7BudgetedActiveComparisonWitness :
    let Novel : Step7 → Prop := fun x => x = .s1
    let pSave : ActiveAllocPlan := ⟨1, 1, 0, 0⟩
    ((twoCompRun 1 2 (fun _ => 0) 3 ⟨3, 4⟩).refuge = 0 ∧
      0 < (twoCompRun 1 2 (fun _ => 0) 3 ⟨4, 2⟩).refuge ∧
      0 < step7Compose (twoCompPop .u1 (twoCompRun 1 2 (fun _ => 0) 3 ⟨4, 2⟩) step7BasePop) .u2 ∧
      4 + 2 + pSave.fee = 3 + 4) ∧
    (0 < (twoCompRun 2 2 (fun _ => 0) 3 ⟨4, 4⟩).refuge ∧ 3 < 4 ∧ 4 + 3 < 4 + 4) ∧
    (0 < (twoCompRun 2 2 (fun _ => 0) 3 ⟨3, 4⟩).refuge ∧
      (twoCompRun 1 2 (fun _ => 0) 3 ⟨3, 3⟩).refuge = 0 ∧
      ∀ u, 0 < step7Compose (twoCompPop .u1 (twoCompRun 1 2 (fun _ => 0) 3 ⟨3, 3⟩) step7BasePop) u →
        FiberSplit (partnerReadout stepMeet stepObs u) Novel) := by
  intro Novel pSave
  letI : ∀ u : Step7, Decidable (stepSeed u) := fun u => decEq u .c
  have hBaseSeed : ∀ u, ¬ stepSeed u → step7BasePop u = 0 := fun u hu => by
    cases u with
    | c => exact False.elim (hu rfl)
    | u1 | u2 | s1 | s2 | aux | hit => rfl
  have hCase1 := budgetedActiveReallocationComparison stepMeet stepObs stepSeed Novel
    (s₁ := .s1) (s₂ := .s2) (u₁ := .u1) (c := .c)
    (fun h => Step7.noConfusion h) rfl (fun h => Step7.noConfusion h) step7Stage1Same
    (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) rfl Bool.noConfusion
    (g := 1) (m := 2) (r₀ := 3) (d₀ := 4) (H := 3) (Nat.succ_pos 2) (Nat.succ_pos 2)
    pSave (by decide) step7BasePop (Nat.succ_pos 0) hBaseSeed step7Compose step7ExactCompose
    [] (fun _ h => nomatch h)
  have hC1 := hCase1.2.2.1 (by decide) (by decide)
  have hCase2 := budgetedActiveReallocationComparison stepMeet stepObs stepSeed Novel
    (s₁ := .s1) (s₂ := .s2) (u₁ := .u1) (c := .c)
    (fun h => Step7.noConfusion h) rfl (fun h => Step7.noConfusion h) step7Stage1Same
    (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) rfl Bool.noConfusion
    (g := 2) (m := 2) (r₀ := 4) (d₀ := 4) (H := 3) (Nat.succ_pos 3) (Nat.succ_pos 2)
    ⟨0, 1, 0, 1⟩ (by decide) step7BasePop (Nat.succ_pos 0) hBaseSeed step7Compose step7ExactCompose
    [] (fun _ h => nomatch h)
  have hC2 := hCase2.2.2.2.1 (by decide)
  have hCase3 := budgetedActiveReallocationComparison stepMeet stepObs stepSeed Novel
    (s₁ := .s1) (s₂ := .s2) (u₁ := .u1) (c := .c)
    (fun h => Step7.noConfusion h) rfl (fun h => Step7.noConfusion h) step7Stage1Same
    (Or.inr ⟨.c, .c, rfl, rfl, rfl⟩) rfl Bool.noConfusion
    (g := 2) (m := 2) (r₀ := 3) (d₀ := 4) (H := 3) (Nat.succ_pos 2) (Nat.succ_pos 2)
    ⟨0, 1, 0, 1⟩ (by decide) step7BasePop (Nat.succ_pos 0) hBaseSeed step7Compose step7ExactCompose
    [] (fun _ h => nomatch h)
  have hC3 := hCase3.2.2.2.2 (by decide) (by decide)
  exact ⟨⟨hC1.1, hC1.2.1, hC1.2.2.1, hCase1.1⟩,
    ⟨hC2.1, hC2.2.2.1 (by decide), hC2.2.2.2 (by decide)⟩,
    ⟨hC3.1, hC3.2.1, fun u hu => (hC3.2.2 u hu).1⟩⟩

end Dao.Learning.Discrete.SlackPersistencePhase
