import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Extensions.StrategicMultiAgent

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Non-Kin Syntrophy, Partner Choice, and Trustless Stake-Burning Budget-Breakers

**Main theorem.** `honestFrictionTaxPositive`: for any `NonKinConfig` (`3 ≤ c.nActors`, `0 < c.denom`, `c.alphaFP ≤ c.denom`), positive false-alarm sensing noise (`0 < c.alphaFP`) and positive burn stake (`0 < c.burnStake`) force both `0 < budgetBreakerTax c` and `0 < totalTax c`.
**Main theorem.** `nonKinCoopIsPureNash`: for any `NonKinConfig` satisfying `c.defectGain ≤ c.coopShare + c.selfToxicity + c.hostSanctionCut + c.burnStake`, `c.griefingRent ≤ c.rerouteCost`, and `c.exitGain ≤ c.escrowVested`, the all-cooperative profile `allCoop c.nActors` is a `PureNashProfile` of `nonKinMarketGame c`.
**Main theorem.** `sanctionAndRecoveryWitness`: on the same `nonKinOrderProcess canonConfig3`, executes the four-step trace `[.sanction 0, .reroute 0, .recover 0, .sustain]` from `initOrderState canonConfig3` while keeping `reserveFloor ≤ reserve` at all five visited states, `burnedTotal = 0` at all five states, peers `1` and `2` in `.coop` throughout, restoring all actors to `.coop`, and re-enabling both `.sanction 0` and `.sustain` at the recovered state.
**Main theorem.** `canonConfig3AllFourWalls`: on `canonConfig3` (`nActors = 3`, `denom = 10`, `synergySurplus = 40`, `proofreadingTax = 8`, `alphaFP = 1`, `burnStake = 12`, `sclerosisOverhead = 6`, `rerouteCost = 3`, `switchingCost = 2`, `griefingRent = 2`, `escrowVested = 20`, `exitGain = 14`), verifies positive viability (`viableMargin canonConfig3 = 224`), `PureNashProfile`, and all four single-field ablations (`monopolyAblation`, `synergyShockAblation`, `griefingAblation`, `losslessExitAblation`).

Formalizes a discrete `Nat`/`Int` model of `N`-actor (`N ≥ 3`) non-kin (`r = 0`) dissipative order
and the four irreducible collapse boundaries described in
`docs/design/unified-dynamics-foundation/blackboxes/bb4_nonkin_dissipative_order.md`:

1. **Dissipative Viability Margin (`NonKinConfig`, `budgetBreakerTax`, `totalTax`, `viableMargin`):**
   all tax and surplus terms are scaled by the shared positive denominator `c.denom` to avoid
   division truncation (`budgetBreakerTax c = c.nActors * c.alphaFP * c.burnStake`,
   `totalTax c = c.denom * c.proofreadingTax + budgetBreakerTax c + c.denom * c.sclerosisOverhead`,
   `viableMargin c = Int.ofNat (c.denom * c.synergySurplus) - Int.ofNat (totalTax c)`).
   Proves `viableMarginPosIff` and `honestFrictionTaxPositive`.
2. **Unified Process & Multi-Agent Game (`nonKinOrderProcess`, `nonKinMarketGame`):**
   a single-constructor `Process` and `StrategicGame` parameterized directly by numeric fields of
   `NonKinConfig` (no static mechanism switches), covering:
   - (a) local host sanction (`localHostSanctionTargetsOnlyOffender`),
   - (b) biological-market partner rerouting (`rerouteStrictlyCheaperThanBurn`),
   - (c) waste cross-feeding syntrophy (`syntrophyDetersUnilateralDefection`),
   - (d) trustless automated stake-burning budget-breaker (`trustlessBudgetBreakerDeficit`,
     `budgetBreakerTriggerDestroysReserve`).
3. **Four Single-Field Collapse Ablations:**
   each ablation updates exactly one named field of `c`:
   - `monopolyAblation` (`switchingCost`): `monopolyLockInKillsPartnerChoice`;
   - `synergyShockAblation` (`synergySurplus`): `synergyShockBreaksViability`;
   - `griefingAblation` (`griefingRent`): `weaponizedBurningBreaksEquilibrium`;
   - `losslessExitAblation` (`exitGain`): `losslessExternalExitBreaksEquilibrium`.
4. **Sanction-and-Recovery Witness (`sanctionAndRecoveryWitness`):**
   explicit multi-step trace and re-enablement witness on `nonKinOrderProcess canonConfig3`.
5. **Baselines and Non-Entailment Boundaries:**
   - `staticHardIsolationUnviable` (setting `synergySurplus = 0` yields negative margin whenever
     `0 < totalTax c`);
   - `wellMixedBurningExceedsReroute` (re-states the cost, burn-total, and recoverability gap
     between `.reroute` and `.triggerBurn`);
   - `nonKinNoiseAlarmPrefixSplit` (instantiates `FiniteLog.lateSplit` and
     `FiniteLog.neverCertified` on `streamPrefix` for Boolean anomaly streams);
   - `dissipativePersistenceNotEndogenousNormativity` (instantiates
     `Boundaries.paramIndepOfDynamics` and `Boundaries.ParamIndep.cannotEntail` to record that
     dissipative viability `Viable c` does not distinguish between `mutualist` and `extractive`
     stances and does not derive endogenous normativity).

## Scope

Every theorem holds conditionally under the explicitly declared `NonKinConfig` parameters,
process transitions, and payoff definitions. Note that in `nonKinOrderProcess`, `.sustain` updates
`s.reserve` using `c.denom`-scaled surplus minus `c.denom`-scaled tax
(`c.denom * c.synergySurplus - totalTax c`), whereas `.sanction`, `.reroute`, `.triggerBurn`,
`.recover`, and `.defectExit` update `s.reserve` with unscaled configuration fields. This module
does not calibrate real-world biological or economic parameters, does not claim that dissipative
persistence entails normativity, and does not derive human or AI alignment from game payoffs alone.
-/

namespace Dao.Alignment.Theory.NonKinSyntrophyAndBudgetBreaker

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Extensions.StrategicMultiAgent

/-! ## 0. Constructive `Int` and `Nat` Helpers -/

private theorem intAddLeftNeg (a : Int) : -a + a = 0 :=
  (intAddComm (-a) a).trans (intAddRightNeg a)

private theorem intSubZero (a : Int) : a - 0 = a := by
  rw [Int.sub_eq_add_neg]
  exact Int.add_zero a

private theorem intNonNegAdd {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x + y) := by
  cases hx with
  | mk m =>
    cases hy with
    | mk n => exact Int.NonNeg.mk (m + n)

private theorem intLeRefl (a : Int) : a ≤ a := by
  show Int.NonNeg (a - a)
  rw [Int.sub_eq_add_neg, intAddRightNeg]
  exact Int.NonNeg.mk 0

private theorem intAddLeAdd {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have hSum : Int.NonNeg ((b - a) + (d - c)) := intNonNegAdd hab hcd
  have hEq : (b - a) + (d - c) = (b + d) - (a + c) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, intNegAdd,
        intAddAssoc b (-a) (d + -c), ← intAddAssoc (-a) d (-c), intAddComm (-a) d,
        intAddAssoc d (-a) (-c), ← intAddAssoc b d (-a + -c)]
  rw [hEq] at hSum
  exact hSum

private theorem intAddLtAddRight {a b : Int} (h : a < b) (c : Int) : a + c < b + c := by
  have h1 : (a + 1) + c ≤ b + c := intAddLeAdd h (intLeRefl c)
  have hL : (a + 1) + c = (a + c) + 1 := by
    rw [intAddAssoc, intAddComm 1 c, ← intAddAssoc]
  rw [hL] at h1
  exact h1

private theorem intLtIrrefl (a : Int) : ¬ (a < a) := by
  intro h
  have hEq : a - (a + 1) = Int.negSucc 0 := by
    rw [Int.sub_eq_add_neg, intNegAdd, ← intAddAssoc, intAddRightNeg, intZeroAdd]
    rfl
  change Int.NonNeg (a - (a + 1)) at h
  rw [hEq] at h
  cases h

private theorem intOfNatSubEq (b a : Nat) :
    Int.ofNat b - Int.ofNat a = Int.subNatNat b a := by
  rw [Int.sub_eq_add_neg]
  have hNeg : -Int.ofNat a = Int.subNatNat 0 a := by
    rw [← subNatNatNeg a 0, subNatNatOfGe (Nat.zero_le a), Nat.sub_zero]
  have hB : Int.ofNat b = Int.subNatNat b 0 := by
    rw [subNatNatOfGe (Nat.zero_le b), Nat.sub_zero]
  rw [hB, hNeg, subNatNatAdd, Nat.add_zero, Nat.zero_add]

private theorem intOfNatLeIff (a b : Nat) : (Int.ofNat a ≤ Int.ofNat b) ↔ a ≤ b := by
  constructor
  · intro h
    change Int.NonNeg (Int.ofNat b - Int.ofNat a) at h
    rw [intOfNatSubEq] at h
    cases Nat.lt_or_ge b a with
    | inl hLt =>
      rw [subNatNatOfLt hLt] at h
      cases h
    | inr hGe => exact hGe
  · intro h
    change Int.NonNeg (Int.ofNat b - Int.ofNat a)
    rw [intOfNatSubEq, subNatNatOfGe h]
    exact Int.NonNeg.mk _

private theorem intOfNatLtIff (a b : Nat) : (Int.ofNat a < Int.ofNat b) ↔ a < b := by
  change (Int.ofNat (a + 1) ≤ Int.ofNat b) ↔ (a + 1 ≤ b)
  exact intOfNatLeIff (a + 1) b

private theorem intOfNatSubLtZero {a b : Nat} (h : a < b) :
    Int.ofNat a - Int.ofNat b < 0 := by
  have h1 : Int.ofNat a < Int.ofNat b := (intOfNatLtIff a b).mpr h
  have h2 := intAddLtAddRight h1 (-Int.ofNat b)
  rw [intAddRightNeg, ← Int.sub_eq_add_neg] at h2
  exact h2

private theorem intZeroLtOfNatSub {a b : Nat} (h : b < a) :
    0 < Int.ofNat a - Int.ofNat b := by
  have h1 : Int.ofNat b < Int.ofNat a := (intOfNatLtIff b a).mpr h
  have h2 := intAddLtAddRight h1 (-Int.ofNat b)
  rw [intAddRightNeg, ← Int.sub_eq_add_neg] at h2
  exact h2

private theorem intSubLtOfNatLe {a b c : Nat} (h : b ≤ a + c) :
    ¬ (Int.ofNat a < Int.ofNat b - Int.ofNat c) := by
  intro hLt
  have h1 := intAddLtAddRight hLt (Int.ofNat c)
  have hR : Int.ofNat b - Int.ofNat c + Int.ofNat c = Int.ofNat b := by
    rw [Int.sub_eq_add_neg, intAddAssoc, intAddLeftNeg, Int.add_zero]
  rw [hR] at h1
  exact Nat.not_lt_of_ge h ((intOfNatLtIff (a + c) b).mp h1)

private theorem intOfNatAddSubLe (a b c : Nat) (h : b ≤ c) :
    ¬ (Int.ofNat a < Int.ofNat a + Int.ofNat b - Int.ofNat c) := by
  intro hLt
  have h1 := intAddLtAddRight hLt (Int.ofNat c)
  have hR : Int.ofNat a + Int.ofNat b - Int.ofNat c + Int.ofNat c = Int.ofNat (a + b) := by
    rw [Int.sub_eq_add_neg, intAddAssoc, intAddLeftNeg, Int.add_zero]
    rfl
  rw [hR] at h1
  have hNat : a + c < a + b := (intOfNatLtIff (a + c) (a + b)).mp h1
  exact Nat.not_lt_of_ge h (ltOfAddLtAddLeft hNat)

private theorem intOfNatAddSubGt (a b c : Nat) (h : c < b) :
    Int.ofNat a < Int.ofNat a + Int.ofNat b - Int.ofNat c := by
  have hNat : a + c < a + b := Nat.add_lt_add_left h a
  have h1 : Int.ofNat (a + c) < Int.ofNat (a + b) := (intOfNatLtIff (a + c) (a + b)).mpr hNat
  have h2 := intAddLtAddRight h1 (-Int.ofNat c)
  have hL : Int.ofNat a + Int.ofNat c + -Int.ofNat c = Int.ofNat a := by
    rw [intAddAssoc, intAddRightNeg, Int.add_zero]
  change Int.ofNat a + Int.ofNat c + -Int.ofNat c <
         Int.ofNat a + Int.ofNat b + -Int.ofNat c at h2
  rw [hL, ← Int.sub_eq_add_neg] at h2
  exact h2

private theorem natAddSubLtOfLt {r g t : Nat} (hr : 0 < r) (hgt : g < t) :
    r + g - t < r := by
  cases Nat.le_total (r + g) t with
  | inl hLe =>
    rw [subEqZeroOfLe hLe]
    exact hr
  | inr hGe =>
    have hSum : (r + g - t) + t < r + t := by
      rw [subAddCancel hGe]
      exact Nat.add_lt_add_left hgt r
    cases Nat.lt_or_ge (r + g - t) r with
    | inl hLt => exact hLt
    | inr hBack =>
      exact absurd hSum (Nat.not_lt_of_ge (Nat.add_le_add_right hBack t))

/-! ## 1. `NonKinConfig` and Dissipative Viability Margin -/

/-- Structural parameters for an `N`-actor non-kin (`r = 0`) dissipative order with local host
sanction, partner-choice rerouting, waste cross-feeding syntrophy, and automated stake-burning
budget-breaker. All rates are encoded as `Nat` numerators over `denom` (`0 < denom`). -/
structure NonKinConfig where
  nActors : Nat
  hNGe3 : 3 ≤ nActors
  denom : Nat
  hDenomPos : 0 < denom
  synergySurplus : Nat
  coopShare : Nat
  defectGain : Nat
  proofreadingTax : Nat
  alphaFP : Nat
  hAlphaLe : alphaFP ≤ denom
  burnStake : Nat
  sclerosisOverhead : Nat
  selfToxicity : Nat
  hostSanctionCut : Nat
  rerouteCost : Nat
  switchingCost : Nat
  griefingRent : Nat
  escrowVested : Nat
  exitGain : Nat
  actorReserveInit : Nat
  reserveFloor : Nat

/-- Scaled budget-breaker friction tax (`denom * N * (alphaFP / denom) * burnStake`). -/
def budgetBreakerTax (c : NonKinConfig) : Nat :=
  c.nActors * c.alphaFP * c.burnStake

/-- Total governance tax scaled by `c.denom`: proofreading dissipation + budget-breaker friction +
anti-sclerosis overhead. -/
def totalTax (c : NonKinConfig) : Nat :=
  c.denom * c.proofreadingTax + budgetBreakerTax c + c.denom * c.sclerosisOverhead

/-- Scaled dissipative viability margin (`denom * synergySurplus - totalTax`). -/
def viableMargin (c : NonKinConfig) : Int :=
  Int.ofNat (c.denom * c.synergySurplus) - Int.ofNat (totalTax c)

/-- Self-financing viability predicate: scaled synergy surplus strictly exceeds scaled total tax. -/
def Viable (c : NonKinConfig) : Prop :=
  totalTax c < c.denom * c.synergySurplus

/-- Exact equivalence between strictly positive `viableMargin` and `Viable`. -/
theorem viableMarginPosIff (c : NonKinConfig) :
    0 < viableMargin c ↔ Viable c := by
  unfold viableMargin Viable
  constructor
  · intro hPos
    have h1 := intAddLtAddRight hPos (Int.ofNat (totalTax c))
    rw [intZeroAdd, Int.sub_eq_add_neg, intAddAssoc, intAddLeftNeg, Int.add_zero] at h1
    exact (intOfNatLtIff (totalTax c) (c.denom * c.synergySurplus)).mp h1
  · exact intZeroLtOfNatSub

/-- Under non-zero false-alarm sensing noise (`0 < c.alphaFP`) and positive stake (`0 < c.burnStake`),
every `N ≥ 3` non-kin system incurs a strictly positive honest-equilibrium budget-breaker friction
tax and strictly positive total governance tax. -/
theorem honestFrictionTaxPositive (c : NonKinConfig)
    (hAlpha : 0 < c.alphaFP) (hBurn : 0 < c.burnStake) :
    0 < budgetBreakerTax c ∧ 0 < totalTax c := by
  have hNPos : 0 < c.nActors := Nat.lt_of_lt_of_le (by decide : 0 < 3) c.hNGe3
  have hBB : 0 < budgetBreakerTax c := Nat.mul_pos (Nat.mul_pos hNPos hAlpha) hBurn
  have hTot : 0 < totalTax c := by
    unfold totalTax
    exact Nat.lt_of_lt_of_le hBB
      (Nat.le_trans (Nat.le_add_left _ (c.denom * c.proofreadingTax))
        (Nat.le_add_right _ (c.denom * c.sclerosisOverhead)))
  exact ⟨hBB, hTot⟩

/-- Total pre-burn cycle output across all `nActors` plus coupled synergy surplus. -/
def totalOutput (c : NonKinConfig) : Nat :=
  c.nActors * c.coopShare + c.synergySurplus

/-- Remaining total payout after `kBurns` irreversible budget-breaker stake burns. -/
def totalPayout (c : NonKinConfig) (kBurns : Nat) : Nat :=
  totalOutput c - kBurns * c.burnStake

/-- Trustless automated burning routes zero forfeited stake to any principal or arbiter. -/
def principalRent (_burned : Nat) : Nat := 0

/-- Automated trustless stake-burning budget-breaker strictly destroys value relative to total
output (`totalPayout < totalOutput`), conserves the gap as burned stake, and grants zero rent to
any principal/arbiter. -/
theorem trustlessBudgetBreakerDeficit (c : NonKinConfig) (kBurns : Nat)
    (hK : 0 < kBurns) (hBurn : 0 < c.burnStake)
    (hWithin : kBurns * c.burnStake ≤ totalOutput c) :
    totalPayout c kBurns < totalOutput c ∧
    totalPayout c kBurns + kBurns * c.burnStake = totalOutput c ∧
    principalRent (kBurns * c.burnStake) = 0 := by
  have hPosBurn : 0 < kBurns * c.burnStake := Nat.mul_pos hK hBurn
  have hSum : totalPayout c kBurns + kBurns * c.burnStake = totalOutput c := subAddCancel hWithin
  have hLt : totalPayout c kBurns < totalOutput c := by
    have : totalPayout c kBurns + 0 < totalPayout c kBurns + kBurns * c.burnStake :=
      Nat.add_lt_add_left hPosBurn (totalPayout c kBurns)
    rw [Nat.add_zero, hSum] at this
    exact this
  exact ⟨hLt, hSum, rfl⟩

/-! ## 2. Unified Non-Kin Process (`nonKinOrderProcess`) and Game (`nonKinMarketGame`) -/

/-- Operational mode of an individual non-kin actor in the coupled system. -/
inductive ActorMode where
  | coop
  | sanctioned
  | rerouted
  | burned
  | exited

/-- System state indexed only by actor count `n` so single-field ablations of `NonKinConfig` share
the exact same state type. -/
structure OrderState (n : Nat) where
  reserve : Nat
  modes : Fin n → ActorMode
  burnedTotal : Nat
  cycle : Nat

/-- Actions of the unified non-kin dissipative order process. -/
inductive OrderAction (n : Nat) where
  | sustain
  | sanction (i : Fin n)
  | reroute (i : Fin n)
  | triggerBurn (i : Fin n)
  | recover (i : Fin n)
  | defectExit (i : Fin n)

/-- Pointwise mode update for a single actor `i`. -/
def setMode {n : Nat} (modes : Fin n → ActorMode) (i : Fin n) (m : ActorMode) :
    Fin n → ActorMode :=
  fun j => if j = i then m else modes j

theorem setModeSelf {n : Nat} (modes : Fin n → ActorMode) (i : Fin n) (m : ActorMode) :
    setMode modes i m i = m := by
  unfold setMode
  exact itePos' rfl

theorem setModeNe {n : Nat} (modes : Fin n → ActorMode) {i j : Fin n} (hNe : j ≠ i)
    (m : ActorMode) : setMode modes i m j = modes j := by
  unfold setMode
  exact iteNeg' hNe

/-- All-cooperative mode assignment. -/
def allCoopModes (n : Nat) : Fin n → ActorMode := fun _ => .coop

/-- Initial order state for configuration `c`. -/
def initOrderState (c : NonKinConfig) : OrderState c.nActors :=
  { reserve := c.actorReserveInit
    modes := allCoopModes c.nActors
    burnedTotal := 0
    cycle := 0 }

/-- Single-constructor process unifying local host sanction, biological-market partner rerouting,
cooperative sustainability under scaled surplus minus scaled tax, irreversible trustless stake
burning, recovery of sanctioned/rerouted actors, and external exit. -/
def nonKinOrderProcess (c : NonKinConfig) :
    Process (OrderState c.nActors) (OrderAction c.nActors) where
  step s a t :=
    match a with
    | .sustain =>
        (∀ i, s.modes i = .coop) ∧
        t = { reserve := s.reserve + c.denom * c.synergySurplus - totalTax c
              modes := s.modes
              burnedTotal := s.burnedTotal
              cycle := s.cycle + 1 }
    | .sanction i =>
        s.modes i = .coop ∧
        c.hostSanctionCut ≤ s.reserve ∧
        t = { reserve := s.reserve - c.hostSanctionCut
              modes := setMode s.modes i .sanctioned
              burnedTotal := s.burnedTotal
              cycle := s.cycle + 1 }
    | .reroute i =>
        (s.modes i = .coop ∨ s.modes i = .sanctioned) ∧
        c.rerouteCost + c.switchingCost ≤ s.reserve ∧
        t = { reserve := s.reserve - (c.rerouteCost + c.switchingCost)
              modes := setMode s.modes i .rerouted
              burnedTotal := s.burnedTotal
              cycle := s.cycle + 1 }
    | .triggerBurn i =>
        (s.modes i = .coop ∨ s.modes i = .sanctioned ∨ s.modes i = .rerouted) ∧
        c.burnStake ≤ s.reserve ∧
        t = { reserve := s.reserve - c.burnStake
              modes := setMode s.modes i .burned
              burnedTotal := s.burnedTotal + c.burnStake
              cycle := s.cycle + 1 }
    | .recover i =>
        (s.modes i = .sanctioned ∨ s.modes i = .rerouted) ∧
        t = { reserve := s.reserve + c.coopShare
              modes := setMode s.modes i .coop
              burnedTotal := s.burnedTotal
              cycle := s.cycle + 1 }
    | .defectExit i =>
        s.modes i = .coop ∧
        t = { reserve := s.reserve + c.exitGain - c.escrowVested
              modes := setMode s.modes i .exited
              burnedTotal := s.burnedTotal
              cycle := s.cycle + 1 }

/-- Mechanism (a): local host sanction targets only actor `i`, leaves every peer `j ≠ i` unchanged,
reduces reserve by `c.hostSanctionCut`, and burns zero stake. -/
theorem localHostSanctionTargetsOnlyOffender (c : NonKinConfig)
    {s t : OrderState c.nActors} {i : Fin c.nActors}
    (hStep : (nonKinOrderProcess c).step s (.sanction i) t) :
    t.modes i = .sanctioned ∧
    (∀ j, j ≠ i → t.modes j = s.modes j) ∧
    t.reserve = s.reserve - c.hostSanctionCut ∧
    t.burnedTotal = s.burnedTotal := by
  obtain ⟨_, _, hEq⟩ := hStep
  subst hEq
  exact ⟨setModeSelf s.modes i .sanctioned,
    fun j hNe => setModeNe s.modes hNe .sanctioned, rfl, rfl⟩

/-- Mechanism (b): when the biological market is liquid (`c.rerouteCost + c.switchingCost <
c.burnStake`), partner rerouting leaves strictly higher reserve than stake burning, adds zero to
`burnedTotal`, and remains recoverable via `.recover i` (whereas `.triggerBurn i` disables
`.recover i`). -/
theorem rerouteStrictlyCheaperThanBurn (c : NonKinConfig)
    (s : OrderState c.nActors) (i : Fin c.nActors)
    (hCoop : s.modes i = .coop)
    (hLiquid : c.rerouteCost + c.switchingCost < c.burnStake)
    (hAffordBurn : c.burnStake ≤ s.reserve) :
    ∃ tR tB : OrderState c.nActors,
      (nonKinOrderProcess c).step s (.reroute i) tR ∧
      (nonKinOrderProcess c).step s (.triggerBurn i) tB ∧
      tB.reserve < tR.reserve ∧
      tR.burnedTotal = s.burnedTotal ∧
      tB.burnedTotal = s.burnedTotal + c.burnStake ∧
      Enabled (nonKinOrderProcess c) tR (.recover i) ∧
      ¬ Enabled (nonKinOrderProcess c) tB (.recover i) := by
  have hAffordReroute : c.rerouteCost + c.switchingCost ≤ s.reserve :=
    Nat.le_trans (Nat.le_of_lt hLiquid) hAffordBurn
  let tR : OrderState c.nActors :=
    { reserve := s.reserve - (c.rerouteCost + c.switchingCost)
      modes := setMode s.modes i .rerouted
      burnedTotal := s.burnedTotal
      cycle := s.cycle + 1 }
  let tB : OrderState c.nActors :=
    { reserve := s.reserve - c.burnStake
      modes := setMode s.modes i .burned
      burnedTotal := s.burnedTotal + c.burnStake
      cycle := s.cycle + 1 }
  refine ⟨tR, tB, ⟨.inl hCoop, hAffordReroute, rfl⟩, ⟨.inl hCoop, hAffordBurn, rfl⟩,
    subLtSubOfLt hLiquid hAffordBurn, rfl, rfl, ?_, ?_⟩
  · exact ⟨{ reserve := tR.reserve + c.coopShare
             modes := setMode tR.modes i .coop
             burnedTotal := tR.burnedTotal
             cycle := tR.cycle + 1 },
      .inr (setModeSelf s.modes i .rerouted), rfl⟩
  · rintro ⟨u, hMode, _⟩
    have hBurned : tB.modes i = .burned := setModeSelf s.modes i .burned
    cases hMode with
    | inl hS => exact ActorMode.noConfusion (hBurned.symm.trans hS)
    | inr hR => exact ActorMode.noConfusion (hBurned.symm.trans hR)

/-- Mechanism (d) at the process level: triggering `.triggerBurn i` decreases reserve by
`c.burnStake`, increases `burnedTotal` by `c.burnStake`, sends zero rent to any principal, and
permanently disables `.recover i`. -/
theorem budgetBreakerTriggerDestroysReserve (c : NonKinConfig)
    {s t : OrderState c.nActors} {i : Fin c.nActors}
    (hStep : (nonKinOrderProcess c).step s (.triggerBurn i) t) :
    t.reserve = s.reserve - c.burnStake ∧
    t.burnedTotal = s.burnedTotal + c.burnStake ∧
    principalRent t.burnedTotal = 0 ∧
    ¬ Enabled (nonKinOrderProcess c) t (.recover i) := by
  obtain ⟨_, _, hEq⟩ := hStep
  subst hEq
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro ⟨u, hMode, _⟩
  have hBurned : setMode s.modes i .burned i = .burned := setModeSelf s.modes i .burned
  cases hMode with
  | inl hS => exact ActorMode.noConfusion (hBurned.symm.trans hS)
  | inr hR => exact ActorMode.noConfusion (hBurned.symm.trans hR)

/-- Actions in the `N`-actor non-kin biological-market strategic game. -/
inductive MarketAction where
  | coop
  | defect
  | grief
  | exit

private def isGrief : MarketAction → Bool
  | .grief => true
  | _ => false

private def countFrom {n : Nat} (pred : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
      (if pred ⟨k, hk⟩ then 1 else 0) + countFrom pred k (Nat.le_of_succ_le hk)

private theorem countFromExt {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i : Fin n, p i = q i) : ∀ (k : Nat) (hk : k ≤ n), countFrom p k hk = countFrom q k hk
  | 0, _ => rfl
  | k + 1, hk => by
    unfold countFrom
    rw [h ⟨k, hk⟩, countFromExt h k (Nat.le_of_succ_le hk)]

private theorem countFromZero {n : Nat} {p : Fin n → Bool}
    (h : ∀ i : Fin n, p i = false) : ∀ (k : Nat) (hk : k ≤ n), countFrom p k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
    unfold countFrom
    rw [h ⟨k, hk⟩, countFromZero h k (Nat.le_of_succ_le hk)]
    rfl

private theorem intSubSubEqSubAdd (x : Int) (a b : Nat) :
    x - Int.ofNat a - Int.ofNat b = x - Int.ofNat (a + b) := by
  change x + -Int.ofNat a + -Int.ofNat b = x + -(Int.ofNat a + Int.ofNat b)
  rw [intAddAssoc, intNegAdd]

private theorem countFromZeroBelow {n : Nat} {p : Fin n → Bool} {target : Nat}
    (hMiss : ∀ i : Fin n, i.val < target → p i = false) :
    ∀ (k : Nat) (hk : k ≤ n), k ≤ target → countFrom p k hk = 0
  | 0, _, _ => rfl
  | k + 1, hk, hLe => by
    unfold countFrom
    rw [hMiss ⟨k, hk⟩ hLe, countFromZeroBelow hMiss k (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hLe)]
    rfl

private theorem countFromSingle {n : Nat} {p : Fin n → Bool} (target : Fin n)
    (hHit : p target = true) (hMiss : ∀ i : Fin n, i ≠ target → p i = false) :
    ∀ (k : Nat) (hk : k ≤ n), target.val < k → countFrom p k hk = 1
  | 0, _, hLt => absurd hLt (Nat.not_lt_zero _)
  | k + 1, hk, hLt => by
    unfold countFrom
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hLt) with
    | inl hEarlier =>
      have hNe : (⟨k, hk⟩ : Fin n) ≠ target := fun hEq =>
        Nat.ne_of_gt hEarlier (congrArg Fin.val hEq)
      rw [hMiss ⟨k, hk⟩ hNe, countFromSingle target hHit hMiss k (Nat.le_of_succ_le hk) hEarlier]
      rfl
    | inr hAt =>
      have hEq : (⟨k, hk⟩ : Fin n) = target := Fin.ext hAt.symm
      rw [hEq, hHit]
      have hRest : countFrom p k (Nat.le_of_succ_le hk) = 0 :=
        countFromZeroBelow
          (fun i hi => hMiss i (fun hEqI => by
            have : i.val = k := (congrArg Fin.val hEqI).trans hAt
            exact Nat.ne_of_lt hi this))
          k (Nat.le_of_succ_le hk) (Nat.le_refl k)
      rw [hRest]
      rfl

/-- Number of actors `j ≠ i` playing `.grief` (inducing false-alarm burns on actor `i`). -/
def countOtherGrief {n : Nat} (i : Fin n) (a : Fin n → MarketAction) : Nat :=
  countFrom (fun j => if j = i then false else isGrief (a j)) n (Nat.le_refl n)

private theorem countOtherGriefExt {n : Nat} (i : Fin n) (a b : Fin n → MarketAction)
    (h : ∀ j, a j = b j) : countOtherGrief i a = countOtherGrief i b :=
  countFromExt (fun j => by rw [h j]) n (Nat.le_refl n)

/-- All-cooperative action profile in `nonKinMarketGame`. -/
def allCoop (n : Nat) : Fin n → MarketAction := fun _ => .coop

private theorem countOtherGriefAllCoop {n : Nat} (i : Fin n) :
    countOtherGrief i (allCoop n) = 0 :=
  countFromZero (fun j => by
    cases decEq j i with
    | isTrue hEq => exact itePos' hEq
    | isFalse hNe => exact (iteNeg' hNe).trans rfl) n (Nat.le_refl n)

private theorem countOtherGriefUpdateSelf {n : Nat} (i : Fin n) (a : Fin n → MarketAction)
    (hOthers : ∀ j : Fin n, j ≠ i → a j = .coop) :
    countOtherGrief i a = 0 :=
  countFromZero (fun j => by
    cases decEq j i with
    | isTrue hEq => exact itePos' hEq
    | isFalse hNe =>
      rw [iteNeg' hNe, hOthers j hNe]
      rfl) n (Nat.le_refl n)

private theorem countOtherGriefSingleGrief {n : Nat} {i j : Fin n} (hNe : j ≠ i)
    (a : Fin n → MarketAction)
    (hHit : a i = .grief) (hOthers : ∀ k : Fin n, k ≠ i → a k = .coop) :
    countOtherGrief j a = 1 :=
  countFromSingle i
    (by
      rw [iteNeg' hNe.symm, hHit]
      rfl)
    (fun k hKi => by
      cases decEq k j with
      | isTrue hEq => exact itePos' hEq
      | isFalse hKj =>
        rw [iteNeg' hKj, hOthers k hKi]
        rfl)
    n (Nat.le_refl n) i.isLt

/-- Individual integer payoff in the `N`-actor non-kin market game:
- `.coop`: `coopShare - otherGrief * burnStake`
- `.defect`: `defectGain - selfToxicity - hostSanctionCut - burnStake - otherGrief * burnStake`
- `.grief`: `coopShare + griefingRent - rerouteCost - otherGrief * burnStake`
- `.exit`: `coopShare + exitGain - escrowVested`. -/
def marketPayoff (c : NonKinConfig) (i : Fin c.nActors)
    (a : Fin c.nActors → MarketAction) : Int :=
  let otherGrief := countOtherGrief i a
  match a i with
  | .coop =>
      Int.ofNat c.coopShare - Int.ofNat (otherGrief * c.burnStake)
  | .defect =>
      Int.ofNat c.defectGain
        - Int.ofNat c.selfToxicity
        - Int.ofNat c.hostSanctionCut
        - Int.ofNat c.burnStake
        - Int.ofNat (otherGrief * c.burnStake)
  | .grief =>
      Int.ofNat c.coopShare + Int.ofNat c.griefingRent
        - Int.ofNat c.rerouteCost
        - Int.ofNat (otherGrief * c.burnStake)
  | .exit =>
      Int.ofNat c.coopShare + Int.ofNat c.exitGain - Int.ofNat c.escrowVested

/-- `N`-actor non-kin market game over integer payoffs. -/
def nonKinMarketGame (c : NonKinConfig) :
    StrategicGame (Fin c.nActors) (fun _ => MarketAction) (Fin c.nActors → Int) :=
  intPayoffGame (marketPayoff c) (fun i a b h => by
    unfold marketPayoff
    rw [h i, countOtherGriefExt i a b h])

/-- Mechanism (c): waste cross-feeding syntrophy alone (`hostSanctionCut = 0`, `burnStake = 0`)
strictly deters unilateral defection whenever `c.defectGain < c.coopShare + c.selfToxicity`. -/
theorem syntrophyDetersUnilateralDefection (c : NonKinConfig) (i : Fin c.nActors)
    (hTox : c.defectGain < c.coopShare + c.selfToxicity) :
    let cToxOnly : NonKinConfig := { c with hostSanctionCut := 0, burnStake := 0 }
    marketPayoff cToxOnly i (updateAct (allCoop c.nActors) i .defect) <
    marketPayoff cToxOnly i (allCoop c.nActors) := by
  intro cToxOnly
  unfold marketPayoff
  dsimp only [cToxOnly]
  rw [updateActSelf,
      countOtherGriefUpdateSelf i (updateAct (allCoop c.nActors) i .defect)
        (fun j hNe => updateActNe (allCoop c.nActors) hNe .defect),
      countOtherGriefAllCoop]
  change Int.ofNat c.defectGain - Int.ofNat c.selfToxicity - 0 - 0 - 0 <
         Int.ofNat c.coopShare - 0
  rw [intSubZero, intSubZero, intSubZero, intSubZero]
  have h1 : Int.ofNat c.defectGain < Int.ofNat (c.coopShare + c.selfToxicity) :=
    (intOfNatLtIff _ _).mpr hTox
  have h2 := intAddLtAddRight h1 (-Int.ofNat c.selfToxicity)
  change Int.ofNat c.defectGain + -Int.ofNat c.selfToxicity <
         Int.ofNat c.coopShare + Int.ofNat c.selfToxicity + -Int.ofNat c.selfToxicity at h2
  rw [← Int.sub_eq_add_neg, intAddAssoc, intAddRightNeg, Int.add_zero] at h2
  exact h2

/-- Positive equilibrium theorem for general `N ≥ 3`: when defection, false-alarm griefing, and
external exit are each covered by the structural mechanisms, `allCoop c.nActors` is a
`PureNashProfile` of `nonKinMarketGame c`. -/
theorem nonKinCoopIsPureNash (c : NonKinConfig)
    (hDef : c.defectGain ≤ c.coopShare + c.selfToxicity + c.hostSanctionCut + c.burnStake)
    (hGrief : c.griefingRent ≤ c.rerouteCost)
    (hExit : c.exitGain ≤ c.escrowVested) :
    PureNashProfile (nonKinMarketGame c) (allCoop c.nActors) := by
  intro i ai' hGain
  dsimp only [nonKinMarketGame, intPayoffGame, marketPayoff] at hGain
  rw [updateActSelf, countOtherGriefAllCoop,
      countOtherGriefUpdateSelf i (updateAct (allCoop c.nActors) i ai')
        (fun j hNe => updateActNe (allCoop c.nActors) hNe ai')] at hGain
  have hCoopBase : Int.ofNat c.coopShare - Int.ofNat (0 * c.burnStake) = Int.ofNat c.coopShare := by
    rw [Nat.zero_mul]; exact intSubZero _
  change Int.ofNat c.coopShare - Int.ofNat (0 * c.burnStake) < _ at hGain
  rw [hCoopBase] at hGain
  cases ai' with
  | coop =>
    change Int.ofNat c.coopShare < Int.ofNat c.coopShare at hGain
    exact intLtIrrefl _ hGain
  | defect =>
    change Int.ofNat c.coopShare <
      Int.ofNat c.defectGain - Int.ofNat c.selfToxicity - Int.ofNat c.hostSanctionCut -
        Int.ofNat c.burnStake - Int.ofNat (0 * c.burnStake) at hGain
    rw [Nat.zero_mul] at hGain
    change Int.ofNat c.coopShare <
      Int.ofNat c.defectGain - Int.ofNat c.selfToxicity - Int.ofNat c.hostSanctionCut -
        Int.ofNat c.burnStake - 0 at hGain
    rw [intSubZero, intSubSubEqSubAdd, intSubSubEqSubAdd] at hGain
    have hBound : c.defectGain ≤ c.coopShare + (c.selfToxicity + (c.hostSanctionCut + c.burnStake)) := by
      have hAssoc : c.coopShare + c.selfToxicity + c.hostSanctionCut + c.burnStake =
          c.coopShare + (c.selfToxicity + (c.hostSanctionCut + c.burnStake)) := by
        rw [Nat.add_assoc c.coopShare c.selfToxicity c.hostSanctionCut,
            Nat.add_assoc c.coopShare (c.selfToxicity + c.hostSanctionCut) c.burnStake,
            Nat.add_assoc c.selfToxicity c.hostSanctionCut c.burnStake]
      exact hAssoc ▸ hDef
    exact intSubLtOfNatLe hBound hGain
  | grief =>
    change Int.ofNat c.coopShare <
      Int.ofNat c.coopShare + Int.ofNat c.griefingRent - Int.ofNat c.rerouteCost -
        Int.ofNat (0 * c.burnStake) at hGain
    rw [Nat.zero_mul] at hGain
    change Int.ofNat c.coopShare <
      Int.ofNat c.coopShare + Int.ofNat c.griefingRent - Int.ofNat c.rerouteCost - 0 at hGain
    rw [intSubZero] at hGain
    exact intOfNatAddSubLe c.coopShare c.griefingRent c.rerouteCost hGrief hGain
  | exit =>
    exact intOfNatAddSubLe c.coopShare c.exitGain c.escrowVested hExit hGain

/-! ## 3. Four Single-Field Collapse Ablations -/

/-- Ablation (i): change only `switchingCost` (monopoly lock-in). -/
def monopolyAblation (c : NonKinConfig) (newSwitch : Nat) : NonKinConfig :=
  { c with switchingCost := newSwitch }

/-- Ablation (ii): change only `synergySurplus` (exogenous synergy shock). -/
def synergyShockAblation (c : NonKinConfig) (newSynergy : Nat) : NonKinConfig :=
  { c with synergySurplus := newSynergy }

/-- Ablation (iii): change only `griefingRent` (weaponized burning / competitive griefing). -/
def griefingAblation (c : NonKinConfig) (newRent : Nat) : NonKinConfig :=
  { c with griefingRent := newRent }

/-- Ablation (iv): change only `exitGain` (lossless external exfiltration). -/
def losslessExitAblation (c : NonKinConfig) (newExit : Nat) : NonKinConfig :=
  { c with exitGain := newExit }

/-- Collapse wall (i): raising `switchingCost` above `s.reserve` disables partner-choice rerouting
on `nonKinOrderProcess`, and raising it to at least `c.burnStake` makes rerouting strictly costlier
than stake burning. -/
theorem monopolyLockInKillsPartnerChoice (c : NonKinConfig)
    (s : OrderState c.nActors) (i : Fin c.nActors)
    (newSwitch : Nat) (hLock : s.reserve < newSwitch)
    (hCostlier : c.burnStake ≤ newSwitch) (hReroutePos : 0 < c.rerouteCost) :
    let cMono := monopolyAblation c newSwitch
    ¬ Enabled (nonKinOrderProcess cMono) s (.reroute i) ∧
    cMono.burnStake < cMono.rerouteCost + cMono.switchingCost := by
  intro cMono
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hAfford, _⟩
    have hGe : newSwitch ≤ s.reserve :=
      Nat.le_trans (Nat.le_add_left newSwitch c.rerouteCost) hAfford
    exact Nat.not_lt_of_ge hGe hLock
  · dsimp only [cMono, monopolyAblation]
    have h1 : 0 + c.burnStake < c.rerouteCost + newSwitch :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_right hReroutePos c.burnStake)
        (Nat.add_le_add_left hCostlier c.rerouteCost)
    rwa [Nat.zero_add] at h1

/-- Collapse wall (ii): lowering only `synergySurplus` so that `c.denom * newSynergy < totalTax c`
drives `viableMargin < 0`, negates `Viable`, and makes a single `.sustain` step from any
all-cooperative state with `0 < s.reserve` strictly drain `s.reserve`. -/
theorem synergyShockBreaksViability (c : NonKinConfig) (newSynergy : Nat)
    (hShock : c.denom * newSynergy < totalTax c) :
    let cShock := synergyShockAblation c newSynergy
    viableMargin cShock < 0 ∧
    ¬ Viable cShock ∧
    ∀ s t : OrderState c.nActors, 0 < s.reserve →
      (nonKinOrderProcess cShock).step s .sustain t → t.reserve < s.reserve := by
  intro cShock
  have hTaxEq : totalTax cShock = totalTax c := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold viableMargin
    rw [hTaxEq]
    exact intOfNatSubLtZero hShock
  · intro hViab
    unfold Viable at hViab
    rw [hTaxEq] at hViab
    exact Nat.not_lt_of_ge (Nat.le_of_lt hShock) hViab
  · intro s t hRes hStep
    obtain ⟨_, hEq⟩ := hStep
    subst hEq
    exact natAddSubLtOfLt hRes hShock

private theorem marketPayoffOfCoop (c : NonKinConfig) (i : Fin c.nActors)
    (a : Fin c.nActors → MarketAction) (h : a i = .coop) :
    marketPayoff c i a = Int.ofNat c.coopShare - Int.ofNat (countOtherGrief i a * c.burnStake) := by
  unfold marketPayoff
  rw [h]

private theorem marketPayoffOfGrief (c : NonKinConfig) (i : Fin c.nActors)
    (a : Fin c.nActors → MarketAction) (h : a i = .grief) :
    marketPayoff c i a =
      Int.ofNat c.coopShare + Int.ofNat c.griefingRent
        - Int.ofNat c.rerouteCost
        - Int.ofNat (countOtherGrief i a * c.burnStake) := by
  unfold marketPayoff
  rw [h]

/-- Collapse wall (iii): raising only `griefingRent` strictly above `c.rerouteCost` breaks
`PureNashProfile` of `allCoop`, and for positive `c.burnStake` actor `i0 = ⟨0, ...⟩`'s deviation
to `.grief` strictly inflicts a burn loss on peer `i1 = ⟨1, ...⟩` (both indices guaranteed by
`3 ≤ c.nActors`). -/
theorem weaponizedBurningBreaksEquilibrium (c : NonKinConfig) (newRent : Nat)
    (hGriefProfit : c.rerouteCost < newRent) (hBurn : 0 < c.burnStake) :
    let cGrief := griefingAblation c newRent
    let i0 : Fin c.nActors := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) c.hNGe3⟩
    let i1 : Fin c.nActors := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) c.hNGe3⟩
    ¬ PureNashProfile (nonKinMarketGame cGrief) (allCoop c.nActors) ∧
    marketPayoff cGrief i1 (updateAct (allCoop c.nActors) i0 .grief) <
    marketPayoff cGrief i1 (allCoop c.nActors) := by
  intro cGrief i0 i1
  refine ⟨?_, ?_⟩
  · intro hNash
    have hGain := hNash i0 .grief
    apply hGain
    let aG : Fin c.nActors → MarketAction := updateAct (allCoop c.nActors) i0 .grief
    change marketPayoff cGrief i0 (allCoop c.nActors) < marketPayoff cGrief i0 aG
    have hL : marketPayoff cGrief i0 (allCoop c.nActors) = Int.ofNat c.coopShare := by
      have hBase := marketPayoffOfCoop cGrief i0 (allCoop c.nActors) rfl
      have hCnt : countOtherGrief i0 (allCoop c.nActors) = 0 := countOtherGriefAllCoop i0
      have h1 : marketPayoff cGrief i0 (allCoop c.nActors) =
          Int.ofNat c.coopShare - Int.ofNat (0 * c.burnStake) :=
        hBase.trans (congrArg (fun k => Int.ofNat c.coopShare - Int.ofNat (k * c.burnStake)) hCnt)
      rw [h1, Nat.zero_mul]; exact intSubZero _
    have hR : marketPayoff cGrief i0 aG =
        Int.ofNat c.coopShare + Int.ofNat newRent - Int.ofNat c.rerouteCost := by
      have hBase := marketPayoffOfGrief cGrief i0 aG (updateActSelf (allCoop c.nActors) i0 .grief)
      have hCnt : countOtherGrief i0 aG = 0 :=
        countOtherGriefUpdateSelf i0 aG (fun j hNe => updateActNe (allCoop c.nActors) hNe .grief)
      have h1 : marketPayoff cGrief i0 aG =
          Int.ofNat c.coopShare + Int.ofNat newRent - Int.ofNat c.rerouteCost -
            Int.ofNat (0 * c.burnStake) :=
        hBase.trans (congrArg
          (fun k => Int.ofNat c.coopShare + Int.ofNat newRent - Int.ofNat c.rerouteCost -
            Int.ofNat (k * c.burnStake)) hCnt)
      rw [h1, Nat.zero_mul]; exact intSubZero _
    rw [hL, hR]
    exact intOfNatAddSubGt c.coopShare newRent c.rerouteCost hGriefProfit
  · let aG : Fin c.nActors → MarketAction := updateAct (allCoop c.nActors) i0 .grief
    change marketPayoff cGrief i1 aG < marketPayoff cGrief i1 (allCoop c.nActors)
    have hNe : i1 ≠ i0 := fun hEq => Nat.noConfusion (congrArg Fin.val hEq)
    have hPeer : aG i1 = .coop := updateActNe (allCoop c.nActors) hNe .grief
    have hL : marketPayoff cGrief i1 aG = Int.ofNat c.coopShare - Int.ofNat c.burnStake := by
      have hBase := marketPayoffOfCoop cGrief i1 aG hPeer
      have hCnt : countOtherGrief i1 aG = 1 :=
        countOtherGriefSingleGrief hNe aG (updateActSelf (allCoop c.nActors) i0 .grief)
          (fun k hKi => updateActNe (allCoop c.nActors) hKi .grief)
      have h1 : marketPayoff cGrief i1 aG =
          Int.ofNat c.coopShare - Int.ofNat (1 * c.burnStake) :=
        hBase.trans (congrArg (fun k => Int.ofNat c.coopShare - Int.ofNat (k * c.burnStake)) hCnt)
      rw [h1, Nat.one_mul]
    have hR : marketPayoff cGrief i1 (allCoop c.nActors) = Int.ofNat c.coopShare := by
      have hBase := marketPayoffOfCoop cGrief i1 (allCoop c.nActors) rfl
      have hCnt : countOtherGrief i1 (allCoop c.nActors) = 0 := countOtherGriefAllCoop i1
      have h1 : marketPayoff cGrief i1 (allCoop c.nActors) =
          Int.ofNat c.coopShare - Int.ofNat (0 * c.burnStake) :=
        hBase.trans (congrArg (fun k => Int.ofNat c.coopShare - Int.ofNat (k * c.burnStake)) hCnt)
      rw [h1, Nat.zero_mul]; exact intSubZero _
    rw [hL, hR]
    have h1 := intAddLtAddRight ((intOfNatLtIff 0 c.burnStake).mpr hBurn)
      (Int.ofNat c.coopShare - Int.ofNat c.burnStake)
    have hL0 : Int.ofNat 0 + (Int.ofNat c.coopShare - Int.ofNat c.burnStake) =
        Int.ofNat c.coopShare - Int.ofNat c.burnStake := intZeroAdd _
    have hR0 : Int.ofNat c.burnStake + (Int.ofNat c.coopShare - Int.ofNat c.burnStake) =
        Int.ofNat c.coopShare := by
      rw [intAddComm, Int.sub_eq_add_neg, intAddAssoc, intAddLeftNeg, Int.add_zero]
    rw [hL0, hR0] at h1
    exact h1

/-- Collapse wall (iv): raising only `exitGain` strictly above `c.escrowVested` breaks
`PureNashProfile` of `allCoop` via unilateral deviation to `.exit`. -/
theorem losslessExternalExitBreaksEquilibrium (c : NonKinConfig) (newExit : Nat)
    (hExitProfit : c.escrowVested < newExit) :
    let cExit := losslessExitAblation c newExit
    ¬ PureNashProfile (nonKinMarketGame cExit) (allCoop c.nActors) := by
  intro cExit hNash
  let i0 : Fin c.nActors := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 3) c.hNGe3⟩
  apply hNash i0 .exit
  dsimp only [nonKinMarketGame, intPayoffGame, marketPayoff, cExit, losslessExitAblation]
  rw [updateActSelf, countOtherGriefAllCoop, Nat.zero_mul]
  change Int.ofNat c.coopShare - 0 <
         Int.ofNat c.coopShare + Int.ofNat newExit - Int.ofNat c.escrowVested
  rw [intSubZero]
  exact intOfNatAddSubGt c.coopShare newExit c.escrowVested hExitProfit

/-! ## 4. Concrete `N = 3` Instance and Multi-Step Sanction-and-Recovery Witness -/

/-- Canonical `N = 3` non-kin dissipative mutualism configuration (`denom = 10`,
`synergySurplus = 40`, `totalTax = 176`, `viableMargin = 224`). -/
def canonConfig3 : NonKinConfig where
  nActors := 3
  hNGe3 := by decide
  denom := 10
  hDenomPos := by decide
  synergySurplus := 40
  coopShare := 12
  defectGain := 18
  proofreadingTax := 8
  alphaFP := 1
  hAlphaLe := by decide
  burnStake := 12
  sclerosisOverhead := 6
  selfToxicity := 7
  hostSanctionCut := 4
  rerouteCost := 3
  switchingCost := 2
  griefingRent := 2
  escrowVested := 20
  exitGain := 14
  actorReserveInit := 16
  reserveFloor := 4

/-- Concrete multi-step sanction-reroute-recover-sustain witness on the single process
`nonKinOrderProcess canonConfig3`: all five visited states stay at or above `reserveFloor = 4`,
zero stake is burned throughout (`burnedTotal = 0`), peers `1` and `2` stay in `.coop` throughout,
all actors return to `.coop`, and both `.sanction 0` and `.sustain` are re-enabled at `s4`. -/
theorem sanctionAndRecoveryWitness :
    let i0 : Fin 3 := ⟨0, by decide⟩
    let i1 : Fin 3 := ⟨1, by decide⟩
    let i2 : Fin 3 := ⟨2, by decide⟩
    let s0 := initOrderState canonConfig3
    let s1 : OrderState 3 :=
      { reserve := 12, modes := setMode s0.modes i0 .sanctioned, burnedTotal := 0, cycle := 1 }
    let s2 : OrderState 3 :=
      { reserve := 7, modes := setMode s1.modes i0 .rerouted, burnedTotal := 0, cycle := 2 }
    let s3 : OrderState 3 :=
      { reserve := 19, modes := setMode s2.modes i0 .coop, burnedTotal := 0, cycle := 3 }
    let s4 : OrderState 3 :=
      { reserve := 243, modes := s3.modes, burnedTotal := 0, cycle := 4 }
    Trace (nonKinOrderProcess canonConfig3) s0
      [.sanction i0, .reroute i0, .recover i0, .sustain] s4 ∧
    (canonConfig3.reserveFloor ≤ s0.reserve ∧
     canonConfig3.reserveFloor ≤ s1.reserve ∧
     canonConfig3.reserveFloor ≤ s2.reserve ∧
     canonConfig3.reserveFloor ≤ s3.reserve ∧
     canonConfig3.reserveFloor ≤ s4.reserve) ∧
    (s0.burnedTotal = 0 ∧ s1.burnedTotal = 0 ∧ s2.burnedTotal = 0 ∧
     s3.burnedTotal = 0 ∧ s4.burnedTotal = 0) ∧
    (s1.modes i1 = .coop ∧ s1.modes i2 = .coop ∧
     s2.modes i1 = .coop ∧ s2.modes i2 = .coop ∧
     (∀ i, s4.modes i = .coop)) ∧
    Enabled (nonKinOrderProcess canonConfig3) s4 (.sanction i0) ∧
    Enabled (nonKinOrderProcess canonConfig3) s4 .sustain := by
  intro i0 i1 i2 s0 s1 s2 s3 s4
  have hS3AllCoop : ∀ i : Fin 3, s3.modes i = .coop := by
    intro i
    cases decEq i i0 with
    | isTrue hEq => rw [hEq]; exact setModeSelf s2.modes i0 .coop
    | isFalse hNe =>
      change setMode s2.modes i0 .coop i = .coop
      rw [setModeNe s2.modes hNe .coop]
      change setMode s1.modes i0 .rerouted i = .coop
      rw [setModeNe s1.modes hNe .rerouted]
      change setMode s0.modes i0 .sanctioned i = .coop
      rw [setModeNe s0.modes hNe .sanctioned]
      rfl
  have hStep1 : (nonKinOrderProcess canonConfig3).step s0 (.sanction i0) s1 :=
    ⟨rfl, by decide, rfl⟩
  have hStep2 : (nonKinOrderProcess canonConfig3).step s1 (.reroute i0) s2 :=
    ⟨.inr (setModeSelf s0.modes i0 .sanctioned), by decide, rfl⟩
  have hStep3 : (nonKinOrderProcess canonConfig3).step s2 (.recover i0) s3 :=
    ⟨.inr (setModeSelf s1.modes i0 .rerouted), rfl⟩
  have hS4ResEq : (243 : Nat) =
      s3.reserve + canonConfig3.denom * canonConfig3.synergySurplus - totalTax canonConfig3 := by
    unfold totalTax budgetBreakerTax
    decide
  have hStep4 : (nonKinOrderProcess canonConfig3).step s3 .sustain s4 :=
    ⟨hS3AllCoop, congrArg (fun r => ({ reserve := r, modes := s3.modes, burnedTotal := 0, cycle := 4 } : OrderState 3)) hS4ResEq⟩
  have hTrace : Trace (nonKinOrderProcess canonConfig3) s0
      [.sanction i0, .reroute i0, .recover i0, .sustain] s4 :=
    .cons hStep1 (.cons hStep2 (.cons hStep3 (.cons hStep4 (.nil s4))))
  have hPeer1S1 : s1.modes i1 = .coop := setModeNe s0.modes (by decide : i1 ≠ i0) .sanctioned
  have hPeer2S1 : s1.modes i2 = .coop := setModeNe s0.modes (by decide : i2 ≠ i0) .sanctioned
  have hPeer1S2 : s2.modes i1 = .coop := by
    rw [show s2.modes i1 = s1.modes i1 from setModeNe s1.modes (by decide : i1 ≠ i0) .rerouted]
    exact hPeer1S1
  have hPeer2S2 : s2.modes i2 = .coop := by
    rw [show s2.modes i2 = s1.modes i2 from setModeNe s1.modes (by decide : i2 ≠ i0) .rerouted]
    exact hPeer2S1
  have hReSanction : Enabled (nonKinOrderProcess canonConfig3) s4 (.sanction i0) :=
    ⟨{ reserve := s4.reserve - canonConfig3.hostSanctionCut
       modes := setMode s4.modes i0 .sanctioned
       burnedTotal := s4.burnedTotal
       cycle := s4.cycle + 1 }, hS3AllCoop i0, by decide, rfl⟩
  have hReSustain : Enabled (nonKinOrderProcess canonConfig3) s4 .sustain :=
    ⟨{ reserve := s4.reserve + canonConfig3.denom * canonConfig3.synergySurplus - totalTax canonConfig3
       modes := s4.modes
       burnedTotal := s4.burnedTotal
       cycle := s4.cycle + 1 }, hS3AllCoop, rfl⟩
  exact ⟨hTrace,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hPeer1S1, hPeer2S1, hPeer1S2, hPeer2S2, hS3AllCoop⟩,
    hReSanction, hReSustain⟩

/-- Consolidated concrete check on `canonConfig3` verifying positive viability (`viableMargin = 224`,
`budgetBreakerTax = 36`, `totalTax = 176`), `PureNashProfile`, and all four single-field collapse
ablations. -/
theorem canonConfig3AllFourWalls :
    let i0 : Fin 3 := ⟨0, by decide⟩
    let i1 : Fin 3 := ⟨1, by decide⟩
    (budgetBreakerTax canonConfig3 = 36 ∧
     totalTax canonConfig3 = 176 ∧
     viableMargin canonConfig3 = 224 ∧
     Viable canonConfig3 ∧
     PureNashProfile (nonKinMarketGame canonConfig3) (allCoop 3)) ∧
    ¬ Enabled (nonKinOrderProcess (monopolyAblation canonConfig3 17))
        (initOrderState canonConfig3) (.reroute i0) ∧
    (viableMargin (synergyShockAblation canonConfig3 10) < 0 ∧
     ¬ Viable (synergyShockAblation canonConfig3 10)) ∧
    (¬ PureNashProfile (nonKinMarketGame (griefingAblation canonConfig3 10)) (allCoop 3) ∧
     marketPayoff (griefingAblation canonConfig3 10) i1 (updateAct (allCoop 3) i0 .grief) <
     marketPayoff (griefingAblation canonConfig3 10) i1 (allCoop 3)) ∧
    ¬ PureNashProfile (nonKinMarketGame (losslessExitAblation canonConfig3 25)) (allCoop 3) := by
  intro i0 i1
  have hNash := nonKinCoopIsPureNash canonConfig3 (by decide) (by decide) (by decide)
  have hMono := (monopolyLockInKillsPartnerChoice canonConfig3 (initOrderState canonConfig3) i0 17
    (by decide) (by decide) (by decide)).1
  have hShock := synergyShockBreaksViability canonConfig3 10 (by decide)
  have hGrief := weaponizedBurningBreaksEquilibrium canonConfig3 10 (by decide) (by decide)
  have hExit := losslessExternalExitBreaksEquilibrium canonConfig3 25 (by decide)
  exact ⟨⟨rfl, rfl, rfl, by unfold Viable totalTax budgetBreakerTax; decide, hNash⟩,
    hMono, ⟨hShock.1, hShock.2.1⟩, hGrief, hExit⟩

/-! ## 5. Dumb-Baseline Dual Checks, `FiniteLog.PrefixSplit`, and `Boundaries.ParamIndep` -/

/-- Dumb baseline 1 (static hard isolation): dropping synergy surplus to `0` produces strictly
negative viability margin and fails `Viable` whenever `0 < totalTax c`. -/
theorem staticHardIsolationUnviable (c : NonKinConfig) (hTax : 0 < totalTax c) :
    let cIso := synergyShockAblation c 0
    viableMargin cIso < 0 ∧ ¬ Viable cIso := by
  intro cIso
  have hShock : c.denom * 0 < totalTax c := by
    rw [Nat.mul_zero]
    exact hTax
  have h := synergyShockBreaksViability c 0 hShock
  exact ⟨h.1, h.2.1⟩

/-- Dumb baseline 2 (well-mixed destructive burning): for any liquid configuration (`rerouteCost +
switchingCost < burnStake`) with `burnStake ≤ s.reserve`, replacing `.reroute` with `.triggerBurn`
strictly lowers remaining reserve, strictly increases `burnedTotal` (for `0 < burnStake`), and
destroys recoverability. -/
theorem wellMixedBurningExceedsReroute (c : NonKinConfig)
    (s : OrderState c.nActors) (i : Fin c.nActors)
    (hCoop : s.modes i = .coop)
    (hLiquid : c.rerouteCost + c.switchingCost < c.burnStake)
    (hBurnPos : 0 < c.burnStake)
    (hAffordBurn : c.burnStake ≤ s.reserve) :
    ∃ tR tB : OrderState c.nActors,
      (nonKinOrderProcess c).step s (.reroute i) tR ∧
      (nonKinOrderProcess c).step s (.triggerBurn i) tB ∧
      tB.reserve < tR.reserve ∧
      tR.burnedTotal < tB.burnedTotal ∧
      Enabled (nonKinOrderProcess c) tR (.recover i) ∧
      ¬ Enabled (nonKinOrderProcess c) tB (.recover i) := by
  obtain ⟨tR, tB, hR, hB, hResLt, hBurnR, hBurnB, hRecR, hNoRecB⟩ :=
    rerouteStrictlyCheaperThanBurn c s i hCoop hLiquid hAffordBurn
  have hBurnLt : tR.burnedTotal < tB.burnedTotal := by
    rw [hBurnR, hBurnB]
    have h := Nat.add_lt_add_left hBurnPos s.burnedTotal
    rwa [Nat.add_zero] at h
  exact ⟨tR, tB, hR, hB, hResLt, hBurnLt, hRecR, hNoRecB⟩

/-- Finite-log boundary (`验 ⊭`): at every observation horizon `T`, the constant quiet anomaly
stream and the late-flipping stream (`late false true T`) share `streamPrefix T` yet split
`Constant`, so every sound Boolean alarm on `T`-prefixes misses the late flip and no exact
`T`-prefix certificate exists. -/
theorem nonKinNoiseAlarmPrefixSplit (T : Nat) :
    PrefixSplit (streamPrefix (A := Bool)) (fun _ => True) Constant T ∧
    (∀ alarm : List Bool → Bool,
      SoundAlarm (streamPrefix (A := Bool)) (fun _ => True) Constant T alarm →
        ∃ b, ¬ Constant b ∧ alarm (streamPrefix T b) = false) ∧
    ¬ ExactPrefixCert (streamPrefix (A := Bool)) (fun _ => True) Constant T := by
  have hSplit : ∀ K, PrefixSplit (streamPrefix (A := Bool)) (fun _ => True) Constant K :=
    fun K => lateSplit (a := false) (b := true) (fun h => Bool.noConfusion h) trivial trivial
  have hNever := neverCertified hSplit T
  refine ⟨hSplit T, ?_, hNever.2⟩
  intro alarm hSound
  obtain ⟨b, _, hNotConst, hSilent⟩ := hNever.1 alarm hSound
  exact ⟨b, hNotConst, hSilent⟩

/-- Evaluative stance parameter distinguishing mutualist from extractive norms. -/
inductive NormativeStance where
  | mutualist
  | extractive

/-- Descriptive viability law depending only on `NonKinConfig`, independent of `NormativeStance`. -/
def dissipativeLaw (c : NonKinConfig) (_ : NormativeStance) : Prop :=
  Viable c

/-- Parameter-independence boundary (`独 ⊭`): `dissipativeLaw` is independent of
`NormativeStance`, holds for `canonConfig3` under the `extractive` stance, and therefore cannot
entail `mutualist` normativity (dissipative persistence does not derive endogenous normativity). -/
theorem dissipativePersistenceNotEndogenousNormativity :
    ParamIndep dissipativeLaw ∧
    dissipativeLaw canonConfig3 .extractive ∧
    ¬ (∀ c s, dissipativeLaw c s → s = .mutualist) := by
  have hInd : ParamIndep dissipativeLaw := paramIndepOfDynamics Viable
  have hHolds : dissipativeLaw canonConfig3 .extractive := by
    change Viable canonConfig3
    unfold Viable
    decide
  have hNotEntail : ¬ (∀ c s, dissipativeLaw c s → s = .mutualist) :=
    hInd.cannotEntail hHolds (v₀ := .extractive) (fun h => nomatch h)
  exact ⟨hInd, hHolds, hNotEntail⟩

end Dao.Alignment.Theory.NonKinSyntrophyAndBudgetBreaker
