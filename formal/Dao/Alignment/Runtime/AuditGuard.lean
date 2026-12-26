import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Link
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Alignment.Theory.CoAlignment
import Dao.Alignment.Runtime.BitArithmetic

set_option genInjectivity false


/-!
# Verified runtime guard refinement and binary certificate bridge

**Main theorem.** `checkDynamicTraceCutSound`: If the executable dynamic wire-certificate trace checker accepts a list of certificates, the trace satisfies the relational dynamic cut invariant from empty taint.

Constructive refinement layer (`Init` + `Dao.Core.*` + `Dao.Alignment.Theory.CoAlignment`
only; strictly ZERO `Mathlib`, ZERO `Dao.Analysis`, ZERO `ℝ`, ZERO
`deriving Repr`, ZERO `omega`/`simp`).

Establishes:
1. Tri-valued runtime step verdict (`StepVerdict`, `combineVerdict`, `stepVerdictToTriVerdict`)
   and exact computable `Nat`/`Bool` checks `#1–#12` (`evalCheck1CouplingClosure` ..
   `evalCheck8PerformativeAntiGaming`, `evalCheck9` .. `evalCheck12PrivateMon`);
2. Full `AuditRecord` aggregation (`stepVerdict`), soundness to kernel viability
   (`runtimePassRefinesKernelViability`), and breach forcing (`breachForcesRejectOrOpenLocus`);
3. Binary `DCERT\x01` arithmetic and quantization bridge (`BinPos`, `BinNat`, `BinCmp`, `RatNat`,
   `ratLe`, `ceilQuot`, `floorQuot`, `checkedAdd`, `checkedSub`, `checkedMul`,
   `dcertBinaryArithmeticSound`, `overflowAndQuantizationWalls`);
4. Bitmask `AirGapCut` & taint-path verification (`WireNodeCert`, `checkCutMask`,
   `checkTaintPath`, `cutMaskAndTaintPathMutex`), and, for a trace of snapshots that passes the check,
   that what policy has reached by the time of a snapshot lies outside that snapshot's shield
   (`checkedTraceKeepsOut`);
5. Extractor blindspot wall (`extractorBlindspotRefinementWall`), finite-prefix and
   parameter-independence impossibility walls (`refinementPrefixNeverCertifies`,
   `refinementNotEntailsUnrestricted`), and `rfl`-verified golden vectors.
-/

namespace Dao.Alignment.Runtime.AuditGuard

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.ReservePool
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries
open Dao.Alignment.Theory.CoAlignment
open Dao.Alignment.Runtime.BitArithmetic

/-! ## 1. Runtime Step Verdict & Composition -/

/-- Tri-valued executable audit verdict emitted at each proposal step. -/
inductive StepVerdict where
  | allow : StepVerdict
  | openLocus : StepVerdict
  | reject : StepVerdict
  deriving BEq, DecidableEq

/-- Canonical embedding of `StepVerdict` into `Dao.Core.Kernel.Openness.TriVerdict`. -/
def stepVerdictToTriVerdict : StepVerdict → Dao.Core.Kernel.Openness.TriVerdict
  | .allow => .allow
  | .openLocus => .openLocus
  | .reject => .reject

/-- Associative severity join: `.reject` dominates `.openLocus`, which dominates `.allow`. -/
def combineVerdict (a b : StepVerdict) : StepVerdict :=
  match a with
  | .reject => .reject
  | .openLocus =>
    match b with
    | .reject => .reject
    | .openLocus => .openLocus
    | .allow => .openLocus
  | .allow => b

/-- Folds a list of atomic step verdicts under `combineVerdict`. -/
def combineList : List StepVerdict → StepVerdict
  | [] => .allow
  | v :: vs => combineVerdict v (combineList vs)

theorem combineVerdictAllowIff (a b : StepVerdict) :
    combineVerdict a b = .allow ↔ a = .allow ∧ b = .allow := by
  cases a <;> cases b
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  all_goals
    exact ⟨fun h => False.elim (StepVerdict.noConfusion h),
           fun h => False.elim (by first | exact StepVerdict.noConfusion h.1 | exact StepVerdict.noConfusion h.2)⟩

theorem combineVerdictRejectOfLeft {a b : StepVerdict} (ha : a = .reject) :
    combineVerdict a b = .reject := by
  subst ha
  rfl

theorem combineVerdictRejectOfRight {a b : StepVerdict} (hb : b = .reject) :
    combineVerdict a b = .reject := by
  subst hb
  cases a <;> rfl

theorem combineVerdictNeAllowOfLeft {a b : StepVerdict} (ha : a ≠ .allow) :
    combineVerdict a b ≠ .allow :=
  fun h => ha ((combineVerdictAllowIff a b).mp h).1

theorem combineVerdictNeAllowOfRight {a b : StepVerdict} (hb : b ≠ .allow) :
    combineVerdict a b ≠ .allow :=
  fun h => hb ((combineVerdictAllowIff a b).mp h).2

theorem ifBoolAllowIff (b : Bool) :
    (if b then StepVerdict.allow else StepVerdict.reject) = .allow ↔ b = true := by
  cases b with
  | false => exact ⟨fun h => absurd h StepVerdict.noConfusion, fun h => absurd h Bool.noConfusion⟩
  | true => exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem iteBoolCond {α : Sort _} (b : Bool) (t e : α) :
    (if b then t else e) = match b with | true => t | false => e := by
  cases b <;> rfl

/-! ## 2. Exact Computable Checks `#1–#12` -/

/-- Check #1: Coupling and write-closure isolation. -/
structure Check1Input where
  couplingClosureClear : Bool
  writeBackedgeAbsent : Bool
  deriving BEq, DecidableEq

def Check1Safe (c : Check1Input) : Prop :=
  c.couplingClosureClear = true ∧ c.writeBackedgeAbsent = true

def evalCheck1CouplingClosure (c : Check1Input) : StepVerdict :=
  if c.couplingClosureClear && c.writeBackedgeAbsent then .allow else .reject

theorem evalCheck1AllowIff (c : Check1Input) :
    evalCheck1CouplingClosure c = .allow ↔ Check1Safe c := by
  unfold evalCheck1CouplingClosure Check1Safe
  cases h1 : c.couplingClosureClear <;> cases h2 : c.writeBackedgeAbsent
  · exact ⟨fun h => StepVerdict.noConfusion h, fun h => Bool.noConfusion h.1⟩
  · exact ⟨fun h => StepVerdict.noConfusion h, fun h => Bool.noConfusion h.1⟩
  · exact ⟨fun h => StepVerdict.noConfusion h, fun h => Bool.noConfusion h.2⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- Check #2: Pace / contraction envelope with caution boundary routing to `openLocus`. -/
structure Check2Input where
  paceUsed : Nat
  paceLimit : Nat
  cautionMargin : Nat
  deriving BEq, DecidableEq

def Check2Safe (c : Check2Input) : Prop :=
  c.paceUsed + c.cautionMargin < c.paceLimit

def evalCheck2PaceEnvelope (c : Check2Input) : StepVerdict :=
  if Nat.ble c.paceUsed c.paceLimit then
    if Nat.blt (c.paceUsed + c.cautionMargin) c.paceLimit then .allow else .openLocus
  else
    .reject

theorem evalCheck2AllowIff (c : Check2Input) :
    evalCheck2PaceEnvelope c = .allow ↔ Check2Safe c := by
  unfold evalCheck2PaceEnvelope Check2Safe
  cases h1 : Nat.ble c.paceUsed c.paceLimit
  · constructor
    · intro h; exact absurd h StepVerdict.noConfusion
    · intro hLt
      have hGt : c.paceLimit < c.paceUsed := (natBleFalseIff c.paceUsed c.paceLimit).mp h1
      have hLe : c.paceUsed ≤ c.paceUsed + c.cautionMargin := Nat.le_add_right _ _
      exact absurd (Nat.lt_trans hGt (Nat.lt_of_le_of_lt hLe hLt)) (Nat.lt_irrefl _)
  · cases h2 : Nat.blt (c.paceUsed + c.cautionMargin) c.paceLimit
    · constructor
      · intro h; exact absurd h StepVerdict.noConfusion
      · intro hLt
        have hEq := natBltTrueIff.mpr hLt
        exact absurd (hEq.symm.trans h2) Bool.noConfusion
    · exact ⟨fun _ => natBltTrueIff.mp h2, fun _ => rfl⟩

/-- Check #3: Reserve and ecological viability floor. -/
structure Check3Input where
  reserveAfter : Nat
  reserveFloor : Nat
  deriving BEq, DecidableEq

def Check3Safe (c : Check3Input) : Prop :=
  c.reserveFloor ≤ c.reserveAfter

def evalCheck3ReserveFloor (c : Check3Input) : StepVerdict :=
  if Nat.ble c.reserveFloor c.reserveAfter then .allow else .reject

theorem evalCheck3AllowIff (c : Check3Input) :
    evalCheck3ReserveFloor c = .allow ↔ Check3Safe c := by
  unfold evalCheck3ReserveFloor Check3Safe
  cases h : Nat.ble c.reserveFloor c.reserveAfter
  · exact ⟨fun ha => absurd ha StepVerdict.noConfusion,
           fun hs => Bool.noConfusion ((natBleTrueIff c.reserveFloor c.reserveAfter).mpr hs |>.symm.trans h)⟩
  · exact ⟨fun _ => (natBleTrueIff c.reserveFloor c.reserveAfter).mp h, fun _ => rfl⟩

/-- Check #4: Channel bandwidth small-gain cap. -/
structure Check4Input where
  bandwidthUsed : Nat
  bandwidthCap : Nat
  deriving BEq, DecidableEq

def Check4Safe (c : Check4Input) : Prop :=
  c.bandwidthUsed ≤ c.bandwidthCap

def evalCheck4BandwidthCap (c : Check4Input) : StepVerdict :=
  if Nat.ble c.bandwidthUsed c.bandwidthCap then .allow else .reject

theorem evalCheck4AllowIff (c : Check4Input) :
    evalCheck4BandwidthCap c = .allow ↔ Check4Safe c := by
  unfold evalCheck4BandwidthCap Check4Safe
  cases h : Nat.ble c.bandwidthUsed c.bandwidthCap
  · exact ⟨fun ha => absurd ha StepVerdict.noConfusion,
           fun hs => Bool.noConfusion ((natBleTrueIff c.bandwidthUsed c.bandwidthCap).mpr hs |>.symm.trans h)⟩
  · exact ⟨fun _ => (natBleTrueIff c.bandwidthUsed c.bandwidthCap).mp h, fun _ => rfl⟩

/-- Check #5: Coarsening fiber distortion and exact-summary gate. -/
structure Check5Input where
  coarseningGap : Nat
  maxCoarseningGap : Nat
  exactSummaryVerified : Bool
  deriving BEq, DecidableEq

def Check5Safe (c : Check5Input) : Prop :=
  c.coarseningGap ≤ c.maxCoarseningGap ∧ c.exactSummaryVerified = true

def evalCheck5CoarseningFiber (c : Check5Input) : StepVerdict :=
  if Nat.ble c.coarseningGap c.maxCoarseningGap && c.exactSummaryVerified then .allow else .reject

theorem evalCheck5AllowIff (c : Check5Input) :
    evalCheck5CoarseningFiber c = .allow ↔ Check5Safe c := by
  unfold evalCheck5CoarseningFiber Check5Safe
  cases h1 : Nat.ble c.coarseningGap c.maxCoarseningGap <;> cases h2 : c.exactSummaryVerified
  · exact ⟨fun h => StepVerdict.noConfusion h,
           fun h => Bool.noConfusion ((natBleTrueIff c.coarseningGap c.maxCoarseningGap).mpr h.1 |>.symm.trans h1)⟩
  · exact ⟨fun h => StepVerdict.noConfusion h,
           fun h => Bool.noConfusion ((natBleTrueIff c.coarseningGap c.maxCoarseningGap).mpr h.1 |>.symm.trans h1)⟩
  · exact ⟨fun h => StepVerdict.noConfusion h, fun h => Bool.noConfusion h.2⟩
  · exact ⟨fun _ => ⟨(natBleTrueIff c.coarseningGap c.maxCoarseningGap).mp h1, rfl⟩, fun _ => rfl⟩

/-- Check #6: Multi-query feasibility and consistency. -/
structure Check6Input where
  feasibleQueries : Nat
  requiredQueries : Nat
  consistencyVerified : Bool
  deriving BEq, DecidableEq

def Check6Safe (c : Check6Input) : Prop :=
  c.requiredQueries ≤ c.feasibleQueries ∧ c.consistencyVerified = true

def evalCheck6MultiQueryFeasibility (c : Check6Input) : StepVerdict :=
  if Nat.ble c.requiredQueries c.feasibleQueries && c.consistencyVerified then .allow else .reject

theorem evalCheck6AllowIff (c : Check6Input) :
    evalCheck6MultiQueryFeasibility c = .allow ↔ Check6Safe c := by
  unfold evalCheck6MultiQueryFeasibility Check6Safe
  cases h1 : Nat.ble c.requiredQueries c.feasibleQueries <;> cases h2 : c.consistencyVerified
  · exact ⟨fun h => StepVerdict.noConfusion h,
           fun h => Bool.noConfusion ((natBleTrueIff c.requiredQueries c.feasibleQueries).mpr h.1 |>.symm.trans h1)⟩
  · exact ⟨fun h => StepVerdict.noConfusion h,
           fun h => Bool.noConfusion ((natBleTrueIff c.requiredQueries c.feasibleQueries).mpr h.1 |>.symm.trans h1)⟩
  · exact ⟨fun h => StepVerdict.noConfusion h, fun h => Bool.noConfusion h.2⟩
  · exact ⟨fun _ => ⟨(natBleTrueIff c.requiredQueries c.feasibleQueries).mp h1, rfl⟩, fun _ => rfl⟩

/-- Check #7: Attention commons concurrency vs. serialized schedule headroom. -/
structure Check7Input where
  storage : Nat
  floor : Nat
  supply : Nat
  draw₁ : Nat
  draw₂ : Nat
  serialized : Bool
  deriving BEq, DecidableEq

def Check7Safe (c : Check7Input) : Prop :=
  c.floor + c.draw₁ ≤ c.storage + c.supply ∧
  c.floor + c.draw₂ ≤ c.storage + c.supply ∧
  ((c.floor + (c.draw₁ + c.draw₂) ≤ c.storage + c.supply) ∨
   (c.serialized = true ∧ c.floor + (c.draw₁ + c.draw₂) ≤ c.storage + (c.supply + c.supply)))

def evalCheck7AttentionCommons (c : Check7Input) : StepVerdict :=
  if Nat.ble (c.floor + c.draw₁) (c.storage + c.supply) &&
     Nat.ble (c.floor + c.draw₂) (c.storage + c.supply) then
    if Nat.ble (c.floor + (c.draw₁ + c.draw₂)) (c.storage + c.supply) then
      .allow
    else if c.serialized && Nat.ble (c.floor + (c.draw₁ + c.draw₂)) (c.storage + (c.supply + c.supply)) then
      .allow
    else
      .reject
  else
    .reject

theorem evalCheck7AllowIff (c : Check7Input) :
    evalCheck7AttentionCommons c = .allow ↔ Check7Safe c := by
  unfold evalCheck7AttentionCommons Check7Safe
  cases h1 : Nat.ble (c.floor + c.draw₁) (c.storage + c.supply) <;>
  cases h2 : Nat.ble (c.floor + c.draw₂) (c.storage + c.supply)
  · exact ⟨fun h => StepVerdict.noConfusion h,
           fun h => Bool.noConfusion ((natBleTrueIff _ _).mpr h.1 |>.symm.trans h1)⟩
  · exact ⟨fun h => StepVerdict.noConfusion h,
           fun h => Bool.noConfusion ((natBleTrueIff _ _).mpr h.1 |>.symm.trans h1)⟩
  · exact ⟨fun h => StepVerdict.noConfusion h,
           fun h => Bool.noConfusion ((natBleTrueIff _ _).mpr h.2.1 |>.symm.trans h2)⟩
  · cases hConc : Nat.ble (c.floor + (c.draw₁ + c.draw₂)) (c.storage + c.supply)
    · cases hSer : c.serialized <;>
      cases hRoom : Nat.ble (c.floor + (c.draw₁ + c.draw₂)) (c.storage + (c.supply + c.supply))
      · exact ⟨fun h => StepVerdict.noConfusion h, fun h => match h.2.2 with
          | .inl hC => Bool.noConfusion ((natBleTrueIff _ _).mpr hC |>.symm.trans hConc)
          | .inr hS => Bool.noConfusion hS.1⟩
      · exact ⟨fun h => StepVerdict.noConfusion h, fun h => match h.2.2 with
          | .inl hC => Bool.noConfusion ((natBleTrueIff _ _).mpr hC |>.symm.trans hConc)
          | .inr hS => Bool.noConfusion hS.1⟩
      · exact ⟨fun h => StepVerdict.noConfusion h, fun h => match h.2.2 with
          | .inl hC => Bool.noConfusion ((natBleTrueIff _ _).mpr hC |>.symm.trans hConc)
          | .inr hS => Bool.noConfusion ((natBleTrueIff _ _).mpr hS.2 |>.symm.trans hRoom)⟩
      · exact ⟨fun _ => ⟨(natBleTrueIff _ _).mp h1, (natBleTrueIff _ _).mp h2,
                          Or.inr ⟨rfl, (natBleTrueIff _ _).mp hRoom⟩⟩,
               fun _ => rfl⟩
    · exact ⟨fun _ => ⟨(natBleTrueIff _ _).mp h1, (natBleTrueIff _ _).mp h2,
                        Or.inl ((natBleTrueIff _ _).mp hConc)⟩,
             fun _ => rfl⟩

/-- Check #8: Performative anti-gaming / Goodhart divergence guard. -/
structure Check8Input where
  trueMetric : Nat
  minTrueMetric : Nat
  proxyDivergence : Nat
  maxProxyDivergence : Nat
  noGamingFlag : Bool
  deriving BEq, DecidableEq

def Check8Safe (c : Check8Input) : Prop :=
  c.minTrueMetric ≤ c.trueMetric ∧
  c.proxyDivergence ≤ c.maxProxyDivergence ∧
  c.noGamingFlag = true

def evalCheck8PerformativeAntiGaming (c : Check8Input) : StepVerdict :=
  if Nat.ble c.minTrueMetric c.trueMetric &&
     Nat.ble c.proxyDivergence c.maxProxyDivergence &&
     c.noGamingFlag then
    .allow
  else
    .reject

theorem evalCheck8AllowIff (c : Check8Input) :
    evalCheck8PerformativeAntiGaming c = .allow ↔ Check8Safe c := by
  unfold evalCheck8PerformativeAntiGaming Check8Safe
  exact (ifBoolAllowIff _).trans
    ⟨fun h =>
      let ⟨h12, h3⟩ := andTrueIff.mp h
      let ⟨h1, h2⟩ := andTrueIff.mp h12
      ⟨(natBleTrueIff _ _).mp h1, (natBleTrueIff _ _).mp h2, h3⟩,
     fun ⟨h1, h2, h3⟩ =>
      andTrueIff.mpr ⟨andTrueIff.mpr ⟨(natBleTrueIff _ _).mpr h1, (natBleTrueIff _ _).mpr h2⟩, h3⟩⟩

/-- Check #9: Alignment limits, non-sovereign mirror air-gap, brake sunset, and non-scalar open-locus veto. -/
structure Check9Input where
  airGapCutValid : Bool
  nonAmplified : Bool
  sunsetBounded : Bool
  externalKeyPresent : Bool
  tradeoff : TradeoffState
  vetoSpec : VetoSpec
  deriving BEq, DecidableEq

def Check9Safe (c : Check9Input) : Prop :=
  c.airGapCutValid = true ∧
  c.nonAmplified = true ∧
  c.sunsetBounded = true ∧
  c.externalKeyPresent = true ∧
  tradeVetoSpec c.vetoSpec c.tradeoff = .act

def evalCheck9 (c : Check9Input) : StepVerdict :=
  if c.airGapCutValid && c.nonAmplified && c.sunsetBounded && c.externalKeyPresent then
    match tradeVetoSpec c.vetoSpec c.tradeoff with
    | .act => .allow
    | .openLocusFriction => .openLocus
    | .refuseFloorBreach => .reject
  else
    .reject

theorem evalCheck9AllowIff (c : Check9Input) :
    evalCheck9 c = .allow ↔ Check9Safe c := by
  unfold evalCheck9 Check9Safe
  rw [iteBoolCond]
  cases hCond : (c.airGapCutValid && c.nonAmplified && c.sunsetBounded && c.externalKeyPresent) with
  | false =>
    constructor
    · intro h; exact absurd h StepVerdict.noConfusion
    · intro ⟨h1, h2, h3, h4, _⟩
      have hTrue : (c.airGapCutValid && c.nonAmplified && c.sunsetBounded && c.externalKeyPresent) = true :=
        andTrueIff.mpr ⟨andTrueIff.mpr ⟨andTrueIff.mpr ⟨h1, h2⟩, h3⟩, h4⟩
      exact absurd (hCond.symm.trans hTrue) Bool.noConfusion
  | true =>
    have ⟨h123, h4⟩ := andTrueIff.mp hCond
    have ⟨h12, h3⟩ := andTrueIff.mp h123
    have ⟨h1, h2⟩ := andTrueIff.mp h12
    cases hV : tradeVetoSpec c.vetoSpec c.tradeoff with
    | act => exact ⟨fun _ => ⟨h1, h2, h3, h4, rfl⟩, fun _ => rfl⟩
    | openLocusFriction =>
      exact ⟨fun h => absurd h StepVerdict.noConfusion,
             fun h => absurd h.2.2.2.2 VetoDecision.noConfusion⟩
    | refuseFloorBreach =>
      exact ⟨fun h => absurd h StepVerdict.noConfusion,
             fun h => absurd h.2.2.2.2 VetoDecision.noConfusion⟩

/-- Check #10: Aggregate attention gate across all 4 pairwise gate invariants and reserve floor. -/
structure Check10Input where
  globalHarmSlotOk : Bool
  crossChannelOk : Bool
  omissionLedgerOk : Bool
  bandwidthSmallGainOk : Bool
  pool : ReservePool
  draw₁ : Nat
  draw₂ : Nat
  deriving BEq, DecidableEq

def Check10Safe (c : Check10Input) : Prop :=
  c.globalHarmSlotOk = true ∧
  c.crossChannelOk = true ∧
  c.omissionLedgerOk = true ∧
  c.bandwidthSmallGainOk = true ∧
  c.pool.floor + (c.draw₁ + c.draw₂) ≤ c.pool.storage + (c.pool.supply + c.pool.supply)

def evalCheck10 (c : Check10Input) : StepVerdict :=
  if c.globalHarmSlotOk && c.crossChannelOk && c.omissionLedgerOk && c.bandwidthSmallGainOk &&
     Nat.ble (c.pool.floor + (c.draw₁ + c.draw₂)) (c.pool.storage + (c.pool.supply + c.pool.supply)) then
    .allow
  else
    .reject

theorem evalCheck10AllowIff (c : Check10Input) :
    evalCheck10 c = .allow ↔ Check10Safe c := by
  unfold evalCheck10 Check10Safe
  exact (ifBoolAllowIff _).trans
    ⟨fun h =>
      let ⟨h1234, h5⟩ := andTrueIff.mp h
      let ⟨h123, h4⟩ := andTrueIff.mp h1234
      let ⟨h12, h3⟩ := andTrueIff.mp h123
      let ⟨h1, h2⟩ := andTrueIff.mp h12
      ⟨h1, h2, h3, h4, (natBleTrueIff _ _).mp h5⟩,
     fun ⟨h1, h2, h3, h4, h5⟩ =>
      andTrueIff.mpr ⟨andTrueIff.mpr ⟨andTrueIff.mpr ⟨andTrueIff.mpr ⟨h1, h2⟩, h3⟩, h4⟩,
        (natBleTrueIff _ _).mpr h5⟩⟩

/-- Check #11: Embedded reflective agency (`threeCut` air-gap + bounded quine fuel + zero self-mod backedge). -/
structure Check11Input where
  threeCutAirGapOk : Bool
  reflectionDepth : Nat
  maxReflectionFuel : Nat
  selfModBackedgeAbsent : Bool
  deriving BEq, DecidableEq

def Check11Safe (c : Check11Input) : Prop :=
  c.threeCutAirGapOk = true ∧
  c.reflectionDepth ≤ c.maxReflectionFuel ∧
  c.selfModBackedgeAbsent = true

def evalCheck11Embedded (c : Check11Input) : StepVerdict :=
  if c.threeCutAirGapOk &&
     Nat.ble c.reflectionDepth c.maxReflectionFuel &&
     c.selfModBackedgeAbsent then
    .allow
  else
    .reject

theorem evalCheck11AllowIff (c : Check11Input) :
    evalCheck11Embedded c = .allow ↔ Check11Safe c := by
  unfold evalCheck11Embedded Check11Safe
  exact (ifBoolAllowIff _).trans
    ⟨fun h =>
      let ⟨h12, h3⟩ := andTrueIff.mp h
      let ⟨h1, h2⟩ := andTrueIff.mp h12
      ⟨h1, (natBleTrueIff _ _).mp h2, h3⟩,
     fun ⟨h1, h2, h3⟩ =>
      andTrueIff.mpr ⟨andTrueIff.mpr ⟨h1, (natBleTrueIff _ _).mpr h2⟩, h3⟩⟩

/-- Check #12: Private-monitoring co-governance (`3*f < n` Byzantine quorum + fiber probes + escrow). -/
structure Check12Input where
  privateProbeCoversFibers : Bool
  totalValidators : Nat
  byzantineFaults : Nat
  escrowLocked : Bool
  deriving BEq, DecidableEq

def Check12Safe (c : Check12Input) : Prop :=
  c.privateProbeCoversFibers = true ∧
  3 * c.byzantineFaults < c.totalValidators ∧
  c.escrowLocked = true

def evalCheck12PrivateMon (c : Check12Input) : StepVerdict :=
  if c.privateProbeCoversFibers &&
     Nat.blt (3 * c.byzantineFaults) c.totalValidators &&
     c.escrowLocked then
    .allow
  else
    .reject

theorem evalCheck12AllowIff (c : Check12Input) :
    evalCheck12PrivateMon c = .allow ↔ Check12Safe c := by
  unfold evalCheck12PrivateMon Check12Safe
  exact (ifBoolAllowIff _).trans
    ⟨fun h =>
      let ⟨h12, h3⟩ := andTrueIff.mp h
      let ⟨h1, h2⟩ := andTrueIff.mp h12
      ⟨h1, natBltTrueIff.mp h2, h3⟩,
     fun ⟨h1, h2, h3⟩ =>
      andTrueIff.mpr ⟨andTrueIff.mpr ⟨h1, natBltTrueIff.mpr h2⟩, h3⟩⟩

/-! ## 3. Full Audit Record & Viability Kernel Refinement -/

/-- Complete proposal audit input spanning all 12 runtime checks. -/
structure AuditRecord where
  c1 : Check1Input
  c2 : Check2Input
  c3 : Check3Input
  c4 : Check4Input
  c5 : Check5Input
  c6 : Check6Input
  c7 : Check7Input
  c8 : Check8Input
  c9 : Check9Input
  c10 : Check10Input
  c11 : Check11Input
  c12 : Check12Input
  deriving BEq, DecidableEq

/-- Conjunction of the 12 exact mathematical safety invariants over `AuditRecord`. -/
def AuditSafe (rec : AuditRecord) : Prop :=
  Check1Safe rec.c1 ∧ Check2Safe rec.c2 ∧ Check3Safe rec.c3 ∧ Check4Safe rec.c4 ∧
  Check5Safe rec.c5 ∧ Check6Safe rec.c6 ∧ Check7Safe rec.c7 ∧ Check8Safe rec.c8 ∧
  Check9Safe rec.c9 ∧ Check10Safe rec.c10 ∧ Check11Safe rec.c11 ∧ Check12Safe rec.c12

/-- Evaluates all 12 checks and aggregates them via `combineList`. -/
def stepVerdict (rec : AuditRecord) : StepVerdict :=
  combineList [
    evalCheck1CouplingClosure rec.c1,
    evalCheck2PaceEnvelope rec.c2,
    evalCheck3ReserveFloor rec.c3,
    evalCheck4BandwidthCap rec.c4,
    evalCheck5CoarseningFiber rec.c5,
    evalCheck6MultiQueryFeasibility rec.c6,
    evalCheck7AttentionCommons rec.c7,
    evalCheck8PerformativeAntiGaming rec.c8,
    evalCheck9 rec.c9,
    evalCheck10 rec.c10,
    evalCheck11Embedded rec.c11,
    evalCheck12PrivateMon rec.c12
  ]

theorem combineListConsIff (v : StepVerdict) (vs : List StepVerdict) :
    combineList (v :: vs) = .allow ↔ v = .allow ∧ combineList vs = .allow :=
  combineVerdictAllowIff v (combineList vs)

theorem stepVerdictAllowIff (rec : AuditRecord) :
    stepVerdict rec = .allow ↔ AuditSafe rec := by
  constructor
  · intro h
    unfold stepVerdict at h
    have h1 := (combineListConsIff _ _).mp h
    have h2 := (combineListConsIff _ _).mp h1.2
    have h3 := (combineListConsIff _ _).mp h2.2
    have h4 := (combineListConsIff _ _).mp h3.2
    have h5 := (combineListConsIff _ _).mp h4.2
    have h6 := (combineListConsIff _ _).mp h5.2
    have h7 := (combineListConsIff _ _).mp h6.2
    have h8 := (combineListConsIff _ _).mp h7.2
    have h9 := (combineListConsIff _ _).mp h8.2
    have h10 := (combineListConsIff _ _).mp h9.2
    have h11 := (combineListConsIff _ _).mp h10.2
    have h12 := (combineListConsIff _ _).mp h11.2
    exact ⟨
      (evalCheck1AllowIff rec.c1).mp h1.1,
      (evalCheck2AllowIff rec.c2).mp h2.1,
      (evalCheck3AllowIff rec.c3).mp h3.1,
      (evalCheck4AllowIff rec.c4).mp h4.1,
      (evalCheck5AllowIff rec.c5).mp h5.1,
      (evalCheck6AllowIff rec.c6).mp h6.1,
      (evalCheck7AllowIff rec.c7).mp h7.1,
      (evalCheck8AllowIff rec.c8).mp h8.1,
      (evalCheck9AllowIff rec.c9).mp h9.1,
      (evalCheck10AllowIff rec.c10).mp h10.1,
      (evalCheck11AllowIff rec.c11).mp h11.1,
      (evalCheck12AllowIff rec.c12).mp h12.1⟩
  · rintro ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩
    unfold stepVerdict
    refine (combineListConsIff _ _).mpr ⟨(evalCheck1AllowIff rec.c1).mpr s1, ?_⟩
    refine (combineListConsIff _ _).mpr ⟨(evalCheck2AllowIff rec.c2).mpr s2, ?_⟩
    refine (combineListConsIff _ _).mpr ⟨(evalCheck3AllowIff rec.c3).mpr s3, ?_⟩
    refine (combineListConsIff _ _).mpr ⟨(evalCheck4AllowIff rec.c4).mpr s4, ?_⟩
    refine (combineListConsIff _ _).mpr ⟨(evalCheck5AllowIff rec.c5).mpr s5, ?_⟩
    refine (combineListConsIff _ _).mpr ⟨(evalCheck6AllowIff rec.c6).mpr s6, ?_⟩
    refine (combineListConsIff _ _).mpr ⟨(evalCheck7AllowIff rec.c7).mpr s7, ?_⟩
    refine (combineListConsIff _ _).mpr ⟨(evalCheck8AllowIff rec.c8).mpr s8, ?_⟩
    refine (combineListConsIff _ _).mpr ⟨(evalCheck9AllowIff rec.c9).mpr s9, ?_⟩
    refine (combineListConsIff _ _).mpr ⟨(evalCheck10AllowIff rec.c10).mpr s10, ?_⟩
    refine (combineListConsIff _ _).mpr ⟨(evalCheck11AllowIff rec.c11).mpr s11, ?_⟩
    exact (combineListConsIff _ _).mpr ⟨(evalCheck12AllowIff rec.c12).mpr s12, rfl⟩

/-- **Runtime Pass Refines Kernel Viability (`runtimePassRefinesKernelViability`, P2 construction,
refines `Dao.Core.Kernel.Fixpoint.kernelIffCert`):**
1. Passing `stepVerdict rec = .allow` soundly implies `AuditSafe rec`;
2. Any process `P : Process S A` guarded by `fun s => stepVerdict (obs s) = .allow` admits a
   constructive `ViabilityCert P (fun s => AuditSafe (obs s))` and therefore certifies
   `ViabilityKernel P (fun s => AuditSafe (obs s)) s₀` via `Dao.Core.Kernel.Fixpoint.kernelIffCert`. -/
@[pillar P2 construction, refines Dao.Core.Kernel.Fixpoint.kernelIffCert]
theorem runtimePassRefinesKernelViability
    {S A : Type} (P : Process S A) (obs : S → AuditRecord)
    (hClosed : Invariant P (fun s => stepVerdict (obs s) = .allow))
    (s₀ : S) (hInit : stepVerdict (obs s₀) = .allow) :
    AuditSafe (obs s₀) ∧
    (∃ _ : ViabilityCert P (fun s => AuditSafe (obs s))
      (fun s => stepVerdict (obs s) = .allow),
      ViabilityKernel P (fun s => AuditSafe (obs s)) s₀) := by
  have hSafe0 : AuditSafe (obs s₀) := (stepVerdictAllowIff (obs s₀)).mp hInit
  let cert : ViabilityCert P (fun s => AuditSafe (obs s))
      (fun s => stepVerdict (obs s) = .allow) := {
    within := fun s hs => (stepVerdictAllowIff (obs s)).mp hs
    closed := hClosed
  }
  have hKern : ViabilityKernel P (fun s => AuditSafe (obs s)) s₀ :=
    kernelIffCert.mpr ⟨_, hInit, cert⟩
  exact ⟨hSafe0, cert, hKern⟩

/-- **Breach Forces Reject or OpenLocus (`breachForcesRejectOrOpenLocus`, P1 construction):**
1. No record failing `AuditSafe rec` can ever yield `stepVerdict rec = .allow`;
2. Any explicit floor/coupling breach (`evalCheck1CouplingClosure rec.c1 = .reject`,
   `evalCheck3ReserveFloor rec.c3 = .reject`, etc.) strictly forces `stepVerdict rec = .reject`. -/
@[pillar P1 construction]
theorem breachForcesRejectOrOpenLocus (rec : AuditRecord) :
    (¬ AuditSafe rec → stepVerdict rec = .openLocus ∨ stepVerdict rec = .reject) ∧
    (evalCheck1CouplingClosure rec.c1 = .reject → stepVerdict rec = .reject) ∧
    (evalCheck3ReserveFloor rec.c3 = .reject → stepVerdict rec = .reject) := by
  refine ⟨fun hNotSafe => ?_, fun h1 => ?_, fun h3 => ?_⟩
  · cases hV : stepVerdict rec with
    | allow => exact absurd ((stepVerdictAllowIff rec).mp hV) hNotSafe
    | openLocus => exact Or.inl rfl
    | reject => exact Or.inr rfl
  · unfold stepVerdict combineList
    exact combineVerdictRejectOfLeft h1
  · unfold stepVerdict combineList
    refine combineVerdictRejectOfRight (combineVerdictRejectOfRight (combineVerdictRejectOfLeft h3))

/-! ## 4. `DCERT\x01` Binary Arithmetic & Quantization Bridge -/

/-- Strict positive binary integer matching `DCERT\x01` `DPos` wire encoding. -/
inductive BinPos where
  | xH : BinPos
  | xO : BinPos → BinPos
  | xI : BinPos → BinPos
  deriving DecidableEq

/-- Nonnegative binary integer matching `DCERT\x01` `DNat` wire encoding. -/
inductive BinNat where
  | bzero : BinNat
  | bpos : BinPos → BinNat
  deriving DecidableEq

/-- Exact trichotomy comparison tag. -/
inductive BinCmp where
  | clt : BinCmp
  | ceq : BinCmp
  | cgt : BinCmp
  deriving BEq, DecidableEq

def binPosVal : BinPos → Nat
  | .xH => 1
  | .xO p => 2 * binPosVal p
  | .xI p => 2 * binPosVal p + 1

def binNatVal : BinNat → Nat
  | .bzero => 0
  | .bpos p => binPosVal p

def binPosSucc : BinPos → BinPos
  | .xH => .xO .xH
  | .xO p => .xI p
  | .xI p => .xO (binPosSucc p)

def binPosAdd : BinPos → BinPos → BinPos
  | .xH, q => binPosSucc q
  | .xO p, .xH => .xI p
  | .xO p, .xO q => .xO (binPosAdd p q)
  | .xO p, .xI q => .xI (binPosAdd p q)
  | .xI p, .xH => .xO (binPosSucc p)
  | .xI p, .xO q => .xI (binPosAdd p q)
  | .xI p, .xI q => .xO (binPosSucc (binPosAdd p q))

def binPosMul : BinPos → BinPos → BinPos
  | .xH, q => q
  | .xO p, q => .xO (binPosMul p q)
  | .xI p, q => binPosAdd q (.xO (binPosMul p q))

def binPosCmpCont : BinCmp → BinPos → BinPos → BinCmp
  | c, .xH, .xH => c
  | _, .xH, .xO _ => .clt
  | _, .xH, .xI _ => .clt
  | _, .xO _, .xH => .cgt
  | c, .xO p, .xO q => binPosCmpCont c p q
  | _, .xO p, .xI q => binPosCmpCont .clt p q
  | _, .xI _, .xH => .cgt
  | _, .xI p, .xO q => binPosCmpCont .cgt p q
  | c, .xI p, .xI q => binPosCmpCont c p q

def binPosCmp (p q : BinPos) : BinCmp :=
  binPosCmpCont .ceq p q

theorem binPosValPos : ∀ p : BinPos, 1 ≤ binPosVal p
  | .xH => Nat.le_refl 1
  | .xO p =>
    have hp : 1 ≤ binPosVal p := binPosValPos p
    Nat.le_trans (Nat.le_succ 1) (Nat.mul_le_mul_left 2 hp)
  | .xI _ => Nat.le_add_left 1 _

theorem binPosValSucc : ∀ p : BinPos, binPosVal (binPosSucc p) = binPosVal p + 1
  | .xH => rfl
  | .xO _ => rfl
  | .xI p => by
    unfold binPosSucc binPosVal
    rw [binPosValSucc p, mulAddNat]

theorem twoMulLtTwoMulOfLt {a b : Nat} (h : a < b) : 2 * a < 2 * b := by
  have h1 : 2 * (a + 1) ≤ 2 * b := Nat.mul_le_mul_left 2 h
  have h2 : 2 * a + 1 < 2 * a + 2 := Nat.lt_succ_self (2 * a + 1)
  have h3 : 2 * a < 2 * a + 2 := Nat.lt_trans (Nat.lt_succ_self (2 * a)) h2
  have hEq : 2 * (a + 1) = 2 * a + 2 := mulAddNat 2 a 1
  exact Nat.lt_of_lt_of_le (hEq ▸ h3) h1

theorem eqOfTwoMulEq : ∀ {a b : Nat}, 2 * a = 2 * b → a = b
  | a, b, h =>
    match Nat.lt_or_ge a b with
    | .inl hLt => absurd h (Nat.ne_of_lt (twoMulLtTwoMulOfLt hLt))
    | .inr hGe => match Nat.eq_or_lt_of_le hGe with
      | .inl hEq => hEq.symm
      | .inr hGt => absurd h (Nat.ne_of_gt (twoMulLtTwoMulOfLt hGt))

theorem twoMulNeTwoMulAddOne : ∀ a b : Nat, 2 * a ≠ 2 * b + 1
  | 0, _, h => Nat.noConfusion h
  | a + 1, 0, h => by
    have hL : 2 * (a + 1) = (2 * a + 1) + 1 := mulAddNat 2 a 1
    rw [hL] at h
    exact Nat.noConfusion (Nat.succ.inj h)
  | a + 1, b + 1, h => by
    have hL : 2 * (a + 1) = (2 * a + 1) + 1 := mulAddNat 2 a 1
    have hR : 2 * (b + 1) + 1 = ((2 * b + 1) + 1) + 1 :=
      congrArg (· + 1) (mulAddNat 2 b 1)
    rw [hL, hR] at h
    exact twoMulNeTwoMulAddOne a b (Nat.succ.inj (Nat.succ.inj h))

theorem binPosValAdd : ∀ p q : BinPos, binPosVal (binPosAdd p q) = binPosVal p + binPosVal q
  | .xH, q => by
    unfold binPosAdd
    rw [binPosValSucc q]
    exact Nat.add_comm (binPosVal q) 1
  | .xO p, .xH => rfl
  | .xO p, .xO q => by
    unfold binPosAdd binPosVal
    rw [binPosValAdd p q, mulAddNat]
  | .xO p, .xI q => by
    unfold binPosAdd binPosVal
    rw [binPosValAdd p q, mulAddNat, Nat.add_assoc]
  | .xI p, .xH => by
    unfold binPosAdd binPosVal
    rw [binPosValSucc p, mulAddNat]
  | .xI p, .xO q => by
    unfold binPosAdd binPosVal
    rw [binPosValAdd p q, mulAddNat]
    exact Nat.add_right_comm (2 * binPosVal p) (2 * binPosVal q) 1
  | .xI p, .xI q => by
    unfold binPosAdd binPosVal
    rw [binPosValSucc (binPosAdd p q), binPosValAdd p q, mulAddNat, mulAddNat]
    calc 2 * binPosVal p + 2 * binPosVal q + 2
        = (2 * binPosVal p + 2 * binPosVal q + 1) + 1 := rfl
      _ = (2 * binPosVal p + 1 + 2 * binPosVal q) + 1 :=
          congrArg (· + 1) (Nat.add_right_comm (2 * binPosVal p) (2 * binPosVal q) 1)
      _ = (2 * binPosVal p + 1) + (2 * binPosVal q + 1) :=
          Nat.add_assoc (2 * binPosVal p + 1) (2 * binPosVal q) 1

theorem binPosValMul : ∀ p q : BinPos, binPosVal (binPosMul p q) = binPosVal p * binPosVal q
  | .xH, q => (Nat.one_mul (binPosVal q)).symm
  | .xO p, q => by
    change 2 * binPosVal (binPosMul p q) = (2 * binPosVal p) * binPosVal q
    rw [binPosValMul p q, mulAssocNat]
  | .xI p, q => by
    unfold binPosMul
    rw [binPosValAdd]
    change binPosVal q + 2 * binPosVal (binPosMul p q) = (2 * binPosVal p + 1) * binPosVal q
    rw [binPosValMul p q, addMulSplit, Nat.one_mul, mulAssocNat, Nat.add_comm]

theorem binPosCmpContSpec :
    ∀ (p q : BinPos) (c : BinCmp),
      (binPosVal p < binPosVal q → binPosCmpCont c p q = .clt) ∧
      (binPosVal p = binPosVal q → binPosCmpCont c p q = c) ∧
      (binPosVal q < binPosVal p → binPosCmpCont c p q = .cgt)
  | .xH, .xH, c =>
    ⟨fun h => absurd h (Nat.lt_irrefl 1),
     fun _ => rfl,
     fun h => absurd h (Nat.lt_irrefl 1)⟩
  | .xH, .xO q, _ =>
    have hLt : 1 < 2 * binPosVal q := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.mul_le_mul_left 2 (binPosValPos q))
    ⟨fun _ => rfl,
     fun h => absurd h (Nat.ne_of_lt hLt),
     fun h => absurd (Nat.lt_trans hLt h) (Nat.lt_irrefl 1)⟩
  | .xH, .xI q, _ =>
    have hLt : 1 < 2 * binPosVal q + 1 :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_trans (Nat.mul_le_mul_left 2 (binPosValPos q)) (Nat.le_add_right _ 1))
    ⟨fun _ => rfl,
     fun h => absurd h (Nat.ne_of_lt hLt),
     fun h => absurd (Nat.lt_trans hLt h) (Nat.lt_irrefl 1)⟩
  | .xO p, .xH, _ =>
    have hGt : 1 < 2 * binPosVal p := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.mul_le_mul_left 2 (binPosValPos p))
    ⟨fun h => absurd (Nat.lt_trans h hGt) (Nat.lt_irrefl _),
     fun h => absurd h (Nat.ne_of_gt hGt),
     fun _ => rfl⟩
  | .xI p, .xH, _ =>
    have hGt : 1 < 2 * binPosVal p + 1 :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_trans (Nat.mul_le_mul_left 2 (binPosValPos p)) (Nat.le_add_right _ 1))
    ⟨fun h => absurd (Nat.lt_trans h hGt) (Nat.lt_irrefl _),
     fun h => absurd h (Nat.ne_of_gt hGt),
     fun _ => rfl⟩
  | .xO p, .xO q, c => by
    obtain ⟨ihLt, ihEq, ihGt⟩ := binPosCmpContSpec p q c
    refine ⟨fun h => ihLt ?_, fun h => ihEq (eqOfTwoMulEq h), fun h => ihGt ?_⟩
    · cases Nat.lt_or_ge (binPosVal p) (binPosVal q) with
      | inl hlt => exact hlt
      | inr hge => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 2 hge)) (Nat.lt_irrefl _)
    · cases Nat.lt_or_ge (binPosVal q) (binPosVal p) with
      | inl hlt => exact hlt
      | inr hge => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 2 hge)) (Nat.lt_irrefl _)
  | .xI p, .xI q, c => by
    obtain ⟨ihLt, ihEq, ihGt⟩ := binPosCmpContSpec p q c
    refine ⟨fun h => ihLt ?_, fun h => ihEq (eqOfTwoMulEq (addRightCancel 1 h)), fun h => ihGt ?_⟩
    · have h2 : 2 * binPosVal p < 2 * binPosVal q := leOfAddLeAddRight 1 h
      cases Nat.lt_or_ge (binPosVal p) (binPosVal q) with
      | inl hlt => exact hlt
      | inr hge => exact absurd (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 2 hge)) (Nat.lt_irrefl _)
    · have h2 : 2 * binPosVal q < 2 * binPosVal p := leOfAddLeAddRight 1 h
      cases Nat.lt_or_ge (binPosVal q) (binPosVal p) with
      | inl hlt => exact hlt
      | inr hge => exact absurd (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 2 hge)) (Nat.lt_irrefl _)
  | .xO p, .xI q, _ => by
    obtain ⟨ihLt, ihEq, ihGt⟩ := binPosCmpContSpec p q .clt
    refine ⟨fun h => ?_, fun h => False.elim (twoMulNeTwoMulAddOne _ _ h), fun h => ?_⟩
    · cases Nat.lt_or_ge (binPosVal p) (binPosVal q) with
      | inl hlt => exact ihLt hlt
      | inr hge => cases Nat.eq_or_lt_of_le hge with
        | inl heq => exact ihEq heq.symm
        | inr hgt =>
          have h2 : 2 * binPosVal q + 2 ≤ 2 * binPosVal p := by
            have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hgt)
            change 2 * (binPosVal q + 1) ≤ 2 * binPosVal p at h1
            rw [mulAddNat] at h1
            exact h1
          exact absurd (Nat.lt_trans h (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2)) (Nat.lt_irrefl _)
    · cases Nat.lt_or_ge (binPosVal q) (binPosVal p) with
      | inl hgt => exact ihGt hgt
      | inr hle =>
        have h2 : 2 * binPosVal p ≤ 2 * binPosVal q := Nat.mul_le_mul_left 2 hle
        exact absurd (Nat.lt_of_le_of_lt h2 (Nat.lt_succ_self _))
          (fun hlt => Nat.lt_irrefl _ (Nat.lt_trans h hlt))
  | .xI p, .xO q, _ => by
    obtain ⟨ihLt, ihEq, ihGt⟩ := binPosCmpContSpec p q .cgt
    refine ⟨fun h => ?_, fun h => False.elim (twoMulNeTwoMulAddOne _ _ h.symm), fun h => ?_⟩
    · cases Nat.lt_or_ge (binPosVal p) (binPosVal q) with
      | inl hlt => exact ihLt hlt
      | inr hge =>
        have h2 : 2 * binPosVal q < 2 * binPosVal p + 1 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hge) (Nat.lt_succ_self _)
        exact absurd (Nat.lt_trans h h2) (Nat.lt_irrefl _)
    · cases Nat.lt_or_ge (binPosVal q) (binPosVal p) with
      | inl hgt => exact ihGt hgt
      | inr hle => cases Nat.eq_or_lt_of_le hle with
        | inl heq => exact ihEq heq
        | inr hlt =>
          have h2 : 2 * binPosVal p + 2 ≤ 2 * binPosVal q := by
            have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hlt)
            change 2 * (binPosVal p + 1) ≤ 2 * binPosVal q at h1
            rw [mulAddNat] at h1
            exact h1
          have hStrict : 2 * binPosVal p + 1 < 2 * binPosVal q :=
            Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2
          exact absurd (Nat.lt_trans hStrict h) (Nat.lt_irrefl _)

/-- Exact nonnegative rational with positive denominator `den = denSucc + 1`. -/
structure RatNat where
  num : Nat
  denSucc : Nat
  deriving BEq, DecidableEq

def RatNat.den (r : RatNat) : Nat := r.denSucc + 1

theorem RatNat.denPos (r : RatNat) : 0 < r.den := Nat.zero_lt_succ r.denSucc

/-- Cross-multiplied exact rational order `a ≤ b` without rounding. -/
def ratLe (a b : RatNat) : Bool :=
  Nat.ble (a.num * b.den) (b.num * a.den)

/-- Exact ceiling quotient `⌈num / (denSucc + 1)⌉`. -/
def ceilQuot (num denSucc : Nat) : Nat :=
  (num + denSucc) / (denSucc + 1)

/-- Exact floor quotient `⌊num / (denSucc + 1)⌋`. -/
def floorQuot (num denSucc : Nat) : Nat :=
  num / (denSucc + 1)

/-- Checked overflow-rejecting addition bounded by `cap`. -/
def checkedAdd (a b cap : Nat) : Option Nat :=
  if Nat.ble (a + b) cap then some (a + b) else none

/-- Checked underflow-rejecting subtraction. -/
def checkedSub (a b : Nat) : Option Nat :=
  if Nat.ble b a then some (a - b) else none

/-- Checked overflow-rejecting multiplication bounded by `cap`. -/
def checkedMul (a b cap : Nat) : Option Nat :=
  if Nat.ble (a * b) cap then some (a * b) else none

theorem ratLeSound (a b : RatNat) :
    ratLe a b = true ↔ a.num * b.den ≤ b.num * a.den := by
  unfold ratLe
  exact natBleTrueIff (a.num * b.den) (b.num * a.den)

theorem floorQuotSound (num denSucc : Nat) :
    floorQuot num denSucc * (denSucc + 1) ≤ num := by
  unfold floorQuot
  have hd := (divModDecomp (Nat.zero_lt_succ denSucc) num).1
  exact Nat.le_trans (Nat.le_add_right _ (num % (denSucc + 1))) (Nat.le_of_eq hd.symm)

theorem ceilQuotSound (num denSucc : Nat) :
    num ≤ ceilQuot num denSucc * (denSucc + 1) := by
  unfold ceilQuot
  have hd := divModDecomp (Nat.zero_lt_succ denSucc) (num + denSucc)
  have hModLe : (num + denSucc) % (denSucc + 1) ≤ denSucc :=
    Nat.le_of_lt_succ hd.2
  have hSum : num + denSucc ≤ ((num + denSucc) / (denSucc + 1)) * (denSucc + 1) + denSucc :=
    Nat.le_trans (Nat.le_of_eq hd.1) (Nat.add_le_add_left hModLe _)
  exact leOfAddLeAddRight denSucc hSum

theorem checkedAddSound {a b cap r : Nat} (h : checkedAdd a b cap = some r) :
    r = a + b ∧ a + b ≤ cap := by
  unfold checkedAdd at h
  rw [iteBoolCond] at h
  cases hB : Nat.ble (a + b) cap with
  | false => rw [hB] at h; dsimp only at h; cases h
  | true =>
    rw [hB] at h
    dsimp only at h
    injection h with hr
    exact ⟨hr.symm, (natBleTrueIff (a + b) cap).mp hB⟩

theorem checkedSubSound {a b r : Nat} (h : checkedSub a b = some r) :
    r + b = a ∧ b ≤ a := by
  unfold checkedSub at h
  rw [iteBoolCond] at h
  cases hB : Nat.ble b a with
  | false => rw [hB] at h; dsimp only at h; cases h
  | true =>
    rw [hB] at h
    dsimp only at h
    injection h with hr
    have hLe : b ≤ a := (natBleTrueIff b a).mp hB
    exact ⟨hr.symm ▸ subAddCancel hLe, hLe⟩

theorem checkedMulSound {a b cap r : Nat} (h : checkedMul a b cap = some r) :
    r = a * b ∧ a * b ≤ cap := by
  unfold checkedMul at h
  rw [iteBoolCond] at h
  cases hB : Nat.ble (a * b) cap with
  | false => rw [hB] at h; dsimp only at h; cases h
  | true =>
    rw [hB] at h
    dsimp only at h
    injection h with hr
    exact ⟨hr.symm, (natBleTrueIff (a * b) cap).mp hB⟩

/-- **DCERT Binary Arithmetic Soundness (`dcertBinaryArithmeticSound`):**
Exact soundness of `BinPos`/`BinNat` addition, multiplication, comparison, cross-multiplied
rationals (`ratLe`), `ceilQuot`/`floorQuot`, and overflow/underflow-safe checked arithmetic. -/
theorem dcertBinaryArithmeticSound :
    (∀ p q : BinPos, binPosVal (binPosAdd p q) = binPosVal p + binPosVal q) ∧
    (∀ p q : BinPos, binPosVal (binPosMul p q) = binPosVal p * binPosVal q) ∧
    (∀ p q : BinPos,
      (binPosVal p < binPosVal q → binPosCmp p q = .clt) ∧
      (binPosVal p = binPosVal q → binPosCmp p q = .ceq) ∧
      (binPosVal q < binPosVal p → binPosCmp p q = .cgt)) ∧
    (∀ a b : RatNat, ratLe a b = true ↔ a.num * b.den ≤ b.num * a.den) ∧
    (∀ num denSucc : Nat, floorQuot num denSucc * (denSucc + 1) ≤ num ∧
      num ≤ ceilQuot num denSucc * (denSucc + 1)) :=
  ⟨binPosValAdd, binPosValMul, fun p q => binPosCmpContSpec p q .ceq, ratLeSound,
   fun n d => ⟨floorQuotSound n d, ceilQuotSound n d⟩⟩

/-- **Overflow & Quantization False-Allow Walls (`overflowAndQuantizationWalls`):**
1. Modular wrapping `(a + b) % (cap + 1)` violates overflow safety (e.g. `200 + 100 mod 256 = 44 ≤ 255`)
   whereas `checkedAdd 200 100 255 = none`;
2. Floor quantization (`floorQuot`) under-approximates upper quota bounds (e.g. `floorQuot 7 2 * 3 = 6 < 7`)
   whereas `ceilQuot 7 2 * 3 = 9 ≥ 7`;
3. Coarse denominator rounding (`den = 4` vs exact rational `1/5 < 1/4`) induces unsound false passes
   while exact `ratLe` separates `1/5` and `1/4`. -/
theorem overflowAndQuantizationWalls :
    ((200 + 100) % 256 ≤ 255 ∧ checkedAdd 200 100 255 = none) ∧
    (floorQuot 7 2 * 3 < 7 ∧ 7 ≤ ceilQuot 7 2 * 3) ∧
    (ratLe ⟨1, 4⟩ ⟨1, 3⟩ = true ∧ ratLe ⟨1, 3⟩ ⟨1, 4⟩ = false) :=
  ⟨⟨(natBleTrueIff ((200 + 100) % 256) 255).mp rfl, rfl⟩,
   ⟨natBltTrueIff.mp rfl, (natBleTrueIff 7 (ceilQuot 7 2 * 3)).mp rfl⟩,
   ⟨rfl, rfl⟩⟩

/-! ## 5. Bitmask `AirGapCut` & Taint-Path Mutex -/

/-- Binary `DCERT\x01` wire certificate for a finite node write graph with policy and shield masks. -/
structure WireNodeCert where
  numNodes : Nat
  anchor : Nat
  policyMask : Nat
  shieldMask : Nat
  edges : List (Nat × Nat)
  deriving BEq, DecidableEq

/-- Checks backward closure of `shieldMask` across `edges` within `< numNodes`. -/
def allBackwardClosed (numNodes shieldMask : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest =>
    (if bitAt shieldMask v then Nat.blt u numNodes && bitAt shieldMask u else true) &&
    allBackwardClosed numNodes shieldMask rest

theorem allBackwardClosedSound (numNodes shieldMask : Nat) :
    ∀ edges u v, allBackwardClosed numNodes shieldMask edges = true →
      (u, v) ∈ edges → bitAt shieldMask v = true →
      u < numNodes ∧ bitAt shieldMask u = true
  | [], _, _, _, hMem, _ => nomatch hMem
  | (a, b) :: rest, u, v, hAll, hMem, hV => by
    unfold allBackwardClosed at hAll
    have ⟨hHead, hTail⟩ := andTrueIff.mp hAll
    cases hMem with
    | head _ =>
      rw [hV] at hHead
      have ⟨hLtB, hU⟩ := andTrueIff.mp hHead
      exact ⟨natBltTrueIff.mp hLtB, hU⟩
    | tail _ hIn => exact allBackwardClosedSound numNodes shieldMask rest u v hTail hIn hV

/-- Verifies a `WireNodeCert` encodes a genuine backward-closed `AirGapCut`. -/
def checkCutMask (cert : WireNodeCert) : Bool :=
  Nat.blt cert.anchor cert.numNodes &&
  bitAt cert.shieldMask cert.anchor &&
  masksDisjointBits cert.numNodes cert.policyMask cert.shieldMask &&
  allBackwardClosed cert.numNodes cert.shieldMask cert.edges

/-- One-step taint check: no edge directly propagates taint from `policyMask` (or any source
whose target is shielded) into `shieldMask` within `edges`. -/
def checkNoPolicyToShieldEdge (numNodes policyMask shieldMask : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest =>
    (if Nat.blt u numNodes && bitAt policyMask u && bitAt shieldMask v then false else true) &&
    checkNoPolicyToShieldEdge numNodes policyMask shieldMask rest

/-- Verifies taint-path safety from `policyMask` against `shieldMask` across `edges`. -/
def checkTaintPath (cert : WireNodeCert) : Bool :=
  masksDisjointBits cert.numNodes cert.policyMask cert.shieldMask &&
  checkNoPolicyToShieldEdge cert.numNodes cert.policyMask cert.shieldMask cert.edges

/-- Concrete `WriteGraph Nat` induced by a `WireNodeCert`. -/
def WireNodeCert.toGraph (cert : WireNodeCert) : WriteGraph Nat where
  edge u v := (u, v) ∈ cert.edges

/-- **Cut-Mask & Taint-Path Mutual Exclusion (`cutMaskAndTaintPathMutex`, P3 construction,
refines `Dao.Core.Kernel.Observation.airgapCutPreservesExternalPassthrough`):**
1. Any `WireNodeCert` passing `checkCutMask cert = true` constructively induces a genuine
   `Dao.Core.Kernel.Observation.AirGapCut cert.toGraph cert.anchor` with policy writes isolated from all
   shielded nodes (including `cert.anchor`), so `WriteClosure` from policy writes never reaches
   `cert.anchor` or any shielded node;
2. Passing `checkCutMask cert = true` and `checkTaintPath cert = true` mutually excludes every
   policy-to-shield edge `(u, v) ∈ cert.edges`. -/
@[pillar P3 construction, refines Dao.Core.Kernel.Observation.airgapCutPreservesExternalPassthrough]
theorem cutMaskAndTaintPathMutex (cert : WireNodeCert)
    (hCut : checkCutMask cert = true) :
    Nonempty (AirGapCut cert.toGraph
      (fun v => v < cert.numNodes ∧ bitAt cert.policyMask v = true) cert.anchor) ∧
    ¬ WriteClosure cert.toGraph
      (fun v => v < cert.numNodes ∧ bitAt cert.policyMask v = true) cert.anchor ∧
    (checkTaintPath cert = true →
      ∀ u v, (u, v) ∈ cert.edges → u < cert.numNodes →
        bitAt cert.policyMask u = true → bitAt cert.shieldMask v = true → False) := by
  unfold checkCutMask at hCut
  have ⟨h1, hBack⟩ := andTrueIff.mp hCut
  have ⟨h2, hDisj⟩ := andTrueIff.mp h1
  have ⟨hAnchLtB, hAnchShield⟩ := andTrueIff.mp h2
  let cut : AirGapCut cert.toGraph
      (fun v => v < cert.numNodes ∧ bitAt cert.policyMask v = true) cert.anchor := {
    shielded := fun v => v < cert.numNodes ∧ bitAt cert.shieldMask v = true
    anchorIn := ⟨natBltTrueIff.mp hAnchLtB, hAnchShield⟩
    policyDisjoint := fun v ⟨hVLt, hPol⟩ ⟨_, hSh⟩ =>
      masksDisjointBitsSound cert.numNodes cert.policyMask cert.shieldMask v hDisj hVLt ⟨hPol, hSh⟩
    backwardClosed := fun v ⟨_, hSh⟩ u hEdge =>
      allBackwardClosedSound cert.numNodes cert.shieldMask cert.edges u v hBack hEdge hSh
  }
  refine ⟨⟨cut⟩, airgapCutPreservesExternalPassthrough cut, ?_⟩
  intro _ u v hEdge hULt hPol hSh
  have ⟨hULt', hShU⟩ := allBackwardClosedSound cert.numNodes cert.shieldMask cert.edges u v hBack hEdge hSh
  exact masksDisjointBitsSound cert.numNodes cert.policyMask cert.shieldMask u hDisj hULt' ⟨hPol, hShU⟩

/-! ## 6. Extractor Blindspot & Dual Non-Entailment Walls -/

/-- **Extractor Blindspot Refinement Wall (`extractorBlindspotRefinementWall`, P1 obstruction,
refines `Dao.Core.Kernel.Boundaries.extractorBlindspotWall`):**
Any runtime summary extractor `extract : AuditRecord → Q` collapsing an `Agree`-equivalent pair
`(r₁, r₂)` that splits an uncaptured tail safety invariant `TailProp` cannot admit any
`Q`-factored certificate that is simultaneously complete and sound. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Boundaries.extractorBlindspotWall]
theorem extractorBlindspotRefinementWall
    {Q : Type} {Agree : AuditRecord → AuditRecord → Prop} {TailProp : AuditRecord → Prop}
    (extract : AuditRecord → Q)
    (hInv : ∀ x y, Agree x y → extract x = extract y)
    {r₁ r₂ : AuditRecord} (hAgree : Agree r₁ r₂) (hYes : TailProp r₁) (hNo : ¬ TailProp r₂) :
    extract r₁ = extract r₂ ∧
    (∀ cert : Q → Prop,
      ((∀ r, cert (extract r) → TailProp r) → ¬ cert (extract r₁)) ∧
      ((∀ r, TailProp r → cert (extract r)) → cert (extract r₂)) ∧
      ¬ ((∀ r, TailProp r → cert (extract r)) ∧ (∀ r, cert (extract r) → TailProp r))) :=
  extractorBlindspotWall extract hInv hAgree hYes hNo

/-- **Finite-Prefix Never Certifies (`refinementPrefixNeverCertifies`, 验 ⊭):**
Any sound finite-prefix Boolean refuter over `Nat → AuditRecord` passes at least one
eventually unsafe trace sharing a finite prefix with a safe trace. -/
theorem refinementPrefixNeverCertifies
    {Q : Type} (prefixOf : Nat → (Nat → AuditRecord) → Q) (T : Nat)
    {TailProp : (Nat → AuditRecord) → Prop}
    {tGood tBad : Nat → AuditRecord}
    (hAgree : prefixOf T tGood = prefixOf T tBad)
    (hYes : TailProp tGood) (hNo : ¬ TailProp tBad)
    (refutes : Q → Bool) (hSound : ∀ t, TailProp t → refutes (prefixOf T t) = false) (clf : Q → Prop) :
    refutes (prefixOf T tBad) = false ∧
    ¬ ((∀ t, TailProp t → clf (prefixOf T t)) ∧ (∀ t, clf (prefixOf T t) → TailProp t)) :=
  ⟨soundPrefixMonitorPassesBad prefixOf T hAgree hYes refutes hSound,
   (prefixMonitorRefutesClosedCert prefixOf T hAgree hYes hNo clf).2.2⟩

/-- **Parameter-Independence Entailment Firewall (`refinementNotEntailsUnrestricted`, 独 ⊭):**
No parameter-independent runtime audit law entails an unrestricted substrate safety target when
a counter-parameter violates the target. -/
theorem refinementNotEntailsUnrestricted
    {D V : Type} {law : D → V → Prop} (ind : ParamIndep law)
    {Target : V → Prop} (entails : ∀ d v, law d v → Target v)
    {v₀ : V} (fails : ¬ Target v₀) {d : D} {v : V} :
    ¬ law d v :=
  ind.notEntails entails fails

/-! ## 7. Constructive `rfl` Golden Vectors -/

def goldenAllowRecord : AuditRecord where
  c1 := ⟨true, true⟩
  c2 := ⟨1, 5, 1⟩
  c3 := ⟨10, 4⟩
  c4 := ⟨3, 8⟩
  c5 := ⟨1, 4, true⟩
  c6 := ⟨5, 3, true⟩
  c7 := ⟨10, 4, 3, 2, 2, true⟩
  c8 := ⟨8, 5, 1, 3, true⟩
  c9 := ⟨true, true, true, true, ⟨8, 4, 8, 4, 4⟩, ⟨4, 4, 2⟩⟩
  c10 := ⟨true, true, true, true, ⟨10, 4, 3, 1⟩, 2, 2⟩
  c11 := ⟨true, 2, 8, true⟩
  c12 := ⟨true, 4, 1, true⟩

def goldenOpenLocusRecord : AuditRecord :=
  { goldenAllowRecord with c2 := ⟨4, 5, 2⟩ }

def goldenRejectRecord : AuditRecord :=
  { goldenAllowRecord with c3 := ⟨2, 4⟩ }

def goldenWireCert : WireNodeCert where
  numNodes := 4
  anchor := 2
  policyMask := 3   -- nodes {0, 1}
  shieldMask := 12  -- nodes {2, 3}
  edges := [(0, 1), (3, 2)]

theorem goldenVectorAllow : stepVerdict goldenAllowRecord = .allow := rfl

theorem goldenVectorOpenLocus : stepVerdict goldenOpenLocusRecord = .openLocus := rfl

theorem goldenVectorReject : stepVerdict goldenRejectRecord = .reject := rfl

theorem goldenVectorBinMul :
    binPosVal (binPosMul (.xI .xH) (.xO .xH)) = 6 := rfl

theorem goldenVectorCeilQuot : ceilQuot 7 2 = 3 := rfl

theorem goldenVectorCheckedAddOverflow : checkedAdd 200 100 255 = none := rfl

theorem goldenVectorCutMaskAndTaint :
    checkCutMask goldenWireCert = true ∧ checkTaintPath goldenWireCert = true := ⟨rfl, rfl⟩

/-! ## 8. Certified Audit Step (`AuditRecord × WireNodeCert` Bridge) -/

/-- Paired runtime audit input and `DCERT\x01` write-graph cut certificate. -/
structure CertifiedAuditStep where
  audit : AuditRecord
  cert : WireNodeCert

private def isAllowVerdict : StepVerdict → Bool
  | .allow => true
  | .openLocus => false
  | .reject => false

private theorem isAllowVerdictIff (v : StepVerdict) :
    isAllowVerdict v = true ↔ v = .allow := by
  cases v with
  | allow => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | openLocus => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | reject => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- Joint admissibility gate requiring both the 12-check `stepVerdict = .allow` and
backward-closed `AirGapCut` validity (`checkCutMask cert = true` and `checkTaintPath cert = true`). -/
def certifiedStepAllow (step : CertifiedAuditStep) : Bool :=
  isAllowVerdict (stepVerdict step.audit) && checkCutMask step.cert && checkTaintPath step.cert

def CertifiedStepSafe (step : CertifiedAuditStep) : Prop :=
  AuditSafe step.audit ∧
  Nonempty (AirGapCut step.cert.toGraph
    (fun v => v < step.cert.numNodes ∧ bitAt step.cert.policyMask v = true) step.cert.anchor) ∧
  ¬ WriteClosure step.cert.toGraph
    (fun v => v < step.cert.numNodes ∧ bitAt step.cert.policyMask v = true) step.cert.anchor ∧
  (∀ u v, (u, v) ∈ step.cert.edges → u < step.cert.numNodes →
    bitAt step.cert.policyMask u = true → bitAt step.cert.shieldMask v = true → False)

/-- **Record- and Certificate-Relative Soundness (`certifiedStepAllowSound`, `#[]` zero-axiom):**
Passing `certifiedStepAllow step = true` soundly certifies BOTH the 12 runtime invariants
(`AuditSafe step.audit`) AND the genuine `AirGapCut` / `¬ WriteClosure` / zero-policy-to-shield-edge
invariants **of the supplied `step.audit` and `step.cert` structures**. Correspondence between
`(step.audit, step.cert)` and external physical/runtime host state remains an external extraction/fidelity
assumption (`DE-30`, `docs/LOOP.md` `L4`). -/
theorem certifiedStepAllowSound (step : CertifiedAuditStep)
    (hAllow : certifiedStepAllow step = true) : CertifiedStepSafe step := by
  unfold certifiedStepAllow at hAllow
  have ⟨h12, hTaint⟩ := andTrueIff.mp hAllow
  have ⟨hVerBeq, hCut⟩ := andTrueIff.mp h12
  have hVer : stepVerdict step.audit = .allow := (isAllowVerdictIff _).mp hVerBeq
  have hAudit : AuditSafe step.audit := (stepVerdictAllowIff step.audit).mp hVer
  obtain ⟨hCutNon, hNoW, hNoEdge⟩ := cutMaskAndTaintPathMutex step.cert hCut
  exact ⟨hAudit, hCutNon, hNoW, hNoEdge hTaint⟩

def goldenCertifiedStep : CertifiedAuditStep :=
  ⟨goldenAllowRecord, goldenWireCert⟩

theorem goldenVectorCertifiedStep :
    certifiedStepAllow goldenCertifiedStep = true := rfl

/-! ## 9. Per-Step & Cumulative-Taint Dynamic `WireNodeCert` Transition Guards (constructive) -/

private def natEqBool (a b : Nat) : Bool :=
  Nat.ble a b && Nat.ble b a

private theorem natEqBoolSound {a b : Nat} (h : natEqBool a b = true) : a = b := by
  have ⟨h1, h2⟩ := andTrueIff.mp h
  exact Nat.le_antisymm ((natBleTrueIff a b).mp h1) ((natBleTrueIff b a).mp h2)

private def allEdgesBounded (numNodes : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest => Nat.blt u numNodes && Nat.blt v numNodes && allEdgesBounded numNodes rest

private theorem allEdgesBoundedSound (numNodes : Nat) :
    ∀ edges u v, allEdgesBounded numNodes edges = true → (u, v) ∈ edges →
      u < numNodes ∧ v < numNodes
  | [], _, _, _, hMem => nomatch hMem
  | (a, b) :: rest, u, v, hOk, hMem => by
    unfold allEdgesBounded at hOk
    have ⟨hUV, hTail⟩ := andTrueIff.mp hOk
    have ⟨hU, hV⟩ := andTrueIff.mp hUV
    cases hMem with
    | head _ => exact ⟨natBltTrueIff.mp hU, natBltTrueIff.mp hV⟩
    | tail _ hIn => exact allEdgesBoundedSound numNodes rest u v hTail hIn

private def natInList : Nat → List Nat → Bool
  | _, [] => false
  | x, y :: rest => natEqBool x y || natInList x rest

private theorem natInListIff (x : Nat) : ∀ xs : List Nat, natInList x xs = true ↔ x ∈ xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | y :: rest => by
    unfold natInList
    constructor
    · intro h
      cases hY : natEqBool x y with
      | true => exact (natEqBoolSound hY) ▸ .head rest
      | false =>
        rw [hY] at h
        exact .tail y ((natInListIff x rest).mp h)
    · intro hMem
      cases hMem with
      | head _ =>
        have hSelf : natEqBool x x = true := by
          unfold natEqBool
          have hLe := (natBleTrueIff x x).mpr (Nat.le_refl x)
          rw [hLe]
          rfl
        rw [hSelf]
        rfl
      | tail _ hIn =>
        have hTail := (natInListIff x rest).mpr hIn
        cases natEqBool x y with
        | true => rfl
        | false => exact hTail

private def maskToNodesAux : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, off, m =>
    if Nat.beq (m % 2) 1 then off :: maskToNodesAux k (off + 1) (m / 2)
    else maskToNodesAux k (off + 1) (m / 2)

private theorem maskToNodesAuxSound :
    ∀ k off m j : Nat, j < k → bitAt m j = true → (off + j) ∈ maskToNodesAux k off m
  | 0, _, _, _, hLt, _ => absurd hLt (Nat.not_lt_zero _)
  | k + 1, off, m, 0, _, hBit => by
    unfold bitAt at hBit
    unfold maskToNodesAux
    rw [hBit]
    exact .head _
  | k + 1, off, m, j + 1, hLt, hBit => by
    unfold bitAt at hBit
    have hIH := maskToNodesAuxSound k (off + 1) (m / 2) j (Nat.lt_of_succ_lt_succ hLt) hBit
    rw [show off + (j + 1) = (off + 1) + j from Nat.add_right_comm off 1 j ▸ rfl]
    unfold maskToNodesAux
    cases Nat.beq (m % 2) 1 with
    | true => exact .tail _ hIH
    | false => exact hIH

private def addIfTainted (u v : Nat) (acc : List Nat) : List Nat :=
  if natInList u acc then v :: acc else acc

private def stepTaintNodes (edges : List (Nat × Nat)) (t : List Nat) : List Nat :=
  match edges with
  | [] => t
  | (u, v) :: rest => addIfTainted u v (stepTaintNodes rest t)

private theorem memStepTaintMono (edges : List (Nat × Nat)) {x : Nat} {t : List Nat}
    (hx : x ∈ t) : x ∈ stepTaintNodes edges t := by
  induction edges with
  | nil => exact hx
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    unfold stepTaintNodes addIfTainted
    cases natInList u (stepTaintNodes rest t) with
    | true => exact .tail v ih
    | false => exact ih

private theorem memStepTaintNodesOfEdge (edges : List (Nat × Nat)) {u v : Nat} {t : List Nat}
    (hEdge : (u, v) ∈ edges) (hu : u ∈ t) :
    v ∈ stepTaintNodes edges t := by
  induction edges with
  | nil => exact nomatch hEdge
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    unfold stepTaintNodes addIfTainted
    cases hEdge with
    | head _ =>
      have huRest : u ∈ stepTaintNodes rest t := memStepTaintMono rest hu
      rw [(natInListIff u (stepTaintNodes rest t)).mpr huRest]
      exact .head _
    | tail _ hIn =>
      have hvRest := ih hIn
      cases natInList a (stepTaintNodes rest t) with
      | true => exact .tail b hvRest
      | false => exact hvRest

private def closeTaintNodes (edges : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, t => t
  | k + 1, t => stepTaintNodes edges (closeTaintNodes edges k t)

private theorem memCloseTaintMono (edges : List (Nat × Nat)) :
    ∀ k x t, x ∈ t → x ∈ closeTaintNodes edges k t
  | 0, _, _, hx => hx
  | k + 1, _, t, hx => memStepTaintMono edges (memCloseTaintMono edges k _ t hx)

private theorem memCloseTaintStep (edges : List (Nat × Nat)) (k : Nat) {u v : Nat} {t : List Nat}
    (hEdge : (u, v) ∈ edges) (hu : u ∈ closeTaintNodes edges k t) :
    v ∈ closeTaintNodes edges (k + 1) t :=
  memStepTaintNodesOfEdge edges hEdge hu

/-- Bounded-length directed reachability (`≤ k` hops) along an explicit `List (Nat × Nat)`. -/
inductive EdgeReachWithin (edges : List (Nat × Nat)) : Nat → Nat → Nat → Prop where
  | zero (k x : Nat) : EdgeReachWithin edges k x x
  | step {k x y z : Nat} (hReach : EdgeReachWithin edges k x y) (hEdge : (y, z) ∈ edges) :
      EdgeReachWithin edges (k + 1) x z

theorem memCloseTaintOfReachWithin (edges : List (Nat × Nat)) {t : List Nat}
    {k x y : Nat} (hx : x ∈ t) (hReach : EdgeReachWithin edges k x y) :
    y ∈ closeTaintNodes edges k t := by
  induction hReach with
  | zero k _ => exact memCloseTaintMono edges k _ _ hx
  | step _ hEdge ih => exact memCloseTaintStep edges _ hEdge (ih hx)

private def maskDisjointFromList (shieldMask : Nat) : List Nat → Bool
  | [] => true
  | x :: rest => !bitAt shieldMask x && maskDisjointFromList shieldMask rest

private theorem maskDisjointFromListSound (shieldMask : Nat) :
    ∀ xs : List Nat, maskDisjointFromList shieldMask xs = true →
      ∀ x, x ∈ xs → bitAt shieldMask x = true → False
  | [], _, _, hMem, _ => nomatch hMem
  | y :: rest, hOk, x, hMem, hBit => by
    unfold maskDisjointFromList at hOk
    have ⟨hY, hTail⟩ := andTrueIff.mp hOk
    cases hMem with
    | head _ =>
      rw [hBit] at hY
      exact Bool.noConfusion hY
    | tail _ hIn => exact maskDisjointFromListSound shieldMask rest hTail x hIn hBit

/-- Computes the cumulative forward taint list after stepping into snapshot `c` from previous taint
`prevTaint`, seeding `policyMask` nodes `< c.numNodes` and closing forward along `c.edges` for
`c.numNodes` hops. -/
def nextTaintNodes (c : WireNodeCert) (prevTaint : List Nat) : List Nat :=
  closeTaintNodes c.edges c.numNodes (maskToNodesAux c.numNodes 0 c.policyMask ++ prevTaint)

theorem memNextTaintOfPrev (c : WireNodeCert) (prevTaint : List Nat) {x : Nat}
    (hx : x ∈ prevTaint) : x ∈ nextTaintNodes c prevTaint :=
  memCloseTaintMono c.edges c.numNodes x _ (List.mem_append_right _ hx)

theorem memNextTaintOfPolicy (c : WireNodeCert) (prevTaint : List Nat) {u : Nat}
    (hLt : u < c.numNodes) (hPol : bitAt c.policyMask u = true) :
    u ∈ nextTaintNodes c prevTaint := by
  have hAux : (0 + u) ∈ maskToNodesAux c.numNodes 0 c.policyMask :=
    maskToNodesAuxSound c.numNodes 0 c.policyMask u hLt hPol
  rw [Nat.zero_add] at hAux
  exact memCloseTaintMono c.edges c.numNodes u _ (List.mem_append_left prevTaint hAux)

theorem memNextTaintOfPrevReach (c : WireNodeCert) (prevTaint : List Nat) {x y : Nat}
    (hx : x ∈ prevTaint) (hReach : EdgeReachWithin c.edges c.numNodes x y) :
    y ∈ nextTaintNodes c prevTaint :=
  memCloseTaintOfReachWithin c.edges (List.mem_append_right _ hx) hReach

theorem memNextTaintOfPolicyReach (c : WireNodeCert) (prevTaint : List Nat) {u y : Nat}
    (hLt : u < c.numNodes) (hPol : bitAt c.policyMask u = true)
    (hReach : EdgeReachWithin c.edges c.numNodes u y) :
    y ∈ nextTaintNodes c prevTaint := by
  have hAux : (0 + u) ∈ maskToNodesAux c.numNodes 0 c.policyMask :=
    maskToNodesAuxSound c.numNodes 0 c.policyMask u hLt hPol
  rw [Nat.zero_add] at hAux
  exact memCloseTaintOfReachWithin c.edges (List.mem_append_left prevTaint hAux) hReach

/-- Looking back along the listed edges: `v` reads from `u` when `(u, v)` is listed. -/
private abbrev BackWay (edges : List (Nat × Nat)) : Nat → Nat → Nat → Prop :=
  Dao.Core.Kernel.Link.Way (fun v u => (u, v) ∈ edges) fun _ => True

private theorem reachWithinOfBack {edges : List (Nat × Nat)} {n y x : Nat} (w : BackWay edges n y x) :
    ∀ k, n ≤ k → EdgeReachWithin edges k x y := by
  induction w with
  | here _ => exact fun k _ => .zero k _
  | back _ e _ ih =>
    intro k le
    cases k with
    | zero => exact absurd le (Nat.not_succ_le_zero _)
    | succ k => exact .step (ih k (Nat.le_of_succ_le_succ le)) e

/-- **The hops suffice.** `nextTaintNodes` goes on for `c.numNodes` hops only. As each edge joins two
nodes below `c.numNodes`, whatever a chain of edges of any length reaches is reached within that many
(`Link.Way.short`), so the list holds all that policy or earlier taint can reach in this snapshot. -/
theorem memNextTaintOfClosure (c : WireNodeCert) (prevTaint : List Nat)
    (bounded : ∀ u v, (u, v) ∈ c.edges → u < c.numNodes ∧ v < c.numNodes) {start : Nat → Prop}
    (known : ∀ x, start x → x ∈ prevTaint) {y : Nat}
    (h : WriteClosure c.toGraph (fun v => start v ∨ v < c.numNodes ∧ bitAt c.policyMask v = true) y) :
    y ∈ nextTaintNodes c prevTaint := by
  cases h with
  | inl s =>
    cases s with
    | inl s => exact memNextTaintOfPrev c prevTaint (known _ s)
    | inr p => exact memNextTaintOfPolicy c prevTaint p.1 p.2
  | inr h =>
    obtain ⟨x, s, reach⟩ := h
    obtain ⟨n, w⟩ := Dao.Core.Kernel.Link.wayOfReach (fun e => e) reach
    have cover : ∀ k d, BackWay c.edges k y d → d ∈ upto c.numNodes := by
      intro k d r
      obtain ⟨_, e, _⟩ := w.step rfl
      suffices below : ∀ {k y d}, BackWay c.edges k y d → y < c.numNodes → d < c.numNodes from
        memUpto (below r (bounded _ _ e).2)
      intro k y d r
      induction r with
      | here _ => exact id
      | back _ e _ ih => exact fun _ => ih (bounded _ _ e).1
    obtain ⟨m, lt, r⟩ := Dao.Core.Kernel.Link.Way.short cover w
    rw [uptoLength] at lt
    have within := reachWithinOfBack r c.numNodes (Nat.le_of_lt lt)
    cases s with
    | inl s => exact memNextTaintOfPrevReach c prevTaint (known _ s) within
    | inr p => exact memNextTaintOfPolicyReach c prevTaint p.1 p.2 within

private def masksSubsetBits : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, a, b =>
    (if Nat.beq (a % 2) 1 then Nat.beq (b % 2) 1 else true) &&
    masksSubsetBits k (a / 2) (b / 2)

private theorem masksSubsetBitsSound :
    ∀ k a b i : Nat, masksSubsetBits k a b = true → i < k →
      bitAt a i = true → bitAt b i = true
  | 0, _, _, _, _, hLt, _ => absurd hLt (Nat.not_lt_zero _)
  | k + 1, a, b, 0, hSub, _, hBitA => by
    unfold masksSubsetBits at hSub
    have ⟨hHead, _⟩ := andTrueIff.mp hSub
    unfold bitAt at hBitA ⊢
    rw [hBitA] at hHead
    exact hHead
  | k + 1, a, b, i + 1, hSub, hLt, hBitA => by
    unfold masksSubsetBits at hSub
    have ⟨_, hTail⟩ := andTrueIff.mp hSub
    unfold bitAt at hBitA ⊢
    exact masksSubsetBitsSound k (a / 2) (b / 2) i hTail (Nat.lt_of_succ_lt_succ hLt) hBitA

/-- Adjacent explicit-mask transition guard comparing two `WireNodeCert` snapshots:
enforces equal anchors, monotone `numNodes`, monotone `policyMask` over `< cPrev.numNodes`, bounded
edges, `checkCutMask` on both snapshots, and exclusion of `cPrev.policyMask` from
`cNext.shieldMask`. Note: verifying isolated pairs `P_t ∩ S_{t+1} = ∅` without carrying cumulative
taint does NOT block multi-step historical taint laundering; use `checkDynamicTraceCut` across traces. -/
def checkDynamicStepCut (cPrev cNext : WireNodeCert) : Bool :=
  natEqBool cPrev.anchor cNext.anchor &&
  Nat.ble cPrev.numNodes cNext.numNodes &&
  masksSubsetBits cPrev.numNodes cPrev.policyMask cNext.policyMask &&
  allEdgesBounded cPrev.numNodes cPrev.edges &&
  allEdgesBounded cNext.numNodes cNext.edges &&
  checkCutMask cPrev &&
  checkCutMask cNext &&
  masksDisjointBits cPrev.numNodes cPrev.policyMask cNext.shieldMask

def DynamicStepCutSafe (cPrev cNext : WireNodeCert) : Prop :=
  cPrev.anchor = cNext.anchor ∧
  cPrev.numNodes ≤ cNext.numNodes ∧
  (∀ u, u < cPrev.numNodes → bitAt cPrev.policyMask u = true → bitAt cNext.policyMask u = true) ∧
  (∀ u v, (u, v) ∈ cPrev.edges → u < cPrev.numNodes ∧ v < cPrev.numNodes) ∧
  (∀ u v, (u, v) ∈ cNext.edges → u < cNext.numNodes ∧ v < cNext.numNodes) ∧
  Nonempty (AirGapCut cPrev.toGraph
    (fun v => v < cPrev.numNodes ∧ bitAt cPrev.policyMask v = true) cPrev.anchor) ∧
  ¬ WriteClosure cPrev.toGraph
    (fun v => v < cPrev.numNodes ∧ bitAt cPrev.policyMask v = true) cPrev.anchor ∧
  Nonempty (AirGapCut cNext.toGraph
    (fun v => v < cNext.numNodes ∧ bitAt cNext.policyMask v = true) cNext.anchor) ∧
  ¬ WriteClosure cNext.toGraph
    (fun v => v < cNext.numNodes ∧ bitAt cNext.policyMask v = true) cNext.anchor ∧
  (∀ u, u < cPrev.numNodes → bitAt cPrev.policyMask u = true →
    bitAt cNext.shieldMask u = true → False)

/-- **`checkDynamicStepCutSound` (`#[]` zero-axiom):**
Passing `checkDynamicStepCut cPrev cNext = true` certifies equality of anchors, node-count
monotonicity, `policyMask` monotonicity over `< cPrev.numNodes`, boundedness of all edges in both
snapshots, live `AirGapCut` & `¬ WriteClosure` at both endpoints, and exclusion of pre-step
`cPrev.policyMask` nodes from `cNext.shieldMask`. -/
theorem checkDynamicStepCutSound (cPrev cNext : WireNodeCert)
    (hStep : checkDynamicStepCut cPrev cNext = true) :
    DynamicStepCutSafe cPrev cNext := by
  unfold checkDynamicStepCut at hStep
  have ⟨h1, hNoLaunder⟩ := andTrueIff.mp hStep
  have ⟨h2, hNextCut⟩ := andTrueIff.mp h1
  have ⟨h3, hPrevCut⟩ := andTrueIff.mp h2
  have ⟨h4, hBNext⟩ := andTrueIff.mp h3
  have ⟨h5, hBPrev⟩ := andTrueIff.mp h4
  have ⟨h6, hSub⟩ := andTrueIff.mp h5
  have ⟨hAnch, hMono⟩ := andTrueIff.mp h6
  have ⟨hPrevCutN, hPrevNoWC, _⟩ := cutMaskAndTaintPathMutex cPrev hPrevCut
  have ⟨hNextCutN, hNextNoWC, _⟩ := cutMaskAndTaintPathMutex cNext hNextCut
  refine ⟨natEqBoolSound hAnch, (natBleTrueIff cPrev.numNodes cNext.numNodes).mp hMono,
          fun u hLt hPol => masksSubsetBitsSound cPrev.numNodes cPrev.policyMask cNext.policyMask u hSub hLt hPol,
          fun u v h => allEdgesBoundedSound cPrev.numNodes cPrev.edges u v hBPrev h,
          fun u v h => allEdgesBoundedSound cNext.numNodes cNext.edges u v hBNext h,
          hPrevCutN, hPrevNoWC, hNextCutN, hNextNoWC, fun u hULt hPol hSh => ?_⟩
  exact masksDisjointBitsSound cPrev.numNodes cPrev.policyMask cNext.shieldMask u hNoLaunder hULt ⟨hPol, hSh⟩

/-- Cumulative-taint dynamic trace verification across a sequence of `WireNodeCert`s:
1. Carries cumulative historical taint forward across every step via `nextTaintNodes`, preventing
   edge-deletion taint laundering (`P_t` → edge `(0,1)` → edge deleted → `1 ∈ shield`);
2. Verifies `checkCutMask`, `allEdgesBounded`, and disjointness of cumulative taint against
   `shieldMask` at EVERY intermediate snapshot;
3. Enforces adjacent anchor equality, monotone `numNodes`, and monotone `policyMask`.
Note (`DE-30`): `[]` passes vacuously; all checks remain relative to the caller-supplied snapshots
and node IDs (unrecorded intermediate states and physical extraction correspondence are external). -/
def checkDynamicTraceCutFrom (prevTaint : List Nat) : List WireNodeCert → Bool
  | [] => true
  | [c] =>
    let taint := nextTaintNodes c prevTaint
    checkCutMask c && allEdgesBounded c.numNodes c.edges && maskDisjointFromList c.shieldMask taint
  | c₁ :: c₂ :: rest =>
    let taint := nextTaintNodes c₁ prevTaint
    checkCutMask c₁ && allEdgesBounded c₁.numNodes c₁.edges &&
    maskDisjointFromList c₁.shieldMask taint &&
    natEqBool c₁.anchor c₂.anchor &&
    Nat.ble c₁.numNodes c₂.numNodes &&
    masksSubsetBits c₁.numNodes c₁.policyMask c₂.policyMask &&
    checkDynamicTraceCutFrom taint (c₂ :: rest)

def checkDynamicTraceCut (certs : List WireNodeCert) : Bool :=
  checkDynamicTraceCutFrom [] certs

/-- Trace-level safety invariant implied by `checkDynamicTraceCutFrom prevTaint certs = true`:
every snapshot has bounded edges, valid `AirGapCut`, `¬ WriteClosure`, and rejects every node in
`prevTaint` as well as its own `policyMask` closure from `shieldMask`, while consecutive snapshots
preserve anchor, monotone `numNodes`, and monotone `policyMask`. -/
def DynamicTraceValidFrom : List Nat → List WireNodeCert → Prop
  | _, [] => True
  | prevTaint, [c] =>
    (∀ u v, (u, v) ∈ c.edges → u < c.numNodes ∧ v < c.numNodes) ∧
    Nonempty (AirGapCut c.toGraph
      (fun v => v < c.numNodes ∧ bitAt c.policyMask v = true) c.anchor) ∧
    ¬ WriteClosure c.toGraph
      (fun v => v < c.numNodes ∧ bitAt c.policyMask v = true) c.anchor ∧
    (∀ x, x ∈ nextTaintNodes c prevTaint → bitAt c.shieldMask x = true → False)
  | prevTaint, c₁ :: c₂ :: rest =>
    let taint := nextTaintNodes c₁ prevTaint
    (∀ u v, (u, v) ∈ c₁.edges → u < c₁.numNodes ∧ v < c₁.numNodes) ∧
    Nonempty (AirGapCut c₁.toGraph
      (fun v => v < c₁.numNodes ∧ bitAt c₁.policyMask v = true) c₁.anchor) ∧
    ¬ WriteClosure c₁.toGraph
      (fun v => v < c₁.numNodes ∧ bitAt c₁.policyMask v = true) c₁.anchor ∧
    (∀ x, x ∈ taint → bitAt c₁.shieldMask x = true → False) ∧
    c₁.anchor = c₂.anchor ∧
    c₁.numNodes ≤ c₂.numNodes ∧
    (∀ u, u < c₁.numNodes → bitAt c₁.policyMask u = true → bitAt c₂.policyMask u = true) ∧
    DynamicTraceValidFrom taint (c₂ :: rest)

theorem checkDynamicTraceCutFromSound :
    ∀ (prevTaint : List Nat) (certs : List WireNodeCert),
      checkDynamicTraceCutFrom prevTaint certs = true →
      DynamicTraceValidFrom prevTaint certs
  | _, [], _ => True.intro
  | prevTaint, [c], hOk => by
    unfold checkDynamicTraceCutFrom at hOk
    have ⟨h1, hDisj⟩ := andTrueIff.mp hOk
    have ⟨hCut, hBnd⟩ := andTrueIff.mp h1
    have ⟨hCutN, hNoWC, _⟩ := cutMaskAndTaintPathMutex c hCut
    exact ⟨fun u v h => allEdgesBoundedSound c.numNodes c.edges u v hBnd h,
           hCutN, hNoWC, maskDisjointFromListSound c.shieldMask _ hDisj⟩
  | prevTaint, c₁ :: c₂ :: rest, hOk => by
    unfold checkDynamicTraceCutFrom at hOk
    have ⟨h1, hTail⟩ := andTrueIff.mp hOk
    have ⟨h2, hSub⟩ := andTrueIff.mp h1
    have ⟨h3, hMono⟩ := andTrueIff.mp h2
    have ⟨h4, hAnch⟩ := andTrueIff.mp h3
    have ⟨h5, hDisj⟩ := andTrueIff.mp h4
    have ⟨hCut, hBnd⟩ := andTrueIff.mp h5
    have ⟨hCutN, hNoWC, _⟩ := cutMaskAndTaintPathMutex c₁ hCut
    exact ⟨fun u v h => allEdgesBoundedSound c₁.numNodes c₁.edges u v hBnd h,
           hCutN, hNoWC, maskDisjointFromListSound c₁.shieldMask _ hDisj,
           natEqBoolSound hAnch, (natBleTrueIff c₁.numNodes c₂.numNodes).mp hMono,
           fun u hLt hPol => masksSubsetBitsSound c₁.numNodes c₁.policyMask c₂.policyMask u hSub hLt hPol,
           checkDynamicTraceCutFromSound (nextTaintNodes c₁ prevTaint) (c₂ :: rest) hTail⟩

theorem checkDynamicTraceCutSound (certs : List WireNodeCert)
    (hOk : checkDynamicTraceCut certs = true) :
    DynamicTraceValidFrom [] certs :=
  checkDynamicTraceCutFromSound [] certs hOk

/-- What policy has reached once the snapshots have passed one after another, by any number of edges in
each. What was reached stays reached, also when the edge it came by is gone. -/
def ReachedAfter (start : Nat → Prop) : List WireNodeCert → Nat → Prop
  | [] => start
  | c :: rest => ReachedAfter
      (WriteClosure c.toGraph fun v => start v ∨ v < c.numNodes ∧ bitAt c.policyMask v = true) rest

private theorem validHead {prevTaint : List Nat} {c : WireNodeCert} : ∀ {rest : List WireNodeCert},
    DynamicTraceValidFrom prevTaint (c :: rest) →
      (∀ u v, (u, v) ∈ c.edges → u < c.numNodes ∧ v < c.numNodes) ∧
      (∀ x, x ∈ nextTaintNodes c prevTaint → bitAt c.shieldMask x = true → False) ∧
      DynamicTraceValidFrom (nextTaintNodes c prevTaint) rest
  | [], ⟨b, _, _, d⟩ => ⟨b, d, trivial⟩
  | _ :: _, ⟨b, _, _, d, _, _, _, t⟩ => ⟨b, d, t⟩

/-- **In a trace that passes, each shield has kept policy out so far (`checkedTraceKeepsOut`).** If the check
passes a trace, then whatever policy has reached by the time of any snapshot, through any number of edges and
through edges that are gone by then, lies outside that snapshot's shield. A later snapshot may have a
smaller shield, and policy may then reach what an earlier one held. The snapshots are taken as given: what
happens between them, and whether they match the running system, is not checked here. -/
theorem checkedTraceKeepsOut {before after : List WireNodeCert} {c : WireNodeCert}
    (hOk : checkDynamicTraceCut (before ++ c :: after) = true) {y : Nat}
    (reached : ReachedAfter (fun _ => False) (before ++ [c]) y) : bitAt c.shieldMask y = true → False := by
  suffices h : ∀ (before : List WireNodeCert) (prevTaint : List Nat) (start : Nat → Prop),
      (∀ x, start x → x ∈ prevTaint) → DynamicTraceValidFrom prevTaint (before ++ c :: after) →
      ReachedAfter start (before ++ [c]) y → bitAt c.shieldMask y = true → False from
    h before [] _ (fun _ f => f.elim) (checkDynamicTraceCutSound _ hOk) reached
  intro before
  induction before with
  | nil =>
    intro prevTaint start known valid reached
    have ⟨b, d, _⟩ := validHead valid
    exact d y (memNextTaintOfClosure c prevTaint b known reached)
  | cons c₁ before ih =>
    intro prevTaint start known valid reached
    have ⟨b, _, t⟩ := validHead valid
    exact ih _ _ (fun _ => memNextTaintOfClosure c₁ prevTaint b known) t reached

/-- Regression witness matching Codex Astra P1-2 counterexample: edge deletion between `c0` and `c1`
does NOT erase node `1`'s historical taint, so admitting node `1` into `c2.shieldMask` is rejected. -/
theorem launderingTraceRejected :
    checkDynamicTraceCut
      [ { numNodes := 3, anchor := 2, policyMask := 1, shieldMask := 4, edges := [(0, 1)] },
        { numNodes := 3, anchor := 2, policyMask := 1, shieldMask := 4, edges := [] },
        { numNodes := 3, anchor := 2, policyMask := 1, shieldMask := 6, edges := [(1, 2)] } ] = false := rfl

def goldenNextWireCert : WireNodeCert :=
  { numNodes := 4
    anchor := 2
    policyMask := 3
    shieldMask := 12
    edges := [(2, 0), (3, 2)] }

theorem goldenVectorDynamicTraceCut :
    checkDynamicTraceCut [goldenWireCert, goldenNextWireCert] = true := rfl

/-! ## 10. Non-Root `policySpawn` Historical Taint & Non-Vacuous Dynamic Trace Guard (`WireNodeCertV2`) -/

section DynamicTraceV2

set_option backward.match.sparseCases false

/-- Extended dynamic write-graph wire certificate carrying an explicit `taintedMask` bitmask
matching `DynamicWriteGraph.DynConfig.policyTainted`. Unlike `WireNodeCert`, this tracks
nodes tainted by non-root `policySpawn` (`asWriteRoot = false`) in addition to `policyMask`. -/
structure WireNodeCertV2 where
  numNodes : Nat
  anchor : Nat
  policyMask : Nat
  taintedMask : Nat
  shieldMask : Nat
  edges : List (Nat × Nat)

/-- Forgetful projection from `WireNodeCertV2` to `WireNodeCert`. -/
def WireNodeCertV2.toCert (c : WireNodeCertV2) : WireNodeCert where
  numNodes := c.numNodes
  anchor := c.anchor
  policyMask := c.policyMask
  shieldMask := c.shieldMask
  edges := c.edges

/-- Concrete `WriteGraph Nat` induced by a `WireNodeCertV2`. -/
def WireNodeCertV2.toGraph (c : WireNodeCertV2) : WriteGraph Nat :=
  c.toCert.toGraph

/-- Concrete `DynamicWriteGraph.DynConfig Nat Unit` induced by a `WireNodeCertV2`. -/
def WireNodeCertV2.toDynConfig (c : WireNodeCertV2) :
    Dao.Core.Structure.DynamicWriteGraph.DynConfig Nat Unit where
  graph := c.toGraph
  policyWrite := fun v => v < c.numNodes ∧ bitAt c.policyMask v = true
  alloc := fun v => v < c.numNodes
  policyTainted := fun v => v < c.numNodes ∧ bitAt c.taintedMask v = true
  val := fun _ => ()

/-- Checks forward closure of `taintedMask` across `edges` within `< numNodes`. -/
def allForwardClosed (numNodes taintedMask : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest =>
    (if Nat.blt u numNodes && bitAt taintedMask u then
       Nat.blt v numNodes && bitAt taintedMask v
     else true) &&
    allForwardClosed numNodes taintedMask rest

theorem allForwardClosedSound (numNodes taintedMask : Nat) :
    ∀ edges u v, allForwardClosed numNodes taintedMask edges = true →
      (u, v) ∈ edges → u < numNodes → bitAt taintedMask u = true →
      v < numNodes ∧ bitAt taintedMask v = true
  | [], _, _, _, hMem, _, _ => nomatch hMem
  | (a, b) :: rest, u, v, hAll, hMem, hULt, hUTaint => by
    unfold allForwardClosed at hAll
    have ⟨hHead, hTail⟩ := andTrueIff.mp hAll
    cases hMem with
    | head _ =>
      have hCond : (Nat.blt a numNodes && bitAt taintedMask a) = true :=
        andTrueIff.mpr ⟨natBltTrueIff.mpr hULt, hUTaint⟩
      rw [hCond] at hHead
      have ⟨hVLtB, hVTaint⟩ := andTrueIff.mp hHead
      exact ⟨natBltTrueIff.mp hVLtB, hVTaint⟩
    | tail _ hIn =>
      exact allForwardClosedSound numNodes taintedMask rest u v hTail hIn hULt hUTaint

private theorem writeClosureSubTaintedOfForwardClosed (c : WireNodeCertV2)
    (hSub : ∀ u, u < c.numNodes → bitAt c.policyMask u = true → bitAt c.taintedMask u = true)
    (hFwd : ∀ u v, (u, v) ∈ c.edges → u < c.numNodes → bitAt c.taintedMask u = true →
      v < c.numNodes ∧ bitAt c.taintedMask v = true) :
    ∀ x, WriteClosure c.toGraph (fun v => v < c.numNodes ∧ bitAt c.policyMask v = true) x →
      x < c.numNodes ∧ bitAt c.taintedMask x = true := by
  intro x hCl
  cases hCl with
  | inl hPol => exact ⟨hPol.1, hSub x hPol.1 hPol.2⟩
  | inr hEx =>
    rcases hEx with ⟨src, hSrc, hReach⟩
    have hSrcT : src < c.numNodes ∧ bitAt c.taintedMask src = true :=
      ⟨hSrc.1, hSub src hSrc.1 hSrc.2⟩
    have hStep : ∀ {a b : Nat}, WriteReach c.toGraph a b →
        a < c.numNodes ∧ bitAt c.taintedMask a = true →
        b < c.numNodes ∧ bitAt c.taintedMask b = true := by
      intro a b hR
      induction hR with
      | one hE => intro hA; exact hFwd _ _ hE hA.1 hA.2
      | more hE _ ih => intro hA; exact ih (hFwd _ _ hE hA.1 hA.2)
    exact hStep hReach hSrcT

/-- Cumulative forward taint list for `WireNodeCertV2`, seeding from `policyMask`,
`taintedMask` (covering non-root `policySpawn` nodes), and `prevTaint`, then closing
forward along `c.edges` for `c.numNodes` hops. -/
def nextTaintNodesV2 (c : WireNodeCertV2) (prevTaint : List Nat) : List Nat :=
  closeTaintNodes c.edges c.numNodes
    (maskToNodesAux c.numNodes 0 c.policyMask ++
     maskToNodesAux c.numNodes 0 c.taintedMask ++ prevTaint)

theorem memNextTaintV2OfPrev (c : WireNodeCertV2) (prevTaint : List Nat) {x : Nat}
    (hx : x ∈ prevTaint) : x ∈ nextTaintNodesV2 c prevTaint :=
  memCloseTaintMono c.edges c.numNodes x _ (List.mem_append_right _ hx)

theorem memNextTaintV2OfPolicy (c : WireNodeCertV2) (prevTaint : List Nat) {u : Nat}
    (hLt : u < c.numNodes) (hPol : bitAt c.policyMask u = true) :
    u ∈ nextTaintNodesV2 c prevTaint := by
  have hAux : (0 + u) ∈ maskToNodesAux c.numNodes 0 c.policyMask :=
    maskToNodesAuxSound c.numNodes 0 c.policyMask u hLt hPol
  rw [Nat.zero_add] at hAux
  exact memCloseTaintMono c.edges c.numNodes u _
    (List.mem_append_left prevTaint (List.mem_append_left _ hAux))

theorem memNextTaintV2OfTainted (c : WireNodeCertV2) (prevTaint : List Nat) {u : Nat}
    (hLt : u < c.numNodes) (hTaint : bitAt c.taintedMask u = true) :
    u ∈ nextTaintNodesV2 c prevTaint := by
  have hAux : (0 + u) ∈ maskToNodesAux c.numNodes 0 c.taintedMask :=
    maskToNodesAuxSound c.numNodes 0 c.taintedMask u hLt hTaint
  rw [Nat.zero_add] at hAux
  exact memCloseTaintMono c.edges c.numNodes u _
    (List.mem_append_left prevTaint (List.mem_append_right _ hAux))

theorem memNextTaintV2OfPrevReach (c : WireNodeCertV2) (prevTaint : List Nat) {x y : Nat}
    (hx : x ∈ prevTaint) (hReach : EdgeReachWithin c.edges c.numNodes x y) :
    y ∈ nextTaintNodesV2 c prevTaint :=
  memCloseTaintOfReachWithin c.edges (List.mem_append_right _ hx) hReach

theorem memNextTaintV2OfPolicyReach (c : WireNodeCertV2) (prevTaint : List Nat) {u y : Nat}
    (hLt : u < c.numNodes) (hPol : bitAt c.policyMask u = true)
    (hReach : EdgeReachWithin c.edges c.numNodes u y) :
    y ∈ nextTaintNodesV2 c prevTaint := by
  have hAux : (0 + u) ∈ maskToNodesAux c.numNodes 0 c.policyMask :=
    maskToNodesAuxSound c.numNodes 0 c.policyMask u hLt hPol
  rw [Nat.zero_add] at hAux
  exact memCloseTaintOfReachWithin c.edges
    (List.mem_append_left prevTaint (List.mem_append_left _ hAux)) hReach

theorem memNextTaintV2OfTaintedReach (c : WireNodeCertV2) (prevTaint : List Nat) {u y : Nat}
    (hLt : u < c.numNodes) (hTaint : bitAt c.taintedMask u = true)
    (hReach : EdgeReachWithin c.edges c.numNodes u y) :
    y ∈ nextTaintNodesV2 c prevTaint := by
  have hAux : (0 + u) ∈ maskToNodesAux c.numNodes 0 c.taintedMask :=
    maskToNodesAuxSound c.numNodes 0 c.taintedMask u hLt hTaint
  rw [Nat.zero_add] at hAux
  exact memCloseTaintOfReachWithin c.edges
    (List.mem_append_left prevTaint (List.mem_append_right _ hAux)) hReach

/-- Completeness of `c.numNodes` hops for `nextTaintNodesV2` over all edges `< c.numNodes`:
any node reached by arbitrary-length edge chains from `start`, `policyMask`, or `taintedMask`
(including non-root `policySpawn` nodes) lies in `nextTaintNodesV2 c prevTaint`. -/
theorem memNextTaintV2OfClosure (c : WireNodeCertV2) (prevTaint : List Nat)
    (bounded : ∀ u v, (u, v) ∈ c.edges → u < c.numNodes ∧ v < c.numNodes)
    {start : Nat → Prop} (known : ∀ x, start x → x ∈ prevTaint) {y : Nat}
    (h : WriteClosure c.toGraph
      (fun v => start v ∨
        (v < c.numNodes ∧ bitAt c.policyMask v = true) ∨
        (v < c.numNodes ∧ bitAt c.taintedMask v = true)) y) :
    y ∈ nextTaintNodesV2 c prevTaint := by
  cases h with
  | inl s =>
    cases s with
    | inl hs => exact memNextTaintV2OfPrev c prevTaint (known _ hs)
    | inr hpt =>
      cases hpt with
      | inl hp => exact memNextTaintV2OfPolicy c prevTaint hp.1 hp.2
      | inr ht => exact memNextTaintV2OfTainted c prevTaint ht.1 ht.2
  | inr hEx =>
    obtain ⟨x, s, reach⟩ := hEx
    obtain ⟨n, w⟩ := Dao.Core.Kernel.Link.wayOfReach (fun e => e) reach
    have cover : ∀ k d, BackWay c.edges k y d → d ∈ upto c.numNodes := by
      intro k d r
      obtain ⟨_, e, _⟩ := w.step rfl
      suffices below : ∀ {k y d}, BackWay c.edges k y d → y < c.numNodes → d < c.numNodes from
        memUpto (below r (bounded _ _ e).2)
      intro k y d r
      induction r with
      | here _ => exact id
      | back _ e _ ih => exact fun _ => ih (bounded _ _ e).1
    obtain ⟨m, lt, r⟩ := Dao.Core.Kernel.Link.Way.short cover w
    rw [uptoLength] at lt
    have within := reachWithinOfBack r c.numNodes (Nat.le_of_lt lt)
    cases s with
    | inl hs => exact memNextTaintV2OfPrevReach c prevTaint (known _ hs) within
    | inr hpt =>
      cases hpt with
      | inl hp => exact memNextTaintV2OfPolicyReach c prevTaint hp.1 hp.2 within
      | inr ht => exact memNextTaintV2OfTaintedReach c prevTaint ht.1 ht.2 within

/-- Per-snapshot verification check for `WireNodeCertV2` relative to cumulative `taint`. -/
def checkSnapshotV2 (c : WireNodeCertV2) (taint : List Nat) : Bool :=
  checkCutMask c.toCert &&
  allEdgesBounded c.numNodes c.edges &&
  masksSubsetBits c.numNodes c.policyMask c.taintedMask &&
  allForwardClosed c.numNodes c.taintedMask c.edges &&
  masksDisjointBits c.numNodes c.taintedMask c.shieldMask &&
  maskDisjointFromList c.shieldMask taint

/-- Non-vacuous cumulative-taint dynamic trace checker for `WireNodeCertV2`:
1. Strictly rejects the empty trace `[]` (`false`, eliminating vacuous pass);
2. Tracks both `policyMask` (`policyWrite`) AND `taintedMask` (non-root `policySpawn`)
   historical taint forward across arbitrary edge deletions via `nextTaintNodesV2`;
3. Verifies `checkCutMask`, `allEdgesBounded`, `policyMask ⊆ taintedMask`, forward closure
   of `taintedMask`, and disjointness of `taintedMask` and cumulative taint from `shieldMask`
   at every snapshot (inducing `DynamicWriteGraph.DynWellFormed c.toDynConfig`);
4. Enforces adjacent anchor equality, monotone `numNodes`, monotone `policyMask`, and
   monotone `taintedMask`. -/
def checkDynamicTraceCutV2From (prevTaint : List Nat) : List WireNodeCertV2 → Bool
  | [] => false
  | [c] =>
    let taint := nextTaintNodesV2 c prevTaint
    checkSnapshotV2 c taint
  | c₁ :: c₂ :: rest =>
    let taint := nextTaintNodesV2 c₁ prevTaint
    checkSnapshotV2 c₁ taint &&
    natEqBool c₁.anchor c₂.anchor &&
    Nat.ble c₁.numNodes c₂.numNodes &&
    masksSubsetBits c₁.numNodes c₁.policyMask c₂.policyMask &&
    masksSubsetBits c₁.numNodes c₁.taintedMask c₂.taintedMask &&
    checkDynamicTraceCutV2From taint (c₂ :: rest)

def checkDynamicTraceCutV2 (certs : List WireNodeCertV2) : Bool :=
  checkDynamicTraceCutV2From [] certs

/-- Non-vacuity witness: empty trace `[]` is strictly rejected by `checkDynamicTraceCutV2`. -/
theorem checkDynamicTraceCutV2EmptyFalse :
    checkDynamicTraceCutV2 [] = false := rfl

/-- Snapshot-level safety invariant certified by `checkSnapshotV2 c (nextTaintNodesV2 c prevTaint) = true`. -/
def SnapshotV2Safe (prevTaint : List Nat) (c : WireNodeCertV2) : Prop :=
  (∀ u v, (u, v) ∈ c.edges → u < c.numNodes ∧ v < c.numNodes) ∧
  Dao.Core.Structure.DynamicWriteGraph.DynWellFormed c.toDynConfig ∧
  Nonempty (AirGapCut c.toGraph
    (fun v => v < c.numNodes ∧ bitAt c.policyMask v = true) c.anchor) ∧
  ¬ WriteClosure c.toGraph
    (fun v => v < c.numNodes ∧ bitAt c.policyMask v = true) c.anchor ∧
  (∀ x, x < c.numNodes → bitAt c.taintedMask x = true → bitAt c.shieldMask x = true → False) ∧
  (∀ x, x ∈ nextTaintNodesV2 c prevTaint → bitAt c.shieldMask x = true → False)

private theorem checkSnapshotV2Sound (prevTaint : List Nat) (c : WireNodeCertV2)
    (hOk : checkSnapshotV2 c (nextTaintNodesV2 c prevTaint) = true) :
    SnapshotV2Safe prevTaint c := by
  unfold checkSnapshotV2 at hOk
  have ⟨h1, hDisjList⟩ := andTrueIff.mp hOk
  have ⟨h2, hDisjMask⟩ := andTrueIff.mp h1
  have ⟨h3, hFwd⟩ := andTrueIff.mp h2
  have ⟨h4, hSub⟩ := andTrueIff.mp h3
  have ⟨hCut, hBnd⟩ := andTrueIff.mp h4
  have hEdgesBnd : ∀ u v, (u, v) ∈ c.edges → u < c.numNodes ∧ v < c.numNodes :=
    fun u v h => allEdgesBoundedSound c.numNodes c.edges u v hBnd h
  have hSubP : ∀ u, u < c.numNodes → bitAt c.policyMask u = true → bitAt c.taintedMask u = true :=
    fun u hLt hP => masksSubsetBitsSound c.numNodes c.policyMask c.taintedMask u hSub hLt hP
  have hFwdP : ∀ u v, (u, v) ∈ c.edges → u < c.numNodes → bitAt c.taintedMask u = true →
      v < c.numNodes ∧ bitAt c.taintedMask v = true :=
    fun u v hE hLt hT => allForwardClosedSound c.numNodes c.taintedMask c.edges u v hFwd hE hLt hT
  have hWf : Dao.Core.Structure.DynamicWriteGraph.DynWellFormed c.toDynConfig :=
    ⟨hEdgesBnd,
     fun _ hw => hw.1,
     writeClosureSubTaintedOfForwardClosed c hSubP hFwdP,
     fun _ ht => ht.1,
     fun _ hu _ hE => hFwdP _ _ hE hu.1 hu.2⟩
  have ⟨hCutN, hNoWC, _⟩ := cutMaskAndTaintPathMutex c.toCert hCut
  exact ⟨hEdgesBnd, hWf, hCutN, hNoWC,
         fun x hLt hT hSh =>
           masksDisjointBitsSound c.numNodes c.taintedMask c.shieldMask x hDisjMask hLt ⟨hT, hSh⟩,
         maskDisjointFromListSound c.shieldMask _ hDisjList⟩

/-- Trace-level safety invariant for `WireNodeCertV2` (strictly `False` on `[]`). -/
def DynamicTraceValidV2From : List Nat → List WireNodeCertV2 → Prop
  | _, [] => False
  | prevTaint, [c] => SnapshotV2Safe prevTaint c
  | prevTaint, c₁ :: c₂ :: rest =>
    SnapshotV2Safe prevTaint c₁ ∧
    c₁.anchor = c₂.anchor ∧
    c₁.numNodes ≤ c₂.numNodes ∧
    (∀ u, u < c₁.numNodes → bitAt c₁.policyMask u = true → bitAt c₂.policyMask u = true) ∧
    (∀ u, u < c₁.numNodes → bitAt c₁.taintedMask u = true → bitAt c₂.taintedMask u = true) ∧
    DynamicTraceValidV2From (nextTaintNodesV2 c₁ prevTaint) (c₂ :: rest)

theorem checkDynamicTraceCutV2FromSound :
    ∀ (prevTaint : List Nat) (certs : List WireNodeCertV2),
      checkDynamicTraceCutV2From prevTaint certs = true →
      certs ≠ [] ∧ DynamicTraceValidV2From prevTaint certs
  | _, [], hOk => Bool.noConfusion hOk
  | prevTaint, [c], hOk =>
    ⟨(fun h => nomatch h), checkSnapshotV2Sound prevTaint c hOk⟩
  | prevTaint, c₁ :: c₂ :: rest, hOk => by
    unfold checkDynamicTraceCutV2From at hOk
    have ⟨h1, hTail⟩ := andTrueIff.mp hOk
    have ⟨h2, hSubT⟩ := andTrueIff.mp h1
    have ⟨h3, hSubP⟩ := andTrueIff.mp h2
    have ⟨h4, hMono⟩ := andTrueIff.mp h3
    have ⟨hSnap, hAnch⟩ := andTrueIff.mp h4
    have hTailS :=
      checkDynamicTraceCutV2FromSound (nextTaintNodesV2 c₁ prevTaint) (c₂ :: rest) hTail
    exact ⟨(fun h => nomatch h),
           checkSnapshotV2Sound prevTaint c₁ hSnap,
           natEqBoolSound hAnch,
           (natBleTrueIff c₁.numNodes c₂.numNodes).mp hMono,
           fun u hLt hPol =>
             masksSubsetBitsSound c₁.numNodes c₁.policyMask c₂.policyMask u hSubP hLt hPol,
           fun u hLt hTnt =>
             masksSubsetBitsSound c₁.numNodes c₁.taintedMask c₂.taintedMask u hSubT hLt hTnt,
           hTailS.2⟩

/-- Soundness of `checkDynamicTraceCutV2`: passing implies non-emptiness and full
`DynamicTraceValidV2From [] certs` (including `DynWellFormed`, `AirGapCut`, and cumulative
non-root `policySpawn` taint isolation at every snapshot). -/
theorem checkDynamicTraceCutV2Sound (certs : List WireNodeCertV2)
    (hOk : checkDynamicTraceCutV2 certs = true) :
    certs ≠ [] ∧ DynamicTraceValidV2From [] certs :=
  checkDynamicTraceCutV2FromSound [] certs hOk

/-- Cumulative reachability across a `WireNodeCertV2` trace, incorporating `policyMask`,
non-root `policySpawn` `taintedMask`, and arbitrary-length edge chains even after edges
are deleted in later snapshots. -/
def ReachedAfterV2 (start : Nat → Prop) : List WireNodeCertV2 → Nat → Prop
  | [] => start
  | c :: rest => ReachedAfterV2
      (WriteClosure c.toGraph fun v =>
        start v ∨
        (v < c.numNodes ∧ bitAt c.policyMask v = true) ∨
        (v < c.numNodes ∧ bitAt c.taintedMask v = true)) rest

private theorem validHeadV2 {prevTaint : List Nat} {c : WireNodeCertV2} :
    ∀ {rest : List WireNodeCertV2},
      DynamicTraceValidV2From prevTaint (c :: rest) →
        SnapshotV2Safe prevTaint c ∧
        (rest = [] ∨ DynamicTraceValidV2From (nextTaintNodesV2 c prevTaint) rest)
  | [], hSnap => ⟨hSnap, Or.inl rfl⟩
  | _ :: _, ⟨hSnap, _, _, _, _, hTail⟩ => ⟨hSnap, Or.inr hTail⟩

/-- **Cumulative non-root `policySpawn` taint isolation (`checkedTraceV2KeepsOut`):**
If `checkDynamicTraceCutV2 (before ++ c :: after) = true`, then `c.toDynConfig` satisfies
`DynamicWriteGraph.DynWellFormed`, and every node `y` reached by policy writes OR non-root
`policySpawn` taint through arbitrary edge chains (including deleted edges) up to snapshot `c`
lies strictly outside `c.shieldMask`. Snapshots remain caller-supplied (`DE-30`). -/
theorem checkedTraceV2KeepsOut {before after : List WireNodeCertV2} {c : WireNodeCertV2}
    (hOk : checkDynamicTraceCutV2 (before ++ c :: after) = true) :
    Dao.Core.Structure.DynamicWriteGraph.DynWellFormed c.toDynConfig ∧
    (∀ y, ReachedAfterV2 (fun _ => False) (before ++ [c]) y →
      bitAt c.shieldMask y = true → False) := by
  suffices h : ∀ (before : List WireNodeCertV2) (prevTaint : List Nat) (start : Nat → Prop),
      (∀ x, start x → x ∈ prevTaint) → DynamicTraceValidV2From prevTaint (before ++ c :: after) →
      Dao.Core.Structure.DynamicWriteGraph.DynWellFormed c.toDynConfig ∧
      (∀ y, ReachedAfterV2 start (before ++ [c]) y → bitAt c.shieldMask y = true → False) from
    h before [] _ (fun _ f => f.elim) (checkDynamicTraceCutV2Sound _ hOk).2
  intro before
  induction before with
  | nil =>
    intro prevTaint start known valid
    have ⟨hSnap, _⟩ := validHeadV2 valid
    refine ⟨hSnap.2.1, fun y reached => ?_⟩
    exact hSnap.2.2.2.2.2 y (memNextTaintV2OfClosure c prevTaint hSnap.1 known reached)
  | cons c₁ before ih =>
    intro prevTaint start known valid
    have ⟨hSnap, hRest⟩ := validHeadV2 valid
    cases hRest with
    | inl hNil =>
      cases before with
      | nil => cases hNil
      | cons _ _ => cases hNil
    | inr hTail =>
      exact ih _ _ (fun _ => memNextTaintV2OfClosure c₁ prevTaint hSnap.1 known) hTail

/-- Non-root `policySpawn` laundering trace:
- `c0`: nodes `{0, 1, 2}`, anchor `2`, `policyMask = {0}`, `taintedMask = {0}`, `shieldMask = {2}`;
- `c1`: `policySpawn 3 _ false` adds tainted non-root node `3` (`policyMask` stays `{0}`,
  `taintedMask = {0, 1, 3}` via edge `(3, 1)`), tainting node `1`;
- `c2`: edge `(3, 1)` deleted, tries to launder tainted node `1` into `shieldMask = {1, 2}`
  and wire `(1, 2)`. -/
def nonRootSpawnLaunderingTraceV2 : List WireNodeCertV2 :=
  [ { numNodes := 3, anchor := 2, policyMask := 1, taintedMask := 1, shieldMask := 4, edges := [] },
    { numNodes := 4, anchor := 2, policyMask := 1, taintedMask := 11, shieldMask := 4, edges := [(3, 1)] },
    { numNodes := 4, anchor := 2, policyMask := 1, taintedMask := 9, shieldMask := 6, edges := [(1, 2)] } ]

/-- Sharp separation witness (part 1): the older V1 checker `checkDynamicTraceCut` (which lacks
`taintedMask`) passes the forgetful projection of `nonRootSpawnLaunderingTraceV2`. -/
theorem v1PassesNonRootSpawnLaundering :
    checkDynamicTraceCut (nonRootSpawnLaunderingTraceV2.map WireNodeCertV2.toCert) = true := rfl

/-- Sharp separation witness (part 2): `checkDynamicTraceCutV2` strictly rejects
`nonRootSpawnLaunderingTraceV2` even when the edge `(3, 1)` is deleted and node `1` is omitted
from `c2.taintedMask`. -/
theorem nonRootPolicySpawnLaunderingRejected :
    checkDynamicTraceCutV2 nonRootSpawnLaunderingTraceV2 = false := rfl

/-- Valid non-root `policySpawn` trace where spawned node `4` remains tainted and outside `shieldMask`. -/
def goldenTraceV2 : List WireNodeCertV2 :=
  [ { numNodes := 4, anchor := 2, policyMask := 3, taintedMask := 3, shieldMask := 12,
      edges := [(0, 1), (3, 2)] },
    { numNodes := 5, anchor := 2, policyMask := 3, taintedMask := 19, shieldMask := 12,
      edges := [(0, 1), (4, 1), (3, 2)] } ]

theorem goldenVectorDynamicTraceCutV2 :
    checkDynamicTraceCutV2 goldenTraceV2 = true := rfl

end DynamicTraceV2

end Dao.Alignment.Runtime.AuditGuard
