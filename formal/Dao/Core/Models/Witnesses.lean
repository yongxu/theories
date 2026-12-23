import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries
import Dao.Core.WenSemantics.SituationOperator

set_option genInjectivity false

/-!
# Constructive `0`-Axiom Sharpness Counter-Witnesses (`Dao.Core.Models.Witnesses`)

Distilled from:
- `Becoming.Optimum.Base` (`76b0c76149`)
- `Becoming.ClosedCapture` (`fb3fdb6313`)
- `Becoming.SeamLoop` (`fd3b1e5c66`)
- `Becoming.PinwheelTwoThree` (`44324d61e0`)
- `Becoming.Kernel.DissipativeOpen` (`fd3b1e5c66`)
- `Becoming.Witnesses` (`fd3b1e5c66`)

Provides five constructive `0`-axiom (`#[]`) sharpness counter-witnesses instantiated directly
from core theorems of `Dao.Core.Kernel`, `Dao.Core.Dissipation` and `Dao.Core.Structure`:
1. `twoLakeFishery`: `store`-proxy optimization drains `source` to `0` (`optimumEndsBeyond`)
   while `FiberSplit` refutes any `store`-only closed certificate (`agreeRefutesClosedCert`).
2. `ungatedRebound`: from share `3` with the rule on, `Observation.Locked` holds for every reading
   schedule (`lockedStays`, `lockedNotBelow`). From share `1` with the rule off and all readings
   `false`, the share stays below `3`.
3. `sixUnitSeamLoopPlant`: concrete 6-unit `MonitorControlledPlant` (`monitorPlantEarlySavesVsBlindCollapse`)
   showing early reserve refutation at `t = 1` enters `ViabilityKernel` and `OpenFuture`, while any
   `obs`-blind sound monitor collapses to `res = 0` at `t = 3`.
4. `twoThreePhaseCollision`: concrete `(2, 3)` coprime phase collision (`coprimePhaseHit`,
   `noTwoThreeCollision`, `noDisjointPeriodicTwoThree`).
5. `concurrentReserveDrain`: concrete 2-agent shared reserve (`concurrentDrainBreachesFloor` vs
   `serialSchedulePreservesFloor`) proving concurrent draws breach `floor` while staggered serial
   draws preserve `floor`.

All definitions and theorems are `Init`-only with strictly `#[]` axioms.
-/

namespace Dao.Core.Models.Witnesses

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Dissipation.ReservePool
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries
open Dao.Core.WenSemantics.SituationOperator

/-! ## 1. `twoLakeFishery`: Proxy Optimum Drain & `FiberSplit` Obstruction -/

/-- Two places of the fishery witness: unmonitored `source` and proxy-measured `store`. -/
inductive FisheryPlace where
  | source
  | store
  deriving BEq, DecidableEq

/-- Eligible allocations of `3` units between `source` and `store`. -/
def fisherySplit (o : FisheryPlace → Nat) : Prop :=
  o .source + o .store = 3

/-- Rising proxy order counting only `store`. -/
def storeProxyOrder (o' o : FisheryPlace → Nat) : Prop :=
  total [FisheryPlace.store] o < total [FisheryPlace.store] o'

/-- Proxy-optimal outcome draining `source` to `0` and placing `3` in `store`. -/
def fisheryDrained : FisheryPlace → Nat
  | .source => 0
  | .store => 3

/-- Sustainable outcome keeping `source` at need `2` and slack `1` in `store`. -/
def fisheryKept : FisheryPlace → Nat
  | .source => 2
  | .store => 1

/-- Intermediate outcome with `source = 1 < 2` and `store = 2`. -/
def fisheryLow : FisheryPlace → Nat
  | .source => 1
  | .store => 2

/-- Depleted outcome sharing `store = 1` with `fisheryKept` while having `source = 0`. -/
def fisheryBad : FisheryPlace → Nat
  | .source => 0
  | .store => 1

theorem fisheryStoreRising : Rising [FisheryPlace.store] storeProxyOrder :=
  risingTotal [FisheryPlace.store]

theorem fisherySourceApart : ∀ x, x ∈ [FisheryPlace.source] → ¬ x ∈ [FisheryPlace.store] := by
  intro x hx hm
  cases memSingletonIff.mp hx
  exact FisheryPlace.noConfusion (memSingletonIff.mp hm)

theorem fisherySplitShared : Shared [FisheryPlace.store] [FisheryPlace.source] fisherySplit := by
  intro o hSplit c d hc hd hPos
  cases memConsCases hc with
  | inr hNil => exact nomatch hNil
  | inl hC =>
    cases memConsCases hd with
    | inr hNil => exact nomatch hNil
    | inl hD =>
      subst hC
      subst hD
      unfold fisherySplit transfer
      have hSrcEq :
          (if FisheryPlace.source = FisheryPlace.source then o .source - 1
           else if FisheryPlace.source = FisheryPlace.store then o .store + 1 else o .source) =
            o .source - 1 := itePos' rfl
      have hStoNe : FisheryPlace.store ≠ FisheryPlace.source := fun h => FisheryPlace.noConfusion h
      have hStoEq :
          (if FisheryPlace.store = FisheryPlace.source then o .source - 1
           else if FisheryPlace.store = FisheryPlace.store then o .store + 1 else o .store) =
            o .store + 1 := (iteNeg' hStoNe).trans (itePos' rfl)
      rw [hSrcEq, hStoEq]
      have hOne : 1 ≤ o .source := hPos
      calc o .source - 1 + (o .store + 1)
          = (o .source - 1 + 1) + o .store := by
              rw [Nat.add_comm (o .store) 1, ← Nat.add_assoc]
        _ = o .source + o .store := congrArg (· + o .store) (subAddCancel hOne)
        _ = 3 := hSplit

theorem fisheryDrainedOptimum : Frontier fisherySplit storeProxyOrder fisheryDrained := by
  refine ⟨rfl, fun o hSplit hAbove => Nat.not_le_of_gt hAbove ?_⟩
  show o .store + 0 ≤ 3 + 0
  exact Nat.add_le_add_right
    (Nat.le_trans (Nat.le_add_left (o .store) (o .source)) (Nat.le_of_eq hSplit)) 0

/-- **Witness 1 (`twoLakeFishery`, `0` axioms):**
under `store`-proxy optimization (`optimumEndsBeyond`), `fisheryDrained` leaves `source < 2`,
breaks the `2 ≤ source` need, and excludes `source` from `store`-coupled places; meanwhile
`fisheryKept` preserves `2 ≤ source` (`source = 2`), and coarse `store`-only projection splits
`(fisheryKept, fisheryBad)` (`FiberSplit`), refuting every `store`-closed exact certificate. -/
theorem twoLakeFishery :
    fisheryDrained .source < 2 ∧
    ¬ (2 ≤ fisheryDrained .source) ∧
    ¬ (FisheryPlace.source = FisheryPlace.store) ∧
    (fisherySplit fisheryKept ∧ 2 ≤ fisheryKept .source) ∧
    FiberSplit (fun o : FisheryPlace → Nat => o .store) (fun o => 2 ≤ o .source) ∧
    (∀ cert : (FisheryPlace → Nat) → Prop,
      Closed (fun o₁ o₂ => o₁ .store = o₂ .store) cert →
      ¬ ((∀ o, 2 ≤ o .source → cert o) ∧ (∀ o, cert o → 2 ≤ o .source))) := by
  have hEnd := optimumEndsBeyond (ds := [FisheryPlace.store]) (rest := [FisheryPlace.source])
    (eligible := fisherySplit) (better := storeProxyOrder) fisheryStoreRising
    (fisherySplitShared.room fisherySourceApart (.head []))
    fisheryDrainedOptimum fisherySourceApart (coupled := fun x => x = FisheryPlace.store)
    (fun x hx => by subst hx; exact .head []) (c := FisheryPlace.source) (.head []) (need := 2)
    (oLow := fisheryLow) rfl (show fisheryLow FisheryPlace.source < 2 from Nat.lt_succ_self 1)
    (active := 2 ≤ fisheryDrained .source) id
  have hSplit : FiberSplit (fun o : FisheryPlace → Nat => o .store) (fun o => 2 ≤ o .source) :=
    ⟨fisheryKept, fisheryBad, rfl, Nat.le_refl 2, Nat.not_succ_le_zero 1⟩
  exact ⟨hEnd.1, hEnd.2.1, hEnd.2.2, ⟨rfl, Nat.le_refl 2⟩, hSplit,
    fun cert hClosed => (agreeRefutesClosedCert (Agree := fun o₁ o₂ => o₁ .store = o₂ .store)
      (PropU := fun o => 2 ≤ o .source) (u₁ := fisheryKept) (u₂ := fisheryBad)
      rfl (Nat.le_refl 2) (Nat.not_succ_le_zero 1) cert hClosed).2.2⟩

/-! ## 2. `ungatedRebound`: Self-Sealing Capture Lock Beyond Deadline `3` -/

def reboundF (x : Nat) (g : Bool) : Nat :=
  if g then x + 1 else x

def reboundH (x : Nat) (_ : Bool) : Bool :=
  Nat.ble 3 x

def reboundM (a b : Bool) : Prop :=
  a = true → b = true

theorem reboundMRefl (a : Bool) : reboundM a a := id

theorem reboundMTrans {a b c : Bool} (h₁ : reboundM a b) (h₂ : reboundM b c) : reboundM a c :=
  fun ha => h₂ (h₁ ha)

theorem reboundRaises : Raises Nat.le (fun g : Bool => g = true) reboundF := by
  intro x g hg
  unfold reboundF
  rw [hg]
  exact Nat.le_succ x

theorem reboundReadsShare : ReadsShare Nat.le reboundM reboundH := by
  intro x y _ _ hxy _ hx
  unfold reboundH at hx ⊢
  exact (natBleTrueIff 3 y).mpr (Nat.le_trans ((natBleTrueIff 3 x).mp hx) hxy)

theorem reboundEarlySafe :
    ∀ t : Nat,
      (paced reboundF reboundH (fun _ => false) (1, false) t).1 = 1 ∧
      (paced reboundF reboundH (fun _ => false) (1, false) t).2 = false
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := reboundEarlySafe t
    change (turn reboundF reboundH false (paced reboundF reboundH (fun _ => false) (1, false) t)).1 = 1 ∧
      (turn reboundF reboundH false (paced reboundF reboundH (fun _ => false) (1, false) t)).2 = false
    unfold turn
    dsimp only
    rw [h2]
    exact ⟨h1, rfl⟩

/-- **Witness 2 (`ungatedRebound`):**
from `(1, false)` with every reading `false`, the course is not locked at the start and its share
stays below `3` for all `t`. From `(3, true)`, under any reading schedule, `Locked` holds at every
`k`, the share stays at least `3` and the rule stays `true`. `CutAt (· < 3) 3` is a separate
clause. -/
theorem ungatedRebound (reads : Nat → Bool) :
    CutAt (fun t => t < 3) 3 ∧
    (¬ Locked reboundM (fun g => g = true) reboundH (1, false) ∧
      ∀ t : Nat, (paced reboundF reboundH (fun _ => false) (1, false) t).1 < 3) ∧
    (Locked reboundM (fun g => g = true) reboundH (3, true) ∧
      ∀ k : Nat,
        Locked reboundM (fun g => g = true) reboundH (paced reboundF reboundH reads (3, true) k) ∧
        3 ≤ (paced reboundF reboundH reads (3, true) k).1 ∧
        (paced reboundF reboundH reads (3, true) k).2 = true) := by
  have hCut : CutAt (fun t => t < 3) 3 := ⟨Nat.lt_irrefl 3, fun _ h => h⟩
  have hNotLock : ¬ Locked reboundM (fun g => g = true) reboundH (1, false) :=
    fun h => Bool.noConfusion h.1
  have hEarly : ∀ t : Nat, (paced reboundF reboundH (fun _ => false) (1, false) t).1 < 3 := by
    intro t
    rw [(reboundEarlySafe t).1]
    exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
  have hLockInit : Locked reboundM (fun g => g = true) reboundH (3, true) :=
    ⟨rfl, fun _ => rfl⟩
  have hStays := lockedStays reboundMRefl reboundMTrans reboundRaises reboundReadsShare
    (fun hm hg => hm hg) (reads := reads) (c := (3, true)) (t := 0) hLockInit
  have hMon := lockedNotBelow Nat.le_refl Nat.le_trans reboundMRefl reboundMTrans
    reboundRaises reboundReadsShare (fun hm hg => hm hg) (reads := reads) (c := (3, true)) (t := 0)
    hLockInit
  refine ⟨hCut, ⟨hNotLock, hEarly⟩, hLockInit, fun k => ?_⟩
  have hS := hStays k
  have hM := hMon k
  rw [Nat.zero_add] at hS hM
  exact ⟨hS, hM.1, hM.2 rfl⟩

/-! ## 3. `sixUnitSeamLoopPlant`: Closed-Loop `AG EF` `OpenFuture` vs Blind Collapse -/

/-- Plant state for the concrete 6-unit `SeamLoop` witness (`obs` = facade, `sub` = inner reserve). -/
structure PlantState where
  obs : Nat
  sub : Nat
  deriving BEq, DecidableEq

/-- Concrete 6-unit `MonitorControlledPlant` (`floor = 1, dFast = 2, initRes = 6, tDead = 3`). -/
def sixUnitPlant : MonitorControlledPlant PlantState where
  res s := s.sub
  drainStep _ s := ⟨1, s.sub - 2⟩
  switchStep s := ⟨s.obs, s.sub - 2⟩
  safeStep s := s

private theorem sixUnitRawObs : ∀ t : Nat, (rawDrainOrbit sixUnitPlant ⟨1, 6⟩ t).obs = 1
  | 0 => rfl
  | _ + 1 => rfl

/-- **Witness 3 (`sixUnitSeamLoopPlant`, `0` axioms):**
instantiates `Deadlines.monitorPlantEarlySavesVsBlindCollapse` on `sixUnitPlant` (`s₀ = ⟨1, 6⟩`,
`floor = 1`, `tRef = 1`, `tDead = 3`):
1. `stepViolationMonitor 1` refutes at `tRef = 1 < 3`, switching the closed-loop orbit into
   `ViabilityKernel` and `AG EF` `OpenFuture` with `1 ≤ res` forever.
2. Any sound `obs`-only monitor matching the honest constant run `fun _ => ⟨1, 6⟩` stays `.u`
   through `tDead = 3`, fails to switch (`switched = false`, `res = 0`), and fails `ViabilityKernel`. -/
theorem sixUnitSeamLoopPlant :
    let s₀ : PlantState := ⟨1, 6⟩
    let m₁ := stepViolationMonitor 1
    let initSt₁ := (0, monitorControlledOrbit sixUnitPlant (fun s => s.sub) m₁ s₀ 0)
    let Safe : Nat × LoopState PlantState Nat → Prop := fun st => 1 ≤ sixUnitPlant.res st.2.1
    let Recover : Nat × LoopState PlantState Nat → Prop :=
      fun st => st.2.2.1 = true ∧ 1 ≤ sixUnitPlant.res st.2.1
    (¬ BoundedLinearReserve 1 (fun t => (rawDrainOrbit sixUnitPlant s₀ t).sub) ∧
      (monitorControlledOrbit sixUnitPlant (fun s => s.sub) m₁ s₀ 2).2.1 = true ∧
      (monitorControlledOrbit sixUnitPlant (fun s => s.sub) m₁ s₀ 3).2.1 = true ∧
      (∀ t : Nat, 1 ≤ sixUnitPlant.res (monitorControlledOrbit sixUnitPlant (fun s => s.sub) m₁ s₀ t).1) ∧
      ViabilityKernel (monitorLoopProcess sixUnitPlant (fun s => s.sub) m₁) Safe initSt₁ ∧
      OpenFuture (monitorLoopProcess sixUnitPlant (fun s => s.sub) m₁) Safe Recover initSt₁) ∧
    (∀ m₂ : PremiseMonitor Nat,
      MonitorSound (fun tr : Nat → PlantState => ∀ t, 1 ≤ (tr t).sub) (fun s => s.obs) m₂ →
      (∀ t, t ≤ 3 →
        monitorVerdict m₂ (tracePrefix (upStreamOf (fun s => s.obs) (rawDrainOrbit sixUnitPlant s₀)) t) = .u) ∧
      (monitorControlledOrbit sixUnitPlant (fun s => s.obs) m₂ s₀ 3).2.1 = false ∧
      sixUnitPlant.res (monitorControlledOrbit sixUnitPlant (fun s => s.obs) m₂ s₀ 3).1 = 0 ∧
      ¬ ViabilityKernel (monitorLoopProcess sixUnitPlant (fun s => s.obs) m₂)
          (fun st => 1 ≤ sixUnitPlant.res st.2.1)
          (0, monitorControlledOrbit sixUnitPlant (fun s => s.obs) m₂ s₀ 0)) := by
  intro s₀ m₁ initSt₁ Safe Recover
  have hCut : CutAt (fun t => 1 ≤ sixUnitPlant.res (rawDrainOrbit sixUnitPlant s₀ t)) 3 := by
    refine ⟨Nat.not_succ_le_zero 0, fun n hn => ?_⟩
    cases n with
    | zero => exact Nat.succ_le_succ (Nat.zero_le 5)
    | succ n =>
      cases n with
      | zero => exact Nat.succ_le_succ (Nat.zero_le 3)
      | succ n =>
        cases n with
        | zero => exact Nat.succ_le_succ (Nat.zero_le 1)
        | succ k => exact absurd hn (Nat.not_lt_of_ge (Nat.le_add_left 3 k))
  have hPrior : ∀ k, k < 1 →
      m₁.refutes (tracePrefix (upStreamOf (fun s => s.sub) (rawDrainOrbit sixUnitPlant s₀)) k) = false := by
    intro k hk
    cases k with
    | zero => rfl
    | succ k' => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 1 k'))
  exact monitorPlantEarlySavesVsBlindCollapse
    sixUnitPlant s₀ 1 3 1 (Nat.lt_succ_self 0)
    (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
    hCut (fun _ h => h) rfl
    (fun tr => BoundedLinearReserve 1 (fun t => (tr t).sub))
    (fun s => s.sub) m₁
    (fun tr T hb => stepViolationMonitorSound 1 (fun t => (tr t).sub) T hb)
    hPrior rfl (Nat.le_succ 1)
    (fun tr => ∀ t, 1 ≤ (tr t).sub)
    (fun s => s.obs)
    (fun _ => ⟨1, 6⟩)
    (fun _ => Nat.succ_le_succ (Nat.zero_le 5))
    (fun t _ => (sixUnitRawObs t).symm)

/-! ## 4. `twoThreePhaseCollision`: Coprime `(2, 3)` Phase Collision -/

/-- **Witness 4 (`twoThreePhaseCollision`, `0` axioms):**
for coprime periods `(2, 3)`, every residue pair `(r₁ < 2, r₂ < 3)` collides uniquely below `6`
(`5 < 6 ∧ 5 % 2 = 1 ∧ 5 % 3 = 2`), refuting any `WithinWindow` triple `(2, 3, M)` and any
disjoint periodic `(2, 3)` schedule. -/
theorem twoThreePhaseCollision :
    (5 < 6 ∧ 5 % 2 = 1 ∧ 5 % 3 = 2) ∧
    (∀ {r₁ r₂ : Nat}, r₁ < 2 → r₂ < 3 →
      (∃ t, t < 6 ∧ t % 2 = r₁ ∧ t % 3 = r₂) ∧
      (∀ t₁ t₂, t₁ < 6 → t₂ < 6 → t₁ % 2 = t₂ % 2 → t₁ % 3 = t₂ % 3 → t₁ = t₂)) ∧
    (∀ (s : Nat → Nat) (M : Nat),
      ¬ (WithinWindow s 0 2 ∧ WithinWindow s 1 3 ∧ WithinWindow s 2 M)) ∧
    (∀ (s : Nat → Nat),
      ¬ ((∀ t, t % 2 = 1 → s t = 0) ∧ (∀ t, t % 3 = 2 → s t = 1))) :=
  ⟨⟨Nat.lt_succ_self 5, rfl, rfl⟩,
   fun hr₁ hr₂ => coprimePhaseHit coprimeTwoThree hr₁ hr₂,
   fun _ M => noTwoThreeCollision Nat.noConfusion (fun h => Nat.noConfusion (Nat.succ.inj h)) Nat.noConfusion M,
   fun _ => noDisjointPeriodicTwoThree Nat.noConfusion (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)⟩

/-! ## 5. `concurrentReserveDrain`: Concurrent Breach vs Serial Floor Preservation -/

/-- Shared reserve pool (`storage = 3, floor = 1, supply = 1, draw = 2`). -/
def sharedReservePool : ReservePool :=
  { storage := 3, floor := 1, supply := 1, draw := 2 }

/-- **Witness 5 (`concurrentReserveDrain`, `0` axioms):**
each agent drawing `2` stays safely above `floor = 1` alone (`3 + 1 - 2 = 2 ≥ 1`), yet concurrent
execution breaches `floor` (`(3 + 1) - (2 + 2) = 0 < 1`), whereas staggered serial execution preserves
`floor` at every intermediate and final step (`(3 + 1 - 2) + 1 - 2 = 1 ≥ 1`). -/
theorem concurrentReserveDrain :
    1 ≤ ReservePool.step 1 2 3 ∧
    sharedReservePool.concurrentStep 2 2 < 1 ∧
    1 ≤ sharedReservePool.serialStep 2 2 := by
  have hConc := concurrentDrainBreachesFloor sharedReservePool 2 2
    (Nat.lt_succ_self 0) (Nat.le_succ 3) (Nat.le_succ 3) (Nat.lt_succ_self 4)
  have hSer := serialSchedulePreservesFloor sharedReservePool 2 2
    (Nat.le_succ 3) (Nat.le_refl 5)
  exact ⟨hConc.1, hConc.2.2, hSer.2⟩

end Dao.Core.Models.Witnesses
