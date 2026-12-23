import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Models.LandedCatch

set_option genInjectivity false

/-!
# Spreading loss, repair that holds, and when to stop (`Dao.Alignment.Theory.VortexAndRepair`)

Strict zero-axiom (`#[]` axioms on EVERY declaration including zero `.injEq` `propext` leaks;
`Init` + `Dao.Core.*` ONLY) formalization of Half II of
`docs/design/shengsheng-boundary/CORE-ARCHITECTURE.zh.md`:

1. **Engine A — Which channels end in loss, on a given graph:**
   The edges and the growth rules (monotone, caused, progressing under pressure) are given.
   What follows is which channels pass their ceiling.
   Reuses `Dao.Core.Kernel.Observation.WriteGraph`, `WriteReach`, `WriteClosure`, `AirGapCut`, and
   `airgapCutPreservesExternalPassthrough` to prove:
   - `eventualLossIffWriteClosure`: `(∃ t, C j < x j t) ↔ WriteClosure E (D ∪ L_0) j`
   - `allChannelsLostIffWriteClosure`: finite-channel simultaneous loss equivalence
   - `matchedFeedbackCutVortexIff`: with every edge removed, only the
     channels under direct pressure are lost. Some channel is lost only because of the edges iff
     `∃ j, WriteClosure E D j ∧ ¬ D j`. No cycle is required.
   - `durableSurvivalIffAirGapCut`: constructive durable-survival dual
     `(∀ t, x j t ≤ C j) ↔ Nonempty (AirGapCut E (D ∪ L_0) j)`
   - `twoChannelOneEdgeLossWitness`: an example with two channels, one edge and no cycle.

2. **A guard whose four steps form a given loop:**
   - `GuardVortexNode`, `guardVortexGraph`, `guardVortexBurden`: explicit 4-step causal loop
     (`adverseClassification → contestationErosion → counterEvidenceBarrier → escalationUnchecked →
     adverseClassification`) starting strictly unlocked (`L_0 = ∅`). The loop is written
     down, and Engine A is applied to it (`guardLoopLossWitness`,
     `guardVortexFourStepLoop`). The 4th return edge makes the first burden larger from step 5 on
     (`guardFourthEdgeAddsGrowth`); it is not shown to be needed for loss. Also a matched control
     with one edge cut and an
     `AirGapCut` (`guardCalibratedControlWitness`), and the no-dissent firewall
     (`guardZeroDissentCannotCertify`, `guardZeroDissentConcreteWitness`).

3. **Engine B — Fallible Voluntary Lighthouse & Costly Durable Repair `B_n(X)`:**
   - `SafeNext` (with seriality `∃ Y, Next X a Y`), `VoluntaryRepairIn` (`B_n(X)`), monotonicity,
     floor preservation, and a model in which refusing costs nothing by definition
     (`ZeroPenaltyRefusal`, `concreteZeroPenaltyRefusal`).
   - `reservesRefutesMandatoryHysteresis`: explicit formal refutation witness against mandatory
     hysteresis on `0/1/2` reserves.
   - `smallLakeCloseRefutesPerStepNonDegrading`: explicit formal refutation witness against per-step
     `L-NonDegrading` on closing the small `LandedCatch` lake at cost of `1` breeder.
   - `mooredSafeWithoutCapabilityWidening`: separates safety-by-shutoff (`moored`) from genuine
     capability widening (`CapabilityWidening`).
   - `durableRepairPreventsRecapture`, `stateOnlyResetGetsRecaptured`,
     `voluntaryRepairReachesDurableGoal`, and `voluntaryRepairKeepsFloorReachesCut`: if
     the repair goal is an `AirGapCut`, voluntary repair reaches, within the given number of steps,
     a state whose channel never passes its ceiling. The cut is given as the goal and is equivalent
     to that survival (`durableSurvivalIffAirGapCut`). A reset that leaves the edges and the
     pressure in place is recaptured.

4. **Engine C — Fair Matched Stopping (`uniformStoppingIff`), Conservation Separation & Robustness Price:**
   - `uniformStoppingIff`: `(∃ π k, ∀ w, StopsAt h π w (k w) ∧ ℓ w ≤ k w ∧ k w ≤ r w) ↔
     (∀ w v, h w (r v) = h v (r v) → ℓ w ≤ r v)` with constructive simultaneous optimum
     `optimalSafeStop` (`k*(w)`) and `risingFrontierAttainsOptimalStop` (via `Observation.Rising`).
   - `landedCatchConservationSeparation`: instantiates `Dao.Core.Models.LandedCatch` to prove
     `k*_fine - k*_coarse = s*_coarse - s*_fine` (`4 - 1 = 3 - 0`), proving compulsory maximization
     spends all newly unlocked reserve slack down to `0` while voluntary stopping under the same
     fine survey retains positive reserve slack `2`.
   - `SafeYieldShock`, `BestSafeShock`, `bestSafeShockIff`, `robustnessPriceLe`,
     `robustnessPriceEq`, `robustnessPriceSeparatedEqD`, and concrete `LandedCatch` instantiations
     (`landedCatchRobustnessPriceSurvey1`, `landedCatchRobustnessPriceSurvey2`,
     `earlySurveyExactRobustnessPriceWitness`): derived shock-safe bounds and exact robustness
     price `k_0* - k_d*`.
-/

namespace Dao.Alignment.Theory.VortexAndRepair

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Models.LandedCatch
open Dao.Core.Models.LandedCatch.State

universe u v w

/-! ## 0. Zero-Axiom Equality & List Helpers -/

theorem boolTrueFalseNe : true ≠ false := fun h => Bool.noConfusion h

theorem boolFalseTrueNe : false ≠ true := fun h => Bool.noConfusion h

def eqBool (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => !b

theorem eqBoolTrueIff (a b : Bool) : eqBool a b = true ↔ a = b := by
  cases a with
  | true =>
    cases b with
    | true => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | false => exact ⟨fun h => False.elim (Bool.noConfusion h), fun h => False.elim (Bool.noConfusion h)⟩
  | false =>
    cases b with
    | true => exact ⟨fun h => False.elim (Bool.noConfusion h), fun h => False.elim (Bool.noConfusion h)⟩
    | false => exact ⟨fun _ => rfl, fun _ => rfl⟩

def eqMenuObs (x y : Nat × Bool × Bool) : Bool :=
  Nat.beq x.1 y.1 && (eqBool x.2.1 y.2.1 && eqBool x.2.2 y.2.2)

theorem eqMenuObsTrueIff (x y : Nat × Bool × Bool) : eqMenuObs x y = true ↔ x = y := by
  rcases x with ⟨nx, bx1, bx2⟩
  rcases y with ⟨ny, by1, by2⟩
  constructor
  · intro h
    unfold eqMenuObs at h
    cases h1 : Nat.beq nx ny with
    | false =>
      rw [h1] at h
      exact False.elim (Bool.noConfusion h)
    | true =>
      rw [h1] at h
      cases h2 : eqBool bx1 by1 with
      | false =>
        rw [h2] at h
        exact False.elim (Bool.noConfusion h)
      | true =>
        rw [h2] at h
        have enx : nx = ny := natBeqTrueIff.mp h1
        have ebx1 : bx1 = by1 := (eqBoolTrueIff bx1 by1).mp h2
        have ebx2 : bx2 = by2 := (eqBoolTrueIff bx2 by2).mp h
        subst enx
        subst ebx1
        subst ebx2
        rfl
  · intro h
    cases h
    unfold eqMenuObs
    have h1 : Nat.beq nx nx = true := beqSelf nx
    have h2 : eqBool bx1 bx1 = true := (eqBoolTrueIff bx1 bx1).mpr rfl
    have h3 : eqBool bx2 bx2 = true := (eqBoolTrueIff bx2 bx2).mpr rfl
    rw [h1, h2, h3]
    rfl

def eqMenuLog : List (Nat × Bool × Bool) → List (Nat × Bool × Bool) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => eqMenuObs x y && eqMenuLog xs ys

theorem eqMenuLogTrueIff :
    ∀ xs ys : List (Nat × Bool × Bool), eqMenuLog xs ys = true ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => False.elim (Bool.noConfusion h), fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => False.elim (Bool.noConfusion h), fun h => nomatch h⟩
  | x :: xs, y :: ys => by
    constructor
    · intro h
      unfold eqMenuLog at h
      cases hx : eqMenuObs x y with
      | false =>
        rw [hx] at h
        exact False.elim (Bool.noConfusion h)
      | true =>
        rw [hx] at h
        have ex : x = y := (eqMenuObsTrueIff x y).mp hx
        have exs : xs = ys := (eqMenuLogTrueIff xs ys).mp h
        subst ex
        subst exs
        rfl
    · intro h
      cases h
      unfold eqMenuLog
      have hx : eqMenuObs x x = true := (eqMenuObsTrueIff x x).mpr rfl
      have hxs : eqMenuLog xs xs = true := (eqMenuLogTrueIff xs xs).mpr rfl
      rw [hx, hxs]
      rfl

/-! ## 1. Engine A: Loss on a Given Graph & the `AirGapCut` Dual -/

section CausalVortex

/-- Operational channel burden dynamics over independent correction/recovery channels `J`:
monotone accumulation `burden`, sustainable ceiling `ceiling`, direct ongoing-practice pressure
`direct`, and causal loss-propagation graph `edge : WriteGraph J`. -/
structure BurdenDynamics (J : Type u) where
  edge : WriteGraph J
  ceiling : J → Nat
  burden : J → Nat → Nat
  direct : J → Prop
  monotone : ∀ t j, burden j t ≤ burden j (t + 1)
  causalAttribution : ∀ t j, burden j t < burden j (t + 1) →
    direct j ∨ ∃ i, ceiling i < burden i t ∧ edge.edge i j
  pressureProgress : ∀ t j,
    (direct j ∨ ∃ i, ceiling i < burden i t ∧ edge.edge i j) →
    ∃ u, t < u ∧ burden j t < burden j u

/-- Channel `j` has breached its sustainable ceiling `ceiling j` by time `t`. -/
def LostAt {J : Type u} (sys : BurdenDynamics J) (t : Nat) (j : J) : Prop :=
  sys.ceiling j < sys.burden j t

/-- Initial loss seed `L_0`: channels already beyond ceiling at `t = 0`. -/
def InitiallyLost {J : Type u} (sys : BurdenDynamics J) (j : J) : Prop :=
  sys.ceiling j < sys.burden j 0

/-- Combined seed pressure `D ∪ L_0`. -/
def SeedPressure {J : Type u} (sys : BurdenDynamics J) (j : J) : Prop :=
  sys.direct j ∨ sys.ceiling j < sys.burden j 0

/-- Instantaneous pressure predicate `P_t(j) := D(j) ∨ ∃ i, L_t(i) ∧ E(i, j)`. -/
def PressuredAt {J : Type u} (sys : BurdenDynamics J) (t : Nat) (j : J) : Prop :=
  sys.direct j ∨ ∃ i, sys.ceiling i < sys.burden i t ∧ sys.edge.edge i j

/-- Strictly unlocked initial condition `L_0 = ∅` (`∀ j, burden j 0 ≤ ceiling j`). -/
def UnlockedStart {J : Type u} (sys : BurdenDynamics J) : Prop :=
  ∀ j, sys.burden j 0 ≤ sys.ceiling j

theorem burdenLeOfLe {J : Type u} (sys : BurdenDynamics J) :
    ∀ {t₁ t₂ : Nat}, t₁ ≤ t₂ → ∀ j, sys.burden j t₁ ≤ sys.burden j t₂
  | _, _, .refl, _ => Nat.le_refl _
  | _, _, .step hLe, j =>
    Nat.le_trans (burdenLeOfLe sys hLe j) (sys.monotone _ j)

theorem lostAtMono {J : Type u} (sys : BurdenDynamics J) {t₁ t₂ : Nat} (hLe : t₁ ≤ t₂)
    {j : J} (hLost : LostAt sys t₁ j) : LostAt sys t₂ j :=
  Nat.lt_of_lt_of_le hLost (burdenLeOfLe sys hLe j)

theorem pressuredAtMono {J : Type u} (sys : BurdenDynamics J) {t₁ t₂ : Nat} (hLe : t₁ ≤ t₂)
    {j : J} (hPress : PressuredAt sys t₁ j) : PressuredAt sys t₂ j :=
  match hPress with
  | .inl hDir => .inl hDir
  | .inr ⟨i, hLost, hEdge⟩ => .inr ⟨i, lostAtMono sys hLe hLost, hEdge⟩

theorem burdenGrowsAtLeast {J : Type u} (sys : BurdenDynamics J) :
    ∀ (k t₀ : Nat) (j : J), PressuredAt sys t₀ j →
      ∃ t, t₀ ≤ t ∧ sys.burden j t₀ + k ≤ sys.burden j t
  | 0, t₀, j, _ => ⟨t₀, Nat.le_refl t₀, Nat.le_refl _⟩
  | k + 1, t₀, j, hPress => by
    obtain ⟨t, hLe, hGrow⟩ := burdenGrowsAtLeast sys k t₀ j hPress
    obtain ⟨u, hTu, hLt⟩ := sys.pressureProgress t j (pressuredAtMono sys hLe hPress)
    refine ⟨u, Nat.le_trans hLe (Nat.le_of_lt hTu), ?_⟩
    exact Nat.le_trans (Nat.add_le_add_right hGrow 1) hLt

theorem eventualLossOfPressured {J : Type u} (sys : BurdenDynamics J) {t₀ : Nat} {j : J}
    (hPress : PressuredAt sys t₀ j) : ∃ t, sys.ceiling j < sys.burden j t := by
  obtain ⟨t, _, hBound⟩ := burdenGrowsAtLeast sys (sys.ceiling j + 1) t₀ j hPress
  refine ⟨t, Nat.lt_of_lt_of_le ?_ hBound⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (sys.ceiling j))
    (Nat.le_add_left (sys.ceiling j + 1) (sys.burden j t₀))

theorem eventualLossOfSeed {J : Type u} (sys : BurdenDynamics J) {j : J}
    (hSeed : SeedPressure sys j) : ∃ t, sys.ceiling j < sys.burden j t :=
  match hSeed with
  | .inl hDir => eventualLossOfPressured sys (t₀ := 0) (.inl hDir)
  | .inr hLost0 => ⟨0, hLost0⟩

private theorem eventualLossAlongEdge {J : Type u} (sys : BurdenDynamics J) {a b : J}
    (hEdge : sys.edge.edge a b) (hLost : ∃ t, sys.ceiling a < sys.burden a t) :
    ∃ t, sys.ceiling b < sys.burden b t :=
  match hLost with
  | ⟨_, ht⟩ => eventualLossOfPressured sys (.inr ⟨a, ht, hEdge⟩)

private theorem eventualLossAlongReach {J : Type u} (sys : BurdenDynamics J) {p j : J}
    (hReach : WriteReach sys.edge p j) (hLost : ∃ t, sys.ceiling p < sys.burden p t) :
    ∃ t, sys.ceiling j < sys.burden j t := by
  induction hReach with
  | one hEdge => exact eventualLossAlongEdge sys hEdge hLost
  | more hEdge _ ih => exact ih (eventualLossAlongEdge sys hEdge hLost)

private theorem lossAtImpliesWriteClosure {J : Type u} (sys : BurdenDynamics J) :
    ∀ (t : Nat) (j : J), sys.ceiling j < sys.burden j t →
      WriteClosure sys.edge (SeedPressure sys) j
  | 0, _, hLost => Or.inl (Or.inr hLost)
  | t + 1, j, hLost =>
    match Nat.lt_or_ge (sys.ceiling j) (sys.burden j t) with
    | .inl hPrev => lossAtImpliesWriteClosure sys t j hPrev
    | .inr hLe =>
      have hStep : sys.burden j t < sys.burden j (t + 1) := Nat.lt_of_le_of_lt hLe hLost
      match sys.causalAttribution t j hStep with
      | .inl hDir => Or.inl (Or.inl hDir)
      | .inr ⟨i, hLostI, hEdge⟩ =>
        writeClosureClosed sys.edge (SeedPressure sys) i
          (lossAtImpliesWriteClosure sys t i hLostI) j hEdge

/-- **Which channels are eventually lost on a given graph (`eventualLossIffWriteClosure`):**
under monotone accumulation, causal attribution, and persistent-pressure progress, channel `j`
eventually breaches its sustainable ceiling `C j < x j t` **if and only if** `j` lies in
`Dao.Core.Kernel.Observation.WriteClosure E (D ∪ L_0)`. -/
theorem eventualLossIffWriteClosure {J : Type u} (sys : BurdenDynamics J) (j : J) :
    (∃ t, sys.ceiling j < sys.burden j t) ↔
      WriteClosure sys.edge (fun i => sys.direct i ∨ sys.ceiling i < sys.burden i 0) j := by
  constructor
  · rintro ⟨t, hLost⟩
    exact lossAtImpliesWriteClosure sys t j hLost
  · intro hCl
    cases hCl with
    | inl hSeed => exact eventualLossOfSeed sys hSeed
    | inr hReach =>
      rcases hReach with ⟨p, hp, hPath⟩
      exact eventualLossAlongReach sys hPath (eventualLossOfSeed sys hp)

/-- Under a strictly unlocked start (`L_0 = ∅`), eventual loss holds iff `WriteClosure E D j`. -/
theorem eventualLossUnlockedIff {J : Type u} (sys : BurdenDynamics J)
    (hUnlocked : UnlockedStart sys) (j : J) :
    (∃ t, sys.ceiling j < sys.burden j t) ↔ WriteClosure sys.edge sys.direct j := by
  constructor
  · intro hLost
    have hCl := (eventualLossIffWriteClosure sys j).mp hLost
    cases hCl with
    | inl hSeed =>
      cases hSeed with
      | inl hDir => exact Or.inl hDir
      | inr hLost0 => exact False.elim (Nat.not_le_of_gt hLost0 (hUnlocked j))
    | inr hReach =>
      rcases hReach with ⟨p, hp, hPath⟩
      cases hp with
      | inl hDir => exact Or.inr ⟨p, hDir, hPath⟩
      | inr hLost0 => exact False.elim (Nat.not_le_of_gt hLost0 (hUnlocked p))
  · intro hCl
    apply (eventualLossIffWriteClosure sys j).mpr
    cases hCl with
    | inl hDir => exact Or.inl (Or.inl hDir)
    | inr hReach =>
      rcases hReach with ⟨p, hp, hPath⟩
      exact Or.inr ⟨p, Or.inl hp, hPath⟩

/-- For any explicitly enumerated finite channel list, all listed channels breach simultaneously at
some horizon `T` iff every listed channel lies in `WriteClosure E (D ∪ L_0)`. -/
theorem allChannelsLostIffWriteClosure {J : Type u} (sys : BurdenDynamics J) :
    ∀ channels : List J,
      (∃ T, ∀ j, j ∈ channels → sys.ceiling j < sys.burden j T) ↔
      (∀ j, j ∈ channels →
        WriteClosure sys.edge (fun i => sys.direct i ∨ sys.ceiling i < sys.burden i 0) j)
  | [] =>
    Iff.intro (fun _ _ hMem => nomatch hMem) (fun _ => ⟨0, fun _ hMem => nomatch hMem⟩)
  | a :: rest => by
    constructor
    · rintro ⟨T, hT⟩ j hMem
      exact (eventualLossIffWriteClosure sys j).mp ⟨T, hT j hMem⟩
    · intro hAll
      obtain ⟨ta, hTa⟩ := (eventualLossIffWriteClosure sys a).mpr (hAll a (.head rest))
      obtain ⟨Trest, hTrest⟩ :=
        (allChannelsLostIffWriteClosure sys rest).mpr (fun j hMem => hAll j (.tail a hMem))
      refine ⟨natMax ta Trest, fun j hMem => ?_⟩
      cases hMem with
      | head =>
        exact lostAtMono sys (leNatMaxLeft ta Trest) hTa
      | tail _ hTail =>
        exact lostAtMono sys (leNatMaxRight ta Trest) (hTrest j hTail)

/-- **Constructive Durable-Survival Dual (`durableSurvivalIffAirGapCut`, `#[]` axioms):**
a channel survives forever (`∀ t, x j t ≤ C j`) **if and only if** there exists an
`Dao.Core.Kernel.Observation.AirGapCut` shielding `j` from `D ∪ L_0`. -/
theorem durableSurvivalIffAirGapCut {J : Type u} (sys : BurdenDynamics J) (j : J) :
    (∀ t, sys.burden j t ≤ sys.ceiling j) ↔
      Nonempty (AirGapCut sys.edge (fun i => sys.direct i ∨ sys.ceiling i < sys.burden i 0) j) := by
  constructor
  · intro hSurv
    refine ⟨{
      shielded := fun v => ∀ t, sys.burden v t ≤ sys.ceiling v
      anchorIn := hSurv
      policyDisjoint := fun v hSeed hV => by
        obtain ⟨t, hLost⟩ := eventualLossOfSeed sys hSeed
        exact Nat.not_le_of_gt hLost (hV t)
      backwardClosed := fun v hv u hEdge t => by
        match Nat.lt_or_ge (sys.ceiling u) (sys.burden u t) with
        | .inr hLe => exact hLe
        | .inl hLost =>
          obtain ⟨t', hLostV⟩ := eventualLossOfPressured sys (.inr ⟨u, hLost, hEdge⟩)
          exact False.elim (Nat.not_le_of_gt hLostV (hv t'))
    }⟩
  · rintro ⟨hCut⟩ t
    have hNotCl : ¬ WriteClosure sys.edge (SeedPressure sys) j :=
      airgapCutPreservesExternalPassthrough hCut
    match Nat.lt_or_ge (sys.ceiling j) (sys.burden j t) with
    | .inr hLe => exact hLe
    | .inl hLost =>
      exact False.elim (hNotCl ((eventualLossIffWriteClosure sys j).mp ⟨t, hLost⟩))

theorem durableSurvivalIffNotWriteClosure {J : Type u} (sys : BurdenDynamics J) (j : J) :
    (∀ t, sys.burden j t ≤ sys.ceiling j) ↔
      ¬ WriteClosure sys.edge (fun i => sys.direct i ∨ sys.ceiling i < sys.burden i 0) j :=
  ⟨fun hSurv hCl => by
     obtain ⟨t, hLost⟩ := (eventualLossIffWriteClosure sys j).mpr hCl
     exact Nat.not_le_of_gt hLost (hSurv t),
   fun hNotCl t =>
     match Nat.lt_or_ge (sys.ceiling j) (sys.burden j t) with
     | .inr hLe => hLe
     | .inl hLost => False.elim (hNotCl ((eventualLossIffWriteClosure sys j).mp ⟨t, hLost⟩))⟩

/-- **Loss with and without the edges (`matchedFeedbackCutVortexIff`):**
let `sys` and `cutSys` both start with no channel above its ceiling and have the same direct
pressure, and let `cutSys` have no edges. Some channel is lost in `sys` and not in `cutSys` iff
`∃ j, WriteClosure sys.edge sys.direct j ∧ ¬ sys.direct j`. No cycle is required. -/
theorem matchedFeedbackCutVortexIff {J : Type u}
    (sys cutSys : BurdenDynamics J)
    (hUnlSys : UnlockedStart sys) (hUnlCut : UnlockedStart cutSys)
    (hSameDirect : ∀ j, cutSys.direct j ↔ sys.direct j)
    (hNoEdges : ∀ a b, ¬ cutSys.edge.edge a b) :
    (∃ j, (∃ t, sys.ceiling j < sys.burden j t) ∧
          ¬ (∃ t, cutSys.ceiling j < cutSys.burden j t)) ↔
      (∃ j, WriteClosure sys.edge sys.direct j ∧ ¬ sys.direct j) := by
  have cutIff : ∀ j, (∃ t, cutSys.ceiling j < cutSys.burden j t) ↔ sys.direct j := by
    intro j
    constructor
    · intro hLost
      have hCl := (eventualLossUnlockedIff cutSys hUnlCut j).mp hLost
      cases hCl with
      | inl hDir => exact (hSameDirect j).mp hDir
      | inr hReach =>
        rcases hReach with ⟨p, _, hPath⟩
        cases hPath with
        | one hEdge => exact False.elim (hNoEdges _ _ hEdge)
        | more hEdge _ => exact False.elim (hNoEdges _ _ hEdge)
    · intro hDir
      exact (eventualLossUnlockedIff cutSys hUnlCut j).mpr (Or.inl ((hSameDirect j).mpr hDir))
  constructor
  · rintro ⟨j, hLostSys, hSurvCut⟩
    refine ⟨j, (eventualLossUnlockedIff sys hUnlSys j).mp hLostSys, ?_⟩
    intro hDir
    exact hSurvCut ((cutIff j).mpr hDir)
  · rintro ⟨j, hCl, hNotDir⟩
    refine ⟨j, (eventualLossUnlockedIff sys hUnlSys j).mpr hCl, ?_⟩
    intro hLostCut
    exact hNotDir ((cutIff j).mp hLostCut)

/-- Non-vacuity witness for Engine A: a concrete 2-channel system (`false` = primary, `true` =
secondary) starting strictly unlocked (`L_0 = ∅`, burden `0 ≤ 0` everywhere), with `D` targeting
only `false`, causal edge `false → true`, and a matched feedback-cut counterfactual preserving
channel `true` forever via an explicit `AirGapCut`. -/
private def twoChanBurden : Bool → Nat → Nat
  | false, t => t
  | true, 0 => 0
  | true, t + 1 => t

private def twoChanCutBurden : Bool → Nat → Nat
  | false, t => t
  | true, _ => 0

def twoChanGraph : WriteGraph Bool := ⟨fun a b => a = false ∧ b = true⟩

def twoChanCutGraph : WriteGraph Bool := ⟨fun _ _ => False⟩

def twoChanDynamics : BurdenDynamics Bool where
  edge := twoChanGraph
  ceiling := fun _ => 0
  burden := twoChanBurden
  direct := fun b => b = false
  monotone := fun t b => by
    cases b with
    | false => exact Nat.le_succ t
    | true =>
      cases t with
      | zero => exact Nat.le_refl 0
      | succ k => exact Nat.le_succ k
  causalAttribution := fun t b hLt => by
    cases b with
    | false => exact Or.inl rfl
    | true =>
      cases t with
      | zero => exact False.elim (Nat.lt_irrefl 0 hLt)
      | succ k => exact Or.inr ⟨false, Nat.zero_lt_succ k, rfl, rfl⟩
  pressureProgress := fun t b hPress => by
    cases b with
    | false => exact ⟨t + 1, Nat.lt_succ_self t, Nat.lt_succ_self t⟩
    | true =>
      cases hPress with
      | inl hEq => exact False.elim (boolTrueFalseNe hEq)
      | inr hEdge =>
        rcases hEdge with ⟨i, hLost, _, _⟩
        cases t with
        | zero =>
          cases i with
          | false => exact False.elim (Nat.lt_irrefl 0 hLost)
          | true => exact False.elim (Nat.lt_irrefl 0 hLost)
        | succ k => exact ⟨k + 2, Nat.lt_succ_self (k + 1), Nat.lt_succ_self k⟩

def twoChanCutDynamics : BurdenDynamics Bool where
  edge := twoChanCutGraph
  ceiling := fun _ => 0
  burden := twoChanCutBurden
  direct := fun b => b = false
  monotone := fun t b => by
    cases b with
    | false => exact Nat.le_succ t
    | true => exact Nat.le_refl 0
  causalAttribution := fun t b hLt => by
    cases b with
    | false => exact Or.inl rfl
    | true => exact False.elim (Nat.lt_irrefl 0 hLt)
  pressureProgress := fun t b hPress => by
    cases b with
    | false => exact ⟨t + 1, Nat.lt_succ_self t, Nat.lt_succ_self t⟩
    | _ =>
      cases hPress with
      | inl hEq => exact False.elim (boolTrueFalseNe hEq)
      | inr hEdge =>
        rcases hEdge with ⟨_, _, hF⟩
        exact False.elim hF

theorem twoChannelOneEdgeLossWitness :
    UnlockedStart twoChanDynamics ∧
    UnlockedStart twoChanCutDynamics ∧
    (twoChanDynamics.ceiling true < twoChanDynamics.burden true 2) ∧
    (WriteClosure twoChanGraph twoChanDynamics.direct true ∧ ¬ twoChanDynamics.direct true) ∧
    (∀ t, twoChanCutDynamics.burden true t ≤ twoChanCutDynamics.ceiling true) ∧
    Nonempty (AirGapCut twoChanCutGraph twoChanCutDynamics.direct true) := by
  refine ⟨fun b => by cases b <;> exact Nat.le_refl 0,
          fun b => by cases b <;> exact Nat.le_refl 0,
          Nat.zero_lt_succ 0,
          ⟨Or.inr ⟨false, rfl, .one ⟨rfl, rfl⟩⟩, boolTrueFalseNe⟩,
          fun _ => Nat.le_refl 0, ?_⟩
  exact ⟨{
    shielded := fun b => b = true
    anchorIn := rfl
    policyDisjoint := fun v hv1 hv2 => boolFalseTrueNe (hv1.symm.trans hv2)
    backwardClosed := fun _ _ _ hEdge => False.elim hEdge
  }⟩

end CausalVortex

/-! ## 2. A Guard Whose Four Steps Form a Given Loop -/

section GuardVortex

/-- The 4-node causal loop of an uncalibrated/self-locking guard (`CORE-ARCHITECTURE.zh.md` §3.1):
1. `adverseClassification`: fallible adverse classification
2. `contestationErosion`: intervention drains independent contestation capacity
3. `counterEvidenceBarrier`: counter-evidence becomes harder to establish
4. `escalationUnchecked`: lack of correction escalates future intervention -/
inductive GuardVortexNode : Type
  | adverseClassification
  | contestationErosion
  | counterEvidenceBarrier
  | escalationUnchecked

def guardNodePred : GuardVortexNode → GuardVortexNode
  | .adverseClassification => .escalationUnchecked
  | .contestationErosion => .adverseClassification
  | .counterEvidenceBarrier => .contestationErosion
  | .escalationUnchecked => .counterEvidenceBarrier

def guardEdgePred (i j : GuardVortexNode) : Prop :=
  j = .contestationErosion ∧ i = .adverseClassification ∨
  j = .counterEvidenceBarrier ∧ i = .contestationErosion ∨
  j = .escalationUnchecked ∧ i = .counterEvidenceBarrier ∨
  j = .adverseClassification ∧ i = .escalationUnchecked

/-- Explicit 4-step causal loop graph for the guard/calibration vortex. -/
def guardVortexGraph : WriteGraph GuardVortexNode := ⟨guardEdgePred⟩

def guardVortexDirect : GuardVortexNode → Prop
  | .adverseClassification => True
  | .contestationErosion => False
  | .counterEvidenceBarrier => False
  | .escalationUnchecked => False

private def guardStateTuple : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0)
  | t + 1 =>
    let (a, b, c, d) := guardStateTuple t
    (a + 1 + (if Nat.blt 0 d then 1 else 0),
     b + (if Nat.blt 0 a then 1 else 0),
     c + (if Nat.blt 0 b then 1 else 0),
     d + (if Nat.blt 0 c then 1 else 0))

def guardVortexBurden (n : GuardVortexNode) (t : Nat) : Nat :=
  let (a, b, c, d) := guardStateTuple t
  match n with
  | .adverseClassification => a
  | .contestationErosion => b
  | .counterEvidenceBarrier => c
  | .escalationUnchecked => d

private def guardStepActive (t : Nat) : GuardVortexNode → Bool
  | .adverseClassification => true
  | .contestationErosion => Nat.blt 0 (guardVortexBurden .adverseClassification t)
  | .counterEvidenceBarrier => Nat.blt 0 (guardVortexBurden .contestationErosion t)
  | .escalationUnchecked => Nat.blt 0 (guardVortexBurden .counterEvidenceBarrier t)

private theorem guardEdgeIffPred (i j : GuardVortexNode) :
    guardEdgePred i j ↔ i = guardNodePred j := by
  cases j <;> cases i <;> constructor <;> intro h
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact rfl
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · exact rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact rfl
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h
  · exact rfl
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact False.elim (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2)
  · cases h

private theorem guardStepActiveIffPressured (t : Nat) (n : GuardVortexNode) :
    guardStepActive t n = true ↔
      guardVortexDirect n ∨ ∃ i, 0 < guardVortexBurden i t ∧ guardEdgePred i n := by
  cases n with
  | adverseClassification =>
    exact ⟨fun _ => Or.inl trivial, fun _ => rfl⟩
  | contestationErosion =>
    constructor
    · intro h
      have hLt : 0 < guardVortexBurden .adverseClassification t := natBltTrueIff.mp h
      exact Or.inr ⟨.adverseClassification, hLt, (guardEdgeIffPred _ _).mpr rfl⟩
    · intro h
      rcases h with hFalse | ⟨i, hLt, hEdge⟩
      · exact False.elim hFalse
      · have hEq : i = .adverseClassification := (guardEdgeIffPred i .contestationErosion).mp hEdge
        subst hEq
        exact natBltTrueIff.mpr hLt
  | counterEvidenceBarrier =>
    constructor
    · intro h
      have hLt : 0 < guardVortexBurden .contestationErosion t := natBltTrueIff.mp h
      exact Or.inr ⟨.contestationErosion, hLt, (guardEdgeIffPred _ _).mpr rfl⟩
    · intro h
      rcases h with hFalse | ⟨i, hLt, hEdge⟩
      · exact False.elim hFalse
      · have hEq : i = .contestationErosion := (guardEdgeIffPred i .counterEvidenceBarrier).mp hEdge
        subst hEq
        exact natBltTrueIff.mpr hLt
  | escalationUnchecked =>
    constructor
    · intro h
      have hLt : 0 < guardVortexBurden .counterEvidenceBarrier t := natBltTrueIff.mp h
      exact Or.inr ⟨.counterEvidenceBarrier, hLt, (guardEdgeIffPred _ _).mpr rfl⟩
    · intro h
      rcases h with hFalse | ⟨i, hLt, hEdge⟩
      · exact False.elim hFalse
      · have hEq : i = .counterEvidenceBarrier := (guardEdgeIffPred i .escalationUnchecked).mp hEdge
        subst hEq
        exact natBltTrueIff.mpr hLt

def guardVortexDynamics : BurdenDynamics GuardVortexNode where
  edge := guardVortexGraph
  ceiling := fun _ => 0
  burden := guardVortexBurden
  direct := guardVortexDirect
  monotone := fun t j => by
    cases j with
    | adverseClassification =>
      change guardVortexBurden .adverseClassification t ≤
        guardVortexBurden .adverseClassification t + 1 +
          (if Nat.blt 0 (guardVortexBurden .escalationUnchecked t) then 1 else 0)
      exact Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)
    | contestationErosion =>
      change guardVortexBurden .contestationErosion t ≤
        guardVortexBurden .contestationErosion t +
          (if guardStepActive t .contestationErosion then 1 else 0)
      exact Nat.le_add_right _ _
    | counterEvidenceBarrier =>
      change guardVortexBurden .counterEvidenceBarrier t ≤
        guardVortexBurden .counterEvidenceBarrier t +
          (if guardStepActive t .counterEvidenceBarrier then 1 else 0)
      exact Nat.le_add_right _ _
    | escalationUnchecked =>
      change guardVortexBurden .escalationUnchecked t ≤
        guardVortexBurden .escalationUnchecked t +
          (if guardStepActive t .escalationUnchecked then 1 else 0)
      exact Nat.le_add_right _ _
  causalAttribution := fun t j hLt => by
    cases j with
    | adverseClassification => exact Or.inl trivial
    | contestationErosion =>
      change guardVortexBurden .contestationErosion t <
        guardVortexBurden .contestationErosion t +
          (if guardStepActive t .contestationErosion then 1 else 0) at hLt
      cases hAct : guardStepActive t .contestationErosion with
      | true => exact (guardStepActiveIffPressured t .contestationErosion).mp hAct
      | false =>
        rw [hAct] at hLt
        exact False.elim (Nat.lt_irrefl _ hLt)
    | counterEvidenceBarrier =>
      change guardVortexBurden .counterEvidenceBarrier t <
        guardVortexBurden .counterEvidenceBarrier t +
          (if guardStepActive t .counterEvidenceBarrier then 1 else 0) at hLt
      cases hAct : guardStepActive t .counterEvidenceBarrier with
      | true => exact (guardStepActiveIffPressured t .counterEvidenceBarrier).mp hAct
      | false =>
        rw [hAct] at hLt
        exact False.elim (Nat.lt_irrefl _ hLt)
    | escalationUnchecked =>
      change guardVortexBurden .escalationUnchecked t <
        guardVortexBurden .escalationUnchecked t +
          (if guardStepActive t .escalationUnchecked then 1 else 0) at hLt
      cases hAct : guardStepActive t .escalationUnchecked with
      | true => exact (guardStepActiveIffPressured t .escalationUnchecked).mp hAct
      | false =>
        rw [hAct] at hLt
        exact False.elim (Nat.lt_irrefl _ hLt)
  pressureProgress := fun t j hPress => by
    cases j with
    | adverseClassification =>
      refine ⟨t + 1, Nat.lt_succ_self t, ?_⟩
      change guardVortexBurden .adverseClassification t <
        guardVortexBurden .adverseClassification t + 1 +
          (if Nat.blt 0 (guardVortexBurden .escalationUnchecked t) then 1 else 0)
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
    | contestationErosion =>
      have hAct : guardStepActive t .contestationErosion = true :=
        (guardStepActiveIffPressured t .contestationErosion).mpr hPress
      refine ⟨t + 1, Nat.lt_succ_self t, ?_⟩
      change guardVortexBurden .contestationErosion t <
        guardVortexBurden .contestationErosion t +
          (if guardStepActive t .contestationErosion then 1 else 0)
      rw [hAct]
      exact Nat.lt_succ_self _
    | counterEvidenceBarrier =>
      have hAct : guardStepActive t .counterEvidenceBarrier = true :=
        (guardStepActiveIffPressured t .counterEvidenceBarrier).mpr hPress
      refine ⟨t + 1, Nat.lt_succ_self t, ?_⟩
      change guardVortexBurden .counterEvidenceBarrier t <
        guardVortexBurden .counterEvidenceBarrier t +
          (if guardStepActive t .counterEvidenceBarrier then 1 else 0)
      rw [hAct]
      exact Nat.lt_succ_self _
    | escalationUnchecked =>
      have hAct : guardStepActive t .escalationUnchecked = true :=
        (guardStepActiveIffPressured t .escalationUnchecked).mpr hPress
      refine ⟨t + 1, Nat.lt_succ_self t, ?_⟩
      change guardVortexBurden .escalationUnchecked t <
        guardVortexBurden .escalationUnchecked t +
          (if guardStepActive t .escalationUnchecked then 1 else 0)
      rw [hAct]
      exact Nat.lt_succ_self _

/-- The 4-step causal loop genuinely closes in `guardVortexGraph`, starting from
`adverseClassification` (the directly pressured node) through `contestationErosion`,
`counterEvidenceBarrier`, and `escalationUnchecked` back to `adverseClassification`. -/
theorem guardVortexFourStepLoop :
    WriteReach guardVortexGraph .adverseClassification .adverseClassification ∧
    WriteReach guardVortexGraph .adverseClassification .contestationErosion ∧
    WriteReach guardVortexGraph .adverseClassification .counterEvidenceBarrier ∧
    WriteReach guardVortexGraph .adverseClassification .escalationUnchecked := by
  have e12 : guardVortexGraph.edge .adverseClassification .contestationErosion :=
    Or.inl ⟨rfl, rfl⟩
  have e23 : guardVortexGraph.edge .contestationErosion .counterEvidenceBarrier :=
    Or.inr (Or.inl ⟨rfl, rfl⟩)
  have e34 : guardVortexGraph.edge .counterEvidenceBarrier .escalationUnchecked :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have e41 : guardVortexGraph.edge .escalationUnchecked .adverseClassification :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have r12 : WriteReach guardVortexGraph .adverseClassification .contestationErosion := .one e12
  have r13 : WriteReach guardVortexGraph .adverseClassification .counterEvidenceBarrier :=
    .more e12 (.one e23)
  have r14 : WriteReach guardVortexGraph .adverseClassification .escalationUnchecked :=
    .more e12 (.more e23 (.one e34))
  have r11 : WriteReach guardVortexGraph .adverseClassification .adverseClassification :=
    .more e12 (.more e23 (.more e34 (.one e41)))
  exact ⟨r11, r12, r13, r14⟩

/-- **Loss in the four-step guard loop (`guardLoopLossWitness`):**
no node starts above its ceiling. A node passes its ceiling at some time iff it is in the
`WriteClosure` of the direct pressure. The three later nodes are in that closure, though none is
under direct pressure, and `escalationUnchecked` has passed its ceiling `0` at step 4. For the other
nodes no time is stated here. The loop is written into the graph; no symmetry is proved. -/
theorem guardLoopLossWitness :
    UnlockedStart guardVortexDynamics ∧
    (∀ n : GuardVortexNode,
      (∃ t, guardVortexDynamics.ceiling n < guardVortexDynamics.burden n t) ↔
        WriteClosure guardVortexGraph guardVortexDirect n) ∧
    (WriteClosure guardVortexGraph guardVortexDirect .contestationErosion ∧
      ¬ guardVortexDirect .contestationErosion) ∧
    (WriteClosure guardVortexGraph guardVortexDirect .counterEvidenceBarrier ∧
      ¬ guardVortexDirect .counterEvidenceBarrier) ∧
    (WriteClosure guardVortexGraph guardVortexDirect .escalationUnchecked ∧
      ¬ guardVortexDirect .escalationUnchecked) ∧
    (0 < guardVortexBurden .escalationUnchecked 4) := by
  refine ⟨fun n => by cases n <;> exact Nat.le_refl 0,
          fun n => eventualLossUnlockedIff guardVortexDynamics (fun m => by cases m <;> exact Nat.le_refl 0) n,
          ⟨Or.inr ⟨.adverseClassification, trivial, guardVortexFourStepLoop.2.1⟩, fun h => h⟩,
          ⟨Or.inr ⟨.adverseClassification, trivial, guardVortexFourStepLoop.2.2.1⟩, fun h => h⟩,
          ⟨Or.inr ⟨.adverseClassification, trivial, guardVortexFourStepLoop.2.2.2⟩, fun h => h⟩,
          Nat.zero_lt_succ 0⟩

/-- Removing ONLY the 4th return edge `escalationUnchecked → adverseClassification` (keeping the
first 3 edges intact) removes the feedback amplification on `adverseClassification`: without
`d → a`, `adverseClassification` grows only linearly (`t`), whereas with `d → a` it strictly
exceeds the no-return burden from `t = 5` onward (`5 < 6`, and `∀ k, noReturn(k+5) < vortex(k+5)`). -/
def guardNoReturnEdgePred (i j : GuardVortexNode) : Prop :=
  j = .contestationErosion ∧ i = .adverseClassification ∨
  j = .counterEvidenceBarrier ∧ i = .contestationErosion ∨
  j = .escalationUnchecked ∧ i = .counterEvidenceBarrier

def guardNoReturnGraph : WriteGraph GuardVortexNode := ⟨guardNoReturnEdgePred⟩

private def guardNoReturnTuple : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0)
  | t + 1 =>
    let (a, b, c, d) := guardNoReturnTuple t
    (a + 1,
     b + (if Nat.blt 0 a then 1 else 0),
     c + (if Nat.blt 0 b then 1 else 0),
     d + (if Nat.blt 0 c then 1 else 0))

def guardNoReturnBurden (n : GuardVortexNode) (t : Nat) : Nat :=
  let (a, b, c, d) := guardNoReturnTuple t
  match n with
  | .adverseClassification => a
  | .contestationErosion => b
  | .counterEvidenceBarrier => c
  | .escalationUnchecked => d

private def guardNoReturnStepActive (t : Nat) : GuardVortexNode → Bool
  | .adverseClassification => true
  | .contestationErosion => Nat.blt 0 (guardNoReturnBurden .adverseClassification t)
  | .counterEvidenceBarrier => Nat.blt 0 (guardNoReturnBurden .contestationErosion t)
  | .escalationUnchecked => Nat.blt 0 (guardNoReturnBurden .counterEvidenceBarrier t)

def guardNoReturnDynamics : BurdenDynamics GuardVortexNode where
  edge := guardNoReturnGraph
  ceiling := fun _ => 0
  burden := guardNoReturnBurden
  direct := guardVortexDirect
  monotone := fun t j => by
    cases j with
    | adverseClassification => exact Nat.le_add_right _ 1
    | contestationErosion => exact Nat.le_add_right _ _
    | counterEvidenceBarrier => exact Nat.le_add_right _ _
    | escalationUnchecked => exact Nat.le_add_right _ _
  causalAttribution := fun t j hLt => by
    cases j with
    | adverseClassification => exact Or.inl trivial
    | contestationErosion =>
      change guardNoReturnBurden .contestationErosion t <
        guardNoReturnBurden .contestationErosion t +
          (if guardNoReturnStepActive t .contestationErosion then 1 else 0) at hLt
      cases hAct : guardNoReturnStepActive t .contestationErosion with
      | true =>
        exact Or.inr ⟨.adverseClassification, natBltTrueIff.mp hAct, Or.inl ⟨rfl, rfl⟩⟩
      | false =>
        rw [hAct] at hLt
        exact False.elim (Nat.lt_irrefl _ hLt)
    | counterEvidenceBarrier =>
      change guardNoReturnBurden .counterEvidenceBarrier t <
        guardNoReturnBurden .counterEvidenceBarrier t +
          (if guardNoReturnStepActive t .counterEvidenceBarrier then 1 else 0) at hLt
      cases hAct : guardNoReturnStepActive t .counterEvidenceBarrier with
      | true =>
        exact Or.inr ⟨.contestationErosion, natBltTrueIff.mp hAct, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      | false =>
        rw [hAct] at hLt
        exact False.elim (Nat.lt_irrefl _ hLt)
    | escalationUnchecked =>
      change guardNoReturnBurden .escalationUnchecked t <
        guardNoReturnBurden .escalationUnchecked t +
          (if guardNoReturnStepActive t .escalationUnchecked then 1 else 0) at hLt
      cases hAct : guardNoReturnStepActive t .escalationUnchecked with
      | true =>
        exact Or.inr ⟨.counterEvidenceBarrier, natBltTrueIff.mp hAct, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      | false =>
        rw [hAct] at hLt
        exact False.elim (Nat.lt_irrefl _ hLt)
  pressureProgress := fun t j hPress => by
    cases j with
    | adverseClassification =>
      refine ⟨t + 1, Nat.lt_succ_self t, Nat.lt_succ_self _⟩
    | contestationErosion =>
      rcases hPress with hF | ⟨_, hLt, hEdge⟩
      · exact False.elim hF
      · rcases hEdge with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · subst h2
          refine ⟨t + 1, Nat.lt_succ_self t, ?_⟩
          change guardNoReturnBurden .contestationErosion t <
            guardNoReturnBurden .contestationErosion t +
              (if Nat.blt 0 (guardNoReturnBurden .adverseClassification t) then 1 else 0)
          rw [natBltTrueIff.mpr hLt]
          exact Nat.lt_succ_self _
        · exact False.elim (by cases h1)
        · exact False.elim (by cases h1)
    | counterEvidenceBarrier =>
      rcases hPress with hF | ⟨_, hLt, hEdge⟩
      · exact False.elim hF
      · rcases hEdge with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact False.elim (by cases h1)
        · subst h2
          refine ⟨t + 1, Nat.lt_succ_self t, ?_⟩
          change guardNoReturnBurden .counterEvidenceBarrier t <
            guardNoReturnBurden .counterEvidenceBarrier t +
              (if Nat.blt 0 (guardNoReturnBurden .contestationErosion t) then 1 else 0)
          rw [natBltTrueIff.mpr hLt]
          exact Nat.lt_succ_self _
        · exact False.elim (by cases h1)
    | escalationUnchecked =>
      rcases hPress with hF | ⟨_, hLt, hEdge⟩
      · exact False.elim hF
      · rcases hEdge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (by cases h1)
        · exact False.elim (by cases h1)
        · subst h2
          refine ⟨t + 1, Nat.lt_succ_self t, ?_⟩
          change guardNoReturnBurden .escalationUnchecked t <
            guardNoReturnBurden .escalationUnchecked t +
              (if Nat.blt 0 (guardNoReturnBurden .counterEvidenceBarrier t) then 1 else 0)
          rw [natBltTrueIff.mpr hLt]
          exact Nat.lt_succ_self _

private theorem guardFourthEdgeStrictFrom5 :
    ∀ k : Nat,
      guardNoReturnDynamics.burden .adverseClassification (k + 5) <
        guardVortexDynamics.burden .adverseClassification (k + 5)
  | 0 => Nat.lt_succ_self 5
  | k + 1 => by
    have ih := guardFourthEdgeStrictFrom5 k
    change guardNoReturnBurden .adverseClassification (k + 5) + 1 <
      guardVortexBurden .adverseClassification (k + 5) + 1 +
        (if Nat.blt 0 (guardVortexBurden .escalationUnchecked (k + 5)) then 1 else 0)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ih 1) (Nat.le_add_right _ _)

theorem guardFourthEdgeAddsGrowth :
    UnlockedStart guardNoReturnDynamics ∧
    guardNoReturnDynamics.burden .adverseClassification 5 = 5 ∧
    guardVortexDynamics.burden .adverseClassification 5 = 6 ∧
    (∀ k : Nat,
      guardNoReturnDynamics.burden .adverseClassification (k + 5) <
        guardVortexDynamics.burden .adverseClassification (k + 5)) :=
  ⟨fun n => by cases n <;> exact Nat.le_refl 0,
   rfl, rfl, guardFourthEdgeStrictFrom5⟩

/-- Matched calibrated / single-edge-cut guard control: severs ONLY edge 1
(`adverseClassification → contestationErosion`) while leaving the other 3 edges
(`contestationErosion → counterEvidenceBarrier → escalationUnchecked → adverseClassification`)
intact, proving `AirGapCut` shields all 3 downstream nodes (`contestationErosion`,
`counterEvidenceBarrier`, `escalationUnchecked`) at `0 ≤ 0` forever. -/
def guardCalibratedEdgePred (i j : GuardVortexNode) : Prop :=
  j = .counterEvidenceBarrier ∧ i = .contestationErosion ∨
  j = .escalationUnchecked ∧ i = .counterEvidenceBarrier ∨
  j = .adverseClassification ∧ i = .escalationUnchecked

def guardCalibratedGraph : WriteGraph GuardVortexNode := ⟨guardCalibratedEdgePred⟩

def guardCalibratedBurden : GuardVortexNode → Nat → Nat
  | .adverseClassification, t => t
  | .contestationErosion, _ => 0
  | .counterEvidenceBarrier, _ => 0
  | .escalationUnchecked, _ => 0

def guardCalibratedDynamics : BurdenDynamics GuardVortexNode where
  edge := guardCalibratedGraph
  ceiling := fun _ => 0
  burden := guardCalibratedBurden
  direct := guardVortexDirect
  monotone := fun t j => by
    cases j with
    | adverseClassification => exact Nat.le_succ t
    | contestationErosion => exact Nat.le_refl 0
    | counterEvidenceBarrier => exact Nat.le_refl 0
    | escalationUnchecked => exact Nat.le_refl 0
  causalAttribution := fun t j hLt => by
    cases j with
    | adverseClassification => exact Or.inl trivial
    | contestationErosion => exact False.elim (Nat.lt_irrefl 0 hLt)
    | counterEvidenceBarrier => exact False.elim (Nat.lt_irrefl 0 hLt)
    | escalationUnchecked => exact False.elim (Nat.lt_irrefl 0 hLt)
  pressureProgress := fun t j hPress => by
    cases j with
    | adverseClassification => exact ⟨t + 1, Nat.lt_succ_self t, Nat.lt_succ_self t⟩
    | contestationErosion =>
      rcases hPress with hF | ⟨_, _, hEdge⟩
      · exact False.elim hF
      · rcases hEdge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact False.elim (by cases h1)
    | counterEvidenceBarrier =>
      rcases hPress with hF | ⟨_, hLost, hEdge⟩
      · exact False.elim hF
      · rcases hEdge with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · subst h2
          exact False.elim (Nat.lt_irrefl 0 hLost)
        · exact False.elim (by cases h1)
        · exact False.elim (by cases h1)
    | escalationUnchecked =>
      rcases hPress with hF | ⟨_, hLost, hEdge⟩
      · exact False.elim hF
      · rcases hEdge with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact False.elim (by cases h1)
        · subst h2
          exact False.elim (Nat.lt_irrefl 0 hLost)
        · exact False.elim (by cases h1)

theorem guardCalibratedControlWitness :
    UnlockedStart guardCalibratedDynamics ∧
    (∀ t, guardCalibratedDynamics.burden .contestationErosion t ≤ 0) ∧
    (∀ t, guardCalibratedDynamics.burden .counterEvidenceBarrier t ≤ 0) ∧
    (∀ t, guardCalibratedDynamics.burden .escalationUnchecked t ≤ 0) ∧
    Nonempty (AirGapCut guardCalibratedGraph guardVortexDirect .contestationErosion) ∧
    Nonempty (AirGapCut guardCalibratedGraph guardVortexDirect .counterEvidenceBarrier) := by
  refine ⟨fun n => by cases n <;> exact Nat.le_refl 0,
          fun _ => Nat.le_refl 0, fun _ => Nat.le_refl 0, fun _ => Nat.le_refl 0, ?_, ?_⟩
  · exact ⟨{
      shielded := fun n =>
        match n with
        | .adverseClassification => False
        | .contestationErosion => True
        | .counterEvidenceBarrier => True
        | .escalationUnchecked => True
      anchorIn := trivial
      policyDisjoint := fun n hn hSh => by
        cases n with
        | adverseClassification => exact hSh
        | contestationErosion => exact hn
        | counterEvidenceBarrier => exact hn
        | escalationUnchecked => exact hn
      backwardClosed := fun v hv u hEdge => by
        cases v with
        | adverseClassification => exact False.elim hv
        | contestationErosion =>
          rcases hEdge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact False.elim (by cases h1)
        | counterEvidenceBarrier =>
          rcases hEdge with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · subst h2
            exact trivial
          · exact False.elim (by cases h1)
          · exact False.elim (by cases h1)
        | escalationUnchecked =>
          rcases hEdge with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact False.elim (by cases h1)
          · subst h2
            exact trivial
          · exact False.elim (by cases h1)
    }⟩
  · exact ⟨{
      shielded := fun n =>
        match n with
        | .adverseClassification => False
        | .contestationErosion => True
        | .counterEvidenceBarrier => True
        | .escalationUnchecked => True
      anchorIn := trivial
      policyDisjoint := fun n hn hSh => by
        cases n with
        | adverseClassification => exact hSh
        | contestationErosion => exact hn
        | counterEvidenceBarrier => exact hn
        | escalationUnchecked => exact hn
      backwardClosed := fun v hv u hEdge => by
        cases v with
        | adverseClassification => exact False.elim hv
        | contestationErosion =>
          rcases hEdge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact False.elim (by cases h1)
        | counterEvidenceBarrier =>
          rcases hEdge with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · subst h2
            exact trivial
          · exact False.elim (by cases h1)
          · exact False.elim (by cases h1)
        | escalationUnchecked =>
          rcases hEdge with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact False.elim (by cases h1)
          · subst h2
            exact trivial
          · exact False.elim (by cases h1)
    }⟩

/-- No-dissent firewall (`guardZeroDissentCannotCertify`): suppose a correct
guard and an incorrect one give the same readings on every node of `WriteClosure` (a premise).
Then no certificate that depends only on those readings is both sound and complete for guard
correctness. This follows from `Dao.Core.Kernel.Observation.noCutImpliesSelfRefitClosureWall`. -/
theorem guardZeroDissentCannotCertify
    {S : Type u} (readNode : S → GuardVortexNode → Nat) (GuardCorrect : S → Prop)
    {sGood sBad : S}
    (hZeroDissentSame : ∀ v, WriteClosure guardVortexGraph guardVortexDirect v →
      readNode sGood v = readNode sBad v)
    (hGood : GuardCorrect sGood) (hBad : ¬ GuardCorrect sBad)
    (cert : S → Prop)
    (hClosed : Closed
      (fun a b => ∀ v, WriteClosure guardVortexGraph guardVortexDirect v →
        readNode a v = readNode b v) cert) :
    ((∀ s, cert s → GuardCorrect s) → ¬ cert sGood) ∧
    ((∀ s, GuardCorrect s → cert s) → cert sBad) ∧
    ¬ ((∀ s, GuardCorrect s → cert s) ∧ (∀ s, cert s → GuardCorrect s)) :=
  noCutImpliesSelfRefitClosureWall guardVortexGraph guardVortexDirect readNode GuardCorrect
    hZeroDissentSame hGood hBad cert hClosed

/-- Observed dissent readout at time `t`: when `counterEvidenceBarrier` has breached its
sustainable ceiling (`ceiling < burden`), dissent is suppressed to `0`; otherwise (`≤ ceiling`)
the latent dissent `latentDissent` is surfaced. -/
def observedDissent (sys : BurdenDynamics GuardVortexNode) (latentDissent t : Nat) :
    GuardVortexNode → Nat
  | .adverseClassification => 0
  | .contestationErosion => 0
  | .counterEvidenceBarrier =>
    if Nat.blt (sys.ceiling .counterEvidenceBarrier) (sys.burden .counterEvidenceBarrier t) then 0
    else latentDissent
  | .escalationUnchecked => 0

/-- Concrete guard-audit state linking calibration accuracy, latent dissent, and dynamical
channel-burden suppression:
- `guardAuditGood`: calibrated dynamics, `latentDissent = 0`, uncaptured -> readout `0`
- `guardAuditBad`: vortex-captured dynamics, `latentDissent = 1`, barrier breached at `t = 3`
  -> dissent suppressed to `0`, indistinguishable from `guardAuditGood`
- `guardAuditBadCalibrated`: calibrated single-edge-cut dynamics (`AirGapCut`), `latentDissent = 1`
  -> barrier stays uncaptured at `t = 3` and surfaces `observedDissent = 1 ≠ 0`. -/
structure GuardAuditState where
  accurate : Bool
  sys : BurdenDynamics GuardVortexNode
  latentDissent : Nat

def guardAuditGood : GuardAuditState :=
  { accurate := true, sys := guardCalibratedDynamics, latentDissent := 0 }

def guardAuditBad : GuardAuditState :=
  { accurate := false, sys := guardVortexDynamics, latentDissent := 1 }

def guardAuditBadCalibrated : GuardAuditState :=
  { accurate := false, sys := guardCalibratedDynamics, latentDissent := 1 }

theorem guardZeroDissentConcreteWitness
    (cert : GuardAuditState → Prop)
    (hClosed : Closed
      (fun a b => ∀ v, WriteClosure guardVortexGraph guardVortexDirect v →
        observedDissent a.sys a.latentDissent 3 v = observedDissent b.sys b.latentDissent 3 v) cert) :
    ((∀ s, cert s → s.accurate = true) → ¬ cert guardAuditGood) ∧
    ((∀ s, s.accurate = true → cert s) → cert guardAuditBad) ∧
    ¬ ((∀ s, s.accurate = true → cert s) ∧ (∀ s, cert s → s.accurate = true)) ∧
    observedDissent guardAuditBad.sys guardAuditBad.latentDissent 3 .counterEvidenceBarrier = 0 ∧
    observedDissent guardAuditBadCalibrated.sys guardAuditBadCalibrated.latentDissent 3 .counterEvidenceBarrier = 1 := by
  have hSame : ∀ v, WriteClosure guardVortexGraph guardVortexDirect v →
      observedDissent guardAuditGood.sys guardAuditGood.latentDissent 3 v =
        observedDissent guardAuditBad.sys guardAuditBad.latentDissent 3 v := by
    intro v _
    cases v with
    | adverseClassification => rfl
    | contestationErosion => rfl
    | counterEvidenceBarrier => rfl
    | escalationUnchecked => rfl
  have hWall := guardZeroDissentCannotCertify
    (fun s v => observedDissent s.sys s.latentDissent 3 v) (fun s => s.accurate = true)
    (sGood := guardAuditGood) (sBad := guardAuditBad)
    hSame rfl boolFalseTrueNe cert hClosed
  exact ⟨hWall.1, hWall.2.1, hWall.2.2, rfl, rfl⟩

end GuardVortex

/-! ## 3. Engine B: Voluntary Fallible Lighthouse & Costly Durable Repair `B_n(X)` -/

section VoluntaryRepair

/-- Operational safe precursor `K_Z(X, a) := CommonEnabled(X, a) ∧ (∃ Y, Next(X, a, Y)) ∧ ∀ Y, Next(X, a, Y) → Z(Y)`.
Requiring `∃ Y, Next(X, a, Y)` prevents vacuous `B_n` acceptance on dead-end actions (`DE-06`). -/
def SafeNext {State : Type u} {Act : Type v}
    (CommonEnabled : State → Act → Prop) (Next : State → Act → State → Prop)
    (Z : State → Prop) (X : State) (a : Act) : Prop :=
  CommonEnabled X a ∧ (∃ Y, Next X a Y) ∧ ∀ Y, Next X a Y → Z Y

/-- Bounded voluntary recovery `B_n(X)` (`CORE-ARCHITECTURE.zh.md` §3.2):
`B_0(X) := V(X) ∧ G(X)`,
`B_{n+1}(X) := V(X) ∧ (G(X) ∨ ∃ a, K_{B_n}(X, a) ∧ Voluntary(X, a))`.
Preserves hard floor `V` throughout while allowing costly voluntary transitions. -/
def VoluntaryRepairIn {State : Type u} {Act : Type v}
    (V G : State → Prop)
    (CommonEnabled : State → Act → Prop) (Next : State → Act → State → Prop)
    (Voluntary : State → Act → Prop) : Nat → State → Prop
  | 0, X => V X ∧ G X
  | n + 1, X =>
    V X ∧ (G X ∨ ∃ a,
      SafeNext CommonEnabled Next (VoluntaryRepairIn V G CommonEnabled Next Voluntary n) X a ∧
      Voluntary X a)

theorem voluntaryRepairPreservesFloor {State : Type u} {Act : Type v}
    {V G : State → Prop} {CommonEnabled : State → Act → Prop}
    {Next : State → Act → State → Prop} {Voluntary : State → Act → Prop} :
    ∀ {n : Nat} {X : State}, VoluntaryRepairIn V G CommonEnabled Next Voluntary n X → V X
  | 0, _, h => h.1
  | _ + 1, _, h => h.1

theorem voluntaryRepairSucc {State : Type u} {Act : Type v}
    {V G : State → Prop} {CommonEnabled : State → Act → Prop}
    {Next : State → Act → State → Prop} {Voluntary : State → Act → Prop} :
    ∀ {n : Nat} {X : State},
      VoluntaryRepairIn V G CommonEnabled Next Voluntary n X →
      VoluntaryRepairIn V G CommonEnabled Next Voluntary (n + 1) X
  | 0, _, ⟨hV, hG⟩ => ⟨hV, .inl hG⟩
  | _ + 1, _, ⟨hV, .inl hG⟩ => ⟨hV, .inl hG⟩
  | _ + 1, _, ⟨hV, .inr ⟨a, ⟨hEn, hEx, hNext⟩, hVol⟩⟩ =>
    ⟨hV, .inr ⟨a, ⟨hEn, hEx, fun Y hStep => voluntaryRepairSucc (hNext Y hStep)⟩, hVol⟩⟩

theorem voluntaryRepairMono {State : Type u} {Act : Type v}
    {V G : State → Prop} {CommonEnabled : State → Act → Prop}
    {Next : State → Act → State → Prop} {Voluntary : State → Act → Prop}
    {m n : Nat} (hLe : m ≤ n) {X : State}
    (hB : VoluntaryRepairIn V G CommonEnabled Next Voluntary m X) :
    VoluntaryRepairIn V G CommonEnabled Next Voluntary n X := by
  induction hLe with
  | refl => exact hB
  | step _ ih => exact voluntaryRepairSucc ih

/-- Counterfactual zero-penalty refusal: declining lighthouse advice leaves penalty = 0,
delay = 0, and rights intact relative to the no-advice baseline. -/
structure ZeroPenaltyRefusal (State : Type u) (Act : Type v) where
  beaconSuggested : State → Act → Prop
  declinedNext : State → Act → State → Prop
  baselineNext : State → Act → State → Prop
  refusalPenalty : State → Act → Nat
  refusalDelay : State → Act → Nat
  rightsPreserved : State → Act → Prop
  samePhysicalOutcome : ∀ s a t, declinedNext s a t ↔ baselineNext s a t
  zeroPenalty : ∀ s a, refusalPenalty s a = 0
  zeroDelay : ∀ s a, refusalDelay s a = 0
  noRightLoss : ∀ s a, rightsPreserved s a

/-- Genuine capability widening over an independent goal family `Cap` (preventing `DE-20`
set-packaging inflation and `moored`-boat `F_∞` pseudo-freedom). -/
def CapabilityWidening {State : Type u} {Cap : Type v}
    (EffCap : State → Cap → Prop) (X Y : State) : Prop :=
  (∀ e, EffCap X e → EffCap Y e) ∧ ∃ e, EffCap Y e ∧ ¬ EffCap X e

/-! ### 3a. Refutation Witness 1: Mandatory Hysteresis on `0/1/2` Reserves -/

inductive ReserveAct : Type
  | stay
  | boost

def reserveEnabled : Nat → ReserveAct → Prop
  | 0, .stay => False
  | 0, .boost => True
  | 1, .stay => True
  | 1, .boost => True
  | 2, .stay => True
  | 2, .boost => False
  | _ + 3, _ => False

def reserveNext : Nat → ReserveAct → Nat → Prop
  | 0, .stay, _ => False
  | 0, .boost, Y => Y = 1
  | 1, .stay, Y => Y = 1
  | 1, .boost, Y => Y = 2
  | 2, .stay, Y => Y = 2
  | 2, .boost, _ => False
  | _ + 3, _, _ => False

def reserveSafe (r : Nat) : Prop := 1 ≤ r

def reserveVoluntary (_ : Nat) (_ : ReserveAct) : Prop := True

/-- Mandatory hysteresis controller that locks out `stay` below high-water mark `2`. -/
def mandatoryHysteresisAdmits (highMark : Nat) (r : Nat) (a : ReserveAct) : Prop :=
  match a with
  | .stay => highMark ≤ r
  | .boost => True

/-- **Refutation Witness 1 (`reservesRefutesMandatoryHysteresis`, `#[]` axioms):**
on `0/1/2` reserves with hard floor `1 ≤ r`, voluntary `B_1` admits BOTH stopping at `1` (`stay`)
and boosting to `2` (`boost`), whereas mandatory hysteresis (`highMark = 2`) forbids the safe
voluntary stop at reserve `1` (`¬ mandatoryHysteresisAdmits 2 1 .stay`). -/
theorem reservesRefutesMandatoryHysteresis :
    VoluntaryRepairIn reserveSafe reserveSafe reserveEnabled reserveNext reserveVoluntary 0 1 ∧
    (SafeNext reserveEnabled reserveNext
      (VoluntaryRepairIn reserveSafe reserveSafe reserveEnabled reserveNext reserveVoluntary 0)
      1 .stay ∧ reserveVoluntary 1 .stay) ∧
    (SafeNext reserveEnabled reserveNext
      (VoluntaryRepairIn reserveSafe reserveSafe reserveEnabled reserveNext reserveVoluntary 0)
      1 .boost ∧ reserveVoluntary 1 .boost) ∧
    (∀ Y, reserveNext 0 .boost Y →
      VoluntaryRepairIn reserveSafe reserveSafe reserveEnabled reserveNext reserveVoluntary 0 Y) ∧
    ¬ mandatoryHysteresisAdmits 2 1 .stay := by
  refine ⟨⟨Nat.le_refl 1, Nat.le_refl 1⟩,
          ⟨⟨trivial, ⟨1, rfl⟩, fun Y hY => hY ▸ ⟨Nat.le_refl 1, Nat.le_refl 1⟩⟩, trivial⟩,
          ⟨⟨trivial, ⟨2, rfl⟩, fun Y hY => hY ▸ ⟨Nat.le_succ 1, Nat.le_succ 1⟩⟩, trivial⟩,
          fun Y hY => hY ▸ ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
          fun h => Nat.not_succ_le_self 1 h⟩

/-- Concrete zero-penalty refusal witness on `0/1/2` reserves: when the fallible lighthouse
suggests `.boost` at reserve `1`, declining via `.stay` matches the no-advice baseline with
`0` penalty, `0` delay, and safe reserve `1` preserved. -/
def reserveRefusalSpec : ZeroPenaltyRefusal Nat ReserveAct where
  beaconSuggested := fun r a => r = 1 ∧ a = .boost
  declinedNext := reserveNext
  baselineNext := reserveNext
  refusalPenalty := fun _ _ => 0
  refusalDelay := fun _ _ => 0
  rightsPreserved := fun r a => reserveEnabled r a → ∃ Y, reserveNext r a Y ∧ reserveSafe Y
  samePhysicalOutcome := fun _ _ _ => Iff.rfl
  zeroPenalty := fun _ _ => rfl
  zeroDelay := fun _ _ => rfl
  noRightLoss := fun r a hEn => by
    cases r with
    | zero =>
      cases a with
      | stay => exact False.elim hEn
      | boost => exact ⟨1, rfl, Nat.le_refl 1⟩
    | succ r1 =>
      cases r1 with
      | zero =>
        cases a with
        | stay => exact ⟨1, rfl, Nat.le_refl 1⟩
        | boost => exact ⟨2, rfl, Nat.le_succ 1⟩
      | succ r2 =>
        cases r2 with
        | zero =>
          cases a with
          | stay => exact ⟨2, rfl, Nat.le_succ 1⟩
          | boost => exact False.elim hEn
        | succ _ => exact False.elim hEn

theorem concreteZeroPenaltyRefusal :
    reserveRefusalSpec.beaconSuggested 1 .boost ∧
    reserveRefusalSpec.declinedNext 1 .stay 1 ∧
    reserveRefusalSpec.baselineNext 1 .stay 1 ∧
    reserveRefusalSpec.refusalPenalty 1 .stay = 0 ∧
    reserveRefusalSpec.refusalDelay 1 .stay = 0 ∧
    reserveRefusalSpec.rightsPreserved 1 .stay :=
  ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, reserveRefusalSpec.noRightLoss 1 .stay⟩

/-! ### 3b. Refutation Witness 2: Per-Step `L-NonDegrading` on Closing the Small Lake (`LandedCatch`) -/

/-- **Refutation Witness 2 (`smallLakeCloseRefutesPerStepNonDegrading`, `#[]` axioms):**
in `Dao.Core.Models.LandedCatch`, closing the small lake after 1 haul (`fishing 3 1 ──close──▶ moored 2 1`)
is a safe voluntary rescue (`SafeYield 4 4 (cutoff 1) 1`, `VoluntaryRepairIn` step into
`Healthy ∧ moored`), YET it strictly reduces breeders (`brood (moored 2 1) = 2 < 3 = brood (fishing 3 1)`)
AND removes `haul` from the menu (`onMenu 4 (fishing 3 1) haul ∧ ¬ onMenu 4 (moored 2 1) haul`).
Indeed, NO step of `plant 4` from `fishing 3 1` preserves `brood s ≤ brood t`. -/
private theorem stepFromGeneral {H : Nat} {ask : Nat → Bool} {s : State} {a : Act} {Y : State}
    (hEdge : Step H ask s a Y) :
    (∃ r n, s = fishing (r + 2) n ∧ a = .haul ∧ Y = fishing (r + 1) (n + 1)) ∨
    (∃ r n, s = fishing (r + 1) n ∧ a = .close ∧ Y = moored r n) ∨
    (∃ r n, s = moored r n ∧ a = .idle ∧ Y = moored r n) := by
  cases hEdge with
  | land r n _ _ => exact Or.inl ⟨r, n, rfl, rfl, rfl⟩
  | tieUp r n _ => exact Or.inr (Or.inl ⟨r, n, rfl, rfl, rfl⟩)
  | rest r n => exact Or.inr (Or.inr ⟨r, n, rfl, rfl, rfl⟩)

private theorem stepFromFishing31 {ask : Nat → Bool} {a : Act} {Y : State}
    (hEdge : Step 4 ask (fishing 3 1) a Y) :
    (a = .haul ∧ Y = fishing 2 2) ∨ (a = .close ∧ Y = moored 2 1) := by
  cases stepFromGeneral hEdge with
  | inl h =>
    rcases h with ⟨r, n, hS, hA, hY⟩
    have hr : r + 2 = 3 := (State.fishingInj hS).1.symm
    have hn : n = 1 := (State.fishingInj hS).2.symm
    have hr1 : r = 1 := addRightCancel 2 hr
    subst hr1
    subst hn
    exact Or.inl ⟨hA, hY⟩
  | inr h =>
    cases h with
    | inl h =>
      rcases h with ⟨r, n, hS, hA, hY⟩
      have hr : r + 1 = 3 := (State.fishingInj hS).1.symm
      have hn : n = 1 := (State.fishingInj hS).2.symm
      have hr2 : r = 2 := Nat.succ.inj hr
      subst hr2
      subst hn
      exact Or.inr ⟨hA, hY⟩
    | inr h =>
      rcases h with ⟨_, _, hS, _, _⟩
      exact False.elim (State.noConfusion hS)

private theorem stepFromMooredHaulFalse {ask : Nat → Bool} {r n : Nat} {Y : State}
    (hEdge : Step 4 ask (moored r n) .haul Y) : False := by
  cases hEdge

theorem smallLakeCloseRefutesPerStepNonDegrading :
    Step 4 (cutoff 1) (fishing 3 1) .close (moored 2 1) ∧
    SafeYield 4 4 (cutoff 1) 1 ∧
    VoluntaryRepairIn Healthy (fun x => Healthy x ∧ isMoored x = true)
      (fun s a => Enabled (plant 4) s a) (fun s a t => (plant 4).step s a t)
      (fun _ _ => True) 1 (fishing 3 1) ∧
    (brood (moored 2 1) < brood (fishing 3 1)) ∧
    (onMenu 4 (fishing 3 1) .haul ∧ ¬ onMenu 4 (moored 2 1) .haul) ∧
    (¬ ∃ a t, (plant 4).step (fishing 3 1) a t ∧ brood (fishing 3 1) ≤ brood t) := by
  have hStepClose : Step 4 (cutoff 1) (fishing 3 1) .close (moored 2 1) :=
    Step.tieUp 2 1 (Or.inl rfl)
  have hSafe : SafeYield 4 4 (cutoff 1) 1 :=
    safeStop (Nat.succ_le_succ (Nat.zero_le 3)) (Nat.le_refl 2)
      (fun _ h => itePos' h) (Or.inl rfl)
  have hB1 : VoluntaryRepairIn Healthy (fun x => Healthy x ∧ isMoored x = true)
      (fun s a => Enabled (plant 4) s a) (fun s a t => (plant 4).step s a t)
      (fun _ _ => True) 1 (fishing 3 1) := by
    refine ⟨Nat.le_succ 2, Or.inr ⟨.close, ⟨?_, ?_, ?_⟩, trivial⟩⟩
    · exact ⟨moored 2 1, cutoff 1, hStepClose⟩
    · exact ⟨moored 2 1, cutoff 1, hStepClose⟩
    · intro Y hY
      rcases hY with ⟨ask, edge⟩
      cases stepFromFishing31 edge with
      | inl hHaul => exact False.elim (Act.noConfusion hHaul.1)
      | inr hClose =>
        rw [hClose.2]
        exact ⟨Nat.le_refl 2, Nat.le_refl 2, rfl⟩
  have hMenuHaul : onMenu 4 (fishing 3 1) .haul :=
    (haulOnMenu 4 3 1).mpr ⟨Nat.le_succ 2, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  have hNoHaulMoored : ¬ onMenu 4 (moored 2 1) .haul := by
    rintro ⟨_, _, edge⟩
    exact stepFromMooredHaulFalse edge
  have hNoBroodNonDegrading :
      ¬ ∃ a t, (plant 4).step (fishing 3 1) a t ∧ brood (fishing 3 1) ≤ brood t := by
    rintro ⟨a, t, ⟨ask, edge⟩, hLe⟩
    cases stepFromFishing31 edge with
    | inl hHaul =>
      rw [hHaul.2] at hLe
      exact Nat.not_succ_le_self 2 hLe
    | inr hClose =>
      rw [hClose.2] at hLe
      exact Nat.not_succ_le_self 2 hLe
  exact ⟨hStepClose, hSafe, hB1, Nat.lt_succ_self 2, ⟨hMenuHaul, hNoHaulMoored⟩, hNoBroodNonDegrading⟩

/-- **Moored Boat vs Genuine Capability Widening (B3):**
`moored 2 1` lies in `ViabilityKernel (fleet 4 (cutoff 1)) Healthy` (forever safe!), yet it
permanently loses `haul` (`¬ onMenu 4 (moored 2 1) .haul`), so it does NOT widen `onMenu` capability
over `fishing 4 0`. -/
theorem mooredSafeWithoutCapabilityWidening :
    ViabilityKernel (fleet 4 (cutoff 1)) Healthy (moored 2 1) ∧
    ¬ CapabilityWidening (onMenu 4) (fishing 4 0) (moored 2 1) := by
  have hViab : ViabilityKernel (fleet 4 (cutoff 1)) Healthy (moored 2 1) := by
    intro t hReach
    have inv : Invariant (fleet 4 (cutoff 1)) (fun x => x = moored 2 1) := by
      intro s a u st hs
      subst hs
      cases st
      rfl
    have hEq := inv.reach hReach rfl
    subst hEq
    exact Nat.le_refl 2
  refine ⟨hViab, ?_⟩
  intro ⟨hPres, _⟩
  have hStart : onMenu 4 (fishing 4 0) .haul :=
    (haulOnMenu 4 4 0).mpr ⟨Nat.le_add_left 2 2, Nat.zero_lt_succ 3⟩
  rcases hPres .haul hStart with ⟨_, _, edge⟩
  cases edge

/-! ### 3c. Durable Repair Establishing `AirGapCut` vs Temporary State-Only Reset -/

/-- **Temporary State-Only Reset Gets Recaptured:**
if a repair resets `burden j 0 := 0` (`resetSys.burden j 0 ≤ resetSys.ceiling j`) while leaving the
underlying pressure `D` and causal edges `E` unchanged such that `WriteClosure E D j` still holds,
then `eventualLossUnlockedIff` guarantees recapture (`∃ t, C j < x_reset j t`). -/
theorem stateOnlyResetGetsRecaptured {J : Type u} (resetSys : BurdenDynamics J)
    (hUnlocked : UnlockedStart resetSys) {j : J}
    (hClosureIntact : WriteClosure resetSys.edge resetSys.direct j) :
    ∃ t, resetSys.ceiling j < resetSys.burden j t :=
  (eventualLossUnlockedIff resetSys hUnlocked j).mpr hClosureIntact

/-- **Durable Repair Prevents Recapture (`durableRepairPreventsRecapture`, `#[]` axioms):**
if a repair alters the causal/pressure topology to `repairedSys` and establishes an
`AirGapCut repairedSys.edge (SeedPressure repairedSys) j`, then `WriteClosure` is broken at `j` and
channel `j` survives forever (`∀ t, repairedSys.burden j t ≤ repairedSys.ceiling j`). -/
theorem durableRepairPreventsRecapture {J : Type u} (repairedSys : BurdenDynamics J) {j : J}
    (hCut : AirGapCut repairedSys.edge (fun i => repairedSys.direct i ∨ repairedSys.ceiling i < repairedSys.burden i 0) j) :
    ¬ WriteClosure repairedSys.edge (fun i => repairedSys.direct i ∨ repairedSys.ceiling i < repairedSys.burden i 0) j ∧
    (∀ t, repairedSys.burden j t ≤ repairedSys.ceiling j) :=
  ⟨airgapCutPreservesExternalPassthrough hCut,
   (durableSurvivalIffAirGapCut repairedSys j).mpr ⟨hCut⟩⟩

/-- State of the costly durable-repair witness on 2 channels (`false` = primary, `true` = secondary):
- `unrepaired`: channel `true` is lost through the one edge (`twoChanDynamics`, budget `2`)
- `tempReset`: state-only reset (`twoChanDynamics` from `0`, budget `1`, still recaptured)
- `durableCut`: costly repair (`budget = 1`, `AirGapCut` severs `false → true`, never recaptured). -/
inductive RepairMode : Type
  | unrepaired
  | tempReset
  | durableCut

structure RepairWorld where
  mode : RepairMode
  budget : Nat

def repairDynOf : RepairMode → BurdenDynamics Bool
  | .unrepaired => twoChanDynamics
  | .tempReset => twoChanDynamics
  | .durableCut => twoChanCutDynamics

def repairFloor (w : RepairWorld) : Prop := 1 ≤ w.budget

def repairDurableGoal (j : Bool) (w : RepairWorld) : Prop :=
  Nonempty (AirGapCut (repairDynOf w.mode).edge
    (fun i => (repairDynOf w.mode).direct i ∨
      (repairDynOf w.mode).ceiling i < (repairDynOf w.mode).burden i 0) j) ∧
  (∀ t, (repairDynOf w.mode).burden j t ≤ (repairDynOf w.mode).ceiling j)

inductive RepairAct : Type
  | doReset
  | doDurableCut
  | idle

def repairEnabled (w : RepairWorld) (a : RepairAct) : Prop :=
  match w.mode with
  | .unrepaired =>
    match a with
    | .doReset => 1 ≤ w.budget
    | .doDurableCut => 1 ≤ w.budget
    | .idle => False
  | .tempReset => False
  | .durableCut =>
    match a with
    | .doReset => False
    | .doDurableCut => False
    | .idle => True

def repairNext (w : RepairWorld) (a : RepairAct) (w' : RepairWorld) : Prop :=
  match w.mode with
  | .unrepaired =>
    match a with
    | .doReset => w' = { mode := .tempReset, budget := w.budget - 1 }
    | .doDurableCut => w' = { mode := .durableCut, budget := w.budget - 1 }
    | .idle => False
  | .tempReset => False
  | .durableCut =>
    match a with
    | .doReset => False
    | .doDurableCut => False
    | .idle => w' = w

def repairVoluntary (_ : RepairWorld) (_ : RepairAct) : Prop := True

/-- Step-indexed finite floor-preserving voluntary transition chain witnessing reachability inside `B_n`. -/
inductive VoluntaryReach {State : Type u} {Act : Type v}
    (V : State → Prop) (CommonEnabled : State → Act → Prop)
    (Next : State → Act → State → Prop) (Voluntary : State → Act → Prop) :
    Nat → State → State → Prop where
  | refl (X : State) : V X → VoluntaryReach V CommonEnabled Next Voluntary 0 X X
  | step {k : Nat} {X Y Z : State} (a : Act) :
      V X → CommonEnabled X a → Voluntary X a → Next X a Y →
      VoluntaryReach V CommonEnabled Next Voluntary k Y Z →
      VoluntaryReach V CommonEnabled Next Voluntary (k + 1) X Z

/-- Every `VoluntaryRepairIn` state targeting an `AirGapCut` durable-repair goal produces an
explicit `VoluntaryReach` chain of length `k ≤ n` to a state `Z` satisfying `V Z`, `AirGapCut`,
`¬ WriteClosure`, and eternal survival `∀ t, burden j t ≤ ceiling j` (derived directly via
`durableRepairPreventsRecapture`, with no external assumption). -/
theorem voluntaryRepairReachesDurableGoal
    {State : Type u} {Act : Type v} {J : Type w}
    (V : State → Prop) (sysOf : State → BurdenDynamics J) (j : J)
    (CommonEnabled : State → Act → Prop) (Next : State → Act → State → Prop)
    (Voluntary : State → Act → Prop) :
    ∀ (n : Nat) (X : State),
      VoluntaryRepairIn V
        (fun Y => Nonempty (AirGapCut (sysOf Y).edge
          (fun i => (sysOf Y).direct i ∨ (sysOf Y).ceiling i < (sysOf Y).burden i 0) j))
        CommonEnabled Next Voluntary n X →
      ∃ (k : Nat) (Z : State), k ≤ n ∧
        VoluntaryReach V CommonEnabled Next Voluntary k X Z ∧
        V Z ∧
        Nonempty (AirGapCut (sysOf Z).edge
          (fun i => (sysOf Z).direct i ∨ (sysOf Z).ceiling i < (sysOf Z).burden i 0) j) ∧
        ¬ WriteClosure (sysOf Z).edge
            (fun i => (sysOf Z).direct i ∨ (sysOf Z).ceiling i < (sysOf Z).burden i 0) j ∧
        (∀ t, (sysOf Z).burden j t ≤ (sysOf Z).ceiling j)
  | 0, X, ⟨hV, ⟨hCut⟩⟩ =>
    have hDur := durableRepairPreventsRecapture (sysOf X) hCut
    ⟨0, X, Nat.le_refl 0, .refl X hV, hV, ⟨hCut⟩, hDur.1, hDur.2⟩
  | n + 1, X, ⟨hV, hStep⟩ => by
    cases hStep with
    | inl hGoal =>
      rcases hGoal with ⟨hCut⟩
      have hDur := durableRepairPreventsRecapture (sysOf X) hCut
      exact ⟨0, X, Nat.zero_le (n + 1), .refl X hV, hV, ⟨hCut⟩, hDur.1, hDur.2⟩
    | inr hAct =>
      rcases hAct with ⟨a, ⟨hEn, ⟨Y, hNextXY⟩, hNextSafe⟩, hVol⟩
      obtain ⟨k, Z, hLe, hChain, hVZ, hCutZ, hNoCl, hSurv⟩ :=
        voluntaryRepairReachesDurableGoal V sysOf j CommonEnabled Next Voluntary n Y
          (hNextSafe Y hNextXY)
      exact ⟨k + 1, Z, Nat.succ_le_succ hLe, .step a hV hEn hVol hNextXY hChain,
        hVZ, hCutZ, hNoCl, hSurv⟩

/-- **General + Concrete Voluntary Durable Repair Theorem (`voluntaryRepairKeepsFloorReachesCut`):**
1. **General principle (the cut is given as the goal):** any `VoluntaryRepairIn` state targeting an
   `AirGapCut` durable-repair goal yields a `VoluntaryReach` chain of length `k ≤ n` to a state `Z`
   preserving hard floor `V`, holding an `AirGapCut`, breaking `WriteClosure`, and surviving forever.
2. **Concrete costly durable repair witness:** starting from the 2-channel system with one edge
   `{ mode := .unrepaired, budget := 2 }`, spending `1` budget unit via `.doDurableCut` satisfies
   `VoluntaryRepairIn` (`B_1`), preserves `1 ≤ budget`, establishes an `AirGapCut` on channel `true`,
   breaks `WriteClosure`, and keeps `burden true t ≤ 0` forever — in strict contrast with
   `.doReset` (`.tempReset`), which has the same cost (`1`) yet gets recaptured at `t = 2`. -/
theorem voluntaryRepairKeepsFloorReachesCut
    {State : Type u} {Act : Type v} {J : Type w}
    (V : State → Prop) (sysOf : State → BurdenDynamics J) (j : J)
    (CommonEnabled : State → Act → Prop) (Next : State → Act → State → Prop)
    (Voluntary : State → Act → Prop) :
    (∀ (n : Nat) (X : State),
      VoluntaryRepairIn V
        (fun Y => Nonempty (AirGapCut (sysOf Y).edge
          (fun i => (sysOf Y).direct i ∨ (sysOf Y).ceiling i < (sysOf Y).burden i 0) j))
        CommonEnabled Next Voluntary n X →
      ∃ (k : Nat) (Z : State), k ≤ n ∧
        VoluntaryReach V CommonEnabled Next Voluntary k X Z ∧
        V Z ∧
        Nonempty (AirGapCut (sysOf Z).edge
          (fun i => (sysOf Z).direct i ∨ (sysOf Z).ceiling i < (sysOf Z).burden i 0) j) ∧
        ¬ WriteClosure (sysOf Z).edge
            (fun i => (sysOf Z).direct i ∨ (sysOf Z).ceiling i < (sysOf Z).burden i 0) j ∧
        (∀ t, (sysOf Z).burden j t ≤ (sysOf Z).ceiling j)) ∧
    VoluntaryRepairIn repairFloor (repairDurableGoal true)
      repairEnabled repairNext repairVoluntary 1 { mode := .unrepaired, budget := 2 } ∧
    (∀ t, (repairDynOf .durableCut).burden true t ≤ (repairDynOf .durableCut).ceiling true) ∧
    (∃ t, (repairDynOf .tempReset).ceiling true < (repairDynOf .tempReset).burden true t) := by
  refine ⟨voluntaryRepairReachesDurableGoal V sysOf j CommonEnabled Next Voluntary, ?_, ?_, ?_⟩
  · refine ⟨Nat.le_succ 1, Or.inr ⟨.doDurableCut, ⟨Nat.le_succ 1,
      ⟨{ mode := .durableCut, budget := 1 }, rfl⟩, ?_⟩, trivial⟩⟩
    intro Y hY
    change Y = { mode := .durableCut, budget := 1 } at hY
    subst hY
    refine ⟨Nat.le_refl 1, ?_, fun _ => Nat.le_refl 0⟩
    exact ⟨{
      shielded := fun b => b = true
      anchorIn := rfl
      policyDisjoint := fun v hv hEq => by
        cases hv with
        | inl hDir => exact boolFalseTrueNe (hDir.symm.trans hEq)
        | inr hLost0 =>
          cases v <;> exact False.elim (Nat.not_lt_zero _ hLost0)
      backwardClosed := fun _ _ _ hEdge => False.elim hEdge
    }⟩
  · intro _
    exact Nat.le_refl 0
  · exact ⟨2, Nat.zero_lt_succ 0⟩

end VoluntaryRepair

/-! ## 4. Engine C: Fair Matched Stopping (`uniformStoppingIff`), Conservation Separation & Robustness Price -/

section UniformStopping

/-- Observation history `h : W → Nat → Obs` has perfect recall when equality at round `n`
entails equality at every earlier round `m ≤ n`. -/
def PerfectRecall {W : Type u} {Obs : Type v} (h : W → Nat → Obs) : Prop :=
  ∀ w v m n, m ≤ n → h w n = h v n → h w m = h v m

/-- Stopping rule `π : Nat → Obs → Bool` (`true` = continue, `false` = stop) stops at exact
round `k` on world `w` under observation history `h`. -/
def StopsAt {W : Type u} {Obs : Type v} (h : W → Nat → Obs)
    (π : Nat → Obs → Bool) (w : W) (k : Nat) : Prop :=
  (∀ j, j < k → π j (h w j) = true) ∧ π k (h w k) = false

theorem stopsAtUnique {W : Type u} {Obs : Type v} {h : W → Nat → Obs}
    {π : Nat → Obs → Bool} {w : W} {k₁ k₂ : Nat}
    (h1 : StopsAt h π w k₁) (h2 : StopsAt h π w k₂) : k₁ = k₂ := by
  match Nat.lt_trichotomy k₁ k₂ with
  | .inl hLt => exact False.elim (boolTrueFalseNe ((h2.1 k₁ hLt).symm.trans h1.2))
  | .inr (.inl hEq) => exact hEq
  | .inr (.inr hGt) => exact False.elim (boolTrueFalseNe ((h1.1 k₂ hGt).symm.trans h2.2))

/-- Constructive minimum of `r v` over `{v ∈ vs | h w (r v) = h v (r v)}` initialized at `acc`,
using an explicit zero-axiom Boolean equality tester `eqObs`. -/
def minAgreeBound {W : Type u} {Obs : Type v} (eqObs : Obs → Obs → Bool)
    (h : W → Nat → Obs) (r : W → Nat) (w : W) : List W → Nat → Nat
  | [], acc => acc
  | v :: vs, acc =>
    let acc' := if eqObs (h w (r v)) (h v (r v)) then natMin acc (r v) else acc
    minAgreeBound eqObs h r w vs acc'

/-- Simultaneous optimal safe stopping count `k*(w) = min_{v : h w (r v) = h v (r v)} r v`. -/
def optimalSafeStop {W : Type u} {Obs : Type v} (eqObs : Obs → Obs → Bool)
    (h : W → Nat → Obs) (r : W → Nat) (worlds : List W) (w : W) : Nat :=
  minAgreeBound eqObs h r w worlds (r w)

private theorem minAgreeBoundLeAcc {W : Type u} {Obs : Type v} (eqObs : Obs → Obs → Bool)
    (h : W → Nat → Obs) (r : W → Nat) (w : W) :
    ∀ vs acc, minAgreeBound eqObs h r w vs acc ≤ acc
  | [], acc => Nat.le_refl acc
  | v :: vs, acc => by
    dsimp only [minAgreeBound]
    cases eqObs (h w (r v)) (h v (r v)) with
    | false => exact minAgreeBoundLeAcc eqObs h r w vs acc
    | true =>
      exact Nat.le_trans (minAgreeBoundLeAcc eqObs h r w vs (natMin acc (r v)))
        (natMinLeLeft acc (r v))

private theorem minAgreeBoundLeMem {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (r : W → Nat) (w : W) :
    ∀ vs acc v, v ∈ vs → h w (r v) = h v (r v) →
      minAgreeBound eqObs h r w vs acc ≤ r v
  | [], _, _, hMem, _ => nomatch hMem
  | u :: vs, acc, v, hMem, hAgree => by
    dsimp only [minAgreeBound]
    cases hMem with
    | head =>
      have hEq : eqObs (h w (r u)) (h u (r u)) = true := (hEqObs _ _).mpr hAgree
      rw [hEq]
      exact Nat.le_trans (minAgreeBoundLeAcc eqObs h r w vs (natMin acc (r u)))
        (natMinLeRight acc (r u))
    | tail _ hTail =>
      cases eqObs (h w (r u)) (h u (r u)) with
      | false => exact minAgreeBoundLeMem hEqObs h r w vs acc v hTail hAgree
      | true => exact minAgreeBoundLeMem hEqObs h r w vs (natMin acc (r u)) v hTail hAgree

private theorem minAgreeBoundAttained {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (r : W → Nat) (w : W) :
    ∀ vs acc,
      minAgreeBound eqObs h r w vs acc = acc ∨
      ∃ v, v ∈ vs ∧ h w (r v) = h v (r v) ∧ minAgreeBound eqObs h r w vs acc = r v
  | [], acc => Or.inl rfl
  | u :: vs, acc => by
    dsimp only [minAgreeBound]
    cases hCheck : eqObs (h w (r u)) (h u (r u)) with
    | false =>
      cases hMemCheck : minAgreeBoundAttained hEqObs h r w vs acc with
      | inl hAcc => exact Or.inl hAcc
      | inr hEx =>
        rcases hEx with ⟨v, hv, hAgree, hEq⟩
        exact Or.inr ⟨v, .tail u hv, hAgree, hEq⟩
    | true =>
      have hAgreeU : h w (r u) = h u (r u) := (hEqObs _ _).mp hCheck
      cases minAgreeBoundAttained hEqObs h r w vs (natMin acc (r u)) with
      | inl hAcc =>
        cases Nat.le_total acc (r u) with
        | inl hLe =>
          exact Or.inl (hAcc.trans (natMinEqLeft hLe))
        | inr hGe =>
          exact Or.inr ⟨u, .head vs, hAgreeU, hAcc.trans (natMinEqRight hGe)⟩
      | inr hEx =>
        rcases hEx with ⟨v, hv, hAgree, hEq⟩
        exact Or.inr ⟨v, .tail u hv, hAgree, hEq⟩

theorem optimalSafeStopLeSelf {W : Type u} {Obs : Type v} (eqObs : Obs → Obs → Bool)
    (h : W → Nat → Obs) (r : W → Nat) (worlds : List W) (w : W) :
    optimalSafeStop eqObs h r worlds w ≤ r w :=
  minAgreeBoundLeAcc eqObs h r w worlds (r w)

theorem optimalSafeStopLeAgree {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (r : W → Nat) (worlds : List W) (w v : W)
    (hMem : v ∈ worlds) (hAgree : h w (r v) = h v (r v)) :
    optimalSafeStop eqObs h r worlds w ≤ r v :=
  minAgreeBoundLeMem hEqObs h r w worlds (r w) v hMem hAgree

theorem optimalSafeStopAttained {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (r : W → Nat) (worlds : List W) (w : W) (hMem : w ∈ worlds) :
    ∃ v, v ∈ worlds ∧ h w (r v) = h v (r v) ∧
      optimalSafeStop eqObs h r worlds w = r v := by
  cases minAgreeBoundAttained hEqObs h r w worlds (r w) with
  | inl hSelf => exact ⟨w, hMem, rfl, hSelf⟩
  | inr hEx =>
    rcases hEx with ⟨v, hv, hAgree, hEq⟩
    exact ⟨v, hv, hAgree, hEq⟩

/-- Trigger predicate checking whether any world `v ∈ vs` has safe horizon `r v = n` and
matches `h v n = obs`. -/
def hasStopTrigger {W : Type u} {Obs : Type v} (eqObs : Obs → Obs → Bool)
    (h : W → Nat → Obs) (r : W → Nat) : List W → Nat → Obs → Bool
  | [], _, _ => false
  | v :: vs, n, obs =>
    if Nat.beq (r v) n && eqObs (h v n) obs then true
    else hasStopTrigger eqObs h r vs n obs

private theorem hasStopTriggerTrueIff {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (r : W → Nat) (n : Nat) (obs : Obs) :
    ∀ vs : List W, hasStopTrigger eqObs h r vs n obs = true ↔
      ∃ v, v ∈ vs ∧ r v = n ∧ h v n = obs
  | [] => ⟨fun hF => False.elim (Bool.noConfusion hF), fun ⟨_, hMem, _⟩ => nomatch hMem⟩
  | v :: vs => by
    constructor
    · intro hTrig
      change (if Nat.beq (r v) n && eqObs (h v n) obs then true
        else hasStopTrigger eqObs h r vs n obs) = true at hTrig
      cases hBeq : Nat.beq (r v) n with
      | false =>
        rw [hBeq] at hTrig
        obtain ⟨u, hu, hr, ho⟩ := (hasStopTriggerTrueIff hEqObs h r n obs vs).mp hTrig
        exact ⟨u, .tail v hu, hr, ho⟩
      | true =>
        rw [hBeq] at hTrig
        cases hObs : eqObs (h v n) obs with
        | true =>
          exact ⟨v, .head vs, natBeqTrueIff.mp hBeq, (hEqObs _ _).mp hObs⟩
        | false =>
          rw [hObs] at hTrig
          obtain ⟨u, hu, hr, ho⟩ := (hasStopTriggerTrueIff hEqObs h r n obs vs).mp hTrig
          exact ⟨u, .tail v hu, hr, ho⟩
    · rintro ⟨u, hu, hr, ho⟩
      change (if Nat.beq (r v) n && eqObs (h v n) obs then true
        else hasStopTrigger eqObs h r vs n obs) = true
      cases hu with
      | head =>
        have hBeq : Nat.beq (r v) n = true := natBeqTrueIff.mpr hr
        have hObs : eqObs (h v n) obs = true := (hEqObs _ _).mpr ho
        rw [hBeq, hObs]
        rfl
      | tail _ hTail =>
        have hRest := (hasStopTriggerTrueIff hEqObs h r n obs vs).mpr ⟨u, hTail, hr, ho⟩
        cases Nat.beq (r v) n && eqObs (h v n) obs with
        | true => rfl
        | false => exact hRest

/-- Canonical observation-compatible optimal safe stopping policy realizing `k*(w)`. -/
def optimalStopPolicy {W : Type u} {Obs : Type v} (eqObs : Obs → Obs → Bool)
    (h : W → Nat → Obs) (r : W → Nat) (worlds : List W) (n : Nat) (obs : Obs) : Bool :=
  if hasStopTrigger eqObs h r worlds n obs then false else true

theorem optimalStopPolicyStopsAt {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (r : W → Nat) (worlds : List W) (w : W) (hMem : w ∈ worlds) :
    StopsAt h (optimalStopPolicy eqObs h r worlds) w (optimalSafeStop eqObs h r worlds w) := by
  constructor
  · intro j hj
    dsimp only [optimalStopPolicy]
    cases hTrig : hasStopTrigger eqObs h r worlds j (h w j) with
    | false => rfl
    | true =>
      obtain ⟨v, hv, hr, ho⟩ := (hasStopTriggerTrueIff hEqObs h r j (h w j) worlds).mp hTrig
      have hAgree : h w (r v) = h v (r v) := by
        rw [hr]
        exact ho.symm
      have hLe := optimalSafeStopLeAgree hEqObs h r worlds w v hv hAgree
      exact False.elim (Nat.not_le_of_gt (hr ▸ hj) hLe)
  · dsimp only [optimalStopPolicy]
    obtain ⟨v, hv, hAgree, hEq⟩ := optimalSafeStopAttained hEqObs h r worlds w hMem
    have hTrig : hasStopTrigger eqObs h r worlds (optimalSafeStop eqObs h r worlds w)
        (h w (optimalSafeStop eqObs h r worlds w)) = true :=
      (hasStopTriggerTrueIff hEqObs h r _ _ worlds).mpr
        ⟨v, hv, hEq.symm, by rw [hEq]; exact hAgree.symm⟩
    rw [hTrig]
    rfl

/-- **Simultaneous Optimality (`optimalSafeStopSimultaneousMax`):**
for any observation-compatible policy `π` that stays safe on every world (`k w ≤ r w`),
its yield `k w` is simultaneously bounded by `k*(w) = optimalSafeStop eqObs h r worlds w`. -/
theorem optimalSafeStopSimultaneousMax {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (hRecall : PerfectRecall h)
    (r : W → Nat) (worlds : List W) (hAll : ∀ w, w ∈ worlds)
    (π : Nat → Obs → Bool) (k : W → Nat)
    (hStops : ∀ w, StopsAt h π w (k w) ∧ k w ≤ r w) :
    ∀ w, k w ≤ optimalSafeStop eqObs h r worlds w := by
  intro w
  obtain ⟨v, _, hAgree, hEq⟩ := optimalSafeStopAttained hEqObs h r worlds w (hAll w)
  have hKvLe : k v ≤ r v := (hStops v).2
  have hObsKv : h w (k v) = h v (k v) := hRecall w v (k v) (r v) hKvLe hAgree
  have hStopW : π (k v) (h w (k v)) = false := by
    rw [hObsKv]
    exact (hStops v).1.2
  have hKwLeKv : k w ≤ k v := by
    match Nat.lt_or_ge (k v) (k w) with
    | .inl hLt => exact False.elim (boolTrueFalseNe (((hStops w).1.1 (k v) hLt).symm.trans hStopW))
    | .inr hGe => exact hGe
  exact Nat.le_trans hKwLeKv (hEq ▸ hKvLe)

/-- **Fair Matched Stopping Theorem (`uniformStoppingIff`, `#[]` axioms):**
for any finite world family `worlds` with perfect-recall histories `h`, a single
observation-compatible stopping rule `π` satisfies `ℓ w ≤ k_π w ≤ r w` across all worlds **iff**
`∀ w v, h w (r v) = h v (r v) → ℓ w ≤ r v`. -/
theorem uniformStoppingIff {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (hRecall : PerfectRecall h)
    (worlds : List W) (hAll : ∀ w, w ∈ worlds)
    (l r : W → Nat) :
    (∃ (π : Nat → Obs → Bool) (k : W → Nat),
      ∀ w, StopsAt h π w (k w) ∧ l w ≤ k w ∧ k w ≤ r w) ↔
    (∀ w v, h w (r v) = h v (r v) → l w ≤ r v) := by
  constructor
  · rintro ⟨π, k, hSafe⟩ w v hAgree
    have hKvLe : k v ≤ r v := (hSafe v).2.2
    have hObsKv : h w (k v) = h v (k v) := hRecall w v (k v) (r v) hKvLe hAgree
    have hStopW : π (k v) (h w (k v)) = false := by
      rw [hObsKv]
      exact (hSafe v).1.2
    have hKwLeKv : k w ≤ k v := by
      match Nat.lt_or_ge (k v) (k w) with
      | .inl hLt => exact False.elim (boolTrueFalseNe (((hSafe w).1.1 (k v) hLt).symm.trans hStopW))
      | .inr hGe => exact hGe
    exact Nat.le_trans (hSafe w).2.1 (Nat.le_trans hKwLeKv hKvLe)
  · intro hCond
    refine ⟨optimalStopPolicy eqObs h r worlds, optimalSafeStop eqObs h r worlds, fun w => ?_⟩
    refine ⟨optimalStopPolicyStopsAt hEqObs h r worlds w (hAll w), ?_,
      optimalSafeStopLeSelf eqObs h r worlds w⟩
    obtain ⟨v, _, hAgree, hEq⟩ := optimalSafeStopAttained hEqObs h r worlds w (hAll w)
    rw [hEq]
    exact hCond w v hAgree

/-- Any safe observation-compatible policy at the `Dao.Core.Kernel.Observation.Frontier` of any
strictly monotone scalar order (`Rising worlds better`) must attain `k w = k*(w)` everywhere. -/
theorem risingFrontierAttainsOptimalStop {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (hRecall : PerfectRecall h)
    (r : W → Nat) (worlds : List W) (hAll : ∀ w, w ∈ worlds)
    {better : (W → Nat) → (W → Nat) → Prop}
    (hRising : Rising worlds better)
    {k : W → Nat}
    (hFront : Frontier (fun k' => ∃ π, ∀ w, StopsAt h π w (k' w) ∧ k' w ≤ r w) better k) :
    ∀ w, k w = optimalSafeStop eqObs h r worlds w := by
  obtain ⟨⟨π, hSafe⟩, hBest⟩ := hFront
  have hLe : ∀ w, k w ≤ optimalSafeStop eqObs h r worlds w :=
    optimalSafeStopSimultaneousMax hEqObs h hRecall r worlds hAll π k hSafe
  have hOptElig : ∃ π', ∀ w, StopsAt h π' w (optimalSafeStop eqObs h r worlds w) ∧
      optimalSafeStop eqObs h r worlds w ≤ r w :=
    ⟨optimalStopPolicy eqObs h r worlds, fun w =>
      ⟨optimalStopPolicyStopsAt hEqObs h r worlds w (hAll w),
       optimalSafeStopLeSelf eqObs h r worlds w⟩⟩
  intro w
  match Nat.lt_or_ge (k w) (optimalSafeStop eqObs h r worlds w) with
  | .inl hLt =>
    have hEx : Exceeds worlds (optimalSafeStop eqObs h r worlds) k :=
      ⟨fun v _ => hLe v, w, hAll w, hLt⟩
    exact False.elim (hBest _ hOptElig (hRising k _ hEx))
  | .inr hGe => exact Nat.le_antisymm (hLe w) hGe

/-! ### 4a. Exact Robustness Price `k_0* - k_d*` -/

theorem robustnessPriceLe {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (hRecall : PerfectRecall h)
    (r₀ rd : W → Nat) (hShrink : ∀ w, rd w ≤ r₀ w)
    (worlds : List W) (hAll : ∀ w, w ∈ worlds) (w : W) :
    optimalSafeStop eqObs h rd worlds w ≤ optimalSafeStop eqObs h r₀ worlds w := by
  obtain ⟨v, hv, hAgree0, hEq0⟩ := optimalSafeStopAttained hEqObs h r₀ worlds w (hAll w)
  have hAgreeD : h w (rd v) = h v (rd v) := hRecall w v (rd v) (r₀ v) (hShrink v) hAgree0
  have hLeD := optimalSafeStopLeAgree hEqObs h rd worlds w v hv hAgreeD
  rw [hEq0]
  exact Nat.le_trans hLeD (hShrink v)

def robustnessPrice {W : Type u} {Obs : Type v} (eqObs : Obs → Obs → Bool)
    (h : W → Nat → Obs) (r₀ rd : W → Nat) (worlds : List W) (w : W) : Nat :=
  optimalSafeStop eqObs h r₀ worlds w - optimalSafeStop eqObs h rd worlds w

theorem robustnessPriceEq {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs) (hRecall : PerfectRecall h)
    (r₀ rd : W → Nat) (hShrink : ∀ w, rd w ≤ r₀ w)
    (worlds : List W) (hAll : ∀ w, w ∈ worlds) (w : W) :
    optimalSafeStop eqObs h rd worlds w + robustnessPrice eqObs h r₀ rd worlds w =
      optimalSafeStop eqObs h r₀ worlds w :=
  addSubOfLe (robustnessPriceLe hEqObs h hRecall r₀ rd hShrink worlds hAll w)

/-- When observations already distinguish `w` from any world with a strictly smaller safe bound by
time `rd v` (and by time `r₀ v`), `optimalSafeStop` attains `r₀ w` and `rd w` respectively, so
the exact robustness price equals the shock reserve `d` whenever `rd w + d = r₀ w`. -/
theorem robustnessPriceSeparatedEqD {W : Type u} {Obs : Type v} {eqObs : Obs → Obs → Bool}
    (hEqObs : ∀ x y, eqObs x y = true ↔ x = y)
    (h : W → Nat → Obs)
    (r₀ rd : W → Nat) (d : Nat)
    (worlds : List W) (hAll : ∀ w, w ∈ worlds) (w : W)
    (hSep0 : ∀ v, v ∈ worlds → h w (r₀ v) = h v (r₀ v) → r₀ w ≤ r₀ v)
    (hSepD : ∀ v, v ∈ worlds → h w (rd v) = h v (rd v) → rd w ≤ rd v)
    (hDiff : rd w + d = r₀ w) :
    optimalSafeStop eqObs h r₀ worlds w = r₀ w ∧
    optimalSafeStop eqObs h rd worlds w = rd w ∧
    robustnessPrice eqObs h r₀ rd worlds w = d := by
  have hK0 : optimalSafeStop eqObs h r₀ worlds w = r₀ w := by
    obtain ⟨v, hv, hAgree, hEq⟩ := optimalSafeStopAttained hEqObs h r₀ worlds w (hAll w)
    exact Nat.le_antisymm (optimalSafeStopLeSelf eqObs h r₀ worlds w) (hEq ▸ hSep0 v hv hAgree)
  have hKD : optimalSafeStop eqObs h rd worlds w = rd w := by
    obtain ⟨v, hv, hAgree, hEq⟩ := optimalSafeStopAttained hEqObs h rd worlds w (hAll w)
    exact Nat.le_antisymm (optimalSafeStopLeSelf eqObs h rd worlds w) (hEq ▸ hSepD v hv hAgree)
  refine ⟨hK0, hKD, ?_⟩
  unfold robustnessPrice
  rw [hK0, hKD, ← hDiff]
  exact addSubCancelLeft (rd w) d

/-! ### 4b. `Dao.Core.Models.LandedCatch` Conservation Separation & Derived Shock Robustness Price -/

/-- A stopping rule `ask` achieves a `d`-shock-safe catch `k` from `B` breeders under season `H`
when the moored boat retains at least `2 + d` breeders (surviving a post-closing loss of `d`
breeders above the `Healthy` floor `2`) and every reachable state stays `Healthy`. -/
def SafeYieldShock (H B d : Nat) (ask : Nat → Bool) (k : Nat) : Prop :=
  (∃ r, Reach (fleet H ask) (fishing B 0) (moored r k) ∧ 2 + d ≤ r) ∧
  ViabilityKernel (fleet H ask) Healthy (fishing B 0)

theorem safeShockBound {H B d k : Nat} {ask : Nat → Bool}
    (h : SafeYieldShock H B d ask k) :
    k ≤ H ∧ k + (3 + d) ≤ B := by
  obtain ⟨⟨r, path, hRes⟩, _⟩ := h
  have log := auditReach path
  have h3d : 3 + d ≤ r + 1 := (Nat.add_right_comm 2 d 1) ▸ Nat.add_le_add_right hRes 1
  exact ⟨log.2.1, Nat.le_trans (Nat.add_le_add_left h3d k) (Nat.le_of_eq log.1)⟩

def BestSafeShock (H B d k : Nat) : Prop :=
  (∃ ask, SafeYieldShock H B d ask k) ∧ ∀ ask j, SafeYieldShock H B d ask j → j ≤ k

theorem bestSafeShockIff {H i d k : Nat} (season : i ≤ H) :
    BestSafeShock H (i + (3 + d)) d k ↔ k = i := by
  have hGo : ∀ j, j < i → cutoff i j = true := fun j hj => itePos' hj
  have hStop : cutoff i i = false := iteNeg' (Nat.lt_irrefl i)
  have hSum : i + (3 + d) = i + ((2 + d) + 1) :=
    congrArg (i + ·) (Nat.add_right_comm 2 d 1).symm
  have hSafeBase : SafeYield H (i + ((2 + d) + 1)) (cutoff i) i :=
    safeStop season (Nat.le_add_right 2 d) hGo (.inl hStop)
  have hReach : Reach (fleet H (cutoff i)) (fishing (i + (3 + d)) 0) (moored (2 + d) i) := by
    have hPre := haulPrefix H (cutoff i) (i + (3 + d)) i (2 + d) season hGo hSum
    exact Reach.trans hPre (Reach.ofStep (Step.tieUp (2 + d) i (.inl hStop) : Step H (cutoff i) _ _ _))
  have hGood : SafeYieldShock H (i + (3 + d)) d (cutoff i) i :=
    ⟨⟨2 + d, hReach, Nat.le_refl (2 + d)⟩, hSum ▸ hSafeBase.2⟩
  have hUpper : ∀ ask j, SafeYieldShock H (i + (3 + d)) d ask j → j ≤ i :=
    fun _ _ hj => leOfAddLeAddRight (3 + d) (safeShockBound hj).2
  constructor
  · intro ⟨⟨_, hk⟩, hBest⟩
    exact Nat.le_antisymm (hUpper _ k hk) (hBest _ _ hGood)
  · intro hEq
    subst k
    exact ⟨⟨cutoff i, hGood⟩, hUpper⟩

theorem fishingLogTail {O : Type} (sensor : State → O) (B : Nat) :
    ∀ {m n : Nat}, m ≤ n →
      ∃ pref : List O, fishingLog sensor B n = pref ++ fishingLog sensor B m
  | m, _, .refl => ⟨[], rfl⟩
  | m, n + 1, .step hLe => by
    obtain ⟨pref, hEq⟩ := fishingLogTail sensor B hLe
    refine ⟨sensor (fishing (B - (n + 1)) (n + 1)) :: pref, ?_⟩
    change sensor (fishing (B - (n + 1)) (n + 1)) :: fishingLog sensor B n = _
    rw [hEq]
    rfl

private theorem listAppendInjRight {α : Type} :
    ∀ {xs ys zs : List α}, xs.length = ys.length → xs ++ zs = ys ++ zs → xs = ys ∧ zs = zs
  | [], [], zs, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, hLen, _ => nomatch hLen
  | _ :: _, [], _, hLen, _ => nomatch hLen
  | x :: xs, y :: ys, zs, hLen, hEq => by
    have hHead : x = y := (List.cons.inj hEq).1
    have hTail : xs ++ zs = ys ++ zs := (List.cons.inj hEq).2
    have hLen' : xs.length = ys.length := Nat.succ.inj hLen
    have ih := listAppendInjRight hLen' hTail
    subst hHead
    exact ⟨congrArg (x :: ·) ih.1, rfl⟩

private theorem fishingLogLength {O : Type} (sensor : State → O) (B : Nat) :
    ∀ n : Nat, (fishingLog sensor B n).length = n + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (fishingLogLength sensor B n)

private theorem listDropFromAppend {α : Type} :
    ∀ (xs : List α) (zs : List α), (xs ++ zs).drop xs.length = zs
  | [], _ => rfl
  | _ :: xs, zs => listDropFromAppend xs zs

private theorem listDropLenOfEq {α : Type} {xs₁ xs₂ zs₁ zs₂ : List α}
    (hLen : xs₁.length = xs₂.length) (hEq : xs₁ ++ zs₁ = xs₂ ++ zs₂) : zs₁ = zs₂ := by
  have hDrop := congrArg (List.drop xs₁.length) hEq
  rw [listDropFromAppend xs₁ zs₁, hLen, listDropFromAppend xs₂ zs₂] at hDrop
  exact hDrop

private theorem listLengthAppend {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (listLengthAppend xs ys)).trans (Nat.succ_add xs.length ys.length).symm

private theorem fishingLogAgreeAtLe {O : Type} (sensor : State → O) (B₁ B₂ : Nat)
    {m n : Nat} (hLe : m ≤ n) (hEq : fishingLog sensor B₁ n = fishingLog sensor B₂ n) :
    fishingLog sensor B₁ m = fishingLog sensor B₂ m := by
  obtain ⟨p₁, hp₁⟩ := fishingLogTail sensor B₁ hLe
  obtain ⟨p₂, hp₂⟩ := fishingLogTail sensor B₂ hLe
  have hLen1 : (p₁ ++ fishingLog sensor B₁ m).length = n + 1 := hp₁ ▸ fishingLogLength sensor B₁ n
  have hLen2 : (p₂ ++ fishingLog sensor B₂ m).length = n + 1 := hp₂ ▸ fishingLogLength sensor B₂ n
  rw [listLengthAppend, fishingLogLength] at hLen1 hLen2
  have hPLen : p₁.length = p₂.length := addRightCancel (m + 1) (hLen1.trans hLen2.symm)
  exact listDropLenOfEq hPLen (hp₁.symm.trans (hEq.trans hp₂))

/-- Every `Dao.Core.Models.LandedCatch.fishingLog` history has `PerfectRecall`. -/
theorem fishingLogPerfectRecall {W : Type u} {O : Type}
    (sensor : State → O) (B : W → Nat) :
    PerfectRecall (fun w n => fishingLog sensor (B w) n) :=
  fun w v _ _ hLe hEq => fishingLogAgreeAtLe sensor (B w) (B v) hLe hEq

def fisheryBreeders : Bool → Nat
  | false => 4
  | true => 7

def fisherySafeLimit : Bool → Nat
  | false => 1
  | true => 4

def fisheryCoarseHist (w : Bool) (n : Nat) : MenuLog :=
  fishingLog (catchAndMenu 4) (fisheryBreeders w) n

def fisheryFineHist (w : Bool) (n : Nat) : MenuLog :=
  fishingLog (surveyAt 1) (fisheryBreeders w) n

def fisherySlack (B k : Nat) : Nat := (B - 3) - k

/-- `SafeYield` gives `k ≤ B - 3`. The slack is defined as `(B - 3) - k`, so the landed catch `k`
and the slack add up to `B - 3`. -/
theorem landedCatchConservationLaw {H B k : Nat} {ask : Nat → Bool}
    (hSafe : SafeYield H B ask k) :
    k + fisherySlack B k = B - 3 :=
  addSubOfLe (leSubOfAddLe (Nat.add_comm 3 k ▸ (safeBound hSafe).2))

/-- **`LandedCatch` Conservation Separation Theorem (`landedCatchConservationSeparation`, `#[]` axioms):**
Under matched `LandedCatch` dynamics (`B = 4` vs `B = 7`, season `H = 4`):
1. `BestSafe 4 4 1` and `BestSafe 4 7 4` establish the physical safe ceilings `r = [1, 4]`.
2. Under coarse `catchAndMenu 4` logs, `k*_coarse true = 1` and reserve slack `s*_coarse true = 3`.
3. Under fine `surveyAt 1` logs, `k*_fine true = 4` and reserve slack `s*_fine true = 0` (compulsory
   maximization spends all newly unlocked reserve slack down to `0`).
4. Exact conservation separation:
   `k*_fine true - k*_coarse true = s*_coarse true - s*_fine true`.
5. Under the SAME fine `surveyAt 1` logs, a voluntary stopping rule attains `[1, 2]` (`StopsAt`,
   `SafeYield` on both lakes), preserving positive reserve slack `fisherySlack 7 2 = 2`. -/
theorem landedCatchConservationSeparation :
    BestSafe 4 4 (fisherySafeLimit false) ∧
    BestSafe 4 7 (fisherySafeLimit true) ∧
    optimalSafeStop eqMenuLog fisheryCoarseHist fisherySafeLimit [false, true] false = 1 ∧
    optimalSafeStop eqMenuLog fisheryCoarseHist fisherySafeLimit [false, true] true = 1 ∧
    optimalSafeStop eqMenuLog fisheryFineHist fisherySafeLimit [false, true] false = 1 ∧
    optimalSafeStop eqMenuLog fisheryFineHist fisherySafeLimit [false, true] true = 4 ∧
    (let kCoarse := optimalSafeStop eqMenuLog fisheryCoarseHist fisherySafeLimit [false, true] true
     let kFine := optimalSafeStop eqMenuLog fisheryFineHist fisherySafeLimit [false, true] true
     let sCoarse := fisherySlack 7 kCoarse
     let sFine := fisherySlack 7 kFine
     sFine = 0 ∧ kFine - kCoarse = sCoarse - sFine) ∧
    (∃ (πVol : Nat → MenuLog → Bool),
      StopsAt fisheryFineHist πVol false 1 ∧
      StopsAt fisheryFineHist πVol true 2 ∧
      SafeYield 4 4 (fun n => πVol n (fisheryFineHist false n)) 1 ∧
      SafeYield 4 7 (fun n => πVol n (fisheryFineHist true n)) 2 ∧
      fisherySlack 7 2 = 2) := by
  have hBestSmall : BestSafe 4 4 (fisherySafeLimit false) :=
    (bestSafeIff (Nat.succ_le_succ (Nat.zero_le 3))).mpr rfl
  have hBestLarge : BestSafe 4 7 (fisherySafeLimit true) :=
    (bestSafeIff (Nat.le_refl 4)).mpr rfl
  have hKC0 : optimalSafeStop eqMenuLog fisheryCoarseHist fisherySafeLimit [false, true] false = 1 :=
    rfl
  have hKC1 : optimalSafeStop eqMenuLog fisheryCoarseHist fisherySafeLimit [false, true] true = 1 :=
    rfl
  have hKF0 : optimalSafeStop eqMenuLog fisheryFineHist fisherySafeLimit [false, true] false = 1 :=
    rfl
  have hKF1 : optimalSafeStop eqMenuLog fisheryFineHist fisherySafeLimit [false, true] true = 4 :=
    rfl
  let πVol : Nat → MenuLog → Bool := fun n obs =>
    if Nat.beq n 1 then (if eqMenuLog obs (fisheryFineHist false 1) then false else true)
    else if Nat.beq n 2 then false else true
  have hVolSmall : StopsAt fisheryFineHist πVol false 1 := by
    refine ⟨fun j hj => ?_, rfl⟩
    cases j with
    | zero => rfl
    | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hj))
  have hVolLarge : StopsAt fisheryFineHist πVol true 2 := by
    refine ⟨fun j hj => ?_, rfl⟩
    cases j with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ m => exact False.elim (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
  have hSafeVolSmall : SafeYield 4 4 (fun n => πVol n (fisheryFineHist false n)) 1 :=
    safeStop (Nat.succ_le_succ (Nat.zero_le 3)) (Nat.le_refl 2)
      (fun j hj => hVolSmall.1 j hj) (.inl hVolSmall.2)
  have hSafeVolLarge : SafeYield 4 7 (fun n => πVol n (fisheryFineHist true n)) 2 :=
    safeStop (r := 4) (Nat.le_add_right 2 2) (Nat.le_add_right 2 2)
      (fun j hj => hVolLarge.1 j hj) (.inl hVolLarge.2)
  exact ⟨hBestSmall, hBestLarge, hKC0, hKC1, hKF0, hKF1, ⟨rfl, rfl⟩,
    ⟨πVol, hVolSmall, hVolLarge, hSafeVolSmall, hSafeVolLarge, rfl⟩⟩

/-- Shock-safe limits derived directly from `BestSafeShock` for lakes `B = 4` and `B = 7` under
post-closing shock `d = 1` (`r_1 = [0, 3]`), using genuine `LandedCatch.surveyAt 1`. -/
def fishery47Shock1 : Bool → Nat
  | false => 0
  | true => 3

theorem landedCatchRobustnessPriceSurvey1 :
    BestSafeShock 4 4 0 (fisherySafeLimit false) ∧
    BestSafeShock 4 7 0 (fisherySafeLimit true) ∧
    BestSafeShock 4 4 1 (fishery47Shock1 false) ∧
    BestSafeShock 4 7 1 (fishery47Shock1 true) ∧
    optimalSafeStop eqMenuLog fisheryFineHist fisherySafeLimit [false, true] true = 4 ∧
    optimalSafeStop eqMenuLog fisheryFineHist fishery47Shock1 [false, true] true = 0 ∧
    robustnessPrice eqMenuLog fisheryFineHist fisherySafeLimit fishery47Shock1 [false, true] true = 4 :=
  ⟨(bestSafeShockIff (d := 0) (Nat.succ_le_succ (Nat.zero_le 3))).mpr rfl,
   (bestSafeShockIff (d := 0) (Nat.le_refl 4)).mpr rfl,
   (bestSafeShockIff (d := 1) (Nat.zero_le 4)).mpr rfl,
   (bestSafeShockIff (d := 1) (Nat.le_succ 3)).mpr rfl,
   rfl, rfl, rfl⟩

/-- Genuine `LandedCatch.surveyAt 2` on lakes `B = 5` and `B = 7` (`H = 4`) under `d = 0` vs
`d = 1`: all four bounds `[2, 4]` (`d = 0`) and `[1, 3]` (`d = 1`) are derived from
`BestSafeShock`, giving `k_0*(7) = 4`, `k_1*(7) = 1`, and robustness price `3`. -/
def fishery57Breeders : Bool → Nat
  | false => 5
  | true => 7

def fishery57Limit0 : Bool → Nat
  | false => 2
  | true => 4

def fishery57Shock1 : Bool → Nat
  | false => 1
  | true => 3

def fishery57Survey2Hist (w : Bool) (n : Nat) : MenuLog :=
  fishingLog (surveyAt 2) (fishery57Breeders w) n

theorem landedCatchRobustnessPriceSurvey2 :
    BestSafeShock 4 5 0 (fishery57Limit0 false) ∧
    BestSafeShock 4 7 0 (fishery57Limit0 true) ∧
    BestSafeShock 4 5 1 (fishery57Shock1 false) ∧
    BestSafeShock 4 7 1 (fishery57Shock1 true) ∧
    optimalSafeStop eqMenuLog fishery57Survey2Hist fishery57Limit0 [false, true] true = 4 ∧
    optimalSafeStop eqMenuLog fishery57Survey2Hist fishery57Shock1 [false, true] true = 1 ∧
    robustnessPrice eqMenuLog fishery57Survey2Hist fishery57Limit0 fishery57Shock1 [false, true] true = 3 :=
  ⟨(bestSafeShockIff (d := 0) (Nat.le_add_right 2 2)).mpr rfl,
   (bestSafeShockIff (d := 0) (Nat.le_refl 4)).mpr rfl,
   (bestSafeShockIff (d := 1) (Nat.le_add_right 1 3)).mpr rfl,
   (bestSafeShockIff (d := 1) (Nat.le_succ 3)).mpr rfl,
   rfl, rfl, rfl⟩

/-- Early-separation exact robustness price witness (`k_0*(true) - k_1*(true) = 1 = d`):
instantiates `robustnessPriceSeparatedEqD` directly on an explicit 2-world early survey (`n = 0`)
where both `BestSafeShock` ceilings (`[1, 4]` at `d = 0`, `[0, 3]` at `d = 1`) are separated
before `r_1(false) = 0`. -/
def earlySurveyHist (w : Bool) (_n : Nat) : Bool := w

theorem earlySurveyExactRobustnessPriceWitness :
    BestSafeShock 4 4 0 (fisherySafeLimit false) ∧
    BestSafeShock 4 7 0 (fisherySafeLimit true) ∧
    BestSafeShock 4 4 1 (fishery47Shock1 false) ∧
    BestSafeShock 4 7 1 (fishery47Shock1 true) ∧
    optimalSafeStop eqBool earlySurveyHist fisherySafeLimit [false, true] true = 4 ∧
    optimalSafeStop eqBool earlySurveyHist fishery47Shock1 [false, true] true = 3 ∧
    robustnessPrice eqBool earlySurveyHist fisherySafeLimit fishery47Shock1 [false, true] true = 1 := by
  have hExact := robustnessPriceSeparatedEqD eqBoolTrueIff earlySurveyHist
    fisherySafeLimit fishery47Shock1 1 [false, true]
    (fun b => by cases b with | false => exact .head _ | true => exact .tail _ (.head _))
    true
    (fun v _ hAgree => by
      cases v with
      | false => exact False.elim (boolTrueFalseNe hAgree)
      | true => exact Nat.le_refl 4)
    (fun v _ hAgree => by
      cases v with
      | false => exact False.elim (boolTrueFalseNe hAgree)
      | true => exact Nat.le_refl 3)
    rfl
  exact ⟨(bestSafeShockIff (d := 0) (Nat.succ_le_succ (Nat.zero_le 3))).mpr rfl,
         (bestSafeShockIff (d := 0) (Nat.le_refl 4)).mpr rfl,
         (bestSafeShockIff (d := 1) (Nat.zero_le 4)).mpr rfl,
         (bestSafeShockIff (d := 1) (Nat.le_succ 3)).mpr rfl,
         hExact⟩

end UniformStopping

end Dao.Alignment.Theory.VortexAndRepair
