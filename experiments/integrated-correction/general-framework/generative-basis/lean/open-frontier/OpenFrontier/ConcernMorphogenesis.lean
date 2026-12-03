import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import Becoming.Viability
import Becoming.GuardHorizon
import Becoming.PassThroughDiscovery
import Becoming.Clearing
import Becoming.Standpoints
import Becoming.Weightings
import Becoming.EvaluativeIndependence

/-!
# Endogenous Concern Morphogenesis Under Causal Reflux & Firewall-2 Ceiling (`OpenFrontier.ConcernMorphogenesis`)

`OF1` (Open Question 1 / `08-METHOD.md` §12 item 12), `L1` module (`0` Mathlib and `0` project-L2/L3 imports,
no direct `import Std` — `Std` enters transitively only via upstream `Becoming.Kernel.Modal -> GenerativeCore`;
`0` axioms on all authored declarations, only compiler-generated `.mk.injEq` lemmas depend on `propext`,
`0` `sorry`).

Formalizes how an embedded agent forms ontologies and concern scope endogenously under causal
reflux *without* prestated finite catalogs or extinction triggers, and proves the exact
Firewall-2 ceiling where reflux ends:

1. **Pre-Extinction Reflux Partition Split (`reflux_forces_partition_split`):**
   On a causal-reflux process `refluxProc` with extinction threshold `refluxFloor = 1`, the
   stationary coarse extinction-only quotient `coarseObs st := decide (refluxFloor < st.reserve)`
   merges reflux-coupled pre-extinction states (`reserve = 4` vs `reserve = 3`), refuting
   `Kernel.Modal.ExactSummary`, every `coarseObs`-closed certificate (`agree_refutes_closed_cert`),
   `GuardHorizon.UniformPolicy` (`fiber_of_uniform`), and any redundant relabelling
   `PassThroughDiscovery.augmentWithCopy coarseObs relabel` (`redundant_copy_cannot_restore_uniform`).
   Conversely, an endogenous history-driven pre-extinction split (`historySplitObs` /
   `splitReserveObs`, triggered by the `4 → 3` transient strictly above `refluxFloor`) separates
   the conflict (`PassThroughDiscovery.bypass_separates_conflict`), restores `ExactSummary`
   (`exactSummary_iff_fibers`), restores `GuardHorizon.UniformPolicy` and
   `GuardHorizon.FiberFeasible` (`fiber_of_uniform`), and certifies eternal `Viability.Kernel`
   (`Certificate.kernel`) without waiting for depletion/extinction.
2. **Reflux Induces `Weighting.IncreasingInOwn` on Continuation Closure
   (`coupled_reflux_induces_increasingInOwn_on_closure`):**
   When an embedded `RefluxUpdater` couples its internal weight update to causal reflux back
   onto its own continuation closure (`EvaluativeIndependence.ReachesAlong refluxRel · center`),
   the induced `Weighting.ranksNet` order genuinely satisfies `Becoming.Weighting.IncreasingInOwn`
   on that reflux closure (joining `Weighting.ranksNet_iff_beyond`,
   `Weighting.weighed_beyond_of_includes`, `Weighting.total_lt`,
   `Weighting.widensOwn_iff_every_increasingInOwn`, and `Weighting.some_increasingInOwn_reverses`).
3. **Firewall-2 Ceiling Where Reflux Ends (`one_way_dependent_never_forced_by_reflux`,
   `morphogenesis_respects_firewall2`):**
   Joining `Becoming.Clearing.center_not_derived`, `Clearing.undermines_within_renewal`,
   `Weighting.some_increasingInOwn_reverses`, and `Becoming.EvaluativeIndependence`: an uncoupled
   one-way dependent (zero reflux back onto the clearer) is never forced into concern or
   self-closure by persistence or reflux dynamics. No dynamical morphogenesis law entails
   normative counting of one-way dependents (`Independent.cannot_entail`), cleanly separating
   epistemic widening (forced along reflux) from normative counting (open offer `生生`,
   bridged to `EvaluativeIndependence.ScopeLadder`).
4. **Unbounded Morphogenetic Tower Without Prestated Catalog (`unbounded_morphogenetic_tower`):**
   An unindexed `Nat`-depth family of reflux-coupled stage models (with supplied observation
   refinements) escapes every fixed finite observation bound `B` (`B + 1 ≤ ys.length`
   contradiction via `Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep`,
   `Kernel.Modal.exactSummary_iff_fibers`, and `GuardHorizon.fiber_of_uniform`) and every finite
   indicator catalog (`Kernel.FiniteCounting.stock_unheld`), while each stage `n` admits an
   endogenous split `ExactSummary`, `UniformPolicy`, and `Viability.Kernel` certificate on its
   pre-extinction domain.

What is not shown: whether any empirical system satisfies the coupling, headroom, or
reflux-feedback hypotheses (`AGENTS.md` Rule 2). No ethical commitment or normative scope is
derived from dynamics (`not_entails` / Firewall 2).
-/

namespace OpenFrontier.ConcernMorphogenesis

open Becoming
open Generative

/-! ## Part 1: Pre-Extinction Reflux Partition Split & Restoration of Uniform Viability -/

/-- State of the causal-reflux plant: latent `mode : Bool` (`false` nominal, `true` reflux-coupled),
current `reserve : Nat`, and prior `prevReserve : Nat` recorded in endogenous trajectory history. -/
structure RefluxState where
  mode : Bool
  reserve : Nat
  prevReserve : Nat

/-- Extinction/depletion threshold: states with `reserve ≤ refluxFloor` have reached depletion. -/
def refluxFloor : Nat := 1

/-- Pre-extinction viability guard: `reserve` remains strictly above `refluxFloor`. -/
def aboveFloor (st : RefluxState) : Prop :=
  refluxFloor < st.reserve

/-- Coarse stationary partition: observes only whether the state is still above extinction floor,
merging distinct pre-extinction reflux regimes (`reserve = 4` and `reserve = 3`). -/
def coarseObs (st : RefluxState) : Bool :=
  decide (refluxFloor < st.reserve)

/-- Endogenous history-driven observation: records `(prevReserve, reserve)` without reading `mode`. -/
def historySplitObs (st : RefluxState) : Nat × Nat :=
  (st.prevReserve, st.reserve)

/-- Refined pre-extinction reserve reading `st.reserve` (extracted from the endogenous split). -/
def splitReserveObs (st : RefluxState) : Nat :=
  st.reserve

/-- Deterministic causal-reflux transition under action `a : Bool` (`false` = hold nominal,
`true` = engage coupled counter-action):
- Depleted states (`reserve ≤ 1`) collapse to `0`.
- Nominal mode (`mode = false`) stays viable at `reserve = 4` under `a = false`, collapsing on `a = true`.
- Coupled mode (`mode = true`) at `reserve = 4` undergoes a pre-extinction transient `4 → 3` (`> 1`)
  under `a = false`, and once at `reserve ≠ 4` stabilizes at `reserve = 3` (`> 1`) iff `a = true`. -/
def refluxStep (st : RefluxState) (a : Bool) : RefluxState :=
  match Nat.ble st.reserve refluxFloor with
  | true => ⟨st.mode, 0, st.reserve⟩
  | false =>
    match st.mode with
    | false =>
      match a with
      | false => ⟨false, 4, st.reserve⟩
      | true => ⟨false, 0, st.reserve⟩
    | true =>
      match Nat.beq st.reserve 4 with
      | true =>
        match a with
        | false => ⟨true, 3, st.reserve⟩
        | true => ⟨true, 0, st.reserve⟩
      | false =>
        match a with
        | true => ⟨true, 3, st.reserve⟩
        | false => ⟨true, 0, st.reserve⟩

/-- `Generative.Process` wrapping `refluxStep`. -/
def refluxProc : Process RefluxState Bool where
  step st a st' := st' = refluxStep st a

/-- One-step action-validity predicate: `a` keeps `st` strictly above `refluxFloor` at the next step. -/
def refluxGood (st : RefluxState) (a : Bool) : Prop :=
  aboveFloor (refluxStep st a)

/-- Context-indexed one-step liveness predicate for `Kernel.Modal.ExactSummary`. -/
def refluxLive (c : Bool) (st : RefluxState) : Prop :=
  refluxGood st c

/-- Nominal pre-extinction steady state (`reserve = 4, prev = 4`). -/
def nomSteady : RefluxState := ⟨false, 4, 4⟩

/-- Initially indistinguishable reflux-coupled pre-extinction state (`reserve = 4, prev = 4`). -/
def coupledInit : RefluxState := ⟨true, 4, 4⟩

/-- Post-transient pre-extinction split state (`reserve = 3 > 1 = refluxFloor`, `prev = 4`). -/
def coupledWarn : RefluxState := ⟨true, 3, 4⟩

/-- Post-adaptation stabilized coupled state (`reserve = 3 > 1 = refluxFloor`, `prev = 3`). -/
def coupledAdapted : RefluxState := ⟨true, 3, 3⟩

/-- Pre-extinction reachable domain spanning nominal and reflux-coupled trajectories (every member
satisfies `refluxFloor < st.reserve`, i.e., strictly pre-extinction). -/
def InPreExtinction (st : RefluxState) : Prop :=
  (st.mode = false ∧ st.reserve = 4) ∨
  (st.mode = true ∧ (st.reserve = 4 ∨ st.reserve = 3))

/-- Subtype carrier of pre-extinction reachable states. -/
abbrev PreExtinctionState : Type := { st : RefluxState // InPreExtinction st }

/-- Every state in `InPreExtinction` is strictly above `refluxFloor`. -/
theorem inPreExtinction_aboveFloor {st : RefluxState} (h : InPreExtinction st) :
    aboveFloor st := by
  cases h with
  | inl hNom =>
    unfold aboveFloor refluxFloor
    rw [hNom.2]
    exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
  | inr hCoup =>
    cases hCoup.2 with
    | inl h4 =>
      unfold aboveFloor refluxFloor
      rw [h4]
      exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
    | inr h3 =>
      unfold aboveFloor refluxFloor
      rw [h3]
      exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)

/-- Endogenous split policy reading only `st.reserve` (never reading `st.mode`): holds `false` at
`reserve = 4`, switches to `true` once the pre-extinction drop reaches `reserve = 3`. -/
def endogenousSplitPolicy (r : Nat) : Bool :=
  Nat.beq r 3

/-- Closed-loop process driven by `endogenousSplitPolicy (splitReserveObs st)`. -/
def splitClosedProc : Process RefluxState Unit where
  step st _ st' := st' = refluxStep st (endogenousSplitPolicy (splitReserveObs st))

/-- Closed-loop certificate set: `InPreExtinction` is contained in `aboveFloor` and preserved by
every `splitClosedProc` step. -/
theorem splitClosed_certificate :
    Viability.Certificate splitClosedProc aboveFloor InPreExtinction := by
  refine ⟨fun _ h => inPreExtinction_aboveFloor h, fun st _ st' hStep hIn => ?_⟩
  subst hStep
  cases hIn with
  | inl hNom =>
    unfold splitReserveObs endogenousSplitPolicy refluxStep refluxFloor
    rw [hNom.1, hNom.2]
    exact Or.inl ⟨rfl, rfl⟩
  | inr hCoup =>
    cases hCoup.2 with
    | inl h4 =>
      unfold splitReserveObs endogenousSplitPolicy refluxStep refluxFloor
      rw [hCoup.1, h4]
      exact Or.inr ⟨rfl, Or.inr rfl⟩
    | inr h3 =>
      unfold splitReserveObs endogenousSplitPolicy refluxStep refluxFloor
      rw [hCoup.1, h3]
      exact Or.inr ⟨rfl, Or.inr rfl⟩

/-- **Pre-Extinction Transient Splits History Before Extinction:**
Starting from the observationally merged pair `(nomSteady, coupledInit)` (`historySplitObs` equal
at `(4, 4)` and `coarseObs` equal at `true`), a single step under `endogenousSplitPolicy` reaches
`(nomSteady, coupledWarn)` where:
1. `coupledWarn` is still strictly pre-extinction (`aboveFloor coupledWarn`, `reserve = 3 > 1`);
2. `coarseObs` STILL merges `nomSteady` and `coupledWarn` (`true = true`);
3. `historySplitObs` strictly separates them (`(4, 4) ≠ (4, 3)`). -/
theorem pre_extinction_history_split_before_death :
    coarseObs nomSteady = coarseObs coupledInit ∧
    historySplitObs nomSteady = historySplitObs coupledInit ∧
    refluxStep nomSteady (endogenousSplitPolicy (splitReserveObs nomSteady)) = nomSteady ∧
    refluxStep coupledInit (endogenousSplitPolicy (splitReserveObs coupledInit)) = coupledWarn ∧
    aboveFloor coupledWarn ∧
    coarseObs nomSteady = coarseObs coupledWarn ∧
    historySplitObs nomSteady ≠ historySplitObs coupledWarn := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
  · intro h
    exact absurd (show (4 : Nat) = 3 from congrArg Prod.snd h) (by decide)

/-- **Coarse Quotient & Redundant-Copy Refutation:**
Because `coarseObs` merges `nomSteady` (viable only at `a = false`) and `coupledWarn` (viable
only at `a = true`):
1. `coarseObs` fails `Kernel.Modal.ExactSummary`;
2. `coarseObs` refutes every closed certificate via `Kernel.Modal.agree_refutes_closed_cert`;
3. `coarseObs` fails `GuardHorizon.UniformPolicy` both on `RefluxState` and on `PreExtinctionState`
   (via `GuardHorizon.fiber_of_uniform`);
4. Any redundant relabelling `PassThroughDiscovery.augmentWithCopy coarseObs relabel` STILL fails
   `UniformPolicy` (via `PassThroughDiscovery.redundant_copy_cannot_restore_uniform`). -/
theorem coarse_refutes_exactSummary_and_uniform :
    ¬ Kernel.Modal.ExactSummary refluxLive coarseObs ∧
    (∀ cert : RefluxState → Prop,
      Kernel.Modal.Closed (fun s t => coarseObs s = coarseObs t) cert →
      ¬ ((∀ s, refluxLive false s → cert s) ∧ (∀ s, cert s → refluxLive false s))) ∧
    ¬ GuardHorizon.UniformPolicy coarseObs refluxGood ∧
    ¬ GuardHorizon.UniformPolicy
        (fun st : PreExtinctionState => coarseObs st.1)
        (fun st : PreExtinctionState => refluxGood st.1) ∧
    (∀ {R : Type} (relabel : Bool → R),
      ¬ GuardHorizon.UniformPolicy
        (PassThroughDiscovery.augmentWithCopy coarseObs relabel) refluxGood) := by
  have hSame : coarseObs nomSteady = coarseObs coupledWarn := rfl
  have hNomF : refluxLive false nomSteady :=
    Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
  have hNomT : ¬ refluxLive true nomSteady := Nat.not_lt_zero 1
  have hWarnF : ¬ refluxLive false coupledWarn := Nat.not_lt_zero 1
  have hNoUnif : ¬ GuardHorizon.UniformPolicy coarseObs refluxGood := by
    intro hUnif
    obtain ⟨a, ha⟩ := GuardHorizon.fiber_of_uniform coarseObs refluxGood hUnif true
    cases a with
    | false => exact hWarnF (ha coupledWarn rfl)
    | true => exact hNomT (ha nomSteady rfl)
  refine ⟨?_, ?_, hNoUnif, ?_, ?_⟩
  · intro hEx
    have hFib := (Kernel.Modal.exactSummary_iff_fibers refluxLive coarseObs).mp hEx
    have hEq := hFib nomSteady coupledWarn hSame false
    exact hWarnF (hEq.mp hNomF)
  · intro cert hClosed
    exact (Kernel.Modal.agree_refutes_closed_cert
      (U := RefluxState) (Agree := fun s t => coarseObs s = coarseObs t)
      (PropU := refluxLive false) hSame hNomF hWarnF cert hClosed).2.2
  · intro hUnif
    let pNom : PreExtinctionState := ⟨nomSteady, Or.inl ⟨rfl, rfl⟩⟩
    let pWarn : PreExtinctionState := ⟨coupledWarn, Or.inr ⟨rfl, Or.inr rfl⟩⟩
    obtain ⟨a, ha⟩ := GuardHorizon.fiber_of_uniform
      (fun st : PreExtinctionState => coarseObs st.1)
      (fun st : PreExtinctionState => refluxGood st.1)
      hUnif true
    cases a with
    | false => exact hWarnF (ha pWarn rfl)
    | true => exact hNomT (ha pNom rfl)
  · intro _ relabel
    exact PassThroughDiscovery.redundant_copy_cannot_restore_uniform
      coarseObs relabel refluxGood hNoUnif

/-- Helper: `refluxGood` agrees across `PreExtinctionState` whenever `splitReserveObs` agrees. -/
theorem preExtinction_good_of_same_reserve (s t : PreExtinctionState)
    (hEq : splitReserveObs s.1 = splitReserveObs t.1) (c : Bool) :
    refluxGood s.1 c → refluxGood t.1 c := by
  intro hs
  cases hsIn : s.2 with
  | inl hsNom =>
    cases htIn : t.2 with
    | inl htNom =>
      unfold refluxGood refluxStep aboveFloor refluxFloor at hs ⊢
      rw [hsNom.1, hsNom.2] at hs
      rw [htNom.1, htNom.2]
      exact hs
    | inr htCoup =>
      cases htCoup.2 with
      | inl ht4 =>
        unfold refluxGood refluxStep aboveFloor refluxFloor at hs ⊢
        rw [hsNom.1, hsNom.2] at hs
        rw [htCoup.1, ht4]
        cases c with
        | false => exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
        | true => exact absurd hs (Nat.not_lt_zero 1)
      | inr ht3 =>
        have h43 : (4 : Nat) = 3 := hsNom.2.symm.trans (hEq.trans ht3)
        exact absurd h43 (by decide)
  | inr hsCoup =>
    cases hsCoup.2 with
    | inl hs4 =>
      cases htIn : t.2 with
      | inl htNom =>
        unfold refluxGood refluxStep aboveFloor refluxFloor at hs ⊢
        rw [hsCoup.1, hs4] at hs
        rw [htNom.1, htNom.2]
        cases c with
        | false => exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
        | true => exact absurd hs (Nat.not_lt_zero 1)
      | inr htCoup =>
        cases htCoup.2 with
        | inl ht4 =>
          unfold refluxGood refluxStep aboveFloor refluxFloor at hs ⊢
          rw [hsCoup.1, hs4] at hs
          rw [htCoup.1, ht4]
          exact hs
        | inr ht3 =>
          have h43 : (4 : Nat) = 3 := hs4.symm.trans (hEq.trans ht3)
          exact absurd h43 (by decide)
    | inr hs3 =>
      cases htIn : t.2 with
      | inl htNom =>
        have h34 : (3 : Nat) = 4 := hs3.symm.trans (hEq.trans htNom.2)
        exact absurd h34 (by decide)
      | inr htCoup =>
        cases htCoup.2 with
        | inl ht4 =>
          have h34 : (3 : Nat) = 4 := hs3.symm.trans (hEq.trans ht4)
          exact absurd h34 (by decide)
        | inr ht3 =>
          unfold refluxGood refluxStep aboveFloor refluxFloor at hs ⊢
          rw [hsCoup.1, hs3] at hs
          rw [htCoup.1, ht3]
          exact hs

/-- **Endogenous Split Restores `ExactSummary`, `UniformPolicy`, and Eternal `Viability.Kernel`:**
On `PreExtinctionState`, adjoining the endogenous history split (`historySplitObs` /
`augmentWithBypass coarseObs historySplitObs`):
1. Satisfies `Kernel.Modal.ExactSummary` (via `Kernel.Modal.exactSummary_iff_fibers`);
2. Admits `GuardHorizon.UniformPolicy` (and `augmentWithBypass` UniformPolicy, separating
   `nomSteady` and `coupledWarn` via `PassThroughDiscovery.bypass_separates_conflict`) and hence
   `GuardHorizon.FiberFeasible` (via `GuardHorizon.fiber_of_uniform`);
3. Places both `nomSteady` and `coupledInit` inside `Viability.Kernel splitClosedProc aboveFloor`
   (via `Viability.Certificate.kernel`), strictly preserving `aboveFloor` at every step! -/
theorem endogenous_split_restores_viability_pre_extinction :
    Kernel.Modal.ExactSummary
      (fun c (st : PreExtinctionState) => refluxLive c st.1)
      (fun st : PreExtinctionState => historySplitObs st.1) ∧
    GuardHorizon.UniformPolicy
      (PassThroughDiscovery.augmentWithBypass
        (fun st : PreExtinctionState => coarseObs st.1)
        (fun st : PreExtinctionState => historySplitObs st.1))
      (fun st : PreExtinctionState => refluxGood st.1) ∧
    GuardHorizon.FiberFeasible
      (fun st : PreExtinctionState => historySplitObs st.1)
      (fun st : PreExtinctionState => refluxGood st.1) ∧
    Viability.Kernel splitClosedProc aboveFloor nomSteady ∧
    Viability.Kernel splitClosedProc aboveFloor coupledInit := by
  have hEx : Kernel.Modal.ExactSummary
      (fun c (st : PreExtinctionState) => refluxLive c st.1)
      (fun st : PreExtinctionState => historySplitObs st.1) := by
    refine (Kernel.Modal.exactSummary_iff_fibers
      (fun c (st : PreExtinctionState) => refluxLive c st.1)
      (fun st : PreExtinctionState => historySplitObs st.1)).mpr ?_
    intro s t hEq c
    have hRes : splitReserveObs s.1 = splitReserveObs t.1 := congrArg Prod.snd hEq
    exact ⟨fun hs => preExtinction_good_of_same_reserve s t hRes c hs,
           fun ht => preExtinction_good_of_same_reserve t s hRes.symm c ht⟩
  have hUnifSplit : GuardHorizon.UniformPolicy
      (fun st : PreExtinctionState => historySplitObs st.1)
      (fun st : PreExtinctionState => refluxGood st.1) := by
    refine ⟨fun h => endogenousSplitPolicy h.2, fun st => ?_⟩
    cases hSt : st.2 with
    | inl hNom =>
      dsimp [refluxGood, historySplitObs, endogenousSplitPolicy, refluxStep, aboveFloor, refluxFloor]
      rw [hNom.1, hNom.2]
      exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))
    | inr hCoup =>
      cases hCoup.2 with
      | inl h4 =>
        dsimp [refluxGood, historySplitObs, endogenousSplitPolicy, refluxStep, aboveFloor, refluxFloor]
        rw [hCoup.1, h4]
        exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
      | inr h3 =>
        dsimp [refluxGood, historySplitObs, endogenousSplitPolicy, refluxStep, aboveFloor, refluxFloor]
        rw [hCoup.1, h3]
        exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
  have hUnifBypass : GuardHorizon.UniformPolicy
      (PassThroughDiscovery.augmentWithBypass
        (fun st : PreExtinctionState => coarseObs st.1)
        (fun st : PreExtinctionState => historySplitObs st.1))
      (fun st : PreExtinctionState => refluxGood st.1) := by
    obtain ⟨pol, hPol⟩ := hUnifSplit
    exact ⟨fun p => pol p.2, fun st => hPol st⟩
  have hFib := GuardHorizon.fiber_of_uniform
    (fun st : PreExtinctionState => historySplitObs st.1)
    (fun st : PreExtinctionState => refluxGood st.1)
    hUnifSplit
  exact ⟨hEx, hUnifBypass, hFib,
    splitClosed_certificate.kernel (Or.inl ⟨rfl, rfl⟩),
    splitClosed_certificate.kernel (Or.inr ⟨rfl, Or.inl rfl⟩)⟩

/-- **Flagship Theorem 1 (`reflux_forces_partition_split`):**
Unifies the pre-extinction reflux obstruction and its constructive endogenous resolution:
1. A stationary coarse extinction-only quotient `coarseObs` (and any relabelled copy
   `PassThroughDiscovery.augmentWithCopy`) fails `Kernel.Modal.ExactSummary`, refutes every
   `coarseObs`-closed certificate (`agree_refutes_closed_cert`), and fails `GuardHorizon.UniformPolicy`
   (`fiber_of_uniform`, `redundant_copy_cannot_restore_uniform`).
2. Starting from merged pre-extinction starts `(nomSteady, coupledInit)`, a single reflux step
   triggers a split `historySplitObs nomSteady ≠ historySplitObs coupledWarn` strictly *before*
   extinction (`aboveFloor coupledWarn`, while `coarseObs` still merges them — forced also by
   `PassThroughDiscovery.bypass_separates_conflict`).
3. Adjoining the endogenous history split restores `ExactSummary`, restores `UniformPolicy`
   under `augmentWithBypass`, and secures eternal `Viability.Kernel` for both modes
   (`splitClosed_certificate.kernel`). -/
theorem reflux_forces_partition_split :
    (¬ Kernel.Modal.ExactSummary refluxLive coarseObs ∧
      (∀ cert : RefluxState → Prop,
        Kernel.Modal.Closed (fun s t => coarseObs s = coarseObs t) cert →
        ¬ ((∀ s, refluxLive false s → cert s) ∧ (∀ s, cert s → refluxLive false s))) ∧
      ¬ GuardHorizon.UniformPolicy coarseObs refluxGood ∧
      (∀ {R : Type} (relabel : Bool → R),
        ¬ GuardHorizon.UniformPolicy
          (PassThroughDiscovery.augmentWithCopy coarseObs relabel) refluxGood)) ∧
    (coarseObs nomSteady = coarseObs coupledInit ∧
      aboveFloor coupledWarn ∧
      coarseObs nomSteady = coarseObs coupledWarn ∧
      historySplitObs nomSteady ≠ historySplitObs coupledWarn) ∧
    (Kernel.Modal.ExactSummary
        (fun c (st : PreExtinctionState) => refluxLive c st.1)
        (fun st : PreExtinctionState => historySplitObs st.1) ∧
      GuardHorizon.UniformPolicy
        (PassThroughDiscovery.augmentWithBypass
          (fun st : PreExtinctionState => coarseObs st.1)
          (fun st : PreExtinctionState => historySplitObs st.1))
        (fun st : PreExtinctionState => refluxGood st.1) ∧
      Viability.Kernel splitClosedProc aboveFloor nomSteady ∧
      Viability.Kernel splitClosedProc aboveFloor coupledInit) := by
  let pNom : PreExtinctionState := ⟨nomSteady, Or.inl ⟨rfl, rfl⟩⟩
  let pWarn : PreExtinctionState := ⟨coupledWarn, Or.inr ⟨rfl, Or.inr rfl⟩⟩
  have hBypassSep : historySplitObs pNom.1 ≠ historySplitObs pWarn.1 :=
    PassThroughDiscovery.bypass_separates_conflict
      (fun st : PreExtinctionState => coarseObs st.1)
      (fun st : PreExtinctionState => historySplitObs st.1)
      (fun st : PreExtinctionState => refluxGood st.1)
      (x := pNom) (y := pWarn)
      rfl
      (fun a h1 h2 => match a with
        | false => Nat.not_lt_zero 1 h2
        | true => Nat.not_lt_zero 1 h1)
      endogenous_split_restores_viability_pre_extinction.2.1
  exact ⟨⟨coarse_refutes_exactSummary_and_uniform.1,
    coarse_refutes_exactSummary_and_uniform.2.1,
    coarse_refutes_exactSummary_and_uniform.2.2.1,
    coarse_refutes_exactSummary_and_uniform.2.2.2.2⟩,
   ⟨pre_extinction_history_split_before_death.1,
    pre_extinction_history_split_before_death.2.2.2.2.1,
    pre_extinction_history_split_before_death.2.2.2.2.2.1,
    hBypassSep⟩,
   ⟨endogenous_split_restores_viability_pre_extinction.1,
    endogenous_split_restores_viability_pre_extinction.2.1,
    endogenous_split_restores_viability_pre_extinction.2.2.2.1,
    endogenous_split_restores_viability_pre_extinction.2.2.2.2⟩⟩

/-! ## Part 2: Causal Reflux Induces `Weighting.IncreasingInOwn` on Continuation Closure -/

/-- Embedded reflux-coupled weight updater reinforcing initial weights `initPos` by `stepGain`
on causal-reflux feedback pulses against baseline `base`. -/
structure RefluxUpdater (X : Type) where
  items : List X
  own : X → Bool
  initPos : X → Nat
  base : X → Nat
  stepGain : Nat

/-- Number of positive reflux feedback pulses received by `x` strictly before step `t`. -/
def refluxHitCount {X : Type} (feedback : Nat → X → Bool) : Nat → X → Nat
  | 0, _ => 0
  | t + 1, x => refluxHitCount feedback t x + cond (feedback t x) 1 0

/-- Accumulated positive weight for `x` at step `t`. -/
def RefluxUpdater.posAt {X : Type} (U : RefluxUpdater X) (feedback : Nat → X → Bool) :
    Nat → X → Nat
  | 0, x => U.initPos x
  | t + 1, x => U.posAt feedback t x + cond (feedback t x) U.stepGain 0

/-- Induced net-weighted comparison (`U.ranksAt feedback t b a` means `a` is ranked above `b`). -/
def RefluxUpdater.ranksAt {X : Type} (U : RefluxUpdater X) (feedback : Nat → X → Bool)
    (t : Nat) : (X → Bool) → (X → Bool) → Prop :=
  Weighting.ranksNet U.items (U.posAt feedback t) U.base

theorem refluxHitCount_add {X : Type} (feedback : Nat → X → Bool) (s : Nat) (x : X) :
    ∀ d : Nat, refluxHitCount feedback s x ≤ refluxHitCount feedback (s + d) x
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (refluxHitCount_add feedback s x d) (Nat.le_add_right _ _)

theorem refluxHitCount_mono {X : Type} (feedback : Nat → X → Bool) {s t : Nat} (hle : s ≤ t)
    (x : X) : refluxHitCount feedback s x ≤ refluxHitCount feedback t x := by
  obtain ⟨d, hd⟩ := le_dest hle
  rw [hd]
  exact refluxHitCount_add feedback s x d

theorem RefluxUpdater.posAt_eq_init_add_mul {X : Type} (U : RefluxUpdater X)
    (feedback : Nat → X → Bool) :
    ∀ (t : Nat) (x : X), U.posAt feedback t x = U.initPos x + U.stepGain * refluxHitCount feedback t x
  | 0, x => (Nat.add_zero (U.initPos x)).symm
  | t + 1, x => by
    show U.posAt feedback t x + cond (feedback t x) U.stepGain 0 =
      U.initPos x + U.stepGain * (refluxHitCount feedback t x + cond (feedback t x) 1 0)
    rw [U.posAt_eq_init_add_mul feedback t x, Weighting.cond_mul U.stepGain (feedback t x),
      Nat.add_assoc, ← Nat.left_distrib]

theorem RefluxUpdater.posAt_mono {X : Type} (U : RefluxUpdater X) (feedback : Nat → X → Bool)
    {s t : Nat} (hle : s ≤ t) (x : X) :
    U.posAt feedback s x ≤ U.posAt feedback t x := by
  rw [U.posAt_eq_init_add_mul feedback s x, U.posAt_eq_init_add_mul feedback t x]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left U.stepGain (refluxHitCount_mono feedback hle x))
    (U.initPos x)

/-- Core monotonicity lift from pointwise weight bounds directly onto `Weighting.IncreasingInOwn`:
if `base < pos` on coupled `own` items and `base ≤ pos` on off-own items, `Weighting.ranksNet`
is `Weighting.IncreasingInOwn`. -/
theorem ranksNet_increasingInOwn_of_bounds {X : Type} {items : List X} {own : X → Bool}
    {pos base : X → Nat}
    (ownPos : ∀ x, x ∈ items → own x = true → base x < pos x)
    (offBase : ∀ y, y ∈ items → own y = false → base y ≤ pos y) :
    Weighting.IncreasingInOwn items own (Weighting.ranksNet items pos base) := by
  intro a b widens adds
  apply (Weighting.ranksNet_iff_beyond items pos base a b).mpr
  rw [Weighting.weighed_beyond_of_includes pos widens.1,
    Weighting.weighed_beyond_of_includes base widens.1, Nat.zero_add, Nat.add_zero]
  obtain ⟨x, xmem, xown, ha, hb⟩ := adds
  refine Weighting.total_lt ?_ ⟨x, xmem, ?_⟩
  · intro y ymem
    exact ListTests.cond_zero_le fun _ =>
      match hy : own y with
      | true => Nat.le_of_lt (ownPos y ymem hy)
      | false => offBase y ymem hy
  · show cond (a x && !b x) (base x) 0 < cond (a x && !b x) (pos x) 0
    rw [ha, hb]
    exact ownPos x xmem xown

/-- **Flagship Theorem 2 (`coupled_reflux_induces_increasingInOwn_on_closure`):**
When a `RefluxUpdater` couples `U.own` to the causal-reflux continuation closure
`EvaluativeIndependence.ReachesAlong refluxRel · center`, receives at least `K` reflux pulses
within horizon `T` on every closure item (`B < K * U.stepGain`), and keeps off-closure baseline
within initial slack (`U.base y ≤ U.initPos y`), then for every `t ≥ T`:
1. `U.ranksAt feedback t` genuinely satisfies `Becoming.Weighting.IncreasingInOwn` on
   `inRefluxClosure`;
2. Every course `a` widening `b` and adding to the reflux closure (`ReachesAlong refluxRel x center`)
   is ranked above `b` (`U.ranksAt feedback t b a`), and equivalently by every `IncreasingInOwn`
   order (`Weighting.widensOwn_iff_every_increasingInOwn`);
3. Any off-closure item kept by `b` beyond `a` (`ExceedsOn`) can still be reversed by some
   `IncreasingInOwn` order (`Weighting.some_increasingInOwn_reverses`). -/
theorem coupled_reflux_induces_increasingInOwn_on_closure
    {X : Type} (U : RefluxUpdater X)
    (refluxRel : X → X → Prop) (center : X)
    (inRefluxClosure : X → Bool)
    (hOwnEq : ∀ x, U.own x = inRefluxClosure x)
    (hClosure : ∀ x, x ∈ U.items →
      (inRefluxClosure x = true ↔ EvaluativeIndependence.ReachesAlong refluxRel x center))
    (feedback : Nat → X → Bool) {B K T : Nat}
    (ownBase : ∀ x, x ∈ U.items → inRefluxClosure x = true → U.base x ≤ B)
    (offBase : ∀ y, y ∈ U.items → inRefluxClosure y = false → U.base y ≤ U.initPos y)
    (probed : ∀ x, x ∈ U.items → inRefluxClosure x = true →
      K ≤ refluxHitCount feedback T x)
    (enough : B < K * U.stepGain) :
    (∀ t, T ≤ t →
      Weighting.IncreasingInOwn U.items U.own (U.ranksAt feedback t) ∧
      Weighting.IncreasingInOwn U.items inRefluxClosure (U.ranksAt feedback t)) ∧
    (∀ t, T ≤ t → ∀ a b : X → Bool,
      Weighting.WidensOn U.items a b →
      (∃ x, x ∈ U.items ∧ EvaluativeIndependence.ReachesAlong refluxRel x center ∧
        a x = true ∧ b x = false) →
      U.ranksAt feedback t b a ∧
      (∀ R, Weighting.IncreasingInOwn U.items inRefluxClosure R → R b a)) ∧
    (∀ a b : X → Bool, Weighting.ExceedsOn U.items b a →
      ∃ R, Weighting.IncreasingInOwn U.items inRefluxClosure R ∧ R a b ∧ ¬ R b a) := by
  have hInc : ∀ t, T ≤ t →
      Weighting.IncreasingInOwn U.items inRefluxClosure (U.ranksAt feedback t) := by
    intro t ht
    refine ranksNet_increasingInOwn_of_bounds ?_ ?_
    · intro x xmem xclos
      have hmul : K * U.stepGain ≤ U.stepGain * refluxHitCount feedback T x := by
        rw [Nat.mul_comm U.stepGain]
        exact Nat.mul_le_mul_right U.stepGain (probed x xmem xclos)
      have hT : U.base x < U.posAt feedback T x := by
        rw [U.posAt_eq_init_add_mul feedback T x]
        exact Nat.lt_of_le_of_lt (ownBase x xmem xclos)
          (Nat.lt_of_lt_of_le enough (Nat.le_trans hmul (Nat.le_add_left _ _)))
      exact Nat.lt_of_lt_of_le hT (U.posAt_mono feedback ht x)
    · intro y ymem yclos
      exact Nat.le_trans (offBase y ymem yclos) (U.posAt_mono feedback (Nat.zero_le t) y)
  have hIncOwn : ∀ t, T ≤ t →
      Weighting.IncreasingInOwn U.items U.own (U.ranksAt feedback t) :=
    fun t ht a b hWid ⟨x, hxMem, hxOwn, ha, hb⟩ =>
      hInc t ht a b hWid ⟨x, hxMem, (hOwnEq x).symm.trans hxOwn, ha, hb⟩
  refine ⟨fun t ht => ⟨hIncOwn t ht, hInc t ht⟩, fun t ht a b hWid ⟨x, hxMem, hxReach, ha, hb⟩ => ?_, ?_⟩
  · have hAdds : Weighting.AddsOwn U.items inRefluxClosure a b :=
      ⟨x, hxMem, (hClosure x hxMem).mpr hxReach, ha, hb⟩
    refine ⟨hInc t ht a b hWid hAdds, ?_⟩
    exact (Weighting.widensOwn_iff_every_increasingInOwn (items := U.items)
      (own := inRefluxClosure) (a := a) (b := b)).mp ⟨hWid, hAdds⟩
  · intro a b hExceeds
    exact Weighting.some_increasingInOwn_reverses hExceeds

/-- Direct static characterization on `Weighting.ranksNet`: whenever `base < pos` on the
causal-reflux closure (`ReachesAlong refluxRel · center`) and `base ≤ pos` off it,
`Weighting.ranksNet` is `IncreasingInOwn` on `inRefluxClosure`. -/
theorem reflux_closure_ranksNet_increasingInOwn
    {X : Type} (items : List X) (refluxRel : X → X → Prop) (center : X)
    (inRefluxClosure : X → Bool)
    (hClosure : ∀ x, x ∈ items →
      (inRefluxClosure x = true ↔ EvaluativeIndependence.ReachesAlong refluxRel x center))
    (pos base : X → Nat)
    (onClosure : ∀ x, x ∈ items → EvaluativeIndependence.ReachesAlong refluxRel x center →
      base x < pos x)
    (offClosure : ∀ y, y ∈ items → inRefluxClosure y = false → base y ≤ pos y) :
    Weighting.IncreasingInOwn items inRefluxClosure (Weighting.ranksNet items pos base) :=
  ranksNet_increasingInOwn_of_bounds
    (fun x hxMem hxBool => onClosure x hxMem ((hClosure x hxMem).mp hxBool))
    offClosure

/-! ## Part 3: Firewall-2 Ceiling — One-Way Dependents Never Forced by Reflux -/

/-- Course keeping all three formations in `Clearing` (including the one-way dependent `.dweller`). -/
def clearingAll : Clearing.Formation → Bool
  | .source => true
  | .clearer => true
  | .dweller => true

/-- Boolean reflux closure for the clearer in `Clearing`: `.source` (which feeds `.clearer`) and
`.clearer` itself, excluding the uncoupled one-way dependent `.dweller`. -/
def clearingRefluxClosure : Clearing.Formation → Bool
  | .source => true
  | .clearer => true
  | .dweller => false

/-- The three formations in `Clearing`. -/
def clearingItems : List Clearing.Formation :=
  [.source, .clearer, .dweller]

/-- **Flagship Theorem 3A (`one_way_dependent_never_forced_by_reflux`):**
Directly joins `Becoming.Clearing.center_not_derived`, `Becoming.Clearing.undermines_within_renewal`,
and `Becoming.Weighting.{ranksNet, some_increasingInOwn_reverses}`:
1. In `Clearing`, `valuation.Held`, `∀ f, valuation.SelfSignificance f`, and closure of significance
   along `flow.FedBy web` all hold, AND the clearer stays active and supported at every step `t`
   while `valuation.related (.clearer, 0) (.dweller, 0)` holds (one-way causal impact);
2. Yet the living one-way dependent `(.dweller, 0)` has `¬ Clearing.valuation.sig .clearer (.dweller, 0)`,
   `¬ Neutral Clearing.valuation.shares`, `¬ Clearing.valuation.Significant`, and
   `∀ n, ¬ Clearing.web.active (n + 2) .dweller`;
3. For the reflux closure `clearingRefluxClosure`, dropping the one-way dependent `.dweller`
   (`clearingRefluxClosure` vs `clearingAll`) is still strictly ranked above keeping it by an
   explicit `Weighting.IncreasingInOwn` order `R₁` (`Weighting.ranksNet` weighting reflux-coupled
   items above off-closure cost), while another `IncreasingInOwn` order `R₂` reverses it
   (`Weighting.some_increasingInOwn_reverses`) — proving total non-determination of the one-way
   dependent by reflux closure. -/
theorem one_way_dependent_never_forced_by_reflux :
    (Clearing.valuation.Held ∧
      (∀ f, Clearing.valuation.SelfSignificance f) ∧
      (∀ p e e', Clearing.valuation.sig p e → Clearing.flow.FedBy Clearing.web e e' →
        Clearing.valuation.sig p e') ∧
      Clearing.valuation.related (.clearer, 0) (.dweller, 0) ∧
      (∀ t, Clearing.web.active t .clearer ∧ Clearing.web.Supported t .clearer)) ∧
    (Clearing.valuation.living (.dweller, 0) ∧
      ¬ Clearing.valuation.sig .clearer (.dweller, 0) ∧
      ¬ Neutral Clearing.valuation.shares ∧
      ¬ Clearing.valuation.Significant ∧
      (∀ n, ¬ Clearing.web.active (n + 2) .dweller)) ∧
    (∃ R₁, Weighting.IncreasingInOwn clearingItems clearingRefluxClosure R₁ ∧
      R₁ clearingAll clearingRefluxClosure ∧
      ¬ R₁ clearingRefluxClosure clearingAll) ∧
    (∃ R₂, Weighting.IncreasingInOwn clearingItems clearingRefluxClosure R₂ ∧
      R₂ clearingRefluxClosure clearingAll ∧
      ¬ R₂ clearingAll clearingRefluxClosure) := by
  have hC := Clearing.center_not_derived
  have hU := Clearing.undermines_within_renewal
  let posW : Clearing.Formation → Nat
    | .source => 2
    | .clearer => 2
    | .dweller => 0
  let negW : Clearing.Formation → Nat
    | .source => 0
    | .clearer => 0
    | .dweller => 1
  let R₁ := Weighting.ranksNet clearingItems posW negW
  have hInc₁ : Weighting.IncreasingInOwn clearingItems clearingRefluxClosure R₁ := by
    intro a b widens ⟨x, _, xown, ha, hb⟩
    apply (Weighting.ranksNet_iff_beyond clearingItems posW negW a b).mpr
    rw [Weighting.weighed_beyond_of_includes posW widens.1,
      Weighting.weighed_beyond_of_includes negW widens.1, Nat.zero_add, Nat.add_zero]
    cases x with
    | dweller => exact Bool.noConfusion xown
    | source =>
      show cond (a .source && !b .source) 0 0 +
          (cond (a .clearer && !b .clearer) 0 0 +
            (cond (a .dweller && !b .dweller) 1 0 + 0)) <
        cond (a .source && !b .source) 2 0 +
          (cond (a .clearer && !b .clearer) 2 0 +
            (cond (a .dweller && !b .dweller) 0 0 + 0))
      rw [ha, hb]
      cases a .clearer <;> cases b .clearer <;>
        cases a .dweller <;> cases b .dweller <;> exact by decide
    | clearer =>
      show cond (a .source && !b .source) 0 0 +
          (cond (a .clearer && !b .clearer) 0 0 +
            (cond (a .dweller && !b .dweller) 1 0 + 0)) <
        cond (a .source && !b .source) 2 0 +
          (cond (a .clearer && !b .clearer) 2 0 +
            (cond (a .dweller && !b .dweller) 0 0 + 0))
      rw [ha, hb]
      cases a .source <;> cases b .source <;>
        cases a .dweller <;> cases b .dweller <;> exact by decide
  have hDrop : R₁ clearingAll clearingRefluxClosure := by
    show 4 + 0 < 4 + 1
    exact Nat.lt_succ_self 4
  have hNotKeep : ¬ R₁ clearingRefluxClosure clearingAll :=
    fun h => Nat.not_lt_of_le (Nat.le_of_lt hDrop) h
  have hBeyond : Weighting.ExceedsOn clearingItems clearingAll clearingRefluxClosure :=
    ⟨.dweller, .tail _ (.tail _ (.head _)), rfl, rfl⟩
  have hRev := Weighting.some_increasingInOwn_reverses (own := clearingRefluxClosure) hBeyond
  exact ⟨⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.2.2.2.2.1, hU.2.2.2.2.1⟩,
         ⟨hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2⟩,
         ⟨R₁, hInc₁, hDrop, hNotKeep⟩,
         hRev⟩

/-- **Flagship Theorem 3B (`morphogenesis_respects_firewall2`):**
Directly joins `Becoming.EvaluativeIndependence.{independent_of_dynamics, Independent.cannot_entail,
affected_strictly_weaker_yet_counts_every_dependent}` and `Becoming.Clearing.center_not_derived`:
1. For *any* dynamical morphogenesis law `morphLaw : D → Prop` (covering persistence, pre-extinction
   reflux splitting, and `IncreasingInOwn` convergence) satisfied by a witness `d : D`, and *any*
   normative target `Target : V → Prop` admitting a rival parameter `v₀ : V` with `¬ Target v₀`,
   `morphLaw` is `Independent` of `V` and NEVER entails `Target` (`¬ ∀ d' v', morphLaw d' → Target v'`);
2. Specialized to `Clearing`, any dynamical law satisfied by `d` NEVER entails counting the
   one-way dependent `(.dweller, 0)` from `.clearer`'s standpoint (`sig .clearer (.dweller, 0)`),
   witnessed by `Clearing.valuation.sig` and `Clearing.center_not_derived`;
3. Specialized to `EvaluativeIndependence.ScopeLadder`, any dynamical law NEVER entails
   `rungUnrestricted` (`∀ p t f, scope p t f`) whenever a non-universal scope exists, while
   `rungAffected` cleanly embeds `rungSustaining` (`ScopeLe`) and counts every affected one-way
   dependent as an open normative offer (`生生`), staying strictly below `rungUnrestricted`
   (`ScopeLt`) whenever a disconnected bystander exists. -/
theorem morphogenesis_respects_firewall2
    {D : Type} {V : Type} (morphLaw : D → Prop) {d : D} (hDyn : morphLaw d)
    (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀)
    {Pos F : Type} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop)
    (hBystander : ∃ p t f,
      ¬ EvaluativeIndependence.ReachesAlong rel_return (center p) f ∧ ¬ affected p t f) :
    EvaluativeIndependence.Independent (fun d' (_ : V) => morphLaw d') ∧
    ¬ (∀ d' v', morphLaw d' → Target v') ∧
    ¬ (∀ d' (sig : Clearing.Formation → Clearing.Formation × Nat → Prop),
        morphLaw d' → sig .clearer (.dweller, 0)) ∧
    ¬ (∀ d' (scope : Pos → Nat → F → Prop),
        morphLaw d' → ∀ p t f, scope p t f) ∧
    EvaluativeIndependence.ScopeLe
      (EvaluativeIndependence.rungSustaining rel_return center)
      (EvaluativeIndependence.rungAffected rel_return center affected) ∧
    EvaluativeIndependence.ScopeLt
      (EvaluativeIndependence.rungAffected rel_return center affected)
      EvaluativeIndependence.rungUnrestricted ∧
    (∀ p t f, affected p t f →
      EvaluativeIndependence.rungAffected rel_return center affected p t f) := by
  have hInd : EvaluativeIndependence.Independent (fun d' (_ : V) => morphLaw d') :=
    EvaluativeIndependence.independent_of_dynamics morphLaw
  have hNotTarget : ¬ (∀ d' v', morphLaw d' → Target v') :=
    hInd.cannot_entail (v := v₀) hDyn hRival
  have hIndClear : EvaluativeIndependence.Independent
      (fun d' (_ : Clearing.Formation → Clearing.Formation × Nat → Prop) => morphLaw d') :=
    EvaluativeIndependence.independent_of_dynamics morphLaw
  have hNotClear : ¬ (∀ d' (sig : Clearing.Formation → Clearing.Formation × Nat → Prop),
      morphLaw d' → sig .clearer (.dweller, 0)) :=
    hIndClear.cannot_entail (Target := fun sig => sig .clearer (.dweller, 0))
      (v := Clearing.valuation.sig) hDyn Clearing.center_not_derived.2.2.2.2.1
  have hIndScope : EvaluativeIndependence.Independent
      (fun d' (_ : Pos → Nat → F → Prop) => morphLaw d') :=
    EvaluativeIndependence.independent_of_dynamics morphLaw
  rcases hBystander with ⟨p₀, t₀, f₀, hNotReach₀, hNotAff₀⟩
  have hFailUnr : ¬ (∀ p t f, EvaluativeIndependence.rungSustaining rel_return center p t f) :=
    fun hall => hNotReach₀ (hall p₀ t₀ f₀)
  have hNotUnr : ¬ (∀ d' (scope : Pos → Nat → F → Prop),
      morphLaw d' → ∀ p t f, scope p t f) :=
    hIndScope.cannot_entail
      (Target := fun scope : Pos → Nat → F → Prop => ∀ p t f, scope p t f)
      (v := EvaluativeIndependence.rungSustaining rel_return center)
      hDyn hFailUnr
  have hAff := EvaluativeIndependence.affected_strictly_weaker_yet_counts_every_dependent
    rel_return center affected ⟨p₀, t₀, f₀, hNotReach₀, hNotAff₀⟩
  exact ⟨hInd, hNotTarget, hNotClear, hNotUnr,
    EvaluativeIndependence.rung2_le_rung4 rel_return center affected,
    hAff.1, hAff.2⟩

/-! ## Part 4: Unbounded Morphogenetic Tower Without Prestated Catalog -/

/-- State at stage `n` of the unbounded morphogenetic tower: latent reflux channel `channel : Nat`
(no prestated global `Site`/`cap` catalog) and current pre-extinction `reserve : Nat`. -/
structure TowerState where
  channel : Nat
  reserve : Nat

/-- Tower pre-extinction reserve floor (`1`). -/
def towerFloor : Nat := 1

/-- Tower pre-extinction viability guard: `towerFloor < st.reserve`. -/
def towerAboveFloor (st : TowerState) : Prop :=
  towerFloor < st.reserve

/-- Closed-loop transition for stage `n`: action `a : Nat` preserves pre-extinction `reserve = 3`
iff `a = st.channel`, and drops to `0` otherwise. -/
def towerStep (st : TowerState) (a : Nat) : TowerState :=
  if towerFloor < st.reserve then
    if a = st.channel then ⟨st.channel, 3⟩ else ⟨st.channel, 0⟩
  else
    ⟨st.channel, 0⟩

/-- Closed-loop process on `TowerState` driven by the split channel observation `st.channel`. -/
def towerSplitProc : Process TowerState Unit where
  step st _ st' := st' = towerStep st st.channel

/-- Contextual liveness predicate at tower stage `n : Nat`: channel `k` stays viable in context
`c` iff `c = k`. -/
def towerLive (_n c k : Nat) : Prop :=
  c = k

/-- Channel action validity at stage `n`: every active reflux channel `k < n` requires `a = k`
to remain above `towerFloor`. -/
def towerGood (n k a : Nat) : Prop :=
  k < n → a = k

/-- Every number occurring in `Undecided.upto n` is strictly below `n`. -/
theorem lt_of_mem_upto : ∀ {n k : Nat}, k ∈ Undecided.upto n → k < n
  | 0, _, h => nomatch h
  | n + 1, _, h => match mem_cons_cases h with
    | .inl hEq => Nat.lt_of_le_of_lt (Nat.le_of_eq hEq) (Nat.lt_succ_self n)
    | .inr hMem => Nat.lt_succ_of_lt (lt_of_mem_upto hMem)

/-- Active tower channels `Undecided.upto m` are pairwise separated under
`Kernel.Modal.ContextEq (towerLive n)`. -/
theorem tower_upto_distinctUnder_contextEq (n : Nat) :
    ∀ m : Nat, DistinctUnder (Kernel.Modal.ContextEq (towerLive n)) (Undecided.upto m)
  | 0 => trivial
  | m + 1 =>
    ⟨fun y hy hCtx =>
      have hLt : y < m := lt_of_mem_upto hy
      have hSame : towerLive n m y := (hCtx m).mp rfl
      Nat.ne_of_gt hLt hSame,
     tower_upto_distinctUnder_contextEq n m⟩

/-- Active tower channels `Undecided.upto m` are pairwise distinct under `Eq`. -/
theorem tower_upto_distinctUnder_eq :
    ∀ m : Nat, DistinctUnder (fun x y : Nat => x = y) (Undecided.upto m)
  | 0 => trivial
  | m + 1 =>
    ⟨fun _ hy hEq => Nat.ne_of_gt (lt_of_mem_upto hy) hEq,
     tower_upto_distinctUnder_eq m⟩

/-- At EVERY stage `n : Nat`, the split channel observation `fun k => k` satisfies
`Kernel.Modal.ExactSummary`, admits `GuardHorizon.UniformPolicy` for `towerGood n`, and keeps
every active pre-extinction state `⟨k, 3⟩` inside `Viability.Kernel towerSplitProc towerAboveFloor`. -/
theorem tower_stage_split_viable (n : Nat) :
    Kernel.Modal.ExactSummary (towerLive n) (fun k : Nat => k) ∧
    GuardHorizon.UniformPolicy (fun k : Nat => k) (towerGood n) ∧
    (∀ k, Viability.Kernel towerSplitProc towerAboveFloor ⟨k, 3⟩) := by
  have hEx : Kernel.Modal.ExactSummary (towerLive n) (fun k : Nat => k) :=
    (Kernel.Modal.exactSummary_iff_fibers (towerLive n) (fun k : Nat => k)).mpr
      fun _ _ hEq c => hEq ▸ Iff.rfl
  have hUnif : GuardHorizon.UniformPolicy (fun k : Nat => k) (towerGood n) :=
    ⟨fun k => k, fun _ _ => rfl⟩
  have hCert : Viability.Certificate towerSplitProc towerAboveFloor
      (fun st : TowerState => st.reserve = 3) := by
    refine ⟨fun _ h => ?_, fun st _ st' hStep hRes => ?_⟩
    · unfold towerAboveFloor towerFloor
      rw [h]
      exact Nat.lt_succ_of_lt (Nat.lt_succ_self 1)
    · subst hStep
      unfold towerStep towerFloor
      rw [hRes, if_pos (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)), if_pos rfl]
  exact ⟨hEx, hUnif, fun k => hCert.kernel rfl⟩

/-- **Finite Bound Escape (`tower_escapes_finite_bound`):**
For ANY fixed finite cardinality bound `B : Nat`, ANY observation carrier `Q : Type`, ANY finite
catalog `ys : List Q` with `ys.length ≤ B`, and ANY map `q : Nat → Q` landing in `ys` across
`Undecided.upto (B + 1)`:
1. `q` CANNOT be an `ExactSummary` of `towerLive (B + 1)` (joining `exactSummary_iff_fibers` and
   `Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep`);
2. `q` CANNOT support `GuardHorizon.UniformPolicy` for `towerGood (B + 1)` (joining
   `GuardHorizon.fiber_of_uniform` and `Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep`). -/
theorem tower_escapes_finite_bound (B : Nat) {Q : Type} (ys : List Q)
    (hLen : ys.length ≤ B) (q : Nat → Q)
    (hCover : ∀ k, k < B + 1 → q k ∈ ys) :
    ¬ Kernel.Modal.ExactSummary (towerLive (B + 1)) q ∧
    ¬ GuardHorizon.UniformPolicy q (towerGood (B + 1)) := by
  have hCovList : ∀ k, k ∈ Undecided.upto (B + 1) → q k ∈ ys :=
    fun k hk => hCover k (lt_of_mem_upto hk)
  refine ⟨fun hEx => ?_, fun hUnif => ?_⟩
  · have hFib := (Kernel.Modal.exactSummary_iff_fibers (towerLive (B + 1)) q).mp hEx
    have hCtxEq := Kernel.Modal.contextEq_is_grammar_class (towerLive (B + 1))
    have hCard : (Undecided.upto (B + 1)).length ≤ ys.length :=
      Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep
        hCtxEq.refl (fun h => hCtxEq.symm h)
        (tower_upto_distinctUnder_contextEq (B + 1) (B + 1))
        q hCovList (fun x y _ _ hq => hFib x y hq)
    rw [Kernel.FiniteCounting.upto_length (B + 1)] at hCard
    exact Nat.not_succ_le_self B (Nat.le_trans hCard hLen)
  · have hFeas := GuardHorizon.fiber_of_uniform q (towerGood (B + 1)) hUnif
    have hCard : (Undecided.upto (B + 1)).length ≤ ys.length :=
      Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep
        (fun x => rfl) (fun h => h.symm)
        (tower_upto_distinctUnder_eq (B + 1))
        q hCovList (fun x y hx hy hq => by
          obtain ⟨a, ha⟩ := hFeas (q x)
          have hax : a = x := ha x rfl (lt_of_mem_upto hx)
          have hay : a = y := ha y hq.symm (lt_of_mem_upto hy)
          exact hax.symm.trans hay)
    rw [Kernel.FiniteCounting.upto_length (B + 1)] at hCard
    exact Nat.not_succ_le_self B (Nat.le_trans hCard hLen)

theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

theorem eq_of_nat_beq_true : ∀ {m n : Nat}, Nat.beq m n = true → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (eq_of_nat_beq_true h)

/-- **Flagship Theorem 4 (`unbounded_morphogenetic_tower`):**
Without any prestated global `Site`/`cap` catalog:
1. Every stage `n : Nat` admits a constructive split `ExactSummary`, `UniformPolicy`, and eternal
   `Viability.Kernel` certificate (`tower_stage_split_viable`);
2. Every fixed finite observation bound `B : Nat` (`ys.length ≤ B`) is exceeded at stage `B + 1`,
   refuting both `ExactSummary` and `UniformPolicy` (`tower_escapes_finite_bound`);
3. Globally across `Nat`, no finite catalog `stock : List (Nat → Bool)` can enumerate all
   reflux-channel indicator distinctions `fun n k => Nat.beq n k` (directly joining
   `Becoming.Kernel.FiniteCounting.stock_unheld`). -/
theorem unbounded_morphogenetic_tower :
    (∀ n : Nat,
      Kernel.Modal.ExactSummary (towerLive n) (fun k : Nat => k) ∧
      GuardHorizon.UniformPolicy (fun k : Nat => k) (towerGood n) ∧
      (∀ k, Viability.Kernel towerSplitProc towerAboveFloor ⟨k, 3⟩)) ∧
    (∀ (B : Nat) {Q : Type} (ys : List Q), ys.length ≤ B →
      ∀ q : Nat → Q, (∀ k, k < B + 1 → q k ∈ ys) →
      ¬ Kernel.Modal.ExactSummary (towerLive (B + 1)) q ∧
      ¬ GuardHorizon.UniformPolicy q (towerGood (B + 1))) ∧
    (∀ stock : List (Nat → Bool),
      ¬ ∀ n : Nat, ∃ b, b ∈ stock ∧ (∀ k, b k = Nat.beq n k)) := by
  refine ⟨tower_stage_split_viable, fun B _ ys hLen q hCov => tower_escapes_finite_bound B ys hLen q hCov,
    fun stock => ?_⟩
  exact Kernel.FiniteCounting.stock_unheld
    (B := Nat → Bool)
    (same := fun f g => ∀ k, f k = g k)
    (fun _ _ h k => (h k).symm)
    (fun _ _ _ h1 h2 k => (h1 k).trans (h2 k))
    stock
    (fun n k => Nat.beq n k)
    (fun m n hlt hEq => by
      have hm : Nat.beq m m = true := nat_beq_refl m
      have hn : Nat.beq n m = true := (hEq m).symm.trans hm
      have heq : n = m := eq_of_nat_beq_true hn
      exact Nat.ne_of_lt hlt heq.symm)

end OpenFrontier.ConcernMorphogenesis
