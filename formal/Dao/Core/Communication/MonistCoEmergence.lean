import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Communication.SubsystemFactorization
import Dao.Core.Communication.CausalGraphOrigin

set_option autoImplicit false
set_option genInjectivity false

/-!
# Perturbation-Induced Four-Face Co-Emergence and Co-Emergence Tensions on a Single Monist Substrate

Starting from a single minimal perturbation-bearing monist substrate `MonistPertWeb X K` carrying
only a deterministic step map `step : X → X` and a perturbation family `pert : K → X → X` — with
no preset `Cut`, no product carrier `I → V`, no separate action alphabet, no preset observation
window `obs`, no preset `guard`, and no preset `WriteGraph` — what four structural faces emerge
together once a candidate region `S : K → Prop` and reference pattern `x₀ : X` are specified, and
what sharp structural tensions govern their co-emergence?

**Main theorem.** `regionClosedIffNoCrossStep`: quotient-free region closure `RegionClosed W S`
holds if and only if no exterior perturbation `j` (`¬ S j`) can cross the `PertOut W.pert S`
boundary in one step of `W.step`; on any exact cut (`ExactForPert`), this coincides identically
with autonomous body dynamics (`exactCutMatchesRegionClosed`).

**Main theorem.** `siteSystemPertGraphIffTurns`: on any constructive finite `SiteSystem X I V`
with `pert (i, v) x := write x i v`, site-level exclusion `PertOut pert (fun m => m.1 = k)`
characterizes coordinate equality `read x k = read y k`, and its induced site causal graph
`sitePertCausalGraph` coincides with counterfactual coordinate sensitivity (`SiteTurns`) and
recovers `CausalGraphOrigin.inducedWriteGraph` on realized product dynamics without function
extensionality.

**Main theorem.** `endoCanKeepExactCutIffOneOperator`: the endogenous self-keeping core
`EndoCanKeep W S x₀` is `Observation.Closed` under `PertOut W.pert S` without any cut bijection,
and whenever an exact cut `c` exists, it coincides identically with `OneOperator.CanKeep` on the
induced triple `endoTripleOfCut W S x₀ c`.

**Main theorem.** `isolationVsSensingDilemma`: Graph Isolation and Window Opening are in exact
structural tension — `RegionClosed W S` forces `DynPrefixEq` at every horizon `T` (blinding every
`FiniteLog.SoundAlarm` and refuting `FiniteLog.ExactPrefixCert` on any external property split
within a `PertOut` class), whereas with decidable `PertOut`, any finite-horizon window split
`¬ DynPrefixEq W S T x y` constructively extracts a cross-cut causal edge `EnvToRegion W S`
(`windowSplitConstructsCrossCutEdge`).

**Main theorem.** `stronglyConnectedTrivializesEndoGuard`: whenever every state can return to
`[x₀]_S` under `RegionProcess W S` (for instance on a periodic bijection with an identity
perturbation), `EndoCanKeep W S x₀` holds everywhere trivially under any constant internal policy;
hence a non-trivial endogenous guard strictly requires irreversible dynamics.

**Main theorem.** `strictlyDecreasingRankForbidsEndoCanKeep` and `finiteEndoCanKeepForcesCycle`:
any strict `Nat`-rank descent across guarded region transitions empties `Gfp (regionChooseOp ...)`,
and on any finitely listed carrier `all : List X`, every state in `EndoCanKeep W S x₀` generates
an arbitrarily long chain that constructively witnesses a duplicate (`HasDuplicate`) and a
reachable positive-length state cycle (`OrderAndCycles.EdgeReach`) inside `EndoCanKeep`.

**Main theorem.** `buildWeb8FourFaceSeparation`: flipping a single transition in the flat 8-state
single-constructor family `buildWeb8` simultaneously separates all four derived faces between
`isolatedWeb8` and `coupledWeb8` (graph closure vs cross-cut edge, permanent prefix blindness vs
horizon-1 window opening, constant-policy failure within two steps vs adaptive `PertOut`-readable
even-step recurrence to `[calmMild]_S` on the same `RegionProcess`, and non-trivial `EndoCanKeep`
excluding `gone*`), paired with the dumb-baseline dual `deadSinkAlsoInhabitsEndoCanKeep` at
`x₀ = goneMild` and two 4-state separation witnesses (`blindChoiceSeparationWitness` and
`viabilityWithoutEndoCanKeepWitness`).

## Source -> Transformation -> Cost Ledger

- **Sources (explicitly exogenous, never derived from nothing):** a deterministic map
  `W.step : X → X`, a perturbation family `W.pert : K → X → X`, an exogenous candidate region
  `S : K → Prop`, an exogenous reference state `x₀ : X` (and a finite `SiteSystem` for the
  coordinate-graph bridge).
- **Transformation:** `PertOff`, `PertOut`, and `PertIn` simultaneously induce all four faces on
  one carrier `X` without quotients or cut bijections: (1) causal graph `pertCausalGraph` and
  closure predicates `RegionClosed`/`ExtClosed`; (2) dynamical observation window `DynPrefixEq`
  and `obsPrefix`; (3) internal choice process `RegionProcess`; (4) endogenous returnability guard
  `EndoReturnable` and self-keeping core `EndoCanKeep`.
- **Costs and walls:** (1) Isolation blinds the window while window opening requires cross-cut
  causal intrusion (`isolationVsSensingDilemma`); (2) non-trivial endogenous guards require
  irreversibility (`stronglyConnectedTrivializesEndoGuard`); (3) ongoing self-keeping forbids
  strict rank decay and requires state-level cycles on finite carriers
  (`strictlyDecreasingRankForbidsEndoCanKeep`, `finiteEndoCanKeepForcesCycle`); (4) dropping
  `pert` restores full cut gauge ambiguity (`droppingPertRecoversGaugeAmbiguity`); (5) choosing
  `S` and `x₀` remains normative (`monistPertWebCannotSelectRegionOrSeed`, `独 ⊭`).
- **Dumb baseline check:** `deadSinkAlsoInhabitsEndoCanKeep` proves that on `coupledWeb8`, the
  dead absorbing sink `goneMild` also inhabits `EndoCanKeep` (trivially under constant `.idle`),
  demonstrating that bare endogenous self-keeping cannot distinguish choice-sensitive living cycles
  from dead stasis without choice-sensitivity and explicit normative commitment (`独 ⊭`). On
  `coupledWeb8` at `x₀ = calmMild`, every constant internal policy enters `goneHarsh` within two
  steps from `calmHarsh`, whereas the `PertOut`-readable adaptive policy recurs to `[calmMild]_S`
  at every even step `2 * k`.

## Assumes and Does Not Show

- **Assumes:** deterministic `W.step : X → X`, externally supplied `W.pert : K → X → X`, exogenous
  `S : K → Prop`, and exogenous `x₀ : X`. `windowSplitConstructsCrossCutEdge` assumes decidability
  of `PertOut W.pert S`. `finiteEndoCanKeepForcesCycle` assumes a finite listing `all : List X`.
- **Does not show (`验 ⊭`, `独 ⊭`):** does not derive `W.pert`, `S`, or `x₀` from `W.step` alone;
  does not unify open-ended compositional syntax or multi-stock resource conservation inside
  `MonistPertWeb`; and descriptive laws of `MonistPertWeb` cannot entail which region `S` or
  reference state `x₀` ought to be privileged (`Boundaries.ParamIndep`).
-/

namespace Dao.Core.Communication.MonistCoEmergence

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Communication.SubsystemFactorization
open Dao.Core.Communication.CausalGraphOrigin

universe u v w v₁ w₁ p

/-! ## 1. Single Minimal Substrate and Four Derived Faces -/

/-- Minimal single-substrate perturbation web: a carrier `X`, one deterministic step map
`step : X → X`, and one perturbation family `pert : K → X → X`. No cut bijection, product type,
action alphabet, observation readout, guard predicate, or causal graph is smuggled in. -/
structure MonistPertWeb (X : Type u) (K : Type v) where
  step : X → X
  pert : K → X → X

/-- Underlying unfactored monist system obtained by forgetting `pert`. -/
def MonistPertWeb.toMonist {X : Type u} {K : Type v} (W : MonistPertWeb X K) : Monist X :=
  ⟨W.step⟩

/-- Iterated deterministic orbit of `W.step`, reusing `SubsystemFactorization.Monist.orbit`. -/
def MonistPertWeb.orbit {X : Type u} {K : Type v} (W : MonistPertWeb X K) : Nat → X → X :=
  W.toMonist.orbit

/-! ### Face 1: Causal Graph and Region Closure -/

/-- Equivalence generated by all perturbations other than `k` (for single-action-per-site `K`). -/
def PertOff {X : Type u} {K : Type v} (pert : K → X → X) (k : K) : X → X → Prop :=
  PertEq (fun m : {m : K // m ≠ k} => pert m.1)

/-- Quotient-free spatial equivalence of region `S`: equivalence generated by exterior
perturbations (`¬ S m`). Two states are `PertOut`-equivalent when they differ only outside `S`. -/
def PertOut {X : Type u} {K : Type v} (pert : K → X → X) (S : K → Prop) : X → X → Prop :=
  PertEq (fun m : {m : K // ¬ S m} => pert m.1)

/-- Quotient-free spatial equivalence of the exterior of `S`: equivalence generated by interior
perturbations (`S m`). -/
def PertIn {X : Type u} {K : Type v} (pert : K → X → X) (S : K → Prop) : X → X → Prop :=
  PertEq (fun m : {m : K // S m} => pert m.1)

/-- Single-step constructor for `PertOff`. -/
theorem pertOffStep {X : Type u} {K : Type v} {pert : K → X → X} {k j : K}
    (hNe : j ≠ k) (x : X) : PertOff pert k x (pert j x) :=
  PertEq.step (Pert := fun m : {m : K // m ≠ k} => pert m.1) ⟨j, hNe⟩ x

/-- Single-step constructor for `PertOut`. -/
theorem pertOutStep {X : Type u} {K : Type v} {pert : K → X → X} {S : K → Prop} {j : K}
    (hOut : ¬ S j) (x : X) : PertOut pert S x (pert j x) :=
  PertEq.step (Pert := fun m : {m : K // ¬ S m} => pert m.1) ⟨j, hOut⟩ x

/-- Single-step constructor for `PertIn`. -/
theorem pertInStep {X : Type u} {K : Type v} {pert : K → X → X} {S : K → Prop} {a : K}
    (hIn : S a) (x : X) : PertIn pert S x (pert a x) :=
  PertEq.step (Pert := fun m : {m : K // S m} => pert m.1) ⟨a, hIn⟩ x

/-- Single-index causal write graph induced from `W` (appropriate for single-action-per-site `K`):
edge `j → k` holds when perturbing `j` can alter `W.step x` modulo `PertOff W.pert k`. -/
def pertCausalGraph {X : Type u} {K : Type v} (W : MonistPertWeb X K) : WriteGraph K where
  edge j k := ∃ x : X, ¬ PertOff W.pert k (W.step x) (W.step (W.pert j x))

/-- Region `S` is dynamically closed (`RegionClosed`) when `W.step` preserves `PertOut W.pert S`. -/
def RegionClosed {X : Type u} {K : Type v} (W : MonistPertWeb X K) (S : K → Prop) : Prop :=
  ∀ x y, PertOut W.pert S x y → PertOut W.pert S (W.step x) (W.step y)

/-- Environment-to-region causal intrusion: some exterior perturbation `j` (`¬ S j`) changes
`W.step x` modulo `PertOut W.pert S`. -/
def EnvToRegion {X : Type u} {K : Type v} (W : MonistPertWeb X K) (S : K → Prop) : Prop :=
  ∃ j, ¬ S j ∧ ∃ x, ¬ PertOut W.pert S (W.step x) (W.step (W.pert j x))

/-- Exterior of `S` is dynamically closed when `W.step` preserves `PertIn W.pert S`. -/
def ExtClosed {X : Type u} {K : Type v} (W : MonistPertWeb X K) (S : K → Prop) : Prop :=
  ∀ x y, PertIn W.pert S x y → PertIn W.pert S (W.step x) (W.step y)

/-- Region-to-environment causal effect: some interior perturbation `a` (`S a`) changes
`W.step x` modulo `PertIn W.pert S`. -/
def RegionToEnv {X : Type u} {K : Type v} (W : MonistPertWeb X K) (S : K → Prop) : Prop :=
  ∃ a, S a ∧ ∃ x, ¬ PertIn W.pert S (W.step x) (W.step (W.pert a x))

/-! ### Face 2: Dynamical Observation Window -/

/-- `T`-step dynamical prefix equivalence on region `S`: `W.orbit t x` and `W.orbit t y` stay
`PertOut W.pert S`-equivalent for every `t ≤ T`. -/
def DynPrefixEq {X : Type u} {K : Type v} (W : MonistPertWeb X K) (S : K → Prop)
    (T : Nat) (x y : X) : Prop :=
  ∀ t, t ≤ T → PertOut W.pert S (W.orbit t x) (W.orbit t y)

/-- A readout `obs : X → O` is `PertOut W.pert S`-invariant when it agrees on every
`PertOut`-equivalent pair. -/
def PertOutInvariant {X : Type u} {K : Type v} {O : Type w}
    (W : MonistPertWeb X K) (S : K → Prop) (obs : X → O) : Prop :=
  ∀ x y, PertOut W.pert S x y → obs x = obs y

/-- Concrete `T`-step observation prefix `[obs (orbit 0 x), ..., obs (orbit T x)]`. -/
def obsPrefix {X : Type u} {K : Type v} {O : Type w}
    (W : MonistPertWeb X K) (obs : X → O) (T : Nat) (x : X) : List O :=
  (steps 0 (T + 1)).map (fun t => obs (W.orbit t x))

/-! ### Face 3: Internal Choice-Bearing Process -/

/-- Internal choice-bearing process on region `S`: internal perturbations `{a : K // S a}` act
immediately before `W.step` (`x ↦ W.step (W.pert a.1 x)`). -/
def RegionProcess {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) : Process X {a : K // S a} where
  step x a y := y = W.step (W.pert a.1 x)

/-- Closed-loop trajectory driven by an internal policy `π : X → {a : K // S a}`. -/
def regionPolicyOrbit {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (π : X → {a : K // S a}) : Nat → X → X
  | 0, x => x
  | t + 1, x =>
    let cur := regionPolicyOrbit W S π t x
    W.step (W.pert (π cur).1 cur)

/-- A policy is `PertOut`-readable when it picks the same internal action on every pair of
`PertOut`-equivalent states (no cut bijection required). -/
def PertOutReadablePolicy {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (π : X → {a : K // S a}) : Prop :=
  ∀ x y, PertOut W.pert S x y → π x = π y

/-- Every finite prefix of `regionPolicyOrbit` is a valid `Trace` of `RegionProcess W S`. -/
theorem regionPolicyOrbitTrace {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (π : X → {a : K // S a}) (x : X) :
    ∀ t : Nat, ∃ acts : List {a : K // S a},
      Trace (RegionProcess W S) x acts (regionPolicyOrbit W S π t x)
  | 0 => ⟨[], .nil x⟩
  | t + 1 => by
    obtain ⟨acts, hTr⟩ := regionPolicyOrbitTrace W S π x t
    let cur := regionPolicyOrbit W S π t x
    refine ⟨acts ++ [π cur], traceAppendIff.mpr ⟨cur, hTr, .cons rfl (.nil _)⟩⟩

/-! ### Face 4: Endogenous Returnability Guard and Self-Keeping Core -/

/-- Endogenous returnability guard relative to reference state `x₀`: from `x`, some finite trace of
internal perturbations in `S` reaches a state `PertOut`-equivalent to `x₀`. -/
def EndoReturnable {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ x : X) : Prop :=
  ∃ (acts : List {a : K // S a}) (y : X),
    Trace (RegionProcess W S) x acts y ∧ PertOut W.pert S x₀ y

/-- Quotient-free choice operator on region `S`: there is one internal action `a : {k // S k}`
such that every `PertOut`-equivalent state `r` satisfies guard `G` and steps into `Kset`. -/
def regionChooseOp {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (G Kset : X → Prop) (x : X) : Prop :=
  Exists fun a : {k : K // S k} =>
    ∀ r : X, PertOut W.pert S x r → G r ∧ Kset (W.step (W.pert a.1 r))

/-- `regionChooseOp W S G` is a monotone predicate transformer. -/
theorem regionChooseOpMono {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (G : X → Prop) :
    MonotoneOp (regionChooseOp W S G) :=
  fun _ _ hSub _ ⟨a, ok⟩ => ⟨a, fun r hEq => ⟨(ok r hEq).1, hSub _ (ok r hEq).2⟩⟩

/-- Endogenous self-keeping core relative to `(S, x₀)`: greatest fixed point of `regionChooseOp`
over the endogenous returnability guard `EndoReturnable W S x₀`. -/
def EndoCanKeep {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X) : X → Prop :=
  Gfp (regionChooseOp W S (EndoReturnable W S x₀))

/-- `Gfp (regionChooseOp W S G)` is automatically `PertOut W.pert S`-closed with zero cut
bijection required. -/
theorem gfpRegionChooseOpClosed {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (G : X → Prop) :
    Closed (PertOut W.pert S) (Gfp (regionChooseOp W S G)) := by
  intro x hx y hxy
  obtain ⟨a, ok⟩ := (gfpFixed (regionChooseOpMono W S G) x).mp hx
  exact (gfpFixed (regionChooseOpMono W S G) y).mpr ⟨a, fun r hyr => ok r (.trans hxy hyr)⟩

/-- `EndoCanKeep W S x₀` is `PertOut W.pert S`-closed without any cut bijection. -/
theorem endoCanKeepClosed {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X) :
    Closed (PertOut W.pert S) (EndoCanKeep W S x₀) :=
  gfpRegionChooseOpClosed W S (EndoReturnable W S x₀)

/-- Every state in `Gfp (regionChooseOp W S G)` satisfies `G`. -/
theorem gfpRegionChooseOpSubGuard {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (G : X → Prop) {x : X}
    (hx : Gfp (regionChooseOp W S G) x) : G x := by
  obtain ⟨_, ok⟩ := (gfpFixed (regionChooseOpMono W S G) x).mp hx
  exact (ok x (.refl x)).1

/-- Every state in `EndoCanKeep W S x₀` satisfies `EndoReturnable W S x₀`. -/
theorem endoCanKeepSubReturnable {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X) {x : X}
    (hx : EndoCanKeep W S x₀ x) : EndoReturnable W S x₀ x :=
  gfpRegionChooseOpSubGuard W S (EndoReturnable W S x₀) hx

/-- Coinduction helper: a `PertOut`-closed set `K` inside `EndoReturnable W S x₀` preserved by a
`PertOut`-readable policy `π` lies inside `EndoCanKeep W S x₀`, and `regionPolicyOrbit` keeps `K`
and `EndoReturnable W S x₀` forever. -/
theorem endoCanKeepOfReadablePolicy {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X)
    (π : X → {a : K // S a}) (hRead : PertOutReadablePolicy W S π)
    (Kset : X → Prop) (hClosed : Closed (PertOut W.pert S) Kset)
    (hWithin : ∀ x, Kset x → EndoReturnable W S x₀ x)
    (hInv : ∀ x, Kset x → Kset (W.step (W.pert (π x).1 x))) :
    (∀ x, Kset x → EndoCanKeep W S x₀ x) ∧
    (∀ x, Kset x → ∀ t, Kset (regionPolicyOrbit W S π t x) ∧
      EndoReturnable W S x₀ (regionPolicyOrbit W S π t x)) := by
  have hPost : PostFixed (regionChooseOp W S (EndoReturnable W S x₀)) Kset := by
    intro x hx
    refine ⟨π x, fun r hxr => ?_⟩
    have hr : Kset r := hClosed x hx r hxr
    have hPi : π x = π r := hRead x r hxr
    exact ⟨hWithin r hr, hPi ▸ hInv r hr⟩
  have hOrb : ∀ x, Kset x → ∀ t, Kset (regionPolicyOrbit W S π t x) := by
    intro x hx t
    induction t with
    | zero => exact hx
    | succ t ih => exact hInv _ ih
  exact ⟨gfpGreatest hPost, fun x hx t => ⟨hOrb x hx t, hWithin _ (hOrb x hx t)⟩⟩

/-! ## 2. Exact Bridges to Existing Core Modules -/

/-- **Exact Characterization of `RegionClosed` (`regionClosedIffNoCrossStep`):**
`W.step` preserves `PertOut W.pert S` if and only if no single exterior perturbation `j` (`¬ S j`)
can cross the `PertOut W.pert S` boundary in one step of `W.step`. -/
theorem regionClosedIffNoCrossStep {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) :
    RegionClosed W S ↔ ∀ j, ¬ S j → ∀ x, PertOut W.pert S (W.step x) (W.step (W.pert j x)) := by
  constructor
  · intro hCl j hj x
    exact hCl x (W.pert j x) (pertOutStep hj x)
  · intro hNoCross x y hEq
    induction hEq with
    | refl z => exact .refl (W.step z)
    | step m z => exact hNoCross m.1 m.2 z
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Dual characterization of `ExtClosed`: `W.step` preserves `PertIn W.pert S` if and only if no
single interior perturbation `a` (`S a`) crosses the `PertIn W.pert S` boundary in one step. -/
theorem extClosedIffNoOutStep {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) :
    ExtClosed W S ↔ ∀ a, S a → ∀ x, PertIn W.pert S (W.step x) (W.step (W.pert a x)) := by
  constructor
  · intro hCl a ha x
    exact hCl x (W.pert a x) (pertInStep ha x)
  · intro hNoOut x y hEq
    induction hEq with
    | refl z => exact .refl (W.step z)
    | step m z => exact hNoOut m.1 m.2 z
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- `RegionClosed` rules out `EnvToRegion` (and dually `ExtClosed` rules out `RegionToEnv`). -/
theorem regionClosedNotEnvToRegion {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (hCl : RegionClosed W S) :
    ¬ EnvToRegion W S :=
  fun ⟨j, hj, x, hNe⟩ => hNe ((regionClosedIffNoCrossStep W S).mp hCl j hj x)

/-- **Exact Bridge to `SubsystemFactorization.Cut` (`exactCutMatchesRegionClosed`):**
given any cut `c : Cut X B E` exact for exterior perturbations (`ExactForPert`), `RegionClosed W S`
holds if and only if `c.bodyStep W.toMonist` is completely independent of the environment
coordinate `E` (strictly sharpening `dynCommutingPertImpliesAutonomous` to an exact equivalence). -/
theorem exactCutMatchesRegionClosed {X : Type u} {K : Type v} {B : Type v₁} {E : Type w₁}
    (W : MonistPertWeb X K) (S : K → Prop) (c : Cut X B E)
    (hEx : ExactForPert c (fun m : {m : K // ¬ S m} => W.pert m.1)) :
    (RegionClosed W S ↔ ∀ b e₁ e₂, c.bodyStep W.toMonist b e₁ = c.bodyStep W.toMonist b e₂) ∧
    (RegionClosed W S → ¬ c.EnvAffectsBody W.toMonist) := by
  have hEq : ∀ x y, c.sameBody x y ↔ PertOut W.pert S x y :=
    (exactForPertIffEq c (fun m : {m : K // ¬ S m} => W.pert m.1)).mp hEx
  have hIff : RegionClosed W S ↔
      ∀ b e₁ e₂, c.bodyStep W.toMonist b e₁ = c.bodyStep W.toMonist b e₂ := by
    constructor
    · intro hCl b e₁ e₂
      let x₁ := c.invFun (b, e₁)
      let x₂ := c.invFun (b, e₂)
      have hb₁ : c.obs x₁ = b := congrArg Prod.fst (c.right_inv (b, e₁))
      have hb₂ : c.obs x₂ = b := congrArg Prod.fst (c.right_inv (b, e₂))
      have hOut : PertOut W.pert S x₁ x₂ := (hEq x₁ x₂).mp (hb₁.trans hb₂.symm)
      exact (hEq (W.step x₁) (W.step x₂)).mpr (hCl x₁ x₂ hOut)
    · intro hAuto x y hOut
      have hSame : c.obs x = c.obs y := (hEq x y).mpr hOut
      have hx : c.obs (W.step x) = c.bodyStep W.toMonist (c.obs x) (c.env x) :=
        congrArg Prod.fst (cutFactorizesStep c W.toMonist x)
      have hy : c.obs (W.step y) = c.bodyStep W.toMonist (c.obs y) (c.env y) :=
        congrArg Prod.fst (cutFactorizesStep c W.toMonist y)
      refine (hEq (W.step x) (W.step y)).mp ?_
      change c.obs (W.step x) = c.obs (W.step y)
      rw [hx, hy, hSame]
      exact hAuto (c.obs y) (c.env x) (c.env y)
  exact ⟨hIff, fun hCl ⟨b, e₁, e₂, hNe⟩ => hNe (hIff.mp hCl b e₁ e₂)⟩

/-! ### Constructive Finite `SiteSystem` Bridge (Site-Level Exclusion) -/

/-- A constructive finite multi-site state space with coordinate reads, single-site writes, and
site-wise extensionality (requiring no function extensionality or `I → V` carrier). -/
structure SiteSystem (X : Type u) (I : Type v) (V : Type w) [DecidableEq I] where
  read : X → I → V
  write : X → I → V → X
  all : List I
  mem_all : ∀ i : I, i ∈ all
  read_write_self : ∀ x i v, read (write x i v) i = v
  read_write_other : ∀ x i j v, j ≠ i → read (write x i v) j = read x j
  ext : ∀ x y, (∀ i, read x i = read y i) → x = y

/-- Lift a `SiteSystem` and deterministic step map into a single-substrate `MonistPertWeb` with
perturbation indices `I × V` acting by `write x i v`. -/
def SiteSystem.toPertWeb {X : Type u} {I : Type v} {V : Type w} [DecidableEq I]
    (sys : SiteSystem X I V) (step : X → X) : MonistPertWeb X (I × V) where
  step := step
  pert m x := sys.write x m.1 m.2

/-- Site-level causal graph induced by `PertOut` excluding ALL writes to site `k`
(`fun m : I × V => m.1 = k`), rather than excluding only a single `(k, w)` write (which would
collapse to the total relation whenever `|V| ≥ 2`). -/
def sitePertCausalGraph {X : Type u} {I : Type v} {V : Type w} [DecidableEq I]
    (sys : SiteSystem X I V) (step : X → X) : WriteGraph I where
  edge j k := ∃ v : V, ∃ x : X,
    ¬ PertOut (sys.toPertWeb step).pert (fun m : I × V => m.1 = k)
        (step x) (step ((sys.toPertWeb step).pert (j, v) x))

/-- Direct counterfactual coordinate sensitivity on a `SiteSystem`: site `j` turns site `k` when
writing some value `v` to `j` can alter `read (step x) k`. -/
def SiteTurns {X : Type u} {I : Type v} {V : Type w} [DecidableEq I]
    (sys : SiteSystem X I V) (step : X → X) (j k : I) : Prop :=
  ∃ x : X, ∃ v : V, sys.read (step x) k ≠ sys.read (step (sys.write x j v)) k

/-- Sequential site patching along a list `l : List I`, skipping site `k`. -/
def SiteSystem.patchExcept {X : Type u} {I : Type v} {V : Type w} [DecidableEq I]
    (sys : SiteSystem X I V) (k : I) (target : X) : List I → X → X
  | [], x => x
  | i :: is, x =>
    let x' := if i = k then x else sys.write x i (sys.read target i)
    sys.patchExcept k target is x'

private theorem patchExceptPertOut {X : Type u} {I : Type v} {V : Type w} [DecidableEq I]
    (sys : SiteSystem X I V) (step : X → X) (k : I) (target : X) :
    ∀ (l : List I) (x : X),
      PertOut (sys.toPertWeb step).pert (fun m : I × V => m.1 = k) x (sys.patchExcept k target l x)
  | [], x => .refl x
  | i :: is, x => by
    unfold SiteSystem.patchExcept
    cases hEq : decEq i k with
    | isTrue hi =>
      rw [itePos' hi]
      exact patchExceptPertOut sys step k target is x
    | isFalse hNe =>
      rw [iteNeg' hNe]
      exact .trans (pertOutStep (pert := (sys.toPertWeb step).pert)
          (S := fun m : I × V => m.1 = k) (j := (i, sys.read target i)) hNe x)
        (patchExceptPertOut sys step k target is (sys.write x i (sys.read target i)))

private theorem patchExceptReadK {X : Type u} {I : Type v} {V : Type w} [DecidableEq I]
    (sys : SiteSystem X I V) (k : I) (target : X) :
    ∀ (l : List I) (x : X), sys.read (sys.patchExcept k target l x) k = sys.read x k
  | [], _ => rfl
  | i :: is, x => by
    unfold SiteSystem.patchExcept
    cases hEq : decEq i k with
    | isTrue hi =>
      rw [itePos' hi]
      exact patchExceptReadK sys k target is x
    | isFalse hNe =>
      rw [iteNeg' hNe]
      exact (patchExceptReadK sys k target is _).trans
        (sys.read_write_other x i k (sys.read target i) (fun h => hNe h.symm))

private theorem patchExceptReadOther {X : Type u} {I : Type v} {V : Type w} [DecidableEq I]
    (sys : SiteSystem X I V) (k : I) (target : X) :
    ∀ (l : List I) (x : X) (j : I),
      j ≠ k → (sys.read x j = sys.read target j ∨ j ∈ l) →
        sys.read (sys.patchExcept k target l x) j = sys.read target j
  | [], x, j, _, h => match h with
    | .inl hEq => hEq
    | .inr hMem => nomatch hMem
  | i :: is, x, j, hjk, h => by
    unfold SiteSystem.patchExcept
    cases hik : decEq i k with
    | isTrue hi =>
      rw [itePos' hi]
      refine patchExceptReadOther sys k target is x j hjk ?_
      cases h with
      | inl hEq => exact .inl hEq
      | inr hMem =>
        cases memConsCases hMem with
        | inl hji => exact absurd (hji.trans hi) hjk
        | inr hIn => exact .inr hIn
    | isFalse hNe =>
      rw [iteNeg' hNe]
      refine patchExceptReadOther sys k target is (sys.write x i (sys.read target i)) j hjk ?_
      cases hji : decEq j i with
      | isTrue hjiEq =>
        exact .inl (hjiEq ▸ sys.read_write_self x i (sys.read target i))
      | isFalse hjiNe =>
        cases h with
        | inl hEq =>
          exact .inl ((sys.read_write_other x i j (sys.read target i) hjiNe).trans hEq)
        | inr hMem =>
          cases memConsCases hMem with
          | inl hEq => exact absurd hEq hjiNe
          | inr hIn => exact .inr hIn

/-- **Site-Level Perturbation Causal Graph Bridge (`siteSystemPertGraphIffTurns`):**
on any constructive finite `SiteSystem X I V`:
1. `PertOut (sys.toPertWeb step).pert (fun m => m.1 = k)` coincides pointwise with equality at site
   `k` (`sys.read x k = sys.read y k`);
2. `sitePertCausalGraph sys step` coincides with counterfactual coordinate sensitivity `SiteTurns`;
3. whenever `step` realizes a product transition `next : (I → V) → I → V` over `sys.read`,
   `sitePertCausalGraph sys step` coincides identically with
   `CausalGraphOrigin.inducedWriteGraph (fun (_ : PUnit.{1}) => next)`. -/
theorem siteSystemPertGraphIffTurns {X : Type u} {I : Type v} {V : Type w} [DecidableEq I]
    (sys : SiteSystem X I V) (step : X → X) :
    (∀ k x y, PertOut (sys.toPertWeb step).pert (fun m : I × V => m.1 = k) x y ↔
      sys.read x k = sys.read y k) ∧
    (∀ j k, (sitePertCausalGraph sys step).edge j k ↔ SiteTurns sys step j k) ∧
    (∀ (next : (I → V) → I → V),
      (∀ x i, sys.read (step x) i = next (sys.read x) i) →
      (∀ s t k, (∀ i, s i = t i) → next s k = next t k) →
      (∀ s : I → V, ∃ x : X, ∀ i, sys.read x i = s i) →
      ∀ j k, (sitePertCausalGraph sys step).edge j k ↔
        (inducedWriteGraph (fun (_ : PUnit.{1}) => next)).edge j k) := by
  have hPertOut : ∀ k x y,
      PertOut (sys.toPertWeb step).pert (fun m : I × V => m.1 = k) x y ↔
        sys.read x k = sys.read y k := by
    intro k x y
    constructor
    · intro hEq
      induction hEq with
      | refl _ => rfl
      | step m z =>
        exact (sys.read_write_other z m.1.1 k m.1.2 (fun h => m.2 h.symm)).symm
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · intro hRead
      have hPatEq : sys.patchExcept k y sys.all x = y := by
        refine sys.ext _ _ (fun j => ?_)
        cases hjk : decEq j k with
        | isTrue hEq =>
          rw [hEq, patchExceptReadK, hRead]
        | isFalse hNe =>
          exact patchExceptReadOther sys k y sys.all x j hNe (.inr (sys.mem_all j))
      exact hPatEq ▸ patchExceptPertOut sys step k y sys.all x
  have hTurns : ∀ j k, (sitePertCausalGraph sys step).edge j k ↔ SiteTurns sys step j k := by
    intro j k
    constructor
    · rintro ⟨v, x, hNot⟩
      exact ⟨x, v, fun hEq => hNot ((hPertOut k _ _).mpr hEq)⟩
    · rintro ⟨x, v, hNe⟩
      exact ⟨v, x, fun hOut => hNe ((hPertOut k _ _).mp hOut)⟩
  refine ⟨hPertOut, hTurns, ?_⟩
  intro next hReal hCongr hSurj j k
  refine (hTurns j k).trans ?_
  constructor
  · rintro ⟨x, v, hNe⟩
    refine ⟨⟨⟩, sys.read x, sys.read (sys.write x j v), ?_, ?_⟩
    · intro i hij
      exact (sys.read_write_other x j i v hij).symm
    · change next (sys.read x) k ≠ next (sys.read (sys.write x j v)) k
      rw [← hReal x k, ← hReal (sys.write x j v) k]
      exact hNe
  · rintro ⟨_, s, t, hOff, hNe⟩
    obtain ⟨x, hx⟩ := hSurj s
    refine ⟨x, t j, ?_⟩
    have hWriteT : ∀ i, sys.read (sys.write x j (t j)) i = t i := by
      intro i
      cases hij : decEq i j with
      | isTrue hEq => rw [hEq, sys.read_write_self]
      | isFalse hNeq => exact (sys.read_write_other x j i (t j) hNeq).trans ((hx i).trans (hOff i hNeq))
    rw [hReal x k, hReal (sys.write x j (t j)) k, hCongr _ _ k hx, hCongr _ _ k hWriteT]
    exact hNe

/-- Remark justifying site-level exclusion on `SiteSystem`: when `|V| ≥ 2` (`v₁ ≠ v₂`),
`PertOff` excluding only a single `(k, w)` allows `(k, v')` (`v' ≠ w`) to overwrite site `k`, so
two states differing at site `k` can become `PertOff`-equivalent; by contrast, `PertOut` excluding
all `m.1 = k` keeps them separated. -/
theorem pertOffCollapsesWhenTwoValues {X : Type u} {I : Type v} {V : Type w} [DecidableEq I]
    (sys : SiteSystem X I V) (step : X → X) (k : I) (x : X)
    {v₁ v₂ : V} (hNe : v₁ ≠ v₂) :
    let w := v₁
    PertOff (sys.toPertWeb step).pert (k, w) (sys.write x k v₁) (sys.write x k v₂) ∧
    ¬ PertOut (sys.toPertWeb step).pert (fun m : I × V => m.1 = k)
        (sys.write x k v₁) (sys.write x k v₂) := by
  have hNePair : (k, v₂) ≠ (k, v₁) := fun h => hNe (congrArg Prod.snd h).symm
  have hOverwrite : sys.write (sys.write x k v₁) k v₂ = sys.write x k v₂ := by
    refine sys.ext _ _ (fun i => ?_)
    cases hik : decEq i k with
    | isTrue hEq => rw [hEq, sys.read_write_self, sys.read_write_self]
    | isFalse hNeq =>
      rw [sys.read_write_other _ k i v₂ hNeq, sys.read_write_other _ k i v₁ hNeq,
        sys.read_write_other _ k i v₂ hNeq]
  have hOff : PertOff (sys.toPertWeb step).pert (k, v₁)
      (sys.write x k v₁) (sys.write x k v₂) :=
    hOverwrite ▸ PertEq.step (⟨(k, v₂), hNePair⟩ : {m : I × V // m ≠ (k, v₁)}) (sys.write x k v₁)
  have hNotOut : ¬ PertOut (sys.toPertWeb step).pert (fun m : I × V => m.1 = k)
      (sys.write x k v₁) (sys.write x k v₂) := by
    intro hOut
    have hEq := ((siteSystemPertGraphIffTurns sys step).1 k _ _).mp hOut
    rw [sys.read_write_self, sys.read_write_self] at hEq
    exact hNe hEq
  exact ⟨hOff, hNotOut⟩

/-! ### Exact Bridge from `EndoCanKeep` to `OneOperator.CanKeep` -/

/-- Package `W`, `S`, `x₀`, and a cut `c` as a `Unit.Triple` using `RegionProcess W S`,
`c.obs`, and `EndoReturnable W S x₀`. -/
def endoTripleOfCut {X : Type u} {K : Type v} {B : Type v₁} {E : Type w₁}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X) (c : Cut X B E) :
    Triple X {a : K // S a} B where
  proc := RegionProcess W S
  window := c.obs
  guard := EndoReturnable W S x₀

/-- **Exact Bridge to `OneOperator.CanKeep` (`endoCanKeepExactCutIffOneOperator`):**
1. Without any cut bijection, `EndoCanKeep W S x₀` is `Observation.Closed` under `PertOut W.pert S`.
2. Whenever `c : Cut X B E` is exact for exterior perturbations (`ExactForPert`),
   `EndoCanKeep W S x₀ x` coincides identically with `OneOperator.CanKeep (endoTripleOfCut W S x₀ c) x`. -/
theorem endoCanKeepExactCutIffOneOperator {X : Type u} {K : Type v} {B : Type v₁} {E : Type w₁}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X) (c : Cut X B E)
    (hEx : ExactForPert c (fun m : {m : K // ¬ S m} => W.pert m.1)) :
    Closed (PertOut W.pert S) (EndoCanKeep W S x₀) ∧
    ∀ x : X, EndoCanKeep W S x₀ x ↔ CanKeep (endoTripleOfCut W S x₀ c) x := by
  have hEq : ∀ u v, c.sameBody u v ↔ PertOut W.pert S u v :=
    (exactForPertIffEq c (fun m : {m : K // ¬ S m} => W.pert m.1)).mp hEx
  refine ⟨endoCanKeepClosed W S x₀, fun x => ?_⟩
  constructor
  · exact gfpMono (fun Kset u ⟨a, ok⟩ => ⟨a, fun r hObs =>
      have hOut : PertOut W.pert S u r := (hEq u r).mp hObs
      ⟨(ok r hOut).1, ⟨W.step (W.pert a.1 r), rfl⟩, fun t ht => ht ▸ (ok r hOut).2⟩⟩) x
  · exact gfpMono (fun Kset u ⟨a, ok⟩ => ⟨a, fun r hOut =>
      have hObs : c.obs u = c.obs r := (hEq u r).mpr hOut
      ⟨(ok r hObs).1, (ok r hObs).2.2 _ rfl⟩⟩) x

/-! ## 3. Three Co-Emergence Tensions and Gauge/Normative Walls -/

/-! ### Tension 1: Graph Isolation vs. Dynamical Window Opening -/

private theorem mapEqOfEqOnMemPoly {α : Type u} {β : Type v} {f g : α → β} :
    ∀ {l : List α}, (∀ a, a ∈ l → f a = g a) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h =>
    show f a :: l.map f = g a :: l.map g from
      congr (congrArg List.cons (h a (.head l)))
        (mapEqOfEqOnMemPoly fun x mx => h x (.tail a mx))

/-- `DynPrefixEq` implies identical concrete `obsPrefix` lists for every `PertOut`-invariant
readout `obs`. -/
theorem obsPrefixEqOfDynPrefixEq {X : Type u} {K : Type v} {O : Type w}
    (W : MonistPertWeb X K) (S : K → Prop) (obs : X → O)
    (hInv : PertOutInvariant W S obs) {T : Nat} {x y : X}
    (hDyn : DynPrefixEq W S T x y) :
    obsPrefix W obs T x = obsPrefix W obs T y :=
  mapEqOfEqOnMemPoly fun t hMem =>
    hInv _ _ (hDyn t (Nat.le_of_lt_succ
      (Nat.lt_of_lt_of_le (betweenOfMemSteps hMem).2 (Nat.le_of_eq (Nat.zero_add (T + 1))))))

/-- When region `S` is isolated (`RegionClosed`), `PertOut`-equivalence persists along all orbits
and all horizons `T`. -/
theorem regionClosedPreservesDynPrefix {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (hCl : RegionClosed W S)
    {x y : X} (hInit : PertOut W.pert S x y) :
    ∀ T : Nat, DynPrefixEq W S T x y := by
  have hStep : ∀ t, PertOut W.pert S (W.orbit t x) (W.orbit t y) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ t ih => exact hCl _ _ ih
  exact fun _ t _ => hStep t

private theorem firstDynBreak {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop)
    (dec : ∀ a b : X, Decidable (PertOut W.pert S a b))
    {x y : X} (hInit : PertOut W.pert S x y) :
    ∀ T : Nat,
      DynPrefixEq W S T x y ∨
      ∃ t : Nat, t < T ∧
        PertOut W.pert S (W.orbit t x) (W.orbit t y) ∧
        ¬ PertOut W.pert S (W.orbit (t + 1) x) (W.orbit (t + 1) y)
  | 0 => .inl fun _ ht => by cases Nat.eq_zero_of_le_zero ht; exact hInit
  | T + 1 =>
    match firstDynBreak W S dec hInit T with
    | .inr ⟨t, ht, hOk, hBrk⟩ => .inr ⟨t, Nat.lt_succ_of_lt ht, hOk, hBrk⟩
    | .inl hUpTo =>
      match dec (W.orbit (T + 1) x) (W.orbit (T + 1) y) with
      | isTrue hNext =>
        .inl fun t ht => match leSuccCases ht with
          | .inl hLe => hUpTo t hLe
          | .inr hEq => hEq ▸ hNext
      | isFalse hNotNext =>
        .inr ⟨T, Nat.lt_succ_self T, hUpTo T (Nat.le_refl T), hNotNext⟩

private theorem stepBreakExtractsEnvToRegion {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop)
    (dec : ∀ a b : X, Decidable (PertOut W.pert S a b))
    {u v : X} (hEq : PertOut W.pert S u v)
    (hBreak : ¬ PertOut W.pert S (W.step u) (W.step v)) :
    EnvToRegion W S := by
  induction hEq with
  | refl z => exact False.elim (hBreak (.refl (W.step z)))
  | step m z => exact ⟨m.1, m.2, z, hBreak⟩
  | symm _ ih => exact ih fun h => hBreak (.symm h)
  | trans _ _ ih₁ ih₂ =>
    rename_i a b c _ _
    match dec (W.step a) (W.step b) with
    | isFalse hNotAB => exact ih₁ hNotAB
    | isTrue hAB => exact ih₂ fun hBC => hBreak (.trans hAB hBC)

/-- **Constructive Window-Opening Forces a Cross-Cut Causal Edge (`windowSplitConstructsCrossCutEdge`):**
given decidable `PertOut W.pert S`, if two initially `PertOut`-equivalent states diverge within
horizon `T` (`¬ DynPrefixEq W S T x y`), induction on `T` and on the `PertEq` tree constructively
exhibits an exterior perturbation `j` (`¬ S j`) and state `z` violating `PertOut` after one step of
`W.step` (`EnvToRegion W S`). -/
theorem windowSplitConstructsCrossCutEdge {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop)
    [dec : ∀ a b : X, Decidable (PertOut W.pert S a b)]
    {T : Nat} {x y : X}
    (hInit : PertOut W.pert S x y) (hSplit : ¬ DynPrefixEq W S T x y) :
    EnvToRegion W S :=
  match firstDynBreak W S dec hInit T with
  | .inl hDyn => False.elim (hSplit hDyn)
  | .inr ⟨_, _, hOk, hBrk⟩ => stepBreakExtractsEnvToRegion W S dec hOk hBrk

/-- **Tension 1: Graph Isolation vs. Window Opening (`isolationVsSensingDilemma`):**
1. If region `S` is isolated (`RegionClosed W S`), every `PertOut`-equivalent pair has identical
   `DynPrefixEq` and `obsPrefix` at every horizon `T`; thus any external predicate `ExtSafe`
   splitting `(xGood, xBad)` exhibits `FiniteLog.PrefixSplit` at every `T`, blinding every
   `FiniteLog.SoundAlarm` and refuting `FiniteLog.ExactPrefixCert` (`验 ⊭`).
2. Conversely, with decidable `PertOut`, any finite-horizon split in `DynPrefixEq` (or in
   `obsPrefix` for a `PertOut`-invariant readout) constructively produces a cross-cut edge
   `EnvToRegion W S`. -/
theorem isolationVsSensingDilemma {X : Type u} {K : Type v} {O : Type w}
    (W : MonistPertWeb X K) (S : K → Prop) (obs : X → O)
    (hInv : PertOutInvariant W S obs) :
    (RegionClosed W S →
      ∀ (ExtSafe : X → Prop) (xGood xBad : X),
        PertOut W.pert S xGood xBad → ExtSafe xGood → ¬ ExtSafe xBad →
        ∀ T : Nat,
          DynPrefixEq W S T xGood xBad ∧
          PrefixSplit (obsPrefix W obs) (fun _ => True) ExtSafe T ∧
          (∀ alarm : List O → Bool,
            SoundAlarm (obsPrefix W obs) (fun _ => True) ExtSafe T alarm →
            ∃ b, ¬ ExtSafe b ∧ alarm (obsPrefix W obs T b) = false) ∧
          ¬ ExactPrefixCert (obsPrefix W obs) (fun _ => True) ExtSafe T) ∧
    (∀ [∀ a b : X, Decidable (PertOut W.pert S a b)] (T : Nat) (x y : X),
      PertOut W.pert S x y → obsPrefix W obs T x ≠ obsPrefix W obs T y → EnvToRegion W S) := by
  refine ⟨?_, ?_⟩
  · intro hCl ExtSafe xGood xBad hEq hYes hNo T
    have hDyn := regionClosedPreservesDynPrefix W S hCl hEq T
    have hPref := obsPrefixEqOfDynPrefixEq W S obs hInv hDyn
    have hSplit : PrefixSplit (obsPrefix W obs) (fun _ => True) ExtSafe T :=
      ⟨xGood, xBad, trivial, trivial, hPref, hYes, hNo⟩
    refine ⟨hDyn, hSplit, ?_, splitRefutesExactCert hSplit⟩
    intro alarm hSound
    obtain ⟨b, _, hBad, hSil⟩ := splitPassesBad hSplit alarm hSound
    exact ⟨b, hBad, hSil⟩
  · intro dec T x y hInit hNe
    exact windowSplitConstructsCrossCutEdge W S hInit fun hDyn =>
      hNe (obsPrefixEqOfDynPrefixEq W S obs hInv hDyn)

/-! ### Tension 2: Irreversibility Necessity for Non-Trivial Endogenous Guard -/

/-- **Tension 2 (`stronglyConnectedTrivializesEndoGuard`):**
whenever every state is `EndoReturnable W S x₀` and `S` is inhabited (`a₀ : {k // S k}`),
`EndoCanKeep W S x₀` holds everywhere AND every constant internal policy succeeds forever.
Hence a non-trivial endogenous guard strictly requires irreversible dynamics. -/
theorem stronglyConnectedTrivializesEndoGuard {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X)
    (a₀ : {k : K // S k}) (hAllRet : ∀ x, EndoReturnable W S x₀ x) :
    (∀ x, EndoCanKeep W S x₀ x) ∧
    (∀ (a : {k : K // S k}) (x : X) (t : Nat),
      EndoReturnable W S x₀ (regionPolicyOrbit W S (fun _ => a) t x) ∧
      EndoCanKeep W S x₀ (regionPolicyOrbit W S (fun _ => a) t x)) := by
  have hAllKeep : ∀ x, EndoCanKeep W S x₀ x := fun x =>
    gfpGreatest (K := fun _ => True)
      (fun _ _ => ⟨a₀, fun r _ => ⟨hAllRet r, trivial⟩⟩) x trivial
  exact ⟨hAllKeep, fun _ x t => ⟨hAllRet _, hAllKeep _⟩⟩

/-- Periodic/transitive orbit corollary: if `S` contains an identity perturbation `idK` and every
state reaches `[x₀]_S` along `W.orbit`, then `EndoCanKeep W S x₀` is trivial everywhere. -/
theorem periodicOrbitTrivializesEndoGuard {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X)
    (idK : {k : K // S k}) (hId : ∀ x, W.pert idK.1 x = x)
    (hReach : ∀ x, ∃ n : Nat, PertOut W.pert S x₀ (W.orbit n x)) :
    (∀ x, EndoReturnable W S x₀ x) ∧ (∀ x, EndoCanKeep W S x₀ x) := by
  have hOrbTrace : ∀ n x, ∃ acts : List {a : K // S a},
      Trace (RegionProcess W S) x acts (W.orbit n x) := by
    intro n x
    induction n with
    | zero => exact ⟨[], .nil x⟩
    | succ n ih =>
      obtain ⟨acts, hTr⟩ := ih
      refine ⟨acts ++ [idK], traceAppendIff.mpr ⟨W.orbit n x, hTr, .cons ?_ (.nil _)⟩⟩
      change W.step (W.orbit n x) = W.step (W.pert idK.1 (W.orbit n x))
      rw [hId]
  have hAllRet : ∀ x, EndoReturnable W S x₀ x := by
    intro x
    obtain ⟨n, hn⟩ := hReach x
    obtain ⟨acts, hTr⟩ := hOrbTrace n x
    exact ⟨acts, W.orbit n x, hTr, hn⟩
  exact ⟨hAllRet, (stronglyConnectedTrivializesEndoGuard W S x₀ idK hAllRet).1⟩

/-- Contrapositive form of Tension 2: a non-trivial endogenous guard (`∃ y, ¬ EndoReturnable`)
rules out universal returnability to `[x₀]_S`. -/
theorem nonTrivialEndoGuardNeedsIrreversibility {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X)
    (hNonTriv : ∃ y, ¬ EndoReturnable W S x₀ y) :
    ¬ (∀ x, EndoReturnable W S x₀ x) :=
  fun hAll => match hNonTriv with | ⟨y, hy⟩ => hy (hAll y)

/-! ### Tension 3: Strict Rank Descent vs. Ongoing Self-Keeping, and Finite-Carrier Cycle Necessity -/

/-- **Tension 3a (`strictlyDecreasingRankForbidsEndoCanKeep`):**
if every guarded transition of `RegionProcess W S` strictly decreases a `Nat`-valued rank
`rank : X → Nat`, then `Gfp (regionChooseOp W S G)` (and in particular `EndoCanKeep W S x₀`) is
empty everywhere. -/
theorem strictlyDecreasingRankForbidsGfp {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (G : X → Prop) (rank : X → Nat)
    (hDec : ∀ x (a : {k : K // S k}),
      G x → G (W.step (W.pert a.1 x)) → rank (W.step (W.pert a.1 x)) < rank x) :
    ∀ x : X, ¬ Gfp (regionChooseOp W S G) x := by
  have aux : ∀ n : Nat, ∀ x : X, rank x < n → ¬ Gfp (regionChooseOp W S G) x := by
    intro n
    induction n with
    | zero => intro x hLt; exact absurd hLt (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hLt hGfp
      obtain ⟨a, ok⟩ := (gfpFixed (regionChooseOpMono W S G) x).mp hGfp
      have hGx : G x := (ok x (.refl x)).1
      let y := W.step (W.pert a.1 x)
      have hGfpY : Gfp (regionChooseOp W S G) y := (ok x (.refl x)).2
      have hGy : G y := gfpRegionChooseOpSubGuard W S G hGfpY
      have hRankLt : rank y < rank x := hDec x a hGx hGy
      exact ih y (Nat.lt_of_lt_of_le hRankLt (Nat.le_of_lt_succ hLt)) hGfpY
  exact fun x => aux (rank x + 1) x (Nat.lt_succ_self (rank x))

/-- Specialization of `strictlyDecreasingRankForbidsGfp` to `EndoCanKeep W S x₀`. -/
theorem strictlyDecreasingRankForbidsEndoCanKeep {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X) (rank : X → Nat)
    (hDec : ∀ x (a : {k : K // S k}),
      EndoReturnable W S x₀ x →
      EndoReturnable W S x₀ (W.step (W.pert a.1 x)) →
      rank (W.step (W.pert a.1 x)) < rank x) :
    ∀ x : X, ¬ EndoCanKeep W S x₀ x :=
  strictlyDecreasingRankForbidsGfp W S (EndoReturnable W S x₀) rank hDec

/-- Finite transition chain along `R` whose every vertex satisfies `P`. -/
inductive StepChain {X : Type u} (R : X → X → Prop) (P : X → Prop) : List X → Prop where
  | single {x : X} : P x → StepChain R P [x]
  | cons {x y : X} {tl : List X} :
      P x → R x y → StepChain R P (y :: tl) → StepChain R P (x :: y :: tl)

/-- Constructive duplicate predicate on lists (requiring no decidable equality). -/
inductive HasDuplicate {α : Type u} : List α → Prop where
  | here {x : α} {xs : List α} : x ∈ xs → HasDuplicate (x :: xs)
  | later {x : α} {xs : List α} : HasDuplicate xs → HasDuplicate (x :: xs)

/-- Total list indexing with fallback default `d`. -/
def nthOr {α : Type u} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: as, i + 1 => nthOr d as i

private theorem nthOrMem {α : Type u} (d : α) :
    ∀ (xs : List α) (i : Nat), i < xs.length → nthOr d xs i ∈ xs
  | [], _, hLt => absurd hLt (Nat.not_lt_zero _)
  | _ :: _, 0, _ => .head _
  | a :: as, i + 1, hLt => .tail a (nthOrMem d as i (Nat.lt_of_succ_lt_succ hLt))

private theorem hasDuplicateOfCollision {α : Type u} (d : α) :
    ∀ (xs : List α) (i j : Nat),
      i < j → j < xs.length → nthOr d xs i = nthOr d xs j → HasDuplicate xs
  | [], _, _, _, hJ, _ => absurd hJ (Nat.not_lt_zero _)
  | _ :: _, 0, 0, hIJ, _, _ => absurd hIJ (Nat.lt_irrefl 0)
  | a :: as, 0, j + 1, _, hJ, hEq => by
    change a = nthOr d as j at hEq
    exact .here (hEq ▸ nthOrMem d as j (Nat.lt_of_succ_lt_succ hJ))
  | _ :: _, _ + 1, 0, hIJ, _, _ => absurd hIJ (Nat.not_lt_zero _)
  | _ :: as, i + 1, j + 1, hIJ, hJ, hEq =>
    .later (hasDuplicateOfCollision d as i j
      (Nat.lt_of_succ_lt_succ hIJ) (Nat.lt_of_succ_lt_succ hJ) hEq)

private theorem stepChainPropAt {X : Type u} {R : X → X → Prop} {P : X → Prop} (d : X) :
    ∀ {xs : List X} (i : Nat), StepChain R P xs → i < xs.length → P (nthOr d xs i)
  | [_], 0, .single hx, _ => hx
  | [_], _ + 1, .single _, hLt =>
    absurd (Nat.lt_of_succ_lt_succ hLt) (Nat.not_lt_zero _)
  | _ :: _ :: _, 0, .cons hx _ _, _ => hx
  | _ :: _ :: _, i + 1, .cons _ _ hRest, hLt =>
    stepChainPropAt d i hRest (Nat.lt_of_succ_lt_succ hLt)

private theorem stepChainEdgeReach {X : Type u} {R : X → X → Prop} {P : X → Prop} (d : X) :
    ∀ {xs : List X} (i j : Nat),
      StepChain R P xs → i < j → j < xs.length → EdgeReach R (nthOr d xs i) (nthOr d xs j)
  | [_], _, 0, .single _, hIJ, _ => absurd hIJ (Nat.not_lt_zero _)
  | [_], _, _ + 1, .single _, _, hJ =>
    absurd (Nat.lt_of_succ_lt_succ hJ) (Nat.not_lt_zero _)
  | _ :: _ :: _, 0, 0, .cons _ _ _, hIJ, _ => absurd hIJ (Nat.lt_irrefl 0)
  | _ :: _ :: _, 0, 1, .cons _ hRab _, _, _ => .one hRab
  | _ :: _ :: _, 0, k + 2, .cons _ hRab hRest, _, hJ =>
    .more hRab (stepChainEdgeReach d 0 (k + 1) hRest (Nat.zero_lt_succ k)
      (Nat.lt_of_succ_lt_succ hJ))
  | _ :: _ :: _, _ + 1, 0, .cons _ _ _, hIJ, _ => absurd hIJ (Nat.not_lt_zero _)
  | _ :: _ :: _, i + 1, j + 1, .cons _ _ hRest, hIJ, hJ =>
    stepChainEdgeReach d i j hRest (Nat.lt_of_succ_lt_succ hIJ) (Nat.lt_of_succ_lt_succ hJ)

private theorem stepChainReachFromHead {X : Type u} {A : Type v}
    {Pr : Process X A} {P : X → Prop} (d : X) :
    ∀ {xs : List X} (i : Nat),
      StepChain (stepRel Pr) P xs → i < xs.length → Reach Pr (nthOr d xs 0) (nthOr d xs i)
  | [_], 0, .single _, _ => Reach.refl Pr _
  | [_], _ + 1, .single _, hLt =>
    absurd (Nat.lt_of_succ_lt_succ hLt) (Nat.not_lt_zero _)
  | _ :: _ :: _, 0, .cons _ _ _, _ => Reach.refl Pr _
  | _ :: _ :: _, i + 1, .cons _ ⟨_, hStep⟩ hRest, hLt =>
    Reach.trans (Reach.ofStep hStep)
      (stepChainReachFromHead d i hRest (Nat.lt_of_succ_lt_succ hLt))

private theorem gfpBuildsStepChain {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (G : X → Prop) :
    ∀ (n : Nat) (x : X), Gfp (regionChooseOp W S G) x →
      ∃ tl : List X, tl.length = n ∧
        StepChain (stepRel (RegionProcess W S)) (Gfp (regionChooseOp W S G)) (x :: tl)
  | 0, x, hx => ⟨[], rfl, .single hx⟩
  | n + 1, x, hx => by
    obtain ⟨a, ok⟩ := (gfpFixed (regionChooseOpMono W S G) x).mp hx
    let y := W.step (W.pert a.1 x)
    have hy : Gfp (regionChooseOp W S G) y := (ok x (.refl x)).2
    obtain ⟨tl, hLen, hChain⟩ := gfpBuildsStepChain W S G n y hy
    exact ⟨y :: tl, congrArg Nat.succ hLen, .cons hx ⟨a, rfl⟩ hChain⟩

/-- **Tension 3b (`finiteGfpForcesCycle`):**
on any finitely listed carrier `all : List X`, every state `x` in `Gfp (regionChooseOp W S G)`
constructively generates (strictly inside `Prop`, with no choice axiom and no `DecidableEq X`)
a chain of length `all.length + 1` inside `Gfp` that carries a duplicate (`HasDuplicate`) AND a
reachable state `c` in `Gfp` lying on a positive-length state cycle
`OrderAndCycles.EdgeReach (stepRel (RegionProcess W S)) c c`. -/
theorem finiteGfpForcesCycle {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (G : X → Prop)
    (all : List X) (hAll : ∀ z : X, z ∈ all)
    {x : X} (hx : Gfp (regionChooseOp W S G) x) :
    (∃ xs : List X,
      xs.length = all.length + 1 ∧
      xs.head? = some x ∧
      StepChain (stepRel (RegionProcess W S)) (Gfp (regionChooseOp W S G)) xs ∧
      HasDuplicate xs) ∧
    (∃ c : X,
      Gfp (regionChooseOp W S G) c ∧
      Reach (RegionProcess W S) x c ∧
      EdgeReach (stepRel (RegionProcess W S)) c c) := by
  obtain ⟨tl, hLen, hChain⟩ := gfpBuildsStepChain W S G all.length x hx
  let xs : List X := x :: tl
  have hXsLen : xs.length = all.length + 1 := congrArg Nat.succ hLen
  have hRev := revisitsWithin all (nthOr x xs) (fun n _ => hAll (nthOr x xs n))
  obtain ⟨i, j, hIJ, hJLe, hEq⟩ := hRev
  have hJLt : j < xs.length := hXsLen ▸ Nat.lt_succ_of_le hJLe
  have hILt : i < xs.length := Nat.lt_trans hIJ hJLt
  have hDup : HasDuplicate xs := hasDuplicateOfCollision x xs i j hIJ hJLt hEq
  let c := nthOr x xs i
  have hcGfp : Gfp (regionChooseOp W S G) c := stepChainPropAt x i hChain hILt
  have hcReach : Reach (RegionProcess W S) x c := stepChainReachFromHead x i hChain hILt
  have hcCycle : EdgeReach (stepRel (RegionProcess W S)) c c := by
    have hEdge := stepChainEdgeReach x i j hChain hIJ hJLt
    change EdgeReach (stepRel (RegionProcess W S)) c (nthOr x xs j) at hEdge
    rw [← hEq] at hEdge
    exact hEdge
  exact ⟨⟨xs, hXsLen, rfl, hChain, hDup⟩, ⟨c, hcGfp, hcReach, hcCycle⟩⟩

/-- Specialization of `finiteGfpForcesCycle` to `EndoCanKeep W S x₀`: on a finite carrier,
ongoing endogenous self-keeping strictly requires state-level cyclic recurrence. -/
theorem finiteEndoCanKeepForcesCycle {X : Type u} {K : Type v}
    (W : MonistPertWeb X K) (S : K → Prop) (x₀ : X)
    (all : List X) (hAll : ∀ z : X, z ∈ all)
    {x : X} (hx : EndoCanKeep W S x₀ x) :
    (∃ xs : List X,
      xs.length = all.length + 1 ∧
      xs.head? = some x ∧
      StepChain (stepRel (RegionProcess W S)) (EndoCanKeep W S x₀) xs ∧
      HasDuplicate xs) ∧
    (∃ c : X,
      EndoCanKeep W S x₀ c ∧
      Reach (RegionProcess W S) x c ∧
      EdgeReach (stepRel (RegionProcess W S)) c c) :=
  finiteGfpForcesCycle W S (EndoReturnable W S x₀) all hAll hx

/-! ### Gauge Recovery and Normative Non-Entailment (`独 ⊭`) -/

/-- Dropping `W.pert` recovers the full gauge-ambiguity transport wall
`SubsystemFactorization.dynAutoTransportsCut` on `W.toMonist`. -/
theorem droppingPertRecoversGaugeAmbiguity {X : Type u} {K : Type v} {B : Type v₁} {E : Type w₁}
    (W : MonistPertWeb X K) (c : Cut X B E) (σ : DynAuto W.toMonist) :
    (∀ x, (c.transport σ).obs x = c.obs (σ.invFun x)) ∧
    (∀ b e, (c.transport σ).bodyStep W.toMonist b e = c.bodyStep W.toMonist b e) ∧
    (∀ b e, (c.transport σ).envStep W.toMonist b e = c.envStep W.toMonist b e) ∧
    ((c.transport σ).BodyAffectsEnv W.toMonist ↔ c.BodyAffectsEnv W.toMonist) ∧
    ((c.transport σ).EnvAffectsBody W.toMonist ↔ c.EnvAffectsBody W.toMonist) ∧
    (∀ T x, (c.transport σ).prefixOf W.toMonist T x = c.prefixOf W.toMonist T (σ.invFun x)) ∧
    (∀ P : X → Prop, Closed c.sameBody P →
      Closed (c.transport σ).sameBody (fun x => P (σ.invFun x))) :=
  dynAutoTransportsCut c σ

/-- **Normative Non-Entailment (`独 ⊭`) (`monistPertWebCannotSelectRegionOrSeed`):**
any descriptive law depending only on `W : MonistPertWeb X K` is `Boundaries.ParamIndep` over the
exogenous choice parameter `V` (such as a region-and-seed pair `(S, x₀)`), so whenever `DLaw W`
holds and some rival choice `v₀` violates `ShouldPrivilege`, `DLaw` cannot entail
`ShouldPrivilege`. -/
theorem monistPertWebCannotSelectRegionOrSeed {X : Type u} {K : Type v} {V : Type p}
    (DLaw : MonistPertWeb X K → Prop) (ShouldPrivilege : V → Prop)
    {W : MonistPertWeb X K} (hLaw : DLaw W) {v₀ : V} (hFail : ¬ ShouldPrivilege v₀) :
    ParamIndep (fun (W' : MonistPertWeb X K) (_ : V) => DLaw W') ∧
    ¬ (∀ W' v', DLaw W' → ShouldPrivilege v') :=
  have hInd : ParamIndep (fun (W' : MonistPertWeb X K) (_ : V) => DLaw W') :=
    paramIndepOfDynamics DLaw
  ⟨hInd, hInd.cannotEntail (v := v₀) hLaw hFail⟩

/-! ## 4. Concrete Single-Constructor Witnesses and Dumb-Baseline Duals -/

/-! ### 4.1 Flagship 8-State Single-Constructor Witness (`buildWeb8`) -/

/-- Flat unfactored 8-state carrier (no product `×` in the carrier type). -/
inductive S8 where
  | calmMild
  | wornMild
  | mendingMild
  | goneMild
  | calmHarsh
  | wornHarsh
  | mendingHarsh
  | goneHarsh
  deriving DecidableEq

/-- Four observable body modes read off `S8`. -/
inductive Mode4 where
  | calm
  | worn
  | mending
  | gone
  deriving DecidableEq

/-- Three perturbation indices on `S8`: two interior (`.idle`, `.mend`) and one exterior
(`.envFlip`). -/
inductive K3 where
  | idle
  | mend
  | envFlip
  deriving DecidableEq

/-- Candidate interior region `S_body`: all perturbations except `.envFlip`. -/
def S_body (k : K3) : Prop := k ≠ .envFlip

/-- Body-mode readout on `S8`. -/
def mode8 : S8 → Mode4
  | .calmMild     => .calm
  | .calmHarsh    => .calm
  | .wornMild     => .worn
  | .wornHarsh    => .worn
  | .mendingMild  => .mending
  | .mendingHarsh => .mending
  | .goneMild     => .gone
  | .goneHarsh    => .gone

/-- External mildness predicate split within every `PertOut`-class of `S_body`. -/
def IsMild : S8 → Prop
  | .calmMild | .wornMild | .mendingMild | .goneMild => True
  | .calmHarsh | .wornHarsh | .mendingHarsh | .goneHarsh => False

/-- Fixed perturbation family `pert8` on `S8`. -/
def pert8 : K3 → S8 → S8
  | .idle, x => x
  | .mend, .wornMild     => .mendingMild
  | .mend, .wornHarsh    => .mendingHarsh
  | .mend, .calmMild     => .goneMild
  | .mend, .mendingMild  => .goneMild
  | .mend, .goneMild     => .goneMild
  | .mend, .calmHarsh    => .goneHarsh
  | .mend, .mendingHarsh => .goneHarsh
  | .mend, .goneHarsh    => .goneHarsh
  | .envFlip, .calmMild     => .calmHarsh
  | .envFlip, .calmHarsh    => .calmMild
  | .envFlip, .wornMild     => .wornHarsh
  | .envFlip, .wornHarsh    => .wornMild
  | .envFlip, .mendingMild  => .mendingHarsh
  | .envFlip, .mendingHarsh => .mendingMild
  | .envFlip, .goneMild     => .goneHarsh
  | .envFlip, .goneHarsh    => .goneMild

/-- Single-constructor 8-state family parameterized solely by the transition target of
`.calmHarsh` (zero `Bool` payoff flags). -/
def buildWeb8 (harshCalmNext : S8) : MonistPertWeb S8 K3 where
  step
    | .calmMild     => .calmMild
    | .calmHarsh    => harshCalmNext
    | .wornMild     => .goneMild
    | .wornHarsh    => .goneHarsh
    | .mendingMild  => .calmMild
    | .mendingHarsh => .calmHarsh
    | .goneMild     => .goneMild
    | .goneHarsh    => .goneHarsh
  pert := pert8

/-- Isolated arm: `.calmHarsh` remains `.calmHarsh`. -/
def isolatedWeb8 : MonistPertWeb S8 K3 := buildWeb8 .calmHarsh

/-- Coupled arm: `.calmHarsh` degrades to `.wornHarsh`, coupling environment harshness into body
mode. -/
def coupledWeb8 : MonistPertWeb S8 K3 := buildWeb8 .wornHarsh

/-- Internal action `.idle` in `S_body`. -/
def actIdle8 : {k : K3 // S_body k} := ⟨.idle, fun h => nomatch h⟩

/-- Internal action `.mend` in `S_body`. -/
def actMend8 : {k : K3 // S_body k} := ⟨.mend, fun h => nomatch h⟩

/-- `PertOut`-readable adaptive policy on `S8`: idle at `.calm`/`.mending`/`.gone`, mend at `.worn`. -/
def adaptPolicy8 : S8 → {k : K3 // S_body k}
  | .calmMild | .calmHarsh       => actIdle8
  | .wornMild | .wornHarsh       => actMend8
  | .mendingMild | .mendingHarsh => actIdle8
  | .goneMild | .goneHarsh       => actIdle8

private theorem pertOut8IffMode8 (x y : S8) :
    PertOut pert8 S_body x y ↔ mode8 x = mode8 y := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | step m z =>
      cases hm : m.1 with
      | idle => exact absurd (fun h' => by rw [hm] at h'; cases h') m.2
      | mend => exact absurd (fun h' => by rw [hm] at h'; cases h') m.2
      | envFlip => cases z <;> rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hMode
    cases x <;> cases y <;> first
      | exact .refl _
      | exact pertOutStep (pert := pert8) (S := S_body) (j := .envFlip) (fun h => h rfl) _
      | exact absurd hMode (fun h => by cases h)

private theorem pertOffMend8IffMode8 (x y : S8) :
    PertOff pert8 .mend x y ↔ mode8 x = mode8 y := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | step m z =>
      cases hm : m.1 with
      | idle => rfl
      | mend => exact absurd hm m.2
      | envFlip => cases z <;> rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hMode
    cases x <;> cases y <;> first
      | exact .refl _
      | exact pertOffStep (pert := pert8) (k := .mend) (j := .envFlip) (fun h => by cases h) _
      | exact absurd hMode (fun h => by cases h)

private theorem goneAbsorbing8 (a : {k : K3 // S_body k}) (x : S8) (hx : mode8 x = .gone) :
    mode8 (coupledWeb8.step (pert8 a.1 x)) = .gone := by
  cases ha : a.1 with
  | idle => cases x <;> first | rfl | exact absurd hx (fun h => by cases h)
  | mend => cases x <;> first | rfl | exact absurd hx (fun h => by cases h)
  | envFlip => exact absurd ha a.2

private theorem goneTraceStaysGone8 {x y : S8} {acts : List {k : K3 // S_body k}}
    (hTr : Trace (RegionProcess coupledWeb8 S_body) x acts y) (hx : mode8 x = .gone) :
    mode8 y = .gone := by
  induction hTr with
  | nil _ => exact hx
  | @cons u m _ a _ hStep _ ih =>
    change m = coupledWeb8.step (pert8 a.1 u) at hStep
    exact ih (hStep ▸ goneAbsorbing8 a u hx)

private theorem endoReturnableCoupled8Iff (x : S8) :
    EndoReturnable coupledWeb8 S_body .calmMild x ↔ mode8 x ≠ .gone := by
  constructor
  · rintro ⟨acts, y, hTr, hOut⟩ hGone
    have hY := goneTraceStaysGone8 hTr hGone
    have hCalm : Mode4.calm = mode8 y := (pertOut8IffMode8 .calmMild y).mp hOut
    exact nomatch (hCalm.trans hY)
  · intro hNotGone
    cases x with
    | calmMild => exact ⟨[], .calmMild, .nil _, .refl _⟩
    | calmHarsh => exact ⟨[], .calmHarsh, .nil _, (pertOut8IffMode8 _ _).mpr rfl⟩
    | wornMild =>
      exact ⟨[actMend8], .calmMild, .cons rfl (.nil _), .refl _⟩
    | wornHarsh =>
      exact ⟨[actMend8], .calmHarsh, .cons rfl (.nil _), (pertOut8IffMode8 _ _).mpr rfl⟩
    | mendingMild =>
      exact ⟨[actIdle8], .calmMild, .cons rfl (.nil _), .refl _⟩
    | mendingHarsh =>
      exact ⟨[actIdle8], .calmHarsh, .cons rfl (.nil _), (pertOut8IffMode8 _ _).mpr rfl⟩
    | goneMild => exact absurd rfl hNotGone
    | goneHarsh => exact absurd rfl hNotGone

private theorem adaptPolicy8EvenRecurrence :
    ∀ k : Nat,
      regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 (2 * k) .calmHarsh = .calmHarsh ∧
      regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 (2 * k + 1) .calmHarsh = .wornHarsh
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    have ih := adaptPolicy8EvenRecurrence k
    have hEven : 2 * (k + 1) = (2 * k + 1) + 1 := rfl
    have hAtEven : regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 (2 * (k + 1)) .calmHarsh =
        .calmHarsh := by
      rw [hEven]
      change coupledWeb8.step (pert8 (adaptPolicy8
        (regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 (2 * k + 1) .calmHarsh)).1
        (regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 (2 * k + 1) .calmHarsh)) = .calmHarsh
      rw [ih.2]; rfl
    refine ⟨hAtEven, ?_⟩
    change coupledWeb8.step (pert8 (adaptPolicy8
      (regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 (2 * (k + 1)) .calmHarsh)).1
      (regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 (2 * (k + 1)) .calmHarsh)) = .wornHarsh
    rw [hAtEven]; rfl

/-- **Flagship Single-Constructor Four-Face Separation (`buildWeb8FourFaceSeparation`):**
comparing `isolatedWeb8 := buildWeb8 .calmHarsh` and `coupledWeb8 := buildWeb8 .wornHarsh` on the
exact same flat 8-state carrier `S8` and perturbation family `pert8`:
1. **Graph:** `isolatedWeb8` is `RegionClosed` with no `.envFlip → .mend` edge, whereas
   `coupledWeb8` satisfies `EnvToRegion` and `(pertCausalGraph coupledWeb8).edge .envFlip .mend`.
2. **Window:** `isolatedWeb8` keeps `DynPrefixEq` and `PrefixSplit` on `IsMild` at every horizon
   `T` (blinding every `SoundAlarm` and refuting `ExactPrefixCert`), whereas `coupledWeb8` opens
   the window at horizon `t = 1` (`¬ DynPrefixEq coupledWeb8 S_body 1 .calmMild .calmHarsh`).
3. **Process / Adaptive Recurrence:** on `coupledWeb8`, every constant internal policy enters
   `goneHarsh` (`¬ EndoReturnable`) from `.calmHarsh` within `t ≤ 2`, whereas the `PertOut`-readable
   `adaptPolicy8` keeps `EndoCanKeep` forever AND recurs to `[.calmMild]_S` at every even step
   `2 * k` on the same `RegionProcess` (zero external reset).
4. **Guard:** on `coupledWeb8` at `x₀ = .calmMild`, `EndoCanKeep` holds on all non-gone states
   (separating from `ViabilityKernel` on `.calmMild`/`.calmHarsh`) and excludes `.goneMild`/`.goneHarsh`. -/
theorem buildWeb8FourFaceSeparation :
    -- 1. Graph separation
    (RegionClosed isolatedWeb8 S_body ∧
      ¬ (pertCausalGraph isolatedWeb8).edge .envFlip .mend ∧
      EnvToRegion coupledWeb8 S_body ∧
      (pertCausalGraph coupledWeb8).edge .envFlip .mend) ∧
    -- 2. Window separation
    ((∀ T : Nat, DynPrefixEq isolatedWeb8 S_body T .calmMild .calmHarsh ∧
        PrefixSplit (obsPrefix isolatedWeb8 mode8) (fun _ => True) IsMild T) ∧
      ¬ DynPrefixEq coupledWeb8 S_body 1 .calmMild .calmHarsh ∧
      obsPrefix coupledWeb8 mode8 1 .calmMild ≠ obsPrefix coupledWeb8 mode8 1 .calmHarsh) ∧
    -- 3. Constant-policy failure vs adaptive even-step recurrence on the SAME RegionProcess
    ((∀ a : {k : K3 // S_body k}, ∃ t : Nat, t ≤ 2 ∧
        ¬ EndoReturnable coupledWeb8 S_body .calmMild
          (regionPolicyOrbit coupledWeb8 S_body (fun _ => a) t .calmHarsh)) ∧
      PertOutReadablePolicy coupledWeb8 S_body adaptPolicy8 ∧
      (∀ k : Nat,
        PertOut pert8 S_body .calmMild
          (regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 (2 * k) .calmHarsh) ∧
        EndoCanKeep coupledWeb8 S_body .calmMild
          (regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 k .calmHarsh))) ∧
    -- 4. Guard exact characterization and separation from passive ViabilityKernel
    ((∀ x : S8, EndoCanKeep coupledWeb8 S_body .calmMild x ↔ mode8 x ≠ .gone) ∧
      ¬ EndoCanKeep coupledWeb8 S_body .calmMild .goneMild ∧
      ¬ EndoCanKeep coupledWeb8 S_body .calmMild .goneHarsh ∧
      ¬ ViabilityKernel (RegionProcess coupledWeb8 S_body)
          (EndoReturnable coupledWeb8 S_body .calmMild) .calmMild ∧
      ¬ ViabilityKernel (RegionProcess coupledWeb8 S_body)
          (EndoReturnable coupledWeb8 S_body .calmMild) .calmHarsh) := by
  have hIsoCl : RegionClosed isolatedWeb8 S_body := by
    refine (regionClosedIffNoCrossStep isolatedWeb8 S_body).mpr ?_
    intro j hj x
    cases j with
    | idle => exact absurd (fun h => nomatch h) hj
    | mend => exact absurd (fun h => nomatch h) hj
    | envFlip =>
      exact (pertOut8IffMode8 _ _).mpr (by cases x <;> rfl)
  have hIsoNoEdge : ¬ (pertCausalGraph isolatedWeb8).edge .envFlip .mend := by
    rintro ⟨x, hNot⟩
    exact hNot ((pertOffMend8IffMode8 _ _).mpr (by cases x <;> rfl))
  have hCoupEnv : EnvToRegion coupledWeb8 S_body :=
    ⟨.envFlip, fun h => h rfl, .calmMild, fun hOut =>
      nomatch ((pertOut8IffMode8 .calmMild .wornHarsh).mp hOut)⟩
  have hCoupEdge : (pertCausalGraph coupledWeb8).edge .envFlip .mend :=
    ⟨.calmMild, fun hOff => nomatch ((pertOffMend8IffMode8 .calmMild .wornHarsh).mp hOff)⟩
  have hModeInv : PertOutInvariant isolatedWeb8 S_body mode8 :=
    fun x y h => (pertOut8IffMode8 x y).mp h
  have hIsoWin : ∀ T : Nat, DynPrefixEq isolatedWeb8 S_body T .calmMild .calmHarsh ∧
      PrefixSplit (obsPrefix isolatedWeb8 mode8) (fun _ => True) IsMild T := by
    intro T
    have hD := (isolationVsSensingDilemma isolatedWeb8 S_body mode8 hModeInv).1 hIsoCl
      IsMild .calmMild .calmHarsh ((pertOut8IffMode8 _ _).mpr rfl) trivial (fun h => h) T
    exact ⟨hD.1, hD.2.1⟩
  have hCoupSplit : ¬ DynPrefixEq coupledWeb8 S_body 1 .calmMild .calmHarsh := fun hDyn =>
    nomatch ((pertOut8IffMode8 .calmMild .wornHarsh).mp (hDyn 1 (Nat.le_refl 1)))
  have hCoupPrefNe : obsPrefix coupledWeb8 mode8 1 .calmMild ≠
      obsPrefix coupledWeb8 mode8 1 .calmHarsh := by
    intro hEq
    have hTail : [Mode4.calm] = [Mode4.worn] := (List.cons.inj hEq).2
    exact nomatch (List.cons.inj hTail).1
  have hConstFails : ∀ a : {k : K3 // S_body k}, ∃ t : Nat, t ≤ 2 ∧
      ¬ EndoReturnable coupledWeb8 S_body .calmMild
        (regionPolicyOrbit coupledWeb8 S_body (fun _ => a) t .calmHarsh) := by
    intro a
    cases ha : a.1 with
    | idle =>
      have hA : a = actIdle8 := Subtype.ext ha
      rw [hA]
      exact ⟨2, Nat.le_refl 2, fun hRet => ((endoReturnableCoupled8Iff .goneHarsh).mp hRet) rfl⟩
    | mend =>
      have hA : a = actMend8 := Subtype.ext ha
      rw [hA]
      exact ⟨1, by decide, fun hRet => ((endoReturnableCoupled8Iff .goneHarsh).mp hRet) rfl⟩
    | envFlip => exact absurd ha a.2
  have hRead : PertOutReadablePolicy coupledWeb8 S_body adaptPolicy8 := by
    intro x y hOut
    have hM := (pertOut8IffMode8 x y).mp hOut
    cases x <;> cases y <;> first | rfl | exact absurd hM (fun h => nomatch h)
  have hPolSound := endoCanKeepOfReadablePolicy coupledWeb8 S_body .calmMild adaptPolicy8 hRead
    (fun x => mode8 x ≠ .gone)
    (fun x hx y hxy hGone => hx (((pertOut8IffMode8 x y).mp hxy).trans hGone))
    (fun x hx => (endoReturnableCoupled8Iff x).mpr hx)
    (fun x hx => by cases x <;> first | exact absurd rfl hx | exact (fun h => by cases h))
  have hKeepAllNonGone : ∀ x : S8, mode8 x ≠ .gone → EndoCanKeep coupledWeb8 S_body .calmMild x :=
    hPolSound.1
  have hKeepIff : ∀ x : S8, EndoCanKeep coupledWeb8 S_body .calmMild x ↔ mode8 x ≠ .gone :=
    fun x => ⟨fun h => (endoReturnableCoupled8Iff x).mp (endoCanKeepSubReturnable _ _ _ h),
      hKeepAllNonGone x⟩
  have hOrbKeep : ∀ k : Nat,
      PertOut pert8 S_body .calmMild
        (regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 (2 * k) .calmHarsh) ∧
      EndoCanKeep coupledWeb8 S_body .calmMild
        (regionPolicyOrbit coupledWeb8 S_body adaptPolicy8 k .calmHarsh) := by
    intro k
    have hEven := (adaptPolicy8EvenRecurrence k).1
    have hAlive := (hPolSound.2 .calmHarsh (fun h => by cases h) k).1
    exact ⟨hEven.symm ▸ (pertOut8IffMode8 .calmMild .calmHarsh).mpr rfl,
      (hKeepIff _).mpr hAlive⟩
  have hNotVKMild : ¬ ViabilityKernel (RegionProcess coupledWeb8 S_body)
      (EndoReturnable coupledWeb8 S_body .calmMild) .calmMild :=
    fun hV => ((endoReturnableCoupled8Iff .goneMild).mp
      (hV .goneMild (Reach.ofStep (a := actMend8) rfl))) rfl
  have hNotVKHarsh : ¬ ViabilityKernel (RegionProcess coupledWeb8 S_body)
      (EndoReturnable coupledWeb8 S_body .calmMild) .calmHarsh :=
    fun hV => ((endoReturnableCoupled8Iff .goneHarsh).mp
      (hV .goneHarsh (Reach.ofStep (a := actMend8) rfl))) rfl
  exact ⟨⟨hIsoCl, hIsoNoEdge, hCoupEnv, hCoupEdge⟩,
    ⟨hIsoWin, hCoupSplit, hCoupPrefNe⟩,
    ⟨hConstFails, hRead, hOrbKeep⟩,
    ⟨hKeepIff, fun h => (hKeepIff .goneMild).mp h rfl, fun h => (hKeepIff .goneHarsh).mp h rfl,
      hNotVKMild, hNotVKHarsh⟩⟩

/-- **Dumb-Baseline Dual (`deadSinkAlsoInhabitsEndoCanKeep`):**
on the exact same `coupledWeb8` and `S_body`, choosing the dead absorbing sink `x₀ = .goneMild`
makes EVERY state `EndoReturnable` and makes `EndoCanKeep coupledWeb8 S_body .goneMild` hold
everywhere (including at `.goneMild` under constant `actIdle8`) — proving bare endogenous
self-keeping cannot distinguish a choice-sensitive living cycle from dead stasis without
choice-sensitivity and explicit normative choice of `x₀` (`独 ⊭`). -/
theorem deadSinkAlsoInhabitsEndoCanKeep :
    (∀ x : S8, EndoReturnable coupledWeb8 S_body .goneMild x) ∧
    (∀ x : S8, EndoCanKeep coupledWeb8 S_body .goneMild x) ∧
    EndoCanKeep coupledWeb8 S_body .goneMild .goneMild ∧
    (∀ t : Nat, regionPolicyOrbit coupledWeb8 S_body (fun _ => actIdle8) t .goneMild = .goneMild) := by
  have hAllRet : ∀ x : S8, EndoReturnable coupledWeb8 S_body .goneMild x := by
    intro x
    cases x with
    | goneMild     => exact ⟨[], .goneMild, .nil _, .refl _⟩
    | goneHarsh    => exact ⟨[], .goneHarsh, .nil _, (pertOut8IffMode8 _ _).mpr rfl⟩
    | calmMild     => exact ⟨[actMend8], .goneMild, .cons rfl (.nil _), .refl _⟩
    | calmHarsh    => exact ⟨[actMend8], .goneHarsh, .cons rfl (.nil _), (pertOut8IffMode8 _ _).mpr rfl⟩
    | wornMild     => exact ⟨[actIdle8], .goneMild, .cons rfl (.nil _), .refl _⟩
    | wornHarsh    => exact ⟨[actIdle8], .goneHarsh, .cons rfl (.nil _), (pertOut8IffMode8 _ _).mpr rfl⟩
    | mendingMild  => exact ⟨[actMend8], .goneMild, .cons rfl (.nil _), .refl _⟩
    | mendingHarsh => exact ⟨[actMend8], .goneHarsh, .cons rfl (.nil _), (pertOut8IffMode8 _ _).mpr rfl⟩
  have hAllKeep : ∀ x : S8, EndoCanKeep coupledWeb8 S_body .goneMild x :=
    (stronglyConnectedTrivializesEndoGuard coupledWeb8 S_body .goneMild actIdle8 hAllRet).1
  have hFix : ∀ t : Nat,
      regionPolicyOrbit coupledWeb8 S_body (fun _ => actIdle8) t .goneMild = .goneMild := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change coupledWeb8.step (pert8 .idle
        (regionPolicyOrbit coupledWeb8 S_body (fun _ => actIdle8) t .goneMild)) = .goneMild
      rw [ih]; rfl
  exact ⟨hAllRet, hAllKeep, hAllKeep .goneMild, hFix⟩

/-- Concrete `独 ⊭` instantiation on `coupledWeb8`: any descriptive law depending only on
`MonistPertWeb S8 K3` cannot entail privileging the living reference state `.calmMild` over the
dead absorbing sink `.goneMild`. -/
theorem coupledWeb8SeedPrivilegeNonEntail (DLaw : MonistPertWeb S8 K3 → Prop)
    (hLaw : DLaw coupledWeb8) :
    let ShouldPrivilege : S8 → Prop := fun x₀ => x₀ = .calmMild
    ParamIndep (fun (W' : MonistPertWeb S8 K3) (_ : S8) => DLaw W') ∧
    ShouldPrivilege .calmMild ∧ ¬ ShouldPrivilege .goneMild ∧
    ¬ (∀ W' x₀, DLaw W' → ShouldPrivilege x₀) :=
  let h := monistPertWebCannotSelectRegionOrSeed DLaw (fun x₀ : S8 => x₀ = .calmMild)
    hLaw (v₀ := .goneMild) (fun h => nomatch h)
  ⟨h.1, rfl, (fun h => nomatch h), h.2⟩

/-! ### 4.2 Compact 4-State Separation Witnesses (`blindChoiceSeparationWitness` & `viabilityWithoutEndoCanKeepWitness`) -/

/-- Flat 4-state carrier for quotient blindness under conflicting internal actions. -/
inductive S4Blind where
  | aliveL
  | aliveR
  | deadL
  | deadR
  deriving DecidableEq

/-- Perturbation indices for `S4Blind`: two conflicting interior actions plus exterior flip. -/
inductive K3Blind where
  | actL
  | actR
  | envFlip
  deriving DecidableEq

def S_blind (k : K3Blind) : Prop := k ≠ .envFlip

def pertBlind4 : K3Blind → S4Blind → S4Blind
  | .actL, .aliveL => .aliveL
  | .actL, .aliveR => .deadR
  | .actL, .deadL  => .deadL
  | .actL, .deadR  => .deadR
  | .actR, .aliveL => .deadL
  | .actR, .aliveR => .aliveR
  | .actR, .deadL  => .deadL
  | .actR, .deadR  => .deadR
  | .envFlip, .aliveL => .aliveR
  | .envFlip, .aliveR => .aliveL
  | .envFlip, .deadL  => .deadR
  | .envFlip, .deadR  => .deadL

/-- 4-state perturbation web where `PertOut`-equivalent states `.aliveL` and `.aliveR` require
strictly opposite internal actions (`.actL` vs `.actR`). -/
def blindWeb4 : MonistPertWeb S4Blind K3Blind where
  step x := x
  pert := pertBlind4

private def isAliveBlind4 : S4Blind → Bool
  | .aliveL | .aliveR => true
  | .deadL | .deadR   => false

private theorem pertOutBlind4Iff (x y : S4Blind) :
    PertOut pertBlind4 S_blind x y ↔ isAliveBlind4 x = isAliveBlind4 y := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | step m z =>
      cases hm : m.1 with
      | actL => exact absurd (fun h' => by rw [hm] at h'; cases h') m.2
      | actR => exact absurd (fun h' => by rw [hm] at h'; cases h') m.2
      | envFlip => cases z <;> rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hEq
    cases x <;> cases y <;> first
      | exact .refl _
      | exact pertOutStep (pert := pertBlind4) (S := S_blind) (j := .envFlip) (fun h => h rfl) _
      | exact absurd hEq Bool.noConfusion

private theorem deadStaysDeadBlind4 {x y : S4Blind} {acts : List {k : K3Blind // S_blind k}}
    (hTr : Trace (RegionProcess blindWeb4 S_blind) x acts y) (hx : isAliveBlind4 x = false) :
    isAliveBlind4 y = false := by
  induction hTr with
  | nil _ => exact hx
  | @cons u m _ a _ hStep _ ih =>
    change m = pertBlind4 a.1 u at hStep
    refine ih (hStep ▸ ?_)
    cases ha : a.1 with
    | actL => cases u <;> first | rfl | exact absurd hx Bool.noConfusion
    | actR => cases u <;> first | rfl | exact absurd hx Bool.noConfusion
    | envFlip => exact absurd ha a.2

private theorem endoReturnableBlind4Iff (x : S4Blind) :
    EndoReturnable blindWeb4 S_blind .aliveL x ↔ isAliveBlind4 x = true := by
  constructor
  · rintro ⟨acts, y, hTr, hOut⟩
    cases hx : isAliveBlind4 x with
    | true => rfl
    | false =>
      have hy := deadStaysDeadBlind4 hTr hx
      have hT : true = isAliveBlind4 y := (pertOutBlind4Iff .aliveL y).mp hOut
      exact Bool.noConfusion (hT.trans hy)
  · intro hAlive
    cases x with
    | aliveL => exact ⟨[], .aliveL, .nil _, .refl _⟩
    | aliveR => exact ⟨[], .aliveR, .nil _, (pertOutBlind4Iff _ _).mpr rfl⟩
    | deadL => exact absurd hAlive Bool.noConfusion
    | deadR => exact absurd hAlive Bool.noConfusion

/-- **Conflicting-Action Blindness Separation (`blindChoiceSeparationWitness`):**
on `blindWeb4`, `.aliveL` and `.aliveR` are `PertOut`-equivalent and each is individually
controllable under full state visibility (`OneOperator.CanKeep` with `window = id`), YET because
they require conflicting internal actions (`.actL` vs `.actR`), `EndoCanKeep` is empty on all four
states. -/
theorem blindChoiceSeparationWitness :
    let Tfull : Triple S4Blind {k : K3Blind // S_blind k} S4Blind :=
      { proc := RegionProcess blindWeb4 S_blind
        window := id
        guard := EndoReturnable blindWeb4 S_blind .aliveL }
    PertOut pertBlind4 S_blind .aliveL .aliveR ∧
    CanKeep Tfull .aliveL ∧
    CanKeep Tfull .aliveR ∧
    (∀ x : S4Blind, ¬ EndoCanKeep blindWeb4 S_blind .aliveL x) := by
  intro Tfull
  have hKeepFull : ∀ x : S4Blind, isAliveBlind4 x = true → CanKeep Tfull x := by
    intro x hx
    refine (canKeepIff Tfull x).mpr ⟨fun z => isAliveBlind4 z = true, hx, fun z hz => ?_⟩
    cases z with
    | aliveL =>
      refine ⟨⟨.actL, fun h => nomatch h⟩, fun r hEq => ?_⟩
      cases hEq
      exact ⟨(endoReturnableBlind4Iff .aliveL).mpr rfl, ⟨.aliveL, rfl⟩, fun t ht => ht ▸ rfl⟩
    | aliveR =>
      refine ⟨⟨.actR, fun h => nomatch h⟩, fun r hEq => ?_⟩
      cases hEq
      exact ⟨(endoReturnableBlind4Iff .aliveR).mpr rfl, ⟨.aliveR, rfl⟩, fun t ht => ht ▸ rfl⟩
    | deadL => exact absurd hz Bool.noConfusion
    | deadR => exact absurd hz Bool.noConfusion
  have hNotEndo : ∀ x : S4Blind, ¬ EndoCanKeep blindWeb4 S_blind .aliveL x := by
    intro x hKeep
    have hAlive : isAliveBlind4 x = true :=
      (endoReturnableBlind4Iff x).mp (endoCanKeepSubReturnable _ _ _ hKeep)
    have hToL : PertOut pertBlind4 S_blind x .aliveL :=
      (pertOutBlind4Iff x .aliveL).mpr hAlive
    have hToR : PertOut pertBlind4 S_blind x .aliveR :=
      (pertOutBlind4Iff x .aliveR).mpr hAlive
    obtain ⟨a, ok⟩ := (gfpFixed (regionChooseOpMono blindWeb4 S_blind
      (EndoReturnable blindWeb4 S_blind .aliveL)) x).mp hKeep
    cases ha : a.1 with
    | actL =>
      have hRet := endoCanKeepSubReturnable _ _ _ (ok .aliveR hToR).2
      have hDead : blindWeb4.step (blindWeb4.pert a.1 .aliveR) = .deadR := by
        change pertBlind4 a.1 .aliveR = .deadR; rw [ha]; rfl
      rw [hDead] at hRet
      exact Bool.noConfusion ((endoReturnableBlind4Iff .deadR).mp hRet)
    | actR =>
      have hRet := endoCanKeepSubReturnable _ _ _ (ok .aliveL hToL).2
      have hDead : blindWeb4.step (blindWeb4.pert a.1 .aliveL) = .deadL := by
        change pertBlind4 a.1 .aliveL = .deadL; rw [ha]; rfl
      rw [hDead] at hRet
      exact Bool.noConfusion ((endoReturnableBlind4Iff .deadL).mp hRet)
    | envFlip => exact absurd ha a.2
  exact ⟨(pertOutBlind4Iff .aliveL .aliveR).mpr rfl,
    hKeepFull .aliveL rfl, hKeepFull .aliveR rfl, hNotEndo⟩

/-! ### 4.3 `ViabilityKernel ∧ ¬ EndoCanKeep` 4-State Witness -/

/-- Flat 4-state carrier where `.safeL` is invariant under every action (`ViabilityKernel`) yet
its `PertOut`-equivalent mate `.fragileR` falls into `.deadR` under every internal action. -/
inductive S4Fragile where
  | safeL
  | fragileR
  | deadL
  | deadR
  deriving DecidableEq

inductive K2Fragile where
  | idle
  | envFlip
  deriving DecidableEq

def S_fragile (k : K2Fragile) : Prop := k ≠ .envFlip

def pertFragile4 : K2Fragile → S4Fragile → S4Fragile
  | .idle, x => x
  | .envFlip, .safeL    => .fragileR
  | .envFlip, .fragileR => .safeL
  | .envFlip, .deadL    => .deadR
  | .envFlip, .deadR    => .deadL

def fragileWeb4 : MonistPertWeb S4Fragile K2Fragile where
  step
    | .safeL    => .safeL
    | .fragileR => .deadR
    | .deadL    => .deadL
    | .deadR    => .deadR
  pert := pertFragile4

private def isAliveFragile4 : S4Fragile → Bool
  | .safeL | .fragileR => true
  | .deadL | .deadR    => false

private theorem pertOutFragile4Iff (x y : S4Fragile) :
    PertOut pertFragile4 S_fragile x y ↔ isAliveFragile4 x = isAliveFragile4 y := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | step m z =>
      cases hm : m.1 with
      | idle => exact absurd (fun h' => by rw [hm] at h'; cases h') m.2
      | envFlip => cases z <;> rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hEq
    cases x <;> cases y <;> first
      | exact .refl _
      | exact pertOutStep (pert := pertFragile4) (S := S_fragile) (j := .envFlip) (fun h => h rfl) _
      | exact absurd hEq Bool.noConfusion

private theorem deadStaysDeadFragile4 {x y : S4Fragile} {acts : List {k : K2Fragile // S_fragile k}}
    (hTr : Trace (RegionProcess fragileWeb4 S_fragile) x acts y) (hx : isAliveFragile4 x = false) :
    isAliveFragile4 y = false := by
  induction hTr with
  | nil _ => exact hx
  | @cons u m _ a _ hStep _ ih =>
    change m = fragileWeb4.step (pertFragile4 a.1 u) at hStep
    refine ih (hStep ▸ ?_)
    cases ha : a.1 with
    | idle => cases u <;> first | rfl | exact absurd hx Bool.noConfusion
    | envFlip => exact absurd ha a.2

private theorem endoReturnableFragile4Iff (x : S4Fragile) :
    EndoReturnable fragileWeb4 S_fragile .safeL x ↔ isAliveFragile4 x = true := by
  constructor
  · rintro ⟨acts, y, hTr, hOut⟩
    cases hx : isAliveFragile4 x with
    | true => rfl
    | false =>
      have hy := deadStaysDeadFragile4 hTr hx
      have hT : true = isAliveFragile4 y := (pertOutFragile4Iff .safeL y).mp hOut
      exact Bool.noConfusion (hT.trans hy)
  · intro hAlive
    cases x with
    | safeL => exact ⟨[], .safeL, .nil _, .refl _⟩
    | fragileR => exact ⟨[], .fragileR, .nil _, (pertOutFragile4Iff _ _).mpr rfl⟩
    | deadL => exact absurd hAlive Bool.noConfusion
    | deadR => exact absurd hAlive Bool.noConfusion

/-- **Direct `ViabilityKernel ∧ ¬ EndoCanKeep` Separation (`viabilityWithoutEndoCanKeepWitness`):**
on `fragileWeb4`, `.safeL` lies in `Fixpoint.ViabilityKernel` of `EndoReturnable` (every trace
from `.safeL` stays at `.safeL`), YET `¬ EndoCanKeep fragileWeb4 S_fragile .safeL .safeL` because
its `PertOut`-equivalent mate `.fragileR` falls to `.deadR` under every internal action. -/
theorem viabilityWithoutEndoCanKeepWitness :
    PertOut pertFragile4 S_fragile .safeL .fragileR ∧
    ViabilityKernel (RegionProcess fragileWeb4 S_fragile)
      (EndoReturnable fragileWeb4 S_fragile .safeL) .safeL ∧
    (∀ x : S4Fragile, ¬ EndoCanKeep fragileWeb4 S_fragile .safeL x) := by
  have hVK : ViabilityKernel (RegionProcess fragileWeb4 S_fragile)
      (EndoReturnable fragileWeb4 S_fragile .safeL) .safeL := by
    refine ViabilityCert.kernel (K := fun x => x = .safeL) ?_ rfl
    refine ⟨fun x hx => hx ▸ (endoReturnableFragile4Iff .safeL).mpr rfl, ?_⟩
    intro s a t hStep hs
    subst hs
    change t = fragileWeb4.step (pertFragile4 a.1 .safeL) at hStep
    cases ha : a.1 with
    | idle => rw [ha] at hStep; exact hStep
    | envFlip => exact absurd ha a.2
  have hNotEndo : ∀ x : S4Fragile, ¬ EndoCanKeep fragileWeb4 S_fragile .safeL x := by
    intro x hKeep
    have hAlive : isAliveFragile4 x = true :=
      (endoReturnableFragile4Iff x).mp (endoCanKeepSubReturnable _ _ _ hKeep)
    have hMate : PertOut pertFragile4 S_fragile x .fragileR :=
      (pertOutFragile4Iff x .fragileR).mpr hAlive
    obtain ⟨a, ok⟩ := (gfpFixed (regionChooseOpMono fragileWeb4 S_fragile
      (EndoReturnable fragileWeb4 S_fragile .safeL)) x).mp hKeep
    have hNext := (ok .fragileR hMate).2
    have hRetNext := endoCanKeepSubReturnable _ _ _ hNext
    cases ha : a.1 with
    | idle =>
      have hDead : fragileWeb4.step (fragileWeb4.pert a.1 .fragileR) = .deadR := by
        change fragileWeb4.step (pertFragile4 a.1 .fragileR) = .deadR; rw [ha]; rfl
      rw [hDead] at hRetNext
      exact Bool.noConfusion ((endoReturnableFragile4Iff .deadR).mp hRetNext)
    | envFlip => exact absurd ha a.2
  exact ⟨(pertOutFragile4Iff .safeL .fragileR).mpr rfl, hVK, hNotEndo⟩

/-! ### 4.4 Sharpness Witnesses for Tensions 2 and 3 -/

/-- Flat 4-state cyclic carrier for the reversible Tension 2 witness. -/
inductive C4 where
  | c0 | c1 | c2 | c3
  deriving DecidableEq

/-- Periodic 4-state bijection (`c0 → c1 → c2 → c3 → c0`). -/
def reversibleWeb4 : MonistPertWeb C4 PUnit.{1} where
  step
    | .c0 => .c1
    | .c1 => .c2
    | .c2 => .c3
    | .c3 => .c0
  pert _ x := x

/-- **Tension 2 Sharpness Witness (`reversibleWeb4Witness`):**
on the periodic 4-cycle `reversibleWeb4`, every state returns to `.c0` within `≤ 3` steps, so
`EndoReturnable` and `EndoCanKeep` hold trivially everywhere under constant `.unit`. -/
theorem reversibleWeb4Witness :
    (∀ x : C4, reversibleWeb4.orbit 4 x = x) ∧
    (∀ x : C4, EndoReturnable reversibleWeb4 (fun _ => True) .c0 x) ∧
    (∀ x : C4, EndoCanKeep reversibleWeb4 (fun _ => True) .c0 x) := by
  have hPer : ∀ x : C4, reversibleWeb4.orbit 4 x = x := fun x => by cases x <;> rfl
  have hReach : ∀ x : C4, ∃ n : Nat, PertOut reversibleWeb4.pert (fun _ => True) .c0
      (reversibleWeb4.orbit n x) := by
    intro x
    cases x with
    | c0 => exact ⟨0, .refl _⟩
    | c1 => exact ⟨3, .refl _⟩
    | c2 => exact ⟨2, .refl _⟩
    | c3 => exact ⟨1, .refl _⟩
  have hTriv := periodicOrbitTrivializesEndoGuard reversibleWeb4 (fun _ => True) .c0
    ⟨⟨⟩, trivial⟩ (fun _ => rfl) hReach
  exact ⟨hPer, hTriv.1, hTriv.2⟩

/-- Flat 3-state decaying chain carrier for the Tension 3 witness. -/
inductive D3 where
  | d2 | d1 | d0
  deriving DecidableEq

def rankD3 : D3 → Nat
  | .d2 => 2
  | .d1 => 1
  | .d0 => 0

/-- 3-state decaying perturbation web (`d2 → d1 → d0 → d0`). -/
def decayWeb3 : MonistPertWeb D3 PUnit.{1} where
  step
    | .d2 => .d1
    | .d1 => .d0
    | .d0 => .d0
  pert _ x := x

/-- **Tension 3 Sharpness Witness (`decayRankWeb3Witness`):**
1. On `decayWeb3` with strict rank descent `rankD3` on `fun x => x ≠ .d0` (and on
   `EndoReturnable decayWeb3 (fun _ => True) .d2`), `Gfp (regionChooseOp ...)` and
   `EndoCanKeep decayWeb3 (fun _ => True) .d2` are empty on all 3 states.
2. Conversely, at the self-looping reference state `.d0`, `EndoCanKeep` is inhabited and
   `finiteEndoCanKeepForcesCycle` constructively produces a duplicate chain and reachable cycle. -/
theorem decayRankWeb3Witness :
    (∀ x : D3, ¬ Gfp (regionChooseOp decayWeb3 (fun _ => True) (fun z => z ≠ .d0)) x) ∧
    (∀ x : D3, ¬ EndoCanKeep decayWeb3 (fun _ => True) .d2 x) ∧
    EndoCanKeep decayWeb3 (fun _ => True) .d0 .d2 ∧
    (∃ c : D3, EndoCanKeep decayWeb3 (fun _ => True) .d0 c ∧
      Reach (RegionProcess decayWeb3 (fun _ => True)) .d2 c ∧
      EdgeReach (stepRel (RegionProcess decayWeb3 (fun _ => True))) c c) := by
  have hDecLive : ∀ x (a : {k : PUnit.{1} // True}),
      x ≠ .d0 → decayWeb3.step (decayWeb3.pert a.1 x) ≠ .d0 →
      rankD3 (decayWeb3.step (decayWeb3.pert a.1 x)) < rankD3 x := by
    intro x _ hx hNext
    cases x with
    | d2 => exact Nat.lt_succ_self 1
    | d1 => exact absurd rfl hNext
    | d0 => exact absurd rfl hx
  have hNoLive : ∀ x : D3,
      ¬ Gfp (regionChooseOp decayWeb3 (fun _ => True) (fun z => z ≠ .d0)) x :=
    strictlyDecreasingRankForbidsGfp decayWeb3 (fun _ => True) (fun z => z ≠ .d0) rankD3 hDecLive
  have hNotD2FromD1D0 : ∀ {x y : D3} {acts : List {k : PUnit.{1} // True}},
      Trace (RegionProcess decayWeb3 (fun _ => True)) x acts y → x ≠ .d2 → y ≠ .d2 := by
    intro x y acts hTr hx
    induction hTr with
    | nil _ => exact hx
    | @cons u m _ _ _ hStep _ ih =>
      change m = decayWeb3.step u at hStep
      refine ih (hStep ▸ ?_)
      cases u with
      | d2 => exact absurd rfl hx
      | d1 => exact fun h => nomatch h
      | d0 => exact fun h => nomatch h
  have hPertOutTriv : ∀ x y : D3, PertOut decayWeb3.pert (fun _ => True) x y → x = y := by
    intro x y h
    induction h with
    | refl _ => rfl
    | step m _ => exact absurd trivial m.2
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hRetD2 : ∀ x : D3, EndoReturnable decayWeb3 (fun _ => True) .d2 x → x = .d2 := by
    rintro x ⟨acts, y, hTr, hOut⟩
    have hy : .d2 = y := hPertOutTriv .d2 y hOut
    cases x with
    | d2 => rfl
    | d1 => exact absurd hy.symm (hNotD2FromD1D0 hTr (fun h => nomatch h))
    | d0 => exact absurd hy.symm (hNotD2FromD1D0 hTr (fun h => nomatch h))
  have hNoEndoD2 : ∀ x : D3, ¬ EndoCanKeep decayWeb3 (fun _ => True) .d2 x := by
    refine strictlyDecreasingRankForbidsEndoCanKeep decayWeb3 (fun _ => True) .d2 rankD3 ?_
    intro x _ hx hNext
    have hEqX := hRetD2 x hx
    have hEqN := hRetD2 _ hNext
    rw [hEqX] at hEqN
    exact nomatch hEqN
  have hRetD0 : ∀ x : D3, EndoReturnable decayWeb3 (fun _ => True) .d0 x := by
    intro x
    cases x with
    | d0 => exact ⟨[], .d0, .nil _, .refl _⟩
    | d1 => exact ⟨[⟨⟨⟩, trivial⟩], .d0, .cons rfl (.nil _), .refl _⟩
    | d2 => exact ⟨[⟨⟨⟩, trivial⟩, ⟨⟨⟩, trivial⟩], .d0, .cons rfl (.cons rfl (.nil _)), .refl _⟩
  have hKeepD0 : EndoCanKeep decayWeb3 (fun _ => True) .d0 .d2 :=
    (stronglyConnectedTrivializesEndoGuard decayWeb3 (fun _ => True) .d0 ⟨⟨⟩, trivial⟩ hRetD0).1 .d2
  have hAllD3 : ∀ z : D3, z ∈ [D3.d2, D3.d1, D3.d0] := by
    intro z
    cases z with
    | d2 => exact .head _
    | d1 => exact .tail _ (.head _)
    | d0 => exact .tail _ (.tail _ (.head _))
  have hCyc := (finiteEndoCanKeepForcesCycle decayWeb3 (fun _ => True) .d0
    [D3.d2, D3.d1, D3.d0] hAllD3 hKeepD0).2
  exact ⟨hNoLive, hNoEndoD2, hKeepD0, hCyc⟩

end Dao.Core.Communication.MonistCoEmergence
