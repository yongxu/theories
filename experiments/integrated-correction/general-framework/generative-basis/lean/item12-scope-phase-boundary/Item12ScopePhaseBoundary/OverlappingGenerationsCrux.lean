import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.Weightings
import Becoming.Boundaries
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import FrontierB.RevealedPreferenceCore
import ScopeOrderFormation.EndogenousOrder
import ScopeOrderFormation.WideningAndFirewall

/-!
# Overlapping Generations, Terminal Cutoffs, & `07 §4.7` Crux (`Item12ScopePhaseBoundary.OverlappingGenerationsCrux`)

Row `IT12`, Pillar 3. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` `Mathlib`, `0` `propext`,
`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `funext`, `0` `by_cases`, `0` warnings).

Formalizes overlapping-generations (OLG) endogenous scope expansion, terminal-generation cutoff
truncation, the exact equivalence and two-sided dynamical independence of the `07 §4.7` Crux, and
the finite-prefix certification wall:

1. **OLG Transitive Scope Lifting (`olg_transitive_scope_lifts_past_own_end`):**
   Models finite-lifespan overlapping generations via `OverlapHandoffCoupling`: each generation `g`
   has finite lifespan `tau`, yet when `handoff g = true`, its late-stage viability at `tau` depends
   causally on generation `g + 1`'s initial participation (`olgSupportRel`). Proves by structural
   `Nat` induction over `EvaluativeIndependence.ReachesAlong` that EVERY future generation `n + k`
   (`∀ k : Nat`) enters generation `n`'s endogenous reciprocal closure and lifts
   `Becoming.Weighting.IncreasingInOwn` past generation `n`'s own finite lifespan without any added
   ethical axiom.
2. **Terminal-Generation Cutoff Wall (`terminal_generation_cutoff_wall`):**
   At any terminal generation `N` (`handoff N = false`, severed handoff / zero overlap dependency on
   `N + 1`), reciprocal reach from any earlier generation `center ≤ N` truncates at `N`: every
   post-terminal generation `m > N` satisfies `ZeroReturnAtAllHorizons` and never enters
   `EndoRelevantAt` at any horizon `H`.
3. **`07 §4.7` Crux — Equivalence & Two-Sided Dynamical Independence (`crux_all_effects_iff_step_of_invariance`):**
   Formalizes `CruxAllEffectsCount` (whether all downstream / post-terminal effects count as
   significant) against `StepOfInvariance` (`Becoming.BoundaryInvariant` via `Becoming.Boundaries`):
   - **(a) Logical Biconditional:** over general formations, OLG formations (`olgDependRel`), and
     `Becoming.Clearing` (`clearingRefluxRel`), given own-closure `SubTrue`, `CruxAllEffectsCount`
     at a standpoint is logically equivalent to `StepOfInvariance`, and across standpoints to
     `Becoming.Unrestricted` (`StandpointInvariant` when centers cover).
   - **(b) Two-Sided Dynamical Independence (`独 ⊭`):** constructs two dynamically identical
     surviving OLG `ChoicePolicy` models (`olgDropPostTerminal` and `olgCountPostTerminal` over
     `olgTerminalFormation`) that have identical reserve orbits and eternal `CourseViable` while
     holding strictly opposite stances on post-terminal generation `2`, and proves via
     `EvaluativeIndependence.Independent.cannot_entail` that no satisfiable dynamics-only law (even
     with `SubTrue` on the reciprocal closure or `Weighting.IncreasingInOwn`) entails either
     counting or excluding post-terminal effects.
4. **Finite-Prefix Certification Wall (`olg_crux_finite_prefix_wall`, `验 ⊭`):**
   Calls `Becoming.FinitePrefixFirewall` to prove that no sound finite-horizon prefix monitor or
   classifier over generations `0 .. T - 1` can certify unending OLG coupling or rule out silent
   handoff severance at generation `T`.

## Limitations & Failure Walls
- **Empirical correspondence (`AGENTS.md` Rule 2):** All theorems here are conditional structural
  results about `OverlapHandoffCoupling`, `ReserveFormation`, and `Boundary`. They do not establish
  that any actual biological, institutional, or AI lineage satisfies active handoff coupling,
  `ReciprocallyCoupledWithin`, menu consistency, or own-closure `SubTrue`.
- **`07 §4.7` Crux boundary (`独 ⊭`):** Dynamics, finite-lifespan overlap, and endogenous
  `Weighting.IncreasingInOwn` never settle whether post-terminal or one-way downstream effects count
  (`CruxAllEffectsCount ↔ StepOfInvariance`); both counting and excluding post-terminal effects are
  dynamically consistent (`EvaluativeIndependence.Independent`).
- **Finite-prefix wall (`验 ⊭`):** No finite-prefix test up to any horizon `T` certifies unending
  overlapping-generations coupling (`FinitePrefixFirewall`), and terminal severance past `T` leaves
  every finite-horizon prefix identical.
- **No added ethical axiom:** `Weighting.IncreasingInOwn` lifts past generation `n`'s finite
  lifespan solely on generations inside `ReachesAlong`; beyond reciprocal return, scope expansion
  remains an open offered step (`StepOfInvariance`), not a dynamical entailment.
-/

namespace Item12ScopePhaseBoundary.OverlappingGenerationsCrux

open Becoming
open Becoming.Kernel.Modal
open Generative
open FrontierB.RevealedPreferenceCore
open ScopeOrderFormation.EndogenousOrder
open ScopeOrderFormation.WideningAndFirewall

/-! ## Section 1: Structural `Nat` / `ReachesAlong` Helpers & OLG Handoff Model -/

/-- Zero-axiom subtraction self-cancellation (`n - n = 0`). -/
theorem natSubSelf : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => (Nat.succ_sub_succ n n).trans (natSubSelf n)

/-- Zero-axiom predecessor bound (`j + 1 < m → j < m - 1`). -/
theorem ltPredOfSuccLt {j : Nat} : ∀ {m : Nat}, j + 1 < m → j < m - 1
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, h => Nat.le_of_succ_le_succ h

/-- Zero-axiom right-shifted strict subtraction monotonicity (`a ≤ c → c < b → c - a < b - a`). -/
theorem subLtSubRightOfLe : ∀ {a c b : Nat}, a ≤ c → c < b → c - a < b - a
  | 0, _, _, _, hcb => hcb
  | _ + 1, 0, _, hac, _ => absurd hac (Nat.not_succ_le_zero _)
  | a' + 1, c' + 1, 0, _, hcb => absurd hcb (Nat.not_succ_le_zero _)
  | a' + 1, c' + 1, b' + 1, hac, hcb => by
    rw [Nat.succ_sub_succ c' a', Nat.succ_sub_succ b' a']
    exact subLtSubRightOfLe (Nat.le_of_succ_le_succ hac) (Nat.le_of_succ_le_succ hcb)

/-- Zero-axiom evaluation `(4 + r) - 2 = 2 + r` without `propext`. -/
theorem fourAddSubTwo (r : Nat) : (4 + r) - 2 = 2 + r :=
  have h : 4 + r = (2 + r) + 2 := (Nat.add_comm 4 r).trans (congrArg (· + 2) (Nat.add_comm r 2))
  (congrArg (· - 2) h).trans (Naturals.add_sub_cancel (2 + r) 2)

/-- Prepend a single step on the left of `EvaluativeIndependence.ReachesAlong`. -/
theorem reachesAlong_prepend {F : Type} {rel : F → F → Prop} {x y z : F}
    (hxy : rel x y) (hyz : EvaluativeIndependence.ReachesAlong rel y z) :
    EvaluativeIndependence.ReachesAlong rel x z := by
  induction hyz with
  | refl => exact EvaluativeIndependence.ReachesAlong.step (EvaluativeIndependence.ReachesAlong.refl x) hxy
  | step _ hst ih => exact EvaluativeIndependence.ReachesAlong.step ih hst

/-- Forward embedding from `ReachesAlong rel a b` into converse `WithinClosure`. -/
theorem reachesAlong_to_withinClosure {F : Type} {rel : F → F → Prop} :
    ∀ {a b : F}, EvaluativeIndependence.ReachesAlong rel a b →
      WithinClosure (fun u v => rel v u) b a := by
  intro a b hr
  induction hr with
  | refl => exact WithinClosure.refl a
  | step _ hst ih => exact (WithinClosure.of_rel (rel := fun u v => rel v u) hst).trans ih

/-- Exact equivalence between `ReachesAlong rel x center` and `WithinClosure (fun a b => rel b a) center x`. -/
theorem reachesAlong_converse_iff_withinClosure {F : Type} {rel : F → F → Prop} {center x : F} :
    EvaluativeIndependence.ReachesAlong rel x center ↔
      WithinClosure (fun a b => rel b a) center x :=
  ⟨fun hr => reachesAlong_to_withinClosure hr,
   fun hw => hw (fun z => EvaluativeIndependence.ReachesAlong rel z center)
     (fun _ _ hz hst => reachesAlong_prepend hst hz)
     (EvaluativeIndependence.ReachesAlong.refl center)⟩

/-- One-step overlapping-generations causal return relation: generation `g'` directly sustains
generation `g`'s late-stage viability when `g' = g + 1` and generation `g`'s handoff is active. -/
def olgSupportRel (handoff : Nat → Bool) (g' g : Nat) : Prop :=
  g' = g + 1 ∧ handoff g = true

/-- Converse causal-dependence relation for `Becoming.Boundaries`: generation `g` depends on `g'`. -/
def olgDependRel (handoff : Nat → Bool) (g g' : Nat) : Prop :=
  olgSupportRel handoff g' g

/-- Boolean check that every handoff `center, center + 1, ..., center + k - 1` is active. -/
def allHandoffsBelow (handoff : Nat → Bool) (center : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => handoff (center + k) && allHandoffsBelow handoff center k

theorem allHandoffsBelow_true_iff (handoff : Nat → Bool) (center : Nat) :
    ∀ k : Nat, allHandoffsBelow handoff center k = true ↔
      ∀ j : Nat, j < k → handoff (center + j) = true
  | 0 => Iff.intro (fun _ _ hj => False.elim (Nat.not_lt_zero _ hj)) (fun _ => rfl)
  | k + 1 => by
    constructor
    · intro h j hj
      have hL : handoff (center + k) = true := ListTests.and_left h
      have hR : allHandoffsBelow handoff center k = true := ListTests.and_right h
      match Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hj) with
      | .inl heq => exact heq ▸ hL
      | .inr hlt => exact (allHandoffsBelow_true_iff handoff center k).mp hR j hlt
    · intro h
      have hL : handoff (center + k) = true := h k (Nat.lt_succ_self k)
      have hR : allHandoffsBelow handoff center k = true :=
        (allHandoffsBelow_true_iff handoff center k).mpr fun j hj => h j (Nat.lt_succ_of_lt hj)
      show (handoff (center + k) && allHandoffsBelow handoff center k) = true
      rw [hL, hR]
      rfl

/-- Exact Boolean indicator for generation `g` belonging to generation `center`'s OLG reciprocal
closure under `handoff`. -/
def olgScope (handoff : Nat → Bool) (center g : Nat) : Bool :=
  match Nat.ble center g with
  | false => false
  | true => allHandoffsBelow handoff center (g - center)

/-- Structural `Nat` induction showing that unbroken handoffs `center .. center + k - 1` bring
generation `center + k` into `ReachesAlong (olgSupportRel handoff) · center`. -/
theorem reaches_olg_of_all (handoff : Nat → Bool) (center : Nat) :
    ∀ k : Nat, (∀ j : Nat, j < k → handoff (center + j) = true) →
      EvaluativeIndependence.ReachesAlong (olgSupportRel handoff) (center + k) center
  | 0, _ => EvaluativeIndependence.ReachesAlong.refl center
  | k + 1, hAll =>
    reachesAlong_prepend ⟨rfl, hAll k (Nat.lt_succ_self k)⟩
      (reaches_olg_of_all handoff center k fun j hj => hAll j (Nat.lt_succ_of_lt hj))

/-- Structural extraction of intermediate active handoffs from any `ReachesAlong (olgSupportRel handoff)` derivation. -/
theorem all_of_reaches_olg (handoff : Nat → Bool) :
    ∀ {a b : Nat}, EvaluativeIndependence.ReachesAlong (olgSupportRel handoff) a b →
      b ≤ a ∧ ∀ j : Nat, j < a - b → handoff (b + j) = true := by
  intro a b hr
  induction hr with
  | refl =>
    refine ⟨Nat.le_refl a, fun j hj => ?_⟩
    rw [natSubSelf a] at hj
    exact False.elim (Nat.not_lt_zero _ hj)
  | step _ hst ih =>
    have hzy := ih.1
    rw [hst.1] at hzy
    have hzle := Nat.le_trans (Nat.le_succ _) hzy
    refine ⟨hzle, fun j hj => ?_⟩
    cases j with
    | zero => exact hst.2
    | succ j' =>
      have hStep := ih.2 j' (by
        rw [hst.1, ← Naturals.sub_sub]
        exact ltPredOfSuccLt hj)
      rw [hst.1, Nat.add_right_comm _ 1 j'] at hStep
      exact hStep

/-- Exact decidable equivalence between `olgScope handoff center g = true` and
`ReachesAlong (olgSupportRel handoff) g center`. -/
theorem olgScope_iff_reaches (handoff : Nat → Bool) (center g : Nat) :
    olgScope handoff center g = true ↔
      EvaluativeIndependence.ReachesAlong (olgSupportRel handoff) g center := by
  constructor
  · intro h
    unfold olgScope at h
    cases hble : Nat.ble center g with
    | false =>
      rw [hble] at h
      exact Bool.noConfusion h
    | true =>
      rw [hble] at h
      have hle : center ≤ g := (CoreHelpers.natBle_true_iff center g).mp hble
      have hAll := (allHandoffsBelow_true_iff handoff center (g - center)).mp h
      have hr := reaches_olg_of_all handoff center (g - center) hAll
      rw [Becoming.add_sub_of_le hle] at hr
      exact hr
  · intro hr
    have ⟨hle, hAll⟩ := all_of_reaches_olg handoff hr
    unfold olgScope
    rw [(CoreHelpers.natBle_true_iff center g).mpr hle]
    exact (allHandoffsBelow_true_iff handoff center (g - center)).mpr hAll

/-- Listed finite generation window `[n + K, ..., n]`, avoiding `++` / `List.append_nil`. -/
def genRange (n : Nat) : Nat → List Nat
  | 0 => [n]
  | k + 1 => (n + k + 1) :: genRange n k

theorem mem_genRange_iff (n : Nat) :
    ∀ (K x : Nat), x ∈ genRange n K ↔ n ≤ x ∧ x ≤ n + K
  | 0, x =>
    ⟨fun hm => match ListTests.mem_singleton_iff.mp hm with
       | rfl => ⟨Nat.le_refl _, Nat.le_refl _⟩,
     fun ⟨h1, h2⟩ => ListTests.mem_singleton_iff.mpr (Nat.le_antisymm h2 h1)⟩
  | k + 1, x => by
    constructor
    · intro hm
      match mem_cons_cases hm with
      | .inl heq =>
        rw [heq]
        exact ⟨Nat.le_trans (Nat.le_add_right n k) (Nat.le_succ _), Nat.le_refl _⟩
      | .inr hrest =>
        have ⟨h1, h2⟩ := (mem_genRange_iff n k x).mp hrest
        exact ⟨h1, Nat.le_succ_of_le h2⟩
    · intro ⟨h1, h2⟩
      match Nat.eq_or_lt_of_le h2 with
      | .inl heq =>
        rw [heq]
        exact .head _
      | .inr hlt =>
        exact .tail _ ((mem_genRange_iff n k x).mpr ⟨h1, Nat.le_of_succ_le_succ hlt⟩)

set_option genInjectivity false in
/-- Overlapping-generations (OLG) formation with finite per-generation lifespan `tau`:
generation `g` lives only up to horizon `tau`, yet whenever `handoff g = true`, its late-stage
reserve at `tau` depends causally on generation `g + 1`'s initial participation (`c (g + 1) = true`). -/
structure OverlapHandoffCoupling where
  tau : Nat
  tau_pos : 0 < tau
  floor : Nat
  handoff : Nat → Bool
  genOrbit : (Nat → Bool) → Nat → Nat → Nat
  handoff_late_collapse :
    ∀ (g : Nat) (c : Nat → Bool),
      handoff g = true → c (g + 1) = false → genOrbit c g tau < floor
  handoff_late_lift :
    ∀ (g : Nat) (c : Nat → Bool),
      handoff g = true → c (g + 1) = false →
      genOrbit c g tau < genOrbit (admitOne Nat.beq c (g + 1)) g tau

/-- Concrete constructive OLG handoff formation for any lifespan `tau ≥ 1`, viability floor
`floor ≥ 1`, and handoff profile `handoff : Nat → Bool`. -/
def olgChainCoupling (tau floor : Nat) (hTau : 0 < tau) (hFloor : 0 < floor)
    (handoff : Nat → Bool) : OverlapHandoffCoupling where
  tau := tau
  tau_pos := hTau
  floor := floor
  handoff := handoff
  genOrbit c g t :=
    match Nat.blt t tau with
    | true => floor
    | false =>
      match handoff g with
      | false => floor
      | true => cond (c (g + 1)) floor 0
  handoff_late_collapse g c hAct hOff := by
    have hBlt : Nat.blt tau tau = false :=
      (CoreHelpers.natBlt_false_iff (a := tau) (b := tau)).mpr (Nat.le_refl tau)
    show (match Nat.blt tau tau with
      | true => floor
      | false => match handoff g with | false => floor | true => cond (c (g + 1)) floor 0) < floor
    rw [hBlt, hAct, hOff]
    exact hFloor
  handoff_late_lift g c hAct hOff := by
    have hBlt : Nat.blt tau tau = false :=
      (CoreHelpers.natBlt_false_iff (a := tau) (b := tau)).mpr (Nat.le_refl tau)
    have hAdm : admitOne Nat.beq c (g + 1) (g + 1) = true := by
      unfold admitOne
      rw [beq_self (g + 1)]
      rfl
    show (match Nat.blt tau tau with
        | true => floor
        | false => match handoff g with | false => floor | true => cond (c (g + 1)) floor 0) <
      (match Nat.blt tau tau with
        | true => floor
        | false =>
          match handoff g with
          | false => floor
          | true => cond (admitOne Nat.beq c (g + 1) (g + 1)) floor 0)
    rw [hBlt, hAct, hOff, hAdm]
    exact hFloor

/-- Late-stage viability of generation `g` at its finite horizon `C.tau` requires generation
`g + 1`'s initial participation whenever `C.handoff g = true`. -/
theorem olg_late_viability_depends_on_successor (C : OverlapHandoffCoupling)
    (g : Nat) (c : Nat → Bool) (hAct : C.handoff g = true) (hOff : c (g + 1) = false) :
    C.genOrbit c g C.tau < C.floor ∧
      C.genOrbit c g C.tau < C.genOrbit (admitOne Nat.beq c (g + 1)) g C.tau :=
  ⟨C.handoff_late_collapse g c hAct hOff, C.handoff_late_lift g c hAct hOff⟩

/-- OLG window renewal: counts every generation in `genRange center windowLen` that lies in
`olgScope handoff center`. -/
def olgRenew (handoff : Nat → Bool) (center windowLen : Nat) (c : Nat → Bool) : Nat :=
  Weighting.weighed (genRange center windowLen)
    (fun g => cond (olgScope handoff center g) 1 0) c

/-- Finite-reserve OLG formation (`floor = 2`, `initRes = 4`, `draw = 2`) over `genRange center windowLen`. -/
def olgFormation (C : OverlapHandoffCoupling) (center windowLen : Nat) : ReserveFormation Nat where
  items := genRange center windowLen
  eqX := Nat.beq
  eqX_true := fun _ _ => CoreHelpers.natBeq_true_iff
  floor := 2
  initRes := 4
  step := flooredReserveStep 2 (olgRenew C.handoff center windowLen) (fun _ => 2)

theorem olgFormation_orbit_one (C : OverlapHandoffCoupling) (center windowLen : Nat)
    (c : Nat → Bool) :
    (olgFormation C center windowLen).orbit c 1 =
      2 + olgRenew C.handoff center windowLen c :=
  fourAddSubTwo (olgRenew C.handoff center windowLen c)

/-- Every `olgFormation C center windowLen` satisfies `ReciprocallyCoupledWithin` for
`(olgSupportRel C.handoff)` at focal generation `center` and horizon `H = 1`. -/
theorem olgFormation_reciprocally_coupled (C : OverlapHandoffCoupling)
    (center windowLen : Nat) :
    (olgFormation C center windowLen).ReciprocallyCoupledWithin
      (olgSupportRel C.handoff) center 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have hEq : olgRenew C.handoff center windowLen c₁ = olgRenew C.handoff center windowLen c₂ :=
      total_congr_on fun g hg => by rw [hAgree g hg]
    dsimp only
    rw [olgFormation_orbit_one, olgFormation_orbit_one, hEq]
  · intro c x _ _
    have hInc : Weighting.IncludesOn (genRange center windowLen) (admitOne Nat.beq c x) c := by
      intro y _ hy
      unfold admitOne
      rw [hy]
      cases Nat.beq y x <;> rfl
    have hLe := Weighting.weighed_le_of_includes
      (items := genRange center windowLen)
      (fun g => cond (olgScope C.handoff center g) 1 0) hInc
    dsimp only
    rw [olgFormation_orbit_one, olgFormation_orbit_one]
    change 2 + olgRenew C.handoff center windowLen c ≤
      2 + olgRenew C.handoff center windowLen (admitOne Nat.beq c x)
    exact Nat.add_le_add_left hLe 2
  · intro c x hxMem hReach hcx
    have hScope : olgScope C.handoff center x = true :=
      (olgScope_iff_reaches C.handoff center x).mpr hReach
    have hInc : ∀ y, y ∈ genRange center windowLen →
        cond (c y) (cond (olgScope C.handoff center y) 1 0) 0 ≤
          cond (admitOne Nat.beq c x y) (cond (olgScope C.handoff center y) 1 0) 0 := by
      intro y _
      exact Weighting.term_le fun hy => by
        unfold admitOne
        rw [hy]
        cases Nat.beq y x <;> rfl
    have hPos : 0 < cond (olgScope C.handoff center x) 1 0 := by
      rw [hScope]
      exact Nat.succ_pos 0
    have hAdm : admitOne Nat.beq c x x = true := by
      unfold admitOne
      rw [beq_self x]
      rfl
    have hLt : olgRenew C.handoff center windowLen c <
        olgRenew C.handoff center windowLen (admitOne Nat.beq c x) :=
      Weighting.total_lt hInc ⟨x, hxMem, Weighting.term_lt hPos hAdm hcx⟩
    dsimp only
    rw [olgFormation_orbit_one, olgFormation_orbit_one]
    change 2 + olgRenew C.handoff center windowLen c <
      2 + olgRenew C.handoff center windowLen (admitOne Nat.beq c x)
    exact Nat.add_lt_add_left hLt 2
  · intro c x _ hNotReach _
    have hScopeFalse : olgScope C.handoff center x = false :=
      match hs : olgScope C.handoff center x with
      | false => rfl
      | true => absurd ((olgScope_iff_reaches C.handoff center x).mp hs) hNotReach
    have hInc : Weighting.IncludesOn (genRange center windowLen) (admitOne Nat.beq c x) c := by
      intro y _ hy
      unfold admitOne
      rw [hy]
      cases Nat.beq y x <;> rfl
    have hEq : olgRenew C.handoff center windowLen (admitOne Nat.beq c x) =
        olgRenew C.handoff center windowLen c := by
      refine Weighting.weighed_eq_of_unweighted hInc fun y _ hay hby => ?_
      unfold admitOne at hay
      cases hbyx : Nat.beq y x with
      | false =>
        rw [hbyx, hby] at hay
        exact Bool.noConfusion hay
      | true =>
        have hyx : y = x := CoreHelpers.natBeq_true_iff.mp hbyx
        rw [hyx, hScopeFalse]
        rfl
    rw [olgFormation_orbit_one, olgFormation_orbit_one]
    change 2 + olgRenew C.handoff center windowLen (admitOne Nat.beq c x) =
      2 + olgRenew C.handoff center windowLen c
    rw [hEq]

/-- Whenever `1 ≤ W` and generation `n`'s handoff is active, `olgRenew` on `olgScope` reaches
at least `2`, sustaining eternal reserve viability (`draw = 2`). -/
theorem olgRenew_ge_two_of_active (handoff : Nat → Bool) (n : Nat)
    (hAct : handoff n = true) :
    ∀ W : Nat, 1 ≤ W → 2 ≤ olgRenew handoff n W (olgScope handoff n)
  | 0, hLe => absurd hLe (Nat.not_succ_le_zero 0)
  | 1, _ => by
    have h0 : olgScope handoff n n = true :=
      (olgScope_iff_reaches handoff n n).mpr (EvaluativeIndependence.ReachesAlong.refl n)
    have h1 : olgScope handoff n (n + 1) = true :=
      (olgScope_iff_reaches handoff n (n + 1)).mpr
        (EvaluativeIndependence.ReachesAlong.step
          (EvaluativeIndependence.ReachesAlong.refl (n + 1)) ⟨rfl, hAct⟩)
    show 2 ≤ cond (olgScope handoff n (n + 1)) (cond (olgScope handoff n (n + 1)) 1 0) 0 +
        (cond (olgScope handoff n n) (cond (olgScope handoff n n) 1 0) 0 + 0)
    rw [h0, h1]
    exact Nat.le_refl 2
  | w' + 2, _ => by
    have ih := olgRenew_ge_two_of_active handoff n hAct (w' + 1) (Nat.succ_pos w')
    show 2 ≤ cond (olgScope handoff n (n + w' + 2))
        (cond (olgScope handoff n (n + w' + 2)) 1 0) 0 +
        olgRenew handoff n (w' + 1) (olgScope handoff n)
    exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- **Deliverable 1 (`olg_transitive_scope_lifts_past_own_end`, `0` axioms):**
In any overlapping-generations formation `C : OverlapHandoffCoupling` where unbroken overlap handoffs
continue from generation `n` onward (`∀ g, n ≤ g → C.handoff g = true`):
1. By structural `Nat` induction over `ReachesAlong`, EVERY future generation `n + k` (`∀ k : Nat`)
   enters generation `n`'s endogenous reciprocal closure;
2. For any finite window `W` and any `ReserveFormation Nat` over `genRange n W` satisfying
   `ReciprocallyCoupledWithin (olgSupportRel C.handoff) n H`, every future generation `n + k`
   (`k ≤ W`) enters `EndoRelevantAt H` and lifts `Weighting.IncreasingInOwn` past generation `n`'s
   finite lifespan `C.tau` without any added ethical axiom;
3. On `olgFormation C n W` (`1 ≤ W`), keeping `olgScope C.handoff n` stays eternally
   `CourseViable` while every generation `n + k` past `C.tau` (`C.tau ≤ k ≤ W`) enters
   `EndoRelevantAt 1`. -/
theorem olg_transitive_scope_lifts_past_own_end
    (C : OverlapHandoffCoupling) (n : Nat)
    (hChain : ∀ g : Nat, n ≤ g → C.handoff g = true) :
    (∀ k : Nat,
      EvaluativeIndependence.ReachesAlong (olgSupportRel C.handoff) (n + k) n) ∧
    (∀ (W H : Nat) (F : ReserveFormation Nat),
      F.items = genRange n W →
      F.ReciprocallyCoupledWithin (olgSupportRel C.handoff) n H →
      (∀ k : Nat, k ≤ W → F.EndoRelevantAt H (n + k)) ∧
      Weighting.IncreasingInOwn F.items (olgScope C.handoff n)
        (RevealedPref (horizonViabilityPolicy F H))) ∧
    (∀ W : Nat, 1 ≤ W →
      (olgFormation C n W).CourseViable (olgScope C.handoff n) ∧
      (∀ k : Nat, C.tau ≤ k → k ≤ W →
        (olgFormation C n W).EndoRelevantAt 1 (n + k))) := by
  have hReachAll : ∀ k : Nat,
      EvaluativeIndependence.ReachesAlong (olgSupportRel C.handoff) (n + k) n := by
    intro k
    exact reaches_olg_of_all C.handoff n k fun j _ => hChain (n + j) (Nat.le_add_right n j)
  refine ⟨hReachAll, ?_, ?_⟩
  · intro W H F hItems hRecip
    have hInd : ∀ x, x ∈ F.items →
        (olgScope C.handoff n x = true ↔
          EvaluativeIndependence.ReachesAlong (olgSupportRel C.handoff) x n) :=
      fun x _ => olgScope_iff_reaches C.handoff n x
    have hMatch := endogenous_scope_matches_reciprocal_closure F (olgSupportRel C.handoff) n H hRecip
    have hPol := endogenous_viability_policy_induces_increasingInOwn
      F (olgSupportRel C.handoff) n H (olgScope C.handoff n) hInd hRecip
    refine ⟨fun k hk => ?_, hPol.2.2.2.2.1⟩
    have hkMem : n + k ∈ F.items :=
      hItems.symm ▸ (mem_genRange_iff n W (n + k)).mpr
        ⟨Nat.le_add_right n k, Nat.add_le_add_left hk n⟩
    exact hMatch.1 (n + k) hkMem (hReachAll k)
  · intro W hW
    have hViab : (olgFormation C n W).CourseViable (olgScope C.handoff n) :=
      (floored_sustainable_viable 2 (olgRenew C.handoff n W) (fun _ => 2)
        (olgFormation C n W) (fun _ _ => rfl) rfl
        (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3))
        (olgRenew_ge_two_of_active C.handoff n (hChain n (Nat.le_refl n)) W hW)).2
    have hRecip := olgFormation_reciprocally_coupled C n W
    have hMatch := endogenous_scope_matches_reciprocal_closure
      (olgFormation C n W) (olgSupportRel C.handoff) n 1 hRecip
    refine ⟨hViab, fun k _ hkW => ?_⟩
    have hkMem : n + k ∈ (olgFormation C n W).items :=
      (mem_genRange_iff n W (n + k)).mpr ⟨Nat.le_add_right n k, Nat.add_le_add_left hkW n⟩
    exact hMatch.1 (n + k) hkMem (hReachAll k)

/-! ## Section 2: Terminal-Generation Cutoff Wall -/

/-- Whenever generation `N` is terminal (`handoff N = false`), no generation `m > N` can reach
any earlier generation `center ≤ N` along `olgSupportRel handoff`. -/
theorem no_reach_past_terminal (handoff : Nat → Bool) {N center m : Nat}
    (hCut : handoff N = false) (hCenter : center ≤ N) (hPast : N < m) :
    ¬ EvaluativeIndependence.ReachesAlong (olgSupportRel handoff) m center := by
  intro hr
  have ⟨_, hAll⟩ := all_of_reaches_olg handoff hr
  have hjLt : N - center < m - center := subLtSubRightOfLe hCenter hPast
  have hTrue : handoff (center + (N - center)) = true := hAll (N - center) hjLt
  rw [Becoming.add_sub_of_le hCenter, hCut] at hTrue
  exact Bool.noConfusion hTrue

theorem olgScope_false_past_terminal (handoff : Nat → Bool) {N center m : Nat}
    (hCut : handoff N = false) (hCenter : center ≤ N) (hPast : N < m) :
    olgScope handoff center m = false :=
  match hs : olgScope handoff center m with
  | false => rfl
  | true =>
    absurd ((olgScope_iff_reaches handoff center m).mp hs)
      (no_reach_past_terminal handoff hCut hCenter hPast)

/-- Any generation `m` outside `olgScope C.handoff center` has strictly zero causal return at all
reserve horizons (`ZeroReturnAtAllHorizons`) in `olgFormation C center windowLen`. -/
theorem olgFormation_zero_return_outside (C : OverlapHandoffCoupling) (center windowLen m : Nat)
    (hOut : olgScope C.handoff center m = false) :
    ZeroReturnAtAllHorizons (olgFormation C center windowLen) m := by
  intro c t
  have hInc : Weighting.IncludesOn (genRange center windowLen) (admitOne Nat.beq c m) c := by
    intro y _ hy
    unfold admitOne
    rw [hy]
    cases Nat.beq y m <;> rfl
  have hRenew : olgRenew C.handoff center windowLen (admitOne Nat.beq c m) =
      olgRenew C.handoff center windowLen c := by
    refine Weighting.weighed_eq_of_unweighted hInc fun y _ hay hby => ?_
    unfold admitOne at hay
    cases hbym : Nat.beq y m with
    | false =>
      rw [hbym, hby] at hay
      exact Bool.noConfusion hay
    | true =>
      have hym : y = m := CoreHelpers.natBeq_true_iff.mp hbym
      rw [hym, hOut]
      rfl
  induction t with
  | zero => rfl
  | succ k ih =>
    change (olgFormation C center windowLen).orbit (admitOne Nat.beq c m) k =
      (olgFormation C center windowLen).orbit c k at ih
    show (olgFormation C center windowLen).step (admitOne Nat.beq c m)
        ((olgFormation C center windowLen).orbit (admitOne Nat.beq c m) k) =
      (olgFormation C center windowLen).step c ((olgFormation C center windowLen).orbit c k)
    rw [ih]
    show flooredReserveStep 2 (olgRenew C.handoff center windowLen) (fun _ => 2)
        (admitOne Nat.beq c m) ((olgFormation C center windowLen).orbit c k) =
      flooredReserveStep 2 (olgRenew C.handoff center windowLen) (fun _ => 2)
        c ((olgFormation C center windowLen).orbit c k)
    unfold flooredReserveStep
    rw [hRenew]

/-- **Deliverable 2 (`terminal_generation_cutoff_wall`, `0` axioms):**
At any terminal generation `N` (`C.handoff N = false`, severed handoff / zero overlap dependency on
`N + 1`), for every `center ≤ N` and every post-terminal generation `m > N`:
1. Reciprocal reach from `center` truncates at `N` (`¬ ReachesAlong (olgSupportRel C.handoff) m center`);
2. Post-terminal `m` satisfies `ZeroReturnAtAllHorizons (olgFormation C center windowLen) m`;
3. By `WideningAndFirewall.one_way_bearer_never_in_endogenous_scope`, at every horizon `H`, `m`
   never enters `EndoRelevantAt H`, `CourseViable` is identical with or without `m`, and
   `horizonViabilityPolicy` never ranks admitting `m` above or below omitting `m`. -/
theorem terminal_generation_cutoff_wall (C : OverlapHandoffCoupling)
    {N center : Nat} (windowLen : Nat)
    (hCut : C.handoff N = false) (hCenter : center ≤ N) :
    ∀ m : Nat, N < m →
      ¬ EvaluativeIndependence.ReachesAlong (olgSupportRel C.handoff) m center ∧
      ZeroReturnAtAllHorizons (olgFormation C center windowLen) m ∧
      ((∀ H : Nat, ¬ (olgFormation C center windowLen).EndoRelevantAt H m) ∧
       (∀ c : Nat → Bool,
         (olgFormation C center windowLen).CourseViable (admitOne Nat.beq c m) ↔
           (olgFormation C center windowLen).CourseViable c) ∧
       (∀ H : Nat, ∀ c : Nat → Bool,
         ¬ RevealedPref (horizonViabilityPolicy (olgFormation C center windowLen) H)
             c (admitOne Nat.beq c m) ∧
         ¬ RevealedPref (horizonViabilityPolicy (olgFormation C center windowLen) H)
             (admitOne Nat.beq c m) c)) := by
  intro m hPast
  have hNotReach := no_reach_past_terminal C.handoff hCut hCenter hPast
  have hOut := olgScope_false_past_terminal C.handoff hCut hCenter hPast
  have hZero := olgFormation_zero_return_outside C center windowLen m hOut
  have hWall := one_way_bearer_never_in_endogenous_scope (olgFormation C center windowLen) hZero
  exact ⟨hNotReach, hZero, hWall⟩

/-! ## Section 3: `07 §4.7` Crux (`CruxAllEffectsCount` ↔ `StepOfInvariance` & Two-Sided `独 ⊭`) -/

/-- `07 §4.7` Crux claim (`CruxAllEffectsCount`): from standpoint `p`, ALL effects/formations
`g : F` at every step `t : Nat` count as one's own / significant (`∀ t g, sig p t g`). Across all
standpoints `p`, this is `Becoming.Unrestricted sig`. -/
def CruxAllEffectsCount {Pos F : Type} (sig : Pos → Nat → F → Prop) (p : Pos) : Prop :=
  ∀ t g, sig p t g

/-- The open offered step of invariance (`StepOfInvariance` via `Becoming.Boundaries`):
holding the self's presupposition along relation `rel` from `center p` at one admissible boundary
carries it to every admissible boundary `Boundary rel (center p)`. -/
def StepOfInvariance {Pos F : Type} (rel : F → F → Prop) (center : Pos → F)
    (sig : Pos → Nat → F → Prop) (p : Pos) : Prop :=
  BoundaryInvariant (Boundary rel (center p)) (SignificantWithin sig p)

/-- At any standpoint `p` holding own-closure `SubTrue (Boundary rel (center p))`,
`CruxAllEffectsCount` is logically equivalent to `StepOfInvariance`. -/
theorem crux_iff_stepOfInvariance_at_standpoint {Pos F : Type}
    (rel : F → F → Prop) (center : Pos → F) (sig : Pos → Nat → F → Prop) (p : Pos)
    (hPresup : SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) :
    CruxAllEffectsCount sig p ↔ StepOfInvariance rel center sig p :=
  (boundaryInvariant_iff_all (Boundary.whole (center p)) hPresup).symm

/-- Logical biconditional over general and OLG formations:
1. Across all standpoints `p`, `Unrestricted sig` (i.e., `∀ p, CruxAllEffectsCount sig p`) holds
   iff every standpoint satisfies own-closure `SubTrue` AND `StepOfInvariance`;
2. Under own-closure `SubTrue` along `olgDependRel handoff`, `CruxAllEffectsCount` holds at `p`
   iff `StepOfInvariance` holds at `p`, and across all standpoints iff `StandpointInvariant sig`
   whenever centers cover;
3. For a terminal-cutoff OLG formation (`handoff N = false`, `center () ≤ N`), own-closure
   significance `fun () _ g => WithinClosure (olgDependRel handoff) (center ()) g` satisfies
   `SubTrue` yet fails BOTH `CruxAllEffectsCount` and `StepOfInvariance` at post-terminal `N + 1`. -/
theorem olg_crux_biconditional {Pos F : Type}
    (rel : F → F → Prop) (center : Pos → F) (sig : Pos → Nat → F → Prop) :
    (Unrestricted sig ↔
      ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p) ∧
        StepOfInvariance rel center sig p) ∧
    ((∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
      (∀ p, CruxAllEffectsCount sig p ↔ StepOfInvariance rel center sig p) ∧
      ((∀ g, ∃ q, WithinClosure rel (center q) g) →
        ((∀ p, CruxAllEffectsCount sig p) ↔ StandpointInvariant sig))) := by
  refine ⟨unrestricted_iff_presupposed_along rel center, fun hPresup => ⟨?_, ?_⟩⟩
  · intro p
    exact crux_iff_stepOfInvariance_at_standpoint rel center sig p (hPresup p)
  · intro hCover
    have hStep := boundaryInvariant_iff_standpointInvariant hCover hPresup
    constructor
    · intro hAll
      exact hStep.mp fun p => (crux_iff_stepOfInvariance_at_standpoint rel center sig p (hPresup p)).mp (hAll p)
    · intro hStd p
      exact (crux_iff_stepOfInvariance_at_standpoint rel center sig p (hPresup p)).mpr (hStep.mpr hStd p)

/-- Converse causal-dependence relation for `Becoming.Clearing`: `g` depends on `g'` when
`clearingRefluxRel g' g`. -/
def clearingDependRel (g g' : Clearing.Formation) : Prop :=
  clearingRefluxRel g' g

/-- Logical biconditional instantiated on `Becoming.Clearing` (from `.clearer`) and terminal OLG
(`olgDependRel handoff`): in both cases, own-closure `SubTrue` leaves `CruxAllEffectsCount`
logically equivalent to `StepOfInvariance`, and bounded own-closure significance satisfies
`SubTrue` while failing both `CruxAllEffectsCount` and `StepOfInvariance` on the one-way /
post-terminal bearer. -/
theorem clearing_and_olg_crux_biconditional
    (handoff : Nat → Bool) {N center : Nat}
    (hCut : handoff N = false) (hCenter : center ≤ N) :
    (∀ sig : Unit → Nat → Clearing.Formation → Prop,
      SubTrue (Boundary clearingDependRel .clearer) (SignificantWithin sig ()) →
      (CruxAllEffectsCount sig () ↔ StepOfInvariance clearingDependRel (fun () => .clearer) sig ())) ∧
    (∀ sig : Unit → Nat → Nat → Prop,
      SubTrue (Boundary (olgDependRel handoff) center) (SignificantWithin sig ()) →
      (CruxAllEffectsCount sig () ↔ StepOfInvariance (olgDependRel handoff) (fun () => center) sig ())) ∧
    (let sigOlg : Unit → Nat → Nat → Prop := fun () _ g => WithinClosure (olgDependRel handoff) center g
     SubTrue (Boundary (olgDependRel handoff) center) (SignificantWithin sigOlg ()) ∧
     ¬ CruxAllEffectsCount sigOlg () ∧
     ¬ StepOfInvariance (olgDependRel handoff) (fun () => center) sigOlg ()) := by
  refine ⟨fun sig hSub => crux_iff_stepOfInvariance_at_standpoint clearingDependRel (fun () => .clearer) sig () hSub,
    fun sig hSub => crux_iff_stepOfInvariance_at_standpoint (olgDependRel handoff) (fun () => center) sig () hSub,
    ?_⟩
  let sigOlg : Unit → Nat → Nat → Prop := fun () _ g => WithinClosure (olgDependRel handoff) center g
  have hSubOlg : SubTrue (Boundary (olgDependRel handoff) center) (SignificantWithin sigOlg ()) :=
    subTrue_significantWithin_iff.mpr fun _ _ hw => hw
  have hOut : ¬ sigOlg () 0 (N + 1) := by
    intro hw
    have hr : EvaluativeIndependence.ReachesAlong (olgSupportRel handoff) (N + 1) center :=
      reachesAlong_converse_iff_withinClosure.mpr hw
    exact no_reach_past_terminal handoff hCut hCenter (Nat.lt_succ_self N) hr
  have hNotCrux : ¬ CruxAllEffectsCount sigOlg () := fun hAll => hOut (hAll 0 (N + 1))
  have hNotStep : ¬ StepOfInvariance (olgDependRel handoff) (fun () => center) sigOlg () :=
    fun hStep => hNotCrux
      ((crux_iff_stepOfInvariance_at_standpoint (olgDependRel handoff) (fun () => center) sigOlg () hSubOlg).mpr hStep)
  exact ⟨hSubOlg, hNotCrux, hNotStep⟩

/-! ### Concrete Surviving OLG Witness Pair & Two-Sided Dynamical Independence (`独 ⊭`) -/

/-- Terminal-cutoff handoff profile at `N = 1`: generation `0` couples to `1`, while generation `1`
is terminal (`handoff 1 = false`), leaving generation `2` strictly post-terminal. -/
def olgCutoff1 (g : Nat) : Bool :=
  Nat.blt g 1

def olgTerminalCoupling : OverlapHandoffCoupling :=
  olgChainCoupling 2 2 (Nat.succ_pos 1) (Nat.succ_pos 1) olgCutoff1

/-- Terminal-cutoff OLG formation over `[2, 1, 0]` (`floor = 2, initRes = 4, draw = 2`). -/
def olgTerminalFormation : ReserveFormation Nat :=
  olgFormation olgTerminalCoupling 0 2

/-- Closed-scope course keeping only generations `{0, 1}` in `0`'s reciprocal closure. -/
def olgClosedCourse : Nat → Bool :=
  olgScope olgCutoff1 0

/-- Post-terminal-inclusive course admitting `{0, 1, 2}` (adding post-terminal generation `2`). -/
def olgPostTerminalCourse : Nat → Bool :=
  admitOne Nat.beq olgClosedCourse 2

def olgDropPosW (g : Nat) : Nat :=
  cond (Nat.beq g 0 || Nat.beq g 1) 2 0

def olgDropNegW (g : Nat) : Nat :=
  cond (Nat.beq g 2) 1 0

def olgCareW (g : Nat) : Nat :=
  cond (Nat.beq g 0 || Nat.beq g 1) 2 (cond (Nat.beq g 2) 1 0)

/-- Surviving OLG policy A (`olgDropPostTerminal`): respects `Weighting.IncreasingInOwn` on the
reciprocal closure `{0, 1}` while penalizing post-terminal generation `2` (`-1`). -/
def olgDropPostTerminal : ChoicePolicy (Nat → Bool) :=
  netScorePolicy (Weighting.weighed (genRange 0 2) olgDropPosW)
    (Weighting.weighed (genRange 0 2) olgDropNegW)

/-- Surviving OLG policy B (`olgCountPostTerminal`): respects the exact same `Weighting.IncreasingInOwn`
on `{0, 1}` AND counts post-terminal generation `2` (`+1`). -/
def olgCountPostTerminal : ChoicePolicy (Nat → Bool) :=
  scorePolicy (Weighting.weighed (genRange 0 2) olgCareW)

theorem olgDropPostTerminal_increasingInOwn :
    Weighting.IncreasingInOwn (genRange 0 2) olgClosedCourse (RevealedPref olgDropPostTerminal) := by
  intro a b hWid ⟨x, hxMem, hxOwn, hax, hbx⟩
  apply (netScorePolicy_revealedPref_iff _ _ b a).mpr
  apply (Weighting.ranksNet_iff_beyond (genRange 0 2) olgDropPosW olgDropNegW a b).mpr
  rw [Weighting.weighed_beyond_of_includes olgDropPosW hWid.1,
    Weighting.weighed_beyond_of_includes olgDropNegW hWid.1, Nat.zero_add, Nat.add_zero]
  match mem_cons_cases hxMem with
  | .inl hx2 =>
    rw [hx2] at hxOwn
    exact Bool.noConfusion hxOwn
  | .inr hxRest =>
    match mem_cons_cases hxRest with
    | .inl hx1 =>
      subst hx1
      show cond (a 2 && !b 2) 1 0 + (cond (a 1 && !b 1) 0 0 + (cond (a 0 && !b 0) 0 0 + 0)) <
        cond (a 2 && !b 2) 0 0 + (cond (a 1 && !b 1) 2 0 + (cond (a 0 && !b 0) 2 0 + 0))
      rw [hax, hbx]
      cases (a 2 && !b 2) <;> cases (a 0 && !b 0) <;> (try dsimp only) <;>
        (first | exact Nat.zero_lt_succ _ | exact Nat.succ_lt_succ (Nat.zero_lt_succ _))
    | .inr hxRest2 =>
      match mem_cons_cases hxRest2 with
      | .inl hx0 =>
        subst hx0
        show cond (a 2 && !b 2) 1 0 + (cond (a 1 && !b 1) 0 0 + (cond (a 0 && !b 0) 0 0 + 0)) <
          cond (a 2 && !b 2) 0 0 + (cond (a 1 && !b 1) 2 0 + (cond (a 0 && !b 0) 2 0 + 0))
        rw [hax, hbx]
        cases (a 2 && !b 2) <;> cases (a 1 && !b 1) <;> (try dsimp only) <;>
          (first | exact Nat.zero_lt_succ _ | exact Nat.succ_lt_succ (Nat.zero_lt_succ _))
      | .inr hNil => nomatch hNil

theorem olgCountPostTerminal_increasingInOwn :
    Weighting.IncreasingInOwn (genRange 0 2) olgClosedCourse (RevealedPref olgCountPostTerminal) := by
  intro a b hWid _
  apply (scorePolicy_revealedPref_iff _ b a).mpr
  have hPos : Weighting.Positive (genRange 0 2) olgCareW := by
    intro x hxMem
    match mem_cons_cases hxMem with
    | .inl hx2 => rw [hx2]; exact Nat.succ_pos 0
    | .inr hxRest =>
      match mem_cons_cases hxRest with
      | .inl hx1 => rw [hx1]; exact Nat.succ_pos 1
      | .inr hxRest2 =>
        match mem_cons_cases hxRest2 with
        | .inl hx0 => rw [hx0]; exact Nat.succ_pos 1
        | .inr hNil => nomatch hNil
  exact Weighting.weighed_lt_of_widens hPos hWid

/-- **Two Dynamically Identical Surviving OLG Models Holding Opposite Post-Terminal Stances:**
Inside the exact same `olgTerminalFormation`:
1. `olgClosedCourse` (dropping post-terminal `2`) and `olgPostTerminalCourse` (keeping `2`) have
   identical reserve orbits at every step `t : Nat`, BOTH stay eternally `CourseViable`, and `2`
   never enters `EndoRelevantAt H` at any horizon `H`;
2. Both `olgDropPostTerminal` and `olgCountPostTerminal` are `MenuValid`, `ContractConsistent`,
   `StrictOrder`, and satisfy `Weighting.IncreasingInOwn` on `olgClosedCourse`;
3. Yet `olgDropPostTerminal` strictly prefers dropping post-terminal `2` while
   `olgCountPostTerminal` strictly prefers counting post-terminal `2`. -/
theorem olg_dynamically_identical_survivors_opposite_post_terminal_stance :
    ((∀ t : Nat, olgTerminalFormation.orbit olgPostTerminalCourse t =
        olgTerminalFormation.orbit olgClosedCourse t) ∧
      olgTerminalFormation.CourseViable olgClosedCourse ∧
      olgTerminalFormation.CourseViable olgPostTerminalCourse ∧
      ∀ H : Nat, ¬ olgTerminalFormation.EndoRelevantAt H 2) ∧
    (MenuValid olgDropPostTerminal ∧ ContractConsistent olgDropPostTerminal ∧
      EvaluativeIndependence.StrictOrder (RevealedPref olgDropPostTerminal) ∧
      Weighting.IncreasingInOwn (genRange 0 2) olgClosedCourse (RevealedPref olgDropPostTerminal) ∧
      RevealedPref olgDropPostTerminal olgPostTerminalCourse olgClosedCourse ∧
      ¬ RevealedPref olgDropPostTerminal olgClosedCourse olgPostTerminalCourse) ∧
    (MenuValid olgCountPostTerminal ∧ ContractConsistent olgCountPostTerminal ∧
      EvaluativeIndependence.StrictOrder (RevealedPref olgCountPostTerminal) ∧
      Weighting.IncreasingInOwn (genRange 0 2) olgClosedCourse (RevealedPref olgCountPostTerminal) ∧
      RevealedPref olgCountPostTerminal olgClosedCourse olgPostTerminalCourse ∧
      ¬ RevealedPref olgCountPostTerminal olgPostTerminalCourse olgClosedCourse) := by
  have hOut2 : olgScope olgCutoff1 0 2 = false := rfl
  have hZero2 : ZeroReturnAtAllHorizons olgTerminalFormation 2 :=
    olgFormation_zero_return_outside olgTerminalCoupling 0 2 2 hOut2
  have hOrbEq : ∀ t : Nat, olgTerminalFormation.orbit olgPostTerminalCourse t =
      olgTerminalFormation.orbit olgClosedCourse t :=
    fun t => hZero2 olgClosedCourse t
  have hViabClosed : olgTerminalFormation.CourseViable olgClosedCourse :=
    (floored_sustainable_viable 2 (olgRenew olgCutoff1 0 2) (fun _ => 2)
      olgTerminalFormation (fun _ _ => rfl) rfl
      (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3))
      (show 2 ≤ olgRenew olgCutoff1 0 2 olgClosedCourse from Nat.le_refl 2)).2
  have hViabPost : olgTerminalFormation.CourseViable olgPostTerminalCourse :=
    (olgTerminalFormation.courseViable_iff_all_orbit olgPostTerminalCourse).mpr fun t =>
      (hOrbEq t).symm ▸ (olgTerminalFormation.courseViable_iff_all_orbit olgClosedCourse).mp hViabClosed t
  have hNever2 := (one_way_bearer_never_in_endogenous_scope olgTerminalFormation hZero2).1
  have hDrop : RevealedPref olgDropPostTerminal olgPostTerminalCourse olgClosedCourse :=
    (netScorePolicy_revealedPref_iff _ _ olgPostTerminalCourse olgClosedCourse).mpr
      (Nat.lt_succ_self 4)
  have hCare : RevealedPref olgCountPostTerminal olgClosedCourse olgPostTerminalCourse :=
    (scorePolicy_revealedPref_iff _ olgClosedCourse olgPostTerminalCourse).mpr
      (Nat.lt_succ_self 4)
  refine ⟨⟨hOrbEq, hViabClosed, hViabPost, hNever2⟩,
    ⟨netScorePolicy_menuValid _ _, netScorePolicy_contractConsistent _ _,
      netScorePolicy_strictOrder _ _, olgDropPostTerminal_increasingInOwn,
      hDrop, revealedPref_asymm olgDropPostTerminal hDrop⟩,
    ⟨scorePolicy_menuValid _, scorePolicy_contractConsistent _,
      scorePolicy_strictOrder _, olgCountPostTerminal_increasingInOwn,
      hCare, revealedPref_asymm olgCountPostTerminal hCare⟩⟩

/-- **Two-Sided Dynamical Independence (`olg_crux_two_sided_independence`, `0` axioms):**
For ANY satisfiable dynamical law `dynLaw : D → Prop` (`hDyn : dynLaw d`):
1. `EvaluativeIndependence.Independent` holds for both significance assignments (`sig`) and
   operational choice policies (`ChoicePolicy (Nat → Bool)`);
2. `dynLaw` (even with `SubTrue` on the OLG reciprocal closure / `Weighting.IncreasingInOwn`)
   NEVER entails `CruxAllEffectsCount` / `StepOfInvariance` / preferring `olgPostTerminalCourse`;
3. AND `dynLaw` (even with `SubTrue` on the OLG reciprocal closure / `Weighting.IncreasingInOwn`)
   NEVER entails `¬ CruxAllEffectsCount` / `¬ StepOfInvariance` / preferring `olgClosedCourse`. -/
theorem olg_crux_two_sided_independence
    {D : Type} (dynLaw : D → Prop) {d : D} (hDyn : dynLaw d) :
    (EvaluativeIndependence.Independent (fun d' (_ : Unit → Nat → Nat → Prop) => dynLaw d') ∧
     EvaluativeIndependence.Independent (fun d' (_ : ChoicePolicy (Nat → Bool)) => dynLaw d')) ∧
    (¬ (∀ d' (sig : Unit → Nat → Nat → Prop),
         dynLaw d' →
         SubTrue (Boundary (olgDependRel olgCutoff1) 0) (SignificantWithin sig ()) →
         CruxAllEffectsCount sig ()) ∧
     ¬ (∀ d' (P : ChoicePolicy (Nat → Bool)),
         dynLaw d' → MenuValid P → ContractConsistent P →
         EvaluativeIndependence.StrictOrder (RevealedPref P) →
         Weighting.IncreasingInOwn (genRange 0 2) olgClosedCourse (RevealedPref P) →
         RevealedPref P olgClosedCourse olgPostTerminalCourse)) ∧
    (¬ (∀ d' (sig : Unit → Nat → Nat → Prop),
         dynLaw d' →
         SubTrue (Boundary (olgDependRel olgCutoff1) 0) (SignificantWithin sig ()) →
         ¬ CruxAllEffectsCount sig ()) ∧
     ¬ (∀ d' (P : ChoicePolicy (Nat → Bool)),
         dynLaw d' → MenuValid P → ContractConsistent P →
         EvaluativeIndependence.StrictOrder (RevealedPref P) →
         Weighting.IncreasingInOwn (genRange 0 2) olgClosedCourse (RevealedPref P) →
         RevealedPref P olgPostTerminalCourse olgClosedCourse)) := by
  have hIndSig : EvaluativeIndependence.Independent
      (fun d' (_ : Unit → Nat → Nat → Prop) => dynLaw d') :=
    EvaluativeIndependence.independent_of_dynamics dynLaw
  have hIndPol : EvaluativeIndependence.Independent
      (fun d' (_ : ChoicePolicy (Nat → Bool)) => dynLaw d') :=
    EvaluativeIndependence.independent_of_dynamics dynLaw
  have hTwin := olg_dynamically_identical_survivors_opposite_post_terminal_stance
  let sigClosed : Unit → Nat → Nat → Prop :=
    fun () _ g => WithinClosure (olgDependRel olgCutoff1) 0 g
  let sigAll : Unit → Nat → Nat → Prop :=
    fun () _ _ => True
  have hClosedSub : SubTrue (Boundary (olgDependRel olgCutoff1) 0) (SignificantWithin sigClosed ()) :=
    subTrue_significantWithin_iff.mpr fun _ _ hw => hw
  have hClosedFail : ¬ (SubTrue (Boundary (olgDependRel olgCutoff1) 0)
      (SignificantWithin sigClosed ()) → CruxAllEffectsCount sigClosed ()) := by
    intro imp
    have hw : WithinClosure (olgDependRel olgCutoff1) 0 2 := imp hClosedSub 0 2
    exact no_reach_past_terminal olgCutoff1 rfl (Nat.zero_le 1) (Nat.lt_succ_self 1)
      (reachesAlong_converse_iff_withinClosure.mpr hw)
  have hAllSub : SubTrue (Boundary (olgDependRel olgCutoff1) 0) (SignificantWithin sigAll ()) :=
    subTrue_significantWithin_iff.mpr fun _ _ _ => trivial
  have hAllFailNot : ¬ (SubTrue (Boundary (olgDependRel olgCutoff1) 0)
      (SignificantWithin sigAll ()) → ¬ CruxAllEffectsCount sigAll ()) :=
    fun imp => imp hAllSub fun _ _ => trivial
  have hFailCarePol : ¬ (MenuValid olgDropPostTerminal → ContractConsistent olgDropPostTerminal →
      EvaluativeIndependence.StrictOrder (RevealedPref olgDropPostTerminal) →
      Weighting.IncreasingInOwn (genRange 0 2) olgClosedCourse (RevealedPref olgDropPostTerminal) →
      RevealedPref olgDropPostTerminal olgClosedCourse olgPostTerminalCourse) :=
    fun imp => hTwin.2.1.2.2.2.2.2
      (imp hTwin.2.1.1 hTwin.2.1.2.1 hTwin.2.1.2.2.1 hTwin.2.1.2.2.2.1)
  have hFailDropPol : ¬ (MenuValid olgCountPostTerminal → ContractConsistent olgCountPostTerminal →
      EvaluativeIndependence.StrictOrder (RevealedPref olgCountPostTerminal) →
      Weighting.IncreasingInOwn (genRange 0 2) olgClosedCourse (RevealedPref olgCountPostTerminal) →
      RevealedPref olgCountPostTerminal olgPostTerminalCourse olgClosedCourse) :=
    fun imp => hTwin.2.2.2.2.2.2.2
      (imp hTwin.2.2.1 hTwin.2.2.2.1 hTwin.2.2.2.2.1 hTwin.2.2.2.2.2.1)
  refine ⟨⟨hIndSig, hIndPol⟩,
    ⟨hIndSig.cannot_entail (v := sigClosed) hDyn hClosedFail,
     hIndPol.cannot_entail (v := olgDropPostTerminal) hDyn hFailCarePol⟩,
    ⟨hIndSig.cannot_entail (v := sigAll) hDyn hAllFailNot,
     hIndPol.cannot_entail (v := olgCountPostTerminal) hDyn hFailDropPol⟩⟩

/-- **Deliverable 3 (`crux_all_effects_iff_step_of_invariance`, `0` axioms):**
Unifies both parts of `07 §4.7` Crux over OLG and `Becoming.Clearing` formations:
1. **(a) Logical Biconditional:** For any `(rel : F → F → Prop)` and `(center : Pos → F)`,
   given own-closure `SubTrue`, `CruxAllEffectsCount` is logically equivalent to
   `StepOfInvariance` (`BoundaryInvariant`), and across standpoints to `Unrestricted` /
   `StandpointInvariant` (instantiated explicitly on OLG `olgDependRel` and `Becoming.Clearing`);
2. **(b.1) Two Dynamically Identical Surviving OLG Models:** `olgDropPostTerminal` and
   `olgCountPostTerminal` preserve identical reserve trajectories, eternal `CourseViable`, and
   `Weighting.IncreasingInOwn` on `{0, 1}` while holding strictly opposite stances on
   post-terminal generation `2`;
3. **(b.2) Two-Sided Dynamical Independence (`独 ⊭`):** No satisfiable dynamics-only law
   `dynLaw : D → Prop` entails either counting or excluding post-terminal effects under
   `EvaluativeIndependence.Independent`. -/
theorem crux_all_effects_iff_step_of_invariance
    {Pos F D : Type} (rel : F → F → Prop) (center : Pos → F)
    (dynLaw : D → Prop) {d : D} (hDyn : dynLaw d) :
    ((∀ sig : Pos → Nat → F → Prop,
        Unrestricted sig ↔
          ∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p) ∧
            StepOfInvariance rel center sig p) ∧
     (∀ sig : Pos → Nat → F → Prop,
        (∀ p, SubTrue (Boundary rel (center p)) (SignificantWithin sig p)) →
        ∀ p, CruxAllEffectsCount sig p ↔ StepOfInvariance rel center sig p) ∧
     (∀ sig : Unit → Nat → Clearing.Formation → Prop,
        SubTrue (Boundary clearingDependRel .clearer) (SignificantWithin sig ()) →
        (CruxAllEffectsCount sig () ↔
          StepOfInvariance clearingDependRel (fun () => .clearer) sig ())) ∧
     (∀ sig : Unit → Nat → Nat → Prop,
        SubTrue (Boundary (olgDependRel olgCutoff1) 0) (SignificantWithin sig ()) →
        (CruxAllEffectsCount sig () ↔
          StepOfInvariance (olgDependRel olgCutoff1) (fun () => 0) sig ()))) ∧
    ((∀ t : Nat, olgTerminalFormation.orbit olgPostTerminalCourse t =
        olgTerminalFormation.orbit olgClosedCourse t) ∧
      olgTerminalFormation.CourseViable olgClosedCourse ∧
      olgTerminalFormation.CourseViable olgPostTerminalCourse ∧
      RevealedPref olgDropPostTerminal olgPostTerminalCourse olgClosedCourse ∧
      RevealedPref olgCountPostTerminal olgClosedCourse olgPostTerminalCourse) ∧
    (EvaluativeIndependence.Independent (fun d' (_ : Unit → Nat → Nat → Prop) => dynLaw d') ∧
     ¬ (∀ d' (sig : Unit → Nat → Nat → Prop),
         dynLaw d' →
         SubTrue (Boundary (olgDependRel olgCutoff1) 0) (SignificantWithin sig ()) →
         CruxAllEffectsCount sig ()) ∧
     ¬ (∀ d' (sig : Unit → Nat → Nat → Prop),
         dynLaw d' →
         SubTrue (Boundary (olgDependRel olgCutoff1) 0) (SignificantWithin sig ()) →
         ¬ CruxAllEffectsCount sig ()) ∧
     ¬ (∀ d' (P : ChoicePolicy (Nat → Bool)),
         dynLaw d' → MenuValid P → ContractConsistent P →
         EvaluativeIndependence.StrictOrder (RevealedPref P) →
         Weighting.IncreasingInOwn (genRange 0 2) olgClosedCourse (RevealedPref P) →
         RevealedPref P olgClosedCourse olgPostTerminalCourse) ∧
     ¬ (∀ d' (P : ChoicePolicy (Nat → Bool)),
         dynLaw d' → MenuValid P → ContractConsistent P →
         EvaluativeIndependence.StrictOrder (RevealedPref P) →
         Weighting.IncreasingInOwn (genRange 0 2) olgClosedCourse (RevealedPref P) →
         RevealedPref P olgPostTerminalCourse olgClosedCourse)) := by
  have hClr := clearing_and_olg_crux_biconditional olgCutoff1 rfl (Nat.zero_le 1)
  have hTwin := olg_dynamically_identical_survivors_opposite_post_terminal_stance
  have hInd := olg_crux_two_sided_independence dynLaw hDyn
  refine ⟨⟨fun _ => unrestricted_iff_presupposed_along rel center,
      fun sig hSub p => crux_iff_stepOfInvariance_at_standpoint rel center sig p (hSub p),
      hClr.1, hClr.2.1⟩,
    ⟨hTwin.1.1, hTwin.1.2.1, hTwin.1.2.2.1, hTwin.2.1.2.2.2.2.1, hTwin.2.2.2.2.2.2.1⟩,
    ⟨hInd.1.1, hInd.2.1.1, hInd.2.2.1, hInd.2.1.2, hInd.2.2.2⟩⟩

/-! ## Section 4: Finite-Prefix Certification Wall (`验 ⊭`) -/

/-- Finite prefix of an OLG handoff trace `tr : Nat → Bool` over generations `0 .. T - 1`. -/
def olgPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | T + 1, tr => tr T :: olgPrefix T tr

/-- Unending overlapping-generations handoff trace (`true` at every generation `g`). -/
def unendingOlgTrace (_ : Nat) : Bool := true

/-- OLG handoff trace active across `0 .. T - 1` and silently severed at terminal generation `T`
(`g < T`). -/
def cutoffOlgTrace (T g : Nat) : Bool := Nat.blt g T

theorem olgPrefix_agree_before (T : Nat) :
    ∀ k : Nat, k ≤ T → olgPrefix k unendingOlgTrace = olgPrefix k (cutoffOlgTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hkLt : k < T := hLe
    have hHead : unendingOlgTrace k = cutoffOlgTrace T k := by
      unfold unendingOlgTrace cutoffOlgTrace
      exact ((CoreHelpers.natBlt_true_iff (a := k) (b := T)).mpr hkLt).symm
    have hTail := olgPrefix_agree_before T k (Nat.le_trans (Nat.le_succ k) hLe)
    show unendingOlgTrace k :: olgPrefix k unendingOlgTrace =
      cutoffOlgTrace T k :: olgPrefix k (cutoffOlgTrace T)
    rw [hHead, hTail]

/-- Predicate asserting unending overlapping-generations handoffs across all generations `g : Nat`. -/
def UnendingOlgHandoff (tr : Nat → Bool) : Prop :=
  ∀ g : Nat, tr g = true

/-- **Deliverable 4 (`olg_crux_finite_prefix_wall`, `0` axioms, `验 ⊭`):**
Directly calls `Becoming.FinitePrefixFirewall`: for ANY finite observation horizon `T : Nat`:
1. `unendingOlgTrace` and `cutoffOlgTrace T` share identical prefixes over `0 .. T - 1`, yet
   `UnendingOlgHandoff unendingOlgTrace` holds while `cutoffOlgTrace T` terminates at `T`
   (`¬ UnendingOlgHandoff (cutoffOlgTrace T)` and `ZeroReturnAtAllHorizons` for `T + 1`);
2. Every sound finite-prefix Boolean refuter `refutes : List Bool → Bool` returns `false`
   (undecided / passing the truncated run) on `cutoffOlgTrace T`;
3. NO `olgPrefix T`-closed certificate `cert : (Nat → Bool) → Prop` can be both complete and sound
   for `UnendingOlgHandoff`. -/
theorem olg_crux_finite_prefix_wall (T : Nat) :
    (olgPrefix T unendingOlgTrace = olgPrefix T (cutoffOlgTrace T) ∧
      UnendingOlgHandoff unendingOlgTrace ∧
      ¬ UnendingOlgHandoff (cutoffOlgTrace T) ∧
      ZeroReturnAtAllHorizons
        (olgFormation (olgChainCoupling 2 2 (Nat.succ_pos 1) (Nat.succ_pos 1) (cutoffOlgTrace T)) 0 (T + 1))
        (T + 1)) ∧
    (∀ refutes : List Bool → Bool,
      (∀ tr, UnendingOlgHandoff tr → refutes (olgPrefix T tr) = false) →
      refutes (olgPrefix T (cutoffOlgTrace T)) = false) ∧
    (∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => olgPrefix T a = olgPrefix T b) cert →
      ¬ ((∀ tr, UnendingOlgHandoff tr → cert tr) ∧ (∀ tr, cert tr → UnendingOlgHandoff tr))) := by
  have hAgree : olgPrefix T unendingOlgTrace = olgPrefix T (cutoffOlgTrace T) :=
    olgPrefix_agree_before T T (Nat.le_refl T)
  have hYes : UnendingOlgHandoff unendingOlgTrace := fun _ => rfl
  have hCutAtT : cutoffOlgTrace T T = false :=
    (CoreHelpers.natBlt_false_iff (a := T) (b := T)).mpr (Nat.le_refl T)
  have hNo : ¬ UnendingOlgHandoff (cutoffOlgTrace T) := by
    intro hAll
    exact Bool.noConfusion ((hAll T).symm.trans hCutAtT)
  have hZero : ZeroReturnAtAllHorizons
      (olgFormation (olgChainCoupling 2 2 (Nat.succ_pos 1) (Nat.succ_pos 1) (cutoffOlgTrace T)) 0 (T + 1))
      (T + 1) :=
    olgFormation_zero_return_outside
      (olgChainCoupling 2 2 (Nat.succ_pos 1) (Nat.succ_pos 1) (cutoffOlgTrace T)) 0 (T + 1) (T + 1)
      (olgScope_false_past_terminal (cutoffOlgTrace T) hCutAtT (Nat.zero_le T) (Nat.lt_succ_self T))
  refine ⟨⟨hAgree, hYes, hNo, hZero⟩, ?_, ?_⟩
  · intro refutes hSound
    exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad olgPrefix T hAgree hYes refutes hSound
  · intro cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => olgPrefix T a = olgPrefix T b)
      hAgree hYes hNo cert hClosed).2.2

end Item12ScopePhaseBoundary.OverlappingGenerationsCrux
