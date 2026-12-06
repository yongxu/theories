import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Diagonal
import Becoming.DeadlineCore
import Becoming.FinitePrefixFirewall
import BipolarOpenTower.FourWallUnifiedCone
import Item12ScopePhaseBoundary.EndogenousCouplingEvolution

/-!
# Core Relational Indispensability & Endogenous Scope–Four-Wall Phase Law (`UnificationFrontiers.RelationalNecessity`)

AI-written (Row `UF1`, 7 December 2026). Pure `0`-axiom, `Init`-only L1 unification module (zero `Mathlib`, zero `propext`,
zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero warnings under `-DwarningAsError=true`).

## Part A — Five Reverse-Representation / Indispensability Theorems

Defines a completely theory-neutral abstract dynamical interface `AbstractDynamics`
(`step`, `obs`, `viable`, `stock`, `stance`) whose fields do not reference `Becoming`, and proves
that five core `Becoming` structures emerge necessarily from elementary dynamical phenomena:

1. **Modal Fiber Split (`blindness_necessitates_modal_fiber_split`, `no_blindness_iff_modal_exact_summary`,
   `decidable_no_blindness_split_iff_exact_summary`):**
   Any `AbstractDynamics` exhibiting two observationally identical states with opposite viability
   verdicts necessarily refutes `Becoming.Kernel.Modal.ExactSummary` and `Modal.Closed` via
   `merged_refutes_judge`; conversely, fiberwise viability constancy is equivalent to `ExactSummary`.
2. **Dissipative Deficit (`strict_drain_necessitates_dissipative_deficit`):**
   Any `AbstractDynamics` whose `stock` obeys bounded supply `sup` against strictly larger draw
   `dr` (`sup < dr`) canonically embeds into a `Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat natOrderedScale`
   component whose `storage` drops strictly below any positive `floor` in at most `stock (x 0)` steps.
3. **Minimal Deadline Cut (`monotone_window_collapse_necessitates_cutAt`):**
   Any `AbstractDynamics` with step-irreversible viability loss whose trajectory starts viable and
   fails by step `N` constructively yields a unique positive minimal `Becoming.CutAt` deadline `k ≤ N`
   via bounded search (`cutAt_of_past`) such that turnaround at `t` with delay `δ` succeeds iff `t + δ < k`.
4. **Finite-Prefix Monitor Incompleteness (`divergent_prefix_twin_necessitates_monitor_incompleteness`,
   `divergent_prefix_twin_passes_sound_refuter`, `self_indexed_monitor_family_has_diagonal_gap`):**
   Any `AbstractDynamics` whose target trajectory property admits a divergent `T`-prefix twin
   necessarily prevents every prefix-closed monitor from being both sound and complete
   (`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`), forces every sound Boolean
   prefix refuter to pass the failing twin (`sound_prefix_monitor_passes_bad`), and exhibits a
   Lawvere diagonal gap for any self-indexed monitor family (`Becoming.Kernel.Diagonal.claims_gap`).
5. **Stance-Invariant Dynamics & Evaluative Independence (`stance_invariant_dynamics_necessitates_param_indep`,
   `same_dynamics_conflict_refutes_entailment`):**
   Any dynamical law invariant under changing `stance` necessarily satisfies
   `Becoming.Kernel.Modal.ParamIndep`, so rival stances refute normative entailment via
   `ParamIndep.cannot_entail` (`独 ⊭`).
6. **Five Independent Minimality Witnesses (`modal_pillar_indispensable`,
   `dissipative_pillar_indispensable`, `deadline_pillar_indispensable`,
   `prefix_pillar_indispensable`, `stance_indep_pillar_indispensable`):**
   Five separate constructive `Type 0` witnesses showing that dropping any single pillar removes
   the corresponding obstruction.

## Part B — Endogenous Scope Expansion × Four-Wall Cone Phase Law

Joins endogenous scope expansion (`Item12ScopePhaseBoundary.EndogenousCouplingEvolution`:
`EvoNode`, `evoCoreScope`, `evoWideScope`, `ScopeLt`) with the unified four-wall cone
(`BipolarOpenTower.FourWall.FourWallEnvelope`):

7. **`scope_expansion_viable_iff_fourWall_headroom` & `scope_expansion_slack_iff`:**
   Exact `Nat` biconditional proving that widening scope from `narrow` to `wide` stays inside
   `FourWallEnvelope.withinEnvelope` iff added `ifaceDraw` + added `lagSteps * lagRate` is covered
   by reserve headroom plus the reductions in `coarseDraw` and `pooledDeficit`.
8. **`overstretched_scope_breaches_iface_or_lag_wall`,
   `zero_coarse_still_breaches_when_iface_lag_exceed_headroom`,
   `overstretched_scope_lag_exceeds_cutAt`, & `wide_scope_coupling_vs_fourWall_phase_split`:**
   Constructive witnesses and general phase laws showing that noble/wide scope expansion can lower
   `coarseDraw` to `0` yet still breach `FourWallEnvelope` and fall below `floor` when interface
   upkeep `ifaceDraw` or turnaround lag `lagSteps * lagRate` exceeds reserve headroom (`盲善`).

## Limitations & What Is Not Proved

- **Empirical correspondence (Not proved):** This formalism does not establish whether any
  empirical physical, biological, or AI system satisfies the hypotheses of `AbstractDynamics`,
  strict drain `sup < dr`, step-irreversible viability, or `FourWallEnvelope` parameter bounds.
- **Finite-prefix certification wall (`验 ⊭`):** Finite observation prefixes never certify
  unbounded tail viability (`divergent_prefix_twin_necessitates_monitor_incompleteness`).
- **Normative non-entailment wall (`独 ⊭`):** Stance-invariant dynamical laws cannot entail a
  contested evaluative stance (`stance_invariant_dynamics_necessitates_param_indep`); choosing a
  normative stance lies outside pure dynamics.
-/

namespace UnificationFrontiers.RelationalNecessity

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Diagonal
open Becoming.FinitePrefixFirewall
open BipolarOpenTower.FourWall
open Item12ScopePhaseBoundary.EndogenousCouplingEvolution

/-! ## Section 0: Pure `0`-Axiom `Nat` Helpers -/

theorem add_sub_eq_sub_sub_of_le {n sup dr : Nat} (hLe : sup ≤ dr) :
    (n + sup) - dr = n - (dr - sup) := by
  have hDr : dr = sup + (dr - sup) := (Naturals.add_sub_of_le hLe).symm
  calc
    (n + sup) - dr = (n + sup) - (sup + (dr - sup)) := congrArg ((n + sup) - ·) hDr
    _ = ((n + sup) - sup) - (dr - sup) := (Naturals.sub_sub (n + sup) sup (dr - sup)).symm
    _ = n - (dr - sup) := congrArg (· - (dr - sup)) (Naturals.add_sub_cancel n sup)

theorem sub_le_sub_right_nat {a b c : Nat} (h : a ≤ b) : a - c ≤ b - c :=
  Naturals.sub_le_of_le_add (Nat.le_trans h (CoreHelpers.le_add_sub_self_nat b c))

theorem le_mul_of_pos_right {n d : Nat} (hPos : 0 < d) : n ≤ n * d := by
  have h1 : n * 1 ≤ n * d := Nat.mul_le_mul_left n hPos
  exact Eq.subst (motive := fun t => t ≤ n * d) (Nat.mul_one n) h1

/-! ## Part A: Theory-Neutral `AbstractDynamics` & Five Reverse-Representation Theorems -/

set_option genInjectivity false in
/-- Completely theory-neutral abstract dynamical interface (`Type 0` for `S Act Q Stance : Type`),
mentioning no `Becoming` definitions in any field. -/
structure AbstractDynamics (S Act Q Stance : Type) where
  step : S → Act → S → Prop
  obs : S → Q
  viable : S → Prop
  stock : S → Nat
  stance : Stance

/-- Replace only the `stance` component of an `AbstractDynamics`, holding `(step, obs, viable, stock)` fixed. -/
def AbstractDynamics.withStance {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (v : Stance) : AbstractDynamics S Act Q Stance where
  step := D.step
  obs := D.obs
  viable := D.viable
  stock := D.stock
  stance := v

theorem AbstractDynamics.withStance_self {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) : D.withStance D.stance = D :=
  rfl

theorem AbstractDynamics.withStance_withStance {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (v v' : Stance) :
    (D.withStance v).withStance v' = D.withStance v' :=
  rfl

/-- Theory-neutral observational blindness split: two states share an observation yet disagree on viability. -/
def AbstractDynamics.HasBlindnessSplit {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) : Prop :=
  ∃ s₁ s₂ : S, D.obs s₁ = D.obs s₂ ∧ D.viable s₁ ∧ ¬ D.viable s₂

/-- Finite observation prefix of a state trajectory `tr : Nat → S` through `D.obs` up to step `T`. -/
def AbstractDynamics.obsPrefix {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) : Nat → (Nat → S) → List Q
  | 0, tr => [D.obs (tr 0)]
  | t + 1, tr => D.obsPrefix t tr ++ [D.obs (tr (t + 1))]

theorem AbstractDynamics.obsPrefix_eq_of_agree {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) {tr₁ tr₂ : Nat → S} :
    ∀ T, (∀ t, t ≤ T → D.obs (tr₁ t) = D.obs (tr₂ t)) →
      D.obsPrefix T tr₁ = D.obsPrefix T tr₂
  | 0, hAgree => congrArg (fun q => [q]) (hAgree 0 (Nat.le_refl 0))
  | t + 1, hAgree =>
    have hHead : D.obsPrefix t tr₁ = D.obsPrefix t tr₂ :=
      D.obsPrefix_eq_of_agree t (fun k hk => hAgree k (Nat.le_trans hk (Nat.le_succ t)))
    have hTail : D.obs (tr₁ (t + 1)) = D.obs (tr₂ (t + 1)) := hAgree (t + 1) (Nat.le_refl (t + 1))
    (congrArg (· ++ [D.obs (tr₁ (t + 1))]) hHead).trans
      (congrArg (fun q => D.obsPrefix t tr₂ ++ [q]) hTail)

/-- Theory-neutral divergent prefix twin: two trajectories agree in observation at every step `t ≤ T`
while `TailProp` holds on one and fails on the other. -/
def AbstractDynamics.HasDivergentPrefixTwin {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (T : Nat) (TailProp : (Nat → S) → Prop) : Prop :=
  ∃ tr₁ tr₂ : Nat → S,
    (∀ t, t ≤ T → D.obs (tr₁ t) = D.obs (tr₂ t)) ∧ TailProp tr₁ ∧ ¬ TailProp tr₂

/-! ### Pillar 1: Blindness Necessitates Modal Fiber Split -/

/-- **Reverse Representation 1 (`blindness_necessitates_modal_fiber_split`, `0` axioms):**
Any `AbstractDynamics` exhibiting two observationally equal states with opposite viability verdicts
necessarily induces a `Becoming.Kernel.Modal` fiber split: it refutes `ExactSummary` (via
`merged_refutes_judge`) and refutes modal closure `Closed (fun s t => D.obs s = D.obs t) D.viable`. -/
theorem blindness_necessitates_modal_fiber_split {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (hSplit : D.HasBlindnessSplit) :
    ¬ Kernel.Modal.ExactSummary (fun (_ : Unit) s => D.viable s) D.obs ∧
    ¬ Closed (fun s t => D.obs s = D.obs t) D.viable := by
  match hSplit with
  | ⟨s₁, s₂, hObs, hV₁, hNotV₂⟩ =>
    have hApart : ¬ (D.viable s₁ ↔ D.viable s₂) := fun hIff => hNotV₂ (hIff.mp hV₁)
    have hNoJudge : ¬ ∃ judge : Q → Prop, ∀ s, True → (judge (D.obs s) ↔ D.viable s) :=
      merged_refutes_judge (reads := Iff) (same := Iff)
        (fun _ _ _ h₁ h₂ => h₁.symm.trans h₂)
        (D := fun _ => True) (q := D.obs) (f := D.viable)
        trivial trivial hObs hApart
    have hNoExact : ¬ Kernel.Modal.ExactSummary (fun (_ : Unit) s => D.viable s) D.obs :=
      fun ⟨dec, hDec⟩ => hNoJudge ⟨dec (), fun s _ => hDec () s⟩
    have hNotClosed : ¬ Closed (fun s t => D.obs s = D.obs t) D.viable :=
      fun hClosed => hNotV₂ (hClosed s₁ hV₁ s₂ hObs)
    exact ⟨hNoExact, hNotClosed⟩

/-- **Exact Summary Equivalence (`no_blindness_iff_modal_exact_summary`, `0` axioms):**
Absence of fiberwise viability disagreement across `D.obs` is equivalent to
`Becoming.Kernel.Modal.ExactSummary`. -/
theorem no_blindness_iff_modal_exact_summary {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) :
    (∀ s₁ s₂ : S, D.obs s₁ = D.obs s₂ → (D.viable s₁ ↔ D.viable s₂)) ↔
      Kernel.Modal.ExactSummary (fun (_ : Unit) s => D.viable s) D.obs :=
  ⟨fun hFib =>
     (Kernel.Modal.exactSummary_iff_fibers (fun (_ : Unit) s => D.viable s) D.obs).mpr
       (fun s₁ s₂ hEq _ => hFib s₁ s₂ hEq),
   fun hExact s₁ s₂ hEq =>
     (Kernel.Modal.exactSummary_iff_fibers (fun (_ : Unit) s => D.viable s) D.obs).mp hExact s₁ s₂ hEq ()⟩

/-- **Constructive Decidable-Viability Converse (`decidable_no_blindness_split_iff_exact_summary`, `0` axioms):**
When `D.viable` is pointwise decided (`∀ s, D.viable s ∨ ¬ D.viable s`), `¬ D.HasBlindnessSplit`
is equivalent to `Becoming.Kernel.Modal.ExactSummary`. -/
theorem decidable_no_blindness_split_iff_exact_summary {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (hDec : ∀ s, D.viable s ∨ ¬ D.viable s) :
    ¬ D.HasBlindnessSplit ↔ Kernel.Modal.ExactSummary (fun (_ : Unit) s => D.viable s) D.obs := by
  constructor
  · intro hNoSplit
    refine (no_blindness_iff_modal_exact_summary D).mp ?_
    intro s₁ s₂ hObs
    constructor
    · intro hV₁
      match hDec s₂ with
      | .inl hV₂ => exact hV₂
      | .inr hNotV₂ => exact False.elim (hNoSplit ⟨s₁, s₂, hObs, hV₁, hNotV₂⟩)
    · intro hV₂
      match hDec s₁ with
      | .inl hV₁ => exact hV₁
      | .inr hNotV₁ => exact False.elim (hNoSplit ⟨s₂, s₁, hObs.symm, hV₂, hNotV₁⟩)
  · intro hExact hSplit
    exact (blindness_necessitates_modal_fiber_split D hSplit).1 hExact

/-! ### Pillar 2: Strict Drain Necessitates Dissipative Deficit -/

/-- Canonical embedding of any bounded-supply draining `AbstractDynamics` into a
`Becoming.Kernel.DissipativeOpen.DiscreteDissipative Nat natOrderedScale` component,
saturating `outRate` at `natMin dr (stock s + sup)` so dissipativity holds everywhere on `Nat`. -/
def AbstractDynamics.toDissipative {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (sup dr : Nat)
    (hDrain : ∀ s a s', D.step s a s' → D.stock s' ≤ (D.stock s + sup) - dr) :
    DiscreteDissipative Nat natOrderedScale S Act Nat where
  step := D.step
  out := fun s _ => D.stock s
  storage := D.stock
  inRate := fun _ _ => sup
  outRate := fun _ y => CoreHelpers.natMin dr (y + sup)
  dissipative := fun s a s' hStep => by
    have hBound : D.stock s' ≤ (D.stock s + sup) - dr := hDrain s a s' hStep
    match Nat.decLe dr (D.stock s + sup) with
    | isTrue hGe =>
      have hMin : CoreHelpers.natMin dr (D.stock s + sup) = dr :=
        CoreHelpers.natMin_eq_left hGe
      have hAdd : D.stock s' + dr ≤ D.stock s + sup :=
        Nat.le_trans (Nat.add_le_add_right hBound dr)
          (Nat.le_of_eq (Naturals.sub_add_cancel hGe))
      exact Eq.subst (motive := fun m => D.stock s' + m ≤ D.stock s + sup) hMin.symm hAdd
    | isFalse hNotGe =>
      have hLt : D.stock s + sup < dr := Nat.gt_of_not_le hNotGe
      have hSubZero : (D.stock s + sup) - dr = 0 := sub_eq_zero_of_le (Nat.le_of_lt hLt)
      have hZero : D.stock s' = 0 :=
        Nat.le_antisymm
          (Eq.subst (motive := fun z => D.stock s' ≤ z) hSubZero hBound)
          (Nat.zero_le _)
      have hMin : CoreHelpers.natMin dr (D.stock s + sup) = D.stock s + sup :=
        CoreHelpers.natMin_eq_right (Nat.le_of_lt hLt)
      have hEq : D.stock s' + CoreHelpers.natMin dr (D.stock s + sup) = D.stock s + sup :=
        (Naturals.add_congr hZero hMin).trans (Nat.zero_add (D.stock s + sup))
      exact Nat.le_of_eq hEq

theorem stock_drain_bound_along_run {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (sup dr : Nat)
    (hLe : sup ≤ dr)
    (hDrain : ∀ s a s', D.step s a s' → D.stock s' ≤ (D.stock s + sup) - dr)
    (x : Nat → S) (a : Nat → Act) (hRun : ∀ t, D.step (x t) (a t) (x (t + 1))) :
    ∀ k : Nat, D.stock (x k) ≤ D.stock (x 0) - k * (dr - sup)
  | 0 =>
    Nat.le_of_eq
      ((congrArg (D.stock (x 0) - ·) (Nat.zero_mul (dr - sup))).trans
        (Nat.sub_zero (D.stock (x 0)))).symm
  | k + 1 => by
    have ih := stock_drain_bound_along_run D sup dr hLe hDrain x a hRun k
    have hStep : D.stock (x (k + 1)) ≤ (D.stock (x k) + sup) - dr :=
      hDrain (x k) (a k) (x (k + 1)) (hRun k)
    have hRewrite : (D.stock (x k) + sup) - dr = D.stock (x k) - (dr - sup) :=
      add_sub_eq_sub_sub_of_le hLe
    have hDrop : D.stock (x (k + 1)) ≤ D.stock (x k) - (dr - sup) :=
      Eq.subst (motive := fun r => D.stock (x (k + 1)) ≤ r) hRewrite hStep
    have hChain : D.stock (x k) - (dr - sup) ≤ (D.stock (x 0) - k * (dr - sup)) - (dr - sup) :=
      sub_le_sub_right_nat ih
    have hFold : (D.stock (x 0) - k * (dr - sup)) - (dr - sup) =
        D.stock (x 0) - (k + 1) * (dr - sup) :=
      (Naturals.sub_sub (D.stock (x 0)) (k * (dr - sup)) (dr - sup)).trans
        (congrArg (D.stock (x 0) - ·) (Nat.succ_mul k (dr - sup)).symm)
    exact Nat.le_trans hDrop
      (Eq.subst (motive := fun r => D.stock (x k) - (dr - sup) ≤ r) hFold hChain)

/-- **Reverse Representation 2 (`strict_drain_necessitates_dissipative_deficit`, `0` axioms):**
Any `AbstractDynamics` whose `stock` decreases strictly per step under bounded supply (`sup < dr`)
necessarily embeds into a `DiscreteDissipative Nat natOrderedScale` component whose `storage`
coincides with `D.stock` and breaches any positive `floor` in at most `D.stock (x 0)` steps. -/
theorem strict_drain_necessitates_dissipative_deficit {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (sup dr floor : Nat)
    (hStrict : sup < dr) (hPosFloor : 0 < floor)
    (hDrain : ∀ s a s', D.step s a s' → D.stock s' ≤ (D.stock s + sup) - dr)
    (x : Nat → S) (a : Nat → Act) (hRun : ∀ t, D.step (x t) (a t) (x (t + 1))) :
    ∃ comp : DiscreteDissipative Nat natOrderedScale S Act Nat,
      (∀ s, comp.storage s = D.stock s) ∧
      ∃ N, N ≤ D.stock (x 0) ∧ comp.storage (x N) < floor := by
  let comp := D.toDissipative sup dr hDrain
  have hDiffPos : 0 < dr - sup := by
    have h1 : sup + 1 ≤ dr := hStrict
    exact Naturals.le_sub_of_add_le h1
  have hBound := stock_drain_bound_along_run D sup dr (Nat.le_of_lt hStrict) hDrain x a hRun (D.stock (x 0))
  have hMulGe : D.stock (x 0) ≤ D.stock (x 0) * (dr - sup) := le_mul_of_pos_right hDiffPos
  have hSubZero : D.stock (x 0) - D.stock (x 0) * (dr - sup) = 0 := sub_eq_zero_of_le hMulGe
  have hZero : comp.storage (x (D.stock (x 0))) = 0 :=
    Nat.le_antisymm
      (Eq.subst (motive := fun z => D.stock (x (D.stock (x 0))) ≤ z) hSubZero hBound)
      (Nat.zero_le _)
  have hBreach : comp.storage (x (D.stock (x 0))) < floor :=
    Eq.subst (motive := fun z => z < floor) hZero.symm hPosFloor
  exact ⟨comp, fun _ => rfl, D.stock (x 0), Nat.le_refl _, hBreach⟩

/-! ### Pillar 3: Monotone Window Collapse Necessitates `Becoming.CutAt` -/

theorem run_viability_antitone {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance)
    (hIrrev : ∀ s a s', D.step s a s' → D.viable s' → D.viable s)
    (x : Nat → S) (a : Nat → Act) (hRun : ∀ t, D.step (x t) (a t) (x (t + 1))) :
    AntitoneNat (fun t => D.viable (x t)) := by
  intro m n hLe
  induction hLe with
  | refl => intro h; exact h
  | step _ ih =>
    intro hNext
    exact ih (hIrrev _ _ _ (hRun _) hNext)

/-- Compact witness record packaging an exact minimal positive deadline cut `k ≤ N`
and its competing-clocks turnaround biconditional `D.viable (x (t + δ)) ↔ t + δ < k`. -/
def ExactMinimalCutAt {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (x : Nat → S) (N k : Nat) : Prop :=
  0 < k ∧ k ≤ N ∧ CutAt (fun t => D.viable (x t)) k

/-- **Reverse Representation 3 (`monotone_window_collapse_necessitates_cutAt`, `0` axioms):**
Any `AbstractDynamics` with step-irreversible viability loss whose trajectory starts viable at `0`
and fails by step `N` constructively produces a unique positive minimal `Becoming.CutAt` deadline
`k ≤ N` via bounded search on `Nat`, so turnaround at `t` with delay `δ` succeeds iff `t + δ < k`. -/
theorem monotone_window_collapse_necessitates_cutAt {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance)
    (hIrrev : ∀ s a s', D.step s a s' → D.viable s' → D.viable s)
    (x : Nat → S) (a : Nat → Act) (hRun : ∀ t, D.step (x t) (a t) (x (t + 1)))
    (hDec : ∀ t, D.viable (x t) ∨ ¬ D.viable (x t))
    (hStart : D.viable (x 0)) {N : Nat} (hFail : ¬ D.viable (x N)) :
    ∃ k, ExactMinimalCutAt D x N k ∧
      ∀ t δ : Nat, D.viable (x (t + δ)) ↔ t + δ < k := by
  have hAnti : AntitoneNat (fun t => D.viable (x t)) :=
    run_viability_antitone D hIrrev x a hRun
  match cutAt_of_past hDec hFail with
  | ⟨k, hLe, hCut⟩ =>
    have hPos : 0 < k := by
      cases k with
      | zero => exact False.elim (hCut.1 hStart)
      | succ k' => exact Nat.zero_lt_succ k'
    exact ⟨k, ⟨hPos, hLe, hCut⟩, fun t δ => hCut.turn_in_time_iff hAnti t δ⟩

/-! ### Pillar 4: Divergent Prefix Twin Necessitates Monitor Incompleteness -/

/-- **Reverse Representation 4 (`divergent_prefix_twin_necessitates_monitor_incompleteness`, `0` axioms):**
Any `AbstractDynamics` whose target trajectory property `TailProp` admits a divergent `T`-prefix
twin necessarily satisfies `Becoming.FinitePrefixFirewall` non-certification: no monitor closed
under `T`-prefix equality can be both complete and sound for `TailProp`. -/
theorem divergent_prefix_twin_necessitates_monitor_incompleteness {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (T : Nat) (TailProp : (Nat → S) → Prop)
    (hTwin : D.HasDivergentPrefixTwin T TailProp) :
    ∀ mon : (Nat → S) → Prop,
      Closed (fun a b => D.obsPrefix T a = D.obsPrefix T b) mon →
      ¬ ((∀ tr, TailProp tr → mon tr) ∧ (∀ tr, mon tr → TailProp tr)) := by
  match hTwin with
  | ⟨tr₁, tr₂, hAgree, hYes, hNo⟩ =>
    have hPref : D.obsPrefix T tr₁ = D.obsPrefix T tr₂ :=
      D.obsPrefix_eq_of_agree T hAgree
    intro mon hClosed
    exact (agree_refutes_exact_classifier
      (Agree := fun a b => D.obsPrefix T a = D.obsPrefix T b)
      (TailProp := TailProp) hPref hYes hNo mon hClosed).2.2

/-- Sound finite-prefix Boolean refuters necessarily pass the failing twin
(routing directly through `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`). -/
theorem divergent_prefix_twin_passes_sound_refuter {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance) (T : Nat) (TailProp : (Nat → S) → Prop)
    (hTwin : D.HasDivergentPrefixTwin T TailProp) (refutes : List Q → Bool)
    (hSound : ∀ tr, TailProp tr → refutes (D.obsPrefix T tr) = false) :
    ∃ trBad : Nat → S, ¬ TailProp trBad ∧ refutes (D.obsPrefix T trBad) = false := by
  match hTwin with
  | ⟨tr₁, tr₂, hAgree, hYes, hNo⟩ =>
    have hPref : D.obsPrefix T tr₁ = D.obsPrefix T tr₂ :=
      D.obsPrefix_eq_of_agree T hAgree
    exact ⟨tr₂, hNo, sound_prefix_monitor_passes_bad D.obsPrefix T hPref hYes refutes hSound⟩

/-- Any self-indexed family of monitors over trajectories of `D` misses its own Lawvere diagonal gap
(`Becoming.Kernel.Diagonal.claims_gap`, `0` axioms). -/
theorem self_indexed_monitor_family_has_diagonal_gap {S Act Q Stance : Type}
    (D : AbstractDynamics S Act Q Stance)
    (family : (Nat → S) → (Nat → S) → Prop) :
    ¬ Says Iff family (fun tr => ¬ family tr tr ∧ D.obs (tr 0) = D.obs (tr 0)) := by
  intro hSays
  exact claims_gap family
    (hSays.congr (fun _ _ _ h₁ h₂ => h₁.trans h₂)
      (fun _ => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩))

/-! ### Pillar 5: Stance-Invariant Dynamics Necessitates `ParamIndep` (`独 ⊭`) -/

/-- **Reverse Representation 5 (`stance_invariant_dynamics_necessitates_param_indep`, `0` axioms):**
Any dynamical law `law` on `AbstractDynamics` invariant under changing `stance` necessarily
satisfies `Becoming.Kernel.Modal.ParamIndep`, and whenever `law D` holds while a rival stance `v₀`
violates `Target`, `ParamIndep.cannot_entail` refutes `∀ D', law D' → Target D'.stance` (`独 ⊭`). -/
theorem stance_invariant_dynamics_necessitates_param_indep {S Act Q Stance : Type}
    (law : AbstractDynamics S Act Q Stance → Prop)
    (hStanceInv : ∀ D v, law D → law (D.withStance v))
    (D : AbstractDynamics S Act Q Stance) (hHolds : law D)
    (Target : Stance → Prop) (v₀ : Stance) (hFails : ¬ Target v₀) :
    ParamIndep (fun (D' : AbstractDynamics S Act Q Stance) (v : Stance) => law (D'.withStance v)) ∧
    ¬ (∀ D', law D' → Target D'.stance) := by
  have hInd : ParamIndep (fun (D' : AbstractDynamics S Act Q Stance) (v : Stance) =>
      law (D'.withStance v)) :=
    fun D' v v' h => hStanceInv (D'.withStance v) v' h
  have hHoldsAt : law (D.withStance D.stance) := hHolds
  have hCannot := hInd.cannot_entail (Target := Target) hHoldsAt hFails
  have hRefute : ¬ (∀ D', law D' → Target D'.stance) :=
    fun hEnt => hCannot (fun D' v' hLaw => hEnt (D'.withStance v') hLaw)
  exact ⟨hInd, hRefute⟩

/-- Pairwise rival-stance refutation via `Becoming.Kernel.Modal.Closed.cannot_entail`:
whenever a dynamics-closed law holds at `D` and `v₀` violates `Target`, `law` cannot entail `Target`. -/
theorem same_dynamics_conflict_refutes_entailment {S Act Q Stance : Type}
    (law : AbstractDynamics S Act Q Stance → Prop)
    (hClosed : Closed (fun D₁ D₂ : AbstractDynamics S Act Q Stance =>
      D₁.step = D₂.step ∧ D₁.obs = D₂.obs ∧ D₁.viable = D₂.viable ∧ D₁.stock = D₂.stock) law)
    (D : AbstractDynamics S Act Q Stance) (hHolds : law D)
    (Target : Stance → Prop) (v₀ : Stance) (hFails : ¬ Target v₀) :
    ¬ (∀ D', law D' → Target D'.stance) :=
  hClosed.cannot_entail (Target := fun D' => Target D'.stance)
    (u := D) (u₀ := D.withStance v₀) hHolds ⟨rfl, rfl, rfl, rfl⟩ hFails

/-! ### Five Independent Minimality / Independence Witnesses (`Type 0`, `<= 2` Conjunctions Each) -/

/-- Witness 1 (`Type 0`): faithful observation (`obs = id`) eliminates blindness splits. -/
def faithfulObsDynamics : AbstractDynamics Bool Unit Bool Bool where
  step := fun s _ s' => s' = s
  obs := fun b => b
  viable := fun b => b = true
  stock := fun _ => 1
  stance := true

/-- **Minimality Witness 1 (`modal_pillar_indispensable`, `0` axioms):**
Dropping observational collision yields a concrete `Type 0` `AbstractDynamics` with no blindness
split and an exact `Becoming.Kernel.Modal.ExactSummary`. -/
theorem modal_pillar_indispensable :
    ¬ faithfulObsDynamics.HasBlindnessSplit ∧
    Kernel.Modal.ExactSummary (fun (_ : Unit) s => faithfulObsDynamics.viable s)
      faithfulObsDynamics.obs := by
  have hExact : Kernel.Modal.ExactSummary (fun (_ : Unit) s => faithfulObsDynamics.viable s)
      faithfulObsDynamics.obs :=
    ⟨fun _ q => q = true, fun _ _ => Iff.rfl⟩
  have hNoSplit : ¬ faithfulObsDynamics.HasBlindnessSplit :=
    fun hSplit => (blindness_necessitates_modal_fiber_split faithfulObsDynamics hSplit).1 hExact
  exact ⟨hNoSplit, hExact⟩

/-- Witness 2 (`Type 0`): neutral balance (`sup = dr = 1`) preserves `stock` forever without deficit. -/
def neutralBalanceDynamics : AbstractDynamics Nat Unit Nat Bool where
  step := fun s _ s' => s' = s
  obs := fun n => n
  viable := fun n => 1 ≤ n
  stock := fun n => n
  stance := true

/-- **Minimality Witness 2 (`dissipative_pillar_indispensable`, `0` axioms):**
Dropping strict drain (`sup < dr`) in favor of neutral balance (`sup = dr = 1`) yields a concrete
`Type 0` `AbstractDynamics` whose `DiscreteDissipative` storage remains `≥ 1` at every step `t`. -/
theorem dissipative_pillar_indispensable :
    (∀ s a s', neutralBalanceDynamics.step s a s' →
      neutralBalanceDynamics.stock s' ≤ (neutralBalanceDynamics.stock s + 1) - 1) ∧
    (∀ t : Nat, 1 ≤ neutralBalanceDynamics.stock ((fun _ => 1) t)) :=
  ⟨fun s _ _ hEq =>
     Eq.subst (motive := fun z => z ≤ (s + 1) - 1) hEq.symm
       (Nat.le_of_eq (Naturals.add_sub_cancel s 1).symm),
   fun _ => Nat.le_refl 1⟩

/-- Witness 3 (`Type 0`): non-antitone viability holds at `0`, fails at `1`, and recovers at `2`. -/
def recoveringViabilityDynamics : AbstractDynamics Nat Unit Nat Bool where
  step := fun s _ s' => s' = s + 1
  obs := fun n => n
  viable := fun n => n = 0 ∨ 2 ≤ n
  stock := fun n => n
  stance := true

/-- Failure at `1` followed by recovery at `2` on `recoveringViabilityDynamics`. -/
def recoversAfterUnitFailure : Prop :=
  recoveringViabilityDynamics.viable 0 ∧
  ¬ recoveringViabilityDynamics.viable 1 ∧
  recoveringViabilityDynamics.viable 2

/-- **Minimality Witness 3 (`deadline_pillar_indispensable`, `0` axioms):**
Dropping antitone/irreversible viability loss yields a concrete `Type 0` `AbstractDynamics` that
fails at step `1` yet recovers at step `2`, so no threshold `k` characterizes `viable t ↔ t < k`. -/
theorem deadline_pillar_indispensable :
    recoversAfterUnitFailure ∧
    ¬ ∃ k : Nat, ∀ t : Nat, recoveringViabilityDynamics.viable t ↔ t < k := by
  have hRec : recoversAfterUnitFailure :=
    ⟨Or.inl rfl,
     fun h => match h with
       | .inl h0 => Nat.noConfusion h0
       | .inr h2 => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h2),
     Or.inr (Nat.le_refl 2)⟩
  have hNoCut : ¬ ∃ k : Nat, ∀ t : Nat, recoveringViabilityDynamics.viable t ↔ t < k := by
    intro ⟨k, hk⟩
    have h2Lt : 2 < k := (hk 2).mp hRec.2.2
    have h1Lt : 1 < k := Nat.lt_trans (Nat.lt_succ_self 1) h2Lt
    exact hRec.2.1 ((hk 1).mpr h1Lt)
  exact ⟨hRec, hNoCut⟩

/-- Witness 4 (`Type 0`): a trajectory property determined at `t = 0` has an exact `T = 0` prefix monitor. -/
def prefixDecidedTailProp (tr : Nat → Bool) : Prop :=
  tr 0 = true

/-- **Minimality Witness 4 (`prefix_pillar_indispensable`, `0` axioms):**
Dropping divergent prefix twins yields a concrete `Type 0` `AbstractDynamics` and `0`-prefix-closed
monitor that is simultaneously sound and complete for `prefixDecidedTailProp`. -/
theorem prefix_pillar_indispensable :
    Closed (fun a b => faithfulObsDynamics.obsPrefix 0 a = faithfulObsDynamics.obsPrefix 0 b)
      prefixDecidedTailProp ∧
    (∀ tr, prefixDecidedTailProp tr ↔ tr 0 = true) := by
  have hClosed : Closed
      (fun a b => faithfulObsDynamics.obsPrefix 0 a = faithfulObsDynamics.obsPrefix 0 b)
      prefixDecidedTailProp := by
    intro a ha b hPref
    have hEq : a 0 = b 0 := List.cons.inj hPref |>.1
    exact hEq.symm.trans ha
  exact ⟨hClosed, fun _ => Iff.rfl⟩

/-- Witness 5 (`Type 0`): a stance-coupled law that fixes `stance = true`. -/
def stanceCoupledLaw (D : AbstractDynamics Unit Unit Unit Bool) : Prop :=
  D.stance = true

/-- **Minimality Witness 5 (`stance_indep_pillar_indispensable`, `0` axioms):**
Dropping stance-invariance yields a concrete `Type 0` stance-coupled law that entails
`D.stance = true` and strictly violates `Becoming.Kernel.Modal.ParamIndep`. -/
theorem stance_indep_pillar_indispensable :
    (∀ D : AbstractDynamics Unit Unit Unit Bool, stanceCoupledLaw D → D.stance = true) ∧
    ¬ ParamIndep (fun (D : AbstractDynamics Unit Unit Unit Bool) (v : Bool) =>
      stanceCoupledLaw (D.withStance v)) := by
  let d₀ : AbstractDynamics Unit Unit Unit Bool :=
    { step := fun _ _ _ => True
      obs := fun _ => ()
      viable := fun _ => True
      stock := fun _ => 0
      stance := true }
  have hNotInd : ¬ ParamIndep (fun (D : AbstractDynamics Unit Unit Unit Bool) (v : Bool) =>
      stanceCoupledLaw (D.withStance v)) :=
    fun hInd => Bool.noConfusion (hInd d₀ true false rfl)
  exact ⟨fun _ h => h, hNotInd⟩

/-! ## Part B: Endogenous Scope Expansion × Four-Wall Cone Phase Law -/

set_option genInjectivity false in
/-- Structured comparison of widening a system's scope from a narrower `FourWallEnvelope`
(`narrow`, e.g. `evoCoreScope`) to a wider `FourWallEnvelope` (`wide`, e.g. `evoWideScope`)
sharing `floor` and `reserve`, where widening reduces coarse blindness and pooled external deficit
while increasing interface upkeep `ifaceDraw` and turnaround lag draw `lagSteps * lagRate`. -/
structure ScopeExpansionProfile where
  narrow : FourWallEnvelope
  wide : FourWallEnvelope
  sameFloor : wide.floor = narrow.floor
  sameReserve : wide.reserve = narrow.reserve
  baseViable : narrow.floor ≤ narrow.reserve
  coarseReduced : wide.coarseDraw ≤ narrow.coarseDraw
  pooledReduced : wide.pooledDeficit ≤ narrow.pooledDeficit
  ifaceExpanded : narrow.ifaceDraw ≤ wide.ifaceDraw
  lagExpanded : narrow.lagDraw ≤ wide.lagDraw

/-- Coverage & reciprocal-coupling gain achieved by widening scope:
reduction in `coarseDraw` plus reduction in `pooledDeficit`. -/
def ScopeExpansionProfile.coverageGain (P : ScopeExpansionProfile) : Nat :=
  (P.narrow.coarseDraw - P.wide.coarseDraw) + (P.narrow.pooledDeficit - P.wide.pooledDeficit)

/-- Coordination & turnaround upkeep added by widening scope:
increase in `ifaceDraw` plus increase in `lagSteps * lagRate`. -/
def ScopeExpansionProfile.coordinationAdded (P : ScopeExpansionProfile) : Nat :=
  (P.wide.ifaceDraw - P.narrow.ifaceDraw) + (P.wide.lagDraw - P.narrow.lagDraw)

/-- Exact paired-additive balance linking narrow and wide total four-wall draws without
requiring signed subtraction (`0` axioms). -/
theorem ScopeExpansionProfile.totalDraw_balance (P : ScopeExpansionProfile) :
    P.wide.totalDraw + P.coverageGain = P.narrow.totalDraw + P.coordinationAdded := by
  have hC : P.wide.coarseDraw + (P.narrow.coarseDraw - P.wide.coarseDraw) = P.narrow.coarseDraw :=
    Naturals.add_sub_of_le P.coarseReduced
  have hP : P.wide.pooledDeficit + (P.narrow.pooledDeficit - P.wide.pooledDeficit) =
      P.narrow.pooledDeficit :=
    Naturals.add_sub_of_le P.pooledReduced
  have hI : P.narrow.ifaceDraw + (P.wide.ifaceDraw - P.narrow.ifaceDraw) = P.wide.ifaceDraw :=
    Naturals.add_sub_of_le P.ifaceExpanded
  have hL : P.narrow.lagDraw + (P.wide.lagDraw - P.narrow.lagDraw) = P.wide.lagDraw :=
    Naturals.add_sub_of_le P.lagExpanded
  unfold FourWallEnvelope.totalDraw ScopeExpansionProfile.coverageGain
    ScopeExpansionProfile.coordinationAdded FourWallEnvelope.lagDraw at *
  have hLhs :
      (P.wide.coarseDraw + P.wide.ifaceDraw + P.wide.lagSteps * P.wide.lagRate + P.wide.pooledDeficit) +
          ((P.narrow.coarseDraw - P.wide.coarseDraw) + (P.narrow.pooledDeficit - P.wide.pooledDeficit)) =
        P.narrow.coarseDraw + P.wide.ifaceDraw + P.wide.lagSteps * P.wide.lagRate + P.narrow.pooledDeficit := by
    calc
      (P.wide.coarseDraw + P.wide.ifaceDraw + P.wide.lagSteps * P.wide.lagRate + P.wide.pooledDeficit) +
          ((P.narrow.coarseDraw - P.wide.coarseDraw) + (P.narrow.pooledDeficit - P.wide.pooledDeficit))
        = (P.wide.coarseDraw + P.wide.ifaceDraw + P.wide.lagSteps * P.wide.lagRate +
            (P.narrow.coarseDraw - P.wide.coarseDraw)) +
          (P.wide.pooledDeficit + (P.narrow.pooledDeficit - P.wide.pooledDeficit)) :=
            Nat.add_add_add_comm _ _ _ _
      _ = (P.wide.coarseDraw + P.wide.ifaceDraw + P.wide.lagSteps * P.wide.lagRate +
            (P.narrow.coarseDraw - P.wide.coarseDraw)) + P.narrow.pooledDeficit :=
            congrArg (_ + ·) hP
      _ = ((P.wide.coarseDraw + (P.narrow.coarseDraw - P.wide.coarseDraw)) +
            P.wide.ifaceDraw + P.wide.lagSteps * P.wide.lagRate) + P.narrow.pooledDeficit := by
            apply congrArg (· + P.narrow.pooledDeficit)
            rw [Nat.add_right_comm (P.wide.coarseDraw + P.wide.ifaceDraw)
                (P.wide.lagSteps * P.wide.lagRate) (P.narrow.coarseDraw - P.wide.coarseDraw),
              Nat.add_right_comm P.wide.coarseDraw P.wide.ifaceDraw
                (P.narrow.coarseDraw - P.wide.coarseDraw)]
      _ = P.narrow.coarseDraw + P.wide.ifaceDraw + P.wide.lagSteps * P.wide.lagRate +
            P.narrow.pooledDeficit := by
            rw [hC]
  have hRhs :
      (P.narrow.coarseDraw + P.narrow.ifaceDraw + P.narrow.lagSteps * P.narrow.lagRate + P.narrow.pooledDeficit) +
          ((P.wide.ifaceDraw - P.narrow.ifaceDraw) + (P.wide.lagSteps * P.wide.lagRate - P.narrow.lagSteps * P.narrow.lagRate)) =
        P.narrow.coarseDraw + P.wide.ifaceDraw + P.wide.lagSteps * P.wide.lagRate + P.narrow.pooledDeficit := by
    calc
      (P.narrow.coarseDraw + P.narrow.ifaceDraw + P.narrow.lagSteps * P.narrow.lagRate + P.narrow.pooledDeficit) +
          ((P.wide.ifaceDraw - P.narrow.ifaceDraw) + (P.wide.lagSteps * P.wide.lagRate - P.narrow.lagSteps * P.narrow.lagRate))
        = (P.narrow.coarseDraw + P.narrow.ifaceDraw + P.narrow.lagSteps * P.narrow.lagRate +
            ((P.wide.ifaceDraw - P.narrow.ifaceDraw) + (P.wide.lagSteps * P.wide.lagRate - P.narrow.lagSteps * P.narrow.lagRate))) +
          P.narrow.pooledDeficit :=
            Nat.add_right_comm _ P.narrow.pooledDeficit _
      _ = ((P.narrow.coarseDraw + (P.narrow.ifaceDraw + (P.wide.ifaceDraw - P.narrow.ifaceDraw))) +
            (P.narrow.lagSteps * P.narrow.lagRate + (P.wide.lagSteps * P.wide.lagRate - P.narrow.lagSteps * P.narrow.lagRate))) +
          P.narrow.pooledDeficit := by
            apply congrArg (· + P.narrow.pooledDeficit)
            rw [Nat.add_add_add_comm (P.narrow.coarseDraw + P.narrow.ifaceDraw)
                (P.narrow.lagSteps * P.narrow.lagRate)
                (P.wide.ifaceDraw - P.narrow.ifaceDraw)
                (P.wide.lagSteps * P.wide.lagRate - P.narrow.lagSteps * P.narrow.lagRate),
              Nat.add_assoc P.narrow.coarseDraw P.narrow.ifaceDraw
                (P.wide.ifaceDraw - P.narrow.ifaceDraw)]
      _ = P.narrow.coarseDraw + P.wide.ifaceDraw + P.wide.lagSteps * P.wide.lagRate +
            P.narrow.pooledDeficit := by
            rw [hI, hL]
  exact hLhs.trans hRhs.symm

theorem ScopeExpansionProfile.wide_headroom_eq (P : ScopeExpansionProfile) :
    P.wide.headroom = P.narrow.headroom :=
  (congrArg (· - P.wide.floor) P.sameReserve).trans
    (congrArg (P.narrow.reserve - ·) P.sameFloor)

theorem ScopeExpansionProfile.wide_baseViable (P : ScopeExpansionProfile) :
    P.wide.floor ≤ P.wide.reserve :=
  Eq.subst (motive := fun r => P.wide.floor ≤ r) P.sameReserve.symm
    (Eq.subst (motive := fun f => f ≤ P.narrow.reserve) P.sameFloor.symm P.baseViable)

/-- **Endogenous Scope Expansion × Four-Wall Phase Law (`scope_expansion_viable_iff_fourWall_headroom`, `0` axioms):**
Exact biconditional characterizing when widening scope from `P.narrow` (`S_narrow`) to `P.wide`
(`S_wide`) stays inside `FourWallEnvelope.withinEnvelope`: the narrow total draw plus added
interface upkeep and lag draw (`coordinationAdded`) fits inside reserve headroom plus the reductions
in coarse blindness and pooled external deficit (`coverageGain`). -/
theorem scope_expansion_viable_iff_fourWall_headroom (P : ScopeExpansionProfile) :
    P.wide.withinEnvelope ↔
      P.narrow.totalDraw + P.coordinationAdded ≤ P.narrow.headroom + P.coverageGain := by
  have hWideIff := unified_four_wall_totalDraw_le_headroom_iff P.wide P.wide_baseViable
  have hBal := P.totalDraw_balance
  have hHead := P.wide_headroom_eq
  constructor
  · intro hEnv
    have hLe : P.wide.totalDraw ≤ P.narrow.headroom :=
      Eq.subst (motive := fun h => P.wide.totalDraw ≤ h) hHead (hWideIff.mp hEnv)
    have hAdd : P.wide.totalDraw + P.coverageGain ≤ P.narrow.headroom + P.coverageGain :=
      Nat.add_le_add_right hLe P.coverageGain
    exact Eq.subst (motive := fun l => l ≤ P.narrow.headroom + P.coverageGain) hBal hAdd
  · intro hMargin
    have hAdd : P.wide.totalDraw + P.coverageGain ≤ P.narrow.headroom + P.coverageGain :=
      Eq.subst (motive := fun l => l ≤ P.narrow.headroom + P.coverageGain) hBal.symm hMargin
    have hLe : P.wide.totalDraw ≤ P.narrow.headroom :=
      le_of_add_le_add_right P.coverageGain hAdd
    exact hWideIff.mpr (Eq.subst (motive := fun h => P.wide.totalDraw ≤ h) hHead.symm hLe)

/-- **Slack-Form Scope Expansion Phase Law (`scope_expansion_slack_iff`, `0` axioms):**
When the narrower scope is already inside `FourWallEnvelope.withinEnvelope`, widening to `P.wide`
remains viable iff added interface + lag draw (`coordinationAdded`) does not exceed spare reserve
slack `(P.narrow.headroom - P.narrow.totalDraw)` plus `coverageGain`. -/
theorem scope_expansion_slack_iff (P : ScopeExpansionProfile) (hNarrow : P.narrow.withinEnvelope) :
    P.wide.withinEnvelope ↔
      P.coordinationAdded ≤ (P.narrow.headroom - P.narrow.totalDraw) + P.coverageGain := by
  have hNarrowLe : P.narrow.totalDraw ≤ P.narrow.headroom :=
    (unified_four_wall_totalDraw_le_headroom_iff P.narrow P.baseViable).mp hNarrow
  have hDecomp : P.narrow.totalDraw + ((P.narrow.headroom - P.narrow.totalDraw) + P.coverageGain) =
      P.narrow.headroom + P.coverageGain :=
    (Nat.add_assoc P.narrow.totalDraw (P.narrow.headroom - P.narrow.totalDraw) P.coverageGain).symm.trans
      (congrArg (· + P.coverageGain) (Naturals.add_sub_of_le hNarrowLe))
  refine (scope_expansion_viable_iff_fourWall_headroom P).trans ?_
  constructor
  · intro hLe
    have h1 : P.narrow.totalDraw + P.coordinationAdded ≤
        P.narrow.totalDraw + ((P.narrow.headroom - P.narrow.totalDraw) + P.coverageGain) :=
      Eq.subst (motive := fun r => P.narrow.totalDraw + P.coordinationAdded ≤ r) hDecomp.symm hLe
    exact Naturals.le_of_add_le_add_left h1
  · intro hSlack
    have h1 : P.narrow.totalDraw + P.coordinationAdded ≤
        P.narrow.totalDraw + ((P.narrow.headroom - P.narrow.totalDraw) + P.coverageGain) :=
      Nat.add_le_add_left hSlack P.narrow.totalDraw
    exact Eq.subst (motive := fun r => P.narrow.totalDraw + P.coordinationAdded ≤ r) hDecomp h1

/-- **Zero-Coarse-Blindness Overstretch Wall (`zero_coarse_still_breaches_when_iface_lag_exceed_headroom`, `0` axioms):**
Even when widening scope eliminates coarse blindness completely (`E.coarseDraw = 0`), exceeding
reserve headroom through `ifaceDraw + lagSteps * lagRate` breaches `FourWallEnvelope.withinEnvelope`
and drives `remainingReserve` strictly below `floor`. -/
theorem zero_coarse_still_breaches_when_iface_lag_exceed_headroom (E : FourWallEnvelope)
    (hPos : 0 < E.floor) (hInit : E.floor ≤ E.reserve)
    (hExceed : E.headroom < E.ifaceDraw + E.lagSteps * E.lagRate) :
    ¬ E.withinEnvelope ∧ E.remainingReserve < E.floor := by
  have hTotGe : E.ifaceDraw + E.lagSteps * E.lagRate ≤ E.totalDraw := by
    unfold FourWallEnvelope.totalDraw
    exact Nat.le_trans
      (Nat.add_le_add_right (Nat.le_add_left E.ifaceDraw E.coarseDraw) (E.lagSteps * E.lagRate))
      (Nat.le_add_right _ E.pooledDeficit)
  exact breach_from_headroom_exceeded E hPos hInit (Nat.lt_of_lt_of_le hExceed hTotGe)

/-- **Overstretch Lag Exceeds Deadline Cut (`overstretched_scope_lag_exceeds_cutAt`, `0` axioms):**
Whenever widened coordination lag `wide.lagSteps = t + δ` meets or exceeds the `Becoming.CutAt`
deadline of `lagReserveViable wide`, the widened envelope is breached via
`BipolarOpenTower.FourWall.lag_late_turnaround_breaches_cutAt`. -/
theorem overstretched_scope_lag_exceeds_cutAt (P : ScopeExpansionProfile)
    (hPos : 0 < P.narrow.floor)
    {N t δ : Nat} (cut : CutAt (lagReserveViable P.wide) N)
    (hSteps : P.wide.lagSteps = t + δ) (hLate : N ≤ t + δ) :
    ¬ P.wide.withinEnvelope :=
  lag_late_turnaround_breaches_cutAt P.wide
    (Eq.subst (motive := fun f => 0 < f) P.sameFloor.symm hPos)
    P.wide_baseViable cut hSteps hLate

/-! ### Constructive Overstretched-Scope (`盲善`) Witnesses Joined to `EvoNode` Scopes -/

/-- Narrow-scope envelope attached to `evoCoreScope` (`{.center, .localFeeder}`):
`headroom = 20 - 10 = 10`, `totalDraw = 4 + 1 + 1*1 + 2 = 8 ≤ 10` (viable). -/
def narrowCoreScopeEnvelope : FourWallEnvelope where
  floor := 10
  reserve := 20
  coarseDraw := 4
  ifaceDraw := 1
  lagSteps := 1
  lagRate := 1
  pooledDeficit := 2

/-- Interface-overstretched wide-scope envelope (`evoWideScope`): lowers `coarseDraw` to `0` and
`pooledDeficit` to `1`, yet `ifaceDraw = 9` drives `totalDraw = 11 > 10`. -/
def wideIfaceOverstretchEnvelope : FourWallEnvelope where
  floor := 10
  reserve := 20
  coarseDraw := 0
  ifaceDraw := 9
  lagSteps := 1
  lagRate := 1
  pooledDeficit := 1

/-- Lag-overstretched wide-scope envelope (`evoWideScope`): lowers `coarseDraw` to `0` and
`pooledDeficit` to `1`, yet `lagSteps * lagRate = 4 * 2 = 8` drives `totalDraw = 11 > 10`. -/
def wideLagOverstretchEnvelope : FourWallEnvelope where
  floor := 10
  reserve := 20
  coarseDraw := 0
  ifaceDraw := 2
  lagSteps := 4
  lagRate := 2
  pooledDeficit := 1

/-- Scope-indexed assignment mapping `Item12ScopePhaseBoundary.EndogenousCouplingEvolution`
scopes (`evoCoreScope` vs `evoWideScope`) to `FourWallEnvelope`s under interface overstretch. -/
def evoScopeIfaceEnvelope (scope : EvoNode → Bool) : FourWallEnvelope :=
  match scope .ext with
  | false => narrowCoreScopeEnvelope
  | true => wideIfaceOverstretchEnvelope

/-- Scope-indexed assignment mapping `evoCoreScope` vs `evoWideScope` under lag overstretch. -/
def evoScopeLagEnvelope (scope : EvoNode → Bool) : FourWallEnvelope :=
  match scope .ext with
  | false => narrowCoreScopeEnvelope
  | true => wideLagOverstretchEnvelope

/-- Compact predicate for an overstretched scope expansion (`盲善`): the narrow scope is viable,
the widened scope lowers `coarseDraw` to `0`, yet breaches `FourWallEnvelope` below `floor`. -/
def OverstretchedScopeBreach (narrow wide : FourWallEnvelope) : Prop :=
  narrow.withinEnvelope ∧
  wide.coarseDraw = 0 ∧
  ¬ wide.withinEnvelope ∧
  wide.remainingReserve < wide.floor

/-- Concrete `ScopeExpansionProfile` witnessing interface-wall overstretch from `evoCoreScope` to `evoWideScope`. -/
def ifaceOverstretchProfile : ScopeExpansionProfile where
  narrow := evoScopeIfaceEnvelope evoCoreScope
  wide := evoScopeIfaceEnvelope evoWideScope
  sameFloor := rfl
  sameReserve := rfl
  baseViable := Nat.le_add_right 10 10
  coarseReduced := Nat.zero_le 4
  pooledReduced := Nat.le_succ 1
  ifaceExpanded := Nat.succ_le_succ (Nat.zero_le 8)
  lagExpanded := Nat.le_refl 1

/-- Concrete `ScopeExpansionProfile` witnessing lag-wall overstretch from `evoCoreScope` to `evoWideScope`. -/
def lagOverstretchProfile : ScopeExpansionProfile where
  narrow := evoScopeLagEnvelope evoCoreScope
  wide := evoScopeLagEnvelope evoWideScope
  sameFloor := rfl
  sameReserve := rfl
  baseViable := Nat.le_add_right 10 10
  coarseReduced := Nat.zero_le 4
  pooledReduced := Nat.le_succ 1
  ifaceExpanded := Nat.le_succ 1
  lagExpanded := Nat.succ_le_succ (Nat.zero_le 7)

/-- **Overstretched Scope Phase-Boundary Witness (`overstretched_scope_breaches_iface_or_lag_wall`, `0` axioms):**
Exhibits two concrete `evoCoreScope → evoWideScope` expansions where widening lowers `coarseDraw`
to `0` (eliminating coarse blindness) yet still breaches `FourWallEnvelope.withinEnvelope` and
drives `remainingReserve < floor`—first via `ifaceDraw`, second via `lagSteps * lagRate`. -/
theorem overstretched_scope_breaches_iface_or_lag_wall :
    OverstretchedScopeBreach (evoScopeIfaceEnvelope evoCoreScope) (evoScopeIfaceEnvelope evoWideScope) ∧
    OverstretchedScopeBreach (evoScopeLagEnvelope evoCoreScope) (evoScopeLagEnvelope evoWideScope) := by
  have hNarrow : narrowCoreScopeEnvelope.withinEnvelope :=
    Nat.le_trans (Nat.le_succ 18) (Nat.le_succ 19)
  have hIfaceExceed : wideIfaceOverstretchEnvelope.headroom < wideIfaceOverstretchEnvelope.totalDraw :=
    Nat.lt_succ_self 10
  have hIfaceBr := breach_from_headroom_exceeded wideIfaceOverstretchEnvelope
    (Nat.succ_pos 9) (Nat.le_add_right 10 10) hIfaceExceed
  have hLagExceed : wideLagOverstretchEnvelope.headroom < wideLagOverstretchEnvelope.totalDraw :=
    Nat.lt_succ_self 10
  have hLagBr := breach_from_headroom_exceeded wideLagOverstretchEnvelope
    (Nat.succ_pos 9) (Nat.le_add_right 10 10) hLagExceed
  exact ⟨⟨hNarrow, rfl, hIfaceBr.1, hIfaceBr.2⟩, ⟨hNarrow, rfl, hLagBr.1, hLagBr.2⟩⟩

/-- Horizon-1 endogenous scope of `severedTrapFormation wallTrapWitnessModel`. -/
def severedTrapEndoScope (_ : Unit) (_ : Nat) (x : EvoNode) : Prop :=
  x ∈ (severedTrapFormation wallTrapWitnessModel).items ∧
  (severedTrapFormation wallTrapWitnessModel).EndoRelevantAt 1 x

/-- Horizon-1 endogenous scope of `coupledTrapFormation wallTrapWitnessModel`. -/
def coupledTrapEndoScope (_ : Unit) (_ : Nat) (x : EvoNode) : Prop :=
  x ∈ (coupledTrapFormation wallTrapWitnessModel).items ∧
  (coupledTrapFormation wallTrapWitnessModel).EndoRelevantAt 1 x

/-- **Opening #1 × Opening #4 Joint Phase Split (`wide_scope_coupling_vs_fourWall_phase_split`, `0` axioms):**
Pairs strict endogenous scope widening (`EvaluativeIndependence.ScopeLt` from
`Item12ScopePhaseBoundary.EndogenousCouplingEvolution.endogenous_decoupling_wall_building_trap`)
with the four-wall overstretch breach of `ifaceOverstretchProfile.wide`, demonstrating that
endogenous scope widening alone does not guarantee staying inside `FourWallEnvelope`. -/
theorem wide_scope_coupling_vs_fourWall_phase_split :
    EvaluativeIndependence.ScopeLt severedTrapEndoScope coupledTrapEndoScope ∧
    ¬ ifaceOverstretchProfile.wide.withinEnvelope :=
  ⟨(endogenous_decoupling_wall_building_trap wallTrapWitnessModel).2.2,
   overstretched_scope_breaches_iface_or_lag_wall.1.2.2.1⟩

end UnificationFrontiers.RelationalNecessity
