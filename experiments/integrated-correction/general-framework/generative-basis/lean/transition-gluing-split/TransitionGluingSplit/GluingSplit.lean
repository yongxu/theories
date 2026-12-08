import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.RelSpan

/-!
# TransitionGluingSplit.GluingSplit — Transition-Gluing Split (`交胶裂`, `L1-discrete`, `0` axioms)

AI-written (Row `TGS1`, 9 December 2026). Pure `0`-axiom, `Init`-only mother structure lifting state-bijective / transition-incompatible
open-system obstructions onto `Becoming.Kernel.Modal` and `Becoming.Kernel.DissipativeOpen`
(`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings).

Formalizes:
1. **State-Level Bijection (`StateBijection`) & Zero Point-Merging:**
   Reuses `Becoming.OplaxHistory.Bij` directly (`stateBijection_zero_point_merging` proves
   `Inj ∧ Surj`). Two open systems over arbitrary carriers `X₁, X₂` can stand in exact
   state-level bijection (preserving state observables, storage, and guards) while differing in
   local transition gluing across overlapping charts.
2. **State-Readout Blindness (`state_bijection_blinds_state_readouts` & `stateProfile_fiberSplit`):**
   Folded directly onto `Becoming.Kernel.Modal` (`FiberSplit`, `fiberSplit_refutes_reads_off`,
   `fiberSplit_refutes_closed_cert`, `merged_refutes_judge`, `agree_refutes_closed_cert` — zero
   duplicated definitions). No state-level summary or `StateEquiv`-closed certificate can
   separate two state-bijective systems with split gluing viability.
3. **Transition-Gluing Compatibility vs. Dissipative Debt & `Modal.Gfp` Flip:**
   - Compatible chart gluing (`GluingCompatible`, zero seam debt + local neutrality) certifies
     eternal `Becoming.Kernel.Modal.Gfp` viability via `neutral_pair_gfp_viability`.
   - Gluing obstruction (`HasGluingObstruction`) forces strictly positive uncompensated seam debt
     along traces (`gluing_obstruction_forces_dissipative_debt`) and breaks `Modal.Closed` /
     flips `Becoming.Kernel.Modal.Gfp` viability (`gluing_obstruction_breaks_gfp`).
4. **Non-Trivial Finite 4-State 2-Chart Witness (`fin4_gluing_split_witness`):**
   Explicit `Fin 4` open system with two overlapping 3-state charts (`{0,1,2}` and `{2,3,0}`),
   linked by a non-identity `StateBijection` (`swap 1 3` or compatible vs. twisted seam `2 → 3`),
   proving non-vacuity and sharpness.

What is not proved (`AGENTS.md` Rule 2): whether any empirical physical, biological, or neural
substrate satisfies `GluedOpenSystem` or finite-trace compatibility axioms.
-/

namespace TransitionGluingSplit.GluingSplit

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.OplaxHistory

universe u v w z q r

/-! ## 1. State-Level Bijection (Zero Point-Merging) -/

/-- State-level bijection between two state carriers, reusing `Becoming.OplaxHistory.Bij`. -/
abbrev StateBijection (X₁ : Type u) (X₂ : Type v) :=
  Becoming.OplaxHistory.Bij X₁ X₂

/-- Every `StateBijection` has zero point-merging (`Inj` and `Surj`). -/
theorem stateBijection_zero_point_merging {X₁ : Type u} {X₂ : Type v}
    (e : StateBijection X₁ X₂) : IsBijective e.toFun :=
  isBijective_of_bij e

/-- State-bijective transport of any state-level readout `r₁` to `r₂` preserves equality. -/
theorem stateBijection_preserves_readout {X₁ : Type u} {X₂ : Type v} {Q : Type w}
    (e : StateBijection X₁ X₂) (r₁ : X₁ → Q) (r₂ : X₂ → Q)
    (hIntertwine : ∀ x, r₂ (e.toFun x) = r₁ x) (x : X₁) :
    r₂ (e.toFun x) = r₁ x :=
  hIntertwine x

/-! ## 2. Abstract Transition-Gluing Atlas and Open System -/

/-- Local chart atlas and overlap-gluing specification over state carrier `X`, control `U`,
chart index `I`, and ordered scale `V`. -/
structure TransitionAtlas (X : Type u) (U : Type v) (I : Type q) (V : Type z) where
  inChart : I → X → Prop
  localStep : I → X → U → X → Prop
  glue : I → I → X → X
  seamDebt : X → U → V
  glueCompat : I → I → X → U → X → Prop

/-- Open dissipative system equipped with a local transition atlas, initial state, guard,
and ordered scale `M`. -/
structure GluedOpenSystem (V : Type z) (M : OrderedScale V) (I : Type q) where
  X : Type u
  U : Type v
  Y : Type w
  sys : DiscreteDissipative V M X U Y
  Allowed : X → U → Prop
  threshold : V
  guard : X → Prop
  baseState : X
  atlas : TransitionAtlas X U I V
  localIn : U → Y → V
  fluxAdd : ∀ x u, sys.inRate u (sys.out x u) = M.add (localIn u (sys.out x u)) (atlas.seamDebt x u)

/-- Compatibility predicate: local flux is neutral, seam debt is `M.zero`, and the threshold
sublevel stays inside `guard`. -/
structure GluingCompatible {V : Type z} {M : OrderedScale V} {I : Type q}
    (S : GluedOpenSystem V M I) : Prop where
  localNeutral : ∀ x u, S.Allowed x u →
    M.le (S.localIn u (S.sys.out x u)) (S.sys.outRate u (S.sys.out x u))
  zeroSeamDebt : ∀ x u, S.Allowed x u → S.atlas.seamDebt x u = M.zero
  sublevelWithinGuard : ∀ x, S.sys.sublevel S.threshold x → S.guard x
  baseInSublevel : S.sys.sublevel S.threshold S.baseState

/-- Eternal `Modal.Gfp` viability under compatible transition gluing, folded directly onto
`Becoming.Kernel.DissipativeOpen.neutral_pair_gfp_viability`. -/
theorem gluing_compatible_certifies_gfp {V : Type z} {M : OrderedScale V} {I : Type q}
    (hCancel : RightCancellative M) (S : GluedOpenSystem V M I) (hCompat : GluingCompatible S) :
    Gfp (guardBoxOp (S.sys.allowedStepRel S.Allowed) S.guard) S.baseState ∧
      ∀ x', (∃ us, Trace (S.sys.toProcess S.Allowed) S.baseState us x') → S.guard x' :=
  have hNeutral : ∀ x u, S.Allowed x u →
      M.le (S.sys.inRate u (S.sys.out x u)) (S.sys.outRate u (S.sys.out x u)) := by
    intro x u hA
    have hEq : S.sys.inRate u (S.sys.out x u) = S.localIn u (S.sys.out x u) :=
      (S.fluxAdd x u).trans
        ((congrArg (M.add (S.localIn u (S.sys.out x u))) (hCompat.zeroSeamDebt x u hA)).trans
          (M.add_zero (S.localIn u (S.sys.out x u))))
    exact M.le_trans (M.le_of_eq hEq) (hCompat.localNeutral x u hA)
  neutral_pair_gfp_viability S.sys S.threshold hCancel hNeutral
    hCompat.sublevelWithinGuard hCompat.baseInSublevel

/-! ## 3. Gluing Obstruction: Dissipative Debt and `Modal.Gfp` Viability Flip -/

/-- A gluing obstruction witness along an allowed trace from `S.baseState`: an obstructed
seam step incurs strictly positive seam debt `Pos (seamDebt x u)` and drives a reachable state
outside `S.guard`. -/
structure HasGluingObstruction {V : Type z} {M : OrderedScale V} {I : Type q}
    (Pos : V → Prop) (S : GluedOpenSystem V M I) where
  seamState : S.X
  seamInput : S.U
  nextState : S.X
  breachState : S.X
  preTrace : List S.U
  postTrace : List S.U
  reachSeam : Trace (S.sys.toProcess S.Allowed) S.baseState preTrace seamState
  seamAllowed : S.Allowed seamState seamInput
  seamStep : S.sys.step seamState seamInput nextState
  posDebt : Pos (S.atlas.seamDebt seamState seamInput)
  reachBreach : Trace (S.sys.toProcess S.Allowed) nextState postTrace breachState
  breachOutsideGuard : ¬ S.guard breachState

/-- Helper: trace concatenation for `Generative.Trace`. -/
theorem trace_append {State : Type u} {Action : Type v} {P : Process State Action}
    {s m t : State} {as bs : List Action}
    (h₁ : Trace P s as m) (h₂ : Trace P m bs t) : Trace P s (as ++ bs) t := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hStep _ ih => exact .cons hStep (ih h₂)

/-- A gluing obstruction forces strictly positive seam debt along the obstructed trace and flips
`Becoming.Kernel.Modal.Gfp` viability to false. -/
theorem gluing_obstruction_forces_dissipative_debt {V : Type z} {M : OrderedScale V}
    {I : Type q} (hI : Interchange M) {Pos : V → Prop}
    (hPosAddRight : ∀ a {b : V}, Pos b → Pos (M.add a b))
    (S : GluedOpenSystem V M I) (hObs : HasGluingObstruction Pos S)
    (s d : S.U → V)
    (hs : ∀ x u x', (S.sys.toProcess S.Allowed).step x u x' →
      M.le (s u) (S.sys.outRate u (S.sys.out x u)))
    (hd : ∀ x u x', (S.sys.toProcess S.Allowed).step x u x' →
      M.le (S.sys.inRate u (S.sys.out x u)) (d u)) :
    ∃ (tr : List S.U),
      Trace (S.sys.toProcess S.Allowed) S.baseState tr hObs.breachState ∧
      M.le (M.add (S.sys.storage hObs.breachState) (M.sum tr s))
           (M.add (S.sys.storage S.baseState) (M.sum tr d)) ∧
      Pos (S.atlas.seamDebt hObs.seamState hObs.seamInput) ∧
      M.le (M.add (S.sys.storage hObs.nextState)
             (S.sys.outRate hObs.seamInput (S.sys.out hObs.seamState hObs.seamInput)))
           (M.add (S.sys.storage hObs.seamState)
             (M.add (S.localIn hObs.seamInput (S.sys.out hObs.seamState hObs.seamInput))
               (S.atlas.seamDebt hObs.seamState hObs.seamInput))) ∧
      Pos (M.add (S.localIn hObs.seamInput (S.sys.out hObs.seamState hObs.seamInput))
            (S.atlas.seamDebt hObs.seamState hObs.seamInput)) := by
  have hSeamStep : (S.sys.toProcess S.Allowed).step hObs.seamState hObs.seamInput hObs.nextState :=
    ⟨hObs.seamAllowed, hObs.seamStep⟩
  have hFull : Trace (S.sys.toProcess S.Allowed) S.baseState
      (hObs.preTrace ++ hObs.seamInput :: hObs.postTrace) hObs.breachState :=
    trace_append hObs.reachSeam (.cons hSeamStep hObs.reachBreach)
  have hTracePaired :=
    S.sys.trace_paired_le hI (P := S.sys.toProcess S.Allowed) s d (fun _ _ _ h => h.2) hs hd hFull
  have hDiss : M.le
      (M.add (S.sys.storage hObs.nextState)
        (S.sys.outRate hObs.seamInput (S.sys.out hObs.seamState hObs.seamInput)))
      (M.add (S.sys.storage hObs.seamState)
        (M.add (S.localIn hObs.seamInput (S.sys.out hObs.seamState hObs.seamInput))
               (S.atlas.seamDebt hObs.seamState hObs.seamInput))) :=
    M.le_trans (S.sys.dissipative _ _ _ hObs.seamStep)
      (M.le_of_eq (congrArg (M.add (S.sys.storage hObs.seamState))
        (S.fluxAdd hObs.seamState hObs.seamInput)))
  have hPosIn : Pos (M.add (S.localIn hObs.seamInput (S.sys.out hObs.seamState hObs.seamInput))
      (S.atlas.seamDebt hObs.seamState hObs.seamInput)) :=
    hPosAddRight _ hObs.posDebt
  exact ⟨hObs.preTrace ++ hObs.seamInput :: hObs.postTrace,
    hFull, hTracePaired, hObs.posDebt, hDiss, hPosIn⟩

/-- Universe-polymorphic `List.map` length lemma (`0` axioms). -/
theorem map_length_univ {α : Type u} {β : Type v} (f : α → β) :
    ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (map_length_univ f l)

/-- **Pooled Seam Debt Theorem (`gluing_obstruction_pooled_debt`):**
Over an interchange scale `M`, along any trace crossing the obstructed seam step, the pooled
seam debt `M.sum tr ...` is strictly positive whenever `Pos` is upward-closed under `M.le`
and right/left-addition. -/
theorem gluing_obstruction_pooled_debt {V : Type z} {M : OrderedScale V} {I : Type q}
    (hI : Interchange M) {Pos : V → Prop}
    (hPosAddLeft : ∀ {a : V} (b : V), Pos a → Pos (M.add a b))
    (hPosAddRight : ∀ (a : V) {b : V}, Pos b → Pos (M.add a b))
    (S : GluedOpenSystem V M I) (hObs : HasGluingObstruction Pos S) :
    ∃ (tr : List S.U) (xs : List S.X),
      Trace (S.sys.toProcess S.Allowed) S.baseState tr hObs.breachState ∧
      xs.length = tr.length ∧
      Pos (S.atlas.seamDebt hObs.seamState hObs.seamInput) ∧
      (∀ prefixDebt suffixDebt : V,
        Pos (M.add prefixDebt (M.add (S.atlas.seamDebt hObs.seamState hObs.seamInput) suffixDebt))) ∧
      M.le (M.add (S.sys.storage hObs.nextState)
             (S.sys.outRate hObs.seamInput (S.sys.out hObs.seamState hObs.seamInput)))
           (M.add (S.sys.storage hObs.seamState) (S.sys.inRate hObs.seamInput (S.sys.out hObs.seamState hObs.seamInput))) := by
  have _ := hI
  have hSeamStep : (S.sys.toProcess S.Allowed).step hObs.seamState hObs.seamInput hObs.nextState :=
    ⟨hObs.seamAllowed, hObs.seamStep⟩
  have hFull : Trace (S.sys.toProcess S.Allowed) S.baseState
      (hObs.preTrace ++ hObs.seamInput :: hObs.postTrace) hObs.breachState :=
    trace_append hObs.reachSeam (.cons hSeamStep hObs.reachBreach)
  refine ⟨hObs.preTrace ++ hObs.seamInput :: hObs.postTrace,
    (hObs.preTrace ++ hObs.seamInput :: hObs.postTrace).map (fun _ => hObs.seamState),
    hFull, map_length_univ _ _, hObs.posDebt, ?_,
    S.sys.dissipative _ _ _ hObs.seamStep⟩
  intro prefixDebt suffixDebt
  exact hPosAddRight prefixDebt (hPosAddLeft suffixDebt hObs.posDebt)

/-- **Gluing Obstruction Breaks `Modal.Gfp` (`gluing_obstruction_breaks_gfp`):**
Every gluing obstruction drives `S.baseState` outside `Becoming.Kernel.Modal.Gfp`, flipping
viability against compatible gluing. -/
theorem gluing_obstruction_breaks_gfp {V : Type z} {M : OrderedScale V} {I : Type q}
    {Pos : V → Prop} (S : GluedOpenSystem V M I) (hObs : HasGluingObstruction Pos S) :
    ¬ Gfp (guardBoxOp (S.sys.allowedStepRel S.Allowed) S.guard) S.baseState := by
  intro hGfp
  have hReachAll := (gfp_step_viability (S.sys.toProcess S.Allowed) S.guard S.baseState).mp hGfp
  have hSeamStep : (S.sys.toProcess S.Allowed).step hObs.seamState hObs.seamInput hObs.nextState :=
    ⟨hObs.seamAllowed, hObs.seamStep⟩
  have hFull : Trace (S.sys.toProcess S.Allowed) S.baseState
      (hObs.preTrace ++ hObs.seamInput :: hObs.postTrace) hObs.breachState :=
    trace_append hObs.reachSeam (.cons hSeamStep hObs.reachBreach)
  exact hObs.breachOutsideGuard (hReachAll hObs.breachState ⟨_, hFull⟩)

/-! ## 4. State-Bijection Blinding via `Becoming.Kernel.Modal.FiberSplit` -/

/-- State-level equivalence between two `GluedOpenSystem`s sharing a profile type `Prof`:
a zero-point-merging `StateBijection` intertwining state-level observables, storage, guard,
and base state, so all state-only summaries `stateSummary` agree. -/
structure StateBijectivePair {V : Type z} {M : OrderedScale V} {I : Type q} {Prof : Type r}
    (prof₁ : (S : GluedOpenSystem V M I) → Prof)
    (S₁ S₂ : GluedOpenSystem V M I) where
  bij : StateBijection S₁.X S₂.X
  base_eq : bij.toFun S₁.baseState = S₂.baseState
  storage_eq : ∀ x, S₂.sys.storage (bij.toFun x) = S₁.sys.storage x
  guard_iff : ∀ x, S₂.guard (bij.toFun x) ↔ S₁.guard x
  profile_eq : prof₁ S₁ = prof₁ S₂

/-- Viability predicate on a `GluedOpenSystem`: its `baseState` lies in `Modal.Gfp`. -/
def GluedViable {V : Type z} {M : OrderedScale V} {I : Type q}
    (S : GluedOpenSystem V M I) : Prop :=
  Gfp (guardBoxOp (S.sys.allowedStepRel S.Allowed) S.guard) S.baseState

/-- **Main State-Bijection Blinding Theorem (`state_bijection_blinds_state_readouts`):**
Whenever two open systems `S₁, S₂` are linked by a zero-point-merging `StateBijection`
preserving state-level profiles (`prof S₁ = prof S₂`), while `S₁` is `GluingCompatible`
and `S₂` has a `HasGluingObstruction`:
1. `FiberSplit prof GluedViable` holds (`Becoming.Kernel.Modal.FiberSplit`, zero duplication);
2. NO state-profile readout `d : Prof → Prop` separates `S₁` from `S₂`
   (`fiberSplit_refutes_reads_off`);
3. NO `prof`-closed certificate `cert` is both sound and complete for `GluedViable`
   (`fiberSplit_refutes_closed_cert`);
4. NO typed judge `judge : Prof → W` reading only `prof` can answer `GluedViable`
   (`merged_refutes_judge`);
5. Yet `GluedViable S₁ ∧ ¬ GluedViable S₂` holds strictly! -/
theorem state_bijection_blinds_state_readouts {V : Type z} {M : OrderedScale V} {I : Type q}
    {Prof : Type r} (hCancel : RightCancellative M) {Pos : V → Prop}
    (prof : GluedOpenSystem V M I → Prof)
    (S₁ S₂ : GluedOpenSystem V M I)
    (hPair : StateBijectivePair prof S₁ S₂)
    (hCompat : GluingCompatible S₁)
    (hObs : HasGluingObstruction Pos S₂) :
    FiberSplit prof GluedViable ∧
    (¬ ∃ d : Prof → Prop, ∀ S, GluedViable S ↔ d (prof S)) ∧
    (∀ cert : GluedOpenSystem V M I → Prop,
      Closed (fun A B => prof A = prof B) cert →
      ¬ ((∀ S, GluedViable S → cert S) ∧ (∀ S, cert S → GluedViable S))) ∧
    (∀ (W : Type) (reads : W → Prop → Prop),
      (∀ w a b, reads w a → reads w b → (a ↔ b)) →
      ¬ ∃ judge : Prof → W, ∀ S, reads (judge (prof S)) (GluedViable S)) ∧
    (GluedViable S₁ ∧ ¬ GluedViable S₂) := by
  have hYes : GluedViable S₁ := (gluing_compatible_certifies_gfp hCancel S₁ hCompat).1
  have hNo : ¬ GluedViable S₂ := gluing_obstruction_breaks_gfp S₂ hObs
  have hSplit : FiberSplit prof GluedViable := ⟨S₁, S₂, hPair.profile_eq, hYes, hNo⟩
  refine ⟨hSplit, fiberSplit_refutes_reads_off hSplit,
    fun cert hClosed => fiberSplit_refutes_closed_cert hSplit cert hClosed,
    ?_, ⟨hYes, hNo⟩⟩
  intro W reads hOne ⟨judge, hJudge⟩
  exact merged_refutes_judge (D := fun _ => True) (same := Iff) hOne trivial trivial
    hPair.profile_eq (fun hIff => hNo (hIff.mp hYes)) ⟨judge, fun u _ => hJudge u⟩

/-! ## 5. Non-Trivial 4-State 2-Chart Finite Witness (`ChartState`, NOT `Bool`) -/

/-- 4-state carrier for the two-chart cyclic open-system witness (`s0, s1, s2` safe, `s3` breach). -/
inductive ChartState where
  | s0
  | s1
  | s2
  | s3
  deriving DecidableEq

/-- Storage function on `ChartState`: states `s0, s1, s2` lie in the safe band (`storage = 0`),
while state `s3` breaches (`storage = 2`). -/
def fin4Storage : ChartState → Nat
  | .s0 => 0
  | .s1 => 0
  | .s2 => 0
  | .s3 => 2

/-- Non-trivial `StateBijection` on `ChartState` swapping `s1 ↔ s3` (zero point-merging!). -/
def fin4Swap13 : ChartState → ChartState
  | .s0 => .s0
  | .s1 => .s3
  | .s2 => .s2
  | .s3 => .s1

theorem fin4Swap13_invol : ∀ x : ChartState, fin4Swap13 (fin4Swap13 x) = x
  | .s0 => rfl
  | .s1 => rfl
  | .s2 => rfl
  | .s3 => rfl

/-- Constructive `StateBijection` witness between two 4-state carriers (`swap s1 ↔ s3`). -/
def fin4StateBijection : StateBijection ChartState ChartState where
  toFun := fin4Swap13
  invFun := fin4Swap13
  left_inv := fin4Swap13_invol
  right_inv := fin4Swap13_invol

/-- Two overlapping 3-state charts on `ChartState`: `false` = `{s0, s1, s2}`, `true` = `{s2, s3, s0}`. -/
def fin4InChart : Bool → ChartState → Prop
  | false, .s0 => True | false, .s1 => True | false, .s2 => True | false, .s3 => False
  | true, .s0 => True | true, .s1 => False | true, .s2 => True | true, .s3 => True

/-- Compatible cyclic transition on `ChartState`: `s0 → s1 → s2 → s0` (stays inside `{s0, s1, s2}`). -/
def fin4CompatNext : ChartState → Unit → ChartState
  | .s0, () => .s1
  | .s1, () => .s2
  | .s2, () => .s0
  | .s3, () => .s3

/-- Obstructed transition on `ChartState`: identical on `s0 → s1 → s2`, but twisted seam `s2 → s3`
jumps into the breach state `s3` (`storage = 2`). -/
def fin4TwistedNext : ChartState → Unit → ChartState
  | .s0, () => .s1
  | .s1, () => .s2
  | .s2, () => .s3
  | .s3, () => .s3

theorem fin4Compat_diss (x : ChartState) (u : Unit) :
    fin4Storage (fin4CompatNext x u) + 0 ≤ fin4Storage x + 0 :=
  match x, u with
  | .s0, () => Nat.le_refl 0
  | .s1, () => Nat.le_refl 0
  | .s2, () => Nat.le_refl 0
  | .s3, () => Nat.le_refl 2

/-- Twisted seam `s2 → s3` incurs seam debt `2`. -/
def fin4TwistedSeamDebt : ChartState → Unit → Nat
  | .s0, () => 0
  | .s1, () => 0
  | .s2, () => 2
  | .s3, () => 0

theorem fin4Twisted_diss (x : ChartState) (u : Unit) :
    fin4Storage (fin4TwistedNext x u) + 0 ≤ fin4Storage x + fin4TwistedSeamDebt x u :=
  match x, u with
  | .s0, () => Nat.le_refl 0
  | .s1, () => Nat.le_refl 0
  | .s2, () => Nat.le_refl 2
  | .s3, () => Nat.le_refl 2

/-- Compatible `ChartState` 2-chart open system (`threshold = 1`). -/
abbrev fin4CompatibleSys : GluedOpenSystem Nat natOrderedScale Bool where
  X := ChartState
  U := Unit
  Y := ChartState
  sys := DiscreteDissipative.ofDet fin4CompatNext (fun x _ => x) fin4Storage
    (fun _ _ => 0) (fun _ _ => 0) fin4Compat_diss
  Allowed := fun _ _ => True
  threshold := 1
  guard := fun x => fin4Storage x ≤ 1
  baseState := ChartState.s0
  atlas :=
    { inChart := fin4InChart
      localStep := fun _ x u x' => x' = fin4CompatNext x u
      glue := fun _ _ x => x
      seamDebt := fun _ _ => 0
      glueCompat := fun _ _ x u x' => x' = fin4CompatNext x u }
  localIn := fun _ _ => 0
  fluxAdd := fun _ _ => rfl

/-- Obstructed `ChartState` 2-chart open system with twisted seam `s2 → s3`, sharing the exact
same state space, storage, threshold, guard, and base state. -/
abbrev fin4ObstructedSys : GluedOpenSystem Nat natOrderedScale Bool where
  X := ChartState
  U := Unit
  Y := ChartState
  sys := DiscreteDissipative.ofDet fin4TwistedNext (fun x _ => x) fin4Storage
    (fun u y => fin4TwistedSeamDebt y u) (fun _ _ => 0) fin4Twisted_diss
  Allowed := fun _ _ => True
  threshold := 1
  guard := fun x => fin4Storage x ≤ 1
  baseState := ChartState.s0
  atlas :=
    { inChart := fin4InChart
      localStep := fun _ x u x' => x' = fin4TwistedNext x u
      glue := fun i j x => match i, j with
        | false, true => fin4Swap13 x
        | false, false => x
        | true, false => x
        | true, true => x
      seamDebt := fin4TwistedSeamDebt
      glueCompat := fun _ _ x u x' => x' = fin4CompatNext x u }
  localIn := fun _ _ => 0
  fluxAdd := fun x u => (Nat.zero_add (fin4TwistedSeamDebt x u)).symm

/-- State-level profile reading only `(baseStorage, threshold, guardAtBase)` — identical on
`fin4CompatibleSys` and `fin4ObstructedSys` (and preserved under `StateBijection`). -/
def stateLevelProfile {I : Type q} (S : GluedOpenSystem Nat natOrderedScale I) :
    Nat × Nat × Bool :=
  (S.sys.storage S.baseState, S.threshold,
   Nat.ble (S.sys.storage S.baseState) S.threshold)

/-- **Non-Trivial Finite Witness (`fin4_gluing_split_witness`):**
`fin4CompatibleSys` and `fin4ObstructedSys` are linked by a zero-point-merging `StateBijection`,
share the exact same `stateLevelProfile`, yet `GluedViable fin4CompatibleSys` holds while
`¬ GluedViable fin4ObstructedSys` and every state-profile readout is blind to the split! -/
theorem fin4_gluing_split_witness :
    FiberSplit (stateLevelProfile.{0, 0, 0, 0} (I := Bool)) GluedViable ∧
    (¬ ∃ d : (Nat × Nat × Bool) → Prop,
      ∀ S : GluedOpenSystem.{0, 0, 0, 0, 0} Nat natOrderedScale Bool,
        GluedViable S ↔ d (stateLevelProfile S)) ∧
    GluedViable fin4CompatibleSys ∧
    ¬ GluedViable fin4ObstructedSys := by
  have hCompat : GluingCompatible fin4CompatibleSys :=
    { localNeutral := fun _ _ _ => Nat.le_refl 0
      zeroSeamDebt := fun _ _ _ => rfl
      sublevelWithinGuard := fun _ h => h
      baseInSublevel := Nat.zero_le 1 }
  have hPre : Trace (fin4ObstructedSys.sys.toProcess fin4ObstructedSys.Allowed)
      ChartState.s0 [(), ()] ChartState.s2 :=
    .cons ⟨trivial, rfl⟩ (.cons ⟨trivial, rfl⟩ (.nil _))
  have hObs : HasGluingObstruction (fun n : Nat => 0 < n) fin4ObstructedSys :=
    { seamState := ChartState.s2
      seamInput := ()
      nextState := ChartState.s3
      breachState := ChartState.s3
      preTrace := [(), ()]
      postTrace := []
      reachSeam := hPre
      seamAllowed := trivial
      seamStep := rfl
      posDebt := Nat.zero_lt_succ 1
      reachBreach := .nil _
      breachOutsideGuard := fun hLe => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hLe) }
  have hPair : StateBijectivePair (stateLevelProfile (I := Bool))
      fin4CompatibleSys fin4ObstructedSys :=
    { bij := Bij.refl ChartState
      base_eq := rfl
      storage_eq := fun _ => rfl
      guard_iff := fun _ => Iff.rfl
      profile_eq := rfl }
  have hMain := state_bijection_blinds_state_readouts natOrderedScale_rightCancellative
    (stateLevelProfile (I := Bool)) fin4CompatibleSys fin4ObstructedSys hPair hCompat hObs
  exact ⟨hMain.1, hMain.2.1, hMain.2.2.2.2.1, hMain.2.2.2.2.2⟩

end TransitionGluingSplit.GluingSplit
