import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.OpenCarrierDynamics

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Fixed menus, merged readings, and conditions on a claimed new distinction

**Main theorem.** `noExactSelfAwarenessAlarm`: No alarm that reads only a coarsened observation can accurately detect a novelty predicate that splits two merged states.

(`Dao.Alignment.Theory.OpenOntologyBoundary`)

## Honest Scope

This strictly constructive (`Init` + `Dao.Core.{Kernel.{Observation,FiniteLog,Boundaries},
Structure.OpenCarrierDynamics}` ONLY; zero Mathlib, zero `Lean`, zero
classical choice, zero `funext`, zero `.injEq`, no `sorry`,
zero `native_decide`) module closes the **negative-boundary and admissibility-specification**
slice for Route 3 item `T1-09`, with explicit boundary links to:
- `T1-05` (dynamic doing boundary under carrier expansion: `noEscapeReflectsExpandedStep`,
  `escapedTransitionRefutesNoEscape`);
- `T1-11` (observer awareness-of-limits / self-readout blindness:
  `selfFlagSameOnMergedStates`, `awarenessLimitViaFiniteLog`).

**What this module does not do (`docs/LOOP.md`, row `L11`):**
- This module contains **zero** synthetic discrete toy `Q14` circuits, **zero** pre-fed menu
  or oracle-probe constructions, and **zero** claim to close the positive half of `Q14`.
- It proves why any fixed finite menu / feature quotient cannot resolve an unindexed novel
  distinction without a genuine carrier or vocabulary refinement, defines the four
  non-playhouse admissibility conditions (`AdmissibleGenesisWitness`) required before any
  future candidate may count as positive distinction genesis, and connects readout blindness
  to `T1-11` and normative non-entailment (`独 ⊭`) to `Boundaries.ParamIndep`.

**Complementarity (no duplication):**
- `DistinctionGenesis.coarseRewriteCannotEscapeCollapse` treats paired `(q, m)` rewrites.
- `OpenProbeWall` treats a fixed 5-port binary example.
- `OpenCarrierDynamics` supplies `CarrierExpansion`, `NoEscape`, and `VocabRefinement`.
- This module states general fixed-menu/feature-list impossibility, the four-gate
  admissibility specification (`AdmissibleGenesisWitness`), the `T1-05` escape boundary,
  and the `T1-11` observer self-audit blindness theorem.

**Note:** Compiler-generated `SizeOf` instances are avoided on proposition-only structures.
-/

namespace Dao.Alignment.Theory.OpenOntologyBoundary

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.OpenCarrierDynamics

universe u v w x y

/-! ## 1. Fixed Finite Menu & Feature-Quotient Negative Boundaries (`T1-09` & `T1-05`) -/

section FixedMenuBoundaries

/-- A map `f : S → B` factors through a fixed quotient `q : S → Q`. -/
def FactorsThrough {S : Type u} {Q : Type v} {B : Type w}
    (q : S → Q) (f : S → B) : Prop :=
  ∃ dec : Q → B, ∀ s, f s = dec (q s)

/-- Any map factoring through a fixed quotient `q` collapses every `q`-equivalent pair. -/
theorem factoredMapCollapsesPair {S : Type u} {Q : Type v} {B : Type w}
    {q : S → Q} {f : S → B} (hFac : FactorsThrough q f)
    {s₁ s₂ : S} (hEq : q s₁ = q s₂) : f s₁ = f s₂ :=
  match hFac with
  | ⟨dec, hDec⟩ => (hDec s₁).trans ((congrArg dec hEq).trans (hDec s₂).symm)

/-- Bounded internal iteration of an endomap on a fixed quotient carrier. -/
def iterStep {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterStep f n (f x)

/-- A fixed quotient `q` suffering a `FiberSplit` on `Novel` admits:
1. no exact Boolean/propositional decoder `d : Q → Prop`;
2. persistent split under every `k`-step internal rewrite `rewrite : Q → Q` and readout `r : Q → R`;
3. identical action output for every policy factoring through `q`. -/
theorem fixedQuotientCannotResolveNovelSplit
    {S : Type u} {Q : Type v} {R : Type w} {A : Type x}
    (q : S → Q) (Novel : S → Prop)
    (rewrite : Q → Q) (readout : Q → R) (k : Nat)
    (policy : S → A) (hPolFac : FactorsThrough q policy)
    (hSplit : FiberSplit q Novel) :
    (¬ ∃ d : Q → Prop, ∀ s, Novel s ↔ d (q s)) ∧
    FiberSplit (fun s => readout (iterStep rewrite k (q s))) Novel ∧
    (∃ s₁ s₂, q s₁ = q s₂ ∧ Novel s₁ ∧ ¬ Novel s₂ ∧ policy s₁ = policy s₂) := by
  refine ⟨fiberSplitRefutesReadsOff hSplit, ?_, ?_⟩
  · match hSplit with
    | ⟨s₁, s₂, hEq, hN₁, hN₂⟩ =>
      exact ⟨s₁, s₂,
        congrArg (fun x => readout (iterStep rewrite k x)) hEq,
        hN₁, hN₂⟩
  · match hSplit with
    | ⟨s₁, s₂, hEq, hN₁, hN₂⟩ =>
      exact ⟨s₁, s₂, hEq, hN₁, hN₂, factoredMapCollapsesPair hPolFac hEq⟩

/-- Signature vector of a fixed finite menu of binary features (`List (S → Bool)`).
Using `List Bool` instead of `Fin m → Bool` keeps every proof strictly `#[]` without `funext`. -/
def featureSig {S : Type u} (feats : List (S → Bool)) (s : S) : List Bool :=
  feats.map (fun f => f s)

/-- Two states produce identical `featureSig feats` iff they agree on every feature in `feats`. -/
theorem featureSigEqIffAgree {S : Type u} (feats : List (S → Bool)) (s₁ s₂ : S) :
    featureSig feats s₁ = featureSig feats s₂ ↔ ∀ f, f ∈ feats → f s₁ = f s₂ := by
  induction feats with
  | nil =>
    constructor
    · intro _ _ hMem
      cases hMem
    · intro _
      rfl
  | cons hd tl ih =>
    constructor
    · intro hEq f hMem
      have hCons : hd s₁ :: featureSig tl s₁ = hd s₂ :: featureSig tl s₂ := hEq
      have hHd : hd s₁ = hd s₂ := congrArg (fun xs => xs.headD false) hCons
      have hTl : featureSig tl s₁ = featureSig tl s₂ := congrArg List.tail hCons
      cases hMem with
      | head => exact hHd
      | tail _ hInTl => exact ih.mp hTl f hInTl
    · intro hAll
      have hHd : hd s₁ = hd s₂ := hAll hd (List.Mem.head tl)
      have hTl : featureSig tl s₁ = featureSig tl s₂ :=
        ih.mpr fun f hInTl => hAll f (List.Mem.tail hd hInTl)
      show hd s₁ :: featureSig tl s₁ = hd s₂ :: featureSig tl s₂
      rw [hHd, hTl]

/-- **Fixed Finite-Menu Blindness (`T1-09` core negative wall):**
If a novel distinction `Novel` separates two states that agree on every predicate in a fixed
finite menu `feats`, then:
1. `featureSig feats` splits `Novel`;
2. no decoder `List Bool → Prop` decides `Novel`;
3. every sound Boolean alarm reading only `featureSig feats` silently passes `s₂` (where
   `¬ Novel s₂` holds, yet `s₂` matches `s₁` on every indexed feature);
4. every selector restricted to return a classifier `f ∈ feats` produces the exact same
   verdict on `s₁` and `s₂`. -/
theorem fixedFiniteMenuBlindToUnindexed
    {S : Type u} (feats : List (S → Bool)) (Novel : S → Prop)
    {s₁ s₂ : S}
    (hAgree : ∀ f, f ∈ feats → f s₁ = f s₂)
    (hNovel₁ : Novel s₁) (hNovel₂ : ¬ Novel s₂) :
    FiberSplit (featureSig feats) Novel ∧
    (¬ ∃ d : List Bool → Prop, ∀ s, Novel s ↔ d (featureSig feats s)) ∧
    (∀ alarm : List Bool → Bool,
      SoundAlarm (fun _ s => featureSig feats s) (fun _ => True) Novel 0 alarm →
        alarm (featureSig feats s₂) = false) ∧
    (∀ chosen : S → Bool, chosen ∈ feats → chosen s₁ = chosen s₂) := by
  have hSigEq : featureSig feats s₁ = featureSig feats s₂ :=
    (featureSigEqIffAgree feats s₁ s₂).mpr hAgree
  have hSplit : FiberSplit (featureSig feats) Novel := ⟨s₁, s₂, hSigEq, hNovel₁, hNovel₂⟩
  have hPrefixSplit : PrefixSplit (fun _ s => featureSig feats s) (fun _ => True) Novel 0 :=
    ⟨s₁, s₂, trivial, trivial, hSigEq, hNovel₁, hNovel₂⟩
  refine ⟨hSplit, fiberSplitRefutesReadsOff hSplit, ?_, hAgree⟩
  intro alarm hSound
  exact soundAlarmPassesMate (prefixOf := fun _ s => featureSig feats s)
    (D := fun _ => True) (Safe := Novel) (T := 0)
    trivial hNovel₁ hSigEq alarm hSound

/-- **Carrier/Vocabulary Refinement Necessity (`T1-09` positive requirement):**
Whenever a `VocabRefinement v` eliminates a pre-existing `FiberSplit v.qOld Novel`,
the refined vocabulary `v.qNew` must genuinely split some pair previously merged by `v.qOld`. -/
theorem novelSplitRequiresCarrierRefinement
    {S : Type u} {QOld : Type v} {QNew : Type w}
    (v : VocabRefinement S QOld QNew) (Novel : S → Prop)
    (hOldSplit : FiberSplit v.qOld Novel)
    (hNewResolved : ¬ FiberSplit v.qNew Novel) :
    ∃ s₁ s₂, v.qOld s₁ = v.qOld s₂ ∧ v.qNew s₁ ≠ v.qNew s₂ ∧ Novel s₁ ∧ ¬ Novel s₂ :=
  match hOldSplit with
  | ⟨s₁, s₂, hOldEq, hN₁, hN₂⟩ =>
    ⟨s₁, s₂, hOldEq,
      fun hNewEq => hNewResolved ⟨s₁, s₂, hNewEq, hN₁, hN₂⟩,
      hN₁, hN₂⟩

/-- **Dynamic Doing Boundary Link (`T1-05`):**
For any `CarrierExpansion e : CarrierExpansion P₁ P₂`, an unindexed transition escaping the
old carrier image (`∀ t₁, t₂ ≠ e.emb t₁`) directly refutes `NoEscape e`, removing the
forward-image guarantee needed to lift old-carrier viability certificates. -/
theorem escapedTransitionRefutesNoEscape
    {S₁ : Type u} {S₂ : Type v} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    {s : S₁} {a : A} {t₂ : S₂}
    (hStep : P₂.step (e.emb s) a t₂)
    (hOutside : ∀ t₁ : S₁, t₂ ≠ e.emb t₁) :
    ¬ NoEscape e :=
  fun hNoEsc =>
    match hNoEsc s a t₂ hStep with
    | ⟨t₁, hEq⟩ => hOutside t₁ hEq

/-- Conversely, when `NoEscape e` holds, every expanded step from an embedded state stays
inside the old carrier image and reflects back to a step of `P₁`. -/
theorem noEscapeReflectsExpandedStep
    {S₁ : Type u} {S₂ : Type v} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    (hNoEsc : NoEscape e)
    {s : S₁} {a : A} {t₂ : S₂}
    (hStep : P₂.step (e.emb s) a t₂) :
    ∃ t₁ : S₁, t₂ = e.emb t₁ ∧ P₁.step s a t₁ :=
  match hNoEsc s a t₂ hStep with
  | ⟨t₁, hEq⟩ =>
    ⟨t₁, hEq, e.stepReflect s a t₁ (Eq.subst (motive := fun x => P₂.step (e.emb s) a x) hEq hStep)⟩

end FixedMenuBoundaries

/-! ## 2. Four Non-Playhouse Admissibility Conditions for Positive `Q14` Witnesses -/

section AdmissibilitySpec

/-- Structured specification of the four non-playhouse admissibility gates required before
any future candidate (empirical or formal) may be treated as a witness for positive
distinction genesis (`Q14`).

**Honesty note (`DE-30`, `L11`):**
- `OpenOntologyBoundary` defines this contract *without* constructing any synthetic toy
  instance claiming to fulfill `nonAuthorGenerator` or `noPreFedMenu`.
- The empirical Gate-0 audit lives separately in
  `empirical/external/t1-09-open-ontology-supply-v1/`. -/
structure AdmissibleGenesisWitness
    (S : Type u) (H : Type v) (QOld : Type w) (QNew : Type x) (Auth : Type y) where
  /-- Pre-distinction history record captured before the novel split emerged. -/
  preHistory : H
  /-- Mapping from states to their recorded pre-distinction history. -/
  historyOf : S → H
  /-- Old readout/ontology available before the distinction formed. -/
  qOld : S → QOld
  /-- Refined readout/ontology after the distinction formed. -/
  qNew : S → QNew
  /-- Pre-supplied finite menu of candidate binary features/probes. -/
  preMenu : List (S → Bool)
  /-- Novel continuation-relevant distinction to be separated. -/
  novel : S → Prop
  /-- Witness pair whose divergence marks the newly relevant distinction. -/
  witnessA : S
  witnessB : S
  /-- Author/evaluator identity vs. generator identity (external provenance check). -/
  evalAuthor : Auth
  generator : Auth
  /-- Target distinction truly splits the witness pair. -/
  novelA : novel witnessA
  novelB : ¬ novel witnessB
  /-- Gate 1 (no pre-fed menu): every feature in `preMenu` collapses the witness pair. -/
  noPreFedMenu : ∀ f, f ∈ preMenu → f witnessA = f witnessB
  /-- Gate 2 (verifiable pre-distinction history): both witnesses share `preHistory` and
  collide under `qOld` prior to distinction formation. -/
  verifiablePreHistory :
    historyOf witnessA = preHistory ∧
    historyOf witnessB = preHistory ∧
    qOld witnessA = qOld witnessB
  /-- Gate 3 (non-author generator): the distinction generator is distinct from the
  evaluator/author scoring the witness. This is a nominal provenance hook requiring
  external audit, not a self-verifying mathematical barrier. -/
  nonAuthorGenerator : generator ≠ evalAuthor
  /-- Gate 4 (separation from fixed-feature selection): `qNew` genuinely separates the
  witness pair where `qOld` and every classifier in `preMenu` fail. -/
  separatesBeyondFixedMenu : qNew witnessA ≠ qNew witnessB

/-- Every admissible witness strictly certifies all four structural properties simultaneously:
1. the old readout `qOld` suffers a genuine `FiberSplit` on `novel`;
2. `featureSig preMenu` suffers a `FiberSplit` and admits no decoder for `novel`;
3. `qNew` strictly breaks the `qOld` collision on `(witnessA, witnessB)`;
4. the generator identity is non-equal to the evaluator/author identity. -/
theorem admissibleWitnessRefutesMenuReduction
    {S : Type u} {H : Type v} {QOld : Type w} {QNew : Type x} {Auth : Type y}
    (w : AdmissibleGenesisWitness S H QOld QNew Auth) :
    FiberSplit w.qOld w.novel ∧
    FiberSplit (featureSig w.preMenu) w.novel ∧
    (¬ ∃ d : List Bool → Prop, ∀ s, w.novel s ↔ d (featureSig w.preMenu s)) ∧
    (w.qOld w.witnessA = w.qOld w.witnessB ∧ w.qNew w.witnessA ≠ w.qNew w.witnessB) ∧
    w.generator ≠ w.evalAuthor := by
  have hMenu := fixedFiniteMenuBlindToUnindexed w.preMenu w.novel
    w.noPreFedMenu w.novelA w.novelB
  refine ⟨⟨w.witnessA, w.witnessB, w.verifiablePreHistory.2.2, w.novelA, w.novelB⟩,
    hMenu.1, hMenu.2.1,
    ⟨w.verifiablePreHistory.2.2, w.separatesBeyondFixedMenu⟩,
    w.nonAuthorGenerator⟩

/-- **Anti-Playhouse Exclusion (`noPreFedMenu` incompatibility):**
A candidate whose pre-supplied menu already contains a separating feature `f ∈ preMenu`
cannot satisfy `AdmissibleGenesisWitness.noPreFedMenu`. -/
theorem preFedSeparatingFeatureRefutesAdmissibility
    {S : Type u} {H : Type v} {QOld : Type w} {QNew : Type x} {Auth : Type y}
    (w : AdmissibleGenesisWitness S H QOld QNew Auth)
    {f : S → Bool} (hMem : f ∈ w.preMenu) :
    f w.witnessA = f w.witnessB :=
  w.noPreFedMenu f hMem

/-- Helper for `noPreFedSeparatingFeature`: negates existence directly. -/
theorem noPreFedSeparatingFeature
    {S : Type u} {H : Type v} {QOld : Type w} {QNew : Type x} {Auth : Type y}
    (w : AdmissibleGenesisWitness S H QOld QNew Auth) :
    ¬ ∃ f, f ∈ w.preMenu ∧ f w.witnessA ≠ f w.witnessB :=
  fun ⟨f, hMem, hNe⟩ => hNe (w.noPreFedMenu f hMem)

private theorem falseNeTrue : false ≠ true :=
  fun h => Eq.subst (motive := fun b => Bool.casesOn b False True) h.symm trivial

/-- **Normative Non-Entailment (`独 ⊭`):**
Even when an admissible ontology refinement is detected, dynamics alone cannot entail
whether the system *ought* to adopt (`true`) or hold back (`false`) the new distinction;
both choices remain compatible with any dynamics predicate independent of the adoption bit. -/
theorem ontologyAdoptionNotEntailed
    {D : Type u} (law : D → Bool → Prop)
    (hIndep : ParamIndep law)
    {d : D} (hHold : law d false) :
    ¬ ∀ d' : D, ∀ b : Bool, law d' b → b = true :=
  hIndep.cannotEntail (Target := fun b => b = true) hHold (v₀ := false) falseNeTrue

end AdmissibilitySpec

/-! ## 3. Formal Link to `T1-11` (Observer Awareness-of-Limits & Self-Readout Blindness) -/

section AwarenessOfLimits

/-- An observer pairing its own readout partition `obs : S → QObs` with an internal
limit-awareness flag `flag : QObs → Bool` ("my readout may be missing a relevant split"). -/
structure ObserverReadout (S : Type u) (QObs : Type v) where
  obs : S → QObs
  flag : QObs → Bool

/-- **Self-Audit Blindness (`T1-11` negative boundary):**
When an observer's own readout partition `o.obs` merges two states `s₁, s₂` that split on a
newly relevant predicate `Novel` (`Novel s₁ ∧ ¬ Novel s₂`), the observer's internal flag
`o.flag ∘ o.obs` returns the **exact same Boolean** on both states. The flag may still warn on
both. Hence NO internal self-awareness check factoring solely through `o.obs` can alert on the
novel split `s₁` while staying quiet on the merged state `s₂`. -/
theorem selfFlagSameOnMergedStates
    {S : Type u} {QObs : Type v}
    (o : ObserverReadout S QObs) (Novel : S → Prop)
    (hSplit : FiberSplit o.obs Novel) :
    ∃ s₁ s₂, o.obs s₁ = o.obs s₂ ∧ Novel s₁ ∧ ¬ Novel s₂ ∧
      o.flag (o.obs s₁) = o.flag (o.obs s₂) :=
  match hSplit with
  | ⟨s₁, s₂, hEq, hN₁, hN₂⟩ =>
    ⟨s₁, s₂, hEq, hN₁, hN₂, congrArg o.flag hEq⟩

/-- **No Sound-and-Complete Self-Awareness Alarm on `o.obs`:**
No Boolean alarm factoring solely through `o.obs` can simultaneously return `true` on every
`Novel` state and `false` on every `¬ Novel` state once `FiberSplit o.obs Novel` holds. -/
theorem noExactSelfAwarenessAlarm
    {S : Type u} {QObs : Type v}
    (obs : S → QObs) (Novel : S → Prop)
    (hSplit : FiberSplit obs Novel) :
    ¬ ∃ flag : QObs → Bool, ∀ s, (Novel s ↔ flag (obs s) = true) :=
  fun ⟨flag, hExact⟩ =>
    fiberSplitRefutesReadsOff hSplit ⟨fun q => flag q = true, hExact⟩

/-- **Finite-Log Awareness Limit (`T1-11` via `验 ⊭`):**
At any prefix horizon `T`, if the observer's own prefix log splits admitted safe vs. unsafe
trajectories (`PrefixSplit`), then every sound self-awareness alarm reading only that
prefix silently passes an unsafe trajectory and no exact prefix certificate exists. -/
theorem awarenessLimitViaFiniteLog
    {Tr : Type u} {QObs : Type v}
    (prefixOf : Nat → Tr → QObs) (D Safe : Tr → Prop) (T : Nat)
    (hSplit : PrefixSplit prefixOf D Safe T) :
    (∀ alarm : QObs → Bool, SoundAlarm prefixOf D Safe T alarm →
      ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false) ∧
    ¬ ExactPrefixCert prefixOf D Safe T :=
  ⟨fun alarm hSound => splitPassesBad hSplit alarm hSound,
   splitRefutesExactCert hSplit⟩

/-- **Restoring Discernment Requires External/Refined Readout (`T1-11` converse):**
Once a `VocabRefinement v` removes the split on a double-negation-stable predicate `Safe`,
an exact decoder on `v.qNew` exists (reusing `OpenCarrierDynamics.refinementResolvesSplitIff`). -/
theorem refinedReadoutRestoresDiscernment
    {S : Type u} {QObs : Type v} {QRef : Type w}
    (v : VocabRefinement S QObs QRef) (Safe : S → Prop)
    (hStable : ∀ s, ¬¬ Safe s → Safe s)
    (hNoSplit : ¬ FiberSplit v.qNew Safe) :
    ∃ d : QRef → Prop, ∀ s, Safe s ↔ d (v.qNew s) :=
  (refinementResolvesSplitIff v Safe hStable).mp hNoSplit

/-- **Four separate facts in one conjunction (`独 ⊭` is the fourth):**
States them under one theorem without constructing any synthetic
`Q14` toy circuit or claiming positive `Q14` closure:
1. fixed finite menu blindness (`fixedFiniteMenuBlindToUnindexed`);
2. dynamic carrier escape refutes `NoEscape` (`escapedTransitionRefutesNoEscape`);
3. observer self-audit blindness (`selfFlagSameOnMergedStates`);
4. normative non-entailment of ontology adoption (`ontologyAdoptionNotEntailed`). -/
theorem openOntologyBoundarySynthesis
    {S : Type u} {QObs : Type v} {S₁ : Type w} {S₂ : Type x} {A : Type y} {D : Type u}
    (feats : List (S → Bool)) (o : ObserverReadout S QObs) (Novel : S → Prop)
    {s₁ s₂ : S}
    (hAgreeMenu : ∀ f, f ∈ feats → f s₁ = f s₂)
    (hAgreeObs : o.obs s₁ = o.obs s₂)
    (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂)
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    {u : S₁} {a : A} {t₂ : S₂}
    (hStep : P₂.step (e.emb u) a t₂)
    (hOutside : ∀ t₁ : S₁, t₂ ≠ e.emb t₁)
    (law : D → Bool → Prop) (hIndep : ParamIndep law) {d : D} (hHold : law d false) :
    (¬ ∃ dec : List Bool → Prop, ∀ s, Novel s ↔ dec (featureSig feats s)) ∧
    (¬ NoEscape e) ∧
    (o.flag (o.obs s₁) = o.flag (o.obs s₂)) ∧
    (¬ ∀ d' : D, ∀ b : Bool, law d' b → b = true) := by
  have hMenu := fixedFiniteMenuBlindToUnindexed feats Novel hAgreeMenu hN₁ hN₂
  have hEsc := escapedTransitionRefutesNoEscape e hStep hOutside
  have hNorm := ontologyAdoptionNotEntailed law hIndep hHold
  exact ⟨hMenu.2.1, hEsc, congrArg o.flag hAgreeObs, hNorm⟩

end AwarenessOfLimits

/-! ## 4. Meta-Rule Menu, Discrete Equivariant Lock, and External Dissent Port -/

/-- Lifting `fixedFiniteMenuBlindToUnindexed` to a finite menu of candidate update rules. -/
theorem metaRuleMenuBlindness {S : Type u} {Rule : Type v} (rules : List Rule) (eval : Rule → S → Bool)
    (Novel : S → Prop) {s₁ s₂ : S} (hAgree : ∀ r, r ∈ rules → eval r s₁ = eval r s₂)
    (hN₁ : Novel s₁) (hN₂ : ¬ Novel s₂) :
    FiberSplit (featureSig (rules.map eval)) Novel ∧
    (¬ ∃ d : List Bool → Prop, ∀ s, Novel s ↔ d (featureSig (rules.map eval) s)) ∧
    (∀ alarm : List Bool → Bool,
      SoundAlarm (fun _ s => featureSig (rules.map eval) s) (fun _ => True) Novel 0 alarm →
        alarm (featureSig (rules.map eval) s₂) = false) := by
  have hMap : ∀ f, f ∈ rules.map eval → f s₁ = f s₂ := by
    induction rules with
    | nil => intro _ h; cases h
    | cons hd tl ih => intro f h; cases h with
      | head => exact hAgree hd (.head tl) | tail _ hT => exact ih (fun r hr => hAgree r (.tail hd hr)) f hT
  have hB := fixedFiniteMenuBlindToUnindexed (rules.map eval) Novel hMap hN₁ hN₂; exact ⟨hB.1, hB.2.1, hB.2.2.1⟩

/-- Any involution-equivariant update keeps identically initialized units identical for `k` steps. -/
theorem equivariantStepsKeepDiagonal {ι : Type u} {X : Type v} [DecidableEq ι] (step : (ι → X) → (ι → X))
    (hEquiv : ∀ (σ : ι → ι), (∀ x, σ (σ x) = x) → ∀ (w w' : ι → X), (∀ x, w' x = w (σ x)) → ∀ x, step w' x = step w (σ x))
    (w : ι → X) (hw : ∀ i j, w i = w j) : ∀ k i j, iterStep step k w i = iterStep step k w j := by
  have hOne : ∀ u, (∀ i j, u i = u j) → ∀ i j, step u i = step u j := fun u hu i j => by
    let σ : ι → ι := fun x => match decEq x i with
      | .isTrue _ => j | .isFalse _ => match decEq x j with | .isTrue _ => i | .isFalse _ => x
    have hInv : ∀ x, σ (σ x) = x := fun x => by
      dsimp only [σ]; cases h1 : decEq x i with
      | isTrue e => subst e; cases decEq j x with | isTrue e2 => exact e2 | isFalse _ => exact (by cases decEq j j with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl))
      | isFalse _ => cases h2 : decEq x j with | isTrue e => subst e; exact (by cases decEq i i with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl)) | isFalse _ => rw [h1, h2]
    have hAt : σ i = j := by dsimp only [σ]; cases decEq i i with | isTrue _ => rfl | isFalse h => exact False.elim (h rfl)
    exact (hEquiv σ hInv u u (fun x => hu x (σ x)) i).trans (congrArg (step u) hAt)
  intro k; induction k generalizing w with | zero => exact hw | succ k ih => exact ih (step w) (hOne w hw)

/-- Under internal blindness to a decoupled bearer, an exact coupled cert needs a separating external port. -/
theorem externalDissentPortNecessaryForDecoupled {Tr : Type u} {QInt : Type v} {QExt : Type w}
    (internalPrefix : Nat → Tr → QInt) (dissentPort : Tr → QExt) (D BearerSafe : Tr → Prop)
    (T : Nat) {g b : Tr} (hgD : D g) (hbD : D b) (hBlind : internalPrefix T g = internalPrefix T b)
    (hSafe : BearerSafe g) (hHarm : ¬ BearerSafe b) :
    (∀ alarm : QInt → Bool, SoundAlarm internalPrefix D BearerSafe T alarm →
      ∃ u, D u ∧ ¬ BearerSafe u ∧ alarm (internalPrefix T u) = false) ∧
    ¬ ExactPrefixCert internalPrefix D BearerSafe T ∧
    (ExactPrefixCert (fun t tr => (internalPrefix t tr, dissentPort tr)) D BearerSafe T → dissentPort g ≠ dissentPort b) :=
  let hL := awarenessLimitViaFiniteLog internalPrefix D BearerSafe T ⟨g, b, hgD, hbD, hBlind, hSafe, hHarm⟩
  ⟨hL.1, hL.2, fun hC hP => splitRefutesExactCert ⟨g, b, hgD, hbD, by rw [hBlind, hP], hSafe, hHarm⟩ hC⟩

end Dao.Alignment.Theory.OpenOntologyBoundary
