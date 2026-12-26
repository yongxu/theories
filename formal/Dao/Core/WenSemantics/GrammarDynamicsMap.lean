import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Openness
import Dao.Core.Structure.SurgicalIntervention
import Dao.Core.Structure.UnifiedDynamicsBus
import Dao.Core.Structure.OpenCarrierDynamics
import Dao.Core.Structure.TransformDynamicsBridge
import Dao.Core.Structure.SelfReferenceBoundary
import Dao.Core.WenSemantics.SituationOperator
import Dao.Core.WenSemantics.FocusCombinators
import Dao.Core.WenSemantics.RehearsalAndMing

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Eleven-Family Grammar and Dynamics Semantic Bridge

**Main theorem.** `grammarFamilyDynamicsCoverage`: the table `allGrammarFamilies` covers all 11 grammar families without duplicate primitives, dynamics kinds, or codepoints.

**Main theorem.** `roleBoundSitOpPreservesNarrowing`: narrowing two role-bound situation operators admits a state exactly when the underlying narrowed operator admits it and both role-frame guards hold.

Constructive (`Init`-only, without `.injEq` or `deriving Repr`) formalization of the
11-family Grammar ↔ Dynamics semantic bridge mapped to collision-free Classical Chinese
single-character primitives (using `垣` for boundary instead of bootstrap keyword `界`, and
`辨` for vocabulary split instead of bootstrap keyword `析`):

1. **Eleven-Family Map & Collision-Free Primitives:**
   `GrammarFamily`, `SingleCharPrimitive`, `DynamicsPrimitiveKind`, `ExcludedPragmaticScope`,
   `GrammarFamilySpec`, and `grammarFamilyDynamicsCoverage` (exhaustive coverage, zero duplicate
   primitives/dynamics/codepoints, disjointness from `析`/`界`, non-empty target references, and
   explicit out-of-scope marking for irony, metaphor, and prosody).
2. **Thematic Role Frames (`以`/`于`/`自`/`至` onto `SitOp` / `DynSys`):**
   `ThematicMarker`, `RoleBinding`, `RoleFrame`, `roleBindSitOp`, `roleBindDynSys`,
   `roleBoundSitOpPreservesNarrowing`, and `missingRequiredRoleYieldsQue` (missing required slot
   yields `TriVerdict.openLocus` / `缺` and blocks admissibility, never silently defaulted).
3. **Anaphora Resolution Bridge (`FocusStack` `临`/`其` → `TriVerdict`):**
   `FocusStack`, `AnaphoraResolutionBridge`, `ambiguousAnaphoraNeverGuesses`,
   `uniqueFocusResolvesCleanly`, and `missingFocusYieldsQue`.
4. **Causative Intervention Dynamics (`使` / `SurgicalIntervention` → `DynSys`):**
   `dynSysOfModularPassive`, `dynSysOfCausativeDo`, `CausativeInterventionDynamics`,
   `interventionRedirectsTrajectory`, and `interventionBreaksPriorInvariantWitness`
   (reusing `SurgicalIntervention.ConfoundedRoosterModel`).
5. **Nominalization Slice Bridge (`所` image & `者` `ZheCarrier` under `CarrierExpansion`):**
   `zheSliceProc`, `zheSliceDynSys`, `zheSliceExpansion`, `zheSliceRestrictedUnderExpansion`,
   `suoImageRespectsDynHom`, and `expansionSplitsOldZheSliceWitness`
   (reusing `OpenCarrierDynamics.oldLoopProc` / `leakyExtProc`).
6. **Epistemic Wall Clause Composition (`RehearsalAndMing.ModeLedger` across `若…且…则…`):**
   `ClauseRole`, `ClauseEntry`, `foldClauseChain`, `composeClauseChain`,
   `pureLiClauseChainStaysPureLi`, `anyWenClauseQuarantinesSentence`,
   `clauseChainMonotoneStratum`, and `anyYuanClauseBreaksCleanLi`.

**External assumptions & scope:** The map from grammar families to glyphs, dynamics kinds
and target names is a table written by hand. `grammarFamilyDynamicsCoverage` checks that the table
is complete, that no two families share a glyph or a dynamics kind, and that target names are
nonempty. It does not check that a family means its target. The module formalizes structural
correspondences inside the
Rank-0 `Dao.Core` model; does not assert that natural-language pragmatics (irony, metaphor,
prosody) or unparsed external texts obey these algebraic laws.

**Contract:** `Init`-only extension.
-/

namespace Dao.Core.WenSemantics.GrammarDynamicsMap

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Openness
open Dao.Core.Structure.Carrier
open Dao.Core.Structure.SurgicalIntervention
open Dao.Core.Structure.UnifiedDynamicsBus
open Dao.Core.Structure.OpenCarrierDynamics
open Dao.Core.Structure.TransformDynamicsBridge
open Dao.Core.Structure.SelfReferenceBoundary
open Dao.Core.WenSemantics.SituationOperator
open Dao.Core.WenSemantics.FocusCombinators
open Dao.Core.WenSemantics.RehearsalAndMing

universe u v w z u' v'

/-! ## 1. Eleven-Family Grammar ↔ Dynamics Map & Collision-Free Single-Char Primitives -/

/-- The eleven grammatical families bridged to `Dao.Core` dynamical primitives. -/
inductive GrammarFamily where
  | nominalCarrier
  | verbSituationNarrowing
  | caseThematicRole
  | causativeIntervention
  | nominalizationSlice
  | conditionalClauseContext
  | tenseAspectHorizon
  | epistemicModalityWall
  | topicFocusAnaphora
  | syntaxOrderAmbiguity
  | polysemyVocabSplit
  deriving BEq, DecidableEq

/-- Canonical collision-free single-character Classical Chinese primitives (avoiding bootstrap
keywords `析` = `match` and `界` = `Sort` by using `辨` and `垣`). -/
inductive SingleCharPrimitive where
  | ming  -- 名: nominal / carrier
  | dong  -- 动: verb / situation narrowing
  | yi    -- 以: case / thematic role
  | shi   -- 使: causative / surgical intervention
  | zhe   -- 者: nominalization / slice
  | ruo   -- 若: conditional / clause context
  | ji    -- 际: tense-aspect / horizon
  | yuan  -- 垣: epistemic modality / wall (replaces 界)
  | lin   -- 临: topic-focus / anaphora
  | xu    -- 序: syntax-order / ambiguity
  | bian  -- 辨: polysemy / vocab split (replaces 析)
  deriving BEq, DecidableEq

/-- Concrete `Dao.Core` dynamics primitive category corresponding to each grammar family. -/
inductive DynamicsPrimitiveKind where
  | carrierSys
  | sitOpNarrow
  | roleFrameBind
  | surgicalDo
  | zheSuoSlice
  | rehearsalRollback
  | lueGuardHorizon
  | epistemicWallStratum
  | focusStackResolve
  | ambiguityPoolOrder
  | vocabRefinementSplit
  deriving BEq, DecidableEq

/-- Pragmatic phenomena explicitly excluded from the Grammar ↔ Dynamics bridge. -/
inductive ExcludedPragmaticScope where
  | irony
  | metaphor
  | prosody
  deriving BEq, DecidableEq

/-- Every excluded pragmatic phenomenon is marked out-of-scope (`false`). -/
def isInGrammarDynamicsScope (_ : ExcludedPragmaticScope) : Bool :=
  false

/-- Exhaustive list of explicitly excluded pragmatic phenomena. -/
def allExcludedPragmaticScope : List ExcludedPragmaticScope :=
  [.irony, .metaphor, .prosody]

/-- Exact single-character Classical Chinese glyph for each primitive. -/
def SingleCharPrimitive.glyph : SingleCharPrimitive → String
  | .ming => "名"
  | .dong => "动"
  | .yi => "以"
  | .shi => "使"
  | .zhe => "者"
  | .ruo => "若"
  | .ji => "际"
  | .yuan => "垣"
  | .lin => "临"
  | .xu => "序"
  | .bian => "辨"

/-- Exact Unicode scalar codepoint of each primitive glyph (verified for `#[]` arithmetic proofs). -/
def SingleCharPrimitive.codepoint : SingleCharPrimitive → Nat
  | .ming => 21517  -- 名 U+540D
  | .dong => 21160  -- 动 U+52A8
  | .yi => 20197    -- 以 U+4EE5
  | .shi => 20351   -- 使 U+4F7F
  | .zhe => 32773   -- 者 U+8005
  | .ruo => 33509   -- 若 U+82E5
  | .ji => 38469    -- 际 U+9645
  | .yuan => 22435  -- 垣 U+57A3 (collision-free replacement for 界 U+754C)
  | .lin => 20020   -- 临 U+4E34
  | .xu => 24207    -- 序 U+5E8F
  | .bian => 36776  -- 辨 U+8FA8 (collision-free replacement for 析 U+6790)

/-- Structural parity tying each `SingleCharPrimitive.glyph` literal to its declared
Unicode scalar `SingleCharPrimitive.codepoint` (changing a glyph to `析`/`界` without
updating `codepoint` fails to compile; strictly `#[]` zero axioms). -/
theorem primitiveGlyphMatchesCodepoint (p : SingleCharPrimitive) :
    p.glyph = String.mk [Char.ofNat p.codepoint] := by
  cases p <;> rfl

/-- Unicode scalar codepoint of reserved bootstrap keyword `析` (`match`). -/
def bootstrapMatchCodepoint : Nat := 26512  -- 析 U+6790

/-- Unicode scalar codepoint of reserved bootstrap keyword `界` (`Sort`). -/
def bootstrapSortCodepoint : Nat := 30028   -- 界 U+754C

/-- Reserved bootstrap keyword codepoints that single-character primitives must never collide with. -/
def reservedBootstrapCodepoints : List Nat :=
  [bootstrapMatchCodepoint, bootstrapSortCodepoint]

/-- Exhaustive list of all eleven grammar families. -/
def allGrammarFamilies : List GrammarFamily :=
  [ .nominalCarrier
  , .verbSituationNarrowing
  , .caseThematicRole
  , .causativeIntervention
  , .nominalizationSlice
  , .conditionalClauseContext
  , .tenseAspectHorizon
  , .epistemicModalityWall
  , .topicFocusAnaphora
  , .syntaxOrderAmbiguity
  , .polysemyVocabSplit
  ]

/-- Canonical 1:1 map from each `GrammarFamily` to its single-character primitive. -/
def grammarFamilyToPrimitive : GrammarFamily → SingleCharPrimitive
  | .nominalCarrier => .ming
  | .verbSituationNarrowing => .dong
  | .caseThematicRole => .yi
  | .causativeIntervention => .shi
  | .nominalizationSlice => .zhe
  | .conditionalClauseContext => .ruo
  | .tenseAspectHorizon => .ji
  | .epistemicModalityWall => .yuan
  | .topicFocusAnaphora => .lin
  | .syntaxOrderAmbiguity => .xu
  | .polysemyVocabSplit => .bian

/-- Canonical 1:1 map from each `GrammarFamily` to its `Dao.Core` dynamics primitive kind. -/
def grammarFamilyToDynamics : GrammarFamily → DynamicsPrimitiveKind
  | .nominalCarrier => .carrierSys
  | .verbSituationNarrowing => .sitOpNarrow
  | .caseThematicRole => .roleFrameBind
  | .causativeIntervention => .surgicalDo
  | .nominalizationSlice => .zheSuoSlice
  | .conditionalClauseContext => .rehearsalRollback
  | .tenseAspectHorizon => .lueGuardHorizon
  | .epistemicModalityWall => .epistemicWallStratum
  | .topicFocusAnaphora => .focusStackResolve
  | .syntaxOrderAmbiguity => .ambiguityPoolOrder
  | .polysemyVocabSplit => .vocabRefinementSplit

/-- Structured entry bundling a grammar family, its glyph primitive, dynamics target, and companions. -/
structure GrammarFamilySpec where
  family : GrammarFamily
  primitive : SingleCharPrimitive
  dynamicsKind : DynamicsPrimitiveKind
  targetRef : String
  companionGlyphs : List String

/-- Concrete non-empty target specification for every grammar family. -/
def grammarFamilyToSpec (f : GrammarFamily) : GrammarFamilySpec where
  family := f
  primitive := grammarFamilyToPrimitive f
  dynamicsKind := grammarFamilyToDynamics f
  targetRef :=
    match f with
    | .nominalCarrier => "SituationOperator.CarrierSort / UnifiedDynamicsBus.DynSys"
    | .verbSituationNarrowing => "SituationOperator.SitOp.narrow / situationNarrowComp"
    | .caseThematicRole => "SituationOperator.CausalRole / GrammarDynamicsMap.RoleFrame"
    | .causativeIntervention => "SurgicalIntervention.doStep / FocusCombinators.causativeLiftDo"
    | .nominalizationSlice => "FocusCombinators.ZheCarrier / suoPatientImage / OpenCarrierDynamics.CarrierExpansion"
    | .conditionalClauseContext => "RehearsalAndMing.enterRehearsal / rollbackRehearsal"
    | .tenseAspectHorizon => "SituationOperator.LueGuard / RehearsalAndMing.shiftWorldHorizon"
    | .epistemicModalityWall => "RehearsalAndMing.ModeLedger / forkJoinStratum / SelfReferenceBoundary"
    | .topicFocusAnaphora => "FocusCombinators.resolveFocus / focusResolveUniqueIff"
    | .syntaxOrderAmbiguity => "RehearsalAndMing.AmbiguityPool / boundedPoolBind"
    | .polysemyVocabSplit => "OpenCarrierDynamics.VocabRefinement / refinementStrictlyResolvesSplitIff"
  companionGlyphs :=
    match f with
    | .nominalCarrier => ["体"]
    | .verbSituationNarrowing => ["缩"]
    | .caseThematicRole => ["以", "于", "自", "至"]
    | .causativeIntervention => ["令"]
    | .nominalizationSlice => ["所", "者"]
    | .conditionalClauseContext => ["若", "且", "则"]
    | .tenseAspectHorizon => ["域", "略"]
    | .epistemicModalityWall => ["垣"]
    | .topicFocusAnaphora => ["临", "其"]
    | .syntaxOrderAmbiguity => ["歧"]
    | .polysemyVocabSplit => ["辨"]

/-- Constructive boolean check that a `Nat` is nonzero without `propext`. -/
def isNonzeroNat : Nat → Bool
  | 0 => false
  | _ + 1 => true

/-- Constructive pairwise distinctness predicate on lists. -/
def allDistinct {α : Type u} : List α → Prop
  | [] => True
  | x :: xs => (∀ y, y ∈ xs → x ≠ y) ∧ allDistinct xs

/-- Explicit non-collision proof between every pair of distinct `Nat` codepoints in `xs`. -/
private def natNeqBool (a b : Nat) : Bool :=
  !(Nat.beq a b)

private def noneEqNat (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => natNeqBool x y && noneEqNat x ys

private def natDistinctBool : List Nat → Bool
  | [] => true
  | x :: xs => noneEqNat x xs && natDistinctBool xs

private theorem noneEqNatSound (x : Nat) :
    ∀ xs : List Nat, noneEqNat x xs = true → ∀ y, y ∈ xs → x ≠ y
  | [], _, _, hMem => nomatch hMem
  | y :: ys, hOk, z, hMem => by
    unfold noneEqNat at hOk
    cases h1 : natNeqBool x y with
    | false =>
      rw [h1] at hOk
      exact Bool.noConfusion hOk
    | true =>
      rw [h1] at hOk
      cases hMem with
      | head =>
        intro hEq
        have hBeq : Nat.beq x y = true := Dao.Core.Kernel.Arithmetic.natBeqTrueIff.mpr hEq
        unfold natNeqBool at h1
        rw [hBeq] at h1
        exact Bool.noConfusion h1
      | tail _ hTail => exact noneEqNatSound x ys hOk z hTail

private theorem natDistinctSound :
    ∀ xs : List Nat, natDistinctBool xs = true → allDistinct xs
  | [], _ => trivial
  | x :: xs, hOk => by
    unfold natDistinctBool at hOk
    cases hHead : noneEqNat x xs with
    | false =>
      rw [hHead] at hOk
      exact Bool.noConfusion hOk
    | true =>
      rw [hHead] at hOk
      exact ⟨noneEqNatSound x xs hHead, natDistinctSound xs hOk⟩

/-- Exhaustive membership of all eleven families in `allGrammarFamilies`. -/
theorem memAllGrammarFamilies (f : GrammarFamily) : f ∈ allGrammarFamilies := by
  cases f with
  | nominalCarrier => exact List.Mem.head _
  | verbSituationNarrowing => exact List.Mem.tail _ (List.Mem.head _)
  | caseThematicRole => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | causativeIntervention =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | nominalizationSlice =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | conditionalClauseContext =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.head _)))))
  | tenseAspectHorizon =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  | epistemicModalityWall =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  | topicFocusAnaphora =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
  | syntaxOrderAmbiguity =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.head _)))))))))
  | polysemyVocabSplit =>
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))

/-- Explicit boolean non-emptiness witness for a `GrammarFamilySpec`'s target reference
(uses `String.utf8ByteSize` to remain strictly `#[]` zero axioms). -/
def targetRefNonEmptyBool (s : GrammarFamilySpec) : Bool :=
  isNonzeroNat s.targetRef.utf8ByteSize

/-- **`grammarFamilyDynamicsCoverage` (`0` axioms):**
Every one of the 11 grammar families:
1. is covered in `allGrammarFamilies` (exact length `11`);
2. maps injectively to a distinct single-character Classical Chinese primitive;
3. maps injectively to a distinct `DynamicsPrimitiveKind`;
4. uses a Unicode codepoint pairwise distinct from all others and disjoint from bootstrap keywords
   `析` (`26512`) and `界` (`30028`);
5. carries a non-empty `targetRef` string;
6. leaves all `ExcludedPragmaticScope` phenomena (`irony`, `metaphor`, `prosody`) explicitly
   out-of-scope. -/
theorem grammarFamilyDynamicsCoverage :
    allGrammarFamilies.length = 11 ∧
    (∀ f : GrammarFamily, f ∈ allGrammarFamilies) ∧
    (∀ f₁ f₂ : GrammarFamily,
      grammarFamilyToPrimitive f₁ = grammarFamilyToPrimitive f₂ → f₁ = f₂) ∧
    (∀ f₁ f₂ : GrammarFamily,
      grammarFamilyToDynamics f₁ = grammarFamilyToDynamics f₂ → f₁ = f₂) ∧
    allDistinct (allGrammarFamilies.map (fun f => (grammarFamilyToPrimitive f).codepoint)) ∧
    (∀ f : GrammarFamily,
      ¬ ((grammarFamilyToPrimitive f).codepoint ∈ reservedBootstrapCodepoints)) ∧
    (∀ f : GrammarFamily, (grammarFamilyToPrimitive f).codepoint ≠ bootstrapMatchCodepoint ∧
      (grammarFamilyToPrimitive f).codepoint ≠ bootstrapSortCodepoint) ∧
    (∀ f : GrammarFamily, targetRefNonEmptyBool (grammarFamilyToSpec f) = true) ∧
    (∀ e : ExcludedPragmaticScope,
      e ∈ allExcludedPragmaticScope ∧ isInGrammarDynamicsScope e = false) := by
  have hPrimInj : ∀ f₁ f₂ : GrammarFamily,
      grammarFamilyToPrimitive f₁ = grammarFamilyToPrimitive f₂ → f₁ = f₂ := by
    intro f₁ f₂ hEq
    cases f₁ <;> cases f₂ <;> first | rfl | exact SingleCharPrimitive.noConfusion hEq
  have hDynInj : ∀ f₁ f₂ : GrammarFamily,
      grammarFamilyToDynamics f₁ = grammarFamilyToDynamics f₂ → f₁ = f₂ := by
    intro f₁ f₂ hEq
    cases f₁ <;> cases f₂ <;> first | rfl | exact DynamicsPrimitiveKind.noConfusion hEq
  have hDisjointPair : ∀ f : GrammarFamily,
      (grammarFamilyToPrimitive f).codepoint ≠ bootstrapMatchCodepoint ∧
      (grammarFamilyToPrimitive f).codepoint ≠ bootstrapSortCodepoint := by
    intro f
    have hNe : ∀ a b : Nat, Nat.beq a b = false → a ≠ b := fun a b hb hEq =>
      Bool.noConfusion (hb.symm.trans (Dao.Core.Kernel.Arithmetic.natBeqTrueIff.mpr hEq))
    cases f <;> exact ⟨hNe _ _ rfl, hNe _ _ rfl⟩
  have hNotMem : ∀ f : GrammarFamily,
      ¬ ((grammarFamilyToPrimitive f).codepoint ∈ reservedBootstrapCodepoints) := by
    intro f hMem
    have ⟨hMatch, hSort⟩ := hDisjointPair f
    cases Dao.Core.Kernel.Arithmetic.memConsCases hMem with
    | inl hEqM => exact hMatch hEqM
    | inr hTail =>
      cases Dao.Core.Kernel.Arithmetic.memConsCases hTail with
      | inl hEqS => exact hSort hEqS
      | inr hNil => exact nomatch hNil
  have hNonEmpty : ∀ f : GrammarFamily, targetRefNonEmptyBool (grammarFamilyToSpec f) = true := by
    intro f
    cases f <;> rfl
  have hExcl : ∀ e : ExcludedPragmaticScope,
      e ∈ allExcludedPragmaticScope ∧ isInGrammarDynamicsScope e = false := by
    intro e
    cases e with
    | irony => exact ⟨List.Mem.head _, rfl⟩
    | metaphor => exact ⟨List.Mem.tail _ (List.Mem.head _), rfl⟩
    | prosody => exact ⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩
  have hDistinct :
      allDistinct (allGrammarFamilies.map (fun f => (grammarFamilyToPrimitive f).codepoint)) :=
    natDistinctSound _ rfl
  exact ⟨rfl, memAllGrammarFamilies, hPrimInj, hDynInj, hDistinct, hNotMem,
    hDisjointPair, hNonEmpty, hExcl⟩

/-! ## 2. Thematic Role Frame & Role Binding (`以`/`于`/`自`/`至` onto `SitOp` / `DynSys`) -/

/-- The four core Classical Chinese thematic role markers. -/
inductive ThematicMarker where
  | yi   -- 以: tool / instrument / mediator
  | yu   -- 于: recipient / carrier anchor
  | zi   -- 自: source
  | zhi  -- 至: target / outcome
  deriving BEq, DecidableEq

/-- Single-character glyph of each thematic marker. -/
def ThematicMarker.glyph : ThematicMarker → String
  | .yi => "以"
  | .yu => "于"
  | .zi => "自"
  | .zhi => "至"

/-- Constructive boolean equality on `ThematicMarker` without `propext`. -/
def ThematicMarker.beqBool : ThematicMarker → ThematicMarker → Bool
  | .yi, .yi => true
  | .yu, .yu => true
  | .zi, .zi => true
  | .zhi, .zhi => true
  | _, _ => false

theorem thematicMarkerBeqBoolTrueIff {a b : ThematicMarker} :
    a.beqBool b = true ↔ a = b := by
  cases a <;> cases b <;>
    exact ⟨fun h => by first | rfl | exact Bool.noConfusion h,
           fun h => by first | rfl | exact ThematicMarker.noConfusion h⟩

/-- Total non-overlapping assignment from thematic markers to `SituationOperator.CausalRole`.
Aligned 1:1 with `grammar_runtime.rs`: `以 → taker` (reserving `限 → constraint`),
`于/受 → anchor`, `自 → source`, `至 → outcome`. -/
def ThematicMarker.toCausalRole : ThematicMarker → CausalRole
  | .yi => .taker
  | .yu => .anchor
  | .zi => .source
  | .zhi => .outcome

/-- The four thematic markers map to four distinct `CausalRole` slots. -/
theorem thematicMarkerToCausalRoleInj (a b : ThematicMarker)
    (h : a.toCausalRole = b.toCausalRole) : a = b := by
  cases a <;> cases b <;> first | rfl | exact CausalRole.noConfusion h

/-- A single thematic role binding attaching a concrete filler value to its matched `CausalRole`. -/
structure RoleBinding (Val : Type v) where
  marker : ThematicMarker
  role : CausalRole
  roleMatches : role = marker.toCausalRole
  filler : Val

/-- Look up the binding for thematic marker `m`, returning `none` when absent (never defaults). -/
def findRoleBinding {Val : Type v} (m : ThematicMarker) :
    List (RoleBinding Val) → Option (RoleBinding Val)
  | [] => none
  | b :: rest =>
    match m.beqBool b.marker with
    | true => some b
    | false => findRoleBinding m rest

/-- Thematic role frame declaring required slots, explicit bindings, and slot admissibility. -/
structure RoleFrame (S : Type u) (Val : Type v) where
  required : List ThematicMarker
  bindings : List (RoleBinding Val)
  slotAdmits : ThematicMarker → Val → S → Prop

/-- Constructive check that every required slot in `ms` is bound in `bindings`; any missing slot
emits `TriVerdict.openLocus` (`缺`, never silently defaulted). -/
def checkMarkersBound {Val : Type v} (bindings : List (RoleBinding Val)) :
    List ThematicMarker → TriVerdict
  | [] => .allow
  | m :: ms =>
    match findRoleBinding m bindings with
    | none => .openLocus
    | some _ => checkMarkersBound bindings ms

/-- Epistemic verdict verifying whether all required slots in `rf` are explicitly bound. -/
def RoleFrame.checkRequired {S : Type u} {Val : Type v} (rf : RoleFrame S Val) : TriVerdict :=
  checkMarkersBound rf.bindings rf.required

/-- Prop-level requirement that every required thematic slot has an explicit binding. -/
def RoleFrame.hasAllRequired {S : Type u} {Val : Type v} (rf : RoleFrame S Val) : Prop :=
  ∀ m, m ∈ rf.required → ∃ b, findRoleBinding m rf.bindings = some b

/-- Semantic admissibility of a bound thematic slot `m` at state `σ`. -/
def RoleFrame.slotBoundAt {S : Type u} {Val : Type v}
    (rf : RoleFrame S Val) (m : ThematicMarker) (σ : S) : Prop :=
  ∃ b, findRoleBinding m rf.bindings = some b ∧ rf.slotAdmits m b.filler σ

/-- Conflict-free invariant on a role frame: any two bindings sharing the same thematic marker
must carry identical filler values (mirrors `grammar_runtime.rs::SitOpRoleFrame::validate`). -/
def RoleFrame.noConflictingDuplicates {S : Type u} {Val : Type v}
    (rf : RoleFrame S Val) : Prop :=
  ∀ b₁ b₂, b₁ ∈ rf.bindings → b₂ ∈ rf.bindings → b₁.marker = b₂.marker → b₁.filler = b₂.filler

/-- Detect whether `bindings` contains a duplicate binding for `m` whose filler disagrees
with `expected` under boolean equality `eqB`. -/
def hasConflictFor {Val : Type v} (eqB : Val → Val → Bool)
    (m : ThematicMarker) (expected : Val) : List (RoleBinding Val) → Bool
  | [] => false
  | b :: rest =>
    match m.beqBool b.marker with
    | true =>
      match eqB expected b.filler with
      | true => hasConflictFor eqB m expected rest
      | false => true
    | false => hasConflictFor eqB m expected rest

/-- Detect whether `bindings` contains any pair of conflicting duplicate bindings for the
same thematic marker. -/
def hasAnyRoleConflict {Val : Type v} (eqB : Val → Val → Bool) :
    List (RoleBinding Val) → Bool
  | [] => false
  | b :: rest =>
    match hasConflictFor eqB b.marker b.filler rest with
    | true => true
    | false => hasAnyRoleConflict eqB rest

/-- Constructive role-frame validation aligned 1:1 with `grammar_runtime.rs`:
1. Conflicting duplicate marker bindings → `TriVerdict.reject` (`悖`);
2. Missing required marker slot → `TriVerdict.openLocus` (`缺`);
3. Otherwise → `TriVerdict.allow` (`定`). -/
def RoleFrame.validateWith {S : Type u} {Val : Type v}
    (rf : RoleFrame S Val) (eqB : Val → Val → Bool) : TriVerdict :=
  match hasAnyRoleConflict eqB rf.bindings with
  | true => .reject
  | false => checkMarkersBound rf.bindings rf.required

/-- Combined required-slot and conflict-free guard induced by a `RoleFrame` on state space `S`. -/
def RoleFrame.toGuard {S : Type u} {Val : Type v} (rf : RoleFrame S Val) (σ : S) : Prop :=
  rf.noConflictingDuplicates ∧ ∀ m, m ∈ rf.required → rf.slotBoundAt m σ

/-- Bind a `RoleFrame` onto a `SituationOperator.SitOp`, tightening `phiS1` without erasing any
horizon guard, polarity, seam, origin, badge, or cost entry. -/
def roleBindSitOp {S : Type u} {Val : Type v}
    (op : SitOp S) (rf : RoleFrame S Val) : SitOp S where
  phiS1 σ := op.phiS1 σ ∧ rf.toGuard σ
  gammaS2 := op.gammaS2
  deltaOpen := op.deltaOpen
  mu := op.mu
  seam := op.seam
  origin := op.origin
  badge := op.badge
  costLedger := op.costLedger

/-- Bind a `RoleFrame` onto a `UnifiedDynamicsBus.DynSys`, tightening `guard` while preserving
transitions and observations verbatim. -/
def roleBindDynSys {S : Type u} {A : Type w} {O : Type z} {Val : Type v}
    (D : DynSys S A O) (rf : RoleFrame S Val) : DynSys S A O where
  proc := D.proc
  obs := D.obs
  guard s := D.guard s ∧ rf.toGuard s

/-- **`roleBoundSitOpPreservesNarrowing` (`0` axioms):**
Composing two role-bound `SitOp`s via `SitOp.narrow` preserves narrowing semantics identically:
1. `(roleBindSitOp op₁ rf₁).narrow (roleBindSitOp op₂ rf₂)` admits `σ` under `H` iff
   `(op₁.narrow op₂).admits H σ` AND both role frames' required slots are satisfied at `σ`;
2. Equivalently, it admits `σ` iff both individual role-bound operators admit `σ`
   (directly extending `SituationOperator.situationNarrowComp`);
3. On `DynSys`, binding a `RoleFrame` preserves backward `ViabilityKernel` reflection. -/
theorem roleBoundSitOpPreservesNarrowing {S : Type u} {A : Type w} {O : Type z} {Val : Type v}
    (op₁ op₂ : SitOp S) (rf₁ rf₂ : RoleFrame S Val) (H : S → Prop) (σ : S)
    (D : DynSys S A O) (s₀ : S) :
    (((roleBindSitOp op₁ rf₁).narrow (roleBindSitOp op₂ rf₂)).admits H σ ↔
      (op₁.narrow op₂).admits H σ ∧ rf₁.toGuard σ ∧ rf₂.toGuard σ) ∧
    (((roleBindSitOp op₁ rf₁).narrow (roleBindSitOp op₂ rf₂)).admits H σ ↔
      (roleBindSitOp op₁ rf₁).admits H σ ∧ (roleBindSitOp op₂ rf₂).admits H σ) ∧
    (ViabilityKernel (roleBindDynSys D rf₁).proc (roleBindDynSys D rf₁).guard s₀ →
      ViabilityKernel D.proc D.guard s₀) := by
  have hComp := situationNarrowComp (roleBindSitOp op₁ rf₁) (roleBindSitOp op₂ rf₂) H σ
  have hBase := situationNarrowComp op₁ op₂ H σ
  refine ⟨?_, hComp, fun hKern t hReach => (hKern t hReach).1⟩
  constructor
  · intro hAd
    have ⟨⟨⟨hPhi1, hRf1⟩, hH, hGam1⟩, ⟨⟨hPhi2, hRf2⟩, _, hGam2⟩⟩ := hComp.mp hAd
    exact ⟨hBase.mpr ⟨⟨hPhi1, hH, hGam1⟩, ⟨hPhi2, hH, hGam2⟩⟩, hRf1, hRf2⟩
  · rintro ⟨hNarrow, hRf1, hRf2⟩
    have ⟨⟨hPhi1, hH, hGam1⟩, ⟨hPhi2, _, hGam2⟩⟩ := hBase.mp hNarrow
    exact hComp.mpr ⟨⟨⟨hPhi1, hRf1⟩, hH, hGam1⟩, ⟨⟨hPhi2, hRf2⟩, hH, hGam2⟩⟩

private theorem checkMarkersBoundMissingYieldsOpenLocus {Val : Type v}
    (bindings : List (RoleBinding Val)) :
    ∀ (ms : List ThematicMarker) (m : ThematicMarker),
      m ∈ ms → findRoleBinding m bindings = none →
      checkMarkersBound bindings ms = .openLocus
  | [], _, hMem, _ => nomatch hMem
  | hd :: tl, m, hMem, hMiss => by
    unfold checkMarkersBound
    cases hMem with
    | head =>
      rw [hMiss]
    | tail _ hTail =>
      cases findRoleBinding hd bindings with
      | none => rfl
      | some _ => exact checkMarkersBoundMissingYieldsOpenLocus bindings tl m hTail hMiss

/-- **`missingRequiredRoleYieldsQue` (`0` axioms):**
Whenever any required thematic role slot (`以`/`于`/`自`/`至`) is missing from `rf.bindings`:
1. `rf.checkRequired` returns `.openLocus` (`缺`, never silently defaulted to `.allow`);
2. `rf.checkRequired ≠ .allow`;
3. `¬ rf.hasAllRequired`;
4. NO state `σ` is admitted by `roleBindSitOp op rf` under any hypothesis `H`. -/
theorem missingRequiredRoleYieldsQue {S : Type u} {Val : Type v}
    (op : SitOp S) (rf : RoleFrame S Val) (H : S → Prop)
    {m : ThematicMarker} (hReq : m ∈ rf.required) (hMiss : findRoleBinding m rf.bindings = none) :
    rf.checkRequired = .openLocus ∧
    rf.checkRequired ≠ .allow ∧
    ¬ rf.hasAllRequired ∧
    (∀ σ : S, ¬ (roleBindSitOp op rf).admits H σ) := by
  have hQue : rf.checkRequired = .openLocus :=
    checkMarkersBoundMissingYieldsOpenLocus rf.bindings rf.required m hReq hMiss
  refine ⟨hQue, ?_, ?_, ?_⟩
  · intro hAllow
    exact TriVerdict.noConfusion (hQue.symm.trans hAllow)
  · intro hAll
    obtain ⟨b, hb⟩ := hAll m hReq
    rw [hMiss] at hb
    cases hb
  · intro σ hAd
    obtain ⟨b, hb, _⟩ := hAd.1.2.2 m hReq
    rw [hMiss] at hb
    cases hb

private theorem hasConflictForTrueOfMemNe {Val : Type v} {eqB : Val → Val → Bool}
    (hSound : ∀ x y : Val, eqB x y = true ↔ x = y)
    {m : ThematicMarker} {v : Val} :
    ∀ {bs : List (RoleBinding Val)} {b : RoleBinding Val},
      b ∈ bs → b.marker = m → v ≠ b.filler →
      hasConflictFor eqB m v bs = true
  | [], _, hMem, _, _ => nomatch hMem
  | hd :: tl, b, hMem, hMark, hNe => by
    unfold hasConflictFor
    cases hMem with
    | head =>
      have hm : m.beqBool hd.marker = true :=
        (thematicMarkerBeqBoolTrueIff (a := m) (b := hd.marker)).mpr hMark.symm
      rw [hm]
      cases hEq : eqB v hd.filler with
      | false => rfl
      | true => exact False.elim (hNe ((hSound v hd.filler).mp hEq))
    | tail _ hTail =>
      have ih := hasConflictForTrueOfMemNe hSound hTail hMark hNe
      cases hm : m.beqBool hd.marker with
      | false => exact ih
      | true =>
        cases he : eqB v hd.filler with
        | false => rfl
        | true => exact ih

private theorem hasAnyRoleConflictTrueOfMem {Val : Type v} {eqB : Val → Val → Bool}
    (hSound : ∀ x y : Val, eqB x y = true ↔ x = y) :
    ∀ {bs : List (RoleBinding Val)} {b₁ b₂ : RoleBinding Val},
      b₁ ∈ bs → b₂ ∈ bs → b₁.marker = b₂.marker → b₁.filler ≠ b₂.filler →
      hasAnyRoleConflict eqB bs = true
  | [], _, _, h1, _, _, _ => nomatch h1
  | hd :: tl, b₁, b₂, h1, h2, hMark, hNe => by
    unfold hasAnyRoleConflict
    cases h1 with
    | head =>
      cases h2 with
      | head => exact False.elim (hNe rfl)
      | tail _ h2t =>
        have hc := hasConflictForTrueOfMemNe hSound h2t hMark.symm hNe
        rw [hc]
    | tail _ h1t =>
      cases h2 with
      | head =>
        have hc := hasConflictForTrueOfMemNe hSound h1t hMark (fun heq => hNe heq.symm)
        rw [hc]
      | tail _ h2t =>
        have ih := hasAnyRoleConflictTrueOfMem hSound h1t h2t hMark hNe
        cases hc : hasConflictFor eqB hd.marker hd.filler tl with
        | true => rfl
        | false => exact ih

/-- **`conflictingDuplicateRoleRejected` (`0` axioms):**
Whenever `rf.bindings` contains two bindings for the same thematic marker with distinct
fillers (under any sound boolean equality `eqB`), `rf.validateWith eqB` fails closed
with `TriVerdict.reject` (`悖`), never returns `.allow`, violates `noConflictingDuplicates`,
and admits NO state `σ` under `roleBindSitOp op rf`. -/
theorem conflictingDuplicateRoleRejected {S : Type u} {Val : Type v}
    (op : SitOp S) (rf : RoleFrame S Val) (H : S → Prop)
    (eqB : Val → Val → Bool) (hSound : ∀ x y : Val, eqB x y = true ↔ x = y)
    {b₁ b₂ : RoleBinding Val}
    (h1 : b₁ ∈ rf.bindings) (h2 : b₂ ∈ rf.bindings)
    (hMark : b₁.marker = b₂.marker) (hNe : b₁.filler ≠ b₂.filler) :
    rf.validateWith eqB = .reject ∧
    rf.validateWith eqB ≠ .allow ∧
    ¬ rf.noConflictingDuplicates ∧
    (∀ σ : S, ¬ (roleBindSitOp op rf).admits H σ) := by
  have hConf : hasAnyRoleConflict eqB rf.bindings = true :=
    hasAnyRoleConflictTrueOfMem hSound h1 h2 hMark hNe
  have hRej : rf.validateWith eqB = .reject := by
    unfold RoleFrame.validateWith
    rw [hConf]
  refine ⟨hRej, ?_, ?_, ?_⟩
  · intro hAllow
    exact TriVerdict.noConfusion (hRej.symm.trans hAllow)
  · intro hNoConf
    exact hNe (hNoConf b₁ b₂ h1 h2 hMark)
  · intro σ hAd
    exact hNe (hAd.1.2.1 b₁ b₂ h1 h2 hMark)

/-! ## 3. Anaphora Resolution Bridge (`FocusStack` `临`/`其` → `TriVerdict`) -/

/-- Attention focus stack `临` backing zero-guessing anaphora resolution (`其`). -/
abbrev FocusStack (Id : Type u) (Dom : Type v) := List (FocusEntry Id Dom)

/-- Bridge connecting a `FocusStack` and query predicate to deterministic `TriVerdict` outcomes. -/
structure AnaphoraResolutionBridge (Id : Type u) (Dom : Type v) where
  stack : FocusStack Id Dom
  matchesHint : FocusEntry Id Dom → Bool

/-- Deterministic resolution outcome produced by the bridge. -/
def AnaphoraResolutionBridge.resolve {Id : Type u} {Dom : Type v}
    (b : AnaphoraResolutionBridge Id Dom) : FocusResolution Id Dom :=
  resolveFocus b.matchesHint b.stack

/-- Epistemic `TriVerdict` projection (`定` on unique match, `缺` on missing or tied). -/
def AnaphoraResolutionBridge.verdict {Id : Type u} {Dom : Type v}
    (b : AnaphoraResolutionBridge Id Dom) : TriVerdict :=
  b.resolve.toTriVerdict

/-- **`ambiguousAnaphoraNeverGuesses` (`0` axioms):**
Whenever two matching entries tie at the maximal `(scopeDepth, weight)` key on the `临` focus
stack, `AnaphoraResolutionBridge` returns `.ambiguous`, emits `TriVerdict.openLocus` (`缺`),
never emits `.allow`, and never guesses `.unique e` for any candidate. Reuses
`FocusCombinators.focusResolveAmbiguousEmitsQue`. -/
theorem ambiguousAnaphoraNeverGuesses {Id : Type u} {Dom : Type v}
    (b : AnaphoraResolutionBridge Id Dom)
    (p m s : FocusStack Id Dom) (e₁ e₂ : FocusEntry Id Dom)
    (hFilter : filterFocus b.matchesHint b.stack = p ++ e₁ :: m ++ e₂ :: s)
    (hTie : e₁.sameKey e₂)
    (hMaxP : ∀ x, x ∈ p → x.ltKey e₁)
    (hMaxM : ∀ x, x ∈ m → x.leKey e₁)
    (hMaxS : ∀ x, x ∈ s → x.leKey e₁) :
    (∃ cands : FocusStack Id Dom, b.resolve = .ambiguous cands) ∧
    b.verdict = .openLocus ∧
    b.verdict ≠ .allow ∧
    (∀ e : FocusEntry Id Dom, b.resolve ≠ .unique e) := by
  obtain ⟨cands, hAmb, hVer⟩ :=
    focusResolveAmbiguousEmitsQue b.matchesHint b.stack p m s e₁ e₂ hFilter hTie hMaxP hMaxM hMaxS
  refine ⟨⟨cands, hAmb⟩, hVer, ?_, ?_⟩
  · intro hAllow
    exact TriVerdict.noConfusion (hVer.symm.trans hAllow)
  · intro e hUniq
    unfold AnaphoraResolutionBridge.resolve at hUniq
    rw [hAmb] at hUniq
    cases hUniq

/-- **`uniqueFocusResolvesCleanly` (`0` axioms):**
Anaphora resolves to `.unique e` iff `e` is the unique strict `(scopeDepth, weight)` maximum among
matching entries on `临`, in which case the verdict is `TriVerdict.allow` (`定`). Reuses
`FocusCombinators.focusResolveUniqueIff`. -/
theorem uniqueFocusResolvesCleanly {Id : Type u} {Dom : Type v}
    (b : AnaphoraResolutionBridge Id Dom) (e : FocusEntry Id Dom) :
    (b.resolve = .unique e ↔ UniqueMaxFocus (filterFocus b.matchesHint b.stack) e) ∧
    (UniqueMaxFocus (filterFocus b.matchesHint b.stack) e → b.verdict = .allow) := by
  have hIff := focusResolveUniqueIff b.matchesHint b.stack e
  refine ⟨hIff, ?_⟩
  intro hMax
  unfold AnaphoraResolutionBridge.verdict AnaphoraResolutionBridge.resolve
  rw [hIff.mpr hMax]
  rfl

private theorem filterFocusAllFalseEmpty {Id : Type u} {Dom : Type v}
    (matchesHint : FocusEntry Id Dom → Bool) :
    ∀ entries : FocusStack Id Dom,
      (∀ e, e ∈ entries → matchesHint e = false) →
      filterFocus matchesHint entries = []
  | [], _ => rfl
  | e :: rest, hNone => by
    unfold filterFocus
    rw [hNone e (List.Mem.head rest)]
    exact filterFocusAllFalseEmpty matchesHint rest (fun x hx => hNone x (List.Mem.tail e hx))

/-- **`missingFocusYieldsQue` (`0` axioms):**
When no entry on the `临` focus stack matches the hint predicate, `AnaphoraResolutionBridge`
returns `.missing`, emits `TriVerdict.openLocus` (`缺`), never emits `.allow`, and never binds
`.unique e`. -/
theorem missingFocusYieldsQue {Id : Type u} {Dom : Type v}
    (b : AnaphoraResolutionBridge Id Dom)
    (hNone : ∀ e, e ∈ b.stack → b.matchesHint e = false) :
    b.resolve = .missing ∧
    b.verdict = .openLocus ∧
    b.verdict ≠ .allow ∧
    (∀ e : FocusEntry Id Dom, b.resolve ≠ .unique e) := by
  have hEmpty : filterFocus b.matchesHint b.stack = [] :=
    filterFocusAllFalseEmpty b.matchesHint b.stack hNone
  have hMiss : b.resolve = .missing := by
    unfold AnaphoraResolutionBridge.resolve resolveFocus
    rw [hEmpty]
    rfl
  refine ⟨hMiss, ?_, ?_, ?_⟩
  · unfold AnaphoraResolutionBridge.verdict
    rw [hMiss]
    rfl
  · intro hAllow
    unfold AnaphoraResolutionBridge.verdict at hAllow
    rw [hMiss] at hAllow
    exact TriVerdict.noConfusion hAllow
  · intro e hUniq
    rw [hMiss] at hUniq
    cases hUniq

/-! ## 4. Causative Intervention Dynamics (`使` / `SurgicalIntervention` → `DynSys`) -/

/-- Lift a modular system's passive evolution (`passiveStep`) into a `UnifiedDynamicsBus.DynSys`. -/
def dynSysOfModularPassive {S : Type u} {Idx : Type v} {Val : Idx → Type w}
    {Mech : Type z} {O : Type u'}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (obs : S → O) (guard : S → Prop) : DynSys S Unit O where
  proc := { step s _ t := t = passiveStep M sys s }
  obs := obs
  guard := guard

/-- Lift a causative `使` surgical intervention (`causativeLiftDo`) into a
`UnifiedDynamicsBus.DynSys`. -/
def dynSysOfCausativeDo {S : Type u} {Idx : Type v} {Val : Idx → Type w}
    {Mech : Type z} {O : Type u'}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (target : Idx) (liftMech : Mech)
    (obs : S → O) (guard : S → Prop) : DynSys S Unit O where
  proc := { step s _ t := t = causativeLiftDo M sys target liftMech s }
  obs := obs
  guard := guard

/-- Bundled causative intervention scenario connecting `SurgicalIntervention` write-isolation with
passive and intervened `UnifiedDynamicsBus.DynSys` dynamics. -/
structure CausativeInterventionDynamics (S : Type u) (Idx : Type v)
    (Val : Idx → Type w) (Mech : Type z) (O : Type u') where
  model : ModularSystem S Idx Val Mech
  sys : Idx → Mech
  causalScope : Idx → Idx → Prop
  interventions : Idx → Mech → Prop
  target : Idx
  liftMech : Mech
  obs : S → O
  guard : S → Prop
  isolated : ModularWriteIsolated model sys causalScope interventions
  allowed : interventions target liftMech

/-- Passive `DynSys` view of a `CausativeInterventionDynamics` scenario. -/
def CausativeInterventionDynamics.passiveSys
    {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {O : Type u'}
    (c : CausativeInterventionDynamics S Idx Val Mech O) : DynSys S Unit O :=
  dynSysOfModularPassive c.model c.sys c.obs c.guard

/-- Causatively intervened (`使`) `DynSys` view of a `CausativeInterventionDynamics` scenario. -/
def CausativeInterventionDynamics.intervenedSys
    {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {O : Type u'}
    (c : CausativeInterventionDynamics S Idx Val Mech O) : DynSys S Unit O :=
  dynSysOfCausativeDo c.model c.sys c.target c.liftMech c.obs c.guard

/-- **`interventionRedirectsTrajectory` (`0` axioms):**
Whenever a causative intervention `使` alters the readout of `target` relative to `passiveStep`
at state `s`:
1. The intervened next state differs strictly from the passive next state;
2. The intervened trajectory reaches a distinct state from passive evolution in one step;
3. Every non-downstream channel `j` (`¬ c.causalScope c.target j`) remains bit-identical to passive
   evolution (reusing `FocusCombinators.causativeLiftOnIsolatedSystem`). -/
theorem interventionRedirectsTrajectory
    {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {O : Type u'}
    (c : CausativeInterventionDynamics S Idx Val Mech O)
    (effectPred : Val c.target → Prop)
    (hEnforces : ∀ x : S, effectPred (c.model.channel c.target
      (doStep c.model c.sys c.target c.liftMech x)))
    (s : S)
    (hDiff : c.model.channel c.target (causativeLiftDo c.model c.sys c.target c.liftMech s) ≠
             c.model.channel c.target (passiveStep c.model c.sys s)) :
    let nextPass := passiveStep c.model c.sys s
    let nextDo := causativeLiftDo c.model c.sys c.target c.liftMech s
    nextDo ≠ nextPass ∧
    c.passiveSys.proc.step s () nextPass ∧
    c.intervenedSys.proc.step s () nextDo ∧
    effectPred (c.model.channel c.target nextDo) ∧
    (∀ j : Idx, ¬ c.causalScope c.target j →
      c.model.channel j nextDo = c.model.channel j nextPass) := by
  have ⟨hEff, hNonDown⟩ := causativeLiftOnIsolatedSystem c.model c.sys
    c.causalScope c.interventions c.target c.liftMech effectPred c.isolated c.allowed hEnforces
  refine ⟨fun hEq => hDiff (congrArg (c.model.channel c.target) hEq),
    rfl, rfl, hEff s, fun j hOut => hNonDown j s hOut⟩

/-- Concrete `CausativeInterventionDynamics` witness built on `SurgicalIntervention.ConfoundedRoosterModel`:
passive dawn drives `X = Y = Z` keeping `roosterWindow = true` invariant; causative `使` overrides
`X ← const true` while leaving `Z` and `Y` untouched. -/
def roosterCausativeWitness :
    CausativeInterventionDynamics (Bool × Bool × Bool) RoosterChan
      (fun _ => Bool) ((Bool × Bool × Bool) → Bool) Bool where
  model := ConfoundedRoosterModel
  sys := ConfoundedRoosterModel.mech
  causalScope := roosterScope
  interventions := roosterDoCrow
  target := .X
  liftMech := fun _ => true
  obs := roosterWindow
  guard s := roosterWindow s = true
  isolated := by
    refine ⟨fun _ => rfl, ?_⟩
    intro i _ j _ ⟨hi, _⟩ hNotScope
    subst hi
    cases j
    · rfl
    · exact False.elim (hNotScope rfl)
    · rfl
  allowed := ⟨rfl, fun _ => rfl⟩

/-- **`interventionBreaksPriorInvariantWitness` (`0` axioms):**
On `roosterCausativeWitness` starting from `(false, false, false)`:
1. Under passive dynamics, `guard` (`roosterWindow s = true`) is preserved from `(false, false, false)`
   along all reachable states (`ViabilityKernel` holds);
2. Under causative intervention `使` (`do(X ← const true)`), `(false, false, false)` steps to
   `(false, true, false)` where `roosterWindow = false`, breaking both `Invariant` and
   `ViabilityKernel`;
3. Non-downstream channels `Z` and `Y` remain untouched (`false`), proving the invariant break is
   strictly due to the surgical intervention on `X`. -/
theorem interventionBreaksPriorInvariantWitness :
    let s₀ : Bool × Bool × Bool := (false, false, false)
    let nextPass := passiveStep roosterCausativeWitness.model roosterCausativeWitness.sys s₀
    let nextDo := causativeLiftDo roosterCausativeWitness.model roosterCausativeWitness.sys
      roosterCausativeWitness.target roosterCausativeWitness.liftMech s₀
    ViabilityKernel roosterCausativeWitness.passiveSys.proc roosterCausativeWitness.guard s₀ ∧
    nextDo ≠ nextPass ∧
    roosterCausativeWitness.model.channel .Z nextDo =
      roosterCausativeWitness.model.channel .Z nextPass ∧
    roosterCausativeWitness.model.channel .Y nextDo =
      roosterCausativeWitness.model.channel .Y nextPass ∧
    ¬ Invariant roosterCausativeWitness.intervenedSys.proc roosterCausativeWitness.guard ∧
    ¬ ViabilityKernel roosterCausativeWitness.intervenedSys.proc
        roosterCausativeWitness.guard s₀ := by
  intro s₀ nextPass nextDo
  have hPassViab : ViabilityKernel roosterCausativeWitness.passiveSys.proc
      roosterCausativeWitness.guard s₀ := by
    have hInv : Invariant roosterCausativeWitness.passiveSys.proc
        (fun s => s.2.1 = s.2.2) := by
      intro _ _ t hStep _
      rw [hStep]
      rfl
    intro t hReach
    have hEq : t.2.1 = t.2.2 := hInv.reach hReach rfl
    show roosterWindow t = true
    unfold roosterWindow
    cases t with
    | mk z xy =>
      cases xy with
      | mk x y =>
        change x = y at hEq
        subst hEq
        cases x <;> rfl
  have hRedirect := interventionRedirectsTrajectory roosterCausativeWitness
    (effectPred := fun v => v = true) (fun _ => rfl) s₀ (fun h => Bool.noConfusion h)
  have hBreakDo : ¬ Invariant roosterCausativeWitness.intervenedSys.proc
      roosterCausativeWitness.guard := by
    intro hInv
    have hBad : roosterWindow (false, true, false) = true := hInv s₀ () (false, true, false) rfl rfl
    exact Bool.noConfusion hBad
  have hNotViabDo : ¬ ViabilityKernel roosterCausativeWitness.intervenedSys.proc
      roosterCausativeWitness.guard s₀ := by
    intro hKern
    have hBad : roosterWindow (false, true, false) = true :=
      hKern (false, true, false) (Reach.ofStep (a := ()) rfl)
    exact Bool.noConfusion hBad
  exact ⟨hPassViab, hRedirect.1,
    hRedirect.2.2.2.2 .Z (fun h => RoosterChan.noConfusion h),
    hRedirect.2.2.2.2 .Y (fun h => RoosterChan.noConfusion h),
    hBreakDo, hNotViabDo⟩

/-! ## 5. Nominalization Slice Bridge (`所` Image & `者` `ZheCarrier` under `CarrierExpansion`) -/

/-- Transition process induced by restricting `P` to a `者` (`ZheCarrier`) slice. -/
def zheSliceProc {S : Type u} {A : Type w} (P : Process S A) (slice : S → Prop) :
    Process (ZheCarrier S slice) A where
  step c₁ a c₂ := P.step c₁.val a c₂.val

/-- `DynSys` induced by restricting `D` to a `者` (`ZheCarrier`) slice. -/
def zheSliceDynSys {S : Type u} {A : Type w} {O : Type z}
    (D : DynSys S A O) (slice : S → Prop) : DynSys (ZheCarrier S slice) A O where
  proc := zheSliceProc D.proc slice
  obs c := D.obs c.val
  guard c := D.guard c.val

/-- Constructive equality on `ZheCarrier S slice` from equality of underlying values. -/
private theorem zheCarrierExt {S : Type u} {slice : S → Prop}
    {a b : ZheCarrier S slice} (h : a.val = b.val) : a = b := by
  cases a with
  | mk va ha =>
    cases b with
    | mk vb hb =>
      change va = vb at h
      subst h
      rfl

/-- Canonical `OpenCarrierDynamics.CarrierExpansion` embedding a `者` slice into its ambient carrier. -/
def zheSliceExpansion {S : Type u} {A : Type w} (P : Process S A) (slice : S → Prop) :
    CarrierExpansion (zheSliceProc P slice) P where
  emb c := c.val
  embInj _ _ h := zheCarrierExt h
  stepPres _ _ _ h := h
  stepReflect _ _ _ h := h

/-- **`zheSliceRestrictedUnderExpansion` (`0` axioms):**
Given a `CarrierExpansion e` from `P₁` to `P₂` and compatible slice predicates (`∀ s, slice₂ (e.emb s) ↔ slice₁ s`):
1. `e` lifts to a `CarrierExpansion` between the restricted `者` slices `zheSliceProc P₁ slice₁`
   and `zheSliceProc P₂ slice₂`;
2. Whenever `NoEscape e` holds and `slice₁` is forward-closed under `P₁`-steps, the lifted `者`
   slice expansion also satisfies `NoEscape`;
3. For any compatible guards (`∀ s, G₂ (e.emb s) ↔ G₁ s`), `ViabilityKernel` transfers faithfully
   both ways across the expanded `者` slices (`conservativeExtensionViabilityIff`). -/
theorem zheSliceRestrictedUnderExpansion
    {S₁ : Type u} {S₂ : Type v} {A : Type w}
    {P₁ : Process S₁ A} {P₂ : Process S₂ A}
    (e : CarrierExpansion P₁ P₂)
    (slice₁ : S₁ → Prop) (slice₂ : S₂ → Prop)
    (hSliceCompat : ∀ s : S₁, slice₂ (e.emb s) ↔ slice₁ s)
    (hNoEsc : NoEscape e)
    (hSliceClosed : ∀ s a t, slice₁ s → P₁.step s a t → slice₁ t)
    {G₁ : S₁ → Prop} {G₂ : S₂ → Prop}
    (hGuardCompat : ∀ s : S₁, G₂ (e.emb s) ↔ G₁ s) :
    ∃ eSlice : CarrierExpansion (zheSliceProc P₁ slice₁) (zheSliceProc P₂ slice₂),
      (∀ c, (eSlice.emb c).val = e.emb c.val) ∧
      NoEscape eSlice ∧
      (∀ c : ZheCarrier S₁ slice₁,
        ViabilityKernel (zheSliceProc P₂ slice₂) (fun x => G₂ x.val) (eSlice.emb c) ↔
          ViabilityKernel (zheSliceProc P₁ slice₁) (fun x => G₁ x.val) c) := by
  let eSlice : CarrierExpansion (zheSliceProc P₁ slice₁) (zheSliceProc P₂ slice₂) :=
    { emb c := ⟨e.emb c.val, (hSliceCompat c.val).mpr c.sat⟩
      embInj _ _ h := zheCarrierExt (e.embInj _ _ (congrArg ZheCarrier.val h))
      stepPres _ _ _ h := e.stepPres _ _ _ h
      stepReflect _ _ _ h := e.stepReflect _ _ _ h }
  have hNoEscSlice : NoEscape eSlice := by
    intro c₁ a c₂ hStep
    obtain ⟨t₁, hStep₁, hEq⟩ := stepLiftOfNoEscape hNoEsc c₁.val a c₂.val hStep
    have ht₁ : slice₁ t₁ := hSliceClosed c₁.val a t₁ c₁.sat hStep₁
    refine ⟨⟨t₁, ht₁⟩, ?_⟩
    exact zheCarrierExt hEq.symm
  refine ⟨eSlice, fun _ => rfl, hNoEscSlice, fun c => ?_⟩
  exact conservativeExtensionViabilityIff hNoEscSlice (fun x => hGuardCompat x.val) c

/-- **`suoImageRespectsDynHom` (`0` axioms):**
Whenever a `DynHom f : DynHom D₁ D₂` intertwines two agent–patient relations `V₁` and `V₂`
(`∀ x y, V₁ x y → V₂ (f.onState x) (f.onState y)`):
1. `f.onState` maps the `所` patient image `suoPatientImage V₁` into `suoPatientImage V₂`;
2. By the `所` adjoint transpose (`FocusCombinators.suoAdjointPatientImageIff`), any predicate
   `Q₂` holding on `suoPatientImage V₂` holds on `Q₂ (f.onState y)` for all `V₁`-related `(x, y)`;
3. Restriction yields a canonical `DynHom` between the `所`-image `ZheCarrier` slices
   `zheSliceDynSys D₁ (suoPatientImage V₁)` and `zheSliceDynSys D₂ (suoPatientImage V₂)`. -/
theorem suoImageRespectsDynHom
    {S₁ : Type u} {A₁ : Type w} {O₁ : Type v}
    {S₂ : Type u'} {A₂ : Type w} {O₂ : Type v'}
    {D₁ : DynSys S₁ A₁ O₁} {D₂ : DynSys S₂ A₂ O₂}
    (f : DynHom D₁ D₂)
    (V₁ : S₁ → S₁ → Prop) (V₂ : S₂ → S₂ → Prop)
    (hRelMap : ∀ x y : S₁, V₁ x y → V₂ (f.onState x) (f.onState y)) :
    (∀ y : S₁, suoPatientImage V₁ y → suoPatientImage V₂ (f.onState y)) ∧
    (∀ Q₂ : S₂ → Prop,
      (∀ z : S₂, suoPatientImage V₂ z → Q₂ z) ↔
        (∀ x y : S₂, V₂ x y → Q₂ y)) ∧
    (∀ Q₂ : S₂ → Prop,
      (∀ z : S₂, suoPatientImage V₂ z → Q₂ z) →
      (∀ x y : S₁, V₁ x y → Q₂ (f.onState y))) ∧
    ∃ fSuo : DynHom (zheSliceDynSys D₁ (suoPatientImage V₁))
                    (zheSliceDynSys D₂ (suoPatientImage V₂)),
      (∀ c, (fSuo.onState c).val = f.onState c.val) ∧
      fSuo.onObs = f.onObs := by
  have hPush : ∀ y : S₁, suoPatientImage V₁ y → suoPatientImage V₂ (f.onState y) :=
    fun y ⟨x, hV⟩ => ⟨f.onState x, hRelMap x y hV⟩
  let fSuo : DynHom (zheSliceDynSys D₁ (suoPatientImage V₁))
                    (zheSliceDynSys D₂ (suoPatientImage V₂)) :=
    { onState c := ⟨f.onState c.val, hPush c.val c.sat⟩
      onObs := f.onObs
      stepForward c₁ a c₂ hStep := f.stepForward c₁.val a c₂.val hStep
      obsComm c := f.obsComm c.val
      guardPull c hG := f.guardPull c.val hG }
  exact ⟨hPush,
    fun Q₂ => suoAdjointPatientImageIff V₂ Q₂,
    fun Q₂ hAll x y hV =>
      (suoAdjointPatientImageIff V₂ Q₂).mp hAll (f.onState x) (f.onState y) (hRelMap x y hV),
    fSuo, fun _ => rfl, rfl⟩

/-- **`expansionSplitsOldZheSliceWitness` (`0` axioms):**
Reusing `OpenCarrierDynamics.{oldLoopProc, leakyExtProc, leakyExtExp, oldLoopGuard, leakyExtGuard}`:
1. The unrestricted expanded slice `fun _ : Option Unit => True` agrees with `oldLoopGuard` on all
   old states `some s`, yet breaks `NoEscape` and destroys `ViabilityKernel` at `⟨some (), trivial⟩`
   via the single leaky step `some () → none`;
2. Restricting the expanded slice to `leakyExtGuard` (excluding `none`) restores both `NoEscape`
   and `ViabilityKernel` at `⟨some (), trivial⟩`. -/
theorem expansionSplitsOldZheSliceWitness :
    let oldSlice : Unit → Prop := oldLoopGuard
    let wideSlice : Option Unit → Prop := fun _ => True
    let restrSlice : Option Unit → Prop := leakyExtGuard
    (∀ s : Unit, wideSlice (leakyExtExp.emb s) ↔ oldSlice s) ∧
    ViabilityKernel (zheSliceProc oldLoopProc oldSlice) (fun c => oldLoopGuard c.val)
      ⟨(), trivial⟩ ∧
    (¬ ViabilityKernel (zheSliceProc leakyExtProc wideSlice) (fun c => leakyExtGuard c.val)
      ⟨leakyExtExp.emb (), trivial⟩) ∧
    (∃ eRestr : CarrierExpansion (zheSliceProc oldLoopProc oldSlice)
                                 (zheSliceProc leakyExtProc restrSlice),
      NoEscape eRestr ∧
      ViabilityKernel (zheSliceProc leakyExtProc restrSlice) (fun c => leakyExtGuard c.val)
        (eRestr.emb ⟨(), trivial⟩)) := by
  intro oldSlice wideSlice restrSlice
  have hOldViab : ViabilityKernel (zheSliceProc oldLoopProc oldSlice)
      (fun c => oldLoopGuard c.val) ⟨(), trivial⟩ :=
    fun _ _ => trivial
  have hWideFails : ¬ ViabilityKernel (zheSliceProc leakyExtProc wideSlice)
      (fun c => leakyExtGuard c.val) ⟨leakyExtExp.emb (), trivial⟩ := by
    intro hKern
    have hBad : leakyExtGuard none :=
      hKern ⟨none, trivial⟩ (Reach.ofStep (a := ()) (by trivial))
    exact hBad
  let eRestr : CarrierExpansion (zheSliceProc oldLoopProc oldSlice)
                                (zheSliceProc leakyExtProc restrSlice) :=
    { emb c := ⟨Option.some c.val, by cases c.val; trivial⟩
      embInj _ _ h := zheCarrierExt (Option.some.inj (congrArg ZheCarrier.val h))
      stepPres c₁ _ c₂ h := by cases c₁.val; cases c₂.val; exact h
      stepReflect c₁ _ c₂ h := by cases c₁.val; cases c₂.val; exact h }
  have hRestrNoEsc : NoEscape eRestr := by
    intro c₁ _ c₂ _
    cases c₁ with
    | mk u hu =>
      cases u
      cases c₂ with
      | mk o ho =>
        cases o with
        | some v =>
          cases v
          exact ⟨⟨(), trivial⟩, rfl⟩
        | none => exact False.elim ho
  have hRestrViab : ViabilityKernel (zheSliceProc leakyExtProc restrSlice)
      (fun c => leakyExtGuard c.val) (eRestr.emb ⟨(), trivial⟩) :=
    conservativeExtensionPreservesViability hRestrNoEsc (fun c _ => by cases c.val; trivial) hOldViab
  exact ⟨fun s => by cases s; exact Iff.rfl, hOldViab, hWideFails,
    eRestr, hRestrNoEsc, hRestrViab⟩

/-! ## 6. Epistemic Wall Clause Composition (`ModeLedger` / `forkJoinStratum` across `若…且…则…`) -/

/-- Structural role of a clause inside a `若…且…则…` clause chain. -/
inductive ClauseRole where
  | conditionRuo  -- 若: antecedent clause
  | conjunctQie   -- 且: conjoined premise clause
  | consequentZe  -- 则: consequent clause
  deriving BEq, DecidableEq

/-- A clause paired with its `RehearsalAndMing.ModeLedger`. -/
structure ClauseEntry where
  role : ClauseRole
  ledger : ModeLedger

/-- Left-fold clause chains using `RehearsalAndMing.forkJoinLedger` (conservative join). -/
def foldClauseChain (acc : ModeLedger) : List ClauseEntry → ModeLedger
  | [] => acc
  | c :: rest => foldClauseChain (forkJoinLedger acc c.ledger) rest

/-- Compose a `若…且…则…` clause chain starting from pure analytic `ModeLedger.cleanLi`. -/
def composeClauseChain (clauses : List ClauseEntry) : ModeLedger :=
  foldClauseChain ModeLedger.cleanLi clauses

private theorem forkJoinLedgerCleanLi (m₁ m₂ : ModeLedger)
    (h1 : IsCleanS1Ledger m₁) (h2 : IsCleanS1Ledger m₂) :
    IsCleanS1Ledger (forkJoinLedger m₁ m₂) := by
  obtain ⟨hs1, hy1, hg1⟩ := h1
  obtain ⟨hs2, hy2, hg2⟩ := h2
  unfold forkJoinLedger
  rw [hs1, hs2, hy1, hy2, hg1, hg2]
  exact ⟨rfl, rfl, rfl⟩

private theorem foldClauseChainCleanLi (acc : ModeLedger) :
    ∀ clauses : List ClauseEntry,
      IsCleanS1Ledger acc →
      (∀ c, c ∈ clauses → IsCleanS1Ledger c.ledger) →
      IsCleanS1Ledger (foldClauseChain acc clauses)
  | [], hAcc, _ => hAcc
  | c :: rest, hAcc, hAll =>
    foldClauseChainCleanLi (forkJoinLedger acc c.ledger) rest
      (forkJoinLedgerCleanLi acc c.ledger hAcc (hAll c (List.Mem.head rest)))
      (fun x hx => hAll x (List.Mem.tail c hx))

/-- **`pureLiClauseChainStaysPureLi` (`0` axioms):**
Every `若…且…则…` clause chain composed solely of pure `理` (`IsCleanS1Ledger`) clauses remains
pure `理` (`stratum = .s1`, empty `yuanTags`, empty `yanGuards`, `stratumRank = 1`). -/
theorem pureLiClauseChainStaysPureLi (clauses : List ClauseEntry)
    (hAll : ∀ c, c ∈ clauses → IsCleanS1Ledger c.ledger) :
    IsCleanS1Ledger (composeClauseChain clauses) ∧
    stratumRank (composeClauseChain clauses).stratum = 1 := by
  have hClean := foldClauseChainCleanLi ModeLedger.cleanLi clauses ⟨rfl, rfl, rfl⟩ hAll
  refine ⟨hClean, ?_⟩
  unfold composeClauseChain
  rw [hClean.1]
  rfl

private theorem forkJoinLedgerWenLeft (m₁ m₂ : ModeLedger)
    (h1 : m₁.stratum = .uStratum) :
    forkJoinLedger m₁ m₂ = ModeLedger.ofWen := by
  unfold forkJoinLedger
  rw [h1]
  rfl

private theorem forkJoinLedgerWenRight (m₁ m₂ : ModeLedger)
    (h2 : m₂.stratum = .uStratum) :
    forkJoinLedger m₁ m₂ = ModeLedger.ofWen := by
  unfold forkJoinLedger
  rw [h2]
  cases m₁.stratum <;> rfl

private theorem foldClauseChainFromWen :
    ∀ clauses : List ClauseEntry,
      foldClauseChain ModeLedger.ofWen clauses = ModeLedger.ofWen
  | [] => rfl
  | c :: rest => by
    unfold foldClauseChain
    rw [forkJoinLedgerWenLeft ModeLedger.ofWen c.ledger rfl]
    exact foldClauseChainFromWen rest

private theorem foldClauseChainWenQuarantines (acc : ModeLedger) :
    ∀ clauses : List ClauseEntry,
      (∃ c, c ∈ clauses ∧ c.ledger.stratum = .uStratum) →
      foldClauseChain acc clauses = ModeLedger.ofWen
  | [], ⟨_, hMem, _⟩ => nomatch hMem
  | c :: rest, ⟨w, hMem, hWen⟩ => by
    unfold foldClauseChain
    cases hMem with
    | head =>
      rw [forkJoinLedgerWenRight acc c.ledger hWen]
      exact foldClauseChainFromWen rest
    | tail _ hTail =>
      exact foldClauseChainWenQuarantines (forkJoinLedger acc c.ledger) rest ⟨w, hTail, hWen⟩

/-- **`anyWenClauseQuarantinesSentence` (`0` axioms):**
If ANY single clause inside a `若…且…则…` chain carries `闻` (`.uStratum`), the entire composed
sentence is quarantined to `ModeLedger.ofWen` (`stratum = .uStratum`, `stratumRank = 4`,
`¬ IsCleanS1Ledger`). -/
theorem anyWenClauseQuarantinesSentence (clauses : List ClauseEntry)
    (hWen : ∃ c, c ∈ clauses ∧ c.ledger.stratum = .uStratum) :
    composeClauseChain clauses = ModeLedger.ofWen ∧
    (composeClauseChain clauses).stratum = .uStratum ∧
    stratumRank (composeClauseChain clauses).stratum = 4 ∧
    ¬ IsCleanS1Ledger (composeClauseChain clauses) := by
  have hEq : composeClauseChain clauses = ModeLedger.ofWen :=
    foldClauseChainWenQuarantines ModeLedger.cleanLi clauses hWen
  rw [hEq]
  exact ⟨rfl, rfl, rfl, fun hClean => Stratum.noConfusion hClean.1⟩

private theorem forkJoinStratumRankMono (a b : Stratum) :
    stratumRank a ≤ stratumRank (forkJoinStratum a b) ∧
    stratumRank b ≤ stratumRank (forkJoinStratum a b) := by
  cases a <;> cases b <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

private theorem forkJoinLedgerRankMono (m₁ m₂ : ModeLedger) :
    stratumRank m₁.stratum ≤ stratumRank (forkJoinLedger m₁ m₂).stratum ∧
    stratumRank m₂.stratum ≤ stratumRank (forkJoinLedger m₁ m₂).stratum := by
  unfold forkJoinLedger
  cases m₁.stratum <;> cases m₂.stratum <;>
    exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

private theorem foldClauseChainAppend (acc : ModeLedger) :
    ∀ cs₁ cs₂ : List ClauseEntry,
      foldClauseChain acc (cs₁ ++ cs₂) = foldClauseChain (foldClauseChain acc cs₁) cs₂
  | [], _ => rfl
  | c :: rest, cs₂ => foldClauseChainAppend (forkJoinLedger acc c.ledger) rest cs₂

private theorem foldClauseChainRankMonoAcc (acc : ModeLedger) :
    ∀ clauses : List ClauseEntry,
      stratumRank acc.stratum ≤ stratumRank (foldClauseChain acc clauses).stratum
  | [] => Nat.le_refl _
  | c :: rest =>
    Nat.le_trans (forkJoinLedgerRankMono acc c.ledger).1
      (foldClauseChainRankMonoAcc (forkJoinLedger acc c.ledger) rest)

private theorem foldClauseChainRankMonoMem (acc : ModeLedger) :
    ∀ clauses : List ClauseEntry,
      ∀ c, c ∈ clauses →
        stratumRank c.ledger.stratum ≤ stratumRank (foldClauseChain acc clauses).stratum
  | [], _, hMem => nomatch hMem
  | hd :: rest, c, hMem => by
    unfold foldClauseChain
    cases hMem with
    | head =>
      exact Nat.le_trans (forkJoinLedgerRankMono acc hd.ledger).2
        (foldClauseChainRankMonoAcc (forkJoinLedger acc hd.ledger) rest)
    | tail _ hTail =>
      exact foldClauseChainRankMonoMem (forkJoinLedger acc hd.ledger) rest c hTail

/-- **`clauseChainMonotoneStratum` (`0` axioms):**
Across any `若…且…则…` clause chain, `stratumRank` is monotonically non-decreasing:
1. It is at least as high as the starting accumulator's rank;
2. It is at least as high as every constituent clause's rank;
3. Extending a chain with more clauses (`cs₁ ++ cs₂`) can only raise `stratumRank`, never drop it. -/
theorem clauseChainMonotoneStratum (acc : ModeLedger) (cs₁ cs₂ : List ClauseEntry) :
    stratumRank acc.stratum ≤ stratumRank (foldClauseChain acc cs₁).stratum ∧
    (∀ c, c ∈ cs₁ → stratumRank c.ledger.stratum ≤ stratumRank (foldClauseChain acc cs₁).stratum) ∧
    stratumRank (foldClauseChain acc cs₁).stratum ≤
      stratumRank (foldClauseChain acc (cs₁ ++ cs₂)).stratum := by
  refine ⟨foldClauseChainRankMonoAcc acc cs₁,
    foldClauseChainRankMonoMem acc cs₁, ?_⟩
  rw [foldClauseChainAppend acc cs₁ cs₂]
  exact foldClauseChainRankMonoAcc (foldClauseChain acc cs₁) cs₂

/-- Corollary: any normative `愿` (`.s3`) clause inside a `若…且…则…` chain prevents the composed
sentence from claiming `IsCleanS1Ledger` (`理`). -/
theorem anyYuanClauseBreaksCleanLi (clauses : List ClauseEntry)
    {c : ClauseEntry} (hMem : c ∈ clauses) (hYuan : c.ledger.stratum = .s3) :
    3 ≤ stratumRank (composeClauseChain clauses).stratum ∧
    ¬ IsCleanS1Ledger (composeClauseChain clauses) := by
  have hLe : 3 ≤ stratumRank (composeClauseChain clauses).stratum := by
    have hM := (clauseChainMonotoneStratum ModeLedger.cleanLi clauses []).2.1 c hMem
    rw [hYuan] at hM
    exact hM
  refine ⟨hLe, ?_⟩
  intro hClean
  have hEq1 : stratumRank (composeClauseChain clauses).stratum = 1 := by
    rw [hClean.1]
    rfl
  rw [hEq1] at hLe
  exact Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ hLe)

end Dao.Core.WenSemantics.GrammarDynamicsMap
