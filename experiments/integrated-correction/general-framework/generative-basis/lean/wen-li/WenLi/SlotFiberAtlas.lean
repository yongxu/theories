import WenLi.Laws
import WenLi.GluingBundle
import Becoming.Kernel.Modal

set_option genInjectivity false

/-!
# WenLi.SlotFiberAtlas — Syntactic-Slot Fiber Disjointness & Unlocked Operator Semantics (`0` axioms, `Init`-only)

Formalizes the canonical syntactic-slot fiber atlas (`spec/slot_fiber_atlas.json`,
`wenli-slot-fiber-atlas-v1`) across the 28 core polymorphic Chinese glyphs (`13` structural
function words + `10` content/noun-verb operators + `5` CP1/FW2 boundary words) and proves
the newly unlocked first-class operator semantics in `WenLi`:

1. **Abstract Slot-Fiber Disjointness & Exact Dispatch:**
   - `SyntacticSlot` (19 orthogonal slots), `AtlasStratum` (`S1 | S2 | S3 | U`),
     `SlotSpec`, `SlotFiberDisjoint`, `SlotDecoderExact`, `slotDecoder_exact_iff_disjoint`,
     `slotAtlas_propDecoder_exact_iff_disjoint`, and `sameSlot_collision_refutes_decoder`
     (via `Becoming.Kernel.Modal.merged_refutes_judge`).
2. **4-Slot `RuSlot` / `RuOp` Formalization & Bare-`如` Rule-2 Split:**
   - `RuSlot` (`condHead`, `relPred`, `exemplarHead`, `adverbMod`), `RuOp`,
     `ruSlot_fiber_disjoint`, `ruSlot_dispatch_exact`, and `bare_ru_forgetting_slot_creates_queV`
     (forgetting `RuSlot` on bare `如` produces a genuine `QueV` split under `bareRuView`).
3. **Concrete Disjointness Across All 28 Core Glyphs & FW2 Separation:**
   - `yiSlot_fiber_disjoint`, `weiSlot_fiber_disjoint`, `zhiSlot_fiber_disjoint`,
     `erSlot_fiber_disjoint`, `suoZheSlot_fiber_disjoint`, `yuZiSlot_fiber_disjoint`,
     `connective4_slot_disjoint` (`则/即/乃/故`), `content10_slot_disjoint`
     (`生/定/观/度/量/节/衡/界/化/行`), and `dangChang_s1_slot_not_entails_s3` (FW2 `S1 ⊭ S3`
     even under `same_slot_meta_fork`).
4. **Unlocked Operator Semantics:**
   - `HorizonMorphism` (`sim_morphism_preserves_lueV`, `sim_morphism_preserves_gfpViable`);
   - `SupposeHorizon` (`suppose_horizon_discharge_iff`);
   - `ZheSlice` / `SuoImage` (`suo_image_adj_pullback`);
   - `InterveneVsObserve` (`intervene_vs_observe_fiber_split`).
-/

namespace WenLi

open Becoming.Kernel.Modal

universe u v w

/-! ## 1. Orthogonal Syntactic Slots, Strata, Disjointness & Exact Slot Decoding -/

/-- Orthogonal 19-slot syntax enumeration matching `spec/slot_fiber_atlas.json`. -/
inductive SyntacticSlot where
  | condHead
  | relPred
  | exemplarHead
  | adverbMod
  | typeAnn
  | transformTarget
  | bearerSlot
  | projField
  | anaphorObj
  | subjPredNom
  | clauseJoin
  | reflexiveSource
  | declHead
  | tacticHead
  | registerTag
  | actionVerb
  | carrierNoun
  | domainOp
  | normativeHead
  deriving DecidableEq, Repr

/-- Four-stratum tag matching `spec/slot_fiber_atlas.json` and `DaoliUCIC.Stratum`. -/
inductive AtlasStratum where
  | s1
  | s2
  | s3
  | u
  deriving DecidableEq, Repr

def AtlasStratum.toUCIC : AtlasStratum → DaoliUCIC.Stratum
  | .s1 => .S1
  | .s2 => .S2
  | .s3 => .S3
  | .u => .U

def AtlasStratum.forbidLeanAnchors : AtlasStratum → Bool
  | .s1 => false
  | .s2 => false
  | .s3 => true
  | .u => true

/-- A slot-indexed operator specification over active sense entries `Entry`. -/
structure SlotSpec (Entry : Type u) (Slot : Type v) (Op : Type w) where
  slotOf : Entry → Slot
  opOf : Entry → Op
  active : Entry → Prop

/-- Horizon view projecting each sense entry to its syntactic slot. -/
def SlotSpec.slotView {Entry : Type u} {Slot : Type v} {Op : Type w}
    (spec : SlotSpec Entry Slot Op) : View Entry Slot where
  proj := spec.slotOf

/-- `SlotFiberDisjoint` (`FiberContextDisjoint`): no two active entries sharing a syntactic slot
carry distinct operators. -/
def SlotFiberDisjoint {Entry : Type u} {Slot : Type v} {Op : Type w}
    (spec : SlotSpec Entry Slot Op) : Prop :=
  ∀ e₁ e₂ : Entry, spec.active e₁ → spec.active e₂ →
    spec.slotOf e₁ = spec.slotOf e₂ → spec.opOf e₁ = spec.opOf e₂

/-- Exactness of an `Option Op` slot decoder on every active entry of `spec`. -/
def SlotDecoderExact {Entry : Type u} {Slot : Type v} {Op : Type w}
    (spec : SlotSpec Entry Slot Op) (decode : Slot → Option Op) : Prop :=
  ∀ e : Entry, spec.active e → decode (spec.slotOf e) = some (spec.opOf e)

/-- Helper lifting `SlotSpec.active` slot-picking witness into an `Option Op` decoder. -/
def slotAtlas_decodeOfPick {Entry : Type u} {Slot : Type v} {Op : Type w}
    (spec : SlotSpec Entry Slot Op) (pick : Slot → Option Entry) (s : Slot) : Option Op :=
  match pick s with
  | some e => some (spec.opOf e)
  | none => none

/-- **Exact Slot-Decoder Characterization (`slotDecoder_exact_iff_disjoint`, `0` axioms):**
Whenever `pick : Slot → Option Entry` selects an active witness in every occupied slot,
`slotAtlas_decodeOfPick spec pick` is exact iff `SlotFiberDisjoint spec` holds. -/
theorem slotDecoder_exact_iff_disjoint {Entry : Type u} {Slot : Type v} {Op : Type w}
    (spec : SlotSpec Entry Slot Op) (pick : Slot → Option Entry)
    (hPick : ∀ e : Entry, spec.active e →
      ∃ e' : Entry, spec.active e' ∧ spec.slotOf e' = spec.slotOf e ∧ pick (spec.slotOf e) = some e') :
    SlotDecoderExact spec (slotAtlas_decodeOfPick spec pick) ↔ SlotFiberDisjoint spec := by
  constructor
  · intro hDec e₁ e₂ h₁ h₂ hSlot
    have hd₁ : slotAtlas_decodeOfPick spec pick (spec.slotOf e₁) = some (spec.opOf e₁) := hDec e₁ h₁
    have hd₂ : slotAtlas_decodeOfPick spec pick (spec.slotOf e₂) = some (spec.opOf e₂) := hDec e₂ h₂
    rw [← hSlot] at hd₂
    have hSome : some (spec.opOf e₁) = some (spec.opOf e₂) := hd₁.symm.trans hd₂
    exact Option.some.inj hSome
  · intro hDisj e he
    obtain ⟨e', he', hSlot', hPk⟩ := hPick e he
    have hOp : spec.opOf e' = spec.opOf e := hDisj e' e he' he hSlot'
    show (match pick (spec.slotOf e) with | some x => some (spec.opOf x) | none => none) = some (spec.opOf e)
    rw [hPk]
    exact congrArg some hOp

/-- Chooser-free relational characterization of `SlotFiberDisjoint` via `Becoming.Kernel.Modal`. -/
theorem slotAtlas_propDecoder_exact_iff_disjoint {Entry : Type u} {Slot : Type v} {Op : Type w}
    (spec : SlotSpec Entry Slot Op) :
    (∃ dec : Slot → Op → Prop,
      (∀ s op₁ op₂, dec s op₁ → dec s op₂ → op₁ = op₂) ∧
      ∀ e : Entry, spec.active e → dec (spec.slotOf e) (spec.opOf e)) ↔
    SlotFiberDisjoint spec := by
  constructor
  · intro ⟨dec, hOne, hDec⟩ e₁ e₂ h₁ h₂ hSlot
    exact judge_alike_on (reads := dec) (same := Eq)
      (D := spec.active) (q := spec.slotOf) (f := spec.opOf) (judge := id)
      hOne hDec e₁ e₂ h₁ h₂ hSlot
  · intro hDisj
    refine ⟨fun s op => ∃ e : Entry, spec.active e ∧ spec.slotOf e = s ∧ spec.opOf e = op, ?_, ?_⟩
    · intro s op₁ op₂ ⟨e₁, ha₁, hs₁, ho₁⟩ ⟨e₂, ha₂, hs₂, ho₂⟩
      rw [← ho₁, ← ho₂]
      exact hDisj e₁ e₂ ha₁ ha₂ (hs₁.trans hs₂.symm)
    · intro e he
      exact ⟨e, he, rfl, rfl⟩

/-- **Same-Slot Collision Refutes Every Decoder (`sameSlot_collision_refutes_decoder`, `0` axioms):**
Two active entries in the same syntactic slot with distinct operators refute every `Slot → Option Op`
decoder (direct instance of `Becoming.Kernel.Modal.merged_refutes_judge`). -/
theorem sameSlot_collision_refutes_decoder {Entry : Type u} {Slot : Type v} {Op : Type w}
    (spec : SlotSpec Entry Slot Op) {e₁ e₂ : Entry}
    (h₁ : spec.active e₁) (h₂ : spec.active e₂)
    (hSameSlot : spec.slotOf e₁ = spec.slotOf e₂) (hDiffOp : spec.opOf e₁ ≠ spec.opOf e₂) :
    ¬ ∃ decode : Slot → Option Op, SlotDecoderExact spec decode := by
  have hOne : ∀ (w : Option Op) (a b : Op), w = some a → w = some b → a = b :=
    fun _ a b ha hb => Option.some.inj (ha.symm.trans hb)
  exact merged_refutes_judge (reads := fun w a => w = some a) (same := Eq)
    hOne h₁ h₂ hSameSlot hDiffOp

/-! ## 2. `RuSlot` / `RuOp` 4-Slot Formalization & Bare-`如` Rule-2 Split -/

/-- The four orthogonal syntactic slots for `如` in `spec/slot_fiber_atlas.json`. -/
inductive RuSlot where
  | condHead
  | relPred
  | exemplarHead
  | adverbMod
  deriving DecidableEq, Repr

/-- The four distinct formal operators of `如`. -/
inductive RuOp where
  | supposeHorizon
  | horizonMorphism
  | exemplarWitness
  | fidelityMatch
  deriving DecidableEq, Repr

def RuSlot.toSyntacticSlot : RuSlot → SyntacticSlot
  | .condHead => .condHead
  | .relPred => .relPred
  | .exemplarHead => .exemplarHead
  | .adverbMod => .adverbMod

def ruSlotOf : RuOp → RuSlot
  | .supposeHorizon => .condHead
  | .horizonMorphism => .relPred
  | .exemplarWitness => .exemplarHead
  | .fidelityMatch => .adverbMod

def ruDecode : RuSlot → Option RuOp
  | .condHead => some .supposeHorizon
  | .relPred => some .horizonMorphism
  | .exemplarHead => some .exemplarWitness
  | .adverbMod => some .fidelityMatch

def ruSpec : SlotSpec RuOp RuSlot RuOp where
  slotOf := ruSlotOf
  opOf := id
  active _ := True

theorem ruSlot_fiber_disjoint : SlotFiberDisjoint ruSpec := by
  intro e₁ e₂ _ _ hSlot
  cases e₁ <;> cases e₂ <;> first | rfl | exact absurd hSlot (by intro h; cases h)

theorem ruSlot_dispatch_exact :
    SlotDecoderExact ruSpec ruDecode ∧
    ∀ s : RuSlot, ∃ op : RuOp, ruDecode s = some op ∧ ruSlotOf op = s := by
  constructor
  · intro e _
    cases e <;> rfl
  · intro s
    cases s with
    | condHead => exact ⟨.supposeHorizon, rfl, rfl⟩
    | relPred => exact ⟨.horizonMorphism, rfl, rfl⟩
    | exemplarHead => exact ⟨.exemplarWitness, rfl, rfl⟩
    | adverbMod => exact ⟨.fidelityMatch, rfl, rfl⟩

/-- Bare-`如` view forgetting syntactic slot context (`Unit` bare token). -/
def bareRuView : View RuOp Unit where
  proj _ := ()

/-- Slotted-`如` view preserving `RuSlot`. -/
def slottedRuView : View RuOp RuSlot where
  proj := ruSlotOf

/-- **Rule 2 Bare-`如` Split (`bare_ru_forgetting_slot_creates_queV`, `0` axioms):**
Forgetting `RuSlot` (bare `如`) collapses `SupposeHorizon` and `HorizonMorphism` into the same
fiber `()`, creating an explicit `QueV` split (`¬ LueV bareRuView`), whereas restoring `slottedRuView`
resolves every target predicate into `LueV slottedRuView`. -/
theorem bare_ru_forgetting_slot_creates_queV :
    (QueV bareRuView (fun op => op = .supposeHorizon) () ∧
     ¬ LueV bareRuView (fun op => op = .supposeHorizon)) ∧
    (∀ P : RuOp → Prop, LueV slottedRuView P) := by
  have hQ : QueV bareRuView (fun op => op = .supposeHorizon) () :=
    ⟨⟨.supposeHorizon, rfl, rfl⟩, ⟨.horizonMorphism, rfl, fun h => by cases h⟩⟩
  refine ⟨⟨hQ, fun hL => lueV_not_queV hL hQ⟩, fun P op₁ hP op₂ hAg => ?_⟩
  have hEq : op₁ = op₂ := ruSlot_fiber_disjoint op₁ op₂ trivial trivial hAg
  exact hEq ▸ hP

/-! ## 3. Concrete Slot Disjointness Proofs Across All 28 Core Glyphs & FW2 -/

/-- Shared decidable-slot helper: any injective `slotOf` on an enumeration induces `SlotFiberDisjoint`. -/
private theorem slotAtlas_disjoint_of_inj {Entry : Type u} {Slot : Type v} {Op : Type w}
    (spec : SlotSpec Entry Slot Op)
    (hInj : ∀ e₁ e₂ : Entry, spec.slotOf e₁ = spec.slotOf e₂ → e₁ = e₂) :
    SlotFiberDisjoint spec :=
  fun e₁ e₂ _ _ hSlot => congrArg spec.opOf (hInj e₁ e₂ hSlot)

/-- `以`: 4 orthogonal slots (`BearerSlot`, `CondHead`, `ActionVerb`, `ClauseJoin`). -/
inductive YiOp where
  | instrumentMap
  | premiseGround
  | selectCarrier
  | goalPurposeJoin
  deriving DecidableEq, Repr

def yiSpec : SlotSpec YiOp SyntacticSlot YiOp where
  slotOf
    | .instrumentMap => .bearerSlot
    | .premiseGround => .condHead
    | .selectCarrier => .actionVerb
    | .goalPurposeJoin => .clauseJoin
  opOf := id
  active _ := True

theorem yiSlot_fiber_disjoint : SlotFiberDisjoint yiSpec :=
  slotAtlas_disjoint_of_inj yiSpec fun e₁ e₂ h => by
    cases e₁ <;> cases e₂ <;> first | rfl | exact absurd h (by intro hEq; cases hEq)

/-- `为`: 4 orthogonal slots (`TransformTarget`, `TypeAnn`, `ActionVerb`, `RelPred`). -/
inductive WeiOp where
  | transitionTarget
  | typeAscription
  | doIntervene
  | roleAsRel
  deriving DecidableEq, Repr

def weiSpec : SlotSpec WeiOp SyntacticSlot WeiOp where
  slotOf
    | .transitionTarget => .transformTarget
    | .typeAscription => .typeAnn
    | .doIntervene => .actionVerb
    | .roleAsRel => .relPred
  opOf := id
  active _ := True

theorem weiSlot_fiber_disjoint : SlotFiberDisjoint weiSpec :=
  slotAtlas_disjoint_of_inj weiSpec fun e₁ e₂ h => by
    cases e₁ <;> cases e₂ <;> first | rfl | exact absurd h (by intro hEq; cases hEq)

/-- `之`: 4 orthogonal slots (`ProjField`, `AnaphorObj`, `TypeAnn`, `DomainOp`). -/
inductive ZhiOp where
  | fieldProjection
  | anaphorRef
  | genitiveRefine
  | stepTransitionTo
  deriving DecidableEq, Repr

def zhiSpec : SlotSpec ZhiOp SyntacticSlot ZhiOp where
  slotOf
    | .fieldProjection => .projField
    | .anaphorRef => .anaphorObj
    | .genitiveRefine => .typeAnn
    | .stepTransitionTo => .domainOp
  opOf := id
  active _ := True

theorem zhiSlot_fiber_disjoint : SlotFiberDisjoint zhiSpec :=
  slotAtlas_disjoint_of_inj zhiSpec fun e₁ e₂ h => by
    cases e₁ <;> cases e₂ <;> first | rfl | exact absurd h (by intro hEq; cases hEq)

/-- `而`: 3 orthogonal slots (`ClauseJoin`, `AdverbMod`, `CondHead`). -/
inductive ErOp where
  | seqConjunction
  | adverbialLink
  | concessiveCond
  deriving DecidableEq, Repr

def erSpec : SlotSpec ErOp SyntacticSlot ErOp where
  slotOf
    | .seqConjunction => .clauseJoin
    | .adverbialLink => .adverbMod
    | .concessiveCond => .condHead
  opOf := id
  active _ := True

theorem erSlot_fiber_disjoint : SlotFiberDisjoint erSpec :=
  slotAtlas_disjoint_of_inj erSpec fun e₁ e₂ h => by
    cases e₁ <;> cases e₂ <;> first | rfl | exact absurd h (by intro hEq; cases hEq)

/-- `所` and `者` canonical slot-tagged entries (`(Glyph × SyntacticSlot)` keyed). -/
inductive SuoZheGlyph where
  | suo
  | zhe
  deriving DecidableEq, Repr

inductive SuoZheOp where
  | suoImage
  | suoFiberLocus
  | zheSlice
  | zheTopicFrame
  deriving DecidableEq, Repr

def suoZheSpec : SlotSpec SuoZheOp (SuoZheGlyph × SyntacticSlot) SuoZheOp where
  slotOf
    | .suoImage => (.suo, .subjPredNom)
    | .suoFiberLocus => (.suo, .domainOp)
    | .zheSlice => (.zhe, .subjPredNom)
    | .zheTopicFrame => (.zhe, .condHead)
  opOf := id
  active _ := True

theorem suoZheSlot_fiber_disjoint : SlotFiberDisjoint suoZheSpec :=
  slotAtlas_disjoint_of_inj suoZheSpec fun e₁ e₂ h => by
    cases e₁ <;> cases e₂ <;> first | rfl | exact absurd h (by intro hEq; cases hEq)

/-- `于` and `自` canonical slot-tagged entries (`(Glyph × SyntacticSlot)` keyed). -/
inductive YuZiGlyph where
  | yu
  | zi
  deriving DecidableEq, Repr

inductive YuZiOp where
  | yuContextLoc
  | yuOrderCompare
  | ziReflexiveDiag
  | ziSourceOrigin
  | ziAutonomousStep
  deriving DecidableEq, Repr

def yuZiSpec : SlotSpec YuZiOp (YuZiGlyph × SyntacticSlot) YuZiOp where
  slotOf
    | .yuContextLoc => (.yu, .bearerSlot)
    | .yuOrderCompare => (.yu, .relPred)
    | .ziReflexiveDiag => (.zi, .reflexiveSource)
    | .ziSourceOrigin => (.zi, .bearerSlot)
    | .ziAutonomousStep => (.zi, .adverbMod)
  opOf := id
  active _ := True

theorem yuZiSlot_fiber_disjoint : SlotFiberDisjoint yuZiSpec :=
  slotAtlas_disjoint_of_inj yuZiSpec fun e₁ e₂ h => by
    cases e₁ <;> cases e₂ <;> first | rfl | exact absurd h (by intro hEq; cases hEq)

/-- The 4 inter-clausal structural connectives (`则`, `即`, `乃`, `故`). -/
inductive Connective4Glyph where
  | ze
  | ji
  | nai
  | gu
  deriving DecidableEq, Repr

inductive Connective4Op where
  | zeImpliesThen
  | zeLawPattern
  | jiDirectImplies
  | jiDefinitionalEq
  | naiNecessaryConsequent
  | naiCopulaIdentify
  | guThereforeEntail
  | guCausalPremise
  deriving DecidableEq, Repr

def connective4Spec : SlotSpec Connective4Op (Connective4Glyph × SyntacticSlot) Connective4Op where
  slotOf
    | .zeImpliesThen => (.ze, .clauseJoin)
    | .zeLawPattern => (.ze, .relPred)
    | .jiDirectImplies => (.ji, .clauseJoin)
    | .jiDefinitionalEq => (.ji, .typeAnn)
    | .naiNecessaryConsequent => (.nai, .clauseJoin)
    | .naiCopulaIdentify => (.nai, .typeAnn)
    | .guThereforeEntail => (.gu, .clauseJoin)
    | .guCausalPremise => (.gu, .carrierNoun)
  opOf := id
  active _ := True

theorem connective4_slot_disjoint : SlotFiberDisjoint connective4Spec :=
  slotAtlas_disjoint_of_inj connective4Spec fun e₁ e₂ h => by
    cases e₁ <;> cases e₂ <;> first | rfl | exact absurd h (by intro hEq; cases hEq)

/-- The 10 content / noun-verb polymorphic glyphs (`生, 定, 观, 度, 量, 节, 衡, 界, 化, 行`). -/
inductive Content10Glyph where
  | sheng
  | ding
  | guan
  | du
  | liang
  | jiePeriod
  | heng
  | jieBound
  | hua
  | xing
  deriving DecidableEq, Repr

inductive Content10Op where
  | shengVerbGenerate
  | shengNounViability
  | shengNormativeOffer
  | dingOpJudgment
  | dingVerbDischarge
  | dingDeclDef
  | guanVerbObserve
  | guanNounHorizon
  | guanOpInspect
  | duNounScale
  | duVerbTransfer
  | duOpGauge
  | liangNounQuantity
  | liangVerbQuantify
  | jiePeriodNounNode
  | jiePeriodVerbRestrict
  | jiePeriodOpClamp
  | hengOpAdjoint
  | hengNounBalance
  | hengVerbAdjudicate
  | jieBoundNounSurface
  | jieBoundVerbPartition
  | jieBoundOpFirewall
  | huaVerbTransform
  | huaTacSimp
  | huaNounEvolution
  | xingVerbRun
  | xingNounTrace
  | xingDeclExec
  deriving DecidableEq, Repr

def content10SlotOf : Content10Op → Content10Glyph × SyntacticSlot
  | .shengVerbGenerate => (.sheng, .actionVerb)
  | .shengNounViability => (.sheng, .carrierNoun)
  | .shengNormativeOffer => (.sheng, .normativeHead)
  | .dingOpJudgment => (.ding, .domainOp)
  | .dingVerbDischarge => (.ding, .actionVerb)
  | .dingDeclDef => (.ding, .declHead)
  | .guanVerbObserve => (.guan, .actionVerb)
  | .guanNounHorizon => (.guan, .carrierNoun)
  | .guanOpInspect => (.guan, .domainOp)
  | .duNounScale => (.du, .carrierNoun)
  | .duVerbTransfer => (.du, .actionVerb)
  | .duOpGauge => (.du, .domainOp)
  | .liangNounQuantity => (.liang, .carrierNoun)
  | .liangVerbQuantify => (.liang, .actionVerb)
  | .jiePeriodNounNode => (.jiePeriod, .carrierNoun)
  | .jiePeriodVerbRestrict => (.jiePeriod, .actionVerb)
  | .jiePeriodOpClamp => (.jiePeriod, .domainOp)
  | .hengOpAdjoint => (.heng, .domainOp)
  | .hengNounBalance => (.heng, .carrierNoun)
  | .hengVerbAdjudicate => (.heng, .actionVerb)
  | .jieBoundNounSurface => (.jieBound, .carrierNoun)
  | .jieBoundVerbPartition => (.jieBound, .actionVerb)
  | .jieBoundOpFirewall => (.jieBound, .domainOp)
  | .huaVerbTransform => (.hua, .actionVerb)
  | .huaTacSimp => (.hua, .tacticHead)
  | .huaNounEvolution => (.hua, .carrierNoun)
  | .xingVerbRun => (.xing, .actionVerb)
  | .xingNounTrace => (.xing, .carrierNoun)
  | .xingDeclExec => (.xing, .declHead)

def content10Spec : SlotSpec Content10Op (Content10Glyph × SyntacticSlot) Content10Op where
  slotOf := content10SlotOf
  opOf := id
  active _ := True

theorem content10_slot_disjoint : SlotFiberDisjoint content10Spec := by
  intro e₁ e₂ _ _ hSlot
  cases e₁ <;> cases e₂ <;> first | rfl | exact absurd hSlot (by intro hEq; cases hEq)

/-- Canonical slots of the 3 non-fork CP1/FW2 boundary glyphs (`用`, `引`, `反`). -/
inductive Boundary3Glyph where
  | yong
  | yin
  | fan
  deriving DecidableEq, Repr

inductive Boundary3Op where
  | yongRegContactS2
  | yongVerbApply
  | yongNounUtility
  | yinDeclImport
  | yinTacIntro
  | yinVerbInduce
  | yinRegUntrustedU
  | fanTacContradict
  | fanOpBnotConverse
  | fanVerbReflect
  deriving DecidableEq, Repr

def boundary3Spec : SlotSpec Boundary3Op (Boundary3Glyph × SyntacticSlot) Boundary3Op where
  slotOf
    | .yongRegContactS2 => (.yong, .registerTag)
    | .yongVerbApply => (.yong, .actionVerb)
    | .yongNounUtility => (.yong, .carrierNoun)
    | .yinDeclImport => (.yin, .declHead)
    | .yinTacIntro => (.yin, .tacticHead)
    | .yinVerbInduce => (.yin, .actionVerb)
    | .yinRegUntrustedU => (.yin, .registerTag)
    | .fanTacContradict => (.fan, .tacticHead)
    | .fanOpBnotConverse => (.fan, .domainOp)
    | .fanVerbReflect => (.fan, .actionVerb)
  opOf := id
  active _ := True

theorem boundary3_slot_disjoint : SlotFiberDisjoint boundary3Spec :=
  slotAtlas_disjoint_of_inj boundary3Spec fun e₁ e₂ h => by
    cases e₁ <;> cases e₂ <;> first | rfl | exact absurd h (by intro hEq; cases hEq)

/-- `当` / `常` senses witnessing `same_slot_meta_fork: true` on `AdverbMod` between `S1` and `S3`. -/
inductive DangChangGlyph where
  | dang
  | chang
  deriving DecidableEq, Repr

inductive DangChangSense where
  | dangCondWhenS1
  | dangModMatchS1
  | dangModOughtS3
  | dangNormOughtS3
  | changNounInvariantS1
  | changModAlwaysS1
  | changModConventionS3
  | changNormConstantS3
  deriving DecidableEq, Repr

def DangChangSense.glyph : DangChangSense → DangChangGlyph
  | .dangCondWhenS1 | .dangModMatchS1 | .dangModOughtS3 | .dangNormOughtS3 => .dang
  | .changNounInvariantS1 | .changModAlwaysS1 | .changModConventionS3 | .changNormConstantS3 => .chang

def DangChangSense.slot : DangChangSense → SyntacticSlot
  | .dangCondWhenS1 => .condHead
  | .dangModMatchS1 | .dangModOughtS3 | .changModAlwaysS1 | .changModConventionS3 => .adverbMod
  | .dangNormOughtS3 | .changNormConstantS3 => .normativeHead
  | .changNounInvariantS1 => .carrierNoun

def DangChangSense.stratum : DangChangSense → AtlasStratum
  | .dangCondWhenS1 | .dangModMatchS1 | .changNounInvariantS1 | .changModAlwaysS1 => .s1
  | .dangModOughtS3 | .dangNormOughtS3 | .changModConventionS3 | .changNormConstantS3 => .s3

def dangChangSlotView : View DangChangSense (DangChangGlyph × SyntacticSlot) where
  proj s := (s.glyph, s.slot)

def DangChangIsS3 (s : DangChangSense) : Prop :=
  s.stratum = .s3

/-- **FW2 `当`/`常` Meta-Fork Separation (`dangChang_s1_slot_not_entails_s3`, `0` axioms):**
Even fixing the `(glyph, slot)` pair on `AdverbMod`, `S1` descriptive senses never entail `S3`
normative senses:
1. No `ModeEffectHom` maps any `ModeEffect.cleanLi n` (`S1`) to `ModeEffect.ofYuan offers effVars` (`S3`);
2. On `dangChangSlotView`, both `(dang, adverbMod)` and `(chang, adverbMod)` form `QueV` splits
   for `DangChangIsS3`, refuting every slot-only `Closed`-certificate entailment into `DangChangIsS3`. -/
theorem dangChang_s1_slot_not_entails_s3 (n : Nat) (offers effVars : List Nat)
    (cert : DangChangSense → Prop) (hClosed : Closed (ViewAgree dangChangSlotView) cert) :
    ¬ ModeEffectHom (ModeEffect.cleanLi n) (ModeEffect.ofYuan offers effVars) ∧
    (QueV dangChangSlotView DangChangIsS3 (.dang, .adverbMod) ∧
     QueV dangChangSlotView DangChangIsS3 (.chang, .adverbMod) ∧
     ¬ ((∀ s, cert s → DangChangIsS3 s) ∧ (∀ s, DangChangIsS3 s → cert s))) := by
  have hBlock : ¬ ModeEffectHom (ModeEffect.cleanLi n) (ModeEffect.ofYuan offers effVars) :=
    modeEffectHom_blocks_s1_to_s3 rfl rfl
  have hQDang : QueV dangChangSlotView DangChangIsS3 (.dang, .adverbMod) :=
    ⟨⟨.dangModOughtS3, rfl, rfl⟩, ⟨.dangModMatchS1, rfl, fun h => by cases h⟩⟩
  have hQChang : QueV dangChangSlotView DangChangIsS3 (.chang, .adverbMod) :=
    ⟨⟨.changModConventionS3, rfl, rfl⟩, ⟨.changModAlwaysS1, rfl, fun h => by cases h⟩⟩
  have hRef := (agree_refutes_closed_cert
    (Agree := ViewAgree dangChangSlotView)
    (PropU := DangChangIsS3)
    (u₁ := .dangModOughtS3) (u₂ := .dangModMatchS1)
    rfl rfl (fun h => by cases h) cert hClosed).2.2
  exact ⟨hBlock, hQDang, hQChang, fun ⟨h1, h2⟩ => hRef ⟨h2, h1⟩⟩

/-! ## 4. Unlocked First-Class Operator Semantics (`如`, `假`, `者/所`, `为/观`) -/

/-- **Horizon Morphism (`如` in `RelPred` / `sim_morphism`):**
A transition-simulating morphism between two horizoned systems `(S₁, R₁, v₁)` and `(S₂, R₂, v₂)`. -/
structure HorizonMorphism {S₁ : Type u} {O₁ : Type v} {S₂ : Type u} {O₂ : Type w}
    (v₁ : View S₁ O₁) (R₁ : S₁ → S₁ → Prop)
    (v₂ : View S₂ O₂) (R₂ : S₂ → S₂ → Prop) where
  mapS : S₁ → S₂
  mapO : O₁ → O₂
  viewComm : ∀ x : S₁, v₂.proj (mapS x) = mapO (v₁.proj x)
  stepSim : ∀ x y : S₁, R₁ x y → R₂ (mapS x) (mapS y)

/-- Pullback of `LueV` along a `HorizonMorphism`: any `v₂`-closed predicate pulls back to a
`v₁`-closed predicate along `f.mapS`. -/
theorem sim_morphism_preserves_lueV {S₁ : Type u} {O₁ : Type v} {S₂ : Type u} {O₂ : Type w}
    {v₁ : View S₁ O₁} {R₁ : S₁ → S₁ → Prop} {v₂ : View S₂ O₂} {R₂ : S₂ → S₂ → Prop}
    (f : HorizonMorphism v₁ R₁ v₂ R₂) {P₂ : S₂ → Prop} (hLue : LueV v₂ P₂) :
    LueV v₁ (fun x => P₂ (f.mapS x)) := by
  intro x hx y hAg
  have hV₂ : ViewAgree v₂ (f.mapS x) (f.mapS y) :=
    (f.viewComm x).trans ((congrArg f.mapO hAg).trans (f.viewComm y).symm)
  exact hLue (f.mapS x) hx (f.mapS y) hV₂

/-- Pullback of coinductive viability `GfpViable` along a forward-simulating `HorizonMorphism`. -/
theorem sim_morphism_preserves_gfpViable {S₁ : Type u} {O₁ : Type v} {S₂ : Type u} {O₂ : Type w}
    {v₁ : View S₁ O₁} {R₁ : S₁ → S₁ → Prop} {v₂ : View S₂ O₂} {R₂ : S₂ → S₂ → Prop}
    (f : HorizonMorphism v₁ R₁ v₂ R₂) {guard₂ : S₂ → Prop} {s : S₁}
    (hViable : GfpViable R₂ guard₂ (f.mapS s)) :
    GfpViable R₁ (fun x => guard₂ (f.mapS x)) s := by
  obtain ⟨I₂, hIs, hSub, hCl⟩ := hViable
  refine ⟨fun x => I₂ (f.mapS x), hIs, fun x hx => hSub (f.mapS x) hx, ?_⟩
  intro x hx y hStep
  exact hCl (f.mapS x) hx (f.mapS y) (f.stepSim x y hStep)

/-- **Supposition Horizon (`如` in `CondHead` / `假`):** restricts an inner state space to
states satisfying supposition `H`. -/
def SupposeHorizon {Inner : Type u} (H P : Inner → Prop) (e : Inner) : Prop :=
  H e → P e

/-- Sub-view over the subtype `{ e : Inner // H e }` witnessing supposition `H`. -/
def supposeView {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (H : Inner → Prop) : View { e : Inner // H e } Outer where
  proj x := v.proj x.1

/-- Discharging a `SupposeHorizon` frame on fiber `b` reduces `DingV` on `supposeView v H` to
local inhabitation `SigmaV v H b` paired with fiberwise conditional invariance `PiV v (SupposeHorizon H P) b`. -/
theorem suppose_horizon_discharge_iff {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (H P : Inner → Prop) (b : Outer) :
    DingV (supposeView v H) (fun x => P x.1) b ↔
    (SigmaV v H b ∧ PiV v (SupposeHorizon H P) b) := by
  constructor
  · intro ⟨⟨⟨e, heH⟩, heProj, _⟩, hPi⟩
    exact ⟨⟨e, heProj, heH⟩, fun e' he' heH' => hPi ⟨e', heH'⟩ he'⟩
  · intro ⟨⟨e, heProj, heH⟩, hPi⟩
    exact ⟨⟨⟨e, heH⟩, heProj, trivial⟩, fun ⟨e', heH'⟩ he' => hPi e' he' heH'⟩

/-- **`者` Slice (`ZheSlice`):** predicate comprehension subtype `{ e : Inner // A e }`. -/
abbrev ZheSlice {Inner : Type u} (A : Inner → Prop) : Type u :=
  { e : Inner // A e }

/-- **`所` Image (`SuoImage`):** existential direct image along horizon `v`. -/
def SuoImage {Inner : Type u} {Outer : Type v} (v : View Inner Outer)
    (A : Inner → Prop) (b : Outer) : Prop :=
  SigmaV v A b

/-- **`所 ⊣ 之` Adjunction (`suo_image_adj_pullback`, `0` axioms):**
Every `Q` holding on the `SuoImage v A` is equivalent to `pullback v Q` holding on the
`ZheSlice A` comprehension (lifting `sigmaV_adj_pullback`). -/
theorem suo_image_adj_pullback {Inner : Type u} {Outer : Type v}
    (v : View Inner Outer) (A : Inner → Prop) (Q : Outer → Prop) :
    (∀ b : Outer, SuoImage v A b → Q b) ↔ (∀ x : ZheSlice A, pullback v Q x.1) := by
  have hAdj := sigmaV_adj_pullback v A Q
  constructor
  · intro h ⟨e, he⟩
    exact hAdj.mp h e he
  · intro h
    exact hAdj.mpr (fun e he => h ⟨e, he⟩)

/-- **`为` vs `观` (`InterveneVsObserve`):** pairs a passive observation horizon `v` with an
active intervention `doAct` and post-intervention guard `postGuard`. -/
structure InterveneVsObserve (S : Type u) (O : Type v) where
  obsView : View S O
  doAct : S → S
  postGuard : S → Prop

/-- **Intervention vs. Observation Fiber Split (`intervene_vs_observe_fiber_split`, `0` axioms):**
Whenever two states `s₁, s₂` are indistinguishable under passive observation (`ViewAgree io.obsView s₁ s₂`)
yet diverge after intervention `io.doAct`, passive observation suffers a `QueV` fiber split, fails
`LueV`, and refutes every passive-only sound-and-complete certificate. -/
theorem intervene_vs_observe_fiber_split {S : Type u} {O : Type v}
    (io : InterveneVsObserve S O) {s₁ s₂ : S}
    (hAgree : ViewAgree io.obsView s₁ s₂)
    (hYes : io.postGuard (io.doAct s₁)) (hNo : ¬ io.postGuard (io.doAct s₂))
    (cert : O → Prop) :
    QueV io.obsView (fun s => io.postGuard (io.doAct s)) (io.obsView.proj s₁) ∧
    ¬ LueV io.obsView (fun s => io.postGuard (io.doAct s)) ∧
    ¬ ((∀ s, pullback io.obsView cert s → io.postGuard (io.doAct s)) ∧
       (∀ s, io.postGuard (io.doAct s) → pullback io.obsView cert s)) := by
  have hQ : QueV io.obsView (fun s => io.postGuard (io.doAct s)) (io.obsView.proj s₁) :=
    ⟨⟨s₁, rfl, hYes⟩, ⟨s₂, hAgree.symm, hNo⟩⟩
  exact ⟨hQ, fun hL => lueV_not_queV hL hQ, queV_refutes_exact_cert hQ cert⟩

end WenLi
