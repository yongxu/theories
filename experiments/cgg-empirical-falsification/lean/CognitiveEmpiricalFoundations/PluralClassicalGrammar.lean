import Init

/-!
# CognitiveEmpiricalFoundations.PluralClassicalGrammar

`Init`-only, strictly `0`-axiom (`[]`) formalization of Gate F5 (`CC01..CC16`):
1. **Impossibility of Single-Mapping Glyph Absolutism:** Across Mohism (`止，以久也`),
   Zuo Zhuan (`止戈为武`), Han Feizi (`循名责实`), Analects (`君君臣臣`), and Mencius
   (`若`, `能`, `意动`), no context-free function `CoreGlyph → ClassicalSense` exists;
   context-indexed `(Tradition × CoreGlyph) → ClassicalSense` restores exact soundness.
2. **Structural Classical Grammar Operators:** Formal separation of:
   - `RolePred` (`AA` role predication `君君臣臣`) vs `GfpRedup` (`生生` coinductive invariance),
   - `Putative` (`意动` `老吾老`) vs extensional property truth,
   - `DistCross` (`互文` `不以物喜，不以己悲`) vs naive factorized conjunctions.
-/

set_option genInjectivity false

namespace CognitiveEmpiricalFoundations

universe u

/-- Historical schools / canonical Classical Chinese source strata (`CC01..CC16`). -/
inductive Tradition : Type
  | laozi
  | zhuangzi
  | analects
  | mencius
  | yizhuan
  | mozi
  | hanfeizi
  | zuozhuan

/-- High-frequency CGG surface glyphs attested across divergent ancient texts. -/
inductive CoreGlyph : Type
  | zhi_stop   -- 止
  | ruo_if     -- 若
  | xun_follow -- 循
  | neng_can   -- 能
  | zhe_topic  -- 者
  | sheng_gen  -- 生

/-- Distinct semantic & syntactic senses required by the historical corpus. -/
inductive ClassicalSense : Type
  | haltWeapons       -- 左传: 止戈为武
  | temporalDuration  -- 墨子·经上: 止，以久也
  | conditionalIf     -- 若...则 (conditional antecedent)
  | exemplarSimile    -- 墨子·经上: 若蛙为鹑 (exemplar simile 'as')
  | punitiveAudit     -- 韩非子: 循名责实 (match title to performance)
  | cyclicLoop        -- CGG topological recurrence
  | domainProj        -- CGG relation domain Dom(R)
  | agentCapability   -- 孟子: 非不能也，是不为也 (physical capability vs refusal)
  | agentBearer       -- CGG Bearer(p)
  | topicMarker       -- 老子: 反者道之动 (abstract topic nominalizer)
  | openGeneration    -- 易传: 开放生成易变
  | gfpInvariant      -- CGG coinductive GFP

/-- Empirically attested `(Tradition, Glyph, Sense)` triples from `CC01..CC16`. -/
inductive TraditionGloss : Tradition → CoreGlyph → ClassicalSense → Prop
  | zuozhuan_zhi : TraditionGloss .zuozhuan .zhi_stop .haltWeapons
  | mozi_zhi     : TraditionGloss .mozi .zhi_stop .temporalDuration
  | hanfeizi_ruo : TraditionGloss .hanfeizi .ruo_if .conditionalIf
  | mozi_ruo     : TraditionGloss .mozi .ruo_if .exemplarSimile
  | hanfeizi_xun : TraditionGloss .hanfeizi .xun_follow .punitiveAudit
  | laozi_xun    : TraditionGloss .laozi .xun_follow .cyclicLoop
  | mencius_neng : TraditionGloss .mencius .neng_can .agentCapability
  | mozi_neng    : TraditionGloss .mozi .neng_can .domainProj
  | laozi_zhe    : TraditionGloss .laozi .zhe_topic .topicMarker
  | analects_zhe : TraditionGloss .analects .zhe_topic .agentBearer
  | yizhuan_sh   : TraditionGloss .yizhuan .sheng_gen .openGeneration
  | zhuangzi_sh  : TraditionGloss .zhuangzi .sheng_gen .gfpInvariant

/-- Total context-indexed glossary resolving classical polysemy cleanly by school/tradition. -/
def indexedGloss (tr : Tradition) (g : CoreGlyph) : ClassicalSense :=
  match g with
  | .zhi_stop =>
      match tr with
      | .mozi => .temporalDuration
      | .laozi => .haltWeapons
      | .zhuangzi => .haltWeapons
      | .analects => .haltWeapons
      | .mencius => .haltWeapons
      | .yizhuan => .haltWeapons
      | .hanfeizi => .haltWeapons
      | .zuozhuan => .haltWeapons
  | .ruo_if =>
      match tr with
      | .mozi => .exemplarSimile
      | .laozi => .conditionalIf
      | .zhuangzi => .conditionalIf
      | .analects => .conditionalIf
      | .mencius => .conditionalIf
      | .yizhuan => .conditionalIf
      | .hanfeizi => .conditionalIf
      | .zuozhuan => .conditionalIf
  | .xun_follow =>
      match tr with
      | .hanfeizi => .punitiveAudit
      | .laozi => .cyclicLoop
      | .zhuangzi => .cyclicLoop
      | .analects => .cyclicLoop
      | .mencius => .cyclicLoop
      | .yizhuan => .cyclicLoop
      | .mozi => .cyclicLoop
      | .zuozhuan => .cyclicLoop
  | .neng_can =>
      match tr with
      | .mencius => .agentCapability
      | .laozi => .domainProj
      | .zhuangzi => .domainProj
      | .analects => .domainProj
      | .yizhuan => .domainProj
      | .mozi => .domainProj
      | .hanfeizi => .domainProj
      | .zuozhuan => .domainProj
  | .zhe_topic =>
      match tr with
      | .laozi => .topicMarker
      | .zhuangzi => .agentBearer
      | .analects => .agentBearer
      | .mencius => .agentBearer
      | .yizhuan => .agentBearer
      | .mozi => .agentBearer
      | .hanfeizi => .agentBearer
      | .zuozhuan => .agentBearer
  | .sheng_gen =>
      match tr with
      | .yizhuan => .openGeneration
      | .laozi => .gfpInvariant
      | .zhuangzi => .gfpInvariant
      | .analects => .gfpInvariant
      | .mencius => .gfpInvariant
      | .mozi => .gfpInvariant
      | .hanfeizi => .gfpInvariant
      | .zuozhuan => .gfpInvariant

/-- Soundness of context-indexed lookup over ALL 12 attested tradition-glyph entries. -/
theorem context_indexed_gloss_sound :
    ∀ {tr : Tradition} {g : CoreGlyph} {s : ClassicalSense},
      TraditionGloss tr g s → indexedGloss tr g = s
  | _, _, _, .zuozhuan_zhi => rfl
  | _, _, _, .mozi_zhi => rfl
  | _, _, _, .hanfeizi_ruo => rfl
  | _, _, _, .mozi_ruo => rfl
  | _, _, _, .hanfeizi_xun => rfl
  | _, _, _, .laozi_xun => rfl
  | _, _, _, .mencius_neng => rfl
  | _, _, _, .mozi_neng => rfl
  | _, _, _, .laozi_zhe => rfl
  | _, _, _, .analects_zhe => rfl
  | _, _, _, .yizhuan_sh => rfl
  | _, _, _, .zhuangzi_sh => rfl

/-- Impossibility of single-mapping Classical glyph absolutism (`止` Mohism vs Zuo Zhuan):
no function `CoreGlyph → ClassicalSense` agrees with all attested ancient texts! -/
theorem single_mapping_inconsistent_across_traditions :
    ¬ ∃ f : CoreGlyph → ClassicalSense,
      ∀ tr g s, TraditionGloss tr g s → f g = s := by
  intro ⟨f, hf⟩
  have h1 : f .zhi_stop = .haltWeapons := hf .zuozhuan .zhi_stop .haltWeapons .zuozhuan_zhi
  have h2 : f .zhi_stop = .temporalDuration := hf .mozi .zhi_stop .temporalDuration .mozi_zhi
  have hEq : ClassicalSense.haltWeapons = ClassicalSense.temporalDuration := h1.symm.trans h2
  cases hEq

/-- Independent witness for `若`: Han Feizi conditional vs Mohist simile (`若蛙为鹑`). -/
theorem ruo_single_mapping_inconsistent :
    ¬ ∃ f : CoreGlyph → ClassicalSense,
      ∀ tr g s, TraditionGloss tr g s → f g = s := by
  intro ⟨f, hf⟩
  have h1 : f .ruo_if = .conditionalIf := hf .hanfeizi .ruo_if .conditionalIf .hanfeizi_ruo
  have h2 : f .ruo_if = .exemplarSimile := hf .mozi .ruo_if .exemplarSimile .mozi_ruo
  have hEq : ClassicalSense.conditionalIf = ClassicalSense.exemplarSimile := h1.symm.trans h2
  cases hEq

/-! ## Classical Syntactic Combinators Missing From `CGG v3.0` -/

/-- `RolePred` (`君君，臣臣`): an occupant `x` of role `Role` satisfies the normative obligation `Enacts`.
Distinct from `GfpRedup` (`生生`): persistent existence under `Step` (`∀ s, Alive s → ∃ t, Step s t ∧ Alive t`). -/
def RolePred {X : Type u} (Role Enacts : X → Prop) : Prop :=
  ∀ x : X, Role x → Enacts x

def GfpRedup {X : Type u} (Step : X → X → Prop) (Alive : X → Prop) : Prop :=
  ∀ x : X, Alive x → ∃ y : X, Step x y ∧ Alive y

/-- Concrete 1-element witness where coinductive step-persistence (`GfpRedup`) holds while
Confucian role obligation (`RolePred`, `君君`) fails — separating the two `AA` reduplication modes! -/
theorem rolePred_separates_from_gfpRedup :
    let Step : Unit → Unit → Prop := fun _ _ => True
    let Alive : Unit → Prop := fun _ => True
    let Role : Unit → Prop := fun _ => True
    let Enacts : Unit → Prop := fun _ => False
    GfpRedup Step Alive ∧ ¬ RolePred Role Enacts := by
  constructor
  · intro x _
    exact ⟨x, trivial, trivial⟩
  · intro hRole
    exact hRole () trivial

/-- Putative verb (`意动`, `老吾老`): agent treats/regards `y` as having quality `Q` (`Regards a y`),
versus actual extensional quality (`Actual y`). Treating someone as an elder/worthy does not entail
the extensional property, nor conversely. -/
def Putative {A X : Type u} (Regards : A → X → Prop) (a : A) (y : X) : Prop :=
  Regards a y

theorem putative_not_extensional_property :
    let Regards : Unit → Unit → Prop := fun _ _ => True
    let Actual : Unit → Prop := fun _ => False
    Putative Regards () () ∧ ¬ Actual () :=
  ⟨trivial, fun h => h⟩

/-- Interleaved cross-distribution (`互文`, `不以物喜，不以己悲`): BOTH triggers `(A, B)` apply
across BOTH predicates `(P, Q)`, strictly stronger than factorized `(A → P) ∧ (B → Q)`! -/
def DistCross (A B P Q : Prop) : Prop :=
  (A → P) ∧ (A → Q) ∧ (B → P) ∧ (B → Q)

def FactorizedConj (A B P Q : Prop) : Prop :=
  (A → P) ∧ (B → Q)

theorem distCross_implies_factorized (A B P Q : Prop) :
    DistCross A B P Q → FactorizedConj A B P Q :=
  fun h => ⟨h.1, h.2.2.2⟩

/-- Counterexample showing `FactorizedConj` fails to imply full `互文` `DistCross`. -/
theorem factorized_not_implies_distCross :
    FactorizedConj True False True False ∧ ¬ DistCross True False True False := by
  refine ⟨⟨fun _ => trivial, fun h => False.elim h⟩, ?_⟩
  intro hDist
  exact hDist.2.1 trivial

end CognitiveEmpiricalFoundations
