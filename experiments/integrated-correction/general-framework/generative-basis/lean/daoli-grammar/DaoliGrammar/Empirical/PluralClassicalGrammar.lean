import Init
import Becoming.Kernel.Modal

/-!
# CognitiveEmpiricalFoundations.PluralClassicalGrammar

`Init`-only, strictly `0`-axiom (`[]`) formalization of Gate F5 (`CC01..CC16`) and
domain-independent structural/relational operators (`而、以、于、为、之、其`):
1. **Impossibility of Single-Mapping Glyph Absolutism:** Across Mohism (`止，以久也`),
   Zuo Zhuan (`止戈为武`), Han Feizi (`循名责实`), Analects (`君君臣臣`), and Mencius
   (`若`, `能`, `意动`), no context-free function `CoreGlyph → ClassicalSense` exists;
   context-indexed `(Tradition × CoreGlyph) → ClassicalSense` restores exact soundness.
2. **Structural Classical Grammar Operators:** Formal separation of:
   - `RolePred` (`AA` role predication `君君臣臣`) vs `GfpRedup` (`生生` coinductive invariance),
   - `Putative` (`意动` `老吾老`) vs extensional property truth,
   - `DistCross` (`互文` `不以物喜，不以己悲`) vs naive factorized conjunctions.
3. **Domain-Independent Structural/Relational Operators (`而、以、于、为、之、其`) & `为` FW2:**
   - Explicit `StructuralRelator` + `RelatorRole` typing across `G0–G3` and `独 ⊭` FW2 (`为`, `而`, `以`),
   - `relator_erasure_breaks_lossless`: collapsing `而、以、于、为、之、其` onto a uniform empty/filler
     token induces `FiberSplit`, breaks `SlotDisjoint` and `ExactSummary` (`exactSummary_iff_fibers`),
     and refutes closed certificates (`fiberSplit_refutes_closed_cert`),
   - `wei_fw2_conflation_leaks` & `wei_fw2_split_restores_isolation`: formal witness that conflating
     `为[S1 copula/action]` and `为[S3 normative purpose]` leaks across Firewall 2
     (`agree_refutes_closed_cert` + `ParamIndep.cannot_entail`), and splitting onto `为@作` vs `为@愿`
     restores `SlotDisjoint`, `ExactSummary`, and `ParamIndep` isolation.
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

/-! ## Domain-Independent Structural/Relational Operators (`而、以、于、为、之、其`) & `为` FW2 Isolation -/

/-- Erlangen transformation strata (`G0–G3`) traversed by domain-independent structural relators. -/
inductive ErlangenLevel : Type
  | g0Logic
  | g1Proj
  | g2Inv
  | g3Dyn

/-- Six canonical domain-independent structural/relational operators (`而、以、于、为、之、其`),
replacing legacy empty-word / filler classifications (`虚词`). -/
inductive StructuralRelator : Type
  | erSeq   -- 而: polarized sequential relational composition (`G0/G3`, FW2-09)
  | yiInst  -- 以: instrumental/causal mediation & `G1` quotient trigger (`G1/G2/G3`, FW2-10)
  | yuLocus -- 于: locus/domain/comparison anchor (`G1/G2`)
  | weiAct  -- 为: constitutive copula / agentive action vs `S3` normative purpose (`G0/G3`, FW2-03)
  | zhiDep  -- 之: dependency/genitive edge & nominal-clause relator (`G0/G1`)
  | qiCtx   -- 其: context-indexed anaphoric/possessive relator (`G0`)

/-- Typed structural/relational roles across `G0–G3` and `独 ⊭` FW2 (`S1` vs `S3`). -/
inductive RelatorRole : Type
  | seqCompose        -- 而: polarized sequential composition (`K4OpSeq`)
  | instrMediate      -- 以: instrumental/causal mediation & quotient trigger
  | locusAnchor       -- 于: domain/comparison locus anchor
  | weiCopulaAct      -- 为[S1]: constitutive mapping / agentive action
  | weiNormPurpose    -- 为[S3]: normative purpose / obligation (`独 ⊭` FW2-03)
  | depGenitive       -- 之: dependency / genitive / nominal-clause edge
  | anaphorPossessive -- 其: context-indexed anaphoric/possessive relator

/-- Primary Erlangen transformation stratum for each of the six structural relators. -/
def StructuralRelator.primaryErlangen : StructuralRelator → ErlangenLevel
  | .erSeq   => .g0Logic
  | .yiInst  => .g1Proj
  | .yuLocus => .g2Inv
  | .weiAct  => .g3Dyn
  | .zhiDep  => .g0Logic
  | .qiCtx   => .g0Logic

/-- Erlangen stratum support table across `G0–G3` for `而、以、于、为、之、其`. -/
def StructuralRelator.supportsErlangen : StructuralRelator → ErlangenLevel → Bool
  | .erSeq,   .g0Logic => true
  | .erSeq,   .g1Proj  => false
  | .erSeq,   .g2Inv   => false
  | .erSeq,   .g3Dyn   => true
  | .yiInst,  .g0Logic => false
  | .yiInst,  .g1Proj  => true
  | .yiInst,  .g2Inv   => true
  | .yiInst,  .g3Dyn   => true
  | .yuLocus, .g0Logic => false
  | .yuLocus, .g1Proj  => true
  | .yuLocus, .g2Inv   => true
  | .yuLocus, .g3Dyn   => false
  | .weiAct,  .g0Logic => true
  | .weiAct,  .g1Proj  => false
  | .weiAct,  .g2Inv   => false
  | .weiAct,  .g3Dyn   => true
  | .zhiDep,  .g0Logic => true
  | .zhiDep,  .g1Proj  => true
  | .zhiDep,  .g2Inv   => false
  | .zhiDep,  .g3Dyn   => false
  | .qiCtx,   .g0Logic => true
  | .qiCtx,   .g1Proj  => false
  | .qiCtx,   .g2Inv   => false
  | .qiCtx,   .g3Dyn   => false

/-- Operators carrying `独 ⊭` Firewall-2 dual-stratum sensitivity (`为`: `FW2-03`, `而`: `FW2-09`, `以`: `FW2-10`). -/
def StructuralRelator.hasFW2Guard : StructuralRelator → Bool
  | .erSeq   => true
  | .yiInst  => true
  | .yuLocus => false
  | .weiAct  => true
  | .zhiDep  => false
  | .qiCtx   => false

/-- Underlying structural relator of each typed `RelatorRole`. -/
def RelatorRole.relator : RelatorRole → StructuralRelator
  | .seqCompose        => .erSeq
  | .instrMediate      => .yiInst
  | .locusAnchor       => .yuLocus
  | .weiCopulaAct      => .weiAct
  | .weiNormPurpose    => .weiAct
  | .depGenitive       => .zhiDep
  | .anaphorPossessive => .qiCtx

/-- Erlangen stratum attached to each typed `RelatorRole`. -/
def RelatorRole.erlangenLevel : RelatorRole → ErlangenLevel
  | .seqCompose        => .g0Logic
  | .instrMediate      => .g1Proj
  | .locusAnchor       => .g2Inv
  | .weiCopulaAct      => .g3Dyn
  | .weiNormPurpose    => .g3Dyn
  | .depGenitive       => .g0Logic
  | .anaphorPossessive => .g0Logic

/-- Whether a `RelatorRole` belongs to Stratum 3 (`独 ⊭` FW2 normative purpose/obligation). -/
def RelatorRole.isNormativeS3 : RelatorRole → Bool
  | .seqCompose        => false
  | .instrMediate      => false
  | .locusAnchor       => false
  | .weiCopulaAct      => false
  | .weiNormPurpose    => true
  | .depGenitive       => false
  | .anaphorPossessive => false

/-- `(字, 位)` slot disjointness: two occurrences mapped to the same `(Glyph, Slot)` pair
agree across every semantic context `c : C`. -/
def SlotDisjoint {C S G Slot : Type}
    (live : C → S → Prop) (surfaceSlot : S → G × Slot) : Prop :=
  ∀ s t, surfaceSlot s = surfaceSlot t → Becoming.Kernel.Modal.ContextEq live s t

/-- Equivalence between `SlotDisjoint` and `Becoming.Kernel.Modal.ExactSummary` via
`Becoming.Kernel.Modal.exactSummary_iff_fibers`. -/
theorem slotDisjoint_iff_exactSummary {C S G Slot : Type}
    (live : C → S → Prop) (surfaceSlot : S → G × Slot) :
    SlotDisjoint live surfaceSlot ↔ Becoming.Kernel.Modal.ExactSummary live surfaceSlot :=
  (Becoming.Kernel.Modal.exactSummary_iff_fibers live surfaceSlot).symm

/-- Uniform legacy empty/filler token collapsing all six structural relators (`而、以、于、为、之、其`). -/
inductive LegacyFillerToken : Type
  | emptyFiller

/-- Context predicate distinguishing each structural relator (`c = r`). -/
def relatorLive (c r : StructuralRelator) : Prop :=
  c = r

/-- Lossy erasure map collapsing every `StructuralRelator` (`而、以、于、为、之、其`) onto a single
uniform empty/filler pair `(emptyFiller, emptyFiller)`. -/
def erasedRelatorSurface (_ : StructuralRelator) : LegacyFillerToken × LegacyFillerToken :=
  (.emptyFiller, .emptyFiller)

/-- Typed non-erasing surface role assigned to each of the six structural relators. -/
def preservedRelatorSlot : StructuralRelator → RelatorRole
  | .erSeq   => .seqCompose
  | .yiInst  => .instrMediate
  | .yuLocus => .locusAnchor
  | .weiAct  => .weiCopulaAct
  | .zhiDep  => .depGenitive
  | .qiCtx   => .anaphorPossessive

/-- Lossless `(StructuralRelator, RelatorRole)` surface preserving all six structural relators. -/
def preservedRelatorSurface (r : StructuralRelator) : StructuralRelator × RelatorRole :=
  (r, preservedRelatorSlot r)

/-- **Relator Erasure Breaks Lossless Semantics (`relator_erasure_breaks_lossless`):**
Collapsing `而、以、于、为、之、其` onto a uniform empty/filler token (`erasedRelatorSurface`):
1. Destroys `SlotDisjoint relatorLive erasedRelatorSurface` and
   `Becoming.Kernel.Modal.ExactSummary relatorLive erasedRelatorSurface` (`exactSummary_iff_fibers`);
2. Induces `Becoming.Kernel.Modal.FiberSplit` for every distinct pair `r₁ ≠ r₂` among
   `{而, 以, 于, 为, 之, 其}`, refuting every closed classifier via `fiberSplit_refutes_closed_cert`;
3. Preserving `(StructuralRelator, RelatorRole)` (`preservedRelatorSurface`) restores both
   `SlotDisjoint` and `Becoming.Kernel.Modal.ExactSummary`. -/
theorem relator_erasure_breaks_lossless :
    (¬ SlotDisjoint relatorLive erasedRelatorSurface) ∧
    (¬ Becoming.Kernel.Modal.ExactSummary relatorLive erasedRelatorSurface) ∧
    (∀ r₁ r₂ : StructuralRelator, r₁ ≠ r₂ →
      Becoming.Kernel.Modal.FiberSplit erasedRelatorSurface (fun r => r = r₁) ∧
      (¬ Becoming.Kernel.Modal.Closed
          (fun x y => erasedRelatorSurface x = erasedRelatorSurface y) (fun r => r = r₁)) ∧
      (∀ cert : StructuralRelator → Prop,
        Becoming.Kernel.Modal.Closed
          (fun x y => erasedRelatorSurface x = erasedRelatorSurface y) cert →
        ¬ ((∀ r, r = r₁ → cert r) ∧ (∀ r, cert r → r = r₁)))) ∧
    SlotDisjoint relatorLive preservedRelatorSurface ∧
    Becoming.Kernel.Modal.ExactSummary relatorLive preservedRelatorSurface := by
  have hNotDisj : ¬ SlotDisjoint relatorLive erasedRelatorSurface := by
    intro hDisj
    have hEq : relatorLive .erSeq .erSeq ↔ relatorLive .erSeq .yiInst :=
      hDisj .erSeq .yiInst rfl .erSeq
    have hBad : StructuralRelator.erSeq = StructuralRelator.yiInst := hEq.mp rfl
    cases hBad
  have hNotExact : ¬ Becoming.Kernel.Modal.ExactSummary relatorLive erasedRelatorSurface :=
    fun hEx => hNotDisj ((slotDisjoint_iff_exactSummary relatorLive erasedRelatorSurface).mpr hEx)
  have hDisjPres : SlotDisjoint relatorLive preservedRelatorSurface := by
    intro s t hSame _
    have hEq : s = t := congrArg Prod.fst hSame
    cases hEq
    exact Iff.rfl
  refine ⟨hNotDisj, hNotExact, ?_, hDisjPres,
    (slotDisjoint_iff_exactSummary relatorLive preservedRelatorSurface).mp hDisjPres⟩
  intro r₁ r₂ hNe
  have hSplit : Becoming.Kernel.Modal.FiberSplit erasedRelatorSurface (fun r => r = r₁) :=
    ⟨r₁, r₂, rfl, rfl, fun hEq => hNe hEq.symm⟩
  exact ⟨hSplit,
    Becoming.Kernel.Modal.not_closed_of_fiberSplit hSplit,
    fun cert hClosed => Becoming.Kernel.Modal.fiberSplit_refutes_closed_cert hSplit cert hClosed⟩

/-- Occurrences of `为` across Stratum 1 (constitutive copula `止戈为武` / agentive action `是不为也`)
and Stratum 3 (`独 ⊭` FW2-03 normative purpose/obligation `为了`/`当为`). -/
inductive WeiOcc : Type
  | s1Copula   -- 为[S1 copula]: constitutive mapping (`止戈为武`)
  | s1Action   -- 为[S1 action]: agentive action/refusal (`是不为也`)
  | s3Purpose  -- 为[S3 normative purpose]: `独 ⊭` FW2-03 (`为了`, `forbid_lean_anchors = true`)

/-- Contexts separating Stratum-1 constitutive/agentive `为` from Stratum-3 normative `为`. -/
inductive WeiContext : Type
  | ctxCopula
  | ctxAction
  | ctxNormPurpose

/-- Context satisfaction relation for `WeiOcc` (exhaustive, zero wildcards). -/
def weiLive : WeiContext → WeiOcc → Prop
  | .ctxCopula,      .s1Copula  => True
  | .ctxCopula,      .s1Action  => False
  | .ctxCopula,      .s3Purpose => False
  | .ctxAction,      .s1Copula  => False
  | .ctxAction,      .s1Action  => True
  | .ctxAction,      .s3Purpose => False
  | .ctxNormPurpose, .s1Copula  => False
  | .ctxNormPurpose, .s1Action  => False
  | .ctxNormPurpose, .s3Purpose => True

/-- Surface glyph tag distinguishing bare conflated `为` from split `为@作` (`S1`) and `为@愿` (`S3`). -/
inductive WeiSurfaceGlyph : Type
  | weiBare    -- conflated `为`
  | weiActTag  -- `为@作` (Stratum 1)
  | weiYuanTag -- `为@愿` (Stratum 3)

/-- Slot tag separating legacy filler conflation from Stratum-1 and FW2-isolated Stratum-3 slots. -/
inductive WeiSlot : Type
  | legacyFiller
  | s1ConstitutiveSlot
  | s1ActionSlot
  | fw2NormativeSlot

/-- Conflated summary collapsing Stratum-1 (`s1Copula`, `s1Action`) and Stratum-3 (`s3Purpose`)
onto one bare `(weiBare, legacyFiller)` surface pair. -/
def weiConflatedSummary : WeiOcc → WeiSurfaceGlyph × WeiSlot
  | .s1Copula  => (.weiBare, .legacyFiller)
  | .s1Action  => (.weiBare, .legacyFiller)
  | .s3Purpose => (.weiBare, .legacyFiller)

/-- Predicate selecting Stratum-1 non-normative `为` occurrences (excluding `s3Purpose`). -/
def isStratum1Wei : WeiOcc → Prop
  | .s1Copula  => True
  | .s1Action  => True
  | .s3Purpose => False

/-- **Firewall-2 Leak Witness for Conflated `为` (`wei_fw2_conflation_leaks`):**
Conflating `为[S1 copula/action]` and `为[S3 normative purpose]` onto `(weiBare, legacyFiller)`:
1. Collapses `s1Copula`, `s1Action`, and `s3Purpose` onto identical surface `(weiBare, legacyFiller)`;
2. Breaks `ContextEq weiLive .s1Copula .s3Purpose`, `SlotDisjoint`, and `ExactSummary`;
3. Induces `FiberSplit weiConflatedSummary isStratum1Wei` and refutes every closed certificate
   for `isStratum1Wei` via `Becoming.Kernel.Modal.agree_refutes_closed_cert`;
4. Under `Becoming.Kernel.Modal.ParamIndep`, any dynamical/grammar law reading only the conflated
   surface slot cannot entail normative orientation `v' = true` (`ParamIndep.cannot_entail`). -/
theorem wei_fw2_conflation_leaks :
    (weiConflatedSummary .s1Copula = weiConflatedSummary .s3Purpose ∧
     weiConflatedSummary .s1Action = weiConflatedSummary .s3Purpose) ∧
    (¬ Becoming.Kernel.Modal.ContextEq weiLive .s1Copula .s3Purpose) ∧
    (¬ SlotDisjoint weiLive weiConflatedSummary) ∧
    (¬ Becoming.Kernel.Modal.ExactSummary weiLive weiConflatedSummary) ∧
    Becoming.Kernel.Modal.FiberSplit weiConflatedSummary isStratum1Wei ∧
    (∀ cert : WeiOcc → Prop,
      Becoming.Kernel.Modal.Closed (fun x y => weiConflatedSummary x = weiConflatedSummary y) cert →
      ((∀ u, cert u → isStratum1Wei u) → ¬ cert .s1Copula) ∧
      ((∀ u, isStratum1Wei u → cert u) → cert .s3Purpose) ∧
      ¬ ((∀ u, isStratum1Wei u → cert u) ∧ (∀ u, cert u → isStratum1Wei u))) ∧
    (∀ (law : WeiSurfaceGlyph × WeiSlot → Bool → Prop),
      Becoming.Kernel.Modal.ParamIndep law →
      law (.weiBare, .legacyFiller) true →
      ¬ (∀ d' v', law d' v' → v' = true)) := by
  have hNotCtx : ¬ Becoming.Kernel.Modal.ContextEq weiLive .s1Copula .s3Purpose := by
    intro hEq
    exact (hEq .ctxNormPurpose).mpr trivial
  have hNotDisj : ¬ SlotDisjoint weiLive weiConflatedSummary :=
    fun hDisj => hNotCtx (hDisj .s1Copula .s3Purpose rfl)
  have hNotEx : ¬ Becoming.Kernel.Modal.ExactSummary weiLive weiConflatedSummary :=
    fun hEx => hNotDisj ((slotDisjoint_iff_exactSummary weiLive weiConflatedSummary).mpr hEx)
  refine ⟨⟨rfl, rfl⟩, hNotCtx, hNotDisj, hNotEx, ⟨.s1Copula, .s3Purpose, rfl, trivial, fun h => h⟩, ?_, ?_⟩
  · intro cert hClosed
    exact Becoming.Kernel.Modal.agree_refutes_closed_cert
      (Agree := fun x y => weiConflatedSummary x = weiConflatedSummary y)
      (PropU := isStratum1Wei)
      (u₁ := .s1Copula) (u₂ := .s3Purpose)
      rfl trivial (fun h => h) cert hClosed
  · intro law hInd hHolds
    exact Becoming.Kernel.Modal.ParamIndep.cannot_entail hInd hHolds (v₀ := false)
      (fun h => Bool.noConfusion h)

/-- Split `(字, 位)` summary separating `为@作` (`S1` constitutive/action) from `为@愿`
(`S3` `独 ⊭` FW2-03 normative purpose). -/
def weiSplitSummary : WeiOcc → WeiSurfaceGlyph × WeiSlot
  | .s1Copula  => (.weiActTag,  .s1ConstitutiveSlot)
  | .s1Action  => (.weiActTag,  .s1ActionSlot)
  | .s3Purpose => (.weiYuanTag, .fw2NormativeSlot)

/-- **Split Isolation Theorem for `为` (`wei_fw2_split_restores_isolation`):**
Splitting `为` into `(weiActTag, s1ConstitutiveSlot)`, `(weiActTag, s1ActionSlot)`, and
`(weiYuanTag, fw2NormativeSlot)`:
1. Separates Stratum-1 `为@作` from Stratum-3 `为@愿`;
2. Restores `SlotDisjoint weiLive weiSplitSummary` and `ExactSummary weiLive weiSplitSummary`;
3. Eliminates any `FiberSplit weiSplitSummary isStratum1Wei` and constructs an exact closed
   Stratum-1 certificate separating `S1` from `S3`;
4. Enforces `ParamIndep` Firewall-2 isolation on split `S1` surface slots (`ParamIndep.cannot_entail`). -/
theorem wei_fw2_split_restores_isolation :
    (weiSplitSummary .s1Copula ≠ weiSplitSummary .s3Purpose ∧
     weiSplitSummary .s1Action ≠ weiSplitSummary .s3Purpose) ∧
    SlotDisjoint weiLive weiSplitSummary ∧
    Becoming.Kernel.Modal.ExactSummary weiLive weiSplitSummary ∧
    (¬ Becoming.Kernel.Modal.FiberSplit weiSplitSummary isStratum1Wei) ∧
    (∃ cert : WeiOcc → Prop,
      Becoming.Kernel.Modal.Closed (fun x y => weiSplitSummary x = weiSplitSummary y) cert ∧
      ∀ u, cert u ↔ isStratum1Wei u) ∧
    (∀ (law : WeiSurfaceGlyph × WeiSlot → Bool → Prop),
      Becoming.Kernel.Modal.ParamIndep law →
      law (weiSplitSummary .s1Copula) true →
      law (weiSplitSummary .s1Copula) false ∧ ¬ (∀ d' v', law d' v' → v' = true)) := by
  have hSep1 : weiSplitSummary .s1Copula ≠ weiSplitSummary .s3Purpose := by
    intro h
    cases (congrArg Prod.fst h)
  have hSep2 : weiSplitSummary .s1Action ≠ weiSplitSummary .s3Purpose := by
    intro h
    cases (congrArg Prod.fst h)
  have hDisj : SlotDisjoint weiLive weiSplitSummary := by
    intro s t hSame _
    cases s <;> cases t <;>
      first
      | exact Iff.rfl
      | cases (congrArg Prod.snd hSame)
  have hExact : Becoming.Kernel.Modal.ExactSummary weiLive weiSplitSummary :=
    (slotDisjoint_iff_exactSummary weiLive weiSplitSummary).mp hDisj
  have hClosed : Becoming.Kernel.Modal.Closed
      (fun x y => weiSplitSummary x = weiSplitSummary y) isStratum1Wei := by
    intro x hx y hSame
    cases x <;> cases y <;>
      first
      | exact hx
      | cases (congrArg Prod.snd hSame)
  refine ⟨⟨hSep1, hSep2⟩, hDisj, hExact,
    Becoming.Kernel.Modal.closed_not_fiberSplit hClosed,
    ⟨isStratum1Wei, hClosed, fun _ => Iff.rfl⟩, ?_⟩
  intro law hInd hHolds
  exact ⟨hInd (weiSplitSummary .s1Copula) true false hHolds,
    Becoming.Kernel.Modal.ParamIndep.cannot_entail hInd hHolds (v₀ := false)
      (fun h => Bool.noConfusion h)⟩

end CognitiveEmpiricalFoundations
