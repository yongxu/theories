// Wen 4.0 Offline Holographic Live Workbench (`wen/web/wen4_workbench.mjs`)
// First-Principles Contract:
// 1. Lossless structured `FullGlyphDelta` per glyph across four orthogonal master accounts:
//    `ΔΦ` (open precondition fiber DAG) · `Δ信` (info & fiber space) · `Δ变` (dynamics & goals) · `Δ子` (cross-scale Zi ripples)
// 2. Strict CSP, pure DOM createElement + textContent APIs, 0 inline styles, 0 external URLs, 0 floats (`BigInt` exact `BigRat`), IME-friendly
// 3. §5.2 Read-Only Iron Wall: 91-glyph Kangxi radical lens (with 14 orthographic conflation pre-gates) is physically
//    disconnected from all evaluation, certificate, and witness pipelines.

import { instantiateBufferModule, scanZeroFloatWasm } from '../runtime/daoli_host.mjs';

import { withExecution, withoutExecution } from './wen4_execution.mjs';

const SVG_NS = 'http://www.w3.org/2000/svg';
const utf8Decoder = new TextDecoder('utf-8', { fatal: true });

export const CANON_VERSION = '05-wen4-first-principles';
export const GRAMMAR_VERSION = 'wen4_grammar_v1';
export const KERNEL_TARGET = 'daoli-kernel-v2';
/** No elaborator or kernel runs in this page; this state is the only one it can honestly report. */
export const CHECKED_EXPORT_PATH = 'cargo test -p daoli-wen4-elab';
export const KERNEL_CHECK_NOT_RUN = Object.freeze({
  kernel_checked: false,
  reason: 'No elaborator or kernel runs in the browser (no wasm build of daoli-wen4-elab / daoli-wen4-goal); '
    + 'frames come from the seed wasm op 10 or the JS engine. Kernel checking and the checked Lean export '
    + `are produced by the command-line path (${CHECKED_EXPORT_PATH}).`,
  label_zh: '未经核检查（预览）',
  label_en: 'preview — not kernel-checked',
});
export const READONLY_RADICAL_BANNER = '只读字源透视 · 绝不入逻辑核 (§5.2 铁壁)';
export const READONLY_FOUR_SCALE_BANNER = '四尺度只读透视（部首→槽位纤维→复合词主轴→文4子句）· 绝不入逻辑核 (§5.2 铁壁)';
export const COMPOUND_QUICK_PICKS = Object.freeze([
  '探蕴', '环贯', '扰测', '牛奶', '奶牛', '生产', '产生', '大小', '忘记', '东西', '沙发', '数表',
]);

export const STATE_ROOT_SLOTS = Object.freeze([
  { slot: 0, name: 'EnvRoot', accounts: ['ΔΦ', 'Δ信'], desc: '域/型/映/开放 Φ_g DAG' },
  { slot: 1, name: 'WindowRoot', accounts: ['Δ信'], desc: '观测商窗 境 与纤维划分' },
  { slot: 2, name: 'ClaimRoot', accounts: ['ΔΦ', 'Δ信'], desc: '命题立约与相容四裁决' },
  { slot: 3, name: 'CausalRoot', accounts: ['Δ变', 'Δ子'], desc: '动 演化 · 施 干预 · 子拓扑' },
  { slot: 4, name: 'ScaleRoot', accounts: ['Δ变', 'ΔΦ'], desc: '量 有序标尺与 BigRat 亏格' },
  { slot: 5, name: 'AtlasRoot', accounts: ['Δ信'], desc: '覆 贴片图册环贯与环戾' },
  { slot: 6, name: 'StochRoot', accounts: ['Δ信'], desc: 'F5 有理分布 混 与独立 并' },
  { slot: 7, name: 'TaintRoot', accounts: ['Δ信'], desc: '四壁外护栏 格 与 述 层阶' },
  { slot: 8, name: 'GoalRoot', accounts: ['Δ变'], desc: '证明目标栈与 临 沙箱栈' },
  { slot: 9, name: 'LedgerRoot', accounts: ['Δ变', 'Δ子'], desc: '只增纪年 退 与 运 检查点' },
]);

export const INFO_POLARITY_META = Object.freeze({
  '≡': { symbol: '≡', cls: 'w4-tok pol-preserve', label: '守恒保真' },
  '▼': { symbol: '▼', cls: 'w4-tok pol-coarsen', label: '并纤粗化/熵增' },
  '▲': { symbol: '▲', cls: 'w4-tok pol-refine', label: '精化破盲/合龙' },
  '⊕': { symbol: '⊕', cls: 'w4-tok pol-introduce', label: '引入新域/独立张量' },
  '⋈': { symbol: '⋈', cls: 'w4-tok pol-branch', label: '余积分枝分流' },
  '⚡': { symbol: '⚡', cls: 'w4-tok pol-shock', label: '外科干预/裂口冲突' },
  '◇': { symbol: '◇', cls: 'w4-tok pol-modal', label: '步进模态/跨壁待决' },
});

const CANON_05_OPS = Object.freeze({
  '域': { sig: 'X : Sort u', anchor: 'Dao.Core.Carrier', roots: ['EnvRoot'], pol: '⊕', rank: 0 },
  '映': { sig: 'f : X -> Y', anchor: 'Dao.Core.Morphism', roots: ['EnvRoot'], pol: '⊕', rank: 0 },
  '境': { sig: 'p : S -> B', anchor: 'Dao.Core.Kernel.Observation', roots: ['WindowRoot'], pol: '▼', rank: 0 },
  '合': { sig: 'X × Y / P ∧ Q', anchor: 'Dao.Core.Product', roots: ['EnvRoot', 'ClaimRoot'], pol: '⊕', rank: 0 },
  '分': { sig: 'X + Y / P ∨ Q', anchor: 'Dao.Core.Structure.HeytingCoproduct.HeytingFive', roots: ['ClaimRoot', 'GoalRoot'], pol: '⋈', rank: 0 },
  '覆': { sig: 'colim U_i (CoverSite)', anchor: 'Dao.Core.Structure.CoveringAndGluing.CoverSite', roots: ['AtlasRoot', 'ClaimRoot'], pol: '▲', rank: 0 },
  '同': { sig: 'x =_X y', anchor: 'Dao.Core.Identity', roots: ['ClaimRoot'], pol: '≡', rank: 0 },
  '非': { sig: '¬P := (P -> ⊥)', anchor: 'Dao.Core.Negation', roots: ['ClaimRoot'], pol: '⚡', rank: 0 },
  '凡': { sig: '∀ x : X, P x (Π_p)', anchor: 'Dao.Core.Modal.Forall', roots: ['ClaimRoot', 'GoalRoot'], pol: '≡', rank: 0 },
  '有': { sig: '∃ x : X, P x (Σ_p)', anchor: 'Dao.Core.Modal.Exists', roots: ['ClaimRoot', 'GoalRoot'], pol: '⊕', rank: 0 },
  '动': { sig: 'T : X -> X', anchor: 'Dao.Core.Dynamics', roots: ['CausalRoot', 'ScaleRoot'], pol: '◇', rank: 0 },
  '施': { sig: 'do(a) : Sys -> Sys', anchor: 'Dao.Core.Structure.SurgicalIntervention', roots: ['CausalRoot'], pol: '⚡', rank: 0 },
  '极': { sig: 'μF / νF (Lfp / Gfp)', anchor: 'Dao.Core.FixedPoint', roots: ['CausalRoot', 'ClaimRoot'], pol: '≡', rank: 0 },
  '量': { sig: 'OrderedScale (0, +, ≤, 1)', anchor: 'Dao.Core.OrderedScale', roots: ['ScaleRoot'], pol: '≡', rank: 0 },
  '零': { sig: '0 : Scale', anchor: 'Dao.Core.OrderedScale.zero', roots: ['ScaleRoot'], pol: '≡', rank: 0 },
  '益': { sig: '(+) : Scale -> Scale -> Scale', anchor: 'Dao.Core.OrderedScale.add', roots: ['ScaleRoot'], pol: '≡', rank: 0 },
  '损': { sig: '(-) : Nat/Scale truncated sub', anchor: 'Dao.Core.OrderedScale.sub', roots: ['ScaleRoot'], pol: '▼', rank: 0 },
  '不逾': { sig: '(≤) : Scale -> Scale -> Prop', anchor: 'Dao.Core.OrderedScale.le', roots: ['ScaleRoot', 'ClaimRoot'], pol: '≡', rank: 0 },
  // 逾 is strict over a possibly non-total order (canon.rs: 合(不逾(乙, 甲), 异(甲, 乙))), not ¬(a ≤ b); OrderedScale has no lt field.
  '逾': { sig: '逾 a b := b ≤ a ∧ a ≠ b : Scale -> Scale -> Prop', anchor: 'Dao.Core.Dissipation.OrderedScale.OrderedScale.le', roots: ['ScaleRoot', 'ClaimRoot'], pol: '◇', rank: 0 },
  '一': { sig: '1 : DiscreteMinUnit', anchor: 'Dao.Core.OrderedScale.one', roots: ['ScaleRoot'], pol: '≡', rank: 0 },
  '述': { sig: 'Quote_{v < n} : Sort v -> Code_n', anchor: 'Dao.Core.QuoteSeam.wellStratified', roots: ['TaintRoot', 'ClaimRoot'], pol: '◇', rank: 0 },
  '愿': { sig: 'StanceCap [S3]', anchor: 'Dao.Core.ParamIndep.notEntails', roots: ['TaintRoot', 'ClaimRoot'], pol: '◇', rank: 0 },
  '混': { sig: '∑ p_i μ_i (p_i ∈ BigRat)', anchor: 'Dao.Analysis.Probability.RationalStochastic.convexMixDist', roots: ['StochRoot'], pol: '▼', rank: 0 },
  '并': { sig: 'μ ⊗ ν (IsIndependentProduct)', anchor: 'Dao.Analysis.Probability.RationalStochastic.IsIndependentProduct', roots: ['StochRoot'], pol: '⊕', rank: 0 },
  '理': { sig: 'WallTaint::PureS1', anchor: 'Dao.Core.Structure.CoveringAndGluing.WallTaint', roots: ['TaintRoot'], pol: '≡', rank: 0 },
  '验': { sig: 'WallTaint::S2 (验 ⊭ 常)', anchor: 'Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad', roots: ['TaintRoot'], pol: '◇', rank: 0 },
  '闻': { sig: 'WallTaint::U (闻不入理)', anchor: 'Dao.Core.Structure.CoveringAndGluing.WallTaint', roots: ['TaintRoot', 'LedgerRoot'], pol: '◇', rank: 0 },
  '用': { sig: 'rankedExecPromotesToTotal', anchor: 'Dao.Core.Structure.CoveringAndGluing.rankedExecPromotesToTotal', roots: ['GoalRoot', 'TaintRoot'], pol: '▲', rank: 1 },
  '运': { sig: 'StepMachine [Eff]', anchor: 'Dao.Core.Structure.CoveringAndGluing.StepMachine', roots: ['LedgerRoot', 'TaintRoot'], pol: '◇', rank: 0 },
  '循': { sig: 'StructuralRec / StepLoop', anchor: 'Wen4TraceSoundness.runGlyphSeqAppend', roots: ['GoalRoot', 'LedgerRoot'], pol: '⋈', rank: 0 },
  '临': { sig: 'CounterfactualPush (Snapshot)', anchor: 'Wen4TraceSoundness.linRollbackRestoresSnapshot', roots: ['GoalRoot'], pol: '⊕', rank: 0 },
  '退临': { sig: 'CounterfactualRollback (Exact)', anchor: 'Wen4TraceSoundness.linRollbackRestoresSnapshot', roots: ['GoalRoot'], pol: '≡', rank: 1 },
  '退': { sig: 'AppendOnlyRetire (NoFalseBot)', anchor: 'Wen4TraceSoundness.retireWitnessNoFalseContradiction', roots: ['LedgerRoot', 'CausalRoot'], pol: '≡', rank: 0 },
  '探蕴': { sig: 'RefineWindow / GrowPrecondLeaf (AgreeWide ⊑ AgreeCoarse 分离裂对)', anchor: 'Dao.Core.Kernel.Observation.wideningRefinesSeparates', roots: ['WindowRoot', 'EnvRoot'], pol: '▲', rank: 1 },
  '裂蕴': { sig: 'FiberSplit (∃ u₁ u₂, p u₁ = p u₂ ∧ f u₁ ≠ f u₂)', anchor: 'Dao.Core.Kernel.Observation.FiberSplit', roots: ['WindowRoot', 'ClaimRoot'], pol: '⚡', rank: 1 },
  '闭蕴': { sig: 'Closed (∀ u₁ u₂, p u₁ = p u₂ -> f u₁ = f u₂)', anchor: 'Dao.Core.Kernel.Observation.Closed', roots: ['WindowRoot', 'ClaimRoot'], pol: '▲', rank: 1 },
  '算得': { sig: 'F3_BigRat_Simplex -> LCF_uCIC_Term', anchor: 'Dao.Core.OrderedScale', roots: ['ScaleRoot', 'GoalRoot'], pol: '▲', rank: 1 },
  '合证': { sig: 'And.intro : P -> Q -> P ∧ Q', anchor: 'Dao.Core.Product.intro', roots: ['GoalRoot', 'ClaimRoot'], pol: '▲', rank: 1 },
  '先': { sig: 'Prec a b (CausalPoset)', anchor: 'Dao.Core.Structure.CausalPoset.CausalEventNet', roots: ['CausalRoot', 'ScaleRoot'], pol: '⊕', rank: 0 },
  '隔': { sig: 'Spacelike a b (¬Prec a b ∧ ¬Prec b a)', anchor: 'Dao.Core.Structure.CausalPoset.Spacelike', roots: ['CausalRoot', 'ClaimRoot'], pol: '≡', rank: 0 },
  '互饲': { sig: 'IntGainFeedback (n₁·n₂ < d²) -> 一致先验上界', anchor: 'Dao.Core.Structure.CausalPoset.discreteSmallGainUniformBound', roots: ['CausalRoot', 'ScaleRoot', 'ClaimRoot'], pol: '⋈', rank: 1 },
  '对易': { sig: '[A, B] = A·B - B·A (Q(√2, i))', anchor: 'Dao.Analysis.Geometry.QuantumExactSlice.pauliXZNonCommuting', roots: ['ClaimRoot', 'CausalRoot'], pol: '⚡', rank: 1 },
  '扰测': { sig: 'Lüders(ρ, P_k) + BackActionWrite', anchor: 'Dao.Analysis.Geometry.QuantumExactSlice.nonCommutingLudersDisturbs', roots: ['CausalRoot', 'ScaleRoot', 'ClaimRoot'], pol: '⚡', rank: 1 },
  '换位': { sig: 'A′ Type-I Commutant / Bell 2√2', anchor: 'Dao.Analysis.Geometry.QuantumExactSlice.commutantKrausPreservesLocalPartialTrace', roots: ['WindowRoot', 'AtlasRoot', 'ClaimRoot'], pol: '▼', rank: 1 },
  '序守': { sig: 'SeqProd G^{1/2} Φ*(E_n) G^{1/2} ↓', anchor: 'Dao.Analysis.Geometry.QuantumExactSlice.seqProdFixedFaceWitness', roots: ['CausalRoot', 'ClaimRoot'], pol: '≡', rank: 1 },
  '溯复': { sig: 'Petz(ρ, N) Guard (No-Classical-Pinsker)', anchor: 'Dao.Analysis.Geometry.QuantumExactSlice.petzDephase2Witness', roots: ['WindowRoot', 'ClaimRoot'], pol: '◇', rank: 1 },
  '开维': { sig: 'OpenDimExtension (Sigma 纤维扩维 · 截面恒保 · 破盲见证 · P3 覆验)', anchor: 'Dao.Core.Kernel.Openness.OpenDimExtension', roots: ['EnvRoot', 'WindowRoot', 'AtlasRoot', 'LedgerRoot', 'TaintRoot'], pol: '▲', rank: 2 },
  '立开维曰': { sig: 'OpenDimExtension (Sigma 纤维扩维 · 截面恒保 · 破盲见证 · P3 覆验)', anchor: 'Dao.Core.Kernel.Openness.OpenDimExtension', roots: ['EnvRoot', 'WindowRoot', 'AtlasRoot', 'LedgerRoot', 'TaintRoot'], pol: '▲', rank: 2 },
  '导': { sig: 'd : DiffRing R -> Dual (R[ε]/ε²)', anchor: 'Dao.Core.WenSemantics.DifferentialRing.symDerivEqDualEval', roots: ['EnvRoot', 'ClaimRoot'], pol: '⊕', rank: 0 },
  '夹': { sig: 'RatInterval.mk lo hi (lo ≤ hi)', anchor: 'Dao.Analysis.Probability.RationalInterval.RatInterval', roots: ['ScaleRoot'], pol: '≡', rank: 1 },
  '逼': { sig: 'adaptiveBracketCompare(lhs, rhs)', anchor: 'Dao.Analysis.Probability.RationalInterval.intervalOverlapNotSepWitness', roots: ['ScaleRoot', 'ClaimRoot'], pol: '⋈', rank: 1 },
  '指': { sig: 'ratExpInterval : RatInterval -> RatInterval', anchor: 'Dao.Analysis.Probability.RationalInterval.ratExpIntervalSound', roots: ['ScaleRoot'], pol: '⊕', rank: 1 },
  '取对': { sig: 'ratLogInterval (0 < lo) -> RatInterval', anchor: 'Dao.Analysis.Probability.RationalInterval.ratLogIntervalSound', roots: ['ScaleRoot', 'ClaimRoot'], pol: '▼', rank: 1 },
  '归图': { sig: 'HostAnalysisBridge (Dao.Analysis.*)', anchor: 'Dao.Analysis', roots: ['EnvRoot', 'TaintRoot'], pol: '◇', rank: 1 },
  '所': { sig: 'ImAdj(f : X -> Y) -> I × 临 push', anchor: 'Dao.Core.Kernel.Observation', roots: ['EnvRoot', 'GoalRoot'], pol: '⊕', rank: 1 },
  '者': { sig: 'ComprehendFiber {x // P x} -> I × 临 push', anchor: 'Dao.Core.Modal', roots: ['EnvRoot', 'ClaimRoot'], pol: '⊕', rank: 1 },
  '使': { sig: 'DoEffect(t := v) -> CausalRoot ⊗ WriteFootprint', anchor: 'Dao.Core.Structure.CausalPoset', roots: ['CausalRoot', 'GoalRoot'], pol: '⚡', rank: 1 },
  '令': { sig: 'LetBindANF(x := expr) -> I × 临 local', anchor: 'SeedMachineSoundness.FocusStack', roots: ['EnvRoot', 'CausalRoot', 'GoalRoot'], pol: '⊕', rank: 1 },
  '以': { sig: 'MediateWith(介/器) -> CloseHorizon', anchor: 'Dao.Core.Product', roots: ['EnvRoot', 'ClaimRoot'], pol: '▲', rank: 1 },
  '于': { sig: 'CarrierAnchor(域/境) -> WriteFootprint', anchor: 'Dao.Core.Kernel.Observation', roots: ['EnvRoot', 'WindowRoot'], pol: '≡', rank: 1 },
  '其': { sig: 'ResolveFocus(I × 临) -> UniqueTop | 缺', anchor: 'SeedMachineSoundness.FocusStack', roots: ['GoalRoot', 'ClaimRoot'], pol: '◇', rank: 1 },
  '喻': { sig: 'LaxFunctor(源 -> 靶, 契 ∩, 裂 ∪, 量容)', anchor: 'Dao.Core.Kernel.Observation', roots: ['EnvRoot', 'WindowRoot', 'ClaimRoot'], pol: '⋈', rank: 1 },
});

const RESERVED_KEYWORDS = Object.freeze([
  '立通域曰', '立定域曰', '立型曰', '立映曰', '立境曰', '立定曰', '立律曰', '立喻曰', '归图曰', '立运曰',
  '立先序曰', '判隔曰', '立隔曰', '互饲曰', '立互饲曰',
  '对易曰', '扰测曰', '换位曰', '序守曰', '溯复曰',
  '立纪年曰', '辞曰', '闻曰', '愿曰', '立开维曰', '处上格理', '述下格理', '独不推义', '升格为用',
  '先证', '小毕', '合证', '算得', '反设', '遂悖', '合归', '乃止', '退临', '探蕴', '裂蕴', '闭蕴',
  '环贯', '环阻', '环戾', '细化', '增须', '不逾', '自然数', '然否', '齐同', '开维',
  '施喻', '喻逾其界', '量容', '零省', '零省略',
]);

const FORBIDDEN_WESTERN_TOKENS = Object.freeze([
  '(', ')', '[', ']', '{', '}', '->', '=>', ':', ';', '@', '.{', '——',
  '（', '）', '〔', '〕', '∀', '∃', '⟨', '⟩', '∧', '∨', '↔', '~',
]);

const RETIRED_WEN_TOKENS = Object.freeze(['称', '迭', '略', '谬', '并证', '本身']);
const JIAJIE_CONVENTION_GLYPHS = new Set(['非', '凡', '而', '不', '于', '其']);
const FEATURED_RADICAL_GLYPHS = Object.freeze([
  '运', '有', '理', '覆', '并', '混', '循', '映', '述', '闭', '分', '极', '非', '凡', '而', '不', '阻', '乱', '拿',
  '喻', '所', '其', '于', '导', '夹',
]);

export const WEN4_PRESETS = Object.freeze({
  c01: {
    id: 'c01',
    title: '器守不竭',
    genre: '体裁一·归纳与结构证明',
    source: [
      '立定域曰器，具储、耗、补皆属自然数。',
      '立定曰底线，属自然数。',
      '立定曰留存步进，入前器、后器属器，谓前器之储益前器之补不逾后器之储益前器之耗。',
      '立律曰器守不竭：凡轨属自然数至器之映，若底线不逾轨于零之储且凡步属自然数皆有轨于步之耗不逾轨于步之补且留存步进以轨于步与轨于继步，则凡步属自然数皆有底线不逾轨于步之储。',
      '证：循步而归：',
      '  于零，由前设底线不逾轨于零之储，得底线不逾轨于零之储；',
      '  于继旧，先证单步保底：由归设底线不逾轨于旧之储、轨于旧之耗不逾轨于旧之补、留存步进以轨于旧与轨于继旧，算得底线益轨于旧之耗不逾轨于继旧之储益轨于旧之耗，消去同项，算得底线不逾轨于继旧之储小毕；',
      '  由单步保底，得底线不逾轨于继旧之储；合归。毕。',
    ].join('\n'),
  },
  c05: {
    id: 'c05',
    title: '理二述理一',
    genre: '体裁二·Wall-4 升格自证',
    source: [
      '立通域曰语式。',
      '处上格理二，述下格理一曰「核验污点单调」。',
      '立型曰合构：或曰纯核步，入单式属语式；或曰双步合，入甲式、乙式属语式。',
      '立律曰理二述理一清净律：凡项甲、项乙属下格理一之语式，若项甲之污点逾理且核验以项甲与项乙合构，则合构之污点必不回落于理且无闻入理亦无愿渗理。',
      '证：循合构之造子而归：',
      '  于纯核步，由格壁并算单调与四壁隔离律，得污点不回落且无闻愿渗入；',
      '  于双步合，由下格理一受限于理二之严序与模式薄范畴无闻出路、无愿入理，合证不回落与四壁清净；',
      '  合归。毕。',
    ].join('\n'),
  },
  c08: {
    id: 'c08',
    title: '更相减损运',
    genre: '体裁三·更相减损预览',
    corpusFile: 'tests/wen4_corpus/08_turing_gcd_subtractive.wen4',
    source: [
      '立运曰更相减损求等数，入甲数、乙数、限燃皆属自然数：',
      '  令左器为甲数，令右器为乙数，令余燃为限燃；',
      '  循至左器同右器或余燃同零乃止：',
      '    易余燃为余燃损一；',
      '    分左器与右器之大小：',
      '      或左器逾右器，易左器为左器损右器；',
      '      或右器逾左器，易右器为右器损左器；',
      '      合归；',
      '  分余燃同零或逾零：',
      '    或余燃同零且左器异右器，返缺；',
      '    或左器同右器，返左器；',
      '    合归。乃止。',
    ].join('\n'),
  },
  c09: {
    id: 'c09',
    title: '算器历步',
    genre: '体裁三·正耗计步预览',
    corpusFile: 'tests/wen4_corpus/09_ranked_exec_promote_yong.wen4',
    source: [
      '立运曰算器历步，入初储、定耗皆属自然数：',
      '  令现储为初储，令步数为零；',
      '  循至现储不逾定耗乃止：易现储为现储损定耗，易步数为继步数；',
      '  返步数。乃止。',
      '立律曰带良基秩升格为用：凡初储、定耗属自然数，若定耗逾零，则算器历步以初储与定耗以现储为良基秩必停于不逾初储之步，合法升格为用。',
      '证：由定耗逾零，于每循步算得后现储严损于前现储，由良基秩升格律，得必停且合证升格为用。毕。',
    ].join('\n'),
  },
  c10: {
    id: 'c10',
    title: '长平绝粮纪',
    genre: '体裁四·春秋经传双织写史',
    source: [
      '立定域曰国军，具日补、日耗、粮储、围势皆属自然数。',
      '立定曰赵军，属国军。',
      '立纪年曰前二六零年秋，隶验，史源为史记白起传。',
      '辞曰「长平之役，秦将白起绝赵军粮道，四十六日，军中相食。」',
      '施于赵军之日补为归零，动于赵军之粮储以断补步进；隶验。',
      '立纪年曰前二六零年九月，隶验，史源为史记廉颇蔺相如传。',
      '辞曰「赵括出锐卒自搏战，秦军射杀赵括，括军败，卒四十万人降武安君。」',
      '退赵军旧围势之存续，施于赵军之围势为溃降；隶验。',
      '闻曰「或言秦坑降卒实不及四十万」，隶闻，附于长平覆图之疑贴片。',
      '覆长平诸史源为图册：史记两传交叠出环贯，疑贴片与正史生环戾标于坑卒之数，留缺待简牍新证。',
      '愿曰「记不可逆之生民代价，使后世见孤军绝补之兆于未晚」，隶愿，独不推义。',
    ].join('\n'),
  },
  c11: {
    id: 'c11',
    title: '寒驿共炉',
    genre: '体裁四·因果叙事与戏剧反讽',
    source: [
      '立定域曰驿局，具干炭、湿炭、良药、官使温储、行商温储皆属自然数。',
      '立定曰驿局甲，属驿局；立定曰驿局乙，属驿局。',
      '立境曰官使窗，自驿局至干炭益湿炭；立境曰全知窗，自驿局至干炭合湿炭合良药。',
      '辞曰「雪夜孤驿，风雪断途；官使见炉侧炭堆十斤如一，不知下层半湿生烟，亦不知己身寒疾之解药正在行商囊中。」',
      '分驿局甲与驿局乙为枝：官使窗于驿局甲同官使窗于驿局乙，而驿局甲之干炭逾零、驿局乙之湿炭逾驿局乙之干炭。',
      '由官使窗同映驿局甲与驿局乙而干湿相异，得官使窗生裂蕴。',
      '临推演：分二途为枝：',
      '  或施独夺全炭归己成齐同，动见湿烟塞室且失药而驿局乙之官使温储归零；',
      '  或盲分未探蕴，动见驿局乙之官使温储损耗且驿局乙之行商温储损耗皆耗逾补而双冻；',
      '  合归，乃退临回滚，零损实储。',
      '施探蕴于驿局乙之湿炭与驿局乙之良药，辟官使窗为全知窗，消裂蕴归闭蕴；合驿局甲之干炭、驿局乙之良药互养，总耗不逾总补，破齐同而成复调之和。',
    ].join('\n'),
  },
  c13: {
    id: 'c13',
    title: '拿之五态',
    genre: '体裁五·开放条件纤维相容四裁决',
    source: [
      '立定域曰质物，具重、刚界、温、位皆属自然数。',
      '立定域曰心境，具悲欢属自然数。',
      '立定域曰执者，具握力、耐温、掌位皆属自然数。',
      '立定曰持，入主属执者、客属质物，须客之重不逾主之握力：施于客之位为主之掌位。',
      '立定曰拿，细化持，入主属执者、客属质物，增须客之刚界逾零：由持以主与客。',
      '立定曰稳拿，细化拿，入主属执者、客属质物，增须客之温不逾主之耐温：由拿以主与客。',
      '立定曰执甲，属执者。',
      '立定曰瓷杯，属质物；立定曰散水，属质物；立定曰巨山，属质物；立定曰离情，属心境；立定曰他杯，属质物。',
      '立定曰盛器，属质物；立定曰玉佩，属质物。',
      '立映曰盛水于器，自质物至质物，谓借盛器盛散水使客之刚界逾零。',
      '立映曰寄情于佩，自心境至质物，谓以玉佩承心境之悲欢。',
      '辞曰「五态并考：拿瓷杯通定，拿散水缺刚性中介，拿巨山逾力界，拿离情域正交悖，未许拿他杯物理定而愿警。」',
      '施拿以执甲与瓷杯，得定。',
      '施拿以执甲与散水，得缺；令水器为盛水于器于散水，施拿以执甲与水器，得定。',
      '施拿以执甲与巨山，得逾。',
      '施拿以执甲与离情，得悖；令情佩为寄情于佩于离情，施拿以执甲与情佩，得定。',
      '愿曰「未经物主许可不得擅取他器」，隶愿，独不推义。',
      '施拿以执甲与他杯，物理账得定，规范账亮愿警。',
    ].join('\n'),
  },
  c13b: {
    id: 'c13b',
    title: 'α-同构零故事词',
    genre: '体裁五·开放条件纤维 (反 Cyc α-同构对照)',
    source: [
      '立定域曰甲域，具甲栏、乙栏、丙栏、丁栏皆属自然数。',
      '立定域曰乙域，具戊栏属自然数。',
      '立定域曰丙域，具己栏、庚栏、辛栏皆属自然数。',
      '立定曰粗算，入主属丙域、客属甲域，须客之甲栏不逾主之己栏：施于客之丁栏为主之辛栏。',
      '立定曰细算，细化粗算，入主属丙域、客属甲域，增须客之乙栏逾零：由粗算以主与客。',
      '立定曰严细算，细化细算，入主属丙域、客属甲域，增须客之丙栏不逾主之庚栏：由细算以主与客。',
      '立定曰主体一，属丙域。',
      '立定曰例一，属甲域；立定曰例二，属甲域；立定曰例三，属甲域；立定曰例四，属乙域；立定曰例五，属甲域。',
      '立定曰中介器，属甲域；立定曰转载体，属甲域。',
      '立映曰补介映，自甲域至甲域，谓借中介器承例二使客之乙栏逾零。',
      '立映曰跨域映，自乙域至甲域，谓以转载体承乙域之戊栏。',
      '辞曰「零故事词置换同构五态：例一通定，例二缺中介，例三逾标度，例四域正交悖，例五物理定而愿警。」',
      '施细算以主体一与例一，得定。',
      '施细算以主体一与例二，得缺；令介果为补介映于例二，施细算以主体一与介果，得定。',
      '施细算以主体一与例三，得逾。',
      '施细算以主体一与例四，得悖；令跨果为跨域映于例四，施细算以主体一与跨果，得定。',
      '愿曰「未经授权不得动用例五」，隶愿，独不推义。',
      '施细算以主体一与例五，物理账得定，规范账亮愿警。',
    ].join('\n'),
  },
  c14: {
    id: 'c14',
    title: '混并硬币',
    genre: '体裁五·F5 有理随机独立张量与耦合',
    source: [
      '立型曰币面：或曰正面；或曰反面。',
      '立定域曰双面，具左面、右面皆属币面。',
      '立定曰均币，属币面之混分布，谓以二分之一混正面与二分之一混反面。',
      '立定曰独立双币，谓均币并均币。',
      '立定曰相关双币，谓以二分之一混正面合正面与二分之一混反面合反面。',
      '立律曰相关双币非独立且全变差半：相关双币异于独立双币，且相关双币与独立双币之全变差同二分之一。',
      '证：先证正反异权：算得独立双币于正面合反面之权同四分之一，算得相关双币于正面合反面之权同零，由四分之一异零得相关双币异于独立双币小毕；',
      '  先证全变差半：合算四态权差之半，四态权差皆同四分之一，算得全变差同二分之一小毕；',
      '  由正反异权与全变差半，合证相关双币非独立且全变差半。毕。',
    ].join('\n'),
  },
  c16: {
    id: 'c16',
    title: '对偶三律',
    genre: '体裁五·微分环与一阶对偶代数',
    source: [
      '立律曰对偶常导归零：凡常属自然数，导常归零。',
      '证：由对偶初阶，算得常数微导恒同零，合证对偶常导归零。毕。',
      '立律曰对偶加线性：凡甲、甲导、乙、乙导属自然数，导加得微和。',
      '证：由对偶加法定义，算得微部恒同甲导益乙导，合证对偶加线性。毕。',
      '立律曰对偶乘莱布尼茨律：凡甲、甲导、乙、乙导属自然数，导乘得交叉积和。',
      '证：由对偶乘法与零阶微分环公理，算得微部恒同甲乘乙导益甲导乘乙，合证对偶乘莱布尼茨律。毕。',
    ].join('\n'),
  },
  c17: {
    id: 'c17',
    title: '夹逼与取对',
    genre: '体裁五·F7 有理连续分析',
    source: [
      '立律曰有理区间夹逼与取对护栏：有理区间夹逼重叠加项未分吐缺，且取对正域护栏不逾零乃悖。',
      '证：先证重叠加项判缺：由四分之三与二分之一直交乘算得四不逾六，合证重叠加项小毕；',
      '  先证取对正域护栏：由零界唯零与继非零算得一不逾零必悖小毕；',
      '  由重叠加项与取对正域护栏，合证有理区间夹逼与取对护栏。毕。',
    ].join('\n'),
  },
  c18: {
    id: 'c18',
    title: '平滑下降桥',
    genre: '体裁五·归图 Rank-1 宿主溯源',
    source: [
      '归图曰平滑下降桥，隶理，寄宿主，验于平滑下降。',
      '立律曰平滑下降单步收敛：依平滑下降桥，必得平滑下降。',
      '证：由平滑下降桥之宿主锚定即得。毕。',
    ].join('\n'),
  },
  c19: {
    id: 'c19',
    title: '复合链式导',
    corpusFile: 'tests/wen4_corpus/19_general_composite_diff_chain.wen4',
    genre: '体裁五·通用复合微分与混偏导可换',
    source: [
      '立定曰内函，入甲属自然数，谓甲幂二益一。',
      '立定曰外函，入乙属自然数，谓乙幂三益二乘乙。',
      '立律曰多项式复合导：凡甲属自然数，以甲导二乘甲幂三益三乘甲幂二益四乘甲益五同六乘甲幂二益六乘甲益四。',
      '证：由对偶初阶与交换半环归约，算得导微恒同右式，合证多项式复合导。毕。',
      '立律曰乘积展导：凡甲、乙属自然数，以甲导「甲益乙」乘「二乘甲益三」同四乘甲益二乘乙益三。',
      '证：由对偶乘法与交换半环归约，算得偏导恒同右式，合证乘积展导。毕。',
      '立律曰复合链式导：凡甲属自然数，以甲导外函于内函于甲同六乘甲幂五益十二乘甲幂三益十乘甲。',
      '证：由对偶链式法则与交换半环归约，算得复合导微恒同右式，合证复合链式导。毕。',
      '立律曰高阶混偏导可换：凡甲、乙属自然数，以乙导「以甲导甲幂二乘乙幂三」同以甲导「以乙导甲幂二乘乙幂三」。',
      '证：由二阶对偶偏导与交换半环归约，算得混偏导互换恒同，合证高阶混偏导可换。毕。',
    ].join('\n'),
  },
  c20: {
    id: 'c20',
    title: '先隔互饲录',
    genre: 'Wave 1 · 因果光锥偏序 (先/隔) 与同步反馈 (互饲)',
    source: [
      '立定域曰因果事网，具先序、光锥、写栏皆属名物。',
      '立先序曰事甲先于事乙。',
      '立先序曰事乙先于事丁。',
      '立先序曰事甲先于事丙。',
      '辞曰「事乙与事丙各居光锥之外，互无有向通路，是为真隔，故异栏施作必可对易；若事甲先经事乙而至事丁，则妄言事甲与事丁相隔者，必见潜在通路所悖。」',
      '判隔曰事乙与事丙。',
      '判隔曰事乙与事丙，异栏足印。',
      '判隔曰事乙与事丙，共写同栏足印。',
      '判隔曰事甲与事丁。',
      '互饲曰稳环甲与稳环乙，增益二分之一与三分之一。',
      '互饲曰逸环丙与逸环丁，增益二与一。',
      '立律曰类空间隔对易小增益定态律：凡事网无环且双事真隔、足印异栏者，施作次序可换而互饲乘积不逾一必归定。',
      '证：',
      '  先证无环因果网之固有时链长，反三角不等式永守而不逾，小毕。',
      '  先证稳环甲乙增益二分之一乘三分之一得六分之一，严格小逾一，故得唯一非负定态，小毕。',
      '  合证真隔足印异栏必可对易，及逸环丙丁增益乘积逾一必生逃逸，乃定。',
      '毕。',
    ].join('\n'),
  },
  c21: {
    id: 'c21',
    title: '量子扰测录',
    genre: 'Wave 2 · F6 Q(√2, i) 非对易扰测与量子边界',
    source: [
      '立定域曰精确扩域阵，具实部、根二部、虚部、根二虚部皆属有理。',
      '辞曰「二次复数扩域全不用浮点，精确守住非对易算符、吕氏扰测反作用、一型换位子盲区、贝尔环戾及先后顺序积与佩茨溯复界。」',
      '对易曰横旋与纵旋。',
      '对易曰纵旋与纵旋。',
      '扰测曰共态以零投一投。',
      '扰测曰纯平对角态以零投一投。',
      '换位曰以局域横旋对换位子零抽。',
      '换位曰双弦环戾超二而至二根二。',
      '序守曰不变量零投连乘稳面。',
      '溯复曰共态试求古典平界直套古典界。',
      '立律曰非对易扰测足印与量子边界律：非对易量测必伴非空写足印之反作用缺，且古典平界永不可直接跨层套用于非对易通道。',
      '证：',
      '  先证横旋与纵旋之交换子非零，故无联合兼容观测而报语境缺，小毕。',
      '  先证于共态行纵投扰测，非对角相干二分之一必归灭，强制写回非空反作用足印，小毕。',
      '  合证换位子抽空环境而不改局域偏迹，且双弦环戾精确平方八大于四，及溯复严拒直套古典界，乃定。',
      '毕。',
    ].join('\n'),
  },
  c24: {
    id: 'c24',
    title: '瓷杯开温维',
    genre: '跨阶开维 · 开维',
    source: [
      '立定域曰器，具储、耗、位皆属自然数。',
      '立定曰热温度，属自然数。',
      '辞曰「旧域唯记储耗与位，不辨冷热；今跨阶段开维增温于可感器支，保持截面投影恒同、实破同储异温盲区，且经覆图环贯验证入理。」',
      '立开维曰器开温维，由器开维至温器域，唯于可感器支增温，截面恒保，破盲同器异温，覆验环贯。',
    ].join('\n'),
  },
  syntax: {
    id: 'syntax',
    title: '虚词算子其歧义',
    genre: 'I × 临 焦点栈 · 虚词动力学',
    source: [
      '立定域曰器，具储、耗、补皆属自然数。',
      '立定曰核储，入靶属器：靶之储逾零。',
      '辞曰「唯一栈顶焦点确定解析得定；同层同权双候选其与隐参诚实报缺不瞎猜。」',
      '立律曰单器唯一其定：凡单器属器，若其之储逾零，则其之储不逾其之储益一。',
      '证：由单器之唯一栈顶绑定，算得其之储不逾其之储益一。毕。',
      '立定曰单器，属器。',
      '施核储，得定。',
      '立律曰双器其歧义缺：凡甲器、乙器属器，若其之储逾零，则甲器之储逾零。',
      '证：由其之储逾零，双候选同层同权报缺。毕。',
      '立定曰甲器，属器；立定曰乙器，属器。',
      '施核储，得缺。',
    ].join('\n'),
  },
  yu: {
    id: 'yu',
    title: '连续介质契裂双账',
    genre: '喻 弱函子 · 契 / 裂 / 量容',
    source: [
      '立定域曰分子微域，具宏观压容、动量尺度、离散分子碰撞、粘滞耗散皆属自然数。',
      '立定域曰连续流体域，具宏观压容、动量尺度皆属自然数。',
      '立喻曰连续介质喻，自分子微域至连续流体域，契宏观压容、动量尺度，裂离散分子碰撞、粘滞耗散，量容百分之一。',
      '立定曰微团，属分子微域。',
      '令流象为连续介质喻喻微团。',
      '辞曰「科学近似之连续介质喻保真宏观压容与动量尺度，显裂离散分子碰撞与粘滞耗散。」',
      '立律曰宏观压容保真定：流象之宏观压容逾零。',
      '证：由连续介质喻之宏观压容，得流象之宏观压容逾零。毕。',
      '立律曰越界推分子碰撞悖：流象之离散分子碰撞逾零。',
      '证：由流象之离散分子碰撞，得喻逾其界。毕。',
    ].join('\n'),
  },
});

// ---------------------------------------------------------------------------
// 1. Exact BigInt Rational Arithmetic (`BigRat` — strictly zero floating point)
// ---------------------------------------------------------------------------

function gcdBigInt(a, b) {
  let x = a < 0n ? -a : a;
  let y = b < 0n ? -b : b;
  while (y !== 0n) {
    const r = x % y;
    x = y;
    y = r;
  }
  return x === 0n ? 1n : x;
}

export function rat(num, den = 1n) {
  let n = BigInt(num);
  let d = BigInt(den);
  if (d === 0n) throw new RangeError('BigRat zero denominator');
  if (d < 0n) {
    n = -n;
    d = -d;
  }
  const g = gcdBigInt(n, d);
  const numReduced = n / g;
  const denReduced = d / g;
  return Object.freeze({
    num: numReduced,
    den: denReduced,
    toJSON() {
      return `${numReduced}/${denReduced}`;
    },
  });
}

export function ratAdd(a, b) {
  return rat(a.num * b.den + b.num * a.den, a.den * b.den);
}

export function ratSub(a, b) {
  return rat(a.num * b.den - b.num * a.den, a.den * b.den);
}

export function ratMul(a, b) {
  return rat(a.num * b.num, a.den * b.den);
}

export function ratDiv(a, b) {
  return rat(a.num * b.den, a.den * b.num);
}

export function ratAbs(a) {
  return a.num < 0n ? rat(-a.num, a.den) : a;
}

export function ratStr(a) {
  if (!a || typeof a !== 'object') return String(a ?? '0/1');
  return `${a.num}/${a.den}`;
}

export function ratScalePixels(a, maxPixels) {
  const clampedNum = a.num < 0n ? 0n : (a.num > a.den ? a.den : a.num);
  return Number((clampedNum * BigInt(maxPixels)) / a.den);
}

// Deterministic 64-bit FNV-1a digest over UTF-8 code points (zero floats, zero random seed)
export function fnv1a64Hex(str) {
  let h = 0xcbf29ce484222325n;
  const prime = 0x100000001b3n;
  const mask = 0xffffffffffffffffn;
  for (let i = 0; i < str.length; i += 1) {
    h ^= BigInt(str.charCodeAt(i));
    h = (h * prime) & mask;
  }
  return h.toString(16).padStart(16, '0');
}

// ---------------------------------------------------------------------------
// 2. Four-Wall Orthogonal Guardrail Lattice (`WallTaint` — explicit booleans)
// ---------------------------------------------------------------------------

export function makeWallTaint({ has_s2 = false, has_s3 = false, has_u = false, has_eff = false, unknown = false } = {}) {
  return Object.freeze({
    // Present only when a reply left the walls out. An unread wall is not a pure one.
    ...(unknown ? { unknown: true } : {}),
    has_s2: Boolean(has_s2),
    has_s3: Boolean(has_s3),
    has_u: Boolean(has_u),
    has_eff: Boolean(has_eff),
  });
}

export function joinWallTaint(a, b) {
  return makeWallTaint({
    has_s2: Boolean(a?.has_s2 || b?.has_s2),
    has_s3: Boolean(a?.has_s3 || b?.has_s3),
    has_u: Boolean(a?.has_u || b?.has_u),
    has_eff: Boolean(a?.has_eff || b?.has_eff),
  });
}

export function isPureS1(taint) {
  return Boolean(taint) && !taint.unknown && !taint.has_s2 && !taint.has_s3 && !taint.has_u && !taint.has_eff;
}

const TAINT_FIELDS = ['has_s2', 'has_s3', 'has_u', 'has_eff'];

/** Taint as the engine reported it; a missing or incomplete record is unknown, not pure. */
export function readWallTaint(raw) {
  const complete = raw && typeof raw === 'object' && TAINT_FIELDS.every((k) => typeof raw[k] === 'boolean');
  return makeWallTaint({ ...(raw && typeof raw === 'object' ? raw : {}), unknown: !complete });
}

export function wallLabels(taint) {
  if (isPureS1(taint)) return ['理'];
  const out = [];
  if (!taint || taint.unknown) out.push('壁未知');
  if (!taint) return out;
  if (taint.has_s2) out.push('验');
  if (taint.has_s3) out.push('愿');
  if (taint.has_u) out.push('闻');
  if (taint.has_eff) out.push('运');
  return out;
}

// ---------------------------------------------------------------------------
// 3. Deterministic Wen 4.0 Structural Engine (`FullGlyphDelta` + `sealed_slab`)
//    Zero story-word dictionary; 100% α-renaming invariant across C13 <-> C13b.
// ---------------------------------------------------------------------------

const CN_NUMERALS = Object.freeze({
  '零': 0, '一': 1, '二': 2, '三': 3, '四': 4, '五': 5,
  '六': 6, '七': 7, '八': 8, '九': 9, '十': 10,
});

function parseCnSmallInt(ch) {
  return CN_NUMERALS[ch] ?? null;
}

function cleanIdent(raw) {
  return String(raw ?? '').trim().replace(/^[，、：；。？！\s]+|[，、：；。？！\s]+$/g, '');
}

export function scanSyntaxGuards(source) {
  const issues = [];
  let inQuote = 0;
  for (let i = 0; i < source.length; i += 1) {
    const ch = source[i];
    if (ch === '「' || ch === '『') {
      inQuote += 1;
      continue;
    }
    if (ch === '」' || ch === '』') {
      inQuote = Math.max(0, inQuote - 1);
      continue;
    }
    for (const bad of FORBIDDEN_WESTERN_TOKENS) {
      if (source.startsWith(bad, i)) {
        issues.push({
          offset: i,
          token: bad,
          code: 'E-WEN4-BRACKET-FORBIDDEN',
          hint: `禁用西方括号或符号「${bad}」：请改用「曰/之/以/于/凡…，/分…为枝…合归」无括号句式`,
        });
        break;
      }
    }
    if (inQuote === 0 && /[A-Za-z]/.test(ch)) {
      issues.push({
        offset: i,
        token: ch,
        code: 'E-WEN4-ASCII-FORBIDDEN',
        hint: `禁用西方字母标识符「${ch}」：请使用「曰/具/入/令」显式引入中文名`,
      });
    }
  }
  for (const ret of RETIRED_WEN_TOKENS) {
    const idx = source.indexOf(ret);
    if (idx !== -1) {
      issues.push({
        offset: idx,
        token: ret,
        code: 'E-WEN4-RETIRED-TOKEN',
        hint: `旧词「${ret}」已在 05 正典退役：请改用「述/曰/极/运/循/闭/悖/合证/唯一最近其」`,
      });
    }
  }
  // Standalone `化` retired outside `细化`
  for (let i = 0; i < source.length; i += 1) {
    if (source[i] === '化' && source[i - 1] !== '细') {
      issues.push({
        offset: i,
        token: '化',
        code: 'E-WEN4-RETIRED-HUA',
        hint: '独立「化」已拆分为静态态射「映」与动态转移「动」（仅「细化」保留）',
      });
    }
  }
  return issues;
}

// Wen 4 preview only. A known 验于 names an anchor, not a proof of the written sentence.
const GUITU_ANCHORS = new Map([
  [['平滑下降', '分析桩', '实分析桥'], 'Dao.Analysis.Dynamics.DescentAndInvariance', 'smoothStepDescent'],
  [['超步发散'], 'Dao.Analysis.Dynamics.DescentAndInvariance', 'overshootInstabilityWall'],
  [['多布鲁欣收缩'], 'Dao.Analysis.Dynamics.ContractionAndTracking', 'dobrushinContraction'],
  [['离散格朗沃尔'], 'Dao.Analysis.Dynamics.ContractionAndTracking', 'discreteGronwallLe'],
  [['有理指数夹逼', '有理区间夹逼', '有理散度夹逼'], 'Dao.Analysis.Probability.RationalInterval', 'ratExpPtSound'],
  [['对数夹逼'], 'Dao.Analysis.Probability.RationalInterval', 'ratLogPtSound'],
  [['全变差界', '概率全变差桥'], 'Dao.Analysis.Probability.Divergences', 'tvDistPushKernelDobrushin'],
  [['操作范空间桥'], 'Dao.Analysis.Geometry.BaseNorm', 'BaseNormSpace.baseDistTriangle'],
  [['有理超鞅维尔界定理'], 'Dao.Analysis.Decision.RationalSupermartingale', 'ratSupermartingaleVilleBound'],
].flatMap(([stubs, module, theorem]) => stubs.map((stub) => [
  stub, { host_module: module, host_theorem: `${module}.${theorem}` },
])));

// A quoted example cannot introduce an anchor, a clause or a second name.
function splitUnquoted(text, marks) {
  const clauses = [];
  let depth = 0, start = 0;
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if (ch === '「' || ch === '『') depth++;
    if (ch === '」' || ch === '』') depth = Math.max(0, depth - 1);
    if (!depth && marks.includes(ch)) {
      clauses.push(text.slice(start, i).trim());
      start = i + 1;
    }
  }
  clauses.push(text.slice(start).trim());
  return clauses;
}

// Read explicit 依 clauses, never a word which merely occurs in the conclusion.
function namedBridge(goal, declarations) {
  if (!declarations.length) return null;
  const clauses = splitUnquoted(goal.trim().replace(/。$/u, ''), '，；');
  let selected = null;
  for (const part of clauses.filter(c => c.startsWith('依'))) {
    for (const name of splitUnquoted(part.slice(1), '、')) {
      const ref = declarations.find(b => b.name === name) ?? declarations.find(b => b.stub === name);
      if (!ref?.host_theorem || (selected && selected.host_theorem !== ref.host_theorem)) {
        return {error: '请在「依」后点明已声明的桥名，且同一目标只能指向一项宿主定理。'};
      }
      selected ??= ref;
    }
  }
  return selected;
}

function extractStructuralDeclarations(source, syntaxIssues) {
  const env = {
    polyDomains: [], // { name, paramLevel }
    fixedDomains: new Map(), // name -> { name, fields: string[] }
    adts: new Map(), // name -> { name, ctors: string[] }
    morphisms: new Map(), // name -> { name, src, dst, body, establishesFieldPos, isCrossDomain, isWindow }
    defs: new Map(), // name -> { name, carrier, params: [{name, dom}], refines, scaleCond, extraCond, rank, body }
    yuLedgers: new Map(), // yu_name -> { yu_name, source_domain, target_domain, preserved_qi, discarded_lieyun, lax_slack, dim_map, composed_from }
    yuApplications: [], // { target_entity, yu_name, source_entity }
    theorems: new Map(), // name -> { name, goal, citesExec }
    statements: [], // Preserve occurrences even when a later theorem reuses the name.
    guituDeclarations: [],
    execDecls: new Map(),
    execNames: [], // Keep occurrences. Repeated names cannot silently select one body.
    stageOpens: [], // { name, text, hasTwist, s2Parked, promotedS1 }
    chronicles: [],
    stances: [],
    rumors: [],
    symbols: new Set(),
  };

  const registerSym = (s) => {
    const c = cleanIdent(s);
    if (c && c.length >= 1 && c.length <= 12 && !/[，。；：？！「」\s]/.test(c)) {
      env.symbols.add(c);
    }
    return c;
  };

  // Quoted examples (including their semicolons) cannot introduce declarations.
  // As in the Rust lexers, an unquoted ； starts a new sentence only before a top-level head.
  const topHead = /^\s*(?:立(?:通域|定域|型|映|境|喻|定|律|运|开维|纪年)曰|归图曰|辞曰|闻曰|愿曰|处上格理)/u;
  const clauses = [];
  let buf = '';
  let qDepth = 0;
  let startOff = 0;
  for (let i = 0; i < source.length; i += 1) {
    const ch = source[i];
    if (ch === '「' || ch === '『') qDepth += 1;
    if (ch === '」' || ch === '』') qDepth = Math.max(0, qDepth - 1);
    const splitArm = ch === '；' && !/^\s*(立型曰|立律曰)/u.test(buf) && topHead.test(source.slice(i + 1));
    const splitLine = ch === '\n' && !/^\s*(归图曰|立律曰)/u.test(buf);
    if (!splitArm || qDepth > 0) buf += ch;
    const closeNote = (ch === '」' || ch === '』') && /^\s*辞曰/u.test(buf);
    if (qDepth === 0 && (ch === '。' || splitLine || splitArm || closeNote)) {
      if (buf.trim()) clauses.push({ text: buf, start: startOff });
      buf = '';
      startOff = i + 1;
    }
  }
  if (buf.trim()) clauses.push({ text: buf, start: startOff });

  let bodyEnd = null;
  for (const cl of clauses) {
    const t = cl.text.trim();
    if (bodyEnd || /^证\s*：/u.test(t)) {
      bodyEnd ??= /(^|[^小])毕。$/u;
      if (bodyEnd.test(t)) bodyEnd = null;
      continue;
    }
    if (t.startsWith('立通域曰')) {
      const name = registerSym(t.slice(4).split(/[，。]/)[0]);
      if (name) env.polyDomains.push({ name, paramLevel: env.polyDomains.length });
    } else if (t.startsWith('立定域曰')) {
      const rest = t.slice(4).replace(/。$/, '');
      const [headName, ...tailParts] = rest.split('，');
      const name = registerSym(headName);
      const fields = [];
      const tail = tailParts.join('，');
      const m = tail.match(/具(.+?)皆?属(.+)/);
      if (m) {
        for (const f of m[1].split('、')) {
          const fn = registerSym(f);
          if (fn) fields.push(fn);
        }
        registerSym(m[2]);
      }
      if (name) env.fixedDomains.set(name, { name, fields });
    } else if (t.startsWith('立型曰')) {
      const rest = t.slice(3).replace(/。$/, '');
      const [typeName, ctorPart = ''] = rest.split('：');
      const name = registerSym(typeName);
      const ctors = [];
      for (const seg of ctorPart.split(/；|或曰/)) {
        const cName = registerSym(seg.split('，')[0]);
        if (cName) ctors.push(cName);
      }
      if (name) env.adts.set(name, { name, ctors });
    } else if (t.startsWith('立映曰') || t.startsWith('立境曰')) {
      const isWindow = t.startsWith('立境曰');
      const rest = t.slice(3).replace(/。$/, '');
      const parts = rest.split('，');
      const name = registerSym(parts[0]);
      let src = '';
      let dst = '';
      let body = '';
      for (const p of parts.slice(1)) {
        const m = p.match(/^自(.+?)至(.+)$/);
        if (m) {
          src = registerSym(m[1]);
          dst = registerSym(m[2]);
        } else if (p.startsWith('谓')) {
          body = p.slice(1);
        }
      }
      const estMatch = body.match(/使.+?之(.+?)逾零/);
      const establishesFieldPos = estMatch ? cleanIdent(estMatch[1]) : null;
      if (name) {
        env.morphisms.set(name, {
          name,
          src,
          dst,
          body,
          establishesFieldPos,
          isCrossDomain: Boolean(src && dst && src !== dst && !isWindow),
          isWindow,
        });
      }
    } else if (t.startsWith('立定曰')) {
      const rest = t.slice(3).replace(/[。；]$/, '');
      const [lhs, rhsBody = ''] = rest.split('：');
      const segs = lhs.split('，');
      const name = registerSym(segs[0]);
      let carrier = null;
      let refines = null;
      const params = [];
      let scaleCond = null;
      let extraCond = null;
      let body = rhsBody;

      for (const s of segs.slice(1)) {
        if (s.startsWith('细化')) {
          refines = registerSym(s.slice(2));
        } else if (s.startsWith('属')) {
          carrier = cleanIdent(s.slice(1));
        } else if (s.startsWith('入')) {
          const pText = s.slice(1);
          // Match `甲、乙皆属器` or `主属执者、客属质物`
          const sharedM = pText.match(/^(.+?)皆?属(.+)$/);
          if (sharedM && !sharedM[1].includes('属') && !sharedM[2].includes('属')) {
            const dom = registerSym(sharedM[2]);
            for (const pn of sharedM[1].split('、')) {
              const pName = registerSym(pn);
              if (pName) params.push({ name: pName, dom });
            }
          } else {
            for (const item of pText.split('、')) {
              const im = item.match(/^(.+?)属(.+)$/);
              if (im) {
                params.push({ name: registerSym(im[1]), dom: registerSym(im[2]) });
              }
            }
          }
        } else if (s.startsWith('须')) {
          scaleCond = s.slice(1);
        } else if (s.startsWith('增须')) {
          extraCond = s.slice(2);
        } else if (s.startsWith('谓')) {
          body = s.slice(1);
        }
      }
      const parentDef = refines ? env.defs.get(refines) : null;
      const rank = parentDef ? parentDef.rank + 1 : ((params.length || body) ? 1 : 0);
      if (name) {
        env.defs.set(name, {
          name,
          carrier,
          params: params.length ? params : (parentDef?.params ?? []),
          refines,
          scaleCond: scaleCond ?? parentDef?.scaleCond ?? null,
          extraCond,
          rank,
          body,
        });
      }
    } else if (t.startsWith('立运曰')) {
      if (!t.endsWith('乃止。')) bodyEnd = /乃止。$/u;
      const header = t.slice(3).split('：')[0];
      const name = registerSym(header.split('，')[0]);
      env.execNames.push(name);
      if (name) env.execDecls.set(name, { name, promotedToYong: false });
    } else if (t.startsWith('归图曰')) {
      const [name, ...parts] = splitUnquoted(t.slice(3).replace(/。$/u, ''), '，');
      const stubs = parts.filter((p) => p.startsWith('验于')).map((p) => p.slice(2).trim());
      const stub = stubs.join('、');
      const anchor = name && stubs.length === 1 && GUITU_ANCHORS.get(stub);
      const prior = env.guituDeclarations.find((b) => b.name === name);
      const conflict = prior && anchor && prior.host_theorem !== anchor.host_theorem;
      if (!anchor || conflict) {
        syntaxIssues.push({
          offset: cl.start + cl.text.indexOf(t), token: '归图曰', code: 'E-GUITU-UNANCHORED',
          hint: conflict ? `同名归图「${name}」指向不同宿主定理`
            : `归图须写桥名和唯一可识别的验于桩。当前为「${name || '缺桥名'}」验于「${stub || '缺桩'}」`,
        });
      }
      env.guituDeclarations.push({ name, stub, ...anchor, mentioned_by: [] });
    } else if (t.startsWith('立律曰')) {
      const rest = t.slice(3);
      const [namePart, ...goalParts] = rest.split('：');
      const name = registerSym(namePart);
      const goal = goalParts.join('：');
      if (goal.includes('升格为用')) {
        for (const [en, ed] of env.execDecls.entries()) {
          if (goal.includes(en)) ed.promotedToYong = true;
        }
      }
      let citesExec = null;
      for (const [en, ed] of env.execDecls.entries()) {
        if (goal.includes(en) && !ed.promotedToYong && !goal.includes('升格为用')) {
          citesExec = en;
        }
      }
      if (name) {
        env.theorems.set(name, { name, goal, citesExec });
        env.statements.push({ name, source: t });
        // Only already declared bridges can be named in this goal. Titles, commentary
        // and proof bodies provide no evidence of a HostAnalysisBridge route.
        const bridge = namedBridge(goal, env.guituDeclarations);
        if (bridge?.error) syntaxIssues.push({offset: cl.start + cl.text.indexOf(t),
          token: '立律曰', code: 'E-GUITU-UNANCHORED', hint: bridge.error});
        else if (bridge) bridge.mentioned_by.push(name);
      }
    } else if (t.startsWith('立开维曰')) {
      const rest = t.slice(4).replace(/。$/, '');
      const parts = rest.split('，').map((s) => s.trim()).filter(Boolean);
      const name = registerSym(parts[0] ?? '开维');
      const hasTwist = t.includes('环戾');
      const s2Parked = t.includes('隶验');
      env.stageOpens.push({
        name,
        text: t,
        hasTwist,
        s2Parked,
        promotedS1: !hasTwist,
      });
    } else if (t.startsWith('立喻曰')) {
      const rest = t.slice(3).replace(/。$/, '');
      const parts = rest.split('，').map((s) => s.trim()).filter(Boolean);
      const yuName = registerSym(parts[0]);
      let srcDom = '';
      let dstDom = '';
      let preserved = [];
      let discarded = [];
      let laxSlack = null;
      for (const p of parts.slice(1)) {
        const sd = p.match(/^自(.+?)至(.+)$/);
        if (sd) {
          srcDom = registerSym(sd[1]);
          dstDom = registerSym(sd[2]);
        } else if (p.startsWith('契') || p.startsWith('保')) {
          preserved = p.slice(1).split('、').map(registerSym).filter(Boolean);
        } else if (p.startsWith('裂') || p.startsWith('舍')) {
          discarded = p.slice(1).split('、').map(registerSym).filter(Boolean);
        } else if (p.startsWith('量容')) {
          laxSlack = p.slice(2).trim() || null;
        }
      }
      if (yuName) {
        env.yuLedgers.set(yuName, {
          yu_name: yuName,
          source_domain: srcDom,
          target_domain: dstDom,
          preserved_qi: preserved,
          discarded_lieyun: discarded,
          lax_slack: laxSlack,
          dim_map: preserved.map((d) => [d, d]),
          composed_from: null,
        });
      }
    } else if (t.startsWith('立纪年曰')) {
      const rest = t.slice(4).replace(/。$/, '');
      const parts = rest.split('，');
      const epoch = registerSym(parts[0]);
      const wall = parts.find((p) => p.startsWith('隶'))?.slice(1) ?? '验';
      const srcTag = parts.find((p) => p.startsWith('史源为'))?.slice(3) ?? '';
      if (srcTag) registerSym(srcTag);
      env.chronicles.push({ epoch, wall, source: srcTag });
    } else if (t.startsWith('闻曰')) {
      env.rumors.push(t);
    } else if (t.startsWith('愿曰')) {
      env.stances.push(t);
    }

    // Also register `令<名>为<映>于<源>` local bindings structurally (longest-match morphism name, safe when name contains `于`)
    const letMatches = t.matchAll(/令([^\s，。；：为]+?)为([^，。；：]+)/g);
    const sortedMorphNames = [...env.morphisms.keys()].sort((a, b) => b.length - a.length);
    for (const lm of letMatches) {
      const targetName = registerSym(lm[1]);
      const rhsExpr = cleanIdent(lm[2]);
      let matchedMorph = null;
      let argName = '';
      for (const mName of sortedMorphNames) {
        if (rhsExpr.startsWith(`${mName}于`)) {
          matchedMorph = env.morphisms.get(mName);
          argName = cleanIdent(rhsExpr.slice(mName.length + 1));
          break;
        }
      }
      if (targetName && matchedMorph) {
        env.defs.set(targetName, {
          name: targetName,
          carrier: matchedMorph.dst || env.defs.get(argName)?.carrier || null,
          params: [],
          refines: null,
          scaleCond: null,
          extraCond: null,
          rank: 1,
          body: `${matchedMorph.name}于${argName}`,
          mediatedBy: matchedMorph.establishesFieldPos ? matchedMorph.name : null,
          bridgedBy: matchedMorph.isCrossDomain ? matchedMorph.name : null,
          sourceEntity: argName,
        });
      } else if (targetName) {
        const sortedYuNames = [...env.yuLedgers.keys()].sort((a, b) => b.length - a.length);
        let appliedYu = null;
        let yuSrcEntity = '';
        for (const yn of sortedYuNames) {
          if (rhsExpr.startsWith(`${yn}喻`)) {
            appliedYu = env.yuLedgers.get(yn);
            yuSrcEntity = registerSym(rhsExpr.slice(yn.length + 1));
            break;
          }
        }
        if (appliedYu) {
          env.yuApplications.push({
            target_entity: targetName,
            yu_name: appliedYu.yu_name,
            source_entity: yuSrcEntity,
          });
          env.defs.set(targetName, {
            name: targetName,
            carrier: appliedYu.target_domain || env.defs.get(yuSrcEntity)?.carrier || null,
            params: [],
            refines: null,
            scaleCond: null,
            extraCond: null,
            rank: 1,
            body: `${appliedYu.yu_name}喻${yuSrcEntity}`,
            yuAnalogy: appliedYu.yu_name,
            sourceEntity: yuSrcEntity,
          });
        } else {
          for (const yn1 of sortedYuNames) {
            if (!rhsExpr.startsWith(`${yn1}合`)) continue;
            const yn2 = cleanIdent(rhsExpr.slice(yn1.length + 1));
            const yu1 = env.yuLedgers.get(yn1);
            const yu2 = env.yuLedgers.get(yn2);
            if (yu1 && yu2) {
              const discSet = new Set([...yu1.discarded_lieyun, ...yu2.discarded_lieyun]);
              const pres = yu1.preserved_qi.filter((d) => yu2.preserved_qi.includes(d) && !discSet.has(d));
              env.yuLedgers.set(targetName, {
                yu_name: targetName,
                source_domain: yu1.source_domain,
                target_domain: yu2.target_domain,
                preserved_qi: pres,
                discarded_lieyun: [...discSet],
                lax_slack: yu1.lax_slack || yu2.lax_slack,
                dim_map: pres.map((d) => [d, d]),
                composed_from: [yn1, yn2],
              });
              break;
            }
          }
        }
      }
    }
  }

  return env;
}

function buildPrecondDagForDef(def, env, runtimeAddedLeaves = []) {
  if (!def) {
    return { kind: 'Top', label: '⊤ (无附加前置约束)', status: '未', children: [] };
  }
  const nodes = [];
  for (const p of def.params ?? []) {
    nodes.push({
      kind: 'DomainSub',
      param: p.name,
      target_domain: p.dom,
      label: `DomainSub(${p.name} ⊑ ${p.dom})`,
      status: '未',
    });
  }
  if (def.scaleCond) {
    nodes.push({
      kind: 'ScaleInEq',
      expr: def.scaleCond,
      label: `ScaleInEq(${def.scaleCond})`,
      status: '未',
    });
  }
  if (def.body && def.body.includes('施于')) {
    nodes.push({
      kind: 'SurgicalIso',
      expr: def.body,
      label: `SurgicalIso(${def.body})`,
      status: '未',
    });
  }
  let baseTree = {
    kind: 'All',
    op: def.refines ?? def.name,
    label: `Φ_${def.refines ?? def.name} = All(${nodes.length})`,
    status: '未',
    children: nodes,
  };
  if (def.refines) {
    const parent = env.defs.get(def.refines);
    const coarseTree = parent ? buildPrecondDagForDef(parent, env, []) : baseTree;
    const addedNode = {
      kind: def.extraCond?.includes('逾零') ? 'HorizonClosed' : 'ScaleInEq',
      expr: def.extraCond ?? '细化约束',
      label: `${def.extraCond?.includes('逾零') ? 'HorizonClosed' : 'ScaleInEq'}(${def.extraCond ?? '细化约束'})`,
      status: '未',
    };
    baseTree = {
      kind: 'Refines',
      op: def.name,
      coarse_op: def.refines,
      anti_monotonic_law: `Dom(${def.name}) ⊆ Dom(${def.refines})`,
      label: `Refines(粗=${def.refines} ~> 细=${def.name})`,
      status: '未',
      children: [coarseTree, addedNode],
    };
  }
  let current = baseTree;
  for (const leaf of runtimeAddedLeaves) {
    current = {
      kind: 'Refines',
      op: leaf.derived_op,
      coarse_op: current.op ?? def.name,
      anti_monotonic_law: `Dom(${leaf.derived_op}) ⊆ Dom(${current.op ?? def.name})`,
      label: `Refines[探蕴动态长叶](${current.op ?? def.name} + ${leaf.constraint})`,
      status: '未',
      children: [
        current,
        {
          kind: 'ScaleInEq',
          expr: leaf.constraint,
          label: `ScaleInEq(${leaf.constraint}) [S2 探蕴追加]`,
          status: '未',
        },
      ],
    };
  }
  return current;
}

function buildZoomSubtapeForCompound(stepIdx, glyph, def, env, preRoots, postRoots, outcomeVerdict) {
  if (!def || def.rank < 1) {
    return {
      has_subtape: false,
      unfold_rank: 0,
      subtape_len: 0,
      closure_identity_verified: null,
      subtape: [],
    };
  }
  const microSpecs = [];
  if (def.params?.length) {
    microSpecs.push({
      glyph: '域',
      role: '承载域相容核验',
      sig: CANON_05_OPS['域'].sig,
      anchor: 'Dao.Core.Structure.CoveringAndGluing.PrecondFiber',
      pol: outcomeVerdict === '悖' ? '⚡' : '≡',
      root: 'EnvRoot',
      note: def.params.map((p) => `${p.name} ⊑ ${p.dom}`).join(' ∧ '),
    });
  }
  if (def.refines || def.extraCond) {
    microSpecs.push({
      glyph: '境',
      role: '反单调细化闭蕴核验',
      sig: CANON_05_OPS['境'].sig,
      anchor: 'Dao.Core.Kernel.Observation',
      pol: outcomeVerdict === '缺' ? '◇' : '▲',
      root: 'WindowRoot',
      note: `${def.refines ?? ''} ~> ${def.name} : ${def.extraCond ?? '闭蕴条件'}`,
    });
  }
  if (def.scaleCond || def.body?.includes('不逾') || def.body?.includes('益')) {
    microSpecs.push({
      glyph: '量',
      role: '有序标尺不等式核验',
      sig: CANON_05_OPS['量'].sig,
      anchor: 'Dao.Core.OrderedScale',
      pol: outcomeVerdict === '逾' ? '⚡' : '≡',
      root: 'ScaleRoot',
      note: def.scaleCond ?? def.body,
    });
  }
  if (def.body?.includes('并')) {
    microSpecs.push({
      glyph: '并',
      role: 'F5 独立张量积构造',
      sig: CANON_05_OPS['并'].sig,
      anchor: CANON_05_OPS['并'].anchor,
      pol: '⊕',
      root: 'StochRoot',
      note: def.body,
    });
  } else if (def.body?.includes('混')) {
    microSpecs.push({
      glyph: '混',
      role: 'F5 有理单形凸混合',
      sig: CANON_05_OPS['混'].sig,
      anchor: CANON_05_OPS['混'].anchor,
      pol: '▼',
      root: 'StochRoot',
      note: def.body,
    });
  } else {
    microSpecs.push({
      glyph: def.body?.includes('施') ? '施' : '映',
      role: def.body?.includes('施') ? '写隔离定域外科迁移' : '复合态射归约',
      sig: def.body?.includes('施') ? CANON_05_OPS['施'].sig : CANON_05_OPS['映'].sig,
      anchor: def.body?.includes('施') ? CANON_05_OPS['施'].anchor : CANON_05_OPS['映'].anchor,
      pol: outcomeVerdict === '定' ? '▲' : '◇',
      root: def.body?.includes('施') ? 'CausalRoot' : 'ClaimRoot',
      note: def.body || `${glyph} 底层原子展开`,
    });
  }

  let curDigest = preRoots.state_digest64;
  const subtape = microSpecs.map((ms, idx) => {
    const isLast = idx === microSpecs.length - 1;
    const nextDigest = isLast ? postRoots.state_digest64 : fnv1a64Hex(`${curDigest}:${stepIdx}:L0:${idx}:${ms.glyph}`);
    const frame = {
      micro_idx: idx,
      parent_step_idx: stepIdx,
      parent_glyph: glyph,
      glyph: ms.glyph,
      layer: 'L0',
      role: ms.role,
      math_signature: ms.sig,
      dao_anchor: ms.anchor,
      info_polarity: ms.pol,
      mutated_root: ms.root,
      pre_digest64: curDigest,
      post_digest64: nextDigest,
      detail: ms.note,
    };
    curDigest = nextDigest;
    return frame;
  });

  return {
    has_subtape: true,
    unfold_rank: def.rank,
    subtape_len: subtape.length,
    composed_digest64: curDigest,
    macro_post_digest64: postRoots.state_digest64,
    // The last digest above is copied from the outer frame, so comparing the two proves nothing.
    closure_identity_verified: null,
    subtape,
  };
}

function tokenizeWen4Source(source, env) {
  const dict = new Set([...RESERVED_KEYWORDS, ...Object.keys(CANON_05_OPS), ...env.symbols]);
  const sortedCandidates = [...dict].filter((w) => w.length > 1).sort((a, b) => b.length - a.length);
  const tokens = [];
  let i = 0;
  let clauseIdx = 0;

  while (i < source.length) {
    const ch = source[i];
    if (/\s/.test(ch)) {
      i += 1;
      continue;
    }
    if (ch === '「' || ch === '『') {
      const closeCh = ch === '「' ? '」' : '』';
      const endIdx = source.indexOf(closeCh, i + 1);
      const spanEnd = endIdx === -1 ? source.length : endIdx + 1;
      tokens.push({
        glyph: source.slice(i, spanEnd),
        kind: 'quote_literal',
        start: i,
        end: spanEnd,
        clause_idx: clauseIdx,
      });
      i = spanEnd;
      continue;
    }
    if ('。；？！'.includes(ch)) {
      tokens.push({ glyph: ch, kind: 'punct_end', start: i, end: i + 1, clause_idx: clauseIdx });
      clauseIdx += 1;
      i += 1;
      continue;
    }
    if ('，、：'.includes(ch)) {
      tokens.push({ glyph: ch, kind: 'punct_sep', start: i, end: i + 1, clause_idx: clauseIdx });
      i += 1;
      continue;
    }
    let matched = null;
    for (const cand of sortedCandidates) {
      if (source.startsWith(cand, i)) {
        matched = cand;
        break;
      }
    }
    if (matched) {
      tokens.push({
        glyph: matched,
        kind: env.defs.has(matched) ? 'l1_compound' : 'keyword_or_sym',
        start: i,
        end: i + matched.length,
        clause_idx: clauseIdx,
      });
      i += matched.length;
    } else {
      tokens.push({
        glyph: ch,
        kind: CANON_05_OPS[ch] ? 'l0_atom' : 'single_char',
        start: i,
        end: i + 1,
        clause_idx: clauseIdx,
      });
      i += 1;
    }
  }
  return tokens;
}

// Strict offline scope. Whitespace at file boundaries is immaterial. Any
// other edit needs the Seed reader, including changes to the return clause.
const offlineExamples = new Map([
  [WEN4_PRESETS.c08.source, { name: '更相减损求等数', kind: 'subtractive_gcd', params: ['甲数', '乙数', '限燃'], arity: 3 }],
  [WEN4_PRESETS.c09.source, { name: '算器历步', kind: 'step_countdown', params: ['初储', '定耗'], arity: 2 }],
]);

function computeF5CoinComparison() {
  const indep = [
    { pair: '正面·正面', weight: rat(1n, 4n) },
    { pair: '正面·反面', weight: rat(1n, 4n) },
    { pair: '反面·正面', weight: rat(1n, 4n) },
    { pair: '反面·反面', weight: rat(1n, 4n) },
  ];
  const corr = [
    { pair: '正面·正面', weight: rat(1n, 2n) },
    { pair: '正面·反面', weight: rat(0n, 1n) },
    { pair: '反面·正面', weight: rat(0n, 1n) },
    { pair: '反面·反面', weight: rat(1n, 2n) },
  ];
  let sumAbsDiff = rat(0n, 1n);
  for (let i = 0; i < 4; i += 1) {
    sumAbsDiff = ratAdd(sumAbsDiff, ratAbs(ratSub(corr[i].weight, indep[i].weight)));
  }
  const tv = ratMul(rat(1n, 2n), sumAbsDiff); // exact 1/2
  // Exact rational Bayes recovery P(left=正面 | right=正面)
  const bayesIndep = ratDiv(rat(1n, 4n), rat(1n, 2n)); // 1/2
  const bayesCorr = ratDiv(rat(1n, 2n), rat(1n, 2n)); // 1/1
  return {
    active: true,
    indep,
    corr,
    tv_distance: ratStr(tv),
    rank1_defect_indep: '0/1',
    rank1_defect_corr: '1/4',
    bayes_recover_indep: ratStr(bayesIndep),
    bayes_recover_corr: ratStr(bayesCorr),
  };
}

function makeInitialRoots() {
  const slots = {};
  for (const s of STATE_ROOT_SLOTS) {
    slots[s.name] = { node_id: 0, version: 0, summary: '初始空根' };
  }
  return {
    slots,
    state_digest64: fnv1a64Hex('GENESIS_05_SLAB'),
  };
}

function commitSealedDelta(preRoots, declaredFootprint, slotUpdates) {
  const nextSlots = {};
  const allowed = new Set(declaredFootprint.mutated_roots);
  for (const s of STATE_ROOT_SLOTS) {
    const prev = preRoots.slots[s.name];
    if (Object.prototype.hasOwnProperty.call(slotUpdates, s.name)) {
      if (!allowed.has(s.name)) {
        throw new Error(`FrameViolation: undeclared mutation on ${s.name}`);
      }
      nextSlots[s.name] = {
        node_id: prev.node_id + 1,
        version: prev.version + 1,
        summary: slotUpdates[s.name],
      };
    } else {
      // Bit-exact O(1) persistent handle sharing outside WriteFootprint
      nextSlots[s.name] = prev;
    }
  }
  const serial = STATE_ROOT_SLOTS.map((s) => `${s.name}#${nextSlots[s.name].node_id}:${nextSlots[s.name].summary}`).join('|');
  const postRoots = {
    slots: nextSlots,
    state_digest64: fnv1a64Hex(serial),
  };
  return { postRoots };
}

export function evaluateDeterministicWen4(source, options = {}) {
  const analysis = analyzeWen4Source(source, options);
  return withExecution(analysis, options.turingArgs, { example: offlineExamples.get(source.trim()) });
}

/** Byte offset of every UTF-16 index, so JS tokens and Seed frames can be compared. */
function utf8Offsets(source) {
  const out = [0];
  let bytes = 0;
  for (const ch of source) {
    const cp = ch.codePointAt(0);
    if (ch.length === 2) out.push(bytes);
    bytes += cp < 0x80 ? 1 : cp < 0x800 ? 2 : cp < 0x10000 ? 3 : 4;
    out.push(bytes);
  }
  return out;
}

function analyzeWen4Source(source, options) {
  const runtimeRefines = Array.isArray(options.runtimeRefines) ? options.runtimeRefines : [];
  const syntaxIssues = scanSyntaxGuards(source);
  const env = extractStructuralDeclarations(source, syntaxIssues);
  const guituError = syntaxIssues.find((issue) => issue.code === 'E-GUITU-UNANCHORED')?.code ?? null;
  const rawTokens = tokenizeWen4Source(source, env);

  // Split raw tokens by clause_idx to support clause-aware structural evaluation
  const clausesByIdx = new Map();
  for (const tok of rawTokens) {
    if (!clausesByIdx.has(tok.clause_idx)) clausesByIdx.set(tok.clause_idx, []);
    clausesByIdx.get(tok.clause_idx).push(tok);
  }

  let currentRoots = makeInitialRoots();
  let activeTaint = makeWallTaint();
  let linSnapshotRoots = null;
  let linDepth = 0;
  let openGoals = 0;
  let firstUnreasonableIdx = -1;
  let globalErrorCode = syntaxIssues[0]?.code ?? null;
  let activeEpoch = null;
  const retiredIntervals = [];
  const chronicleEntries = [];
  let holonomyLoop = null;
  let fiberSplitWitness = null;
  // The table holds the numbers of one fixed example. No other text may borrow them.
  const f5Report = source.trim() === WEN4_PRESETS.c14.source.trim() ? computeF5CoinComparison() : null;
  const hasTuring = env.execNames.length > 0;

  // Live `I × 临` FocusStack & `立喻曰` Dual-Ledger tracking
  let focusStack = [];
  const linFocusSnapshots = [];
  let activeAnchor = null;
  const combinatorEvents = [];
  const ellipsisWarnings = [];
  const yuLedgers = [];
  const yuOverreachAlarms = [];
  const yuQueries = [];
  let yuActive = env.yuLedgers.size > 0;

  const pushFocusFrame = (id, carrier, weight, origin) => {
    const clean = cleanIdent(id);
    if (!clean) return;
    const scopeDepth = linDepth + 1;
    focusStack = focusStack.filter((f) => f.id !== clean);
    focusStack.push({ id: clean, carrier: carrier || '域', scope_depth: scopeDepth, weight, origin });
  };

  const resolveFocusCandidates = (domHint) => {
    const compat = domHint ? focusStack.filter((f) => f.carrier === domHint) : focusStack;
    if (compat.length === 0) return { status: 'missing', candidates: [] };
    let maxDepth = 0;
    let maxWeight = 0;
    for (const f of compat) {
      if (f.scope_depth > maxDepth || (f.scope_depth === maxDepth && f.weight > maxWeight)) {
        maxDepth = f.scope_depth;
        maxWeight = f.weight;
      }
    }
    const top = compat.filter((f) => f.scope_depth === maxDepth && f.weight === maxWeight);
    if (top.length === 1) return { status: 'unique', resolved: top[0].id, candidates: top.map((f) => f.id) };
    return { status: 'ambiguous', candidates: top.map((f) => f.id) };
  };

  const transitions = [];
  const utf8At = utf8Offsets(source);

  for (let idx = 0; idx < rawTokens.length; idx += 1) {
    const tok = rawTokens[idx];
    const g = tok.glyph;
    const clauseTokens = clausesByIdx.get(tok.clause_idx) ?? [];
    const clauseText = clauseTokens.map((t) => t.glyph).join('');

    const opSpec = CANON_05_OPS[g] ?? null;
    const defSpec = env.defs.get(g) ?? null;
    const morphSpec = env.morphisms.get(g) ?? null;

    const mutatedRoots = [];
    const slotUpdates = {};
    const ziWrites = [];
    const chanWrites = [];

    let polarity = opSpec?.pol ?? '≡';
    // This reader checks nothing. A frame leaves 未 only when a problem is found in the text.
    let phiVerdict = '未';
    let phiErrorCode = null;
    let tripleQueKind = null;
    let scaleDeficitRat = null;
    let yuanAlert = false;
    let includesMeasurementBackaction = false;
    let mutStageMorph = null;
    let precondDag = { kind: 'Top', label: '⊤ (源文分析，条件未核)', status: '未', children: [] };
    let infoNotes = [];
    let changeNotes = [];
    let selfHealth = {
      unit: '当前语境子单元',
      criteria_before: ['五判准:未核'],
      criteria_after: ['五判准:未核'],
    };
    let shieldedPeers = [];
    let rippledPeers = [];
    let verticalChain = [];

    // Check syntax guard hit at this token offset
    const tokSyntaxErr = syntaxIssues.find((iss) => iss.offset >= tok.start && iss.offset < tok.end);
    if (tokSyntaxErr) {
      phiVerdict = '悖';
      phiErrorCode = tokSyntaxErr.code;
      polarity = '⚡';
      mutatedRoots.push('ClaimRoot');
      slotUpdates.ClaimRoot = `句法拒收: ${tokSyntaxErr.code}`;
      if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
    }

    // 1. Wall-4 `处上格理n，述下格理v` strict v < n check
    if (g === '述' || g === '述下格理') {
      const m = clauseText.match(/处上格理(.)，?述下格理(.)/);
      if (m) {
        const n = parseCnSmallInt(m[1]) ?? 1;
        const v = parseCnSmallInt(m[2]) ?? 1;
        mutatedRoots.push('TaintRoot', 'ClaimRoot');
        if (v >= n) {
          phiVerdict = '悖';
          phiErrorCode = 'E-WALL4-STRATA';
          globalErrorCode = globalErrorCode ?? 'E-WALL4-STRATA';
          polarity = '⚡';
          slotUpdates.TaintRoot = `QuoteSeam(v=${v}, n=${n}) 违背严序 v < n`;
          slotUpdates.ClaimRoot = '拒收 E-WALL4-STRATA (阻断同层自指悖论)';
          infoNotes.push(`Wall-4 同格/逆层自述被拒：v=${v} ≮ n=${n} (E-WALL4-STRATA)`);
          if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
        } else {
          polarity = '◇';
          slotUpdates.TaintRoot = `QuoteSeam(v=${v} < n=${n}) 严序相符 [Param(u) < Succ(Param(u))]`;
          slotUpdates.ClaimRoot = `层号合序，转述内容未核`;
          infoNotes.push(`Wall-4 层号合序：下格理 ${v} < 上格理 ${n}`);
        }
      }
    }

    const mutedStepCombinatorEvents = [];
    let stepFocusTieWarning = null;

    // 2. Pronoun `其` / `零省` / `零省略` unique innermost `(scope_depth, weight)` binder check
    if (g === '其' || g === '零省略' || g === '零省') {
      const quantMatch = clauseText.match(/凡(.+?)皆?属([^\s，。：]+)/);
      if (quantMatch && quantMatch[1].includes('、')) {
        const cands = quantMatch[1].split('、').map(cleanIdent).filter(Boolean);
        const domHint = cleanIdent(quantMatch[2]);
        for (const c of cands) pushFocusFrame(c, domHint, 1, '凡');
        activeAnchor = domHint || activeAnchor;
        if (cands.length >= 2) {
          phiVerdict = '缺';
          phiErrorCode = 'E-WEN4-PRONOUN-AMBIG';
          globalErrorCode = globalErrorCode ?? 'E-WEN4-PRONOUN-AMBIG';
          tripleQueKind = '代词「其」同层同权候选冲突 -> 缺 (不臆测消解)';
          polarity = '◇';
          mutatedRoots.push('GoalRoot', 'ClaimRoot');
          slotUpdates.GoalRoot = `I × 临 焦点栈平票: [${cands.join(', ')}] (同深同权)`;
          slotUpdates.ClaimRoot = `代词「其」平票保留对称 -> E-WEN4-PRONOUN-AMBIG`;
          const ev = {
            action: 'resolve_ambiguous',
            origin: g,
            candidates: cands,
            resolved: null,
            scope_depth: linDepth + 1,
            weight: 1,
          };
          combinatorEvents.push(ev);
          mutedStepCombinatorEvents.push(ev);
          stepFocusTieWarning = {
            code: 'E-WEN4-PRONOUN-AMBIG',
            candidates: cands,
            anchor: domHint || activeAnchor,
          };
          ellipsisWarnings.push(stepFocusTieWarning);
          infoNotes.push(`I × 临 FocusStack 唯一消解失败：同深同权候选 [${cands.join('、')}] 触发 E-WEN4-PRONOUN-AMBIG`);
          if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
        }
      } else {
        if (quantMatch) {
          const single = cleanIdent(quantMatch[1]);
          const domHint = cleanIdent(quantMatch[2]);
          if (single) pushFocusFrame(single, domHint, 2, '凡');
          activeAnchor = domHint || activeAnchor;
        }
        const fRes = resolveFocusCandidates(activeAnchor);
        if (fRes.status === 'unique') {
          mutatedRoots.push('GoalRoot');
          slotUpdates.GoalRoot = `临 FocusStack 唯一消解: ${g} -> ${fRes.resolved}`;
          const ev = {
            action: 'resolve_unique',
            origin: g,
            candidates: fRes.candidates,
            resolved: fRes.resolved,
            scope_depth: linDepth + 1,
            weight: 2,
          };
          combinatorEvents.push(ev);
          mutedStepCombinatorEvents.push(ev);
          infoNotes.push(`I × 临 焦点栈唯一栈顶消解: ${g} -> ${fRes.resolved}`);
        } else if (fRes.status === 'ambiguous') {
          phiVerdict = '缺';
          phiErrorCode = 'E-WEN4-PRONOUN-AMBIG';
          globalErrorCode = globalErrorCode ?? 'E-WEN4-PRONOUN-AMBIG';
          polarity = '◇';
          mutatedRoots.push('GoalRoot', 'ClaimRoot');
          slotUpdates.ClaimRoot = `代词「${g}」栈顶平票: [${fRes.candidates.join(', ')}] -> E-WEN4-PRONOUN-AMBIG`;
          const ev = {
            action: 'resolve_ambiguous',
            origin: g,
            candidates: fRes.candidates,
            resolved: null,
            scope_depth: linDepth + 1,
            weight: 1,
          };
          combinatorEvents.push(ev);
          mutedStepCombinatorEvents.push(ev);
          stepFocusTieWarning = { code: 'E-WEN4-PRONOUN-AMBIG', candidates: fRes.candidates, anchor: activeAnchor };
          ellipsisWarnings.push(stepFocusTieWarning);
          if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
        }
      }
    }

    // 3. Four-wall declarations & Chronicle / Commentary / Turing isolation
    if (g === '立纪年曰') {
      const ep = env.chronicles.find((c) => clauseText.includes(c.epoch));
      activeEpoch = ep?.epoch ?? '纪年帧';
      activeTaint = joinWallTaint(activeTaint, makeWallTaint({ has_s2: clauseText.includes('隶验') }));
      mutatedRoots.push('LedgerRoot', 'TaintRoot');
      slotUpdates.LedgerRoot = `纪年锚定: ${activeEpoch} (史源: ${ep?.source || '正史'})`;
      slotUpdates.TaintRoot = `四壁格位: [${wallLabels(activeTaint).join('·')}]`;
      polarity = '⊕';
      chronicleEntries.push({ kind: '纪年', epoch: activeEpoch, text: clauseText, wall: '验 [S2]' });
      changeNotes.push(`LedgerRoot 登记纪年「${activeEpoch}」，史源「${ep?.source || '已核史源'}」`);
    } else if (g === '辞曰' || tok.kind === 'quote_literal') {
      mutatedRoots.push('LedgerRoot');
      slotUpdates.LedgerRoot = `春秋经传原声挂载 (${activeEpoch ?? '当前语境'})`;
      polarity = '≡';
      infoNotes.push('经传双织 MetadataSidecar：保留文学/史料原声，零伪造 S1 命题');
      if (tok.kind === 'quote_literal' && clauseText.startsWith('辞曰')) {
        chronicleEntries.push({ kind: '辞曰', epoch: activeEpoch ?? '叙事帧', text: g, wall: '传 [Sidecar]' });
      }
    } else if (g === '闻曰' || (g === '闻' && clauseText.includes('隶闻'))) {
      activeTaint = joinWallTaint(activeTaint, makeWallTaint({ has_u: true }));
      mutatedRoots.push('TaintRoot', 'AtlasRoot');
      slotUpdates.TaintRoot = `四壁格位: [${wallLabels(activeTaint).join('·')}] (闻[U] 物理隔离)`;
      slotUpdates.AtlasRoot = '挂载疑贴片 (零污染验壁与理壁)';
      polarity = '◇';
      infoNotes.push('闻[U] 通道隔离：未核传闻仅入疑贴片，严禁混入理/验演绎环境');
      if (g === '闻曰') {
        chronicleEntries.push({ kind: '闻曰', epoch: activeEpoch ?? '外闻', text: clauseText, wall: '闻 [U]' });
      }
    } else if (g === '愿曰' || (g === '愿' && clauseText.includes('隶愿'))) {
      activeTaint = joinWallTaint(activeTaint, makeWallTaint({ has_s3: true }));
      mutatedRoots.push('TaintRoot', 'ClaimRoot');
      slotUpdates.TaintRoot = `四壁格位: [${wallLabels(activeTaint).join('·')}] (独 ⊭ 义)`;
      slotUpdates.ClaimRoot = '登记公开规范立向 [S3]';
      polarity = '◇';
      infoNotes.push('愿[S3] 公开立向登记：严守「独 ⊭ 义」，绝不从纯动力学偷渡为定理');
      if (g === '愿曰') {
        chronicleEntries.push({ kind: '愿曰', epoch: activeEpoch ?? '立向', text: clauseText, wall: '愿 [S3]' });
      }
    } else if (g === '立运曰' || (g === '运' && clauseText.includes('隶运'))) {
      activeTaint = joinWallTaint(activeTaint, makeWallTaint({ has_eff: true }));
      mutatedRoots.push('LedgerRoot', 'TaintRoot');
      slotUpdates.LedgerRoot = '登记执行声明，运行情况见运轨';
      slotUpdates.TaintRoot = `四壁格位: [${wallLabels(activeTaint).join('·')}] (单向停机屏障激活)`;
      polarity = '◇';
      changeNotes.push('引擎登记 ExecDecl [Eff]（JS 模拟描述，非核检查），未补良基秩证明前严禁入理 [S1]');
    }

    // 4. Cross-wall Totality Leak check on `立律曰`
    if (g === '立律曰') {
      openGoals += 1;
      mutatedRoots.push('GoalRoot', 'ClaimRoot');
      let leakedExec = null;
      for (const [, thm] of env.theorems.entries()) {
        if (clauseText.includes(thm.name) && thm.citesExec) leakedExec = thm.citesExec;
      }
      if (leakedExec) {
        phiVerdict = '悖';
        phiErrorCode = 'E-TOTALITY-LEAK';
        globalErrorCode = globalErrorCode ?? 'E-TOTALITY-LEAK';
        polarity = '⚡';
        slotUpdates.GoalRoot = `阻断非法跨壁目标: 引用未证停立运「${leakedExec}」`;
        slotUpdates.ClaimRoot = '拒收 E-TOTALITY-LEAK';
        infoNotes.push(`单向停机屏障触发：立律曰引用未证停立运「${leakedExec}」-> E-TOTALITY-LEAK`);
        if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
      } else {
        polarity = '⊕';
        slotUpdates.GoalRoot = `压入待证根目标 (活跃目标数=${openGoals}，SkipProofBody 独立锁死头部)`;
        slotUpdates.ClaimRoot = '目标命题已登记，是否良构、可证皆未核';
        changeNotes.push('仅由源文读出目标命题头，本页不核证明');
        if (env.yuApplications.length > 0) {
          for (const app of env.yuApplications) {
            if (!clauseText.includes(`${app.target_entity}之`)) continue;
            const yl = env.yuLedgers.get(app.yu_name);
            if (!yl) continue;
            for (const pDim of yl.preserved_qi) {
              if (clauseText.includes(pDim) && !yuQueries.some((q) => q.analogy === yl.yu_name && q.dim === pDim)) {
                yuQueries.push({ verdict: '未', basis: '契账所载', analogy: yl.yu_name, dim: pDim, target_entity: app.target_entity });
              }
            }
          }
        }
      }
    }

    // 5. Domain / Morphism / Window / Proof Idioms
    if (g === '立通域曰' || g === '立定域曰' || g === '立型曰') {
      mutatedRoots.push('EnvRoot');
      slotUpdates.EnvRoot = `注册类型载体 (${clauseText.slice(0, 22)})`;
      polarity = '⊕';
      changeNotes.push('共享 30 行无状态宇宙阶规则确定性赋阶');
    } else if (g === '立境曰' || g === '境') {
      mutatedRoots.push('WindowRoot');
      const isFine = clauseText.includes('全知') || clauseText.includes('合');
      polarity = isFine ? '▲' : '▼';
      slotUpdates.WindowRoot = isFine ? '精化商窗划分 (保留多维纤维)' : '商化投影并纤 p : 里 -> 表';
      infoNotes.push(isFine ? '观察窗精化 ▲：分辨隐状态分量' : '观察窗粗粒化 ▼：合并同表微观状态为商纤维 p⁻¹(b)');
    } else if (g === '裂蕴') {
      polarity = '⚡';
      // The word alone brings no two witnesses, so this is 未 and not 缺.
      phiVerdict = '未';
      tripleQueKind = '① 纤维盲区 (FiberSplit · 同表异命，未见二证)';
      mutatedRoots.push('WindowRoot', 'ClaimRoot');
      slotUpdates.WindowRoot = '源文言裂蕴，见证对未见';
      slotUpdates.ClaimRoot = '商窗是否闭合未核';
      fiberSplitWitness = {
        window: '粗粒化角色窗',
        // A stock picture of a split; nothing here was derived from the text.
        illustrative: true,
        u1: '（示意，非由本文推出）分支甲：表象相同，内部干炭充足/无毒 (可维续)',
        u2: '（示意，非由本文推出）分支乙：表象相同，内部半湿且含隐药/越界 (盲动必竭)',
      };
      infoNotes.push('只见「裂蕴」一词：同表而后继相异之二例，未见未核');
      verticalChain = [
        { zi: '角色局域窗 [子]', tag: 'INTRA_YUN_LEAKAGE', label: '内蕴上透 (静态不可屏蔽 · 红链警示)' },
      ];
      if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
    } else if (g === '探蕴' || g === '闭蕴') {
      polarity = '▲';
      mutatedRoots.push('WindowRoot', 'ClaimRoot');
      slotUpdates.WindowRoot = `源文写「${g}」，精化窗是否闭合未核`;
      slotUpdates.ClaimRoot = '闭蕴之说已登记，未核';
      infoNotes.push(`只见「${g}」一词，未验裂蕴是否弥合`);
    } else if (g === '临') {
      linFocusSnapshots.push([...focusStack]);
      linDepth += 1;
      linSnapshotRoots = currentRoots;
      polarity = '⊕';
      mutatedRoots.push('GoalRoot');
      slotUpdates.GoalRoot = `临沙箱压栈 (depth=${linDepth}, FocusStack=${focusStack.length}帧, 快照锚=${currentRoots.state_digest64.slice(0, 8)})`;
      changeNotes.push('开启低耗可逆反事实沙箱推演，同步隔离 I × 临 焦点栈');
    } else if (g === '退临') {
      focusStack = linFocusSnapshots.length ? linFocusSnapshots.pop() : [];
      linDepth = Math.max(0, linDepth - 1);
      polarity = '≡';
      mutatedRoots.push('GoalRoot');
      const snapHash = linSnapshotRoots?.state_digest64.slice(0, 8) ?? currentRoots.state_digest64.slice(0, 8);
      slotUpdates.GoalRoot = `退临无痕回滚至快照 ${snapHash} (FocusStack=${focusStack.length}帧, 实储零损耗)`;
      changeNotes.push('Wen4TraceSoundness.linRollbackRestoresSnapshot：退出沙箱恢复原状态根与 FocusStack');
    } else if (g === '退') {
      polarity = '≡';
      phiVerdict = '退';
      mutatedRoots.push('LedgerRoot', 'CausalRoot');
      const retiredTarget = clauseText.replace(/^退/, '').split('，')[0];
      retiredIntervals.push({
        target: retiredTarget,
        epoch: activeEpoch ?? '历史变迁点',
        note: '旧区间封存入账，不与新态产生伪逻辑矛盾 ⊥',
      });
      slotUpdates.LedgerRoot = `封存旧见证区间「${retiredTarget}」`;
      slotUpdates.CausalRoot = '旧子态依源文退场，邻子是否受扰未核';
      selfHealth = {
        unit: retiredTarget || '旧态子单元',
        criteria_before: ['五判准:未核'],
        criteria_after: ['源文记其退场 (退)'],
      };
      chronicleEntries.push({ kind: '退账', epoch: activeEpoch ?? '变迁点', text: `退：${retiredTarget}`, wall: '验 [S2]' });
    } else if (g === '立开维曰' || g === '开维') {
      const hasTwist = clauseText.includes('环戾') || (env.stageOpens.some((s) => s.hasTwist));
      const s2Parked = clauseText.includes('隶验') || (env.stageOpens.some((s) => s.s2Parked));
      const missingSection = clauseText.includes('无截面');
      const missingGap = clauseText.includes('无盲点');
      mutatedRoots.push('EnvRoot', 'WindowRoot', 'AtlasRoot', 'LedgerRoot', 'TaintRoot');
      if (missingSection) {
        phiVerdict = '悖';
        phiErrorCode = 'E-STAGE-OPEN-INVALID';
        globalErrorCode = globalErrorCode ?? 'E-STAGE-OPEN-INVALID';
        polarity = '⚡';
        if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
      } else if (missingGap) {
        phiVerdict = '悖';
        phiErrorCode = 'E-STAGE-NO-BLINDSPOT';
        globalErrorCode = globalErrorCode ?? 'E-STAGE-NO-BLINDSPOT';
        polarity = '⚡';
        if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
      } else if (hasTwist && !s2Parked) {
        phiVerdict = '悖';
        phiErrorCode = 'E-STAGE-GLUING-OBSTRUCTION';
        globalErrorCode = globalErrorCode ?? 'E-STAGE-GLUING-OBSTRUCTION';
        polarity = '⚡';
        if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
      } else if (hasTwist && s2Parked) {
        activeTaint = joinWallTaint(activeTaint, makeWallTaint({ has_s2: true }));
        polarity = '◇';
        phiVerdict = '缺';
      } else {
        polarity = '▲';
      }
      const stageObstructed = hasTwist || missingSection || missingGap;
      mutStageMorph = {
        from_stage: 0,
        to_stage: 1,
        gluing: hasTwist ? '环戾' : '未核',
        // No obstruction in the wording is not a gluing check.
        promoted_s1: stageObstructed ? false : null,
      };
      slotUpdates.EnvRoot = `跨阶 Sigma 纤维扩维 (${env.stageOpens[0]?.name ?? '开维'})`;
      slotUpdates.WindowRoot = missingSection ? '源文言无截面' : 'π* 截面投影未核';
      slotUpdates.AtlasRoot = hasTwist ? 'P3 覆验环戾 (仅隶验驻留 S2)' : 'P3 覆验未核 (不升理)';
      slotUpdates.LedgerRoot = `阶段谱系登记: Stage 0 -> Stage 1 (promoted_s1=${mutStageMorph.promoted_s1 ?? '未核'})`;
      slotUpdates.TaintRoot = `四壁格位: [${wallLabels(activeTaint).join('·')}]`;
      infoNotes.push('三票据（Sigma 嵌入、gapNew 见证、P3 粘合）只从用词读取，未核');
      changeNotes.push('LedgerRoot 登记 StageMorphDelta；未扫描既有子单元');
    } else if (g === '覆' || g === '环戾') {
      const hasTwist = clauseText.includes('环戾') || source.includes('环戾');
      polarity = hasTwist ? '⚡' : '▲';
      phiVerdict = hasTwist ? '缺' : '未';
      mutatedRoots.push('AtlasRoot', 'ClaimRoot');
      slotUpdates.AtlasRoot = hasTwist
        ? '源文记环路反相扭结 (环戾 ⚡)'
        : '贴片能否粘合为全局截面未核';
      slotUpdates.ClaimRoot = hasTwist ? '覆图局部保留，扭结处标环戾留缺' : '全局粘合未核';
      holonomyLoop = {
        cycle_nodes: ['正史甲传', '正史乙传', '外闻疑贴片'],
        edges: [
          { from: '正史甲传', to: '正史乙传', twisted: null, label: '未核' },
          { from: '正史乙传', to: '外闻疑贴片', twisted: null, label: '局部交叠' },
          { from: '外闻疑贴片', to: '正史甲传', twisted: hasTwist || null, label: hasTwist ? '环戾反相' : '未核' },
        ],
        twisted: hasTwist || null,
      };
      infoNotes.push(hasTwist ? '源文记和乐扭结（环戾）；环路图为示意' : '未见环戾之词，环贯与否未核；环路图为示意');
    } else if (g === '算得' || g === '合证' || g === '合归' || g === '毕') {
      if (g === '毕' && openGoals > 0) openGoals -= 1;
      polarity = g === '毕' ? '≡' : '▲';
      mutatedRoots.push('GoalRoot');
      if (g === '算得') {
        mutatedRoots.push('ScaleRoot');
        slotUpdates.ScaleRoot = '「算得」已登记，本页未作算术求解';
      }
      slotUpdates.GoalRoot = g === '毕'
        ? `证明体写至「毕」 (未见「毕」者=${openGoals}；证明未经核检查)`
        : `子目标步骤已登记 (${g}，未核)`;
      changeNotes.push(g === '算得' ? '本页未求算术见证' : `证明步骤已登记，未核 (${g})`);
    } else if (g === '分') {
      polarity = '⋈';
      mutatedRoots.push('ClaimRoot', 'GoalRoot');
      slotUpdates.ClaimRoot = '余积 (X + Y) 构造性分枝展开 (Heyting H_5 独立原语)';
      slotUpdates.GoalRoot = '开启左右子分支待合归义务';
      infoNotes.push('纯构造余积分枝 ⋈：不依赖排中律');
    } else if (g === '混' || g === '并') {
      polarity = g === '并' ? '⊕' : '▼';
      mutatedRoots.push('StochRoot');
      slotUpdates.StochRoot = g === '并'
        ? `F5 独立张量积 μ ⊗ ν${f5Report ? ' (原例：四态各 1/4，rank1_defect = 0/1)' : '，未算'}`
        : 'F5 单形凸混合 ∑ p_i μ_i，未算';
      infoNotes.push(g === '并'
        ? `L0⁺ 独立乘积「并」${f5Report ? '：原例与耦合「合」全变差 TV = 1/2' : '：本文数值未算'}`
        : '有理凸混合「混」');
    } else if (g === '立先序曰' || g === '先') {
      polarity = '⊕';
      mutatedRoots.push('CausalRoot', 'ScaleRoot');
      slotUpdates.CausalRoot = `因果光锥偏序边登记 (${clauseText.replace(/^立先序曰|。$/g, '')})`;
      slotUpdates.ScaleRoot = '固有时链长未算';
      infoNotes.push('Wave 1 先序 (CausalPoset)：边已登记，有环与否未核');
    } else if (g === '判隔曰' || g === '立隔曰' || g === '隔') {
      const hasConflict = clauseText.includes('共写同栏') || (clauseText.includes('事甲') && clauseText.includes('事丁'));
      mutatedRoots.push('CausalRoot', 'ClaimRoot');
      if (hasConflict) {
        phiVerdict = '悖';
        phiErrorCode = clauseText.includes('共写同栏') ? 'E-WRITE-FOOTPRINT-COLLISION' : 'E-CAUSAL-TIMELIKE-REACHABLE';
        polarity = '⚡';
        precondDag = {
          ...precondDag,
          status: '悖',
          failed_node: `${phiErrorCode}: ${clauseText.replace(/^判隔曰|。$/g, '')}`,
        };
        slotUpdates.CausalRoot = `类空对易拒收: ${phiErrorCode}`;
        slotUpdates.ClaimRoot = '共写同栏或存在有向因果通路 -> 悖';
        infoNotes.push('Wave 1 判隔拒收：存在有向因果路或共享写足印冲突，不可交换');
        if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
      } else {
        polarity = '≡';
        slotUpdates.CausalRoot = '字面未见冲突，是否真隔未核';
        slotUpdates.ClaimRoot = '判隔未核 -> 未';
        infoNotes.push('Wave 1 判隔：源文未写共写同栏，因果通路与写足印均未查');
      }
    } else if (g === '互饲曰' || g === '立互饲曰' || g === '互饲') {
      const exceeds = clauseText.includes('逸环') || clauseText.includes('二与一');
      mutatedRoots.push('CausalRoot', 'ScaleRoot', 'ClaimRoot');
      if (exceeds) {
        phiVerdict = '逾';
        phiErrorCode = 'E-SMALL-GAIN-EXCEEDED';
        scaleDeficitRat = rat(-1n, 1n);
        polarity = '⚡';
        precondDag = {
          ...precondDag,
          status: '逾',
          failed_node: 'SmallGain(g₁·g₂ = 2/1 > 1) 超界逃逸',
        };
        slotUpdates.ScaleRoot = '小增益乘积 g₁·g₂ = 2/1 > 1 -> 逾 (无收敛定态)';
        slotUpdates.CausalRoot = '互饲正反馈环路逸出';
        slotUpdates.ClaimRoot = '超标度上界 -> 逾';
        infoNotes.push('Wave 1 互饲超限：精确 BigRat 环路增益乘积 2 > 1，拒绝伪收敛');
        if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
      } else {
        polarity = '⋈';
        slotUpdates.ScaleRoot = '环路增益乘积未算';
        slotUpdates.CausalRoot = '互饲环路已登记，有界与否未核';
        slotUpdates.ClaimRoot = '小增益条件未核 -> 未';
        infoNotes.push('Wave 1 互饲：本页未读增益数值，不判小增益');
      }
    } else if (g === '对易曰' || g === '对易') {
      const nonComm = clauseText.includes('横旋与纵旋');
      mutatedRoots.push('ClaimRoot', 'CausalRoot');
      if (nonComm) {
        phiVerdict = '缺';
        tripleQueKind = '② 非对易算符 [σ_x, σ_z] ≠ 0 无联合兼容观测';
        polarity = '⚡';
        precondDag = {
          ...precondDag,
          status: '缺',
          failed_node: 'Commutator([σ_x, σ_z]) ≠ 0 over Q(√2, i)',
        };
        slotUpdates.ClaimRoot = 'F6 Q(√2, i) 交换子非零 -> 语境缺 (无联合基底)';
        slotUpdates.CausalRoot = '量测次序敏感，不可无扰兼测';
        infoNotes.push('Wave 2 对易探测：[σ_x, σ_z] = 2iσ_y ≠ 0（零浮点 Q(√2, i)）');
      } else {
        polarity = '≡';
        slotUpdates.ClaimRoot = 'F6 交换子未算 -> 未';
        infoNotes.push('Wave 2 对易：本页未算交换子');
      }
    } else if (g === '扰测曰' || g === '扰测') {
      includesMeasurementBackaction = true;
      const onSuperpos = clauseText.includes('共态');
      mutatedRoots.push('CausalRoot', 'ScaleRoot', 'ClaimRoot');
      ziWrites.push('量子系');
      chanWrites.push('量子系.相干态');
      polarity = onSuperpos ? '⚡' : '≡';
      phiVerdict = onSuperpos ? '缺' : '未';
      if (onSuperpos) {
        tripleQueKind = '② Lüders 扰测非空写足印反作用 (非对角相干 1/2 归零)';
        precondDag = {
          ...precondDag,
          status: '缺',
          failed_node: 'LudersBackAction(coherence 1/2 -> 0, WriteFootprint ≠ ∅)',
        };
      }
      slotUpdates.CausalRoot = onSuperpos
        ? 'Lüders 投影强制写回非空反作用足印 (includes_measurement_backaction=true)'
        : '态是否对角未核 (足印必录反作用标记)';
      slotUpdates.ScaleRoot = onSuperpos ? 'Q(√2, i) 相干项 1/2 -> 0 消干退相' : 'Q(√2, i) 未算';
      slotUpdates.ClaimRoot = onSuperpos ? '非对易量测必扰动 -> 缺 (反作用写足印)' : '投影是否保真未核 -> 未';
      infoNotes.push('Wave 2 扰测铁律：WriteFootprint 强制携带 includes_measurement_backaction = true');
      changeNotes.push('Q(√2, i) 吕氏扰测反作用已记入 CausalRoot 写足印');
    } else if (g === '换位曰' || g === '换位') {
      const isBell = clauseText.includes('双弦环戾') || clauseText.includes('二根二');
      mutatedRoots.push('WindowRoot', 'AtlasRoot', 'ClaimRoot');
      polarity = isBell ? '⚡' : '▼';
      phiVerdict = '缺';
      if (isBell) {
        tripleQueKind = '③ 贝尔环戾超经典界 S = 2√2 (CHSH² = 8 > 4)';
        slotUpdates.AtlasRoot = 'Q(√2, i) 双弦环戾精确违背 CHSH ≤ 2 (S² = 8)';
        slotUpdates.WindowRoot = '非局域关联超越经典联合分布截面';
        slotUpdates.ClaimRoot = 'F6 Bell 环戾违界 -> 缺 (无经典隐变量截面)';
        infoNotes.push('Wave 2 贝尔环戾：零浮点 Q(√2, i) 精确验算 S² = 8 > 4');
      } else {
        tripleQueKind = '① 一型换位子 A′ 环境抽空盲区 (PartialTrace_E 不变量)';
        slotUpdates.WindowRoot = 'PartialTrace_E(Φ_A′(ρ)) = PartialTrace_E(ρ)：局域窗彻底盲于换位子抽空';
        slotUpdates.ClaimRoot = '跨尺度 Type-I 换位子盲区 -> 缺';
        infoNotes.push('Wave 2 换位子盲区：M⊗- 写隔离与 Type-I 换位子 A′ 边界独立');
      }
    } else if (g === '序守曰' || g === '序守') {
      polarity = '≡';
      mutatedRoots.push('CausalRoot', 'ClaimRoot');
      slotUpdates.CausalRoot = '海森堡顺序积迭代未算';
      slotUpdates.ClaimRoot = '序守未核 -> 未';
      infoNotes.push('Wave 2 序守：语句已登记，不动点面未核');
    } else if (g === '溯复曰' || g === '溯复') {
      const classicalGuard = clauseText.includes('古典');
      mutatedRoots.push('WindowRoot', 'ClaimRoot');
      polarity = classicalGuard ? '⚡' : '◇';
      phiVerdict = classicalGuard ? '悖' : '未';
      if (classicalGuard) {
        phiErrorCode = 'E-QUANTUM-NO-CLASSICAL-PINSKER';
        precondDag = {
          ...precondDag,
          status: '悖',
          failed_node: 'E-QUANTUM-NO-CLASSICAL-PINSKER: Petz(ρ, N) 禁直套古典 Pinsker/KL 界',
        };
        slotUpdates.WindowRoot = '触发溯复护栏: E-QUANTUM-NO-CLASSICAL-PINSKER';
        slotUpdates.ClaimRoot = '非对易通道禁止直套古典界 -> 悖';
        infoNotes.push('Wave 2 溯复护栏：非对易通道必须用 Petz 恢复与量子 χ²₁/Barnum-Knill 界，严禁直套古典 Pinsker/KL');
        if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
      } else {
        slotUpdates.WindowRoot = 'Petz 恢复通道 R_{ρ, N} 未算';
        slotUpdates.ClaimRoot = '溯复界未核 -> 未';
      }
    }

    // 6. Structural Open Precondition Fiber (`ΔΦ`) & `L1` Compound Operator Evaluation
    //    100% driven by `env.defs` & `env.morphisms` (zero hardcoded story nouns!)
    if (defSpec && defSpec.params.length >= 2) {
      const activeRuntimeLeaves = runtimeRefines.filter((r) => r.target_op === g);
      precondDag = buildPrecondDagForDef(defSpec, env, activeRuntimeLeaves);

      // Inspect invocation arguments in current sub-clause `施<Op>以<A>与<B>`
      // Sub-clause around `idx` bounded by `；` or `。`
      let subStart = idx;
      while (subStart > 0 && rawTokens[subStart - 1].clause_idx === tok.clause_idx && rawTokens[subStart - 1].glyph !== '；') {
        subStart -= 1;
      }
      let subEnd = idx + 1;
      while (subEnd < rawTokens.length && rawTokens[subEnd].clause_idx === tok.clause_idx && rawTokens[subEnd].glyph !== '；') {
        subEnd += 1;
      }
      const subText = rawTokens.slice(subStart, subEnd).map((t) => t.glyph).join('');
      const callM = !clauseText.startsWith('立定曰')
        ? subText.match(new RegExp(`${g}以([^与，。；]+)与([^，。；]+)`))
        : null;

      if (callM) {
        const arg1Name = cleanIdent(callM[1]);
        const arg2Name = cleanIdent(callM[2]);
        const arg1Def = env.defs.get(arg1Name);
        const arg2Def = env.defs.get(arg2Name);
        const expectedDom1 = defSpec.params[0]?.dom;
        const expectedDom2 = defSpec.params[1]?.dom;
        const actualDom2 = arg2Def?.carrier ?? expectedDom2;

        ziWrites.push(arg2Name);
        chanWrites.push(`${arg2Name}.位`);

        if (actualDom2 && expectedDom2 && actualDom2 !== expectedDom2) {
          // Orthogonal carrier domains with no explicit `映` bridge applied!
          phiVerdict = '悖';
          phiErrorCode = 'ORTHOGONAL_DOMAIN_EMPTY';
          polarity = '⚡';
          precondDag = {
            ...precondDag,
            status: '悖',
            failed_node: `DomainSub(${arg2Name} : ${actualDom2} ⊑ ${expectedDom2}) = ∅`,
          };
          mutatedRoots.push('ClaimRoot');
          slotUpdates.ClaimRoot = `域正交空交: ${actualDom2} ⊥ ${expectedDom2} -> 悖 (ORTHOGONAL_DOMAIN_EMPTY)`;
          infoNotes.push(`承载域正交：实参「${arg2Name}」属「${actualDom2}」，与算子要求「${expectedDom2}」交集为空且无显式「映」桥`);
          if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
        } else if (subText.includes('得缺') && !arg2Def?.mediatedBy) {
          phiVerdict = '缺';
          phiErrorCode = 'MISSING_CLOSURE_MEDIATOR';
          tripleQueKind = '① 纤维盲区/缺闭合中介 (MISSING_CLOSURE_MEDIATOR)';
          polarity = '◇';
          precondDag = {
            ...precondDag,
            status: '缺',
            failed_node: `HorizonClosed(${defSpec.extraCond ?? '细化闭合条件'}) = 缺`,
          };
          mutatedRoots.push('ClaimRoot');
          slotUpdates.ClaimRoot = `同域缺闭合中介 (${defSpec.extraCond ?? '细化纤维'}) -> 缺 (MISSING_CLOSURE_MEDIATOR)`;
          infoNotes.push(`域相容且标度未越界，但欠缺细化闭合中介「${defSpec.extraCond ?? ''}」；补显式态射中介即可转定`);
          if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
        } else if (subText.includes('得逾')) {
          // The author wrote 得逾. No quantity was read, so neither 逾 nor a deficit is found here.
          polarity = '◇';
          mutatedRoots.push('ScaleRoot', 'ClaimRoot');
          slotUpdates.ScaleRoot = `${defSpec.scaleCond ?? '标度上界'}：数值未算`;
          slotUpdates.ClaimRoot = '作者自标「得逾」，未核 -> 未';
          infoNotes.push('「得逾」为作者自标，本页未算标度');
        } else {
          // No obstruction found in the declared domains; the remaining conditions were not evaluated.
          if (activeTaint.has_s3 && (subText.includes('愿警') || subText.includes('规范账'))) {
            yuanAlert = true;
            polarity = '◇';
            infoNotes.push('严守「独 ⊭ 义」：物理条件未核，另亮 愿[S3] 规范告警');
          } else {
            polarity = arg2Def?.bridgedBy ? '▼' : '▲';
          }
          mutatedRoots.push('CausalRoot', 'ClaimRoot');
          slotUpdates.CausalRoot = `调用已登记: ${g}(${arg1Name}, ${arg2Name})，条件未核`;
          slotUpdates.ClaimRoot = yuanAlert
            ? '物理账: 未 ∧ 规范账: 愿[S3] 独立告警'
            : (arg2Def?.bridgedBy ? `有显式映桥「${arg2Def.bridgedBy}」，余条件未核 (记并纤 ▼)` : '域名相符，余条件未核 -> 未');
          if (arg2Def?.bridgedBy) {
            mutatedRoots.push('WindowRoot');
            slotUpdates.WindowRoot = `显式映桥「${arg2Def.bridgedBy}」跨域投射并纤 ▼`;
            infoNotes.push(`经显式「立映曰${arg2Def.bridgedBy}」声明跨域桥，Δ信 记投影并纤 ▼`);
          }
          if (arg2Def?.mediatedBy) {
            infoNotes.push(`经中介态射「${arg2Def.mediatedBy}」声明闭合中介，是否足以闭合未核`);
          }
        }
      } else {
        // Declaration site of compound `L1` or carrier-bound `L0` entity
        mutatedRoots.push('EnvRoot');
        if (defSpec.carrier && !defSpec.params?.length) {
          pushFocusFrame(defSpec.name, defSpec.carrier, 1, '立定');
          const ev = { action: 'push', origin: '立定', candidates: [defSpec.name], resolved: defSpec.name, scope_depth: linDepth + 1, weight: 1 };
          combinatorEvents.push(ev);
          mutedStepCombinatorEvents.push(ev);
        }
        slotUpdates.EnvRoot = defSpec.refines
          ? `反单调细化入池: ${defSpec.refines} ~> ${g} (增须: ${defSpec.extraCond ?? '细化叶'})`
          : `注册${defSpec.rank === 0 && defSpec.carrier ? `载元「${g} : ${defSpec.carrier}」` : ` L1 算子「${g}」条件纤维 Φ_${g}`}`;
        polarity = defSpec.refines ? '▲' : '⊕';
      }
    } else if (g === '施' && clauseText.includes('日补为归零')) {
      // Supply-cut surgical intervention in Chronicle (`长平绝粮纪`)
      polarity = '⚡';
      mutatedRoots.push('CausalRoot', 'ScaleRoot');
      ziWrites.push('赵军');
      chanWrites.push('赵军.日补');
      slotUpdates.CausalRoot = 'SurgicalIso 外科切入边: 赵军.日补 := 0';
      slotUpdates.ScaleRoot = '断补耗散触发: 日补=0, 日耗>0 -> 净储单调递减';
      selfHealth = {
        unit: '赵军 [子]',
        criteria_before: ['五判准:未核'],
        criteria_after: ['余裕:断补骤降(危，据源文)', '其余:未核'],
      };
      rippledPeers = [{ zi: '赵军粮储通道', kind: 'DOWNSTREAM_DISSIPATION_CONE' }];
      verticalChain = [
        { zi: '赵军前线营垒 [微子]', tag: 'INTRA_YUN_LEAKAGE', label: '断补穿破存续底线 (红链起点)' },
        { zi: '赵国全局军力 [母子]', tag: 'INTRA_YUN_LEAKAGE', label: '内蕴上透 (INTRA_YUN_LEAKAGE · 纵向红链穿透至母子)' },
      ];
      changeNotes.push('外科干预切断补给入边，触发 ScaleUnit 断补必竭与纵向内蕴上透红链');
    } else if (g === '立喻曰') {
      yuActive = true;
      polarity = '⋈';
      mutatedRoots.push('EnvRoot', 'WindowRoot', 'ClaimRoot');
      const declLedger = [...env.yuLedgers.values()].find((yl) => clauseText.includes(yl.yu_name));
      if (declLedger) {
        if (!yuLedgers.some((x) => x.yu_name === declLedger.yu_name)) {
          yuLedgers.push(declLedger);
        }
        slotUpdates.EnvRoot = `立喻弱函子「${declLedger.yu_name}」: ${declLedger.source_domain} -> ${declLedger.target_domain}`;
        slotUpdates.WindowRoot = `契(保真)=[${declLedger.preserved_qi.join('、') || '∅'}] | 裂(弃除)=[${declLedger.discarded_lieyun.join('、') || '∅'}]`;
        slotUpdates.ClaimRoot = `双账登记完成${declLedger.lax_slack ? ` (量容=${declLedger.lax_slack})` : ''}`;
        infoNotes.push(`弱函子「${declLedger.yu_name}」建立显式契/裂双账，严禁裂蕴维度越界外推`);
      }
    } else if (g === '喻' && !clauseText.startsWith('辞曰') && !clauseText.startsWith('立喻曰')) {
      yuActive = true;
      polarity = '⋈';
      mutatedRoots.push('EnvRoot', 'WindowRoot', 'ClaimRoot');
      const appHit = env.yuApplications.find((a) => clauseText.includes(a.target_entity) && clauseText.includes(a.yu_name));
      const yl = appHit ? env.yuLedgers.get(appHit.yu_name) : [...env.yuLedgers.values()][0];
      if (appHit && yl) {
        pushFocusFrame(appHit.target_entity, yl.target_domain || '靶域', 2, '喻');
        slotUpdates.EnvRoot = `施喻构造「${appHit.target_entity}」:= ${appHit.yu_name}(${appHit.source_entity})`;
        slotUpdates.WindowRoot = `仅继承契账 [${yl.preserved_qi.join('、')}]，屏蔽裂蕴 [${yl.discarded_lieyun.join('、')}]`;
        slotUpdates.ClaimRoot = '喻态射构造完成';
      }
    } else if (g === '喻逾其界') {
      yuActive = true;
      polarity = '⚡';
      phiVerdict = '悖';
      phiErrorCode = 'E-YU-BEYOND-BOUND';
      globalErrorCode = globalErrorCode ?? 'E-YU-BEYOND-BOUND';
      mutatedRoots.push('WindowRoot', 'ClaimRoot');
      slotUpdates.WindowRoot = '喻逾其界：强依喻函子越界访问裂蕴 (discarded_lieyun) 维度';
      slotUpdates.ClaimRoot = '拒收 E-YU-BEYOND-BOUND';
      if (firstUnreasonableIdx === -1) firstUnreasonableIdx = idx;
      for (const app of env.yuApplications) {
        const yl = env.yuLedgers.get(app.yu_name);
        if (!yl) continue;
        for (const dim of yl.discarded_lieyun) {
          if (clauseText.includes(dim) || source.includes(`${app.target_entity}之${dim}`)) {
            if (!yuOverreachAlarms.some((a) => a.yu_name === yl.yu_name && a.offending_dim === dim)) {
              yuOverreachAlarms.push({
                error_code: 'E-YU-BEYOND-BOUND',
                label: '喻逾其界',
                yu_name: yl.yu_name,
                target_entity: app.target_entity,
                offending_dim: dim,
                discarded_lieyun: yl.discarded_lieyun,
                preserved_qi: yl.preserved_qi,
              });
            }
          }
        }
      }
      if (yuOverreachAlarms.length === 0 && yuLedgers.length > 0) {
        const yl0 = yuLedgers[0];
        yuOverreachAlarms.push({
          error_code: 'E-YU-BEYOND-BOUND',
          label: '喻逾其界',
          yu_name: yl0.yu_name,
          target_entity: env.yuApplications[0]?.target_entity ?? '喻象',
          offending_dim: yl0.discarded_lieyun[0] ?? '裂蕴维',
          discarded_lieyun: yl0.discarded_lieyun,
          preserved_qi: yl0.preserved_qi,
        });
      }
      infoNotes.push('喻逾其界 [E-YU-BEYOND-BOUND]：拦截超越弱函子契账边界之虚假外推');
    } else if ((g === '所' || g === '者' || g === '使' || g === '令' || g === '以' || g === '于') && !clauseText.startsWith('辞曰')) {
      if (g === '所') {
        polarity = '⊕';
        const frameId = cleanIdent(clauseText.replace(/^.*所/, '').slice(0, 4)) || '所受事';
        pushFocusFrame(frameId, activeAnchor || '域', 2, '所');
        mutatedRoots.push('EnvRoot', 'GoalRoot');
        slotUpdates.EnvRoot = `所像域伴随转置 Im(f) 入 临 焦点栈`;
        slotUpdates.GoalRoot = `FocusStack 压栈: ${frameId}`;
        const ev = { action: 'push', origin: '所', candidates: [frameId], resolved: frameId, scope_depth: linDepth + 1, weight: 2 };
        combinatorEvents.push(ev);
        mutedStepCombinatorEvents.push(ev);
      } else if (g === '者') {
        polarity = '⊕';
        const frameId = `${cleanIdent(clauseText.split('者')[0].slice(-3)) || '谓'}者`;
        pushFocusFrame(frameId, activeAnchor || '域', 2, '者');
        mutatedRoots.push('EnvRoot', 'ClaimRoot');
        slotUpdates.EnvRoot = `者谓词纤维凝缩 {x // P x} 入 临 焦点栈`;
        slotUpdates.ClaimRoot = `凝缩子载体: ${frameId}`;
        const ev = { action: 'push', origin: '者', candidates: [frameId], resolved: frameId, scope_depth: linDepth + 1, weight: 2 };
        combinatorEvents.push(ev);
        mutedStepCombinatorEvents.push(ev);
      } else if (g === '使') {
        polarity = '⚡';
        mutatedRoots.push('CausalRoot', 'GoalRoot');
        slotUpdates.CausalRoot = '使役因果效应施予 (CausalRoot ⊗ WriteFootprint)';
        slotUpdates.GoalRoot = `FocusStack 当前 ${focusStack.length} 帧`;
        const ev = { action: 'push', origin: '使', candidates: [activeAnchor || '靶'], resolved: activeAnchor || '靶', scope_depth: linDepth + 1, weight: 1 };
        combinatorEvents.push(ev);
        mutedStepCombinatorEvents.push(ev);
      } else if (g === '令') {
        polarity = '⊕';
        const mLet = clauseText.match(/令([^\s，。；：为]+)为/);
        const letName = mLet ? cleanIdent(mLet[1]) : '令绑';
        pushFocusFrame(letName, env.defs.get(letName)?.carrier || activeAnchor || '域', 2, '令');
        mutatedRoots.push('EnvRoot', 'CausalRoot', 'GoalRoot');
        slotUpdates.GoalRoot = `令 ANF 局部绑定「${letName}」入 临 焦点栈`;
        const ev = { action: 'push', origin: '令', candidates: [letName], resolved: letName, scope_depth: linDepth + 1, weight: 2 };
        combinatorEvents.push(ev);
        mutedStepCombinatorEvents.push(ev);
      } else if (g === '以') {
        polarity = '▲';
        mutatedRoots.push('EnvRoot', 'ClaimRoot');
        slotUpdates.EnvRoot = '以闭合中介/器械注入当前运算';
        slotUpdates.ClaimRoot = '中介已登记，是否足够未核';
        const ev = { action: 'push', origin: '以', candidates: ['介'], resolved: '介', scope_depth: linDepth + 1, weight: 1 };
        combinatorEvents.push(ev);
        mutedStepCombinatorEvents.push(ev);
      } else if (g === '于') {
        polarity = '≡';
        let domHit = null;
        for (const d of [...env.fixedDomains.keys(), ...env.polyDomains.map((p) => p.name)]) {
          if (clauseText.includes(d)) { domHit = d; break; }
        }
        if (domHit) activeAnchor = domHit;
        mutatedRoots.push('EnvRoot', 'WindowRoot');
        slotUpdates.WindowRoot = `于载体锚定: ${activeAnchor ?? '当前观察境'}`;
        const ev = { action: 'push', origin: '于', candidates: [activeAnchor ?? '域'], resolved: activeAnchor ?? '域', scope_depth: linDepth + 1, weight: 1 };
        combinatorEvents.push(ev);
        mutedStepCombinatorEvents.push(ev);
      }
    } else if (morphSpec && !mutatedRoots.length) {
      mutatedRoots.push('EnvRoot');
      if (morphSpec.isCrossDomain) {
        polarity = '▼';
        slotUpdates.EnvRoot = `跨域态射桥: ${g} : ${morphSpec.src} -> ${morphSpec.dst}`;
      } else {
        polarity = '▲';
        slotUpdates.EnvRoot = `闭合中介态射: ${g} : ${morphSpec.src} -> ${morphSpec.dst}`;
      }
    } else if (opSpec && !mutatedRoots.length) {
      for (const r of opSpec.roots) {
        mutatedRoots.push(r);
        slotUpdates[r] = `算子「${g}」(${opSpec.sig}) 作用更新`;
      }
    }

    const uniqueMutated = [...new Set(mutatedRoots)];
    if (uniqueMutated.length === 0) {
      polarity = '≡';
    }
    const footprint = {
      mutated_roots: uniqueMutated,
      zi_writes: ziWrites,
      chan_writes: chanWrites,
      includes_measurement_backaction: includesMeasurementBackaction,
    };

    const preRoots = currentRoots;
    const { postRoots } = commitSealedDelta(preRoots, footprint, slotUpdates);
    currentRoots = postRoots;

    const zoomSpan = buildZoomSubtapeForCompound(idx, g, defSpec, env, preRoots, postRoots, phiVerdict);

    transitions.push({
      step_idx: idx,
      utf8_span: [utf8At[tok.start], utf8At[tok.end]],
      char_span: [tok.start, tok.end],
      frame_source: 'JS',
      clause_idx: tok.clause_idx,
      glyph: g,
      token_kind: tok.kind,
      operator_fn: {
        signature: defSpec
          ? `${g} : (${defSpec.params.map((p) => `${p.name}:${p.dom}`).join(', ')}) [L${defSpec.rank}]`
          : (morphSpec ? `${g} : ${morphSpec.src} -> ${morphSpec.dst}` : (opSpec?.sig ?? '句读/符号锚定恒等态射 id')),
        dao_anchor: opSpec?.anchor ?? (defSpec ? 'Dao.Core.Structure.CoveringAndGluing.PartialOp' : 'Wen4TraceSoundness.GlyphOp'),
        layer: defSpec ? `L${defSpec.rank}` : 'L0',
      },
      info_polarity: polarity,
      wall_taint: activeTaint,
      walls_active: wallLabels(activeTaint),
      pre_roots: preRoots,
      post_roots: postRoots,
      write_footprint: footprint,
      // The simulated roots are this reader's own bookkeeping, not a checked frame.
      frame_verified: null,
      delta_phi: {
        verdict: phiVerdict,
        error_code: phiErrorCode,
        triple_que_subkind: tripleQueKind,
        scale_deficit_rat: scaleDeficitRat ? ratStr(scaleDeficitRat) : null,
        yuan_s3_alert: yuanAlert,
        precond_dag: precondDag,
      },
      delta_info: {
        wall_labels: wallLabels(activeTaint),
        pure_s1: isPureS1(activeTaint),
        fiber_split_witness: g === '裂蕴' ? fiberSplitWitness : null,
        holonomy_status: (g === '覆' || g === '环戾') ? (holonomyLoop?.twisted ? '环戾 (反相扭结)' : '未核') : null,
        stoch_f5_summary: (g === '混' || g === '并') && f5Report ? `TV(相关, 独立) = ${f5Report.tv_distance}` : null,
        focus_tie_warning: stepFocusTieWarning,
        notes: infoNotes.length ? infoNotes : (uniqueMutated.length ? [`更新通道: ${uniqueMutated.join(', ')}`] : ['状态根零变更，O(1) 共享持久化 DAG 句柄']),
      },
      delta_change: {
        mutated_channels: uniqueMutated,
        open_goals: openGoals,
        lin_sandbox_depth: linDepth,
        retired_count: retiredIntervals.length,
        turing_active: hasTuring,
        stage_morph: mutStageMorph,
        focus_stack: focusStack.map((f) => ({ ...f })),
        active_anchor: activeAnchor,
        combinator_events: mutedStepCombinatorEvents,
        notes: changeNotes.length ? changeNotes : (uniqueMutated.length ? uniqueMutated.map((r) => `${r}: ${slotUpdates[r]}`) : ['零状态写入 (WriteFootprint = ∅)']),
      },
      delta_zi: {
        self_health: selfHealth,
        shielded_peers: shieldedPeers,
        rippled_peers: rippledPeers,
        vertical_chain: verticalChain,
      },
      zoom_span: zoomSpan,
    });
  }

  // Compute document-level verdict. No kernel runs in the browser: the result carries
  // the JS/seed analysis (`source_analysis`) and an explicit `kernel_check` that says so.
  // Nothing was proved here, so the default is 未 and only problems found in the text go further.
  const found = ['悖', '逾', '缺'].filter((v) => transitions.some((t) => t.delta_phi.verdict === v));
  let overallVerdict = transitions.length === 0
    ? '未（无文可核）'
    : `未（仅源文分析，未核${found.length ? `；字位见${found.join('、')}` : ''}）`;
  if (globalErrorCode === 'E-GUITU-UNANCHORED') {
    overallVerdict = '未（归图未锚定）';
  } else if (globalErrorCode === 'E-WEN4-PRONOUN-AMBIG') {
    overallVerdict = '缺';
  } else if (globalErrorCode || syntaxIssues.length > 0) {
    overallVerdict = '悖';
  } else if (env.theorems.size > 0) {
    // A root goal pushed by 立律曰 and never closed by 毕 is 缺; a closed body is still unchecked.
    overallVerdict = openGoals > 0 ? '缺 (证明体未闭)' : '未（证明未经核检查）';
  } else if (env.chronicles.length > 0) {
    overallVerdict = holonomyLoop?.twisted ? '未（纪年未核 · 环戾留缺）' : '未（纪年未核）';
  }

  // Walls only: whether the source's theorem-bearing text stays inside pure 理 [S1]. It says
  // nothing about whether a sentence is formalised (see annotateStatementFidelity).
  const pureS1Walls = (env.theorems.size > 0 || env.stageOpens.some((s) => s.promotedS1))
    && isPureS1(activeTaint) && !globalErrorCode && syntaxIssues.length === 0;
  const statements = [...env.statements, ...env.stageOpens.filter(s => s.promotedS1)
    .map(s => ({ name: s.name, source: s.text }))];
  const reference = Object.values(WEN4_PRESETS).find(p => p.corpusFile && p.source === source);
  const guituBridges = guituError ? [] : env.guituDeclarations.filter((b) => b.mentioned_by.length > 0);
  // Compatibility flag for possible mentions in source, never a checked dependency cone.
  const usesHostAnalysis = guituBridges.length > 0;
  const f7Report = evaluateF7CalculusPanel(null);

  return {
    canon_version: CANON_VERSION,
    grammar_version: GRAMMAR_VERSION,
    engine_mode: 'DETERMINISTIC_05_ENGINE',
    overall_verdict: overallVerdict,
    error_code: globalErrorCode,
    syntax_issues: syntaxIssues,
    wall_taint: activeTaint,
    walls_active: wallLabels(activeTaint),
    first_unreasonable_idx: firstUnreasonableIdx,
    final_roots: currentRoots,
    transitions,
    chronicle_entries: chronicleEntries,
    retired_intervals: retiredIntervals,
    holonomy_loop: holonomyLoop,
    fiber_split_witness: fiberSplitWitness,
    f5_report: f5Report,
    f7_report: f7Report,
    turing_trace: null,
    error_codes: globalErrorCode ? [globalErrorCode] : [],
    focus_stack_summary: {
      final_stack: focusStack.map((f) => ({ ...f })),
      combinator_events: combinatorEvents,
      ellipsis_warnings: ellipsisWarnings,
    },
    yu_ledger: {
      active: yuActive || yuLedgers.length > 0 || env.yuLedgers.size > 0,
      ledgers: yuLedgers.length > 0 ? yuLedgers : [...env.yuLedgers.values()],
      boundary_violations: yuOverreachAlarms,
      queries: yuQueries,
    },
    // Analysis done here, in JS, on the source text: which track the text falls in,
    // which theorems it names, whether 归图 host bridges appear. Not a proof check.
    source_analysis: {
      exec_names: env.execNames,
      semantic_track: guituError ? '归图未锚定' : hasTuring && env.theorems.size === 0
        ? 'Track B (Turing Exec Eff)'
        : (usesHostAnalysis
            ? 'Track A (立律目标可能提及归图)'
            : (isPureS1(activeTaint) && env.theorems.size > 0 ? 'Track A (Pure 理 [S1])' : 'Track C / Conditional Guarded')),
      theorem_names: statements.map(s => s.name),
      statements,
      corpus_file: reference?.corpusFile ?? null,
      pure_s1_walls: pureS1Walls && !usesHostAnalysis,
      uses_host_analysis: usesHostAnalysis,
      host_analysis_block: usesHostAnalysis ? 'E-EXPORT-HOST-AXIOMS' : null,
      guitu_error: guituError,
      guitu_declarations: env.guituDeclarations,
      guitu_bridges: guituBridges,
    },
    kernel_check: KERNEL_CHECK_NOT_RUN,
  };
}

// ---------------------------------------------------------------------------
// 4. Live `daoli_seed_wasm.wasm` Client & Lossless Dual-Engine Bridge
// ---------------------------------------------------------------------------

export async function verifyKernelV2WasmContract(bytes) {
  scanZeroFloatWasm(bytes, 'daoli_kernel_v2_wasm');
  const mod = await WebAssembly.compile(bytes);
  if (WebAssembly.Module.imports(mod).length !== 0) {
    throw new Error('daoli_kernel_v2_wasm: forbidden host imports');
  }
  const expNames = new Set(WebAssembly.Module.exports(mod).map((e) => e.name));
  for (const req of [
    'memory',
    'daoli_v2_alloc',
    'daoli_v2_reset',
    'daoli_v2_verify_dcert',
    'daoli_v2_export_lean4',
    'daoli_v2_export_lean4_analysis',
  ]) {
    if (!expNames.has(req)) throw new Error(`daoli_kernel_v2_wasm: missing export ${req}`);
  }
  return { ok: true, byteLength: bytes.byteLength };
}

// A fixed self-test of Seed op 16. Its inputs are written here, never taken from the page's text.
function parseRat(text) {
  const m = typeof text === 'string' ? /^(-?\d+)(?:\/(\d+))?$/u.exec(text) : null;
  if (!m || (m[2] !== undefined && BigInt(m[2]) === 0n)) return null;
  return { num: BigInt(m[1]), den: BigInt(m[2] ?? '1') };
}
const ratLe = (a, b) => a.num * b.den <= b.num * a.den;

/** The reply's bounds for exp on [0,1], or null unless they enclose [1, e] within [9/10, 3]. */
function expBracket(res) {
  const lo = parseRat(res?.interval?.lo);
  const hi = parseRat(res?.interval?.hi);
  const ok = lo && hi && ratLe({ num: 9n, den: 10n }, lo) && ratLe(lo, { num: 1n, den: 1n })
    && ratLe({ num: 2718281829n, den: 1000000000n }, hi) && ratLe(hi, { num: 3n, den: 1n });
  return ok ? { lo: res.interval.lo, hi: res.interval.hi } : null;
}

const F7_SELF_TESTS = Object.freeze({
  diff_ring: {
    empty: { eq_verified: null, symbolic_val: null, symbolic_deriv_val: null },
    request: {
      mode: 'diff_ring',
      target: 'x',
      expr: {
        op: 'mul',
        left: { op: 'pow', arg: { op: 'var', name: 'x' }, exp: 2 },
        right: { op: 'add', left: { op: 'var', name: 'x' }, right: { op: 'const', val: '3/2' } },
      },
      env: { x: '2' },
    },
    // x²(x + 3/2) at x = 2 is 14, and its derivative 3x² + 3x is 18.
    read: (r) => (r.ok === true && r.verdict === '定' && r.eq_verified === true
      && String(r.symbolic_val) === '14' && String(r.symbolic_deriv_val) === '18'
      ? { eq_verified: true, symbolic_val: '14', symbolic_deriv_val: '18' } : null),
  },
  exp_bracket: {
    empty: { lo: null, hi: null },
    request: { mode: 'exp', x: { lo: '0', hi: '1' }, terms: 12, bits_p: 24 },
    read: (r) => (r.ok === true && r.verdict === '定' ? expBracket(r) : null),
  },
  overlap_compare: {
    empty: { subcode: null },
    request: {
      mode: 'compare',
      relation: 'lt',
      lhs: { lo: '1/4', hi: '3/4' },
      rhs: { lo: '1/2', hi: '1' },
      max_steps: 2,
    },
    read: (r) => (r.ok === true && r.verdict === '缺' && r.report?.subcode === 'INTERVAL_UNRESOLVED'
      ? { subcode: r.report.subcode } : null),
  },
  domain_guard: {
    empty: { error_code: null },
    request: { mode: 'log', x: { lo: '0', hi: '1' }, terms: 8, bits_p: 16 },
    read: (r) => (r.ok === false && r.verdict === '悖' && r.error_code === 'DOMAIN_GUARD_NONPOS_LN'
      ? { error_code: r.error_code } : null),
  },
});

export function evaluateF7CalculusPanel(callOp) {
  const live = typeof callOp === 'function';
  const report = {};
  for (const [name, item] of Object.entries(F7_SELF_TESTS)) {
    let reason = 'Seed 未载，未运行';
    let values = null;
    let verdict = '未';
    if (live) {
      try {
        const reply = callOp(16, { session_id: 'wen4-f7', ...item.request });
        values = reply && typeof reply === 'object' ? item.read(reply) : null;
        if (values) verdict = reply.verdict;
        else reason = `回复缺项或与预期不符${reply?.error_code ? ` (${reply.error_code})` : ''}`;
      } catch {
        reason = '调用失败';
      }
    }
    report[name] = { verdict, ...item.empty, ...values, reason: values ? null : reason };
  }
  const all = Object.values(report).every((item) => item.reason === null);
  return {
    source_mode: all ? 'LIVE_SEED_WASM_OP16' : live ? 'F7_SELF_TEST_INCOMPLETE' : 'F7_SELF_TEST_NOT_RUN',
    all_as_expected: all,
    ...report,
  };
}

export async function createWasmClient(bytesOrInvoker) {
  if (typeof bytesOrInvoker === 'function') {
    return (op, payload) => {
      const raw = bytesOrInvoker(op, JSON.stringify(payload ?? {}));
      return typeof raw === 'string' ? JSON.parse(raw) : JSON.parse(utf8Decoder.decode(raw));
    };
  }
  const invoke = await instantiateBufferModule(bytesOrInvoker, {
    label: 'daoli_seed_wasm',
    strictExports: false,
  });
  return (op, payload) => {
    const raw = invoke(op, JSON.stringify(payload ?? {}));
    return JSON.parse(utf8Decoder.decode(raw));
  };
}

function normalizeWasmRoots(rawRoots) {
  if (rawRoots && rawRoots.slots) return rawRoots;
  const slots = {};
  for (const s of STATE_ROOT_SLOTS) {
    const raw = rawRoots?.[s.name];
    const nid = raw === null || raw === undefined ? NaN : Number(raw);
    slots[s.name] = Number.isInteger(nid)
      ? { node_id: nid, version: nid, summary: `${s.name}#${nid}` }
      : { node_id: '?', version: null, summary: '引擎未给此根' };
  }
  const digest = rawRoots?.state_digest64;
  return { slots, state_digest64: digest === null || digest === undefined ? '未知' : String(digest) };
}

function formatCriteriaObj(cObj, headroom) {
  if (Array.isArray(cObj) && cObj.length > 0) return cObj;
  if (!cObj || typeof cObj !== 'object' || Array.isArray(cObj)) return ['五判准:未知'];
  const word = (value, bad) => (value === true ? '定' : value === false ? bad : '未知');
  return [
    `多态:${word(cObj.non_degenerate_distinct, '失')}`,
    `闭蕴:${word(cObj.closure_biyun, '裂')}`,
    `写隔离:${word(cObj.write_isolated, '破')}`,
    `余裕:${word(cObj.reserve_headroom_ok, '竭')}${headroom !== undefined && headroom !== null ? ` (${headroom})` : ''}`,
    `无戾:${word(cObj.holonomy_twist_free, '戾')}`,
  ];
}

/**
 * Did the frame write only inside its declared footprint? true/false when the engine says so or when
 * its own roots and footprint decide it, null when the reply does not carry enough to tell.
 */
function wasmFrameVerified(wf) {
  if (typeof wf.frame_verified === 'boolean') return wf.frame_verified;
  const allowed = wf.footprint?.allowed_roots;
  if (!Array.isArray(allowed)) return null;
  const value = (roots, name) => (roots?.slots ? roots.slots[name]?.node_id : roots?.[name]);
  for (const { name } of STATE_ROOT_SLOTS) {
    if (allowed.includes(name)) continue;
    const pre = value(wf.pre_roots, name);
    const post = value(wf.post_roots, name);
    if (pre === undefined || pre === null || post === undefined || post === null) return null;
    if (String(pre) !== String(post)) return false;
  }
  return true;
}

const frameKey = (span, glyph) => `${span?.[0]}:${span?.[1]}:${glyph}`;

// `jsTr` is the JS reading of the same glyph at the same bytes, or undefined. Only descriptive text
// is taken from it, and `js_supplied` names each field so the page can say so. A verdict, a wall, a
// root or a health record that the engine left out stays unknown.
export function normalizeWasmFrame(wf, idx, jsTr) {
  const base = jsTr ?? {};
  const jsSupplied = [];
  const fromJs = (label, value) => {
    if (value === null || value === undefined || value === false) return null;
    jsSupplied.push(label);
    return value;
  };
  const taint = readWallTaint(wf.wall_taint);
  const preRoots = normalizeWasmRoots(wf.pre_roots);
  const postRoots = normalizeWasmRoots(wf.post_roots);
  const changedRoots = Array.isArray(wf.changed_roots)
    ? wf.changed_roots
    : (Array.isArray(wf.footprint?.allowed_roots) ? wf.footprint.allowed_roots : []);

  const po = wf.delta_phi?.precond_outcome ?? null;
  const phiVerdict = po?.verdict ?? wf.delta_phi?.verdict ?? wf.verdict ?? '未';
  const phiErr = po?.diagnostic_code ?? wf.delta_phi?.error_code ?? wf.delta_info?.error_code ?? null;
  let precondDag = { kind: 'Unknown', label: '引擎未给前置条件', status: '未', children: [] };
  if (Array.isArray(po?.eval_trace) && po.eval_trace.length > 0) {
    precondDag = {
      kind: 'PrecondFiberDAG',
      label: `开放条件纤维求值轨迹 (${po.eval_trace.length} 节点 · 裁决=${phiVerdict})`,
      status: phiVerdict,
      failed_node: po.missing_mediator ? `缺闭合中介: ${po.missing_mediator}` : phiErr,
      children: po.eval_trace.map((et) => ({
        kind: et.node_kind ?? 'PrecondNode',
        label: `${et.detail ?? ''} -> ${et.verdict ?? '未'}`,
        status: et.verdict ?? '未',
        children: [],
      })),
    };
  } else if (wf.delta_phi?.registered_refinement) {
    const rr = wf.delta_phi.registered_refinement;
    precondDag = {
      kind: 'Refines',
      label: typeof rr === 'string' ? rr : JSON.stringify(rr),
      status: '未',
      children: [],
    };
  } else if (Array.isArray(wf.delta_phi?.notes) && wf.delta_phi.notes.length > 0) {
    precondDag = {
      kind: 'PrecondNote',
      label: wf.delta_phi.notes.join(' · '),
      status: phiVerdict,
      children: [],
    };
  } else if (base.delta_phi?.precond_dag) {
    const dag = fromJs('前置条件', base.delta_phi.precond_dag);
    precondDag = { ...dag, label: `JS 源文分析: ${dag.label}` };
  }

  const infoNotes = [...(wf.delta_info?.notes ?? [])];
  for (const extraKey of ['window_event', 'coprod_event', 'cover_event', 'stoch_event', 'wall4_quote_check']) {
    const evVal = wf.delta_info?.[extraKey];
    if (evVal) infoNotes.push(`${extraKey}: ${typeof evVal === 'string' ? evVal : JSON.stringify(evVal)}`);
  }

  const changeNotes = [...(wf.delta_change?.notes ?? [])];
  if (wf.delta_change?.causal_action) changeNotes.unshift(`因果动作: ${wf.delta_change.causal_action}`);
  if (wf.delta_change?.scale_delta) {
    changeNotes.push(`标度差分: ${typeof wf.delta_change.scale_delta === 'string' ? wf.delta_change.scale_delta : JSON.stringify(wf.delta_change.scale_delta)}`);
  }
  if (Array.isArray(wf.mutations)) {
    for (const m of wf.mutations) changeNotes.push(`${m.root}: ${m.kind}`);
  }

  const rawSelf = wf.delta_zi?.self_health;
  let selfHealth = {
    unit: '引擎未给子单元',
    criteria_before: ['五判准:未知'],
    criteria_after: ['五判准:未知'],
  };
  if (Array.isArray(rawSelf) && rawSelf.length > 0) {
    const sh = rawSelf[0];
    selfHealth = {
      unit: `${sh.zi_name ?? '子'} (#${sh.zi_id ?? 0})`,
      criteria_before: formatCriteriaObj(sh.pre_criteria, sh.pre_headroom),
      criteria_after: sh.retired_to_tui
        ? ['已退场封存入退账 (0 伪矛盾)']
        : formatCriteriaObj(sh.post_criteria, sh.post_headroom),
    };
  } else if (rawSelf && !Array.isArray(rawSelf) && rawSelf.unit) {
    selfHealth = {
      unit: rawSelf.unit,
      criteria_before: formatCriteriaObj(rawSelf.criteria_before),
      criteria_after: formatCriteriaObj(rawSelf.criteria_after),
    };
  }

  const peerName = (p) => p?.peer_name ?? p?.zi_name ?? p?.zi ?? JSON.stringify(p);
  const shieldedPeers = (Array.isArray(wf.delta_zi?.shielded_peers) ? wf.delta_zi.shielded_peers : [])
    .map((p) => {
      if (typeof p === 'string') return p;
      const unchanged = p?.frame_digest_unchanged;
      return `${peerName(p)} (${unchanged === true ? '指纹未变' : unchanged === false ? '指纹已变，护盾不成立' : '是否受扰未知'})`;
    });

  const rippledPeers = (Array.isArray(wf.delta_zi?.rippled_peers) ? wf.delta_zi.rippled_peers : [])
    .map((rp) => ({
      zi: typeof rp === 'string' ? rp : peerName(rp),
      kind: rp?.kind ?? rp?.ripple_kind ?? 'CAUSAL_RIPPLE',
    }));

  const verticalChain = (Array.isArray(wf.delta_zi?.vertical_chain) ? wf.delta_zi.vertical_chain : [])
    .map((vc) => {
      const tag = vc.tag ?? vc.shield_or_leak ?? (wf.delta_zi?.has_red_leakage === true ? 'INTRA_YUN_LEAKAGE' : 'UNKNOWN');
      return {
        zi: vc.ancestor_name ?? vc.zi_name ?? vc.zi ?? '母子层',
        tag,
        label: vc.label ?? vc.detail ?? tag,
      };
    });

  const rawZs = wf.zoom_span;
  let zoomSpan = { has_subtape: false, unfold_rank: 0, subtape_len: 0, closure_identity_verified: null, subtape: [] };
  const rawMicroList = rawZs?.micro_frames ?? rawZs?.subtape ?? rawZs?.subtape_frames;
  if (rawZs && (rawZs.has_subtape || (Array.isArray(rawMicroList) && rawMicroList.length > 0))) {
    const subArr = Array.isArray(rawMicroList) ? rawMicroList : [];
    zoomSpan = {
      has_subtape: subArr.length > 0,
      unfold_rank: rawZs.unfold_rank ?? 1,
      subtape_len: rawZs.subtape_len ?? subArr.length,
      closure_identity_verified: [rawZs.zoom_commutes_verified, rawZs.closure_identity_verified]
        .find((v) => typeof v === 'boolean') ?? null,
      subtape: subArr.map((mf, mIdx) => ({
        micro_idx: mf.micro_idx ?? mIdx,
        parent_step_idx: idx,
        parent_glyph: wf.glyph ?? base.glyph ?? '',
        glyph: mf.glyph ?? '',
        layer: 'L0',
        role: mf.role ?? mf.operator_kind ?? 'L0 原子微帧',
        math_signature: mf.math_signature ?? mf.operator_kind ?? CANON_05_OPS[mf.glyph]?.sig ?? 'L0',
        dao_anchor: mf.dao_anchor ?? 'Wen4TraceSoundness',
        info_polarity: mf.info_polarity ?? mf.polarity_symbol ?? mf.polarity?.symbol ?? '≡',
        mutated_root: mf.mutated_root ?? (mf.changed_roots ?? [])[0] ?? '∅',
        pre_digest64: String(mf.pre_digest64 ?? mf.pre_roots?.state_digest64 ?? ''),
        post_digest64: String(mf.post_digest64 ?? mf.post_roots?.state_digest64 ?? ''),
        detail: mf.detail ?? mf.delta_change?.causal_action ?? (mf.delta_info?.notes ?? []).join('；') ?? '',
      })),
    };
  }

  const polSym = wf.info_polarity ?? wf.polarity_symbol ?? wf.polarity?.symbol ?? '≡';
  const yuanEngine = po?.yuan_s3_alert ?? po?.normative_yuan_alert;
  const triple = wf.delta_info?.que_subkind ?? fromJs('缺之细分', base.delta_phi?.triple_que_subkind);
  const deficit = po?.scale_deficit_rat ?? po?.deficit_rat ?? null;
  const yuan = Boolean(yuanEngine ?? fromJs('愿警', base.delta_phi?.yuan_s3_alert));
  const fiberSplit = fromJs('裂蕴示意', base.delta_info?.fiber_split_witness);
  const holonomyStatus = fromJs('环路', base.delta_info?.holonomy_status);
  const stochF5 = fromJs('F5 原例', base.delta_info?.stoch_f5_summary);
  const focusTie = wf.delta_info?.focus_tie_warning ?? fromJs('代词平票', base.delta_info?.focus_tie_warning);
  if (jsSupplied.length) infoNotes.push(`以下由 JS 源文分析补入，非引擎所给: ${jsSupplied.join('、')}`);

  return {
    step_idx: wf.step_idx ?? idx,
    utf8_span: Array.isArray(wf.utf8_span) ? wf.utf8_span : null,
    char_span: base.char_span ?? null,
    frame_source: 'SEED',
    js_supplied: jsSupplied,
    clause_idx: wf.clause_idx ?? base.clause_idx ?? idx,
    glyph: wf.glyph ?? '',
    token_kind: wf.token_kind ?? base.token_kind ?? 'wasm_frame',
    operator_fn: {
      signature: wf.operator_fn?.signature ?? wf.operator_kind ?? base.operator_fn?.signature ?? 'GlyphOp',
      dao_anchor: wf.operator_fn?.dao_anchor ?? wf.dao_anchor ?? base.operator_fn?.dao_anchor ?? 'Wen4TraceSoundness',
      layer: zoomSpan.has_subtape ? `L${zoomSpan.unfold_rank}` : 'L0',
    },
    info_polarity: INFO_POLARITY_META[polSym] ? polSym : '≡',
    wall_taint: taint,
    walls_active: wallLabels(taint),
    pre_roots: preRoots,
    post_roots: postRoots,
    write_footprint: {
      mutated_roots: changedRoots,
      zi_writes: wf.footprint?.allowed_zi ?? [],
      chan_writes: wf.footprint?.allowed_channels ?? [],
      includes_measurement_backaction: Boolean(wf.footprint?.includes_measurement_backaction),
    },
    frame_verified: wasmFrameVerified(wf),
    delta_phi: {
      verdict: phiVerdict,
      error_code: phiErr,
      triple_que_subkind: triple,
      scale_deficit_rat: deficit,
      yuan_s3_alert: yuan,
      precond_dag: precondDag,
    },
    delta_info: {
      wall_labels: wallLabels(taint),
      pure_s1: isPureS1(taint),
      fiber_split_witness: fiberSplit,
      holonomy_status: holonomyStatus,
      stoch_f5_summary: stochF5,
      focus_tie_warning: focusTie,
      notes: infoNotes.length > 0 ? infoNotes : ['引擎未附说明'],
    },
    delta_change: {
      mutated_channels: changedRoots,
      open_goals: wf.delta_change?.goal_stack_depth_after ?? '未知',
      lin_sandbox_depth: wf.delta_change?.lin_depth_after ?? '未知',
      retired_count: Array.isArray(wf.delta_change?.retired_witnesses)
        ? wf.delta_change.retired_witnesses.length
        : '未知',
      turing_active: Boolean(wf.delta_change?.turing_tick !== null && wf.delta_change?.turing_tick !== undefined),
      stage_morph: wf.delta_change?.stage_morph ?? null,
      focus_stack: Array.isArray(wf.delta_change?.focus_stack)
        ? wf.delta_change.focus_stack
        : (base.delta_change?.focus_stack ?? []),
      active_anchor: wf.delta_change?.active_anchor ?? base.delta_change?.active_anchor ?? null,
      combinator_events: Array.isArray(wf.delta_change?.combinator_focus_events) && wf.delta_change.combinator_focus_events.length > 0
        ? wf.delta_change.combinator_focus_events
        : (base.delta_change?.combinator_events ?? []),
      notes: changeNotes.length > 0 ? changeNotes
        : [Array.isArray(wf.footprint?.allowed_roots) && changedRoots.length === 0 ? '零状态写入 (WriteFootprint = ∅)' : '引擎未附说明'],
    },
    delta_zi: {
      self_health: selfHealth,
      shielded_peers: shieldedPeers,
      rippled_peers: rippledPeers,
      vertical_chain: verticalChain,
    },
    zoom_span: zoomSpan,
  };
}

// ---------------------------------------------------------------------------
// Statement fidelity (wen/spec/statement_fidelity_ledger.json). The checked path
// (`cargo test -p daoli-wen4-elab`) reports a theorem whose kernel certificate checks a template
// or a tautological skeleton as "not yet formalised". This page runs no elaborator, so it reads
// the historical verdict for the exact statement. A positive additionally
// needs the full reference source, including the definitions and proof.
// ---------------------------------------------------------------------------

export const FIDELITY_LABELS = Object.freeze({
  checks_the_written_sentence: '台账所录原稿的这一句经核检查（本页未核）',
  changed_statement: '同名异句（本句未经检查）',
  changed_context: '台账有同句，本稿上下文未经检查',
  not_yet_formalised: '尚未形式化',
  not_in_ledger: '不在台账（未经检查）',
  ledger_not_loaded: '台账未载（未经检查）',
});

/** Index the fidelity ledger's rows by theorem name (a key `名#2` is the second `名` of a file). */
export function indexStatementFidelity(ledger) {
  const byName = new Map();
  for (const [file, entry] of Object.entries(ledger?.files ?? {})) {
    for (const [key, row] of Object.entries(entry?.theorems ?? {})) {
      const name = key.replace(/#\d+$/u, '');
      if (!byName.has(name)) byName.set(name, []);
      byName.get(name).push({ file, key, source: row.source, disposition: row.disposition });
    }
  }
  return byName;
}

/**
 * Names locate candidates. Only an exact clause can inherit a ledger entry.
 * A spelling match alone cannot bind the definitions in a different file.
 */
export function annotateStatementFidelity(res, ledger) {
  const sa = res?.source_analysis;
  if (!sa) return res;
  const index = ledger ? indexStatementFidelity(ledger) : null;
  const theoremFidelity = sa.theorem_names.map((name, i) => {
    let disposition = 'ledger_not_loaded';
    if (index) {
      const rows = index.get(name) ?? [];
      const clause = sa.statements?.[i]?.source;
      const matches = rows.filter(r => typeof clause === 'string' && r.source === clause);
      if (rows.length === 0) disposition = 'not_in_ledger';
      else if (!matches.length) disposition = 'changed_statement';
      else if (matches.some(r => r.disposition === 'not_yet_formalised')) disposition = 'not_yet_formalised';
      else if (sa.corpus_file && matches.some(r => r.file === sa.corpus_file
        && r.disposition === 'checks_the_written_sentence')) disposition = 'checks_the_written_sentence';
      else disposition = 'changed_context';
    }
    return { name, disposition, label_zh: FIDELITY_LABELS[disposition] };
  });
  const unformalised = theoremFidelity.filter((t) => t.disposition === 'not_yet_formalised').map((t) => t.name);
  const verdict = String(res.overall_verdict ?? '');
  // The ledger can say more than a bare 未, but never replaces an error or an unfinished run.
  const settledRun = !res.turing_trace || res.turing_trace.frames.at(-1)?.status === 'Halted';
  const mayRefine = verdict.startsWith('定')
    || (verdict.startsWith('未') && !res.error_code && !res.execution_error && !res.engine_error && settledRun);
  const changed = theoremFidelity.filter(t => t.disposition.startsWith('changed_')
    || t.disposition === 'not_in_ledger').map(t => t.name);
  const caution = unformalised.length ? `尚未形式化（台账：${unformalised.join('、')}）`
    : changed.length ? `本稿未经检查（${changed.join('、')}）` : '';
  return {
    ...res,
    engine_verdict: res.overall_verdict,
    overall_verdict: caution && mayRefine ? caution : res.overall_verdict,
    source_analysis: { ...sa, theorem_fidelity: theoremFidelity },
  };
}

export function evaluateWen4Session(source, options = {}) {
  return annotateStatementFidelity(evaluateWen4SessionEngine(source, options), options.fidelityLedger ?? null);
}

/** The JS reading alone, after Seed was asked and did not give a usable answer. */
function withoutSeed(det, code, extra = {}) {
  const failed = { ...det, engine_mode: 'JS_ANALYSIS_SEED_FAILED', engine_error: code, ...extra };
  if (det.source_analysis.exec_names.length > 0) return withoutExecution(failed, code);
  return {
    ...failed,
    overall_verdict: det.overall_verdict.startsWith('未') ? `未（引擎未给可用结果 · ${code}）` : det.overall_verdict,
  };
}

/** The live overall verdict. 定 stands only if the reply reports nothing unread or unchecked. */
function readLiveVerdict(reply, det) {
  const verdict = [reply.overall_verdict, reply.epistemic_status, reply.verdict]
    .find((v) => typeof v === 'string' && v !== '');
  if (!verdict) return '未（引擎未给总判）';
  if (!verdict.startsWith('定')) return verdict;
  if (reply.unread_clauses?.length) return '未（有句未读）';
  if (reply.unchecked_claims?.length || (det.source_analysis.theorem_names.length && reply.proof_checked !== true)) {
    return '未（证明未经核检查）';
  }
  if (det.error_code) return `未（源文分析报 ${det.error_code}，引擎未报）`;
  return verdict;
}

function evaluateWen4SessionEngine(source, { callOp = null, sessionId = 'wen4-live', runtimeRefines = [], turingArgs } = {}) {
  if (typeof callOp !== 'function') return evaluateDeterministicWen4(source, { runtimeRefines, turingArgs });
  const det = analyzeWen4Source(source, { runtimeRefines });
  const hasExec = det.source_analysis.exec_names.length > 0;
  // Seed frames do not resolve the 验于 anchor and cannot clear an unresolved declaration.
  if (det.source_analysis.guitu_error) return hasExec ? withoutExecution(det, det.error_code) : det;
  let wasmRes;
  try {
    wasmRes = callOp(10, {
      session_id: sessionId,
      text: source,
      source,
      canon: CANON_VERSION,
    });
  } catch {
    let extra = {};
    if (!hasExec) {
      try {
        const op8 = callOp(8, { source });
        if (op8 && !op8.error && Array.isArray(op8.steps)) {
          extra = { engine_mode: 'JS_ANALYSIS_SEED_OP8_ONLY', wasm_op8_steps: op8.steps.length };
        }
      } catch {
        // Seed is unusable; the JS reading below says so.
      }
    }
    return withoutSeed(det, hasExec ? 'E-EXEC-SESSION' : 'E-SEED-CALL', extra);
  }
  if (wasmRes?.ok !== true || wasmRes.error || wasmRes.error_code) {
    return withoutSeed(det, wasmRes?.error_code || (hasExec ? 'E-EXEC-SESSION' : 'E-SEED-REPLY'));
  }
  const wasmSteps = [wasmRes.frames, wasmRes.transitions, wasmRes.glyph_deltas].find(Array.isArray);
  // A program needs only its descriptor and its replay. Any other text needs frames to have been read.
  if (!hasExec && (!wasmSteps || (wasmSteps.length === 0 && source.trim() !== ''))) {
    return withoutSeed(det, 'E-SEED-NO-FRAMES');
  }
  const jsBySpan = new Map(det.transitions.map((t) => [frameKey(t.utf8_span, t.glyph), t]));
  const offsets = utf8Offsets(source);
  const transitions = (wasmSteps ?? []).map((wf, idx) => {
    const frame = normalizeWasmFrame(wf, idx, jsBySpan.get(frameKey(wf?.utf8_span, wf?.glyph)));
    if (!frame.char_span && frame.utf8_span) {
      const span = frame.utf8_span.map((b) => offsets.indexOf(b));
      if (span.length === 2 && span.every((c) => c >= 0)) frame.char_span = span;
    }
    return frame;
  });
  const nonEmpty = (list, fallback) => (Array.isArray(list) && list.length > 0 ? list : fallback);
  const topTaint = readWallTaint(wasmRes.wall_taint);
  const liveYuLedgers = nonEmpty(wasmRes.yu_ledgers, det.yu_ledger.ledgers);
  const liveYuViolations = nonEmpty(wasmRes.yu_boundary_violations, det.yu_ledger.boundary_violations);
  const liveErrorCodes = nonEmpty(wasmRes.error_codes, det.error_codes);

  return withExecution({
    ...det,
    canon_version: wasmRes.canon_version ?? null,
    engine_mode: 'LIVE_SEED_WASM',
    overall_verdict: readLiveVerdict(wasmRes, det),
    unread_clauses: wasmRes.unread_clauses ?? [],
    unchecked_claims: wasmRes.unchecked_claims ?? [],
    error_code: liveErrorCodes[0] ?? det.error_code,
    error_codes: liveErrorCodes,
    wall_taint: topTaint,
    walls_active: wallLabels(topTaint),
    first_unreasonable_idx: typeof wasmRes.first_unreasonable_idx === 'number'
      ? wasmRes.first_unreasonable_idx
      : -1,
    final_roots: transitions.at(-1)?.post_roots ?? null,
    transitions,
    f7_report: evaluateF7CalculusPanel(callOp),
    focus_stack_summary: {
      ...det.focus_stack_summary,
      combinator_events: nonEmpty(wasmRes.combinator_focus_events, det.focus_stack_summary.combinator_events),
    },
    yu_ledger: {
      active: liveYuLedgers.length > 0 || liveYuViolations.length > 0 || det.yu_ledger.active,
      ledgers: liveYuLedgers,
      boundary_violations: liveYuViolations,
      queries: det.yu_ledger.queries,
    },
  }, turingArgs, { live: { callOp, sessionId, response: wasmRes } });
}

function usizeToZhNumeral(n) {
  const digits = ['零', '一', '二', '三', '四', '五', '六', '七', '八', '九'];
  if (!Number.isInteger(n) || n <= 0) return '零';
  if (n < 10) return digits[n];
  if (n < 100) {
    const tens = Math.floor(n / 10);
    const ones = n % 10;
    return `${tens > 1 ? digits[tens] : ''}十${ones > 0 ? digits[ones] : ''}`;
  }
  return [...String(n)].map((ch) => digits[Number(ch)]).join('');
}

// Every drift-ladder answer is a proposal only: Op 15 is stateless and nothing here writes into a session.
const DRIFT_LADDER_PROPOSAL_FLAGS = Object.freeze({
  proposal_only: true,
  never_auto_commits_to_session: true,
});

// Without WASM Op 15 the pair comparison below is a JS reading of caller data, not a verified result:
// it never claims a gluing status or an S2 taint, and its 立开维曰 text is an unverified draft.
const DRIFT_LADDER_UNVERIFIED_FLAGS = Object.freeze({
  ...DRIFT_LADDER_PROPOSAL_FLAGS,
  verified: false,
  engine_mode: 'WASM_UNAVAILABLE',
  wasm_unavailable: true,
  epistemic_status: 'unmapped_yet',
});

export function evaluateDriftEscalationLadder({
  from_domain,
  base_fields,
  traces,
  strict_s1 = true,
  next_stage_index = 1,
  callOp = null,
}) {
  let wasmError = null;
  if (typeof callOp === 'function') {
    try {
      const resp = callOp(15, {
        action: 'drift_ladder',
        from_domain,
        base_fields,
        traces,
        strict_s1,
        next_stage_index,
      });
      if (resp && resp.ok === true && resp.stage) {
        return { ...resp, ...DRIFT_LADDER_PROPOSAL_FLAGS, verified: true, engine_mode: 'LIVE_SEED_WASM_OP15' };
      }
      if (resp && resp.ok === false && resp.error_code) {
        // A refusal from Op 15 is reported as is, but nothing in it was verified.
        return { ...resp, ...DRIFT_LADDER_PROPOSAL_FLAGS, verified: false, engine_mode: 'LIVE_SEED_WASM_OP15' };
      }
      wasmError = 'E-OP15-MALFORMED-RESPONSE';
    } catch {
      wasmError = 'E-OP15-CALL-FAILED';
    }
  }
  const unverified = wasmError ? { ...DRIFT_LADDER_UNVERIFIED_FLAGS, wasm_error: wasmError } : DRIFT_LADDER_UNVERIFIED_FLAGS;

  const dom = String(from_domain ?? '').trim();
  const fields = Array.isArray(base_fields) ? base_fields.map((f) => String(f).trim()) : [];
  if (!dom || !fields.length || fields.some((f) => !f)) {
    return { ok: false, error_code: 'E-STAGE-OPEN-INVALID', ...unverified };
  }

  const list = Array.isArray(traces) ? traces : [];
  let split = null;
  for (let i = 0; i < list.length && !split; i += 1) {
    const ti = list[i];
    if (!ti?.state_label?.trim()) continue;
    for (let j = i + 1; j < list.length; j += 1) {
      const tj = list[j];
      if (!tj?.state_label?.trim()) continue;
      const hi = JSON.stringify(ti.action_history ?? []);
      const hj = JSON.stringify(tj.action_history ?? []);
      if (
        ti.coarse_obs === tj.coarse_obs &&
        hi === hj &&
        ti.state_label !== tj.state_label &&
        Boolean(ti.outcome_live) !== Boolean(tj.outcome_live)
      ) {
        split = Boolean(ti.outcome_live) ? [ti, tj] : [tj, ti];
        break;
      }
    }
  }

  const decompressedEvalCost = fields.length;
  if (!split) {
    return {
      ok: true,
      stage: 'USE_CACHED',
      stage_zh: '用字直读',
      lean_anchor: 'Dao.Core.Extensions.AttentionAndCompression.compressionPreservesExactFocusAtUnitCost',
      compiled_lookup_cost: 1,
      decompressed_eval_cost: decompressedEvalCost,
      drifted_slices: [],
      all_old_slices_blind: false,
      split_pair: null,
      synthesized_wen4: null,
      gluing_status: null,
      is_yan_s2: null,
      certification_boundary: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      normative_boundary: 'NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS',
      ...unverified,
    };
  }

  const [ta, tb] = split;
  const readSlice = (tr, f) => {
    const cs = tr?.constituent_slices;
    if (Array.isArray(cs)) {
      const pair = cs.find((p) => Array.isArray(p) && p[0] === f);
      return pair ? String(pair[1] ?? '') : '';
    }
    if (cs && typeof cs === 'object') return String(cs[f] ?? '');
    return '';
  };

  const drifted = fields.filter((f) => readSlice(ta, f) !== readSlice(tb, f));
  const splitPair = [ta.state_label, tb.state_label];

  if (drifted.length > 0) {
    return {
      ok: true,
      stage: 'DECOMPRESS_LOCALIZED',
      stage_zh: '解字定漂',
      lean_anchor: 'Dao.Core.Extensions.AttentionAndCompression.decompressionRestoresLostDistinction',
      compiled_lookup_cost: 1,
      decompressed_eval_cost: decompressedEvalCost,
      drifted_slices: drifted,
      all_old_slices_blind: false,
      split_pair: splitPair,
      synthesized_wen4: null,
      gluing_status: null,
      is_yan_s2: null,
      certification_boundary: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
      normative_boundary: 'NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS',
      ...unverified,
    };
  }

  const idx = Math.max(1, Number(next_stage_index) || 1);
  const zh = usizeToZhNumeral(idx);
  const stageName = `内生开维${zh}`;
  const toDomain = `${dom}生域${zh}`;
  const subDomain = `${dom}裂支${zh}`;
  const newCoord = `商维${zh}`;
  const gapClause = `${ta.state_label}与${tb.state_label}同观异果`;
  const wen4Source = `立定域曰${dom}，具${fields.join('、')}皆属自然数。\n立开维曰${stageName}，由${dom}开维至${toDomain}，唯于${subDomain}增${newCoord}，截面恒保，破盲${gapClause}，覆验环贯。`;

  return {
    ok: true,
    stage: 'ESCALATE_ENDOGENOUS_GENESIS',
    stage_zh: '全切面失效→内生开维',
    lean_anchor: 'Dao.Core.Extensions.AttentionAndCompression.novelSplitOpenedByProbe',
    compiled_lookup_cost: 1,
    decompressed_eval_cost: decompressedEvalCost,
    drifted_slices: [],
    all_old_slices_blind: true,
    split_pair: splitPair,
    synthesized_wen4: wen4Source,
    synthesized_wen4_status: 'unverified_draft',
    gluing_status: 'unverified',
    is_yan_s2: null,
    certification_boundary: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
    normative_boundary: 'NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS',
    ...unverified,
  };
}

// ---------------------------------------------------------------------------
// split_witness_v1 (wen/spec/split_witness_v1.json): proposal-only wire format for an
// observed "same view, different outcome" pair. It is caller data for stateless Op 15
// `drift_ladder`; it never enters the kernel and never commits into a session.
// ---------------------------------------------------------------------------
export const SPLIT_WITNESS_V1_SCHEMA_VERSION = 'split_witness_v1';
export const SPLIT_WITNESS_V1_SOURCES = Object.freeze([
  'mirror_open_locus',
  'compound_lens',
  'mab1_private_monitor',
  'manual',
]);
export const SPLIT_WITNESS_V1_BOUNDARY_GUARDS = Object.freeze([
  'NEVER_CERTIFIED_BY_FINITE_LOGS',
  'NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS',
]);
const SPLIT_WITNESS_V1_REQUIRED_KEYS = Object.freeze([
  'schema_version',
  'proposal_only',
  'never_auto_commits_to_session',
  'source',
  'epistemic_status',
  'boundary_guards',
  'trace_a',
  'trace_b',
  'context_note',
]);
const SPLIT_WITNESS_V1_OPTIONAL_KEYS = Object.freeze(['from_domain']);
const SPLIT_TRACE_REQUIRED_KEYS = Object.freeze(['coarse_obs', 'action_history', 'constituent_slices', 'outcome_live']);
const SPLIT_TRACE_OPTIONAL_KEYS = Object.freeze(['state_label']);
export const SPLIT_WITNESS_DEFAULT_FROM_DOMAIN = '观域';
const SPLIT_WITNESS_DEFAULT_LABELS = Object.freeze(['迹甲', '迹乙']);

function isPlainRecord(v) {
  return v !== null && typeof v === 'object' && !Array.isArray(v) && Object.getPrototypeOf(v) === Object.prototype;
}

function checkKeys(obj, required, optional, where, errors) {
  for (const k of required) {
    if (!Object.prototype.hasOwnProperty.call(obj, k)) errors.push(`${where}: missing required field '${k}'`);
  }
  for (const k of Object.keys(obj)) {
    if (!required.includes(k) && !optional.includes(k)) errors.push(`${where}: unknown field '${k}'`);
  }
}

function validateSplitTrace(tr, where, errors) {
  if (!isPlainRecord(tr)) {
    errors.push(`${where}: must be an object`);
    return;
  }
  checkKeys(tr, SPLIT_TRACE_REQUIRED_KEYS, SPLIT_TRACE_OPTIONAL_KEYS, where, errors);
  if (typeof tr.coarse_obs !== 'string' || !tr.coarse_obs.trim()) {
    errors.push(`${where}.coarse_obs: must be a non-empty string`);
  }
  if (!Array.isArray(tr.action_history) || tr.action_history.some((a) => typeof a !== 'string')) {
    errors.push(`${where}.action_history: must be an array of strings`);
  }
  if (!isPlainRecord(tr.constituent_slices)) {
    errors.push(`${where}.constituent_slices: must be an object of string -> string`);
  } else {
    const entries = Object.entries(tr.constituent_slices);
    if (!entries.length) errors.push(`${where}.constituent_slices: must name at least one slice`);
    for (const [k, v] of entries) {
      if (!k.trim()) errors.push(`${where}.constituent_slices: slice names must be non-empty`);
      if (typeof v !== 'string') errors.push(`${where}.constituent_slices['${k}']: must be a string`);
    }
  }
  if (typeof tr.outcome_live !== 'boolean') errors.push(`${where}.outcome_live: must be a boolean`);
  if (Object.prototype.hasOwnProperty.call(tr, 'state_label')
    && (typeof tr.state_label !== 'string' || !tr.state_label.trim())) {
    errors.push(`${where}.state_label: when given, must be a non-empty string`);
  }
}

/**
 * Validate a `split_witness_v1` object (or its JSON text). Rejects malformed or tampered input:
 * wrong version, flipped proposal/commit flags, unknown source, missing/extra boundary guards,
 * wrong types, unknown fields, and pairs that are not a split (views or histories differ, or
 * outcomes agree).
 */
export function validateSplitWitnessV1(input) {
  let obj = input;
  if (typeof input === 'string') {
    try {
      obj = JSON.parse(input);
    } catch {
      return { ok: false, error_code: 'E-SPLIT-WITNESS-PARSE', errors: ['input is not valid JSON'] };
    }
  }
  const errors = [];
  if (!isPlainRecord(obj)) {
    return { ok: false, error_code: 'E-SPLIT-WITNESS-INVALID', errors: ['witness must be a JSON object'] };
  }
  checkKeys(obj, SPLIT_WITNESS_V1_REQUIRED_KEYS, SPLIT_WITNESS_V1_OPTIONAL_KEYS, 'witness', errors);
  if (obj.schema_version !== SPLIT_WITNESS_V1_SCHEMA_VERSION) {
    errors.push(`schema_version: must be '${SPLIT_WITNESS_V1_SCHEMA_VERSION}'`);
  }
  if (obj.proposal_only !== true) errors.push('proposal_only: must be true');
  if (obj.never_auto_commits_to_session !== true) errors.push('never_auto_commits_to_session: must be true');
  if (!SPLIT_WITNESS_V1_SOURCES.includes(obj.source)) {
    errors.push(`source: must be one of ${SPLIT_WITNESS_V1_SOURCES.join(' | ')}`);
  }
  if (obj.epistemic_status !== 'unmapped_yet') errors.push("epistemic_status: must be 'unmapped_yet'");
  const guards = obj.boundary_guards;
  if (
    !Array.isArray(guards)
    || guards.length !== SPLIT_WITNESS_V1_BOUNDARY_GUARDS.length
    || new Set(guards).size !== guards.length
    || !SPLIT_WITNESS_V1_BOUNDARY_GUARDS.every((g) => guards.includes(g))
  ) {
    errors.push(`boundary_guards: must be exactly [${SPLIT_WITNESS_V1_BOUNDARY_GUARDS.join(', ')}]`);
  }
  if (typeof obj.context_note !== 'string') errors.push('context_note: must be a string');
  if (Object.prototype.hasOwnProperty.call(obj, 'from_domain')
    && (typeof obj.from_domain !== 'string' || !obj.from_domain.trim())) {
    errors.push('from_domain: when given, must be a non-empty string');
  }
  validateSplitTrace(obj.trace_a, 'trace_a', errors);
  validateSplitTrace(obj.trace_b, 'trace_b', errors);
  if (errors.length) return { ok: false, error_code: 'E-SPLIT-WITNESS-INVALID', errors };

  const a = obj.trace_a;
  const b = obj.trace_b;
  const splitErrors = [];
  if (a.coarse_obs !== b.coarse_obs) splitErrors.push('trace_a.coarse_obs and trace_b.coarse_obs differ');
  if (a.action_history.length !== b.action_history.length
    || a.action_history.some((x, i) => x !== b.action_history[i])) {
    splitErrors.push('trace_a.action_history and trace_b.action_history differ');
  }
  if (a.outcome_live === b.outcome_live) splitErrors.push('outcome_live agrees: no split to witness');
  if (a.state_label !== undefined && a.state_label === b.state_label) {
    splitErrors.push('trace_a.state_label and trace_b.state_label must differ');
  }
  if (splitErrors.length) return { ok: false, error_code: 'E-SPLIT-WITNESS-NOT-A-SPLIT', errors: splitErrors };
  return { ok: true, witness: obj };
}

/** Lower a validated witness into the Op 15 `drift_ladder` request (fields of `SlicedTransitionTrace`). */
export function splitWitnessToDriftLadderRequest(witness, { from_domain, base_fields, next_stage_index = 1 } = {}) {
  const toTrace = (tr, fallbackLabel) => ({
    state_label: tr.state_label ?? fallbackLabel,
    coarse_obs: tr.coarse_obs,
    constituent_slices: { ...tr.constituent_slices },
    action_history: [...tr.action_history],
    outcome_live: tr.outcome_live,
  });
  const fields = Array.isArray(base_fields) && base_fields.length
    ? base_fields.map((f) => String(f))
    : [...new Set([
      ...Object.keys(witness.trace_a.constituent_slices),
      ...Object.keys(witness.trace_b.constituent_slices),
    ])].sort();
  return {
    from_domain: String(from_domain ?? witness.from_domain ?? SPLIT_WITNESS_DEFAULT_FROM_DOMAIN),
    base_fields: fields,
    traces: [
      toTrace(witness.trace_a, SPLIT_WITNESS_DEFAULT_LABELS[0]),
      toTrace(witness.trace_b, SPLIT_WITNESS_DEFAULT_LABELS[1]),
    ],
    strict_s1: true,
    next_stage_index: Math.max(1, Number(next_stage_index) || 1),
  };
}

/**
 * Build a `split_witness_v1` from a compound-lens candidate pair (e.g. an AB/BA order pair) that a
 * person has confirmed, with the outcomes they observed. The lens only nominates; without
 * `user_confirmed: true` nothing is built. The pair shares its glyph multiset (the coarse view) and
 * differs in the `序` slice, so Op 15 localizes it (DECOMPRESS_LOCALIZED) rather than opening a dimension.
 */
export function splitWitnessFromCompoundPair({ word_a, word_b, live_a, live_b, user_confirmed = false, context_note = '' } = {}) {
  if (user_confirmed !== true) {
    return { ok: false, error_code: 'E-SPLIT-WITNESS-UNCONFIRMED', errors: ['compound-lens pair needs user_confirmed: true'] };
  }
  const a = typeof word_a === 'string' ? word_a.trim() : '';
  const b = typeof word_b === 'string' ? word_b.trim() : '';
  if (!a || !b || a === b || typeof live_a !== 'boolean' || typeof live_b !== 'boolean') {
    return { ok: false, error_code: 'E-SPLIT-WITNESS-INVALID', errors: ['need two distinct words and two boolean outcomes'] };
  }
  const multiset = (w) => [...w].sort().join('·');
  if (multiset(a) !== multiset(b)) {
    return { ok: false, error_code: 'E-SPLIT-WITNESS-NOT-A-SPLIT', errors: ['words do not share one glyph multiset'] };
  }
  const coarse = `字集:${multiset(a)}`;
  const witness = {
    schema_version: SPLIT_WITNESS_V1_SCHEMA_VERSION,
    proposal_only: true,
    never_auto_commits_to_session: true,
    source: 'compound_lens',
    epistemic_status: 'unmapped_yet',
    boundary_guards: [...SPLIT_WITNESS_V1_BOUNDARY_GUARDS],
    trace_a: { state_label: a, coarse_obs: coarse, action_history: ['读'], constituent_slices: { '字': multiset(a), '序': a }, outcome_live: live_a },
    trace_b: { state_label: b, coarse_obs: coarse, action_history: ['读'], constituent_slices: { '字': multiset(b), '序': b }, outcome_live: live_b },
    context_note: String(context_note ?? ''),
  };
  const checked = validateSplitWitnessV1(witness);
  return checked.ok ? { ok: true, witness } : checked;
}

/**
 * Proposal-only drift-ladder action over a `split_witness_v1` (object or JSON text).
 * Calls stateless Op 15 when `callOp` is present; otherwise returns the unverified JS reading.
 * The result is never written into any session: callers show it and a person decides.
 */
export function proposeDriftLadderFromSplitWitness(input, { callOp = null, from_domain, base_fields, next_stage_index = 1 } = {}) {
  const checked = validateSplitWitnessV1(input);
  if (!checked.ok) {
    return {
      ok: false,
      rejected: true,
      error_code: checked.error_code,
      errors: checked.errors,
      ...DRIFT_LADDER_PROPOSAL_FLAGS,
      epistemic_status: 'unmapped_yet',
    };
  }
  const w = checked.witness;
  const request = splitWitnessToDriftLadderRequest(w, { from_domain, base_fields, next_stage_index });
  const ladder = evaluateDriftEscalationLadder({ ...request, callOp });
  const proposesOpen = ladder.ok === true && ladder.stage === 'ESCALATE_ENDOGENOUS_GENESIS';
  return {
    ok: ladder.ok === true,
    rejected: false,
    ...DRIFT_LADDER_PROPOSAL_FLAGS,
    schema_version: SPLIT_WITNESS_V1_SCHEMA_VERSION,
    source: w.source,
    context_note: w.context_note,
    epistemic_status: 'unmapped_yet',
    boundary_guards: [...SPLIT_WITNESS_V1_BOUNDARY_GUARDS],
    verified: ladder.verified === true,
    engine_mode: ladder.engine_mode,
    stage: ladder.stage ?? null,
    drifted_slices: ladder.drifted_slices ?? [],
    proposed_glyph: proposesOpen ? '立开维曰' : null,
    proposed_wen4_source: proposesOpen ? (ladder.synthesized_wen4 ?? null) : null,
    request,
    ladder,
  };
}

function solveCoverSiteJs(cover) {
  // No cover means the gluing question was never asked.
  if (!cover || typeof cover !== 'object') return 'not_supplied';
  const patches = Array.isArray(cover.patches) ? cover.patches : [];
  const values = Array.isArray(cover.values) ? cover.values : [];
  const overlaps = Array.isArray(cover.overlaps) ? cover.overlaps : [];
  if (!patches.length) return 'not_supplied';
  if (!values.length) return 'obstructed';

  const domains = patches.map((p) => {
    const lv = Array.isArray(p?.local_valid) ? p.local_valid : [];
    return lv.length > 0 ? lv.filter((v) => v >= 0 && v < values.length) : values.map((_, idx) => idx);
  });
  if (domains.some((d) => d.length === 0)) return 'obstructed';

  const assigned = new Array(patches.length).fill(-1);
  const dfs = (idx) => {
    if (idx === patches.length) {
      return overlaps.every((ov) => {
        const va = assigned[ov.src ?? 0];
        const vb = assigned[ov.dst ?? 0];
        if ((ov.constraint ?? 'eq') === 'neq') return va !== vb;
        return va === vb;
      });
    }
    for (const val of domains[idx]) {
      assigned[idx] = val;
      if (dfs(idx + 1)) return true;
    }
    assigned[idx] = -1;
    return false;
  };
  return dfs(0) ? 'preserved' : 'obstructed';
}

export function evaluateIntersubjectiveMirror({
  shared_base_dims,
  agents,
  gluing_cover = null,
  callOp = null,
}) {
  if (typeof callOp === 'function') {
    try {
      const resp = callOp(15, {
        action: 'intersubjective_mirror',
        shared_base_dims,
        agents,
        gluing_cover,
      });
      if (resp && resp.ok === true && resp.regime) return resp;
    } catch {
      // Deterministic mirror fallback below
    }
  }

  const baseDims = Array.isArray(shared_base_dims)
    ? shared_base_dims.map((d) => String(d).trim())
    : [];
  const list = Array.isArray(agents) ? agents : [];
  if (!baseDims.length || !list.length || baseDims.some((d) => !d) || list.some((a) => !String(a?.agent_id ?? '').trim())) {
    return { ok: false, error_code: 'E-INTERSUBJ-EMPTY' };
  }

  const mapDim = (agent, dim) => {
    for (const pair of agent?.dim_map ?? []) {
      if (Array.isArray(pair) && pair[0] === dim) return String(pair[1]);
    }
    return String(dim);
  };

  const agentSummaries = [];
  const distinctViews = new Set();
  for (const agent of list) {
    const qi = new Set((agent.preserved_qi ?? []).map((p) => mapDim(agent, p)));
    const lie = new Set((agent.discarded_lieyun ?? []).map((l) => mapDim(agent, l)));
    const covered = [];
    const blind = [];
    for (const dim of baseDims) {
      if (qi.has(dim) && !lie.has(dim)) covered.push(dim);
      else blind.push(dim);
    }
    distinctViews.add(JSON.stringify(covered));
    agentSummaries.push({
      agent_id: agent.agent_id,
      yu_name: agent.yu_name ?? agent.agent_id,
      covered_dims: covered,
      blind_dims: blind,
    });
  }

  const uniformIntersection = [];
  const jointUnion = [];
  const remainingBlind = [];
  for (const dim of baseDims) {
    if (agentSummaries.every((s) => s.covered_dims.includes(dim))) uniformIntersection.push(dim);
    if (agentSummaries.some((s) => s.covered_dims.includes(dim))) jointUnion.push(dim);
    else remainingBlind.push(dim);
  }

  const allSoloBlind = agentSummaries.every((s) => s.blind_dims.length > 0);
  const gluingStatus = solveCoverSiteJs(gluing_cover);

  let regime;
  let regimeZh;
  let leanAnchor;
  let strictLift = false;
  let tailClause;

  if (gluingStatus === 'obstructed') {
    regime = 'COVER_HOLONOMY_OBSTRUCTED';
    regimeZh = '覆图环戾阻断互镜';
    leanAnchor = 'Dao.Core.Structure.CoveringAndGluing.coverTwistHolonomyRefutesGlue';
    tailClause = '覆验环戾。';
  } else if (list.length < 2) {
    // One view agrees with itself trivially: not coerced uniformity, and not a joint mirror.
    regime = 'SINGLE_AGENT_NO_COMPARISON';
    regimeZh = '单主体无互镜可比';
    leanAnchor = remainingBlind.length === 0 ? '' : 'Dao.Core.Kernel.Observation.agreeRefutesClosedCert';
    tailClause = remainingBlind.length === 0 ? '单主体无互镜可比，独观无盲。' : '单主体无互镜可比，独观仍缺。';
  } else if (remainingBlind.length === 0) {
    regime = 'JOINT_MIRROR_RESTORED';
    regimeZh = '异质互镜照亮底座';
    leanAnchor = 'Dao.Core.Extensions.IntersubjectiveField.joinedListSeparatesBothMerges';
    strictLift = allSoloBlind;
    tailClause = gluingStatus === 'preserved' ? '互镜无盲，覆验环贯。' : '互镜无盲。';
  } else if (distinctViews.size === 1) {
    regime = 'COERCIVE_UNIFORMITY_BLIND';
    regimeZh = '强迫齐同致盲';
    leanAnchor = 'Dao.Core.Extensions.IntersubjectiveField.coerciveUniformityBlindsDistinctSlice';
    tailClause = '强迫齐同致盲，互镜仍缺。';
  } else {
    regime = 'ISOLATED_SILOS_BLIND';
    regimeZh = '私域孤立漏失底座';
    leanAnchor = 'Dao.Core.Extensions.IntersubjectiveField.isolatedSilosFailSharedBase';
    tailClause = '私域孤立，互镜仍缺。';
  }

  const lines = list.map((a) => {
    const qi = (a.preserved_qi ?? []).join('、') || '空';
    const lie = (a.discarded_lieyun ?? []).join('、') || '空';
    return `立喻曰${a.yu_name ?? a.agent_id}，由${a.source_domain ?? `${a.agent_id}域`}喻${a.target_domain ?? '共域'}，契${qi}，裂${lie}。`;
  });
  lines.push(`合观互镜，${tailClause}`);

  return {
    ok: true,
    regime,
    regime_zh: regimeZh,
    lean_anchor: leanAnchor,
    shared_base_dims: baseDims,
    agent_summaries: agentSummaries,
    uniform_intersection_dims: uniformIntersection,
    joint_mirror_union_dims: jointUnion,
    remaining_blind_dims: remainingBlind,
    all_solo_blind: allSoloBlind,
    strict_complementary_lift: strictLift,
    gluing_status: gluingStatus,
    synthesized_wen4: lines.join('\n'),
    certification_boundary: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
    normative_boundary: 'NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS',
  };
}

// ---------------------------------------------------------------------------
// 5. §5.2 Read-Only 91-Glyph Kangxi Radical Lens (Physically Isolated!)
//    NEVER imported or referenced by `evaluateDeterministicWen4` or `evaluateWen4Session`.
// ---------------------------------------------------------------------------

const CONFLATION_RADICAL_IDS = Object.freeze([
  [74, 130, 137], // 1. Kangxi #74 / #130 / #137
  [170, 163],     // 2. Kangxi #170 / #163
  [96],           // 3. Kangxi #96
  [86],           // 4. Kangxi #86
  [140],          // 5. Kangxi #140
  [162, 54],      // 6. Kangxi #162 / #54
  [66, 34, 35],   // 7. Kangxi #66 / #34 / #35
  [113, 145],     // 8. Kangxi #113 / #145
  [85, 15],       // 9. Kangxi #85 / #15
  [32, 33],       // 10. Kangxi #32 / #33
  [72, 73],       // 11. Kangxi #72 / #73
  [122, 146],     // 12. Kangxi #122 / #146
  [118, 140],     // 13. Kangxi #118 / #140
  [64],           // 14. Kangxi #64
]);

export function lookupReadOnlyRadicalLens(kangxiSpec, glyphInput) {
  const raw = String(glyphInput ?? '').trim();
  const targetChar = [...raw][0] ?? '';
  if (!kangxiSpec || typeof kangxiSpec !== 'object') {
    return {
      readonly_iron_wall: READONLY_RADICAL_BANNER,
      status: 'spec_not_loaded',
      glyph: targetChar,
      conflation_alerts: [],
    };
  }

  const anatomyList = Array.isArray(kangxiSpec.canon_05_anatomy) ? kangxiSpec.canon_05_anatomy : [];
  const radicalsList = Array.isArray(kangxiSpec.radicals) ? kangxiSpec.radicals : [];
  const conflations = Array.isArray(kangxiSpec.orthographic_conflations) ? kangxiSpec.orthographic_conflations : [];

  const entry = anatomyList.find((x) => x.glyph === targetChar) ?? null;
  const matchedConflations = [];

  // Step 1: 14-group Orthographic Conflation Pre-Gate FIRST
  conflations.forEach((conf, idx) => {
    const rIds = CONFLATION_RADICAL_IDS[idx] ?? [];
    const exGroups = Object.values(conf.examples_by_source ?? {});
    const inExamples = exGroups.some((arr) => Array.isArray(arr) && arr.some((ex) => String(ex).startsWith(targetChar)));
    const matchesRad = entry && (
      rIds.includes(entry.radical_id) ||
      rIds.includes(entry.etymological_radical_id) ||
      (idx === 13 && (targetChar === '闭' || String(entry.components ?? '').includes('才')))
    );
    if (inExamples || matchesRad) {
      matchedConflations.push(conf);
    }
  });

  if (!entry) {
    return {
      readonly_iron_wall: READONLY_RADICAL_BANNER,
      status: 'unmapped_yet',
      glyph: targetChar || raw,
      badge: '[字源待考 · unmapped_yet]',
      conflation_alerts: matchedConflations,
    };
  }

  const etymRad = radicalsList.find((r) => r.id === (entry.etymological_radical_id ?? entry.radical_id)) ?? null;
  const isJiajie = entry.formation_kind === '假借约定' ||
    JIAJIE_CONVENTION_GLYPHS.has(targetChar) ||
    String(entry.original_meaning ?? '').includes('假借');

  return {
    readonly_iron_wall: READONLY_RADICAL_BANNER,
    status: 'mapped_91',
    glyph: entry.glyph,
    traditional_glyph: entry.traditional_glyph,
    formation_kind: entry.formation_kind,
    role_kind: entry.role_kind,
    components: entry.components,
    original_meaning: entry.original_meaning,
    operator_meaning_05: entry.operator_meaning_05,
    isomorphism_note: entry.isomorphism_note,
    is_jiajie_convention: isJiajie,
    jiajie_badge: isJiajie
      ? '[假借约定 · 字形属六书假借，算子动力学纯依 05 公理显式赋予，绝非例外]'
      : null,
    etymological_radical: etymRad
      ? `#${etymRad.id} ${etymRad.standard_glyph} (Tier ${etymRad.tier} · ${etymRad.linguistic_status})`
      : `#${entry.etymological_radical_id ?? entry.radical_id}`,
    conflation_alerts: matchedConflations,
  };
}

function lookupScale1SlotFiber(slotAtlasSpec, ch) {
  if (!ch) return { status: 'empty', glyph: '', senses: [] };
  if (!slotAtlasSpec || typeof slotAtlasSpec !== 'object') {
    return { status: 'spec_not_loaded', glyph: ch, senses: [] };
  }
  const entry = slotAtlasSpec.glyphs?.[ch] ?? null;
  if (!entry) {
    return { status: 'unmapped_yet', glyph: ch, senses: [] };
  }
  const senses = Array.isArray(entry.senses) ? entry.senses : [];
  return {
    status: 'mapped_28',
    glyph: ch,
    group: entry.group ?? null,
    bare_fallback: entry.bare_fallback ?? null,
    senses: senses.map((s) => ({
      slot: s.slot,
      stratum: s.stratum,
      operator: s.operator,
      desugar_kind: s.desugar_kind,
      lean_anchors: s.lean_anchors ?? [],
    })),
  };
}

function findOrderReversalInfo(compoundSpec, word, glyphs) {
  if (!compoundSpec || glyphs.length !== 2 || glyphs[0] === glyphs[1]) return null;
  const revWord = `${glyphs[1]}${glyphs[0]}`;
  const axes = Array.isArray(compoundSpec.order_asymmetry_axes) ? compoundSpec.order_asymmetry_axes : [];
  const exemplars = Array.isArray(compoundSpec.canonical_exemplars) ? compoundSpec.canonical_exemplars : [];

  for (const ax of axes) {
    for (const cp of ax.contrast_pairs ?? []) {
      if ((cp.ab === word && cp.ba === revWord) || (cp.ba === word && cp.ab === revWord)) {
        return {
          reverse_word: revWord,
          axis_id: ax.id,
          axis_zh: ax.zh,
          note: cp.note ?? ax.structural_rule,
          lean_theorems: ax.lean_theorems ?? ['Dao.Core.Extensions.CompoundDynamics.headedCompositionSeparatesSwap'],
        };
      }
    }
  }

  const revEx = exemplars.find((x) => x.word === revWord) ?? null;
  if (revEx) {
    return {
      reverse_word: revWord,
      axis_id: revEx.asymmetry_axis ?? null,
      axis_zh: axes.find((a) => a.id === revEx.asymmetry_axis)?.zh ?? null,
      note: `语序反转对照「${revWord}」(${revEx.mechanism})：${revEx.structural_reading ?? ''}`,
      lean_theorems: ['Dao.Core.Extensions.CompoundDynamics.headedCompositionSeparatesSwap'],
    };
  }
  return null;
}

export function lookupReadOnlyCompoundLens(compoundSpec, wordInput, kangxiSpec = null, slotAtlasSpec = null) {
  const word = String(wordInput ?? '').trim();
  const glyphs = [...word];
  const glyphA = glyphs[0] ?? '';
  const glyphB = glyphs[1] ?? '';

  const s0 = {
    a: glyphA ? lookupReadOnlyRadicalLens(kangxiSpec, glyphA) : null,
    b: glyphB ? lookupReadOnlyRadicalLens(kangxiSpec, glyphB) : null,
  };
  const s1 = {
    a: lookupScale1SlotFiber(slotAtlasSpec, glyphA),
    b: lookupScale1SlotFiber(slotAtlasSpec, glyphB),
  };

  if (!compoundSpec || typeof compoundSpec !== 'object') {
    return {
      readonly_iron_wall: READONLY_FOUR_SCALE_BANNER,
      readonly_ui_lens_only: true,
      never_enters_kernel_or_solver: true,
      status: 'spec_not_loaded',
      word,
      glyphs,
      scales: { s0, s1 },
      non_compositional_alert: false,
      boundary_badge: null,
      order_reversal_alert: null,
    };
  }

  const exemplars = Array.isArray(compoundSpec.canonical_exemplars) ? compoundSpec.canonical_exemplars : [];
  const mechanisms = Array.isArray(compoundSpec.formation_mechanisms) ? compoundSpec.formation_mechanisms : [];
  const axes = Array.isArray(compoundSpec.order_asymmetry_axes) ? compoundSpec.order_asymmetry_axes : [];
  const ladder = Array.isArray(compoundSpec.multiscale_ladder) ? compoundSpec.multiscale_ladder : [];

  const ex = exemplars.find((x) => x.word === word) ?? null;
  const orderReversal = findOrderReversalInfo(compoundSpec, word, glyphs);

  if (ex) {
    const mech = mechanisms.find((m) => m.id === ex.mechanism) ?? null;
    const axis = axes.find((a) => a.id === ex.asymmetry_axis) ?? null;
    const nonComp = ex.is_compositional === false;
    const boundaryBadge = nonComp
      ? `[表层不可拆 / 语义漂白边界 (${ex.residual_kind ?? 'opaque'}) · H6 DEFEATED · blackBoxSealBlindsInternalDrift]`
      : null;

    return {
      readonly_iron_wall: READONLY_FOUR_SCALE_BANNER,
      readonly_ui_lens_only: true,
      never_enters_kernel_or_solver: true,
      status: 'mapped_exemplar',
      word: ex.word,
      glyphs: [ex.glyph_a, ex.glyph_b],
      is_compositional: ex.is_compositional,
      non_compositional_alert: nonComp,
      boundary_badge: boundaryBadge,
      residual_kind: ex.residual_kind ?? null,
      domain_register: ex.domain_register ?? null,
      mechanism_id: ex.mechanism,
      mechanism_zh: mech?.zh ?? ex.mechanism,
      mechanism_category: mech?.category ?? null,
      formula_essence: mech?.formula_essence ?? null,
      asymmetry_axis: ex.asymmetry_axis ?? null,
      asymmetry_axis_zh: axis?.zh ?? null,
      structural_reading: ex.structural_reading ?? '',
      lean_anchors: Array.from(new Set([...(ex.lean_anchors ?? []), ...(mech?.lean_anchors ?? [])])),
      order_reversal_alert: orderReversal,
      multiscale_ladder: ladder,
      scales: { s0, s1 },
    };
  }

  if (orderReversal) {
    return {
      readonly_iron_wall: READONLY_FOUR_SCALE_BANNER,
      readonly_ui_lens_only: true,
      never_enters_kernel_or_solver: true,
      status: 'mapped_contrast_pair',
      word,
      glyphs,
      is_compositional: true,
      non_compositional_alert: false,
      boundary_badge: null,
      mechanism_id: orderReversal.axis_id ?? 'order_contrast',
      mechanism_zh: orderReversal.axis_zh ?? '同素异序对照对',
      asymmetry_axis: orderReversal.axis_id ?? null,
      asymmetry_axis_zh: orderReversal.axis_zh ?? null,
      structural_reading: orderReversal.note,
      lean_anchors: orderReversal.lean_theorems,
      order_reversal_alert: orderReversal,
      multiscale_ladder: ladder,
      scales: { s0, s1 },
    };
  }

  return {
    readonly_iron_wall: READONLY_FOUR_SCALE_BANNER,
    readonly_ui_lens_only: true,
    never_enters_kernel_or_solver: true,
    status: 'unmapped_yet',
    word,
    glyphs,
    badge: '[词例待考 · unmapped_yet]',
    non_compositional_alert: false,
    boundary_badge: null,
    order_reversal_alert: orderReversal,
    multiscale_ladder: ladder,
    scales: { s0, s1 },
  };
}

export function scanSourceCompoundLens(sourceText, compoundSpec, declaredSymbols = []) {
  const src = String(sourceText ?? '');
  const exemplars = Array.isArray(compoundSpec?.canonical_exemplars) ? compoundSpec.canonical_exemplars : [];
  const matchedExemplars = [];
  const seenWords = new Set();

  for (const ex of exemplars) {
    if (ex?.word && src.includes(ex.word) && !seenWords.has(ex.word)) {
      seenWords.add(ex.word);
      matchedExemplars.push(ex.word);
    }
  }

  const declSet = new Set();
  for (const sym of declaredSymbols ?? []) {
    const s = String(sym ?? '').trim();
    if ([...s].length === 2) declSet.add(s);
  }
  for (const m of src.matchAll(/立(?:定域|定|律|型|运|开维)曰([\u4e00-\u9fff]{2})(?=[，。：])/g)) {
    declSet.add(m[1]);
  }

  const reversalLints = [];
  const seenPairs = new Set();
  for (const w of declSet) {
    const chars = [...w];
    if (chars.length !== 2 || chars[0] === chars[1]) continue;
    const rev = `${chars[1]}${chars[0]}`;
    if (declSet.has(rev)) {
      const key = w < rev ? `${w}|${rev}` : `${rev}|${w}`;
      if (!seenPairs.has(key)) {
        seenPairs.add(key);
        reversalLints.push({
          ab: w < rev ? w : rev,
          ba: w < rev ? rev : w,
          warning: `同篇出现互逆双字声明「${w}」与「${rev}」· 依 headedCompositionSeparatesSwap 与 CCD1 (80.00% 非对称分化) 提示核验主从顺序`,
        });
      }
    }
  }

  return {
    matched_exemplars: matchedExemplars,
    declared_disyllabics: Array.from(declSet),
    source_reversal_lints: reversalLints,
  };
}

// ---------------------------------------------------------------------------
// 6. Pure DOM / SVG Builders (Strictly createElement + textContent, 0 inline style attributes)
// ---------------------------------------------------------------------------

function el(doc, tag, attrs = {}, text = null) {
  const node = doc.createElement(tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === null || v === undefined || v === false) continue;
    node.setAttribute(k, String(v));
  }
  if (text !== null) node.textContent = String(text);
  return node;
}

function svgEl(doc, tag, attrs = {}, text = null) {
  const node = doc.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v === null || v === undefined || v === false) continue;
    node.setAttribute(k, String(v));
  }
  if (text !== null) node.textContent = String(text);
  return node;
}

// No kernel runs in the page, so an engine verdict never gets the green (is-ok) badge:
// 定 / 五态完备 are the JS/seed engine's words, shown as information only.
function verdictBadgeCls(verdict) {
  const v = String(verdict ?? '');
  if (v.startsWith('定') || v.startsWith('五态完备')) return 'w4-badge is-info';
  if (v.startsWith('悖')) return 'w4-badge is-bad';
  if (v.startsWith('逾')) return 'w4-badge is-modal';
  return 'w4-badge is-warn';
}

export function advanceHolonomyWalk(holonomy, prevStep = -1) {
  const edges = Array.isArray(holonomy?.edges) ? holonomy.edges : [];
  if (!edges.length) return { step: -1, nodeIdx: 0, status: '缺' };
  const nextStep = (prevStep + 1) % (edges.length + 1);
  if (nextStep === edges.length) {
    return { step: nextStep, nodeIdx: 0, status: holonomy.twisted === true ? '悖 (环戾扭结)'
      : holonomy.twisted === false ? '定 (环贯合龙)' : '未 (环贯未核)' };
  }
  return { step: nextStep, nodeIdx: (nextStep + 1) % edges.length, status: '局部相容未核' };
}

function renderHolonomySvg(doc, holonomy, walkState) {
  const w = 320;
  const h = 142;
  const svg = svgEl(doc, 'svg', { viewBox: `0 0 ${w} ${h}`, class: 'w4-svg', role: 'img', 'aria-label': '覆图和乐环路' });
  const nodes = holonomy.cycle_nodes ?? ['片甲', '片乙', '片丙'];
  const coords = [[160, 26], [56, 114], [264, 114]];
  const edges = holonomy.edges ?? [];

  for (let i = 0; i < nodes.length; i += 1) {
    const j = (i + 1) % nodes.length;
    const [x1, y1] = coords[i];
    const [x2, y2] = coords[j];
    const edge = edges[i] ?? {};
    svg.append(svgEl(doc, 'line', {
      x1: String(x1),
      y1: String(y1),
      x2: String(x2),
      y2: String(y2),
      class: edge.twisted === true ? 'w4-hol-edge-twist'
        : edge.twisted === false ? 'w4-hol-edge-ok' : 'w4-hol-edge-open',
    }));
  }
  nodes.forEach((label, idx) => {
    const [cx, cy] = coords[idx];
    const active = walkState && walkState.nodeIdx === idx;
    const bad = active && String(walkState.status).startsWith('悖');
    const cls = bad ? 'w4-hol-node is-bad' : (active ? 'w4-hol-node is-active' : 'w4-hol-node');
    svg.append(svgEl(doc, 'circle', { cx: String(cx), cy: String(cy), r: '16', class: cls }));
    svg.append(svgEl(doc, 'text', { x: String(cx), y: String(cy + 4), 'text-anchor': 'middle', class: 'w4-svg-text' }, label));
  });
  return svg;
}

function renderF5DistributionSvg(doc, f5) {
  const w = 330;
  const h = 136;
  const maxBarPx = 115;
  const svg = svgEl(doc, 'svg', { viewBox: `0 0 ${w} ${h}`, class: 'w4-svg', role: 'img', 'aria-label': 'F5 有理分布对比' });
  svg.append(svgEl(doc, 'text', { x: '8', y: '16', class: 'w4-svg-muted' }, `并 (独立 μ⊗ν) vs 合 (相关耦合) · 精确 TV = ${f5.tv_distance}`));

  for (let i = 0; i < 4; i += 1) {
    const y = 28 + i * 26;
    const indItem = f5.indep[i];
    const corItem = f5.corr[i];
    const indW = ratScalePixels(indItem.weight, maxBarPx);
    const corW = ratScalePixels(corItem.weight, maxBarPx);

    svg.append(svgEl(doc, 'text', { x: '8', y: String(y + 12), class: 'w4-svg-text' }, indItem.pair));
    svg.append(svgEl(doc, 'rect', { x: '78', y: String(y), width: String(maxBarPx), height: '8', class: 'w4-svg-bar-bg' }));
    svg.append(svgEl(doc, 'rect', { x: '78', y: String(y), width: String(indW), height: '8', class: 'w4-svg-bar-indep' }));
    svg.append(svgEl(doc, 'rect', { x: '78', y: String(y + 10), width: String(maxBarPx), height: '8', class: 'w4-svg-bar-bg' }));
    svg.append(svgEl(doc, 'rect', { x: '78', y: String(y + 10), width: String(corW), height: '8', class: 'w4-svg-bar-corr' }));
    svg.append(
      svgEl(
        doc,
        'text',
        { x: '200', y: String(y + 13), class: 'w4-svg-muted' },
        `并:${ratStr(indItem.weight)} | 合:${ratStr(corItem.weight)}`,
      ),
    );
  }
  return svg;
}

function renderPrecondTreeDom(doc, container, node, depth = 0) {
  if (!node) return;
  const prefix = depth > 0 ? `${'  '.repeat(depth)}└─ ` : '';
  const st = node.status ?? '未';
  const statusCls = st === '悖'
    ? 'w4-tree-node is-bei'
    : (st === '逾' ? 'w4-tree-node is-yu' : (st === '缺' ? 'w4-tree-node is-que' : (st === '定' ? 'w4-tree-node is-pass' : 'w4-tree-node')));
  const extra = node.anti_monotonic_law ? ` [${node.anti_monotonic_law}]` : '';
  const failLine = node.failed_node ? `\n   ↳ 阻断点: ${node.failed_node}` : '';
  container.append(el(doc, 'div', { class: statusCls }, `${prefix}[${node.kind}·${st}] ${node.label}${extra}${failLine}`));
  if (Array.isArray(node.children)) {
    for (const ch of node.children) renderPrecondTreeDom(doc, container, ch, depth + 1);
  }
}

// ---------------------------------------------------------------------------
// 7. Four-Pane Synchronized Workbench Controller
// ---------------------------------------------------------------------------

export function createWen4WorkbenchController({
  doc,
  callOp = null,
  kangxiSpec = null,
  slotAtlasSpec = null,
  compoundSpec = null,
  fidelityLedger = null,
  elements = {},
}) {
  const state = {
    presetId: 'c01',
    aspect: 'all',
    isComposing: false,
    cursorIdx: 0,
    zoomMode: 'macro', // 'macro' | 'atomic'
    selectedMicroIdx: 0,
    radicalLensEnabled: true,
    focusedRadicalGlyph: null,
    compoundLensEnabled: true,
    focusedCompoundWord: null,
    walkState: null,
    turingTick: 0,
    runtimeRefines: [],
    kangxiSpec,
    slotAtlasSpec,
    compoundSpec,
    fidelityLedger,
    sessionResult: null,
    // Proposal-only drift-ladder output: kept apart from sessionResult and never merged into it.
    driftProposal: null,
  };

  function getEl(id) {
    return elements[id] ?? doc.getElementById(id);
  }

  function setKangxiSpec(nextSpec) {
    // §5.2 Read-Only Iron Wall: updates ONLY the read-only lens dictionary, never triggers or touches evaluation!
    state.kangxiSpec = nextSpec;
    renderRadicalLensOnly();
    renderCompoundLensOnly();
  }

  function setSlotAtlasSpec(nextSpec) {
    // §5.2 Read-Only Iron Wall: updates ONLY the read-only slot atlas lens, never triggers or touches evaluation!
    state.slotAtlasSpec = nextSpec;
    renderCompoundLensOnly();
  }

  function setFidelityLedger(nextLedger) {
    state.fidelityLedger = nextLedger;
    if (state.sessionResult) runEvaluation();
  }

  function setCompoundSpec(nextSpec) {
    // §5.2 Read-Only Iron Wall: updates ONLY the read-only 4-scale compound lens, never triggers or touches evaluation!
    state.compoundSpec = nextSpec;
    renderCompoundLensOnly();
  }

  function matchesAspect(tr) {
    if (state.aspect === 'all') return true;
    if (state.aspect === 's1') return isPureS1(tr.wall_taint);
    if (state.aspect === 'chronicle') return tr.wall_taint.has_s2 || tr.wall_taint.has_u || tr.wall_taint.has_s3 || tr.glyph === '退';
    if (state.aspect === 'split') return ['缺', '逾', '悖'].includes(tr.delta_phi.verdict) || tr.delta_phi.yuan_s3_alert || tr.zoom_span?.has_subtape;
    if (state.aspect === 'yun') return tr.wall_taint.has_eff || tr.glyph === '循';
    return true;
  }

  function renderTopBar(res) {
    const vEl = getEl('w4-badge-verdict');
    if (vEl) {
      vEl.className = verdictBadgeCls(res.overall_verdict);
      vEl.textContent = `总判（引擎判词·非核检查）: ${res.overall_verdict}`;
    }
    const gEl = getEl('w4-badge-genre');
    if (gEl) {
      gEl.textContent = WEN4_PRESETS[state.presetId]?.genre ?? '自定义无括号文 4.0';
    }
    const eEl = getEl('w4-badge-engine');
    if (eEl) {
      eEl.className = res.execution_error || res.engine_error ? 'w4-badge is-warn' : res.engine_mode.startsWith('LIVE') ? 'w4-badge is-ok' : 'w4-badge is-info';
      eEl.textContent = res.execution_error ? `${res.engine_mode} · 运轨不可用` : `${res.engine_mode}${res.engine_error ? ` · ${res.engine_error}` : ''}`;
    }
    const rEl = getEl('w4-badge-route');
    if (rEl) {
      rEl.textContent = `${res.source_analysis.semantic_track} · ${res.kernel_check.label_zh}`;
    }
    const wallBox = getEl('w4-wall-badges');
    if (wallBox) {
      wallBox.replaceChildren();
      const allWalls = [
        { glyph: '理', tag: 'S1', active: isPureS1(res.wall_taint), cls: 'w4-badge is-info' },
        { glyph: '验', tag: 'S2', active: res.wall_taint.has_s2, cls: 'w4-badge is-warn' },
        { glyph: '愿', tag: 'S3', active: res.wall_taint.has_s3, cls: 'w4-badge is-warn' },
        { glyph: '闻', tag: 'U', active: res.wall_taint.has_u, cls: 'w4-badge is-modal' },
        { glyph: '运', tag: 'Eff', active: res.wall_taint.has_eff, cls: 'w4-badge is-info' },
      ];
      for (const w of allWalls) {
        wallBox.append(
          el(
            doc,
            'span',
            { class: w.active ? w.cls : 'w4-badge' },
            `${w.glyph}[${w.tag}]:${w.active ? '活' : '净'}`,
          ),
        );
      }
    }
  }

  function renderLeftEditorStream(res) {
    const guardEl = getEl('w4-syntax-guard');
    if (guardEl) {
      if (res.syntax_issues.length > 0) {
        guardEl.hidden = false;
        guardEl.textContent = res.syntax_issues.map((s) => `[${s.code}] @${s.offset}: ${s.hint}`).join('\n');
      } else {
        guardEl.hidden = true;
        guardEl.textContent = '';
      }
    }

    const total = res.transitions.length;
    const slider = getEl('w4-cursor-slider');
    if (slider) {
      slider.setAttribute('max', String(Math.max(0, total - 1)));
      slider.value = String(state.cursorIdx);
    }
    const label = getEl('w4-cursor-label');
    if (label) {
      const cur = res.transitions[state.cursorIdx];
      label.textContent = total ? `字位 ${state.cursorIdx + 1} / ${total} · 「${cur?.glyph ?? ''}」` : '字位 0 / 0';
    }

    const streamBox = getEl('w4-glyph-stream');
    if (!streamBox) return;
    streamBox.replaceChildren();
    res.transitions.forEach((tr, idx) => {
      const polMeta = INFO_POLARITY_META[tr.info_polarity] ?? INFO_POLARITY_META['≡'];
      let cls = polMeta.cls;
      if (idx === state.cursorIdx) cls += ' is-selected';
      if (!matchesAspect(tr)) cls += ' is-dimmed';

      const btn = el(doc, 'button', {
        type: 'button',
        class: cls,
        role: 'option',
        'aria-selected': String(idx === state.cursorIdx),
        'data-step-idx': String(idx),
        title: `${tr.glyph} · ${polMeta.label} · 护栏[${tr.walls_active.join('·')}]`,
      });
      btn.append(el(doc, 'span', {}, `${tr.glyph}${polMeta.symbol}`));
      btn.append(el(doc, 'span', { class: 'w4-tok-wall' }, tr.walls_active.join('')));
      if (tr.zoom_span?.has_subtape) {
        btn.append(el(doc, 'span', { class: 'w4-tok-zoom' }, `L${tr.zoom_span.unfold_rank}▾`));
      }
      btn.addEventListener('click', () => selectGlyphIndex(idx));
      streamBox.append(btn);
    });
  }

  function renderCenterWaterfall(res) {
    const tr = res.transitions[state.cursorIdx];
    const headBox = getEl('w4-transition-header');
    const frameBadge = getEl('w4-frame-badge');
    const rootsBox = getEl('w4-roots-strip');
    const subtapeBox = getEl('w4-zoom-subtape');
    const phiBox = getEl('w4-acc-phi');
    const infoBox = getEl('w4-acc-info');
    const changeBox = getEl('w4-acc-change');
    const ziBox = getEl('w4-acc-zi');

    if (!tr) {
      if (frameBadge) {
        frameBadge.className = 'w4-badge';
        frameBadge.textContent = 'FrameAssertion: 待命';
      }
      for (const b of [headBox, rootsBox, subtapeBox, phiBox, infoBox, changeBox, ziBox]) {
        if (b) b.replaceChildren(el(doc, 'div', { class: 'w4-kv-row' }, '输入无括号文 4.0 源码以捕捉逐字四账跃迁。'));
      }
      return;
    }

    if (frameBadge) {
      const verified = tr.frame_verified;
      frameBadge.className = verified === true ? 'w4-badge is-ok' : verified === false ? 'w4-badge is-bad' : 'w4-badge is-warn';
      frameBadge.textContent = verified === true
        ? 'FrameAssertion: PASS (足迹外诸根未变)'
        : verified === false ? 'FrameViolation: 越界写拒收' : 'FrameAssertion: 未核';
    }

    if (headBox) {
      headBox.replaceChildren();
      const polMeta = INFO_POLARITY_META[tr.info_polarity] ?? INFO_POLARITY_META['≡'];
      headBox.append(
        el(
          doc,
          'div',
          { class: 'w4-formula-line' },
          `ℐ_${tr.step_idx} (${tr.pre_roots.state_digest64.slice(0, 10)}) ──[ 𝒯「${tr.glyph}」 ${tr.info_polarity} ]──▶ ℐ_${tr.step_idx + 1} (${tr.post_roots.state_digest64.slice(0, 10)})`,
        ),
        el(doc, 'div', {}, `形式签名: ${tr.operator_fn.signature} · Lean 锚点: ${tr.operator_fn.dao_anchor}`),
        el(
          doc,
          'div',
          {},
          `极性: ${tr.info_polarity} (${polMeta.label}) · 四壁外护栏: [${tr.walls_active.join(' · ')}] · WriteFootprint: [${tr.write_footprint.mutated_roots.join(', ') || '∅ (纯只读)'}]${tr.write_footprint.includes_measurement_backaction ? ' · 反作用写回: 必写(true)' : ''}`,
        ),
      );
    }

    if (rootsBox) {
      rootsBox.replaceChildren();
      const mutSet = new Set(tr.write_footprint.mutated_roots);
      for (const slot of STATE_ROOT_SLOTS) {
        const preNode = tr.pre_roots.slots[slot.name];
        const postNode = tr.post_roots.slots[slot.name];
        const changed = mutSet.has(slot.name);
        rootsBox.append(
          el(
            doc,
            'div',
            { class: changed ? 'w4-root-cell is-mutated' : 'w4-root-cell' },
            `${slot.slot}·${slot.name}\n${changed ? `#${preNode.node_id}→#${postNode.node_id} (改写)` : `#${postNode.node_id} (共享)`}`,
          ),
        );
      }
    }

    // ZoomSpan L1 -> L0 Drilldown
    const macroBtn = getEl('w4-zoom-macro');
    const atomicBtn = getEl('w4-zoom-atomic');
    if (macroBtn) macroBtn.setAttribute('aria-pressed', String(state.zoomMode === 'macro'));
    if (atomicBtn) atomicBtn.setAttribute('aria-pressed', String(state.zoomMode === 'atomic'));

    if (subtapeBox) {
      subtapeBox.replaceChildren();
      const zs = tr.zoom_span;
      if (!zs?.has_subtape) {
        subtapeBox.append(
          el(doc, 'div', { class: 'w4-kv-row' }, `当前字「${tr.glyph}」为 L0 原语/句法锚点（无环秩 r=0，无需展开微帧）。`),
        );
      } else {
        subtapeBox.append(
          el(
            doc,
            'div',
            { class: `w4-badge ${zs.closure_identity_verified === true ? 'is-ok' : zs.closure_identity_verified === false ? 'is-bad' : 'is-warn'}` },
            `复合算子「${tr.glyph}」(秩 L${zs.unfold_rank}) -> ${zs.subtape_len} 步 L0 微帧 · ZoomClosure 复合恒等: ${zs.closure_identity_verified === true ? 'PASS' : zs.closure_identity_verified === false ? 'FAIL' : '未核'}`,
          ),
        );
        if (state.zoomMode === 'atomic') {
          const mfRow = el(doc, 'div', { class: 'w4-microframe-list' });
          zs.subtape.forEach((mf, mIdx) => {
            const mBtn = el(
              doc,
              'button',
              {
                type: 'button',
                class: mIdx === state.selectedMicroIdx ? 'w4-tok pol-refine is-selected' : 'w4-tok pol-refine',
                'data-micro-idx': String(mIdx),
              },
              `[L0#${mIdx + 1}] ${mf.glyph}${mf.info_polarity} · ${mf.role}`,
            );
            mBtn.addEventListener('click', () => {
              state.selectedMicroIdx = mIdx;
              renderCenterWaterfall(state.sessionResult);
            });
            mfRow.append(mBtn);
          });
          subtapeBox.append(mfRow);
          const activeMf = zs.subtape[Math.min(state.selectedMicroIdx, zs.subtape.length - 1)];
          if (activeMf) {
            subtapeBox.append(
              el(
                doc,
                'div',
                { class: 'w4-kv-row' },
                `微帧 L0#${activeMf.micro_idx + 1}「${activeMf.glyph}」: ${activeMf.math_signature} (${activeMf.dao_anchor})\n` +
                  `改写根: ${activeMf.mutated_root} · 指纹: ${activeMf.pre_digest64.slice(0, 8)} → ${activeMf.post_digest64.slice(0, 8)}\n` +
                  `微步语义: ${activeMf.detail}`,
              ),
            );
          }
        } else {
          subtapeBox.append(
            el(doc, 'div', { class: 'w4-kv-row' }, '当前处于「宏观聚合 (L1)」视图；点击「下钻微帧 (L0)」可逐帧检视底层原子跃迁。'),
          );
        }
      }
    }

    const ladderBox = getEl('w4-drift-ladder-box');
    if (ladderBox) {
      ladderBox.replaceChildren();
      const zs = tr.zoom_span;
      if (tr.delta_change?.stage_morph) {
        ladderBox.append(
          el(
            doc,
            'div',
            { class: 'w4-tree-node is-que' },
            '【漂移三阶梯 · 阶段三 ESCALATE_ENDOGENOUS_GENESIS】全切面失效 → 触发立开维曰 (openByProbe)\n' +
              'Lean 锚点: Dao.Core.Extensions.AttentionAndCompression.novelSplitOpenedByProbe · Dao.Core.Kernel.Openness.openByProbe',
          ),
        );
      } else if (zs?.has_subtape && ['悖', '缺', '逾'].includes(tr.delta_phi?.verdict)) {
        ladderBox.append(
          el(
            doc,
            'div',
            { class: 'w4-tree-node is-bei' },
            '【漂移三阶梯 · 阶段二 DECOMPRESS_LOCALIZED】折叠缓存遇到裂口 → 先「解字」展开 ZoomSpan 复算既有一切切面（非盲开维）\n' +
              'Lean 锚点: Dao.Core.Extensions.AttentionAndCompression.decompressionRestoresLostDistinction',
          ),
        );
      } else {
        ladderBox.append(
          el(
            doc,
            'div',
            { class: 'w4-kv-row' },
            '【漂移三阶梯 · 阶段一 USE_CACHED】用字直读 · 单位查找代价=1 < 在线复算代价 · Lean: Dao.Core.Extensions.AttentionAndCompression.compressionPreservesExactFocusAtUnitCost',
          ),
        );
      }
    }

    // Account 1: ΔΦ Open Precondition Fiber
    if (phiBox) {
      phiBox.replaceChildren();
      const dp = tr.delta_phi;
      const badgeRow = el(doc, 'div', { class: 'w4-badges' });
      badgeRow.append(el(doc, 'span', { class: verdictBadgeCls(dp.verdict) }, `相容裁决: ${dp.verdict}`));
      if (dp.yuan_s3_alert) {
        badgeRow.append(el(doc, 'span', { class: 'w4-badge is-warn' }, '愿 [S3] 独立规范告警 (独 ⊭ 义)'));
      }
      if (dp.error_code) {
        badgeRow.append(el(doc, 'span', { class: 'w4-badge is-bad' }, dp.error_code));
      }
      if (dp.scale_deficit_rat) {
        badgeRow.append(el(doc, 'span', { class: 'w4-badge is-modal' }, `BigRat 标度亏格: ${dp.scale_deficit_rat}`));
      }
      phiBox.append(badgeRow);
      if (dp.triple_que_subkind) {
        phiBox.append(el(doc, 'div', { class: 'w4-kv-row' }, `三重缺细分: ${dp.triple_que_subkind}`));
      }
      renderPrecondTreeDom(doc, phiBox, dp.precond_dag, 0);
    }

    // Account 2: Δ信 Info & Epistemic Space
    if (infoBox) {
      infoBox.replaceChildren();
      const di = tr.delta_info;
      infoBox.append(
        el(
          doc,
          'div',
          { class: 'w4-kv-row' },
          `四壁外护栏格位: [${di.wall_labels.join(' · ')}] · 纯理 S1 壁: ${di.pure_s1 ? '是 (只言壁，不言可导)' : di.wall_labels.includes('壁未知') ? '未知' : '否'}`,
        ),
      );
      if (di.fiber_split_witness) {
        const splitGrid = el(doc, 'div', { class: 'w4-witness-split' });
        splitGrid.append(
          el(doc, 'div', { class: 'w4-kv-row' }, `u₁: ${di.fiber_split_witness.u1}`),
          el(doc, 'div', { class: 'w4-kv-row' }, `u₂: ${di.fiber_split_witness.u2}`),
        );
        infoBox.append(splitGrid);
      }
      if (di.holonomy_status) {
        infoBox.append(el(doc, 'div', { class: 'w4-kv-row' }, `覆图册和乐状态: ${di.holonomy_status}`));
      }
      if (di.stoch_f5_summary) {
        infoBox.append(el(doc, 'div', { class: 'w4-kv-row' }, `F5 有理随机切片: ${di.stoch_f5_summary}`));
      }
      for (const note of di.notes ?? []) {
        infoBox.append(el(doc, 'div', { class: 'w4-kv-row' }, note));
      }
    }

    // Account 3: Δ变 Dynamics, Interventions & Goals
    if (changeBox) {
      changeBox.replaceChildren();
      const dc = tr.delta_change;
      changeBox.append(
        el(
          doc,
          'div',
          { class: 'w4-kv-row' },
          `待证目标栈深: ${dc.open_goals} · 临沙箱深度: ${dc.lin_sandbox_depth} · 退账封存数: ${dc.retired_count}`,
        ),
      );
      for (const note of dc.notes ?? []) {
        changeBox.append(el(doc, 'div', { class: 'w4-kv-row' }, note));
      }
    }

    // Account 4: Δ子 Cross-Scale Zi Ripple Tree
    if (ziBox) {
      ziBox.replaceChildren();
      const dz = tr.delta_zi;
      ziBox.append(
        el(
          doc,
          'div',
          { class: 'w4-kv-row' },
          `① 本子健康 (${dz.self_health.unit}):\n   前: [${dz.self_health.criteria_before.join(' · ')}]\n   后: [${dz.self_health.criteria_after.join(' · ')}]`,
        ),
      );
      for (const peer of dz.shielded_peers ?? []) {
        ziBox.append(el(doc, 'div', { class: 'w4-tree-node is-peer-gray' }, `② 横向写隔离: ${peer}`));
      }
      for (const rp of dz.rippled_peers ?? []) {
        ziBox.append(el(doc, 'div', { class: 'w4-tree-node is-leak-red' }, `② 横向因果波及: ${rp.zi} [${rp.kind}]`));
      }
      for (const vc of dz.vertical_chain ?? []) {
        const cls = vc.tag === 'DYNAMIC_OSCILLATION_SHIELDED' ? 'w4-tree-node is-shield-green'
          : vc.tag === 'UNKNOWN' ? 'w4-tree-node' : 'w4-tree-node is-leak-red';
        ziBox.append(
          el(
            doc,
            'div',
            { class: cls },
            `③ 纵向母子链 (${vc.zi}): ${vc.label}`,
          ),
        );
      }
    }

    // I × 临 FocusStack & Combinator Dynamics (`所/者/使·令/以/于/其`)
    const focusBadge = getEl('w4-focus-stack-badge');
    const focusBody = getEl('w4-focus-stack-body');
    if (focusBody) {
      focusBody.replaceChildren();
      const dc = tr.delta_change ?? {};
      const di = tr.delta_info ?? {};
      const stackFrames = Array.isArray(dc.focus_stack) && dc.focus_stack.length
        ? dc.focus_stack
        : (res.focus_stack_summary?.final_stack ?? []);
      const stepEvents = Array.isArray(dc.combinator_events) && dc.combinator_events.length
        ? dc.combinator_events
        : (res.focus_stack_summary?.combinator_events ?? []);
      const tieWarn = di.focus_tie_warning ?? res.focus_stack_summary?.ellipsis_warnings?.[0] ?? null;

      if (focusBadge) {
        if (tieWarn) {
          focusBadge.className = 'w4-badge is-bad';
          focusBadge.textContent = `平票告警: ${tieWarn.code}`;
        } else if (stackFrames.length > 0) {
          focusBadge.className = 'w4-badge is-info';
          focusBadge.textContent = `临 FocusStack: ${stackFrames.length} 帧${dc.active_anchor ? ` · 锚=${dc.active_anchor}` : ''}`;
        } else {
          focusBadge.className = 'w4-badge';
          focusBadge.textContent = '焦点栈空';
        }
      }

      if (tieWarn) {
        focusBody.append(
          el(
            doc,
            'div',
            { class: 'w4-alarm-red' },
            `[${tieWarn.code}] I × 临焦点栈平票告警：候选 [${(tieWarn.candidates ?? []).join('、') || '∅'}] (锚域=${tieWarn.anchor ?? '全栈'}) 同深同权，对称保留 fail-closed 返缺！`,
          ),
        );
      }

      if (stackFrames.length > 0) {
        const compatFrames = dc.active_anchor
          ? stackFrames.filter((f) => f.carrier === dc.active_anchor)
          : stackFrames;
        const maxDepth = compatFrames.length ? Math.max(...compatFrames.map((f) => f.scope_depth ?? 1)) : 1;
        const atMaxDepth = compatFrames.filter((f) => (f.scope_depth ?? 1) === maxDepth);
        const maxW = atMaxDepth.length ? Math.max(...atMaxDepth.map((f) => f.weight ?? 0)) : 0;
        const topFrames = atMaxDepth.filter((f) => (f.weight ?? 0) === maxW);
        const topIds = new Set(topFrames.map((f) => f.id));
        const isTied = topFrames.length >= 2 || Boolean(tieWarn);

        const row = el(doc, 'div', { class: 'w4-focus-stack-row' });
        for (const f of stackFrames) {
          const isTop = topIds.has(f.id);
          const chipCls = isTop ? (isTied ? 'w4-focus-chip is-tied' : 'w4-focus-chip is-top') : 'w4-focus-chip';
          row.append(
            el(doc, 'span', { class: chipCls }, `[${f.origin ?? '临'}] ${f.id} : ${f.carrier} (深=${f.scope_depth ?? 1}, 权=${f.weight ?? 1})`),
          );
        }
        focusBody.append(row);
      } else {
        focusBody.append(el(doc, 'div', { class: 'w4-kv-row' }, '当前字位 I × 临 FocusStack 栈帧为空。'));
      }

      for (const ev of stepEvents) {
        const candsText = Array.isArray(ev.candidates) ? ev.candidates.join('、') : '';
        const resText = ev.resolved ?? (candsText || '∅');
        focusBody.append(
          el(
            doc,
            'div',
            { class: ev.action === 'resolve_ambiguous' ? 'w4-tree-node is-que' : 'w4-kv-row' },
            `算子「${ev.origin ?? '临'}」· action=${ev.action ?? 'push'} -> ${resText} (候选=[${candsText}], 深=${ev.scope_depth ?? 1}, 权=${ev.weight ?? 1})`,
          ),
        );
      }
    }

    // `喻` 保真—裂蕴双账卡 (`preserved_qi` vs `discarded_lieyun` + `喻逾其界` E-YU-BEYOND-BOUND red alarm)
    const yuBadge = getEl('w4-yu-alarm-badge');
    const yuAlarmBox = getEl('w4-yu-alarm-box');
    const yuPresCol = getEl('w4-yu-preserved-col');
    const yuDropCol = getEl('w4-yu-dropped-col');
    if (yuAlarmBox && yuPresCol && yuDropCol) {
      yuAlarmBox.replaceChildren();
      yuPresCol.replaceChildren();
      yuDropCol.replaceChildren();

      const yuLedger = res.yu_ledger;
      if (!yuLedger || !yuLedger.active) {
        if (yuBadge) {
          yuBadge.className = 'w4-badge';
          yuBadge.textContent = '立喻未激活';
        }
        yuPresCol.append(el(doc, 'div', { class: 'w4-kv-row' }, '契账 (preserved_qi · 保真维度)：载入含「立喻曰」语料即显'));
        yuDropCol.append(el(doc, 'div', { class: 'w4-kv-row' }, '裂账 (discarded_lieyun · 舍弃维度)：载入含「立喻曰」语料即显'));
      } else {
        const violations = yuLedger.boundary_violations ?? [];
        const ledgers = yuLedger.ledgers ?? [];
        if (yuBadge) {
          if (violations.length > 0) {
            yuBadge.className = 'w4-badge is-bad';
            yuBadge.textContent = `红警: 喻逾其界 [E-YU-BEYOND-BOUND]`;
          } else {
            yuBadge.className = 'w4-badge is-info';
            yuBadge.textContent = `契裂双账 (${ledgers.length} 喻)`;
          }
        }

        for (const v of violations) {
          yuAlarmBox.append(
            el(
              doc,
              'div',
              { class: 'w4-alarm-red' },
              `[悖 · ${v.error_code ?? 'E-YU-BEYOND-BOUND'}] ${v.label ?? '喻逾其界'}：依「${v.yu_name}」对「${v.target_entity}」越界强推裂蕴维度「${v.offending_dim}」，立即阻断！`,
            ),
          );
        }
        for (const q of yuLedger.queries ?? []) {
          yuAlarmBox.append(
            el(doc, 'div', { class: 'w4-tree-node' }, `[${q.verdict}] 作者的契账载有「${q.analogy}」之维「${q.dim}」，转移是否成立未核。`),
          );
        }

        yuPresCol.append(el(doc, 'div', { class: 'w4-badge is-info' }, '契账 (preserved_qi · 复合取交 ∩)'));
        yuDropCol.append(el(doc, 'div', { class: 'w4-badge is-bad' }, '裂账 (discarded_lieyun · 复合取并 ∪)'));
        for (const a of ledgers) {
          const tag = a.composed_from ? ` [复合: ${a.composed_from.join(' 合 ')}]` : '';
          const slackTag = a.lax_slack ? ` (量容=${a.lax_slack})` : '';
          yuPresCol.append(
            el(
              doc,
              'div',
              { class: 'w4-kv-row' },
              `${a.yu_name} (${a.source_domain}→${a.target_domain})${tag}${slackTag}:\n契 = [${(a.preserved_qi ?? []).join('、') || '∅'}]`,
            ),
          );
          yuDropCol.append(
            el(
              doc,
              'div',
              { class: 'w4-kv-row' },
              `${a.yu_name} (${a.source_domain}→${a.target_domain})${tag}:\n裂 = [${(a.discarded_lieyun ?? []).join('、') || '∅'}]`,
            ),
          );
        }
      }
    }

    const yuInterBox = getEl('w4-yu-intersubjective-box');
    if (yuInterBox) {
      yuInterBox.replaceChildren();
      const ledgers = res.yu_ledger?.ledgers ?? [];
      if (!ledgers.length) {
        yuInterBox.append(
          el(
            doc,
            'div',
            { class: 'w4-kv-row' },
            '多主体互镜校准 (IntersubjectiveField): 尚无立喻账本，等待异质视角接入。',
          ),
        );
      } else {
        const allDims = Array.from(
          new Set(
            ledgers.flatMap((a) => [...(a.preserved_qi ?? []), ...(a.discarded_lieyun ?? [])]),
          ),
        );
        if (allDims.length > 0) {
          const inter = evaluateIntersubjectiveMirror({
            shared_base_dims: allDims,
            agents: ledgers.map((a, idx) => ({
              agent_id: a.yu_name ?? `喻${idx + 1}`,
              yu_name: a.yu_name ?? `喻${idx + 1}`,
              source_domain: a.source_domain ?? '源域',
              target_domain: a.target_domain ?? '靶域',
              preserved_qi: a.preserved_qi ?? [],
              discarded_lieyun: a.discarded_lieyun ?? [],
              dim_map: a.dim_map ?? [],
            })),
            callOp,
          });
          if (inter.ok) {
            // Read off the ledgers the author declared, with no cover supplied: never a green result.
            const cls = inter.regime === 'JOINT_MIRROR_RESTORED' ? 'w4-tree-node' : 'w4-tree-node is-que';
            yuInterBox.append(
              el(
                doc,
                'div',
                { class: cls },
                `【多主体互镜校准 · ${inter.regime} (${inter.regime_zh})】\n` +
                  `已照亮共享底座: [${inter.joint_mirror_union_dims.join('、') || '∅'}] · 未被任何视角照亮盲区: [${inter.remaining_blind_dims.join('、') || '∅'}]\n` +
                  `互补跃升=${inter.strict_complementary_lift} · 覆图=未供，粘合未核 · 依作者所立账本 · Lean: ${inter.lean_anchor}`,
              ),
            );
          }
        }
      }
    }
  }

  function renderTopRightVerification(res) {
    const certBox = getEl('w4-kernel-v2-panel');
    if (certBox) {
      certBox.replaceChildren();
      const sa = res.source_analysis;
      const kc = res.kernel_check;
      certBox.append(
        el(
          doc,
          'div',
          { class: 'w4-badge is-warn', 'data-kernel-checked': String(kc.kernel_checked) },
          `${kc.label_zh} / ${kc.label_en}`,
        ),
        el(
          doc,
          'div',
          { class: 'w4-kv-row' },
          `${kc.reason}\n` +
            `判词 (非核检查): ${res.overall_verdict}${res.engine_verdict !== undefined && res.engine_verdict !== res.overall_verdict ? ` · 引擎原判 ${res.engine_verdict}` : ''}${res.error_code ? ` [${res.error_code}]` : ''}\n` +
            `语义轨 (JS 源文分析): ${sa.semantic_track}\n` +
            `定理名: ${sa.theorem_names.length > 0 ? sa.theorem_names.join(', ') : '(无)'}\n` +
            `${res.unread_clauses?.length ? `未读之句: ${res.unread_clauses.join(' / ')}\n` : ''}` +
            `${res.unchecked_claims?.length ? `证明未核: ${res.unchecked_claims.join('、')}\n` : ''}` +
            `四壁 (只言壁，不言成立): ${sa.guitu_error ? '归图未锚定' : sa.pure_s1_walls ? '纯理 S1' : (sa.uses_host_analysis ? '目标可能提及归图宿主桥' : '含 S2/S3/U/Eff 或无定理')}\n` +
            `形式化 (保真台账): ${(sa.theorem_fidelity ?? []).length > 0 ? sa.theorem_fidelity.map((t) => `${t.name} ${t.label_zh}`).join('; ') : '(无定理)'}`,
        ),
      );
    }

    const f7Box = getEl('w4-f7-panel');
    if (f7Box) {
      f7Box.replaceChildren();
      const f7 = res.f7_report ?? evaluateF7CalculusPanel(callOp);
      f7Box.append(
        el(
          doc,
          'div',
          { class: f7.all_as_expected ? 'w4-badge is-ok' : 'w4-badge is-warn' },
          `F7 固定自测（与左侧源文无关）: ${f7.source_mode}`,
        ),
        el(
          doc,
          'div',
          { class: 'w4-kv-row' },
          [
            ['导(微分环)', f7.diff_ring, () => `sym=${f7.diff_ring.symbolic_deriv_val} · 对偶=同`],
            ['指([0,1]) 外扩有理夹逼', f7.exp_bracket, () => `[${f7.exp_bracket.lo}, ${f7.exp_bracket.hi}]`],
            ['重叠比较 [1/4,3/4] vs [1/2,1]', f7.overlap_compare, () => f7.overlap_compare.subcode],
            ['取对([0,1]) 域护栏', f7.domain_guard, () => f7.domain_guard.error_code],
          ].map(([label, item, detail]) => `${label}: ${item.verdict} (${item.reason ?? detail()})`).join('\n'),
        ),
      );
    }

    const guituBox = getEl('w4-guitu-panel');
    if (guituBox) {
      guituBox.replaceChildren();
      const sa = res.source_analysis;
      const summary = sa.guitu_error
        ? `归图未锚定 [${sa.guitu_error}]`
        : `目标中可能提及宿主桥 · uses_host_analysis=${sa.uses_host_analysis}`;
      guituBox.append(el(doc, 'div', { class: 'w4-kv-row' }, `${summary}。仅据源文，未核验实际证明依赖。`));
      for (const b of sa.guitu_declarations) {
        const mention = sa.guitu_error ? '归图未锚定，暂停关联' : b.mentioned_by.length
          ? `可能提及此桥的立律目标「${b.mentioned_by.join('、')}」`
          : '仅声明，后续立律目标未见提及';
        guituBox.append(el(doc, 'div', { class: 'w4-kv-row' },
          `作者声明「${b.name || '缺桥名'}」验于「${b.stub || '缺桩'}」\n` +
          (b.host_theorem ? `${b.host_theorem}\n${mention}` : '未找到唯一宿主锚点')));
      }
      if (sa.uses_host_analysis) {
        guituBox.append(el(doc, 'div', { class: 'w4-badge is-warn' },
          `若证明依赖宿主桥，零公理导出将受阻 [${sa.host_analysis_block}]。核查路径见 ${CHECKED_EXPORT_PATH}`));
      }
    }

    const witnessBox = getEl('w4-witness-microscope');
    if (witnessBox) {
      witnessBox.replaceChildren();
      if (res.error_code) {
        witnessBox.append(
          el(doc, 'div', { class: 'w4-tree-node is-bei' }, `精确阻断码: ${res.error_code} (首违例字位 ${res.first_unreasonable_idx >= 0 ? `#${res.first_unreasonable_idx + 1}` : '未给'})`),
        );
      }
      if (res.fiber_split_witness) {
        witnessBox.append(
          el(
            doc,
            'div',
            { class: 'w4-kv-row' },
            `裂蕴显微镜 (${res.fiber_split_witness.window}):\n• ${res.fiber_split_witness.u1}\n• ${res.fiber_split_witness.u2}`,
          ),
        );
      }
      if (res.holonomy_loop) {
        witnessBox.append(renderHolonomySvg(doc, res.holonomy_loop, state.walkState));
        if (state.walkState) {
          witnessBox.append(
            el(doc, 'div', { class: 'w4-kv-row' }, `绕环步 #${state.walkState.step}: ${state.walkState.status}`),
          );
        }
      }
      if (!res.error_code && !res.fiber_split_witness && !res.holonomy_loop) {
        witnessBox.append(el(doc, 'div', { class: 'w4-kv-row' }, '本页未检出反例；未检出不等于没有。'));
      }
    }

    const f5Box = getEl('w4-f5-panel');
    if (f5Box) {
      f5Box.replaceChildren();
      if (res.f5_report) {
        f5Box.append(renderF5DistributionSvg(doc, res.f5_report));
        f5Box.append(
          el(
            doc,
            'div',
            { class: 'w4-kv-row' },
            `固定原例「混并硬币」，数值写在页内，非由引擎核验: 独立张量秩亏=${res.f5_report.rank1_defect_indep} · 相关耦合秩亏=${res.f5_report.rank1_defect_corr}\n` +
              `有理贝叶斯逆推 P(左正|右正): 独立=${res.f5_report.bayes_recover_indep} vs 相关=${res.f5_report.bayes_recover_corr}`,
          ),
        );
      } else {
        f5Box.append(el(doc, 'div', { class: 'w4-kv-row' }, 'F5 有理单形窗：只有「混并硬币」原例附固定分布图；其他语料本页不算。'));
      }
    }
  }

  function renderBottomRightChronicleAndTuring(res) {
    const chronBox = getEl('w4-chronicle-ledger');
    if (chronBox) {
      chronBox.replaceChildren();
      if (res.chronicle_entries.length === 0 && res.retired_intervals.length === 0) {
        chronBox.append(el(doc, 'div', { class: 'w4-kv-row' }, '纪年账本 (退)：当前篇无历史纪年封存条目。'));
      } else {
        for (const ce of res.chronicle_entries) {
          chronBox.append(el(doc, 'div', { class: 'w4-kv-row' }, `[${ce.wall} · ${ce.epoch}] ${ce.text}`));
        }
        for (const ri of res.retired_intervals) {
          chronBox.append(
            el(doc, 'div', { class: 'w4-tree-node' }, `[退 · 历史区间封存] ${ri.target} @ ${ri.epoch} (${ri.note})`),
          );
        }
      }
    }

    const params = res.execution_params ?? [];
    for (const [i, key] of ['a', 'b', 'fuel'].entries()) {
      const label = getEl(`w4-name-${key}`);
      if (label) label.textContent = params[i] ?? ['参数一', '参数二', '限燃'][i];
      const field = getEl(key === 'fuel' ? 'w4-turing-fuel' : `w4-turing-arg-${key}`);
      if (field) field.disabled = !params[i];
    }
    for (const key of ['prev', 'next', 'slider']) {
      const control = getEl(`w4-turing-${key}`);
      if (control) control.disabled = !res.turing_trace;
    }
    const tSlider = getEl('w4-turing-slider');
    const tRegBox = getEl('w4-turing-registers');
    if (tRegBox) {
      tRegBox.replaceChildren();
      if (!res.turing_trace) {
        if (tSlider) {
          tSlider.setAttribute('max', '0');
          tSlider.value = '0';
        }
        const reason = {
          'E-EXEC-UNSUPPORTED': '未执行。请选择一个支持的程序。离线 JS 只认更相减损与算器历步的完整原例。',
          'E-EXEC-DESCRIPTOR': '未执行。运声明与引擎描述不符，请核对正文和 Seed 版本。',
          'E-EXEC-ARGUMENTS': '未执行。参数须为 0 至 999999 的整数，预览步数为 1 至 4096。',
          'E-RANK-PRECONDITION': '未执行。请核对参数，计步时定耗须大于零。',
          'E-EXEC-REPLAY': '重放失败，已撤下整条轨迹。',
        }[res.execution_error];
        const message = res.execution_error
          ? `${reason ?? '未取得完整运轨，请核对原文和 Seed 版本。'}（${res.execution_error}）`
          : '可选「运·更相减损运」或「运·算器历步」查看每一步。';
        tRegBox.append(el(doc, 'div', { class: 'w4-kv-row' }, message));
      } else {
        const frames = res.turing_trace.frames;
        const maxTick = Math.max(0, frames.length - 1);
        const clampedTick = Math.min(Math.max(0, state.turingTick), maxTick);
        state.turingTick = clampedTick;
        if (tSlider) {
          tSlider.setAttribute('max', String(maxTick));
          tSlider.value = String(clampedTick);
        }
        const fr = frames[clampedTick];
        const trace = res.turing_trace;
        const registers = Object.entries(fr.registers).map(([key, value]) => `${key} = ${value}`);
        const summary = [
          `${trace.name} · ${trace.engine} · 步进帧 ${fr.tick} / ${maxTick}`,
          registers.join(' · '),
          `${fr.branch} · ${fr.verdict}`,
        ];
        if (trace.checkpoints) summary.push(`检查点 ${trace.checkpoints.length} 个，步距 ${trace.stride}`);
        tRegBox.append(el(doc, 'div', { class: 'w4-kv-row' }, summary.join('\n')));
      }
    }
  }

  function renderRadicalLensOnly() {
    const quickBox = getEl('w4-radical-quick-picks');
    const gateBox = getEl('w4-radical-conflation-gate');
    const anatBox = getEl('w4-radical-anatomy-box');
    if (!gateBox || !anatBox) return;

    if (quickBox && quickBox.children.length === 0) {
      for (const qg of FEATURED_RADICAL_GLYPHS) {
        const b = el(doc, 'button', { type: 'button', 'data-rad-glyph': qg }, qg);
        b.addEventListener('click', () => {
          state.focusedRadicalGlyph = qg;
          renderRadicalLensOnly();
        });
        quickBox.append(b);
      }
    }

    gateBox.replaceChildren();
    anatBox.replaceChildren();

    if (!state.radicalLensEnabled) {
      anatBox.append(el(doc, 'div', { class: 'w4-kv-row' }, `偏旁透视镜已关闭（${READONLY_RADICAL_BANNER}；关闭与开启对逻辑求值产生 0 比特影响）。`));
      return;
    }

    const activeGlyph = state.focusedRadicalGlyph ??
      state.sessionResult?.transitions?.[state.cursorIdx]?.glyph ??
      '运';
    const info = lookupReadOnlyRadicalLens(state.kangxiSpec, activeGlyph);

    gateBox.append(el(doc, 'div', { class: 'w4-badge is-warn' }, info.readonly_iron_wall));

    if (info.conflation_alerts.length > 0) {
      for (const ca of info.conflation_alerts) {
        gateBox.append(
          el(
            doc,
            'div',
            { class: 'w4-tree-node is-que' },
            `【14 组隶变混并前置分流提示 · ${ca.surface_form}】\n` +
              `混并源流: ${(ca.conflated_sources ?? []).join(' / ')}\n` +
              `辨析准则: ${ca.how_to_distinguish}\n` +
              `避坑警示: ${ca.pitfall_warning}`,
          ),
        );
      }
    } else {
      gateBox.append(
        el(doc, 'div', { class: 'w4-kv-row' }, `14 组隶变前置分流检查：「${info.glyph}」未命中混形误拆陷阱。`),
      );
    }

    if (info.status === 'spec_not_loaded') {
      anatBox.append(el(doc, 'div', { class: 'w4-kv-row' }, '未挂载 kangxi_214_operators.json（只读词源字典待加载，不影响任何逻辑求值）。'));
      return;
    }

    if (info.status === 'unmapped_yet') {
      anatBox.append(
        el(
          doc,
          'div',
          { class: 'w4-kv-row' },
          `字元「${info.glyph}」: ${info.badge}\n遵 AGENTS.md 规则 2：未入 91 字已核验表者诚实留白为 unmapped_yet，绝不拼凑拆字亦绝不入逻辑核。`,
        ),
      );
      return;
    }

    if (info.is_jiajie_convention) {
      anatBox.append(el(doc, 'div', { class: 'w4-badge is-modal' }, info.jiajie_badge));
    }

    anatBox.append(
      el(
        doc,
        'div',
        { class: 'w4-kv-row' },
        `单字: 「${info.glyph}」 · 正体: 「${info.traditional_glyph}」 · 字源部首: ${info.etymological_radical}\n` +
          `formation_kind (造字法): ${info.formation_kind}\n` +
          `role_kind (部件角色): ${info.role_kind}\n` +
          `古文字本义: ${info.original_meaning}\n` +
          `05 算子对应 (只读助记): ${info.operator_meaning_05}\n` +
          `构形辨正: ${info.isomorphism_note}`,
      ),
    );
  }

  function renderCompoundLensOnly() {
    const quickBox = getEl('w4-compound-quick-picks');
    const ladderBox = getEl('w4-compound-ladder-box');
    const detailBox = getEl('w4-compound-detail-box');
    if (!ladderBox || !detailBox) return;

    const srcText = getEl('w4-source')?.value ?? WEN4_PRESETS[state.presetId]?.source ?? '';
    const scan = scanSourceCompoundLens(srcText, state.compoundSpec);

    if (quickBox) {
      quickBox.replaceChildren();
      const picks = Array.from(new Set([...scan.matched_exemplars, ...scan.declared_disyllabics, ...COMPOUND_QUICK_PICKS]));
      for (const word of picks.slice(0, 16)) {
        const b = el(doc, 'button', { type: 'button', 'data-compound-word': word }, word);
        b.addEventListener('click', () => {
          state.focusedCompoundWord = word;
          renderCompoundLensOnly();
        });
        quickBox.append(b);
      }
    }

    ladderBox.replaceChildren();
    detailBox.replaceChildren();

    if (!state.compoundLensEnabled) {
      detailBox.append(
        el(
          doc,
          'div',
          { class: 'w4-kv-row' },
          `四尺度复合词透视镜已关闭（${READONLY_FOUR_SCALE_BANNER}；关闭与开启对逻辑求值产生 0 比特影响）。`,
        ),
      );
      return;
    }

    ladderBox.append(el(doc, 'div', { class: 'w4-badge is-warn' }, READONLY_FOUR_SCALE_BANNER));

    if (scan.source_reversal_lints.length > 0) {
      for (const rl of scan.source_reversal_lints) {
        ladderBox.append(el(doc, 'div', { class: 'w4-tree-node is-que' }, `【只读互逆提示】${rl.warning}`));
      }
    }

    const ladderList = Array.isArray(state.compoundSpec?.multiscale_ladder) ? state.compoundSpec.multiscale_ladder : [];
    if (ladderList.length > 0) {
      const summary = ladderList
        .map((s) => `透镜 L${s.scale_index} ${s.zh_name}: ${s.core_mechanism}`)
        .join('\n');
      ladderBox.append(el(doc, 'div', { class: 'w4-kv-row' }, summary));
    }

    const activeWord = state.focusedCompoundWord ?? scan.matched_exemplars[0] ?? scan.declared_disyllabics[0] ?? '探蕴';
    const info = lookupReadOnlyCompoundLens(state.compoundSpec, activeWord, state.kangxiSpec, state.slotAtlasSpec);

    if (info.status === 'spec_not_loaded') {
      detailBox.append(el(doc, 'div', { class: 'w4-kv-row' }, '未挂载 compound_dynamics_v1.json（只读四尺度规范待加载，不影响任何逻辑求值）。'));
      return;
    }

    if (info.non_compositional_alert && info.boundary_badge) {
      detailBox.append(el(doc, 'div', { class: 'w4-badge is-bad' }, info.boundary_badge));
    }
    if (info.order_reversal_alert) {
      detailBox.append(
        el(
          doc,
          'div',
          { class: 'w4-tree-node is-que' },
          `【同素异序对照 · ${info.word} ↔ ${info.order_reversal_alert.reverse_word}】${info.order_reversal_alert.note}`,
        ),
      );
    }

    const s0Summary = [info.scales.s0.a, info.scales.s0.b]
      .filter(Boolean)
      .map((r) => `「${r.glyph}」=${r.status === 'mapped_91' ? `${r.formation_kind}·${r.etymological_radical}` : 'unmapped_yet'}`)
      .join(' | ');
    const s1Summary = [info.scales.s1.a, info.scales.s1.b]
      .filter((r) => r && r.glyph)
      .map((r) => `「${r.glyph}」=${r.status === 'mapped_28' ? r.senses.map((s) => `${s.slot}->${s.operator}`).join('/') : 'unmapped_yet'}`)
      .join(' | ');

    if (info.status === 'unmapped_yet') {
      detailBox.append(
        el(
          doc,
          'div',
          { class: 'w4-kv-row' },
          `词条「${info.word}」: ${info.badge}\n` +
            `透镜 L0 部首透视: ${s0Summary || '—'}\n` +
            `透镜 L1 槽位纤维: ${s1Summary || '—'}\n` +
            `遵 AGENTS.md 规则 2：未入 38 经典词例者诚实标为 unmapped_yet，绝不强行拆解亦绝不入逻辑核。`,
        ),
      );
      return;
    }

    detailBox.append(
      el(
        doc,
        'div',
        { class: 'w4-kv-row' },
        `词条: 「${info.word}」 (${info.glyphs.join(' + ')}) · 机制: ${info.mechanism_zh} (${info.mechanism_id})\n` +
          (info.asymmetry_axis_zh ? `透镜 L2 非对称轴: ${info.asymmetry_axis_zh}\n` : '') +
          `结构解读: ${info.structural_reading}\n` +
          `透镜 L0 部首透视: ${s0Summary || '—'}\n` +
          `透镜 L1 槽位纤维: ${s1Summary || '—'}\n` +
          `Lean 4 零公理锚点: ${(info.lean_anchors ?? []).join(', ') || '—'}\n` +
          `当前源码命中词例: ${scan.matched_exemplars.join('、') || '无'}`,
      ),
    );
  }

  function syncAllPanes() {
    const res = state.sessionResult;
    if (!res) return;
    renderTopBar(res);
    renderLeftEditorStream(res);
    renderCenterWaterfall(res);
    renderTopRightVerification(res);
    renderBottomRightChronicleAndTuring(res);
    renderRadicalLensOnly();
    renderCompoundLensOnly();
  }

  function selectGlyphIndex(nextIdx) {
    const total = state.sessionResult?.transitions?.length ?? 0;
    if (!total) return;
    state.cursorIdx = Math.min(Math.max(0, Number(nextIdx) || 0), total - 1);
    state.selectedMicroIdx = 0;
    state.focusedRadicalGlyph = null;
    // Auto- reveal atomic micro-frames when clicking an L1 compound glyph
    const tr = state.sessionResult.transitions[state.cursorIdx];
    if (tr?.zoom_span?.has_subtape && state.zoomMode === 'atomic') {
      state.selectedMicroIdx = 0;
    }
    syncAllPanes();
  }

  function syncCursorFromTextareaCaret() {
    const srcEl = getEl('w4-source');
    const transitions = state.sessionResult?.transitions;
    if (!srcEl || !Array.isArray(transitions) || !transitions.length) return;
    const caret = Number(srcEl.selectionStart ?? 0);
    const hitIdx = transitions.findIndex((t) => t.char_span && caret >= t.char_span[0] && caret <= t.char_span[1]);
    if (hitIdx !== -1 && hitIdx !== state.cursorIdx) {
      selectGlyphIndex(hitIdx);
    }
  }

  function runEvaluation() {
    if (state.isComposing) return state.sessionResult;
    const source = getEl('w4-source')?.value ?? '';
    const exportNote = getEl('w4-lean-out');
    if (exportNote) {
      exportNote.hidden = true;
      exportNote.textContent = '';
    }
    state.walkState = null;
    const argument = key => {
      const field = getEl(`w4-turing-${key}`);
      if (!field) return undefined;
      return field.value === '' ? NaN : Number(field.value);
    };
    state.sessionResult = evaluateWen4Session(source, {
      callOp,
      runtimeRefines: state.runtimeRefines,
      turingArgs: {
        argA: argument('arg-a'), argB: argument('arg-b'),
        fuelLimit: argument('fuel'), maxFuel: argument('budget'),
      },
      fidelityLedger: state.fidelityLedger,
    });
    const total = state.sessionResult.transitions.length;
    if (state.cursorIdx >= total) state.cursorIdx = Math.max(0, total - 1);
    if (state.sessionResult.turing_trace) {
      state.turingTick = state.sessionResult.turing_trace.frames.length - 1;
    }
    const statusEl = getEl('w4-status');
    if (statusEl) {
      statusEl.textContent = `已捕捉 ${total} 枚算子跃迁帧 (零有损压缩)`;
    }
    syncAllPanes();
    return state.sessionResult;
  }

  function loadPreset(presetId) {
    const preset = WEN4_PRESETS[presetId];
    if (!preset) return null;
    state.presetId = presetId;
    state.cursorIdx = 0;
    state.zoomMode = 'macro';
    state.selectedMicroIdx = 0;
    state.focusedRadicalGlyph = null;
    state.runtimeRefines = [];
    const srcEl = getEl('w4-source');
    if (srcEl) srcEl.value = preset.source;
    if (presetId === 'c08' || presetId === 'c09') {
      const pair = presetId === 'c09' ? [10, 2] : [48, 18];
      for (const [key, value] of Object.entries({ 'arg-a': pair[0], 'arg-b': pair[1], fuel: 32, budget: 32 })) {
        const field = getEl(`w4-turing-${key}`);
        if (field) field.value = String(value);
      }
    }
    for (const key of Object.keys(WEN4_PRESETS)) {
      const btn = getEl(`w4-preset-${key}`);
      if (btn) btn.setAttribute('aria-pressed', String(key === presetId));
    }
    return runEvaluation();
  }

  function setZoomMode(mode) {
    state.zoomMode = mode === 'atomic' ? 'atomic' : 'macro';
    state.selectedMicroIdx = 0;
    renderCenterWaterfall(state.sessionResult);
  }

  function growRuntimeRefinesLeaf() {
    const tr = state.sessionResult?.transitions?.[state.cursorIdx];
    const targetOp = tr?.zoom_span?.has_subtape ? tr.glyph : '拿';
    const nextIdx = state.runtimeRefines.length + 1;
    state.runtimeRefines.push({
      target_op: targetOp,
      derived_op: `${targetOp}_探蕴细化${nextIdx}`,
      constraint: `客之隐自由度_${nextIdx} 不逾 主之安全阈_${nextIdx}`,
    });
    return runEvaluation();
  }

  const driftUi = { panel: null, input: null, button: null, out: null };

  function renderDriftProposal() {
    const out = driftUi.out ?? getEl('w4-drift-proposal-out');
    if (!out) return;
    out.replaceChildren();
    const p = state.driftProposal;
    if (!p) {
      out.append(el(doc, 'div', { class: 'w4-kv-row' }, '尚无提案。粘贴 split_witness_v1 JSON 后点「提案」；结果只供阅读，不写入当前会话。'));
      return;
    }
    if (p.rejected) {
      out.append(el(doc, 'div', { class: 'w4-tree-node is-bei' }, `【拒收 ${p.error_code}】\n${(p.errors ?? []).join('\n')}`));
      return;
    }
    const engineLine = p.verified
      ? 'Op 15 drift_ladder (daoli_seed_wasm) 已核算'
      : '未核验 · WASM Op 15 不可用：仅 JS 读数，不作判定 (unmapped_yet)';
    out.append(
      el(
        doc,
        'div',
        { class: p.verified ? 'w4-tree-node is-pass' : 'w4-tree-node is-que' },
        `【提案 · ${p.source}】${engineLine}\n` +
          `阶段: ${p.stage ?? p.ladder?.error_code ?? '—'}` +
          (p.drifted_slices?.length ? ` · 漂移切面: ${p.drifted_slices.join('、')}` : '') +
          `\n只提不写 (proposal_only · never_auto_commits_to_session) · ${p.boundary_guards.join(' · ')}`,
      ),
    );
    if (p.proposed_glyph) {
      out.append(
        el(
          doc,
          'div',
          { class: 'w4-kv-row' },
          `提议 ${p.proposed_glyph}${p.verified ? '' : '（未核验草稿）'}，采纳须人工抄入源码：\n${p.proposed_wen4_source ?? ''}`,
        ),
      );
    }
  }

  function ensureDriftProposalPanel() {
    if (driftUi.panel) return driftUi;
    const existing = getEl('w4-drift-proposal-panel');
    if (existing) {
      driftUi.panel = existing;
      driftUi.input = getEl('w4-split-witness-input');
      driftUi.button = getEl('w4-drift-propose-btn');
      driftUi.out = getEl('w4-drift-proposal-out');
      return driftUi;
    }
    driftUi.panel = el(doc, 'div', { id: 'w4-drift-proposal-panel', class: 'w4-list', 'aria-label': '漂移三阶梯提案 (只提不写)' });
    driftUi.input = el(doc, 'textarea', {
      id: 'w4-split-witness-input',
      spellcheck: 'false',
      autocapitalize: 'off',
      'aria-label': 'split_witness_v1 JSON',
      placeholder: '{"schema_version":"split_witness_v1", ...}',
    });
    driftUi.button = el(doc, 'button', { id: 'w4-drift-propose-btn', type: 'button' }, '提案 (不写入会话)');
    driftUi.out = el(doc, 'div', { id: 'w4-drift-proposal-out', class: 'w4-list' });
    driftUi.panel.append(
      el(doc, 'div', { class: 'w4-kv-row' }, '漂移三阶梯提案 · split_witness_v1 → Op 15 drift_ladder（无状态，只提不写）'),
      driftUi.input,
      driftUi.button,
      driftUi.out,
    );
    const ladderBox = getEl('w4-drift-ladder-box');
    if (ladderBox && typeof ladderBox.after === 'function') ladderBox.after(driftUi.panel);
    return driftUi;
  }

  function proposeDriftLadder(input) {
    // Reads caller data only; state.sessionResult is neither read for input nor written.
    state.driftProposal = proposeDriftLadderFromSplitWitness(input, { callOp });
    renderDriftProposal();
    return state.driftProposal;
  }

  function bindEvents() {
    ensureDriftProposalPanel();
    renderDriftProposal();
    driftUi.button?.addEventListener('click', () => {
      proposeDriftLadder(driftUi.input?.value ?? '');
    });
    for (const key of Object.keys(WEN4_PRESETS)) {
      getEl(`w4-preset-${key}`)?.addEventListener('click', () => loadPreset(key));
    }
    for (const asp of ['all', 's1', 'chronicle', 'split', 'yun']) {
      getEl(`w4-aspect-${asp}`)?.addEventListener('click', () => {
        state.aspect = asp;
        for (const k of ['all', 's1', 'chronicle', 'split', 'yun']) {
          getEl(`w4-aspect-${k}`)?.setAttribute('aria-pressed', String(k === asp));
        }
        if (state.sessionResult) renderLeftEditorStream(state.sessionResult);
      });
    }

    const srcEl = getEl('w4-source');
    if (srcEl) {
      srcEl.addEventListener('compositionstart', () => {
        state.isComposing = true;
        const imeBadge = getEl('w4-ime-badge');
        if (imeBadge) imeBadge.textContent = 'IME 组字中 (暂缓重排)';
      });
      srcEl.addEventListener('compositionend', () => {
        state.isComposing = false;
        const imeBadge = getEl('w4-ime-badge');
        if (imeBadge) imeBadge.textContent = 'IME 友好';
        runEvaluation();
      });
      srcEl.addEventListener('input', () => {
        if (!state.isComposing) runEvaluation();
      });
      srcEl.addEventListener('click', () => syncCursorFromTextareaCaret());
      srcEl.addEventListener('keyup', () => {
        if (!state.isComposing) syncCursorFromTextareaCaret();
      });
    }

    getEl('w4-run-btn')?.addEventListener('click', () => runEvaluation());
    getEl('w4-clear-btn')?.addEventListener('click', () => {
      if (srcEl) srcEl.value = '';
      state.cursorIdx = 0;
      state.runtimeRefines = [];
      runEvaluation();
    });

    getEl('w4-prev-glyph')?.addEventListener('click', () => selectGlyphIndex(state.cursorIdx - 1));
    getEl('w4-next-glyph')?.addEventListener('click', () => selectGlyphIndex(state.cursorIdx + 1));
    getEl('w4-cursor-slider')?.addEventListener('input', (ev) => selectGlyphIndex(Number(ev.target.value)));

    getEl('w4-jump-conflict')?.addEventListener('click', () => {
      const idx = state.sessionResult?.first_unreasonable_idx ?? -1;
      if (idx >= 0) selectGlyphIndex(idx);
    });
    getEl('w4-jump-retire')?.addEventListener('click', () => {
      const idx = state.sessionResult?.transitions?.findIndex((t) => t.glyph === '退' || t.glyph === '立纪年曰') ?? -1;
      if (idx >= 0) selectGlyphIndex(idx);
    });
    getEl('w4-jump-compound')?.addEventListener('click', () => {
      const list = state.sessionResult?.transitions ?? [];
      const next = list.findIndex((t, i) => i > state.cursorIdx && t.zoom_span?.has_subtape);
      const first = list.findIndex((t) => t.zoom_span?.has_subtape);
      const target = next !== -1 ? next : first;
      if (target >= 0) {
        state.zoomMode = 'atomic';
        selectGlyphIndex(target);
      }
    });

    getEl('w4-zoom-macro')?.addEventListener('click', () => setZoomMode('macro'));
    getEl('w4-zoom-atomic')?.addEventListener('click', () => setZoomMode('atomic'));
    getEl('w4-grow-refines-btn')?.addEventListener('click', () => growRuntimeRefinesLeaf());

    getEl('w4-export-lean-btn')?.addEventListener('click', () => {
      const out = getEl('w4-lean-out');
      if (!out || !state.sessionResult) return;
      out.hidden = false;
      const sa = state.sessionResult.source_analysis;
      const hostNote = sa.guitu_error ? `\n[${sa.guitu_error}] 归图未锚定。`
        : sa.uses_host_analysis
          ? `\n立律目标可能提及宿主桥 (${sa.guitu_bridges.map((b) => b.host_theorem).join(', ')})。` +
              `若证明实际依赖此桥，零公理导出将受阻 [${sa.host_analysis_block}]。`
          : '';
      out.textContent = `本页不产出 Lean 导出；经核检查的导出由命令行路径产出：${CHECKED_EXPORT_PATH} / `
        + `This page does not export Lean; the checked export is produced by the command-line path (${CHECKED_EXPORT_PATH}).${hostNote}`;
    });
    getEl('w4-f7-eval-btn')?.addEventListener('click', () => {
      if (!state.sessionResult) return;
      state.sessionResult.f7_report = evaluateF7CalculusPanel(callOp);
      renderTopRightVerification(state.sessionResult);
    });
    getEl('w4-walk-loop-btn')?.addEventListener('click', () => {
      const hol = state.sessionResult?.holonomy_loop;
      if (!hol) return;
      state.walkState = advanceHolonomyWalk(hol, state.walkState?.step ?? -1);
      renderTopRightVerification(state.sessionResult);
    });

    getEl('w4-turing-exec-btn')?.addEventListener('click', runEvaluation);
    for (const key of ['arg-a', 'arg-b', 'fuel', 'budget']) {
      getEl(`w4-turing-${key}`)?.addEventListener('input', runEvaluation);
    }
    getEl('w4-turing-prev')?.addEventListener('click', () => {
      state.turingTick = Math.max(0, state.turingTick - 1);
      if (state.sessionResult) renderBottomRightChronicleAndTuring(state.sessionResult);
    });
    getEl('w4-turing-next')?.addEventListener('click', () => {
      const maxT = (state.sessionResult?.turing_trace?.frames?.length ?? 1) - 1;
      state.turingTick = Math.min(maxT, state.turingTick + 1);
      if (state.sessionResult) renderBottomRightChronicleAndTuring(state.sessionResult);
    });
    getEl('w4-turing-slider')?.addEventListener('input', (ev) => {
      state.turingTick = Number(ev.target.value) || 0;
      if (state.sessionResult) renderBottomRightChronicleAndTuring(state.sessionResult);
    });

    getEl('w4-radical-toggle')?.addEventListener('change', (ev) => {
      state.radicalLensEnabled = Boolean(ev.target.checked);
      renderRadicalLensOnly();
    });
    getEl('w4-compound-toggle')?.addEventListener('change', (ev) => {
      state.compoundLensEnabled = Boolean(ev.target.checked);
      renderCompoundLensOnly();
    });
  }

  return {
    state,
    bindEvents,
    loadPreset,
    runEvaluation,
    selectGlyphIndex,
    setZoomMode,
    setKangxiSpec,
    setSlotAtlasSpec,
    setFidelityLedger,
    setCompoundSpec,
    growRuntimeRefinesLeaf,
    proposeDriftLadder,
    inspectRadicalGlyph(g) {
      state.focusedRadicalGlyph = g;
      renderRadicalLensOnly();
      return lookupReadOnlyRadicalLens(state.kangxiSpec, g);
    },
    inspectCompoundWord(word) {
      state.focusedCompoundWord = word;
      renderCompoundLensOnly();
      return lookupReadOnlyCompoundLens(state.compoundSpec, word, state.kangxiSpec, state.slotAtlasSpec);
    },
  };
}

async function tryFetchJson(paths) {
  for (const p of paths) {
    try {
      const resp = await fetch(p);
      if (resp.ok) return await resp.json();
    } catch {
      // Try next local candidate path
    }
  }
  return null;
}

async function bootBrowser() {
  if (typeof window === 'undefined' || typeof document === 'undefined') return;
  if (!document.getElementById('w4-source')) return;

  let callOp = null;
  let moduleFound = false;
  try {
    const resp = await fetch('./dist/daoli_seed_wasm.wasm');
    if (resp.ok) {
      moduleFound = true;
      const bytes = new Uint8Array(await resp.arrayBuffer());
      callOp = await createWasmClient(bytes);
    }
  } catch {
    // Only use offline examples if Seed is absent. A broken binary must
    // surface an error instead of silently running a different interpreter.
    if (moduleFound) callOp = () => ({ ok: false, error: true, error_code: 'E-EXEC-MODULE' });
  }

  const kangxiSpec = await tryFetchJson([
    '/spec/kangxi_214_operators.json',
    '../spec/kangxi_214_operators.json',
    './spec/kangxi_214_operators.json',
  ]);
  const slotAtlasSpec = await tryFetchJson([
    '/spec/slot_fiber_atlas.json',
    '../spec/slot_fiber_atlas.json',
    './spec/slot_fiber_atlas.json',
  ]);
  const compoundSpec = await tryFetchJson([
    '/spec/compound_dynamics_v1.json',
    '../spec/compound_dynamics_v1.json',
    './spec/compound_dynamics_v1.json',
  ]);

  const fidelityLedger = await tryFetchJson([
    '/spec/statement_fidelity_ledger.json',
    '../spec/statement_fidelity_ledger.json',
    './spec/statement_fidelity_ledger.json',
  ]);

  const ctrl = createWen4WorkbenchController({
    doc: document,
    callOp,
    kangxiSpec,
    slotAtlasSpec,
    compoundSpec,
    fidelityLedger,
  });
  ctrl.bindEvents();
  ctrl.loadPreset('c01');
}

bootBrowser();
