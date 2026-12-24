//! Self-bootstrapping `05-wen4-first-principles` canon (`16` pure `L0` atoms + `2` `L0+` rational
//! stochastic atoms + `4`-axis orthogonal epistemic guardrail `WallTaint` + execution/sandbox/
//! chronicle ops + `《理经》` Layers 1–5 acyclic canon), preserving legacy `04c` lookup compatibility
//! for existing `Ops 0..9` regression suites.

use alloc::collections::BTreeMap;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use daoli_core::json::Value as V;

pub const CANON_VERSION: &str = "05-wen4-first-principles";
pub const LEGACY_CANON_COMPAT: &str = "04c-first-principles";

/// 16 pure `L0` atoms of `05-wen4-first-principles` (zero retired legacy glyphs).
pub const S0_ATOMS: [&str; 16] = [
    "域", "映", "境", "合", "分", "覆",
    "同", "非", "凡", "有",
    "动", "施", "极", "量",
    "述", "愿",
];

/// 2 `L0+` exact rational (`BigRat`) stochastic atoms (`F5`).
pub const L0_PLUS_ATOMS: [&str; 2] = ["混", "并"];

/// 5 `L0+` algebraic differential-ring & `F7` rational interval calculus atoms (`导/夹/逼/指/取对`).
pub const L0_PLUS_CALCULUS_ATOMS: [&str; 5] = ["导", "夹", "逼", "指", "取对"];

/// Classical 4-wall epistemic labels (kept at length 4 for backward compatibility with `Op 0`).
pub const FOUR_WALLS: [&str; 4] = ["理", "验", "愿", "闻"];

/// Full 5-glyph guardrail alphabet (`理 [S1]` pure bottom + 4 orthogonal non-pure axes).
pub const FOUR_WALL_GUARDRAIL: [&str; 5] = ["理", "验", "愿", "闻", "运"];

/// Execution, counterfactual sandbox, and append-only chronicle operators.
pub const EXEC_SANDBOX_CHRONICLE_OPS: [&str; 5] = ["用", "运", "循", "临", "退"];

/// `05-wen4-first-principles` epistemic verdicts (5 primary + same-domain scale overflow `逾`).
pub const VERDICTS_05: [&str; 6] = ["定", "闭", "缺", "悖", "退", "逾"];

/// Additive ordered-scale sub-operators (`Dao.Core.OrderedScale`).
pub const SCALE_SUBOPS: [&str; 4] = ["零", "益", "不逾", "一"];

/// Wave 1 asynchronous causal poset (`先/隔`) & algebraic cyclic feedback (`互饲`) operators.
pub const CAUSAL_POSET_FEEDBACK_OPS: [&str; 3] = ["先", "隔", "互饲"];

/// Wave 2 `L0++` exact `ℚ(√2, i)` quantum `F6` operators (`对易/扰测/换位/序守/溯复`).
pub const L0_PLUS_PLUS_QUANTUM_OPS: [&str; 5] = ["对易", "扰测", "换位", "序守", "溯复"];

/// Legacy `04c` glyphs retired from active `05` canon (retained only for legacy `Ops 1..9` compat).
pub const RETIRED_LEGACY_TOKENS: [&str; 6] = ["化", "称", "迭", "略", "谬", "并证"];

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum StratumTag {
    S1,
    S2,
    S3,
    U,
    Eff,
}

impl StratumTag {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::S1 => "S1",
            Self::S2 => "S2",
            Self::S3 => "S3",
            Self::U => "U",
            Self::Eff => "Eff",
        }
    }
}

/// 4-axis orthogonal epistemic & totality guardrail (`格`), decoupled from open precondition fibers.
/// Represented as four explicit booleans (never bit-packed).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Ord, PartialOrd)]
pub struct WallTaint {
    pub has_s2: bool,
    pub has_s3: bool,
    pub has_u: bool,
    pub has_eff: bool,
}

impl WallTaint {
    pub const fn pure_s1() -> Self {
        Self {
            has_s2: false,
            has_s3: false,
            has_u: false,
            has_eff: false,
        }
    }

    pub const fn s2() -> Self {
        Self {
            has_s2: true,
            has_s3: false,
            has_u: false,
            has_eff: false,
        }
    }

    pub const fn s3() -> Self {
        Self {
            has_s2: false,
            has_s3: true,
            has_u: false,
            has_eff: false,
        }
    }

    pub const fn u() -> Self {
        Self {
            has_s2: false,
            has_s3: false,
            has_u: true,
            has_eff: false,
        }
    }

    pub const fn eff() -> Self {
        Self {
            has_s2: false,
            has_s3: false,
            has_u: false,
            has_eff: true,
        }
    }

    pub const fn is_pure_s1(self) -> bool {
        !self.has_s2 && !self.has_s3 && !self.has_u && !self.has_eff
    }

    pub const fn join(self, other: Self) -> Self {
        Self {
            has_s2: self.has_s2 || other.has_s2,
            has_s3: self.has_s3 || other.has_s3,
            has_u: self.has_u || other.has_u,
            has_eff: self.has_eff || other.has_eff,
        }
    }

    pub const fn le(self, other: Self) -> bool {
        (!self.has_s2 || other.has_s2)
            && (!self.has_s3 || other.has_s3)
            && (!self.has_u || other.has_u)
            && (!self.has_eff || other.has_eff)
    }

    /// Discharge `has_eff` only after lawful well-founded rank promotion (`运 -> 用`).
    pub const fn discharge_eff(self) -> Self {
        Self {
            has_s2: self.has_s2,
            has_s3: self.has_s3,
            has_u: self.has_u,
            has_eff: false,
        }
    }

    pub const fn wall_label(self) -> &'static str {
        if self.is_pure_s1() {
            "理"
        } else if self.has_eff {
            "运"
        } else if self.has_u {
            "闻"
        } else if self.has_s3 {
            "愿"
        } else {
            "验"
        }
    }

    pub fn active_walls(self) -> Vec<&'static str> {
        if self.is_pure_s1() {
            let mut v = Vec::new();
            v.push("理");
            return v;
        }
        let mut out = Vec::new();
        if self.has_s2 {
            out.push("验");
        }
        if self.has_s3 {
            out.push("愿");
        }
        if self.has_u {
            out.push("闻");
        }
        if self.has_eff {
            out.push("运");
        }
        out
    }

    pub fn to_json(self) -> V {
        V::object(&[
            ("is_pure_s1", V::Bool(self.is_pure_s1())),
            ("has_s2", V::Bool(self.has_s2)),
            ("has_s3", V::Bool(self.has_s3)),
            ("has_u", V::Bool(self.has_u)),
            ("has_eff", V::Bool(self.has_eff)),
            ("label", V::from(self.wall_label())),
            (
                "active_walls",
                V::Array(self.active_walls().into_iter().map(V::from).collect()),
            ),
        ])
    }
}

/// 7-state per-glyph information polarity (`wen4_canon_05.json`: `≡/▼/▲/⊕/⋈/⚡/◇`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum InfoPolarity {
    Conservative,    // ≡ 保真守恒变换或等价改写
    CoarsenForget,   // ▼ 商化粗粒化、并纤丢信息或凸混合熵增
    RefineSplit,     // ▲ 窗口精化破盲、探蕴长叶或覆贴片合龙增信
    IntroduceExtend, // ⊕ 新域/新见证/独立乘积张量引入
    BranchFork,      // ⋈ 余积「分」分枝或条件案例分流
    ShockConflict,   // ⚡ 外科干预「施」、裂蕴暴露、否定排斥或环戾冲突
    ModalDefer,      // ◇ 步进演化「动」、跨层「述」、未核「闻」、立向「愿」或图灵「运」
}

impl InfoPolarity {
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::Conservative => "≡",
            Self::CoarsenForget => "▼",
            Self::RefineSplit => "▲",
            Self::IntroduceExtend => "⊕",
            Self::BranchFork => "⋈",
            Self::ShockConflict => "⚡",
            Self::ModalDefer => "◇",
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Conservative => "conservative",
            Self::CoarsenForget => "coarsen_forget",
            Self::RefineSplit => "refine_split",
            Self::IntroduceExtend => "introduce_extend",
            Self::BranchFork => "branch_fork",
            Self::ShockConflict => "shock_conflict",
            Self::ModalDefer => "modal_defer",
        }
    }

    pub fn to_json(self) -> V {
        V::object(&[
            ("symbol", V::from(self.symbol())),
            ("name", V::from(self.name())),
        ])
    }
}

/// `05-wen4-first-principles` epistemic verdict (5 primary + `逾` scale overflow).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum EpistemicVerdict {
    Ding, // 定
    Bi,   // 闭 (闭蕴)
    Que,  // 缺 (三重缺细分)
    /// 未：没有判。前提没说、句子没读懂、证明没核过，都停在这里，不升为定，也不降为缺或悖。
    Wei,
    Yu,   // 逾 (同承载域内越量界)
    Bei,  // 悖 (逻辑矛盾 / 环戾 / 域正交空交)
    Tui,  // 退 (只增历史退场，不生伪悖)
}

impl EpistemicVerdict {
    pub const fn glyph(self) -> &'static str {
        match self {
            Self::Ding => "定",
            Self::Bi => "闭",
            Self::Que => "缺",
            Self::Wei => "未",
            Self::Yu => "逾",
            Self::Bei => "悖",
            Self::Tui => "退",
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Ding => "ding",
            Self::Bi => "bi",
            Self::Que => "que",
            Self::Wei => "wei",
            Self::Yu => "yu",
            Self::Bei => "bei",
            Self::Tui => "tui",
        }
    }
}

/// Triple `缺` sub-classification (`wen4_canon_05.json`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum QueSubkind {
    FiberSplit,          // 纤维盲区缺 / MISSING_CLOSURE_MEDIATOR
    StochIntermediate,   // 概率模糊缺 / STOCH_EXPECTATION_INTERMEDIATE
    ContextIncompatible, // 语境不相容缺 / NONCOMMUTING_NO_JOINT_POVM
}

impl QueSubkind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::FiberSplit => "MISSING_CLOSURE_MEDIATOR",
            Self::StochIntermediate => "STOCH_EXPECTATION_INTERMEDIATE",
            Self::ContextIncompatible => "NONCOMMUTING_NO_JOINT_POVM",
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::FiberSplit => "纤维盲区缺",
            Self::StochIntermediate => "概率模糊缺",
            Self::ContextIncompatible => "语境不相容缺",
        }
    }
}

/// The 10 orthogonal persistent state root channels (`wen4_canon_05.json`: `state_roots_10`).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum StateRootSlot {
    EnvRoot = 0,
    WindowRoot = 1,
    ClaimRoot = 2,
    CausalRoot = 3,
    ScaleRoot = 4,
    AtlasRoot = 5,
    StochRoot = 6,
    TaintRoot = 7,
    GoalRoot = 8,
    LedgerRoot = 9,
}

impl StateRootSlot {
    pub const ALL: [StateRootSlot; 10] = [
        Self::EnvRoot,
        Self::WindowRoot,
        Self::ClaimRoot,
        Self::CausalRoot,
        Self::ScaleRoot,
        Self::AtlasRoot,
        Self::StochRoot,
        Self::TaintRoot,
        Self::GoalRoot,
        Self::LedgerRoot,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::EnvRoot => "EnvRoot",
            Self::WindowRoot => "WindowRoot",
            Self::ClaimRoot => "ClaimRoot",
            Self::CausalRoot => "CausalRoot",
            Self::ScaleRoot => "ScaleRoot",
            Self::AtlasRoot => "AtlasRoot",
            Self::StochRoot => "StochRoot",
            Self::TaintRoot => "TaintRoot",
            Self::GoalRoot => "GoalRoot",
            Self::LedgerRoot => "LedgerRoot",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonDef {
    pub glyph: &'static str,
    pub layer: u8,
    pub rank: u8,
    pub stratum: StratumTag,
    pub deps: &'static [&'static str],
    pub expr: &'static str,
    pub s2_guard: &'static str,
}

pub const CANON_TABLE: &[CanonDef] = &[
    // Layer 0 (`05-wen4-first-principles`: 16 pure L0 primitives, rank 0)
    CanonDef { glyph: "域", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.Carrier(X : Sort u)", s2_guard: "" },
    CanonDef { glyph: "映", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.Morphism(f : X -> Y)", s2_guard: "" },
    CanonDef { glyph: "境", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.Observation(p : 里 -> 表)", s2_guard: "" },
    CanonDef { glyph: "合", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.Product(X x Y / P /\\ Q)", s2_guard: "" },
    CanonDef { glyph: "分", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.Coproduct(X + Y / P \\/ Q)", s2_guard: "" },
    CanonDef { glyph: "覆", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.CoverSite(colim U_i)", s2_guard: "" },
    CanonDef { glyph: "同", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.Identity(x =_X y)", s2_guard: "" },
    CanonDef { glyph: "非", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.Negation(P -> False)", s2_guard: "" },
    CanonDef { glyph: "凡", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.Forall(Pi_p)", s2_guard: "" },
    CanonDef { glyph: "有", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.Exists(Sigma_p)", s2_guard: "" },
    CanonDef { glyph: "动", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.Dynamics(T : X -> X)", s2_guard: "" },
    CanonDef { glyph: "施", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.SurgicalIntervention(do(a))", s2_guard: "" },
    CanonDef { glyph: "极", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.FixedPoint(mu F / nu F)", s2_guard: "" },
    CanonDef { glyph: "量", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.OrderedScale(零, 益, 不逾, 一)", s2_guard: "" },
    CanonDef { glyph: "述", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0.QuoteSeam(v < n)", s2_guard: "" },
    CanonDef { glyph: "愿", layer: 0, rank: 0, stratum: StratumTag::S3, deps: &[], expr: "L0.StanceCap(S3)", s2_guard: "" },
    // L0+ Rational Stochastic Pair (`F5`)
    CanonDef { glyph: "混", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0+.ConvexMix(sum p_i mu_i, BigRat)", s2_guard: "" },
    CanonDef { glyph: "并", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "L0+.IndepTensor(mu (x) nu)", s2_guard: "" },
    // Execution / Sandbox / Chronicle (`05`)
    CanonDef { glyph: "用", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["极", "量"], expr: "VerifiedTotalExec(rankedExecPromotesToTotal)", s2_guard: "" },
    CanonDef { glyph: "运", layer: 4, rank: 1, stratum: StratumTag::Eff, deps: &["动"], expr: "Eff.StepMachine(TuringGeneralExec)", s2_guard: "" },
    CanonDef { glyph: "循", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["动", "极"], expr: "StepLoopOrStructuralInduction", s2_guard: "" },
    CanonDef { glyph: "闭", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "凡"], expr: "Modal.Closed(凡甲乙, 同蕴(甲,乙) -> 然(甲) -> 然(乙))", s2_guard: "" },
    CanonDef { glyph: "合证", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["合"], expr: "AndIntro(合证左与右)", s2_guard: "" },
    // First-class L1 lax functor `喻` & deterministic combinators on `I x 临` (`05-wen4-first-principles`)
    CanonDef { glyph: "喻", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["映", "境", "覆", "分", "量"], expr: "L1.YuLaxFunctor(F, 契, ▼裂蕴, 量容)", s2_guard: "" },
    CanonDef { glyph: "所", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["映", "有"], expr: "Comb.SuoAdjoint(Im(V) = {y | exists x, V(x,y)})", s2_guard: "" },
    CanonDef { glyph: "者", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["域", "合"], expr: "Comb.ZheCompress({x : Carrier | P x})", s2_guard: "" },
    CanonDef { glyph: "使", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["施", "动"], expr: "Comb.CausativeLift(target, pred -> do)", s2_guard: "" },
    CanonDef { glyph: "令", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["映", "施"], expr: "Comb.LocalLetOrCausative(令)", s2_guard: "" },
    CanonDef { glyph: "以", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["映", "合"], expr: "Comb.InstrumentBind(inst, verb, obj)", s2_guard: "" },
    CanonDef { glyph: "于", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["域", "境"], expr: "Comb.CarrierAnchor(expr, anchor)", s2_guard: "" },
    // Legacy `04c` compatibility aliases (only consulted by legacy `Ops 1..9` inputs)
    CanonDef { glyph: "化", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "Compat04c.Morph(split into 映/动 in 05)", s2_guard: "" },
    CanonDef { glyph: "迭", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "Compat04c.Fix(split into 极/运/循 in 05)", s2_guard: "" },
    CanonDef { glyph: "称", layer: 0, rank: 0, stratum: StratumTag::S1, deps: &[], expr: "Compat04c.Quote(replaced by 述/曰 in 05)", s2_guard: "" },
    CanonDef { glyph: "略", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "凡"], expr: "Compat04c.Closed(replaced by 闭/闭蕴 in 05)", s2_guard: "" },
    // Layer 1 (rank 1..4)
    CanonDef { glyph: "异", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["非", "同"], expr: "非(同(甲, 乙))", s2_guard: "" },
    CanonDef { glyph: "悖", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["非", "凡", "同"], expr: "非(凡实, 同(实, 实))", s2_guard: "" },
    CanonDef { glyph: "蕴", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["域", "映", "同"], expr: "域{实 | 同(映(实), 表)}", s2_guard: "" },
    CanonDef { glyph: "同蕴", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["映", "同"], expr: "同(映(甲), 映(乙))", s2_guard: "" },
    CanonDef { glyph: "闭蕴", layer: 1, rank: 3, stratum: StratumTag::S1, deps: &["蕴", "闭"], expr: "闭(蕴(表))", s2_guard: "" },
    CanonDef { glyph: "探蕴", layer: 1, rank: 2, stratum: StratumTag::S2, deps: &["境", "蕴"], expr: "RefinesView(境, 蕴(表))", s2_guard: "于当前探境成立" },
    CanonDef { glyph: "子", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["域", "境", "极"], expr: "自闭合持久内生宏单元", s2_guard: "" },
    CanonDef { glyph: "元子", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["域", "境", "极"], expr: "自闭合持久宏纤维单元", s2_guard: "" },
    CanonDef { glyph: "合子", layer: 1, rank: 3, stratum: StratumTag::S1, deps: &["元子", "合"], expr: "异蕴相合且非退化常值之大子", s2_guard: "" },
    CanonDef { glyph: "内蕴上透", layer: 1, rank: 3, stratum: StratumTag::S1, deps: &["裂蕴", "映"], expr: "p1裂 => (p2 o p1)必裂 (静态不可屏蔽)", s2_guard: "" },
    CanonDef { glyph: "跨蕴合透", layer: 1, rank: 4, stratum: StratumTag::S1, deps: &["闭蕴", "合"], expr: "forall b, 闭蕴(p1,b) /\\ 异命运(b1,b2) in p2^-1(c) => 裂蕴(p2 o p1,c)", s2_guard: "" },
    CanonDef { glyph: "动振荡屏蔽", layer: 2, rank: 4, stratum: StratumTag::S1, deps: &["动象", "闭蕴"], expr: "not DynamicXiang(p1) /\\ p1振荡 subset p2^-1(c) => DynamicXiang(p2 o p1)", s2_guard: "" },
    CanonDef { glyph: "析", layer: 1, rank: 1, stratum: StratumTag::S1, deps: &["境", "映", "凡", "同"], expr: "凡实, 同(他映(前境(实)), 后境(实))", s2_guard: "" },
    CanonDef { glyph: "空", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "非", "有"], expr: "非(有实 in 蕴(表))", s2_guard: "" },
    CanonDef { glyph: "定", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "有", "凡", "合"], expr: "合(有实 in 蕴(表), 凡实 in 蕴(表), 然(实))", s2_guard: "" },
    CanonDef { glyph: "妄", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "有", "凡", "非", "合"], expr: "合(有实 in 蕴(表), 凡实 in 蕴(表), 非(然(实)))", s2_guard: "" },
    CanonDef { glyph: "缺", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "有", "非", "合"], expr: "合(有甲 in 蕴(表).然(甲), 有乙 in 蕴(表).非(然(乙)))", s2_guard: "" },
    CanonDef { glyph: "裂蕴", layer: 1, rank: 3, stratum: StratumTag::S1, deps: &["缺"], expr: "缺(蕴(表))", s2_guard: "" },
    CanonDef { glyph: "动裂", layer: 1, rank: 2, stratum: StratumTag::S1, deps: &["蕴", "动", "有", "异", "合"], expr: "有甲乙, 合(同蕴(甲,乙), 异(映(动(甲)), 映(动(乙))))", s2_guard: "" },
    CanonDef { glyph: "盲", layer: 1, rank: 3, stratum: StratumTag::S1, deps: &["缺", "有"], expr: "有表, 缺(蕴(表))", s2_guard: "" },
    CanonDef { glyph: "静裂", layer: 1, rank: 4, stratum: StratumTag::S1, deps: &["盲"], expr: "盲(映)", s2_guard: "" },
    // Layer 2 (rank 1..3)
    CanonDef { glyph: "群", layer: 2, rank: 1, stratum: StratumTag::S1, deps: &["域", "映", "合", "同"], expr: "群作于域(自同构群 G ↷ 域)", s2_guard: "" },
    CanonDef { glyph: "满", layer: 2, rank: 1, stratum: StratumTag::S1, deps: &["映", "凡", "有", "同"], expr: "凡表, 有实, 同(映(实), 表)", s2_guard: "" },
    CanonDef { glyph: "逆", layer: 2, rank: 1, stratum: StratumTag::S1, deps: &["映", "凡", "同", "合"], expr: "合(凡实 同(后(前(实)), 实), 凡表 同(前(后(表)), 表))", s2_guard: "" },
    CanonDef { glyph: "左逆", layer: 2, rank: 1, stratum: StratumTag::S1, deps: &["映", "凡", "同"], expr: "凡实, 同(后(前(实)), 实)", s2_guard: "" },
    CanonDef { glyph: "全逆", layer: 2, rank: 2, stratum: StratumTag::S1, deps: &["逆"], expr: "逆(前, 后)", s2_guard: "" },
    CanonDef { glyph: "属", layer: 2, rank: 2, stratum: StratumTag::S1, deps: &["同蕴", "凡", "同"], expr: "凡甲乙, 若同蕴(甲, 乙) 则 同(甲, 乙)", s2_guard: "" },
    CanonDef { glyph: "归", layer: 2, rank: 2, stratum: StratumTag::S1, deps: &["满", "同蕴", "凡", "合"], expr: "满(后) /\\ 凡甲乙(同蕴(后,甲,乙) <-> 同蕴(前,甲,乙))", s2_guard: "" },
    CanonDef { glyph: "契", layer: 2, rank: 2, stratum: StratumTag::S1, deps: &["映", "逆", "有"], expr: "有他映, 逆(本映, 他映)", s2_guard: "" },
    CanonDef { glyph: "动契", layer: 2, rank: 3, stratum: StratumTag::S1, deps: &["契", "动", "域"], expr: "契(映) /\\ 保动(映)", s2_guard: "" },
    CanonDef { glyph: "象", layer: 2, rank: 3, stratum: StratumTag::S1, deps: &["闭", "同蕴", "动", "施"], expr: "静象(闭) \\/ 动象(动保同蕴) \\/ 施象(施保同蕴 /\\ 写隔离)", s2_guard: "" },
    CanonDef { glyph: "静象", layer: 2, rank: 3, stratum: StratumTag::S1, deps: &["闭"], expr: "闭(映)", s2_guard: "" },
    CanonDef { glyph: "动象", layer: 2, rank: 3, stratum: StratumTag::S1, deps: &["同蕴", "动", "凡"], expr: "凡甲乙, 若同蕴(甲,乙) 则 同蕴(动(甲),动(乙))", s2_guard: "" },
    CanonDef { glyph: "施象", layer: 2, rank: 3, stratum: StratumTag::S1, deps: &["同蕴", "施", "凡", "合"], expr: "凡道, 凡施保同蕴 /\\ 写隔离", s2_guard: "" },
    // Layer 3 (rank 1..4)
    CanonDef { glyph: "图册", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["覆", "合", "域"], expr: "合(覆境片, 项, 值, 覆, 容)", s2_guard: "" },
    CanonDef { glyph: "覆境", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["图册", "境"], expr: "覆(片, 境)", s2_guard: "" },
    CanonDef { glyph: "守", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["境", "动", "极", "凡"], expr: "凡态 in 极.lfp(动, 初实), 然(域, 态)", s2_guard: "" },
    CanonDef { glyph: "退", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["动", "非", "境"], expr: "既证于前态, 经动而不复然, 卸前证入退账", s2_guard: "" },
    CanonDef { glyph: "止", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["施", "有", "凡", "同", "合"], expr: "有静机, 凡态, 同(施.channel(doStep(道,静机,态)), 施.channel(态)) /\\ 写隔离", s2_guard: "" },
    CanonDef { glyph: "器", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["域", "映", "动", "量", "凡"], expr: "具储/耗/补三量, 凡动, 不逾(益(后储, 耗), 益(前储, 补))", s2_guard: "" },
    CanonDef { glyph: "可续", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["动", "极"], expr: "极.gfp(可续步, 初态)", s2_guard: "" },
    CanonDef { glyph: "步传", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["图册", "凡", "合", "同"], expr: "合(覆(片,始), 覆(片,末), 凡映, 若容(片,映) 则 同(映(末), 值映(映(始))))", s2_guard: "" },
    CanonDef { glyph: "贯", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["图册", "凡", "有"], expr: "有全局映, 凡片, 凡项 in 覆(片), 容(片, 全局映)", s2_guard: "" },
    CanonDef { glyph: "环贯", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["图册", "贯"], expr: "沿闭环步传无阻且存在全局截面", s2_guard: "" },
    CanonDef { glyph: "逾", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["量", "异", "合"], expr: "合(量.不逾(乙, 甲), 异(甲, 乙))", s2_guard: "" },
    CanonDef { glyph: "小", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["逾"], expr: "逾(乙, 甲)", s2_guard: "" },
    CanonDef { glyph: "阻", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["贯", "非"], expr: "非(贯(图册))", s2_guard: "" },
    CanonDef { glyph: "环阻", layer: 3, rank: 4, stratum: StratumTag::S1, deps: &["阻"], expr: "沿闭环无可贯截面之拓扑阻", s2_guard: "" },
    CanonDef { glyph: "戾", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["步传", "极", "异", "凡"], expr: "沿闭环步传一周, 凡初值, 异(终值, 初值)", s2_guard: "" },
    CanonDef { glyph: "环戾", layer: 3, rank: 4, stratum: StratumTag::S1, deps: &["戾"], expr: "闭环全移和乐非平凡之戾", s2_guard: "" },
    CanonDef { glyph: "竭", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["器", "可续", "逾", "非", "合"], expr: "合(凡步补同于零, 定耗逾零) -> 非(可续(初态))", s2_guard: "" },
    CanonDef { glyph: "余", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["器", "逾", "量", "有", "合"], expr: "有量 r, 合(逾(r, 零), 量.不逾(量.益(底线, r), 储))", s2_guard: "" },
    CanonDef { glyph: "有余", layer: 3, rank: 4, stratum: StratumTag::S1, deps: &["余"], expr: "余(器, 底线)", s2_guard: "" },
    CanonDef { glyph: "留白", layer: 3, rank: 4, stratum: StratumTag::S1, deps: &["余"], expr: "余(器, 底线)", s2_guard: "" },
    CanonDef { glyph: "凡戾必阻", layer: 3, rank: 4, stratum: StratumTag::S1, deps: &["戾", "阻", "悖"], expr: "若戾(图册)/\\贯(图册) 则 悖", s2_guard: "" },
    // Layer 4 (rank 1..4) — Four walls: 理 · 验 · 愿 · 闻 + 运
    CanonDef { glyph: "恒", layer: 4, rank: 1, stratum: StratumTag::S1, deps: &["映", "量", "凡"], expr: "凡步 in 量, 然(域, 求值(轨, 步))", s2_guard: "" },
    CanonDef { glyph: "闻", layer: 4, rank: 1, stratum: StratumTag::U, deps: &["述"], expr: "U.Hearsay(未核外来输入，闻不入理)", s2_guard: "" },
    CanonDef { glyph: "验", layer: 4, rank: 3, stratum: StratumTag::S2, deps: &["境", "逾", "凡", "同"], expr: "立前境唯观小于定界之步以校轨", s2_guard: "前境限小于定界，不保界外" },
    CanonDef { glyph: "同格自称", layer: 4, rank: 2, stratum: StratumTag::S1, deps: &["述", "悖"], expr: "同格全映全移自述必悖", s2_guard: "" },
    CanonDef { glyph: "律不推愿", layer: 4, rank: 3, stratum: StratumTag::S1, deps: &["愿", "闭", "缺", "悖"], expr: "纯律对愿立去愿之境, 独⊭", s2_guard: "" },
    CanonDef { glyph: "验不证恒", layer: 4, rank: 4, stratum: StratumTag::S2, deps: &["验", "恒", "盲", "悖"], expr: "前境盲于界外, 验⊭", s2_guard: "有限步观测永不证永恒安全" },
    // Layer 5 (rank 2..5) — Three-regime triad: 和 / 齐同 / 乱
    CanonDef { glyph: "武", layer: 5, rank: 2, stratum: StratumTag::S1, deps: &["止"], expr: "止(戈)", s2_guard: "" },
    CanonDef { glyph: "生命", layer: 5, rank: 3, stratum: StratumTag::S1, deps: &["器", "守", "逾"], expr: "合(开放之器, 守(底线之上储), 步补逾零)", s2_guard: "" },
    CanonDef { glyph: "齐同", layer: 5, rank: 4, stratum: StratumTag::S1, deps: &["余", "缺", "蕴", "异", "非"], expr: "合(多蕴异, 单粗化致缺, 非(余))", s2_guard: "" },
    CanonDef { glyph: "乱", layer: 5, rank: 4, stratum: StratumTag::S1, deps: &["缺", "阻", "竭"], expr: "合(破界散束, 图册多环阻戾, 器竭失守)", s2_guard: "" },
    CanonDef { glyph: "锁", layer: 5, rank: 4, stratum: StratumTag::S1, deps: &["盲", "可续", "守", "器", "非"], expr: "合(守(内境, 初态), 盲(内境, 可续), 非(可续(初态)))", s2_guard: "" },
    CanonDef { glyph: "和", layer: 5, rank: 5, stratum: StratumTag::S1, deps: &["齐同", "余", "逾", "器", "守", "止"], expr: "合(异蕴不齐同, 不逾(总耗, 总补), 守(底线, 共储), 有共余/\\超余则止耦)", s2_guard: "" },
    CanonDef { glyph: "镜", layer: 5, rank: 5, stratum: StratumTag::S1, deps: &["齐同", "余", "缺", "定", "逾", "止", "愿", "述"], expr: "合(缺非妄定, 他愿写隔离, 述上不缩齐同, 超共余止增幅)", s2_guard: "" },
    // Wave 1 Causal Poset & Algebraic Feedback
    CanonDef { glyph: "先", layer: 3, rank: 1, stratum: StratumTag::S1, deps: &["动", "极", "量"], expr: "CausalEventNet.prec(a, b) / properTime", s2_guard: "" },
    CanonDef { glyph: "隔", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["先", "施", "非"], expr: "Spacelike(a, b) /\\ DisjointFootprints(a, b)", s2_guard: "" },
    CanonDef { glyph: "互饲", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["动", "量", "极"], expr: "(I - G) x = b, gamma_prod < 1", s2_guard: "" },
    // Wave 2 Exact Q(√2, i) Quantum F6
    CanonDef { glyph: "对易", layer: 2, rank: 1, stratum: StratumTag::S1, deps: &["映", "同", "非"], expr: "[A, B] = A*B - B*A over QMat(Q(sqrt(2), i))", s2_guard: "" },
    CanonDef { glyph: "扰测", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["境", "施", "对易"], expr: "Luders(P0, P1, rho) != rho => WriteFootprint != 0", s2_guard: "" },
    CanonDef { glyph: "换位", layer: 3, rank: 2, stratum: StratumTag::S1, deps: &["域", "境", "对易", "盲"], expr: "A' commutant preserves partialTraceEnvQ", s2_guard: "" },
    CanonDef { glyph: "序守", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["守", "极", "施"], expr: "Psi_G(E) = sqrt(G) * Phi*(E) * sqrt(G)", s2_guard: "" },
    CanonDef { glyph: "溯复", layer: 3, rank: 3, stratum: StratumTag::S1, deps: &["映", "混", "对易"], expr: "Petz(sigma, Phi) (forbids naive classical Pinsker-KL)", s2_guard: "" },
];

pub fn lookup_canon(glyph: &str) -> Option<&'static CanonDef> {
    let normalized = match glyph {
        "缕" => "蕴",
        "同缕" => "同蕴",
        "不越" => "不逾",
        _ => glyph,
    };
    CANON_TABLE.iter().find(|d| d.glyph == normalized)
}

pub fn is_s0_atom(glyph: &str) -> bool {
    S0_ATOMS.contains(&glyph)
}

pub fn is_l0_plus_atom(glyph: &str) -> bool {
    L0_PLUS_ATOMS.contains(&glyph)
}

pub fn is_retired_legacy(glyph: &str) -> bool {
    RETIRED_LEGACY_TOKENS.contains(&glyph)
}

pub fn dao_anchor_for_glyph(glyph: &str) -> &'static str {
    match glyph {
        "域" => "Dao.Core.Carrier",
        "映" => "Dao.Core.Morphism",
        "境" => "Dao.Core.Kernel.Observation",
        "合" => "Dao.Core.Product",
        "分" => "Dao.Core.Structure.HeytingCoproduct.HeytingFive",
        "覆" => "Dao.Core.Structure.CoveringAndGluing.CoverSite",
        "同" => "Dao.Core.Identity",
        "非" => "Dao.Core.Negation",
        "凡" => "Dao.Core.Modal.Forall",
        "有" => "Dao.Core.Modal.Exists",
        "动" => "Dao.Core.Dynamics",
        "施" => "Dao.Core.Structure.SurgicalIntervention",
        "极" => "Dao.Core.FixedPoint",
        "量" => "Dao.Core.OrderedScale",
        "述" => "Dao.Core.QuoteSeam.wellStratified",
        "愿" => "Dao.Core.ParamIndep.notEntails",
        "混" => "Dao.Analysis.Probability.RationalStochastic.convexMixDist",
        "并" => "Dao.Analysis.Probability.RationalStochastic.IsIndependentProduct",
        "导" => "Dao.Core.WenSemantics.DifferentialRing.symDerivEqDualEval",
        "夹" => "Dao.Analysis.Probability.RationalInterval.outwardRoundDyadicSound",
        "逼" => "Dao.Analysis.Probability.RationalInterval.intervalLtSound",
        "指" => "Dao.Analysis.Probability.RationalInterval.ratExpIntervalSound",
        "取对" => "Dao.Analysis.Probability.RationalInterval.ratLogIntervalSound",
        "用" => "Dao.Core.Structure.CoveringAndGluing.rankedExecPromotesToTotal",
        "运" => "Dao.Core.Structure.CoveringAndGluing.StepMachine",
        "循" => "Wen4TraceSoundness.runGlyphSeqAppend",
        "临" | "退临" => "Wen4TraceSoundness.linRollbackRestoresSnapshot",
        "退" => "Wen4TraceSoundness.retireWitnessNoFalseContradiction",
        "闭" | "闭蕴" => "Dao.Core.Kernel.Observation.Closed",
        "裂蕴" => "Dao.Core.Kernel.Observation.FiberSplit",
        "子" | "元子" | "合子" => "Dao.Core.Structure.ZiOperator.Zi",
        "探蕴" => "Dao.Core.Kernel.Observation.wideningRefinesSeparates",
        "先" => "Dao.Core.Structure.CausalPoset.CausalEventNet",
        "隔" => "Dao.Core.Structure.CausalPoset.spacelikeDisjointFootprintsCommute",
        "互饲" => "Dao.Core.Structure.CausalPoset.discreteSmallGainUniformBound",
        "对易" => "Dao.Analysis.Geometry.QuantumExactSlice.pauliXZNonCommuting",
        "扰测" => "Dao.Analysis.Geometry.QuantumExactSlice.nonCommutingLudersDisturbs",
        "换位" => "Dao.Analysis.Geometry.QuantumExactSlice.commutantDrainBlindToLocalWitness",
        "序守" => "Dao.Analysis.Geometry.QuantumExactSlice.seqProdFixedFaceWitness",
        "溯复" => "Dao.Analysis.Geometry.QuantumExactSlice.petzDephase2Witness",
        "开维" => "Dao.Core.Kernel.Openness.OpenDimExtension",
        "喻" | "施喻" | "立喻曰" => "Dao.Core.Structure.CoveringAndGluing.YuLaxFunctor",
        "所" => "Dao.Core.WenSemantics.FocusCombinators.suoAdjointPatientImageIff",
        "者" => "Dao.Core.WenSemantics.FocusCombinators.zheCompressFiberUniversal",
        "使" | "令" => "Dao.Core.WenSemantics.FocusCombinators.causativeLiftOnIsolatedSystem",
        "以" | "于" => "Dao.Core.WenSemantics.FocusCombinators.yiBindMediatorRestoresComp",
        "其" => "Dao.Core.WenSemantics.FocusCombinators.resolveFocus",
        _ => "Dao.Core.OpenSymbol",
    }
}

pub fn is_registered_operator(glyph: &str) -> bool {
    lookup_canon(glyph).is_some()
        || L0_PLUS_CALCULUS_ATOMS.contains(&glyph)
        || SCALE_SUBOPS.contains(&glyph)
        || matches!(
            glyph,
            "蕴" | "闭蕴" | "异蕴" | "探蕴" | "开维" | "子" | "元子" | "合子" | "活子" | "临" | "暂临" | "退临" | "临境" | "临文" | "理" | "不及" | "其" | "施喻" | "立喻曰"
        )
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CustomDefInfo {
    pub glyph: String,
    pub rank: u8,
    pub stratum: StratumTag,
    pub expr: String,
    pub deps: Vec<String>,
    pub s2_guard: String,
    pub guard_stripped: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnfoldTreeNode {
    pub glyph: String,
    pub rank: u8,
    pub stratum: StratumTag,
    pub expr: String,
    pub s2_guard: String,
    pub children: Vec<UnfoldTreeNode>,
}

pub fn unfold_glyph_tree(
    glyph: &str,
    depth: u8,
    simulate_shift: bool,
    custom_defs: &BTreeMap<String, CustomDefInfo>,
    visited: &mut Vec<String>,
) -> (UnfoldTreeNode, String) {
    if visited.iter().any(|v| v == glyph) {
        let node = UnfoldTreeNode {
            glyph: glyph.to_string(),
            rank: 0,
            stratum: StratumTag::S1,
            expr: String::from("E_CIRCULAR_DISCHARGE"),
            s2_guard: String::new(),
            children: Vec::new(),
        };
        return (node, String::from("E_CIRCULAR_DISCHARGE"));
    }

    if let Some(c) = custom_defs.get(glyph) {
        let mut s2_guard = c.s2_guard.clone();
        if simulate_shift && !s2_guard.is_empty() {
            s2_guard.push_str(" [移境重开]");
        }
        let mut children = Vec::new();
        let mut expanded = Vec::new();
        if depth > 0 {
            visited.push(glyph.to_string());
            for dep in &c.deps {
                let (ch, exp) = unfold_glyph_tree(dep, depth - 1, simulate_shift, custom_defs, visited);
                children.push(ch);
                expanded.push(exp);
            }
            visited.pop();
        }
        let expanded_s0 = if expanded.is_empty() {
            c.expr.clone()
        } else {
            alloc::format!("{} [展开: {}]", c.expr, expanded.join(" · "))
        };
        return (
            UnfoldTreeNode {
                glyph: glyph.to_string(),
                rank: c.rank,
                stratum: c.stratum,
                expr: c.expr.clone(),
                s2_guard,
                children,
            },
            expanded_s0,
        );
    }

    if let Some(def) = lookup_canon(glyph) {
        let mut s2_guard = String::from(def.s2_guard);
        if simulate_shift && !s2_guard.is_empty() {
            s2_guard.push_str(" [移境重开]");
        }
        let mut children = Vec::new();
        let mut expanded = Vec::new();
        if depth > 0 && !def.deps.is_empty() && !(def.stratum == StratumTag::S2 && simulate_shift) {
            visited.push(glyph.to_string());
            for &dep in def.deps {
                let (ch, exp) = unfold_glyph_tree(dep, depth - 1, simulate_shift, custom_defs, visited);
                children.push(ch);
                expanded.push(exp);
            }
            visited.pop();
        }
        let expanded_s0 = if expanded.is_empty() || def.rank == 0 {
            String::from(def.expr)
        } else {
            alloc::format!("{} [L0展: {}]", def.expr, expanded.join(" ∧ "))
        };
        return (
            UnfoldTreeNode {
                glyph: glyph.to_string(),
                rank: def.rank,
                stratum: def.stratum,
                expr: String::from(def.expr),
                s2_guard,
                children,
            },
            expanded_s0,
        );
    }

    let node = UnfoldTreeNode {
        glyph: glyph.to_string(),
        rank: 0,
        stratum: StratumTag::U,
        expr: alloc::format!("FreeSym({})", glyph),
        s2_guard: String::new(),
        children: Vec::new(),
    };
    (node, alloc::format!("FreeSym({})", glyph))
}
