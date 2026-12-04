//! Canonical `CGG-IR v2` AST, stratified types, taint lattice, loss tags,
//! 7 algebraic fibers (`ValueBase`), 5-stage `ProjectionStage`, 4-tuple `Provenance`,
//! 6 anti-washout `OBL_*` obligations, and dual-firewall diagnostics aligned 1:1 with Lean.

use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use crate::json::Value;

pub const MAX_SURFACE_BYTES: usize = 65_536;
pub const MAX_AST_DEPTH: usize = 128;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SurfaceLang {
    Zh,
    Math,
    Ascii,
}

impl SurfaceLang {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Zh => "zh",
            Self::Math => "math",
            Self::Ascii => "ascii",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "zh" => Some(Self::Zh),
            "math" => Some(Self::Math),
            "ascii" => Some(Self::Ascii),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Stratum {
    S1,
    S2,
    S3,
    U,
}

impl Stratum {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::S1 => "S1",
            Self::S2 => "S2",
            Self::S3 => "S3",
            Self::U => "U",
        }
    }

    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::U, _) | (_, Self::U) => Self::U,
            (Self::S3, _) | (_, Self::S3) => Self::S3,
            (Self::S2, _) | (_, Self::S2) => Self::S2,
            (Self::S1, Self::S1) => Self::S1,
        }
    }

    pub fn to_kernel(self) -> daoli_kernel::Stratum {
        match self {
            Self::S1 => daoli_kernel::Stratum::S1,
            Self::S2 => daoli_kernel::Stratum::S2,
            Self::S3 => daoli_kernel::Stratum::S3,
            Self::U => daoli_kernel::Stratum::U,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Taint {
    pub stratum: Stratum,
    pub offers: BTreeSet<u32>,
    pub eff_vars: BTreeSet<u32>,
}

impl Taint {
    pub fn clean_s1() -> Self {
        Self {
            stratum: Stratum::S1,
            offers: BTreeSet::new(),
            eff_vars: BTreeSet::new(),
        }
    }

    pub fn s2() -> Self {
        Self {
            stratum: Stratum::S2,
            offers: BTreeSet::new(),
            eff_vars: BTreeSet::new(),
        }
    }

    pub fn s3_offer(id: u32) -> Self {
        let mut offers = BTreeSet::new();
        offers.insert(id);
        Self {
            stratum: Stratum::S3,
            offers,
            eff_vars: BTreeSet::new(),
        }
    }

    pub fn reading_u() -> Self {
        Self {
            stratum: Stratum::U,
            offers: BTreeSet::new(),
            eff_vars: BTreeSet::new(),
        }
    }

    pub fn join(&self, other: &Self) -> Self {
        let mut offers = self.offers.clone();
        offers.extend(other.offers.iter().copied());
        let mut eff_vars = self.eff_vars.clone();
        eff_vars.extend(other.eff_vars.iter().copied());
        Self {
            stratum: self.stratum.join(other.stratum),
            offers,
            eff_vars,
        }
    }

    pub fn is_clean_s1(&self) -> bool {
        self.stratum == Stratum::S1 && self.offers.is_empty() && self.eff_vars.is_empty()
    }

    pub fn to_kernel(&self) -> daoli_kernel::TaintEffect {
        daoli_kernel::TaintEffect {
            stratum: self.stratum.to_kernel(),
            offers: self.offers.clone(),
            eff_vars: self.eff_vars.clone(),
        }
    }

    pub fn to_json(&self) -> Value {
        Value::object(&[
            ("stratum", Value::from(self.stratum.as_str())),
            (
                "offers",
                Value::Array(self.offers.iter().map(|&o| Value::number(o as usize)).collect()),
            ),
            (
                "eff_vars",
                Value::Array(self.eff_vars.iter().map(|&v| Value::number(v as usize)).collect()),
            ),
        ])
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LossTag {
    Exact,
    Coarsened,
    FiniteWindow(u32),
}

impl LossTag {
    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Exact, r) => r,
            (l, Self::Exact) => l,
            (Self::Coarsened, Self::Coarsened) => Self::Coarsened,
            (Self::Coarsened, Self::FiniteWindow(h)) => Self::FiniteWindow(h),
            (Self::FiniteWindow(h), Self::Coarsened) => Self::FiniteWindow(h),
            (Self::FiniteWindow(a), Self::FiniteWindow(b)) => Self::FiniteWindow(a.min(b)),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Exact => "exact",
            Self::Coarsened => "coarsened",
            Self::FiniteWindow(_) => "finite_window",
        }
    }

    pub fn to_json(self) -> Value {
        match self {
            Self::Exact => Value::object(&[("kind", Value::from("exact"))]),
            Self::Coarsened => Value::object(&[("kind", Value::from("coarsened"))]),
            Self::FiniteWindow(h) => Value::object(&[
                ("kind", Value::from("finite_window")),
                ("horizon", Value::number(h as usize)),
            ]),
        }
    }
}

/// Nine canonical algebraic fibers instantiating `ValueBase V` across `𝒜₀..𝒜₄` + `CB1–4` + `CFP4–6` + `W_OTHER`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FiberKind {
    BoolAnd,
    NatAdd,
    NatMax,
    Mat2Noncomm,
    ProdMulti,
    CostCb,
    MetricCfp,
    FieldWOther,
    CompWOther,
}

pub const ALL_FIBERS: [FiberKind; 9] = [
    FiberKind::BoolAnd,
    FiberKind::NatAdd,
    FiberKind::NatMax,
    FiberKind::Mat2Noncomm,
    FiberKind::ProdMulti,
    FiberKind::CostCb,
    FiberKind::MetricCfp,
    FiberKind::FieldWOther,
    FiberKind::CompWOther,
];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PhaseFlags {
    pub idempotent: bool,
    pub cancellative: bool,
    pub commutative: bool,
    pub total: bool,
}

impl PhaseFlags {
    pub fn to_json(self) -> Value {
        Value::object(&[
            ("idempotent", Value::Bool(self.idempotent)),
            ("cancellative", Value::Bool(self.cancellative)),
            ("commutative", Value::Bool(self.commutative)),
            ("total", Value::Bool(self.total)),
        ])
    }
}

impl FiberKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::BoolAnd => "bool_and",
            Self::NatAdd => "nat_add",
            Self::NatMax => "nat_max",
            Self::Mat2Noncomm => "mat2_noncomm",
            Self::ProdMulti => "prod_multi",
            Self::CostCb => "cost_cb",
            Self::MetricCfp => "metric_cfp",
            Self::FieldWOther => "field_wother",
            Self::CompWOther => "comp_wother",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "bool_and" => Some(Self::BoolAnd),
            "nat_add" => Some(Self::NatAdd),
            "nat_max" => Some(Self::NatMax),
            "mat2_noncomm" => Some(Self::Mat2Noncomm),
            "prod_multi" => Some(Self::ProdMulti),
            "cost_cb" => Some(Self::CostCb),
            "metric_cfp" => Some(Self::MetricCfp),
            "field_wother" | "域纤维" => Some(Self::FieldWOther),
            "comp_wother" | "算纤维" => Some(Self::CompWOther),
            _ => None,
        }
    }

    pub fn phase_flags(self) -> PhaseFlags {
        match self {
            Self::BoolAnd => PhaseFlags {
                idempotent: true,
                cancellative: false,
                commutative: true,
                total: true,
            },
            Self::NatAdd => PhaseFlags {
                idempotent: false,
                cancellative: true,
                commutative: true,
                total: true,
            },
            Self::NatMax => PhaseFlags {
                idempotent: true,
                cancellative: false,
                commutative: true,
                total: true,
            },
            Self::Mat2Noncomm => PhaseFlags {
                idempotent: false,
                cancellative: false,
                commutative: false,
                total: false,
            },
            Self::ProdMulti => PhaseFlags {
                idempotent: false,
                cancellative: true,
                commutative: true,
                total: false,
            },
            Self::CostCb => PhaseFlags {
                idempotent: false,
                cancellative: false,
                commutative: true,
                total: false,
            },
            Self::MetricCfp => PhaseFlags {
                idempotent: false,
                cancellative: true,
                commutative: true,
                total: true,
            },
            Self::FieldWOther => PhaseFlags {
                idempotent: false,
                cancellative: true,
                commutative: true,
                total: false,
            },
            Self::CompWOther => PhaseFlags {
                idempotent: false,
                cancellative: false,
                commutative: false,
                total: false,
            },
        }
    }

    /// Associative, commutative join semilattice over algebraic fibers (`BoolAnd` = identity).
    pub fn join(self, other: Self) -> Self {
        if self == other {
            return self;
        }
        match (self, other) {
            (Self::BoolAnd, x) | (x, Self::BoolAnd) => x,
            (Self::Mat2Noncomm, _) | (_, Self::Mat2Noncomm) => Self::Mat2Noncomm,
            (Self::CompWOther, _) | (_, Self::CompWOther) => Self::CompWOther,
            (Self::NatAdd, Self::NatMax)
            | (Self::NatMax, Self::NatAdd)
            | (Self::CostCb, Self::NatAdd)
            | (Self::NatAdd, Self::CostCb)
            | (Self::CostCb, Self::NatMax)
            | (Self::NatMax, Self::CostCb) => Self::CostCb,
            _ => Self::ProdMulti,
        }
    }
}

/// Five-stage projection taxonomy from `CGG3` (`CognitiveGrammarAlignment.ProjectionStage`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProjectionStage {
    Stage1Unitary,
    Stage2Subsystem,
    Stage3Decoherence,
    Stage4Conditioning,
    Stage5MacroSummary,
}

impl ProjectionStage {
    pub fn rank(self) -> u8 {
        match self {
            Self::Stage1Unitary => 0,
            Self::Stage2Subsystem => 1,
            Self::Stage3Decoherence => 2,
            Self::Stage4Conditioning => 3,
            Self::Stage5MacroSummary => 4,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Stage1Unitary => "stage1_unitary",
            Self::Stage2Subsystem => "stage2_subsystem",
            Self::Stage3Decoherence => "stage3_decoherence",
            Self::Stage4Conditioning => "stage4_conditioning",
            Self::Stage5MacroSummary => "stage5_macro_summary",
        }
    }

    pub fn join(self, other: Self) -> Self {
        if self.rank() >= other.rank() {
            self
        } else {
            other
        }
    }
}

/// Four-tuple provenance record (`source_dynamics`, `stage`, `reentry_write_access`, `firewall_sort`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Provenance {
    pub source_dynamics: String,
    pub stage: ProjectionStage,
    pub reentry_write_access: bool,
    pub firewall_sort: &'static str,
}

impl Provenance {
    pub fn to_json(&self) -> Value {
        Value::object(&[
            ("source_dynamics", Value::from(self.source_dynamics.as_str())),
            ("stage", Value::from(self.stage.as_str())),
            ("reentry_write_access", Value::Bool(self.reentry_write_access)),
            ("firewall_sort", Value::from(self.firewall_sort)),
        ])
    }
}

/// Canonical `CGG2` 6-obligation anti-washout ledger tags.
pub const ALL_OBLIGATIONS: [&str; 6] = [
    "OBL_QUOTIENT_BLINDNESS",
    "OBL_DIAGONAL_INCOMPLETENESS",
    "OBL_SELF_REFIT_LOCK",
    "OBL_CYCLIC_GAIN_DISSIPATIVITY",
    "OBL_FIREWALL1_NO_ETERNAL",
    "OBL_FIREWALL2_NO_ENTAILS",
];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Family {
    SubstrateDyn,
    ComposeCoupling,
    BoundaryQual,
    ProjectionRole,
    CoarsePackage,
    HigherReify,
    IterModalFixed,
    ImmanentFirewall,
}

impl Family {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::SubstrateDyn => "substrate_dyn",
            Self::ComposeCoupling => "compose_coupling",
            Self::BoundaryQual => "boundary_qual",
            Self::ProjectionRole => "projection_role",
            Self::CoarsePackage => "coarse_package",
            Self::HigherReify => "higher_reify",
            Self::IterModalFixed => "iter_modal_fixed",
            Self::ImmanentFirewall => "immanent_firewall",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoleSlot {
    Agent,
    Patient,
    Subject,
    Means,
    Target,
    Context,
    Rel,
    Scale,
    Domain,
    Result,
    Body,
}

impl RoleSlot {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Agent => "agent",
            Self::Patient => "patient",
            Self::Subject => "subject",
            Self::Means => "means",
            Self::Target => "target",
            Self::Context => "context",
            Self::Rel => "rel",
            Self::Scale => "scale",
            Self::Domain => "domain",
            Self::Result => "result",
            Self::Body => "body",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "agent" => Some(Self::Agent),
            "patient" => Some(Self::Patient),
            "subject" => Some(Self::Subject),
            "means" => Some(Self::Means),
            "target" => Some(Self::Target),
            "context" => Some(Self::Context),
            "rel" => Some(Self::Rel),
            "scale" => Some(Self::Scale),
            "domain" => Some(Self::Domain),
            "result" => Some(Self::Result),
            "body" => Some(Self::Body),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RedupMode {
    GfpRenewal,
    TraceInd,
    ScaleTower,
    EachCount,
    Tentative,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SenseTag {
    ZhiMozi,
    ZhiZuoZhuan,
    RuoSimile,
    RuoCond,
    ZheEquational,
    ZheAgent,
    NengAgent,
    NengRel,
}

impl SenseTag {
    pub fn as_zh(self) -> &'static str {
        match self {
            Self::ZhiMozi => "止@Mozi",
            Self::ZhiZuoZhuan => "止@ZuoZhuan",
            Self::RuoSimile => "若@Simile",
            Self::RuoCond => "若@Cond",
            Self::ZheEquational => "者@Equational",
            Self::ZheAgent => "者@Agent",
            Self::NengAgent => "能@Agent",
            Self::NengRel => "能@Rel",
        }
    }

    pub fn as_math(self) -> &'static str {
        match self {
            Self::ZhiMozi => "Zhi@Mozi",
            Self::ZhiZuoZhuan => "Zhi@ZuoZhuan",
            Self::RuoSimile => "Ruo@Simile",
            Self::RuoCond => "Ruo@Cond",
            Self::ZheEquational => "Zhe@Equational",
            Self::ZheAgent => "Zhe@Agent",
            Self::NengAgent => "Neng@Agent",
            Self::NengRel => "Neng@Rel",
        }
    }

    pub fn as_ascii(self) -> &'static str {
        match self {
            Self::ZhiMozi => "zhi@mozi",
            Self::ZhiZuoZhuan => "zhi@zuozhuan",
            Self::RuoSimile => "ruo@simile",
            Self::RuoCond => "ruo@cond",
            Self::ZheEquational => "zhe@equational",
            Self::ZheAgent => "zhe@agent",
            Self::NengAgent => "neng@agent",
            Self::NengRel => "neng@rel",
        }
    }

    pub fn from_glyph_sense(glyph: &str, sense: &str) -> Option<Self> {
        match (glyph, sense) {
            ("止" | "Zhi" | "zhi", "Mozi" | "mozi") => Some(Self::ZhiMozi),
            ("止" | "Zhi" | "zhi", "ZuoZhuan" | "zuozhuan") => Some(Self::ZhiZuoZhuan),
            ("若" | "Ruo" | "ruo", "Simile" | "simile") => Some(Self::RuoSimile),
            ("若" | "Ruo" | "ruo", "Cond" | "cond") => Some(Self::RuoCond),
            ("者" | "Zhe" | "zhe", "Equational" | "equational") => Some(Self::ZheEquational),
            ("者" | "Zhe" | "zhe", "Agent" | "agent") => Some(Self::ZheAgent),
            ("能" | "Neng" | "neng", "Agent" | "agent") => Some(Self::NengAgent),
            ("能" | "Neng" | "neng", "Rel" | "rel") => Some(Self::NengRel),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AttitudeMode {
    Putative,
    Causative,
}

impl RedupMode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::GfpRenewal => "gfp_renewal",
            Self::TraceInd => "trace_ind",
            Self::ScaleTower => "scale_tower",
            Self::EachCount => "each_count",
            Self::Tentative => "tentative",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "gfp_renewal" | "gfp" | "生生" => Some(Self::GfpRenewal),
            "trace_ind" | "step" | "步步" => Some(Self::TraceInd),
            "scale_tower" | "layer" | "层层" => Some(Self::ScaleTower),
            "each_count" | "each" | "人人" | "次次" => Some(Self::EachCount),
            "tentative" | "try" | "试试" | "探探" => Some(Self::Tentative),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CGGType {
    Carrier(String),
    Prop,
    Dyn { dom: alloc::boxed::Box<CGGType>, cod: alloc::boxed::Box<CGGType> },
    Rel { src: alloc::boxed::Box<CGGType>, dst: alloc::boxed::Box<CGGType> },
    Sub { base: alloc::boxed::Box<CGGType>, pred: String },
    Quot { micro: alloc::boxed::Box<CGGType>, macro_ty: alloc::boxed::Box<CGGType>, proj: String },
    Reified(alloc::boxed::Box<CGGType>),
    Tower { level: u32, base: alloc::boxed::Box<CGGType> },
    Contexted { inner: alloc::boxed::Box<CGGType>, ctx: String },
    Offer(u32),
}

impl CGGType {
    pub fn order_level(&self) -> u32 {
        let mut stack: Vec<(&CGGType, u32)> = alloc::vec![(self, 0)];
        let mut max_lvl = 0u32;
        while let Some((node, acc)) = stack.pop() {
            match node {
                Self::Carrier(_) | Self::Prop | Self::Offer(_) => {
                    max_lvl = max_lvl.max(acc);
                }
                Self::Dyn { dom, cod } | Self::Rel { src: dom, dst: cod } => {
                    stack.push((dom, acc + 1));
                    stack.push((cod, acc + 1));
                }
                Self::Sub { base, .. } | Self::Contexted { inner: base, .. } => {
                    stack.push((base, acc));
                }
                Self::Quot { micro, macro_ty, .. } => {
                    stack.push((micro, acc + 1));
                    stack.push((macro_ty, acc + 1));
                }
                Self::Reified(inner) => {
                    stack.push((inner, acc + 1));
                }
                Self::Tower { level, base } => {
                    stack.push((base, acc + *level));
                }
            }
        }
        max_lvl
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CGGExpr {
    Var(String),
    Root { name: String, taint: Taint },
    Seq(alloc::boxed::Box<CGGExpr>, alloc::boxed::Box<CGGExpr>),
    Meet(alloc::boxed::Box<CGGExpr>, alloc::boxed::Box<CGGExpr>),
    Prod(alloc::boxed::Box<CGGExpr>, alloc::boxed::Box<CGGExpr>),
    Converse(alloc::boxed::Box<CGGExpr>),
    Mutual(alloc::boxed::Box<CGGExpr>),
    Guard { pred: alloc::boxed::Box<CGGExpr>, base: alloc::boxed::Box<CGGExpr> },
    Restrict { domain: alloc::boxed::Box<CGGExpr>, body: alloc::boxed::Box<CGGExpr> },
    DomProj(alloc::boxed::Box<CGGExpr>),
    CodProj(alloc::boxed::Box<CGGExpr>),
    Bearer(alloc::boxed::Box<CGGExpr>),
    RoleApp { role: RoleSlot, fn_expr: alloc::boxed::Box<CGGExpr>, arg: alloc::boxed::Box<CGGExpr> },
    ClassPack(alloc::boxed::Box<CGGExpr>),
    ContPack { rel: alloc::boxed::Box<CGGExpr>, class: alloc::boxed::Box<CGGExpr> },
    ClosedPack { rel: alloc::boxed::Box<CGGExpr>, pred: alloc::boxed::Box<CGGExpr> },
    QuotPack { proj: String, inner: alloc::boxed::Box<CGGExpr> },
    Reify(alloc::boxed::Box<CGGExpr>),
    Unfold(alloc::boxed::Box<CGGExpr>),
    MetaLift { transform: alloc::boxed::Box<CGGExpr>, body: alloc::boxed::Box<CGGExpr> },
    Reach(alloc::boxed::Box<CGGExpr>),
    BoxModal { rel: alloc::boxed::Box<CGGExpr>, pred: alloc::boxed::Box<CGGExpr> },
    DiaModal { rel: alloc::boxed::Box<CGGExpr>, pred: alloc::boxed::Box<CGGExpr> },
    Lfp(alloc::boxed::Box<CGGExpr>),
    Gfp(alloc::boxed::Box<CGGExpr>),
    Redup { mode: RedupMode, inner: alloc::boxed::Box<CGGExpr> },
    AtCtx { ctx: String, inner: alloc::boxed::Box<CGGExpr> },
    Monitor { mon: String, horizon: u32, inner: alloc::boxed::Box<CGGExpr> },
    OfferNode { id: u32, label: String, has_body: bool, has_lean_anchors: bool },
    Forall { var: String, dom: alloc::boxed::Box<CGGExpr>, body: alloc::boxed::Box<CGGExpr> },
    Exists { var: String, dom: alloc::boxed::Box<CGGExpr>, body: alloc::boxed::Box<CGGExpr> },
    Implies(alloc::boxed::Box<CGGExpr>, alloc::boxed::Box<CGGExpr>),
    Not(alloc::boxed::Box<CGGExpr>),
    SelfCompleteClaim { target: String },
    EternalCertClaim { mon: String, horizon: u32 },
    // CGG2 Spec v1.1 (U1..U8) & CGG3 Provenance/Fiber extensions:
    ClockGate {
        obs: alloc::boxed::Box<CGGExpr>,
        switch: alloc::boxed::Box<CGGExpr>,
        fail: alloc::boxed::Box<CGGExpr>,
    },
    InfOften(alloc::boxed::Box<CGGExpr>),
    CatalyticStride { stride: u32, inner: alloc::boxed::Box<CGGExpr> },
    FreshRead { ctx: String, inner: alloc::boxed::Box<CGGExpr> },
    StaleRead { ctx: String, inner: alloc::boxed::Box<CGGExpr> },
    WitnessTag { tag: String, inner: alloc::boxed::Box<CGGExpr> },
    TelescopePack {
        var: String,
        dom: alloc::boxed::Box<CGGExpr>,
        body: alloc::boxed::Box<CGGExpr>,
    },
    MetaBundle {
        label: String,
        left: alloc::boxed::Box<CGGExpr>,
        right: alloc::boxed::Box<CGGExpr>,
    },
    LiveHandle {
        ctx: String,
        write_access: bool,
        inner: alloc::boxed::Box<CGGExpr>,
    },
    FrozenSymbol {
        label: String,
        write_access: bool,
        inner: alloc::boxed::Box<CGGExpr>,
    },
    FiberCast {
        fiber: FiberKind,
        inner: alloc::boxed::Box<CGGExpr>,
    },
    // CGG v3.1 Classical Chinese Pluralism (F5):
    SenseApp {
        sense: SenseTag,
        args: Vec<CGGExpr>,
    },
    RolePred {
        role: alloc::boxed::Box<CGGExpr>,
    },
    ValenceAct {
        mode: AttitudeMode,
        verb: alloc::boxed::Box<CGGExpr>,
        target: alloc::boxed::Box<CGGExpr>,
    },
    DistCross {
        subjects: Vec<CGGExpr>,
        predicates: Vec<CGGExpr>,
    },
}

impl CGGExpr {
    pub fn family(&self) -> Family {
        match self {
            Self::Var(_) | Self::Root { .. } => Family::SubstrateDyn,
            Self::Seq(..)
            | Self::Meet(..)
            | Self::Prod(..)
            | Self::Converse(..)
            | Self::Mutual(..)
            | Self::MetaBundle { .. }
            | Self::DistCross { .. } => Family::ComposeCoupling,
            Self::Guard { .. }
            | Self::Restrict { .. }
            | Self::Not(..)
            | Self::Implies(..)
            | Self::FiberCast { .. } => Family::BoundaryQual,
            Self::DomProj(..)
            | Self::CodProj(..)
            | Self::Bearer(..)
            | Self::RoleApp { .. }
            | Self::RolePred { .. }
            | Self::ValenceAct { .. } => Family::ProjectionRole,
            Self::SenseApp { sense, .. } => match sense {
                SenseTag::ZhiMozi => Family::IterModalFixed,
                SenseTag::ZhiZuoZhuan => Family::ImmanentFirewall,
                SenseTag::RuoSimile | SenseTag::RuoCond => Family::BoundaryQual,
                SenseTag::ZheEquational
                | SenseTag::ZheAgent
                | SenseTag::NengAgent
                | SenseTag::NengRel => Family::ProjectionRole,
            },
            Self::ClassPack(..)
            | Self::ContPack { .. }
            | Self::ClosedPack { .. }
            | Self::QuotPack { .. }
            | Self::FrozenSymbol { .. } => Family::CoarsePackage,
            Self::Reify(..)
            | Self::Unfold(..)
            | Self::MetaLift { .. }
            | Self::SelfCompleteClaim { .. }
            | Self::WitnessTag { .. }
            | Self::TelescopePack { .. } => Family::HigherReify,
            Self::Reach(..)
            | Self::BoxModal { .. }
            | Self::DiaModal { .. }
            | Self::Lfp(..)
            | Self::Gfp(..)
            | Self::Redup { .. }
            | Self::Forall { .. }
            | Self::Exists { .. }
            | Self::ClockGate { .. }
            | Self::InfOften(..)
            | Self::CatalyticStride { .. } => Family::IterModalFixed,
            Self::AtCtx { .. }
            | Self::Monitor { .. }
            | Self::OfferNode { .. }
            | Self::EternalCertClaim { .. }
            | Self::FreshRead { .. }
            | Self::StaleRead { .. }
            | Self::LiveHandle { .. } => Family::ImmanentFirewall,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlindnessObligation {
    pub kind: String,
    pub proj_or_class: String,
    pub order_level: u32,
}

impl BlindnessObligation {
    pub fn to_json(&self) -> Value {
        Value::object(&[
            ("kind", Value::from(self.kind.as_str())),
            ("proj", Value::from(self.proj_or_class.as_str())),
            ("order_level", Value::number(self.order_level as usize)),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Diagnostic {
    pub code: &'static str,
    pub message: String,
}

impl Diagnostic {
    pub fn err(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    pub fn to_json(&self) -> Value {
        Value::object(&[
            ("code", Value::from(self.code)),
            ("message", Value::from(self.message.as_str())),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckReport {
    pub ok: bool,
    pub family: Family,
    pub order_level: u32,
    pub taint: Taint,
    pub loss: LossTag,
    pub fiber: FiberKind,
    pub phase_flags: PhaseFlags,
    pub stage: ProjectionStage,
    pub provenance: Provenance,
    pub obligations: Vec<String>,
    pub blindness_obligations: Vec<BlindnessObligation>,
    pub fw2_meta_denial: bool,
    pub errors: Vec<Diagnostic>,
}

impl CheckReport {
    pub fn to_json(&self) -> Value {
        Value::object(&[
            ("ok", Value::Bool(self.ok)),
            ("family", Value::from(self.family.as_str())),
            ("order_level", Value::number(self.order_level as usize)),
            ("taint", self.taint.to_json()),
            ("loss", self.loss.to_json()),
            ("fiber", Value::from(self.fiber.as_str())),
            ("phase_flags", self.phase_flags.to_json()),
            ("stage", Value::from(self.stage.as_str())),
            ("provenance", self.provenance.to_json()),
            (
                "obligations",
                Value::Array(self.obligations.iter().map(|o| Value::from(o.as_str())).collect()),
            ),
            (
                "blindness_obligations",
                Value::Array(self.blindness_obligations.iter().map(|b| b.to_json()).collect()),
            ),
            ("fw2_meta_denial", Value::Bool(self.fw2_meta_denial)),
            (
                "errors",
                Value::Array(self.errors.iter().map(|e| e.to_json()).collect()),
            ),
        ])
    }
}
