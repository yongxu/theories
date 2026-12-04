//! Canonical `CGG-IR v1` AST, stratified types, taint lattice, loss tags,
//! and blindness/firewall diagnostics aligned 1:1 with Lean `CognitiveGrammar.Syntax`.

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
}

impl CGGExpr {
    pub fn family(&self) -> Family {
        match self {
            Self::Var(_) | Self::Root { .. } => Family::SubstrateDyn,
            Self::Seq(..)
            | Self::Meet(..)
            | Self::Prod(..)
            | Self::Converse(..)
            | Self::Mutual(..) => Family::ComposeCoupling,
            Self::Guard { .. }
            | Self::Restrict { .. }
            | Self::Not(..)
            | Self::Implies(..) => Family::BoundaryQual,
            Self::DomProj(..)
            | Self::CodProj(..)
            | Self::Bearer(..)
            | Self::RoleApp { .. } => Family::ProjectionRole,
            Self::ClassPack(..)
            | Self::ContPack { .. }
            | Self::ClosedPack { .. }
            | Self::QuotPack { .. } => Family::CoarsePackage,
            Self::Reify(..)
            | Self::Unfold(..)
            | Self::MetaLift { .. }
            | Self::SelfCompleteClaim { .. } => Family::HigherReify,
            Self::Reach(..)
            | Self::BoxModal { .. }
            | Self::DiaModal { .. }
            | Self::Lfp(..)
            | Self::Gfp(..)
            | Self::Redup { .. }
            | Self::Forall { .. }
            | Self::Exists { .. } => Family::IterModalFixed,
            Self::AtCtx { .. }
            | Self::Monitor { .. }
            | Self::OfferNode { .. }
            | Self::EternalCertClaim { .. } => Family::ImmanentFirewall,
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
    pub blindness_obligations: Vec<BlindnessObligation>,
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
            (
                "blindness_obligations",
                Value::Array(self.blindness_obligations.iter().map(|b| b.to_json()).collect()),
            ),
            (
                "errors",
                Value::Array(self.errors.iter().map(|e| e.to_json()).collect()),
            ),
        ])
    }
}
