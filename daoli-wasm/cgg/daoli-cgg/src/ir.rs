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

    /// Partial order on `{S1, S2, S3}` with `U` strictly isolated (`S1 <= S2 <= S3`, `U <= U`).
    pub fn le_isolated(self, other: Self) -> bool {
        match (self, other) {
            (Self::U, Self::U) => true,
            (Self::U, _) | (_, Self::U) => false,
            (Self::S1, _) => true,
            (Self::S2, Self::S2 | Self::S3) => true,
            (Self::S3, Self::S3) => true,
            _ => false,
        }
    }

    /// Join on `{S1, S2, S3}` with `U` strictly isolated: mixing `U` with non-`U` returns `None`.
    pub fn join_isolated(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::U, Self::U) => Some(Self::U),
            (Self::U, _) | (_, Self::U) => None,
            (Self::S3, _) | (_, Self::S3) => Some(Self::S3),
            (Self::S2, _) | (_, Self::S2) => Some(Self::S2),
            (Self::S1, Self::S1) => Some(Self::S1),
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

    pub fn from_kernel(k: daoli_kernel::Stratum) -> Self {
        match k {
            daoli_kernel::Stratum::S1 => Self::S1,
            daoli_kernel::Stratum::S2 => Self::S2,
            daoli_kernel::Stratum::S3 => Self::S3,
            daoli_kernel::Stratum::U => Self::U,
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

    /// Reject `[U]` entering any logical `[S1]/[S2]/[S3]` position (`E-READ-IMPORT`).
    pub fn forbid_reading_u(&self) -> Result<(), Diagnostic> {
        if self.stratum == Stratum::U {
            Err(Diagnostic::err(
                "E-CGG-FW2-TAINT",
                "forbid_reading_u: Stratum::U reading cannot enter logical position (E-READ-IMPORT)",
            ))
        } else {
            Ok(())
        }
    }

    /// Validate `S1` clean-offer and `[U]` isolation invariants.
    pub fn validate(&self) -> Result<(), Diagnostic> {
        if self.stratum == Stratum::U {
            if !self.offers.is_empty() || !self.eff_vars.is_empty() {
                return Err(Diagnostic::err(
                    "E-CGG-FW2-TAINT",
                    "Stratum::U cannot carry offers or eff_vars",
                ));
            }
            return Ok(());
        }
        if self.stratum == Stratum::S1 && !self.offers.is_empty() {
            return Err(Diagnostic::err(
                "E-CGG-FW2-TAINT",
                "Clean [S1] taint cannot carry [S3] offers",
            ));
        }
        Ok(())
    }

    /// Lattice join enforcing strict `[U]` isolation (`S1 <= S2 <= S3`, `U` isolated).
    pub fn join_checked(&self, other: &Self) -> Result<Self, Diagnostic> {
        let Some(stratum) = self.stratum.join_isolated(other.stratum) else {
            return Err(Diagnostic::err(
                "E-CGG-FW2-TAINT",
                "Cannot mix isolated Stratum::U with S1/S2/S3 (E-READ-IMPORT)",
            ));
        };
        let mut offers = self.offers.clone();
        offers.extend(other.offers.iter().copied());
        let mut eff_vars = self.eff_vars.clone();
        eff_vars.extend(other.eff_vars.iter().copied());
        let stratum = if stratum == Stratum::S1 && !offers.is_empty() {
            Stratum::S2
        } else {
            stratum
        };
        Ok(Self {
            stratum,
            offers,
            eff_vars,
        })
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

/// V₄ Klein-four temporal atoms `(YinBit, GuoBit) ∈ Bool²`:
/// `Dao=(0,0)`, `Ji=(1,0)`, `Jin=(1,1)`, `Wei=(0,1)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TimeAtom {
    Dao,
    Ji,
    Jin,
    Wei,
}

impl TimeAtom {
    pub fn bit(self) -> u8 {
        match self {
            Self::Dao => 1,
            Self::Ji => 2,
            Self::Jin => 4,
            Self::Wei => 8,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Dao => "dao",
            Self::Ji => "ji",
            Self::Jin => "jin",
            Self::Wei => "wei",
        }
    }

    pub fn as_math(self) -> &'static str {
        match self {
            Self::Dao => "Dao",
            Self::Ji => "Ji",
            Self::Jin => "Jin",
            Self::Wei => "Wei",
        }
    }

    pub fn as_zh(self) -> &'static str {
        match self {
            Self::Dao => "道",
            Self::Ji => "已",
            Self::Jin => "今",
            Self::Wei => "未",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "dao" | "Dao" | "道" => Some(Self::Dao),
            "ji" | "Ji" | "已" => Some(Self::Ji),
            "jin" | "Jin" | "今" => Some(Self::Jin),
            "wei" | "Wei" | "未" => Some(Self::Wei),
            _ => None,
        }
    }
}

/// Monotone join-semilattice over subsets of `{Dao, Ji, Jin, Wei}`, paired with
/// V₄ difference-subgroup annihilator diagnostics (`SignedFirewall.lean`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TimeSupport(pub u8);

impl TimeSupport {
    pub const fn empty() -> Self {
        Self(0)
    }

    pub fn singleton(atom: TimeAtom) -> Self {
        Self(atom.bit())
    }

    pub const fn join(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn contains(self, atom: TimeAtom) -> bool {
        let bit = match atom {
            TimeAtom::Dao => 1,
            TimeAtom::Ji => 2,
            TimeAtom::Jin => 4,
            TimeAtom::Wei => 8,
        };
        (self.0 & bit) != 0
    }

    pub const fn has_dao(self) -> bool {
        (self.0 & 1) != 0
    }

    pub const fn has_ji(self) -> bool {
        (self.0 & 2) != 0
    }

    pub const fn has_jin(self) -> bool {
        (self.0 & 4) != 0
    }

    pub const fn has_wei(self) -> bool {
        (self.0 & 8) != 0
    }

    pub const fn has_empirical_past_or_present(self) -> bool {
        (self.has_ji() || self.has_jin()) && !self.has_dao()
    }

    pub const fn is_pure_dao_target(self) -> bool {
        self.has_dao() && !self.has_ji()
    }

    pub const fn fw1_past_to_eternal_mix(self) -> bool {
        self.has_dao() && (self.has_ji() || self.has_jin())
    }

    pub const fn split_required(self) -> bool {
        self.0.count_ones() >= 2
    }

    pub fn atoms(self) -> Vec<&'static str> {
        let mut out = Vec::new();
        for atom in [TimeAtom::Dao, TimeAtom::Ji, TimeAtom::Jin, TimeAtom::Wei] {
            if self.contains(atom) {
                out.push(atom.as_str());
            }
        }
        out
    }

    pub const fn diff_subgroup_str(self) -> &'static str {
        if self.0.count_ones() <= 1 {
            "trivial"
        } else if self.0 == 0b0011 || self.0 == 0b1100 {
            "dao_ji"
        } else if self.0 == 0b1001 || self.0 == 0b0110 {
            "dao_wei"
        } else if self.0 == 0b0101 || self.0 == 0b1010 {
            "dao_jin"
        } else {
            "full_v4"
        }
    }

    pub const fn status_str(self) -> &'static str {
        if self.0 == 0 {
            "unmarked"
        } else if self.0.count_ones() == 1 {
            "pure"
        } else {
            match self.0 {
                0b0011 | 0b1100 => "mixed_past_collapsed",
                0b1001 | 0b0110 => "mixed_future_collapsed",
                0b0101 | 0b1010 => "mixed_parity_only",
                _ => "mixed_full_v4_collapse",
            }
        }
    }

    pub const fn preserved_bits(self) -> u8 {
        match self.diff_subgroup_str().as_bytes()[0] {
            b't' => 2,
            b'f' => 0,
            _ => 1,
        }
    }

    pub fn derivable_queries(self) -> Vec<&'static str> {
        match self.diff_subgroup_str() {
            "trivial" => alloc::vec!["yin_past", "guo_future", "parity_yin_xor_guo"],
            "dao_ji" => alloc::vec!["guo_future"],
            "dao_wei" => alloc::vec!["yin_past"],
            "dao_jin" => alloc::vec!["parity_yin_xor_guo"],
            _ => alloc::vec![],
        }
    }

    pub fn lost_queries(self) -> Vec<&'static str> {
        match self.diff_subgroup_str() {
            "trivial" => alloc::vec![],
            "dao_ji" => alloc::vec!["yin_past", "parity_yin_xor_guo"],
            "dao_wei" => alloc::vec!["guo_future", "parity_yin_xor_guo"],
            "dao_jin" => alloc::vec!["yin_past", "guo_future"],
            _ => alloc::vec!["yin_past", "guo_future", "parity_yin_xor_guo"],
        }
    }

    pub fn to_json(self) -> Value {
        Value::object(&[
            (
                "atoms",
                Value::Array(self.atoms().into_iter().map(Value::from).collect()),
            ),
            ("diff_subgroup", Value::from(self.diff_subgroup_str())),
            ("status", Value::from(self.status_str())),
            ("preserved_bits", Value::number(self.preserved_bits() as usize)),
            (
                "derivable_queries",
                Value::Array(self.derivable_queries().into_iter().map(Value::from).collect()),
            ),
            (
                "lost_queries",
                Value::Array(self.lost_queries().into_iter().map(Value::from).collect()),
            ),
            (
                "fw1_past_to_eternal_mix",
                Value::Bool(self.fw1_past_to_eternal_mix()),
            ),
            ("split_required", Value::Bool(self.split_required())),
        ])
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

    /// Embed frozen 8-variant `daoli_kernel::RoleSlot` bijectively into 11-variant `RoleSlot`.
    pub fn from_kernel(k: daoli_kernel::RoleSlot) -> Self {
        match k {
            daoli_kernel::RoleSlot::Any => Self::Body,
            daoli_kernel::RoleSlot::Premise => Self::Context,
            daoli_kernel::RoleSlot::Witness => Self::Agent,
            daoli_kernel::RoleSlot::Domain => Self::Domain,
            daoli_kernel::RoleSlot::Value => Self::Patient,
            daoli_kernel::RoleSlot::Proof => Self::Means,
            daoli_kernel::RoleSlot::Motive => Self::Target,
            daoli_kernel::RoleSlot::Elim => Self::Result,
        }
    }

    /// Project 11-variant `RoleSlot` onto frozen 8-variant `daoli_kernel::RoleSlot`
    /// (`subject, scale -> Domain`; `rel -> Premise`).
    pub fn to_kernel(self) -> daoli_kernel::RoleSlot {
        match self {
            Self::Body => daoli_kernel::RoleSlot::Any,
            Self::Context => daoli_kernel::RoleSlot::Premise,
            Self::Agent => daoli_kernel::RoleSlot::Witness,
            Self::Domain => daoli_kernel::RoleSlot::Domain,
            Self::Patient => daoli_kernel::RoleSlot::Value,
            Self::Means => daoli_kernel::RoleSlot::Proof,
            Self::Target => daoli_kernel::RoleSlot::Motive,
            Self::Result => daoli_kernel::RoleSlot::Elim,
            Self::Subject => daoli_kernel::RoleSlot::Domain,
            Self::Rel => daoli_kernel::RoleSlot::Premise,
            Self::Scale => daoli_kernel::RoleSlot::Domain,
        }
    }

    /// Subrole disambiguation tag preserving `{subject, rel, scale}` across kernel retraction.
    pub fn sub_tag(self) -> RoleSubTag {
        match self {
            Self::Subject => RoleSubTag::SubjectSub,
            Self::Rel => RoleSubTag::RelSub,
            Self::Scale => RoleSubTag::ScaleSub,
            _ => RoleSubTag::Primary,
        }
    }

    /// Lossless restoration from `(daoli_kernel::RoleSlot, RoleSubTag)` back to all 11 `RoleSlot`s.
    pub fn restore_from_kernel(k: daoli_kernel::RoleSlot, tag: RoleSubTag) -> Self {
        match (k, tag) {
            (daoli_kernel::RoleSlot::Domain, RoleSubTag::SubjectSub) => Self::Subject,
            (daoli_kernel::RoleSlot::Domain, RoleSubTag::ScaleSub) => Self::Scale,
            (daoli_kernel::RoleSlot::Premise, RoleSubTag::RelSub) => Self::Rel,
            _ => Self::from_kernel(k),
        }
    }
}

/// Subrole tag preserving all 11 `RoleSlot`s across the 8-variant `daoli-kernel` retraction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoleSubTag {
    Primary,
    SubjectSub,
    RelSub,
    ScaleSub,
}

impl RoleSubTag {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Primary => "primary",
            Self::SubjectSub => "subjectSub",
            Self::RelSub => "relSub",
            Self::ScaleSub => "scaleSub",
        }
    }
}

/// Fine 23-variant surface `RoleSlot` matching `daoli/zh_grammar.py` & `DaoliGrammar.Syntax.ZhRoleSlot`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ZhRoleSlot {
    Subject,
    Agent,
    Patient,
    Means,
    Target,
    Live,
    Summary,
    Ctx,
    Rel,
    StepRel,
    Src,
    Dst,
    Scale,
    Left,
    Right,
    Head,
    Mod,
    Pred,
    Domain,
    Body,
    Arg,
    Result,
    Value,
}

impl ZhRoleSlot {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Subject => "subject",
            Self::Agent => "agent",
            Self::Patient => "patient",
            Self::Means => "means",
            Self::Target => "target",
            Self::Live => "live",
            Self::Summary => "summary",
            Self::Ctx => "ctx",
            Self::Rel => "rel",
            Self::StepRel => "step_rel",
            Self::Src => "src",
            Self::Dst => "dst",
            Self::Scale => "scale",
            Self::Left => "left",
            Self::Right => "right",
            Self::Head => "head",
            Self::Mod => "mod",
            Self::Pred => "pred",
            Self::Domain => "domain",
            Self::Body => "body",
            Self::Arg => "arg",
            Self::Result => "result",
            Self::Value => "value",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "subject" => Some(Self::Subject),
            "agent" => Some(Self::Agent),
            "patient" => Some(Self::Patient),
            "means" => Some(Self::Means),
            "target" => Some(Self::Target),
            "live" => Some(Self::Live),
            "summary" => Some(Self::Summary),
            "ctx" => Some(Self::Ctx),
            "rel" => Some(Self::Rel),
            "step_rel" => Some(Self::StepRel),
            "src" => Some(Self::Src),
            "dst" => Some(Self::Dst),
            "scale" => Some(Self::Scale),
            "left" => Some(Self::Left),
            "right" => Some(Self::Right),
            "head" => Some(Self::Head),
            "mod" => Some(Self::Mod),
            "pred" => Some(Self::Pred),
            "domain" => Some(Self::Domain),
            "body" => Some(Self::Body),
            "arg" => Some(Self::Arg),
            "result" => Some(Self::Result),
            "value" => Some(Self::Value),
            _ => None,
        }
    }

    /// Project 23-variant `zh_grammar` role onto 11-variant `CGG` `RoleSlot`.
    pub fn project_to_cgg11(self) -> RoleSlot {
        match self {
            Self::Subject | Self::Head => RoleSlot::Subject,
            Self::Agent | Self::Src | Self::Left => RoleSlot::Agent,
            Self::Patient | Self::Dst | Self::Right | Self::Arg | Self::Value => RoleSlot::Patient,
            Self::Means => RoleSlot::Means,
            Self::Target => RoleSlot::Target,
            Self::Live | Self::Ctx | Self::Mod => RoleSlot::Context,
            Self::Rel | Self::StepRel => RoleSlot::Rel,
            Self::Scale => RoleSlot::Scale,
            Self::Domain => RoleSlot::Domain,
            Self::Summary | Self::Result => RoleSlot::Result,
            Self::Pred | Self::Body => RoleSlot::Body,
        }
    }

    /// Retract directly from 23-variant surface role to frozen 8-variant `daoli_kernel::RoleSlot`.
    pub fn to_kernel(self) -> daoli_kernel::RoleSlot {
        self.project_to_cgg11().to_kernel()
    }
}

/// Converged Wall 3 orthogonal compositional algebra (`K_1..K_5` + separated `K_6a/b/c`, replacing `C1-C8`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Wall3Generator {
    Leaf,
    K1,
    K2,
    K3,
    K4,
    K5,
    K6a,
    K6b,
    K6c,
}

impl Wall3Generator {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Leaf => "leaf",
            Self::K1 => "K_1",
            Self::K2 => "K_2",
            Self::K3 => "K_3",
            Self::K4 => "K_4",
            Self::K5 => "K_5",
            Self::K6a => "K_6a",
            Self::K6b => "K_6b",
            Self::K6c => "K_6c",
        }
    }
}

/// Canonical `ConstId 1..23` symbol table matching M3A `DaoliGrammar.Syntax.CombinatorSymbol`
/// and M2 `wall3_glyph_algebra.json#ucic_combinator_symbol_table`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CombinatorSymbol {
    CoreRoot = 1,
    K1Pi = 2,
    K1Lam = 3,
    K1App = 4,
    K1Let = 5,
    K2SigmaRefine = 6,
    K2Restrict = 7,
    K2ProjDom = 8,
    K2ProjCod = 9,
    K3Prod = 10,
    K3Meet = 11,
    K3Swap = 12,
    K4ContextEq = 13,
    K4ExactSummary = 14,
    K4FiberPin = 15,
    K4OpSeq = 16,
    K5Lfp = 17,
    K5Gfp = 18,
    K5Box = 19,
    K5Reach = 20,
    K6aMonitorFW1 = 21,
    K6bOfferFW2 = 22,
    K6cQuoteWall4 = 23,
}

pub const ALL_COMBINATOR_SYMBOLS: [CombinatorSymbol; 23] = [
    CombinatorSymbol::CoreRoot,
    CombinatorSymbol::K1Pi,
    CombinatorSymbol::K1Lam,
    CombinatorSymbol::K1App,
    CombinatorSymbol::K1Let,
    CombinatorSymbol::K2SigmaRefine,
    CombinatorSymbol::K2Restrict,
    CombinatorSymbol::K2ProjDom,
    CombinatorSymbol::K2ProjCod,
    CombinatorSymbol::K3Prod,
    CombinatorSymbol::K3Meet,
    CombinatorSymbol::K3Swap,
    CombinatorSymbol::K4ContextEq,
    CombinatorSymbol::K4ExactSummary,
    CombinatorSymbol::K4FiberPin,
    CombinatorSymbol::K4OpSeq,
    CombinatorSymbol::K5Lfp,
    CombinatorSymbol::K5Gfp,
    CombinatorSymbol::K5Box,
    CombinatorSymbol::K5Reach,
    CombinatorSymbol::K6aMonitorFW1,
    CombinatorSymbol::K6bOfferFW2,
    CombinatorSymbol::K6cQuoteWall4,
];

impl CombinatorSymbol {
    pub fn const_id(self) -> u32 {
        self as u32
    }

    pub fn of_const_id(id: u32) -> Option<Self> {
        match id {
            1 => Some(Self::CoreRoot),
            2 => Some(Self::K1Pi),
            3 => Some(Self::K1Lam),
            4 => Some(Self::K1App),
            5 => Some(Self::K1Let),
            6 => Some(Self::K2SigmaRefine),
            7 => Some(Self::K2Restrict),
            8 => Some(Self::K2ProjDom),
            9 => Some(Self::K2ProjCod),
            10 => Some(Self::K3Prod),
            11 => Some(Self::K3Meet),
            12 => Some(Self::K3Swap),
            13 => Some(Self::K4ContextEq),
            14 => Some(Self::K4ExactSummary),
            15 => Some(Self::K4FiberPin),
            16 => Some(Self::K4OpSeq),
            17 => Some(Self::K5Lfp),
            18 => Some(Self::K5Gfp),
            19 => Some(Self::K5Box),
            20 => Some(Self::K5Reach),
            21 => Some(Self::K6aMonitorFW1),
            22 => Some(Self::K6bOfferFW2),
            23 => Some(Self::K6cQuoteWall4),
            _ => None,
        }
    }

    pub fn algebra_group(self) -> Wall3Generator {
        match self {
            Self::CoreRoot => Wall3Generator::Leaf,
            Self::K1Pi | Self::K1Lam | Self::K1App | Self::K1Let => Wall3Generator::K1,
            Self::K2SigmaRefine | Self::K2Restrict | Self::K2ProjDom | Self::K2ProjCod => {
                Wall3Generator::K2
            }
            Self::K3Prod | Self::K3Meet | Self::K3Swap => Wall3Generator::K3,
            Self::K4ContextEq | Self::K4ExactSummary | Self::K4FiberPin | Self::K4OpSeq => {
                Wall3Generator::K4
            }
            Self::K5Lfp | Self::K5Gfp | Self::K5Box | Self::K5Reach => Wall3Generator::K5,
            Self::K6aMonitorFW1 => Wall3Generator::K6a,
            Self::K6bOfferFW2 => Wall3Generator::K6b,
            Self::K6cQuoteWall4 => Wall3Generator::K6c,
        }
    }

    pub fn symbol_name(self) -> &'static str {
        match self {
            Self::CoreRoot => "Core.Root",
            Self::K1Pi => "K1.Pi",
            Self::K1Lam => "K1.Lam",
            Self::K1App => "K1.App",
            Self::K1Let => "K1.Let",
            Self::K2SigmaRefine => "K2.SigmaRefine",
            Self::K2Restrict => "K2.Restrict",
            Self::K2ProjDom => "K2.ProjDom",
            Self::K2ProjCod => "K2.ProjCod",
            Self::K3Prod => "K3.Prod",
            Self::K3Meet => "K3.Meet",
            Self::K3Swap => "K3.Swap",
            Self::K4ContextEq => "K4.ContextEq",
            Self::K4ExactSummary => "K4.ExactSummary",
            Self::K4FiberPin => "K4.FiberPin",
            Self::K4OpSeq => "K4.OpSeq",
            Self::K5Lfp => "K5.Lfp",
            Self::K5Gfp => "K5.Gfp",
            Self::K5Box => "K5.Box",
            Self::K5Reach => "K5.Reach",
            Self::K6aMonitorFW1 => "K6a.MonitorFW1",
            Self::K6bOfferFW2 => "K6b.OfferFW2",
            Self::K6cQuoteWall4 => "K6c.QuoteWall4",
        }
    }

    pub fn kernel_decl_name(self) -> &'static str {
        match self {
            Self::CoreRoot => "Core_Root",
            Self::K1Pi => "K1_Pi",
            Self::K1Lam => "K1_Lam",
            Self::K1App => "K1_App",
            Self::K1Let => "K1_Let",
            Self::K2SigmaRefine => "K2_SigmaRefine",
            Self::K2Restrict => "K2_Restrict",
            Self::K2ProjDom => "K2_ProjDom",
            Self::K2ProjCod => "K2_ProjCod",
            Self::K3Prod => "K3_Prod",
            Self::K3Meet => "K3_Meet",
            Self::K3Swap => "K3_Swap",
            Self::K4ContextEq => "K4_ContextEq",
            Self::K4ExactSummary => "K4_ExactSummary",
            Self::K4FiberPin => "K4_FiberPin",
            Self::K4OpSeq => "K4_OpSeq",
            Self::K5Lfp => "K5_Lfp",
            Self::K5Gfp => "K5_Gfp",
            Self::K5Box => "K5_Box",
            Self::K5Reach => "K5_Reach",
            Self::K6aMonitorFW1 => "K6a_MonitorFW1",
            Self::K6bOfferFW2 => "K6b_OfferFW2",
            Self::K6cQuoteWall4 => "K6c_QuoteWall4",
        }
    }

    pub fn is_binary(self) -> bool {
        matches!(
            self,
            Self::K1Pi
                | Self::K1Lam
                | Self::K1App
                | Self::K1Let
                | Self::K2SigmaRefine
                | Self::K2Restrict
                | Self::K3Prod
                | Self::K3Meet
                | Self::K4OpSeq
                | Self::K5Box
        )
    }

    pub fn stratum(self) -> Stratum {
        match self {
            Self::K6aMonitorFW1 => Stratum::S2,
            Self::K6bOfferFW2 => Stratum::S3,
            _ => Stratum::S1,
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
    // CP1 FiberContextDisjoint & 当 3-way split (W3F1 M2/M3A):
    YongRegisterTag,
    YongTierB0,
    DuDeclHead,
    DuDomainRoot,
    YinTacticHead,
    YinDomainDerived,
    JiaSuppose,
    DangJi,
    DangJin,
    DangYing,
    ChangHeng,
    ChangPin,
    ChangGang,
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
            Self::YongRegisterTag => "用@RegisterTag",
            Self::YongTierB0 => "用@TierB0",
            Self::DuDeclHead => "读@DeclHead",
            Self::DuDomainRoot => "读@DomainRoot",
            Self::YinTacticHead => "引@TacticHead",
            Self::YinDomainDerived => "引@DomainDerived",
            Self::JiaSuppose => "假@Suppose",
            Self::DangJi => "当@即",
            Self::DangJin => "当@今",
            Self::DangYing => "当@应",
            Self::ChangHeng => "常@恒",
            Self::ChangPin => "常@频",
            Self::ChangGang => "常@纲",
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
            Self::YongRegisterTag => "Yong@RegisterTag",
            Self::YongTierB0 => "Yong@TierB0",
            Self::DuDeclHead => "Du@DeclHead",
            Self::DuDomainRoot => "Du@DomainRoot",
            Self::YinTacticHead => "Yin@TacticHead",
            Self::YinDomainDerived => "Yin@DomainDerived",
            Self::JiaSuppose => "Jia@Suppose",
            Self::DangJi => "Dang@Ji",
            Self::DangJin => "Dang@Jin",
            Self::DangYing => "Dang@Ying",
            Self::ChangHeng => "Chang@Heng",
            Self::ChangPin => "Chang@Pin",
            Self::ChangGang => "Chang@Gang",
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
            Self::YongRegisterTag => "yong@register_tag",
            Self::YongTierB0 => "yong@tier_b0",
            Self::DuDeclHead => "du@decl_head",
            Self::DuDomainRoot => "du@domain_root",
            Self::YinTacticHead => "yin@tactic_head",
            Self::YinDomainDerived => "yin@domain_derived",
            Self::JiaSuppose => "jia@suppose",
            Self::DangJi => "dang@ji",
            Self::DangJin => "dang@jin",
            Self::DangYing => "dang@ying",
            Self::ChangHeng => "chang@heng",
            Self::ChangPin => "chang@pin",
            Self::ChangGang => "chang@gang",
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
            ("用" | "Yong" | "yong", "RegisterTag" | "register_tag") => Some(Self::YongRegisterTag),
            ("用" | "Yong" | "yong", "TierB0" | "tier_b0") => Some(Self::YongTierB0),
            ("读" | "Du" | "du", "DeclHead" | "decl_head") => Some(Self::DuDeclHead),
            ("读" | "Du" | "du", "DomainRoot" | "domain_root") => Some(Self::DuDomainRoot),
            ("引" | "Yin" | "yin", "TacticHead" | "tactic_head") => Some(Self::YinTacticHead),
            ("引" | "Yin" | "yin", "DomainDerived" | "domain_derived") => {
                Some(Self::YinDomainDerived)
            }
            ("假" | "Jia" | "jia", "Suppose" | "suppose") => Some(Self::JiaSuppose),
            ("当" | "Dang" | "dang", "即" | "Ji" | "ji") => Some(Self::DangJi),
            ("当" | "Dang" | "dang", "今" | "Jin" | "jin") => Some(Self::DangJin),
            ("当" | "Dang" | "dang", "应" | "Ying" | "ying") => Some(Self::DangYing),
            ("常" | "Chang" | "chang", "恒" | "Heng" | "heng") => Some(Self::ChangHeng),
            ("常" | "Chang" | "chang", "频" | "Pin" | "pin") => Some(Self::ChangPin),
            ("常" | "Chang" | "chang", "纲" | "Gang" | "gang") => Some(Self::ChangGang),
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
    // W3F1 M2/M3A Wall 3 converged extensions:
    QuoteGate {
        src_level: u32,
        tgt_level: u32,
        body: alloc::boxed::Box<CGGExpr>,
    },
    UnmappedYet {
        glyph: String,
    },
    UnmappedFrame {
        left: alloc::boxed::Box<CGGExpr>,
        right: alloc::boxed::Box<CGGExpr>,
    },
    IdiomDrift {
        word: String,
        coord: String,
    },
    UnsplitDangClaim {
        token: String,
    },
    TimeMark {
        atom: TimeAtom,
        marker: String,
        inner: alloc::boxed::Box<CGGExpr>,
    },
    UnsplitChangClaim {
        token: String,
    },
}

impl CGGExpr {
    pub fn family(&self) -> Family {
        match self {
            Self::Var(_) | Self::Root { .. } | Self::UnmappedYet { .. } | Self::IdiomDrift { .. } => {
                Family::SubstrateDyn
            }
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
                SenseTag::ZhiZuoZhuan
                | SenseTag::YongRegisterTag
                | SenseTag::DuDeclHead
                | SenseTag::DangYing
                | SenseTag::ChangPin
                | SenseTag::ChangGang => Family::ImmanentFirewall,
                SenseTag::RuoSimile
                | SenseTag::RuoCond
                | SenseTag::JiaSuppose
                | SenseTag::DangJi
                | SenseTag::DangJin
                | SenseTag::ChangHeng => Family::BoundaryQual,
                SenseTag::ZheEquational
                | SenseTag::ZheAgent
                | SenseTag::NengAgent
                | SenseTag::NengRel
                | SenseTag::YongTierB0
                | SenseTag::DuDomainRoot
                | SenseTag::YinTacticHead
                | SenseTag::YinDomainDerived => Family::ProjectionRole,
            },
            Self::ClassPack(..)
            | Self::ContPack { .. }
            | Self::ClosedPack { .. }
            | Self::QuotPack { .. }
            | Self::FrozenSymbol { .. }
            | Self::UnmappedFrame { .. } => Family::CoarsePackage,
            Self::Reify(..)
            | Self::Unfold(..)
            | Self::MetaLift { .. }
            | Self::SelfCompleteClaim { .. }
            | Self::WitnessTag { .. }
            | Self::TelescopePack { .. }
            | Self::QuoteGate { .. } => Family::HigherReify,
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
            | Self::CatalyticStride { .. }
            | Self::TimeMark { .. } => Family::IterModalFixed,
            Self::AtCtx { .. }
            | Self::Monitor { .. }
            | Self::OfferNode { .. }
            | Self::EternalCertClaim { .. }
            | Self::FreshRead { .. }
            | Self::StaleRead { .. }
            | Self::LiveHandle { .. }
            | Self::UnsplitDangClaim { .. }
            | Self::UnsplitChangClaim { .. } => Family::ImmanentFirewall,
        }
    }

    /// Map any CGG expression onto M2's 8 orthogonal Wall 3 generators (`K_1..K_5 + K_6a/b/c`).
    pub fn wall3_generator(&self) -> Wall3Generator {
        self.combinator_symbol().algebra_group()
    }

    /// Canonical `ConstId 1..23` lowering symbol for this expression head (M3A `UCICLowering.lean`).
    pub fn combinator_symbol(&self) -> CombinatorSymbol {
        match self {
            Self::Var(_)
            | Self::Root { .. }
            | Self::UnmappedYet { .. }
            | Self::IdiomDrift { .. } => CombinatorSymbol::CoreRoot,
            Self::Forall { .. } | Self::Exists { .. } => CombinatorSymbol::K1Pi,
            Self::Reify(..) | Self::TelescopePack { .. } => CombinatorSymbol::K1Lam,
            Self::RoleApp { .. }
            | Self::Unfold(..)
            | Self::Implies(..)
            | Self::Not(..)
            | Self::RolePred { .. }
            | Self::ValenceAct { .. } => CombinatorSymbol::K1App,
            Self::Guard { .. }
            | Self::Restrict { .. }
            | Self::FiberCast { .. } => CombinatorSymbol::K2Restrict,
            Self::Bearer(..) => CombinatorSymbol::K2SigmaRefine,
            Self::DomProj(..) => CombinatorSymbol::K2ProjDom,
            Self::CodProj(..) => CombinatorSymbol::K2ProjCod,
            Self::Prod(..) | Self::MetaBundle { .. } | Self::DistCross { .. } => {
                CombinatorSymbol::K3Prod
            }
            Self::Meet(..) | Self::Mutual(..) => CombinatorSymbol::K3Meet,
            Self::Converse(..) => CombinatorSymbol::K3Swap,
            Self::AtCtx { .. } | Self::FreshRead { .. } | Self::StaleRead { .. } => {
                CombinatorSymbol::K4ContextEq
            }
            Self::ClassPack(..)
            | Self::ClosedPack { .. }
            | Self::QuotPack { .. }
            | Self::FrozenSymbol { .. }
            | Self::WitnessTag { .. } => CombinatorSymbol::K4ExactSummary,
            Self::UnmappedFrame { .. } | Self::TimeMark { .. } => CombinatorSymbol::K4FiberPin,
            Self::Seq(..) | Self::ContPack { .. } | Self::LiveHandle { .. } => {
                CombinatorSymbol::K4OpSeq
            }
            Self::Lfp(..) | Self::CatalyticStride { .. } => CombinatorSymbol::K5Lfp,
            Self::Gfp(..) | Self::Redup { .. } | Self::InfOften(..) => CombinatorSymbol::K5Gfp,
            Self::BoxModal { .. } | Self::DiaModal { .. } | Self::ClockGate { .. } => {
                CombinatorSymbol::K5Box
            }
            Self::Reach(..) => CombinatorSymbol::K5Reach,
            Self::Monitor { .. } | Self::EternalCertClaim { .. } => CombinatorSymbol::K6aMonitorFW1,
            Self::OfferNode { .. }
            | Self::UnsplitDangClaim { .. }
            | Self::UnsplitChangClaim { .. } => CombinatorSymbol::K6bOfferFW2,
            Self::MetaLift { .. }
            | Self::SelfCompleteClaim { .. }
            | Self::QuoteGate { .. } => CombinatorSymbol::K6cQuoteWall4,
            Self::SenseApp { sense, .. } => match sense {
                SenseTag::ZhiMozi => CombinatorSymbol::K5Reach,
                SenseTag::ZhiZuoZhuan => CombinatorSymbol::K4ContextEq,
                SenseTag::RuoSimile | SenseTag::JiaSuppose => CombinatorSymbol::K2Restrict,
                SenseTag::RuoCond | SenseTag::DangJi => CombinatorSymbol::K1App,
                SenseTag::ZheEquational | SenseTag::ZheAgent => CombinatorSymbol::K2SigmaRefine,
                SenseTag::NengAgent | SenseTag::YongTierB0 => CombinatorSymbol::K2ProjDom,
                SenseTag::NengRel => CombinatorSymbol::K3Meet,
                SenseTag::YongRegisterTag | SenseTag::ChangPin => CombinatorSymbol::K6aMonitorFW1,
                SenseTag::DuDeclHead | SenseTag::DangYing | SenseTag::ChangGang => {
                    CombinatorSymbol::K6bOfferFW2
                }
                SenseTag::ChangHeng => CombinatorSymbol::K5Gfp,
                SenseTag::DuDomainRoot
                | SenseTag::YinTacticHead
                | SenseTag::YinDomainDerived
                | SenseTag::DangJin => CombinatorSymbol::K4FiberPin,
            },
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
    pub wall3_generator: Wall3Generator,
    pub order_level: u32,
    pub taint: Taint,
    pub loss: LossTag,
    pub fiber: FiberKind,
    pub phase_flags: PhaseFlags,
    pub stage: ProjectionStage,
    pub time_support: TimeSupport,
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
            ("wall3_generator", Value::from(self.wall3_generator.as_str())),
            ("order_level", Value::number(self.order_level as usize)),
            ("taint", self.taint.to_json()),
            ("loss", self.loss.to_json()),
            ("fiber", Value::from(self.fiber.as_str())),
            ("phase_flags", self.phase_flags.to_json()),
            ("stage", Value::from(self.stage.as_str())),
            ("time_support", self.time_support.to_json()),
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
