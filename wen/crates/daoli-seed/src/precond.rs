//! Open, unbounded, content-addressed condition fiber DAG (`PrecondNode` / `PrecondDag`)
//! and exact 5-state adjudicator (`定 / 缺 / 逾 / 悖 / 物理定∧愿警`).
//!
//! Strictly enforces the Anti-Cyc invariant: zero hardcoded domain/object dictionaries.
//! Arbitrary α-renaming of domain, field, operator, and object labels preserves all verdicts
//! identically (`SituationOperator.refinesLabelSwapEquiv`).

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;
use crate::canon::{EpistemicVerdict, QueSubkind};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct PrecondFiberId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum ScaleCmp {
    Leq, // 不逾 (<=)
    Lt,  // 严不及 (<)
    Geq, // 不逊 (>=)
    Gt,  // 逾 (>)
    Eq,  // 同 (==)
}

impl ScaleCmp {
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::Leq => "不逾",
            Self::Lt => "严不及",
            Self::Geq => "不逊",
            Self::Gt => "逾",
            Self::Eq => "同",
        }
    }

    pub fn eval(self, lhs: &BigRat, rhs: &BigRat) -> bool {
        match self {
            Self::Leq => lhs <= rhs,
            Self::Lt => lhs < rhs,
            Self::Geq => lhs >= rhs,
            Self::Gt => lhs > rhs,
            Self::Eq => lhs == rhs,
        }
    }
}

/// Exact rational scale expression (`量`), zero floating-point.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum ScaleTerm {
    Const(BigRat),
    Field { slot: String, field: String },
    Add(Box<ScaleTerm>, Box<ScaleTerm>),
    Sub(Box<ScaleTerm>, Box<ScaleTerm>),
}

impl ScaleTerm {
    pub fn describe(&self) -> String {
        match self {
            Self::Const(r) => r.to_display(),
            Self::Field { slot, field } => format!("{}之{}", slot, field),
            Self::Add(a, b) => format!("({} 益 {})", a.describe(), b.describe()),
            Self::Sub(a, b) => format!("({} 损 {})", a.describe(), b.describe()),
        }
    }

    pub fn eval(&self, objects: &BTreeMap<String, ObjectVal>) -> Result<Option<BigRat>, &'static str> {
        match self {
            Self::Const(r) => Ok(Some(r.clone())),
            Self::Field { slot, field } => {
                let obj = match objects.get(slot) {
                    Some(o) => o,
                    None => return Ok(None),
                };
                match obj.fields.get(field) {
                    Some(FieldVal::Rat(r)) => Ok(Some(r.clone())),
                    _ => Ok(None),
                }
            }
            Self::Add(a, b) => match (a.eval(objects)?, b.eval(objects)?) {
                (Some(va), Some(vb)) => Ok(Some(va.add(&vb)?)),
                _ => Ok(None),
            },
            Self::Sub(a, b) => match (a.eval(objects)?, b.eval(objects)?) {
                (Some(va), Some(vb)) => Ok(Some(va.sub(&vb)?)),
                _ => Ok(None),
            },
        }
    }
}

/// Open, arbitrarily nestable condition fiber DAG node (zero fixed bit-width cap).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum PrecondNode {
    Top,
    DomainSub {
        slot: String,
        target_domain: String,
    },
    HorizonClosed {
        slot: String,
        field: String,
        window: String,
        require_positive: bool,
    },
    ScaleLeq {
        lhs: ScaleTerm,
        cmp: ScaleCmp,
        rhs: ScaleTerm,
    },
    SurgicalIso {
        zi_slot: String,
        channel: String,
    },
    CoverGlued {
        atlas_id: String,
    },
    YuanPermitted {
        stance_id: String,
        subject_slot: String,
        target_slot: String,
    },
    All(Vec<PrecondFiberId>),
    Any(Vec<PrecondFiberId>),
    /// Anti-monotonic refinement: `fine = coarse ∧ added`, guaranteeing `Dom(fine) ⊆ Dom(coarse)`.
    Refines {
        coarse: PrecondFiberId,
        added: PrecondFiberId,
    },
    /// A stated condition the parser could not read. It is never satisfied: `未`.
    Unread {
        clause: String,
    },
}

impl PrecondNode {
    pub fn kind_name(&self) -> &'static str {
        match self {
            Self::Top => "Top",
            Self::DomainSub { .. } => "DomainSub",
            Self::HorizonClosed { .. } => "HorizonClosed",
            Self::ScaleLeq { .. } => "ScaleLeq",
            Self::SurgicalIso { .. } => "SurgicalIso",
            Self::CoverGlued { .. } => "CoverGlued",
            Self::YuanPermitted { .. } => "YuanPermitted",
            Self::All(_) => "All",
            Self::Any(_) => "Any",
            Self::Refines { .. } => "Refines",
            Self::Unread { .. } => "Unread",
        }
    }

    pub fn to_json(&self, id: PrecondFiberId) -> V {
        let mut pairs: Vec<(&str, V)> = vec![
            ("id", V::number(id.0 as usize)),
            ("kind", V::from(self.kind_name())),
        ];
        match self {
            Self::Top => {}
            Self::DomainSub {
                slot,
                target_domain,
            } => {
                pairs.push(("slot", V::String(slot.clone())));
                pairs.push(("target_domain", V::String(target_domain.clone())));
            }
            Self::HorizonClosed {
                slot,
                field,
                window,
                require_positive,
            } => {
                pairs.push(("slot", V::String(slot.clone())));
                pairs.push(("field", V::String(field.clone())));
                pairs.push(("window", V::String(window.clone())));
                pairs.push(("require_positive", V::Bool(*require_positive)));
            }
            Self::ScaleLeq { lhs, cmp, rhs } => {
                pairs.push(("lhs", V::String(lhs.describe())));
                pairs.push(("cmp", V::from(cmp.symbol())));
                pairs.push(("rhs", V::String(rhs.describe())));
            }
            Self::SurgicalIso { zi_slot, channel } => {
                pairs.push(("zi_slot", V::String(zi_slot.clone())));
                pairs.push(("channel", V::String(channel.clone())));
            }
            Self::CoverGlued { atlas_id } => {
                pairs.push(("atlas_id", V::String(atlas_id.clone())));
            }
            Self::YuanPermitted {
                stance_id,
                subject_slot,
                target_slot,
            } => {
                pairs.push(("stance_id", V::String(stance_id.clone())));
                pairs.push(("subject_slot", V::String(subject_slot.clone())));
                pairs.push(("target_slot", V::String(target_slot.clone())));
            }
            Self::All(items) | Self::Any(items) => {
                pairs.push((
                    "children",
                    V::Array(items.iter().map(|c| V::number(c.0 as usize)).collect()),
                ));
            }
            Self::Refines { coarse, added } => {
                pairs.push(("coarse", V::number(coarse.0 as usize)));
                pairs.push(("added", V::number(added.0 as usize)));
            }
            Self::Unread { clause } => {
                pairs.push(("clause", V::String(clause.clone())));
            }
        }
        V::object(&pairs)
    }
}

/// Unbounded content-addressed condition fiber DAG (`SessionSlab` resident).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrecondDag {
    nodes: Vec<PrecondNode>,
    index: BTreeMap<PrecondNode, PrecondFiberId>,
}

impl Default for PrecondDag {
    fn default() -> Self {
        Self::new()
    }
}

impl PrecondDag {
    pub fn new() -> Self {
        let mut dag = Self {
            nodes: Vec::new(),
            index: BTreeMap::new(),
        };
        dag.intern(PrecondNode::Top);
        dag
    }

    pub fn top_id(&self) -> PrecondFiberId {
        PrecondFiberId(0)
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn get(&self, id: PrecondFiberId) -> Option<&PrecondNode> {
        self.nodes.get(id.0 as usize)
    }

    pub fn nodes(&self) -> &[PrecondNode] {
        &self.nodes
    }

    /// Content-addressed interning: structurally identical fibers share the same `PrecondFiberId`.
    pub fn intern(&mut self, node: PrecondNode) -> PrecondFiberId {
        if let Some(&existing) = self.index.get(&node) {
            return existing;
        }
        let id = PrecondFiberId(self.nodes.len() as u32);
        self.nodes.push(node.clone());
        self.index.insert(node, id);
        id
    }

    /// Dynamic `探蕴` leaf growth: appends an anti-monotonic refinement leaf `coarse ∧ added`
    /// without mutating `L0` or invalidating prior definitions.
    pub fn refine(&mut self, coarse: PrecondFiberId, added: PrecondFiberId) -> PrecondFiberId {
        self.intern(PrecondNode::Refines { coarse, added })
    }

    /// Structural entailment check verifying the Anti-Monotonic Refinement Law:
    /// `fine` refines `coarse` iff `Phi_fine => Phi_coarse` (`Dom(fine) ⊆ Dom(coarse)`).
    pub fn is_refinement_of(&self, fine: PrecondFiberId, coarse: PrecondFiberId) -> bool {
        self.entails_rec(fine, coarse, 0)
    }

    fn entails_rec(&self, fine: PrecondFiberId, coarse: PrecondFiberId, depth: usize) -> bool {
        if depth > 128 {
            return false;
        }
        if fine == coarse {
            return true;
        }
        let Some(c_node) = self.get(coarse) else {
            return false;
        };
        if matches!(c_node, PrecondNode::Top) {
            return true;
        }
        match c_node {
            PrecondNode::All(items) => {
                return items
                    .iter()
                    .all(|&item| self.entails_rec(fine, item, depth + 1));
            }
            PrecondNode::Refines { coarse: c0, added } => {
                return self.entails_rec(fine, *c0, depth + 1)
                    && self.entails_rec(fine, *added, depth + 1);
            }
            _ => {}
        }
        let Some(f_node) = self.get(fine) else {
            return false;
        };
        match f_node {
            PrecondNode::Refines { coarse: f0, added } => {
                self.entails_rec(*f0, coarse, depth + 1)
                    || self.entails_rec(*added, coarse, depth + 1)
            }
            PrecondNode::All(items) => items
                .iter()
                .any(|&item| self.entails_rec(item, coarse, depth + 1)),
            PrecondNode::Any(items) => {
                !items.is_empty()
                    && items
                        .iter()
                        .all(|&item| self.entails_rec(item, coarse, depth + 1))
            }
            _ => {
                if let PrecondNode::Any(c_items) = c_node {
                    c_items
                        .iter()
                        .any(|&item| self.entails_rec(fine, item, depth + 1))
                } else {
                    false
                }
            }
        }
    }

    /// Collect all atomic `PrecondFiberId`s transitively required by `root` (preserving refinement chain).
    pub fn expand_chain(&self, root: PrecondFiberId) -> Vec<PrecondFiberId> {
        let mut out = Vec::new();
        let mut stack = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            out.push(id);
            if let Some(node) = self.get(id) {
                match node {
                    PrecondNode::All(children) | PrecondNode::Any(children) => {
                        for &ch in children.iter().rev() {
                            stack.push(ch);
                        }
                    }
                    PrecondNode::Refines { coarse, added } => {
                        stack.push(*added);
                        stack.push(*coarse);
                    }
                    _ => {}
                }
            }
        }
        out
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FieldVal {
    Rat(BigRat),
    Missing,
    Bool(bool),
    Sym(String),
}

impl FieldVal {
    pub fn to_json(&self) -> V {
        match self {
            Self::Rat(r) => V::String(r.to_display()),
            Self::Missing => V::from("缺"),
            Self::Bool(b) => V::Bool(*b),
            Self::Sym(s) => V::String(s.clone()),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObjectVal {
    pub name: String,
    pub domain: String,
    pub fields: BTreeMap<String, FieldVal>,
    /// If created via an explicit cross-domain `映` bridge, records `(bridge_name, src_domain)`.
    pub bridged_from: Option<(String, String)>,
}

impl ObjectVal {
    pub fn new(name: impl Into<String>, domain: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            domain: domain.into(),
            fields: BTreeMap::new(),
            bridged_from: None,
        }
    }

    pub fn with_rat_field(mut self, field: impl Into<String>, val: BigRat) -> Self {
        self.fields.insert(field.into(), FieldVal::Rat(val));
        self
    }

    pub fn with_missing_field(mut self, field: impl Into<String>) -> Self {
        self.fields.insert(field.into(), FieldVal::Missing);
        self
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BridgeMorphism {
    pub name: String,
    pub src_domain: String,
    pub dst_domain: String,
    /// Optional mediator effect: sets `(field_name, value)` upon application.
    pub mediator_field: Option<(String, BigRat)>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct YuanStance {
    pub stance_id: String,
    pub text: String,
    /// Explicitly forbidden target object names under this `S3` stance.
    pub forbidden_targets: BTreeSet<String>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PrecondEvalCtx {
    pub objects: BTreeMap<String, ObjectVal>,
    pub domain_subtypes: BTreeMap<String, BTreeSet<String>>,
    pub bridges: Vec<BridgeMorphism>,
    pub surgical_isolated: BTreeSet<(String, String)>,
    pub glued_atlases: BTreeMap<String, bool>,
    pub yuan_stances: Vec<YuanStance>,
}

impl PrecondEvalCtx {
    pub fn domain_compatible(&self, actual: &str, expected: &str) -> bool {
        if actual == expected {
            return true;
        }
        self.domain_subtypes
            .get(actual)
            .is_some_and(|sups| sups.contains(expected))
    }

    pub fn find_bridges(&self, src: &str, dst: &str) -> Vec<String> {
        self.bridges
            .iter()
            .filter(|b| b.src_domain == src && b.dst_domain == dst)
            .map(|b| b.name.clone())
            .collect()
    }

    pub fn find_mediators(&self, domain: &str, field: &str) -> Vec<String> {
        self.bridges
            .iter()
            .filter(|b| {
                b.src_domain == domain
                    && b.dst_domain == domain
                    && b.mediator_field
                        .as_ref()
                        .is_some_and(|(f, _)| f == field)
            })
            .map(|b| b.name.clone())
            .collect()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScaleDeficit {
    pub lhs_expr: String,
    pub rhs_expr: String,
    pub cmp: ScaleCmp,
    pub lhs_val: BigRat,
    pub rhs_val: BigRat,
    /// Exact rational headroom (`rhs - lhs` for `<=`, negative when violated).
    pub deficit: BigRat,
}

impl ScaleDeficit {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("lhs_expr", V::String(self.lhs_expr.clone())),
            ("rhs_expr", V::String(self.rhs_expr.clone())),
            ("cmp", V::from(self.cmp.symbol())),
            ("lhs_val", V::String(self.lhs_val.to_display())),
            ("rhs_val", V::String(self.rhs_val.to_display())),
            ("deficit", V::String(self.deficit.to_display())),
            (
                "deficit_wire",
                V::Array(self.deficit.to_wire().into_iter().map(V::String).collect()),
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MediatorHint {
    pub slot: String,
    pub object_name: String,
    pub missing_field: String,
    pub window: String,
    pub available_mediators: Vec<String>,
}

impl MediatorHint {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("slot", V::String(self.slot.clone())),
            ("object_name", V::String(self.object_name.clone())),
            ("missing_field", V::String(self.missing_field.clone())),
            ("window", V::String(self.window.clone())),
            (
                "available_mediators",
                V::Array(
                    self.available_mediators
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OrthoConflict {
    pub slot: String,
    pub object_name: String,
    pub actual_domain: String,
    pub expected_domain: String,
    pub available_bridges: Vec<String>,
}

impl OrthoConflict {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("slot", V::String(self.slot.clone())),
            ("object_name", V::String(self.object_name.clone())),
            ("actual_domain", V::String(self.actual_domain.clone())),
            ("expected_domain", V::String(self.expected_domain.clone())),
            (
                "available_bridges",
                V::Array(
                    self.available_bridges
                        .iter()
                        .cloned()
                        .map(V::String)
                        .collect(),
                ),
            ),
        ])
    }
}

/// Strictly orthogonal `愿 [S3]` normative alert (`独 ⊭ 义`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct YuanAlert {
    pub stance_id: String,
    pub target_object: String,
    pub note: String,
}

impl YuanAlert {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("stance_id", V::String(self.stance_id.clone())),
            ("target_object", V::String(self.target_object.clone())),
            ("note", V::String(self.note.clone())),
            ("orthogonal_to_physical", V::Bool(true)),
            ("boundary_law", V::from("独⊭义")),
        ])
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrecondEvalStep {
    pub fiber_id: PrecondFiberId,
    pub node_kind: &'static str,
    pub verdict: EpistemicVerdict,
    pub detail: String,
}

impl PrecondEvalStep {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("fiber_id", V::number(self.fiber_id.0 as usize)),
            ("node_kind", V::from(self.node_kind)),
            ("verdict", V::from(self.verdict.glyph())),
            ("detail", V::String(self.detail.clone())),
        ])
    }
}

/// Complete lossless `ΔΦ` adjudication outcome (zero bit truncation).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrecondOutcome {
    pub root_fiber: PrecondFiberId,
    pub physical_verdict: EpistemicVerdict,
    pub que_subkind: Option<QueSubkind>,
    pub diagnostic_code: Option<String>,
    pub missing_mediator: Option<MediatorHint>,
    pub scale_deficit: Option<ScaleDeficit>,
    pub ortho_conflict: Option<OrthoConflict>,
    pub yuan_s3_alert: Option<YuanAlert>,
    pub bridge_coarsening_used: Option<(String, String)>,
    pub eval_trace: Vec<PrecondEvalStep>,
}

impl PrecondOutcome {
    pub fn top_ok(root_fiber: PrecondFiberId) -> Self {
        Self {
            root_fiber,
            physical_verdict: EpistemicVerdict::Ding,
            que_subkind: None,
            diagnostic_code: None,
            missing_mediator: None,
            scale_deficit: None,
            ortho_conflict: None,
            yuan_s3_alert: None,
            bridge_coarsening_used: None,
            eval_trace: Vec::new(),
        }
    }

    /// Nothing was judged (e.g. the operator was never declared): `未`, with the reason as code.
    pub fn unjudged(root_fiber: PrecondFiberId, code: &str) -> Self {
        Self {
            physical_verdict: EpistemicVerdict::Wei,
            diagnostic_code: Some(String::from(code)),
            ..Self::top_ok(root_fiber)
        }
    }

    pub fn five_state_label(&self) -> &'static str {
        match (self.physical_verdict, self.yuan_s3_alert.is_some()) {
            (EpistemicVerdict::Ding, true) => "物理定∧愿警",
            (EpistemicVerdict::Ding, false) => "定",
            (EpistemicVerdict::Que, _) => "缺",
            (EpistemicVerdict::Wei, _) => "未",
            (EpistemicVerdict::Yu, _) => "逾",
            (EpistemicVerdict::Bei, _) => "悖",
            (EpistemicVerdict::Bi, _) => "闭",
            (EpistemicVerdict::Tui, _) => "退",
        }
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("root_fiber", V::number(self.root_fiber.0 as usize)),
            ("physical_verdict", V::from(self.physical_verdict.glyph())),
            ("five_state_label", V::from(self.five_state_label())),
            (
                "que_subkind",
                match self.que_subkind {
                    Some(q) => V::object(&[
                        ("code", V::from(q.code())),
                        ("label", V::from(q.label())),
                    ]),
                    None => V::Null,
                },
            ),
            (
                "diagnostic_code",
                match &self.diagnostic_code {
                    Some(c) => V::String(c.clone()),
                    None => V::Null,
                },
            ),
            (
                "missing_mediator",
                match &self.missing_mediator {
                    Some(m) => m.to_json(),
                    None => V::Null,
                },
            ),
            (
                "scale_deficit",
                match &self.scale_deficit {
                    Some(d) => d.to_json(),
                    None => V::Null,
                },
            ),
            (
                "ortho_conflict",
                match &self.ortho_conflict {
                    Some(o) => o.to_json(),
                    None => V::Null,
                },
            ),
            (
                "yuan_s3_alert",
                match &self.yuan_s3_alert {
                    Some(a) => a.to_json(),
                    None => V::Null,
                },
            ),
            (
                "bridge_coarsening_used",
                match &self.bridge_coarsening_used {
                    Some((b, src)) => V::object(&[
                        ("bridge", V::String(b.clone())),
                        ("source_domain", V::String(src.clone())),
                    ]),
                    None => V::Null,
                },
            ),
            (
                "eval_trace",
                V::Array(self.eval_trace.iter().map(PrecondEvalStep::to_json).collect()),
            ),
        ])
    }
}

pub(crate) fn verdict_severity(v: EpistemicVerdict) -> u8 {
    match v {
        EpistemicVerdict::Ding | EpistemicVerdict::Bi | EpistemicVerdict::Tui => 0,
        EpistemicVerdict::Wei => 1,
        EpistemicVerdict::Que => 2,
        EpistemicVerdict::Yu => 3,
        EpistemicVerdict::Bei => 4,
    }
}

/// The domain given to a name the text never declared.
pub const UNDECLARED_DOMAIN: &str = "未声明域";

/// Evaluate an unbounded `PrecondNode` DAG against `ctx`, producing lossless 5-state `PrecondOutcome`.
pub fn adjudicate_precond(
    dag: &PrecondDag,
    root: PrecondFiberId,
    ctx: &PrecondEvalCtx,
) -> PrecondOutcome {
    let mut outcome = PrecondOutcome::top_ok(root);

    // Check if any bound object entered via an explicit cross-domain `映` bridge (records ▼ coarsening).
    for obj in ctx.objects.values() {
        if let Some((b, src)) = &obj.bridged_from {
            outcome.bridge_coarsening_used = Some((b.clone(), src.clone()));
            break;
        }
    }

    eval_node(dag, root, ctx, &mut outcome, 0);
    outcome
}

fn merge_physical(target: &mut PrecondOutcome, candidate: EpistemicVerdict, code: Option<String>) {
    if verdict_severity(candidate) > verdict_severity(target.physical_verdict) {
        target.physical_verdict = candidate;
        target.diagnostic_code = code;
    } else if target.diagnostic_code.is_none() && code.is_some() && candidate != EpistemicVerdict::Ding
    {
        target.diagnostic_code = code;
    }
}

fn eval_node(
    dag: &PrecondDag,
    id: PrecondFiberId,
    ctx: &PrecondEvalCtx,
    out: &mut PrecondOutcome,
    depth: usize,
) -> EpistemicVerdict {
    if depth > 128 {
        merge_physical(out, EpistemicVerdict::Que, Some(String::from("PRECOND_DEPTH_CAP")));
        return EpistemicVerdict::Que;
    }
    let Some(node) = dag.get(id) else {
        merge_physical(out, EpistemicVerdict::Que, Some(String::from("UNKNOWN_PRECOND_NODE")));
        return EpistemicVerdict::Que;
    };

    match node {
        PrecondNode::Unread { clause } => {
            merge_physical(
                out,
                EpistemicVerdict::Wei,
                Some(String::from("PRECOND_UNREAD")),
            );
            out.eval_trace.push(PrecondEvalStep {
                fiber_id: id,
                node_kind: "Unread",
                verdict: EpistemicVerdict::Wei,
                detail: format!("条件「{}」未读懂", clause),
            });
            EpistemicVerdict::Wei
        }
        PrecondNode::Top => {
            out.eval_trace.push(PrecondEvalStep {
                fiber_id: id,
                node_kind: "Top",
                verdict: EpistemicVerdict::Ding,
                detail: String::from("⊤"),
            });
            EpistemicVerdict::Ding
        }
        PrecondNode::DomainSub {
            slot,
            target_domain,
        } => {
            let Some(obj) = ctx.objects.get(slot) else {
                let v = EpistemicVerdict::Que;
                out.que_subkind = Some(QueSubkind::FiberSplit);
                merge_physical(out, v, Some(String::from("MISSING_SLOT_BINDING")));
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "DomainSub",
                    verdict: v,
                    detail: format!("未绑定槽 {}", slot),
                });
                return v;
            };
            // A name nobody declared has no domain, so it neither fits nor conflicts.
            if obj.domain == UNDECLARED_DOMAIN {
                let v = EpistemicVerdict::Wei;
                merge_physical(out, v, Some(String::from("OBJECT_UNDECLARED")));
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "DomainSub",
                    verdict: v,
                    detail: format!("{} 未立", obj.name),
                });
                return v;
            }
            if ctx.domain_compatible(&obj.domain, target_domain) {
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "DomainSub",
                    verdict: EpistemicVerdict::Ding,
                    detail: format!("{} : {} ⊑ {}", obj.name, obj.domain, target_domain),
                });
                EpistemicVerdict::Ding
            } else {
                let bridges = ctx.find_bridges(&obj.domain, target_domain);
                out.ortho_conflict = Some(OrthoConflict {
                    slot: slot.clone(),
                    object_name: obj.name.clone(),
                    actual_domain: obj.domain.clone(),
                    expected_domain: target_domain.clone(),
                    available_bridges: bridges,
                });
                merge_physical(
                    out,
                    EpistemicVerdict::Bei,
                    Some(String::from("ORTHOGONAL_DOMAIN_EMPTY")),
                );
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "DomainSub",
                    verdict: EpistemicVerdict::Bei,
                    detail: format!(
                        "{}({}) ⊥ {} [ORTHOGONAL_DOMAIN_EMPTY]",
                        obj.name, obj.domain, target_domain
                    ),
                });
                EpistemicVerdict::Bei
            }
        }
        PrecondNode::HorizonClosed {
            slot,
            field,
            window,
            require_positive,
        } => {
            let Some(obj) = ctx.objects.get(slot) else {
                out.que_subkind = Some(QueSubkind::FiberSplit);
                merge_physical(
                    out,
                    EpistemicVerdict::Que,
                    Some(String::from("MISSING_CLOSURE_MEDIATOR")),
                );
                return EpistemicVerdict::Que;
            };
            // The text never said what this field is. That is not a found gap (`缺`): `未`.
            if !obj.fields.contains_key(field) {
                merge_physical(
                    out,
                    EpistemicVerdict::Wei,
                    Some(String::from("FIELD_UNSTATED")),
                );
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "HorizonClosed",
                    verdict: EpistemicVerdict::Wei,
                    detail: format!("{}之{} 未言其值 [FIELD_UNSTATED]", obj.name, field),
                });
                return EpistemicVerdict::Wei;
            }
            let satisfied = match obj.fields.get(field) {
                Some(FieldVal::Rat(r)) => {
                    if *require_positive {
                        r.is_pos()
                    } else {
                        !r.is_neg()
                    }
                }
                Some(FieldVal::Bool(b)) => *b,
                _ => false,
            };
            if satisfied {
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "HorizonClosed",
                    verdict: EpistemicVerdict::Ding,
                    detail: format!("{}之{} 于 {} 闭蕴", obj.name, field, window),
                });
                EpistemicVerdict::Ding
            } else {
                let mediators = ctx.find_mediators(&obj.domain, field);
                out.que_subkind = Some(QueSubkind::FiberSplit);
                out.missing_mediator = Some(MediatorHint {
                    slot: slot.clone(),
                    object_name: obj.name.clone(),
                    missing_field: field.clone(),
                    window: window.clone(),
                    available_mediators: mediators,
                });
                merge_physical(
                    out,
                    EpistemicVerdict::Que,
                    Some(String::from("MISSING_CLOSURE_MEDIATOR")),
                );
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "HorizonClosed",
                    verdict: EpistemicVerdict::Que,
                    detail: format!("{} 缺闭合中介({}) [MISSING_CLOSURE_MEDIATOR]", obj.name, field),
                });
                EpistemicVerdict::Que
            }
        }
        PrecondNode::ScaleLeq { lhs, cmp, rhs } => {
            let lv = match lhs.eval(&ctx.objects) {
                Ok(Some(v)) => v,
                Ok(None) => {
                    // If domain is already orthogonal, keep evaluation trace clean without inventing scale deficit.
                    out.eval_trace.push(PrecondEvalStep {
                        fiber_id: id,
                        node_kind: "ScaleLeq",
                        verdict: EpistemicVerdict::Wei,
                        detail: format!("标度左项 {} 未言其值", lhs.describe()),
                    });
                    if out.physical_verdict == EpistemicVerdict::Ding {
                        merge_physical(
                            out,
                            EpistemicVerdict::Wei,
                            Some(String::from("SCALE_TERM_UNBOUND")),
                        );
                    }
                    return EpistemicVerdict::Wei;
                }
                Err(_) => {
                    merge_physical(
                        out,
                        EpistemicVerdict::Que,
                        Some(String::from("ARITH_OVERFLOW")),
                    );
                    return EpistemicVerdict::Que;
                }
            };
            let rv = match rhs.eval(&ctx.objects) {
                Ok(Some(v)) => v,
                Ok(None) => {
                    out.eval_trace.push(PrecondEvalStep {
                        fiber_id: id,
                        node_kind: "ScaleLeq",
                        verdict: EpistemicVerdict::Wei,
                        detail: format!("标度右项 {} 未言其值", rhs.describe()),
                    });
                    if out.physical_verdict == EpistemicVerdict::Ding {
                        merge_physical(
                            out,
                            EpistemicVerdict::Wei,
                            Some(String::from("SCALE_TERM_UNBOUND")),
                        );
                    }
                    return EpistemicVerdict::Wei;
                }
                Err(_) => {
                    merge_physical(
                        out,
                        EpistemicVerdict::Que,
                        Some(String::from("ARITH_OVERFLOW")),
                    );
                    return EpistemicVerdict::Que;
                }
            };

            if cmp.eval(&lv, &rv) {
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "ScaleLeq",
                    verdict: EpistemicVerdict::Ding,
                    detail: format!(
                        "{}({}) {} {}({})",
                        lhs.describe(),
                        lv.to_display(),
                        cmp.symbol(),
                        rhs.describe(),
                        rv.to_display()
                    ),
                });
                EpistemicVerdict::Ding
            } else {
                // Exact rational deficit (headroom = rhs - lhs for <=/<; lhs - rhs for >=/>).
                let deficit = match cmp {
                    ScaleCmp::Leq | ScaleCmp::Lt | ScaleCmp::Eq => {
                        rv.sub(&lv).unwrap_or_else(|_| BigRat::zero())
                    }
                    ScaleCmp::Geq | ScaleCmp::Gt => {
                        lv.sub(&rv).unwrap_or_else(|_| BigRat::zero())
                    }
                };
                out.scale_deficit = Some(ScaleDeficit {
                    lhs_expr: lhs.describe(),
                    rhs_expr: rhs.describe(),
                    cmp: *cmp,
                    lhs_val: lv.clone(),
                    rhs_val: rv.clone(),
                    deficit: deficit.clone(),
                });
                merge_physical(
                    out,
                    EpistemicVerdict::Yu,
                    Some(String::from("SCALE_BOUND_EXCEEDED")),
                );
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "ScaleLeq",
                    verdict: EpistemicVerdict::Yu,
                    detail: format!(
                        "{}({}) 逾 {}({}) 亏格={}",
                        lhs.describe(),
                        lv.to_display(),
                        rhs.describe(),
                        rv.to_display(),
                        deficit.to_display()
                    ),
                });
                EpistemicVerdict::Yu
            }
        }
        PrecondNode::SurgicalIso { zi_slot, channel } => {
            let zi_name = ctx
                .objects
                .get(zi_slot)
                .map(|o| o.name.as_str())
                .unwrap_or(zi_slot.as_str());
            let ok = ctx
                    .surgical_isolated
                    .contains(&(zi_name.to_string(), channel.clone()))
                || ctx
                    .surgical_isolated
                    .contains(&(zi_slot.clone(), channel.clone()));
            let v = if ok {
                EpistemicVerdict::Ding
            } else if ctx.surgical_isolated.is_empty() {
                // No isolation was ever recorded: neither kept nor broken.
                merge_physical(
                    out,
                    EpistemicVerdict::Wei,
                    Some(String::from("SURGICAL_ISO_UNSTATED")),
                );
                EpistemicVerdict::Wei
            } else {
                merge_physical(
                    out,
                    EpistemicVerdict::Bei,
                    Some(String::from("SURGICAL_ISO_VIOLATION")),
                );
                EpistemicVerdict::Bei
            };
            out.eval_trace.push(PrecondEvalStep {
                fiber_id: id,
                node_kind: "SurgicalIso",
                verdict: v,
                detail: format!("施写隔离({}:{})", zi_name, channel),
            });
            v
        }
        PrecondNode::CoverGlued { atlas_id } => {
            let v = match ctx.glued_atlases.get(atlas_id) {
                Some(true) => EpistemicVerdict::Ding,
                Some(false) => {
                    merge_physical(
                        out,
                        EpistemicVerdict::Bei,
                        Some(String::from("COVER_HOLONOMY_TWIST")),
                    );
                    EpistemicVerdict::Bei
                }
                None => {
                    out.que_subkind = Some(QueSubkind::FiberSplit);
                    merge_physical(
                        out,
                        EpistemicVerdict::Que,
                        Some(String::from("COVER_UNRESOLVED")),
                    );
                    EpistemicVerdict::Que
                }
            };
            out.eval_trace.push(PrecondEvalStep {
                fiber_id: id,
                node_kind: "CoverGlued",
                verdict: v,
                detail: format!("覆图册({})", atlas_id),
            });
            v
        }
        PrecondNode::YuanPermitted {
            stance_id,
            subject_slot: _,
            target_slot,
        } => {
            let target_name = ctx
                .objects
                .get(target_slot)
                .map(|o| o.name.clone())
                .unwrap_or_else(|| target_slot.clone());
            let violated = ctx.yuan_stances.iter().find(|s| {
                (stance_id.is_empty() || s.stance_id == *stance_id)
                    && s.forbidden_targets.contains(&target_name)
            });
            if let Some(st) = violated {
                // Strictly orthogonal: NEVER changes `out.physical_verdict` (`独 ⊭ 义`)!
                out.yuan_s3_alert = Some(YuanAlert {
                    stance_id: st.stance_id.clone(),
                    target_object: target_name.clone(),
                    note: st.text.clone(),
                });
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "YuanPermitted",
                    verdict: EpistemicVerdict::Ding,
                    detail: format!("物理通道无阻，独立触发愿[S3]告警({})", target_name),
                });
            } else {
                out.eval_trace.push(PrecondEvalStep {
                    fiber_id: id,
                    node_kind: "YuanPermitted",
                    verdict: EpistemicVerdict::Ding,
                    detail: format!("愿[S3]许可通过({})", target_name),
                });
            }
            // Normative guard never alters physical feasibility verdict.
            EpistemicVerdict::Ding
        }
        PrecondNode::All(children) => {
            // Evaluate all children without lossy short-circuiting so full trace is captured.
            let mut worst = EpistemicVerdict::Ding;
            for &ch in children {
                let cv = eval_node(dag, ch, ctx, out, depth + 1);
                if verdict_severity(cv) > verdict_severity(worst) {
                    worst = cv;
                }
            }
            out.eval_trace.push(PrecondEvalStep {
                fiber_id: id,
                node_kind: "All",
                verdict: worst,
                detail: format!("合({}项) -> {}", children.len(), worst.glyph()),
            });
            worst
        }
        PrecondNode::Any(children) => {
            if children.is_empty() {
                merge_physical(out, EpistemicVerdict::Bei, Some(String::from("EMPTY_ANY_BRANCH")));
                return EpistemicVerdict::Bei;
            }
            let mut best = EpistemicVerdict::Bei;
            for &ch in children {
                let mut branch_out = PrecondOutcome::top_ok(ch);
                let cv = eval_node(dag, ch, ctx, &mut branch_out, depth + 1);
                out.eval_trace.extend(branch_out.eval_trace);
                if out.yuan_s3_alert.is_none() && branch_out.yuan_s3_alert.is_some() {
                    out.yuan_s3_alert = branch_out.yuan_s3_alert;
                }
                if verdict_severity(cv) < verdict_severity(best) {
                    best = cv;
                    if best == EpistemicVerdict::Ding {
                        break;
                    }
                }
            }
            if best != EpistemicVerdict::Ding {
                merge_physical(out, best, Some(String::from("NO_SATISFIED_BRANCH")));
            }
            out.eval_trace.push(PrecondEvalStep {
                fiber_id: id,
                node_kind: "Any",
                verdict: best,
                detail: format!("分({}枝) -> {}", children.len(), best.glyph()),
            });
            best
        }
        PrecondNode::Refines { coarse, added } => {
            let v1 = eval_node(dag, *coarse, ctx, out, depth + 1);
            let v2 = eval_node(dag, *added, ctx, out, depth + 1);
            let worst = if verdict_severity(v2) > verdict_severity(v1) {
                v2
            } else {
                v1
            };
            out.eval_trace.push(PrecondEvalStep {
                fiber_id: id,
                node_kind: "Refines",
                verdict: worst,
                detail: format!(
                    "细化(粗#{} ∧ 增#{}) -> {}",
                    coarse.0,
                    added.0,
                    worst.glyph()
                ),
            });
            worst
        }
    }
}
