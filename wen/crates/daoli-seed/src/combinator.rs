//! Deterministic Combinator Algebra over `I × 临` (`LiveWorldState × FocusStack`).
//!
//! Unifies Classical Chinese & Wen 4.0 structural operators (`所 / 者 / 使·令 / 以·于 / 其 /
//! 零省略 / 倒装`) into a single deterministic `CombExpr` lowering + read-only evaluation pipeline.
//!
//! Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats, zero `Cell`/`RefCell`,
//! zero `&mut SessionSlab`, zero Cyc story-word hardcoding.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;
use crate::canon::{
    dao_anchor_for_glyph, EpistemicVerdict, InfoPolarity, StateRootSlot,
};
use crate::precond::{
    adjudicate_precond, FieldVal, ObjectVal, PrecondEvalCtx, PrecondNode, PrecondOutcome,
};
use crate::sealed_slab::{
    sealed_slab::ReadOnlyStateView, ChronicleRecord, ClaimRecord, DeltaChangeAccount,
    DeltaInfoAccount, DeltaPhiAccount, DomainSchema, LiveWorldState, MutationAtom, ProposedDelta,
    WriteFootprint,
};
use crate::yu_functor::{
    check_yu_boundary, propose_yu_action, resolve_yu_ledger_for_entity, YuActionKind,
    YuQueryOutcome, ERROR_YU_BEYOND_BOUND, LABEL_YU_BEYOND_BOUND,
};
use crate::zi_ripple::{ZiId, ZiUnit};

pub const ERROR_PRONOUN_AMBIG: &str = "E-WEN4-PRONOUN-AMBIG";

/// Atomic reserved multi-character compounds that longest-match must NEVER split on combinators.
pub const RESERVED_ATOMIC_COMPOUNDS: &[&str] = &[
    "执者",
    "盛水于器",
    "寄情于佩",
    "契合",
    "裂蕴",
    "闭蕴",
    "同蕴",
    "探蕴",
    "所求竭步",
    "立喻曰",
    "量容",
    "施喻",
    "不逾",
    "严不及",
    "合归",
    "合证",
    "升格为用",
    "良基秩",
    "退临",
];

// ============================================================================
// Attention Focus Stack `临` (`FocusStack`) — Resides in `GoalRoot`
// ============================================================================

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum FocusOrigin {
    QuantifierBinder, // 凡 / 有
    LocalLet,         // 令<x>为<e>
    ParamBinder,      // 入<x>属<D>
    ObjectDecl,       // 立定曰<x>，属<D>
    SuoImage,         // 所<V> pushed patient domain image
    ZheCarrier,       // <P>者 pushed compressed carrier
    MediatedResult,   // 以<inst><V><obj> / 令<dst>为<morph>于<src> / 施喻
}

impl FocusOrigin {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::QuantifierBinder => "QuantifierBinder",
            Self::LocalLet => "LocalLet",
            Self::ParamBinder => "ParamBinder",
            Self::ObjectDecl => "ObjectDecl",
            Self::SuoImage => "SuoImage",
            Self::ZheCarrier => "ZheCarrier",
            Self::MediatedResult => "MediatedResult",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FocusEntry {
    pub name: String,
    pub domain: String,
    /// Equal-weight ties within the same scope are preserved explicitly (NEVER broken by `order_idx`!).
    pub weight: u32,
    /// Lexical/sandbox scope nesting depth (innermost has highest `scope_depth`).
    pub scope_depth: u32,
    /// Monotonic introduction index (deterministic ordering ONLY, NEVER a tie-breaker!).
    pub order_idx: usize,
    pub origin: FocusOrigin,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FocusStack {
    pub frames: Vec<Vec<FocusEntry>>,
    pub next_order_idx: usize,
}

impl Default for FocusStack {
    fn default() -> Self {
        Self::new()
    }
}

impl FocusStack {
    pub fn new() -> Self {
        Self {
            frames: vec![Vec::new()],
            next_order_idx: 0,
        }
    }

    pub fn current_scope_depth(&self) -> u32 {
        self.frames.len().saturating_sub(1) as u32
    }

    pub fn push_frame(&mut self) {
        self.frames.push(Vec::new());
    }

    pub fn pop_frame(&mut self) -> Option<Vec<FocusEntry>> {
        if self.frames.len() > 1 {
            self.frames.pop()
        } else {
            None
        }
    }

    pub fn push_entry(&mut self, mut entry: FocusEntry) {
        if self.frames.is_empty() {
            self.frames.push(Vec::new());
        }
        entry.scope_depth = self.current_scope_depth();
        entry.order_idx = self.next_order_idx;
        self.next_order_idx = self.next_order_idx.saturating_add(1);
        if let Some(top) = self.frames.last_mut() {
            top.push(entry);
        }
    }

    /// Deterministic replay-exact entry push preserving explicit `scope_depth` & `order_idx`.
    pub fn push_entry_exact(&mut self, entry: FocusEntry) {
        while self.frames.len() <= entry.scope_depth as usize {
            self.frames.push(Vec::new());
        }
        if entry.order_idx >= self.next_order_idx {
            self.next_order_idx = entry.order_idx.saturating_add(1);
        }
        self.frames[entry.scope_depth as usize].push(entry);
    }

    pub fn pop_top_entry(&mut self) -> Option<FocusEntry> {
        for frame in self.frames.iter_mut().rev() {
            if let Some(e) = frame.pop() {
                return Some(e);
            }
        }
        None
    }

    pub fn total_entries(&self) -> usize {
        self.frames.iter().map(Vec::len).sum()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FocusResolution {
    Unique(FocusEntry),
    Missing,
    Ambiguous(Vec<FocusEntry>),
}

/// Structured event recorded in `DeltaChangeAccount.combinator_focus_events` (`SPEC.md` §4.3).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CombinatorFocusEvent {
    /// One of `"push" | "pop" | "resolve_unique" | "resolve_missing" | "resolve_ambiguous"`.
    pub action: String,
    pub origin: String,
    pub candidates: Vec<String>,
    pub resolved: Option<String>,
    pub scope_depth: u32,
    pub weight: u32,
}

impl CombinatorFocusEvent {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("action", V::String(self.action.clone())),
            ("origin", V::String(self.origin.clone())),
            (
                "candidates",
                V::Array(self.candidates.iter().cloned().map(V::String).collect()),
            ),
            (
                "resolved",
                match &self.resolved {
                    Some(r) => V::String(r.clone()),
                    None => V::Null,
                },
            ),
            ("scope_depth", V::number(self.scope_depth as usize)),
            ("weight", V::number(self.weight as usize)),
        ])
    }
}

/// Deterministic zero-guessing focus resolution over `临` (`SPEC.md` §2.2).
///
/// Rules:
/// 1. Filter visible entries by `domain_hint` and `field_hint` (checking declared domain schemas & objects).
/// 2. Partition matching candidates by `(scope_depth, weight)`.
/// 3. Let `top_candidates` be ALL distinct entries with `(scope_depth, weight) == max_key`.
/// 4. NEVER tie-break equal-(scope_depth, weight) candidates by `order_idx`!
pub fn resolve_focus(
    stack: &FocusStack,
    domain_hint: Option<&str>,
    field_hint: Option<&str>,
    domains: &BTreeMap<String, DomainSchema>,
    objects: &BTreeMap<String, ObjectVal>,
) -> FocusResolution {
    let mut best_by_name: BTreeMap<String, FocusEntry> = BTreeMap::new();

    for frame in &stack.frames {
        for entry in frame {
            if let Some(dh) = domain_hint {
                if !dh.is_empty() && entry.domain != dh {
                    continue;
                }
            }
            if let Some(fh) = field_hint {
                if !fh.is_empty() {
                    let obj_has = objects
                        .get(&entry.name)
                        .is_some_and(|o| o.fields.contains_key(fh));
                    let dom_schema = domains.get(&entry.domain);
                    let dom_has = dom_schema.is_some_and(|d| d.fields.iter().any(|f| f == fh));
                    let dom_known_nonempty = dom_schema.is_some_and(|d| !d.fields.is_empty());
                    let obj_known_nonempty = objects
                        .get(&entry.name)
                        .is_some_and(|o| !o.fields.is_empty());
                    if (dom_known_nonempty || obj_known_nonempty) && !obj_has && !dom_has {
                        continue;
                    }
                }
            }
            match best_by_name.get(&entry.name) {
                Some(prev)
                    if (prev.scope_depth, prev.weight, prev.order_idx)
                        >= (entry.scope_depth, entry.weight, entry.order_idx) => {}
                _ => {
                    best_by_name.insert(entry.name.clone(), entry.clone());
                }
            }
        }
    }

    if best_by_name.is_empty() {
        return FocusResolution::Missing;
    }

    let mut max_key: Option<(u32, u32)> = None;
    for e in best_by_name.values() {
        let key = (e.scope_depth, e.weight);
        if max_key.is_none_or(|m| key > m) {
            max_key = Some(key);
        }
    }
    let Some(mk) = max_key else {
        return FocusResolution::Missing;
    };

    let mut top: Vec<FocusEntry> = best_by_name
        .into_values()
        .filter(|e| (e.scope_depth, e.weight) == mk)
        .collect();
    top.sort_by(|a, b| a.order_idx.cmp(&b.order_idx).then_with(|| a.name.cmp(&b.name)));

    match top.len() {
        0 => FocusResolution::Missing,
        1 => FocusResolution::Unique(top.remove(0)),
        _ => FocusResolution::Ambiguous(top),
    }
}

/// Convenience wrapper for `resolve_focus` against an empty schema table (for direct unit tests).
pub fn resolve_focus_simple(
    stack: &FocusStack,
    domain_hint: Option<&str>,
    field_hint: Option<&str>,
) -> FocusResolution {
    let empty_domains = BTreeMap::new();
    let empty_objects = BTreeMap::new();
    resolve_focus(stack, domain_hint, field_hint, &empty_domains, &empty_objects)
}

// ============================================================================
// Canonical Combinator Algebra IR (`CombExpr`) — Exact Match with `SPEC.md` §2.3
// ============================================================================

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CombExpr {
    /// Atomic symbol / entity / constant (`x`)
    Atom(String),
    /// Field projection (`x之f`)
    FieldProj {
        base: Box<CombExpr>,
        field: String,
    },
    /// `其` anaphor resolved deterministically via `临`
    AnaphorQi {
        field_hint: Option<String>,
        domain_hint: Option<String>,
    },
    /// Declared-arity-driven zero ellipsis resolved via `临`
    ZeroEllipsis {
        expected_role: String,
        domain_hint: Option<String>,
    },
    /// 1. `所`: Adjoint transpose transforming verb/relation `V : S × O -> R` to patient image domain `Im(V)`
    SuoAdjoint {
        verb: Box<CombExpr>,
        agent: Option<Box<CombExpr>>,
    },
    /// 2. `者`: Subset compression condensing predicate fiber `P : X -> Prop` into subtype carrier `{x : X | P x}`
    ZheCompress {
        pred: Box<CombExpr>,
        carrier_hint: Option<String>,
    },
    /// 3. `使` / `令` (causative): Higher-order lift from static predicate/state into surgical intervention `施`
    CausativeLift {
        target: Box<CombExpr>,
        effect_pred: Box<CombExpr>,
    },
    /// 4. `以`: Curried instrument / mediator binding (`以<inst><verb><obj>`)
    InstrumentBind {
        instrument: Box<CombExpr>,
        verb: Box<CombExpr>,
        object: Option<Box<CombExpr>>,
    },
    /// 5. `于`: Carrier / channel / horizon field anchoring (`<expr>于<anchor>`)
    CarrierAnchor {
        expr: Box<CombExpr>,
        anchor: Box<CombExpr>,
    },
    /// 6. Explicit surgical intervention `施`
    SurgicalDo {
        op: Box<CombExpr>,
        args: Vec<(String, CombExpr)>,
    },
    /// 7. ANF local let (`令<name>为<val>`)
    LocalLet {
        name: String,
        value: Box<CombExpr>,
    },
    /// 8. Inversion / Role-permutation combinator (OVS / `唯X是V` / `X，Y V之` / `<Obj>所<V>`)
    RoleFlipApply {
        verb: Box<CombExpr>,
        patient_first: Box<CombExpr>,
        agent: Option<Box<CombExpr>>,
    },
    /// 9. First-class `喻` lax functor application
    YuApply {
        yu_name: String,
        source_arg: Box<CombExpr>,
        target_alias: Option<String>,
    },
    /// Sequential composition `f ; g` (`而` / `；`)
    Seq(Vec<CombExpr>),
}

// ============================================================================
// Deterministic Longest-Match Lowering (`lower_to_comb_expr`)
// ============================================================================

fn trim_clause(s: &str) -> &str {
    s.trim()
        .trim_end_matches(&['。', '；', '，', '：', '？', '！'][..])
        .trim()
}

fn is_atomic_registered_symbol(s: &str, world: &LiveWorldState) -> bool {
    if RESERVED_ATOMIC_COMPOUNDS.contains(&s) {
        return true;
    }
    world.domains.contains_key(s)
        || world.objects.contains_key(s)
        || world.operators.contains_key(s)
        || world.yu_ledgers.contains_key(s)
        || world.windows.contains_key(s)
        || world.bridges.iter().any(|b| b.name == s)
        || world.zi_index.get_by_name(s).is_some()
}

/// The first name in `expr` that nothing in the text declared, if any.
pub fn undeclared_name(expr: &CombExpr, world: &LiveWorldState) -> Option<String> {
    let known = |s: &str| {
        is_atomic_registered_symbol(s, world)
            || world.domains.values().any(|d| d.fields.iter().any(|f| f == s))
            || world.focus_stack.frames.iter().flatten().any(|e| e.name == s)
    };
    let atom = |s: &str| (!known(s)).then(|| s.to_string());
    let sub = |e: &CombExpr| undeclared_name(e, world);
    let opt = |e: &Option<Box<CombExpr>>| e.as_deref().and_then(sub);
    match expr {
        CombExpr::Atom(s) => atom(s),
        CombExpr::FieldProj { base, field } => sub(base).or_else(|| {
            let CombExpr::Atom(b) = base.as_ref() else {
                return atom(field);
            };
            let Some(obj) = world.objects.get(b) else {
                return atom(field);
            };
            let has = obj.fields.contains_key(field)
                || world
                    .domains
                    .get(&obj.domain)
                    .is_some_and(|d| d.fields.iter().any(|f| f == field));
            // An alias made by `令` has no schema of its own to look in.
            let open = !world.domains.contains_key(&obj.domain);
            (!has && !(open && known(field))).then(|| format!("{}之{}", b, field))
        }),
        CombExpr::AnaphorQi { .. } | CombExpr::ZeroEllipsis { .. } => None,
        CombExpr::SuoAdjoint { verb, agent } => sub(verb).or_else(|| opt(agent)),
        CombExpr::ZheCompress { pred, .. } => sub(pred),
        CombExpr::CausativeLift { target, effect_pred } => sub(target).or_else(|| sub(effect_pred)),
        // The verb may join with its object into one operator name, so ask about both together.
        CombExpr::InstrumentBind { instrument, verb, object } => sub(instrument).or_else(|| {
            let v = atom_name(verb);
            let joined = object.as_deref().map(|o| format!("{}{}", v, atom_name(o)));
            if joined.is_some_and(|j| world.operators.contains_key(&j)) {
                return None;
            }
            sub(verb).or_else(|| opt(object))
        }),
        CombExpr::CarrierAnchor { expr, anchor } => {
            let inner = match expr.as_ref() {
                CombExpr::Atom(s) if s == "施" => None,
                e => sub(e),
            };
            inner.or_else(|| sub(anchor))
        }
        CombExpr::SurgicalDo { op, args } => {
            sub(op).or_else(|| args.iter().find_map(|(_, a)| sub(a)))
        }
        // The name is new here; a number needs no declaration.
        CombExpr::LocalLet { value, .. } => match value.as_ref() {
            CombExpr::Atom(s) if crate::live_engine::is_cn_number(s) => None,
            v => sub(v),
        },
        CombExpr::RoleFlipApply { verb, patient_first, agent } => {
            sub(verb).or_else(|| sub(patient_first)).or_else(|| opt(agent))
        }
        CombExpr::YuApply { source_arg, .. } => sub(source_arg),
        CombExpr::Seq(steps) => steps.iter().find_map(sub),
    }
}

fn collect_registered_symbols(world: &LiveWorldState) -> Vec<String> {
    let mut set = BTreeSet::new();
    for k in world.domains.keys() {
        set.insert(k.clone());
    }
    for k in world.objects.keys() {
        set.insert(k.clone());
    }
    for k in world.operators.keys() {
        set.insert(k.clone());
    }
    for k in world.yu_ledgers.keys() {
        set.insert(k.clone());
    }
    for b in &world.bridges {
        set.insert(b.name.clone());
    }
    for u in world.zi_index.units.values() {
        set.insert(u.name.clone());
    }
    for frame in &world.focus_stack.frames {
        for e in frame {
            set.insert(e.name.clone());
        }
    }
    let mut list: Vec<String> = set.into_iter().filter(|x| !x.is_empty()).collect();
    list.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    list
}

fn is_existential_shi_clause(s: &str) -> bool {
    if s.starts_with('有') && s.contains('属') && s.contains('使') {
        return true;
    }
    if s.starts_with('谓') && s.contains('使') {
        return true;
    }
    if s.contains("非有") && s.contains('属') && s.contains('使') {
        return true;
    }
    false
}

/// Deterministically lower a Wen 4.0 expression or clause into `CombExpr` using longest-match
/// over `world` symbol tables (`SPEC.md` §2.4). Zero heuristic guessing, zero Cyc dictionaries.
pub fn lower_to_comb_expr(input: &str, view: &ReadOnlyStateView<'_>) -> CombExpr {
    lower_inner(input, view.world(), 0)
}

fn lower_inner(input: &str, world: &LiveWorldState, depth: usize) -> CombExpr {
    let s = trim_clause(input);
    if s.is_empty() || depth > 24 {
        return CombExpr::Atom(s.to_string());
    }

    // Rule 0: Longest-match atomic registered symbol or reserved compound — NEVER split!
    if is_atomic_registered_symbol(s, world) {
        // Check arity-driven ZeroEllipsis ONLY when `s` is a bare registered operator with arity >= 1!
        if let Some(op_def) = world.operators.get(s) {
            if !op_def.params.is_empty() {
                let args = op_def
                    .params
                    .iter()
                    .map(|(slot, dom)| {
                        (
                            slot.clone(),
                            CombExpr::ZeroEllipsis {
                                expected_role: slot.clone(),
                                domain_hint: Some(dom.clone()),
                            },
                        )
                    })
                    .collect();
                return CombExpr::SurgicalDo {
                    op: Box::new(CombExpr::Atom(s.to_string())),
                    args,
                };
            }
        }
        return CombExpr::Atom(s.to_string());
    }

    // Rule 0b: Preserve existential/purpose `使` (e.g. `有<x>属<T>使<P>` / `谓...使<P>`)
    if is_existential_shi_clause(s) {
        return CombExpr::Atom(s.to_string());
    }

    // Rule 1: `施喻<yu_name>于<src>[为<alias>]`
    if let Some(rest) = s.strip_prefix("施喻") {
        let mut matched_yu: Option<(String, &str)> = world
            .yu_ledgers
            .keys()
            .filter_map(|yn| {
                let pref = format!("{}于", yn);
                rest.strip_prefix(&pref).map(|after| (yn.clone(), after))
            })
            .max_by_key(|(yn, _)| yn.len());
        if matched_yu.is_none() {
            if let Some((yn, after)) = rest.split_once('于') {
                matched_yu = Some((trim_clause(yn).to_string(), after));
            }
        }
        if let Some((yu_name, after)) = matched_yu {
            let (src_s, alias_opt) = match after.split_once('为') {
                Some((src, al)) => (trim_clause(src), Some(trim_clause(al).to_string())),
                None => (trim_clause(after), None),
            };
            return CombExpr::YuApply {
                yu_name,
                source_arg: Box::new(lower_inner(src_s, world, depth + 1)),
                target_alias: alias_opt,
            };
        }
    }

    // Rule 2: `令<Name>为<Rhs>` (ANF local let vs `YuApply` vs bridge) vs causative `令<Target><Pred>`
    if let Some(rest) = s.strip_prefix('令') {
        if let Some((name_s, rhs_s)) = rest.split_once('为') {
            let name = trim_clause(name_s).to_string();
            let rhs = trim_clause(rhs_s);
            if !name.is_empty() && !rhs.is_empty() {
                // Check `令<Name>为<yu_name>喻<src>` strictly by longest-match against registered `yu_ledgers`
                // (never split an object name containing `喻` like `申喻1`!).
                let matched_yu = world
                    .yu_ledgers
                    .keys()
                    .filter_map(|yn| {
                        let pref = format!("{}喻", yn);
                        rhs.strip_prefix(&pref)
                            .map(|src| (yn.clone(), trim_clause(src)))
                    })
                    .max_by_key(|(yn, _)| yn.len());
                if let Some((yu_name, src)) = matched_yu {
                    return CombExpr::YuApply {
                        yu_name,
                        source_arg: Box::new(lower_inner(src, world, depth + 1)),
                        target_alias: Some(name),
                    };
                }
                return CombExpr::LocalLet {
                    name,
                    value: Box::new(lower_inner(rhs, world, depth + 1)),
                };
            }
        } else if !rest.is_empty() {
            if let Some((target, pred)) = split_causative_target_pred(rest, world) {
                return CombExpr::CausativeLift {
                    target: Box::new(lower_inner(target, world, depth + 1)),
                    effect_pred: Box::new(lower_inner(pred, world, depth + 1)),
                };
            }
        }
    }

    // Rule 3: Causative `使<Target><Pred>`
    if let Some(rest) = s.strip_prefix('使') {
        if !rest.is_empty() {
            if let Some((target, pred)) = split_causative_target_pred(rest, world) {
                return CombExpr::CausativeLift {
                    target: Box::new(lower_inner(target, world, depth + 1)),
                    effect_pred: Box::new(lower_inner(pred, world, depth + 1)),
                };
            }
        }
    }

    // Rule 4: Classical Chinese OVS inversions (`唯<P>是<V>`, `<P>，<A><V>之`)
    if let Some(after_wei) = s.strip_prefix('唯') {
        if let Some((patient_s, verb_s)) = after_wei.split_once('是') {
            let pat = trim_clause(patient_s);
            let vrb = trim_clause(verb_s);
            if !pat.is_empty() && !vrb.is_empty() {
                return CombExpr::RoleFlipApply {
                    verb: Box::new(CombExpr::Atom(vrb.to_string())),
                    patient_first: Box::new(lower_inner(pat, world, depth + 1)),
                    agent: None,
                };
            }
        }
    }
    if let Some(before_zhi) = s.strip_suffix('之') {
        if let Some((patient_s, agent_verb_s)) = before_zhi.split_once('，') {
            let pat = trim_clause(patient_s);
            let av = trim_clause(agent_verb_s);
            if !pat.is_empty() && !av.is_empty() {
                if let Some((agent_s, verb_s)) = split_agent_verb(av, world) {
                    return CombExpr::RoleFlipApply {
                        verb: Box::new(CombExpr::Atom(verb_s.to_string())),
                        patient_first: Box::new(lower_inner(pat, world, depth + 1)),
                        agent: Some(Box::new(lower_inner(agent_s, world, depth + 1))),
                    };
                }
            }
        }
    }

    // Rule 5: Sequential composition on `；` or `而` (outside quotes)
    if let Some(parts) = split_top_level_seq(s) {
        return CombExpr::Seq(
            parts
                .into_iter()
                .map(|p| lower_inner(p, world, depth + 1))
                .collect(),
        );
    }

    // Rule 6: Explicit `施<op>以<a1>与<a2>` (with arity-driven `ZeroEllipsis`) or `施于<anchor>`
    if let Some(after_shi) = s.strip_prefix('施') {
        if let Some(after_yu) = after_shi.strip_prefix('于') {
            return CombExpr::CarrierAnchor {
                expr: Box::new(CombExpr::Atom(String::from("施"))),
                anchor: Box::new(lower_inner(after_yu, world, depth + 1)),
            };
        }
        if let Some((op_s, args_s)) = after_shi.split_once('以') {
            let op_name = trim_clause(op_s);
            let explicit_args: Vec<&str> = args_s
                .split('与')
                .map(trim_clause)
                .filter(|x| !x.is_empty())
                .collect();
            let mut bound = Vec::new();
            if let Some(op_def) = world.operators.get(op_name) {
                for (i, (slot, dom)) in op_def.params.iter().enumerate() {
                    if let Some(&arg_raw) = explicit_args.get(i) {
                        bound.push((slot.clone(), lower_inner(arg_raw, world, depth + 1)));
                    } else {
                        // Deterministic arity-driven ZeroEllipsis!
                        bound.push((
                            slot.clone(),
                            CombExpr::ZeroEllipsis {
                                expected_role: slot.clone(),
                                domain_hint: Some(dom.clone()),
                            },
                        ));
                    }
                }
            } else {
                for (i, &arg_raw) in explicit_args.iter().enumerate() {
                    bound.push((
                        format!("参{}", i),
                        lower_inner(arg_raw, world, depth + 1),
                    ));
                }
            }
            return CombExpr::SurgicalDo {
                op: Box::new(CombExpr::Atom(op_name.to_string())),
                args: bound,
            };
        }
    }

    // Rule 7: `以<Inst><Verb><Obj>` (curried instrument / mediator binding)
    if let Some(rest) = s.strip_prefix('以') {
        if !rest.is_empty() {
            if let Some((inst, verb, obj_opt)) = split_yi_inst_verb_obj(rest, world) {
                return CombExpr::InstrumentBind {
                    instrument: Box::new(lower_inner(inst, world, depth + 1)),
                    verb: Box::new(CombExpr::Atom(verb.to_string())),
                    object: obj_opt.map(|o| Box::new(lower_inner(o, world, depth + 1))),
                };
            }
        }
    }

    // Rule 8: `者` (predicate fiber subset compression `<Pred>者` / `所<V>者`)
    if let Some(pred_s) = s.strip_suffix('者') {
        let pred_t = trim_clause(pred_s);
        if !pred_t.is_empty() {
            let carrier_hint = world
                .operators
                .get(pred_t)
                .and_then(|op| op.params.first().map(|(_, d)| d.clone()))
                .or_else(|| {
                    world
                        .bridges
                        .iter()
                        .find(|b| b.name == pred_t)
                        .map(|b| b.src_domain.clone())
                });
            return CombExpr::ZheCompress {
                pred: Box::new(lower_inner(pred_t, world, depth + 1)),
                carrier_hint,
            };
        }
    }

    // Rule 9: `所` (adjoint transpose `所<V>` / `<Agent>所<V>` / patient-fronted `<Obj>所<V>`)
    if let Some(verb_s) = s.strip_prefix('所') {
        let v = trim_clause(verb_s);
        if !v.is_empty() {
            return CombExpr::SuoAdjoint {
                verb: Box::new(CombExpr::Atom(v.to_string())),
                agent: None,
            };
        }
    }
    if let Some((lhs_s, rhs_s)) = s.split_once('所') {
        let lhs = trim_clause(lhs_s);
        let rhs = trim_clause(rhs_s);
        if !lhs.is_empty() && !rhs.is_empty() {
            // Type-driven distinction between OVS `<Patient>所<Verb>` and `<Agent>所<Verb>`:
            // If `lhs` is an object whose domain matches the 2nd param (patient) of `rhs`
            // and NOT the 1st param (agent), lower to `RoleFlipApply`; else `SuoAdjoint`.
            let is_patient_fronted = world.operators.get(rhs).is_some_and(|op| {
                if op.params.len() >= 2 {
                    if let Some(obj) = world.objects.get(lhs) {
                        return obj.domain == op.params[1].1 && obj.domain != op.params[0].1;
                    }
                }
                false
            });
            if is_patient_fronted {
                return CombExpr::RoleFlipApply {
                    verb: Box::new(CombExpr::Atom(rhs.to_string())),
                    patient_first: Box::new(lower_inner(lhs, world, depth + 1)),
                    agent: None,
                };
            }
            return CombExpr::SuoAdjoint {
                verb: Box::new(CombExpr::Atom(rhs.to_string())),
                agent: Some(Box::new(lower_inner(lhs, world, depth + 1))),
            };
        }
    }

    // Rule 10: `于` carrier / channel anchoring (`<Expr>于<Anchor>`) — longest-match safe!
    if let Some((expr_s, anchor_s)) = split_carrier_anchor_yu(s, world) {
        return CombExpr::CarrierAnchor {
            expr: Box::new(lower_inner(expr_s, world, depth + 1)),
            anchor: Box::new(lower_inner(anchor_s, world, depth + 1)),
        };
    }

    // Rule 11: Transitive-causative verb-object pattern (`<Verb>其<Field>` e.g. `绝其粮道`,
    // `<Verb>其之<Field>`, `<Verb><Obj>之<Field>` e.g. `绝赵军之日补`)
    if let Some(causative) = try_lower_transitive_causative(s, world, depth) {
        return causative;
    }

    // Rule 12: `其` and field projection `之`
    if s == "其" {
        return CombExpr::AnaphorQi {
            field_hint: None,
            domain_hint: None,
        };
    }
    if let Some(field_s) = s.strip_prefix("其之") {
        let fl = trim_clause(field_s);
        if !fl.is_empty() {
            return CombExpr::FieldProj {
                base: Box::new(CombExpr::AnaphorQi {
                    field_hint: Some(fl.to_string()),
                    domain_hint: None,
                }),
                field: fl.to_string(),
            };
        }
    }
    if let Some(field_s) = s.strip_prefix('其') {
        let fl = trim_clause(field_s);
        if !fl.is_empty() && !fl.contains('之') {
            return CombExpr::FieldProj {
                base: Box::new(CombExpr::AnaphorQi {
                    field_hint: Some(fl.to_string()),
                    domain_hint: None,
                }),
                field: fl.to_string(),
            };
        }
    }
    if let Some((base_s, field_s)) = s.rsplit_once('之') {
        let base_t = trim_clause(base_s);
        let field_t = trim_clause(field_s);
        if !base_t.is_empty() && !field_t.is_empty() {
            return CombExpr::FieldProj {
                base: Box::new(lower_inner(base_t, world, depth + 1)),
                field: field_t.to_string(),
            };
        }
    }

    CombExpr::Atom(s.to_string())
}

fn split_top_level_seq(s: &str) -> Option<Vec<&str>> {
    // Split on `；` or `而` outside `「...」`
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut quote_depth = 0usize;
    let mut i = 0usize;
    while i < s.len() {
        let ch = s[i..].chars().next().unwrap();
        if ch == '「' {
            quote_depth += 1;
        } else if ch == '」' {
            quote_depth = quote_depth.saturating_sub(1);
        } else if quote_depth == 0 && (ch == '；' || ch == '而') {
            let seg = trim_clause(&s[start..i]);
            if !seg.is_empty() {
                parts.push(seg);
            }
            start = i + ch.len_utf8();
        }
        i += ch.len_utf8();
    }
    if parts.is_empty() {
        return None;
    }
    let tail = trim_clause(&s[start..]);
    if !tail.is_empty() {
        parts.push(tail);
    }
    if parts.len() >= 2 {
        Some(parts)
    } else {
        None
    }
}

fn split_causative_target_pred<'a>(rest: &'a str, world: &LiveWorldState) -> Option<(&'a str, &'a str)> {
    // 1. If `rest` starts with `其之<field><pred>` or `<sym>之<field><pred>`
    let syms = collect_registered_symbols(world);
    for sym in &syms {
        if let Some(after) = rest.strip_prefix(sym.as_str()) {
            if let Some(after_zhi) = after.strip_prefix('之') {
                // Match known field of `sym`'s domain
                let dom_fields: Vec<&str> = world
                    .objects
                    .get(sym.as_str())
                    .and_then(|o| world.domains.get(&o.domain))
                    .map(|d| d.fields.iter().map(String::as_str).collect())
                    .unwrap_or_default();
                for f in dom_fields {
                    if let Some(pred) = after_zhi.strip_prefix(f) {
                        if !pred.is_empty() {
                            let target_len = sym.len() + '之'.len_utf8() + f.len();
                            return Some((&rest[..target_len], pred));
                        }
                    }
                }
            }
            if !after.is_empty() {
                return Some((&rest[..sym.len()], after));
            }
        }
    }
    // 2. Match registered operator suffix as `<pred>`
    let mut ops: Vec<&str> = world.operators.keys().map(String::as_str).collect();
    sort_longest_first(&mut ops);
    for op in ops {
        if let Some(target) = rest.strip_suffix(op) {
            if !target.is_empty() {
                return Some((target, &rest[target.len()..]));
            }
        }
    }
    // 3. Fallback: split last char as predicate if multi-char (deterministic, zero guessing)
    let char_count = rest.chars().count();
    if char_count >= 2 {
        let split_byte = rest
            .char_indices()
            .nth(char_count - 1)
            .map(|(idx, _)| idx)?;
        return Some((&rest[..split_byte], &rest[split_byte..]));
    }
    None
}

/// Longest name first, equal lengths in alphabetical order. One shared function on purpose:
/// every separate `sort_by` closure adds its own copy of the sort to the wasm.
pub(crate) fn sort_longest_first(names: &mut [&str]) {
    names.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
}

fn split_agent_verb<'a>(av: &'a str, world: &LiveWorldState) -> Option<(&'a str, &'a str)> {
    // 1. Match registered operator suffix (longest first)
    let mut ops: Vec<&str> = world.operators.keys().map(String::as_str).collect();
    sort_longest_first(&mut ops);
    for op in ops {
        if let Some(ag) = av.strip_suffix(op) {
            if !ag.is_empty() {
                return Some((ag, &av[ag.len()..]));
            }
        }
    }
    // 2. Match registered symbol prefix as agent (longest first)
    for sym in collect_registered_symbols(world) {
        if let Some(vrb) = av.strip_prefix(sym.as_str()) {
            if !vrb.is_empty() {
                return Some((&av[..sym.len()], vrb));
            }
        }
    }
    // 3. Deterministic char split (last char = verb)
    let n = av.chars().count();
    if n >= 2 {
        let idx = av.char_indices().nth(n - 1).map(|(i, _)| i)?;
        return Some((&av[..idx], &av[idx..]));
    }
    None
}

fn split_yi_inst_verb_obj<'a>(
    rest: &'a str,
    world: &LiveWorldState,
) -> Option<(&'a str, &'a str, Option<&'a str>)> {
    // 1. Prefer longest registered operator/bridge `verb` occurring strictly after non-empty `inst`
    let mut verb_cands: Vec<&str> = world
        .operators
        .keys()
        .map(String::as_str)
        .chain(world.bridges.iter().map(|b| b.name.as_str()))
        .collect();
    sort_longest_first(&mut verb_cands);

    let syms = collect_registered_symbols(world);

    // Check if `rest` starts with a known symbol `inst` followed by a known `verb`
    for sym in &syms {
        if let Some(after_inst) = rest.strip_prefix(sym.as_str()) {
            if after_inst.is_empty() {
                continue;
            }
            for &vc in &verb_cands {
                if let Some(after_verb) = after_inst.strip_prefix(vc) {
                    let obj = if after_verb.is_empty() {
                        None
                    } else {
                        Some(after_verb)
                    };
                    return Some((&rest[..sym.len()], &after_inst[..vc.len()], obj));
                }
            }
        }
    }

    // Check any known `verb` inside `rest` with non-empty prefix `inst`
    for &vc in &verb_cands {
        if let Some(pos) = rest.find(vc) {
            if pos > 0 {
                let inst = &rest[..pos];
                let after = &rest[pos + vc.len()..];
                let obj = if after.is_empty() { None } else { Some(after) };
                return Some((inst, &rest[pos..pos + vc.len()], obj));
            }
        }
    }

    // Check if `rest` starts with a known `inst` and ends with a known `obj`
    for sym in &syms {
        if let Some(after_inst) = rest.strip_prefix(sym.as_str()) {
            for obj_sym in &syms {
                if let Some(verb_mid) = after_inst.strip_suffix(obj_sym.as_str()) {
                    if !verb_mid.is_empty() {
                        return Some((
                            &rest[..sym.len()],
                            verb_mid,
                            Some(&after_inst[verb_mid.len()..]),
                        ));
                    }
                }
            }
            if !after_inst.is_empty() {
                let mut chs = after_inst.char_indices();
                let _ = chs.next();
                if let Some((v_end, _)) = chs.next() {
                    return Some((&rest[..sym.len()], &after_inst[..v_end], Some(&after_inst[v_end..])));
                }
                return Some((&rest[..sym.len()], after_inst, None));
            }
        }
    }

    // Deterministic structural fallback for 3+ char clauses (`以<1-char inst><1-char verb><obj>`)
    let indices: Vec<(usize, char)> = rest.char_indices().collect();
    if indices.len() >= 3 {
        let i1 = indices[1].0;
        let i2 = indices[2].0;
        return Some((&rest[..i1], &rest[i1..i2], Some(&rest[i2..])));
    } else if indices.len() == 2 {
        let i1 = indices[1].0;
        return Some((&rest[..i1], &rest[i1..], None));
    }
    None
}

fn split_carrier_anchor_yu<'a>(s: &'a str, world: &LiveWorldState) -> Option<(&'a str, &'a str)> {
    // Longest-match: never split inside a registered bridge/operator/domain name containing `于`
    let mut known_with_yu: Vec<&str> = world
        .bridges
        .iter()
        .map(|b| b.name.as_str())
        .chain(world.operators.keys().map(String::as_str))
        .chain(RESERVED_ATOMIC_COMPOUNDS.iter().copied())
        .filter(|n| n.contains('于'))
        .collect();
    known_with_yu.sort_by(|a, b| b.len().cmp(&a.len()));

    for kw in known_with_yu {
        if let Some(after) = s.strip_prefix(kw) {
            if let Some(anchor) = after.strip_prefix('于') {
                if !anchor.is_empty() {
                    return Some((&s[..kw.len()], anchor));
                }
            }
        }
    }
    if let Some((lhs, rhs)) = s.rsplit_once('于') {
        let l = trim_clause(lhs);
        let r = trim_clause(rhs);
        if !l.is_empty() && !r.is_empty() {
            return Some((l, r));
        }
    }
    None
}

fn try_lower_transitive_causative(
    s: &str,
    world: &LiveWorldState,
    depth: usize,
) -> Option<CombExpr> {
    // Pattern A: `<verb>其之<field>` or `<verb>其<field>` (e.g. `绝其粮道`)
    if let Some((verb_s, after_qi)) = s.split_once('其') {
        let v = trim_clause(verb_s);
        let after = trim_clause(after_qi);
        let field = after.strip_prefix('之').unwrap_or(after);
        if !v.is_empty() && !field.is_empty() && !v.contains('，') && !v.contains('若') && !v.contains('凡') {
            return Some(CombExpr::SurgicalDo {
                op: Box::new(CombExpr::CausativeLift {
                    target: Box::new(CombExpr::FieldProj {
                        base: Box::new(CombExpr::AnaphorQi {
                            field_hint: Some(field.to_string()),
                            domain_hint: None,
                        }),
                        field: field.to_string(),
                    }),
                    effect_pred: Box::new(CombExpr::Atom(v.to_string())),
                }),
                args: Vec::new(),
            });
        }
    }

    // Pattern B: `<verb><registered_entity>之<field>` (e.g. `绝赵军之日补`)
    if let Some((lhs, field_s)) = s.rsplit_once('之') {
        let field = trim_clause(field_s);
        if !field.is_empty() {
            for sym in collect_registered_symbols(world) {
                if let Some(verb_s) = lhs.strip_suffix(sym.as_str()) {
                    let v = trim_clause(verb_s);
                    if !v.is_empty() && !v.contains('，') && !v.contains('若') && !v.contains('凡') {
                        return Some(CombExpr::SurgicalDo {
                            op: Box::new(CombExpr::CausativeLift {
                                target: Box::new(CombExpr::FieldProj {
                                    base: Box::new(lower_inner(&sym, world, depth + 1)),
                                    field: field.to_string(),
                                }),
                                effect_pred: Box::new(CombExpr::Atom(v.to_string())),
                            }),
                            args: Vec::new(),
                        });
                    }
                }
            }
        }
    }

    None
}

// ============================================================================
// Pure Read-Only Combinator Evaluation (`&ReadOnlyStateView<'_>` -> `ProposedDelta`)
// ============================================================================

fn atom_name(expr: &CombExpr) -> String {
    match expr {
        CombExpr::Atom(s) => s.clone(),
        CombExpr::FieldProj { base, field } => format!("{}之{}", atom_name(base), field),
        CombExpr::SuoAdjoint { verb, agent } => match agent {
            Some(a) => format!("{}所{}", atom_name(a), atom_name(verb)),
            None => format!("所{}", atom_name(verb)),
        },
        CombExpr::ZheCompress { pred, .. } => format!("{}者", atom_name(pred)),
        CombExpr::AnaphorQi { .. } => String::from("其"),
        CombExpr::ZeroEllipsis { expected_role, .. } => format!("省({})", expected_role),
        _ => String::from("组合式"),
    }
}

fn find_yu_tag_in_expr(world: &LiveWorldState, expr: &CombExpr) -> Option<String> {
    match expr {
        CombExpr::Atom(s) => resolve_yu_ledger_for_entity(world, s).map(|l| l.yu_name.clone()),
        CombExpr::FieldProj { base, .. } => find_yu_tag_in_expr(world, base),
        CombExpr::SuoAdjoint { verb, agent } => agent
            .as_deref()
            .and_then(|a| find_yu_tag_in_expr(world, a))
            .or_else(|| find_yu_tag_in_expr(world, verb)),
        CombExpr::ZheCompress { pred, carrier_hint } => find_yu_tag_in_expr(world, pred).or_else(|| {
            carrier_hint
                .as_deref()
                .and_then(|c| resolve_yu_ledger_for_entity(world, c).map(|l| l.yu_name.clone()))
        }),
        CombExpr::InstrumentBind { instrument, object, .. } => object
            .as_deref()
            .and_then(|o| find_yu_tag_in_expr(world, o))
            .or_else(|| find_yu_tag_in_expr(world, instrument)),
        CombExpr::CarrierAnchor { expr, anchor } => {
            find_yu_tag_in_expr(world, expr).or_else(|| find_yu_tag_in_expr(world, anchor))
        }
        CombExpr::LocalLet { value, .. } => find_yu_tag_in_expr(world, value),
        CombExpr::YuApply { yu_name, .. } => Some(yu_name.clone()),
        _ => None,
    }
}

fn resolve_expr_to_entity(
    expr: &CombExpr,
    world: &LiveWorldState,
    events: &mut Vec<CombinatorFocusEvent>,
) -> Result<(String, Option<String>), (String, Vec<String>)> {
    match expr {
        CombExpr::Atom(s) => Ok((s.clone(), None)),
        CombExpr::FieldProj { base, field } => {
            let (ent, _) = resolve_expr_to_entity(base, world, events)?;
            Ok((ent, Some(field.clone())))
        }
        CombExpr::AnaphorQi {
            field_hint,
            domain_hint,
        } => {
            let res = resolve_focus(
                &world.focus_stack,
                domain_hint.as_deref(),
                field_hint.as_deref(),
                &world.domains,
                &world.objects,
            );
            match res {
                FocusResolution::Unique(e) => {
                    events.push(CombinatorFocusEvent {
                        action: String::from("resolve_unique"),
                        origin: String::from(e.origin.as_str()),
                        candidates: vec![e.name.clone()],
                        resolved: Some(e.name.clone()),
                        scope_depth: e.scope_depth,
                        weight: e.weight,
                    });
                    Ok((e.name, field_hint.clone()))
                }
                FocusResolution::Missing => {
                    events.push(CombinatorFocusEvent {
                        action: String::from("resolve_missing"),
                        origin: String::from("AnaphorQi"),
                        candidates: Vec::new(),
                        resolved: None,
                        scope_depth: world.focus_stack.current_scope_depth(),
                        weight: 0,
                    });
                    Err((String::from(ERROR_PRONOUN_AMBIG), Vec::new()))
                }
                FocusResolution::Ambiguous(cands) => {
                    let names: Vec<String> = cands.iter().map(|c| c.name.clone()).collect();
                    let sd = cands[0].scope_depth;
                    let w = cands[0].weight;
                    events.push(CombinatorFocusEvent {
                        action: String::from("resolve_ambiguous"),
                        origin: String::from("AnaphorQi"),
                        candidates: names.clone(),
                        resolved: None,
                        scope_depth: sd,
                        weight: w,
                    });
                    Err((String::from(ERROR_PRONOUN_AMBIG), names))
                }
            }
        }
        CombExpr::ZeroEllipsis {
            expected_role: _,
            domain_hint,
        } => {
            let res = resolve_focus(
                &world.focus_stack,
                domain_hint.as_deref(),
                None,
                &world.domains,
                &world.objects,
            );
            match res {
                FocusResolution::Unique(e) => {
                    events.push(CombinatorFocusEvent {
                        action: String::from("resolve_unique"),
                        origin: String::from(e.origin.as_str()),
                        candidates: vec![e.name.clone()],
                        resolved: Some(e.name.clone()),
                        scope_depth: e.scope_depth,
                        weight: e.weight,
                    });
                    Ok((e.name, None))
                }
                FocusResolution::Missing => {
                    events.push(CombinatorFocusEvent {
                        action: String::from("resolve_missing"),
                        origin: String::from("ZeroEllipsis"),
                        candidates: Vec::new(),
                        resolved: None,
                        scope_depth: world.focus_stack.current_scope_depth(),
                        weight: 0,
                    });
                    Err((String::from(ERROR_PRONOUN_AMBIG), Vec::new()))
                }
                FocusResolution::Ambiguous(cands) => {
                    let names: Vec<String> = cands.iter().map(|c| c.name.clone()).collect();
                    let sd = cands[0].scope_depth;
                    let w = cands[0].weight;
                    events.push(CombinatorFocusEvent {
                        action: String::from("resolve_ambiguous"),
                        origin: String::from("ZeroEllipsis"),
                        candidates: names.clone(),
                        resolved: None,
                        scope_depth: sd,
                        weight: w,
                    });
                    Err((String::from(ERROR_PRONOUN_AMBIG), names))
                }
            }
        }
        _ => Ok((atom_name(expr), None)),
    }
}

fn make_pronoun_ambig_delta(
    glyph: &str,
    span: (usize, usize),
    pre_digest64: u64,
    view: &ReadOnlyStateView<'_>,
    err_code: String,
    cands: Vec<String>,
    events: Vec<CombinatorFocusEvent>,
) -> ProposedDelta {
    let world = view.world();
    let wall_before = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();
    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: String::from("Comb.FocusResolve(缺)"),
        dao_anchor: String::from(dao_anchor_for_glyph("其")),
        pre_digest64,
        polarity: InfoPolarity::ShockConflict,
        verdict: EpistemicVerdict::Que,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
        mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
            id: format!("临解歧@{}", span.0),
            verdict: EpistemicVerdict::Que,
            detail: format!("临焦点栈零猜测失败: {} 候选={:?}", err_code, cands),
            fiber_split_pair: None,
        })],
        delta_phi: DeltaPhiAccount::default(),
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            error_code: Some(err_code),
            pronoun_candidates: cands,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    }
}

fn make_yu_violation_delta(
    span: (usize, usize),
    pre_digest64: u64,
    view: &ReadOnlyStateView<'_>,
    violation: crate::yu_functor::YuBoundaryViolation,
    events: Vec<CombinatorFocusEvent>,
) -> ProposedDelta {
    let world = view.world();
    let wall_before = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();
    let ledger_opt = resolve_yu_ledger_for_entity(world, &violation.target_entity).cloned();
    ProposedDelta {
        glyph: String::from("喻"),
        utf8_span: span,
        operator_kind: String::from("L1.YuBeyondBound(喻逾其界)"),
        dao_anchor: String::from("Dao.Core.Structure.CoveringAndGluing.yuBeyondBoundBlocked"),
        pre_digest64,
        polarity: InfoPolarity::ShockConflict,
        verdict: EpistemicVerdict::Bei,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
        mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
            id: format!("喻逾其界:{}之{}", violation.target_entity, violation.offending_dim),
            verdict: EpistemicVerdict::Bei,
            detail: format!(
                "{} [{}]: {} 之 {} 落入 ▼裂蕴",
                LABEL_YU_BEYOND_BOUND,
                ERROR_YU_BEYOND_BOUND,
                violation.target_entity,
                violation.offending_dim
            ),
            fiber_split_pair: None,
        })],
        delta_phi: DeltaPhiAccount::default(),
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            error_code: Some(String::from(ERROR_YU_BEYOND_BOUND)),
            yu_ledger: ledger_opt,
            yu_boundary_violation: Some(violation),
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    }
}

/// Pure read-only evaluator for `GlyphAction::CombLower`.
/// Every composite combinator emits `ZoomSpan` micro-proposals passing `ZoomClosure`!
///
/// Compile-time purity proof: `propose_comb_expr` accepts ONLY `&ReadOnlyStateView<'_>`,
/// never `&mut SessionSlab`:
/// ```compile_fail
/// use daoli_seed::combinator::{propose_comb_expr, CombExpr};
/// use daoli_seed::sealed_slab::sealed_slab::SessionSlab;
/// let mut slab = SessionSlab::new();
/// let _ = propose_comb_expr("所", (0, 3), &CombExpr::Atom("x".into()), &mut slab);
/// ```
pub fn propose_comb_expr(
    glyph: &str,
    span: (usize, usize),
    expr: &CombExpr,
    view: &ReadOnlyStateView<'_>,
) -> ProposedDelta {
    let pre_digest64 = view.state_digest64();
    let world = view.world();
    let wall_before = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    match expr {
        CombExpr::YuApply {
            yu_name,
            source_arg,
            target_alias,
        } => {
            let mut events = Vec::new();
            let src_entity = match resolve_expr_to_entity(source_arg, world, &mut events) {
                Ok((ent, _)) => ent,
                Err((ec, cands)) => {
                    return make_pronoun_ambig_delta(
                        glyph,
                        span,
                        pre_digest64,
                        view,
                        ec,
                        cands,
                        events,
                    );
                }
            };
            propose_yu_action(
                "喻",
                span,
                &YuActionKind::Apply {
                    yu_name: yu_name.clone(),
                    source_entity: src_entity,
                    target_alias: target_alias.clone(),
                },
                view,
            )
        }
        CombExpr::SuoAdjoint { verb, agent } => {
            let verb_name = atom_name(verb);
            let mut events = Vec::new();
            let agent_resolved = if let Some(ag) = agent {
                match resolve_expr_to_entity(ag, world, &mut events) {
                    Ok((ent, _)) => Some(ent),
                    Err((ec, cands)) => {
                        return make_pronoun_ambig_delta(
                            "所",
                            span,
                            pre_digest64,
                            view,
                            ec,
                            cands,
                            events,
                        );
                    }
                }
            } else {
                None
            };

            // Determine patient domain from operator or bridge signature
            let patient_dom = world
                .operators
                .get(&verb_name)
                .and_then(|op| {
                    op.params
                        .get(1)
                        .or_else(|| op.params.first())
                        .map(|(_, d)| d.clone())
                })
                .or_else(|| {
                    world
                        .bridges
                        .iter()
                        .find(|b| b.name == verb_name)
                        .map(|b| b.dst_domain.clone())
                })
                .unwrap_or_else(|| format!("{}受事域", verb_name));

            let img_name = match &agent_resolved {
                Some(a) => format!("{}所{}", a, verb_name),
                None => format!("所{}", verb_name),
            };
            let fields = world
                .domains
                .get(&patient_dom)
                .map(|d| d.fields.clone())
                .unwrap_or_default();

            let mut env_atoms = vec![
                MutationAtom::RegisterDomain(DomainSchema {
                    name: img_name.clone(),
                    fields,
                    universe_level: Some(1),
                    is_polymorphic: false,
                }),
                MutationAtom::InternPrecondNode {
                    node: PrecondNode::DomainSub {
                        slot: img_name.clone(),
                        target_domain: patient_dom.clone(),
                    },
                    tag: format!("suo_image_{}", img_name),
                },
            ];

            // Propagate Yu tag if agent or verb is governed by a YuDualLedger!
            if let Some(yu_name) = find_yu_tag_in_expr(world, expr) {
                env_atoms.push(MutationAtom::TagYuObject {
                    entity: img_name.clone(),
                    yu_name,
                });
            }

            let scope_depth = world.focus_stack.current_scope_depth();
            let order_idx = world.focus_stack.next_order_idx;
            let focus_entry = FocusEntry {
                name: img_name.clone(),
                domain: img_name.clone(),
                weight: 1,
                scope_depth,
                order_idx,
                origin: FocusOrigin::SuoImage,
            };
            let push_atom = MutationAtom::PushFocus {
                entry: Some(focus_entry),
                new_frame: false,
            };
            events.push(CombinatorFocusEvent {
                action: String::from("push"),
                origin: String::from(FocusOrigin::SuoImage.as_str()),
                candidates: vec![img_name.clone()],
                resolved: Some(img_name.clone()),
                scope_depth,
                weight: 1,
            });

            let micro1 = ProposedDelta {
                glyph: String::from("域"),
                utf8_span: span,
                operator_kind: String::from("L0.Carrier(所像域)"),
                dao_anchor: String::from(dao_anchor_for_glyph("域")),
                pre_digest64,
                polarity: InfoPolarity::IntroduceExtend,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
                mutations: env_atoms.clone(),
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!("构造受事像域 {} ⊑ {}", img_name, patient_dom)],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            };
            let micro2 = ProposedDelta {
                glyph: String::from("临"),
                utf8_span: span,
                operator_kind: String::from("Comb.FocusPush(SuoImage)"),
                dao_anchor: String::from(dao_anchor_for_glyph("所")),
                pre_digest64,
                polarity: InfoPolarity::Conservative,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::GoalRoot),
                mutations: vec![push_atom.clone()],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    combinator_focus_events: events.clone(),
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            };

            let mut all_atoms = env_atoms;
            all_atoms.push(push_atom);

            ProposedDelta {
                glyph: String::from("所"),
                utf8_span: span,
                operator_kind: String::from("Comb.SuoAdjoint(所)"),
                dao_anchor: String::from(dao_anchor_for_glyph("所")),
                pre_digest64,
                polarity: InfoPolarity::IntroduceExtend,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty()
                    .with_root(StateRootSlot::EnvRoot)
                    .with_root(StateRootSlot::GoalRoot),
                mutations: all_atoms,
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!("所({}) -> 像域 {} 推入临", verb_name, img_name)],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    causal_action: Some(format!("所({}) => {}", verb_name, img_name)),
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    combinator_focus_events: events,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 1,
                zoom_micro_proposals: vec![micro1, micro2],
            }
        }
        CombExpr::ZheCompress { pred, carrier_hint } => {
            let pred_name = atom_name(pred);
            let derived_name = format!("{}者", pred_name);
            let base_carrier = carrier_hint
                .clone()
                .or_else(|| {
                    world
                        .operators
                        .get(&pred_name)
                        .and_then(|op| op.params.first().map(|(_, d)| d.clone()))
                })
                .unwrap_or_else(|| String::from("通域"));

            let fields = world
                .domains
                .get(&base_carrier)
                .map(|d| d.fields.clone())
                .unwrap_or_default();

            let mut dag_sim = world.precond_dag.clone();
            let sub_node = PrecondNode::DomainSub {
                slot: derived_name.clone(),
                target_domain: base_carrier.clone(),
            };
            let sub_fid = dag_sim.intern(sub_node.clone());
            let coarse_fid = world
                .operators
                .get(&pred_name)
                .map(|o| o.precond_fiber)
                .unwrap_or_else(|| dag_sim.top_id());
            let refines_node = PrecondNode::Refines {
                coarse: coarse_fid,
                added: sub_fid,
            };

            let mut env_atoms = vec![
                MutationAtom::RegisterDomain(DomainSchema {
                    name: derived_name.clone(),
                    fields,
                    universe_level: Some(1),
                    is_polymorphic: false,
                }),
                MutationAtom::InternPrecondNode {
                    node: sub_node,
                    tag: format!("zhe_sub_{}", derived_name),
                },
                MutationAtom::InternPrecondNode {
                    node: refines_node,
                    tag: format!("zhe_refines_{}", derived_name),
                },
            ];

            // Propagate Yu tag to the compressed `者` carrier so alias bypass is impossible!
            if let Some(yu_name) = find_yu_tag_in_expr(world, expr) {
                env_atoms.push(MutationAtom::TagYuObject {
                    entity: derived_name.clone(),
                    yu_name,
                });
            }

            let scope_depth = world.focus_stack.current_scope_depth();
            let order_idx = world.focus_stack.next_order_idx;
            let focus_entry = FocusEntry {
                name: derived_name.clone(),
                domain: derived_name.clone(),
                weight: 1,
                scope_depth,
                order_idx,
                origin: FocusOrigin::ZheCarrier,
            };
            let push_atom = MutationAtom::PushFocus {
                entry: Some(focus_entry),
                new_frame: false,
            };
            let focus_event = CombinatorFocusEvent {
                action: String::from("push"),
                origin: String::from(FocusOrigin::ZheCarrier.as_str()),
                candidates: vec![derived_name.clone()],
                resolved: Some(derived_name.clone()),
                scope_depth,
                weight: 1,
            };

            let micro1 = ProposedDelta {
                glyph: String::from("域"),
                utf8_span: span,
                operator_kind: String::from("L0.Carrier(者压缩子域)"),
                dao_anchor: String::from(dao_anchor_for_glyph("域")),
                pre_digest64,
                polarity: InfoPolarity::RefineSplit,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
                mutations: env_atoms.clone(),
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!("压缩谓词纤维 {}者 ⊑ {}", pred_name, base_carrier)],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            };
            let micro2 = ProposedDelta {
                glyph: String::from("临"),
                utf8_span: span,
                operator_kind: String::from("Comb.FocusPush(ZheCarrier)"),
                dao_anchor: String::from(dao_anchor_for_glyph("者")),
                pre_digest64,
                polarity: InfoPolarity::Conservative,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::GoalRoot),
                mutations: vec![push_atom.clone()],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    combinator_focus_events: vec![focus_event.clone()],
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            };

            let mut all_atoms = env_atoms;
            all_atoms.push(push_atom);

            ProposedDelta {
                glyph: String::from("者"),
                utf8_span: span,
                operator_kind: String::from("Comb.ZheCompress(者)"),
                dao_anchor: String::from(dao_anchor_for_glyph("者")),
                pre_digest64,
                polarity: InfoPolarity::RefineSplit,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty()
                    .with_root(StateRootSlot::EnvRoot)
                    .with_root(StateRootSlot::GoalRoot),
                mutations: all_atoms,
                delta_phi: DeltaPhiAccount {
                    notes: vec![format!("{}者 压缩并推入临 (保 Refines 反单调)", pred_name)],
                    ..DeltaPhiAccount::default()
                },
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    causal_action: Some(format!("者({}) => {}", pred_name, derived_name)),
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    combinator_focus_events: vec![focus_event],
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 1,
                zoom_micro_proposals: vec![micro1, micro2],
            }
        }
        CombExpr::CausativeLift {
            target,
            effect_pred,
        } => eval_causative_surgical(glyph, span, target, effect_pred, view),
        CombExpr::SurgicalDo { op, args } => {
            if let CombExpr::CausativeLift {
                target,
                effect_pred,
            } = op.as_ref()
            {
                return eval_causative_surgical(glyph, span, target, effect_pred, view);
            }
            eval_surgical_do(glyph, span, &atom_name(op), args, view)
        }
        CombExpr::InstrumentBind {
            instrument,
            verb,
            object,
        } => eval_instrument_bind(glyph, span, instrument, verb, object.as_deref(), view),
        CombExpr::CarrierAnchor { expr: inner, anchor } => {
            eval_carrier_anchor(glyph, span, inner, anchor, view)
        }
        CombExpr::RoleFlipApply {
            verb,
            patient_first,
            agent,
        } => {
            let verb_name = atom_name(verb);
            let mut canonical_args = Vec::new();
            if let Some(op_def) = world.operators.get(&verb_name) {
                if op_def.params.len() >= 2 {
                    let ag_expr = match agent {
                        Some(a) => (**a).clone(),
                        None => CombExpr::ZeroEllipsis {
                            expected_role: op_def.params[0].0.clone(),
                            domain_hint: Some(op_def.params[0].1.clone()),
                        },
                    };
                    canonical_args.push((op_def.params[0].0.clone(), ag_expr));
                    canonical_args.push((op_def.params[1].0.clone(), (**patient_first).clone()));
                } else if let Some((slot, _)) = op_def.params.first() {
                    canonical_args.push((slot.clone(), (**patient_first).clone()));
                }
            } else {
                if let Some(a) = agent {
                    canonical_args.push((String::from("主"), (**a).clone()));
                }
                canonical_args.push((String::from("客"), (**patient_first).clone()));
            }
            eval_surgical_do("倒装", span, &verb_name, &canonical_args, view)
        }
        CombExpr::LocalLet { name, value } => eval_local_let(glyph, span, name, value, view),
        CombExpr::FieldProj { base, field } => {
            let mut events = Vec::new();
            let (ent, _) = match resolve_expr_to_entity(base, world, &mut events) {
                Ok(v) => v,
                Err((ec, cands)) => {
                    return make_pronoun_ambig_delta(
                        glyph,
                        span,
                        pre_digest64,
                        view,
                        ec,
                        cands,
                        events,
                    );
                }
            };
            if let YuQueryOutcome::BeyondBound(v) = check_yu_boundary(world, &ent, field) {
                return make_yu_violation_delta(span, pre_digest64, view, v, events);
            }
            ProposedDelta {
                glyph: glyph.to_string(),
                utf8_span: span,
                operator_kind: String::from("Comb.FieldProj(之)"),
                dao_anchor: String::from(dao_anchor_for_glyph("其")),
                pre_digest64,
                polarity: InfoPolarity::Conservative,
                verdict: EpistemicVerdict::Ding,
                footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                    id: format!("投栏:{}之{}", ent, field),
                    verdict: EpistemicVerdict::Ding,
                    detail: format!("{}之{} -> 定", ent, field),
                    fiber_split_pair: None,
                })],
                delta_phi: DeltaPhiAccount::default(),
                delta_info: DeltaInfoAccount {
                    wall_before,
                    wall_after: wall_before,
                    yu_ledger: resolve_yu_ledger_for_entity(world, &ent).cloned(),
                    ..DeltaInfoAccount::default()
                },
                delta_change: DeltaChangeAccount {
                    goal_stack_depth_before: goal_before,
                    goal_stack_depth_after: goal_before,
                    lin_depth_before: lin_before,
                    lin_depth_after: lin_before,
                    combinator_focus_events: events,
                    ..DeltaChangeAccount::default()
                },
                unfold_rank: 0,
                zoom_micro_proposals: Vec::new(),
            }
        }
        CombExpr::AnaphorQi { .. } | CombExpr::ZeroEllipsis { .. } => {
            let mut events = Vec::new();
            match resolve_expr_to_entity(expr, world, &mut events) {
                Ok((ent, _)) => ProposedDelta {
                    glyph: glyph.to_string(),
                    utf8_span: span,
                    operator_kind: String::from("Comb.FocusResolve(定)"),
                    dao_anchor: String::from(dao_anchor_for_glyph("其")),
                    pre_digest64,
                    polarity: InfoPolarity::Conservative,
                    verdict: EpistemicVerdict::Ding,
                    footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
                    mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                        id: format!("临指代:{}", ent),
                        verdict: EpistemicVerdict::Ding,
                        detail: format!("临唯一解得 {}", ent),
                        fiber_split_pair: None,
                    })],
                    delta_phi: DeltaPhiAccount::default(),
                    delta_info: DeltaInfoAccount {
                        wall_before,
                        wall_after: wall_before,
                        ..DeltaInfoAccount::default()
                    },
                    delta_change: DeltaChangeAccount {
                        goal_stack_depth_before: goal_before,
                        goal_stack_depth_after: goal_before,
                        lin_depth_before: lin_before,
                        lin_depth_after: lin_before,
                        combinator_focus_events: events,
                        ..DeltaChangeAccount::default()
                    },
                    unfold_rank: 0,
                    zoom_micro_proposals: Vec::new(),
                },
                Err((ec, cands)) => {
                    make_pronoun_ambig_delta(glyph, span, pre_digest64, view, ec, cands, events)
                }
            }
        }
        CombExpr::Seq(steps) => {
            if let Some(first) = steps.first() {
                propose_comb_expr(glyph, span, first, view)
            } else {
                ProposedDelta {
                    glyph: glyph.to_string(),
                    utf8_span: span,
                    operator_kind: String::from("Comb.SeqEmpty"),
                    dao_anchor: String::from("Dao.Core.OpenSymbol"),
                    pre_digest64,
                    polarity: InfoPolarity::Conservative,
                    verdict: EpistemicVerdict::Ding,
                    footprint: WriteFootprint::empty(),
                    mutations: Vec::new(),
                    delta_phi: DeltaPhiAccount::default(),
                    delta_info: DeltaInfoAccount {
                        wall_before,
                        wall_after: wall_before,
                        ..DeltaInfoAccount::default()
                    },
                    delta_change: DeltaChangeAccount {
                        goal_stack_depth_before: goal_before,
                        goal_stack_depth_after: goal_before,
                        lin_depth_before: lin_before,
                        lin_depth_after: lin_before,
                        ..DeltaChangeAccount::default()
                    },
                    unfold_rank: 0,
                    zoom_micro_proposals: Vec::new(),
                }
            }
        }
        CombExpr::Atom(s) => ProposedDelta {
            glyph: glyph.to_string(),
            utf8_span: span,
            operator_kind: String::from("Comb.Atom"),
            dao_anchor: String::from("Dao.Core.OpenSymbol"),
            pre_digest64,
            polarity: InfoPolarity::ModalDefer,
            verdict: EpistemicVerdict::Wei,
            footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
            mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
                id: format!("元式:{}", s),
                verdict: EpistemicVerdict::Wei,
                detail: s.clone(),
                fiber_split_pair: None,
            })],
            delta_phi: DeltaPhiAccount::default(),
            delta_info: DeltaInfoAccount {
                wall_before,
                wall_after: wall_before,
                ..DeltaInfoAccount::default()
            },
            delta_change: DeltaChangeAccount {
                goal_stack_depth_before: goal_before,
                goal_stack_depth_after: goal_before,
                lin_depth_before: lin_before,
                lin_depth_after: lin_before,
                ..DeltaChangeAccount::default()
            },
            unfold_rank: 0,
            zoom_micro_proposals: Vec::new(),
        },
    }
}

fn eval_causative_surgical(
    glyph: &str,
    span: (usize, usize),
    target: &CombExpr,
    effect_pred: &CombExpr,
    view: &ReadOnlyStateView<'_>,
) -> ProposedDelta {
    let pre_digest64 = view.state_digest64();
    let world = view.world();
    let wall_before = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    let mut events = Vec::new();
    let (entity, field_opt) = match resolve_expr_to_entity(target, world, &mut events) {
        Ok(v) => v,
        Err((ec, cands)) => {
            return make_pronoun_ambig_delta(glyph, span, pre_digest64, view, ec, cands, events);
        }
    };
    let pred_name = atom_name(effect_pred);
    let channel = field_opt.clone().unwrap_or_else(|| String::from("主道"));

    // Real-time `喻逾其界` enforcement on target entity & field!
    if let Some(ref f) = field_opt {
        if let YuQueryOutcome::BeyondBound(v) = check_yu_boundary(world, &entity, f) {
            return make_yu_violation_delta(span, pre_digest64, view, v, events);
        }
    }
    if let YuQueryOutcome::BeyondBound(v) = check_yu_boundary(world, &entity, &pred_name) {
        return make_yu_violation_delta(span, pre_digest64, view, v, events);
    }

    // Micro 1: Focus resolution / causative lift record (`ClaimRoot`)
    let claim_atom = MutationAtom::RecordClaim(ClaimRecord {
        id: format!("使施:{}({})@{}", pred_name, entity, span.0),
        verdict: EpistemicVerdict::Ding,
        detail: format!("施(使({}之{}, {}))", entity, channel, pred_name),
        fiber_split_pair: None,
    });
    let micro1 = ProposedDelta {
        glyph: String::from("使"),
        utf8_span: span,
        operator_kind: String::from("Comb.CausativeLift(使)"),
        dao_anchor: String::from(dao_anchor_for_glyph("使")),
        pre_digest64,
        polarity: InfoPolarity::Conservative,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
        mutations: vec![claim_atom.clone()],
        delta_phi: DeltaPhiAccount {
            notes: vec![format!("使役抬升 {}({})", pred_name, entity)],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events.clone(),
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    };

    // Micro 2: Surgical intervention on `CausalRoot` (triggers `ZiRippleEngine`!)
    let (zi_id, register_new_zi) = if let Some(u) = world.zi_index.get_by_name(&entity) {
        (u.id, None)
    } else {
        let next_id = ZiId(
            world
                .zi_index
                .units
                .keys()
                .map(|z| z.0)
                .max()
                .unwrap_or(0)
                .saturating_add(1),
        );
        (next_id, Some(ZiUnit::new(next_id, entity.clone(), None)))
    };

    let mut causal_atoms = Vec::new();
    let mut causal_fp = WriteFootprint::empty()
        .with_root(StateRootSlot::CausalRoot)
        .with_channel(zi_id, channel.clone());
    if let Some(new_u) = register_new_zi {
        causal_fp = causal_fp.with_zi(zi_id);
        causal_atoms.push(MutationAtom::RegisterZi(new_u));
    }
    let is_cutoff = pred_name.contains('绝')
        || pred_name.contains('断')
        || pred_name.contains('零')
        || pred_name.contains('止')
        || pred_name.contains('溃');
    causal_atoms.push(MutationAtom::MutateZi {
        zi_id,
        channel: channel.clone(),
        new_reserve: if is_cutoff {
            Some(BigRat::from_i64(-1))
        } else {
            None
        },
        new_supply: if is_cutoff {
            Some(BigRat::zero())
        } else {
            None
        },
        new_drain: if is_cutoff {
            Some(BigRat::from_i64(2))
        } else {
            None
        },
        new_macro_fiber: None,
        closed_in_parent_window: Some(!is_cutoff),
        closure_biyun: Some(!is_cutoff),
        holonomy_twist_free: None,
        inter_yun_fate_mismatch: None,
        alive: None,
    });

    let micro2 = ProposedDelta {
        glyph: String::from("施"),
        utf8_span: span,
        operator_kind: String::from("L0.SurgicalIntervention(施)"),
        dao_anchor: String::from(dao_anchor_for_glyph("施")),
        pre_digest64,
        polarity: InfoPolarity::ShockConflict,
        verdict: EpistemicVerdict::Ding,
        footprint: causal_fp.clone(),
        mutations: causal_atoms.clone(),
        delta_phi: DeltaPhiAccount::default(),
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(format!("施(子#{}:{} <- {})", zi_id.0, channel, pred_name)),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    };

    let mut all_atoms = vec![claim_atom];
    all_atoms.extend(causal_atoms);
    let agg_fp = WriteFootprint::empty()
        .with_root(StateRootSlot::ClaimRoot)
        .union(&causal_fp);

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: String::from("Comb.CausativeSurgical(使->施)"),
        dao_anchor: String::from(dao_anchor_for_glyph("使")),
        pre_digest64,
        polarity: InfoPolarity::ShockConflict,
        verdict: EpistemicVerdict::Ding,
        footprint: agg_fp,
        mutations: all_atoms,
        delta_phi: DeltaPhiAccount {
            notes: vec![format!("施(使({}之{}, {}))", entity, channel, pred_name)],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(format!("施(使({}之{}, {}))", entity, channel, pred_name)),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 1,
        zoom_micro_proposals: vec![micro1, micro2],
    }
}

fn eval_surgical_do(
    glyph: &str,
    span: (usize, usize),
    op_name: &str,
    args: &[(String, CombExpr)],
    view: &ReadOnlyStateView<'_>,
) -> ProposedDelta {
    let pre_digest64 = view.state_digest64();
    let world = view.world();
    let wall_before = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    let mut events = Vec::new();
    let mut resolved_bindings = Vec::new();
    for (slot, arg_expr) in args {
        match resolve_expr_to_entity(arg_expr, world, &mut events) {
            Ok((ent, field_opt)) => {
                if let Some(ref fl) = field_opt {
                    if let YuQueryOutcome::BeyondBound(v) = check_yu_boundary(world, &ent, fl) {
                        return make_yu_violation_delta(span, pre_digest64, view, v, events);
                    }
                }
                if let YuQueryOutcome::BeyondBound(v) = check_yu_boundary(world, &ent, op_name) {
                    return make_yu_violation_delta(span, pre_digest64, view, v, events);
                }
                resolved_bindings.push((slot.clone(), ent));
            }
            Err((ec, cands)) => {
                return make_pronoun_ambig_delta(glyph, span, pre_digest64, view, ec, cands, events);
            }
        }
    }

    let op_def = world.operators.get(op_name);
    let fiber_id = op_def
        .map(|o| o.precond_fiber)
        .unwrap_or_else(|| world.precond_dag.top_id());
    let unfold_rank = op_def.map(|o| o.unfold_rank).unwrap_or(1);

    let mut bound_objects = BTreeMap::new();
    for (slot, obj_name) in &resolved_bindings {
        if let Some(o) = world.objects.get(obj_name) {
            bound_objects.insert(slot.clone(), o.clone());
        } else {
            bound_objects.insert(
                slot.clone(),
                ObjectVal::new(obj_name.clone(), String::from(crate::precond::UNDECLARED_DOMAIN)),
            );
        }
    }
    let ctx = PrecondEvalCtx {
        objects: bound_objects,
        domain_subtypes: BTreeMap::new(),
        bridges: world.bridges.clone(),
        surgical_isolated: Default::default(),
        glued_atlases: world
            .atlases
            .iter()
            .map(|(k, v)| (k.clone(), v.verdict == EpistemicVerdict::Ding))
            .collect(),
        yuan_stances: world.yuan_stances.clone(),
    };
    // An operator nobody declared has no precondition to pass: `未`, never `定`.
    let outcome = if op_def.is_some() {
        adjudicate_precond(&world.precond_dag, fiber_id, &ctx)
    } else {
        PrecondOutcome::unjudged(fiber_id, "OPERATOR_UNDECLARED")
    };
    let verdict = outcome.physical_verdict;
    let polarity = match verdict {
        EpistemicVerdict::Bei | EpistemicVerdict::Yu => InfoPolarity::ShockConflict,
        EpistemicVerdict::Que | EpistemicVerdict::Wei => InfoPolarity::ModalDefer,
        _ => InfoPolarity::RefineSplit,
    };

    let claim_atom = MutationAtom::RecordClaim(ClaimRecord {
        id: format!("组合施:{}@{}", op_name, span.0),
        verdict,
        detail: format!(
            "{}({}) -> {}",
            op_name,
            resolved_bindings
                .iter()
                .map(|(s, o)| format!("{}={}", s, o))
                .collect::<Vec<_>>()
                .join(","),
            outcome.five_state_label()
        ),
        fiber_split_pair: None,
    });
    let mut micro_list = vec![ProposedDelta {
        glyph: String::from("境"),
        utf8_span: span,
        operator_kind: String::from("L0.PrecondFiberCheck(ΔΦ)"),
        dao_anchor: String::from("Dao.Core.Structure.CoveringAndGluing.CompCompat"),
        pre_digest64,
        polarity,
        verdict,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
        mutations: vec![claim_atom.clone()],
        delta_phi: DeltaPhiAccount {
            precond_outcome: Some(outcome.clone()),
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            que_subkind: outcome.que_subkind,
            wall_before,
            wall_after: wall_before,
            error_code: outcome.diagnostic_code.clone(),
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events.clone(),
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    }];

    let mut all_atoms = vec![claim_atom];
    let mut agg_fp = WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot);
    if verdict == EpistemicVerdict::Ding {
        let exec_atom = MutationAtom::AppendChronicle(ChronicleRecord {
            epoch: format!("step_{}", view.frames().len()),
            source: op_name.to_string(),
            text: format!("组合施 {} 通过", op_name),
            wall: wall_before,
        });
        agg_fp = agg_fp.with_root(StateRootSlot::LedgerRoot);
        all_atoms.push(exec_atom.clone());
        micro_list.push(ProposedDelta {
            glyph: String::from("施"),
            utf8_span: span,
            operator_kind: String::from("L0.SurgicalCommit(施)"),
            dao_anchor: String::from(dao_anchor_for_glyph("施")),
            pre_digest64,
            polarity: InfoPolarity::Conservative,
            verdict: EpistemicVerdict::Ding,
            footprint: WriteFootprint::empty().with_root(StateRootSlot::LedgerRoot),
            mutations: vec![exec_atom],
            delta_phi: DeltaPhiAccount::default(),
            delta_info: DeltaInfoAccount {
                wall_before,
                wall_after: wall_before,
                ..DeltaInfoAccount::default()
            },
            delta_change: DeltaChangeAccount {
                causal_action: Some(format!("施{}", op_name)),
                goal_stack_depth_before: goal_before,
                goal_stack_depth_after: goal_before,
                lin_depth_before: lin_before,
                lin_depth_after: lin_before,
                ..DeltaChangeAccount::default()
            },
            unfold_rank: 0,
            zoom_micro_proposals: Vec::new(),
        });
    }

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: format!("Comb.SurgicalDo({})", op_name),
        dao_anchor: String::from(dao_anchor_for_glyph("施")),
        pre_digest64,
        polarity,
        verdict,
        footprint: agg_fp,
        mutations: all_atoms,
        delta_phi: DeltaPhiAccount {
            precond_outcome: Some(outcome),
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(format!("施{}", op_name)),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events,
            ..DeltaChangeAccount::default()
        },
        unfold_rank,
        zoom_micro_proposals: micro_list,
    }
}

fn eval_instrument_bind(
    glyph: &str,
    span: (usize, usize),
    instrument: &CombExpr,
    verb: &CombExpr,
    object: Option<&CombExpr>,
    view: &ReadOnlyStateView<'_>,
) -> ProposedDelta {
    let pre_digest64 = view.state_digest64();
    let world = view.world();
    let wall_before = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    let mut events = Vec::new();
    let (inst_name, _) = match resolve_expr_to_entity(instrument, world, &mut events) {
        Ok(v) => v,
        Err((ec, cands)) => {
            return make_pronoun_ambig_delta(glyph, span, pre_digest64, view, ec, cands, events);
        }
    };
    let verb_raw = atom_name(verb);
    let obj_raw = match object {
        Some(o) => match resolve_expr_to_entity(o, world, &mut events) {
            Ok((ent, _)) => Some(ent),
            Err((ec, cands)) => {
                return make_pronoun_ambig_delta(
                    glyph,
                    span,
                    pre_digest64,
                    view,
                    ec,
                    cands,
                    events,
                );
            }
        },
        None => None,
    };

    // Resolve operator name: try `<verb><obj>` first, then `<verb>`.
    let combined_op = obj_raw
        .as_ref()
        .map(|o| format!("{}{}", verb_raw, o))
        .filter(|c| world.operators.contains_key(c));
    let op_name = combined_op.unwrap_or_else(|| verb_raw.clone());
    let op_def = world.operators.get(&op_name);

    // Determine target patient object
    let target_obj_name = obj_raw.clone().unwrap_or_else(|| {
        if let Some(op) = op_def {
            if let Some((_, p_dom)) = op.params.last() {
                // 1. Check if `verb_raw` ends with a registered object matching `p_dom` (longest-match)
                let suffix_obj = world
                    .objects
                    .values()
                    .filter(|o| o.domain == *p_dom && verb_raw.ends_with(o.name.as_str()))
                    .max_by_key(|o| o.name.len())
                    .map(|o| o.name.clone());
                if let Some(so) = suffix_obj {
                    return so;
                }
                // 2. Otherwise query `临` FocusStack deterministically
                if let FocusResolution::Unique(fe) = resolve_focus(
                    &world.focus_stack,
                    Some(p_dom.as_str()),
                    None,
                    &world.domains,
                    &world.objects,
                ) {
                    events.push(CombinatorFocusEvent {
                        action: String::from("resolve_unique"),
                        origin: String::from(fe.origin.as_str()),
                        candidates: vec![fe.name.clone()],
                        resolved: Some(fe.name.clone()),
                        scope_depth: fe.scope_depth,
                        weight: fe.weight,
                    });
                    return fe.name;
                }
            }
        }
        inst_name.clone()
    });

    // Check `喻逾其界` on instrument and target object
    if let YuQueryOutcome::BeyondBound(v) = check_yu_boundary(world, &target_obj_name, &op_name) {
        return make_yu_violation_delta(span, pre_digest64, view, v, events);
    }
    if let YuQueryOutcome::BeyondBound(v) = check_yu_boundary(world, &inst_name, &op_name) {
        return make_yu_violation_delta(span, pre_digest64, view, v, events);
    }

    // Build mediated object by binding instrument's positive fields / bridge mediator fields!
    let mediated_name = format!("以{}介{}", inst_name, target_obj_name);
    let mut mediated_obj = world
        .objects
        .get(&target_obj_name)
        .cloned()
        .unwrap_or_else(|| {
            let dom = op_def
                .and_then(|o| o.params.last().map(|(_, d)| d.clone()))
                .unwrap_or_else(|| String::from("质物"));
            ObjectVal::new(target_obj_name.clone(), dom)
        });
    mediated_obj.name = mediated_name.clone();

    // 1. Copy positive mediator fields from registered `inst` object
    if let Some(inst_obj) = world.objects.get(&inst_name) {
        for (fk, fv) in &inst_obj.fields {
            if matches!(fv, FieldVal::Rat(r) if r.is_pos()) {
                if matches!(mediated_obj.fields.get(fk), None | Some(FieldVal::Missing)) {
                    mediated_obj.fields.insert(fk.clone(), fv.clone());
                }
            }
        }
    }
    // 2. Copy mediator field from any bridge matching `inst_name` or targeting `mediated_obj.domain`
    for b in &world.bridges {
        if b.name == inst_name
            || b.name.contains(inst_name.as_str())
            || (b.src_domain == mediated_obj.domain && b.dst_domain == mediated_obj.domain)
        {
            if let Some((mf, mv)) = &b.mediator_field {
                if matches!(mediated_obj.fields.get(mf), None | Some(FieldVal::Missing)) {
                    mediated_obj.fields.insert(mf.clone(), FieldVal::Rat(mv.clone()));
                }
            }
        }
    }
    // Adjudicate operator precondition fiber with the mediated object!
    let mut bound_objects = BTreeMap::new();
    if let Some(op) = op_def {
        if op.params.len() == 1 {
            bound_objects.insert(op.params[0].0.clone(), mediated_obj.clone());
        } else if op.params.len() >= 2 {
            // Try binding subject from `临` (or `inst_obj` if domain matches), and patient to `mediated_obj`
            let (sub_slot, sub_dom) = &op.params[0];
            if let Some(inst_obj) = world.objects.get(&inst_name) {
                if inst_obj.domain == *sub_dom {
                    bound_objects.insert(sub_slot.clone(), inst_obj.clone());
                }
            }
            if !bound_objects.contains_key(sub_slot) {
                if let FocusResolution::Unique(fe) = resolve_focus(
                    &world.focus_stack,
                    Some(sub_dom.as_str()),
                    None,
                    &world.domains,
                    &world.objects,
                ) {
                    if let Some(o) = world.objects.get(&fe.name) {
                        bound_objects.insert(sub_slot.clone(), o.clone());
                    }
                } else if let Some(o) = world.objects.values().find(|o| o.domain == *sub_dom) {
                    bound_objects.insert(sub_slot.clone(), o.clone());
                }
            }
            bound_objects.insert(op.params[1].0.clone(), mediated_obj.clone());
        }
    }
    let ctx = PrecondEvalCtx {
        objects: bound_objects,
        domain_subtypes: BTreeMap::new(),
        bridges: world.bridges.clone(),
        surgical_isolated: Default::default(),
        glued_atlases: world
            .atlases
            .iter()
            .map(|(k, v)| (k.clone(), v.verdict == EpistemicVerdict::Ding))
            .collect(),
        yuan_stances: world.yuan_stances.clone(),
    };
    let fiber_id = op_def
        .map(|o| o.precond_fiber)
        .unwrap_or_else(|| world.precond_dag.top_id());
    // An operator nobody declared has no precondition to pass: `未`, never `定`.
    // Nor can one be judged on a target nobody declared.
    let outcome = if !world.objects.contains_key(&target_obj_name) {
        PrecondOutcome::unjudged(fiber_id, "OBJECT_UNDECLARED")
    } else if op_def.is_some() {
        adjudicate_precond(&world.precond_dag, fiber_id, &ctx)
    } else {
        PrecondOutcome::unjudged(fiber_id, "OPERATOR_UNDECLARED")
    };
    let verdict = outcome.physical_verdict;
    let polarity = match verdict {
        EpistemicVerdict::Ding => InfoPolarity::RefineSplit,
        EpistemicVerdict::Que | EpistemicVerdict::Wei => InfoPolarity::ModalDefer,
        _ => InfoPolarity::ShockConflict,
    };

    // Micro 1 (`EnvRoot`): register mediated object + propagate Yu tag if inherited
    let mut env_atoms = vec![MutationAtom::RegisterObject(mediated_obj.clone())];
    if let Some(yu_ledger) = resolve_yu_ledger_for_entity(world, &target_obj_name)
        .or_else(|| resolve_yu_ledger_for_entity(world, &inst_name))
    {
        env_atoms.push(MutationAtom::TagYuObject {
            entity: mediated_name.clone(),
            yu_name: yu_ledger.yu_name.clone(),
        });
    }
    let micro1 = ProposedDelta {
        glyph: String::from("以"),
        utf8_span: span,
        operator_kind: String::from("Comb.MediatorMaterialize(以介)"),
        dao_anchor: String::from(dao_anchor_for_glyph("以")),
        pre_digest64,
        polarity: InfoPolarity::RefineSplit,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
        mutations: env_atoms.clone(),
        delta_phi: DeltaPhiAccount {
            notes: vec![format!("以 {} 介 {} 补足闭合槽", inst_name, target_obj_name)],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    };

    // Micro 2 (`ClaimRoot`, slot 2): record precondition adjudication outcome
    let claim_atom = MutationAtom::RecordClaim(ClaimRecord {
        id: format!("以介施:{}:{}@{}", inst_name, op_name, span.0),
        verdict,
        detail: format!(
            "以{}施{}({}) -> {}",
            inst_name,
            op_name,
            target_obj_name,
            outcome.five_state_label()
        ),
        fiber_split_pair: None,
    });
    let micro2 = ProposedDelta {
        glyph: String::from("施"),
        utf8_span: span,
        operator_kind: String::from("L0.PrecondFiberCheck(以介复判)"),
        dao_anchor: String::from("Dao.Core.WenSemantics.FocusCombinators.yiBindMediatorRestoresComp"),
        pre_digest64,
        polarity,
        verdict,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
        mutations: vec![claim_atom.clone()],
        delta_phi: DeltaPhiAccount {
            precond_outcome: Some(outcome.clone()),
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            que_subkind: outcome.que_subkind,
            wall_before,
            wall_after: wall_before,
            error_code: outcome.diagnostic_code.clone(),
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    };

    // Micro 3 (`GoalRoot`, slot 8): push mediated result onto `临`
    let scope_depth = world.focus_stack.current_scope_depth();
    let order_idx = world.focus_stack.next_order_idx;
    let push_atom = MutationAtom::PushFocus {
        entry: Some(FocusEntry {
            name: mediated_name.clone(),
            domain: mediated_obj.domain.clone(),
            weight: 1,
            scope_depth,
            order_idx,
            origin: FocusOrigin::MediatedResult,
        }),
        new_frame: false,
    };
    events.push(CombinatorFocusEvent {
        action: String::from("push"),
        origin: String::from(FocusOrigin::MediatedResult.as_str()),
        candidates: vec![mediated_name.clone()],
        resolved: Some(mediated_name.clone()),
        scope_depth,
        weight: 1,
    });
    let micro3 = ProposedDelta {
        glyph: String::from("临"),
        utf8_span: span,
        operator_kind: String::from("Comb.FocusPush(MediatedResult)"),
        dao_anchor: String::from(dao_anchor_for_glyph("以")),
        pre_digest64,
        polarity: InfoPolarity::Conservative,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::GoalRoot),
        mutations: vec![push_atom.clone()],
        delta_phi: DeltaPhiAccount::default(),
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events.clone(),
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    };

    let mut all_atoms = env_atoms;
    all_atoms.push(claim_atom);
    all_atoms.push(push_atom);

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: format!("Comb.InstrumentBind(以{}施{})", inst_name, op_name),
        dao_anchor: String::from(dao_anchor_for_glyph("以")),
        pre_digest64,
        polarity,
        verdict,
        footprint: WriteFootprint::empty()
            .with_root(StateRootSlot::EnvRoot)
            .with_root(StateRootSlot::GoalRoot)
            .with_root(StateRootSlot::ClaimRoot),
        mutations: all_atoms,
        delta_phi: DeltaPhiAccount {
            precond_outcome: Some(outcome.clone()),
            notes: vec![format!(
                "以 {} 补足 {} 之闭合中介 -> {}",
                inst_name,
                op_name,
                outcome.five_state_label()
            )],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            que_subkind: outcome.que_subkind,
            wall_before,
            wall_after: wall_before,
            error_code: outcome.diagnostic_code.clone(),
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            causal_action: Some(format!("以{}施{} -> {}", inst_name, op_name, verdict.glyph())),
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 1,
        zoom_micro_proposals: vec![micro1, micro2, micro3],
    }
}

fn eval_carrier_anchor(
    glyph: &str,
    span: (usize, usize),
    inner: &CombExpr,
    anchor: &CombExpr,
    view: &ReadOnlyStateView<'_>,
) -> ProposedDelta {
    let pre_digest64 = view.state_digest64();
    let world = view.world();
    let wall_before = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    let mut events = Vec::new();
    let (anchor_ent, anchor_field) = match resolve_expr_to_entity(anchor, world, &mut events) {
        Ok(v) => v,
        Err((ec, cands)) => {
            return make_pronoun_ambig_delta(glyph, span, pre_digest64, view, ec, cands, events);
        }
    };
    if let Some(ref f) = anchor_field {
        if let YuQueryOutcome::BeyondBound(v) = check_yu_boundary(world, &anchor_ent, f) {
            return make_yu_violation_delta(span, pre_digest64, view, v, events);
        }
    }

    let inner_name = atom_name(inner);
    if let Some(u) = world.zi_index.get_by_name(&anchor_ent) {
        let chan = anchor_field.unwrap_or_else(|| String::from("主道"));
        let mut_atom = MutationAtom::MutateZi {
            zi_id: u.id,
            channel: chan.clone(),
            new_reserve: None,
            new_supply: None,
            new_drain: None,
            new_macro_fiber: None,
            closed_in_parent_window: None,
            closure_biyun: None,
            holonomy_twist_free: None,
            inter_yun_fate_mismatch: None,
            alive: None,
        };
        return ProposedDelta {
            glyph: String::from("于"),
            utf8_span: span,
            operator_kind: String::from("Comb.CarrierAnchor(于子道)"),
            dao_anchor: String::from(dao_anchor_for_glyph("于")),
            pre_digest64,
            polarity: InfoPolarity::Conservative,
            verdict: EpistemicVerdict::Ding,
            footprint: WriteFootprint::empty()
                .with_root(StateRootSlot::CausalRoot)
                .with_channel(u.id, chan.clone()),
            mutations: vec![mut_atom],
            delta_phi: DeltaPhiAccount::default(),
            delta_info: DeltaInfoAccount {
                wall_before,
                wall_after: wall_before,
                ..DeltaInfoAccount::default()
            },
            delta_change: DeltaChangeAccount {
                causal_action: Some(format!("{}于{}:{}", inner_name, anchor_ent, chan)),
                goal_stack_depth_before: goal_before,
                goal_stack_depth_after: goal_before,
                lin_depth_before: lin_before,
                lin_depth_after: lin_before,
                combinator_focus_events: events,
                ..DeltaChangeAccount::default()
            },
            unfold_rank: 0,
            zoom_micro_proposals: Vec::new(),
        };
    }

    ProposedDelta {
        glyph: String::from("于"),
        utf8_span: span,
        operator_kind: String::from("Comb.CarrierAnchor(于域)"),
        dao_anchor: String::from(dao_anchor_for_glyph("于")),
        pre_digest64,
        polarity: InfoPolarity::Conservative,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::ClaimRoot),
        mutations: vec![MutationAtom::RecordClaim(ClaimRecord {
            id: format!("锚定:{}于{}", inner_name, anchor_ent),
            verdict: EpistemicVerdict::Ding,
            detail: format!("{} 锚定于 {}", inner_name, anchor_ent),
            fiber_split_pair: None,
        })],
        delta_phi: DeltaPhiAccount::default(),
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    }
}

fn eval_local_let(
    glyph: &str,
    span: (usize, usize),
    name: &str,
    value: &CombExpr,
    view: &ReadOnlyStateView<'_>,
) -> ProposedDelta {
    let pre_digest64 = view.state_digest64();
    let world = view.world();
    let wall_before = world.taint;
    let goal_before = world.goal_stack.len();
    let lin_before = view.lin_depth();

    let mut events = Vec::new();
    let val_ent = match resolve_expr_to_entity(value, world, &mut events) {
        Ok((ent, field_opt)) => {
            if let Some(ref f) = field_opt {
                if let YuQueryOutcome::BeyondBound(v) = check_yu_boundary(world, &ent, f) {
                    return make_yu_violation_delta(span, pre_digest64, view, v, events);
                }
            }
            ent
        }
        Err((ec, cands)) => {
            return make_pronoun_ambig_delta(glyph, span, pre_digest64, view, ec, cands, events);
        }
    };

    // Clone source object under alias `name` (or construct derived carrier if `SuoAdjoint`/`ZheCompress`)
    let mut env_atoms = Vec::new();
    let alias_domain = if let Some(src_obj) = world.objects.get(&val_ent) {
        let mut aliased = src_obj.clone();
        aliased.name = name.to_string();
        let dom = aliased.domain.clone();
        env_atoms.push(MutationAtom::RegisterObject(aliased));
        dom
    } else if matches!(value, CombExpr::SuoAdjoint { .. } | CombExpr::ZheCompress { .. }) {
        env_atoms.push(MutationAtom::RegisterDomain(DomainSchema {
            name: name.to_string(),
            fields: Vec::new(),
            universe_level: Some(1),
            is_polymorphic: false,
        }));
        name.to_string()
    } else {
        let mut obj = ObjectVal::new(name.to_string(), String::from("局令域"));
        obj.fields
            .insert(String::from("值"), FieldVal::Sym(val_ent.clone()));
        env_atoms.push(MutationAtom::RegisterObject(obj));
        String::from("局令域")
    };

    // CRITICAL: Propagate `yu_object_tags` deterministically across aliases (`令<alias>为<tagged>`)!
    if let Some(yu_name) = resolve_yu_ledger_for_entity(world, &val_ent)
        .map(|l| l.yu_name.clone())
        .or_else(|| find_yu_tag_in_expr(world, value))
    {
        env_atoms.push(MutationAtom::TagYuObject {
            entity: name.to_string(),
            yu_name,
        });
    }

    let scope_depth = world.focus_stack.current_scope_depth();
    let order_idx = world.focus_stack.next_order_idx;
    let push_atom = MutationAtom::PushFocus {
        entry: Some(FocusEntry {
            name: name.to_string(),
            domain: alias_domain.clone(),
            weight: 1,
            scope_depth,
            order_idx,
            origin: FocusOrigin::LocalLet,
        }),
        new_frame: false,
    };
    events.push(CombinatorFocusEvent {
        action: String::from("push"),
        origin: String::from(FocusOrigin::LocalLet.as_str()),
        candidates: vec![name.to_string()],
        resolved: Some(name.to_string()),
        scope_depth,
        weight: 1,
    });

    let micro1 = ProposedDelta {
        glyph: String::from("令"),
        utf8_span: span,
        operator_kind: String::from("Comb.LocalLet.Bind(Env)"),
        dao_anchor: String::from(dao_anchor_for_glyph("令")),
        pre_digest64,
        polarity: InfoPolarity::IntroduceExtend,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
        mutations: env_atoms.clone(),
        delta_phi: DeltaPhiAccount {
            notes: vec![format!("令 {} := {}", name, val_ent)],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    };
    let micro2 = ProposedDelta {
        glyph: String::from("临"),
        utf8_span: span,
        operator_kind: String::from("Comb.FocusPush(LocalLet)"),
        dao_anchor: String::from(dao_anchor_for_glyph("令")),
        pre_digest64,
        polarity: InfoPolarity::Conservative,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::GoalRoot),
        mutations: vec![push_atom.clone()],
        delta_phi: DeltaPhiAccount::default(),
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events.clone(),
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    };

    let mut all_atoms = env_atoms;
    all_atoms.push(push_atom);

    ProposedDelta {
        glyph: glyph.to_string(),
        utf8_span: span,
        operator_kind: String::from("Comb.LocalLet(令)"),
        dao_anchor: String::from(dao_anchor_for_glyph("令")),
        pre_digest64,
        polarity: InfoPolarity::IntroduceExtend,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty()
            .with_root(StateRootSlot::EnvRoot)
            .with_root(StateRootSlot::GoalRoot),
        mutations: all_atoms,
        delta_phi: DeltaPhiAccount {
            notes: vec![format!("令 {} := {} (入临)", name, val_ent)],
            ..DeltaPhiAccount::default()
        },
        delta_info: DeltaInfoAccount {
            wall_before,
            wall_after: wall_before,
            ..DeltaInfoAccount::default()
        },
        delta_change: DeltaChangeAccount {
            goal_stack_depth_before: goal_before,
            goal_stack_depth_after: goal_before,
            lin_depth_before: lin_before,
            lin_depth_after: lin_before,
            combinator_focus_events: events,
            ..DeltaChangeAccount::default()
        },
        unfold_rank: 1,
        zoom_micro_proposals: vec![micro1, micro2],
    }
}
