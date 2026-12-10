//! Mirrored `#![no_std]` deterministic combinator algebra over `(I, 临)` and first-class
//! `喻` lax functor dual-ledger parser/composer (`wen4_grammar_v1`, `05-wen4-first-principles`).
//!
//! Architectural invariants:
//! - Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats.
//! - Zero Cyc story-word hardcoding: every operator, verb, carrier, field, and `喻` bridge
//!   is resolved purely through the declared `CombSymbolTable` (100% α-permutation invariant).
//! - Deterministic `FocusStack` (`临`): equal-weight, same-scope ties are NEVER broken by
//!   introduction order; 0 or >=2 tied top candidates deterministically emit `E-WEN4-PRONOUN-AMBIG`.
//! - Mirrored identically between `daoli-wen4-goal` and `daoli-wen4-elab` (zero cross-crate dependency).

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::String,
    vec,
    vec::Vec,
};
use daoli_kernel_v2::{ConstId, PrecondExpr, PrecondHeader, Term, WallTaint};

// ============================================================================
// 1. Attention Focus Stack `临` (`FocusStack`)
// ============================================================================

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FocusOrigin {
    QuantifierBinder, // 凡 / 有
    LocalLet,         // 令<x>为<e>
    ParamBinder,      // 入<x>属<D>
    ObjectDecl,       // 立定曰<x>，属<D>
    SuoImage,         // 所<V> pushed patient domain image
    ZheCarrier,       // <P>者 pushed compressed carrier
    MediatedResult,   // 以<inst><V><obj> / 令<dst>为<morph>于<src>
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FocusEntry {
    pub name: String,
    pub domain: String,
    pub weight: u32,
    pub scope_depth: u32,
    pub order_idx: usize,
    pub origin: FocusOrigin,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FocusResolution {
    Unique(FocusEntry),
    Missing,
    Ambiguous(Vec<FocusEntry>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FocusError {
    pub code: &'static str,
    pub detail: String,
    pub candidates: Vec<String>,
}

/// Deterministic attention focus stack `临` (`GoalRoot` / `O_lin_sandbox_stack`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FocusStack {
    pub frames: Vec<Vec<FocusEntry>>,
    next_order: usize,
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
            next_order: 0,
        }
    }

    pub fn current_depth(&self) -> u32 {
        self.frames.len().saturating_sub(1) as u32
    }

    /// Push a fresh lexical or `临` sandbox scope frame (declaration-boundary isolation).
    pub fn push_frame(&mut self) {
        self.frames.push(Vec::new());
    }

    /// Pop the innermost lexical scope frame cleanly on declaration exit.
    pub fn pop_frame(&mut self) {
        if self.frames.len() > 1 {
            self.frames.pop();
        }
    }

    /// Push a single referent into the active top frame.
    pub fn push_entry(
        &mut self,
        name: impl Into<String>,
        domain: impl Into<String>,
        weight: u32,
        origin: FocusOrigin,
    ) {
        if self.frames.is_empty() {
            self.frames.push(Vec::new());
        }
        let scope_depth = self.current_depth();
        let order_idx = self.next_order;
        self.next_order += 1;
        if let Some(top) = self.frames.last_mut() {
            top.push(FocusEntry {
                name: name.into(),
                domain: domain.into(),
                weight,
                scope_depth,
                order_idx,
                origin,
            });
        }
    }

    /// Push a multi-binder clause (e.g. `凡甲器、乙器属器` or `入甲属器、乙属器`) with
    /// identical `(scope_depth, weight = 1)` so ties fire `E-WEN4-PRONOUN-AMBIG` deterministically.
    pub fn push_equal_weight_group(&mut self, binders: &[(String, String)], origin: FocusOrigin) {
        for (name, domain) in binders {
            self.push_entry(name.clone(), domain.clone(), 1, origin);
        }
    }

    /// Deterministic zero-guessing focus resolution over `(scope_depth, weight)`.
    /// Equal-weight same-scope candidates are NEVER broken by `order_idx`.
    pub fn resolve_focus(
        &self,
        domain_hint: Option<&str>,
        field_hint: Option<&str>,
        record_fields: &BTreeMap<String, Vec<String>>,
    ) -> FocusResolution {
        let mut matching: Vec<&FocusEntry> = Vec::new();

        for frame in &self.frames {
            for entry in frame {
                let dom_ok = match domain_hint {
                    Some(dh) if !dh.is_empty() => entry.domain == dh,
                    _ => true,
                };
                let field_ok = match field_hint {
                    Some(fh) if !fh.is_empty() => record_fields
                        .get(&entry.domain)
                        .map_or(false, |fs| fs.iter().any(|f| f == fh)),
                    _ => true,
                };
                if dom_ok && field_ok {
                    matching.push(entry);
                }
            }
        }

        if matching.is_empty() {
            return FocusResolution::Missing;
        }

        let max_key = matching
            .iter()
            .map(|e| (e.scope_depth, e.weight))
            .max()
            .unwrap();

        let mut top_candidates: Vec<FocusEntry> = Vec::new();
        for e in matching {
            if (e.scope_depth, e.weight) == max_key {
                if !top_candidates
                    .iter()
                    .any(|prev| prev.name == e.name && prev.domain == e.domain)
                {
                    top_candidates.push(e.clone());
                }
            }
        }

        match top_candidates.len() {
            0 => FocusResolution::Missing,
            1 => FocusResolution::Unique(top_candidates.into_iter().next().unwrap()),
            _ => FocusResolution::Ambiguous(top_candidates),
        }
    }
}

// ============================================================================
// 2. Canonical Combinator Algebra (`CombExpr`) & Symbol Table
// ============================================================================

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CombExpr {
    /// Atomic symbol / entity / literal
    Atom(String),
    /// Field projection (`x之f`)
    FieldProj { base: Box<CombExpr>, field: String },
    /// `其` anaphor resolved deterministically via `临`
    AnaphorQi {
        field_hint: Option<String>,
        domain_hint: Option<String>,
    },
    /// Arity-driven zero ellipsis resolved deterministically via `临`
    ZeroEllipsis {
        expected_role: String,
        domain_hint: Option<String>,
    },
    /// 1. `所`: Adjoint transpose transforming verb/relation `V` to patient image `Im(V)`
    SuoAdjoint {
        verb: Box<CombExpr>,
        agent: Option<Box<CombExpr>>,
    },
    /// 2. `者`: Subset compression condensing predicate fiber `P` into `{x : X | P x}`
    ZheCompress {
        pred: Box<CombExpr>,
        carrier_hint: Option<String>,
    },
    /// 3. `使` / `令` (causative): Higher-order lift into surgical intervention `施`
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
    /// 5. `于`: Carrier / channel / horizon anchoring (`<expr>于<anchor>`)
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
    LocalLet { name: String, value: Box<CombExpr> },
    /// 8. Classical inversion / role permutation (OVS / `唯X是V` / `X，Y V之`)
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
    /// Sequential composition `f ; g`
    Seq(Vec<CombExpr>),
}

/// Strictly declared module symbol table (zero hardcoded story words).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CombSymbolTable {
    /// Record carrier name -> field names
    pub records: BTreeMap<String, Vec<String>>,
    /// Declared operator name -> `[(param_name, param_domain)]` (drives deterministic ZeroEllipsis)
    pub operators: BTreeMap<String, Vec<(String, String)>>,
    /// Declared morphism/window name -> `(dom_carrier, cod_carrier)`
    pub morphisms: BTreeMap<String, (String, String)>,
    /// Declared unary/binary predicates or verbs (usable with `所` / `者` / `使` / inversions)
    pub predicates: BTreeSet<String>,
    /// Declared causative verbs/actions (e.g. `绝`, `止`, `断` when explicitly declared)
    pub causative_verbs: BTreeSet<String>,
    /// Declared `立喻曰` bridge names
    pub yu_names: BTreeSet<String>,
    /// Registered multi-character atomic identifiers never split on `所/者/契/裂/喻/使/令/以/于`
    pub atomic_symbols: BTreeSet<String>,
}

impl CombSymbolTable {
    pub fn register_record(&mut self, name: &str, fields: &[(String, String)]) {
        self.atomic_symbols.insert(String::from(name));
        let mut fnames = Vec::with_capacity(fields.len());
        for (f, _) in fields {
            fnames.push(f.clone());
            self.atomic_symbols.insert(f.clone());
        }
        self.records.insert(String::from(name), fnames);
    }

    pub fn register_operator(&mut self, name: &str, params: &[(String, String)]) {
        self.atomic_symbols.insert(String::from(name));
        self.predicates.insert(String::from(name));
        self.operators.insert(String::from(name), params.to_vec());
    }

    pub fn register_morphism(&mut self, name: &str, dom: &str, cod: &str) {
        self.atomic_symbols.insert(String::from(name));
        self.predicates.insert(String::from(name));
        self.morphisms
            .insert(String::from(name), (String::from(dom), String::from(cod)));
    }

    pub fn register_predicate(&mut self, name: &str) {
        self.atomic_symbols.insert(String::from(name));
        self.predicates.insert(String::from(name));
    }

    pub fn register_causative_verb(&mut self, name: &str) {
        self.atomic_symbols.insert(String::from(name));
        self.predicates.insert(String::from(name));
        self.causative_verbs.insert(String::from(name));
    }

    pub fn register_yu(&mut self, name: &str) {
        self.atomic_symbols.insert(String::from(name));
        self.yu_names.insert(String::from(name));
    }

    pub fn register_atom(&mut self, name: &str) {
        if !name.is_empty() {
            self.atomic_symbols.insert(String::from(name));
        }
    }

    fn all_verbs_longest_first(&self) -> Vec<&str> {
        let mut set: BTreeSet<&str> = BTreeSet::new();
        for v in &self.predicates {
            set.insert(v.as_str());
        }
        for v in &self.causative_verbs {
            set.insert(v.as_str());
        }
        for v in self.operators.keys() {
            set.insert(v.as_str());
        }
        for v in self.morphisms.keys() {
            set.insert(v.as_str());
        }
        let mut list: Vec<&str> = set.into_iter().collect();
        list.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
        list
    }

    fn longest_yu_prefix<'a>(&self, s: &'a str) -> Option<(&'a str, &'a str)> {
        let mut best: Option<(&str, &str)> = None;
        for yn in &self.yu_names {
            if let Some(rest) = s.strip_prefix(yn.as_str()) {
                if best.map_or(true, |(b, _)| yn.len() > b.len()) {
                    best = Some((&s[..yn.len()], rest));
                }
            }
        }
        best
    }

    fn longest_morphism_prefix<'a>(&self, s: &'a str) -> Option<(&'a str, &'a str)> {
        let mut best: Option<(&str, &str)> = None;
        for m in self.morphisms.keys() {
            if let Some(rest) = s.strip_prefix(m.as_str()) {
                if best.map_or(true, |(b, _)| m.len() > b.len()) {
                    best = Some((&s[..m.len()], rest));
                }
            }
        }
        best
    }

    fn longest_operator_prefix<'a>(&self, s: &'a str) -> Option<(&'a str, &'a str)> {
        let mut best: Option<(&str, &str)> = None;
        for op in self.operators.keys() {
            if let Some(rest) = s.strip_prefix(op.as_str()) {
                if best.map_or(true, |(b, _)| op.len() > b.len()) {
                    best = Some((&s[..op.len()], rest));
                }
            }
        }
        best
    }

    fn has_declared_field(&self, field: &str) -> bool {
        self.records
            .values()
            .any(|fs| fs.iter().any(|f| f == field))
    }
}

/// Deterministic lowering of a Classical Chinese Wen 4.0 clause or expression into `CombExpr`.
///
/// `in_existential_or_def_pred = true` preserves `有<x>属<T>使<P>` / `谓...使<P>` existential
/// binder-body syntax untouched (never lifting existential `使` into `CausativeLift`).
pub fn lower_to_comb_expr(
    input: &str,
    syms: &CombSymbolTable,
    in_existential_or_def_pred: bool,
) -> CombExpr {
    let s = input.trim().trim_end_matches('。').trim();
    if s.is_empty() {
        return CombExpr::Atom(String::new());
    }

    // 0a. Sequential composition across `；`
    if s.contains('；') {
        let parts: Vec<CombExpr> = s
            .split('；')
            .map(str::trim)
            .filter(|p| !p.is_empty())
            .map(|p| lower_to_comb_expr(p, syms, in_existential_or_def_pred))
            .collect();
        if parts.len() == 1 {
            return parts.into_iter().next().unwrap();
        }
        return CombExpr::Seq(parts);
    }

    // 0b. Longest-match atomic symbol protection (never split `执者`, `盛水于器`, `所求竭步`, etc.)
    if syms.atomic_symbols.contains(s) {
        return CombExpr::Atom(String::from(s));
    }

    // 1. Explicit `施喻<yu_name>于<src>（为<target_alias>）？`
    if let Some(after) = s.strip_prefix("施喻") {
        let (yu_name, rest) = if let Some((yn, r)) = syms.longest_yu_prefix(after) {
            (yn, r)
        } else if let Some(pos) = after.find('于') {
            (after[..pos].trim(), &after[pos..])
        } else {
            (after.trim(), "")
        };
        if let Some(after_yu) = rest.strip_prefix('于') {
            let (src, target_alias) = match after_yu.find('为') {
                Some(w) => (
                    after_yu[..w].trim(),
                    Some(String::from(after_yu[w + '为'.len_utf8()..].trim())),
                ),
                None => (after_yu.trim(), None),
            };
            return CombExpr::YuApply {
                yu_name: String::from(yu_name),
                source_arg: Box::new(lower_to_comb_expr(src, syms, false)),
                target_alias,
            };
        }
    }

    // 2. `令<lhs>为<rhs>` (disambiguates `喻` application vs bridge morphism vs ANF local let)
    if let Some(after_ling) = s.strip_prefix('令') {
        if let Some(wei) = after_ling.find('为') {
            let lhs = after_ling[..wei].trim();
            let rhs = after_ling[wei + '为'.len_utf8()..].trim();
            // 2a. `令<target>为<yu>喻<src>`
            if let Some((yn, after_y)) = syms.longest_yu_prefix(rhs) {
                if let Some(src) = after_y.strip_prefix('喻') {
                    return CombExpr::YuApply {
                        yu_name: String::from(yn),
                        source_arg: Box::new(lower_to_comb_expr(src.trim(), syms, false)),
                        target_alias: Some(String::from(lhs)),
                    };
                }
            }
            if let Some(yu_pos) = rhs.find('喻') {
                let yn = rhs[..yu_pos].trim();
                let src = rhs[yu_pos + '喻'.len_utf8()..].trim();
                if !yn.is_empty() && !src.is_empty() && syms.yu_names.contains(yn) {
                    return CombExpr::YuApply {
                        yu_name: String::from(yn),
                        source_arg: Box::new(lower_to_comb_expr(src, syms, false)),
                        target_alias: Some(String::from(lhs)),
                    };
                }
            }
            // 2b. `令<target>为<morph>于<src>`
            if let Some((m, after_m)) = syms.longest_morphism_prefix(rhs) {
                if let Some(src) = after_m.strip_prefix('于') {
                    return CombExpr::LocalLet {
                        name: String::from(lhs),
                        value: Box::new(CombExpr::CarrierAnchor {
                            expr: Box::new(CombExpr::Atom(String::from(m))),
                            anchor: Box::new(lower_to_comb_expr(src.trim(), syms, false)),
                        }),
                    };
                }
            }
            // 2c. Standard ANF local let `令<x>为<v>`
            return CombExpr::LocalLet {
                name: String::from(lhs),
                value: Box::new(lower_to_comb_expr(rhs, syms, false)),
            };
        }
    }

    // 3. Explicit surgical intervention `施...`
    if let Some(after_shi) = s.strip_prefix('施') {
        // 3a. `施于<anchor><action>`
        if let Some(after_yu) = after_shi.strip_prefix('于') {
            if let Some((anchor_s, act_s)) = after_yu.split_once('为') {
                return CombExpr::CarrierAnchor {
                    expr: Box::new(CombExpr::SurgicalDo {
                        op: Box::new(CombExpr::Atom(String::from("施"))),
                        args: vec![(
                            String::from("value"),
                            lower_to_comb_expr(act_s.trim(), syms, false),
                        )],
                    }),
                    anchor: Box::new(lower_to_comb_expr(anchor_s.trim(), syms, false)),
                };
            }
        }
        // 3b. `施<op>以<arg1>与<arg2>` (with arity-driven ZeroEllipsis when args < declared params)
        if let Some((op_name, after_op)) = syms.longest_operator_prefix(after_shi) {
            let params = syms.operators.get(op_name).cloned().unwrap_or_default();
            let mut raw_args: Vec<&str> = Vec::new();
            let arg_body = after_op.strip_prefix('以').unwrap_or(after_op).trim();
            if !arg_body.is_empty() {
                let main_part = arg_body.split('，').next().unwrap_or(arg_body).trim();
                for seg in main_part.split('与') {
                    for sub in seg.split('、') {
                        let t = sub.trim();
                        if !t.is_empty() {
                            raw_args.push(t);
                        }
                    }
                }
            }
            let mut bound_args = Vec::new();
            for (idx, a) in raw_args.iter().enumerate() {
                let slot = params
                    .get(idx)
                    .map(|(pn, _)| pn.clone())
                    .unwrap_or_else(|| format!("arg{}", idx));
                bound_args.push((slot, lower_to_comb_expr(a, syms, false)));
            }
            // Deterministic arity-driven ZeroEllipsis for omitted declared parameters
            if raw_args.len() < params.len() {
                for (p_name, p_dom) in &params[raw_args.len()..] {
                    bound_args.push((
                        p_name.clone(),
                        CombExpr::ZeroEllipsis {
                            expected_role: p_name.clone(),
                            domain_hint: Some(p_dom.clone()),
                        },
                    ));
                }
            }
            return CombExpr::SurgicalDo {
                op: Box::new(CombExpr::Atom(String::from(op_name))),
                args: bound_args,
            };
        }
    }

    // 4. Classical Chinese Inversions (OVS / `唯<Patient>是<Verb>` / `<Patient>，<Agent><Verb>之`)
    // 4a. `唯<Patient>是<Verb>`
    if let Some(after_wei) = s.strip_prefix('唯') {
        if let Some(shi_pos) = after_wei.find('是') {
            let patient = after_wei[..shi_pos].trim();
            let verb = after_wei[shi_pos + '是'.len_utf8()..].trim();
            if !patient.is_empty() && !verb.is_empty() {
                return CombExpr::RoleFlipApply {
                    verb: Box::new(lower_to_comb_expr(verb, syms, false)),
                    patient_first: Box::new(lower_to_comb_expr(patient, syms, false)),
                    agent: None,
                };
            }
        }
    }

    // 4b. `<Patient>，<Agent><Verb>之` (fronting patient with resumptive `之`)
    if let Some(body_no_zhi) = s.strip_suffix('之') {
        if let Some((patient_s, agent_verb_s)) = body_no_zhi.split_once('，') {
            let patient = patient_s.trim();
            let av = agent_verb_s.trim();
            for verb in syms.all_verbs_longest_first() {
                if let Some(agent_s) = av.strip_suffix(verb) {
                    let agent = agent_s.trim();
                    if !patient.is_empty() && !agent.is_empty() {
                        return CombExpr::RoleFlipApply {
                            verb: Box::new(CombExpr::Atom(String::from(verb))),
                            patient_first: Box::new(lower_to_comb_expr(patient, syms, false)),
                            agent: Some(Box::new(lower_to_comb_expr(agent, syms, false))),
                        };
                    }
                }
            }
        }
    }

    // 5. Preposed instrument `以<Inst><Verb><Obj>`
    if let Some(after_yi) = s.strip_prefix('以') {
        // Scan for registered verb/op/morphism inside `after_yi` (leaving non-empty instrument prefix)
        let verbs = syms.all_verbs_longest_first();
        let mut best_match: Option<(usize, &str)> = None;
        for verb in &verbs {
            if let Some(pos) = after_yi.find(verb) {
                if pos > 0 {
                    let take = match best_match {
                        None => true,
                        Some((best_pos, best_v)) => {
                            pos < best_pos || (pos == best_pos && verb.len() > best_v.len())
                        }
                    };
                    if take {
                        best_match = Some((pos, *verb));
                    }
                }
            }
        }
        if let Some((vpos, verb)) = best_match {
            let inst = after_yi[..vpos].trim();
            let obj_s = after_yi[vpos + verb.len()..].trim();
            let object = if obj_s.is_empty() {
                None
            } else {
                Some(Box::new(lower_to_comb_expr(obj_s, syms, false)))
            };
            return CombExpr::InstrumentBind {
                instrument: Box::new(lower_to_comb_expr(inst, syms, false)),
                verb: Box::new(CombExpr::Atom(String::from(verb))),
                object,
            };
        }
    }

    // 6. Causative `使` / `令` (strictly outside existential `有...属...使...` / `谓...使...`)
    if !in_existential_or_def_pred {
        if let Some(after_caus) = s.strip_prefix('使').or_else(|| s.strip_prefix('令')) {
            if !after_caus.contains('为') {
                // Split into `<target><pred>` using declared predicates/verbs as suffix, or fallback last verb
                for verb in syms.all_verbs_longest_first() {
                    if let Some(tgt_s) = after_caus.strip_suffix(verb) {
                        let tgt = tgt_s.trim();
                        if !tgt.is_empty() {
                            let target_expr = lower_to_comb_expr(tgt, syms, false);
                            let lift = CombExpr::CausativeLift {
                                target: Box::new(target_expr.clone()),
                                effect_pred: Box::new(CombExpr::Atom(String::from(verb))),
                            };
                            return CombExpr::SurgicalDo {
                                op: Box::new(lift),
                                args: vec![(String::from("target"), target_expr)],
                            };
                        }
                    }
                }
            }
        }

        // Transitive-causative verb-object `<CausativeVerb><Target>` (e.g. `绝其粮道` / `绝其之粮道`)
        let mut best_cv: Option<&str> = None;
        for cv in &syms.causative_verbs {
            if s.starts_with(cv.as_str())
                && s.len() > cv.len()
                && best_cv.map_or(true, |b| cv.len() > b.len())
            {
                best_cv = Some(cv.as_str());
            }
        }
        if let Some(cv) = best_cv {
            let tgt_raw = s[cv.len()..].trim();
            if !tgt_raw.is_empty() {
                let target_expr = lower_to_comb_expr(tgt_raw, syms, false);
                let lift = CombExpr::CausativeLift {
                    target: Box::new(target_expr.clone()),
                    effect_pred: Box::new(CombExpr::Atom(String::from(cv))),
                };
                return CombExpr::SurgicalDo {
                    op: Box::new(lift),
                    args: vec![(String::from("target"), target_expr)],
                };
            }
        }
    }

    // 7. `者` (Predicate fiber subset compression: `<Pred>者`, including `所<V>者`)
    if let Some(pred_s) = s.strip_suffix('者') {
        let pred_t = pred_s.trim();
        if !pred_t.is_empty() {
            return CombExpr::ZheCompress {
                pred: Box::new(lower_to_comb_expr(pred_t, syms, in_existential_or_def_pred)),
                carrier_hint: None,
            };
        }
    }

    // 8. `所` (Adjoint transpose to patient image domain `Im`: `所<V>` or `<Agent>所<V>`)
    if let Some(suo_pos) = s.find('所') {
        let before = s[..suo_pos].trim();
        let after = s[suo_pos + '所'.len_utf8()..].trim();
        if !after.is_empty() {
            let agent = if before.is_empty() {
                None
            } else {
                Some(Box::new(lower_to_comb_expr(before, syms, false)))
            };
            return CombExpr::SuoAdjoint {
                verb: Box::new(lower_to_comb_expr(after, syms, false)),
                agent,
            };
        }
    }

    // 9. `于` (Carrier / channel / horizon anchoring: `<expr>于<anchor>`)
    if let Some(yu_pos) = s.rfind('于') {
        let lhs = s[..yu_pos].trim();
        let rhs = s[yu_pos + '于'.len_utf8()..].trim();
        if !lhs.is_empty() && !rhs.is_empty() {
            return CombExpr::CarrierAnchor {
                expr: Box::new(lower_to_comb_expr(lhs, syms, in_existential_or_def_pred)),
                anchor: Box::new(lower_to_comb_expr(rhs, syms, false)),
            };
        }
    }

    // 10. `其` anaphor & `之` field projection
    if s == "其" {
        return CombExpr::AnaphorQi {
            field_hint: None,
            domain_hint: None,
        };
    }
    if let Some((base_s, field_s)) = s.rsplit_once('之') {
        let b = base_s.trim();
        let f = field_s.trim();
        if !b.is_empty() && !f.is_empty() {
            let base = if b == "其" {
                CombExpr::AnaphorQi {
                    field_hint: Some(String::from(f)),
                    domain_hint: None,
                }
            } else {
                lower_to_comb_expr(b, syms, false)
            };
            return CombExpr::FieldProj {
                base: Box::new(base),
                field: String::from(f),
            };
        }
    }
    // Action-clause classical possessive `其<declared_field>` (e.g. `其粮道` inside `绝其粮道`)
    if let Some(after_qi) = s.strip_prefix('其') {
        let f = after_qi.trim();
        if !f.is_empty() && syms.has_declared_field(f) {
            return CombExpr::FieldProj {
                base: Box::new(CombExpr::AnaphorQi {
                    field_hint: Some(String::from(f)),
                    domain_hint: None,
                }),
                field: String::from(f),
            };
        }
    }

    // 11. Arity-driven ZeroEllipsis on bare operator invocation `<op>` with arity k >= 1
    if let Some(params) = syms.operators.get(s) {
        if !params.is_empty() {
            let args = params
                .iter()
                .map(|(pn, pd)| {
                    (
                        pn.clone(),
                        CombExpr::ZeroEllipsis {
                            expected_role: pn.clone(),
                            domain_hint: Some(pd.clone()),
                        },
                    )
                })
                .collect();
            return CombExpr::SurgicalDo {
                op: Box::new(CombExpr::Atom(String::from(s))),
                args,
            };
        }
    }

    CombExpr::Atom(String::from(s))
}

/// Deterministically resolve all `AnaphorQi` and `ZeroEllipsis` nodes in `expr` against `FocusStack` (`临`).
/// Any 0-candidate or >=2 equal-weight same-scope tie fails closed with `E-WEN4-PRONOUN-AMBIG`.
pub fn resolve_comb_expr(
    expr: &CombExpr,
    focus: &FocusStack,
    record_fields: &BTreeMap<String, Vec<String>>,
) -> Result<CombExpr, FocusError> {
    match expr {
        CombExpr::Atom(s) => Ok(CombExpr::Atom(s.clone())),
        CombExpr::AnaphorQi {
            field_hint,
            domain_hint,
        } => match focus.resolve_focus(domain_hint.as_deref(), field_hint.as_deref(), record_fields)
        {
            FocusResolution::Unique(e) => Ok(CombExpr::Atom(e.name)),
            FocusResolution::Missing => Err(FocusError {
                code: "E-WEN4-PRONOUN-AMBIG",
                detail: format!(
                    "pronoun '其' has zero matching candidates in 临 (domain={:?}, field={:?})",
                    domain_hint, field_hint
                ),
                candidates: Vec::new(),
            }),
            FocusResolution::Ambiguous(cs) => {
                let names: Vec<String> = cs.into_iter().map(|c| c.name).collect();
                Err(FocusError {
                    code: "E-WEN4-PRONOUN-AMBIG",
                    detail: format!(
                        "pronoun '其' tied across {} equal-weight candidates in 临 ({:?})",
                        names.len(),
                        names
                    ),
                    candidates: names,
                })
            }
        },
        CombExpr::ZeroEllipsis {
            expected_role,
            domain_hint,
        } => match focus.resolve_focus(domain_hint.as_deref(), None, record_fields) {
            FocusResolution::Unique(e) => Ok(CombExpr::Atom(e.name)),
            FocusResolution::Missing => Err(FocusError {
                code: "E-WEN4-PRONOUN-AMBIG",
                detail: format!(
                    "zero-ellipsis role '{}' has zero matching candidates in 临 (domain={:?})",
                    expected_role, domain_hint
                ),
                candidates: Vec::new(),
            }),
            FocusResolution::Ambiguous(cs) => {
                let names: Vec<String> = cs.into_iter().map(|c| c.name).collect();
                Err(FocusError {
                    code: "E-WEN4-PRONOUN-AMBIG",
                    detail: format!(
                        "zero-ellipsis role '{}' tied across {} equal-weight candidates in 临 ({:?})",
                        expected_role,
                        names.len(),
                        names
                    ),
                    candidates: names,
                })
            }
        },
        CombExpr::FieldProj { base, field } => Ok(CombExpr::FieldProj {
            base: Box::new(resolve_comb_expr(base, focus, record_fields)?),
            field: field.clone(),
        }),
        CombExpr::SuoAdjoint { verb, agent } => Ok(CombExpr::SuoAdjoint {
            verb: Box::new(resolve_comb_expr(verb, focus, record_fields)?),
            agent: match agent {
                Some(a) => Some(Box::new(resolve_comb_expr(a, focus, record_fields)?)),
                None => None,
            },
        }),
        CombExpr::ZheCompress { pred, carrier_hint } => Ok(CombExpr::ZheCompress {
            pred: Box::new(resolve_comb_expr(pred, focus, record_fields)?),
            carrier_hint: carrier_hint.clone(),
        }),
        CombExpr::CausativeLift {
            target,
            effect_pred,
        } => Ok(CombExpr::CausativeLift {
            target: Box::new(resolve_comb_expr(target, focus, record_fields)?),
            effect_pred: Box::new(resolve_comb_expr(effect_pred, focus, record_fields)?),
        }),
        CombExpr::InstrumentBind {
            instrument,
            verb,
            object,
        } => Ok(CombExpr::InstrumentBind {
            instrument: Box::new(resolve_comb_expr(instrument, focus, record_fields)?),
            verb: Box::new(resolve_comb_expr(verb, focus, record_fields)?),
            object: match object {
                Some(o) => Some(Box::new(resolve_comb_expr(o, focus, record_fields)?)),
                None => None,
            },
        }),
        CombExpr::CarrierAnchor { expr: inner, anchor } => Ok(CombExpr::CarrierAnchor {
            expr: Box::new(resolve_comb_expr(inner, focus, record_fields)?),
            anchor: Box::new(resolve_comb_expr(anchor, focus, record_fields)?),
        }),
        CombExpr::SurgicalDo { op, args } => {
            let r_op = resolve_comb_expr(op, focus, record_fields)?;
            let mut r_args = Vec::with_capacity(args.len());
            for (slot, a) in args {
                r_args.push((slot.clone(), resolve_comb_expr(a, focus, record_fields)?));
            }
            Ok(CombExpr::SurgicalDo {
                op: Box::new(r_op),
                args: r_args,
            })
        }
        CombExpr::LocalLet { name, value } => Ok(CombExpr::LocalLet {
            name: name.clone(),
            value: Box::new(resolve_comb_expr(value, focus, record_fields)?),
        }),
        CombExpr::RoleFlipApply {
            verb,
            patient_first,
            agent,
        } => Ok(CombExpr::RoleFlipApply {
            verb: Box::new(resolve_comb_expr(verb, focus, record_fields)?),
            patient_first: Box::new(resolve_comb_expr(patient_first, focus, record_fields)?),
            agent: match agent {
                Some(a) => Some(Box::new(resolve_comb_expr(a, focus, record_fields)?)),
                None => None,
            },
        }),
        CombExpr::YuApply {
            yu_name,
            source_arg,
            target_alias,
        } => Ok(CombExpr::YuApply {
            yu_name: yu_name.clone(),
            source_arg: Box::new(resolve_comb_expr(source_arg, focus, record_fields)?),
            target_alias: target_alias.clone(),
        }),
        CombExpr::Seq(steps) => {
            let mut out = Vec::with_capacity(steps.len());
            for st in steps {
                out.push(resolve_comb_expr(st, focus, record_fields)?);
            }
            Ok(CombExpr::Seq(out))
        }
    }
}

// ============================================================================
// 3. First-Class `喻` Lax Functor Dual Ledger Parser, Composition & Boundary Check
// ============================================================================

/// Parsed `立喻曰<名>，自<源域>至<靶域>，契<保真表>，裂<失真表>（，量容<宽容>）？（，隶<壁>）？（，谓<体>）？`
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParsedYuDecl {
    pub name: String,
    pub source_domain: String,
    pub target_domain: String,
    pub preserved_qi: Vec<String>,
    pub discarded_lieyun: Vec<String>,
    pub lax_slack: Option<String>,
    pub wall_taint: WallTaint,
    pub body: Option<String>,
}

/// Registered `喻` bridge inside a goal/elab compiler environment.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct YuBridgeRecord {
    pub id: ConstId,
    pub name: String,
    pub source_domain: String,
    pub target_domain: String,
    pub preserved_qi: Vec<String>,
    pub discarded_lieyun: Vec<String>,
    pub discarded_consts: Vec<ConstId>,
    pub lax_slack: Option<String>,
    pub taint: WallTaint,
}

/// Parse the body of a `立喻曰...` sentence deterministically.
pub fn parse_yu_decl(rest: &str, default_taint: WallTaint) -> Result<ParsedYuDecl, &'static str> {
    let mut name = String::new();
    let mut source_domain = String::new();
    let mut target_domain = String::new();
    let mut preserved_qi = Vec::new();
    let mut discarded_lieyun = Vec::new();
    let mut lax_slack = None;
    let mut wall_taint = default_taint;
    let mut body = None;

    let mut cursor = rest.trim().trim_end_matches('。').trim();
    let mut first = true;
    while !cursor.is_empty() {
        let (piece, next) = if !first && cursor.trim_start().starts_with('谓') {
            (cursor.trim(), "")
        } else {
            match cursor.find('，') {
                Some(idx) => (cursor[..idx].trim(), &cursor[idx + '，'.len_utf8()..]),
                None => (cursor.trim(), ""),
            }
        };
        if first {
            name = String::from(piece);
            first = false;
        } else if let Some(after_zi) = piece.strip_prefix('自') {
            if let Some(zhi) = after_zi.find('至') {
                source_domain = String::from(after_zi[..zhi].trim());
                target_domain = String::from(after_zi[zhi + '至'.len_utf8()..].trim());
            }
        } else if let Some(after_qi) = piece.strip_prefix('契') {
            for item in after_qi.split('、') {
                let t = item.trim();
                if !t.is_empty() {
                    preserved_qi.push(String::from(t));
                }
            }
        } else if let Some(after_lie) = piece.strip_prefix("裂蕴").or_else(|| piece.strip_prefix('裂'))
        {
            for item in after_lie.split('、') {
                let t = item.trim();
                if !t.is_empty() {
                    discarded_lieyun.push(String::from(t));
                }
            }
        } else if let Some(after_sl) = piece.strip_prefix("量容") {
            let t = after_sl.trim();
            if !t.is_empty() {
                lax_slack = Some(String::from(t));
            }
        } else if let Some(after_li) = piece.strip_prefix('隶') {
            wall_taint = match after_li.trim() {
                "理" => WallTaint::pure_s1(),
                "验" => WallTaint::s2(),
                "愿" => WallTaint::s3(),
                "闻" => WallTaint::u(),
                "运" => WallTaint::eff(),
                _ => default_taint,
            };
        } else if let Some(after_wei) = piece.strip_prefix('谓') {
            body = Some(String::from(after_wei.trim()));
            break;
        }
        cursor = next;
    }

    if name.is_empty() || source_domain.is_empty() || target_domain.is_empty() {
        return Err("E-WEN4-SYNTAX");
    }

    Ok(ParsedYuDecl {
        name,
        source_domain,
        target_domain,
        preserved_qi,
        discarded_lieyun,
        lax_slack,
        wall_taint,
        body,
    })
}

/// Lax functor composition `yu2 ∘ yu1` (`A ~> B ~> C`):
/// - `preserved_qi` shrinks to invariants preserved by BOTH stages.
/// - `discarded_lieyun` grows monotonically (`yu1.discarded ∪ yu2.discarded`).
/// - `discarded_consts` unions monotonically.
pub fn compose_yu_ledgers(
    composed_id: ConstId,
    composed_name: impl Into<String>,
    yu1: &YuBridgeRecord,
    yu2: &YuBridgeRecord,
) -> YuBridgeRecord {
    let preserved_qi: Vec<String> = yu1
        .preserved_qi
        .iter()
        .filter(|inv| yu2.preserved_qi.contains(*inv))
        .cloned()
        .collect();
    let mut discarded_lieyun = yu1.discarded_lieyun.clone();
    for d in &yu2.discarded_lieyun {
        if !discarded_lieyun.contains(d) {
            discarded_lieyun.push(d.clone());
        }
    }
    let mut discarded_consts = yu1.discarded_consts.clone();
    for &c in &yu2.discarded_consts {
        if !discarded_consts.contains(&c) {
            discarded_consts.push(c);
        }
    }
    YuBridgeRecord {
        id: composed_id,
        name: composed_name.into(),
        source_domain: yu1.source_domain.clone(),
        target_domain: yu2.target_domain.clone(),
        preserved_qi,
        discarded_lieyun,
        discarded_consts,
        lax_slack: yu2.lax_slack.clone().or_else(|| yu1.lax_slack.clone()),
        taint: yu1.taint.join(yu2.taint),
    }
}

/// Check whether a clause/text violates `喻逾其界` for a given `YuBridgeRecord`.
/// Returns `Some(offending_dim)` when any `d ∈ yu.discarded_lieyun` is referenced outside
/// strictly longer `p ∈ yu.preserved_qi` identifiers.
pub fn find_yu_discarded_violation<'a>(
    text: &str,
    yu: &'a YuBridgeRecord,
) -> Option<&'a str> {
    for dim in &yu.discarded_lieyun {
        if dim.is_empty() {
            continue;
        }
        let mut cleaned = String::from(text);
        for p in &yu.preserved_qi {
            if p.len() > dim.len() && p.contains(dim.as_str()) {
                cleaned = cleaned.replace(p.as_str(), "");
            }
        }
        if cleaned.contains(dim.as_str()) {
            return Some(dim.as_str());
        }
    }
    None
}

/// Build the canonical `PrecondHeader` for a `YuBridgeRecord` (shared identically by goal & elab).
pub fn build_yu_precond_header(yu: &YuBridgeRecord) -> PrecondHeader {
    PrecondHeader::with_expr(PrecondExpr::yu_dual_ledger(
        yu.name.clone(),
        yu.preserved_qi.clone(),
        yu.discarded_lieyun.clone(),
    ))
}

/// Build the canonical μCIC `Term` encoding for `所` (`SuoAdjoint`) patient image `Im(V)`
/// or `者` (`ZheCompress`) subset compression `{x : X | P x}` using `CID_EXISTS`!
pub fn compile_suo_or_zhe_to_ucic(
    expr: &CombExpr,
    carrier_ty: Term,
    pred_term: Term,
    cid_exists: ConstId,
) -> Term {
    match expr {
        CombExpr::SuoAdjoint { agent: None, .. } | CombExpr::ZheCompress { .. } => {
            // Exists (x : Carrier), pred x  ==  App(App(Const(CID_EXISTS, [Level::one()]), carrier_ty), pred_term)
            Term::app(
                Term::app(
                    Term::const_with(cid_exists, vec![daoli_kernel_v2::Level::one()]),
                    carrier_ty,
                ),
                pred_term,
            )
        }
        CombExpr::SuoAdjoint { agent: Some(_), .. } => {
            // Direct application for anchored `<Agent>所<V>`: `pred_term` applied to witness
            pred_term
        }
        _ => pred_term,
    }
}
