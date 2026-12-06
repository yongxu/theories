//! Canonical `cgg-wall3-v1` `SemExpr` AST Reconstruction, Structural `AstHash`,
//! and Polarity-Aware FW1 / FW2 / `[U]` Checking (`Op 15`).
//!
//! Pure `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, zero floats,
//! zero `HashMap`/`HashSet`, zero non-test `.unwrap()`/`.expect()`.

#![forbid(unsafe_code)]

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::ir::{CombinatorSymbol, Diagnostic, Stratum};
use crate::json::Value;

use super::chart::{fnv1a_step, rule_ids, Chart};
use super::lex::{CompositionFate, ExactRat};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemNode {
    pub operator_kind: String,
    pub cgg_kind: String,
    pub label: String,
    pub sym: CombinatorSymbol,
    pub stratum: Stratum,
    pub offers: BTreeSet<u32>,
    pub unmapped_yet: bool,
    pub glyph: String,
    pub fate: CompositionFate,
    pub idiom_drift: bool,
    pub idiom_coord: Option<String>,
    pub is_fw1_monitor: bool,
    pub is_eternal_claim: bool,
    pub neutral_verb_ops: bool,
    pub exact_rat: Option<ExactRat>,
    pub cmp_op: Option<String>,
    pub args: Vec<SemNode>,
    pub roles: Vec<(String, SemNode)>,
}

impl SemNode {
    pub fn structural_hash(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        h = fnv1a_step(h, self.operator_kind.as_bytes());
        h = fnv1a_step(h, b"|");
        h = fnv1a_step(h, self.label.as_bytes());
        h = fnv1a_step(h, &self.sym.const_id().to_le_bytes());
        h = fnv1a_step(h, self.stratum.as_str().as_bytes());
        h = fnv1a_step(h, &[self.fate.rank()]);
        h = fnv1a_step(h, &(self.args.len() as u32).to_le_bytes());
        for a in &self.args {
            h = fnv1a_step(h, &a.structural_hash().to_le_bytes());
        }
        h = fnv1a_step(h, &(self.roles.len() as u32).to_le_bytes());
        for (k, v) in &self.roles {
            h = fnv1a_step(h, k.as_bytes());
            h = fnv1a_step(h, &v.structural_hash().to_le_bytes());
        }
        h
    }

    pub fn join_stratum_from_children(&mut self) {
        let mut acc = self.stratum;
        let mut offers = self.offers.clone();
        for c in self.args.iter().chain(self.roles.iter().map(|(_, v)| v)) {
            if let Some(s) = acc.join_isolated(c.stratum) {
                acc = s;
            } else {
                acc = Stratum::U;
            }
            offers.extend(c.offers.iter().copied());
        }
        self.stratum = acc;
        self.offers = offers;
    }

    pub fn to_cgg_wire_json(&self) -> Value {
        let offers_arr: Vec<Value> = self.offers.iter().map(|&o| Value::u64_num(u64::from(o))).collect();
        let taint = Value::object(&[
            ("stratum", Value::from(self.stratum.as_str())),
            ("offers", Value::Array(offers_arr)),
            ("eff_vars", Value::Array(Vec::new())),
        ]);

        let mut meta_items: Vec<(&str, Value)> = Vec::new();
        if self.unmapped_yet {
            meta_items.push(("glyph", Value::from(self.glyph.as_str())));
            meta_items.push(("status", Value::from("依然未知")));
            meta_items.push(("unmapped", Value::from(self.glyph.as_str())));
        }
        if self.idiom_drift {
            meta_items.push(("idiom_drift", Value::Bool(true)));
            if let Some(ref c) = self.idiom_coord {
                meta_items.push(("coord", Value::from(c.as_str())));
            }
        }
        if self.is_fw1_monitor {
            meta_items.push(("fw1_monitor", Value::Bool(true)));
        }
        if self.is_eternal_claim {
            meta_items.push(("eternal_claim", Value::Bool(true)));
        }
        if self.neutral_verb_ops {
            meta_items.push(("neutral_verb", Value::Bool(true)));
            meta_items.push((
                "graph_ops",
                Value::Array(vec![
                    Value::from("add_edge:held_by"),
                    Value::from("restrict_transitions:free_move"),
                ]),
            ));
        }
        if let Some(r) = self.exact_rat {
            meta_items.push(("exact_rat", r.to_json_value()));
        }
        if let Some(ref op) = self.cmp_op {
            meta_items.push(("cmp_op", Value::from(op.as_str())));
        }
        meta_items.push(("fate", Value::from(self.fate.as_str())));

        let args_arr: Vec<Value> = self.args.iter().map(|a| a.to_cgg_wire_json()).collect();
        let mut role_order: Vec<Value> = Vec::with_capacity(self.roles.len());
        let mut role_map = alloc::collections::BTreeMap::new();
        for (k, v) in &self.roles {
            role_order.push(Value::from(k.as_str()));
            role_map.insert(k.clone(), v.to_cgg_wire_json());
        }

        Value::object(&[
            ("operator_kind", Value::from(self.operator_kind.as_str())),
            ("kind", Value::from(self.operator_kind.as_str())),
            ("cgg_kind", Value::from(self.cgg_kind.as_str())),
            ("label", Value::from(self.label.as_str())),
            ("const_id", Value::number(self.sym.const_id() as usize)),
            ("combinator_symbol", Value::from(self.sym.symbol_name())),
            ("kernel_decl", Value::from(self.sym.kernel_decl_name())),
            ("wall3_generator", Value::from(self.sym.algebra_group().as_str())),
            ("stratum", Value::from(self.stratum.as_str())),
            ("taint", taint),
            ("lean_anchors", Value::Array(Vec::new())),
            ("unmapped_yet", Value::Bool(self.unmapped_yet)),
            (
                "epistemic_status",
                Value::from(if self.unmapped_yet { "依然未知" } else { "mapped" }),
            ),
            ("meta", Value::object(&meta_items)),
            ("args", Value::Array(args_arr)),
            ("roles", Value::Object(role_map)),
            ("role_order", Value::Array(role_order)),
        ])
    }
}

pub fn make_carrier_node(label: &str, stratum: Stratum) -> SemNode {
    SemNode {
        operator_kind: String::from("CARRIER"),
        cgg_kind: String::from("Root"),
        label: String::from(label),
        sym: CombinatorSymbol::CoreRoot,
        stratum,
        offers: if stratum == Stratum::S3 {
            [1u32].into_iter().collect()
        } else {
            BTreeSet::new()
        },
        unmapped_yet: false,
        glyph: String::from(label),
        fate: CompositionFate::Intact,
        idiom_drift: false,
        idiom_coord: None,
        is_fw1_monitor: false,
        is_eternal_claim: false,
        neutral_verb_ops: false,
        exact_rat: None,
        cmp_op: None,
        args: Vec::new(),
        roles: Vec::new(),
    }
}

pub fn make_binary_node(
    op_kind: &str,
    cgg_kind: &str,
    label: &str,
    sym: CombinatorSymbol,
    left: SemNode,
    right: SemNode,
) -> SemNode {
    let fate = left.fate.join_closed(right.fate);
    let mut node = SemNode {
        operator_kind: String::from(op_kind),
        cgg_kind: String::from(cgg_kind),
        label: String::from(label),
        sym,
        stratum: Stratum::S1,
        offers: BTreeSet::new(),
        unmapped_yet: false,
        glyph: String::from(label),
        fate,
        idiom_drift: left.idiom_drift || right.idiom_drift,
        idiom_coord: None,
        is_fw1_monitor: false,
        is_eternal_claim: false,
        neutral_verb_ops: false,
        exact_rat: None,
        cmp_op: None,
        args: vec![left, right],
        roles: Vec::new(),
    };
    node.join_stratum_from_children();
    node
}

/// Find the first cell ID along the best derivation that holds a second alternative (`top2_backptrs[1].is_some()`).
fn find_branch_target(chart: &Chart, cid: u32, depth: usize) -> Option<u32> {
    if depth > 64 {
        return None;
    }
    let cell = &chart.cells[cid as usize];
    if cell.top2_backptrs[1].is_some() {
        return Some(cid);
    }
    if let Some(bp) = cell.top2_backptrs[0] {
        if bp.left_cell != u32::MAX {
            if let Some(found) = find_branch_target(chart, bp.left_cell, depth + 1) {
                return Some(found);
            }
        }
        if bp.right_cell != u32::MAX {
            if let Some(found) = find_branch_target(chart, bp.right_cell, depth + 1) {
                return Some(found);
            }
        }
    }
    None
}

/// Materialize up to 2 distinct `SemNode` parses from a root `FiberCell`.
pub fn materialize_top2(chart: &Chart, root_cid: u32) -> Vec<SemNode> {
    let first = reconstruct_cell(chart, root_cid, None, 0);
    let cell = &chart.cells[root_cid as usize];
    if cell.parse_count < 2 {
        return vec![first];
    }
    let branch_target = find_branch_target(chart, root_cid, 0);
    if let Some(target_cid) = branch_target {
        let second = reconstruct_cell(chart, root_cid, Some(target_cid), 0);
        if second.structural_hash() != first.structural_hash() {
            return vec![first, second];
        }
    }
    vec![first]
}

fn reconstruct_cell(
    chart: &Chart,
    cid: u32,
    use_second_at: Option<u32>,
    depth: usize,
) -> SemNode {
    if depth > 128 {
        return make_carrier_node("...", Stratum::S1);
    }
    let cell = &chart.cells[cid as usize];
    if let Some(ref m) = cell.leaf_meta {
        let mut offers = BTreeSet::new();
        if let Some(oid) = m.offer_id {
            offers.insert(oid);
        }
        let inner = SemNode {
            operator_kind: String::from(m.operator_kind),
            cgg_kind: String::from(m.cgg_kind),
            label: m.glyph.clone(),
            sym: m.combinator,
            stratum: m.stratum,
            offers,
            unmapped_yet: m.is_unmapped,
            glyph: m.glyph.clone(),
            fate: m.fate(),
            idiom_drift: m.idiom_drift,
            idiom_coord: m.idiom_coord.clone(),
            is_fw1_monitor: m.is_fw1_monitor,
            is_eternal_claim: m.is_eternal_claim,
            neutral_verb_ops: m.neutral_verb_ops,
            exact_rat: m.exact_rat,
            cmp_op: m.cmp_op.map(String::from),
            args: Vec::new(),
            roles: Vec::new(),
        };
        if m.glyph == "不高兴" {
            let mut inner_happy = make_carrier_node("高兴", Stratum::S1);
            inner_happy.idiom_drift = true;
            inner_happy.fate = CompositionFate::Severed;
            return SemNode {
                operator_kind: String::from("NOT"),
                cgg_kind: String::from("Not"),
                label: String::from("不高兴"),
                sym: CombinatorSymbol::K1App,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                unmapped_yet: false,
                glyph: String::from("不高兴"),
                fate: CompositionFate::Severed,
                idiom_drift: true,
                idiom_coord: m.idiom_coord.clone(),
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                args: vec![inner_happy],
                roles: Vec::new(),
            };
        }
        return inner;
    }

    let bp = if use_second_at == Some(cid) {
        cell.top2_backptrs[1].or(cell.top2_backptrs[0])
    } else {
        cell.top2_backptrs[0]
    };
    let Some(bp) = bp else {
        return make_carrier_node("", cell.taint.stratum);
    };

    if bp.right_cell == u32::MAX && bp.left_cell != u32::MAX {
        return reconstruct_cell(chart, bp.left_cell, use_second_at, depth + 1);
    }

    let left = reconstruct_cell(chart, bp.left_cell, use_second_at, depth + 1);
    let right = reconstruct_cell(chart, bp.right_cell, use_second_at, depth + 1);

    combine_sem_nodes(bp.rule_id, left, right)
}

fn combine_sem_nodes(rule_id: u16, mut left: SemNode, mut right: SemNode) -> SemNode {
    match rule_id {
        rule_ids::NEG_PRED | rule_ids::NEG_PUTATIVE | rule_ids::NEG_CLAUSE => {
            let mut node = SemNode {
                operator_kind: String::from("NOT"),
                cgg_kind: String::from("Not"),
                label: left.label.clone(),
                sym: CombinatorSymbol::K1App,
                stratum: right.stratum,
                offers: right.offers.clone(),
                unmapped_yet: false,
                glyph: left.glyph,
                fate: right.fate,
                idiom_drift: right.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                args: vec![right],
                roles: Vec::new(),
            };
            if let Some(s) = node.stratum.join_isolated(left.stratum) {
                node.stratum = s;
            }
            node
        }
        rule_ids::QUOT_TARGET => {
            let mut node = SemNode {
                operator_kind: String::from("QUOTIENT"),
                cgg_kind: String::from("QuotPack"),
                label: left.label.clone(),
                sym: CombinatorSymbol::K4ExactSummary,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                unmapped_yet: false,
                glyph: left.glyph,
                fate: left.fate.join_closed(right.fate).join_closed(CompositionFate::Projected),
                idiom_drift: right.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                args: vec![right.clone()],
                roles: vec![(String::from("target"), right)],
            };
            node.join_stratum_from_children();
            node
        }
        rule_ids::YI_CARRIER_GAIBI => {
            let mut node = SemNode {
                operator_kind: String::from("QUOTIENT"),
                cgg_kind: String::from("QuotPack"),
                label: format!("{}概全", left.label),
                sym: CombinatorSymbol::K4ExactSummary,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                unmapped_yet: false,
                glyph: String::from("概全"),
                fate: CompositionFate::Projected,
                idiom_drift: left.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                args: vec![left.clone()],
                roles: vec![(String::from("target"), left)],
            };
            node.join_stratum_from_children();
            node
        }
        rule_ids::VERB_OBJ => {
            // `推` followed by `[S3]` (`义`/`愿`) acts as inferential entailment `IMPLIES`
            if left.label == "推" && right.stratum == Stratum::S3 {
                return make_binary_node(
                    "IMPLIES",
                    "Implies",
                    "推",
                    CombinatorSymbol::K1App,
                    make_carrier_node("premise", Stratum::S1),
                    right,
                );
            }
            left.roles.push((String::from("target"), right.clone()));
            left.args.push(right);
            left.fate = left.fate.join_closed(
                left.args.last().map(|x| x.fate).unwrap_or(CompositionFate::Intact),
            );
            left.join_stratum_from_children();
            left
        }
        rule_ids::SUBJ_PRED => {
            // If `right` is `推(premise, S3)` -> replace `premise` with `left`!
            if right.operator_kind == "IMPLIES" && right.label == "推" && right.args.len() == 2 {
                let rhs = right.args.remove(1);
                return make_binary_node(
                    "IMPLIES",
                    "Implies",
                    "推",
                    CombinatorSymbol::K1App,
                    left,
                    rhs,
                );
            }
            // If `right` is `NOT(IMPLIES(premise, S3))` (`律不推义`) -> replace `premise` with `left`!
            if right.operator_kind == "NOT" && right.args.len() == 1 {
                let inner = right.args.remove(0);
                if inner.operator_kind == "IMPLIES" && inner.label == "推" && inner.args.len() == 2 {
                    let mut inner = inner;
                    let rhs = inner.args.remove(1);
                    let imp = make_binary_node(
                        "IMPLIES",
                        "Implies",
                        "推",
                        CombinatorSymbol::K1App,
                        left,
                        rhs,
                    );
                    let mut neg = SemNode {
                        args: vec![imp],
                        ..right
                    };
                    neg.join_stratum_from_children();
                    return neg;
                }
                right.args.push(inner);
            }
            right.roles.push((String::from("agent"), left.clone()));
            right.args.insert(0, left);
            right.join_stratum_from_children();
            right
        }
        rule_ids::CAUS_BODY => {
            let mut node = SemNode {
                operator_kind: String::from("DO_INTERVENE"),
                cgg_kind: String::from("ValenceAct"),
                label: format!("causative:{}", left.label),
                sym: CombinatorSymbol::K1App,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                unmapped_yet: false,
                glyph: left.glyph,
                fate: left.fate.join_closed(right.fate),
                idiom_drift: right.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                args: vec![right.clone()],
                roles: vec![(String::from("target"), right)],
            };
            node.join_stratum_from_children();
            node
        }
        rule_ids::PUT_BODY => {
            // Preserve negation if `left` was `NOT(以为)` (`彼不以为真`)!
            if left.operator_kind == "NOT" && left.args.len() == 1 {
                let mut inner_put = left.args.remove(0);
                inner_put.roles.push((String::from("prop"), right.clone()));
                inner_put.args.push(right);
                inner_put.join_stratum_from_children();
                let mut neg = SemNode {
                    args: vec![inner_put],
                    ..left
                };
                neg.join_stratum_from_children();
                return neg;
            }
            left.roles.push((String::from("prop"), right.clone()));
            left.args.push(right);
            left.join_stratum_from_children();
            left
        }
        rule_ids::IMP_COND_ANTE => {
            // `right` is `IMPLIES(则, B)` or `B`; build `IMPLIES(left, B)`
            let rhs = if right.operator_kind == "IMPLIES" && right.args.len() == 1 {
                right.args.remove(0)
            } else {
                right
            };
            make_binary_node(
                "IMPLIES",
                "Implies",
                "则",
                CombinatorSymbol::K1App,
                left,
                rhs,
            )
        }
        rule_ids::IMP_THEN => {
            let mut node = SemNode {
                operator_kind: String::from("IMPLIES"),
                cgg_kind: String::from("Implies"),
                label: left.label,
                sym: CombinatorSymbol::K1App,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                unmapped_yet: false,
                glyph: String::from("则"),
                fate: right.fate,
                idiom_drift: right.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                args: vec![right],
                roles: Vec::new(),
            };
            node.join_stratum_from_children();
            node
        }
        rule_ids::CONJ_CLAUSE | rule_ids::COORD_OBJ_LOW => {
            let rhs = if right.operator_kind == "AND" && right.args.len() == 1 {
                right.args.remove(0)
            } else {
                right
            };
            make_binary_node("AND", "Meet", "与", CombinatorSymbol::K3Meet, left, rhs)
        }
        rule_ids::PRED_CONJ_RHS => {
            let mut node = make_binary_node(
                "AND",
                "Meet",
                &left.label,
                CombinatorSymbol::K3Meet,
                right.clone(),
                right,
            );
            node.args.pop();
            node
        }
        rule_ids::DISJ_CLAUSE => {
            let rhs = if right.operator_kind == "OR" && right.args.len() == 1 {
                right.args.remove(0)
            } else {
                right
            };
            make_binary_node("OR", "Seq", "或", CombinatorSymbol::K3Meet, left, rhs)
        }
        rule_ids::DISJ_RHS => {
            let mut node = make_binary_node(
                "OR",
                "Seq",
                &left.label,
                CombinatorSymbol::K3Meet,
                right.clone(),
                right,
            );
            node.args.pop();
            node
        }
        rule_ids::MOD_PRED => {
            if left.label == "若" {
                return right;
            }
            right.is_fw1_monitor |= left.is_fw1_monitor;
            right.is_eternal_claim |= left.is_eternal_claim;
            right.args.insert(0, left);
            right.join_stratum_from_children();
            right
        }
        rule_ids::COMPARE_RHS => {
            left.args.push(right);
            left.join_stratum_from_children();
            left
        }
        rule_ids::CARRIER_COMPARE | rule_ids::COMPARE_UNARY => {
            let lbl = right.label.clone();
            make_binary_node(
                "COMPARE",
                "RoleApp",
                &lbl,
                CombinatorSymbol::K1App,
                left,
                right,
            )
        }
        rule_ids::CARRIER_COPULA | rule_ids::COPULA_RHS => {
            make_binary_node(
                "DEF_EQ",
                "WitnessTag",
                "为",
                CombinatorSymbol::K4ContextEq,
                left,
                right,
            )
        }
        rule_ids::CLAUSE_END_PART => left,
        rule_ids::SERIAL_PRED => {
            make_binary_node("AND", "Meet", "与", CombinatorSymbol::K3Meet, left, right)
        }
        rule_ids::OPEN_ASSOC => {
            let lbl = format!("{}+{}", left.label, right.label);
            let mut node = make_binary_node("MEET", "Meet", &lbl, CombinatorSymbol::K3Meet, left, right);
            node.fate = CompositionFate::OpenLocus;
            node
        }
        _ => make_binary_node("AND", "Meet", "与", CombinatorSymbol::K3Meet, left, right),
    }
}

fn contains_fw1_monitor(n: &SemNode) -> bool {
    if n.is_fw1_monitor || n.operator_kind == "FW1_WINDOW" || (n.stratum == Stratum::S2 && n.offers.is_empty()) {
        return true;
    }
    n.args.iter().any(contains_fw1_monitor)
        || n.roles.iter().any(|(_, r)| contains_fw1_monitor(r))
}

fn contains_eternal_claim(n: &SemNode) -> bool {
    if n.stratum != Stratum::S1 {
        return false;
    }
    if n.is_eternal_claim {
        return true;
    }
    if n.operator_kind == "NOT" {
        return false;
    }
    n.args.iter().any(contains_eternal_claim)
        || n.roles.iter().any(|(_, r)| contains_eternal_claim(r))
}

fn is_dyn_node(n: &SemNode) -> bool {
    matches!(n.stratum, Stratum::S1 | Stratum::S2) && n.offers.is_empty()
}

fn is_offer_node(n: &SemNode) -> bool {
    n.stratum == Stratum::S3 || !n.offers.is_empty() || n.operator_kind == "FW2_OFFER"
}

/// Polarity-aware Firewall 2, `[U]` isolation, and Firewall 1 verification over `SemNode`.
/// Returns `(errors, fw2_meta_denial)`.
pub fn check_sem_node_firewalls(root: &SemNode) -> (Vec<Diagnostic>, bool) {
    let mut errs = Vec::new();
    let mut meta_denial = false;
    walk_fw(root, false, &mut errs, &mut meta_denial);
    (errs, meta_denial)
}

fn push_diag(errs: &mut Vec<Diagnostic>, code: &'static str, msg: String) {
    if !errs.iter().any(|d| d.code == code && d.message == msg) {
        errs.push(Diagnostic::err(code, msg));
    }
}

fn walk_fw(node: &SemNode, is_neg: bool, errs: &mut Vec<Diagnostic>, meta_denial: &mut bool) {
    // Reading [U] isolation (`E-READ-IMPORT`)
    for child in node.args.iter().chain(node.roles.iter().map(|(_, c)| c)) {
        if node.stratum != Stratum::U && child.stratum == Stratum::U {
            push_diag(
                errs,
                "E-READ-IMPORT",
                format!(
                    "E-READ-IMPORT: isolated reading [U] child `{}` entered [{}] node `{}`",
                    child.label,
                    node.stratum.as_str(),
                    node.label
                ),
            );
        } else if node.stratum == Stratum::U
            && node.operator_kind != "META_QUOTE"
            && child.stratum != Stratum::U
        {
            push_diag(
                errs,
                "E-READ-IMPORT",
                format!(
                    "E-READ-IMPORT: non-U child `{}` mixed into [U] node `{}`",
                    child.label, node.label
                ),
            );
        }

        if matches!(node.stratum, Stratum::S1 | Stratum::S2) && is_offer_node(child) && !is_neg {
            // Note: `IMPLIES`/`IFF`/`DEF_EQ` checks handle directional smuggling cleanly below;
            // non-implicational nesting of `[S3]` inside `[S1]/[S2]` (e.g. `开而当@应`) is also forbidden!
            if !matches!(node.operator_kind.as_str(), "IMPLIES" | "IFF" | "DEF_EQ" | "NOT") {
                push_diag(
                    errs,
                    "E-FW2-SMUGGLE",
                    format!(
                        "E-FW2-SMUGGLE: normative [S3] child `{}` nested inside [{}] node `{}`",
                        child.label,
                        node.stratum.as_str(),
                        node.label
                    ),
                );
            }
        }
    }

    match node.operator_kind.as_str() {
        "NOT" => {
            for child in &node.args {
                walk_fw(child, !is_neg, errs, meta_denial);
            }
            return;
        }
        "IMPLIES" => {
            if node.args.len() >= 2 {
                let lhs = &node.args[0];
                let rhs = &node.args[1];
                // FW2 (`律不推义`)
                if is_dyn_node(lhs) && is_offer_node(rhs) {
                    if !is_neg {
                        push_diag(
                            errs,
                            "E-FW2-SMUGGLE",
                            format!(
                                "E-FW2-SMUGGLE: positive entailment [{}] (`{}`) -> [S3] (`{}`) forbidden by Firewall 2 (律不推义)",
                                lhs.stratum.as_str(),
                                lhs.label,
                                rhs.label
                            ),
                        );
                    } else {
                        *meta_denial = true;
                    }
                }
                // FW1 (`验 ⊭`)
                if !is_neg && contains_fw1_monitor(lhs) && contains_eternal_claim(rhs) {
                    push_diag(
                        errs,
                        "E-FW1-ETERNAL-PROMOTION",
                        format!(
                            "E-FW1-ETERNAL-PROMOTION: finite [S2] monitor `{}` cannot entail eternal [S1] `{}` (验 ⊭)",
                            lhs.label, rhs.label
                        ),
                    );
                }
                walk_fw(lhs, !is_neg, errs, meta_denial);
                walk_fw(rhs, is_neg, errs, meta_denial);
                return;
            }
        }
        "IFF" | "DEF_EQ" => {
            if node.args.len() >= 2 {
                let lhs = &node.args[0];
                let rhs = &node.args[1];
                let dyn_offer = (is_dyn_node(lhs) && is_offer_node(rhs))
                    || (is_dyn_node(rhs) && is_offer_node(lhs));
                if dyn_offer && lhs.label != "生" {
                    if !is_neg {
                        push_diag(
                            errs,
                            "E-FW2-SMUGGLE",
                            format!(
                                "E-FW2-SMUGGLE: positive equivalence/definition between dynamics and [S3] forbidden at `{}`",
                                node.label
                            ),
                        );
                    } else {
                        *meta_denial = true;
                    }
                }
                if !is_neg
                    && ((contains_fw1_monitor(lhs) && contains_eternal_claim(rhs))
                        || (contains_fw1_monitor(rhs) && contains_eternal_claim(lhs)))
                {
                    push_diag(
                        errs,
                        "E-FW1-ETERNAL-PROMOTION",
                        format!(
                            "E-FW1-ETERNAL-PROMOTION: positive equivalence between [S2] and eternal [S1] forbidden at `{}`",
                            node.label
                        ),
                    );
                }
            }
        }
        _ => {}
    }

    for child in &node.args {
        walk_fw(child, is_neg, errs, meta_denial);
    }
    for (_, child) in &node.roles {
        walk_fw(child, is_neg, errs, meta_denial);
    }
}
