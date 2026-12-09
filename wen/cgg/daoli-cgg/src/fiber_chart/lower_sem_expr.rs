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

use super::chart::{fnv1a_step, rule_ids, BudgetOverflow, Chart};
use super::lex::{CompositionFate, ExactRat};

pub const MAX_AST_DEPTH: usize = 64;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemNode {
    pub operator_kind: String,
    pub cgg_kind: String,
    pub label: String,
    pub sym: CombinatorSymbol,
    pub stratum: Stratum,
    pub offers: BTreeSet<u32>,
    pub offer_tags: BTreeSet<String>,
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
    pub extra_meta: Vec<(String, Value)>,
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
        let mut offer_tags = self.offer_tags.clone();
        for c in self.args.iter().chain(self.roles.iter().map(|(_, v)| v)) {
            if let Some(s) = acc.join_isolated(c.stratum) {
                acc = s;
            } else {
                acc = Stratum::U;
            }
            offers.extend(c.offers.iter().copied());
            offer_tags.extend(c.offer_tags.iter().cloned());
        }
        self.stratum = acc;
        self.offers = offers;
        self.offer_tags = offer_tags;
    }

    pub fn to_cgg_wire_json(&self) -> Value {
        let offers_arr: Vec<Value> = if !self.offer_tags.is_empty() {
            self.offer_tags.iter().map(|s| Value::from(s.as_str())).collect()
        } else {
            self.offers.iter().map(|&o| Value::u64_num(u64::from(o))).collect()
        };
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
        for (ek, ev) in &self.extra_meta {
            meta_items.push((ek.as_str(), ev.clone()));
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
        offer_tags: if stratum == Stratum::S3 {
            [format!("fw2:{label}")].into_iter().collect()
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
        extra_meta: Vec::new(),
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
        offer_tags: BTreeSet::new(),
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
        extra_meta: Vec::new(),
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

/// Materialize up to 2 distinct `(SemNode, cost)` parses from a root `FiberCell`.
pub fn materialize_top2(chart: &Chart, root_cid: u32) -> Result<Vec<(SemNode, ExactRat)>, BudgetOverflow> {
    let first = reconstruct_cell(chart, root_cid, None, 0)?;
    let cell = &chart.cells[root_cid as usize];
    let first_cost = cell.min_cost;
    if cell.parse_count < 2 {
        return Ok(vec![(first, first_cost)]);
    }
    let branch_target = find_branch_target(chart, root_cid, 0);
    if let Some(target_cid) = branch_target {
        let second = reconstruct_cell(chart, root_cid, Some(target_cid), 0)?;
        if second.structural_hash() != first.structural_hash() {
            let target_cell = &chart.cells[target_cid as usize];
            let second_cost = match (target_cell.top2_backptrs[0], target_cell.top2_backptrs[1]) {
                (Some(b0), Some(b1)) => b1
                    .cost
                    .checked_sub(b0.cost)
                    .ok()
                    .and_then(|delta| first_cost.checked_add(delta).ok())
                    .unwrap_or(first_cost),
                _ => first_cost,
            };
            return Ok(vec![(first, first_cost), (second, second_cost)]);
        }
    }
    Ok(vec![(first, first_cost)])
}

fn reconstruct_cell(
    chart: &Chart,
    cid: u32,
    use_second_at: Option<u32>,
    depth: usize,
) -> Result<SemNode, BudgetOverflow> {
    let cell = &chart.cells[cid as usize];
    if depth > MAX_AST_DEPTH {
        return Err(BudgetOverflow {
            span: cell.span,
            states_seen: depth,
            limit: MAX_AST_DEPTH,
        });
    }
    if let Some(ref m) = cell.leaf_meta {
        let mut offers = BTreeSet::new();
        if let Some(oid) = m.offer_id {
            offers.insert(oid);
        }
        let mut offer_tags = BTreeSet::new();
        if let Some(ref tag) = m.offer_tag {
            offer_tags.insert(tag.clone());
        }
        let mut extra_meta = Vec::new();
        if let Some(ref rf) = m.role_frame {
            extra_meta.push((String::from("role_frame"), rf.clone()));
        }
        if let Some(ref prov) = m.provenance {
            extra_meta.push((String::from("provenance"), Value::from(prov.as_str())));
        }
        if let Some(ref tag) = m.sense_tag {
            if tag == "time:jin" {
                extra_meta.push((String::from("time_atom"), Value::from("jin")));
            } else if matches!(
                tag.as_str(),
                "fa_explicit_val_premise" | "fa_conditional" | "fa_conditional_prohibition"
            ) {
                extra_meta.push((String::from("fiber_layer"), Value::from("法")));
                extra_meta.push((String::from("requires_explicit_val"), Value::Bool(true)));
            } else if tag == "K1.NoExists" {
                extra_meta.push((String::from("logic_op"), Value::from("K1.NoExists")));
            }
            if matches!(
                tag.as_str(),
                "iff"
                    | "cond"
                    | "time:jin"
                    | "fa_explicit_val_premise"
                    | "fa_conditional"
                    | "fa_conditional_prohibition"
                    | "agent_preference_val"
                    | "risk_threshold_action"
                    | "causal_response"
                    | "structural_fit"
                    | "prospective_s1"
                    | "K1.NoExists"
                    | "open_locus_multi_fiber"
            ) {
                extra_meta.push((String::from("sense_tag"), Value::from(tag.as_str())));
            }
        }
        let mut leaf_args = Vec::new();
        let mut leaf_roles = Vec::new();
        if m.glyph == "生生" {
            let gen_node = make_carrier_node("生", Stratum::S1);
            extra_meta.push((String::from("transformation"), Value::from("reduplication")));
            extra_meta.push((String::from("redup_mode"), Value::from("gfp")));
            extra_meta.push((String::from("fixpoint_kind"), Value::from("greatest")));
            leaf_args.push(gen_node.clone());
            leaf_roles.push((String::from("generator"), gen_node));
        }
        let inner = SemNode {
            operator_kind: String::from(m.operator_kind),
            cgg_kind: String::from(m.cgg_kind),
            label: m.glyph.clone(),
            sym: m.combinator,
            stratum: m.stratum,
            offers,
            offer_tags,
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
            extra_meta,
            args: leaf_args,
            roles: leaf_roles,
        };
        if m.is_unmapped && m.glyph.chars().count() > 1 {
            let mut sub_nodes: Vec<SemNode> = Vec::new();
            for ch in m.glyph.chars() {
                let mut buf = [0u8; 4];
                let s: &str = ch.encode_utf8(&mut buf);
                if crate::fiber_chart::lex::is_single_char_unmapped_pub(s) {
                    sub_nodes.push(SemNode {
                        operator_kind: String::from("UNMAPPED_YET"),
                        cgg_kind: String::from("UnmappedYet"),
                        label: String::from(s),
                        sym: CombinatorSymbol::CoreRoot,
                        stratum: Stratum::S1,
                        offers: BTreeSet::new(),
                        offer_tags: BTreeSet::new(),
                        unmapped_yet: true,
                        glyph: String::from(s),
                        fate: CompositionFate::OpenLocus,
                        idiom_drift: false,
                        idiom_coord: None,
                        is_fw1_monitor: false,
                        is_eternal_claim: false,
                        neutral_verb_ops: false,
                        exact_rat: None,
                        cmp_op: None,
                        extra_meta: Vec::new(),
                        args: Vec::new(),
                        roles: Vec::new(),
                    });
                } else {
                    sub_nodes.push(make_carrier_node(s, Stratum::S1));
                }
            }
            return Ok(SemNode {
                operator_kind: String::from("AND"),
                cgg_kind: String::from("Meet"),
                label: m.glyph.clone(),
                sym: CombinatorSymbol::K3Meet,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                offer_tags: BTreeSet::new(),
                unmapped_yet: false,
                glyph: m.glyph.clone(),
                fate: CompositionFate::OpenLocus,
                idiom_drift: false,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: vec![(String::from("contains_unmapped"), Value::Bool(true))],
                args: sub_nodes,
                roles: Vec::new(),
            });
        }
        if m.glyph == "不高兴" {
            let mut inner_happy = make_carrier_node("高兴", Stratum::S1);
            inner_happy.idiom_drift = true;
            inner_happy.fate = CompositionFate::Severed;
            return Ok(SemNode {
                operator_kind: String::from("NOT"),
                cgg_kind: String::from("Not"),
                label: String::from("不高兴"),
                sym: CombinatorSymbol::K1App,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                offer_tags: BTreeSet::new(),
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
                extra_meta: Vec::new(),
                args: vec![inner_happy],
                roles: Vec::new(),
            });
        }
        return Ok(inner);
    }

    let bp = if use_second_at == Some(cid) {
        cell.top2_backptrs[1].or(cell.top2_backptrs[0])
    } else {
        cell.top2_backptrs[0]
    };
    let Some(bp) = bp else {
        return Ok(make_carrier_node("", cell.taint.stratum));
    };

    if bp.right_cell == u32::MAX && bp.left_cell != u32::MAX {
        return reconstruct_cell(chart, bp.left_cell, use_second_at, depth + 1);
    }

    let left = reconstruct_cell(chart, bp.left_cell, use_second_at, depth + 1)?;
    let right = reconstruct_cell(chart, bp.right_cell, use_second_at, depth + 1)?;

    Ok(combine_sem_nodes(bp.rule_id, left, right))
}

fn attach_put_body(mut left: SemNode, right: SemNode) -> SemNode {
    if left.operator_kind == "NOT" && left.args.len() == 1 {
        let inner = left.args.remove(0);
        let updated = attach_put_body(inner, right);
        left.args.push(updated);
        left.join_stratum_from_children();
        return left;
    }
    left.label = String::from("putative:以为");
    left.roles.push((String::from("view"), right.clone()));
    left.args.push(right);
    left.extra_meta.extend([
        (String::from("transformation"), Value::from("putative")),
        (String::from("positional_shift"), Value::from("yi_dong")),
        (String::from("positional_shift_zh"), Value::from("意动")),
        (String::from("verb"), Value::from("以为")),
        (String::from("separates_view_from_ground"), Value::Bool(true)),
    ]);
    left.join_stratum_from_children();
    left
}

fn attach_subject_into(left: SemNode, mut right: SemNode) -> SemNode {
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
                label: String::from("不推"),
                args: vec![imp],
                ..right
            };
            neg.join_stratum_from_children();
            return neg;
        }
        let updated = attach_subject_into(left, inner);
        right.args.push(updated);
        right.join_stratum_from_children();
        return right;
    }
    if right.operator_kind == "PERSPECTIVE" {
        right.roles.retain(|(k, _)| k != "agent");
        right.roles.push((String::from("agent"), left.clone()));
        if !right.args.is_empty() && right.label.starts_with("putative:") {
            right.args[0] = left;
        } else {
            right.args.insert(0, left);
        }
        right.join_stratum_from_children();
        return right;
    }
    right.roles.push((String::from("agent"), left.clone()));
    right.args.insert(0, left);
    right.join_stratum_from_children();
    right
}

fn combine_sem_nodes(rule_id: u16, mut left: SemNode, mut right: SemNode) -> SemNode {
    match rule_id {
        rule_ids::NEG_PRED | rule_ids::NEG_PUTATIVE | rule_ids::NEG_CLAUSE => {
            if left.label == "非常" {
                let mut inner_eternal = SemNode {
                    operator_kind: String::from("PRED"),
                    cgg_kind: String::from("RolePred"),
                    label: String::from("常@恒"),
                    sym: CombinatorSymbol::K1App,
                    stratum: Stratum::S1,
                    offers: BTreeSet::new(),
                    offer_tags: BTreeSet::new(),
                    unmapped_yet: false,
                    glyph: String::from("常@恒"),
                    fate: right.fate,
                    idiom_drift: right.idiom_drift,
                    idiom_coord: None,
                    is_fw1_monitor: false,
                    is_eternal_claim: true,
                    neutral_verb_ops: false,
                    exact_rat: None,
                    cmp_op: None,
                    extra_meta: vec![(String::from("temporal_aspect"), Value::from("常@恒"))],
                    args: vec![right],
                    roles: Vec::new(),
                };
                inner_eternal.join_stratum_from_children();
                let mut neg = SemNode {
                    operator_kind: String::from("NOT"),
                    cgg_kind: String::from("Not"),
                    label: String::from("非常"),
                    sym: CombinatorSymbol::K1App,
                    stratum: inner_eternal.stratum,
                    offers: inner_eternal.offers.clone(),
                    offer_tags: inner_eternal.offer_tags.clone(),
                    unmapped_yet: false,
                    glyph: String::from("非常"),
                    fate: inner_eternal.fate,
                    idiom_drift: inner_eternal.idiom_drift,
                    idiom_coord: None,
                    is_fw1_monitor: false,
                    is_eternal_claim: false,
                    neutral_verb_ops: false,
                    exact_rat: None,
                    cmp_op: None,
                    extra_meta: Vec::new(),
                    args: vec![inner_eternal],
                    roles: Vec::new(),
                };
                if let Some(s) = neg.stratum.join_isolated(left.stratum) {
                    neg.stratum = s;
                }
                return neg;
            }
            if right.label == "过半" || right.cmp_op.as_deref() == Some(">1/2") {
                let mut half_node = make_carrier_node("半", Stratum::S1);
                half_node.exact_rat = ExactRat::new(crate::fiber_chart::lex::Sign::Pos, 1, 2).ok();
                let mut cmp_node = SemNode {
                    operator_kind: String::from("COMPARE"),
                    cgg_kind: String::from("RoleApp"),
                    label: String::from("过半"),
                    sym: CombinatorSymbol::K1App,
                    stratum: Stratum::S1,
                    offers: BTreeSet::new(),
                    offer_tags: BTreeSet::new(),
                    unmapped_yet: false,
                    glyph: String::from("过半"),
                    fate: CompositionFate::Intact,
                    idiom_drift: false,
                    idiom_coord: None,
                    is_fw1_monitor: false,
                    is_eternal_claim: false,
                    neutral_verb_ops: false,
                    exact_rat: None,
                    cmp_op: Some(String::from(">")),
                    extra_meta: vec![(String::from("surface"), Value::from("过半"))],
                    args: vec![half_node],
                    roles: Vec::new(),
                };
                cmp_node.join_stratum_from_children();
                return SemNode {
                    operator_kind: String::from("NOT"),
                    cgg_kind: String::from("Not"),
                    label: left.label.clone(),
                    sym: CombinatorSymbol::K1App,
                    stratum: cmp_node.stratum,
                    offers: BTreeSet::new(),
                    offer_tags: BTreeSet::new(),
                    unmapped_yet: false,
                    glyph: left.glyph,
                    fate: cmp_node.fate,
                    idiom_drift: false,
                    idiom_coord: None,
                    is_fw1_monitor: false,
                    is_eternal_claim: false,
                    neutral_verb_ops: false,
                    exact_rat: None,
                    cmp_op: None,
                    extra_meta: Vec::new(),
                    args: vec![cmp_node],
                    roles: Vec::new(),
                };
            }
            let lbl = if left.label == "不" && right.operator_kind == "IMPLIES" && right.label == "推" {
                String::from("不推")
            } else {
                left.label.clone()
            };
            let mut node = SemNode {
                operator_kind: String::from("NOT"),
                cgg_kind: String::from("Not"),
                label: lbl,
                sym: CombinatorSymbol::K1App,
                stratum: right.stratum,
                offers: right.offers.clone(),
                offer_tags: right.offer_tags.clone(),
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
                extra_meta: Vec::new(),
                args: vec![right],
                roles: Vec::new(),
            };
            if let Some(s) = node.stratum.join_isolated(left.stratum) {
                node.stratum = s;
            }
            node
        }
        rule_ids::MOD_CARRIER => {
            if left.label == "其" || left.label == "吾" {
                right.extra_meta.push((String::from("possessive"), Value::from(left.label.as_str())));
                return right;
            }
            let lbl = format!("{}{}", left.label, right.label);
            make_binary_node("REL", "Meet", &lbl, CombinatorSymbol::CoreRoot, left, right)
        }
        rule_ids::GEN_RHS => {
            right.extra_meta.push((String::from("genitive_particle"), Value::from(left.label.as_str())));
            right
        }
        rule_ids::CARRIER_GEN => {
            let lbl = format!("{}之{}", left.label, right.label);
            let mut node = make_binary_node("REL", "Meet", &lbl, CombinatorSymbol::CoreRoot, left, right);
            node.extra_meta.push((String::from("particle"), Value::from("之")));
            node
        }
        rule_ids::MING_ZHI => {
            let mut rel_node = SemNode {
                operator_kind: String::from("REL"),
                cgg_kind: String::from("Meet"),
                label: format!("Dyn({})", left.label),
                sym: CombinatorSymbol::CoreRoot,
                stratum: left.stratum,
                offers: left.offers.clone(),
                offer_tags: left.offer_tags.clone(),
                unmapped_yet: false,
                glyph: left.glyph.clone(),
                fate: left.fate,
                idiom_drift: left.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: vec![(String::from("constitutive_dynamics"), Value::Bool(true))],
                args: vec![left.clone()],
                roles: vec![(String::from("norm_carrier"), left.clone())],
            };
            rel_node.join_stratum_from_children();
            let lbl = format!("unfold:{}", left.label);
            let mut node = SemNode {
                operator_kind: String::from("UNFOLD"),
                cgg_kind: String::from("Unfold"),
                label: lbl,
                sym: CombinatorSymbol::K1App,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                offer_tags: BTreeSet::new(),
                unmapped_yet: false,
                glyph: left.glyph.clone(),
                fate: left.fate.join_closed(right.fate),
                idiom_drift: left.idiom_drift || right.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: vec![
                    (String::from("transformation"), Value::from("noun_unfold")),
                    (String::from("positional_shift"), Value::from("ming_dong")),
                    (String::from("positional_shift_zh"), Value::from("名动")),
                ],
                args: vec![rel_node, right.clone()],
                roles: vec![
                    (String::from("role_norm"), left),
                    (String::from("subject"), right),
                ],
            };
            node.join_stratum_from_children();
            node
        }
        rule_ids::NOUN_UNFOLD => {
            let mut rel_node = SemNode {
                operator_kind: String::from("REL"),
                cgg_kind: String::from("Meet"),
                label: format!("Dyn({})", left.label),
                sym: CombinatorSymbol::CoreRoot,
                stratum: left.stratum,
                offers: left.offers.clone(),
                offer_tags: left.offer_tags.clone(),
                unmapped_yet: false,
                glyph: left.glyph.clone(),
                fate: left.fate,
                idiom_drift: left.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: vec![(String::from("constitutive_dynamics"), Value::Bool(true))],
                args: vec![left.clone()],
                roles: vec![(String::from("norm_carrier"), left.clone())],
            };
            rel_node.join_stratum_from_children();
            let lbl = format!("unfold:{}", left.label);
            let mut node = SemNode {
                operator_kind: String::from("UNFOLD"),
                cgg_kind: String::from("Unfold"),
                label: lbl,
                sym: CombinatorSymbol::K1App,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                offer_tags: BTreeSet::new(),
                unmapped_yet: false,
                glyph: left.glyph.clone(),
                fate: left.fate.join_closed(right.fate),
                idiom_drift: left.idiom_drift || right.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: vec![
                    (String::from("transformation"), Value::from("noun_unfold")),
                    (String::from("positional_shift"), Value::from("ming_dong")),
                    (String::from("positional_shift_zh"), Value::from("名动")),
                ],
                args: vec![rel_node, right.clone()],
                roles: vec![
                    (String::from("role_norm"), left),
                    (String::from("subject"), right),
                ],
            };
            node.join_stratum_from_children();
            node
        }
        rule_ids::PUT_ADJ_BODY => {
            let agent = make_carrier_node("吾", Stratum::S1);
            let lbl = format!("putative:{}", left.label);
            let mut internal_view = left.clone();
            internal_view.extra_meta.push((String::from("ground_binding"), Value::from("internal_perspective")));
            let mut obj_ground = right.clone();
            obj_ground.extra_meta.push((String::from("ground_binding"), Value::from("objective_ground")));
            let mut node = SemNode {
                operator_kind: String::from("PERSPECTIVE"),
                cgg_kind: String::from("ValenceAct"),
                label: lbl,
                sym: CombinatorSymbol::K1App,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                offer_tags: BTreeSet::new(),
                unmapped_yet: false,
                glyph: left.glyph.clone(),
                fate: left.fate.join_closed(right.fate),
                idiom_drift: left.idiom_drift || right.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: vec![
                    (String::from("transformation"), Value::from("putative")),
                    (String::from("positional_shift"), Value::from("yi_dong")),
                    (String::from("positional_shift_zh"), Value::from("意动")),
                    (String::from("verb"), Value::from(left.label.as_str())),
                    (String::from("separates_view_from_ground"), Value::Bool(true)),
                ],
                args: vec![internal_view, obj_ground],
                roles: vec![
                    (String::from("agent"), agent),
                    (String::from("target"), right),
                    (String::from("view"), left),
                ],
            };
            node.join_stratum_from_children();
            node
        }
        rule_ids::REIFY_ZHE => {
            let lbl = format!("{}者", left.label);
            let mut node = SemNode {
                operator_kind: String::from("REIFY"),
                cgg_kind: String::from("Reify"),
                label: lbl,
                sym: CombinatorSymbol::K2SigmaRefine,
                stratum: left.stratum,
                offers: left.offers.clone(),
                offer_tags: left.offer_tags.clone(),
                unmapped_yet: false,
                glyph: left.glyph.clone(),
                fate: left.fate,
                idiom_drift: left.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: vec![(String::from("nominalizer"), Value::from("者"))],
                args: vec![left],
                roles: Vec::new(),
            };
            node.join_stratum_from_children();
            node
        }
        rule_ids::REIFY_DEF => make_binary_node("DEF_EQ", "WitnessTag", "者", CombinatorSymbol::K4ContextEq, left, right),
        rule_ids::SHI_PRED => {
            let shi = make_carrier_node("实", Stratum::S1);
            attach_subject_into(shi, right)
        }
        rule_ids::QUOT_TARGET => {
            let mut node = SemNode {
                operator_kind: String::from("QUOTIENT"),
                cgg_kind: String::from("QuotPack"),
                label: left.label.clone(),
                sym: CombinatorSymbol::K4ExactSummary,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                offer_tags: BTreeSet::new(),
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
                extra_meta: Vec::new(),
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
                offer_tags: BTreeSet::new(),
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
                extra_meta: Vec::new(),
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
        rule_ids::SUBJ_PRED => attach_subject_into(left, right),
        rule_ids::CAUS_BODY => {
            let agent = make_carrier_node("主体", Stratum::S1);
            let mut target_node = right.clone();
            let mut effect_node = right.clone();
            if let Some(pos) = right.roles.iter().position(|(k, _)| k == "agent") {
                target_node = right.roles[pos].1.clone();
                if right.operator_kind == "AND" && right.args.len() >= 2 && right.args[0].roles.iter().any(|(k, _)| k == "agent") {
                    effect_node = right;
                } else {
                    let mut eff = right;
                    eff.roles.remove(pos);
                    if !eff.args.is_empty() {
                        eff.args.remove(0);
                    }
                    effect_node = eff;
                }
            }
            let verb_lbl = left.label.clone();
            let mut node = SemNode {
                operator_kind: String::from("DO_INTERVENE"),
                cgg_kind: String::from("ValenceAct"),
                label: format!("causative:{verb_lbl}"),
                sym: CombinatorSymbol::K1App,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                offer_tags: BTreeSet::new(),
                unmapped_yet: false,
                glyph: left.glyph,
                fate: left.fate.join_closed(effect_node.fate).join_closed(target_node.fate),
                idiom_drift: target_node.idiom_drift || effect_node.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: vec![
                    (String::from("transformation"), Value::from("causative")),
                    (String::from("positional_shift"), Value::from("shi_dong")),
                    (String::from("positional_shift_zh"), Value::from("使动")),
                    (String::from("causal_pass_through"), Value::Bool(true)),
                    (String::from("verb"), Value::from(verb_lbl.as_str())),
                ],
                args: vec![agent.clone(), target_node.clone(), effect_node.clone()],
                roles: vec![
                    (String::from("agent"), agent),
                    (String::from("target"), target_node),
                    (String::from("effect"), effect_node),
                ],
            };
            node.join_stratum_from_children();
            node
        }
        rule_ids::PUT_BODY => attach_put_body(left, right),
        rule_ids::IMP_COND_ANTE => {
            // `right` is `IMPLIES(则, B)` / `IFF(当且仅当, B)` or `B`; build `IMPLIES`/`IFF`
            let is_iff = right.operator_kind == "IFF"
                || right.label == "当且仅当"
                || right.label == "当@即";
            let lbl = if is_iff {
                right.label.clone()
            } else {
                String::from("则")
            };
            let rhs = if (right.operator_kind == "IMPLIES" || right.operator_kind == "IFF")
                && right.args.len() == 1
            {
                right.args.remove(0)
            } else {
                right
            };
            make_binary_node(
                if is_iff { "IFF" } else { "IMPLIES" },
                "Implies",
                &lbl,
                CombinatorSymbol::K1App,
                left,
                rhs,
            )
        }
        rule_ids::IMP_THEN => {
            let is_iff = left.operator_kind == "IFF"
                || left.label == "当且仅当"
                || left.label == "当@即";
            let op_kind = if is_iff { "IFF" } else { "IMPLIES" };
            let glyph = if is_iff {
                left.glyph.clone()
            } else {
                String::from("则")
            };
            let mut node = SemNode {
                operator_kind: String::from(op_kind),
                cgg_kind: String::from("Implies"),
                label: left.label,
                sym: CombinatorSymbol::K1App,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                offer_tags: BTreeSet::new(),
                unmapped_yet: false,
                glyph,
                fate: right.fate,
                idiom_drift: right.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: Vec::new(),
                args: vec![right],
                roles: Vec::new(),
            };
            node.join_stratum_from_children();
            node
        }
        rule_ids::CONJ_CLAUSE | rule_ids::COORD_OBJ_LOW => {
            let conn = if right.operator_kind == "AND" && !right.label.is_empty() {
                right.label.clone()
            } else {
                String::from("与")
            };
            let rhs = if right.operator_kind == "AND" && right.args.len() == 1 {
                right.args.remove(0)
            } else {
                right
            };
            let (cgg_kind, sym) = if conn == "而" {
                ("Seq", CombinatorSymbol::K4OpSeq)
            } else {
                ("Meet", CombinatorSymbol::K3Meet)
            };
            let mut node = make_binary_node("AND", cgg_kind, &conn, sym, left, rhs);
            node.extra_meta.push((String::from("connective"), Value::from(conn.as_str())));
            node
        }
        rule_ids::PRED_CONJ_RHS => {
            let (cgg_kind, sym) = if left.label == "而" {
                ("Seq", CombinatorSymbol::K4OpSeq)
            } else {
                ("Meet", CombinatorSymbol::K3Meet)
            };
            let mut node = make_binary_node(
                "AND",
                cgg_kind,
                &left.label,
                sym,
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
            if left.label == "若" || (left.label == "当" && left.operator_kind == "IMPLIES") {
                if !right.extra_meta.iter().any(|(k, _)| k == "cond_prefix") {
                    right.extra_meta.push((String::from("cond_prefix"), Value::from(left.label.as_str())));
                }
                return right;
            }
            if let Some(s) = right.stratum.join_isolated(left.stratum) {
                right.stratum = s;
            }
            for o in &left.offers {
                right.offers.insert(*o);
            }
            for tag in &left.offer_tags {
                right.offer_tags.insert(tag.clone());
            }
            right.is_fw1_monitor |= left.is_fw1_monitor;
            right.is_eternal_claim |= left.is_eternal_claim;
            if left.is_eternal_claim {
                right.extra_meta.push((String::from("temporal_aspect"), Value::from(left.label.as_str())));
            } else if left.is_fw1_monitor || left.stratum == Stratum::S2 {
                right.extra_meta.push((String::from("aspect"), Value::from(left.label.as_str())));
            } else if left.stratum == Stratum::S3 {
                right.extra_meta.push((String::from("deontic"), Value::from(left.label.as_str())));
            } else if left.label == "可" {
                right.extra_meta.push((String::from("modal"), Value::from("可")));
            } else if left.label == "仅" {
                right.extra_meta.push((String::from("restrict_only"), Value::Bool(true)));
            } else if left.label == "乃" {
                right.extra_meta.push((String::from("connective"), Value::from("乃")));
                right.extra_meta.push((String::from("assess_particle"), Value::from("乃")));
            } else if left.label == "以" && right.operator_kind == "DEF_EQ" {
                right.extra_meta.push((String::from("means_marker"), Value::from("以")));
            }
            let is_pp_rel = left.operator_kind == "REL"
                && left.args.len() == 2
                && matches!(
                    left.args[0].label.as_str(),
                    "于" | "在" | "在@境" | "以" | "从" | "由" | "自" | "缘" | "至"
                );
            let right_copula = right
                .extra_meta
                .iter()
                .rev()
                .find(|(k, _)| k == "copula")
                .and_then(|(_, v)| v.as_str())
                .map(String::from);
            if is_pp_rel && right_copula.is_some() && right.operator_kind != "DEF_EQ" {
                let cop_lbl = right_copula.unwrap_or_else(|| String::from("为"));
                let prep_lbl = left.args[0].label.clone();
                let lhs = left.args[1].clone();
                let mut node = make_binary_node(
                    "DEF_EQ",
                    "WitnessTag",
                    &cop_lbl,
                    CombinatorSymbol::K4ContextEq,
                    lhs,
                    right,
                );
                node.extra_meta.push((String::from("copula"), Value::from(cop_lbl.as_str())));
                if prep_lbl == "以" {
                    node.extra_meta.push((String::from("means_marker"), Value::from("以")));
                } else {
                    node.extra_meta.push((String::from("pre_relator"), Value::from(prep_lbl.as_str())));
                }
                return node;
            }
            if is_pp_rel
                && right.operator_kind == "IMPLIES"
                && right.label == "推"
                && right.args.len() == 2
                && right.args[0].label == "premise"
            {
                right.args[0] = left;
            } else if is_pp_rel && right.operator_kind == "FW2_OFFER" {
                let prep_lbl = left.args[0].label.as_str();
                let role_name = match prep_lbl {
                    "于" | "在" | "在@境" => "domain",
                    "以" => "means",
                    "从" | "由" | "自" | "缘" => "src",
                    "至" => "dst",
                    _ => "domain",
                };
                let arg = left.args[1].clone();
                if !right.roles.iter().any(|(k, _)| k == role_name) {
                    right.roles.push((String::from(role_name), arg));
                }
                right.extra_meta.push((String::from("pre_relator"), Value::from(prep_lbl)));
            } else if is_pp_rel
                && !matches!(
                    right.operator_kind.as_str(),
                    "NOT" | "COMPARE" | "IMPLIES" | "IFF" | "DEF_EQ" | "AND" | "OR" | "QUOTIENT"
                )
            {
                let prep_lbl = left.args[0].label.as_str();
                let role_name = match prep_lbl {
                    "于" | "在" | "在@境" => "domain",
                    "以" => "means",
                    "从" | "由" | "自" | "缘" => "src",
                    "至" => "dst",
                    _ => "domain",
                };
                let arg = left.args[1].clone();
                if !right.roles.iter().any(|(k, _)| k == role_name) {
                    right.roles.push((String::from(role_name), arg.clone()));
                }
                right.args.insert(0, arg);
            } else if !matches!(
                right.operator_kind.as_str(),
                "NOT" | "COMPARE" | "IMPLIES" | "IFF" | "DEF_EQ" | "FW2_OFFER" | "AND" | "OR" | "QUOTIENT"
            )
                && !left.is_fw1_monitor
                && !left.is_eternal_claim
                && left.stratum != Stratum::S3
                && left.label != "可"
                && left.label != "仅"
                && left.label != "乃"
            {
                right.args.insert(0, left);
            }
            right.join_stratum_from_children();
            right
        }
        rule_ids::COMPARE_RHS => {
            left.args.push(right);
            left.join_stratum_from_children();
            left
        }
        rule_ids::CARRIER_COMPARE => {
            if right.operator_kind == "NOT" && right.args.len() == 1 {
                let mut inner = right.args.remove(0);
                if inner.operator_kind == "COMPARE" {
                    inner.args.insert(0, left);
                    inner.join_stratum_from_children();
                    let mut neg = SemNode {
                        args: vec![inner],
                        ..right
                    };
                    neg.join_stratum_from_children();
                    return neg;
                }
                right.args.push(inner);
            }
            if right.operator_kind == "COMPARE" {
                right.args.insert(0, left);
                right.join_stratum_from_children();
                return right;
            }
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
        rule_ids::COMPARE_UNARY => {
            let mut half_node = make_carrier_node("半", Stratum::S1);
            half_node.exact_rat = ExactRat::new(crate::fiber_chart::lex::Sign::Pos, 1, 2).ok();
            right.cmp_op = Some(String::from(">"));
            right.extra_meta.push((String::from("surface"), Value::from("过半")));
            right.args = vec![left, half_node];
            right.join_stratum_from_children();
            right
        }
        rule_ids::CARRIER_COPULA => {
            let cop_lbl = right
                .extra_meta
                .iter()
                .rev()
                .find(|(k, _)| k == "copula")
                .and_then(|(_, v)| v.as_str())
                .map(String::from)
                .unwrap_or_else(|| String::from("为"));
            let mut node = make_binary_node(
                "DEF_EQ",
                "WitnessTag",
                &cop_lbl,
                CombinatorSymbol::K4ContextEq,
                left,
                right,
            );
            node.extra_meta.push((String::from("copula"), Value::from(cop_lbl.as_str())));
            node
        }
        rule_ids::COPULA_RHS => {
            right.extra_meta.push((String::from("copula"), Value::from(left.label.as_str())));
            right
        }
        rule_ids::CLAUSE_END_PART => {
            if !right.label.is_empty() && !left.extra_meta.iter().any(|(k, _)| k == "particle_end") {
                left.extra_meta.push((String::from("particle_end"), Value::from(right.label.as_str())));
            }
            left
        }
        rule_ids::PARTICLE_ASSESS_ATTACH => {
            if right.operator_kind == "AND" && right.args.len() == 1 {
                let conn = if !right.label.is_empty() {
                    right.label.clone()
                } else {
                    String::from("而")
                };
                let rhs = right.args.remove(0);
                let (cgg_kind, sym) = if conn == "而" {
                    ("Seq", CombinatorSymbol::K4OpSeq)
                } else {
                    ("Meet", CombinatorSymbol::K3Meet)
                };
                let mut node = make_binary_node("AND", cgg_kind, &conn, sym, left, rhs);
                node.extra_meta.push((String::from("connective"), Value::from(conn.as_str())));
                return node;
            }
            if let Some(s) = right.stratum.join_isolated(left.stratum) {
                right.stratum = s;
            }
            for o in &left.offers {
                right.offers.insert(*o);
            }
            for tag in &left.offer_tags {
                right.offer_tags.insert(tag.clone());
            }
            if left.label == "既" {
                right.is_fw1_monitor = true;
                right.extra_meta.push((String::from("aspect"), Value::from("既")));
            } else if matches!(left.label.as_str(), "故" | "因" | "乃") {
                right.extra_meta.push((String::from("connective"), Value::from(left.label.as_str())));
                right.extra_meta.push((String::from("assess_particle"), Value::from(left.label.as_str())));
            } else {
                right.extra_meta.push((String::from("assess_particle"), Value::from(left.label.as_str())));
            }
            if right.operator_kind == "CARRIER" && right.args.is_empty() {
                right.extra_meta.push((String::from("copula"), Value::from(left.label.as_str())));
            }
            right.join_stratum_from_children();
            right
        }
        rule_ids::PRED_POST_MOD => {
            if right.operator_kind == "REL" && right.args.len() == 2 {
                let prep_lbl = right.args[0].label.as_str();
                let role_name = match prep_lbl {
                    "于" | "在" | "在@境" => "domain",
                    "以" => "means",
                    "从" | "由" | "自" | "缘" => "src",
                    "至" => "dst",
                    _ => "domain",
                };
                let arg = right.args[1].clone();
                if !left.roles.iter().any(|(k, _)| k == role_name) {
                    left.roles.push((String::from(role_name), arg.clone()));
                }
                left.args.push(arg);
                left.extra_meta.push((String::from("post_relator"), Value::from(prep_lbl)));
                left.fate = if left.unmapped_yet || right.fate == CompositionFate::OpenLocus {
                    CompositionFate::OpenLocus
                } else {
                    left.fate.join_closed(right.fate)
                };
                left.join_stratum_from_children();
                left
            } else {
                left.roles.push((String::from("domain"), right.clone()));
                left.args.push(right);
                left.join_stratum_from_children();
                left
            }
        }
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
                let has_dyn = node.args.iter().any(is_dyn_node);
                let has_offer = node.args.iter().any(is_offer_node);
                let all_sheng = node.args[0].label == "生" && node.args.len() == 2;
                if has_dyn && has_offer && !all_sheng {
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
                let lhs = &node.args[0];
                let rhs = &node.args[1];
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
