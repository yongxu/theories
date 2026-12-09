//! `#![no_std]` Algebraic SPPF Fiber-Chart 4-Fate Compiler Engine (`Op 15`).
//!
//! Implements all 4 Composition Fates (`INTACT`, `PROJECTED`, `SEVERED`, `OPEN_LOCUS`)
//! and all 5 Hardened Guards from `daoli/semantic_compiler/FIBER-CHART-SPEC.md`:
//! - Guard 1: Relational `PROJECTED` trigger (`只看`/`仅指`/`以X概全`/`偏取`/`独观`) vs
//!   neutral `CARRIER` nouns (`分数`/`指标`/`系统`), with `界盲` gated on `UnfoldingState`.
//! - Guard 2: Bounded SPPF DP preserving `(min_cost, top2_backptrs)` and upward `parse_count`.
//! - Guard 3: Explicit `UNDECIDED_BUDGET_OVERFLOW` when any span exceeds `256` states.
//! - Guard 4: Monotonic `has_open_locus` propagation (`UNDECIDED_UNMAPPED_YET`, `依然未知`).
//! - Guard 5: Dynamic `lexicon_overlay` (`SituationBinding` + sequential `X者，Y也`
//!   `VerbRegistry`), explicit-sign checked `ExactRat`, and canonical `cgg-wall3-v1` JSON.

#![forbid(unsafe_code)]

pub mod chart;
pub mod lex;
pub mod lower_sem_expr;
pub mod lower_unfolding;

#[cfg(test)]
mod tests;

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::ir::{CombinatorSymbol, Diagnostic, Stratum, MAX_SURFACE_BYTES};
use crate::json::Value;
use crate::wire_v1::{
    OVERALL_CERTIFICATION, STATUS_REJECTED_FW2, STATUS_REJECTED_READING_U, STATUS_UNMAPPED,
    WIRE_SCHEMA_VERSION,
};

use chart::{
    parse_clause_sppf, sat_add_u32, sat_mul_u32, BlindnessObligation, BudgetOverflow,
    MAX_STATES_PER_SPAN,
};
use lex::{
    parse_overlay_category_strict, tokenize_clause_lattice_with_ctx, ClauseFiberContext,
    CompositionFate, ExactRat, LexCategory, MultiFiberOpenLocus, OverlayLexicon,
};
use lower_sem_expr::{
    check_sem_node_firewalls, make_binary_node, make_carrier_node, materialize_top2, SemNode,
};
use lower_unfolding::check_unfolding_collision_witness;

pub const STATUS_KERNEL_ADMISSIBLE: &str = "KERNEL_ADMISSIBLE";
pub const STATUS_AMBIGUOUS_MULTI_PARSE: &str = "AMBIGUOUS_MULTI_PARSE";
pub const STATUS_UNDECIDED_BUDGET_OVERFLOW: &str = "UNDECIDED_BUDGET_OVERFLOW";
pub const MAX_SENTENCES: usize = 64;
pub const MAX_CLAUSE_TOKENS: usize = 128;

#[derive(Clone)]
struct AltParse {
    node: SemNode,
    cost: ExactRat,
}

struct CompiledUnit {
    alternatives: Vec<AltParse>,
    min_cost: ExactRat,
    parse_count: u32,
    parse_count_saturated: bool,
    fate: CompositionFate,
    projected_present: bool,
    severed_present: bool,
    has_open_locus: bool,
    unmapped_glyphs: Vec<String>,
    multi_fiber_open_loci: Vec<MultiFiberOpenLocus>,
    blindness_obligations: Vec<BlindnessObligation>,
    errors: Vec<Diagnostic>,
}

fn push_unique_str(dst: &mut Vec<String>, s: &str) {
    if !s.is_empty() && !dst.iter().any(|x| x == s) {
        dst.push(String::from(s));
    }
}

fn push_unique_multi_fiber(dst: &mut Vec<MultiFiberOpenLocus>, src: &[MultiFiberOpenLocus]) {
    for item in src {
        if !dst.iter().any(|x| x.glyph == item.glyph) {
            dst.push(item.clone());
        }
    }
}

fn is_dang_compound_prefix(clause: &str) -> bool {
    const PREFIXES: &[&str] = &[
        "当且仅当", "当下", "当今", "当前", "当时", "当此", "当际", "适当", "恰当", "相当",
        "应当", "当然", "当选", "当做", "当作", "当成", "担当", "稳当", "得当", "妥当", "当@",
    ];
    PREFIXES.iter().any(|p| clause.starts_with(p))
}

fn push_unique_obl(dst: &mut Vec<BlindnessObligation>, ob: BlindnessObligation) {
    if !dst.iter().any(|x| x == &ob) {
        dst.push(ob);
    }
}

fn compile_plain_clause(
    clause: &str,
    overlay: &OverlayLexicon,
    max_states: usize,
    ctx: ClauseFiberContext,
) -> Result<Result<CompiledUnit, BudgetOverflow>, Diagnostic> {
    let char_count = clause.chars().count();
    if char_count > MAX_CLAUSE_TOKENS {
        return Ok(Err(BudgetOverflow {
            span: (0, char_count.min(u16::MAX as usize) as u16),
            states_seen: char_count,
            limit: MAX_CLAUSE_TOKENS,
        }));
    }
    let lattice = tokenize_clause_lattice_with_ctx(clause, overlay, ctx)?;
    if lattice.char_len as usize > MAX_CLAUSE_TOKENS {
        return Ok(Err(BudgetOverflow {
            span: (0, lattice.char_len),
            states_seen: lattice.char_len as usize,
            limit: MAX_CLAUSE_TOKENS,
        }));
    }
    let (chart, roots) = match parse_clause_sppf(&lattice, max_states) {
        Ok(res) => res,
        Err(ov) => return Ok(Err(ov)),
    };

    if roots.is_empty() {
        if !lattice.multi_fiber_open_loci.is_empty() {
            let mut unmapped_set = BTreeSet::new();
            let mut has_open_locus = true;
            let mut projected_present = false;
            let mut severed_present = false;
            let mut blindness_obligations = Vec::new();
            for loc in &lattice.multi_fiber_open_loci {
                unmapped_set.insert(String::from(loc.glyph));
            }
            for edge in &lattice.edges {
                let m = &edge.meta;
                if m.is_unmapped {
                    has_open_locus = true;
                    if m.unmapped_parts.is_empty() {
                        if !m.glyph.is_empty() {
                            unmapped_set.insert(m.glyph.clone());
                        }
                    } else {
                        for u in &m.unmapped_parts {
                            if !u.is_empty() {
                                unmapped_set.insert(u.clone());
                            }
                        }
                    }
                }
                if m.triggers_projected {
                    projected_present = true;
                    push_unique_obl(
                        &mut blindness_obligations,
                        BlindnessObligation {
                            operator: m.glyph.clone(),
                            target: String::from("$scope"),
                            witness_required: "unfolding_fiber_collision",
                        },
                    );
                }
                if m.idiom_drift {
                    severed_present = true;
                }
            }
            let fate = CompositionFate::OpenLocus;
            let mut unit_node = make_carrier_node(clause, Stratum::S1);
            unit_node.operator_kind = String::from("UNMAPPED_YET");
            unit_node.cgg_kind = String::from("UnmappedYet");
            unit_node.fate = fate;
            unit_node.unmapped_yet = has_open_locus;
            return Ok(Ok(CompiledUnit {
                alternatives: vec![AltParse {
                    node: unit_node,
                    cost: ExactRat::one(),
                }],
                min_cost: ExactRat::one(),
                parse_count: 3,
                parse_count_saturated: false,
                fate,
                projected_present,
                severed_present,
                has_open_locus,
                unmapped_glyphs: unmapped_set.into_iter().collect(),
                multi_fiber_open_loci: lattice.multi_fiber_open_loci,
                blindness_obligations,
                errors: Vec::new(),
            }));
        }
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            format!("no SPPF parse covers clause `{clause}`"),
        ));
    }

    let mut total_parse_count: u32 = 0;
    let mut parse_count_saturated = false;
    let mut has_open_locus = !lattice.multi_fiber_open_loci.is_empty();
    let mut projected_present = false;
    let mut severed_present = false;
    let mut unmapped_set = BTreeSet::new();
    for loc in &lattice.multi_fiber_open_loci {
        unmapped_set.insert(String::from(loc.glyph));
    }
    let mut blindness_obligations = Vec::new();
    let mut errors: Vec<Diagnostic> = Vec::new();
    let mut u_mix_seen = false;
    let mut min_cost = chart.cells[roots[0] as usize].min_cost;
    let mut closed_fate = CompositionFate::Intact;
    let mut candidates: Vec<(ExactRat, usize, u64, SemNode)> = Vec::new();

    let is_pure_unary_lift_of_root = |cid: u32| -> bool {
        let cell = &chart.cells[cid as usize];
        if cell.top2_backptrs[1].is_some() {
            return false;
        }
        if let Some(bp) = cell.top2_backptrs[0] {
            if bp.right_cell == u32::MAX
                && matches!(
                    bp.rule_id,
                    chart::rule_ids::LIFT_PRED_TO_CLAUSE
                        | chart::rule_ids::LIFT_CARRIER_TO_CLAUSE
                        | chart::rule_ids::LIFT_OPEN_TO_CLAUSE
                )
                && roots.contains(&bp.left_cell)
            {
                let child = &chart.cells[bp.left_cell as usize];
                return cell.parse_count == child.parse_count
                    && cell.parse_count_saturated == child.parse_count_saturated
                    && cell.has_open_locus == child.has_open_locus
                    && cell.projected_present == child.projected_present
                    && cell.severed_present == child.severed_present;
            }
        }
        false
    };

    for (root_idx, &root_cid) in roots.iter().enumerate() {
        let root_cell = &chart.cells[root_cid as usize];
        if !is_pure_unary_lift_of_root(root_cid) {
            let (sum, add_sat) = sat_add_u32(total_parse_count, root_cell.parse_count.max(1));
            total_parse_count = sum;
            parse_count_saturated |= root_cell.parse_count_saturated || add_sat;
        }
        has_open_locus |= root_cell.has_open_locus;
        projected_present |= root_cell.projected_present;
        severed_present |= root_cell.severed_present;
        if root_cell.min_cost < min_cost {
            min_cost = root_cell.min_cost;
        }
        closed_fate = closed_fate.join_closed(root_cell.fate);
        for u in &root_cell.unmapped_glyphs {
            if !u.is_empty() {
                unmapped_set.insert(u.clone());
            }
        }
        for ob in &root_cell.blindness_obligations {
            push_unique_obl(&mut blindness_obligations, ob.clone());
        }
        if root_cell.taint.has_u_mix_error || root_cell.taint.stratum == Stratum::U {
            u_mix_seen = true;
        }

        let cell_alts = match materialize_top2(&chart, root_cid) {
            Ok(alts) => alts,
            Err(ov) => return Ok(Err(ov)),
        };
        for (node, cost) in cell_alts {
            let h = node.structural_hash();
            if let Some(existing) = candidates.iter_mut().find(|c| c.2 == h) {
                if (cost, root_idx) < (existing.0, existing.1) {
                    *existing = (cost, root_idx, h, node);
                }
            } else {
                candidates.push((cost, root_idx, h, node));
            }
        }
    }

    if u_mix_seen {
        let msg = "Reading [U] mixed with non-[U] stratum (E-READ-IMPORT)";
        if !errors.iter().any(|d| d.code == "E-READ-IMPORT") {
            errors.push(Diagnostic::err("E-READ-IMPORT", msg));
        }
    }

    candidates.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    candidates.truncate(2);
    let alternatives: Vec<AltParse> = candidates
        .into_iter()
        .map(|(cost, _, _, node)| AltParse { node, cost })
        .collect();

    let fate = if has_open_locus {
        CompositionFate::OpenLocus
    } else {
        closed_fate
    };

    Ok(Ok(CompiledUnit {
        alternatives,
        min_cost,
        parse_count: total_parse_count.max(1),
        parse_count_saturated,
        fate,
        projected_present,
        severed_present,
        has_open_locus,
        unmapped_glyphs: unmapped_set.into_iter().collect(),
        multi_fiber_open_loci: lattice.multi_fiber_open_loci,
        blindness_obligations,
        errors,
    }))
}

fn combine_compiled_units(
    mut a: CompiledUnit,
    mut b: CompiledUnit,
    op_kind: &str,
    cgg_kind: &str,
    label: &str,
    sym: CombinatorSymbol,
) -> CompiledUnit {
    let a0 = a.alternatives.remove(0);
    let b0 = b.alternatives.remove(0);
    let c0 = a0.cost.checked_add(b0.cost).unwrap_or(a0.cost);
    let mut out_alts = vec![AltParse {
        node: make_binary_node(op_kind, cgg_kind, label, sym, a0.node.clone(), b0.node.clone()),
        cost: c0,
    }];
    if let Some(a1) = a.alternatives.pop() {
        let c1 = a1.cost.checked_add(b0.cost).unwrap_or(a1.cost);
        out_alts.push(AltParse {
            node: make_binary_node(op_kind, cgg_kind, label, sym, a1.node, b0.node),
            cost: c1,
        });
    } else if let Some(b1) = b.alternatives.pop() {
        let c1 = a0.cost.checked_add(b1.cost).unwrap_or(a0.cost);
        out_alts.push(AltParse {
            node: make_binary_node(op_kind, cgg_kind, label, sym, a0.node, b1.node),
            cost: c1,
        });
    }

    let (parse_count, mul_sat) = sat_mul_u32(a.parse_count.max(1), b.parse_count.max(1));
    let parse_count_saturated = a.parse_count_saturated || b.parse_count_saturated || mul_sat;
    let has_open_locus = a.has_open_locus || b.has_open_locus;
    let projected_present = a.projected_present || b.projected_present;
    let severed_present = a.severed_present || b.severed_present;
    let fate = if has_open_locus {
        CompositionFate::OpenLocus
    } else {
        a.fate.join_closed(b.fate)
    };
    let mut unmapped = a.unmapped_glyphs;
    for u in &b.unmapped_glyphs {
        push_unique_str(&mut unmapped, u);
    }
    let mut multi_fiber = a.multi_fiber_open_loci;
    push_unique_multi_fiber(&mut multi_fiber, &b.multi_fiber_open_loci);
    let mut obs = a.blindness_obligations;
    for ob in b.blindness_obligations {
        push_unique_obl(&mut obs, ob);
    }
    let mut errors = a.errors;
    for e in b.errors {
        if !errors.iter().any(|x| x.code == e.code && x.message == e.message) {
            errors.push(e);
        }
    }
    let min_cost = a.min_cost.checked_add(b.min_cost).unwrap_or(a.min_cost);

    CompiledUnit {
        alternatives: out_alts,
        min_cost,
        parse_count: parse_count.max(1),
        parse_count_saturated,
        fate,
        projected_present,
        severed_present,
        has_open_locus,
        unmapped_glyphs: unmapped,
        multi_fiber_open_loci: multi_fiber,
        blindness_obligations: obs,
        errors,
    }
}

fn fold_units_balanced(
    mut units: Vec<CompiledUnit>,
    op_kind: &str,
    cgg_kind: &str,
    label: &str,
    sym: CombinatorSymbol,
) -> CompiledUnit {
    if units.is_empty() {
        return rhs_dummy();
    }
    while units.len() > 1 {
        let mut next = Vec::with_capacity(units.len().div_ceil(2));
        let mut iter = units.into_iter();
        while let Some(left) = iter.next() {
            if let Some(right) = iter.next() {
                next.push(combine_compiled_units(
                    left, right, op_kind, cgg_kind, label, sym,
                ));
            } else {
                next.push(left);
            }
        }
        units = next;
    }
    units.into_iter().next().unwrap_or_else(rhs_dummy)
}

fn compile_sentence_clauses(
    clauses: &[&str],
    overlay: &mut OverlayLexicon,
    max_states: usize,
    clause_summaries: &mut Vec<Value>,
    ctx: ClauseFiberContext,
) -> Result<Result<CompiledUnit, BudgetOverflow>, Diagnostic> {
    if clauses.is_empty() {
        return Err(Diagnostic::err("E-CGG-SYNTAX", "Empty clause list"));
    }
    if clauses.len() == 1 {
        let cl = clauses[0];
        let cu = match compile_plain_clause(cl, overlay, max_states, ctx)? {
            Ok(u) => u,
            Err(ov) => return Ok(Err(ov)),
        };
        clause_summaries.push(Value::object(&[
            ("kind", Value::from("CLAUSE")),
            ("text", Value::from(cl)),
            ("fate", Value::from(cu.fate.as_str())),
            ("projected_present", Value::Bool(cu.projected_present)),
            ("has_open_locus", Value::Bool(cu.has_open_locus)),
        ]));
        return Ok(Ok(cu));
    }

    // Frame 1: `凡 X [者]，[必/则/即] Y`
    if let Some(ante_raw) = clauses[0].strip_prefix('凡') {
        let ante_clean = ante_raw.trim().strip_suffix('者').unwrap_or(ante_raw.trim()).trim();
        let mut rest: Vec<String> = clauses[1..].iter().map(|s| String::from(s.trim())).collect();
        let mut conn = "则";
        let mut modal_nec = false;
        if let Some(first) = rest.first_mut() {
            if let Some(r) = first.strip_prefix('必') {
                modal_nec = true;
                *first = String::from(r.trim());
            } else if let Some(r) = first.strip_prefix('则') {
                conn = "则";
                *first = String::from(r.trim());
            } else if let Some(r) = first.strip_prefix('即') {
                conn = "即";
                *first = String::from(r.trim());
            }
            if let Some(r) = first.strip_prefix('必') {
                modal_nec = true;
                *first = String::from(r.trim());
            }
        }
        let rest_refs: Vec<&str> = rest.iter().map(|s| s.as_str()).filter(|s| !s.is_empty()).collect();
        if !ante_clean.is_empty() && !rest_refs.is_empty() {
            let a = match compile_plain_clause(ante_clean, overlay, max_states, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            };
            let mut dummy = Vec::new();
            let b = match compile_sentence_clauses(&rest_refs, overlay, max_states, &mut dummy, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            };
            let mut imp = combine_compiled_units(a, b, "IMPLIES", "Implies", "则", CombinatorSymbol::K1App);
            for alt in &mut imp.alternatives {
                alt.node.extra_meta.push((String::from("connective"), Value::from(conn)));
                if modal_nec {
                    alt.node.extra_meta.push((String::from("modal"), Value::from("必")));
                }
            }
            let wrapped_alts: Vec<AltParse> = imp
                .alternatives
                .drain(..)
                .map(|alt| {
                    let imp_node = alt.node;
                    let q_node = SemNode {
                        operator_kind: String::from("QUANT"),
                        cgg_kind: String::from("Forall"),
                        label: String::from("forall"),
                        sym: CombinatorSymbol::K1Pi,
                        stratum: imp_node.stratum,
                        offers: imp_node.offers.clone(),
                        offer_tags: imp_node.offer_tags.clone(),
                        unmapped_yet: false,
                        glyph: String::from("凡"),
                        fate: imp.fate,
                        idiom_drift: imp_node.idiom_drift,
                        idiom_coord: None,
                        is_fw1_monitor: imp_node.is_fw1_monitor,
                        is_eternal_claim: imp_node.is_eternal_claim,
                        neutral_verb_ops: false,
                        exact_rat: None,
                        cmp_op: None,
                        extra_meta: vec![(String::from("quantifier"), Value::from("凡"))],
                        args: vec![imp_node],
                        roles: Vec::new(),
                    };
                    AltParse {
                        node: q_node,
                        cost: alt.cost,
                    }
                })
                .collect();
            let mut q = imp;
            q.alternatives = wrapped_alts;
            clause_summaries.push(Value::object(&[
                ("kind", Value::from("QUANT")),
                ("fate", Value::from(q.fate.as_str())),
                ("projected_present", Value::Bool(q.projected_present)),
                ("has_open_locus", Value::Bool(q.has_open_locus)),
            ]));
            return Ok(Ok(q));
        }
    }

    // Frame 2: Expressibility / FW1 boundary (`[N 可 V]，[非常 N]`)
    if clauses.len() == 2 && clauses[0].contains('可') && clauses[1].starts_with("非常") {
        let a = match compile_plain_clause(clauses[0], overlay, max_states, ctx)? {
            Ok(u) => u,
            Err(ov) => return Ok(Err(ov)),
        };
        let b = match compile_plain_clause(clauses[1], overlay, max_states, ctx)? {
            Ok(u) => u,
            Err(ov) => return Ok(Err(ov)),
        };
        let mut fw1 = combine_compiled_units(
            a,
            b,
            "FW1_WINDOW",
            "Monitor",
            "有限可道⊭常道",
            CombinatorSymbol::K6aMonitorFW1,
        );
        for alt in &mut fw1.alternatives {
            if alt.node.stratum == Stratum::S1 {
                alt.node.stratum = Stratum::S2;
            }
            alt.node.is_fw1_monitor = true;
            alt.node.extra_meta.push((
                String::from("fw1_principle"),
                Value::from("finite_cannot_certify_eternal"),
            ));
            alt.node.extra_meta.push((String::from("rule2"), Value::Bool(true)));
            alt.node.extra_meta.push((
                String::from("overall_certification"),
                Value::from(OVERALL_CERTIFICATION),
            ));
        }
        clause_summaries.push(Value::object(&[
            ("kind", Value::from("FW1_WINDOW")),
            ("fate", Value::from(fw1.fate.as_str())),
            ("projected_present", Value::Bool(fw1.projected_present)),
            ("has_open_locus", Value::Bool(fw1.has_open_locus)),
        ]));
        return Ok(Ok(fw1));
    }

    // Frame 3: `X，不如 Y` -> COMPARE(Y > X)
    if let Some(last) = clauses.last() {
        if let Some(rhs_raw) = last.strip_prefix("不如") {
            let rhs_clean = rhs_raw.trim();
            if !rhs_clean.is_empty() {
                let mut dummy = Vec::new();
                let lhs = match compile_sentence_clauses(&clauses[..clauses.len() - 1], overlay, max_states, &mut dummy, ctx)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(Err(ov)),
                };
                let rhs = match compile_plain_clause(rhs_clean, overlay, max_states, ctx)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(Err(ov)),
                };
                let mut cmp = combine_compiled_units(
                    rhs,
                    lhs,
                    "COMPARE",
                    "RoleApp",
                    "不如",
                    CombinatorSymbol::K1App,
                );
                for alt in &mut cmp.alternatives {
                    alt.node.cmp_op = Some(String::from(">"));
                    alt.node.extra_meta.push((String::from("surface"), Value::from("不如")));
                    if alt.node.args.len() >= 2 {
                        let pref = alt.node.args[0].clone();
                        let comp = alt.node.args[1].clone();
                        alt.node.roles = vec![
                            (String::from("preferred"), pref),
                            (String::from("compared"), comp),
                        ];
                    }
                }
                clause_summaries.push(Value::object(&[
                    ("kind", Value::from("COMPARE")),
                    ("fate", Value::from(cmp.fate.as_str())),
                    ("projected_present", Value::Bool(cmp.projected_present)),
                    ("has_open_locus", Value::Bool(cmp.has_open_locus)),
                ]));
                return Ok(Ok(cmp));
            }
        }
    }

    // Frame 4: `X [者]，Y 也/矣` -> DEF_EQ
    if let Some(last) = clauses.last() {
        let end_g_opt = if last.ends_with('也') {
            Some("也")
        } else if last.ends_with('矣') {
            Some("矣")
        } else {
            None
        };
        if let Some(end_g) = end_g_opt {
            let rhs_body = last.strip_suffix(end_g).unwrap_or(last).trim();
            if !rhs_body.is_empty() {
                let is_def_verb = clauses.len() == 2
                    && clauses[0].ends_with('者')
                    && clauses[0].strip_suffix('者').is_some_and(|h| !h.trim().is_empty() && h.trim().chars().count() <= 6);
                let (lhs_unit, def_head_opt) = if is_def_verb {
                    let head = clauses[0].strip_suffix('者').unwrap_or("").trim();
                    let head_meta = overlay.lookup(head);
                    let (head_node, has_open, unmapped_glyphs, proj, sev, fate) = if head_meta.is_unmapped {
                        let mut offers = BTreeSet::new();
                        if let Some(oid) = head_meta.offer_id {
                            offers.insert(oid);
                        }
                        let mut offer_tags = BTreeSet::new();
                        if let Some(ref tag) = head_meta.offer_tag {
                            offer_tags.insert(tag.clone());
                        }
                        let mut extra_meta = Vec::new();
                        if let Some(ref rf) = head_meta.role_frame {
                            extra_meta.push((String::from("role_frame"), rf.clone()));
                        }
                        if let Some(ref prov) = head_meta.provenance {
                            extra_meta.push((String::from("provenance"), Value::from(prov.as_str())));
                        }
                        let node = SemNode {
                            operator_kind: String::from("UNMAPPED_YET"),
                            cgg_kind: String::from("UnmappedYet"),
                            label: String::from(head),
                            sym: CombinatorSymbol::CoreRoot,
                            stratum: head_meta.stratum,
                            offers,
                            offer_tags,
                            unmapped_yet: true,
                            glyph: String::from(head),
                            fate: CompositionFate::OpenLocus,
                            idiom_drift: false,
                            idiom_coord: None,
                            is_fw1_monitor: head_meta.is_fw1_monitor,
                            is_eternal_claim: false,
                            neutral_verb_ops: false,
                            exact_rat: None,
                            cmp_op: None,
                            extra_meta,
                            args: Vec::new(),
                            roles: Vec::new(),
                        };
                        (
                            node,
                            true,
                            head_meta.unmapped_parts.clone(),
                            false,
                            false,
                            CompositionFate::OpenLocus,
                        )
                    } else {
                        let head_stratum = if head == "生" { Stratum::S3 } else { head_meta.stratum };
                        let mut node = make_carrier_node(head, head_stratum);
                        if let Some(oid) = head_meta.offer_id {
                            node.offers.insert(oid);
                        }
                        if let Some(ref tag) = head_meta.offer_tag {
                            node.offer_tags.clear();
                            node.offer_tags.insert(tag.clone());
                        }
                        node.is_fw1_monitor = head_meta.is_fw1_monitor;
                        node.idiom_drift = head_meta.idiom_drift;
                        node.fate = head_meta.fate();
                        if let Some(ref rf) = head_meta.role_frame {
                            node.extra_meta.push((String::from("role_frame"), rf.clone()));
                        }
                        if let Some(ref prov) = head_meta.provenance {
                            node.extra_meta.push((String::from("provenance"), Value::from(prov.as_str())));
                        }
                        (
                            node,
                            false,
                            Vec::new(),
                            head_meta.triggers_projected,
                            head_meta.idiom_drift,
                            head_meta.fate(),
                        )
                    };
                    let u = CompiledUnit {
                        alternatives: vec![AltParse {
                            node: head_node,
                            cost: ExactRat::zero(),
                        }],
                        min_cost: ExactRat::zero(),
                        parse_count: 1,
                        parse_count_saturated: false,
                        fate,
                        projected_present: proj,
                        severed_present: sev,
                        has_open_locus: has_open,
                        unmapped_glyphs,
                        multi_fiber_open_loci: Vec::new(),
                        blindness_obligations: Vec::new(),
                        errors: Vec::new(),
                    };
                    (u, Some(String::from(head)))
                } else {
                    let mut dummy = Vec::new();
                    let u = match compile_sentence_clauses(&clauses[..clauses.len() - 1], overlay, max_states, &mut dummy, ctx)? {
                        Ok(u) => u,
                        Err(ov) => return Ok(Err(ov)),
                    };
                    (u, None)
                };

                let (neg_def, rhs_clean) = if rhs_body.starts_with('非') && !rhs_body.starts_with("非常") && rhs_body.chars().count() > 1 {
                    (true, rhs_body.strip_prefix('非').unwrap_or(rhs_body).trim())
                } else {
                    (false, rhs_body)
                };
                let rhs_unit = match compile_plain_clause(rhs_clean, overlay, max_states, ctx)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(Err(ov)),
                };
                if let Some(ref head) = def_head_opt {
                    let keep_existing = overlay.entries.get(head.as_str()).is_some_and(|m| {
                        m.provenance.as_deref() == Some("wen_definition")
                            || matches!(m.stratum, Stratum::S2 | Stratum::S3 | Stratum::U)
                            || m.forbid_lean_anchors
                    }) || overlay.is_statically_fw2_locked(head.as_str());
                    if !keep_existing {
                        overlay.register_defined_verb(head)?;
                    }
                }
                let mut def_unit = combine_compiled_units(
                    lhs_unit,
                    rhs_unit,
                    "DEF_EQ",
                    "WitnessTag",
                    "者也",
                    CombinatorSymbol::K4ContextEq,
                );
                for alt in &mut def_unit.alternatives {
                    alt.node.extra_meta.push((String::from("particle_end"), Value::from(end_g)));
                }
                if neg_def {
                    let def_fate = def_unit.fate;
                    def_unit.alternatives = def_unit
                        .alternatives
                        .drain(..)
                        .map(|alt| {
                            let inner = alt.node;
                            let neg_node = SemNode {
                                operator_kind: String::from("NOT"),
                                cgg_kind: String::from("Not"),
                                label: String::from("非"),
                                sym: CombinatorSymbol::K1App,
                                stratum: inner.stratum,
                                offers: inner.offers.clone(),
                                offer_tags: inner.offer_tags.clone(),
                                unmapped_yet: false,
                                glyph: String::from("非"),
                                fate: def_fate,
                                idiom_drift: inner.idiom_drift,
                                idiom_coord: None,
                                is_fw1_monitor: false,
                                is_eternal_claim: false,
                                neutral_verb_ops: false,
                                exact_rat: None,
                                cmp_op: None,
                                extra_meta: Vec::new(),
                                args: vec![inner],
                                roles: Vec::new(),
                            };
                            AltParse {
                                node: neg_node,
                                cost: alt.cost,
                            }
                        })
                        .collect();
                }
                clause_summaries.push(Value::object(&[
                    ("kind", Value::from("DEF_EQ")),
                    ("head", Value::from(def_head_opt.as_deref().unwrap_or(clauses[0]))),
                    ("fate", Value::from(def_unit.fate.as_str())),
                    ("projected_present", Value::Bool(def_unit.projected_present)),
                    ("has_open_locus", Value::Bool(def_unit.has_open_locus)),
                ]));
                return Ok(Ok(def_unit));
            }
        }
    }

    // Frame 5: `愈 A，愈 B` / `越 A，越 B`
    if clauses.len() == 2
        && (clauses[0].contains('愈') || clauses[0].contains('越'))
        && (clauses[1].contains('愈') || clauses[1].contains('越'))
    {
        let a_s: String = clauses[0].chars().filter(|&c| c != '愈' && c != '越').collect();
        let b_s: String = clauses[1].chars().filter(|&c| c != '愈' && c != '越').collect();
        if !a_s.is_empty() && !b_s.is_empty() {
            let a = match compile_plain_clause(&a_s, overlay, max_states, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            };
            let b = match compile_plain_clause(&b_s, overlay, max_states, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            };
            let mut fx = combine_compiled_units(a, b, "FIXPOINT", "Redup", "愈…愈…", CombinatorSymbol::K5Gfp);
            for alt in &mut fx.alternatives {
                alt.node.extra_meta.push((String::from("escalation"), Value::Bool(true)));
                alt.node.extra_meta.push((String::from("frame"), Value::from("愈A愈B")));
            }
            clause_summaries.push(Value::object(&[
                ("kind", Value::from("FIXPOINT")),
                ("fate", Value::from(fx.fate.as_str())),
                ("projected_present", Value::Bool(fx.projected_present)),
                ("has_open_locus", Value::Bool(fx.has_open_locus)),
            ]));
            return Ok(Ok(fx));
        }
    }

    // Frame 5b: `非 A，即 B` -> OR(A, B)
    if clauses.len() == 2
        && clauses[0].starts_with('非')
        && !clauses[0].starts_with("非常")
        && clauses[1].starts_with('即')
    {
        let a_s = clauses[0].strip_prefix('非').unwrap_or("").trim();
        let b_s = clauses[1].strip_prefix('即').unwrap_or("").trim();
        if !a_s.is_empty() && !b_s.is_empty() {
            let a = match compile_plain_clause(a_s, overlay, max_states, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            };
            let b = match compile_plain_clause(b_s, overlay, max_states, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            };
            let mut or_u = combine_compiled_units(a, b, "OR", "Seq", "非…即…", CombinatorSymbol::K3Meet);
            for alt in &mut or_u.alternatives {
                alt.node.extra_meta.push((String::from("connective"), Value::from("非即")));
            }
            clause_summaries.push(Value::object(&[
                ("kind", Value::from("OR")),
                ("fate", Value::from(or_u.fate.as_str())),
                ("projected_present", Value::Bool(or_u.projected_present)),
                ("has_open_locus", Value::Bool(or_u.has_open_locus)),
            ]));
            return Ok(Ok(or_u));
        }
    }

    // Frame 5c: Wall 3 counterfactual `否则` (`[若 P，则 A]，否则 B` -> `(P -> A) AND (¬P -> B)`)
    if let Some(f_idx) = (1..clauses.len()).find(|&idx| clauses[idx].starts_with("否则")) {
        let mut prefix: Vec<String> = clauses[..f_idx].iter().map(|s| String::from(s.trim())).collect();
        if prefix.len() == 1 && prefix[0].starts_with('若') && prefix[0].chars().count() > 1 {
            prefix[0] = String::from(prefix[0].strip_prefix('若').unwrap_or(&prefix[0]).trim());
        }
        let prefix_refs: Vec<&str> = prefix.iter().map(|s| s.as_str()).collect();
        let mut dummy = Vec::new();
        let mut prefix_unit = match compile_sentence_clauses(&prefix_refs, overlay, max_states, &mut dummy, ctx)? {
            Ok(u) => u,
            Err(ov) => return Ok(Err(ov)),
        };

        let else_head = clauses[f_idx].strip_prefix("否则").unwrap_or("").trim();
        let mut else_clauses: Vec<&str> = Vec::new();
        if !else_head.is_empty() {
            else_clauses.push(else_head);
        }
        else_clauses.extend_from_slice(&clauses[f_idx + 1..]);
        let else_unit = if else_clauses.is_empty() {
            CompiledUnit {
                alternatives: vec![AltParse {
                    node: make_carrier_node("空", Stratum::S1),
                    cost: ExactRat::zero(),
                }],
                min_cost: ExactRat::zero(),
                parse_count: 1,
                parse_count_saturated: false,
                fate: CompositionFate::Intact,
                projected_present: false,
                severed_present: false,
                has_open_locus: false,
                unmapped_glyphs: Vec::new(),
                multi_fiber_open_loci: Vec::new(),
                blindness_obligations: Vec::new(),
                errors: Vec::new(),
            }
        } else {
            match compile_sentence_clauses(&else_clauses, overlay, max_states, &mut dummy, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            }
        };

        let p0_alt = prefix_unit.alternatives[0].clone();
        let p0 = &p0_alt.node;
        if p0.operator_kind == "IMPLIES" && p0.args.len() >= 2 {
            let cond = p0.args[0].clone();
            let neg_cond = SemNode {
                operator_kind: String::from("NOT"),
                cgg_kind: String::from("Not"),
                label: String::from("不然"),
                sym: CombinatorSymbol::K1App,
                stratum: cond.stratum,
                offers: cond.offers.clone(),
                offer_tags: cond.offer_tags.clone(),
                unmapped_yet: false,
                glyph: String::from("不然"),
                fate: cond.fate,
                idiom_drift: cond.idiom_drift,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: vec![(String::from("wall3_reduction"), Value::from("不·然·则"))],
                args: vec![cond],
                roles: Vec::new(),
            };
            let neg_u = CompiledUnit {
                alternatives: vec![AltParse {
                    node: neg_cond,
                    cost: prefix_unit.min_cost,
                }],
                min_cost: prefix_unit.min_cost,
                parse_count: prefix_unit.parse_count.max(1),
                parse_count_saturated: prefix_unit.parse_count_saturated,
                fate: prefix_unit.fate,
                projected_present: prefix_unit.projected_present,
                severed_present: prefix_unit.severed_present,
                has_open_locus: prefix_unit.has_open_locus,
                unmapped_glyphs: prefix_unit.unmapped_glyphs.clone(),
                multi_fiber_open_loci: prefix_unit.multi_fiber_open_loci.clone(),
                blindness_obligations: prefix_unit.blindness_obligations.clone(),
                errors: Vec::new(),
            };
            let mut else_imp = combine_compiled_units(neg_u, else_unit, "IMPLIES", "Implies", "则", CombinatorSymbol::K1App);
            for alt in &mut else_imp.alternatives {
                alt.node.extra_meta.push((String::from("connective"), Value::from("否则")));
                alt.node.extra_meta.push((String::from("wall3_reduction"), Value::from("不·然·则")));
            }
            let mut res = combine_compiled_units(prefix_unit, else_imp, "AND", "Meet", "否则", CombinatorSymbol::K3Meet);
            for alt in &mut res.alternatives {
                alt.node.extra_meta.push((String::from("connective"), Value::from("否则")));
                alt.node.extra_meta.push((String::from("wall3_reduction"), Value::from("不·然·则")));
            }
            clause_summaries.push(Value::object(&[
                ("kind", Value::from("OR_ELSE")),
                ("fate", Value::from(res.fate.as_str())),
                ("projected_present", Value::Bool(res.projected_present)),
                ("has_open_locus", Value::Bool(res.has_open_locus)),
            ]));
            return Ok(Ok(res));
        }

        let prefix_fate = prefix_unit.fate;
        prefix_unit.alternatives = prefix_unit
            .alternatives
            .drain(..)
            .map(|alt| {
                let p = alt.node;
                let neg_cond = SemNode {
                    operator_kind: String::from("NOT"),
                    cgg_kind: String::from("Not"),
                    label: String::from("不然"),
                    sym: CombinatorSymbol::K1App,
                    stratum: p.stratum,
                    offers: p.offers.clone(),
                    offer_tags: p.offer_tags.clone(),
                    unmapped_yet: false,
                    glyph: String::from("不然"),
                    fate: prefix_fate,
                    idiom_drift: p.idiom_drift,
                    idiom_coord: None,
                    is_fw1_monitor: false,
                    is_eternal_claim: false,
                    neutral_verb_ops: false,
                    exact_rat: None,
                    cmp_op: None,
                    extra_meta: vec![(String::from("wall3_reduction"), Value::from("不·然·则"))],
                    args: vec![p],
                    roles: Vec::new(),
                };
                AltParse {
                    node: neg_cond,
                    cost: alt.cost,
                }
            })
            .collect();
        let mut res = combine_compiled_units(prefix_unit, else_unit, "IMPLIES", "Implies", "否则", CombinatorSymbol::K1App);
        for alt in &mut res.alternatives {
            alt.node.extra_meta.push((String::from("connective"), Value::from("否则")));
            alt.node.extra_meta.push((String::from("wall3_reduction"), Value::from("不·然·则")));
        }
        clause_summaries.push(Value::object(&[
            ("kind", Value::from("OR_ELSE")),
            ("fate", Value::from(res.fate.as_str())),
            ("projected_present", Value::Bool(res.projected_present)),
            ("has_open_locus", Value::Bool(res.has_open_locus)),
        ]));
        return Ok(Ok(res));
    }

    // Frame 6: `若 X，[则/即] Y`, `当 X，则 Y`, `既欲 V，[则] Y` (`法`), `X，则/即/乃/故 Y`, or implicit consequence
    let starts_with_ruo = clauses[0].starts_with('若') && clauses[0].chars().count() > 1;
    let then_marker = ["则", "即", "乃", "故"]
        .iter()
        .copied()
        .find(|&m| clauses[1].starts_with(m) && clauses[1].chars().count() > m.chars().count());
    let starts_with_dang_cond = clauses[0].starts_with('当')
        && clauses[0].chars().count() > 1
        && !is_dang_compound_prefix(clauses[0])
        && matches!(then_marker, Some("则" | "即"));
    let starts_with_jiyu = !clauses[0].starts_with('非')
        && (clauses[0].contains("既欲") || clauses[0].contains("既愿"));
    let c0_is_neg_start = clauses[0].starts_with('不') || clauses[0].starts_with('非');
    let has_implicit_conseq = clauses.len() == 2
        && !clauses[0].contains('愈')
        && !clauses[0].contains('越')
        && (clauses[1].starts_with('必')
            || clauses[1].starts_with('愈')
            || clauses[1].starts_with('越')
            || clauses[1].starts_with("不足")
            || clauses[1].starts_with("不可")
            || clauses[1].starts_with('终')
            || clauses[1].contains('必')
            || (clauses[1].starts_with('非') && clauses[1].contains('即'))
            || (clauses[0].contains('而')
                && !clauses[0].ends_with('者')
                && !clauses[1].contains("以及")
                && !clauses[1].contains('吾')
                && !c0_is_neg_start)
            || ((clauses[1].starts_with('不') || clauses[1].starts_with('未'))
                && clauses[1].chars().count() == 2
                && (clauses[0].contains('抓')
                    || clauses[0].contains('推')
                    || clauses[0].contains('开')
                    || clauses[0].contains('闭')
                    || clauses[0].contains('持'))));

    if (starts_with_ruo || starts_with_dang_cond || starts_with_jiyu || then_marker.is_some() || has_implicit_conseq)
        && !clauses[0].starts_with("非若")
    {
        let ante_s = if starts_with_ruo {
            clauses[0].strip_prefix('若').unwrap_or(clauses[0]).trim()
        } else if starts_with_dang_cond {
            clauses[0].strip_prefix('当').unwrap_or(clauses[0]).trim()
        } else {
            clauses[0]
        };
        let ante_clean = ante_s.strip_prefix('则').unwrap_or(ante_s).trim();
        let ante_ctx = if starts_with_jiyu {
            ClauseFiberContext {
                has_explicit_val_premise: true,
            }
        } else {
            ctx
        };
        let a = match compile_plain_clause(ante_clean, overlay, max_states, ante_ctx)? {
            Ok(u) => u,
            Err(ov) => return Ok(Err(ov)),
        };
        let conn = then_marker.unwrap_or("则");
        let mut cons_list: Vec<String> = clauses[1..].iter().map(|s| String::from(*s)).collect();
        if let Some(m) = then_marker {
            cons_list[0] = String::from(cons_list[0].strip_prefix(m).unwrap_or(&cons_list[0]).trim());
        }
        let cons_refs: Vec<&str> = cons_list.iter().map(|s| s.as_str()).filter(|s| !s.is_empty()).collect();
        let cons_ctx = ClauseFiberContext {
            has_explicit_val_premise: ctx.has_explicit_val_premise || starts_with_jiyu,
        };
        let mut dummy = Vec::new();
        let b = match compile_sentence_clauses(&cons_refs, overlay, max_states, &mut dummy, cons_ctx)? {
            Ok(u) => u,
            Err(ov) => return Ok(Err(ov)),
        };
        let lbl = if starts_with_ruo {
            "若则"
        } else if starts_with_dang_cond {
            "当则"
        } else if starts_with_jiyu {
            "既欲则"
        } else {
            conn
        };
        let mut imp = combine_compiled_units(a, b, "IMPLIES", "Implies", lbl, CombinatorSymbol::K1App);
        for alt in &mut imp.alternatives {
            alt.node.extra_meta.push((String::from("connective"), Value::from(conn)));
            alt.node.extra_meta.push((String::from("implicit_conseq"), Value::Bool(has_implicit_conseq)));
            if starts_with_dang_cond {
                alt.node.extra_meta.push((String::from("cond_prefix"), Value::from("当")));
            }
            if starts_with_jiyu {
                alt.node.extra_meta.push((String::from("fiber_layer"), Value::from("法")));
                alt.node.extra_meta.push((String::from("requires_explicit_val"), Value::Bool(true)));
            }
        }
        clause_summaries.push(Value::object(&[
            ("kind", Value::from("IMPLIES")),
            ("fate", Value::from(imp.fate.as_str())),
            ("projected_present", Value::Bool(imp.projected_present)),
            ("has_open_locus", Value::Bool(imp.has_open_locus)),
        ]));
        return Ok(Ok(imp));
    }

    // Frame 7: `互文` parallel clauses (`不以物喜，不以己悲`)
    if clauses.len() == 2 {
        let c0 = clauses[0];
        let c1 = clauses[1];
        let (neg0, rest0) = if let Some(r) = c0.strip_prefix("不以") {
            (true, r)
        } else if let Some(r) = c0.strip_prefix('以') {
            (false, r)
        } else {
            (false, "")
        };
        let (neg1, rest1) = if let Some(r) = c1.strip_prefix("不以") {
            (true, r)
        } else if let Some(r) = c1.strip_prefix('以') {
            (false, r)
        } else {
            (false, "")
        };
        if !rest0.is_empty() && !rest1.is_empty() && neg0 == neg1 && rest0.chars().count() == 2 && rest1.chars().count() == 2 {
            let s0: String = rest0.chars().take(1).collect();
            let p0: String = rest0.chars().skip(1).take(1).collect();
            let s1: String = rest1.chars().take(1).collect();
            let p1: String = rest1.chars().skip(1).take(1).collect();
            let subjs = [s0, s1];
            let preds = [p0, p1];
            let mut s_units: Vec<CompiledUnit> = Vec::with_capacity(2);
            for su in &subjs {
                let u = match compile_plain_clause(su, overlay, max_states, ctx)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(Err(ov)),
                };
                s_units.push(u);
            }
            let mut p_units: Vec<CompiledUnit> = Vec::with_capacity(2);
            for pr in &preds {
                let u = match compile_plain_clause(pr, overlay, max_states, ctx)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(Err(ov)),
                };
                p_units.push(u);
            }

            let mut parse_count: u32 = 1;
            let mut parse_count_saturated = false;
            let mut has_open_locus = false;
            let mut projected_present = false;
            let mut severed_present = false;
            let mut unmapped_set = BTreeSet::new();
            let mut blindness_obligations = Vec::new();
            let mut errors: Vec<Diagnostic> = Vec::new();
            let mut min_cost = ExactRat::zero();
            let mut closed_fate = CompositionFate::Intact;

            for u in s_units.iter().chain(p_units.iter()) {
                let (mul, mul_sat) = sat_mul_u32(parse_count, u.parse_count.max(1));
                parse_count = mul;
                parse_count_saturated |= u.parse_count_saturated || mul_sat;
                has_open_locus |= u.has_open_locus;
                projected_present |= u.projected_present;
                severed_present |= u.severed_present;
                closed_fate = closed_fate.join_closed(u.fate);
                min_cost = min_cost.checked_add(u.min_cost).unwrap_or(min_cost);
                for g in &u.unmapped_glyphs {
                    if !g.is_empty() {
                        unmapped_set.insert(g.clone());
                    }
                }
                for ob in &u.blindness_obligations {
                    push_unique_obl(&mut blindness_obligations, ob.clone());
                }
                for e in &u.errors {
                    if !errors.iter().any(|x| x.code == e.code && x.message == e.message) {
                        errors.push(e.clone());
                    }
                }
            }
            let fate = if has_open_locus {
                CompositionFate::OpenLocus
            } else {
                closed_fate
            };

            let mut expanded_nodes: Vec<SemNode> = Vec::with_capacity(4);
            for s_unit in &s_units {
                for p_unit in &p_units {
                    let sn = s_unit.alternatives[0].node.clone();
                    let pn = p_unit.alternatives[0].node.clone();
                    let pair_lbl = format!("{}({})", pn.label, sn.label);
                    let mut pair_node = SemNode {
                        operator_kind: String::from("PRED"),
                        cgg_kind: String::from("RolePred"),
                        label: pair_lbl.clone(),
                        sym: CombinatorSymbol::K1App,
                        stratum: Stratum::S1,
                        offers: BTreeSet::new(),
                        offer_tags: BTreeSet::new(),
                        unmapped_yet: false,
                        glyph: pair_lbl,
                        fate: sn.fate.join_closed(pn.fate),
                        idiom_drift: sn.idiom_drift || pn.idiom_drift,
                        idiom_coord: None,
                        is_fw1_monitor: false,
                        is_eternal_claim: false,
                        neutral_verb_ops: false,
                        exact_rat: None,
                        cmp_op: None,
                        extra_meta: vec![(String::from("expanded_from"), Value::from("dist_cross"))],
                        args: vec![sn.clone(), pn.clone()],
                        roles: vec![
                            (String::from("subject"), sn),
                            (String::from("predicate"), pn),
                        ],
                    };
                    pair_node.join_stratum_from_children();
                    if neg0 {
                        let not_lbl = format!("not_{}", pair_node.label);
                        pair_node = SemNode {
                            operator_kind: String::from("NOT"),
                            cgg_kind: String::from("Not"),
                            label: not_lbl.clone(),
                            sym: CombinatorSymbol::K1App,
                            stratum: pair_node.stratum,
                            offers: pair_node.offers.clone(),
                            offer_tags: pair_node.offer_tags.clone(),
                            unmapped_yet: false,
                            glyph: not_lbl,
                            fate: pair_node.fate,
                            idiom_drift: pair_node.idiom_drift,
                            idiom_coord: None,
                            is_fw1_monitor: false,
                            is_eternal_claim: false,
                            neutral_verb_ops: false,
                            exact_rat: None,
                            cmp_op: None,
                            extra_meta: Vec::new(),
                            args: vec![pair_node],
                            roles: Vec::new(),
                        };
                    }
                    expanded_nodes.push(pair_node);
                }
            }
            let mut root = SemNode {
                operator_kind: String::from("AND"),
                cgg_kind: String::from("Meet"),
                label: String::from("dist_cross_expanded"),
                sym: CombinatorSymbol::K3Meet,
                stratum: Stratum::S1,
                offers: BTreeSet::new(),
                offer_tags: BTreeSet::new(),
                unmapped_yet: false,
                glyph: String::from("dist_cross_expanded"),
                fate,
                idiom_drift: severed_present,
                idiom_coord: None,
                is_fw1_monitor: false,
                is_eternal_claim: false,
                neutral_verb_ops: false,
                exact_rat: None,
                cmp_op: None,
                extra_meta: vec![
                    (String::from("transformation"), Value::from("dist_cross_expanded")),
                    (String::from("bilinear_count"), Value::number(expanded_nodes.len())),
                    (String::from("negated"), Value::Bool(neg0)),
                ],
                args: expanded_nodes,
                roles: Vec::new(),
            };
            root.join_stratum_from_children();
            let cu = CompiledUnit {
                alternatives: vec![AltParse {
                    node: root,
                    cost: min_cost,
                }],
                min_cost,
                parse_count: parse_count.max(1),
                parse_count_saturated,
                fate,
                projected_present,
                severed_present,
                has_open_locus,
                unmapped_glyphs: unmapped_set.into_iter().collect(),
                multi_fiber_open_loci: Vec::new(),
                blindness_obligations,
                errors,
            };
            clause_summaries.push(Value::object(&[
                ("kind", Value::from("DIST_CROSS")),
                ("fate", Value::from(cu.fate.as_str())),
                ("projected_present", Value::Bool(cu.projected_present)),
                ("has_open_locus", Value::Bool(cu.has_open_locus)),
            ]));
            return Ok(Ok(cu));
        }
    }

    // Frame 7b: Multi-clause precondition + conditional branches (`杯近桌边，推而向外则坠，推而向内则安`)
    if clauses.len() >= 3 && !clauses[0].contains('则') && !clauses[0].contains('即') {
        let mut branches = Vec::with_capacity(clauses.len() - 1);
        let mut all_imp = true;
        for cl in &clauses[1..] {
            let cu = match compile_plain_clause(cl, overlay, max_states, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            };
            if cu.alternatives[0].node.operator_kind != "IMPLIES" {
                all_imp = false;
            }
            branches.push(cu);
        }
        if all_imp {
            let pre = match compile_plain_clause(clauses[0], overlay, max_states, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            };
            let b_acc = fold_units_balanced(branches, "AND", "Meet", "与", CombinatorSymbol::K3Meet);
            let mut imp = combine_compiled_units(pre, b_acc, "IMPLIES", "Implies", "境则", CombinatorSymbol::K1App);
            for alt in &mut imp.alternatives {
                alt.node.extra_meta.push((String::from("frame"), Value::from("precondition_branches")));
                alt.node.extra_meta.push((String::from("connective"), Value::from("则")));
            }
            clause_summaries.push(Value::object(&[
                ("kind", Value::from("PRECOND_BRANCHES")),
                ("fate", Value::from(imp.fate.as_str())),
                ("projected_present", Value::Bool(imp.projected_present)),
                ("has_open_locus", Value::Bool(imp.has_open_locus)),
            ]));
            return Ok(Ok(imp));
        }
    }

    // Frame 8: General multi-clause coordination (`或`/`抑或`, `以及`, `AND`)
    let mut parsed: Vec<CompiledUnit> = Vec::new();
    let mut start_idx = 0usize;
    if clauses.len() >= 2
        && (clauses[0].starts_with('或') || clauses[0].starts_with("抑或"))
        && (clauses[1].starts_with('或') || clauses[1].starts_with("抑或"))
    {
        let first_clean = clauses[0]
            .strip_prefix("抑或")
            .or_else(|| clauses[0].strip_prefix('或'))
            .unwrap_or(clauses[0])
            .trim();
        let u0 = match compile_plain_clause(first_clean, overlay, max_states, ctx)? {
            Ok(u) => u,
            Err(ov) => return Ok(Err(ov)),
        };
        clause_summaries.push(Value::object(&[
            ("kind", Value::from("CLAUSE")),
            ("text", Value::from(first_clean)),
            ("fate", Value::from(u0.fate.as_str())),
            ("projected_present", Value::Bool(u0.projected_present)),
            ("has_open_locus", Value::Bool(u0.has_open_locus)),
        ]));
        parsed.push(u0);
        start_idx = 1;
    }

    for &cl in &clauses[start_idx..] {
        if (cl.starts_with("抑或") || cl.starts_with('或')) && !parsed.is_empty() {
            let (conn_or, rhs_s) = if let Some(r) = cl.strip_prefix("抑或") {
                ("抑或", r.trim())
            } else {
                ("或", cl.strip_prefix('或').unwrap_or(cl).trim())
            };
            let rhs = match compile_plain_clause(rhs_s, overlay, max_states, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            };
            clause_summaries.push(Value::object(&[
                ("kind", Value::from("CLAUSE")),
                ("text", Value::from(rhs_s)),
                ("fate", Value::from(rhs.fate.as_str())),
                ("projected_present", Value::Bool(rhs.projected_present)),
                ("has_open_locus", Value::Bool(rhs.has_open_locus)),
            ]));
            let prev = parsed.pop().unwrap_or_else(rhs_dummy);
            let mut or_u = combine_compiled_units(prev, rhs, "OR", "Seq", conn_or, CombinatorSymbol::K3Meet);
            for alt in &mut or_u.alternatives {
                alt.node.extra_meta.push((String::from("connective"), Value::from(conn_or)));
            }
            parsed.push(or_u);
            continue;
        }
        if let Some(rhs_s) = cl.strip_prefix("以及") {
            let rhs = match compile_plain_clause(rhs_s.trim(), overlay, max_states, ctx)? {
                Ok(u) => u,
                Err(ov) => return Ok(Err(ov)),
            };
            clause_summaries.push(Value::object(&[
                ("kind", Value::from("CLAUSE")),
                ("text", Value::from(rhs_s.trim())),
                ("fate", Value::from(rhs.fate.as_str())),
                ("projected_present", Value::Bool(rhs.projected_present)),
                ("has_open_locus", Value::Bool(rhs.has_open_locus)),
            ]));
            if let Some(prev) = parsed.pop() {
                let mut and_u = combine_compiled_units(prev, rhs, "AND", "Meet", "以及", CombinatorSymbol::K3Meet);
                for alt in &mut and_u.alternatives {
                    alt.node.extra_meta.push((String::from("connective"), Value::from("以及")));
                }
                parsed.push(and_u);
                continue;
            }
            parsed.push(rhs);
            continue;
        }
        let cu = match compile_plain_clause(cl, overlay, max_states, ctx)? {
            Ok(u) => u,
            Err(ov) => return Ok(Err(ov)),
        };
        clause_summaries.push(Value::object(&[
            ("kind", Value::from("CLAUSE")),
            ("text", Value::from(cl)),
            ("fate", Value::from(cu.fate.as_str())),
            ("projected_present", Value::Bool(cu.projected_present)),
            ("has_open_locus", Value::Bool(cu.has_open_locus)),
        ]));
        parsed.push(cu);
    }

    Ok(Ok(fold_units_balanced(
        parsed,
        "AND",
        "Meet",
        "与",
        CombinatorSymbol::K3Meet,
    )))
}

fn rhs_dummy() -> CompiledUnit {
    CompiledUnit {
        alternatives: vec![AltParse {
            node: make_carrier_node("空", Stratum::S1),
            cost: ExactRat::zero(),
        }],
        min_cost: ExactRat::zero(),
        parse_count: 1,
        parse_count_saturated: false,
        fate: CompositionFate::Intact,
        projected_present: false,
        severed_present: false,
        has_open_locus: false,
        unmapped_glyphs: Vec::new(),
        multi_fiber_open_loci: Vec::new(),
        blindness_obligations: Vec::new(),
        errors: Vec::new(),
    }
}

struct WenPreludeSpec {
    glyph: String,
    cat: LexCategory,
    stratum: Stratum,
    offer_tag: Option<String>,
    triggers_projected: bool,
    sense_tag: Option<String>,
}

fn parse_wen_prelude_sentence(sent: &str) -> Result<Option<(WenPreludeSpec, &str)>, Diagnostic> {
    let Some(rest) = sent.strip_prefix('[') else {
        return Ok(None);
    };
    let Some((header_raw, body_raw)) = rest.split_once(']') else {
        return Ok(None);
    };
    let body = body_raw.trim();
    if !(body.ends_with('也') || body.ends_with('矣')) {
        return Ok(None);
    }
    let Some((lhs_raw, _)) = body.split_once("者，").or_else(|| body.split_once("者,")) else {
        return Ok(None);
    };
    let head = lhs_raw.trim();
    if head.is_empty() || head.chars().count() > 6 {
        return Ok(None);
    }

    let mut parts = header_raw.trim().split_whitespace();
    let Some(first) = parts.next() else {
        return Ok(None);
    };
    let (stratum_tok, first_rest) = match first.split_once(':') {
        Some((s, r)) => (s, Some(r)),
        None => (first, None),
    };
    let stratum = match stratum_tok {
        "S1" => Stratum::S1,
        "S2" => Stratum::S2,
        "S3" => Stratum::S3,
        "U" => Stratum::U,
        _ => return Ok(None),
    };

    let mut cat = LexCategory::Carrier;
    let mut offer_tag: Option<String> = None;
    let mut triggers_projected = false;
    let mut sense_tag: Option<String> = None;

    if let Some(fr) = first_rest {
        if let Some((cat_s, tail)) = fr.split_once(':') {
            if !cat_s.is_empty() {
                cat = parse_overlay_category_strict(cat_s).ok_or_else(|| {
                    Diagnostic::err(
                        "E-CGG-SYNTAX",
                        format!("unknown Wen prelude category `{cat_s}`"),
                    )
                })?;
            }
            if tail.eq_ignore_ascii_case("projected") {
                triggers_projected = true;
            } else if !tail.is_empty() {
                offer_tag = Some(String::from(tail));
            }
        } else if !fr.is_empty() {
            cat = parse_overlay_category_strict(fr).ok_or_else(|| {
                Diagnostic::err(
                    "E-CGG-SYNTAX",
                    format!("unknown Wen prelude category `{fr}`"),
                )
            })?;
        }
    }

    for tok in parts {
        if let Some(v) = tok.strip_prefix("offer=") {
            if !v.is_empty() {
                offer_tag = Some(String::from(v));
            }
        } else if let Some(v) = tok.strip_prefix("sense=") {
            if !v.is_empty() {
                sense_tag = Some(String::from(v));
            }
        } else if tok.eq_ignore_ascii_case("projected") {
            triggers_projected = true;
        } else if let Some(parsed_cat) = parse_overlay_category_strict(tok) {
            cat = parsed_cat;
        } else {
            return Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("unknown Wen prelude header token `{tok}`"),
            ));
        }
    }

    Ok(Some((
        WenPreludeSpec {
            glyph: String::from(head),
            cat,
            stratum,
            offer_tag,
            triggers_projected,
            sense_tag,
        },
        body,
    )))
}

fn build_open_locus_prompts(
    unmapped_glyphs: &[String],
    multi_fiber_open_loci: &[MultiFiberOpenLocus],
) -> Vec<Value> {
    unmapped_glyphs
        .iter()
        .map(|g| {
            let mf = multi_fiber_open_loci.iter().find(|loc| loc.glyph == g.as_str());
            let mut fields = vec![
                ("glyph", Value::from(g.as_str())),
                (
                    "suggested_categories",
                    Value::Array(vec![
                        Value::from("CARRIER"),
                        Value::from("PRED"),
                        Value::from("VERB_ACTION"),
                        Value::from("DO_INTERVENE"),
                        Value::from("OBSERVE"),
                        Value::from("PROPERTY"),
                    ]),
                ),
                ("default_stratum", Value::from("S2")),
                (
                    "allowed_strata",
                    Value::Array(if mf.is_some() {
                        vec![Value::from("S1"), Value::from("S2"), Value::from("S3")]
                    } else {
                        vec![
                            Value::from("S1"),
                            Value::from("S2"),
                            Value::from("S3"),
                            Value::from("U"),
                        ]
                    }),
                ),
                ("wen_template", Value::from(format!("{g}者，……也"))),
            ];
            if let Some(loc) = mf {
                fields.push(("diagnostic_code", Value::from("OPEN-LOCUS-MULTI-FIBER")));
                fields.push(("needs_guidance", Value::Bool(true)));
                fields.push((
                    "candidate_splits",
                    Value::Array(loc.candidate_splits.iter().map(|&s| Value::from(s)).collect()),
                ));
            }
            Value::object(&fields)
        })
        .collect()
}

fn extract_disambiguation_pin(v: &Value) -> Option<&str> {
    match v.get("disambiguation_pin") {
        Some(Value::String(s)) => {
            let trimmed = s.trim();
            if trimmed.is_empty() {
                None
            } else {
                Some(trimmed)
            }
        }
        Some(Value::Object(m)) => m
            .get("ast_hash")
            .and_then(|x| x.as_str())
            .map(|s| s.trim())
            .filter(|s| !s.is_empty()),
        _ => None,
    }
}

fn split_outside_quotes<'a>(
    input: &'a str,
    is_delim: impl Fn(char) -> bool,
) -> Result<Vec<&'a str>, Diagnostic> {
    let mut out = Vec::new();
    let mut stack: Vec<char> = Vec::new();
    let mut start = 0usize;
    for (idx, ch) in input.char_indices() {
        match ch {
            '「' | '『' => {
                if stack.len() >= 4 {
                    return Err(Diagnostic::err(
                        "E-WALL4-QUOTE-DEPTH",
                        "Quote nesting exceeds Wall 4 stratification bound (depth > 4)",
                    ));
                }
                stack.push(ch);
            }
            '」' => {
                if stack.pop() != Some('「') {
                    return Err(Diagnostic::err(
                        "E-CGG-QUOTE-UNBALANCED",
                        "Unbalanced closing quote `」`",
                    ));
                }
            }
            '』' => {
                if stack.pop() != Some('『') {
                    return Err(Diagnostic::err(
                        "E-CGG-QUOTE-UNBALANCED",
                        "Unbalanced closing quote `』`",
                    ));
                }
            }
            _ if stack.is_empty() && is_delim(ch) => {
                let piece = input[start..idx].trim();
                if !piece.is_empty() {
                    out.push(piece);
                }
                start = idx + ch.len_utf8();
            }
            _ => {}
        }
    }
    if !stack.is_empty() {
        return Err(Diagnostic::err(
            "E-CGG-QUOTE-UNBALANCED",
            "Unterminated `「...」` or `『...』` quote span",
        ));
    }
    let tail = input[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    Ok(out)
}

/// Core `Op 15` Fiber-Chart execution with configurable per-span state budget (`MAX_STATES_PER_SPAN = 256` default).
pub fn execute_fiber_chart_with_budget(
    v: &Value,
    max_states_per_span: usize,
) -> Result<Value, Diagnostic> {
    let text = v
        .str("text")
        .or_else(|| v.str("source"))
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `text` or `source` field"))?;
    if text.len() > MAX_SURFACE_BYTES {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("input exceeds MAX_SURFACE_BYTES ({MAX_SURFACE_BYTES})"),
        ));
    }
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(Diagnostic::err("E-CGG-SYNTAX", "Empty Chinese surface input"));
    }

    let mut overlay = match OverlayLexicon::from_request(v) {
        Ok(ov) => ov,
        Err(d) if d.code.starts_with("E-FW2") => return Ok(fw2_rejected_json(d)),
        Err(d) => return Err(d),
    };
    let raw_sents = split_outside_quotes(trimmed, |c| {
        matches!(c, '。' | '；' | ';' | '！' | '!' | '？' | '?' | '\n')
    })?;
    if raw_sents.is_empty() {
        return Err(Diagnostic::err("E-CGG-SYNTAX", "No parseable clauses in input"));
    }
    if raw_sents.len() > MAX_SENTENCES {
        return Ok(budget_overflow_json(BudgetOverflow {
            span: (0, raw_sents.len().min(u16::MAX as usize) as u16),
            states_seen: raw_sents.len(),
            limit: MAX_SENTENCES,
        }));
    }

    let mut compiled_units: Vec<CompiledUnit> = Vec::with_capacity(raw_sents.len());
    let mut clause_summaries: Vec<Value> = Vec::with_capacity(raw_sents.len());

    for sent in raw_sents {
        let effective_sent = if let Some((spec, body)) = parse_wen_prelude_sentence(sent)? {
            if let Err(d) = overlay.register_wen_prelude_entry(
                &spec.glyph,
                spec.cat,
                spec.stratum,
                spec.offer_tag,
                spec.triggers_projected,
                spec.sense_tag,
            ) {
                if d.code.starts_with("E-FW2") {
                    return Ok(fw2_rejected_json(d));
                }
                return Err(d);
            }
            body
        } else {
            sent
        };
        let clauses = split_outside_quotes(effective_sent, |c| matches!(c, '，' | ',' | '、'))?;
        if clauses.is_empty() {
            continue;
        }
        if clauses.len() > MAX_CLAUSE_TOKENS {
            return Ok(budget_overflow_json(BudgetOverflow {
                span: (0, clauses.len().min(u16::MAX as usize) as u16),
                states_seen: clauses.len(),
                limit: MAX_CLAUSE_TOKENS,
            }));
        }
        let cu = match compile_sentence_clauses(
            &clauses,
            &mut overlay,
            max_states_per_span,
            &mut clause_summaries,
            ClauseFiberContext::default(),
        ) {
            Ok(Ok(u)) => u,
            Ok(Err(ov)) => return Ok(budget_overflow_json(ov)),
            Err(d) if d.code.starts_with("E-FW2") => return Ok(fw2_rejected_json(d)),
            Err(d) => return Err(d),
        };
        compiled_units.push(cu);
    }
    if compiled_units.is_empty() {
        return Err(Diagnostic::err("E-CGG-SYNTAX", "No parseable clauses in input"));
    }

    let acc = fold_units_balanced(
        compiled_units,
        "AND",
        "Meet",
        "与",
        CombinatorSymbol::K3Meet,
    );

    // Honest disambiguation pin: promote matching alternative to primary `ast`
    // while keeping `parse_count`, `ambiguous_multi_parse`, and `alternatives` intact.
    let alt_hashes: Vec<String> = acc
        .alternatives
        .iter()
        .map(|alt| format!("{:016x}", alt.node.structural_hash()))
        .collect();
    let mut primary_idx: usize = 0;
    let mut pinned_ast_hash: Option<String> = None;
    let mut pin_not_found_diag: Option<Diagnostic> = None;
    if let Some(req_pin) = extract_disambiguation_pin(v) {
        if let Some(found_idx) = alt_hashes
            .iter()
            .position(|h| h.eq_ignore_ascii_case(req_pin))
        {
            primary_idx = found_idx;
            pinned_ast_hash = Some(alt_hashes[found_idx].clone());
        } else {
            pin_not_found_diag = Some(Diagnostic::err(
                "E-PIN-NOT-FOUND",
                format!(
                    "Requested disambiguation_pin ast_hash `{req_pin}` not found among alternatives"
                ),
            ));
        }
    }

    // Run polarity-aware FW1 / FW2 / [U] check on the primary AST
    let top_ast = &acc.alternatives[primary_idx].node;
    let (mut fw_errors, meta_denial) = check_sem_node_firewalls(top_ast);
    for e in acc.errors {
        if !fw_errors.iter().any(|x| x.code == e.code && x.message == e.message) {
            fw_errors.push(e);
        }
    }

    let root_stratum = top_ast.stratum;
    let offers_arr: Vec<Value> = if !top_ast.offer_tags.is_empty() {
        top_ast
            .offer_tags
            .iter()
            .map(|t| Value::from(t.as_str()))
            .collect()
    } else {
        top_ast
            .offers
            .iter()
            .map(|&o| Value::u64_num(u64::from(o)))
            .collect()
    };
    let taint_obj = Value::object(&[
        ("stratum", Value::from(root_stratum.as_str())),
        ("offers", Value::Array(offers_arr)),
        ("eff_vars", Value::Array(Vec::new())),
    ]);

    let has_read_import = fw_errors.iter().any(|d| d.code == "E-READ-IMPORT")
        || root_stratum == Stratum::U;
    let has_fw_reject = !fw_errors.is_empty() || root_stratum == Stratum::U;

    // Witness check for Guard 1 `界盲`
    let witness_res = check_unfolding_collision_witness(v, &acc.blindness_obligations)?;

    let has_multi_fiber_open = !acc.multi_fiber_open_loci.is_empty();
    let effective_parse_count = if has_multi_fiber_open {
        acc.parse_count.max(3)
    } else {
        acc.parse_count
    };
    let ambiguous = effective_parse_count >= 2
        || acc.alternatives.len() >= 2
        || acc.parse_count_saturated
        || has_multi_fiber_open;
    let (ok, status, kernel_admissible) = if has_read_import {
        (false, STATUS_REJECTED_READING_U, false)
    } else if has_fw_reject {
        (false, STATUS_REJECTED_FW2, false)
    } else if acc.has_open_locus {
        (true, STATUS_UNMAPPED, false)
    } else if ambiguous {
        (true, STATUS_AMBIGUOUS_MULTI_PARSE, true)
    } else {
        (true, STATUS_KERNEL_ADMISSIBLE, true)
    };

    let mut all_errors = fw_errors;
    if root_stratum == Stratum::U && !all_errors.iter().any(|d| d.code == "E-READ-IMPORT") {
        all_errors.push(Diagnostic::err(
            "E-READ-IMPORT",
            "Reading [U] cannot enter logical kernel (E-READ-IMPORT)",
        ));
    }
    if let Some(pin_diag) = pin_not_found_diag {
        all_errors.push(pin_diag);
    }

    let error_vals: Vec<Value> = all_errors.iter().map(|d| d.to_json()).collect();
    let error_codes: Vec<Value> = {
        let mut codes = BTreeSet::new();
        for d in &all_errors {
            codes.insert(d.code);
        }
        codes.into_iter().map(Value::from).collect()
    };
    let mut diag_vals: Vec<Value> = error_vals.clone();
    for loc in &acc.multi_fiber_open_loci {
        let splits_joined = loc.candidate_splits.join(" | ");
        diag_vals.push(Value::object(&[
            ("code", Value::from("OPEN-LOCUS-MULTI-FIBER")),
            ("severity", Value::from("open_locus")),
            ("glyph", Value::from(loc.glyph)),
            (
                "candidate_splits",
                Value::Array(loc.candidate_splits.iter().map(|&s| Value::from(s)).collect()),
            ),
            (
                "message",
                Value::from(format!(
                    "Open-locus multi-fiber ambiguity for bare `{}` (NeedsGuidance: {})",
                    loc.glyph, splits_joined
                )),
            ),
        ]));
    }

    let unmapped_vals: Vec<Value> = acc
        .unmapped_glyphs
        .iter()
        .map(|s| Value::from(s.as_str()))
        .collect();
    let open_locus_prompt_vals: Vec<Value> =
        build_open_locus_prompts(&acc.unmapped_glyphs, &acc.multi_fiber_open_loci);
    let obligation_vals: Vec<Value> = acc
        .blindness_obligations
        .iter()
        .map(|ob| {
            Value::object(&[
                ("operator", Value::from(ob.operator.as_str())),
                ("target", Value::from(ob.target.as_str())),
                ("witness_required", Value::from(ob.witness_required)),
            ])
        })
        .collect();

    let mut alts_json = Vec::with_capacity(acc.alternatives.len());
    for (idx, alt) in acc.alternatives.iter().enumerate() {
        alts_json.push(Value::object(&[
            ("rank", Value::number(idx + 1)),
            ("cost", alt.cost.to_json_value()),
            ("ast_hash", Value::from(alt_hashes[idx].as_str())),
            ("fate", Value::from(alt.node.fate.as_str())),
            ("ast", alt.node.to_cgg_wire_json()),
        ]));
    }

    let binding_keys_vals: Vec<Value> = overlay
        .binding_keys
        .iter()
        .map(|k| Value::from(k.as_str()))
        .collect();
    let defined_verbs_vals: Vec<Value> = overlay
        .defined_verbs
        .iter()
        .map(|vb| Value::from(vb.as_str()))
        .collect();

    let pinned_ast_hash_val = match pinned_ast_hash {
        Some(ref h) => Value::from(h.as_str()),
        None => Value::Null,
    };

    let mut out = Value::object(&[
        ("schema_version", Value::from(WIRE_SCHEMA_VERSION)),
        ("ok", Value::Bool(ok)),
        ("op", Value::number(15)),
        ("status", Value::from(status)),
        ("kernel_verified", Value::Bool(false)),
        ("kernel_admissible", Value::Bool(kernel_admissible)),
        ("fate", Value::from(acc.fate.as_str())),
        ("projected_triggered", Value::Bool(acc.projected_present)),
        ("severed_present", Value::Bool(acc.severed_present)),
        ("quotient_blindness_witnessed", Value::Bool(witness_res.witnessed)),
        ("parse_count", Value::u64_num(u64::from(effective_parse_count))),
        ("parse_count_saturated", Value::Bool(acc.parse_count_saturated)),
        ("ambiguous_multi_parse", Value::Bool(ambiguous)),
        ("pinned_ast_hash", pinned_ast_hash_val),
        ("has_open_locus", Value::Bool(acc.has_open_locus)),
        (
            "epistemic_status",
            Value::from(if acc.has_open_locus { "依然未知" } else { "mapped" }),
        ),
        ("unmapped_glyphs", Value::Array(unmapped_vals)),
        ("open_locus_prompts", Value::Array(open_locus_prompt_vals)),
        ("blindness_obligations", Value::Array(obligation_vals)),
        ("stratum", Value::from(root_stratum.as_str())),
        ("taint", taint_obj),
        ("fw2_meta_denial", Value::Bool(meta_denial)),
        ("diagnostics", Value::Array(diag_vals)),
        ("errors", Value::Array(error_vals)),
        ("error_codes", Value::Array(error_codes)),
        ("overall_certification", Value::from(OVERALL_CERTIFICATION)),
        (
            "lexicon_overlay_applied",
            Value::object(&[
                ("binding_keys", Value::Array(binding_keys_vals)),
                ("defined_verbs", Value::Array(defined_verbs_vals)),
            ]),
        ),
        ("clauses", Value::Array(clause_summaries)),
        ("ast", top_ast.to_cgg_wire_json()),
        ("alternatives", Value::Array(alts_json)),
    ]);

    if !acc.multi_fiber_open_loci.is_empty() {
        let items: Vec<Value> = acc
            .multi_fiber_open_loci
            .iter()
            .map(|loc| {
                Value::object(&[
                    ("glyph", Value::from(loc.glyph)),
                    ("diagnostic_code", Value::from("OPEN-LOCUS-MULTI-FIBER")),
                    (
                        "candidate_splits",
                        Value::Array(loc.candidate_splits.iter().map(|&s| Value::from(s)).collect()),
                    ),
                ])
            })
            .collect();
        out.insert(
            "needs_guidance",
            Value::object(&[
                ("kind", Value::from("NeedsGuidance")),
                ("code", Value::from("OPEN-LOCUS-MULTI-FIBER")),
                ("items", Value::Array(items)),
            ]),
        );
    }

    if let Some((s1, s2)) = witness_res.colliding_pair {
        out.insert(
            "collision_witness_pair",
            Value::Array(vec![Value::from(s1), Value::from(s2)]),
        );
    }

    Ok(out)
}

/// Public `Op 15` JSON ABI entry point (`MAX_STATES_PER_SPAN = 256`).
pub fn execute_fiber_chart_op(v: &Value) -> Result<Value, Diagnostic> {
    let custom_budget = v
        .get("max_states_per_span")
        .and_then(|x| x.as_u64())
        .map(|n| (n as usize).clamp(1, MAX_STATES_PER_SPAN))
        .unwrap_or(MAX_STATES_PER_SPAN);
    execute_fiber_chart_with_budget(v, custom_budget)
}

fn fw2_rejected_json(diag: Diagnostic) -> Value {
    let err_json = diag.to_json();
    Value::object(&[
        ("schema_version", Value::from(WIRE_SCHEMA_VERSION)),
        ("ok", Value::Bool(false)),
        ("op", Value::number(15)),
        ("status", Value::from(STATUS_REJECTED_FW2)),
        ("kernel_verified", Value::Bool(false)),
        ("kernel_admissible", Value::Bool(false)),
        ("error", err_json.clone()),
        ("errors", Value::Array(vec![err_json])),
        ("error_codes", Value::Array(vec![Value::from(diag.code)])),
        ("overall_certification", Value::from(OVERALL_CERTIFICATION)),
    ])
}

fn budget_overflow_json(ov: BudgetOverflow) -> Value {
    Value::object(&[
        ("ok", Value::Bool(false)),
        ("op", Value::number(15)),
        ("schema_version", Value::from(WIRE_SCHEMA_VERSION)),
        ("status", Value::from(STATUS_UNDECIDED_BUDGET_OVERFLOW)),
        ("kernel_verified", Value::Bool(false)),
        ("kernel_admissible", Value::Bool(false)),
        ("parse_count_saturated", Value::Bool(false)),
        (
            "budget_overflow",
            Value::object(&[
                (
                    "span",
                    Value::Array(vec![
                        Value::number(ov.span.0 as usize),
                        Value::number(ov.span.1 as usize),
                    ]),
                ),
                ("states_seen", Value::number(ov.states_seen)),
                ("limit", Value::number(ov.limit)),
            ]),
        ),
        ("overall_certification", Value::from(OVERALL_CERTIFICATION)),
    ])
}
