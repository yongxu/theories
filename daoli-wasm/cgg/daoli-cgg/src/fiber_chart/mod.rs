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

use chart::{parse_clause_sppf, BlindnessObligation, BudgetOverflow, MAX_STATES_PER_SPAN};
use lex::{tokenize_clause_lattice, CompositionFate, ExactRat, OverlayLexicon};
use lower_sem_expr::{
    check_sem_node_firewalls, make_binary_node, make_carrier_node, materialize_top2, SemNode,
};
use lower_unfolding::check_unfolding_collision_witness;

pub const STATUS_KERNEL_ADMISSIBLE: &str = "KERNEL_ADMISSIBLE";
pub const STATUS_AMBIGUOUS_MULTI_PARSE: &str = "AMBIGUOUS_MULTI_PARSE";
pub const STATUS_UNDECIDED_BUDGET_OVERFLOW: &str = "UNDECIDED_BUDGET_OVERFLOW";

#[derive(Clone, Debug)]
enum ClauseUnit {
    DefEq { head: String, body: String },
    IfThen { ante: String, cons: String },
    OrElse { cond: String, alt: String },
    Plain(String),
}

fn split_sentences_and_clauses(input: &str) -> Vec<ClauseUnit> {
    let mut units = Vec::new();
    for raw_sent in input.split(|c| matches!(c, '。' | '；' | ';' | '！' | '!' | '？' | '?' | '\n')) {
        let sent = raw_sent.trim();
        if sent.is_empty() {
            continue;
        }
        // Check `X者，Y也` (DEF_EQ)
        if let Some((lhs_raw, rhs_raw)) = split_def_eq_sentence(sent) {
            units.push(ClauseUnit::DefEq {
                head: String::from(lhs_raw),
                body: String::from(rhs_raw),
            });
            continue;
        }
        // Check `若 A，则 B` / `A，则 B` (if-then at sentence level, NOT negated `非若...`)
        if !sent.starts_with("非若") {
            if let Some((ante, cons)) = split_if_then_sentence(sent) {
                units.push(ClauseUnit::IfThen {
                    ante: String::from(ante),
                    cons: String::from(cons),
                });
                continue;
            }
            if let Some((cond, alt)) = split_or_else_sentence(sent) {
                units.push(ClauseUnit::OrElse {
                    cond: String::from(cond),
                    alt: String::from(alt),
                });
                continue;
            }
        }
        // Otherwise split on clause commas (`，`, `,`, `、`)
        for sub in sent.split(|c| matches!(c, '，' | ',' | '、')) {
            let s = sub.trim();
            if !s.is_empty() {
                units.push(ClauseUnit::Plain(String::from(s)));
            }
        }
    }
    units
}

fn split_def_eq_sentence(sent: &str) -> Option<(&str, &str)> {
    let (lhs, rhs) = sent
        .split_once("者，")
        .or_else(|| sent.split_once("者,"))?;
    let lhs = lhs.trim();
    let rhs_trimmed = rhs.trim();
    let rhs_body = rhs_trimmed.strip_suffix('也').unwrap_or(rhs_trimmed).trim();
    if !lhs.is_empty() && !rhs_body.is_empty() && lhs.chars().count() <= 6 {
        Some((lhs, rhs_body))
    } else {
        None
    }
}

fn split_if_then_sentence(sent: &str) -> Option<(&str, &str)> {
    let (lhs, rhs) = sent
        .split_once("，则")
        .or_else(|| sent.split_once(",则"))?;
    let lhs_clean = lhs.trim().strip_prefix('若').unwrap_or(lhs.trim()).trim();
    let rhs_clean = rhs.trim();
    if !lhs_clean.is_empty()
        && !rhs_clean.is_empty()
        && !lhs_clean.contains('，')
        && !lhs_clean.contains(',')
        && !rhs_clean.contains('，')
        && !rhs_clean.contains(',')
    {
        Some((lhs_clean, rhs_clean))
    } else {
        None
    }
}

fn split_or_else_sentence(sent: &str) -> Option<(&str, &str)> {
    let (lhs, rhs) = sent
        .split_once("，否则")
        .or_else(|| sent.split_once(",否则"))?;
    let lhs_clean = lhs.trim();
    let rhs_clean = rhs.trim();
    if !lhs_clean.is_empty()
        && !rhs_clean.is_empty()
        && !lhs_clean.contains('，')
        && !lhs_clean.contains(',')
        && !rhs_clean.contains('，')
        && !rhs_clean.contains(',')
    {
        Some((lhs_clean, rhs_clean))
    } else {
        None
    }
}

struct CompiledUnit {
    alternatives: Vec<SemNode>,
    min_cost: ExactRat,
    parse_count: u32,
    fate: CompositionFate,
    projected_present: bool,
    severed_present: bool,
    has_open_locus: bool,
    unmapped_glyphs: Vec<String>,
    blindness_obligations: Vec<BlindnessObligation>,
    errors: Vec<Diagnostic>,
}

fn push_unique_str(dst: &mut Vec<String>, s: &str) {
    if !s.is_empty() && !dst.iter().any(|x| x == s) {
        dst.push(String::from(s));
    }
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
) -> Result<Result<CompiledUnit, BudgetOverflow>, Diagnostic> {
    let lattice = tokenize_clause_lattice(clause, overlay)?;
    let (chart, roots) = match parse_clause_sppf(&lattice, max_states) {
        Ok(res) => res,
        Err(ov) => return Ok(Err(ov)),
    };

    let Some(&root_cid) = roots.first() else {
        if !lattice.bare_dang_errors.is_empty() {
            let mut unit_node = make_carrier_node(clause, Stratum::S3);
            unit_node.fate = CompositionFate::Intact;
            return Ok(Ok(CompiledUnit {
                alternatives: vec![unit_node],
                min_cost: ExactRat::one(),
                parse_count: 1,
                fate: CompositionFate::Intact,
                projected_present: false,
                severed_present: false,
                has_open_locus: false,
                unmapped_glyphs: Vec::new(),
                blindness_obligations: Vec::new(),
                errors: lattice.bare_dang_errors,
            }));
        }
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            format!("no SPPF parse covers clause `{clause}`"),
        ));
    };

    let root_cell = &chart.cells[root_cid as usize];
    let alternatives = materialize_top2(&chart, root_cid);
    let mut errors = lattice.bare_dang_errors;
    if root_cell.taint.has_u_mix_error {
        errors.push(Diagnostic::err(
            "E-READ-IMPORT",
            "Reading [U] mixed with non-[U] stratum (E-READ-IMPORT)",
        ));
    }

    Ok(Ok(CompiledUnit {
        alternatives,
        min_cost: root_cell.min_cost,
        parse_count: root_cell.parse_count,
        fate: root_cell.fate,
        projected_present: root_cell.projected_present,
        severed_present: root_cell.severed_present,
        has_open_locus: root_cell.has_open_locus,
        unmapped_glyphs: root_cell.unmapped_glyphs.clone(),
        blindness_obligations: root_cell.blindness_obligations.clone(),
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
    let mut out_alts = vec![make_binary_node(op_kind, cgg_kind, label, sym, a0.clone(), b0.clone())];
    if let Some(a1) = a.alternatives.pop() {
        out_alts.push(make_binary_node(op_kind, cgg_kind, label, sym, a1, b0));
    } else if let Some(b1) = b.alternatives.pop() {
        out_alts.push(make_binary_node(op_kind, cgg_kind, label, sym, a0, b1));
    }

    let parse_count = a.parse_count.saturating_mul(b.parse_count).max(1);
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
        parse_count,
        fate,
        projected_present,
        severed_present,
        has_open_locus,
        unmapped_glyphs: unmapped,
        blindness_obligations: obs,
        errors,
    }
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

    let mut overlay = OverlayLexicon::from_request(v)?;
    let units = split_sentences_and_clauses(trimmed);
    if units.is_empty() {
        return Err(Diagnostic::err("E-CGG-SYNTAX", "No parseable clauses in input"));
    }

    let mut compiled_units: Vec<CompiledUnit> = Vec::with_capacity(units.len());
    let mut clause_summaries: Vec<Value> = Vec::with_capacity(units.len());

    for unit in units {
        match unit {
            ClauseUnit::DefEq { head, body } => {
                let compiled_body = match compile_plain_clause(&body, &overlay, max_states_per_span)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(budget_overflow_json(ov)),
                };
                // Guard 5: `X者，Y也` registers `X` for subsequent clauses AND binds `X` as the
                // defined head without flagging `X` as `UNMAPPED_YET`.
                let head_stratum = if head == "生" { Stratum::S3 } else { Stratum::S1 };
                let head_node = make_carrier_node(&head, head_stratum);
                let head_unit = CompiledUnit {
                    alternatives: vec![head_node],
                    min_cost: ExactRat::zero(),
                    parse_count: 1,
                    fate: CompositionFate::Intact,
                    projected_present: false,
                    severed_present: false,
                    has_open_locus: false,
                    unmapped_glyphs: Vec::new(),
                    blindness_obligations: Vec::new(),
                    errors: Vec::new(),
                };
                let def_unit = combine_compiled_units(
                    head_unit,
                    compiled_body,
                    "DEF_EQ",
                    "WitnessTag",
                    "者也",
                    CombinatorSymbol::K4ContextEq,
                );
                overlay.register_defined_verb(&head);
                clause_summaries.push(Value::object(&[
                    ("kind", Value::from("DEF_EQ")),
                    ("head", Value::from(head.as_str())),
                    ("fate", Value::from(def_unit.fate.as_str())),
                    ("projected_present", Value::Bool(def_unit.projected_present)),
                    ("has_open_locus", Value::Bool(def_unit.has_open_locus)),
                ]));
                compiled_units.push(def_unit);
            }
            ClauseUnit::IfThen { ante, cons } => {
                let a = match compile_plain_clause(&ante, &overlay, max_states_per_span)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(budget_overflow_json(ov)),
                };
                let b = match compile_plain_clause(&cons, &overlay, max_states_per_span)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(budget_overflow_json(ov)),
                };
                let imp = combine_compiled_units(
                    a,
                    b,
                    "IMPLIES",
                    "Implies",
                    "则",
                    CombinatorSymbol::K1App,
                );
                clause_summaries.push(Value::object(&[
                    ("kind", Value::from("IMPLIES")),
                    ("fate", Value::from(imp.fate.as_str())),
                    ("projected_present", Value::Bool(imp.projected_present)),
                    ("has_open_locus", Value::Bool(imp.has_open_locus)),
                ]));
                compiled_units.push(imp);
            }
            ClauseUnit::OrElse { cond, alt } => {
                let a = match compile_plain_clause(&cond, &overlay, max_states_per_span)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(budget_overflow_json(ov)),
                };
                let b = match compile_plain_clause(&alt, &overlay, max_states_per_span)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(budget_overflow_json(ov)),
                };
                let or_unit = combine_compiled_units(
                    a,
                    b,
                    "OR",
                    "Seq",
                    "否则",
                    CombinatorSymbol::K3Meet,
                );
                clause_summaries.push(Value::object(&[
                    ("kind", Value::from("OR_ELSE")),
                    ("fate", Value::from(or_unit.fate.as_str())),
                    ("projected_present", Value::Bool(or_unit.projected_present)),
                    ("has_open_locus", Value::Bool(or_unit.has_open_locus)),
                ]));
                compiled_units.push(or_unit);
            }
            ClauseUnit::Plain(cl) => {
                let cu = match compile_plain_clause(&cl, &overlay, max_states_per_span)? {
                    Ok(u) => u,
                    Err(ov) => return Ok(budget_overflow_json(ov)),
                };
                clause_summaries.push(Value::object(&[
                    ("kind", Value::from("CLAUSE")),
                    ("text", Value::from(cl.as_str())),
                    ("fate", Value::from(cu.fate.as_str())),
                    ("projected_present", Value::Bool(cu.projected_present)),
                    ("has_open_locus", Value::Bool(cu.has_open_locus)),
                ]));
                compiled_units.push(cu);
            }
        }
    }

    let mut acc = compiled_units.remove(0);
    for nxt in compiled_units {
        acc = combine_compiled_units(
            acc,
            nxt,
            "AND",
            "Meet",
            "与",
            CombinatorSymbol::K3Meet,
        );
    }

    // Run polarity-aware FW1 / FW2 / [U] check on the primary AST
    let top_ast = &acc.alternatives[0];
    let (mut fw_errors, meta_denial) = check_sem_node_firewalls(top_ast);
    for e in acc.errors {
        if !fw_errors.iter().any(|x| x.code == e.code && x.message == e.message) {
            fw_errors.push(e);
        }
    }

    let root_stratum = top_ast.stratum;
    let offers_arr: Vec<Value> = top_ast
        .offers
        .iter()
        .map(|&o| Value::u64_num(u64::from(o)))
        .collect();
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

    let ambiguous = acc.parse_count >= 2 && acc.alternatives.len() >= 2;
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

    let error_vals: Vec<Value> = all_errors.iter().map(|d| d.to_json()).collect();
    let error_codes: Vec<Value> = {
        let mut codes = BTreeSet::new();
        for d in &all_errors {
            codes.insert(d.code);
        }
        codes.into_iter().map(Value::from).collect()
    };

    let unmapped_vals: Vec<Value> = acc
        .unmapped_glyphs
        .iter()
        .map(|s| Value::from(s.as_str()))
        .collect();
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
    for (idx, node) in acc.alternatives.iter().enumerate() {
        let cost_val = if idx == 0 {
            acc.min_cost.to_json_value()
        } else {
            acc.min_cost
                .checked_add(ExactRat::one())
                .unwrap_or(acc.min_cost)
                .to_json_value()
        };
        alts_json.push(Value::object(&[
            ("rank", Value::number(idx + 1)),
            ("cost", cost_val),
            ("ast_hash", Value::from(format!("{:016x}", node.structural_hash()))),
            ("fate", Value::from(node.fate.as_str())),
            ("ast", node.to_cgg_wire_json()),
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
        ("parse_count", Value::u64_num(u64::from(acc.parse_count))),
        ("ambiguous_multi_parse", Value::Bool(ambiguous)),
        ("has_open_locus", Value::Bool(acc.has_open_locus)),
        (
            "epistemic_status",
            Value::from(if acc.has_open_locus { "依然未知" } else { "mapped" }),
        ),
        ("unmapped_glyphs", Value::Array(unmapped_vals)),
        ("blindness_obligations", Value::Array(obligation_vals)),
        ("stratum", Value::from(root_stratum.as_str())),
        ("taint", taint_obj),
        ("fw2_meta_denial", Value::Bool(meta_denial)),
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

fn budget_overflow_json(ov: BudgetOverflow) -> Value {
    Value::object(&[
        ("ok", Value::Bool(true)),
        ("op", Value::number(15)),
        ("schema_version", Value::from(WIRE_SCHEMA_VERSION)),
        ("status", Value::from(STATUS_UNDECIDED_BUDGET_OVERFLOW)),
        ("kernel_verified", Value::Bool(false)),
        ("kernel_admissible", Value::Bool(false)),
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
