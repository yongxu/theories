//! `cgg-wall3-v1` wire verifier (`Op 12`): Python `SemExpr` wire -> `daoli-cgg` -> `daoli-kernel`.
//!
//! Reads the JSON produced by `daoli/semantic_compiler/bridge_cgg.py::expr_to_cgg_wire`
//! (extra metadata such as `lean4`, `verb_schema`, `node`, `role_order` is tolerated), then:
//!
//! 1. validates the tree (`schema_version`, `ConstId 1..=23`, strata `S1/S2/S3/U`);
//! 2. re-runs Firewall 2 independently, mirroring `bridge_cgg.py::check_cgg_fw2`
//!    (anchor pre-pass, then the polarity walk of `algebra.py::polarity_check_fw2`),
//!    so the Python and Rust verdicts can be compared one to one;
//! 3. keeps every `UNMAPPED_YET` (`依然未知`) node as an open unknown (Rule 2): such a
//!    tree is never certified and never erased (`UNDECIDED_UNMAPPED_YET`);
//! 4. rejects an isolated reading `[U]` root (it cannot enter the logical kernel);
//! 5. otherwise lowers the wire tree onto `CGGExpr` heads whose `combinator_symbol()`
//!    is the wire node's `ConstId`, lowers that through `lower_ucic::expr_to_ucic_term`
//!    (the `ConstId 1..=23` prelude combinators of `lower_ucic::cgg_prelude_decls`),
//!    encodes a `"DCERT\x01"` bundle and verifies it independently with
//!    `daoli_kernel::verify_dcert_against_goal_bundle`.
//!
//! A kernel verification is a check of the lowered term only; it never certifies the
//! world the sentence talks about (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
//!
//! `Op 13` (`execute_verb_schema_wire_op`) reads the `VerbSchema` spec produced by
//! `bridge_cgg.py::verb_schema_to_cgg_spec` (raw, or wrapped as `{"spec": {...}}`) and
//! answers in the same order: syntax (11 `GraphOp`s, `Precondition`s, exact `"p/q"`
//! rationals) -> Firewall 2 (`S3`/`U` with `lean_anchors`) -> Rule 2 (`依然未知` or empty
//! slots stay open) -> `[U]` isolation -> the schema's obligation/effect signature
//! lowered onto `CGGExpr`, checked by `checker::check`, and verified in `daoli-kernel`.
//! The kernel checks the signature's shape and stratum, not the verb's names or values.
//!
//! `no_std` is inherited from the crate root (`lib.rs`); zero floats, zero `unsafe`.

#![forbid(unsafe_code)]

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{
    encode_dcert, export_env_to_lean4, verify_dcert_against_goal_bundle, CertBundle, DeclInput,
    KernelBudget, Level, RoleSlot as KRole, Stratum as KStratum, TaintEffect, Term, Totality,
};

use crate::checker;
use crate::ir::{
    AttitudeMode, CGGExpr, CombinatorSymbol, Diagnostic, RoleSlot, Stratum, Taint, TimeAtom,
    ALL_COMBINATOR_SYMBOLS,
};
use crate::json::Value;
use crate::lower_ucic::{cgg_prelude_decls, expr_to_ucic_term, CONST_COMPILED_WITNESS};

pub const WIRE_SCHEMA_VERSION: &str = "cgg-wall3-v1";
pub const OVERALL_CERTIFICATION: &str = "NEVER_CERTIFIED_BY_FINITE_LOGS";
pub const ROLE_RETRACTION: &str = "23->11->8";
pub const WIRE_WITNESS_NAME: &str = "cgg_wire_witness";

pub const STATUS_SHAPE_AND_TAINT_CHECKED: &str = "SHAPE_AND_TAINT_CHECKED";
pub const PROVED_TYPE_WITNESS: &str = "∀ P : Prop, P → P";
pub const STATUS_UNMAPPED: &str = "UNDECIDED_UNMAPPED_YET";
pub const STATUS_REJECTED_FW2: &str = "REJECTED_FW2";
pub const STATUS_REJECTED_READING_U: &str = "REJECTED_READING_U";
pub const STATUS_KERNEL_REJECTED: &str = "KERNEL_REJECTED";

/// Nesting bound on wire nodes (each node uses at most 3 JSON levels, below `MAX_JSON_DEPTH`).
const MAX_WIRE_DEPTH: usize = 96;

// ---------------------------------------------------------------------------
// Parsed wire tree
// ---------------------------------------------------------------------------

struct WireNode<'a> {
    raw: &'a Value,
    op_kind: String,
    cgg_kind: String,
    label: String,
    sym: CombinatorSymbol,
    stratum: Stratum,
    offers: Vec<String>,
    anchors: Vec<String>,
    unmapped: bool,
    glyph: String,
    horizon: u32,
    offer_id: Option<String>,
    args: Vec<WireNode<'a>>,
    roles: Vec<(String, WireNode<'a>)>,
}

fn syntax(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::err("E-CGG-SYNTAX", msg)
}

/// `schema_version` must be exactly `cgg-wall3-v1` (shared by `Op 12` and `Op 13`).
fn check_schema_version(v: &Value) -> Result<(), Diagnostic> {
    match v.get("schema_version") {
        Some(Value::String(s)) if s == WIRE_SCHEMA_VERSION => Ok(()),
        Some(Value::String(s)) => Err(syntax(format!(
            "unsupported schema_version `{s}` (expected `{WIRE_SCHEMA_VERSION}`)"
        ))),
        Some(_) => Err(syntax("`schema_version` must be a string")),
        None => Err(syntax(format!(
            "missing `schema_version` (expected `{WIRE_SCHEMA_VERSION}`)"
        ))),
    }
}

fn parse_stratum(s: &str) -> Option<Stratum> {
    match s {
        "S1" => Some(Stratum::S1),
        "S2" => Some(Stratum::S2),
        "S3" => Some(Stratum::S3),
        "U" => Some(Stratum::U),
        _ => None,
    }
}

/// Mirror of `bridge_cgg.py::_OPERATOR_TO_COMBINATOR` (used only when a node omits
/// both `const_id` and `combinator_symbol`, e.g. a raw `SemExpr.to_dict()` tree).
fn op_kind_to_symbol(kind: &str) -> Option<CombinatorSymbol> {
    Some(match kind {
        "CARRIER" | "UNMAPPED_YET" => CombinatorSymbol::CoreRoot,
        "PRED" | "REL" | "VERB_ACTION" | "DO_INTERVENE" | "PERSPECTIVE" | "UNFOLD" | "NOT"
        | "IMPLIES" | "IFF" | "COMPARE" => CombinatorSymbol::K1App,
        "OBSERVE" | "DEF_EQ" => CombinatorSymbol::K4ContextEq,
        "REIFY" => CombinatorSymbol::K1Lam,
        "RESTRICT" => CombinatorSymbol::K2Restrict,
        "PRODUCT" => CombinatorSymbol::K3Prod,
        "MEET" | "AND" | "OR" => CombinatorSymbol::K3Meet,
        "QUOTIENT" => CombinatorSymbol::K4ExactSummary,
        "FIXPOINT" => CombinatorSymbol::K5Gfp,
        "QUANT" => CombinatorSymbol::K1Pi,
        "FW1_WINDOW" => CombinatorSymbol::K6aMonitorFW1,
        "FW2_OFFER" => CombinatorSymbol::K6bOfferFW2,
        "META_QUOTE" => CombinatorSymbol::K6cQuoteWall4,
        _ => return None,
    })
}

fn symbol_by_name(name: &str) -> Option<CombinatorSymbol> {
    ALL_COMBINATOR_SYMBOLS
        .iter()
        .copied()
        .find(|s| s.symbol_name() == name || s.kernel_decl_name() == name)
}

fn scalar_to_string(v: &Value) -> Option<String> {
    match v {
        Value::String(s) => Some(s.clone()),
        Value::Int(n) => Some(n.to_string()),
        _ => None,
    }
}

fn is_true(v: Option<&Value>) -> bool {
    v.and_then(|x| x.as_bool()) == Some(true)
}

fn parse_node<'a>(v: &'a Value, depth: usize) -> Result<WireNode<'a>, Diagnostic> {
    if depth > MAX_WIRE_DEPTH {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("wire tree deeper than {MAX_WIRE_DEPTH} nodes"),
        ));
    }
    if v.as_object().is_none() {
        return Err(syntax("wire node must be a JSON object"));
    }
    let op_kind = String::from(v.str("operator_kind").or_else(|| v.str("kind")).unwrap_or(""));
    let cgg_kind = String::from(v.str("cgg_kind").unwrap_or(""));
    let label = match v.get("label") {
        None | Some(Value::Null) => String::new(),
        Some(Value::String(s)) => s.clone(),
        Some(_) => return Err(syntax("wire node `label` must be a string")),
    };

    let meta = match v.get("meta") {
        None | Some(Value::Null) => None,
        Some(m @ Value::Object(_)) => Some(m),
        Some(_) => return Err(syntax(format!("`meta` of node `{label}` must be an object"))),
    };
    let meta_get = |k: &str| meta.and_then(|m| m.get(k));

    // ConstId: `const_id` and `combinator_symbol` must agree when both are present.
    let sym_from_id = match v.get("const_id") {
        None | Some(Value::Null) => None,
        Some(x) => {
            let id = x
                .as_u64()
                .ok_or_else(|| syntax(format!("`const_id` of node `{label}` must be a non-negative integer")))?;
            let id32 = u32::try_from(id).unwrap_or(u32::MAX);
            Some(CombinatorSymbol::of_const_id(id32).ok_or_else(|| {
                syntax(format!("`const_id` {id} of node `{label}` lies outside ConstId 1..=23"))
            })?)
        }
    };
    let sym_from_name = match v.get("combinator_symbol") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => Some(
            symbol_by_name(s)
                .ok_or_else(|| syntax(format!("unknown combinator_symbol `{s}` at node `{label}`")))?,
        ),
        Some(_) => return Err(syntax("`combinator_symbol` must be a string")),
    };
    let sym = match (sym_from_id, sym_from_name) {
        (Some(a), Some(b)) if a != b => {
            return Err(syntax(format!(
                "node `{label}`: const_id {} disagrees with combinator_symbol `{}`",
                a.const_id(),
                b.symbol_name()
            )))
        }
        (Some(a), _) => a,
        (None, Some(b)) => b,
        (None, None) => {
            let s = op_kind_to_symbol(&op_kind).ok_or_else(|| {
                syntax(format!("cannot resolve a ConstId for node `{label}` of kind `{op_kind}`"))
            })?;
            let lfp = meta_get("redup_mode").and_then(|m| m.as_str()) == Some("lfp");
            if s == CombinatorSymbol::K5Gfp && lfp {
                CombinatorSymbol::K5Lfp
            } else {
                s
            }
        }
    };

    // Stratum: node `stratum` and `taint.stratum` must agree when both are present.
    let taint = v.get("taint");
    if let Some(t) = taint {
        if !matches!(t, Value::Object(_)) {
            return Err(syntax(format!("`taint` of node `{label}` must be an object")));
        }
    }
    let parse_st = |x: &Value| -> Result<Stratum, Diagnostic> {
        x.as_str()
            .and_then(parse_stratum)
            .ok_or_else(|| syntax(format!("invalid stratum at node `{label}` (expected S1/S2/S3/U)")))
    };
    let stratum = match (v.get("stratum"), taint.and_then(|t| t.get("stratum"))) {
        (Some(a), Some(b)) => {
            let sa = parse_st(a)?;
            let sb = parse_st(b)?;
            if sa != sb {
                return Err(syntax(format!("node `{label}`: stratum disagrees with taint.stratum")));
            }
            sa
        }
        (Some(a), None) => parse_st(a)?,
        (None, Some(b)) => parse_st(b)?,
        (None, None) => return Err(syntax(format!("node `{label}` is missing its stratum"))),
    };

    let mut offers = Vec::new();
    if let Some(o) = taint.and_then(|t| t.get("offers")) {
        let arr = o
            .as_array()
            .ok_or_else(|| syntax(format!("`taint.offers` of node `{label}` must be an array")))?;
        for x in arr {
            let s = scalar_to_string(x)
                .ok_or_else(|| syntax(format!("offer ids of node `{label}` must be strings or integers")))?;
            if !offers.contains(&s) {
                offers.push(s);
            }
        }
    }

    let mut anchors = Vec::new();
    match v.get("lean_anchors") {
        None | Some(Value::Null) => {}
        Some(Value::Array(a)) => {
            for x in a {
                let s = x
                    .as_str()
                    .ok_or_else(|| syntax(format!("`lean_anchors` of node `{label}` must be strings")))?;
                anchors.push(String::from(s));
            }
        }
        Some(_) => return Err(syntax(format!("`lean_anchors` of node `{label}` must be an array"))),
    }

    // Rule 2 (`依然未知`): any of these marks keeps the node an open unknown.
    let unmapped = op_kind == "UNMAPPED_YET"
        || cgg_kind == "UnmappedYet"
        || is_true(v.get("unmapped_yet"))
        || v.str("epistemic_status") == Some("依然未知")
        || matches!(v.str("status"), Some("UNMAPPED_YET" | "unmapped_yet" | "依然未知"))
        || is_true(meta_get("unmapped"))
        || matches!(
            meta_get("epistemic_status").and_then(|x| x.as_str()),
            Some("unmapped_yet" | "依然未知")
        )
        || label == "依然未知";
    let glyph = meta_get("glyph")
        .and_then(|g| g.as_str())
        .map(String::from)
        .unwrap_or_else(|| label.clone());
    let horizon = meta_get("horizon")
        .and_then(|h| h.as_u64())
        .map(|h| u32::try_from(h).unwrap_or(u32::MAX))
        .unwrap_or(0);
    let offer_id = meta_get("offer_id").and_then(scalar_to_string);

    let mut args = Vec::new();
    match v.get("args") {
        None | Some(Value::Null) => {}
        Some(Value::Array(a)) => {
            for x in a {
                args.push(parse_node(x, depth + 1)?);
            }
        }
        Some(_) => return Err(syntax(format!("`args` of node `{label}` must be an array"))),
    }

    let mut roles = Vec::new();
    match v.get("roles") {
        None | Some(Value::Null) => {}
        Some(Value::Object(m)) => {
            // Python keeps role insertion order; JSON objects here are key-sorted, so the
            // optional `role_order` list restores it (remaining names follow, sorted).
            let mut order: Vec<&str> = Vec::new();
            if let Some(ro) = v.get("role_order").and_then(|x| x.as_array()) {
                for r in ro {
                    if let Some(s) = r.as_str() {
                        if m.contains_key(s) && !order.contains(&s) {
                            order.push(s);
                        }
                    }
                }
            }
            for k in m.keys() {
                if !order.contains(&k.as_str()) {
                    order.push(k.as_str());
                }
            }
            for name in order {
                let Some(rv) = m.get(name) else { continue };
                let node_v = match rv.get("expr") {
                    Some(e) => e,
                    None => rv,
                };
                roles.push((String::from(name), parse_node(node_v, depth + 1)?));
            }
        }
        Some(_) => return Err(syntax(format!("`roles` of node `{label}` must be an object"))),
    }

    Ok(WireNode {
        raw: v,
        op_kind,
        cgg_kind,
        label,
        sym,
        stratum,
        offers,
        anchors,
        unmapped,
        glyph,
        horizon,
        offer_id,
        args,
        roles,
    })
}

/// Children in Python's order (`args`, then `roles`), skipping structural duplicates
/// (Python skips the same object by `id`; a repeated subtree yields the same diagnostics).
fn children<'b, 'a>(n: &'b WireNode<'a>) -> Vec<&'b WireNode<'a>> {
    let mut out: Vec<&'b WireNode<'a>> = Vec::new();
    for c in n.args.iter().chain(n.roles.iter().map(|(_, c)| c)) {
        if !out.iter().any(|o| *o.raw == *c.raw) {
            out.push(c);
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Firewall 2 (mirror of `check_cgg_fw2` / `polarity_check_fw2`)
// ---------------------------------------------------------------------------

/// Python `repr()` of a plain label (quote choice as CPython makes it).
fn py_repr(s: &str) -> String {
    if s.contains('\'') && !s.contains('"') {
        format!("\"{s}\"")
    } else {
        format!("'{}'", s.replace('\\', "\\\\").replace('\'', "\\'"))
    }
}

/// Mirror of `bridge_cgg.py::map_fw2_error` -> `(cgg_code, python_code)`.
fn map_fw2_error(text: &str) -> (&'static str, &'static str) {
    if text.contains("lean_anchors") && text.contains("FW2_OFFER") {
        ("E-CGG-FW2-OFFER-BODY", "E-FW2-SMUGGLE")
    } else if text.starts_with("E-READ-IMPORT") || text.contains("[U]") {
        ("E-CGG-FW2-TAINT", "E-READ-IMPORT")
    } else if text.starts_with("E-FW2-SMUGGLE") {
        ("E-CGG-FW2-TAINT", "E-FW2-SMUGGLE")
    } else {
        ("E-CGG-FW2-TAINT", "E-FW2-VIOLATION")
    }
}

fn is_dyn(n: &WireNode<'_>) -> bool {
    matches!(n.stratum, Stratum::S1 | Stratum::S2) && n.offers.is_empty()
}

fn is_offer(n: &WireNode<'_>) -> bool {
    n.stratum == Stratum::S3 || !n.offers.is_empty() || n.op_kind == "FW2_OFFER"
}

/// Mirror of `bridge_cgg.py::_enforce_no_forbidden_anchors`: the first violation in
/// Python's stack order (push `args` then `roles`, pop last), or `None`.
fn first_anchor_violation(root: &WireNode<'_>) -> Option<String> {
    let mut stack: Vec<&WireNode<'_>> = vec![root];
    let mut seen: Vec<&Value> = Vec::new();
    while let Some(node) = stack.pop() {
        if seen.iter().any(|s| **s == *node.raw) {
            continue;
        }
        seen.push(node.raw);
        if matches!(node.stratum, Stratum::S3 | Stratum::U) && !node.anchors.is_empty() {
            return Some(format!(
                "E-FW2-SMUGGLE: Stratum {} node {} cannot carry lean_anchors",
                node.stratum.as_str(),
                py_repr(&node.label)
            ));
        }
        if node.op_kind == "FW2_OFFER" && !node.anchors.is_empty() {
            return Some(format!(
                "E-FW2-SMUGGLE: FW2_OFFER node {} cannot carry lean_anchors",
                py_repr(&node.label)
            ));
        }
        for child in &node.args {
            stack.push(child);
        }
        for (_, child) in &node.roles {
            stack.push(child);
        }
    }
    None
}

fn binary_sides<'b, 'a>(n: &'b WireNode<'a>) -> Option<(&'b WireNode<'a>, &'b WireNode<'a>)> {
    if n.args.len() == 2 {
        return Some((&n.args[0], &n.args[1]));
    }
    for (lk, rk) in [("antecedent", "consequent"), ("lhs", "rhs")] {
        let l = n.roles.iter().find(|(k, _)| k == lk).map(|(_, c)| c);
        let r = n.roles.iter().find(|(k, _)| k == rk).map(|(_, c)| c);
        if let (Some(l), Some(r)) = (l, r) {
            return Some((l, r));
        }
    }
    None
}

fn push_unique(errs: &mut Vec<String>, msg: String) {
    if !errs.contains(&msg) {
        errs.push(msg);
    }
}

fn polarity_walk(node: &WireNode<'_>, is_neg: bool, errs: &mut Vec<String>) {
    let lbl = py_repr(&node.label);
    let st = node.stratum.as_str();
    if matches!(node.stratum, Stratum::S3 | Stratum::U) && !node.anchors.is_empty() {
        push_unique(errs, format!("E-FW2-SMUGGLE: {st} node {lbl} carries lean_anchors"));
    }
    if node.op_kind == "FW2_OFFER" && !node.anchors.is_empty() {
        push_unique(errs, format!("E-FW2-SMUGGLE: FW2_OFFER node {lbl} carries lean_anchors"));
    }

    let kids = children(node);
    for child in &kids {
        let clbl = py_repr(&child.label);
        if node.stratum != Stratum::U && child.stratum == Stratum::U {
            push_unique(
                errs,
                format!("E-READ-IMPORT: isolated reading [U] child {clbl} entered [{st}] node {lbl}"),
            );
        } else if node.stratum == Stratum::U
            && node.op_kind != "META_QUOTE"
            && child.stratum != Stratum::U
        {
            push_unique(
                errs,
                format!("E-READ-IMPORT: non-U child {clbl} mixed into [U] node {lbl}"),
            );
        }
        if matches!(node.stratum, Stratum::S1 | Stratum::S2) && is_offer(child) {
            push_unique(
                errs,
                format!("E-FW2-SMUGGLE: normative [S3] child {clbl} nested inside [{st}] node {lbl}"),
            );
        }
    }

    match node.op_kind.as_str() {
        "NOT" => {
            for child in &kids {
                polarity_walk(child, !is_neg, errs);
            }
            return;
        }
        "IMPLIES" => {
            if let Some((lhs, rhs)) = binary_sides(node) {
                if !is_neg && is_dyn(lhs) && is_offer(rhs) {
                    push_unique(
                        errs,
                        format!(
                            "E-FW2-SMUGGLE: positive entailment [{}] -> [S3] forbidden by Firewall 2 (律不推义) at {lbl}",
                            lhs.stratum.as_str()
                        ),
                    );
                }
                polarity_walk(lhs, !is_neg, errs);
                polarity_walk(rhs, is_neg, errs);
                return;
            }
        }
        "IFF" => {
            if let Some((lhs, rhs)) = binary_sides(node) {
                if !is_neg
                    && ((is_dyn(lhs) && is_offer(rhs)) || (is_dyn(rhs) && is_offer(lhs)))
                {
                    push_unique(
                        errs,
                        format!(
                            "E-FW2-SMUGGLE: positive biconditional between dynamics and [S3] forbidden by Firewall 2 at {lbl}"
                        ),
                    );
                }
                polarity_walk(lhs, is_neg, errs);
                polarity_walk(rhs, is_neg, errs);
                return;
            }
        }
        "DEF_EQ" => {
            if let Some((lhs, rhs)) = binary_sides(node) {
                if !is_neg
                    && ((is_dyn(lhs) && is_offer(rhs)) || (is_dyn(rhs) && is_offer(lhs)))
                {
                    push_unique(
                        errs,
                        format!(
                            "E-FW2-SMUGGLE: positive definitional equality between dynamics and [S3] forbidden by Firewall 2 at {lbl}"
                        ),
                    );
                }
            }
        }
        _ => {}
    }

    for child in &kids {
        polarity_walk(child, is_neg, errs);
    }
}

/// Mirror of `bridge_cgg.py::_contains_fw2_denial` (walks `args` only).
fn contains_fw2_denial(node: &WireNode<'_>, is_neg: bool) -> bool {
    if node.op_kind == "NOT" {
        return node.args.iter().any(|c| contains_fw2_denial(c, !is_neg));
    }
    if node.op_kind == "IMPLIES" && node.args.len() >= 2 {
        let (lhs, rhs) = (&node.args[0], &node.args[1]);
        if is_neg && is_dyn(lhs) && is_offer(rhs) {
            return true;
        }
        return contains_fw2_denial(lhs, !is_neg) || contains_fw2_denial(rhs, is_neg);
    }
    node.args.iter().any(|c| contains_fw2_denial(c, is_neg))
}

/// Firewall 2 messages in Python's order (`check_cgg_fw2`): an anchor violation stops at
/// the first one; otherwise the deduplicated polarity-walk diagnostics.
fn check_fw2(root: &WireNode<'_>) -> Vec<String> {
    if let Some(msg) = first_anchor_violation(root) {
        return vec![msg];
    }
    let mut errs = Vec::new();
    polarity_walk(root, false, &mut errs);
    errs
}

// ---------------------------------------------------------------------------
// Summaries
// ---------------------------------------------------------------------------

struct Summary {
    const_ids: BTreeSet<u32>,
    strata: BTreeSet<&'static str>,
    anchors: Vec<String>,
    offers: BTreeSet<String>,
    unmapped_glyphs: Vec<String>,
    node_count: usize,
}

fn summarize(n: &WireNode<'_>, s: &mut Summary) {
    s.node_count += 1;
    s.const_ids.insert(n.sym.const_id());
    s.strata.insert(n.stratum.as_str());
    for a in &n.anchors {
        if !s.anchors.contains(a) {
            s.anchors.push(a.clone());
        }
    }
    for o in &n.offers {
        s.offers.insert(o.clone());
    }
    if let Some(o) = &n.offer_id {
        s.offers.insert(o.clone());
    }
    if n.unmapped && !s.unmapped_glyphs.contains(&n.glyph) {
        s.unmapped_glyphs.push(n.glyph.clone());
    }
    for c in children(n) {
        summarize(c, s);
    }
}

fn str_array<'x>(items: impl Iterator<Item = &'x str>) -> Value {
    Value::Array(items.map(Value::from).collect())
}

fn diag_json(code: &str, message: &str) -> Value {
    Value::object(&[("code", Value::from(code)), ("message", Value::from(message))])
}

// ---------------------------------------------------------------------------
// Lowering onto `CGGExpr` heads with the wire's `ConstId`
// ---------------------------------------------------------------------------

struct Lowering {
    offer_ids: BTreeMap<String, u32>,
    lowered_ids: BTreeSet<u32>,
    notes: Vec<String>,
}

impl Lowering {
    fn mk(&mut self, e: CGGExpr) -> CGGExpr {
        self.lowered_ids.insert(e.combinator_symbol().const_id());
        e
    }

    fn note(&mut self, msg: String) {
        if !self.notes.contains(&msg) {
            self.notes.push(msg);
        }
    }

    fn offer_set(&self, n: &WireNode<'_>) -> BTreeSet<u32> {
        n.offers
            .iter()
            .filter_map(|o| self.offer_ids.get(o).copied())
            .collect()
    }

    /// The node's own taint as a `Root` leaf (fills absent operands).
    fn leaf(&mut self, n: &WireNode<'_>) -> CGGExpr {
        let offers = self.offer_set(n);
        let taint = match n.stratum {
            Stratum::S1 if offers.is_empty() => Taint::clean_s1(),
            Stratum::S1 | Stratum::S2 => Taint {
                stratum: Stratum::S2,
                offers,
                eff_vars: BTreeSet::new(),
            },
            Stratum::S3 => {
                if offers.is_empty() {
                    Taint::s3_offer(0)
                } else {
                    Taint {
                        stratum: Stratum::S3,
                        offers,
                        eff_vars: BTreeSet::new(),
                    }
                }
            }
            Stratum::U => Taint::reading_u(),
        };
        self.mk(CGGExpr::Root {
            name: n.label.clone(),
            taint,
        })
    }

    fn fold(&mut self, mut cs: Vec<CGGExpr>) -> Option<CGGExpr> {
        let mut acc = cs.pop()?;
        while let Some(prev) = cs.pop() {
            acc = self.mk(CGGExpr::Meet(Box::new(prev), Box::new(acc)));
        }
        Some(acc)
    }

    fn one(&mut self, n: &WireNode<'_>, cs: Vec<CGGExpr>) -> Box<CGGExpr> {
        match self.fold(cs) {
            Some(e) => Box::new(e),
            None => Box::new(self.leaf(n)),
        }
    }

    fn two(&mut self, n: &WireNode<'_>, mut cs: Vec<CGGExpr>) -> (Box<CGGExpr>, Box<CGGExpr>) {
        if cs.is_empty() {
            return (Box::new(self.leaf(n)), Box::new(self.leaf(n)));
        }
        let first = cs.remove(0);
        let rest = match self.fold(cs) {
            Some(e) => e,
            None => self.leaf(n),
        };
        (Box::new(first), Box::new(rest))
    }

    fn lower(&mut self, n: &WireNode<'_>) -> CGGExpr {
        let kids = children(n);
        let isolated = matches!(
            n.sym,
            CombinatorSymbol::K6bOfferFW2 | CombinatorSymbol::K6cQuoteWall4
        );
        let cs: Vec<CGGExpr> = if isolated {
            Vec::new()
        } else {
            kids.iter().map(|k| self.lower(k)).collect()
        };
        let label = n.label.clone();
        let e = match n.sym {
            CombinatorSymbol::CoreRoot => {
                if cs.is_empty() {
                    return self.leaf(n);
                }
                self.note(format!("Core.Root node `{label}` carries operands; joined through K3.Meet"));
                let head = self.leaf(n);
                let rest = self.one(n, cs);
                CGGExpr::Meet(Box::new(head), rest)
            }
            CombinatorSymbol::K1Pi => {
                let (dom, body) = self.two(n, cs);
                CGGExpr::Forall { var: label, dom, body }
            }
            CombinatorSymbol::K1Lam => CGGExpr::Reify(self.one(n, cs)),
            CombinatorSymbol::K1App | CombinatorSymbol::K1Let => {
                if n.sym == CombinatorSymbol::K1Let {
                    self.note(String::from("K1.Let has no CGG-IR head; lowered through K1.App"));
                }
                let is_not = n.op_kind == "NOT" || n.cgg_kind == "Not";
                let is_impl = matches!(n.op_kind.as_str(), "IMPLIES" | "IFF") || n.cgg_kind == "Implies";
                let is_unfold = n.op_kind == "UNFOLD" || n.cgg_kind == "Unfold";
                if is_not {
                    CGGExpr::Not(self.one(n, cs))
                } else if is_impl && cs.len() >= 2 {
                    let (a, b) = self.two(n, cs);
                    CGGExpr::Implies(a, b)
                } else if cs.len() >= 2 {
                    let (verb, target) = self.two(n, cs);
                    CGGExpr::ValenceAct {
                        mode: AttitudeMode::Causative,
                        verb,
                        target,
                    }
                } else if is_unfold {
                    // An explicit `UNFOLD` keeps `checker.rs`'s order rule: unfolding an
                    // order-0 ground carrier stays `E-CGG-ILL-TYPED` (a real type error).
                    CGGExpr::Unfold(self.one(n, cs))
                } else {
                    // A unary/nullary application (`PRED`, `VERB_ACTION`, `DO_INTERVENE`, ...
                    // with at most one operand) is the node's own head applied to its operand
                    // in the `patient` slot (`K1.App f x`, kernel binder `Value`). Lowering it
                    // as `Unfold` demanded an order >= 1 reified operand, so `checker::check`
                    // reported `E-CGG-ILL-TYPED` on ground carriers (e.g. `若开，则流`) even
                    // though the same tree verified in `daoli-kernel`.
                    let fn_expr = Box::new(self.leaf(n));
                    let arg = self.one(n, cs);
                    CGGExpr::RoleApp {
                        role: RoleSlot::Patient,
                        fn_expr,
                        arg,
                    }
                }
            }
            CombinatorSymbol::K2SigmaRefine => CGGExpr::Bearer(self.one(n, cs)),
            CombinatorSymbol::K2Restrict => {
                let (domain, body) = self.two(n, cs);
                CGGExpr::Restrict { domain, body }
            }
            CombinatorSymbol::K2ProjDom => CGGExpr::DomProj(self.one(n, cs)),
            CombinatorSymbol::K2ProjCod => CGGExpr::CodProj(self.one(n, cs)),
            CombinatorSymbol::K3Prod => {
                let (a, b) = self.two(n, cs);
                CGGExpr::Prod(a, b)
            }
            CombinatorSymbol::K3Meet => {
                let (a, b) = self.two(n, cs);
                CGGExpr::Meet(a, b)
            }
            CombinatorSymbol::K3Swap => CGGExpr::Converse(self.one(n, cs)),
            CombinatorSymbol::K4ContextEq => CGGExpr::AtCtx {
                ctx: label,
                inner: self.one(n, cs),
            },
            CombinatorSymbol::K4ExactSummary => CGGExpr::QuotPack {
                proj: label,
                inner: self.one(n, cs),
            },
            CombinatorSymbol::K4FiberPin => CGGExpr::TimeMark {
                atom: TimeAtom::Dao,
                marker: label,
                inner: self.one(n, cs),
            },
            CombinatorSymbol::K4OpSeq => {
                let (a, b) = self.two(n, cs);
                CGGExpr::Seq(a, b)
            }
            CombinatorSymbol::K5Lfp => CGGExpr::Lfp(self.one(n, cs)),
            CombinatorSymbol::K5Gfp => CGGExpr::Gfp(self.one(n, cs)),
            CombinatorSymbol::K5Box => {
                let (rel, pred) = self.two(n, cs);
                CGGExpr::BoxModal { rel, pred }
            }
            CombinatorSymbol::K5Reach => CGGExpr::Reach(self.one(n, cs)),
            CombinatorSymbol::K6aMonitorFW1 => CGGExpr::Monitor {
                mon: label,
                horizon: n.horizon,
                inner: self.one(n, cs),
            },
            CombinatorSymbol::K6bOfferFW2 => {
                if !kids.is_empty() {
                    self.note(format!(
                        "offer `{label}`: body stays behind Firewall 2 (K6b.OfferFW2 is lowered without its content)"
                    ));
                }
                let id = n
                    .offer_id
                    .as_ref()
                    .and_then(|o| self.offer_ids.get(o).copied())
                    .or_else(|| self.offer_set(n).into_iter().next())
                    .unwrap_or(0);
                CGGExpr::OfferNode {
                    id,
                    label,
                    has_body: false,
                    has_lean_anchors: false,
                }
            }
            CombinatorSymbol::K6cQuoteWall4 => {
                if !kids.is_empty() {
                    self.note(format!(
                        "quote `{label}`: quoted content stays isolated (K6c.QuoteWall4 is lowered without it)"
                    ));
                }
                CGGExpr::QuoteGate {
                    src_level: 2,
                    tgt_level: 1,
                    body: Box::new(self.mk(CGGExpr::Root {
                        name: label,
                        taint: Taint::clean_s1(),
                    })),
                }
            }
        };
        self.mk(e)
    }
}

struct KernelOutcome {
    root_eff: TaintEffect,
    dcert_len: usize,
    sha256_hex: String,
    steps_used: u64,
    lean4: Option<Result<String, String>>,
}

fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

/// Build the certificate exactly as `lower_ucic::compile_and_verify_kernel` does, with
/// the witness type's latent effect taken from the lowered term's own capture effect.
fn kernel_certify(expr: &CGGExpr, export_lean: bool) -> Result<KernelOutcome, Diagnostic> {
    let term = expr_to_ucic_term(expr);
    let k_eff = match &term {
        Term::Lam { capture_eff, .. } => capture_eff.clone(),
        _ => return Err(Diagnostic::err("E-CGG-KERNEL", "lowered wire term is not a λ-abstraction")),
    };
    if k_eff.stratum == KStratum::U {
        return Err(Diagnostic::err(
            "E-CGG-FW2-TAINT",
            "Reading [U] cannot enter logical kernel (E-READ-IMPORT)",
        ));
    }
    let s1 = TaintEffect::clean_s1();
    let witness_ty = Term::Pi {
        role: KRole::Domain,
        dom_eff: s1.clone(),
        latent_eff: k_eff.clone(),
        dom: Box::new(Term::Sort(Level::Zero)),
        cod: Box::new(Term::Pi {
            role: KRole::Witness,
            dom_eff: s1,
            latent_eff: k_eff.clone(),
            dom: Box::new(Term::Var(0)),
            cod: Box::new(Term::Var(1)),
        }),
    };

    let mut decls = cgg_prelude_decls();
    let mut goal_decls = decls.clone();
    goal_decls.push(DeclInput::Thm {
        id: CONST_COMPILED_WITNESS,
        name: String::from(WIRE_WITNESS_NAME),
        level_params: 0,
        eff_params: 0,
        declared_eff: k_eff.clone(),
        totality: Totality::Total,
        ty: witness_ty.clone(),
        proof: Term::Sort(Level::Zero), // ignored in the goal bundle
        level_constraints: vec![],
    });
    decls.push(DeclInput::Thm {
        id: CONST_COMPILED_WITNESS,
        name: String::from(WIRE_WITNESS_NAME),
        level_params: 0,
        eff_params: 0,
        declared_eff: k_eff,
        totality: Totality::Total,
        ty: witness_ty,
        proof: term,
        level_constraints: vec![],
    });

    let mut budget = KernelBudget::default();
    let cert_bytes = encode_dcert(
        &CertBundle {
            root_id: CONST_COMPILED_WITNESS,
            decls,
        },
        &mut budget,
    )
    .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode_dcert failed: {e:?}")))?;
    let goal_bytes = encode_dcert(
        &CertBundle {
            root_id: CONST_COMPILED_WITNESS,
            decls: goal_decls,
        },
        &mut budget,
    )
    .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode goal failed: {e:?}")))?;

    let (verified, env) = verify_dcert_against_goal_bundle(&cert_bytes, &goal_bytes, &mut budget)
        .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("kernel verification failed: {e:?}")))?;

    let lean4 = if export_lean {
        Some(export_env_to_lean4(&env, CONST_COMPILED_WITNESS).map_err(|e| format!("{e:?}")))
    } else {
        None
    };

    Ok(KernelOutcome {
        root_eff: verified.root_eff,
        dcert_len: cert_bytes.len(),
        sha256_hex: hex_bytes(&verified.sha256),
        steps_used: verified.steps_used,
        lean4,
    })
}

fn taint_effect_json(eff: &TaintEffect) -> Value {
    Taint {
        stratum: Stratum::from_kernel(eff.stratum),
        offers: eff.offers.clone(),
        eff_vars: eff.eff_vars.clone(),
    }
    .to_json()
}

// ---------------------------------------------------------------------------
// Op 12 entry point
// ---------------------------------------------------------------------------

/// `Op 12`: verify a `cgg-wall3-v1` wire tree (raw, or wrapped as `{"wire": {...}}`).
///
/// Returns `Err` only for malformed input (`E-CGG-SYNTAX` / `E-CGG-LIMIT`); every verdict
/// (verified, undecided, rejected) is an `Ok` object carrying `ok` and `status`.
pub fn execute_wire_op(v: &Value) -> Result<Value, Diagnostic> {
    let wire = match v.get("wire") {
        Some(w @ Value::Object(_)) => w,
        _ => v,
    };
    let export_lean = v.get("export_lean").and_then(|x| x.as_bool()) == Some(true)
        || wire.get("export_lean").and_then(|x| x.as_bool()) == Some(true);

    check_schema_version(wire)?;
    let ast_v = wire
        .get("ast")
        .or_else(|| wire.get("node"))
        .ok_or_else(|| syntax("missing `ast` wire node"))?;
    let root = parse_node(ast_v, 0)?;
    match wire.get("stratum") {
        None | Some(Value::Null) => {}
        Some(Value::String(s)) if parse_stratum(s) == Some(root.stratum) => {}
        Some(_) => return Err(syntax("top-level `stratum` disagrees with the `ast` stratum")),
    }

    let mut summary = Summary {
        const_ids: BTreeSet::new(),
        strata: BTreeSet::new(),
        anchors: Vec::new(),
        offers: BTreeSet::new(),
        unmapped_glyphs: Vec::new(),
        node_count: 0,
    };
    summarize(&root, &mut summary);

    let mut out = Value::object(&[
        ("schema_version", Value::from(WIRE_SCHEMA_VERSION)),
        ("overall_certification", Value::from(OVERALL_CERTIFICATION)),
        ("role_retraction", Value::from(ROLE_RETRACTION)),
        ("stratum", Value::from(root.stratum.as_str())),
        (
            "const_ids",
            Value::Array(summary.const_ids.iter().map(|&c| Value::number(c as usize)).collect()),
        ),
        ("strata_seen", str_array(summary.strata.iter().copied())),
        ("lean_anchors", str_array(summary.anchors.iter().map(|s| s.as_str()))),
        ("node_count", Value::number(summary.node_count)),
        ("kernel_verified", Value::Bool(false)),
    ]);
    if let Some(b) = wire.get("ok").and_then(|x| x.as_bool()) {
        out.insert("wire_declared_ok", Value::Bool(b));
    }

    // 1. Firewall 2 (independent re-check of the Python verdict).
    let fw2_msgs = check_fw2(&root);
    if !fw2_msgs.is_empty() {
        let mut codes: BTreeSet<&'static str> = BTreeSet::new();
        let errors: Vec<Value> = fw2_msgs
            .iter()
            .map(|m| {
                let (code, py_code) = map_fw2_error(m);
                codes.insert(code);
                Value::object(&[
                    ("code", Value::from(code)),
                    ("python_code", Value::from(py_code)),
                    ("message", Value::from(m.as_str())),
                ])
            })
            .collect();
        let (first_code, _) = map_fw2_error(&fw2_msgs[0]);
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_FW2));
        out.insert("error", diag_json(first_code, &fw2_msgs[0]));
        out.insert("errors", Value::Array(errors));
        out.insert("error_codes", str_array(codes.into_iter()));
        out.insert("fw2_meta_denial", Value::Bool(false));
        return Ok(out);
    }
    let meta_denial = contains_fw2_denial(&root, false);
    out.insert("fw2_meta_denial", Value::Bool(meta_denial));

    // 2. Rule 2: unmapped glyphs stay open unknowns; never certified, never erased.
    if !summary.unmapped_glyphs.is_empty() {
        out.insert("ok", Value::Bool(true));
        out.insert("status", Value::from(STATUS_UNMAPPED));
        out.insert("error_codes", Value::Array(Vec::new()));
        out.insert(
            "unmapped_glyphs",
            str_array(summary.unmapped_glyphs.iter().map(|s| s.as_str())),
        );
        out.insert(
            "rule2",
            Value::from("依然未知: unmapped glyphs are kept as open unknowns; the kernel is not asked to certify them"),
        );
        return Ok(out);
    }

    // 3. An isolated reading [U] cannot enter the logical kernel.
    if root.stratum == Stratum::U {
        let msg = "Reading [U] cannot enter logical kernel (E-READ-IMPORT)";
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_READING_U));
        out.insert("error", diag_json("E-CGG-FW2-TAINT", msg));
        out.insert("error_codes", str_array(["E-CGG-FW2-TAINT"].into_iter()));
        return Ok(out);
    }

    // 4. Lower through `lower_ucic` and verify in `daoli-kernel`.
    let mut lowering = Lowering {
        offer_ids: summary
            .offers
            .iter()
            .enumerate()
            .map(|(i, o)| (o.clone(), u32::try_from(i + 1).unwrap_or(u32::MAX)))
            .collect(),
        lowered_ids: BTreeSet::new(),
        notes: Vec::new(),
    };
    let expr = lowering.lower(&root);
    let rep = checker::check(&expr);
    out.insert(
        "lowered_const_ids",
        Value::Array(lowering.lowered_ids.iter().map(|&c| Value::number(c as usize)).collect()),
    );
    out.insert(
        "lowering_notes",
        str_array(lowering.notes.iter().map(|s| s.as_str())),
    );
    let mut offer_map = BTreeMap::new();
    for (o, id) in &lowering.offer_ids {
        offer_map.insert(o.clone(), Value::number(*id as usize));
    }
    out.insert("offer_ids", Value::Object(offer_map));
    out.insert(
        "cgg_checker",
        Value::object(&[
            ("ok", Value::Bool(rep.ok)),
            (
                "error_codes",
                Value::Array(rep.errors.iter().map(|d| Value::from(d.code)).collect()),
            ),
        ]),
    );

    match kernel_certify(&expr, export_lean) {
        Ok(k) => {
            out.insert("ok", Value::Bool(true));
            out.insert("status", Value::from(STATUS_SHAPE_AND_TAINT_CHECKED));
            out.insert("proved_type", Value::from(PROVED_TYPE_WITNESS));
            out.insert("kernel_verified", Value::Bool(true));
            out.insert("error_codes", Value::Array(Vec::new()));
            out.insert("root_id", Value::number(CONST_COMPILED_WITNESS as usize));
            out.insert("root_eff", taint_effect_json(&k.root_eff));
            out.insert(
                "kernel_stratum",
                Value::from(Stratum::from_kernel(k.root_eff.stratum).as_str()),
            );
            out.insert("dcert_len", Value::number(k.dcert_len));
            out.insert("sha256", Value::from(k.sha256_hex.as_str()));
            out.insert("steps_used", Value::u64_num(k.steps_used));
            match k.lean4 {
                Some(Ok(src)) => out.insert("lean4", Value::from(src)),
                Some(Err(e)) => out.insert("lean4_error", Value::from(e)),
                None => {}
            }
        }
        Err(d) => {
            out.insert("ok", Value::Bool(false));
            out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
            out.insert("error", d.to_json());
            out.insert("error_codes", str_array([d.code].into_iter()));
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Op 13: `VerbSchema` spec -> Firewall 2 -> Rule 2 -> `[U]` -> daoli-kernel
// ---------------------------------------------------------------------------

/// Markers that keep a schema or slot open under Rule 2
/// (mirror of `bridge_cgg.py::_UNMAPPED_MARKERS`).
const UNMAPPED_MARKERS: [&str; 3] = ["依然未知", "unmapped_yet", "UNMAPPED_YET"];
/// `verb_schemas.py::_PRECONDITION_KINDS`.
const PRECONDITION_KINDS: [&str; 4] = ["attr", "edge", "entity", "view"];
const MAX_SCHEMA_ROLES: usize = 64;
const MAX_SCHEMA_ITEMS: usize = 128;
const MAX_RATIONAL_DIGITS: usize = 4096;
/// The schema's own offer id when it is verified at `S3`.
const SCHEMA_OFFER_ID: u32 = 1;

#[derive(Clone, Copy, PartialEq, Eq)]
enum FieldKind {
    /// An entity slot (`"$agent"`, `"$target"`, ...): an operand leaf of the signature.
    Slot,
    SlotList,
    /// A relation / attribute / kind / action name: part of the signature label.
    Name,
    NameOpt,
    NameList,
    /// An exact non-float datum (`bool`, integer, string, `"p/q"`, `null`).
    Datum,
    /// An exact number: an integer or a `"p/q"` rational string.
    Rational,
}

/// Field table of the 11 `GraphOp`s, in `bridge_cgg.py::_serialize_graph_op` order
/// (mirror of `bridge_cgg.py::_VERB_SCHEMA_EFFECT_FIELDS`).
fn effect_fields(op: &str) -> Option<&'static [(&'static str, FieldKind)]> {
    let fields: &'static [(&'static str, FieldKind)] = match op {
        "add_entity" => &[("entity", FieldKind::Slot), ("kind", FieldKind::Name)],
        "remove_entity" => &[("entity", FieldKind::Slot)],
        "split_entity" => &[
            ("source", FieldKind::Slot),
            ("parts", FieldKind::SlotList),
            ("part_rel", FieldKind::Name),
        ],
        "merge_entities" => &[
            ("parts", FieldKind::SlotList),
            ("target", FieldKind::Slot),
            ("seam_attr", FieldKind::Name),
        ],
        "add_edge" | "remove_edge" => &[
            ("rel", FieldKind::Name),
            ("src", FieldKind::Slot),
            ("dst", FieldKind::Slot),
        ],
        "set_attr" => &[
            ("entity", FieldKind::Slot),
            ("key", FieldKind::Name),
            ("value", FieldKind::Datum),
        ],
        "delta_attr" => &[
            ("entity", FieldKind::Slot),
            ("key", FieldKind::Name),
            ("delta", FieldKind::Rational),
            ("delta_role", FieldKind::NameOpt),
        ],
        "set_view" => &[
            ("viewer", FieldKind::Slot),
            ("target", FieldKind::Slot),
            ("key", FieldKind::Name),
            ("value", FieldKind::Datum),
        ],
        "restrict_transitions" => &[
            ("entity", FieldKind::Slot),
            ("blocked_actions", FieldKind::NameList),
        ],
        "allow_transitions" => &[
            ("entity", FieldKind::Slot),
            ("allowed_actions", FieldKind::NameList),
        ],
        _ => return None,
    };
    Some(fields)
}

/// `bridge_cgg.py::_serialize_precondition` fields that carry content.
const PRECONDITION_FIELDS: [(&str, FieldKind); 3] = [
    ("subject", FieldKind::Slot),
    ("key_or_rel", FieldKind::Name),
    ("target_or_value", FieldKind::Datum),
];

fn is_unmapped_marker(s: &str) -> bool {
    UNMAPPED_MARKERS.contains(&s)
}

/// An identifier is open (Rule 2) when it is empty or carries an unknown marker.
fn is_unmapped_token(s: &str) -> bool {
    s.is_empty() || is_unmapped_marker(s)
}

fn marked_unmapped(v: &Value) -> bool {
    is_true(v.get("unmapped_yet"))
        || v.str("status").is_some_and(is_unmapped_marker)
        || v.str("epistemic_status").is_some_and(is_unmapped_marker)
}

fn all_digits(s: &str) -> bool {
    !s.is_empty() && s.len() <= MAX_RATIONAL_DIGITS && s.bytes().all(|b| b.is_ascii_digit())
}

/// `"p/q"`: integer `p` (optional leading `-`) over a positive integer `q`.
fn is_exact_rational(s: &str) -> bool {
    let Some((num, den)) = s.split_once('/') else {
        return false;
    };
    let num_digits = num.strip_prefix('-').unwrap_or(num);
    all_digits(num_digits) && all_digits(den) && den.bytes().any(|b| b != b'0')
}

/// A datum string made only of digits, `-` and `/` (with a `/`) claims to be a rational.
fn looks_rational(s: &str) -> bool {
    s.contains('/')
        && s.bytes().any(|b| b.is_ascii_digit())
        && s.bytes().all(|b| b.is_ascii_digit() || b == b'-' || b == b'/')
}

fn datum_text(v: &Value) -> String {
    match v {
        Value::Bool(true) => String::from("true"),
        Value::Bool(false) => String::from("false"),
        Value::Int(n) => n.to_string(),
        Value::String(s) => s.clone(),
        Value::Array(_) | Value::Object(_) => String::from("..."),
        _ => String::from("null"),
    }
}

/// One precondition (an obligation) or one effect of the schema's signature.
struct SchemaItem {
    label: String,
    slots: Vec<String>,
    negate: bool,
}

struct ParsedSchema {
    verb: String,
    stratum: Stratum,
    roles: Vec<String>,
    anchors: Vec<String>,
    preconditions: Vec<SchemaItem>,
    effects: Vec<SchemaItem>,
    effect_ops: Vec<String>,
    unmapped: Vec<String>,
    operator_kind: &'static str,
    head: CombinatorSymbol,
}

fn read_field(
    item: &Value,
    path: &str,
    field: &str,
    kind: FieldKind,
    it: &mut SchemaItem,
    unmapped: &mut Vec<String>,
) -> Result<(), Diagnostic> {
    let fpath = format!("{path}.{field}");
    let raw = item.get(field);
    match kind {
        FieldKind::Slot | FieldKind::Name | FieldKind::NameOpt => {
            let s = match raw {
                Some(Value::String(s)) => s,
                None | Some(Value::Null) if kind == FieldKind::NameOpt => return Ok(()),
                _ => return Err(syntax(format!("`{fpath}` must be a string"))),
            };
            if is_unmapped_token(s) {
                unmapped.push(fpath);
            }
            if kind == FieldKind::Slot {
                it.slots.push(s.clone());
            } else {
                it.label.push(':');
                it.label.push_str(s);
            }
        }
        FieldKind::SlotList | FieldKind::NameList => {
            let arr = match raw {
                Some(Value::Array(a)) => a,
                _ => return Err(syntax(format!("`{fpath}` must be an array of strings"))),
            };
            for (j, x) in arr.iter().enumerate() {
                let s = x
                    .as_str()
                    .ok_or_else(|| syntax(format!("`{fpath}[{j}]` must be a string")))?;
                if is_unmapped_token(s) {
                    unmapped.push(format!("{fpath}[{j}]"));
                }
                if kind == FieldKind::SlotList {
                    it.slots.push(String::from(s));
                } else {
                    it.label.push(':');
                    it.label.push_str(s);
                }
            }
        }
        FieldKind::Datum => {
            let d = raw.ok_or_else(|| syntax(format!("missing `{fpath}`")))?;
            if let Value::String(s) = d {
                if looks_rational(s) && !is_exact_rational(s) {
                    return Err(syntax(format!(
                        "`{fpath}` = `{s}` is not an exact \"p/q\" rational (q > 0)"
                    )));
                }
                if is_unmapped_marker(s) {
                    unmapped.push(fpath);
                }
            }
            it.label.push('=');
            it.label.push_str(&datum_text(d));
        }
        FieldKind::Rational => {
            let text = match raw {
                Some(Value::Int(n)) => n.to_string(),
                Some(Value::String(s)) if is_exact_rational(s) => s.clone(),
                _ => {
                    return Err(syntax(format!(
                        "`{fpath}` must be an integer or an exact \"p/q\" rational string (floats are rejected)"
                    )))
                }
            };
            it.label.push_str(":Δ");
            it.label.push_str(&text);
        }
    }
    Ok(())
}

fn items_of<'v>(spec: &'v Value, key: &str) -> Result<&'v [Value], Diagnostic> {
    match spec.get(key) {
        None | Some(Value::Null) => Ok(&[][..]),
        Some(Value::Array(a)) => Ok(a.as_slice()),
        Some(_) => Err(syntax(format!("`{key}` must be an array"))),
    }
}

/// Validate a `verb_schema_to_cgg_spec` dict. Unmapped paths are recorded in the order
/// of `bridge_cgg.py::collect_verb_schema_unmapped_slots`: `status`, `verb`, `roles`,
/// `effects` (nothing mapped), then each precondition and each effect, field by field.
fn parse_verb_schema(spec: &Value) -> Result<ParsedSchema, Diagnostic> {
    let mut unmapped: Vec<String> = Vec::new();
    if marked_unmapped(spec) {
        unmapped.push(String::from("status"));
    }

    let verb = match spec.get("verb").or_else(|| spec.get("name")) {
        Some(Value::String(s)) if !s.is_empty() => s.clone(),
        Some(Value::String(_)) => return Err(syntax("`verb` must be a non-empty string")),
        _ => return Err(syntax("missing `verb` (or `name`) string")),
    };
    if let (Some(Value::String(a)), Some(Value::String(b))) = (spec.get("verb"), spec.get("name")) {
        if a != b {
            return Err(syntax(format!("`verb` `{a}` disagrees with `name` `{b}`")));
        }
    }
    if is_unmapped_marker(&verb) {
        unmapped.push(String::from("verb"));
    }

    let stratum = spec
        .str("stratum")
        .and_then(parse_stratum)
        .ok_or_else(|| syntax("`stratum` must be one of S1/S2/S3/U"))?;

    let roles_arr = match spec.get("roles") {
        Some(Value::Array(a)) => a,
        _ => return Err(syntax("`roles` must be an array of role names")),
    };
    if roles_arr.len() > MAX_SCHEMA_ROLES {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("verb schema has more than {MAX_SCHEMA_ROLES} roles"),
        ));
    }
    if roles_arr.is_empty() {
        unmapped.push(String::from("roles"));
    }
    let mut roles = Vec::with_capacity(roles_arr.len());
    for (i, r) in roles_arr.iter().enumerate() {
        let s = r
            .as_str()
            .ok_or_else(|| syntax(format!("`roles[{i}]` must be a string")))?;
        if is_unmapped_token(s) {
            unmapped.push(format!("roles[{i}]"));
        }
        roles.push(String::from(s));
    }

    let mut anchors = Vec::new();
    for (i, a) in items_of(spec, "lean_anchors")?.iter().enumerate() {
        let s = a
            .as_str()
            .ok_or_else(|| syntax(format!("`lean_anchors[{i}]` must be a string")))?;
        anchors.push(String::from(s));
    }

    let pre_arr = items_of(spec, "preconditions")?;
    let eff_arr = items_of(spec, "effects")?;
    if pre_arr.len() + eff_arr.len() > MAX_SCHEMA_ITEMS {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("verb schema has more than {MAX_SCHEMA_ITEMS} preconditions and effects"),
        ));
    }
    if pre_arr.is_empty() && eff_arr.is_empty() {
        unmapped.push(String::from("effects"));
    }

    let mut preconditions = Vec::with_capacity(pre_arr.len());
    for (i, p) in pre_arr.iter().enumerate() {
        let path = format!("preconditions[{i}]");
        if p.as_object().is_none() {
            return Err(syntax(format!("`{path}` must be an object")));
        }
        let kind = p
            .str("kind")
            .ok_or_else(|| syntax(format!("`{path}.kind` must be a string")))?;
        if !PRECONDITION_KINDS.contains(&kind) {
            return Err(syntax(format!(
                "`{path}.kind` = `{kind}` is not one of attr/edge/entity/view"
            )));
        }
        let negate = match p.get("negate") {
            None | Some(Value::Null) => false,
            Some(Value::Bool(b)) => *b,
            Some(_) => return Err(syntax(format!("`{path}.negate` must be a boolean"))),
        };
        if marked_unmapped(p) {
            unmapped.push(path.clone());
        }
        let mut it = SchemaItem {
            label: format!("pre:{kind}"),
            slots: Vec::new(),
            negate,
        };
        for &(field, fk) in PRECONDITION_FIELDS.iter() {
            read_field(p, &path, field, fk, &mut it, &mut unmapped)?;
        }
        preconditions.push(it);
    }

    let mut effects = Vec::with_capacity(eff_arr.len());
    let mut effect_ops = Vec::with_capacity(eff_arr.len());
    let mut all_observe = true;
    for (i, e) in eff_arr.iter().enumerate() {
        let path = format!("effects[{i}]");
        if e.as_object().is_none() {
            return Err(syntax(format!("`{path}` must be an object")));
        }
        let op = e
            .str("op")
            .ok_or_else(|| syntax(format!("`{path}.op` must be a string")))?;
        let fields = effect_fields(op)
            .ok_or_else(|| syntax(format!("`{path}.op` = `{op}` is not one of the 11 GraphOps")))?;
        if marked_unmapped(e) {
            unmapped.push(path.clone());
        }
        let mut it = SchemaItem {
            label: String::from(op),
            slots: Vec::new(),
            negate: false,
        };
        for &(field, fk) in fields.iter() {
            read_field(e, &path, field, fk, &mut it, &mut unmapped)?;
        }
        let observe = op == "set_view" || (op == "add_edge" && e.str("rel") == Some("observed_by"));
        all_observe = all_observe && observe;
        effect_ops.push(String::from(op));
        effects.push(it);
    }

    // Mirror of `bridge_cgg.py::_is_pure_observe_schema` (`OBSERVE` -> K4.ContextEq).
    let (operator_kind, head) = if !effects.is_empty() && all_observe {
        ("OBSERVE", CombinatorSymbol::K4ContextEq)
    } else {
        ("VERB_ACTION", CombinatorSymbol::K1App)
    };
    match spec.get("operator_kind") {
        None | Some(Value::Null) => {}
        Some(Value::String(s)) if s == operator_kind => {}
        Some(_) => {
            return Err(syntax(format!(
                "`operator_kind` disagrees with the effects (expected `{operator_kind}`)"
            )))
        }
    }
    match spec.get("const_id") {
        None | Some(Value::Null) => {}
        Some(x) if x.as_u64() == Some(u64::from(head.const_id())) => {}
        Some(_) => {
            return Err(syntax(format!(
                "`const_id` disagrees with the effects (expected {})",
                head.const_id()
            )))
        }
    }
    match spec.get("combinator_symbol") {
        None | Some(Value::Null) => {}
        Some(Value::String(s)) if symbol_by_name(s) == Some(head) => {}
        Some(_) => {
            return Err(syntax(format!(
                "`combinator_symbol` disagrees with the effects (expected `{}`)",
                head.symbol_name()
            )))
        }
    }

    Ok(ParsedSchema {
        verb,
        stratum,
        roles,
        anchors,
        preconditions,
        effects,
        effect_ops,
        unmapped,
        operator_kind,
        head,
    })
}

/// Lowers a schema signature onto `CGGExpr` heads whose `ConstId` lowering paths are
/// the ones `Op 12` already exercises (`Core.Root`, `K1.App`, `K3.Meet`, `K6a`).
struct SchemaLowering {
    taint: Taint,
    ids: BTreeSet<u32>,
}

impl SchemaLowering {
    fn mk(&mut self, e: CGGExpr) -> CGGExpr {
        self.ids.insert(e.combinator_symbol().const_id());
        e
    }

    fn leaf(&mut self, name: &str) -> CGGExpr {
        let taint = self.taint.clone();
        self.mk(CGGExpr::Root {
            name: String::from(name),
            taint,
        })
    }

    fn meet_all(&mut self, mut xs: Vec<CGGExpr>) -> Option<CGGExpr> {
        let mut acc = xs.pop()?;
        while let Some(prev) = xs.pop() {
            acc = self.mk(CGGExpr::Meet(Box::new(prev), Box::new(acc)));
        }
        Some(acc)
    }

    /// `K1.App (label) (slot_1 ∧ ... ∧ slot_n)`, negated by `K1.App`-`Not` when asked.
    fn item(&mut self, it: &SchemaItem, mode: AttitudeMode) -> CGGExpr {
        let verb = self.leaf(&it.label);
        let mut leaves = Vec::with_capacity(it.slots.len());
        for s in &it.slots {
            leaves.push(self.leaf(s));
        }
        let target = match self.meet_all(leaves) {
            Some(t) => t,
            None => self.leaf(&it.label),
        };
        let act = self.mk(CGGExpr::ValenceAct {
            mode,
            verb: Box::new(verb),
            target: Box::new(target),
        });
        if it.negate {
            self.mk(CGGExpr::Not(Box::new(act)))
        } else {
            act
        }
    }
}

/// `roles ∧ (preconditions ⇒ effects)`; at `S2` inside a finite `K6a` window, at `S3`
/// over leaves carrying the schema's own offer.
fn lower_verb_schema(p: &ParsedSchema) -> (CGGExpr, BTreeSet<u32>) {
    let taint = match p.stratum {
        Stratum::S3 => Taint::s3_offer(SCHEMA_OFFER_ID),
        _ => Taint::clean_s1(),
    };
    let mut lw = SchemaLowering {
        taint,
        ids: BTreeSet::new(),
    };
    let mut role_leaves = Vec::with_capacity(p.roles.len());
    for r in &p.roles {
        role_leaves.push(lw.leaf(r));
    }
    let role_conj = lw.meet_all(role_leaves);
    let mut pres = Vec::with_capacity(p.preconditions.len());
    for it in &p.preconditions {
        pres.push(lw.item(it, AttitudeMode::Putative));
    }
    let mut effs = Vec::with_capacity(p.effects.len());
    for it in &p.effects {
        effs.push(lw.item(it, AttitudeMode::Causative));
    }
    let pre_conj = lw.meet_all(pres);
    let eff_conj = lw.meet_all(effs);
    let body = match (pre_conj, eff_conj) {
        (Some(a), Some(b)) => Some(lw.mk(CGGExpr::Implies(Box::new(a), Box::new(b)))),
        (a, b) => a.or(b),
    };
    let core = match (role_conj, body) {
        (Some(r), Some(b)) => lw.mk(CGGExpr::Meet(Box::new(r), Box::new(b))),
        (Some(x), None) | (None, Some(x)) => x,
        (None, None) => lw.leaf(&p.verb),
    };
    let expr = if p.stratum == Stratum::S2 {
        lw.mk(CGGExpr::Monitor {
            mon: format!("verb_schema:{}", p.verb),
            horizon: 1,
            inner: Box::new(core),
        })
    } else {
        core
    };
    (expr, lw.ids)
}

/// `Op 13`: verify a `bridge_cgg.verb_schema_to_cgg_spec` dict (raw, or wrapped as
/// `{"spec": {...}, "export_lean": bool}`).
///
/// Returns `Err` only for malformed input (`E-CGG-SYNTAX` / `E-CGG-LIMIT`); every verdict
/// (`SHAPE_AND_TAINT_CHECKED`, `UNDECIDED_UNMAPPED_YET`, `REJECTED_FW2`, `REJECTED_READING_U`,
/// `KERNEL_REJECTED`) is an `Ok` object carrying `ok` and `status`.
pub fn execute_verb_schema_wire_op(v: &Value) -> Result<Value, Diagnostic> {
    if v.as_object().is_none() {
        return Err(syntax("Op 13 input must be a JSON object"));
    }
    let spec = match v.get("spec") {
        Some(s @ Value::Object(_)) => s,
        Some(_) => return Err(syntax("`spec` must be an object")),
        None => v,
    };
    let export_lean = is_true(v.get("export_lean")) || is_true(spec.get("export_lean"));
    check_schema_version(spec)?;
    let p = parse_verb_schema(spec)?;

    let mut out = Value::object(&[
        ("schema_version", Value::from(WIRE_SCHEMA_VERSION)),
        ("overall_certification", Value::from(OVERALL_CERTIFICATION)),
        ("role_retraction", Value::from(ROLE_RETRACTION)),
        ("verb", Value::from(p.verb.as_str())),
        ("stratum", Value::from(p.stratum.as_str())),
        ("operator_kind", Value::from(p.operator_kind)),
        ("const_id", Value::number(p.head.const_id() as usize)),
        ("combinator_symbol", Value::from(p.head.symbol_name())),
        ("roles", str_array(p.roles.iter().map(|s| s.as_str()))),
        ("role_count", Value::number(p.roles.len())),
        ("effect_count", Value::number(p.effects.len())),
        ("precondition_count", Value::number(p.preconditions.len())),
        ("effect_ops", str_array(p.effect_ops.iter().map(|s| s.as_str()))),
        ("lean_anchors", str_array(p.anchors.iter().map(|s| s.as_str()))),
        ("kernel_verified", Value::Bool(false)),
    ]);

    // 1. Firewall 2: an `S3` / `U` schema cannot declare `lean_anchors`
    //    (mirror of `verb_schema_to_cgg_spec`'s `E-FW2-SMUGGLE`).
    if matches!(p.stratum, Stratum::S3 | Stratum::U) && !p.anchors.is_empty() {
        let msg = format!(
            "E-FW2-SMUGGLE: Stratum {} VerbSchema {} cannot declare lean_anchors",
            p.stratum.as_str(),
            py_repr(&p.verb)
        );
        let (code, py_code) = map_fw2_error(&msg);
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_FW2));
        out.insert("error", diag_json(code, &msg));
        out.insert(
            "errors",
            Value::Array(vec![Value::object(&[
                ("code", Value::from(code)),
                ("python_code", Value::from(py_code)),
                ("message", Value::from(msg.as_str())),
            ])]),
        );
        out.insert("error_codes", str_array([code].into_iter()));
        return Ok(out);
    }

    // 2. Rule 2: an unknown or empty slot keeps the schema open; never certified, never erased.
    if !p.unmapped.is_empty() {
        out.insert("ok", Value::Bool(true));
        out.insert("status", Value::from(STATUS_UNMAPPED));
        out.insert("error_codes", Value::Array(Vec::new()));
        out.insert(
            "unmapped_slots",
            str_array(p.unmapped.iter().map(|s| s.as_str())),
        );
        out.insert(
            "rule2",
            Value::from("依然未知: unmapped schema slots are kept as open unknowns; the kernel is not asked to certify them"),
        );
        return Ok(out);
    }

    // 3. An isolated reading [U] schema cannot enter the logical kernel.
    if p.stratum == Stratum::U {
        let msg = "Reading [U] cannot enter logical kernel (E-READ-IMPORT)";
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_READING_U));
        out.insert("error", diag_json("E-CGG-FW2-TAINT", msg));
        out.insert("error_codes", str_array(["E-CGG-FW2-TAINT"].into_iter()));
        return Ok(out);
    }

    // 4. Lower the obligation/effect signature, check it, and verify it in `daoli-kernel`.
    let (expr, lowered_ids) = lower_verb_schema(&p);
    let rep = checker::check(&expr);
    out.insert(
        "lowered_const_ids",
        Value::Array(lowered_ids.iter().map(|&c| Value::number(c as usize)).collect()),
    );
    let mut checker_codes: BTreeSet<&'static str> = BTreeSet::new();
    for d in &rep.errors {
        checker_codes.insert(d.code);
    }
    out.insert(
        "cgg_checker",
        Value::object(&[
            ("ok", Value::Bool(rep.ok)),
            (
                "error_codes",
                Value::Array(rep.errors.iter().map(|d| Value::from(d.code)).collect()),
            ),
        ]),
    );
    if !rep.ok {
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
        if let Some(d) = rep.errors.first() {
            out.insert("error", d.to_json());
        }
        out.insert("error_codes", str_array(checker_codes.into_iter()));
        return Ok(out);
    }

    match kernel_certify(&expr, export_lean) {
        Ok(k) => {
            out.insert("ok", Value::Bool(true));
            out.insert("status", Value::from(STATUS_SHAPE_AND_TAINT_CHECKED));
            out.insert("proved_type", Value::from(PROVED_TYPE_WITNESS));
            out.insert("kernel_verified", Value::Bool(true));
            out.insert("error_codes", Value::Array(Vec::new()));
            out.insert("root_id", Value::number(CONST_COMPILED_WITNESS as usize));
            out.insert("root_eff", taint_effect_json(&k.root_eff));
            out.insert(
                "kernel_stratum",
                Value::from(Stratum::from_kernel(k.root_eff.stratum).as_str()),
            );
            out.insert("dcert_len", Value::number(k.dcert_len));
            out.insert("sha256", Value::from(k.sha256_hex.as_str()));
            out.insert("steps_used", Value::u64_num(k.steps_used));
            match k.lean4 {
                Some(Ok(src)) => out.insert("lean4", Value::from(src)),
                Some(Err(e)) => out.insert("lean4_error", Value::from(e)),
                None => {}
            }
        }
        Err(d) => {
            out.insert("ok", Value::Bool(false));
            out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
            out.insert("error", d.to_json());
            out.insert("error_codes", str_array([d.code].into_iter()));
        }
    }
    Ok(out)
}
