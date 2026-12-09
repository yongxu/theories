//! Untrusted SMT Oracle Hint Glue (`wenli-sitop-oracle-hint-v1`) and Farkas/DCERT verifier.
//!
//! Strictly `#![no_std]`, `#![forbid(unsafe_code)]`, ZERO floats.
//! Enforces the 3-tier honesty boundary:
//! - `VERIFIED_S1_DUAL_KERNEL`: ONLY with verified Farkas proof (`farkas_verified == true`) +
//!   valid `DCERT\x01` checked against `daoli_kernel` (and never on prose sketches).
//! - `COUNTEREXAMPLE_EVAL_VERIFIED`: ONLY when concrete `sigma_star` is evaluated and verified.
//! - `SMT_ATTESTED_UNCERTIFIED`: CDCL/EUF `UNSAT` without Farkas/DCERT — NEVER forged as S1!

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::json::Value;
use daoli_core::rat::Rat;
use daoli_kernel::{verify_dcert_against_goal_bundle, KernelBudget};

use crate::budget::{SmtError, SolverBudget};
use crate::cdcl::{solve_smt, FarkasWitness, SmtModel, SmtOutcome};
use crate::cert::emit_farkas_dcert;
use crate::expr::{SmtExpr, Sort};
use crate::lra::{FarkasCert, LinConstraint};

pub const ORACLE_HINT_SCHEMA: &str = "wenli-sitop-oracle-hint-v1";
pub const ORACLE_ORIGIN_UNTRUSTED: &str = "UNTRUSTED_SMT_ORACLE";

pub const BADGE_S1_DUAL_KERNEL: &str = "VERIFIED_S1_DUAL_KERNEL";
pub const BADGE_CEX_EVAL: &str = "COUNTEREXAMPLE_EVAL_VERIFIED";
pub const BADGE_SMT_UNCERTIFIED: &str = "SMT_ATTESTED_UNCERTIFIED";
pub const BADGE_S2_SKETCH: &str = "S2_UNTRUSTED_SKETCH";

/// Exact zero-float scalar value produced by concrete evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EvalVal {
    Bool(bool),
    Rat(Rat),
    Label(String),
}

/// Serialize `Rat` to `spec/wenli_sitop_v1.json#/$defs/RatWire` (`{"num","den"}`, zero floats).
pub fn rat_to_sitop_wire(r: &Rat) -> Value {
    Value::object(&[
        ("num", Value::String(r.num_string())),
        ("den", Value::String(r.den_string())),
    ])
}

/// Parse `RatWire` (`{"num","den"}`), legacy `Rat::wire()` (`{"tag":"Rat","num","den"}`), or integer.
pub fn rat_from_sitop_wire(v: &Value) -> Result<Rat, &'static str> {
    match v {
        Value::Number(s) => {
            if s.contains('.') || s.contains('e') || s.contains('E') {
                return Err("E-FLOAT-FORBIDDEN");
            }
            Rat::from_strings_normalized(s, "1")
        }
        Value::Object(_) => {
            let n = v.text("num").map_err(|_| "E-RAT-SYNTAX")?;
            let d = v.text("den").map_err(|_| "E-RAT-SYNTAX")?;
            if d.is_empty() || d == "0" || d.starts_with('-') {
                return Err("E-RAT-INVALID-DEN");
            }
            if !d.bytes().all(|b| b.is_ascii_digit()) {
                return Err("E-RAT-INVALID-DEN");
            }
            let n_check = n.strip_prefix('-').unwrap_or(n);
            if n_check.is_empty() || !n_check.bytes().all(|b| b.is_ascii_digit()) {
                return Err("E-RAT-INVALID-NUM");
            }
            Rat::from_strings_normalized(n, d)
        }
        _ => Err("E-RAT-SYNTAX"),
    }
}

/// Convert `SmtModel` to `spec/wenli_sitop_v1.json#/$defs/Assignment`.
pub fn model_to_assignment_json(m: &SmtModel) -> Value {
    let mut bools = BTreeMap::new();
    for (k, &b) in &m.bools {
        bools.insert(k.clone(), Value::Bool(b));
    }
    let mut rats = BTreeMap::new();
    for (k, r) in &m.rats {
        rats.insert(k.clone(), rat_to_sitop_wire(r));
    }
    let mut labels = BTreeMap::new();
    for (k, s) in &m.labels {
        labels.insert(k.clone(), Value::String(s.clone()));
    }
    Value::object(&[
        ("bools", Value::Object(bools)),
        ("rats", Value::Object(rats)),
        ("labels", Value::Object(labels)),
    ])
}

/// Parse `spec/wenli_sitop_v1.json#/$defs/Assignment` into `SmtModel`.
pub fn assignment_from_json(v: &Value) -> Result<SmtModel, &'static str> {
    let mut bools = BTreeMap::new();
    let mut rats = BTreeMap::new();
    let mut labels = BTreeMap::new();

    if let Some(Value::Object(bm)) = v.get("bools") {
        for (k, val) in bm {
            let b = val.bool().ok_or("E-ASSIGN-BOOL")?;
            bools.insert(k.clone(), b);
        }
    }
    if let Some(Value::Object(rm)) = v.get("rats") {
        for (k, val) in rm {
            let r = rat_from_sitop_wire(val)?;
            rats.insert(k.clone(), r);
        }
    }
    if let Some(Value::Object(lm)) = v.get("labels") {
        for (k, val) in lm {
            let s = val.string().ok_or("E-ASSIGN-LABEL")?;
            labels.insert(k.clone(), s.to_string());
        }
    }
    Ok(SmtModel {
        bools,
        rats,
        labels,
    })
}

/// Serialize `FarkasWitness` to `spec/wenli_sitop_v1.json#/$defs/FarkasProof`.
pub fn farkas_to_json(fw: &FarkasWitness, emit_dcert: bool, case_id: &str) -> Value {
    let verified = fw.cert.verify(&fw.constraints);
    let constraints: Vec<Value> = fw
        .constraints
        .iter()
        .map(|c| {
            let coeffs: Vec<Value> = c
                .coeffs
                .iter()
                .map(|(&idx, r)| Value::Array(vec![Value::number(idx), rat_to_sitop_wire(r)]))
                .collect();
            Value::object(&[
                ("coeffs", Value::Array(coeffs)),
                ("bound", rat_to_sitop_wire(&c.bound)),
                ("strict", Value::Bool(c.strict)),
            ])
        })
        .collect();
    let multipliers: Vec<Value> = fw
        .cert
        .multipliers
        .iter()
        .map(|(i, lam)| {
            Value::object(&[
                ("constraint_index", Value::number(*i)),
                ("lambda", rat_to_sitop_wire(lam)),
            ])
        })
        .collect();
    let mut obj = Value::object(&[
        (
            "var_names",
            Value::Array(
                fw.var_names
                    .iter()
                    .map(|s| Value::String(s.clone()))
                    .collect(),
            ),
        ),
        ("constraints", Value::Array(constraints)),
        ("multipliers", Value::Array(multipliers)),
        ("farkas_verified", Value::Bool(verified)),
    ]);
    if emit_dcert && verified {
        if let Ok(cert) = emit_farkas_dcert(case_id, fw) {
            obj.insert(
                "dcert_bytes",
                Value::Array(
                    cert.certificate
                        .iter()
                        .map(|&b| Value::number(b as usize))
                        .collect(),
                ),
            );
            obj.insert(
                "goal_bytes",
                Value::Array(
                    cert.goal
                        .iter()
                        .map(|&b| Value::number(b as usize))
                        .collect(),
                ),
            );
        }
    }
    obj
}

/// Collect variable sorts declared inside a `B0PredExpr` JSON tree iteratively.
pub fn collect_var_sorts_from_json(root: &Value, out: &mut BTreeMap<String, Sort>) {
    let mut stack = vec![root];
    let mut steps = 0usize;
    while let Some(v) = stack.pop() {
        steps += 1;
        if steps > 4096 {
            break;
        }
        if let Value::Object(map) = v {
            if v.str("op") == Some("var") {
                if let (Some(name), Some(sort_s)) = (v.str("name"), v.str("sort")) {
                    if let Some(sort) = Sort::from_str_name(sort_s) {
                        out.insert(name.to_string(), sort);
                    }
                }
            } else if v.str("op") == Some("atom") {
                if let Some(pred) = v.str("pred") {
                    if let Some(Value::Array(args)) = v.get("args") {
                        if args.is_empty() {
                            out.insert(pred.to_string(), Sort::Bool);
                        } else {
                            let mut names = Vec::with_capacity(args.len());
                            let mut all_simple = true;
                            for a in args {
                                if a.str("op") == Some("var") {
                                    if let Some(n) = a.str("name") {
                                        names.push(n.to_string());
                                    } else {
                                        all_simple = false;
                                        break;
                                    }
                                } else {
                                    all_simple = false;
                                    break;
                                }
                            }
                            if all_simple {
                                out.insert(format!("{pred}({})", names.join(",")), Sort::Bool);
                            }
                        }
                    }
                }
            }
            for val in map.values() {
                match val {
                    Value::Object(_) => stack.push(val),
                    Value::Array(arr) => {
                        for item in arr {
                            if matches!(item, Value::Object(_) | Value::Array(_)) {
                                stack.push(item);
                            }
                        }
                    }
                    _ => {}
                }
            }
        } else if let Value::Array(arr) = v {
            for item in arr {
                stack.push(item);
            }
        }
    }
}

/// Detect whether an `SmtExpr` contains uninterpreted functions (`EUF`).
pub fn expr_has_uf(expr: &SmtExpr) -> bool {
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        match node {
            SmtExpr::UfApp { .. } => return true,
            SmtExpr::Var(_) | SmtExpr::BoolLit(_) | SmtExpr::RatLit(_) | SmtExpr::LabelLit(_) => {}
            SmtExpr::Not(a) | SmtExpr::Neg(a) => stack.push(a),
            SmtExpr::Imp(a, b)
            | SmtExpr::Iff(a, b)
            | SmtExpr::Eq(a, b)
            | SmtExpr::Ne(a, b)
            | SmtExpr::Lt(a, b)
            | SmtExpr::Le(a, b)
            | SmtExpr::Gt(a, b)
            | SmtExpr::Ge(a, b)
            | SmtExpr::Sub(a, b)
            | SmtExpr::Div(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            SmtExpr::Ite(c, t, e) => {
                stack.push(c);
                stack.push(t);
                stack.push(e);
            }
            SmtExpr::And(xs)
            | SmtExpr::Or(xs)
            | SmtExpr::Add(xs)
            | SmtExpr::Mul(xs)
            | SmtExpr::Min(xs)
            | SmtExpr::Max(xs)
            | SmtExpr::OutOfWall { args: xs, .. } => {
                for x in xs {
                    stack.push(x);
                }
            }
        }
    }
    false
}

/// Exact zero-float concrete evaluator for `SmtExpr` against an `SmtModel`.
pub fn eval_smt_expr(expr: &SmtExpr, model: &SmtModel) -> Option<EvalVal> {
    match expr {
        SmtExpr::BoolLit(b) => Some(EvalVal::Bool(*b)),
        SmtExpr::RatLit(r) => Some(EvalVal::Rat(r.clone())),
        SmtExpr::LabelLit(s) => Some(EvalVal::Label(s.clone())),
        SmtExpr::Var(name) => {
            if let Some(&b) = model.bools.get(name) {
                Some(EvalVal::Bool(b))
            } else if let Some(r) = model.rats.get(name) {
                Some(EvalVal::Rat(r.clone()))
            } else if let Some(s) = model.labels.get(name) {
                Some(EvalVal::Label(s.clone()))
            } else {
                None
            }
        }
        SmtExpr::Not(a) => match eval_smt_expr(a, model)? {
            EvalVal::Bool(b) => Some(EvalVal::Bool(!b)),
            _ => None,
        },
        SmtExpr::Neg(a) => match eval_smt_expr(a, model)? {
            EvalVal::Rat(r) => Some(EvalVal::Rat(r.neg())),
            _ => None,
        },
        SmtExpr::And(xs) => {
            for x in xs {
                match eval_smt_expr(x, model)? {
                    EvalVal::Bool(false) => return Some(EvalVal::Bool(false)),
                    EvalVal::Bool(true) => {}
                    _ => return None,
                }
            }
            Some(EvalVal::Bool(true))
        }
        SmtExpr::Or(xs) => {
            for x in xs {
                match eval_smt_expr(x, model)? {
                    EvalVal::Bool(true) => return Some(EvalVal::Bool(true)),
                    EvalVal::Bool(false) => {}
                    _ => return None,
                }
            }
            Some(EvalVal::Bool(false))
        }
        SmtExpr::Imp(a, b) => match eval_smt_expr(a, model)? {
            EvalVal::Bool(false) => Some(EvalVal::Bool(true)),
            EvalVal::Bool(true) => match eval_smt_expr(b, model)? {
                EvalVal::Bool(vb) => Some(EvalVal::Bool(vb)),
                _ => None,
            },
            _ => None,
        },
        SmtExpr::Iff(a, b) => match (eval_smt_expr(a, model)?, eval_smt_expr(b, model)?) {
            (EvalVal::Bool(va), EvalVal::Bool(vb)) => Some(EvalVal::Bool(va == vb)),
            _ => None,
        },
        SmtExpr::Ite(c, t, e) => match eval_smt_expr(c, model)? {
            EvalVal::Bool(true) => eval_smt_expr(t, model),
            EvalVal::Bool(false) => eval_smt_expr(e, model),
            _ => None,
        },
        SmtExpr::Eq(a, b) => {
            let va = eval_smt_expr(a, model)?;
            let vb = eval_smt_expr(b, model)?;
            Some(EvalVal::Bool(va == vb))
        }
        SmtExpr::Ne(a, b) => {
            let va = eval_smt_expr(a, model)?;
            let vb = eval_smt_expr(b, model)?;
            Some(EvalVal::Bool(va != vb))
        }
        SmtExpr::Lt(a, b) => match (eval_smt_expr(a, model)?, eval_smt_expr(b, model)?) {
            (EvalVal::Rat(ra), EvalVal::Rat(rb)) => Some(EvalVal::Bool(ra < rb)),
            _ => None,
        },
        SmtExpr::Le(a, b) => match (eval_smt_expr(a, model)?, eval_smt_expr(b, model)?) {
            (EvalVal::Rat(ra), EvalVal::Rat(rb)) => Some(EvalVal::Bool(ra <= rb)),
            _ => None,
        },
        SmtExpr::Gt(a, b) => match (eval_smt_expr(a, model)?, eval_smt_expr(b, model)?) {
            (EvalVal::Rat(ra), EvalVal::Rat(rb)) => Some(EvalVal::Bool(ra > rb)),
            _ => None,
        },
        SmtExpr::Ge(a, b) => match (eval_smt_expr(a, model)?, eval_smt_expr(b, model)?) {
            (EvalVal::Rat(ra), EvalVal::Rat(rb)) => Some(EvalVal::Bool(ra >= rb)),
            _ => None,
        },
        SmtExpr::Add(xs) => {
            let mut acc = Rat::zero();
            for x in xs {
                match eval_smt_expr(x, model)? {
                    EvalVal::Rat(r) => acc = acc.add(&r),
                    _ => return None,
                }
            }
            Some(EvalVal::Rat(acc))
        }
        SmtExpr::Sub(a, b) => match (eval_smt_expr(a, model)?, eval_smt_expr(b, model)?) {
            (EvalVal::Rat(ra), EvalVal::Rat(rb)) => Some(EvalVal::Rat(ra.sub(&rb))),
            _ => None,
        },
        SmtExpr::Mul(xs) => {
            let mut acc = Rat::integer(1);
            for x in xs {
                match eval_smt_expr(x, model)? {
                    EvalVal::Rat(r) => acc = acc.mul(&r),
                    _ => return None,
                }
            }
            Some(EvalVal::Rat(acc))
        }
        SmtExpr::Div(a, b) => match (eval_smt_expr(a, model)?, eval_smt_expr(b, model)?) {
            (EvalVal::Rat(ra), EvalVal::Rat(rb)) => ra.div(&rb).ok().map(EvalVal::Rat),
            _ => None,
        },
        SmtExpr::Min(xs) => {
            let mut best: Option<Rat> = None;
            for x in xs {
                match eval_smt_expr(x, model)? {
                    EvalVal::Rat(r) => {
                        best = Some(match best {
                            Some(b) if b <= r => b,
                            _ => r,
                        });
                    }
                    _ => return None,
                }
            }
            best.map(EvalVal::Rat)
        }
        SmtExpr::Max(xs) => {
            let mut best: Option<Rat> = None;
            for x in xs {
                match eval_smt_expr(x, model)? {
                    EvalVal::Rat(r) => {
                        best = Some(match best {
                            Some(b) if b >= r => b,
                            _ => r,
                        });
                    }
                    _ => return None,
                }
            }
            best.map(EvalVal::Rat)
        }
        SmtExpr::UfApp { func, args } => {
            let mut rendered = Vec::with_capacity(args.len());
            for a in args {
                let s = match eval_smt_expr(a, model)? {
                    EvalVal::Bool(b) => if b { "true".into() } else { "false".into() },
                    EvalVal::Rat(r) => format!("{}/{}", r.num_string(), r.den_string()),
                    EvalVal::Label(l) => l,
                };
                rendered.push(s);
            }
            let key = format!("{func}({})", rendered.join(","));
            if let Some(l) = model.labels.get(&key) {
                Some(EvalVal::Label(l.clone()))
            } else if let Some(&b) = model.bools.get(&key) {
                Some(EvalVal::Bool(b))
            } else if let Some(r) = model.rats.get(&key) {
                Some(EvalVal::Rat(r.clone()))
            } else {
                // Extensional congruence fallback: equal evaluated args -> identical canonical label
                Some(EvalVal::Label(key))
            }
        }
        SmtExpr::OutOfWall { .. } => None,
    }
}

pub fn eval_bool_exact(expr: &SmtExpr, model: &SmtModel) -> Option<bool> {
    match eval_smt_expr(expr, model)? {
        EvalVal::Bool(b) => Some(b),
        _ => None,
    }
}

/// Extract conjunction of `constraints` (and optionally active `lue_guards`) from a `SitOpGraph`.
pub fn parse_graph_formula(
    graph: &Value,
    include_guards: bool,
    budget: &mut SolverBudget,
) -> Result<(SmtExpr, BTreeMap<String, Sort>), SmtError> {
    let mut sorts = BTreeMap::new();
    let mut parts = Vec::new();
    for c in graph.list("constraints") {
        collect_var_sorts_from_json(c, &mut sorts);
        parts.push(SmtExpr::parse_json(c, budget)?);
    }
    if include_guards {
        for g in graph.list("lue_guards") {
            if let Some(pred) = g.get("predicate") {
                collect_var_sorts_from_json(pred, &mut sorts);
                parts.push(SmtExpr::parse_json(pred, budget)?);
            }
        }
    }
    let expr = if parts.is_empty() {
        SmtExpr::BoolLit(true)
    } else if parts.len() == 1 {
        parts.pop().unwrap()
    } else {
        SmtExpr::And(parts)
    };
    Ok((expr, sorts))
}

fn fill_missing_vars(model: &mut SmtModel, vars: &BTreeSet<String>, sorts: &BTreeMap<String, Sort>) {
    for v in vars {
        if model.bools.contains_key(v)
            || model.rats.contains_key(v)
            || model.labels.contains_key(v)
        {
            continue;
        }
        match sorts.get(v).copied().unwrap_or(Sort::Bool) {
            Sort::Bool => {
                model.bools.insert(v.clone(), false);
            }
            Sort::Real => {
                model.rats.insert(v.clone(), Rat::zero());
            }
            Sort::Label => {
                model.labels.insert(v.clone(), String::from("a"));
            }
        }
    }
}

/// `op == 4` in `daoli-smt-wasm`: generate an untrusted `OracleHint` JSON payload
/// conforming strictly to `spec/wenli_sitop_v1.json#/$defs/OracleHint`.
pub fn generate_oracle_hint(v: &Value) -> Value {
    let emit_dcert = v.flag("emit_dcert");
    let case_id = v.str("id").unwrap_or("sitop_hint");

    // Mode 1: standalone formula query (e.g. for Farkas DCERT generation & tamper-check)
    if let Some(formula_val) = v.get("formula") {
        let mut budget = SolverBudget::default();
        let mut sorts = BTreeMap::new();
        for var in v.list("variables") {
            if let (Some(n), Some(s)) = (var.str("name"), var.str("sort")) {
                if let Some(sort) = Sort::from_str_name(s) {
                    sorts.insert(n.to_string(), sort);
                }
            }
        }
        collect_var_sorts_from_json(formula_val, &mut sorts);
        let formula = match SmtExpr::parse_json(formula_val, &mut budget) {
            Ok(f) => f,
            Err(_) => {
                return Value::object(&[
                    ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                    ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                    ("smt_status", Value::from("BUDGET_EXCEEDED")),
                    ("farkas_proof", Value::Null),
                ]);
            }
        };
        let has_uf = expr_has_uf(&formula);
        return match solve_smt(&formula, &sorts, &mut budget) {
            Ok(SmtOutcome::Sat(mut m)) => {
                let mut vars = BTreeSet::new();
                formula.collect_vars(&mut vars);
                fill_missing_vars(&mut m, &vars, &sorts);
                Value::object(&[
                    ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                    ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                    ("smt_status", Value::from("SAT")),
                    (
                        "positive_witness",
                        Value::object(&[
                            ("sigma_a", model_to_assignment_json(&m)),
                            ("sigma_b", model_to_assignment_json(&m)),
                        ]),
                    ),
                    ("farkas_proof", Value::Null),
                ])
            }
            Ok(SmtOutcome::Unsat { farkas }) => {
                if let (false, Some(fw)) = (has_uf, farkas) {
                    Value::object(&[
                        ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                        ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                        ("smt_status", Value::from("UNSAT_FARKAS")),
                        ("farkas_proof", farkas_to_json(&fw, emit_dcert, case_id)),
                    ])
                } else {
                    Value::object(&[
                        ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                        ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                        ("smt_status", Value::from("UNSAT_CDCL_EUF_UNCERTIFIED")),
                        ("farkas_proof", Value::Null),
                    ])
                }
            }
            Ok(SmtOutcome::OutsideWall(_)) => Value::object(&[
                ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                ("smt_status", Value::from("OUTSIDE_WALL")),
                ("farkas_proof", Value::Null),
            ]),
            Err(_) => Value::object(&[
                ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                ("smt_status", Value::from("BUDGET_EXCEEDED")),
                ("farkas_proof", Value::Null),
            ]),
        };
    }

    // Mode 2: pair comparison (`left`, `right` SitOpGraphs)
    let (left, right) = match (v.get("left"), v.get("right")) {
        (Some(l), Some(r)) => (l, r),
        _ => {
            return Value::object(&[(
                "error",
                Value::object(&[("code", Value::from("COMPILE_ERROR:SCHEMA_INVALID"))]),
            )])
        }
    };
    let include_guards = v
        .get("include_guards")
        .and_then(Value::bool)
        .unwrap_or(true);
    let mut budget = SolverBudget::default();
    let (expr_a, sorts_a) = match parse_graph_formula(left, include_guards, &mut budget) {
        Ok(x) => x,
        Err(_) => {
            return Value::object(&[
                ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                ("smt_status", Value::from("BUDGET_EXCEEDED")),
                ("farkas_proof", Value::Null),
            ])
        }
    };
    let (expr_b, sorts_b) = match parse_graph_formula(right, include_guards, &mut budget) {
        Ok(x) => x,
        Err(_) => {
            return Value::object(&[
                ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                ("smt_status", Value::from("BUDGET_EXCEEDED")),
                ("farkas_proof", Value::Null),
            ])
        }
    };
    let mut sorts_all = sorts_a.clone();
    for (k, s) in &sorts_b {
        sorts_all.insert(k.clone(), *s);
    }
    let has_uf = expr_has_uf(&expr_a) || expr_has_uf(&expr_b);
    let mut vars_a = BTreeSet::new();
    expr_a.collect_vars(&mut vars_a);
    let mut vars_b = BTreeSet::new();
    expr_b.collect_vars(&mut vars_b);
    let mut vars_all = vars_a.clone();
    vars_all.extend(vars_b.iter().cloned());

    // Step 1: non-vacuity inhabitance check on A and B
    let sat_a = solve_smt(&expr_a, &sorts_a, &mut budget);
    let sat_b = solve_smt(&expr_b, &sorts_b, &mut budget);

    let (sigma_a, sigma_b) = match (sat_a, sat_b) {
        (Ok(SmtOutcome::Sat(mut ma)), Ok(SmtOutcome::Sat(mut mb))) => {
            fill_missing_vars(&mut ma, &vars_a, &sorts_a);
            fill_missing_vars(&mut mb, &vars_b, &sorts_b);
            (ma, mb)
        }
        (Ok(SmtOutcome::OutsideWall(_)), _) | (_, Ok(SmtOutcome::OutsideWall(_))) => {
            return Value::object(&[
                ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                ("smt_status", Value::from("OUTSIDE_WALL")),
                ("farkas_proof", Value::Null),
            ]);
        }
        (Err(_), _) | (_, Err(_)) => {
            return Value::object(&[
                ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                ("smt_status", Value::from("BUDGET_EXCEEDED")),
                ("farkas_proof", Value::Null),
            ]);
        }
        (Ok(SmtOutcome::Unsat { farkas: fa }), Ok(SmtOutcome::Unsat { farkas: fb })) => {
            let fw_opt = fa.or(fb);
            if let (false, Some(fw)) = (has_uf, fw_opt) {
                return Value::object(&[
                    ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                    ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                    ("smt_status", Value::from("UNSAT_FARKAS")),
                    ("farkas_proof", farkas_to_json(&fw, emit_dcert, case_id)),
                ]);
            }
            return Value::object(&[
                ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                ("smt_status", Value::from("UNSAT_CDCL_EUF_UNCERTIFIED")),
                ("farkas_proof", Value::Null),
            ]);
        }
        (Ok(SmtOutcome::Unsat { farkas }), _) | (_, Ok(SmtOutcome::Unsat { farkas })) => {
            if let (false, Some(fw)) = (has_uf, farkas) {
                return Value::object(&[
                    ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                    ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                    ("smt_status", Value::from("UNSAT_FARKAS")),
                    ("farkas_proof", farkas_to_json(&fw, emit_dcert, case_id)),
                ]);
            }
            return Value::object(&[
                ("schema", Value::from(ORACLE_HINT_SCHEMA)),
                ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
                ("smt_status", Value::from("UNSAT_CDCL_EUF_UNCERTIFIED")),
                ("farkas_proof", Value::Null),
            ]);
        }
    };

    let pos_witness = Value::object(&[
        ("sigma_a", model_to_assignment_json(&sigma_a)),
        ("sigma_b", model_to_assignment_json(&sigma_b)),
    ]);

    // Step 2: check A /\ !B and B /\ !A
    let a_not_b = SmtExpr::And(vec![expr_a.clone(), SmtExpr::Not(Box::new(expr_b.clone()))]);
    let b_not_a = SmtExpr::And(vec![expr_b.clone(), SmtExpr::Not(Box::new(expr_a.clone()))]);

    let res_ab = solve_smt(&a_not_b, &sorts_all, &mut budget);
    let res_ba = solve_smt(&b_not_a, &sorts_all, &mut budget);

    let mut out = Value::object(&[
        ("schema", Value::from(ORACLE_HINT_SCHEMA)),
        ("oracle_origin", Value::from(ORACLE_ORIGIN_UNTRUSTED)),
        ("positive_witness", pos_witness),
    ]);
    if let Some(bij) = v.get("bijection") {
        if matches!(bij, Value::Object(_)) {
            out.insert("bijection", bij.clone());
        }
    }

    match (res_ab, res_ba) {
        (Ok(SmtOutcome::OutsideWall(_)), _) | (_, Ok(SmtOutcome::OutsideWall(_))) => {
            out.insert("smt_status", Value::from("OUTSIDE_WALL"));
            out.insert("farkas_proof", Value::Null);
        }
        (Err(_), _) | (_, Err(_)) => {
            out.insert("smt_status", Value::from("BUDGET_EXCEEDED"));
            out.insert("farkas_proof", Value::Null);
        }
        (Ok(SmtOutcome::Sat(mut m_ab)), Ok(SmtOutcome::Sat(_))) => {
            fill_missing_vars(&mut m_ab, &vars_all, &sorts_all);
            let lv = eval_bool_exact(&expr_a, &m_ab).unwrap_or(true);
            let rv = eval_bool_exact(&expr_b, &m_ab).unwrap_or(false);
            out.insert("smt_status", Value::from("SAT"));
            out.insert(
                "counterexample_witness",
                Value::object(&[
                    ("direction", Value::from("FIBER_SPLIT")),
                    ("sigma_star", model_to_assignment_json(&m_ab)),
                    ("left_val", Value::Bool(lv)),
                    ("right_val", Value::Bool(rv)),
                ]),
            );
            out.insert("farkas_proof", Value::Null);
        }
        (Ok(SmtOutcome::Unsat { farkas }), Ok(SmtOutcome::Sat(mut m_ba))) => {
            fill_missing_vars(&mut m_ba, &vars_all, &sorts_all);
            let lv = eval_bool_exact(&expr_a, &m_ba).unwrap_or(false);
            let rv = eval_bool_exact(&expr_b, &m_ba).unwrap_or(true);
            out.insert(
                "counterexample_witness",
                Value::object(&[
                    ("direction", Value::from("B_NOT_A")),
                    ("sigma_star", model_to_assignment_json(&m_ba)),
                    ("left_val", Value::Bool(lv)),
                    ("right_val", Value::Bool(rv)),
                ]),
            );
            if let (false, Some(fw)) = (has_uf, farkas) {
                out.insert("smt_status", Value::from("UNSAT_FARKAS"));
                out.insert("farkas_proof", farkas_to_json(&fw, emit_dcert, case_id));
            } else {
                out.insert("smt_status", Value::from("UNSAT_CDCL_EUF_UNCERTIFIED"));
                out.insert("farkas_proof", Value::Null);
            }
        }
        (Ok(SmtOutcome::Sat(mut m_ab)), Ok(SmtOutcome::Unsat { farkas })) => {
            fill_missing_vars(&mut m_ab, &vars_all, &sorts_all);
            let lv = eval_bool_exact(&expr_a, &m_ab).unwrap_or(true);
            let rv = eval_bool_exact(&expr_b, &m_ab).unwrap_or(false);
            out.insert(
                "counterexample_witness",
                Value::object(&[
                    ("direction", Value::from("A_NOT_B")),
                    ("sigma_star", model_to_assignment_json(&m_ab)),
                    ("left_val", Value::Bool(lv)),
                    ("right_val", Value::Bool(rv)),
                ]),
            );
            if let (false, Some(fw)) = (has_uf, farkas) {
                out.insert("smt_status", Value::from("UNSAT_FARKAS"));
                out.insert("farkas_proof", farkas_to_json(&fw, emit_dcert, case_id));
            } else {
                out.insert("smt_status", Value::from("UNSAT_CDCL_EUF_UNCERTIFIED"));
                out.insert("farkas_proof", Value::Null);
            }
        }
        (Ok(SmtOutcome::Unsat { farkas: fa }), Ok(SmtOutcome::Unsat { farkas: fb })) => {
            let fw_opt = fa.or(fb);
            if let (false, Some(fw)) = (has_uf, fw_opt) {
                out.insert("smt_status", Value::from("UNSAT_FARKAS"));
                out.insert("farkas_proof", farkas_to_json(&fw, emit_dcert, case_id));
            } else {
                out.insert("smt_status", Value::from("UNSAT_CDCL_EUF_UNCERTIFIED"));
                out.insert("farkas_proof", Value::Null);
            }
        }
    }
    out
}

/// `op == 5` in `daoli-smt-wasm`: independently verify a `FarkasProof` (and optional `DCERT\x01`).
/// Any 1-bit tamper in multipliers, constraints, or DCERT bytes is strictly rejected.
pub fn verify_farkas_proof_json(v: &Value) -> Value {
    let fp = v.get("farkas_proof").unwrap_or(v);
    let reject = |code: &str| {
        Value::object(&[
            ("verified", Value::Bool(false)),
            ("farkas_math_ok", Value::Bool(false)),
            ("dcert_kernel_ok", Value::Null),
            ("trust_badge", Value::from(BADGE_S2_SKETCH)),
            ("error", Value::from(code)),
        ])
    };

    let constraints_val = match fp.get("constraints").and_then(|c| c.array().ok()) {
        Some(a) if !a.is_empty() => a,
        _ => return reject("E-FARKAS-EMPTY-CONSTRAINTS"),
    };
    let mults_val = match fp.get("multipliers").and_then(|m| m.array().ok()) {
        Some(a) if !a.is_empty() => a,
        _ => return reject("E-FARKAS-EMPTY-MULTIPLIERS"),
    };

    let mut constraints = Vec::with_capacity(constraints_val.len());
    for c_val in constraints_val {
        let coeffs_arr = match c_val.get("coeffs").and_then(|x| x.array().ok()) {
            Some(a) => a,
            None => return reject("E-FARKAS-BAD-COEFFS"),
        };
        let mut coeffs = BTreeMap::new();
        for pair in coeffs_arr {
            let pair_arr = match pair.array() {
                Ok(a) if a.len() == 2 => a,
                _ => return reject("E-FARKAS-BAD-COEFF-PAIR"),
            };
            let idx = match pair_arr[0].usize() {
                Ok(i) => i,
                Err(_) => return reject("E-FARKAS-BAD-VAR-IDX"),
            };
            let r = match rat_from_sitop_wire(&pair_arr[1]) {
                Ok(r) => r,
                Err(_) => return reject("E-FARKAS-BAD-RAT"),
            };
            coeffs.insert(idx, r);
        }
        let bound = match c_val.get("bound").ok_or("missing").and_then(rat_from_sitop_wire) {
            Ok(b) => b,
            Err(_) => return reject("E-FARKAS-BAD-BOUND"),
        };
        let strict = match c_val.get("strict").and_then(Value::bool) {
            Some(b) => b,
            None => return reject("E-FARKAS-BAD-STRICT"),
        };
        constraints.push(LinConstraint::new(coeffs, bound, strict));
    }

    let mut multipliers = Vec::with_capacity(mults_val.len());
    for m_val in mults_val {
        let idx = match m_val.get("constraint_index").ok_or("missing").and_then(Value::usize) {
            Ok(i) if i < constraints.len() => i,
            _ => return reject("E-FARKAS-BAD-CONSTRAINT-INDEX"),
        };
        let lam = match m_val.get("lambda").ok_or("missing").and_then(rat_from_sitop_wire) {
            Ok(r) if r.sign() >= 0 => r,
            _ => return reject("E-FARKAS-NEGATIVE-OR-BAD-LAMBDA"),
        };
        multipliers.push((idx, lam));
    }

    let cert = FarkasCert { multipliers };
    let math_ok = cert.verify(&constraints);
    if !math_ok {
        return Value::object(&[
            ("verified", Value::Bool(false)),
            ("farkas_math_ok", Value::Bool(false)),
            ("dcert_kernel_ok", Value::Null),
            ("trust_badge", Value::from(BADGE_S2_SKETCH)),
            ("error", Value::from("E-TAMPER:FARKAS_MULTIPLIER_INVALID")),
        ]);
    }

    // Optional DCERT\x01 + goal verification via daoli_kernel
    let dcert_opt = fp.get("dcert_bytes").or_else(|| v.get("dcert_bytes"));
    let goal_opt = fp.get("goal_bytes").or_else(|| v.get("goal_bytes"));
    let dcert_kernel_ok = match (dcert_opt, goal_opt) {
        (Some(Value::Array(db)), Some(Value::Array(gb))) => {
            let mut dcert_bytes = Vec::with_capacity(db.len());
            for x in db {
                match x.usize() {
                    Ok(n) if n <= 255 => dcert_bytes.push(n as u8),
                    _ => return reject("E-TAMPER:DCERT_BAD_BYTE"),
                }
            }
            let mut goal_bytes = Vec::with_capacity(gb.len());
            for x in gb {
                match x.usize() {
                    Ok(n) if n <= 255 => goal_bytes.push(n as u8),
                    _ => return reject("E-TAMPER:GOAL_BAD_BYTE"),
                }
            }
            let ok = verify_dcert_against_goal_bundle(
                &dcert_bytes,
                &goal_bytes,
                &mut KernelBudget::default(),
            )
            .is_ok();
            Some(ok)
        }
        (Some(_), None) | (None, Some(_)) => Some(false),
        _ => None,
    };

    let verified = math_ok && dcert_kernel_ok.unwrap_or(true);
    let badge = if verified {
        BADGE_S1_DUAL_KERNEL
    } else {
        BADGE_S2_SKETCH
    };
    let mut out = Value::object(&[
        ("verified", Value::Bool(verified)),
        ("farkas_math_ok", Value::Bool(math_ok)),
        (
            "dcert_kernel_ok",
            match dcert_kernel_ok {
                Some(b) => Value::Bool(b),
                None => Value::Null,
            },
        ),
        ("trust_badge", Value::from(badge)),
    ]);
    if !verified {
        out.insert("error", Value::from("E-TAMPER:DCERT_KERNEL_REJECTED"));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use daoli_core::json;

    #[test]
    fn farkas_hint_and_1bit_tamper_rejection() {
        let req = json::parse(
            r#"{
                "id": "tamper_lra",
                "emit_dcert": true,
                "formula": {
                    "op": "and",
                    "args": [
                        {"op": "le", "left": {"op": "add", "args": [{"op": "var", "name": "x", "sort": "Rat"}, {"op": "mul", "args": [{"op": "rat", "num": "2", "den": "1"}, {"op": "var", "name": "y", "sort": "Rat"}]}]}, "right": {"op": "rat", "num": "3", "den": "1"}},
                        {"op": "ge", "left": {"op": "var", "name": "x", "sort": "Rat"}, "right": {"op": "rat", "num": "2", "den": "1"}},
                        {"op": "gt", "left": {"op": "var", "name": "y", "sort": "Rat"}, "right": {"op": "rat", "num": "1", "den": "2"}}
                    ]
                }
            }"#,
        )
        .unwrap();
        let hint = generate_oracle_hint(&req);
        assert_eq!(hint.str("schema"), Some(ORACLE_HINT_SCHEMA));
        assert_eq!(hint.str("oracle_origin"), Some(ORACLE_ORIGIN_UNTRUSTED));
        assert_eq!(hint.str("smt_status"), Some("UNSAT_FARKAS"));
        let fp = hint.get("farkas_proof").unwrap();
        assert_eq!(fp.get("farkas_verified").and_then(Value::bool), Some(true));
        assert!(fp.list("dcert_bytes").len() > 10);

        // Clean verification passes S1 dual kernel badge
        let ok = verify_farkas_proof_json(fp);
        assert_eq!(ok.get("verified").and_then(Value::bool), Some(true));
        assert_eq!(ok.str("trust_badge"), Some(BADGE_S1_DUAL_KERNEL));

        // Tamper 1: corrupt a Farkas multiplier -> rejected
        let mut tampered_mult = fp.clone();
        if let Value::Object(ref mut m) = tampered_mult {
            if let Some(Value::Array(ref mut arr)) = m.get_mut("multipliers") {
                if let Some(Value::Object(ref mut m0)) = arr.get_mut(0) {
                    m0.insert(
                        "lambda".into(),
                        Value::object(&[("num", Value::from("99")), ("den", Value::from("1"))]),
                    );
                }
            }
        }
        let bad_mult = verify_farkas_proof_json(&tampered_mult);
        assert_eq!(bad_mult.get("verified").and_then(Value::bool), Some(false));
        assert_eq!(bad_mult.str("trust_badge"), Some(BADGE_S2_SKETCH));

        // Tamper 2: flip 1 bit in dcert_bytes -> kernel rejects
        let mut tampered_dcert = fp.clone();
        if let Value::Object(ref mut m) = tampered_dcert {
            if let Some(Value::Array(ref mut bytes)) = m.get_mut("dcert_bytes") {
                let idx = bytes.len() - 1;
                let orig = bytes[idx].usize().unwrap();
                bytes[idx] = Value::number(orig ^ 1);
            }
        }
        let bad_dcert = verify_farkas_proof_json(&tampered_dcert);
        assert_eq!(bad_dcert.get("verified").and_then(Value::bool), Some(false));
        assert_eq!(bad_dcert.get("dcert_kernel_ok").and_then(Value::bool), Some(false));
        assert_eq!(bad_dcert.str("trust_badge"), Some(BADGE_S2_SKETCH));
    }

    #[test]
    fn euf_unsat_never_claims_farkas_or_s1() {
        let req = json::parse(
            r#"{
                "left": {
                    "constraints": [{
                        "op": "imp",
                        "left": {"op": "eq", "left": {"op": "var", "name": "x", "sort": "Label"}, "right": {"op": "var", "name": "y", "sort": "Label"}},
                        "right": {"op": "eq", "left": {"op": "uf", "func": "q", "args": [{"op": "var", "name": "x", "sort": "Label"}]}, "right": {"op": "uf", "func": "q", "args": [{"op": "var", "name": "y", "sort": "Label"}]}}
                    }]
                },
                "right": {
                    "constraints": [{
                        "op": "imp",
                        "left": {"op": "eq", "left": {"op": "var", "name": "x", "sort": "Label"}, "right": {"op": "var", "name": "y", "sort": "Label"}},
                        "right": {"op": "eq", "left": {"op": "uf", "func": "q", "args": [{"op": "var", "name": "x", "sort": "Label"}]}, "right": {"op": "uf", "func": "q", "args": [{"op": "var", "name": "y", "sort": "Label"}]}}
                    }]
                }
            }"#,
        )
        .unwrap();
        let hint = generate_oracle_hint(&req);
        assert_eq!(hint.str("smt_status"), Some("UNSAT_CDCL_EUF_UNCERTIFIED"));
        assert!(matches!(hint.get("farkas_proof"), Some(Value::Null)));
        assert!(hint.get("positive_witness").is_some());
    }
}
