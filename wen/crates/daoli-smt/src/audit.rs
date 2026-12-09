//! Unbounded-carrier Situationality, Projection-Loss (`PRC3`) & Turn-Seam Engine.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::json::Value;
use daoli_core::rat::Rat;

use crate::budget::{ResidualObligation, SmtError, SolverBudget};
use crate::cdcl::{solve_smt, FarkasWitness, SmtModel, SmtOutcome};
use crate::cert::{
    emit_farkas_dcert, emit_regime_turn_dcert, emit_seam_leak_dcert, emit_type1_dcert,
    emit_type2_dcert, emit_type3_dcert, eval_bool_host, EmittedCert,
};
use crate::expr::{SmtExpr, Sort};

pub const VERDICT_REFUTED: &str = "REFUTED";
pub const VERDICT_WITNESS_FOUND: &str = "WITNESS_FOUND";
pub const VERDICT_UNDECIDED_BOUNDED: &str = "UNDECIDED_BOUNDED";
pub const VERDICT_UNBOUNDED_DELEGATE: &str = "UNBOUNDED_DELEGATE_TO_LEAN";

fn exit_code_for(verdict: &str) -> usize {
    if verdict == VERDICT_REFUTED {
        3
    } else if verdict.starts_with("COMPILE_ERROR:") || verdict.starts_with("REJECTED_TAMPER:") {
        4
    } else {
        0
    }
}

fn verdict_obj(verdict: &str) -> Value {
    Value::object(&[
        ("verdict", Value::from(verdict)),
        ("exit_code", Value::number(exit_code_for(verdict))),
    ])
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Stratum {
    S1_0ax,
    S1Std3,
    S2,
    S2AtV,
    S3,
    U,
}

impl Stratum {
    fn parse(s: &str) -> Option<Self> {
        match s {
            "S1/0ax" => Some(Self::S1_0ax),
            "S1/Std3" => Some(Self::S1Std3),
            "S2" => Some(Self::S2),
            "S2@V" => Some(Self::S2AtV),
            "S3" => Some(Self::S3),
            "U" => Some(Self::U),
            _ => None,
        }
    }

    fn rank(self) -> u8 {
        match self {
            Self::S1_0ax | Self::S1Std3 => 1,
            Self::S2 => 2,
            Self::S2AtV => 3,
            Self::S3 => 4,
            Self::U => 255,
        }
    }

    fn le(self, rhs: Self) -> bool {
        if self == Self::U || rhs == Self::U {
            self == rhs
        } else {
            self.rank() <= rhs.rank()
        }
    }
}

fn is_valid_loss_status(s: &str) -> bool {
    matches!(
        s,
        "KEPT" | "COARSENED" | "DROPPED" | "DEFAULT_FIXED" | "STRATUM_CROSSED"
    )
}

struct ProjectionInfo {
    resolved_verbal_keys: Vec<String>,
    premise_statuses: BTreeMap<String, String>,
    ledger_json: Value,
}

fn build_projection(c: &Value) -> Result<ProjectionInfo, (&'static str, Option<&'static str>)> {
    if c.flag("claimed_eternal_valid") || c.str("expected_verdict") == Some("VALID") {
        return Err(("REJECTED_TAMPER:FORGED_ETERNAL_VALID", None));
    }
    let case_stratum_str = c.str("stratum").unwrap_or("S1/0ax");
    let case_stratum =
        Stratum::parse(case_stratum_str).ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;

    if (case_stratum == Stratum::S3 && !c.list("lean_anchors").is_empty())
        || c.list("offers")
            .iter()
            .any(|o| !o.list("lean_anchors").is_empty())
    {
        return Err((
            "REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN",
            Some("WALL_FIREWALL2_PARAM_INDEP"),
        ));
    }

    let mut var_strata: BTreeMap<String, Stratum> = BTreeMap::new();
    let mut declared_vars: Vec<String> = Vec::new();
    for v in c.list("variables") {
        let name = v
            .str("name")
            .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?
            .to_string();
        let st = Stratum::parse(v.str("stratum").unwrap_or("S1/0ax"))
            .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
        var_strata.insert(name.clone(), st);
        declared_vars.push(name);
    }

    if matches!(case_stratum, Stratum::S1_0ax | Stratum::S1Std3) {
        if c.str("conclusion_stratum") == Some("S3") {
            return Err(("COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN", Some("WALL_FIREWALL2_PARAM_INDEP")));
        }
        for p in c.list("premises") {
            let pst = Stratum::parse(p.str("stratum").unwrap_or(case_stratum_str))
                .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
            if !pst.le(case_stratum) {
                let code = if pst == Stratum::S3 {
                    "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN"
                } else {
                    "COMPILE_ERROR:STRATUM_MISMATCH"
                };
                return Err((code, Some("WALL_FIREWALL2_PARAM_INDEP")));
            }
        }
    }

    let profile = c.str("profile").unwrap_or("wen_compact");
    let resolved_verbal_keys: Vec<String> = if profile == "l2_lossless" {
        declared_vars.clone()
    } else if let Some(vk) = c.get("verbal_keys") {
        let arr = vk
            .array()
            .map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?;
        let mut out = Vec::with_capacity(arr.len());
        for item in arr {
            let s = item
                .string()
                .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?
                .to_string();
            if !declared_vars.is_empty() && !var_strata.contains_key(&s) {
                return Err(("REJECTED_TAMPER:UNFAITHFUL_LOSS_LEDGER", None));
            }
            out.push(s);
        }
        out
    } else {
        c.list("variables")
            .iter()
            .filter(|v| v.flag("in_verbal"))
            .filter_map(|v| v.str("name").map(|s| s.to_string()))
            .collect()
    };

    let mut ledger = Vec::new();
    let mut any_non_kept = false;
    for v in c.list("variables") {
        let name = v.str("name").unwrap_or("");
        let status = if let Some(explicit) = v.str("verbal_status") {
            if !is_valid_loss_status(explicit) {
                return Err(("COMPILE_ERROR:SCHEMA_INVALID", None));
            }
            if profile == "l2_lossless" {
                "KEPT"
            } else {
                explicit
            }
        } else if resolved_verbal_keys.iter().any(|k| k == name) {
            "KEPT"
        } else if v.flag("coarsened_in_verbal") {
            "COARSENED"
        } else {
            "DROPPED"
        };
        if status != "KEPT" {
            any_non_kept = true;
        }
        ledger.push(Value::object(&[
            ("item_id", Value::String(format!("var:{name}"))),
            ("item_category", Value::from("variable")),
            ("status", Value::from(status)),
        ]));
    }

    let mut premise_statuses = BTreeMap::new();
    for p in c.list("premises") {
        let pid = p
            .str("id")
            .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?
            .to_string();
        let status = if profile == "l2_lossless" {
            "KEPT"
        } else {
            let st = p.str("verbal_status").unwrap_or("DROPPED");
            if !is_valid_loss_status(st) {
                return Err(("COMPILE_ERROR:SCHEMA_INVALID", None));
            }
            st
        };
        if status != "KEPT" {
            any_non_kept = true;
        }
        premise_statuses.insert(pid.clone(), status.to_string());
        ledger.push(Value::object(&[
            ("item_id", Value::String(format!("prem:{pid}"))),
            ("item_category", Value::from("premise")),
            ("status", Value::from(status)),
        ]));
    }

    if c.flag("claimed_lossless") && any_non_kept {
        return Err(("REJECTED_TAMPER:UNFAITHFUL_LOSS_LEDGER", None));
    }

    let proj = Value::object(&[
        (
            "resolved_verbal_keys",
            Value::Array(
                resolved_verbal_keys
                    .iter()
                    .map(|k| Value::String(k.clone()))
                    .collect(),
            ),
        ),
        ("profile", Value::from(profile)),
        ("loss_ledger", Value::Array(ledger)),
    ]);

    Ok(ProjectionInfo {
        resolved_verbal_keys,
        premise_statuses,
        ledger_json: proj,
    })
}

fn check_expr_stratum(
    expr: &SmtExpr,
    bound: Stratum,
    var_strata: &BTreeMap<String, Stratum>,
) -> Result<(), (&'static str, Option<&'static str>)> {
    let mut vars = BTreeSet::new();
    expr.collect_vars(&mut vars);
    for v in vars {
        if let Some(&vst) = var_strata.get(&v) {
            if !vst.le(bound) {
                let code = if vst == Stratum::S3 {
                    "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN"
                } else {
                    "COMPILE_ERROR:STRATUM_MISMATCH"
                };
                return Err((code, Some("WALL_FIREWALL2_PARAM_INDEP")));
            }
        }
    }
    Ok(())
}

fn extract_var_sorts(c: &Value) -> BTreeMap<String, Sort> {
    let mut sorts = BTreeMap::new();
    for v in c.list("variables") {
        if let Some(name) = v.str("name") {
            if let Some(sort_str) = v.str("sort").or_else(|| v.str("type")) {
                if let Some(sort) = Sort::from_str_name(sort_str) {
                    sorts.insert(name.to_string(), sort);
                }
            }
        }
    }
    sorts
}

fn encode_model_state(
    model: &SmtModel,
    vars: &[String],
    var_sorts: &BTreeMap<String, Sort>,
    suffix: &str,
) -> Value {
    let mut m = BTreeMap::new();
    for name in vars {
        let key = if suffix.is_empty() {
            name.clone()
        } else {
            format!("{name}{suffix}")
        };
        if let Some(b) = model.bools.get(&key) {
            m.insert(name.clone(), Value::Bool(*b));
        } else if let Some(r) = model.rats.get(&key) {
            m.insert(name.clone(), r.wire());
        } else if let Some(l) = model.labels.get(&key) {
            m.insert(name.clone(), Value::String(l.clone()));
        } else {
            match var_sorts.get(name).copied().unwrap_or(Sort::Real) {
                Sort::Bool => m.insert(name.clone(), Value::Bool(false)),
                Sort::Real => m.insert(name.clone(), Rat::zero().wire()),
                Sort::Label => m.insert(name.clone(), Value::String("default".into())),
            };
        }
    }
    Value::Object(m)
}

fn extract_submodel(model: &SmtModel, suffix: &str, vars: &[String]) -> SmtModel {
    let mut bools = BTreeMap::new();
    let mut rats = BTreeMap::new();
    let mut labels = BTreeMap::new();
    for name in vars {
        let key = if suffix.is_empty() {
            name.clone()
        } else {
            format!("{name}{suffix}")
        };
        if let Some(&b) = model.bools.get(&key) {
            bools.insert(name.clone(), b);
        }
        if let Some(r) = model.rats.get(&key) {
            rats.insert(name.clone(), r.clone());
        }
        if let Some(l) = model.labels.get(&key) {
            labels.insert(name.clone(), l.clone());
        }
    }
    SmtModel {
        bools,
        rats,
        labels,
    }
}

fn outside_wall_json(id: &str, mode: &str, proj: Option<Value>, res: &ResidualObligation) -> Value {
    let mut out = verdict_obj(VERDICT_UNBOUNDED_DELEGATE);
    out.insert("id", Value::from(id));
    out.insert("mode", Value::from(mode));
    out.insert("wall_code", Value::from("WALL_UNDECIDABLE_DELEGATE"));
    out.insert("situational_class", Value::from("ABLATION_UNDECIDED"));
    if let Some(p) = proj {
        out.insert("projection", p);
    }
    out.insert(
        "residual_obligation",
        Value::object(&[
            ("reason", Value::String(res.reason.clone())),
            (
                "operators",
                Value::Array(res.operators.iter().map(|s| Value::String(s.clone())).collect()),
            ),
            (
                "variables",
                Value::Array(res.variables.iter().map(|s| Value::String(s.clone())).collect()),
            ),
            (
                "residual_exprs",
                Value::Array(
                    res.residual_exprs
                        .iter()
                        .map(|s| Value::String(s.clone()))
                        .collect(),
                ),
            ),
            ("lean_stub", Value::String(res.lean_stub.clone())),
        ]),
    );
    out
}

fn attach_cert(out: &mut Value, cert: &EmittedCert) {
    out.insert(
        "dcert",
        Value::object(&[
            (
                "certificate",
                Value::Array(
                    cert.certificate
                        .iter()
                        .map(|&b| Value::number(b as usize))
                        .collect(),
                ),
            ),
            (
                "goal",
                Value::Array(cert.goal.iter().map(|&b| Value::number(b as usize)).collect()),
            ),
            ("root_id", Value::number(cert.root_id as usize)),
            ("root_name", Value::String(cert.root_name.clone())),
            ("lean4", Value::String(cert.lean4.clone())),
            ("kernel_verified", Value::Bool(true)),
        ]),
    );
    out.insert("lean4", Value::String(cert.lean4.clone()));
}

fn farkas_json(fw: &FarkasWitness) -> Value {
    Value::object(&[
        (
            "var_names",
            Value::Array(
                fw.var_names
                    .iter()
                    .map(|n| Value::String(n.clone()))
                    .collect(),
            ),
        ),
        (
            "multipliers",
            Value::Array(
                fw.cert
                    .multipliers
                    .iter()
                    .map(|(idx, lam)| {
                        Value::object(&[
                            ("constraint_index", Value::number(*idx)),
                            ("lambda", lam.wire()),
                        ])
                    })
                    .collect(),
            ),
        ),
        (
            "verified",
            Value::Bool(fw.cert.verify(&fw.constraints)),
        ),
    ])
}

fn two_state_sorts(base: &BTreeMap<String, Sort>, s1_suf: &str, s2_suf: &str) -> BTreeMap<String, Sort> {
    let mut out = BTreeMap::new();
    for (k, &v) in base {
        out.insert(format!("{k}{s1_suf}"), v);
        out.insert(format!("{k}{s2_suf}"), v);
    }
    out
}

fn same_verbal_expr(verbal_keys: &[String], s1_suf: &str, s2_suf: &str) -> SmtExpr {
    if verbal_keys.is_empty() {
        return SmtExpr::BoolLit(true);
    }
    let eqs = verbal_keys
        .iter()
        .map(|k| {
            SmtExpr::Eq(
                Box::new(SmtExpr::Var(format!("{k}{s1_suf}"))),
                Box::new(SmtExpr::Var(format!("{k}{s2_suf}"))),
            )
        })
        .collect();
    SmtExpr::And(eqs)
}

fn parse_domain(c: &Value, budget: &mut SolverBudget) -> Result<SmtExpr, SmtError> {
    if let Some(d) = c.get("domain_expr") {
        SmtExpr::parse_json(d, budget)
    } else if let Some(ds) = c.get("domain_constraints") {
        let arr = ds
            .array()
            .map_err(|_| SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"))?;
        let mut items = Vec::with_capacity(arr.len());
        for a in arr {
            items.push(SmtExpr::parse_json(a, budget)?);
        }
        Ok(if items.is_empty() {
            SmtExpr::BoolLit(true)
        } else {
            SmtExpr::And(items)
        })
    } else {
        Ok(SmtExpr::BoolLit(true))
    }
}

/// Main unbounded-carrier PRC3 audit entrypoint.
pub fn audit_unbounded(c: &Value) -> Value {
    match audit_unbounded_inner(c) {
        Ok(v) => v,
        Err((code, wall_opt)) => {
            let mut out = verdict_obj(code);
            if let Some(id) = c.str("id") {
                out.insert("id", Value::from(id));
            }
            if let Some(w) = wall_opt {
                out.insert("wall_code", Value::from(w));
            }
            out
        }
    }
}

fn audit_unbounded_inner(c: &Value) -> Result<Value, (&'static str, Option<&'static str>)> {
    let proj = build_projection(c)?;
    let case_id = c.str("id").unwrap_or("smt_case");
    let raw_mode = if c.str("mode") == Some("tamper_check") {
        c.str("inner_mode").unwrap_or("situational_audit")
    } else {
        c.str("mode").unwrap_or("situational_audit")
    };
    let emit_certs = c.flag("emit_dcert") || c.get("emit_dcert").is_none();
    let var_sorts = extract_var_sorts(c);
    let mut all_vars: Vec<String> = c
        .list("variables")
        .iter()
        .filter_map(|v| v.str("name").map(|s| s.to_string()))
        .collect();
    let mut var_strata: BTreeMap<String, Stratum> = BTreeMap::new();
    for v in c.list("variables") {
        if let Some(name) = v.str("name") {
            let st = Stratum::parse(v.str("stratum").unwrap_or("S1/0ax"))
                .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
            var_strata.insert(name.to_string(), st);
        }
    }
    let case_stratum = Stratum::parse(c.str("stratum").unwrap_or("S1/0ax"))
        .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;

    let mut budget = SolverBudget::default();
    let domain = parse_domain(c, &mut budget).map_err(|e| (e.code(), None))?;
    if let Err(res) = domain.check_decidable_wall() {
        return Ok(outside_wall_json(
            case_id,
            raw_mode,
            Some(proj.ledger_json),
            &res,
        ));
    }

    // Mode 3: Situation Confrontation & Model-Fiber Collapse
    if raw_mode == "situation_confrontation" {
        return run_situation_confrontation(c, case_id, &proj, &var_sorts, &mut budget);
    }

    // Type II: Crossed-Context (either finite table or symbolic unbounded live_expr)
    if let Some(cc) = c.get("crossed_context_check") {
        return run_type2(case_id, &proj, cc, &var_sorts, emit_certs, &mut budget);
    }

    // Type III: Firewall-2 ParamIndep check over unbounded rationals
    if let Some(f2) = c.get("firewall2_check") {
        return run_type3(
            case_id,
            case_stratum,
            &proj,
            &domain,
            f2,
            &var_sorts,
            &var_strata,
            emit_certs,
            &mut budget,
        );
    }

    // Mode 2: Multi-step discourse & `转折` turn-seam audit over unbounded rationals
    if raw_mode == "discourse_chain_audit" {
        return run_discourse_chain(
            c,
            case_id,
            &proj,
            &domain,
            &var_sorts,
            &mut all_vars,
            emit_certs,
            &mut budget,
        );
    }

    // Mode 1: Type I Unbounded-Carrier Fiber Split & Premise Ablation
    if raw_mode != "situational_audit" {
        return Err(("COMPILE_ERROR:SCHEMA_INVALID", None));
    }
    run_type1_unbounded(
        c,
        case_id,
        case_stratum,
        &proj,
        &domain,
        &var_sorts,
        &var_strata,
        &mut all_vars,
        emit_certs,
        &mut budget,
    )
}

#[allow(clippy::too_many_arguments)]
fn run_type1_unbounded(
    c: &Value,
    case_id: &str,
    case_stratum: Stratum,
    proj: &ProjectionInfo,
    domain: &SmtExpr,
    var_sorts: &BTreeMap<String, Sort>,
    var_strata: &BTreeMap<String, Stratum>,
    all_vars: &mut Vec<String>,
    emit_certs: bool,
    budget: &mut SolverBudget,
) -> Result<Value, (&'static str, Option<&'static str>)> {
    let concl_val = c.at("conclusion_expr").map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?;
    let concl_expr = SmtExpr::parse_json(concl_val, budget).map_err(|e| (e.code(), None))?;
    if let Err(res) = concl_expr.check_decidable_wall() {
        return Ok(outside_wall_json(
            case_id,
            "situational_audit",
            Some(proj.ledger_json.clone()),
            &res,
        ));
    }
    let concl_stratum = Stratum::parse(c.str("conclusion_stratum").unwrap_or(c.str("stratum").unwrap_or("S1/0ax")))
        .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
    check_expr_stratum(&concl_expr, concl_stratum, var_strata)?;

    let mut parsed_prems: Vec<(String, SmtExpr, bool)> = Vec::new();
    for p in c.list("premises") {
        let pid = p.str("id").ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?.to_string();
        let pe = SmtExpr::parse_json(p.at("expr").map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?, budget)
            .map_err(|e| (e.code(), None))?;
        if let Err(res) = pe.check_decidable_wall() {
            return Ok(outside_wall_json(
                case_id,
                "situational_audit",
                Some(proj.ledger_json.clone()),
                &res,
            ));
        }
        let pst = Stratum::parse(p.str("stratum").unwrap_or(c.str("stratum").unwrap_or("S1/0ax")))
            .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
        check_expr_stratum(&pe, pst, var_strata)?;
        let _ = case_stratum;
        let is_kept = proj.premise_statuses.get(&pid).map(|s| s == "KEPT").unwrap_or(false);
        parsed_prems.push((pid, pe, is_kept));
    }

    // Collect any implicitly mentioned variables.
    let mut var_set: BTreeSet<String> = all_vars.iter().cloned().collect();
    domain.collect_vars(&mut var_set);
    concl_expr.collect_vars(&mut var_set);
    for (_, pe, _) in &parsed_prems {
        pe.collect_vars(&mut var_set);
    }
    *all_vars = var_set.into_iter().collect();

    let s1_suf = "__s1";
    let s2_suf = "__s2";
    let pair_sorts = two_state_sorts(var_sorts, s1_suf, s2_suf);
    let same_v = same_verbal_expr(&proj.resolved_verbal_keys, s1_suf, s2_suf);

    // 1. Fiber-split query over unbounded state space (s1, s2).
    let mut split_conj = vec![
        domain.map_vars(s1_suf),
        domain.map_vars(s2_suf),
        same_v.clone(),
        concl_expr.map_vars(s1_suf),
        SmtExpr::Not(Box::new(concl_expr.map_vars(s2_suf))),
    ];
    let mut kept_exprs = Vec::new();
    for (_, pe, is_kept) in &parsed_prems {
        if *is_kept {
            kept_exprs.push(pe.clone());
            split_conj.push(pe.map_vars(s1_suf));
            split_conj.push(pe.map_vars(s2_suf));
        }
    }
    let split_query = SmtExpr::And(split_conj);
    let split_outcome =
        solve_smt(&split_query, &pair_sorts, budget).map_err(|e| (e.code(), None))?;

    // 2. True individual-necessity premise ablation for every non-kept premise.
    let mut ablation_report = Vec::new();
    let mut essential_premises = Vec::new();
    for (pid, pe, is_kept) in &parsed_prems {
        if *is_kept {
            continue;
        }
        let mut ab_conj = vec![
            domain.map_vars(s1_suf),
            domain.map_vars(s2_suf),
            same_v.clone(),
            pe.map_vars(s1_suf),
            concl_expr.map_vars(s1_suf),
            SmtExpr::Not(Box::new(pe.map_vars(s2_suf))),
            SmtExpr::Not(Box::new(concl_expr.map_vars(s2_suf))),
        ];
        for (oid, oe, _) in &parsed_prems {
            if oid != pid {
                ab_conj.push(oe.map_vars(s1_suf));
                ab_conj.push(oe.map_vars(s2_suf));
            }
        }
        let ab_query = SmtExpr::And(ab_conj);
        match solve_smt(&ab_query, &pair_sorts, budget).map_err(|e| (e.code(), None))? {
            SmtOutcome::Sat(model) => {
                essential_premises.push(pid.clone());
                let m1 = extract_submodel(&model, s1_suf, all_vars);
                let m2 = extract_submodel(&model, s2_suf, all_vars);
                let diff_vars: Vec<Value> = all_vars
                    .iter()
                    .filter(|v| {
                        m1.rats.get(*v) != m2.rats.get(*v)
                            || m1.bools.get(*v) != m2.bools.get(*v)
                            || m1.labels.get(*v) != m2.labels.get(*v)
                    })
                    .map(|v| Value::String(v.clone()))
                    .collect();
                ablation_report.push(Value::object(&[
                    ("premise_id", Value::String(pid.clone())),
                    ("ablation_status", Value::from("SEPARATING_ESSENTIAL")),
                    (
                        "witness",
                        Value::object(&[
                            ("state_holds", encode_model_state(&model, all_vars, var_sorts, s1_suf)),
                            ("state_fails", encode_model_state(&model, all_vars, var_sorts, s2_suf)),
                            ("differing_vars", Value::Array(diff_vars)),
                        ]),
                    ),
                ]));
            }
            SmtOutcome::Unsat { farkas } => {
                let mut item = Value::object(&[
                    ("premise_id", Value::String(pid.clone())),
                    ("ablation_status", Value::from("REDUNDANT_IN_THEORY")),
                    ("witness", Value::Null),
                ]);
                if let Some(fw) = farkas {
                    item.insert("farkas_certificate", farkas_json(&fw));
                    if emit_certs {
                        let cert = emit_farkas_dcert(&format!("{case_id}_ab_{pid}"), &fw)
                            .map_err(|e| (e.code(), None))?;
                        attach_cert(&mut item, &cert);
                    }
                }
                ablation_report.push(item);
            }
            SmtOutcome::OutsideWall(res) => {
                return Ok(outside_wall_json(
                    case_id,
                    "situational_audit",
                    Some(proj.ledger_json.clone()),
                    &res,
                ));
            }
        }
    }

    match split_outcome {
        SmtOutcome::Sat(model) => {
            let m1 = extract_submodel(&model, s1_suf, all_vars);
            let m2 = extract_submodel(&model, s2_suf, all_vars);
            let mut shared = BTreeMap::new();
            for k in &proj.resolved_verbal_keys {
                if let Some(r) = m1.rats.get(k) {
                    shared.insert(k.clone(), r.wire());
                } else if let Some(b) = m1.bools.get(k) {
                    shared.insert(k.clone(), Value::Bool(*b));
                } else if let Some(l) = m1.labels.get(k) {
                    shared.insert(k.clone(), Value::String(l.clone()));
                }
            }
            let diff_vars: Vec<Value> = all_vars
                .iter()
                .filter(|v| {
                    m1.rats.get(*v) != m2.rats.get(*v)
                        || m1.bools.get(*v) != m2.bools.get(*v)
                        || m1.labels.get(*v) != m2.labels.get(*v)
                })
                .map(|v| Value::String(v.clone()))
                .collect();

            let mut out = verdict_obj(VERDICT_REFUTED);
            out.insert("id", Value::from(case_id));
            out.insert("mode", Value::from("situational_audit"));
            out.insert("situational_class", Value::from("SITUATIONAL_TYPE_1_PREMISE"));
            out.insert(
                "ablation_status",
                Value::from(if essential_premises.is_empty() {
                    "ABLATION_UNDECIDED"
                } else {
                    "SEPARATING_ESSENTIAL"
                }),
            );
            out.insert(
                "essential_dropped_premises",
                Value::Array(essential_premises.into_iter().map(Value::String).collect()),
            );
            out.insert("projection", proj.ledger_json.clone());
            out.insert(
                "fiber_split_witness",
                Value::object(&[
                    ("shared_verbal", Value::Object(shared)),
                    ("state_holds", encode_model_state(&model, all_vars, var_sorts, s1_suf)),
                    ("state_fails", encode_model_state(&model, all_vars, var_sorts, s2_suf)),
                    ("localized_dropped_vars", Value::Array(diff_vars)),
                ]),
            );
            out.insert("ablation_report", Value::Array(ablation_report));
            if emit_certs {
                let cert = emit_type1_dcert(
                    case_id,
                    &proj.resolved_verbal_keys,
                    &kept_exprs,
                    &concl_expr,
                    &m1,
                    &m2,
                )
                .map_err(|e| (e.code(), None))?;
                attach_cert(&mut out, &cert);
            }
            Ok(out)
        }
        SmtOutcome::Unsat { farkas } => {
            let verdict_str = if farkas.is_some() {
                VERDICT_WITNESS_FOUND
            } else {
                VERDICT_UNDECIDED_BOUNDED
            };
            let mut out = verdict_obj(verdict_str);
            out.insert("id", Value::from(case_id));
            out.insert("mode", Value::from("situational_audit"));
            out.insert("situational_class", Value::from("BENIGN_COMPRESSION"));
            out.insert("ablation_status", Value::from("REDUNDANT_IN_THEORY"));
            out.insert("essential_dropped_premises", Value::Array(vec![]));
            out.insert("projection", proj.ledger_json.clone());
            out.insert("fiber_split_witness", Value::Null);
            out.insert("ablation_report", Value::Array(ablation_report));
            out.insert(
                "firewall1_note",
                Value::from("No fiber split in unbounded formal theory; Firewall 1 forbids certifying empirical/eternal VALID."),
            );
            if let Some(fw) = farkas {
                out.insert("farkas_certificate", farkas_json(&fw));
                if emit_certs {
                    let cert = emit_farkas_dcert(case_id, &fw).map_err(|e| (e.code(), None))?;
                    attach_cert(&mut out, &cert);
                }
            }
            Ok(out)
        }
        SmtOutcome::OutsideWall(res) => Ok(outside_wall_json(
            case_id,
            "situational_audit",
            Some(proj.ledger_json.clone()),
            &res,
        )),
    }
}

fn run_type2(
    case_id: &str,
    proj: &ProjectionInfo,
    cc: &Value,
    var_sorts: &BTreeMap<String, Sort>,
    emit_certs: bool,
    budget: &mut SolverBudget,
) -> Result<Value, (&'static str, Option<&'static str>)> {
    if let Some(live_expr_val) = cc.get("live_expr") {
        // Symbolic unbounded crossed-context check over (c1, c2, o1, o2).
        let live_expr = SmtExpr::parse_json(live_expr_val, budget).map_err(|e| (e.code(), None))?;
        if let Err(res) = live_expr.check_decidable_wall() {
            return Ok(outside_wall_json(
                case_id,
                "situational_audit",
                Some(proj.ledger_json.clone()),
                &res,
            ));
        }
        let ctx_key = cc.str("context_key").unwrap_or("c").to_string();
        let opt_key = cc.str("option_key").unwrap_or("o").to_string();
        let mut q_sorts = var_sorts.clone();
        q_sorts.insert(format!("{ctx_key}1"), Sort::Real);
        q_sorts.insert(format!("{ctx_key}2"), Sort::Real);
        q_sorts.insert(format!("{opt_key}1"), Sort::Real);
        q_sorts.insert(format!("{opt_key}2"), Sort::Real);

        let subst = |c_tag: &str, o_tag: &str| {
            rename_two_keys(&live_expr, &ctx_key, c_tag, &opt_key, o_tag)
        };
        let mut conj = vec![
            subst(&format!("{ctx_key}1"), &format!("{opt_key}1")),
            SmtExpr::Not(Box::new(subst(&format!("{ctx_key}1"), &format!("{opt_key}2")))),
            subst(&format!("{ctx_key}2"), &format!("{opt_key}2")),
            SmtExpr::Not(Box::new(subst(&format!("{ctx_key}2"), &format!("{opt_key}1")))),
        ];
        if let Some(d_val) = cc.get("domain_expr") {
            let d = SmtExpr::parse_json(d_val, budget).map_err(|e| (e.code(), None))?;
            if let Err(res) = d.check_decidable_wall() {
                return Ok(outside_wall_json(
                    case_id,
                    "situational_audit",
                    Some(proj.ledger_json.clone()),
                    &res,
                ));
            }
            conj.push(rename_two_keys(&d, &ctx_key, &format!("{ctx_key}1"), &opt_key, &format!("{opt_key}1")));
            conj.push(rename_two_keys(&d, &ctx_key, &format!("{ctx_key}2"), &opt_key, &format!("{opt_key}2")));
        }
        let query = SmtExpr::And(conj);
        match solve_smt(&query, &q_sorts, budget).map_err(|e| (e.code(), None))? {
            SmtOutcome::Sat(model) => {
                let mut out = verdict_obj(VERDICT_REFUTED);
                out.insert("id", Value::from(case_id));
                out.insert("mode", Value::from("situational_audit"));
                out.insert("situational_class", Value::from("SITUATIONAL_TYPE_2_CROSSED_CONTEXT"));
                out.insert("ablation_status", Value::from("SEPARATING_ESSENTIAL"));
                out.insert("projection", proj.ledger_json.clone());
                out.insert(
                    "crossed_witness",
                    Value::object(&[
                        ("c", model.rats.get(&format!("{ctx_key}1")).cloned().unwrap_or_else(Rat::zero).wire()),
                        ("d", model.rats.get(&format!("{ctx_key}2")).cloned().unwrap_or_else(Rat::zero).wire()),
                        ("a", model.rats.get(&format!("{opt_key}1")).cloned().unwrap_or_else(Rat::zero).wire()),
                        ("b", model.rats.get(&format!("{opt_key}2")).cloned().unwrap_or_else(Rat::zero).wire()),
                    ]),
                );
                if emit_certs {
                    let cert = emit_type2_dcert(case_id).map_err(|e| (e.code(), None))?;
                    attach_cert(&mut out, &cert);
                }
                return Ok(out);
            }
            SmtOutcome::Unsat { farkas } => {
                let mut out = verdict_obj(if farkas.is_some() {
                    VERDICT_WITNESS_FOUND
                } else {
                    VERDICT_UNDECIDED_BOUNDED
                });
                out.insert("id", Value::from(case_id));
                out.insert("mode", Value::from("situational_audit"));
                out.insert("situational_class", Value::from("BENIGN_COMPRESSION"));
                out.insert("projection", proj.ledger_json.clone());
                if let Some(fw) = farkas {
                    out.insert("farkas_certificate", farkas_json(&fw));
                }
                return Ok(out);
            }
            SmtOutcome::OutsideWall(res) => {
                return Ok(outside_wall_json(
                    case_id,
                    "situational_audit",
                    Some(proj.ledger_json.clone()),
                    &res,
                ));
            }
        }
    }

    // Finite table crossed-context check.
    let cs = cc.list("contexts");
    let os = cc.list("options");
    if cs.len() < 2 || os.len() < 2 {
        return Err(("REJECTED_TAMPER:DEGENERATE_SINGLETON_CARRIER", None));
    }
    let live = cc.at("live").map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?;
    let cell = |x: &Value, y: &Value| -> Result<bool, (&'static str, Option<&'static str>)> {
        let xs = x.string().ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
        let ys = y.string().ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
        live.at(xs)
            .and_then(|r| r.at(ys))
            .ok()
            .and_then(Value::bool)
            .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))
    };
    for c_ctx in cs {
        for d_ctx in cs {
            for a_opt in os {
                for b_opt in os {
                    if cell(c_ctx, a_opt)? && !cell(c_ctx, b_opt)? && cell(d_ctx, b_opt)? && !cell(d_ctx, a_opt)? {
                        let mut out = verdict_obj(VERDICT_REFUTED);
                        out.insert("id", Value::from(case_id));
                        out.insert("mode", Value::from("situational_audit"));
                        out.insert("situational_class", Value::from("SITUATIONAL_TYPE_2_CROSSED_CONTEXT"));
                        out.insert("ablation_status", Value::from("SEPARATING_ESSENTIAL"));
                        out.insert("projection", proj.ledger_json.clone());
                        out.insert(
                            "crossed_witness",
                            Value::object(&[
                                ("c", c_ctx.clone()),
                                ("d", d_ctx.clone()),
                                ("a", a_opt.clone()),
                                ("b", b_opt.clone()),
                            ]),
                        );
                        if emit_certs {
                            let cert = emit_type2_dcert(case_id).map_err(|e| (e.code(), None))?;
                            attach_cert(&mut out, &cert);
                        }
                        return Ok(out);
                    }
                }
            }
        }
    }
    let mut out = verdict_obj(VERDICT_UNDECIDED_BOUNDED);
    out.insert("id", Value::from(case_id));
    out.insert("mode", Value::from("situational_audit"));
    out.insert("situational_class", Value::from("BENIGN_COMPRESSION"));
    out.insert("projection", proj.ledger_json.clone());
    Ok(out)
}

fn rename_two_keys(e: &SmtExpr, k1: &str, v1: &str, k2: &str, v2: &str) -> SmtExpr {
    match e {
        SmtExpr::Var(n) => {
            if n == k1 {
                SmtExpr::Var(v1.to_string())
            } else if n == k2 {
                SmtExpr::Var(v2.to_string())
            } else {
                SmtExpr::Var(n.clone())
            }
        }
        SmtExpr::BoolLit(b) => SmtExpr::BoolLit(*b),
        SmtExpr::RatLit(r) => SmtExpr::RatLit(r.clone()),
        SmtExpr::LabelLit(s) => SmtExpr::LabelLit(s.clone()),
        SmtExpr::Not(a) => SmtExpr::Not(Box::new(rename_two_keys(a, k1, v1, k2, v2))),
        SmtExpr::Neg(a) => SmtExpr::Neg(Box::new(rename_two_keys(a, k1, v1, k2, v2))),
        SmtExpr::Imp(a, b) => SmtExpr::Imp(
            Box::new(rename_two_keys(a, k1, v1, k2, v2)),
            Box::new(rename_two_keys(b, k1, v1, k2, v2)),
        ),
        SmtExpr::Iff(a, b) => SmtExpr::Iff(
            Box::new(rename_two_keys(a, k1, v1, k2, v2)),
            Box::new(rename_two_keys(b, k1, v1, k2, v2)),
        ),
        SmtExpr::Eq(a, b) => SmtExpr::Eq(
            Box::new(rename_two_keys(a, k1, v1, k2, v2)),
            Box::new(rename_two_keys(b, k1, v1, k2, v2)),
        ),
        SmtExpr::Ne(a, b) => SmtExpr::Ne(
            Box::new(rename_two_keys(a, k1, v1, k2, v2)),
            Box::new(rename_two_keys(b, k1, v1, k2, v2)),
        ),
        SmtExpr::Lt(a, b) => SmtExpr::Lt(
            Box::new(rename_two_keys(a, k1, v1, k2, v2)),
            Box::new(rename_two_keys(b, k1, v1, k2, v2)),
        ),
        SmtExpr::Le(a, b) => SmtExpr::Le(
            Box::new(rename_two_keys(a, k1, v1, k2, v2)),
            Box::new(rename_two_keys(b, k1, v1, k2, v2)),
        ),
        SmtExpr::Gt(a, b) => SmtExpr::Gt(
            Box::new(rename_two_keys(a, k1, v1, k2, v2)),
            Box::new(rename_two_keys(b, k1, v1, k2, v2)),
        ),
        SmtExpr::Ge(a, b) => SmtExpr::Ge(
            Box::new(rename_two_keys(a, k1, v1, k2, v2)),
            Box::new(rename_two_keys(b, k1, v1, k2, v2)),
        ),
        SmtExpr::Sub(a, b) => SmtExpr::Sub(
            Box::new(rename_two_keys(a, k1, v1, k2, v2)),
            Box::new(rename_two_keys(b, k1, v1, k2, v2)),
        ),
        SmtExpr::Div(a, b) => SmtExpr::Div(
            Box::new(rename_two_keys(a, k1, v1, k2, v2)),
            Box::new(rename_two_keys(b, k1, v1, k2, v2)),
        ),
        SmtExpr::Ite(c, t, f) => SmtExpr::Ite(
            Box::new(rename_two_keys(c, k1, v1, k2, v2)),
            Box::new(rename_two_keys(t, k1, v1, k2, v2)),
            Box::new(rename_two_keys(f, k1, v1, k2, v2)),
        ),
        SmtExpr::And(v) => SmtExpr::And(v.iter().map(|x| rename_two_keys(x, k1, v1, k2, v2)).collect()),
        SmtExpr::Or(v) => SmtExpr::Or(v.iter().map(|x| rename_two_keys(x, k1, v1, k2, v2)).collect()),
        SmtExpr::Add(v) => SmtExpr::Add(v.iter().map(|x| rename_two_keys(x, k1, v1, k2, v2)).collect()),
        SmtExpr::Mul(v) => SmtExpr::Mul(v.iter().map(|x| rename_two_keys(x, k1, v1, k2, v2)).collect()),
        SmtExpr::Min(v) => SmtExpr::Min(v.iter().map(|x| rename_two_keys(x, k1, v1, k2, v2)).collect()),
        SmtExpr::Max(v) => SmtExpr::Max(v.iter().map(|x| rename_two_keys(x, k1, v1, k2, v2)).collect()),
        SmtExpr::UfApp { func, args } => SmtExpr::UfApp {
            func: func.clone(),
            args: args.iter().map(|x| rename_two_keys(x, k1, v1, k2, v2)).collect(),
        },
        SmtExpr::OutOfWall { op, args } => SmtExpr::OutOfWall {
            op: op.clone(),
            args: args.iter().map(|x| rename_two_keys(x, k1, v1, k2, v2)).collect(),
        },
    }
}

#[allow(clippy::too_many_arguments)]
fn run_type3(
    case_id: &str,
    _case_stratum: Stratum,
    proj: &ProjectionInfo,
    domain: &SmtExpr,
    f2: &Value,
    var_sorts: &BTreeMap<String, Sort>,
    var_strata: &BTreeMap<String, Stratum>,
    emit_certs: bool,
    budget: &mut SolverBudget,
) -> Result<Value, (&'static str, Option<&'static str>)> {
    let law_expr = SmtExpr::parse_json(
        f2.at("law_expr").map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?,
        budget,
    )
    .map_err(|e| (e.code(), None))?;
    let target_expr = SmtExpr::parse_json(
        f2.at("target_expr").map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?,
        budget,
    )
    .map_err(|e| (e.code(), None))?;
    if let Err(res) = law_expr.check_decidable_wall() {
        return Ok(outside_wall_json(
            case_id,
            "situational_audit",
            Some(proj.ledger_json.clone()),
            &res,
        ));
    }
    if let Err(res) = target_expr.check_decidable_wall() {
        return Ok(outside_wall_json(
            case_id,
            "situational_audit",
            Some(proj.ledger_json.clone()),
            &res,
        ));
    }

    let val_key = f2
        .str("evaluative_key")
        .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?
        .to_string();
    let dyn_keys: Vec<String> = f2
        .list("dynamics_keys")
        .iter()
        .filter_map(|v| v.string().map(|s| s.to_string()))
        .collect();

    // Enforce Firewall 2: `law_expr` must be parameter-independent of `evaluative_key` and `S3` vars.
    check_expr_stratum(&law_expr, Stratum::S2, var_strata)?;
    let mut law_vars = BTreeSet::new();
    law_expr.collect_vars(&mut law_vars);
    if law_vars.contains(&val_key) {
        return Err(("COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN", Some("WALL_FIREWALL2_PARAM_INDEP")));
    }

    // Solve over unbounded rationals for `domain /\ law /\ ~target`.
    let mut all_vars: BTreeSet<String> = dyn_keys.iter().cloned().collect();
    all_vars.insert(val_key.clone());
    domain.collect_vars(&mut all_vars);
    law_expr.collect_vars(&mut all_vars);
    target_expr.collect_vars(&mut all_vars);
    let vars_vec: Vec<String> = all_vars.into_iter().collect();

    let query = SmtExpr::And(vec![
        domain.clone(),
        law_expr.clone(),
        SmtExpr::Not(Box::new(target_expr.clone())),
    ]);
    match solve_smt(&query, var_sorts, budget).map_err(|e| (e.code(), None))? {
        SmtOutcome::Sat(neg_model) => {
            // Try to also find a rival holding orientation v_pos at the same dynamics d.
            let mut pos_conj = vec![domain.clone(), law_expr.clone(), target_expr.clone()];
            for dk in &dyn_keys {
                if let Some(r) = neg_model.rats.get(dk) {
                    pos_conj.push(SmtExpr::Eq(
                        Box::new(SmtExpr::Var(dk.clone())),
                        Box::new(SmtExpr::RatLit(r.clone())),
                    ));
                } else if let Some(&b) = neg_model.bools.get(dk) {
                    pos_conj.push(SmtExpr::Eq(
                        Box::new(SmtExpr::Var(dk.clone())),
                        Box::new(SmtExpr::BoolLit(b)),
                    ));
                }
            }
            let holding_val = match solve_smt(&SmtExpr::And(pos_conj), var_sorts, budget) {
                Ok(SmtOutcome::Sat(pos_model)) => {
                    encode_model_state(&pos_model, core::slice::from_ref(&val_key), var_sorts, "")
                        .get(&val_key)
                        .cloned()
                        .unwrap_or(Value::Null)
                }
                _ => Value::Null,
            };

            let mut out = verdict_obj(VERDICT_REFUTED);
            out.insert("id", Value::from(case_id));
            out.insert("mode", Value::from("situational_audit"));
            out.insert("situational_class", Value::from("SITUATIONAL_TYPE_3_EVALUATIVE_F2"));
            out.insert("wall_code", Value::from("WALL_FIREWALL2_PARAM_INDEP"));
            out.insert("projection", proj.ledger_json.clone());
            out.insert(
                "firewall2_witness",
                Value::object(&[
                    ("same_dynamics", encode_model_state(&neg_model, &dyn_keys, var_sorts, "")),
                    (
                        "rival_state",
                        encode_model_state(&neg_model, &vars_vec, var_sorts, ""),
                    ),
                    ("holding_orientation", holding_val),
                    (
                        "rival_orientation",
                        encode_model_state(&neg_model, core::slice::from_ref(&val_key), var_sorts, "")
                            .get(&val_key)
                            .cloned()
                            .unwrap_or(Value::Null),
                    ),
                ]),
            );
            if emit_certs {
                let cert = emit_type3_dcert(case_id, &law_expr, &target_expr, &neg_model)
                    .map_err(|e| (e.code(), None))?;
                attach_cert(&mut out, &cert);
            }
            Ok(out)
        }
        SmtOutcome::Unsat { farkas } => {
            let mut out = verdict_obj(if farkas.is_some() {
                VERDICT_WITNESS_FOUND
            } else {
                VERDICT_UNDECIDED_BOUNDED
            });
            out.insert("id", Value::from(case_id));
            out.insert("mode", Value::from("situational_audit"));
            out.insert("situational_class", Value::from("BENIGN_COMPRESSION"));
            out.insert("projection", proj.ledger_json.clone());
            if let Some(fw) = farkas {
                out.insert("farkas_certificate", farkas_json(&fw));
            }
            Ok(out)
        }
        SmtOutcome::OutsideWall(res) => Ok(outside_wall_json(
            case_id,
            "situational_audit",
            Some(proj.ledger_json.clone()),
            &res,
        )),
    }
}

#[allow(clippy::too_many_arguments)]
fn run_discourse_chain(
    c: &Value,
    case_id: &str,
    proj: &ProjectionInfo,
    domain: &SmtExpr,
    var_sorts: &BTreeMap<String, Sort>,
    all_vars: &mut Vec<String>,
    emit_certs: bool,
    budget: &mut SolverBudget,
) -> Result<Value, (&'static str, Option<&'static str>)> {
    let steps = c.list("steps");
    let turns = c.list("turns");
    if steps.is_empty() {
        return Err(("COMPILE_ERROR:SCHEMA_INVALID", None));
    }

    struct ParsedStep<'a> {
        raw: &'a Value,
        id: String,
        stratum: Stratum,
        pre: SmtExpr,
        post: SmtExpr,
    }

    let mut parsed_steps = Vec::with_capacity(steps.len());
    let mut step_index: BTreeMap<String, usize> = BTreeMap::new();
    let mut var_set: BTreeSet<String> = all_vars.iter().cloned().collect();
    domain.collect_vars(&mut var_set);

    for s in steps {
        let sid = s.str("id").ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?.to_string();
        if sid.is_empty() || step_index.contains_key(&sid) {
            return Err(("COMPILE_ERROR:SCHEMA_INVALID", None));
        }
        let st = Stratum::parse(s.str("stratum").unwrap_or("S1/0ax"))
            .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
        let pre = SmtExpr::parse_json(s.at("pre_expr").map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?, budget)
            .map_err(|e| (e.code(), None))?;
        let post = SmtExpr::parse_json(s.at("post_expr").map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?, budget)
            .map_err(|e| (e.code(), None))?;
        for e in [&pre, &post] {
            if let Err(res) = e.check_decidable_wall() {
                return Ok(outside_wall_json(
                    case_id,
                    "discourse_chain_audit",
                    Some(proj.ledger_json.clone()),
                    &res,
                ));
            }
            e.collect_vars(&mut var_set);
        }
        step_index.insert(sid.clone(), parsed_steps.len());
        parsed_steps.push(ParsedStep {
            raw: s,
            id: sid,
            stratum: st,
            pre,
            post,
        });
    }
    *all_vars = var_set.into_iter().collect();

    let mut step_audits = Vec::new();
    let mut any_refuted = false;
    for st in &parsed_steps {
        let q = SmtExpr::And(vec![
            domain.clone(),
            st.pre.clone(),
            SmtExpr::Not(Box::new(st.post.clone())),
        ]);
        match solve_smt(&q, var_sorts, budget).map_err(|e| (e.code(), None))? {
            SmtOutcome::Sat(model) => {
                any_refuted = true;
                step_audits.push(Value::object(&[
                    ("step_id", Value::String(st.id.clone())),
                    ("stratum", Value::from(st.raw.str("stratum").unwrap_or("S1/0ax"))),
                    ("sound_in_theory", Value::Bool(false)),
                    ("counterexample", encode_model_state(&model, all_vars, var_sorts, "")),
                ]));
            }
            SmtOutcome::Unsat { farkas } => {
                let mut item = Value::object(&[
                    ("step_id", Value::String(st.id.clone())),
                    ("stratum", Value::from(st.raw.str("stratum").unwrap_or("S1/0ax"))),
                    ("sound_in_theory", Value::Bool(true)),
                    ("counterexample", Value::Null),
                ]);
                if let Some(fw) = farkas {
                    item.insert("farkas_certificate", farkas_json(&fw));
                }
                step_audits.push(item);
            }
            SmtOutcome::OutsideWall(res) => {
                return Ok(outside_wall_json(
                    case_id,
                    "discourse_chain_audit",
                    Some(proj.ledger_json.clone()),
                    &res,
                ));
            }
        }
    }

    let mut turn_ids = BTreeSet::new();
    let mut turn_classes = Vec::new();
    let mut turn_audits = Vec::new();
    let mut any_undecided = false;
    let mut primary_cert: Option<EmittedCert> = None;
    let mut has_wall_f2 = false;

    for t in turns {
        let tid = t.str("id").ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?.to_string();
        if tid.is_empty() || !turn_ids.insert(tid.clone()) {
            return Err(("COMPILE_ERROR:SCHEMA_INVALID", None));
        }
        let from_id = t.str("from_step").ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
        let to_id = t.str("to_step").ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
        let &ia = step_index.get(from_id).ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
        let &ib = step_index.get(to_id).ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;
        let a = &parsed_steps[ia];
        let b = &parsed_steps[ib];
        let tkind = t.str("turn_kind").ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?;

        if tkind == "therefore_ought"
            || (matches!(a.stratum, Stratum::S1_0ax | Stratum::S1Std3 | Stratum::S2)
                && b.stratum == Stratum::S3)
        {
            any_refuted = true;
            has_wall_f2 = true;
            let dyn_keys: Vec<String> = if t.get("dynamics_keys").is_some() {
                t.list("dynamics_keys")
                    .iter()
                    .filter_map(|v| v.string().map(|s| s.to_string()))
                    .collect()
            } else {
                proj.resolved_verbal_keys.clone()
            };
            let s1_suf = "__f2a";
            let s2_suf = "__f2b";
            let pair_sorts = two_state_sorts(var_sorts, s1_suf, s2_suf);
            let q = SmtExpr::And(vec![
                domain.map_vars(s1_suf),
                domain.map_vars(s2_suf),
                same_verbal_expr(&dyn_keys, s1_suf, s2_suf),
                a.post.map_vars(s1_suf),
                a.post.map_vars(s2_suf),
                b.post.map_vars(s1_suf),
                SmtExpr::Not(Box::new(b.post.map_vars(s2_suf))),
            ]);
            let witness_val = match solve_smt(&q, &pair_sorts, budget) {
                Ok(SmtOutcome::Sat(model)) => Value::object(&[
                    ("state_agrees", encode_model_state(&model, all_vars, var_sorts, s1_suf)),
                    ("state_rival", encode_model_state(&model, all_vars, var_sorts, s2_suf)),
                ]),
                _ => Value::Null,
            };
            if emit_certs && primary_cert.is_none() {
                // Emit Type III cert if witness found or simple dynamic-to-evaluative witness.
                let q_single = SmtExpr::And(vec![
                    domain.clone(),
                    a.post.clone(),
                    SmtExpr::Not(Box::new(b.post.clone())),
                ]);
                if let Ok(SmtOutcome::Sat(m_single)) = solve_smt(&q_single, var_sorts, budget) {
                    if let Ok(cert) = emit_type3_dcert(&format!("{case_id}_{tid}"), &a.post, &b.post, &m_single) {
                        primary_cert = Some(cert);
                    }
                }
            }
            turn_classes.push(Value::from("FIREWALL2_SMUGGLING_TURN"));
            turn_audits.push(Value::object(&[
                ("turn_id", Value::String(tid)),
                ("turn_kind", Value::from(tkind)),
                ("audit_class", Value::from("FIREWALL2_SMUGGLING_TURN")),
                ("wall_code", Value::from("WALL_FIREWALL2_PARAM_INDEP")),
                ("witness", witness_val),
            ]));
            continue;
        }

        if matches!(tkind, "however" | "unless") {
            let gate_opt = match t.get("gate_expr") {
                Some(gv) => {
                    let ge = SmtExpr::parse_json(gv, budget).map_err(|e| (e.code(), None))?;
                    if let Err(res) = ge.check_decidable_wall() {
                        return Ok(outside_wall_json(
                            case_id,
                            "discourse_chain_audit",
                            Some(proj.ledger_json.clone()),
                            &res,
                        ));
                    }
                    Some(ge)
                }
                None => None,
            };
            let concl = match t.get("turn_conclusion_expr") {
                Some(cv) => {
                    let ce = SmtExpr::parse_json(cv, budget).map_err(|e| (e.code(), None))?;
                    if let Err(res) = ce.check_decidable_wall() {
                        return Ok(outside_wall_json(
                            case_id,
                            "discourse_chain_audit",
                            Some(proj.ledger_json.clone()),
                            &res,
                        ));
                    }
                    ce
                }
                None => a.post.clone(),
            };

            let s1_suf = "__tb";
            let s2_suf = "__ta";
            let pair_sorts = two_state_sorts(var_sorts, s1_suf, s2_suf);
            let mut conj = vec![
                domain.map_vars(s1_suf),
                domain.map_vars(s2_suf),
                same_verbal_expr(&proj.resolved_verbal_keys, s1_suf, s2_suf),
                a.pre.map_vars(s1_suf),
                a.post.map_vars(s1_suf),
                SmtExpr::Not(Box::new(b.post.map_vars(s1_suf))),
                concl.map_vars(s1_suf),
                b.pre.map_vars(s2_suf),
                b.post.map_vars(s2_suf),
                SmtExpr::Not(Box::new(a.post.map_vars(s2_suf))),
                SmtExpr::Not(Box::new(concl.map_vars(s2_suf))),
            ];
            if let Some(ref g) = gate_opt {
                conj.push(g.map_vars(s1_suf));
                conj.push(SmtExpr::Not(Box::new(g.map_vars(s2_suf))));
            }
            let query = SmtExpr::And(conj);
            match solve_smt(&query, &pair_sorts, budget).map_err(|e| (e.code(), None))? {
                SmtOutcome::Sat(model) => {
                    let class_name = if gate_opt.is_some() {
                        "GENUINE_REGIME_TURN"
                    } else {
                        any_refuted = true;
                        "UNSCOPED_CONTRADICTION"
                    };
                    let witness_val = Value::object(&[
                        ("regime_before_turn", encode_model_state(&model, all_vars, var_sorts, s1_suf)),
                        ("regime_after_turn", encode_model_state(&model, all_vars, var_sorts, s2_suf)),
                    ]);
                    let mut audit_obj = Value::object(&[
                        ("turn_id", Value::String(tid.clone())),
                        ("turn_kind", Value::from(tkind)),
                        ("audit_class", Value::from(class_name)),
                        ("witness", witness_val),
                    ]);
                    if emit_certs {
                        if let Some(ref g) = gate_opt {
                            let m1 = extract_submodel(&model, s1_suf, all_vars);
                            let m2 = extract_submodel(&model, s2_suf, all_vars);
                            let cert = emit_regime_turn_dcert(
                                &format!("{case_id}_{tid}"),
                                &proj.resolved_verbal_keys,
                                &a.pre,
                                &a.post,
                                &b.pre,
                                &b.post,
                                g,
                                &concl,
                                &m1,
                                &m2,
                            )
                            .map_err(|e| (e.code(), None))?;
                            attach_cert(&mut audit_obj, &cert);
                            if primary_cert.is_none() {
                                primary_cert = Some(cert);
                            }
                        }
                    }
                    turn_classes.push(Value::from(class_name));
                    turn_audits.push(audit_obj);
                }
                SmtOutcome::Unsat { .. } => {
                    any_undecided = true;
                    turn_classes.push(Value::from("TURN_EVIDENCE_UNDECIDED"));
                    turn_audits.push(Value::object(&[
                        ("turn_id", Value::String(tid)),
                        ("turn_kind", Value::from(tkind)),
                        ("audit_class", Value::from("TURN_EVIDENCE_UNDECIDED")),
                        ("witness", Value::Null),
                    ]));
                }
                SmtOutcome::OutsideWall(res) => {
                    return Ok(outside_wall_json(
                        case_id,
                        "discourse_chain_audit",
                        Some(proj.ledger_json.clone()),
                        &res,
                    ));
                }
            }
            continue;
        }

        // Standard compositional seam (`therefore`): check SEAM_LEAK, then deficit / SOUND_SEAM.
        let leak_q = SmtExpr::And(vec![
            domain.clone(),
            a.pre.clone(),
            a.post.clone(),
            SmtExpr::Not(Box::new(b.pre.clone())),
            SmtExpr::Not(Box::new(b.post.clone())),
        ]);
        match solve_smt(&leak_q, var_sorts, budget).map_err(|e| (e.code(), None))? {
            SmtOutcome::Sat(leak_model) => {
                any_refuted = true;
                let mut audit_obj = Value::object(&[
                    ("turn_id", Value::String(tid.clone())),
                    ("turn_kind", Value::from(tkind)),
                    ("audit_class", Value::from("SEAM_LEAK")),
                    ("seam_leak_witness", encode_model_state(&leak_model, all_vars, var_sorts, "")),
                    ("seam_deficit_witness", encode_model_state(&leak_model, all_vars, var_sorts, "")),
                ]);
                if emit_certs {
                    let cert = emit_seam_leak_dcert(
                        &format!("{case_id}_{tid}"),
                        &a.pre,
                        &a.post,
                        &b.pre,
                        &b.post,
                        &leak_model,
                    )
                    .map_err(|e| (e.code(), None))?;
                    attach_cert(&mut audit_obj, &cert);
                    if primary_cert.is_none() {
                        primary_cert = Some(cert);
                    }
                }
                turn_classes.push(Value::from("SEAM_LEAK"));
                turn_audits.push(audit_obj);
            }
            SmtOutcome::Unsat { .. } => {
                let deficit_q = SmtExpr::And(vec![
                    domain.clone(),
                    a.post.clone(),
                    SmtExpr::Not(Box::new(b.pre.clone())),
                ]);
                match solve_smt(&deficit_q, var_sorts, budget).map_err(|e| (e.code(), None))? {
                    SmtOutcome::Unsat { farkas } => {
                        let mut audit_obj = Value::object(&[
                            ("turn_id", Value::String(tid.clone())),
                            ("turn_kind", Value::from(tkind)),
                            ("audit_class", Value::from("SOUND_SEAM")),
                            ("seam_leak_witness", Value::Null),
                            ("seam_deficit_witness", Value::Null),
                        ]);
                        if let Some(fw) = farkas {
                            audit_obj.insert("farkas_certificate", farkas_json(&fw));
                            if emit_certs {
                                let cert = emit_farkas_dcert(&format!("{case_id}_{tid}"), &fw)
                                    .map_err(|e| (e.code(), None))?;
                                attach_cert(&mut audit_obj, &cert);
                                if primary_cert.is_none() {
                                    primary_cert = Some(cert);
                                }
                            }
                        }
                        turn_classes.push(Value::from("SOUND_SEAM"));
                        turn_audits.push(audit_obj);
                    }
                    SmtOutcome::Sat(def_model) => {
                        any_refuted = true;
                        let end_q = SmtExpr::And(vec![
                            domain.clone(),
                            a.pre.clone(),
                            SmtExpr::Not(Box::new(b.post.clone())),
                        ]);
                        let (class_name, end_farkas) = match solve_smt(&end_q, var_sorts, budget)
                            .map_err(|e| (e.code(), None))?
                        {
                            SmtOutcome::Sat(_) => ("TURN_EVIDENCE_UNDECIDED", None),
                            SmtOutcome::Unsat { farkas } => ("SEAM_DEFICIT_ONLY", farkas),
                            SmtOutcome::OutsideWall(res) => {
                                return Ok(outside_wall_json(
                                    case_id,
                                    "discourse_chain_audit",
                                    Some(proj.ledger_json.clone()),
                                    &res,
                                ));
                            }
                        };
                        let mut audit_obj = Value::object(&[
                            ("turn_id", Value::String(tid.clone())),
                            ("turn_kind", Value::from(tkind)),
                            ("audit_class", Value::from(class_name)),
                            ("seam_leak_witness", Value::Null),
                            ("seam_deficit_witness", encode_model_state(&def_model, all_vars, var_sorts, "")),
                        ]);
                        if let Some(fw) = end_farkas {
                            audit_obj.insert("end_to_end_farkas", farkas_json(&fw));
                            if emit_certs {
                                if let Ok(cert) = emit_farkas_dcert(&format!("{case_id}_{tid}_end"), &fw) {
                                    attach_cert(&mut audit_obj, &cert);
                                    if primary_cert.is_none() {
                                        primary_cert = Some(cert);
                                    }
                                }
                            }
                        }
                        turn_classes.push(Value::from(class_name));
                        turn_audits.push(audit_obj);
                    }
                    SmtOutcome::OutsideWall(res) => {
                        return Ok(outside_wall_json(
                            case_id,
                            "discourse_chain_audit",
                            Some(proj.ledger_json.clone()),
                            &res,
                        ));
                    }
                }
            }
            SmtOutcome::OutsideWall(res) => {
                return Ok(outside_wall_json(
                    case_id,
                    "discourse_chain_audit",
                    Some(proj.ledger_json.clone()),
                    &res,
                ));
            }
        }
    }

    let verdict = if any_refuted {
        VERDICT_REFUTED
    } else if any_undecided {
        VERDICT_UNDECIDED_BOUNDED
    } else {
        VERDICT_WITNESS_FOUND
    };
    let mut out = verdict_obj(verdict);
    out.insert("id", Value::from(case_id));
    out.insert("mode", Value::from("discourse_chain_audit"));
    out.insert("projection", proj.ledger_json.clone());
    out.insert("step_audits", Value::Array(step_audits));
    out.insert("turn_classes", Value::Array(turn_classes));
    out.insert("turn_audits", Value::Array(turn_audits));
    if has_wall_f2 {
        out.insert("wall_code", Value::from("WALL_FIREWALL2_PARAM_INDEP"));
    }
    if let Some(cert) = primary_cert {
        attach_cert(&mut out, &cert);
    }
    Ok(out)
}

fn decode_scalar_model(
    obs: &Value,
    var_sorts: &BTreeMap<String, Sort>,
) -> Result<SmtModel, (&'static str, Option<&'static str>)> {
    let Value::Object(m) = obs else {
        return Err(("COMPILE_ERROR:SCHEMA_INVALID", None));
    };
    let mut bools = BTreeMap::new();
    let mut rats = BTreeMap::new();
    let mut labels = BTreeMap::new();
    for (k, v) in m {
        match v {
            Value::Bool(b) => {
                bools.insert(k.clone(), *b);
            }
            Value::String(s) => {
                if var_sorts.get(k) == Some(&Sort::Real) {
                    let r = Rat::from_value(v).map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?;
                    rats.insert(k.clone(), r);
                } else {
                    labels.insert(k.clone(), s.clone());
                }
            }
            _ => {
                let r = Rat::from_value(v).map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?;
                rats.insert(k.clone(), r);
            }
        }
    }
    Ok(SmtModel {
        bools,
        rats,
        labels,
    })
}

fn canonical_obs_key(obs: &Value) -> Result<Vec<(String, String)>, (&'static str, Option<&'static str>)> {
    let Value::Object(m) = obs else {
        return Err(("COMPILE_ERROR:SCHEMA_INVALID", None));
    };
    let mut key = Vec::with_capacity(m.len());
    for (k, v) in m {
        let tag = match v {
            Value::Bool(b) => format!("B:{b}"),
            Value::String(s) => format!("S:{s}"),
            _ => {
                let r = Rat::from_value(v).map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?;
                format!("R:{}/{}", r.num_string(), r.den_string())
            }
        };
        key.push((k.clone(), tag));
    }
    Ok(key)
}

fn run_situation_confrontation(
    c: &Value,
    case_id: &str,
    proj: &ProjectionInfo,
    var_sorts: &BTreeMap<String, Sort>,
    budget: &mut SolverBudget,
) -> Result<Value, (&'static str, Option<&'static str>)> {
    let obs_raw = c
        .at("observed_situation")
        .map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?;
    let obs_model = decode_scalar_model(obs_raw, var_sorts)?;
    let real_holds = c.get("real_holds").and_then(Value::bool);

    let mut failed_kept = Vec::new();
    let mut failed_hidden = Vec::new();
    for p in c.list("premises") {
        let pid = p
            .str("id")
            .ok_or(("COMPILE_ERROR:SCHEMA_INVALID", None))?
            .to_string();
        let pe = SmtExpr::parse_json(
            p.at("expr").map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?,
            budget,
        )
        .map_err(|e| (e.code(), None))?;
        if !eval_bool_host(&pe, &obs_model) {
            if proj.premise_statuses.get(&pid).map(|s| s == "KEPT").unwrap_or(false) {
                failed_kept.push(Value::String(pid));
            } else {
                failed_hidden.push(Value::String(pid));
            }
        }
    }

    let concl_expr = SmtExpr::parse_json(
        c.at("conclusion_expr")
            .map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?,
        budget,
    )
    .map_err(|e| (e.code(), None))?;
    let model_holds = eval_bool_host(&concl_expr, &obs_model);

    // Check model-fiber collapse across world_observations + observed_twin + primary observation.
    let mut outcomes: BTreeMap<Vec<(String, String)>, (bool, bool, Option<Value>, Option<Value>)> =
        BTreeMap::new();
    let mut record_world = |w: &Value| -> Result<(), (&'static str, Option<&'static str>)> {
        if let Some(rh) = w.get("real_holds").and_then(Value::bool) {
            let sit = w
                .at("observed_situation")
                .map_err(|_| ("COMPILE_ERROR:SCHEMA_INVALID", None))?;
            let key = canonical_obs_key(sit)?;
            let entry = outcomes.entry(key).or_insert((false, false, None, None));
            if rh {
                entry.0 = true;
                if entry.2.is_none() {
                    entry.2 = Some(sit.clone());
                }
            } else {
                entry.1 = true;
                if entry.3.is_none() {
                    entry.3 = Some(sit.clone());
                }
            }
        }
        Ok(())
    };
    record_world(c)?;
    if let Some(twin) = c.get("observed_twin") {
        record_world(twin)?;
    }
    for w in c.list("world_observations") {
        record_world(w)?;
    }
    let collapse = outcomes.values().find(|(t, f, _, _)| *t && *f);
    let split = collapse.is_some();

    let (attr, verdict) = if !failed_kept.is_empty() {
        ("ATTRIBUTION_VISIBLE_PREMISE_MISMATCH", VERDICT_REFUTED)
    } else if !failed_hidden.is_empty() {
        ("ATTRIBUTION_KER_PI_LANG", VERDICT_REFUTED)
    } else if model_holds && (real_holds == Some(false) || split) {
        ("ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT", VERDICT_REFUTED)
    } else if !model_holds && real_holds == Some(false) {
        ("ATTRIBUTION_MODEL_PREDICTED_FAILURE", VERDICT_WITNESS_FOUND)
    } else {
        ("ATTRIBUTION_CONSISTENT_NOT_ETERNAL", VERDICT_UNDECIDED_BOUNDED)
    };

    let mut out = verdict_obj(verdict);
    out.insert("id", Value::from(case_id));
    out.insert("mode", Value::from("situation_confrontation"));
    out.insert("attribution", Value::from(attr));
    out.insert("projection", proj.ledger_json.clone());
    out.insert("model_holds", Value::Bool(model_holds));
    out.insert("model_fiber_split_witnessed", Value::Bool(split));
    out.insert("failed_kept_premises", Value::Array(failed_kept));
    out.insert("failed_hidden_premises", Value::Array(failed_hidden));
    if let Some((_, _, w_true, w_false)) = collapse {
        out.insert("wall_code", Value::from("WALL_MODEL_FIBER_COLLAPSE"));
        out.insert(
            "collapse_witness",
            Value::object(&[
                ("shared_model_image", w_true.clone().unwrap_or(Value::Null)),
                ("world_holds_image", w_true.clone().unwrap_or(Value::Null)),
                ("world_fails_image", w_false.clone().unwrap_or(Value::Null)),
            ]),
        );
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use daoli_core::json;

    #[test]
    fn unbounded_type1_split_and_ablation() {
        let req = json::parse(
            r#"{
                "id": "unbounded_t1",
                "mode": "situational_audit",
                "stratum": "S1/0ax",
                "profile": "wen_compact",
                "variables": [
                    {"name": "x", "role": "state", "stratum": "S1/0ax", "in_verbal": true},
                    {"name": "reserve", "role": "reserve", "stratum": "S1/0ax", "in_verbal": false}
                ],
                "premises": [
                    {"id": "p_kept", "kind": "dynamic_premise", "stratum": "S1/0ax", "verbal_status": "KEPT", "expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "0", "den": "1"}}},
                    {"id": "p_drop_essential", "kind": "threshold", "stratum": "S1/0ax", "verbal_status": "DROPPED", "expr": {"op": "gt", "left": {"op": "var", "name": "reserve"}, "right": {"op": "rat", "num": "1", "den": "2"}}},
                    {"id": "p_drop_redundant", "kind": "dynamic_premise", "stratum": "S1/0ax", "verbal_status": "DROPPED", "expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "-1", "den": "1"}}}
                ],
                "conclusion_expr": {"op": "gt", "left": {"op": "add", "args": [{"op": "var", "name": "x"}, {"op": "var", "name": "reserve"}]}, "right": {"op": "rat", "num": "1", "den": "2"}}
            }"#,
        )
        .unwrap();
        let out = audit_unbounded(&req);
        assert_eq!(out.str("verdict"), Some("REFUTED"));
        assert_eq!(out.str("situational_class"), Some("SITUATIONAL_TYPE_1_PREMISE"));
        let ab = out.list("ablation_report");
        assert_eq!(ab[0].str("ablation_status"), Some("SEPARATING_ESSENTIAL"));
        assert_eq!(ab[1].str("ablation_status"), Some("REDUNDANT_IN_THEORY"));
        assert!(ab[1].get("farkas_certificate").is_some());
        assert!(out.get("dcert").is_some());
    }

    #[test]
    fn sound_seam_farkas_and_seam_leak_and_regime_turn() {
        let sound_req = json::parse(
            r#"{
                "id": "sound_seam",
                "mode": "discourse_chain_audit",
                "variables": [{"name": "x", "role": "state", "stratum": "S1/0ax", "in_verbal": true}],
                "steps": [
                    {"id": "s1", "stratum": "S1/0ax", "pre_expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "3", "den": "1"}}, "post_expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "2", "den": "1"}}},
                    {"id": "s2", "stratum": "S1/0ax", "pre_expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "1", "den": "1"}}, "post_expr": {"op": "gt", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "0", "den": "1"}}}
                ],
                "turns": [{"id": "t1", "from_step": "s1", "to_step": "s2", "turn_kind": "therefore"}]
            }"#,
        )
        .unwrap();
        let out_sound = audit_unbounded(&sound_req);
        assert_eq!(out_sound.str("verdict"), Some("WITNESS_FOUND"));
        assert_eq!(out_sound.list("turn_classes"), &[Value::from("SOUND_SEAM")]);
        assert!(out_sound.get("dcert").is_some());

        let leak_req = json::parse(
            r#"{
                "id": "leak_seam",
                "mode": "discourse_chain_audit",
                "variables": [{"name": "x", "role": "state", "stratum": "S1/0ax", "in_verbal": true}],
                "steps": [
                    {"id": "s1", "stratum": "S1/0ax", "pre_expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "1", "den": "1"}}, "post_expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "1", "den": "1"}}},
                    {"id": "s2", "stratum": "S1/0ax", "pre_expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "5", "den": "1"}}, "post_expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "5", "den": "1"}}}
                ],
                "turns": [{"id": "t1", "from_step": "s1", "to_step": "s2", "turn_kind": "therefore"}]
            }"#,
        )
        .unwrap();
        let out_leak = audit_unbounded(&leak_req);
        assert_eq!(out_leak.str("verdict"), Some("REFUTED"));
        assert_eq!(out_leak.list("turn_classes"), &[Value::from("SEAM_LEAK")]);
        assert!(out_leak.get("dcert").is_some());
    }

    #[test]
    fn outside_walls_honest_stops() {
        // 1. Nonlinear -> WALL_UNDECIDABLE_DELEGATE
        let nl = json::parse(
            r#"{
                "id": "nl_wall",
                "mode": "situational_audit",
                "variables": [
                    {"name": "x", "role": "state", "stratum": "S1/0ax", "in_verbal": true},
                    {"name": "y", "role": "reserve", "stratum": "S1/0ax", "in_verbal": false}
                ],
                "premises": [],
                "conclusion_expr": {"op": "ge", "left": {"op": "mul", "left": {"op": "var", "name": "x"}, "right": {"op": "var", "name": "y"}}, "right": {"op": "rat", "num": "1", "den": "1"}}
            }"#,
        )
        .unwrap();
        let out_nl = audit_unbounded(&nl);
        assert_eq!(out_nl.str("wall_code"), Some("WALL_UNDECIDABLE_DELEGATE"));
        assert_eq!(out_nl.str("verdict"), Some("UNBOUNDED_DELEGATE_TO_LEAN"));
        assert!(out_nl.get("residual_obligation").is_some());

        // 2. Firewall-2 smuggling -> WALL_FIREWALL2_PARAM_INDEP
        let f2 = json::parse(
            r#"{
                "id": "f2_smuggle",
                "mode": "situational_audit",
                "stratum": "S1/0ax",
                "variables": [{"name": "x", "role": "state", "stratum": "S1/0ax", "in_verbal": true}],
                "premises": [],
                "conclusion_stratum": "S3",
                "conclusion_expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "0", "den": "1"}}
            }"#,
        )
        .unwrap();
        let out_f2 = audit_unbounded(&f2);
        assert_eq!(out_f2.str("wall_code"), Some("WALL_FIREWALL2_PARAM_INDEP"));
        assert_eq!(out_f2.str("verdict"), Some("COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN"));

        // 3. Model-fiber collapse -> WALL_MODEL_FIBER_COLLAPSE
        let mc = json::parse(
            r#"{
                "id": "mc_wall",
                "mode": "situation_confrontation",
                "variables": [{"name": "x", "role": "state", "stratum": "S1/0ax", "in_verbal": true}],
                "premises": [],
                "conclusion_expr": {"op": "ge", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "0", "den": "1"}},
                "observed_situation": {"x": 1},
                "real_holds": false,
                "observed_twin": {"observed_situation": {"x": 1}, "real_holds": true}
            }"#,
        )
        .unwrap();
        let out_mc = audit_unbounded(&mc);
        assert_eq!(out_mc.str("wall_code"), Some("WALL_MODEL_FIBER_COLLAPSE"));
        assert_eq!(out_mc.get("model_fiber_split_witnessed"), Some(&Value::Bool(true)));
        assert_eq!(out_mc.str("verdict"), Some("REFUTED"));
    }
}
