//! `daoli-smt`: Exact zero-float symbolic SMT solver (`QF_LRA` + `Bool/CDCL(T)` + `EUF`)
//! and unbounded-carrier Situationality / Projection-Loss (`PRC3`) engine.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod audit;
pub mod budget;
pub mod cdcl;
pub mod cert;
pub mod euf;
pub mod expr;
pub mod lra;
pub mod sitop_hint;

use alloc::collections::BTreeMap;
use alloc::string::ToString;

use daoli_core::json::Value;

use crate::budget::SolverBudget;
use crate::cdcl::{solve_smt, SmtOutcome};
use crate::cert::emit_farkas_dcert;
use crate::expr::{SmtExpr, Sort};

/// Direct SMT solver JSON entrypoint (`OP_SOLVE_SMT`).
pub fn solve_json(v: &Value) -> Value {
    let mut budget = SolverBudget::default();
    let mut var_sorts = BTreeMap::new();
    for var in v.list("variables") {
        if let (Some(name), Some(sort_s)) = (var.str("name"), var.str("sort")) {
            if let Some(sort) = Sort::from_str_name(sort_s) {
                var_sorts.insert(name.to_string(), sort);
            }
        }
    }
    let expr_val = match v.get("formula").or_else(|| v.get("expr")) {
        Some(e) => e,
        None => {
            return Value::object(&[(
                "error",
                Value::object(&[("code", Value::from("COMPILE_ERROR:SCHEMA_INVALID"))]),
            )])
        }
    };
    let formula = match SmtExpr::parse_json(expr_val, &mut budget) {
        Ok(f) => f,
        Err(e) => {
            return Value::object(&[(
                "error",
                Value::object(&[("code", Value::from(e.code()))]),
            )])
        }
    };
    let emit_cert = v.flag("emit_dcert");
    let case_id = v.str("id").unwrap_or("smt_query");
    match solve_smt(&formula, &var_sorts, &mut budget) {
        Ok(SmtOutcome::Sat(model)) => {
            let mut rats = BTreeMap::new();
            for (k, r) in &model.rats {
                rats.insert(k.clone(), r.wire());
            }
            let mut bools = BTreeMap::new();
            for (k, &b) in &model.bools {
                bools.insert(k.clone(), Value::Bool(b));
            }
            let mut labels = BTreeMap::new();
            for (k, s) in &model.labels {
                labels.insert(k.clone(), Value::String(s.clone()));
            }
            Value::object(&[
                ("status", Value::from("SAT")),
                (
                    "model",
                    Value::object(&[
                        ("rats", Value::Object(rats)),
                        ("bools", Value::Object(bools)),
                        ("labels", Value::Object(labels)),
                    ]),
                ),
            ])
        }
        Ok(SmtOutcome::Unsat { farkas }) => {
            let mut out = Value::object(&[("status", Value::from("UNSAT"))]);
            if let Some(fw) = farkas {
                out.insert("farkas_verified", Value::Bool(fw.cert.verify(&fw.constraints)));
                out.insert(
                    "multipliers",
                    Value::Array(
                        fw.cert
                            .multipliers
                            .iter()
                            .map(|(i, l)| {
                                Value::object(&[
                                    ("constraint_index", Value::number(*i)),
                                    ("lambda", l.wire()),
                                ])
                            })
                            .collect(),
                    ),
                );
                if emit_cert {
                    if let Ok(cert) = emit_farkas_dcert(case_id, &fw) {
                        out.insert("lean4", Value::String(cert.lean4));
                        out.insert(
                            "certificate",
                            Value::Array(
                                cert.certificate
                                    .iter()
                                    .map(|&b| Value::number(b as usize))
                                    .collect(),
                            ),
                        );
                        out.insert(
                            "goal",
                            Value::Array(
                                cert.goal
                                    .iter()
                                    .map(|&b| Value::number(b as usize))
                                    .collect(),
                            ),
                        );
                    }
                }
            }
            out
        }
        Ok(SmtOutcome::OutsideWall(res)) => Value::object(&[
            ("status", Value::from("WALL_UNDECIDABLE_DELEGATE")),
            ("verdict", Value::from(audit::VERDICT_UNBOUNDED_DELEGATE)),
            ("exit_code", Value::number(0)),
            ("wall_code", Value::from("WALL_UNDECIDABLE_DELEGATE")),
            (
                "residual_obligation",
                Value::object(&[
                    ("reason", Value::String(res.reason)),
                    (
                        "operators",
                        Value::Array(res.operators.into_iter().map(Value::String).collect()),
                    ),
                    (
                        "variables",
                        Value::Array(res.variables.into_iter().map(Value::String).collect()),
                    ),
                    ("lean_stub", Value::String(res.lean_stub)),
                ]),
            ),
        ]),
        Err(e) => Value::object(&[(
            "error",
            Value::object(&[("code", Value::from(e.code()))]),
        )]),
    }
}
