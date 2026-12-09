//! `Op 14` (`cgg-wall3-v1`): Immanent Causal Unfolding & Transition Certification -> `daoli-kernel`.
//!
//! Compiles finite unfolding configurations (`UnfoldingState` / `loci`, `couplings`,
//! `unfolding_step`, `trajectory`) into genuine `"DCERT\x01"` kernel certificates
//! starting from `lower_ucic::cgg_prelude_decls()` (`ConstId 1..=34`) with domain
//! declarations at `id >= 100`, verified via `daoli_kernel::verify_dcert_against_goal_bundle`
//! (and optional in-memory Lean 4 text export via `daoli_kernel::export_env_to_lean4`).
//!
//! Pre-kernel gates run in strict order:
//! 1. Syntax & Schema (`E-CGG-SYNTAX` / `E-CGG-LIMIT`, exact `"p/q"` rationals or `i64`, zero floats)
//! 2. Firewall 2 (`REJECTED_FW2`, `E-CGG-FW2-SMUGGLE`)
//! 3. Rule 2 (`UNDECIDED_UNMAPPED_YET`)
//! 4. Wall 4 / Undecidability Boundary (`WALL_UNDECIDABLE_DELEGATE`)
//! 5. Isolated Reading `[U]` (`REJECTED_READING_U`, `E-CGG-FW2-TAINT`)
//!
//! `#![no_std]`, `#![forbid(unsafe_code)]`, zero floats.

#![forbid(unsafe_code)]

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;


use crate::ir::{Diagnostic, Stratum};
use crate::json::Value;
use crate::wire_v1::{
    OVERALL_CERTIFICATION, ROLE_RETRACTION, STATUS_KERNEL_REJECTED, STATUS_REJECTED_FW2,
    STATUS_REJECTED_READING_U, STATUS_UNMAPPED, WIRE_SCHEMA_VERSION,
};


mod builder;
mod goals;
mod parse;
mod provers;

use builder::*;
use goals::*;
use parse::*;
use provers::*;

pub use goals::build_independent_goal_bundle;
pub use parse::{
    Op14TheoremKind, MAX_CGG_COUPLINGS, MAX_CGG_TRAJECTORY_EDGES, MAX_CGG_UNFOLDING_NODES,
    MAX_SUPPORT_FLOW_DEN, MAX_SUPPORT_FLOW_NAT, STATUS_FINITE_MODEL_PROVED,
    STATUS_NORMATIVE_OFFER_UNANCHORED, STATUS_REJECTED_BACKACTION, STATUS_REJECTED_COUPLED_LOCUS,
    STATUS_REJECTED_RESERVE_DEPLETED, STATUS_WALL_UNDECIDABLE,
};

impl ParsedBundle {
    fn to_folded_bundle(&self, thm_kind: Op14TheoremKind) -> ParsedBundle {
        if self.steps.is_empty() {
            return self.clone();
        }
        let mut out = self.clone();
        out.stratum = self.effective_stratum;
        let last = self.steps.last().expect("non-empty steps");
        match thm_kind {
            Op14TheoremKind::UnfoldingStep => {
                let chosen = self
                    .steps
                    .iter()
                    .rev()
                    .find(|s| !s.preconditions_hold)
                    .unwrap_or(last);
                out.step = chosen.to_parsed_step();
            }
            Op14TheoremKind::UncoupledInvariance => {
                out.step = last.to_parsed_step();
                out.couplings = last.couplings.clone();
            }
            Op14TheoremKind::ConditionalNonDisturbance => {
                let chosen = self
                    .steps
                    .iter()
                    .rev()
                    .find(|s| s.couplings.iter().any(|c| c.has_disturbance))
                    .unwrap_or(last);
                out.couplings = chosen.couplings.clone();
                out.claim_non_disturbance = chosen.claim_non_disturbance;
            }
            Op14TheoremKind::OpenFutureOrCapture => {}
        }
        out
    }

    fn single_step_view(&self, ms: &ParsedMultiStep) -> ParsedBundle {
        let mut out = self.clone();
        out.stratum = self.effective_stratum;
        out.steps = Vec::new();
        out.step = ms.to_parsed_step();
        out.couplings = ms.couplings.clone();
        out.claim_non_disturbance = ms.claim_non_disturbance;
        out.emit_goal_dcert = false;
        out.export_lean = false;
        out.caller_goal_dcert = None;
        out.caller_goal_dcerts = BTreeMap::new();
        out.caller_goal_sha256 = None;
        out.caller_goal_sha256s = BTreeMap::new();
        out
    }
}

fn step_to_situation_value(
    raw_bundle_val: &Value,
    ms: &ParsedMultiStep,
    effective_stratum: Stratum,
) -> Value {
    let edges_val: Vec<Value> = ms
        .causal_edges
        .iter()
        .map(|(u, v)| Value::Array(vec![Value::from(u.as_str()), Value::from(v.as_str())]))
        .collect();
    let step_val = Value::object(&[
        ("verb", Value::from(ms.verb.as_str())),
        ("preconditions_hold", Value::Bool(ms.preconditions_hold)),
        (
            "expected_step_admissible",
            Value::Bool(ms.expected_step_admissible),
        ),
        (
            "mutated_loci",
            str_array(ms.mutated_loci.iter().map(|s| s.as_str())),
        ),
        ("observed_locus", Value::from(ms.observed_locus.as_str())),
        (
            "coupled_loci",
            str_array(ms.coupled_loci.iter().map(|s| s.as_str())),
        ),
        ("causal_edges", Value::Array(edges_val)),
    ]);
    let mut items: Vec<(&str, Value)> = vec![
        ("schema_version", Value::from(WIRE_SCHEMA_VERSION)),
        ("stratum", Value::from(effective_stratum.as_str())),
        (
            "claim_non_disturbance",
            Value::Bool(ms.claim_non_disturbance),
        ),
        ("unfolding_step", step_val),
    ];
    if let Some(loci_v) = raw_bundle_val.get("loci") {
        items.push(("loci", loci_v.clone()));
    }
    if let Some(ref c_v) = ms.raw_couplings_val {
        items.push(("couplings", c_v.clone()));
    } else if let Some(c_v) = raw_bundle_val.get("couplings") {
        items.push(("couplings", c_v.clone()));
    }
    if let Some(sf_v) = raw_bundle_val.get("support_flows") {
        items.push(("support_flows", sf_v.clone()));
    }
    Value::object(&items)
}

/// Compile a proof `"DCERT\x01"` and independent goal `"DCERT\x01"` for a single theorem kind.
pub fn prove_theorem_dcert(
    situation: &Value,
    thm_kind: Op14TheoremKind,
) -> Result<(Vec<u8>, Vec<u8>), Diagnostic> {
    let parsed = parse_bundle(situation)?;
    let bundle = parsed.to_folded_bundle(thm_kind);
    let cert_bytes = match thm_kind {
        Op14TheoremKind::UnfoldingStep => build_unfolding_step_cert(&bundle)?.1,
        Op14TheoremKind::UncoupledInvariance => match build_uncoupled_invariance_cert(&bundle)? {
            InvarianceBuild::Cert(b) => b,
            InvarianceBuild::RejectedCoupled(msg) => {
                return Err(Diagnostic::err("E-CGG-COUPLED-LOCUS", msg))
            }
        },
        Op14TheoremKind::ConditionalNonDisturbance => {
            build_conditional_non_disturbance_cert(&bundle)?.1
        }
        Op14TheoremKind::OpenFutureOrCapture => match build_open_future_or_capture_cert(&bundle)? {
            TrajectoryBuild::Cert { cert_bytes, .. } => cert_bytes,
            TrajectoryBuild::Rejected(msg) => {
                return Err(Diagnostic::err("E-CGG-TRAJECTORY-REJECTED", msg))
            }
        },
    };
    let goal_bytes = build_independent_goal_bundle(situation, thm_kind)?;
    Ok((cert_bytes, goal_bytes))
}

// ---------------------------------------------------------------------------
// Op 14 Entry Point
// ---------------------------------------------------------------------------

fn diag_json(code: &str, message: &str) -> Value {
    Value::object(&[("code", Value::from(code)), ("message", Value::from(message))])
}

fn str_array<'a>(items: impl Iterator<Item = &'a str>) -> Value {
    Value::Array(items.map(Value::from).collect())
}

fn execute_multi_step(
    bundle: &ParsedBundle,
    val: &Value,
    mut out: Value,
) -> Result<Value, Diagnostic> {
    let raw_bundle_val = match val.get("bundle") {
        Some(b @ Value::Object(_)) => b,
        _ => val,
    };
    let total_steps = bundle.steps.len();
    let mut step_verdicts: Vec<Value> = Vec::with_capacity(total_steps);
    let mut any_reserve_depleted = false;

    for ms in &bundle.steps {
        let step_bundle = bundle.single_step_view(ms);
        let step_val = step_to_situation_value(raw_bundle_val, ms, bundle.effective_stratum);
        let mut sv = Value::object(&[
            ("step_index", Value::u64_num(ms.step_index as u64)),
            ("stratum", Value::from(ms.stratum.as_str())),
            ("verb", Value::from(ms.verb.as_str())),
            ("reserve_depleted", Value::Bool(ms.reserve_depleted)),
        ]);
        if let Some((_, ref rb)) = ms.reserve_before {
            sv.insert("reserve_before", Value::from(rb.as_str()));
        }
        if let Some((_, ref ra)) = ms.reserve_after {
            sv.insert("reserve_after", Value::from(ra.as_str()));
        }
        if let Some((_, ref fl)) = ms.floor {
            sv.insert("floor", Value::from(fl.as_str()));
        }

        if ms.reserve_depleted {
            any_reserve_depleted = true;
        }

        for target in &bundle.theorem_targets {
            match target.as_str() {
                "thm_unfolding_step" => match prove_unfolding_step(&step_bundle, &step_val) {
                    Ok(StepOutcome::Verified(vt)) => {
                        sv.insert(
                            "thm_unfolding_step",
                            Value::object(&[
                                ("branch", Value::from(vt.branch.as_str())),
                                ("sha256", Value::from(vt.sha256.as_str())),
                                ("dcert_len", Value::number(vt.dcert_len)),
                            ]),
                        );
                    }
                    Ok(StepOutcome::RejectedPrecondition(vt)) => {
                        let msg = format!(
                            "step {} preconditions_hold=false while expected_step_admissible=true",
                            ms.step_index
                        );
                        sv.insert("ok", Value::Bool(false));
                        sv.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                        sv.insert("error_code", Value::from("E-CGG-PRECONDITION-BLOCKED"));
                        step_verdicts.push(sv);
                        out.insert("ok", Value::Bool(false));
                        out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                        out.insert("error", diag_json("E-CGG-PRECONDITION-BLOCKED", &msg));
                        out.insert(
                            "error_codes",
                            str_array(["E-CGG-PRECONDITION-BLOCKED"].into_iter()),
                        );
                        out.insert("failing_step_index", Value::u64_num(ms.step_index as u64));
                        out.insert("steps_folded", Value::number(step_verdicts.len()));
                        out.insert("total_steps", Value::number(total_steps));
                        out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                        out.insert("step_verdicts", Value::Array(step_verdicts));
                        out.insert("refutation_witness", vt.to_json());
                        return Ok(out);
                    }
                    Ok(StepOutcome::RejectedSupportFlow(vt)) => {
                        let msg = format!(
                            "step {} support_flows budget depleted (reserve_before + supply < draw + floor) while expected_step_admissible=true",
                            ms.step_index
                        );
                        sv.insert("ok", Value::Bool(false));
                        sv.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                        sv.insert("error_code", Value::from("E-CGG-SUPPORT-FLOW-DEPLETED"));
                        step_verdicts.push(sv);
                        out.insert("ok", Value::Bool(false));
                        out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                        out.insert("error", diag_json("E-CGG-SUPPORT-FLOW-DEPLETED", &msg));
                        out.insert(
                            "error_codes",
                            str_array(["E-CGG-SUPPORT-FLOW-DEPLETED"].into_iter()),
                        );
                        out.insert("failing_step_index", Value::u64_num(ms.step_index as u64));
                        out.insert("steps_folded", Value::number(step_verdicts.len()));
                        out.insert("total_steps", Value::number(total_steps));
                        out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                        out.insert("step_verdicts", Value::Array(step_verdicts));
                        out.insert("refutation_witness", vt.to_json());
                        return Ok(out);
                    }
                    Err(VerifyErr::Diag(d)) => return Err(d),
                    Err(VerifyErr::KernelRejected(d)) => {
                        sv.insert("ok", Value::Bool(false));
                        sv.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                        sv.insert("error_code", Value::from(d.code));
                        step_verdicts.push(sv);
                        out.insert("ok", Value::Bool(false));
                        out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                        out.insert("code", Value::from(d.code));
                        out.insert("error", d.to_json());
                        out.insert("error_codes", str_array([d.code].into_iter()));
                        out.insert("failing_step_index", Value::u64_num(ms.step_index as u64));
                        out.insert("steps_folded", Value::number(step_verdicts.len()));
                        out.insert("total_steps", Value::number(total_steps));
                        out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                        out.insert("step_verdicts", Value::Array(step_verdicts));
                        return Ok(out);
                    }
                },
                "thm_uncoupled_invariance" => {
                    match prove_uncoupled_invariance(&step_bundle, &step_val) {
                        Ok(InvarianceOutcome::Verified(vt)) => {
                            sv.insert(
                                "thm_uncoupled_invariance",
                                Value::object(&[
                                    ("branch", Value::from(vt.branch.as_str())),
                                    ("sha256", Value::from(vt.sha256.as_str())),
                                    ("dcert_len", Value::number(vt.dcert_len)),
                                ]),
                            );
                        }
                        Ok(InvarianceOutcome::RejectedCoupled(msg)) => {
                            let full_msg = format!("step {}: {msg}", ms.step_index);
                            let ref_wit = Value::object(&[
                                ("name", Value::from("thm_uncoupled_invariance")),
                                ("theorem", Value::from("thm_uncoupled_invariance")),
                                ("branch", Value::from("coupled_locus_refuted")),
                                ("step_index", Value::u64_num(ms.step_index as u64)),
                                ("observed_locus", Value::from(ms.observed_locus.as_str())),
                                (
                                    "mutated_loci",
                                    str_array(ms.mutated_loci.iter().map(|s| s.as_str())),
                                ),
                                ("message", Value::from(full_msg.as_str())),
                            ]);
                            sv.insert("ok", Value::Bool(false));
                            sv.insert("status", Value::from(STATUS_REJECTED_COUPLED_LOCUS));
                            sv.insert("error_code", Value::from("E-CGG-COUPLED-LOCUS"));
                            step_verdicts.push(sv);
                            out.insert("ok", Value::Bool(false));
                            out.insert("status", Value::from(STATUS_REJECTED_COUPLED_LOCUS));
                            out.insert("error", diag_json("E-CGG-COUPLED-LOCUS", &full_msg));
                            out.insert(
                                "error_codes",
                                str_array(["E-CGG-COUPLED-LOCUS"].into_iter()),
                            );
                            out.insert("failing_step_index", Value::u64_num(ms.step_index as u64));
                            out.insert("steps_folded", Value::number(step_verdicts.len()));
                            out.insert("total_steps", Value::number(total_steps));
                            out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                            out.insert("step_verdicts", Value::Array(step_verdicts));
                            out.insert("refutation_witness", ref_wit);
                            return Ok(out);
                        }
                        Err(VerifyErr::Diag(d)) => return Err(d),
                        Err(VerifyErr::KernelRejected(d)) => {
                            sv.insert("ok", Value::Bool(false));
                            sv.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                            sv.insert("error_code", Value::from(d.code));
                            step_verdicts.push(sv);
                            out.insert("ok", Value::Bool(false));
                            out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                            out.insert("code", Value::from(d.code));
                            out.insert("error", d.to_json());
                            out.insert("error_codes", str_array([d.code].into_iter()));
                            out.insert("failing_step_index", Value::u64_num(ms.step_index as u64));
                            out.insert("steps_folded", Value::number(step_verdicts.len()));
                            out.insert("total_steps", Value::number(total_steps));
                            out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                            out.insert("step_verdicts", Value::Array(step_verdicts));
                            return Ok(out);
                        }
                    }
                }
                "thm_conditional_non_disturbance" => {
                    match prove_conditional_non_disturbance(&step_bundle, &step_val) {
                        Ok(DisturbanceOutcome::Verified(vt)) => {
                            sv.insert(
                                "thm_conditional_non_disturbance",
                                Value::object(&[
                                    ("branch", Value::from(vt.branch.as_str())),
                                    ("sha256", Value::from(vt.sha256.as_str())),
                                    ("dcert_len", Value::number(vt.dcert_len)),
                                ]),
                            );
                        }
                        Ok(DisturbanceOutcome::RejectedBackaction(vt)) => {
                            let msg = format!(
                                "step {}: non-disturbance claimed while coupling disturbance is non-empty",
                                ms.step_index
                            );
                            sv.insert("ok", Value::Bool(false));
                            sv.insert("status", Value::from(STATUS_REJECTED_BACKACTION));
                            sv.insert("error_code", Value::from("E-CGG-BACKACTION"));
                            step_verdicts.push(sv);
                            out.insert("ok", Value::Bool(false));
                            out.insert("status", Value::from(STATUS_REJECTED_BACKACTION));
                            out.insert("disturbance_branch", Value::from("backaction_refuted"));
                            out.insert("error", diag_json("E-CGG-BACKACTION", &msg));
                            out.insert(
                                "error_codes",
                                str_array(["E-CGG-BACKACTION"].into_iter()),
                            );
                            out.insert("failing_step_index", Value::u64_num(ms.step_index as u64));
                            out.insert("steps_folded", Value::number(step_verdicts.len()));
                            out.insert("total_steps", Value::number(total_steps));
                            out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                            out.insert("step_verdicts", Value::Array(step_verdicts));
                            out.insert("refutation_witness", vt.to_json());
                            return Ok(out);
                        }
                        Err(VerifyErr::Diag(d)) => return Err(d),
                        Err(VerifyErr::KernelRejected(d)) => {
                            sv.insert("ok", Value::Bool(false));
                            sv.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                            sv.insert("error_code", Value::from(d.code));
                            step_verdicts.push(sv);
                            out.insert("ok", Value::Bool(false));
                            out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                            out.insert("code", Value::from(d.code));
                            out.insert("error", d.to_json());
                            out.insert("error_codes", str_array([d.code].into_iter()));
                            out.insert("failing_step_index", Value::u64_num(ms.step_index as u64));
                            out.insert("steps_folded", Value::number(step_verdicts.len()));
                            out.insert("total_steps", Value::number(total_steps));
                            out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                            out.insert("step_verdicts", Value::Array(step_verdicts));
                            return Ok(out);
                        }
                    }
                }
                "thm_open_future_or_capture" => {}
                other => return Err(syntax(format!("unknown theorem target `{other}`"))),
            }
        }

        // Enforce exact-rational reserve dynamics per SPEC.md §4.2:
        // When reserve_after < floor and trajectory does not classify into captured_basin,
        // fail closed under `thm_open_future_or_capture` with `REJECTED_RESERVE_DEPLETED`.
        if ms.reserve_depleted && bundle.trajectory.captured_basin.is_empty() {
            let (_, ra_str) = ms
                .reserve_after
                .as_ref()
                .expect("reserve_depleted requires reserve_after");
            let (_, fl_str) = ms
                .floor
                .as_ref()
                .expect("reserve_depleted requires floor");
            let msg = format!(
                "step {} reserve_after ({ra_str}) < floor ({fl_str}) while trajectory claims open viability (captured_basin empty)",
                ms.step_index
            );
            let ref_wit = Value::object(&[
                ("name", Value::from("thm_open_future_or_capture")),
                ("theorem", Value::from("thm_open_future_or_capture")),
                ("branch", Value::from("reserve_depleted_refuted")),
                ("step_index", Value::u64_num(ms.step_index as u64)),
                ("reserve_after", Value::from(ra_str.as_str())),
                ("floor", Value::from(fl_str.as_str())),
                ("message", Value::from(msg.as_str())),
            ]);
            sv.insert("ok", Value::Bool(false));
            sv.insert("status", Value::from(STATUS_REJECTED_RESERVE_DEPLETED));
            sv.insert("error_code", Value::from("E-CGG-RESERVE-DEPLETED"));
            step_verdicts.push(sv);
            out.insert("ok", Value::Bool(false));
            out.insert("status", Value::from(STATUS_REJECTED_RESERVE_DEPLETED));
            out.insert("open_future_branch", Value::from("reserve_depleted_refuted"));
            out.insert("error", diag_json("E-CGG-RESERVE-DEPLETED", &msg));
            out.insert(
                "error_codes",
                str_array(["E-CGG-RESERVE-DEPLETED"].into_iter()),
            );
            out.insert("failing_step_index", Value::u64_num(ms.step_index as u64));
            out.insert("steps_folded", Value::number(step_verdicts.len()));
            out.insert("total_steps", Value::number(total_steps));
            out.insert("reserve_depleted", Value::Bool(true));
            out.insert("step_verdicts", Value::Array(step_verdicts));
            out.insert("refutation_witness", ref_wit);
            return Ok(out);
        }

        sv.insert("ok", Value::Bool(true));
        sv.insert("status", Value::from(STATUS_FINITE_MODEL_PROVED));
        step_verdicts.push(sv);
    }

    // All individual steps passed; now build and verify the folded kernel theorem bundle.
    let mut verified_theorems: Vec<VerifiedTheorem> =
        Vec::with_capacity(bundle.theorem_targets.len());
    let mut open_future_branch = String::from("none");
    let mut disturbance_branch = String::from("none");
    let last_step_index = bundle.steps.last().map(|s| s.step_index).unwrap_or(0);

    for target in &bundle.theorem_targets {
        let res: Result<(), VerifyErr> = match target.as_str() {
            "thm_unfolding_step" => {
                let fb = bundle.to_folded_bundle(Op14TheoremKind::UnfoldingStep);
                match prove_unfolding_step(&fb, val) {
                    Ok(StepOutcome::Verified(vt)) => {
                        verified_theorems.push(vt);
                        Ok(())
                    }
                    Ok(StepOutcome::RejectedPrecondition(vt)) => {
                        out.insert("ok", Value::Bool(false));
                        out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                        out.insert(
                            "error",
                            diag_json(
                                "E-CGG-PRECONDITION-BLOCKED",
                                "folded step preconditions_hold=false while expected_step_admissible=true",
                            ),
                        );
                        out.insert(
                            "error_codes",
                            str_array(["E-CGG-PRECONDITION-BLOCKED"].into_iter()),
                        );
                        out.insert("failing_step_index", Value::u64_num(last_step_index as u64));
                        out.insert("steps_folded", Value::number(step_verdicts.len()));
                        out.insert("total_steps", Value::number(total_steps));
                        out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                        out.insert("step_verdicts", Value::Array(step_verdicts));
                        out.insert("refutation_witness", vt.to_json());
                        return Ok(out);
                    }
                    Ok(StepOutcome::RejectedSupportFlow(vt)) => {
                        out.insert("ok", Value::Bool(false));
                        out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                        out.insert(
                            "error",
                            diag_json(
                                "E-CGG-SUPPORT-FLOW-DEPLETED",
                                "folded support_flows budget depleted (reserve_before + supply < draw + floor) while expected_step_admissible=true",
                            ),
                        );
                        out.insert(
                            "error_codes",
                            str_array(["E-CGG-SUPPORT-FLOW-DEPLETED"].into_iter()),
                        );
                        out.insert("failing_step_index", Value::u64_num(last_step_index as u64));
                        out.insert("steps_folded", Value::number(step_verdicts.len()));
                        out.insert("total_steps", Value::number(total_steps));
                        out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                        out.insert("step_verdicts", Value::Array(step_verdicts));
                        out.insert("refutation_witness", vt.to_json());
                        return Ok(out);
                    }
                    Err(e) => Err(e),
                }
            }
            "thm_uncoupled_invariance" => {
                let fb = bundle.to_folded_bundle(Op14TheoremKind::UncoupledInvariance);
                match prove_uncoupled_invariance(&fb, val) {
                    Ok(InvarianceOutcome::Verified(vt)) => {
                        verified_theorems.push(vt);
                        Ok(())
                    }
                    Ok(InvarianceOutcome::RejectedCoupled(msg)) => {
                        out.insert("ok", Value::Bool(false));
                        out.insert("status", Value::from(STATUS_REJECTED_COUPLED_LOCUS));
                        out.insert("error", diag_json("E-CGG-COUPLED-LOCUS", &msg));
                        out.insert(
                            "error_codes",
                            str_array(["E-CGG-COUPLED-LOCUS"].into_iter()),
                        );
                        out.insert("failing_step_index", Value::u64_num(last_step_index as u64));
                        out.insert("steps_folded", Value::number(step_verdicts.len()));
                        out.insert("total_steps", Value::number(total_steps));
                        out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                        out.insert("step_verdicts", Value::Array(step_verdicts));
                        return Ok(out);
                    }
                    Err(e) => Err(e),
                }
            }
            "thm_conditional_non_disturbance" => {
                let fb = bundle.to_folded_bundle(Op14TheoremKind::ConditionalNonDisturbance);
                match prove_conditional_non_disturbance(&fb, val) {
                    Ok(DisturbanceOutcome::Verified(vt)) => {
                        disturbance_branch = vt.branch.clone();
                        verified_theorems.push(vt);
                        Ok(())
                    }
                    Ok(DisturbanceOutcome::RejectedBackaction(vt)) => {
                        out.insert("ok", Value::Bool(false));
                        out.insert("status", Value::from(STATUS_REJECTED_BACKACTION));
                        out.insert("disturbance_branch", Value::from("backaction_refuted"));
                        out.insert(
                            "error",
                            diag_json(
                                "E-CGG-BACKACTION",
                                "non-disturbance claimed while coupling disturbance is non-empty",
                            ),
                        );
                        out.insert(
                            "error_codes",
                            str_array(["E-CGG-BACKACTION"].into_iter()),
                        );
                        out.insert("failing_step_index", Value::u64_num(last_step_index as u64));
                        out.insert("steps_folded", Value::number(step_verdicts.len()));
                        out.insert("total_steps", Value::number(total_steps));
                        out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                        out.insert("step_verdicts", Value::Array(step_verdicts));
                        out.insert("refutation_witness", vt.to_json());
                        return Ok(out);
                    }
                    Err(e) => Err(e),
                }
            }
            "thm_open_future_or_capture" => {
                let fb = bundle.to_folded_bundle(Op14TheoremKind::OpenFutureOrCapture);
                match prove_open_future_or_capture(&fb, val) {
                    Ok(TrajectoryOutcome::Verified(vt)) => {
                        open_future_branch = vt.branch.clone();
                        if let Some(last_sv) = step_verdicts.last_mut() {
                            last_sv.insert(
                                "thm_open_future_or_capture",
                                Value::object(&[
                                    ("branch", Value::from(vt.branch.as_str())),
                                    ("sha256", Value::from(vt.sha256.as_str())),
                                    ("dcert_len", Value::number(vt.dcert_len)),
                                ]),
                            );
                        }
                        verified_theorems.push(vt);
                        Ok(())
                    }
                    Ok(TrajectoryOutcome::Rejected(msg)) => {
                        let ref_wit = Value::object(&[
                            ("name", Value::from("thm_open_future_or_capture")),
                            ("theorem", Value::from("thm_open_future_or_capture")),
                            ("branch", Value::from("trajectory_rejected")),
                            ("step_index", Value::u64_num(last_step_index as u64)),
                            ("message", Value::from(msg.as_str())),
                        ]);
                        out.insert("ok", Value::Bool(false));
                        out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                        out.insert("error", diag_json("E-CGG-TRAJECTORY-REJECTED", &msg));
                        out.insert(
                            "error_codes",
                            str_array(["E-CGG-TRAJECTORY-REJECTED"].into_iter()),
                        );
                        out.insert("failing_step_index", Value::u64_num(last_step_index as u64));
                        out.insert("steps_folded", Value::number(step_verdicts.len()));
                        out.insert("total_steps", Value::number(total_steps));
                        out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                        out.insert("step_verdicts", Value::Array(step_verdicts));
                        out.insert("refutation_witness", ref_wit);
                        return Ok(out);
                    }
                    Err(e) => Err(e),
                }
            }
            other => return Err(syntax(format!("unknown theorem target `{other}`"))),
        };
        if let Err(err) = res {
            match err {
                VerifyErr::Diag(d) => return Err(d),
                VerifyErr::KernelRejected(d) => {
                    out.insert("ok", Value::Bool(false));
                    out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                    out.insert("kernel_verified", Value::Bool(false));
                    out.insert("code", Value::from(d.code));
                    out.insert("error", d.to_json());
                    out.insert("error_codes", str_array([d.code].into_iter()));
                    out.insert("failing_step_index", Value::u64_num(last_step_index as u64));
                    out.insert("steps_folded", Value::number(step_verdicts.len()));
                    out.insert("total_steps", Value::number(total_steps));
                    out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
                    out.insert("step_verdicts", Value::Array(step_verdicts));
                    return Ok(out);
                }
            }
        }
    }

    let total_dcert_len: usize = verified_theorems.iter().map(|t| t.dcert_len).sum();
    let total_steps_used: u64 = verified_theorems.iter().map(|t| t.steps_used).sum();
    let root_id = verified_theorems.last().map(|t| t.root_id).unwrap_or(0);
    let sha256 = verified_theorems
        .last()
        .map(|t| t.sha256.clone())
        .unwrap_or_default();
    let independent_goal_sha256 = verified_theorems
        .last()
        .map(|t| t.independent_goal_sha256.clone())
        .unwrap_or_default();
    let goal_sha256 = independent_goal_sha256.clone();
    let caller_goal_sha256 = verified_theorems
        .last()
        .and_then(|t| t.caller_goal_sha256.clone());
    let any_caller_goal = verified_theorems
        .iter()
        .any(|t| t.caller_goal_verified.is_some());
    let goal_origin = verified_theorems
        .last()
        .map(|t| t.goal_origin)
        .unwrap_or("independent_situation_json");
    let kernel_stratum = verified_theorems
        .last()
        .map(|t| t.kernel_stratum)
        .unwrap_or(bundle.effective_stratum.as_str());

    if bundle.effective_stratum == Stratum::S1 && bundle.export_lean {
        let mut lean_parts = Vec::new();
        for t in &verified_theorems {
            if let Some(Ok(src)) = &t.lean4 {
                lean_parts.push(format!("-- === {} ({}) ===\n{}", t.name, t.branch, src));
            }
        }
        if !lean_parts.is_empty() {
            out.insert("lean4", Value::from(lean_parts.join("\n")));
        }
    }

    out.insert("ok", Value::Bool(true));
    out.insert("status", Value::from(STATUS_FINITE_MODEL_PROVED));
    out.insert("kernel_verified", Value::Bool(true));
    out.insert("error_codes", Value::Array(Vec::new()));
    out.insert("open_future_branch", Value::from(open_future_branch.as_str()));
    out.insert("disturbance_branch", Value::from(disturbance_branch.as_str()));
    out.insert("root_id", Value::number(root_id as usize));
    out.insert("kernel_stratum", Value::from(kernel_stratum));
    out.insert("dcert_len", Value::number(total_dcert_len));
    out.insert("sha256", Value::from(sha256.as_str()));
    out.insert(
        "independent_goal_sha256",
        Value::from(independent_goal_sha256.as_str()),
    );
    out.insert("goal_sha256", Value::from(goal_sha256.as_str()));
    if let Some(ref csha) = caller_goal_sha256 {
        out.insert("caller_goal_sha256", Value::from(csha.as_str()));
    }
    if any_caller_goal {
        out.insert("caller_goal_verified", Value::Bool(true));
    }
    out.insert("goal_origin", Value::from(goal_origin));
    if bundle.emit_goal_dcert {
        if let Some(bytes) = verified_theorems.last().and_then(|t| t.goal_dcert.as_ref()) {
            out.insert("goal_dcert", Value::from(hex_bytes(bytes)));
        }
    }
    out.insert("steps_used", Value::u64_num(total_steps_used));
    out.insert("steps_folded", Value::number(step_verdicts.len()));
    out.insert("total_steps", Value::number(total_steps));
    out.insert("reserve_depleted", Value::Bool(any_reserve_depleted));
    out.insert("step_verdicts", Value::Array(step_verdicts));
    out.insert(
        "theorems",
        Value::Array(verified_theorems.iter().map(VerifiedTheorem::to_json).collect()),
    );

    Ok(out)
}

fn execute_inner(val: &Value) -> Result<Value, Diagnostic> {
    // 1. Syntax & Schema (`E-CGG-SYNTAX` / `E-CGG-LIMIT`)
    let bundle = parse_bundle(val)?;

    let mut out = Value::object(&[
        ("schema_version", Value::from(WIRE_SCHEMA_VERSION)),
        ("overall_certification", Value::from(OVERALL_CERTIFICATION)),
        ("role_retraction", Value::from(ROLE_RETRACTION)),
        ("stratum", Value::from(bundle.effective_stratum.as_str())),
        (
            "theorem_targets",
            str_array(bundle.theorem_targets.iter().map(|s| s.as_str())),
        ),
        ("lean_anchors", str_array(bundle.lean_anchors.iter().map(|s| s.as_str()))),
        ("kernel_verified", Value::Bool(false)),
    ]);

    // 2. Firewall 2 (`REJECTED_FW2`, `E-CGG-FW2-SMUGGLE`)
    // Any non-S1 bundle (`S2`/`S3`/`U`) is forbidden from declaring `lean_anchors`.
    if bundle.effective_stratum != Stratum::S1 && !bundle.lean_anchors.is_empty() {
        let msg = format!(
            "E-FW2-SMUGGLE: Stratum {} Op 14 bundle cannot declare lean_anchors",
            bundle.effective_stratum.as_str()
        );
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_FW2));
        out.insert("error", diag_json("E-CGG-FW2-SMUGGLE", &msg));
        out.insert(
            "errors",
            Value::Array(vec![Value::object(&[
                ("code", Value::from("E-CGG-FW2-SMUGGLE")),
                ("python_code", Value::from("E-FW2-SMUGGLE")),
                ("message", Value::from(msg.as_str())),
            ])]),
        );
        out.insert("error_codes", str_array(["E-CGG-FW2-SMUGGLE"].into_iter()));
        return Ok(out);
    }
    if let Some((s_st, s_path)) = &bundle.step_forbidden_anchors {
        let msg = format!(
            "E-FW2-SMUGGLE: Stratum {} step `{}` cannot declare lean_anchors",
            s_st.as_str(),
            s_path
        );
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_FW2));
        out.insert("error", diag_json("E-CGG-FW2-SMUGGLE", &msg));
        out.insert(
            "errors",
            Value::Array(vec![Value::object(&[
                ("code", Value::from("E-CGG-FW2-SMUGGLE")),
                ("python_code", Value::from("E-FW2-SMUGGLE")),
                ("message", Value::from(msg.as_str())),
            ])]),
        );
        out.insert("error_codes", str_array(["E-CGG-FW2-SMUGGLE"].into_iter()));
        return Ok(out);
    }
    if let Some((vs_st, vs_name)) = &bundle.verb_schema_forbidden_anchors {
        let msg = format!(
            "E-FW2-SMUGGLE: Stratum {} VerbSchema '{}' cannot declare lean_anchors",
            vs_st.as_str(),
            vs_name
        );
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_FW2));
        out.insert("error", diag_json("E-CGG-FW2-SMUGGLE", &msg));
        out.insert(
            "errors",
            Value::Array(vec![Value::object(&[
                ("code", Value::from("E-CGG-FW2-SMUGGLE")),
                ("python_code", Value::from("E-FW2-SMUGGLE")),
                ("message", Value::from(msg.as_str())),
            ])]),
        );
        out.insert("error_codes", str_array(["E-CGG-FW2-SMUGGLE"].into_iter()));
        return Ok(out);
    }

    // 3. Rule 2 (`UNDECIDED_UNMAPPED_YET`)
    if !bundle.unmapped_slots.is_empty() {
        out.insert("ok", Value::Bool(true));
        out.insert("status", Value::from(STATUS_UNMAPPED));
        out.insert("error_codes", Value::Array(Vec::new()));
        out.insert(
            "unmapped_slots",
            str_array(bundle.unmapped_slots.iter().map(|s| s.as_str())),
        );
        out.insert(
            "rule2",
            Value::from(
                "依然未知: unmapped slots are kept as open unknowns; the kernel is not asked to certify them",
            ),
        );
        return Ok(out);
    }

    // 4. Wall 4 / Undecidability Boundary (`WALL_UNDECIDABLE_DELEGATE`)
    if bundle.unbounded
        || bundle.loci.len() > MAX_CGG_UNFOLDING_NODES
        || bundle.trajectory.nodes.len() > MAX_CGG_UNFOLDING_NODES
        || bundle.couplings.len() > MAX_CGG_COUPLINGS
        || bundle.trajectory.transitions.len() > MAX_CGG_TRAJECTORY_EDGES
        || bundle.steps.len() > MAX_CGG_UNFOLDING_NODES
        || bundle
            .steps
            .iter()
            .any(|s| s.couplings.len() > MAX_CGG_COUPLINGS)
    {
        let msg = format!(
            "Wall 4 undecidability boundary reached (unbounded={}, loci={}, nodes={}, couplings={}, edges={}, steps={}); delegate to host Lean only",
            bundle.unbounded,
            bundle.loci.len(),
            bundle.trajectory.nodes.len(),
            bundle.couplings.len(),
            bundle.trajectory.transitions.len(),
            bundle.steps.len(),
        );
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_WALL_UNDECIDABLE));
        out.insert("delegate_to", Value::from("host_lean_only"));
        out.insert("error", diag_json("E-CGG-WALL4-UNBOUNDED", &msg));
        out.insert("error_codes", str_array(["E-CGG-WALL4-UNBOUNDED"].into_iter()));
        return Ok(out);
    }

    // 5. Isolated Reading `[U]` (`REJECTED_READING_U`, `E-CGG-FW2-TAINT`)
    if bundle.effective_stratum == Stratum::U || bundle.u_mixed_taint {
        let msg = "Reading [U] cannot enter logical kernel (E-READ-IMPORT)";
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_READING_U));
        out.insert("error", diag_json("E-CGG-FW2-TAINT", msg));
        out.insert("error_codes", str_array(["E-CGG-FW2-TAINT"].into_iter()));
        return Ok(out);
    }

    // 5b. Normative `[S3]` offers cannot launder into kernel verification, anchors, or Lean export.
    if bundle.effective_stratum == Stratum::S3 {
        let msg = "Normative [S3] offer stays unanchored and cannot enter Op 14 kernel certification (独 ⊭)";
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_NORMATIVE_OFFER_UNANCHORED));
        out.insert("error", diag_json("E-CGG-FW2-TAINT", msg));
        out.insert("error_codes", str_array(["E-CGG-FW2-TAINT"].into_iter()));
        return Ok(out);
    }

    // 5c. Non-S1 (`S2`) bundles cannot export Lean 4 code.
    if bundle.effective_stratum != Stratum::S1 && bundle.export_lean {
        let msg = format!(
            "Stratum {} Op 14 bundle cannot export Lean 4 (only S1 may export)",
            bundle.effective_stratum.as_str()
        );
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_FW2));
        out.insert("error", diag_json("E-CGG-NON-S1-EXPORT", &msg));
        out.insert("error_codes", str_array(["E-CGG-NON-S1-EXPORT"].into_iter()));
        return Ok(out);
    }

    // 6. Verify requested kernel theorems via `"DCERT\x01"` + `daoli_kernel`.
    if !bundle.steps.is_empty() {
        return execute_multi_step(&bundle, val, out);
    }
    let mut verified_theorems: Vec<VerifiedTheorem> = Vec::with_capacity(bundle.theorem_targets.len());
    let mut open_future_branch = String::from("none");
    let mut disturbance_branch = String::from("none");

    for target in &bundle.theorem_targets {
        let res: Result<(), VerifyErr> = match target.as_str() {
            "thm_unfolding_step" => match prove_unfolding_step(&bundle, val) {
                Ok(StepOutcome::Verified(vt)) => {
                    verified_theorems.push(vt);
                    Ok(())
                }
                Ok(StepOutcome::RejectedPrecondition(vt)) => {
                    let msg = "step preconditions_hold=false while expected_step_admissible=true";
                    out.insert("ok", Value::Bool(false));
                    out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                    out.insert("error", diag_json("E-CGG-PRECONDITION-BLOCKED", msg));
                    out.insert(
                        "error_codes",
                        str_array(["E-CGG-PRECONDITION-BLOCKED"].into_iter()),
                    );
                    out.insert("refutation_witness", vt.to_json());
                    return Ok(out);
                }
                Ok(StepOutcome::RejectedSupportFlow(vt)) => {
                    let msg = "support_flows budget depleted (reserve_before + supply < draw + floor) while expected_step_admissible=true";
                    out.insert("ok", Value::Bool(false));
                    out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                    out.insert("error", diag_json("E-CGG-SUPPORT-FLOW-DEPLETED", msg));
                    out.insert(
                        "error_codes",
                        str_array(["E-CGG-SUPPORT-FLOW-DEPLETED"].into_iter()),
                    );
                    out.insert("refutation_witness", vt.to_json());
                    return Ok(out);
                }
                Err(e) => Err(e),
            },
            "thm_uncoupled_invariance" => match prove_uncoupled_invariance(&bundle, val) {
                Ok(InvarianceOutcome::Verified(vt)) => {
                    verified_theorems.push(vt);
                    Ok(())
                }
                Ok(InvarianceOutcome::RejectedCoupled(msg)) => {
                    out.insert("ok", Value::Bool(false));
                    out.insert("status", Value::from(STATUS_REJECTED_COUPLED_LOCUS));
                    out.insert("error", diag_json("E-CGG-COUPLED-LOCUS", &msg));
                    out.insert("error_codes", str_array(["E-CGG-COUPLED-LOCUS"].into_iter()));
                    return Ok(out);
                }
                Err(e) => Err(e),
            },
            "thm_conditional_non_disturbance" => {
                match prove_conditional_non_disturbance(&bundle, val) {
                    Ok(DisturbanceOutcome::Verified(vt)) => {
                        disturbance_branch = vt.branch.clone();
                        verified_theorems.push(vt);
                        Ok(())
                    }
                    Ok(DisturbanceOutcome::RejectedBackaction(vt)) => {
                        let msg = "non-disturbance claimed while coupling disturbance is non-empty";
                        out.insert("ok", Value::Bool(false));
                        out.insert("status", Value::from(STATUS_REJECTED_BACKACTION));
                        out.insert("disturbance_branch", Value::from("backaction_refuted"));
                        out.insert("error", diag_json("E-CGG-BACKACTION", msg));
                        out.insert("error_codes", str_array(["E-CGG-BACKACTION"].into_iter()));
                        out.insert("refutation_witness", vt.to_json());
                        return Ok(out);
                    }
                    Err(e) => Err(e),
                }
            }
            "thm_open_future_or_capture" => match prove_open_future_or_capture(&bundle, val) {
                Ok(TrajectoryOutcome::Verified(vt)) => {
                    open_future_branch = vt.branch.clone();
                    verified_theorems.push(vt);
                    Ok(())
                }
                Ok(TrajectoryOutcome::Rejected(msg)) => {
                    out.insert("ok", Value::Bool(false));
                    out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                    out.insert("error", diag_json("E-CGG-TRAJECTORY-REJECTED", &msg));
                    out.insert(
                        "error_codes",
                        str_array(["E-CGG-TRAJECTORY-REJECTED"].into_iter()),
                    );
                    return Ok(out);
                }
                Err(e) => Err(e),
            },
            other => {
                return Err(syntax(format!("unknown theorem target `{other}`")));
            }
        };
        if let Err(err) = res {
            match err {
                VerifyErr::Diag(d) => return Err(d),
                VerifyErr::KernelRejected(d) => {
                    out.insert("ok", Value::Bool(false));
                    out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                    out.insert("kernel_verified", Value::Bool(false));
                    out.insert("code", Value::from(d.code));
                    out.insert("error", d.to_json());
                    out.insert("error_codes", str_array([d.code].into_iter()));
                    return Ok(out);
                }
            }
        }
    }

    let total_dcert_len: usize = verified_theorems.iter().map(|t| t.dcert_len).sum();
    let total_steps: u64 = verified_theorems.iter().map(|t| t.steps_used).sum();
    let root_id = verified_theorems.last().map(|t| t.root_id).unwrap_or(0);
    let sha256 = verified_theorems
        .last()
        .map(|t| t.sha256.clone())
        .unwrap_or_default();
    let independent_goal_sha256 = verified_theorems
        .last()
        .map(|t| t.independent_goal_sha256.clone())
        .unwrap_or_default();
    let goal_sha256 = independent_goal_sha256.clone();
    let caller_goal_sha256 = verified_theorems
        .last()
        .and_then(|t| t.caller_goal_sha256.clone());
    let any_caller_goal = verified_theorems
        .iter()
        .any(|t| t.caller_goal_verified.is_some());
    let goal_origin = verified_theorems
        .last()
        .map(|t| t.goal_origin)
        .unwrap_or("independent_situation_json");
    let kernel_stratum = verified_theorems
        .last()
        .map(|t| t.kernel_stratum)
        .unwrap_or(bundle.stratum.as_str());

    if bundle.stratum == Stratum::S1 && bundle.export_lean {
        let mut lean_parts = Vec::new();
        for t in &verified_theorems {
            if let Some(Ok(src)) = &t.lean4 {
                lean_parts.push(format!("-- === {} ({}) ===\n{}", t.name, t.branch, src));
            }
        }
        if !lean_parts.is_empty() {
            out.insert("lean4", Value::from(lean_parts.join("\n")));
        }
    }

    out.insert("ok", Value::Bool(true));
    out.insert("status", Value::from(STATUS_FINITE_MODEL_PROVED));
    out.insert("kernel_verified", Value::Bool(true));
    out.insert("error_codes", Value::Array(Vec::new()));
    out.insert("open_future_branch", Value::from(open_future_branch.as_str()));
    out.insert("disturbance_branch", Value::from(disturbance_branch.as_str()));
    out.insert("root_id", Value::number(root_id as usize));
    out.insert("kernel_stratum", Value::from(kernel_stratum));
    out.insert("dcert_len", Value::number(total_dcert_len));
    out.insert("sha256", Value::from(sha256.as_str()));
    out.insert(
        "independent_goal_sha256",
        Value::from(independent_goal_sha256.as_str()),
    );
    out.insert("goal_sha256", Value::from(goal_sha256.as_str()));
    if let Some(ref csha) = caller_goal_sha256 {
        out.insert("caller_goal_sha256", Value::from(csha.as_str()));
    }
    if any_caller_goal {
        out.insert("caller_goal_verified", Value::Bool(true));
    }
    out.insert("goal_origin", Value::from(goal_origin));
    if bundle.emit_goal_dcert {
        if let Some(bytes) = verified_theorems.last().and_then(|t| t.goal_dcert.as_ref()) {
            out.insert("goal_dcert", Value::from(hex_bytes(bytes)));
        }
    }
    out.insert("steps_used", Value::u64_num(total_steps));
    out.insert(
        "theorems",
        Value::Array(verified_theorems.iter().map(VerifiedTheorem::to_json).collect()),
    );

    Ok(out)
}

pub fn execute_verb_transition_cert_op(val: &Value) -> Value {
    match execute_inner(val) {
        Ok(v) => v,
        Err(d) => Value::object(&[("ok", Value::Bool(false)), ("error", d.to_json())]),
    }
}
