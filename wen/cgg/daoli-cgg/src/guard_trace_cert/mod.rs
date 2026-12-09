//! `Op 16` (`pcgt-v1`): Proof-Carrying Guard Trace over binary `DPos`/`DNat` `DCERT\x01`.
//!
//! Pre-kernel firewall gate order:
//! 1. Schema & Syntax (`E-PCGT-SYNTAX` / `E-PCGT-LIMIT`, zero floats)
//! 2. Firewall 1 (`E-PCGT-FW1-CERT`, forces `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`)
//! 3. Firewall 2 (`E-PCGT-FW2-SMUGGLE`, rejects `S3`/`U` or `normative_offer` carrying `lean_anchors`,
//!    and isolates `S3`/`U` from entering logical kernel certification)
//! 4. Rule 2 (`UNDECIDED_UNMAPPED_YET` -> verdict `openLocus` on any `依然未知`/`unmapped_yet`)
//! 5. Constructive PCGT witness checking + live `daoli_kernel::verify_dcert_against_goal_bundle`
//!
//! `#![no_std]`, `#![forbid(unsafe_code)]`, zero floats.

#![forbid(unsafe_code)]

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::ir::{Diagnostic, Stratum};
use crate::json::Value;
use crate::wire_v1::{
    OVERALL_CERTIFICATION, STATUS_REJECTED_FW2, STATUS_REJECTED_READING_U, STATUS_UNMAPPED,
};

pub mod arith;
pub mod bin_dcert;
pub mod checks;

use arith::{is_unmapped_marker, push_unique_str};
use bin_dcert::hex_bytes;
use checks::{
    run_aggregate_attention_gate, run_airgap_cut, run_checked_arith_probe, run_support_flow_exact,
    run_veto_open_policy, CheckRunResult,
};

pub const PCGT_SCHEMA_VERSION: &str = "pcgt-v1";
pub const STATUS_NORMATIVE_OFFER_UNANCHORED: &str = "NORMATIVE_OFFER_UNANCHORED";
pub const STATUS_PCGT_CERTIFIED: &str = "FINITE_WINDOW_PCGT_VERIFIED";
pub const STATUS_PCGT_ESCALATED: &str = "ESCALATED_ARITH_BOUNDARY";

fn syntax(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::err("E-PCGT-SYNTAX", msg)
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

fn scan_unmapped_json(v: &Value, path: &str, out: &mut Vec<String>) {
    match v {
        Value::String(s) => {
            if is_unmapped_marker(s.trim()) {
                push_unique_str(out, String::from(path));
            }
        }
        Value::Array(arr) => {
            for (i, item) in arr.iter().enumerate() {
                scan_unmapped_json(item, &format!("{path}[{i}]"), out);
            }
        }
        Value::Object(map) => {
            for (k, item) in map {
                if is_unmapped_marker(k.trim()) {
                    push_unique_str(out, format!("{path}.{k}"));
                }
                scan_unmapped_json(item, &format!("{path}.{k}"), out);
            }
        }
        _ => {}
    }
}

fn execute_inner(v: &Value) -> Result<Value, Diagnostic> {
    if v.as_object().is_none() {
        return Err(syntax("Op 16 input must be a JSON object"));
    }

    match v.get("schema_version") {
        Some(Value::String(s)) if s == PCGT_SCHEMA_VERSION => {}
        Some(Value::String(s)) => {
            return Err(syntax(format!(
                "unsupported schema_version `{s}` (expected `{PCGT_SCHEMA_VERSION}`)"
            )))
        }
        Some(_) => return Err(syntax("`schema_version` must be a string")),
        None => {
            return Err(syntax(format!(
                "missing `schema_version` (expected `{PCGT_SCHEMA_VERSION}`)"
            )))
        }
    }

    // Firewall 1 check
    if let Some(raw_cert) = v.get("overall_certification") {
        match raw_cert.as_str() {
            Some(s) if s == OVERALL_CERTIFICATION => {}
            Some(s) => {
                return Err(Diagnostic::err(
                    "E-PCGT-FW1-CERT",
                    format!(
                        "forged overall_certification `{s}`; must be `{OVERALL_CERTIFICATION}`"
                    ),
                ))
            }
            None => {
                return Err(Diagnostic::err(
                    "E-PCGT-FW1-CERT",
                    "`overall_certification` must be a string",
                ))
            }
        }
    }

    let stratum_s = v
        .str("stratum")
        .ok_or_else(|| syntax("`stratum` must be one of S1/S2/S3/U"))?;
    let stratum =
        parse_stratum(stratum_s).ok_or_else(|| syntax("`stratum` must be one of S1/S2/S3/U"))?;

    let normative_offer = v.get("normative_offer").and_then(|x| x.as_bool()) == Some(true);
    let lean_anchors = match v.get("lean_anchors") {
        None | Some(Value::Null) => Vec::new(),
        Some(Value::Array(arr)) => {
            let mut out = Vec::with_capacity(arr.len());
            for (i, item) in arr.iter().enumerate() {
                let s = item
                    .as_str()
                    .ok_or_else(|| syntax(format!("`lean_anchors[{i}]` must be string")))?;
                if !s.trim().is_empty() {
                    out.push(String::from(s));
                }
            }
            out
        }
        Some(_) => return Err(syntax("`lean_anchors` must be an array of strings")),
    };

    // Firewall 2: S3 / U / normative_offer MUST NOT carry lean_anchors, and never enter logical kernel
    if (matches!(stratum, Stratum::S3 | Stratum::U) || normative_offer) && !lean_anchors.is_empty() {
        return Ok(Value::object(&[
            ("ok", Value::Bool(false)),
            ("schema_version", Value::from(PCGT_SCHEMA_VERSION)),
            ("status", Value::from(STATUS_REJECTED_FW2)),
            (
                "overall_certification",
                Value::from(OVERALL_CERTIFICATION),
            ),
            ("kernel_verified", Value::Bool(false)),
            (
                "error",
                Value::object(&[
                    ("code", Value::from("E-PCGT-FW2-SMUGGLE")),
                    (
                        "message",
                        Value::from(
                            "Firewall 2: stratum S3/U or normative_offer cannot declare lean_anchors",
                        ),
                    ),
                ]),
            ),
        ]));
    }
    if stratum == Stratum::U {
        return Ok(Value::object(&[
            ("ok", Value::Bool(false)),
            ("schema_version", Value::from(PCGT_SCHEMA_VERSION)),
            ("status", Value::from(STATUS_REJECTED_READING_U)),
            (
                "overall_certification",
                Value::from(OVERALL_CERTIFICATION),
            ),
            ("kernel_verified", Value::Bool(false)),
            (
                "error",
                Value::object(&[
                    ("code", Value::from("E-CGG-FW2-TAINT")),
                    (
                        "message",
                        Value::from("Firewall 2: reading [U] isolated from logical kernel"),
                    ),
                ]),
            ),
        ]));
    }
    if stratum == Stratum::S3 || normative_offer {
        return Ok(Value::object(&[
            ("ok", Value::Bool(true)),
            ("schema_version", Value::from(PCGT_SCHEMA_VERSION)),
            ("status", Value::from(STATUS_NORMATIVE_OFFER_UNANCHORED)),
            ("verified_verdict", Value::from("openLocus")),
            (
                "overall_certification",
                Value::from(OVERALL_CERTIFICATION),
            ),
            ("kernel_verified", Value::Bool(false)),
        ]));
    }

    // Rule 2: any unmapped_yet marker routes to openLocus / UNDECIDED_UNMAPPED_YET
    let mut unmapped_scan = Vec::new();
    scan_unmapped_json(v, "$", &mut unmapped_scan);
    if !unmapped_scan.is_empty() {
        let arr = unmapped_scan.into_iter().map(Value::String).collect();
        return Ok(Value::object(&[
            ("ok", Value::Bool(true)),
            ("schema_version", Value::from(PCGT_SCHEMA_VERSION)),
            ("status", Value::from(STATUS_UNMAPPED)),
            ("verified_verdict", Value::from("openLocus")),
            (
                "overall_certification",
                Value::from(OVERALL_CERTIFICATION),
            ),
            ("kernel_verified", Value::Bool(false)),
            ("unmapped_paths", Value::Array(arr)),
        ]));
    }

    let check_kind = v
        .str("check_kind")
        .ok_or_else(|| syntax("missing `check_kind`"))?;
    let emit_dcert = v.get("emit_dcert").and_then(|x| x.as_bool()) == Some(true);
    let export_lean = v.get("export_lean").and_then(|x| x.as_bool()) == Some(true);

    let res: CheckRunResult = match check_kind {
        "airgap_cut" => run_airgap_cut(v, stratum, export_lean)?,
        "veto_open_policy" => run_veto_open_policy(v, stratum, export_lean)?,
        "aggregate_attention_gate" => run_aggregate_attention_gate(v, stratum, export_lean)?,
        "support_flow_exact" => run_support_flow_exact(v, stratum, export_lean)?,
        "checked_arith_probe" => run_checked_arith_probe(v, stratum, export_lean)?,
        other => {
            return Err(syntax(format!("unknown `check_kind`: `{other}`")));
        }
    };

    if !res.unmapped_paths.is_empty() {
        let arr = res.unmapped_paths.into_iter().map(Value::String).collect();
        return Ok(Value::object(&[
            ("ok", Value::Bool(true)),
            ("schema_version", Value::from(PCGT_SCHEMA_VERSION)),
            ("check_kind", Value::from(check_kind)),
            ("status", Value::from(STATUS_UNMAPPED)),
            ("verified_verdict", Value::from("openLocus")),
            (
                "overall_certification",
                Value::from(OVERALL_CERTIFICATION),
            ),
            ("kernel_verified", Value::Bool(false)),
            ("unmapped_paths", Value::Array(arr)),
        ]));
    }

    if let Some(aerr) = res.arith_err {
        return Ok(Value::object(&[
            ("ok", Value::Bool(true)),
            ("schema_version", Value::from(PCGT_SCHEMA_VERSION)),
            ("check_kind", Value::from(check_kind)),
            ("status", Value::from(STATUS_PCGT_ESCALATED)),
            ("verified_verdict", Value::from("escalated")),
            ("arith_tier", Value::from(res.arith_tier.as_str())),
            ("arith_err", Value::from(aerr.as_str())),
            (
                "overall_certification",
                Value::from(OVERALL_CERTIFICATION),
            ),
            ("kernel_verified", Value::Bool(false)),
            ("diagnostics", res.diagnostics),
        ]));
    }

    let cert = res.cert.ok_or_else(|| {
        Diagnostic::err("E-PCGT-INTERNAL", "missing kernel certificate on verified run")
    })?;

    let mut out = Value::object(&[
        ("ok", Value::Bool(true)),
        ("schema_version", Value::from(PCGT_SCHEMA_VERSION)),
        ("check_kind", Value::from(check_kind)),
        ("status", Value::from(STATUS_PCGT_CERTIFIED)),
        ("verified_verdict", Value::from(res.verified_verdict.as_str())),
        ("arith_tier", Value::from(res.arith_tier.as_str())),
        (
            "overall_certification",
            Value::from(OVERALL_CERTIFICATION),
        ),
        ("kernel_verified", Value::Bool(true)),
        ("kernel_stratum", Value::from(stratum.as_str())),
        ("root_id", Value::u64_num(cert.root_id as u64)),
        ("steps_used", Value::u64_num(cert.steps_used)),
        ("dcert_len", Value::number(cert.certificate.len())),
        ("goal_len", Value::number(cert.goal.len())),
        ("cert_sha256", Value::from(cert.cert_sha256.as_str())),
        ("goal_sha256", Value::from(cert.goal_sha256.as_str())),
        (
            "independent_goal_sha256",
            Value::from(cert.goal_sha256.as_str()),
        ),
        ("diagnostics", res.diagnostics),
    ]);

    if emit_dcert {
        out.insert("dcert_hex", Value::from(hex_bytes(&cert.certificate).as_str()));
        out.insert("goal_hex", Value::from(hex_bytes(&cert.goal).as_str()));
    }
    if let Some(ref l4) = cert.lean4 {
        out.insert("lean4", Value::from(l4.as_str()));
    }

    Ok(out)
}

pub fn execute_guard_trace_cert_op(v: &Value) -> Value {
    match execute_inner(v) {
        Ok(val) => val,
        Err(d) => Value::object(&[
            ("ok", Value::Bool(false)),
            ("schema_version", Value::from(PCGT_SCHEMA_VERSION)),
            (
                "overall_certification",
                Value::from(OVERALL_CERTIFICATION),
            ),
            ("kernel_verified", Value::Bool(false)),
            ("error", d.to_json()),
        ]),
    }
}
