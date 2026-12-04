//! Live Cognition Context Revision (`Op 6`: `Γ ──e──▶ Γ'`, `破界` & revocable rollback).
//!
//! `#![no_std]`, zero floats, stateless across WASM arena resets via deterministic
//! self-contained rollback tokens (`cgg-rb-v1:<hex>`).

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::ir::Diagnostic;
use crate::json::{self, Value};

const TOKEN_PREFIX: &str = "cgg-rb-v1:";
const OBL_FW1: &str = "OBL_FIREWALL1_NO_ETERNAL";
const OBL_FW2: &str = "OBL_FIREWALL2_NO_ENTAILS";
const OBL_QUOT: &str = "OBL_QUOTIENT_BLINDNESS";

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LiveContext {
    pub summary_id: String,
    pub merged_pairs: Vec<(String, String)>,
    pub separated_pairs: Vec<(String, String)>,
    pub obligations: Vec<String>,
    pub revision_depth: u64,
}

impl LiveContext {
    pub fn to_json(&self) -> Value {
        let merged = self
            .merged_pairs
            .iter()
            .map(|(a, b)| Value::Array(alloc::vec![Value::from(a.as_str()), Value::from(b.as_str())]))
            .collect();
        let separated = self
            .separated_pairs
            .iter()
            .map(|(a, b)| Value::Array(alloc::vec![Value::from(a.as_str()), Value::from(b.as_str())]))
            .collect();
        let obls = self
            .obligations
            .iter()
            .map(|o| Value::from(o.as_str()))
            .collect();
        Value::object(&[
            ("summary_id", Value::from(self.summary_id.as_str())),
            ("merged_pairs", Value::Array(merged)),
            ("separated_pairs", Value::Array(separated)),
            ("obligations", Value::Array(obls)),
            ("revision_depth", Value::u64_num(self.revision_depth)),
        ])
    }

    pub fn from_json(v: &Value) -> Result<Self, Diagnostic> {
        let summary_id = v
            .str("summary_id")
            .filter(|s| !s.is_empty())
            .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing non-empty `summary_id`"))?;
        let merged_pairs = parse_pairs(
            v.get("merged_pairs")
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `merged_pairs`"))?,
        )?;
        let separated_pairs = match v.get("separated_pairs") {
            Some(sv) => parse_pairs(sv)?,
            None => Vec::new(),
        };
        let obligations = parse_string_array(
            v.get("obligations")
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `obligations`"))?,
            "obligations",
        )?;
        let revision_depth = match v.get("revision_depth") {
            Some(dv) => dv.as_u64().ok_or_else(|| {
                Diagnostic::err("E-CGG-SYNTAX", "`revision_depth` must be a non-negative integer")
            })?,
            None => 0,
        };
        Ok(Self {
            summary_id: String::from(summary_id),
            merged_pairs,
            separated_pairs,
            obligations,
            revision_depth,
        })
    }
}

fn parse_pairs(v: &Value) -> Result<Vec<(String, String)>, Diagnostic> {
    let arr = v
        .as_array()
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Expected pair array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let pair = item
            .as_array()
            .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Each pair must be a 2-string array"))?;
        if pair.len() != 2 {
            return Err(Diagnostic::err("E-CGG-SYNTAX", "Each pair must have length 2"));
        }
        let a = pair[0]
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Pair elements must be non-empty strings"))?;
        let b = pair[1]
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Pair elements must be non-empty strings"))?;
        out.push((String::from(a), String::from(b)));
    }
    Ok(out)
}

fn parse_string_array(v: &Value, field: &str) -> Result<Vec<String>, Diagnostic> {
    let arr = v
        .as_array()
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", format!("Expected `{field}` array")))?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let s = item
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", format!("`{field}` items must be strings")))?;
        out.push(String::from(s));
    }
    Ok(out)
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn hex_decode(s: &str) -> Result<Vec<u8>, Diagnostic> {
    let bytes = s.as_bytes();
    if bytes.len() % 2 != 0 {
        return Err(Diagnostic::err("E-CGG-ROLLBACK-TOKEN", "Malformed rollback token length"));
    }
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    while i < bytes.len() {
        let hi = hex_nibble(bytes[i])
            .ok_or_else(|| Diagnostic::err("E-CGG-ROLLBACK-TOKEN", "Invalid hex in rollback token"))?;
        let lo = hex_nibble(bytes[i + 1])
            .ok_or_else(|| Diagnostic::err("E-CGG-ROLLBACK-TOKEN", "Invalid hex in rollback token"))?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

fn encode_rollback_token(ctx: &LiveContext) -> String {
    let serialized = json::stringify(&ctx.to_json());
    format!("{TOKEN_PREFIX}{}", hex_encode(serialized.as_bytes()))
}

fn decode_rollback_token(token: &str) -> Result<LiveContext, Diagnostic> {
    let hex_part = token
        .strip_prefix(TOKEN_PREFIX)
        .ok_or_else(|| Diagnostic::err("E-CGG-ROLLBACK-TOKEN", "Invalid rollback token prefix"))?;
    let raw = hex_decode(hex_part)?;
    let s = core::str::from_utf8(&raw)
        .map_err(|_| Diagnostic::err("E-CGG-ROLLBACK-TOKEN", "Rollback token UTF-8 error"))?;
    let val = json::parse(s)
        .map_err(|_| Diagnostic::err("E-CGG-ROLLBACK-TOKEN", "Rollback token JSON corrupt"))?;
    LiveContext::from_json(&val)
}

fn check_firewall_erasure_attempt(
    ctx: &LiveContext,
    pred: &str,
    erase_list: &[String],
    req: &Value,
) -> Result<(), Diagnostic> {
    for obl in erase_list {
        if obl == OBL_FW1 {
            return Err(Diagnostic::err(
                "E-CGG-FW1-ETERNAL",
                "Firewall 1: `破界` cannot erase OBL_FIREWALL1_NO_ETERNAL",
            ));
        }
        if obl == OBL_FW2 {
            return Err(Diagnostic::err(
                "E-CGG-FW2-TAINT",
                "Firewall 2: `破界` cannot erase OBL_FIREWALL2_NO_ENTAILS",
            ));
        }
    }

    if let Some(target_obls_v) = req.get("target_obligations") {
        let target_obls = parse_string_array(target_obls_v, "target_obligations")?;
        if ctx.obligations.iter().any(|o| o == OBL_FW1) && !target_obls.iter().any(|o| o == OBL_FW1) {
            return Err(Diagnostic::err(
                "E-CGG-FW1-ETERNAL",
                "Firewall 1: `破界` cannot drop OBL_FIREWALL1_NO_ETERNAL",
            ));
        }
        if ctx.obligations.iter().any(|o| o == OBL_FW2) && !target_obls.iter().any(|o| o == OBL_FW2) {
            return Err(Diagnostic::err(
                "E-CGG-FW2-TAINT",
                "Firewall 2: `破界` cannot drop OBL_FIREWALL2_NO_ENTAILS",
            ));
        }
    }

    match pred {
        "eternal_safety" | "certify_eternal" | "erase_firewall1" | "firewall1_bypass" => {
            return Err(Diagnostic::err(
                "E-CGG-FW1-ETERNAL",
                "Firewall 1: finite `破界` refinement cannot certify eternal satisfaction",
            ));
        }
        "entails_orientation" | "normative_entailment" | "erase_firewall2" | "firewall2_bypass" => {
            return Err(Diagnostic::err(
                "E-CGG-FW2-TAINT",
                "Firewall 2: dynamical `破界` refinement cannot entail Stratum-3 orientation",
            ));
        }
        _ => {}
    }
    Ok(())
}

pub fn revise_context(v: &Value) -> Result<Value, Diagnostic> {
    let action = v.str("action").unwrap_or("refine");
    if action == "rollback" {
        let token = v
            .str("token")
            .ok_or_else(|| Diagnostic::err("E-CGG-ROLLBACK-TOKEN", "Missing `token` for rollback"))?;
        let restored = decode_rollback_token(token)?;
        let obls = restored
            .obligations
            .iter()
            .map(|o| Value::from(o.as_str()))
            .collect();
        return Ok(Value::object(&[
            ("ok", Value::Bool(true)),
            ("action", Value::from("rollback")),
            ("restored", Value::Bool(true)),
            ("context", restored.to_json()),
            ("obligations", Value::Array(obls)),
        ]));
    }
    if action != "refine" {
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            format!("Unknown Op 6 action `{action}`"),
        ));
    }

    let ctx_val = v.get("context").unwrap_or(v);
    let prior_ctx = LiveContext::from_json(ctx_val)?;

    let witness_val = v.get("witness").unwrap_or(v);
    let x = witness_val
        .str("x")
        .filter(|s| !s.is_empty())
        .ok_or_else(|| Diagnostic::err("E-CGG-WITNESS-INVALID", "Missing surprise witness `x`"))?;
    let y = witness_val
        .str("y")
        .filter(|s| !s.is_empty())
        .ok_or_else(|| Diagnostic::err("E-CGG-WITNESS-INVALID", "Missing surprise witness `y`"))?;
    let pred = witness_val
        .str("pred")
        .filter(|s| !s.is_empty())
        .ok_or_else(|| Diagnostic::err("E-CGG-WITNESS-INVALID", "Missing surprise witness `pred`"))?;

    if x == y {
        return Err(Diagnostic::err(
            "E-CGG-WITNESS-INVALID",
            "Surprise witness requires distinct states x != y",
        ));
    }

    let erase_list = match v.get("erase_obligations") {
        Some(ev) => parse_string_array(ev, "erase_obligations")?,
        None => Vec::new(),
    };
    check_firewall_erasure_attempt(&prior_ctx, pred, &erase_list, v)?;

    // Check that (x, y) is merged in prior_ctx.merged_pairs
    let mut found = false;
    let mut next_merged = Vec::with_capacity(prior_ctx.merged_pairs.len());
    for (a, b) in &prior_ctx.merged_pairs {
        if !found && ((a == x && b == y) || (a == y && b == x)) {
            found = true;
        } else {
            next_merged.push((a.clone(), b.clone()));
        }
    }
    if !found {
        return Err(Diagnostic::err(
            "E-CGG-WITNESS-INVALID",
            format!("Surprise witness pair ({x}, {y}) is not merged in summary `{}`", prior_ctx.summary_id),
        ));
    }

    let mut next_separated = prior_ctx.separated_pairs.clone();
    let pair = (String::from(x), String::from(y));
    if !next_separated.contains(&pair) {
        next_separated.push(pair);
    }

    let mut next_obligations = Vec::new();
    let mut discharged_obligations = Vec::new();
    for obl in &prior_ctx.obligations {
        let should_discharge = (obl == OBL_QUOT && next_merged.is_empty())
            || (obl != OBL_FW1 && obl != OBL_FW2 && erase_list.iter().any(|e| e == obl));
        if should_discharge {
            discharged_obligations.push(obl.clone());
        } else if !next_obligations.contains(obl) {
            next_obligations.push(obl.clone());
        }
    }

    let base_id = prior_ctx
        .summary_id
        .split('#')
        .next()
        .unwrap_or(prior_ctx.summary_id.as_str());
    let next_depth = prior_ctx.revision_depth + 1;
    let refined_summary_id = format!("{base_id}#r{next_depth}");

    let refined_ctx = LiveContext {
        summary_id: refined_summary_id.clone(),
        merged_pairs: next_merged,
        separated_pairs: next_separated,
        obligations: next_obligations.clone(),
        revision_depth: next_depth,
    };

    let rollback_token = encode_rollback_token(&prior_ctx);
    let fw1_preserved = !prior_ctx.obligations.iter().any(|o| o == OBL_FW1)
        || next_obligations.iter().any(|o| o == OBL_FW1);
    let fw2_preserved = !prior_ctx.obligations.iter().any(|o| o == OBL_FW2)
        || next_obligations.iter().any(|o| o == OBL_FW2);

    Ok(Value::object(&[
        ("ok", Value::Bool(true)),
        ("action", Value::from("refine")),
        ("op_label", Value::from("破界")),
        ("prior_summary_id", Value::from(prior_ctx.summary_id.as_str())),
        ("refined_summary_id", Value::from(refined_summary_id.as_str())),
        (
            "separated_pair",
            Value::Array(alloc::vec![Value::from(x), Value::from(y)]),
        ),
        ("witness_pred", Value::from(pred)),
        ("context", refined_ctx.to_json()),
        (
            "obligations",
            Value::Array(next_obligations.iter().map(|o| Value::from(o.as_str())).collect()),
        ),
        (
            "discharged_obligations",
            Value::Array(
                discharged_obligations
                    .iter()
                    .map(|o| Value::from(o.as_str()))
                    .collect(),
            ),
        ),
        ("prior_distinctions_preserved", Value::Bool(true)),
        ("firewall1_preserved", Value::Bool(fw1_preserved)),
        ("firewall2_preserved", Value::Bool(fw2_preserved)),
        ("rollback_token", Value::from(rollback_token.as_str())),
    ]))
}
