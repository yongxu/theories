//! Bounded S1 SitOp Obligation Sealer (`Op 9`: `daoli-elab::sitop_s1_seal`).
//!
//! Strictly enforces the `S1` purity & anti-laundering gates before lowering valid
//! obligations (`ISO_BIJECTION`, `STRICT_REFINEMENT_ENUM`, `LAW_INSTANTIATION`,
//! `FARKAS_UNSAT`) into self-contained Classical Wen 3.0 (`序。`), compiled & checked
//! via `daoli-goal` + `daoli-kernel` (zero floats, `#![no_std]`, `#![forbid(unsafe_code)]`).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_core::json::Value as V;
use daoli_kernel::{KernelBudget, Stratum};

use crate::bundle::{compile_and_verify_detailed_with_budget, CompiledProof};

pub const MAX_SITOP_CARRIERS: usize = 6;
pub const MAX_SITOP_OPS: usize = 8;

#[derive(Debug, Clone)]
pub struct SitopSealError {
    pub code: &'static str,
    pub message: String,
}

impl SitopSealError {
    fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

#[derive(Debug)]
pub struct SitopSealedProof {
    pub goal_kind: String,
    pub canonical_s1_wen: String,
    pub proof: CompiledProof,
}

#[derive(Clone, Debug)]
struct CarrierRow {
    id: String,
    sort_code: u16,
    role_code: u16,
}

#[derive(Clone, Debug)]
struct OpRow {
    id: String,
    b0_code: u16,
    pol_code: u16,
    srcs: Vec<usize>,
    dsts: Vec<usize>,
}

#[derive(Clone, Debug)]
struct GraphData {
    carriers: Vec<CarrierRow>,
    ops: Vec<OpRow>,
    carrier_idx: BTreeMap<String, usize>,
    op_idx: BTreeMap<String, usize>,
}

/// Sanitize arbitrary UTF-8 carrier/op identifiers into unambiguous `daoli-goal`-safe
/// identifiers that never collide with reserved keywords or split on Han connectives
/// (`当`, `即`, `且`, `或`, `非`, `则`, `为`, `至`, etc.).
pub fn escape_goal_ident(prefix: &str, idx: usize, raw: &str) -> String {
    let mut out = format!("{prefix}_{idx}_");
    let mut took = 0usize;
    for b in raw.as_bytes() {
        if took >= 24 {
            break;
        }
        if b.is_ascii_alphanumeric() || *b == b'_' {
            out.push(*b as char);
            took += 1;
        } else {
            out.push('x');
            let hi = (b >> 4) & 0x0f;
            let lo = b & 0x0f;
            out.push(char::from(if hi < 10 { b'0' + hi } else { b'a' + hi - 10 }));
            out.push(char::from(if lo < 10 { b'0' + lo } else { b'a' + lo - 10 }));
            took += 3;
        }
    }
    if took == 0 {
        out.push_str("anon");
    }
    out
}

fn sort_code(s: &str) -> Result<u16, SitopSealError> {
    match s {
        "Vessel" => Ok(1),
        "Agent" => Ok(2),
        "Observer" => Ok(3),
        "Claim" => Ok(4),
        "Horizon" => Ok(5),
        "Channel" => Ok(6),
        "Entity" => Ok(7),
        _ => Err(SitopSealError::new(
            "E-S1-SEAL:SCHEMA",
            format!("unknown carrier sort `{s}`"),
        )),
    }
}

fn role_code(s: &str) -> Result<u16, SitopSealError> {
    match s {
        "Substrate" => Ok(1),
        "Taker" => Ok(2),
        "Source" => Ok(3),
        "Observer" => Ok(4),
        "Outcome" => Ok(5),
        "Anchor" => Ok(6),
        "Constraint" => Ok(7),
        _ => Err(SitopSealError::new(
            "E-S1-SEAL:SCHEMA",
            format!("unknown carrier causal_role `{s}`"),
        )),
    }
}

fn b0_op_code(s: &str) -> Result<u16, SitopSealError> {
    match s {
        "DRAIN" => Ok(1),
        "REPLENISH" => Ok(2),
        "STORE" => Ok(3),
        "OBSERVE" => Ok(4),
        "INTERVENE" => Ok(5),
        "INHIBIT" => Ok(6),
        "IMPLIES" => Ok(7),
        "AND" => Ok(8),
        "OR" => Ok(9),
        "NOT" => Ok(10),
        "EQ" => Ok(11),
        "STEP" => Ok(12),
        "FIBER_SPLIT" => Ok(13),
        "ADJOINT" => Ok(14),
        "GLUE" => Ok(15),
        "UNFOLD" => Ok(16),
        "STRATIFIED_QUOTE" => Ok(17),
        _ => Err(SitopSealError::new(
            "E-S1-SEAL:NON-S1-TAINT",
            format!("op `{s}` is not an S1 closed structural operator"),
        )),
    }
}

fn pol_code(s: &str) -> Result<u16, SitopSealError> {
    match s {
        "ENACTING" => Ok(1),
        "PREVENTING" => Ok(2),
        "OBSERVING" => Ok(3),
        _ => Err(SitopSealError::new(
            "E-S1-SEAL:SCHEMA",
            format!("unknown polarity `{s}`"),
        )),
    }
}

fn val_as_str(v: &V) -> Option<&str> {
    match v {
        V::String(s) => Some(s.as_str()),
        _ => None,
    }
}

fn check_non_empty_array(v: &V, key: &str) -> bool {
    matches!(v.get(key), Some(V::Array(arr)) if !arr.is_empty())
}

fn validate_and_extract_graph(g: &V, side: &str) -> Result<GraphData, SitopSealError> {
    if !matches!(g, V::Object(_)) {
        return Err(SitopSealError::new(
            "E-S1-SEAL:SCHEMA",
            format!("{side} graph must be a JSON object"),
        ));
    }
    if g.str("sketch_origin") == Some("S2_UNTRUSTED_SKETCH") {
        return Err(SitopSealError::new(
            "E-S1-SEAL:UNTRUSTED-SKETCH",
            format!("{side} has sketch_origin=S2_UNTRUSTED_SKETCH"),
        ));
    }
    if let Some(ms) = g.str("mode_stratum") {
        if ms != "S1" {
            return Err(SitopSealError::new(
                "E-S1-SEAL:NON-S1-TAINT",
                format!("{side} mode_stratum `{ms}` refused by S1 seal gate"),
            ));
        }
    }
    if g.get("has_s2_provenance") == Some(&V::Bool(true)) {
        return Err(SitopSealError::new(
            "E-S1-SEAL:NON-S1-TAINT",
            format!("{side} carries has_s2_provenance=true"),
        ));
    }
    if let Some(fk) = g.str("fiber_kind") {
        if matches!(fk, "StepRetired" | "EmptyV" | "FalseV" | "QueV" | "LueV") {
            return Err(SitopSealError::new(
                "E-S1-SEAL:NON-S1-TAINT",
                format!("{side} fiber_kind `{fk}` is not SealGate-clean DingV"),
            ));
        }
    }
    if let Some(ep) = g.str("epistemic") {
        if ep != "定" {
            return Err(SitopSealError::new(
                "E-S1-SEAL:NON-S1-TAINT",
                format!("{side} epistemic `{ep}` must be `定` for S1 seal"),
            ));
        }
    }
    for key in [
        "meta_forks",
        "debts",
        "unmapped_tokens",
        "retired_steps",
        "lue_guards",
    ] {
        if check_non_empty_array(g, key) {
            return Err(SitopSealError::new(
                "E-S1-SEAL:NON-S1-TAINT",
                format!("{side}.{key} must be empty for S1 seal"),
            ));
        }
    }

    let carriers_arr = match g.get("carriers") {
        Some(V::Array(a)) => a,
        _ => {
            return Err(SitopSealError::new(
                "E-S1-SEAL:SCHEMA",
                format!("{side}.carriers must be an array"),
            ))
        }
    };
    let ops_arr = match g.get("ops") {
        Some(V::Array(a)) => a,
        _ => {
            return Err(SitopSealError::new(
                "E-S1-SEAL:SCHEMA",
                format!("{side}.ops must be an array"),
            ))
        }
    };
    if carriers_arr.len() > MAX_SITOP_CARRIERS || ops_arr.len() > MAX_SITOP_OPS {
        return Err(SitopSealError::new(
            "E-S1-SEAL:OVER-BUDGET",
            format!(
                "{side} exceeds bounded S1 cap (carriers={}, ops={}; max 6x8)",
                carriers_arr.len(),
                ops_arr.len()
            ),
        ));
    }

    let mut carriers = Vec::with_capacity(carriers_arr.len());
    let mut carrier_idx = BTreeMap::new();
    for (idx, cv) in carriers_arr.iter().enumerate() {
        let id = cv.str("id").ok_or_else(|| {
            SitopSealError::new("E-S1-SEAL:SCHEMA", format!("{side}.carriers[{idx}].id missing"))
        })?;
        let st = cv.str("stratum").unwrap_or("S1");
        if st != "S1" {
            return Err(SitopSealError::new(
                "E-S1-SEAL:NON-S1-TAINT",
                format!("{side}.carriers[{idx}] stratum `{st}` != S1"),
            ));
        }
        let srt = sort_code(cv.str("sort").unwrap_or(""))?;
        let rl = role_code(cv.str("causal_role").unwrap_or(""))?;
        if carrier_idx.insert(String::from(id), idx).is_some() {
            return Err(SitopSealError::new(
                "E-S1-SEAL:SCHEMA",
                format!("{side} duplicate carrier id `{id}`"),
            ));
        }
        carriers.push(CarrierRow {
            id: String::from(id),
            sort_code: srt,
            role_code: rl,
        });
    }

    let mut ops = Vec::with_capacity(ops_arr.len());
    let mut op_idx = BTreeMap::new();
    for (idx, ov) in ops_arr.iter().enumerate() {
        let id = ov.str("id").ok_or_else(|| {
            SitopSealError::new("E-S1-SEAL:SCHEMA", format!("{side}.ops[{idx}].id missing"))
        })?;
        let st = ov.str("stratum").unwrap_or("S1");
        if st != "S1" {
            return Err(SitopSealError::new(
                "E-S1-SEAL:NON-S1-TAINT",
                format!("{side}.ops[{idx}] stratum `{st}` != S1"),
            ));
        }
        let bop = b0_op_code(ov.str("b0_op").unwrap_or(""))?;
        let pol = pol_code(ov.str("polarity").unwrap_or(""))?;
        let srcs = resolve_endpoint_list(ov.get("src"), &carrier_idx, side, "src")?;
        let dsts = resolve_endpoint_list(ov.get("dst"), &carrier_idx, side, "dst")?;
        if op_idx.insert(String::from(id), idx).is_some() {
            return Err(SitopSealError::new(
                "E-S1-SEAL:SCHEMA",
                format!("{side} duplicate op id `{id}`"),
            ));
        }
        ops.push(OpRow {
            id: String::from(id),
            b0_code: bop,
            pol_code: pol,
            srcs,
            dsts,
        });
    }

    Ok(GraphData {
        carriers,
        ops,
        carrier_idx,
        op_idx,
    })
}

fn resolve_endpoint_list(
    v: Option<&V>,
    carrier_idx: &BTreeMap<String, usize>,
    side: &str,
    field: &str,
) -> Result<Vec<usize>, SitopSealError> {
    let arr = match v {
        Some(V::Array(a)) => a,
        _ => {
            return Err(SitopSealError::new(
                "E-S1-SEAL:SCHEMA",
                format!("{side}.op.{field} must be an array"),
            ))
        }
    };
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(id) = val_as_str(item) else {
            return Err(SitopSealError::new(
                "E-S1-SEAL:SCHEMA",
                format!("{side}.op.{field} entry must be a string"),
            ));
        };
        let Some(&idx) = carrier_idx.get(id) else {
            return Err(SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                format!("{side}.op.{field} references unknown carrier `{id}`"),
            ));
        };
        out.push(idx);
    }
    Ok(out)
}

fn parse_pair_map(
    pairs_val: Option<&V>,
    left_map: &BTreeMap<String, usize>,
    right_map: &BTreeMap<String, usize>,
    kind: &str,
) -> Result<Vec<(usize, usize)>, SitopSealError> {
    let Some(V::Array(arr)) = pairs_val else {
        return Err(SitopSealError::new(
            "E-S1-SEAL:INVALID-WITNESS",
            format!("missing bijection.{kind} pair array"),
        ));
    };
    let mut out = Vec::with_capacity(arr.len());
    let mut seen_l = BTreeSet::new();
    let mut seen_r = BTreeSet::new();
    for item in arr {
        let V::Array(pair) = item else {
            return Err(SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                format!("bijection.{kind} entry must be a 2-element array"),
            ));
        };
        if pair.len() != 2 {
            return Err(SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                format!("bijection.{kind} entry must have length 2"),
            ));
        }
        let l_id = val_as_str(&pair[0]).ok_or_else(|| {
            SitopSealError::new("E-S1-SEAL:INVALID-WITNESS", "non-string pair id")
        })?;
        let r_id = val_as_str(&pair[1]).ok_or_else(|| {
            SitopSealError::new("E-S1-SEAL:INVALID-WITNESS", "non-string pair id")
        })?;
        let &li = left_map.get(l_id).ok_or_else(|| {
            SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                format!("unknown left {kind} id `{l_id}` in witness"),
            )
        })?;
        let &ri = right_map.get(r_id).ok_or_else(|| {
            SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                format!("unknown right {kind} id `{r_id}` in witness"),
            )
        })?;
        if !seen_l.insert(li) || !seen_r.insert(ri) {
            return Err(SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                format!("non-injective {kind} mapping on (`{l_id}`, `{r_id}`)"),
            ));
        }
        out.push((li, ri));
    }
    Ok(out)
}

fn build_balanced_conj(items: &[String]) -> String {
    match items.len() {
        0 => String::from("然"),
        1 => items[0].clone(),
        n => {
            let mid = n / 2;
            let l = build_balanced_conj(&items[..mid]);
            let r = build_balanced_conj(&items[mid..]);
            format!("(s1_band ({l}) ({r}))")
        }
    }
}

fn emit_carrier_defs(graph: &GraphData, side_tag: &str, out: &mut String) {
    for (idx, c) in graph.carriers.iter().enumerate() {
        let esc = escape_goal_ident(side_tag, idx, &c.id);
        out.push_str(&format!(
            "定 {esc} : 数 曰 {}。\n",
            c.role_code + c.sort_code * 16
        ));
    }
}

fn verify_and_emit_iso_or_refine(
    goal_kind: &str,
    left: &GraphData,
    right: &GraphData,
    spec: &V,
) -> Result<String, SitopSealError> {
    let Some(bij) = spec.get("bijection") else {
        return Err(SitopSealError::new(
            "E-S1-SEAL:INVALID-WITNESS",
            "s1_obligation_spec.bijection is required",
        ));
    };
    let c_pairs = parse_pair_map(
        bij.get("carriers"),
        &left.carrier_idx,
        &right.carrier_idx,
        "carriers",
    )?;
    let o_pairs = parse_pair_map(bij.get("ops"), &left.op_idx, &right.op_idx, "ops")?;

    if goal_kind == "ISO_BIJECTION"
        && (c_pairs.len() != left.carriers.len()
            || c_pairs.len() != right.carriers.len()
            || o_pairs.len() != left.ops.len()
            || o_pairs.len() != right.ops.len())
    {
        return Err(SitopSealError::new(
            "E-S1-SEAL:INVALID-WITNESS",
            "ISO_BIJECTION requires exact total bijection over all carriers and ops",
        ));
    }

    let mut c_map = BTreeMap::new();
    let mut c_checks: Vec<String> = Vec::new();
    for &(li, ri) in &c_pairs {
        let lc = &left.carriers[li];
        let rc = &right.carriers[ri];
        if lc.sort_code != rc.sort_code || lc.role_code != rc.role_code {
            return Err(SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                format!(
                    "carrier sort/role mismatch between `{}` and `{}`",
                    lc.id, rc.id
                ),
            ));
        }
        c_map.insert(li, ri);
        c_checks.push(format!("s1_nat_eq {} {}", lc.sort_code, rc.sort_code));
        c_checks.push(format!("s1_nat_eq {} {}", lc.role_code, rc.role_code));
    }

    let mut o_checks: Vec<String> = Vec::new();
    for &(li, ri) in &o_pairs {
        let lo = &left.ops[li];
        let ro = &right.ops[ri];
        if lo.b0_code != ro.b0_code || lo.pol_code != ro.pol_code {
            return Err(SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                format!(
                    "op b0_op/polarity mismatch between `{}` and `{}`",
                    lo.id, ro.id
                ),
            ));
        }
        if lo.srcs.len() != ro.srcs.len() || lo.dsts.len() != ro.dsts.len() {
            return Err(SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                format!("op arity mismatch between `{}` and `{}`", lo.id, ro.id),
            ));
        }
        o_checks.push(format!("s1_nat_eq {} {}", lo.b0_code, ro.b0_code));
        o_checks.push(format!("s1_nat_eq {} {}", lo.pol_code, ro.pol_code));
        for (&ls, &rs) in lo.srcs.iter().zip(ro.srcs.iter()) {
            let mapped = c_map.get(&ls).copied();
            if mapped != Some(rs) {
                return Err(SitopSealError::new(
                    "E-S1-SEAL:INVALID-WITNESS",
                    format!("op `{}` src edge not preserved by bijection into `{}`", lo.id, ro.id),
                ));
            }
            o_checks.push(format!("s1_nat_eq {} {}", rs, mapped.unwrap()));
        }
        for (&ld, &rd) in lo.dsts.iter().zip(ro.dsts.iter()) {
            let mapped = c_map.get(&ld).copied();
            if mapped != Some(rd) {
                return Err(SitopSealError::new(
                    "E-S1-SEAL:INVALID-WITNESS",
                    format!("op `{}` dst edge not preserved by bijection into `{}`", lo.id, ro.id),
                ));
            }
            o_checks.push(format!("s1_nat_eq {} {}", rd, mapped.unwrap()));
        }
    }

    let mut src = wen_prelude_header();
    emit_carrier_defs(left, "s1_l", &mut src);
    emit_carrier_defs(right, "s1_r", &mut src);
    let c_expr = build_balanced_conj(&c_checks);
    let o_expr = build_balanced_conj(&o_checks);
    src.push_str(&format!(
        "定 check_carriers : 然否 曰 {c_expr}。\n\
         定 check_ops : 然否 曰 {o_expr}。\n\
         定 check_s1_obligation : 然否 曰 s1_band check_carriers check_ops。\n\
         律 sitop_s1_sealed : check_s1_obligation = 然 证 确 (@自同.{{1}} 然否 然)。\n"
    ));
    Ok(src)
}

fn parse_rat_wire(v: &V) -> Result<(i128, i128), SitopSealError> {
    let n_str = v.str("num").ok_or_else(|| {
        SitopSealError::new("E-S1-SEAL:INVALID-WITNESS", "RatWire missing num string")
    })?;
    let d_str = v.str("den").unwrap_or("1");
    let n = n_str.parse::<i128>().map_err(|_| {
        SitopSealError::new("E-S1-SEAL:INVALID-WITNESS", "invalid RatWire num")
    })?;
    let d = d_str.parse::<i128>().map_err(|_| {
        SitopSealError::new("E-S1-SEAL:INVALID-WITNESS", "invalid RatWire den")
    })?;
    if d <= 0 {
        return Err(SitopSealError::new(
            "E-S1-SEAL:INVALID-WITNESS",
            "RatWire den must be strictly positive",
        ));
    }
    Ok((n, d))
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

fn lcm_checked(a: i128, b: i128) -> Option<i128> {
    let g = gcd_i128(a, b);
    (a / g).checked_mul(b)
}

fn verify_and_emit_farkas(
    left: &GraphData,
    spec: &V,
) -> Result<String, SitopSealError> {
    let Some(fp) = spec.get("farkas_proof") else {
        return Err(SitopSealError::new(
            "E-S1-SEAL:INVALID-WITNESS",
            "FARKAS_UNSAT requires s1_obligation_spec.farkas_proof",
        ));
    };
    let (Some(V::Array(mults_v)), Some(V::Array(rows_v))) =
        (fp.get("multipliers"), fp.get("constraints"))
    else {
        return Err(SitopSealError::new(
            "E-S1-SEAL:INVALID-WITNESS",
            "farkas_proof must contain multipliers and constraints arrays",
        ));
    };
    if mults_v.is_empty() || mults_v.len() != rows_v.len() {
        return Err(SitopSealError::new(
            "E-S1-SEAL:INVALID-WITNESS",
            "farkas_proof multipliers/constraints length mismatch",
        ));
    }

    let mut mults = Vec::with_capacity(mults_v.len());
    let mut lcm_y = 1i128;
    for mv in mults_v {
        let (n, d) = parse_rat_wire(mv)?;
        if n < 0 {
            return Err(SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                "Farkas multiplier must be >= 0",
            ));
        }
        lcm_y = lcm_checked(lcm_y, d).ok_or_else(|| {
            SitopSealError::new("E-S1-SEAL:OVER-BUDGET", "Farkas denominator overflow")
        })?;
        mults.push((n, d));
    }

    let mut cols: Option<usize> = None;
    let mut rows = Vec::with_capacity(rows_v.len());
    let mut rhs_list = Vec::with_capacity(rows_v.len());
    let mut lcm_a = 1i128;
    for rv in rows_v {
        let Some(V::Array(coeffs_v)) = rv.get("coeffs") else {
            return Err(SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                "farkas constraint missing coeffs array",
            ));
        };
        if let Some(c) = cols {
            if c != coeffs_v.len() {
                return Err(SitopSealError::new(
                    "E-S1-SEAL:INVALID-WITNESS",
                    "inconsistent farkas coeff width",
                ));
            }
        } else {
            cols = Some(coeffs_v.len());
        }
        let mut r_coeffs = Vec::with_capacity(coeffs_v.len());
        for cv in coeffs_v {
            let (n, d) = parse_rat_wire(cv)?;
            lcm_a = lcm_checked(lcm_a, d).ok_or_else(|| {
                SitopSealError::new("E-S1-SEAL:OVER-BUDGET", "Farkas denominator overflow")
            })?;
            r_coeffs.push((n, d));
        }
        let (rn, rd) = parse_rat_wire(rv.get("rhs").ok_or_else(|| {
            SitopSealError::new("E-S1-SEAL:INVALID-WITNESS", "farkas row missing rhs")
        })?)?;
        lcm_a = lcm_checked(lcm_a, rd).ok_or_else(|| {
            SitopSealError::new("E-S1-SEAL:OVER-BUDGET", "Farkas denominator overflow")
        })?;
        rows.push(r_coeffs);
        rhs_list.push((rn, rd));
    }

    let n_cols = cols.unwrap_or(0);
    let ys: Vec<i128> = mults
        .iter()
        .map(|&(n, d)| n.checked_mul(lcm_y / d).unwrap_or(0))
        .collect();

    let mut checks: Vec<String> = Vec::new();
    for j in 0..n_cols {
        let mut pos_terms = Vec::new();
        let mut neg_terms = Vec::new();
        let mut sum = 0i128;
        for (i, row) in rows.iter().enumerate() {
            let (cn, cd) = row[j];
            let a_ij = cn * (lcm_a / cd);
            sum += ys[i] * a_ij;
            let prod = ys[i] * a_ij.abs();
            if prod > 512 {
                return Err(SitopSealError::new(
                    "E-S1-SEAL:OVER-BUDGET",
                    "scaled Farkas term exceeds finite DNat threshold",
                ));
            }
            if prod > 0 {
                if a_ij >= 0 {
                    pos_terms.push(prod);
                } else {
                    neg_terms.push(prod);
                }
            }
        }
        if sum != 0 {
            return Err(SitopSealError::new(
                "E-S1-SEAL:INVALID-WITNESS",
                format!("Farkas annihilator fails on column {j}: sum={sum} != 0"),
            ));
        }
        let pos_expr = sum_terms_expr(&pos_terms);
        let neg_expr = sum_terms_expr(&neg_terms);
        checks.push(format!("s1_nat_eq ({pos_expr}) ({neg_expr})"));
    }

    let mut rhs_sum = 0i128;
    let mut rhs_pos = Vec::new();
    let mut rhs_neg = Vec::new();
    for (i, &(rn, rd)) in rhs_list.iter().enumerate() {
        let b_i = rn * (lcm_a / rd);
        rhs_sum += ys[i] * b_i;
        let prod = ys[i] * b_i.abs();
        if prod > 512 {
            return Err(SitopSealError::new(
                "E-S1-SEAL:OVER-BUDGET",
                "scaled Farkas rhs term exceeds finite DNat threshold",
            ));
        }
        if prod > 0 {
            if b_i >= 0 {
                rhs_pos.push(prod);
            } else {
                rhs_neg.push(prod);
            }
        }
    }
    if rhs_sum >= 0 {
        return Err(SitopSealError::new(
            "E-S1-SEAL:INVALID-WITNESS",
            format!("Farkas strict conflict y^T b < 0 fails: {rhs_sum} >= 0"),
        ));
    }
    let gap = (-rhs_sum) as i128;
    if gap > 512 {
        return Err(SitopSealError::new(
            "E-S1-SEAL:OVER-BUDGET",
            "Farkas strict gap exceeds DNat literal cap",
        ));
    }
    rhs_pos.push(gap);
    let lhs_strict = sum_terms_expr(&rhs_pos);
    let rhs_strict = sum_terms_expr(&rhs_neg);
    checks.push(format!("s1_nat_eq ({lhs_strict}) ({rhs_strict})"));
    let cond = build_balanced_conj(&checks);

    let mut src = wen_prelude_header();
    emit_carrier_defs(left, "s1_f", &mut src);
    src.push_str(&format!(
        "定 check_s1_obligation : 然否 曰 {cond}。\n\
         律 sitop_s1_sealed : check_s1_obligation = 然 证 确 (@自同.{{1}} 然否 然)。\n"
    ));
    Ok(src)
}

fn sum_terms_expr(terms: &[i128]) -> String {
    if terms.is_empty() {
        return String::from("0");
    }
    let mut acc = format!("{}", terms[0]);
    for &t in &terms[1..] {
        acc = format!("(加 ({acc}) {t})");
    }
    acc
}

fn wen_prelude_header() -> String {
    String::from(
        "序。\n\
         定 s1_band (a b:然否) : 然否 曰 然否之归 (函 (_:然否)=>然否) 否 b a。\n\
         定 s1_nat_is_zero (n:数) : 然否 曰 数之归 (函 (_:数)=>然否) 然 (函 (_:数) (_:然否)=>否) n。\n\
         定 s1_nat_eq (a b:数) : 然否 曰 数之归 (函 (_:数)=>数→然否) s1_nat_is_zero (函 (_:数) (ih:数→然否) (m:数)=>数之归 (函 (_:数)=>然否) 否 (函 (m0:数) (_:然否)=>ih m0) m) a b。\n",
    )
}

pub fn seal_sitop_s1_json(
    input_json: &str,
    export_lean: bool,
    budget: Option<&KernelBudget>,
) -> Result<SitopSealedProof, SitopSealError> {
    let root = daoli_core::json::parse(input_json).map_err(|_| {
        SitopSealError::new("E-S1-SEAL:SCHEMA", "invalid JSON input for Op 9 sitop_s1_seal")
    })?;
    if !matches!(root, V::Object(_)) {
        return Err(SitopSealError::new(
            "E-S1-SEAL:SCHEMA",
            "Op 9 input must be a JSON object",
        ));
    }

    if let Some(badge) = root.str("trust_badge") {
        if badge == "SMT_ATTESTED_UNCERTIFIED" {
            return Err(SitopSealError::new(
                "E-S1-SEAL:UNCERTIFIED-BADGE",
                "SMT_ATTESTED_UNCERTIFIED cannot be sealed into VERIFIED_S1_DUAL_KERNEL",
            ));
        }
        if badge == "S2_UNTRUSTED_SKETCH" {
            return Err(SitopSealError::new(
                "E-S1-SEAL:UNTRUSTED-SKETCH",
                "S2_UNTRUSTED_SKETCH refused by S1 seal gate",
            ));
        }
    }
    if let Some(smt) = root.get("smt_oracle") {
        if smt.str("smt_status") == Some("UNSAT_CDCL_EUF_UNCERTIFIED") {
            return Err(SitopSealError::new(
                "E-S1-SEAL:UNCERTIFIED-BADGE",
                "UNSAT_CDCL_EUF_UNCERTIFIED oracle status cannot mint S1 certificate",
            ));
        }
    }

    let left_v = root.get("left").ok_or_else(|| {
        SitopSealError::new("E-S1-SEAL:SCHEMA", "missing `left` SitOpGraph")
    })?;
    let left = validate_and_extract_graph(left_v, "left")?;
    let right_opt = match root.get("right") {
        Some(rv) if !matches!(rv, V::Null) => Some(validate_and_extract_graph(rv, "right")?),
        _ => None,
    };

    let spec_v = root
        .get("s1_obligation_spec")
        .or_else(|| {
            root.get("compare_result")
                .and_then(|c| c.get("s1_obligation_spec"))
        })
        .unwrap_or(&root);

    let goal_kind = spec_v.str("goal_kind").ok_or_else(|| {
        SitopSealError::new(
            "E-S1-SEAL:SCHEMA",
            "missing s1_obligation_spec.goal_kind",
        )
    })?;

    let canonical_s1_wen = match goal_kind {
        "ISO_BIJECTION" | "STRICT_REFINEMENT_ENUM" => {
            let right = right_opt.as_ref().ok_or_else(|| {
                SitopSealError::new(
                    "E-S1-SEAL:SCHEMA",
                    format!("{goal_kind} requires `right` SitOpGraph"),
                )
            })?;
            verify_and_emit_iso_or_refine(goal_kind, &left, right, spec_v)?
        }
        "LAW_INSTANTIATION" => {
            let right = right_opt.as_ref().unwrap_or(&left);
            verify_and_emit_iso_or_refine(goal_kind, &left, right, spec_v)?
        }
        "FARKAS_UNSAT" => verify_and_emit_farkas(&left, spec_v)?,
        _ => {
            return Err(SitopSealError::new(
                "E-S1-SEAL:UNSUPPORTED-GOAL-KIND",
                format!("unsupported s1 goal_kind `{goal_kind}`"),
            ))
        }
    };

    let proof = compile_and_verify_detailed_with_budget(&canonical_s1_wen, None, export_lean, budget)
        .map_err(|(e, _)| SitopSealError::new("E-S1-SEAL:KERNEL-REJECTED", e.detail()))?;

    if proof.goal_origin != "daoli-goal" {
        return Err(SitopSealError::new(
            "E-S1-SEAL:GOAL-ORIGIN",
            format!("expected internal goal_origin `daoli-goal`, got `{}`", proof.goal_origin),
        ));
    }
    if proof.root_eff.stratum != Stratum::S1 || !proof.root_eff.offers.is_empty() {
        return Err(SitopSealError::new(
            "E-S1-SEAL:NON-S1-TAINT",
            "compiled S1 proof carries non-S1 stratum or open offers",
        ));
    }

    Ok(SitopSealedProof {
        goal_kind: String::from(goal_kind),
        canonical_s1_wen,
        proof,
    })
}
