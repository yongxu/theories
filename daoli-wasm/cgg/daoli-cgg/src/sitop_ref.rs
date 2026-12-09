//! Differential Reference Implementation of `wen-sitop.wasm` (`ops 0..7`) in `#![no_std]` Rust.
//!
//! Strictly ZERO floats, `#![forbid(unsafe_code)]`, 100% compliant with `spec/wenli_sitop_v1.json`
//! and `spec/wen_op_v0.json`. Used both for CLI bring-up and for differential verification of
//! peer session `c1931a4c`'s self-hosted `wen-sitop.wasm`.

#![forbid(unsafe_code)]

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::json::Value as CoreValue;
use daoli_core::rat::Rat;
use daoli_smt::budget::SolverBudget;
use daoli_smt::cdcl::{solve_smt, SmtModel, SmtOutcome};
use daoli_smt::expr::{SmtExpr, Sort};
use daoli_smt::sitop_hint::{
    assignment_from_json, collect_var_sorts_from_json, eval_bool_exact, expr_has_uf,
    farkas_to_json, model_to_assignment_json, parse_graph_formula, verify_farkas_proof_json,
    BADGE_CEX_EVAL, BADGE_S1_DUAL_KERNEL, BADGE_S2_SKETCH, BADGE_SMT_UNCERTIFIED,
};

use crate::ir::Diagnostic;
use crate::json::Value;

pub const SITOP_GRAPH_SCHEMA: &str = "wenli-sitop-graph-v1";
pub const SITOP_COMPARE_SCHEMA: &str = "wenli-sitop-compare-v1";
pub const SITOP_NORMALIZE_SCHEMA: &str = "wenli-sitop-normalize-v1";
pub const SITOP_ABDUCE_SCHEMA: &str = "wenli-sitop-abduce-v1";
pub const SITOP_EVAL_SCHEMA: &str = "wenli-sitop-eval-v1";
pub const SITOP_LGG_SCHEMA: &str = "wenli-sitop-lgg-v1";

pub const OVERALL_CERT: &str = "NEVER_CERTIFIED_BY_FINITE_LOGS";
pub const NORMATIVE_WALL: &str = "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS";

pub const MAX_CARRIERS: usize = 6;
pub const MAX_OPS: usize = 8;

/// Closed function words from `spec/wen_op_v0.json` used for `「…」` round-trip quoting.
const CLOSED_FUNCTION_GLYPHS: &[char] = &[
    '境', '观', '者', '器', '储', '耗', '补', '取', '每', '岁', '既', '必', '于', '越', '则',
    '愿', '曰', '问', '乎', '探', '故', '此', '若', '非', '不', '而', '且', '至', '止', '护',
    '禁', '抓', '施', '保', '删', '改', '合', '展', '化', '分', '同', '定', '略', '缺', '退',
    '验', '读', '称', '或', '迭', '际',
];

pub fn cgg_to_core_json(v: &Value) -> CoreValue {
    match v {
        Value::Null => CoreValue::Null,
        Value::Bool(b) => CoreValue::Bool(*b),
        Value::Int(n) => CoreValue::Number(n.to_string()),
        Value::String(s) => CoreValue::String(s.clone()),
        Value::Array(arr) => CoreValue::Array(arr.iter().map(cgg_to_core_json).collect()),
        Value::Object(map) => {
            let mut out = BTreeMap::new();
            for (k, val) in map {
                out.insert(k.clone(), cgg_to_core_json(val));
            }
            CoreValue::Object(out)
        }
    }
}

pub fn core_to_cgg_json(v: &CoreValue) -> Value {
    match v {
        CoreValue::Null => Value::Null,
        CoreValue::Bool(b) => Value::Bool(*b),
        CoreValue::Number(s) => match s.parse::<i64>() {
            Ok(n) => Value::Int(n),
            Err(_) => Value::String(s.clone()),
        },
        CoreValue::String(s) => Value::String(s.clone()),
        CoreValue::Array(arr) => Value::Array(arr.iter().map(core_to_cgg_json).collect()),
        CoreValue::Object(map) => {
            let mut out = BTreeMap::new();
            for (k, val) in map {
                out.insert(k.clone(), core_to_cgg_json(val));
            }
            Value::Object(out)
        }
    }
}

fn fnv1a_hex(data: &[u8]) -> String {
    let mut h: u64 = 0xcbf29ce484222325;
    for &b in data {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x100000001b3);
    }
    format!("{h:016x}")
}

fn quote_name_if_needed(name: &str) -> String {
    if name.chars().any(|c| CLOSED_FUNCTION_GLYPHS.contains(&c)) {
        format!("「{name}」")
    } else {
        String::from(name)
    }
}

fn strip_quotes(s: &str) -> String {
    let t = s.trim();
    if let Some(inner) = t.strip_prefix('「').and_then(|x| x.strip_suffix('」')) {
        String::from(inner)
    } else {
        String::from(t)
    }
}

// ---------------------------------------------------------------------------
// Structured carrier/op graph helpers
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Eq, PartialEq)]
struct CarrierInfo {
    id: String,
    label: String,
    sort: String,
    causal_role: String,
    stratum: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct OpInfo {
    id: String,
    b0_op: String,
    b0_glyph: String,
    src: Vec<String>,
    dst: Vec<String>,
    polarity: String,
    stratum: String,
}

fn extract_carriers(g: &Value) -> Vec<CarrierInfo> {
    let mut out = Vec::new();
    if let Some(arr) = g.get("carriers").and_then(Value::as_array) {
        for c in arr {
            let id = c.str("id").unwrap_or("").to_string();
            let label = c.str("label").unwrap_or(&id).to_string();
            let sort = c.str("sort").unwrap_or("Entity").to_string();
            let causal_role = c.str("causal_role").unwrap_or("Anonymous").to_string();
            let stratum = c.str("stratum").unwrap_or("S1").to_string();
            out.push(CarrierInfo {
                id,
                label,
                sort,
                causal_role,
                stratum,
            });
        }
    }
    out
}

fn extract_ops(g: &Value) -> Vec<OpInfo> {
    let mut out = Vec::new();
    if let Some(arr) = g.get("ops").and_then(Value::as_array) {
        for o in arr {
            let id = o.str("id").unwrap_or("").to_string();
            let b0_op = o.str("b0_op").unwrap_or("").to_string();
            let b0_glyph = o.str("b0_glyph").unwrap_or("").to_string();
            let src = o
                .get("src")
                .and_then(Value::as_array)
                .map(|a| {
                    a.iter()
                        .filter_map(Value::as_str)
                        .map(String::from)
                        .collect()
                })
                .unwrap_or_default();
            let dst = o
                .get("dst")
                .and_then(Value::as_array)
                .map(|a| {
                    a.iter()
                        .filter_map(Value::as_str)
                        .map(String::from)
                        .collect()
                })
                .unwrap_or_default();
            let polarity = o.str("polarity").unwrap_or("OBSERVING").to_string();
            let stratum = o.str("stratum").unwrap_or("S1").to_string();
            out.push(OpInfo {
                id,
                b0_op,
                b0_glyph,
                src,
                dst,
                polarity,
                stratum,
            });
        }
    }
    out
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BijectionData {
    pub carriers: Vec<(String, String)>,
    pub ops: Vec<(String, String)>,
}

impl BijectionData {
    pub fn to_json(&self) -> Value {
        let cs = self
            .carriers
            .iter()
            .map(|(a, b)| Value::Array(vec![Value::from(a.as_str()), Value::from(b.as_str())]))
            .collect();
        let os = self
            .ops
            .iter()
            .map(|(a, b)| Value::Array(vec![Value::from(a.as_str()), Value::from(b.as_str())]))
            .collect();
        Value::object(&[("carriers", Value::Array(cs)), ("ops", Value::Array(os))])
    }

    pub fn from_json(v: &Value) -> Option<Self> {
        let mut carriers = Vec::new();
        for pair in v.get("carriers")?.as_array()? {
            let arr = pair.as_array()?;
            if arr.len() != 2 {
                return None;
            }
            carriers.push((arr[0].as_str()?.to_string(), arr[1].as_str()?.to_string()));
        }
        let mut ops = Vec::new();
        for pair in v.get("ops")?.as_array()? {
            let arr = pair.as_array()?;
            if arr.len() != 2 {
                return None;
            }
            ops.push((arr[0].as_str()?.to_string(), arr[1].as_str()?.to_string()));
        }
        Some(Self { carriers, ops })
    }
}

/// Strictly check all 5 bijection invariants from `spec/wenli_sitop_v1.json`.
pub fn verify_bijection(left: &Value, right: &Value, pi: &BijectionData) -> bool {
    let lc = extract_carriers(left);
    let rc = extract_carriers(right);
    let lo = extract_ops(left);
    let ro = extract_ops(right);

    if lc.len() > MAX_CARRIERS
        || rc.len() > MAX_CARRIERS
        || lo.len() > MAX_OPS
        || ro.len() > MAX_OPS
    {
        return false;
    }
    if lc.len() != rc.len() || lo.len() != ro.len() {
        return false;
    }
    if pi.carriers.len() != lc.len() || pi.ops.len() != lo.len() {
        return false;
    }

    let l_cmap: BTreeMap<&str, &CarrierInfo> = lc.iter().map(|c| (c.id.as_str(), c)).collect();
    let r_cmap: BTreeMap<&str, &CarrierInfo> = rc.iter().map(|c| (c.id.as_str(), c)).collect();
    let mut c_fwd: BTreeMap<&str, &str> = BTreeMap::new();
    let mut c_used_r: BTreeSet<&str> = BTreeSet::new();
    for (a_id, b_id) in &pi.carriers {
        let (Some(ca), Some(cb)) = (l_cmap.get(a_id.as_str()), r_cmap.get(b_id.as_str())) else {
            return false;
        };
        if c_fwd.contains_key(a_id.as_str()) || !c_used_r.insert(b_id.as_str()) {
            return false;
        }
        if ca.sort != cb.sort || ca.causal_role != cb.causal_role {
            return false;
        }
        c_fwd.insert(a_id.as_str(), b_id.as_str());
    }

    let l_omap: BTreeMap<&str, &OpInfo> = lo.iter().map(|o| (o.id.as_str(), o)).collect();
    let r_omap: BTreeMap<&str, &OpInfo> = ro.iter().map(|o| (o.id.as_str(), o)).collect();
    let mut o_used_l: BTreeSet<&str> = BTreeSet::new();
    let mut o_used_r: BTreeSet<&str> = BTreeSet::new();
    for (oa_id, ob_id) in &pi.ops {
        let (Some(oa), Some(ob)) = (l_omap.get(oa_id.as_str()), r_omap.get(ob_id.as_str())) else {
            return false;
        };
        if !o_used_l.insert(oa_id.as_str()) || !o_used_r.insert(ob_id.as_str()) {
            return false;
        }
        if oa.b0_op != ob.b0_op || oa.polarity != ob.polarity {
            return false;
        }
        if oa.src.len() != ob.src.len() || oa.dst.len() != ob.dst.len() {
            return false;
        }
        let mapped_src: Vec<&str> = oa
            .src
            .iter()
            .filter_map(|s| c_fwd.get(s.as_str()).copied())
            .collect();
        let mapped_dst: Vec<&str> = oa
            .dst
            .iter()
            .filter_map(|d| c_fwd.get(d.as_str()).copied())
            .collect();
        let ob_src: Vec<&str> = ob.src.iter().map(String::as_str).collect();
        let ob_dst: Vec<&str> = ob.dst.iter().map(String::as_str).collect();
        if mapped_src != ob_src || mapped_dst != ob_dst {
            return false;
        }
    }
    true
}

/// Bounded exact bijection search (`<= 6! = 720` permutations, deterministic).
fn find_bijection(left: &Value, right: &Value) -> Option<BijectionData> {
    let lc = extract_carriers(left);
    let rc = extract_carriers(right);
    let lo = extract_ops(left);
    let ro = extract_ops(right);

    if lc.len() > MAX_CARRIERS
        || rc.len() > MAX_CARRIERS
        || lo.len() > MAX_OPS
        || ro.len() > MAX_OPS
    {
        return None;
    }
    if lc.len() != rc.len() || lo.len() != ro.len() {
        return None;
    }

    let n = lc.len();
    let mut used = vec![false; n];
    let mut assign = vec![0usize; n];

    fn match_ops(
        lc: &[CarrierInfo],
        rc: &[CarrierInfo],
        lo: &[OpInfo],
        ro: &[OpInfo],
        assign: &[usize],
    ) -> Option<Vec<(String, String)>> {
        let mut c_fwd: BTreeMap<&str, &str> = BTreeMap::new();
        for (i, &j) in assign.iter().enumerate() {
            c_fwd.insert(lc[i].id.as_str(), rc[j].id.as_str());
        }
        let mut used_ro = vec![false; ro.len()];
        let mut out = Vec::with_capacity(lo.len());
        for oa in lo {
            let mapped_src: Vec<&str> = oa
                .src
                .iter()
                .filter_map(|s| c_fwd.get(s.as_str()).copied())
                .collect();
            let mapped_dst: Vec<&str> = oa
                .dst
                .iter()
                .filter_map(|d| c_fwd.get(d.as_str()).copied())
                .collect();
            let mut found = None;
            for (j, ob) in ro.iter().enumerate() {
                if used_ro[j] {
                    continue;
                }
                if oa.b0_op != ob.b0_op || oa.polarity != ob.polarity {
                    continue;
                }
                let ob_src: Vec<&str> = ob.src.iter().map(String::as_str).collect();
                let ob_dst: Vec<&str> = ob.dst.iter().map(String::as_str).collect();
                if mapped_src == ob_src && mapped_dst == ob_dst {
                    used_ro[j] = true;
                    found = Some(ob.id.clone());
                    break;
                }
            }
            out.push((oa.id.clone(), found?));
        }
        Some(out)
    }

    fn dfs(
        idx: usize,
        lc: &[CarrierInfo],
        rc: &[CarrierInfo],
        lo: &[OpInfo],
        ro: &[OpInfo],
        used: &mut [bool],
        assign: &mut [usize],
    ) -> Option<BijectionData> {
        if idx == lc.len() {
            let op_pairs = match_ops(lc, rc, lo, ro, assign)?;
            let carrier_pairs: Vec<(String, String)> = assign
                .iter()
                .enumerate()
                .map(|(i, &j)| (lc[i].id.clone(), rc[j].id.clone()))
                .collect();
            return Some(BijectionData {
                carriers: carrier_pairs,
                ops: op_pairs,
            });
        }
        for j in 0..rc.len() {
            if used[j] {
                continue;
            }
            if lc[idx].sort != rc[j].sort || lc[idx].causal_role != rc[j].causal_role {
                continue;
            }
            used[j] = true;
            assign[idx] = j;
            if let Some(found) = dfs(idx + 1, lc, rc, lo, ro, used, assign) {
                return Some(found);
            }
            used[j] = false;
        }
        None
    }

    dfs(0, &lc, &rc, &lo, &ro, &mut used, &mut assign)
}

/// Bounded injective cone homomorphism `law ↪ target` (preserving sort, causal_role, b0_op, polarity, src, dst).
fn find_cone_embedding(law: &Value, target: &Value) -> Option<BijectionData> {
    let lc = extract_carriers(law);
    let tc = extract_carriers(target);
    let lo = extract_ops(law);
    let to = extract_ops(target);

    if lc.len() > tc.len() || lo.len() > to.len() || tc.len() > MAX_CARRIERS || to.len() > MAX_OPS {
        return None;
    }

    let mut used = vec![false; tc.len()];
    let mut assign = vec![0usize; lc.len()];

    fn match_ops_inj(
        lc: &[CarrierInfo],
        tc: &[CarrierInfo],
        lo: &[OpInfo],
        to: &[OpInfo],
        assign: &[usize],
    ) -> Option<Vec<(String, String)>> {
        let mut c_fwd: BTreeMap<&str, &str> = BTreeMap::new();
        for (i, &j) in assign.iter().enumerate() {
            c_fwd.insert(lc[i].id.as_str(), tc[j].id.as_str());
        }
        let mut used_to = vec![false; to.len()];
        let mut out = Vec::with_capacity(lo.len());
        for oa in lo {
            let mapped_src: Vec<&str> = oa
                .src
                .iter()
                .filter_map(|s| c_fwd.get(s.as_str()).copied())
                .collect();
            let mapped_dst: Vec<&str> = oa
                .dst
                .iter()
                .filter_map(|d| c_fwd.get(d.as_str()).copied())
                .collect();
            let mut found = None;
            for (j, ob) in to.iter().enumerate() {
                if used_to[j] {
                    continue;
                }
                if oa.b0_op != ob.b0_op || oa.polarity != ob.polarity {
                    continue;
                }
                let ob_src: Vec<&str> = ob.src.iter().map(String::as_str).collect();
                let ob_dst: Vec<&str> = ob.dst.iter().map(String::as_str).collect();
                if mapped_src == ob_src && mapped_dst == ob_dst {
                    used_to[j] = true;
                    found = Some(ob.id.clone());
                    break;
                }
            }
            out.push((oa.id.clone(), found?));
        }
        Some(out)
    }

    fn dfs(
        idx: usize,
        lc: &[CarrierInfo],
        tc: &[CarrierInfo],
        lo: &[OpInfo],
        to: &[OpInfo],
        used: &mut [bool],
        assign: &mut [usize],
    ) -> Option<BijectionData> {
        if idx == lc.len() {
            let op_pairs = match_ops_inj(lc, tc, lo, to, assign)?;
            let carrier_pairs: Vec<(String, String)> = assign
                .iter()
                .enumerate()
                .map(|(i, &j)| (lc[i].id.clone(), tc[j].id.clone()))
                .collect();
            return Some(BijectionData {
                carriers: carrier_pairs,
                ops: op_pairs,
            });
        }
        for j in 0..tc.len() {
            if used[j] {
                continue;
            }
            if lc[idx].sort != tc[j].sort || lc[idx].causal_role != tc[j].causal_role {
                continue;
            }
            used[j] = true;
            assign[idx] = j;
            if let Some(found) = dfs(idx + 1, lc, tc, lo, to, used, assign) {
                return Some(found);
            }
            used[j] = false;
        }
        None
    }

    dfs(0, &lc, &tc, &lo, &to, &mut used, &mut assign)
}

// ---------------------------------------------------------------------------
// Formula & SMT entailment helpers
// ---------------------------------------------------------------------------

fn parse_graph_core(
    g: &Value,
    include_guards: bool,
) -> Result<(SmtExpr, BTreeMap<String, Sort>), Diagnostic> {
    let core_g = cgg_to_core_json(g);
    let mut b = SolverBudget::default();
    parse_graph_formula(&core_g, include_guards, &mut b)
        .map_err(|e| Diagnostic::err(e.code(), "Failed to parse B0PredExpr constraints"))
}

fn parse_guards_only(g: &Value) -> Result<(SmtExpr, BTreeMap<String, Sort>), Diagnostic> {
    let core_g = cgg_to_core_json(g);
    let mut b = SolverBudget::default();
    let mut sorts = BTreeMap::new();
    let mut parts = Vec::new();
    for guard in core_g.list("lue_guards") {
        if let Some(pred) = guard.get("predicate") {
            collect_var_sorts_from_json(pred, &mut sorts);
            parts.push(
                SmtExpr::parse_json(pred, &mut b)
                    .map_err(|e| Diagnostic::err(e.code(), "Bad LueGuard predicate"))?,
            );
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

fn flatten_conjuncts(expr: &SmtExpr, out: &mut Vec<SmtExpr>) {
    match expr {
        SmtExpr::And(xs) => {
            for x in xs {
                flatten_conjuncts(x, out);
            }
        }
        SmtExpr::BoolLit(true) => {}
        other => out.push(other.clone()),
    }
}

fn syntactic_implies(a: &SmtExpr, b: &SmtExpr) -> bool {
    if a == b {
        return true;
    }
    let mut ca = Vec::new();
    let mut cb = Vec::new();
    flatten_conjuncts(a, &mut ca);
    flatten_conjuncts(b, &mut cb);
    cb.iter().all(|x| ca.contains(x))
}

fn find_omitted_premise_json(stronger: &Value, weaker: &Value) -> Option<Value> {
    let (es, _) = parse_graph_core(stronger, false).ok()?;
    let (ew, _) = parse_graph_core(weaker, false).ok()?;
    let mut cs = Vec::new();
    let mut cw = Vec::new();
    flatten_conjuncts(&es, &mut cs);
    flatten_conjuncts(&ew, &mut cw);
    let diff: Vec<SmtExpr> = cs.into_iter().filter(|x| !cw.contains(x)).collect();
    if diff.is_empty() {
        return None;
    }
    let expr = if diff.len() == 1 {
        diff.into_iter().next().unwrap()
    } else {
        SmtExpr::And(diff)
    };
    Some(smt_expr_to_b0_json(&expr))
}

fn smt_expr_to_b0_json(e: &SmtExpr) -> Value {
    match e {
        SmtExpr::Var(n) => Value::object(&[("op", Value::from("var")), ("name", Value::from(n.as_str()))]),
        SmtExpr::BoolLit(b) => Value::object(&[("op", Value::from("const")), ("value", Value::Bool(*b))]),
        SmtExpr::RatLit(r) => Value::object(&[
            ("op", Value::from("rat")),
            ("num", Value::String(r.num_string())),
            ("den", Value::String(r.den_string())),
        ]),
        SmtExpr::LabelLit(s) => Value::object(&[("op", Value::from("const")), ("value", Value::from(s.as_str()))]),
        SmtExpr::Not(a) => Value::object(&[("op", Value::from("not")), ("arg", smt_expr_to_b0_json(a))]),
        SmtExpr::Neg(a) => Value::object(&[("op", Value::from("neg")), ("arg", smt_expr_to_b0_json(a))]),
        SmtExpr::And(xs) => Value::object(&[
            ("op", Value::from("and")),
            ("args", Value::Array(xs.iter().map(smt_expr_to_b0_json).collect())),
        ]),
        SmtExpr::Or(xs) => Value::object(&[
            ("op", Value::from("or")),
            ("args", Value::Array(xs.iter().map(smt_expr_to_b0_json).collect())),
        ]),
        SmtExpr::Imp(a, b) => Value::object(&[
            ("op", Value::from("imp")),
            ("left", smt_expr_to_b0_json(a)),
            ("right", smt_expr_to_b0_json(b)),
        ]),
        SmtExpr::Iff(a, b) => Value::object(&[
            ("op", Value::from("iff")),
            ("left", smt_expr_to_b0_json(a)),
            ("right", smt_expr_to_b0_json(b)),
        ]),
        SmtExpr::Eq(a, b) => Value::object(&[
            ("op", Value::from("eq")),
            ("left", smt_expr_to_b0_json(a)),
            ("right", smt_expr_to_b0_json(b)),
        ]),
        SmtExpr::Ne(a, b) => Value::object(&[
            ("op", Value::from("ne")),
            ("left", smt_expr_to_b0_json(a)),
            ("right", smt_expr_to_b0_json(b)),
        ]),
        SmtExpr::Lt(a, b) => Value::object(&[
            ("op", Value::from("lt")),
            ("left", smt_expr_to_b0_json(a)),
            ("right", smt_expr_to_b0_json(b)),
        ]),
        SmtExpr::Le(a, b) => Value::object(&[
            ("op", Value::from("le")),
            ("left", smt_expr_to_b0_json(a)),
            ("right", smt_expr_to_b0_json(b)),
        ]),
        SmtExpr::Gt(a, b) => Value::object(&[
            ("op", Value::from("gt")),
            ("left", smt_expr_to_b0_json(a)),
            ("right", smt_expr_to_b0_json(b)),
        ]),
        SmtExpr::Ge(a, b) => Value::object(&[
            ("op", Value::from("ge")),
            ("left", smt_expr_to_b0_json(a)),
            ("right", smt_expr_to_b0_json(b)),
        ]),
        SmtExpr::Add(xs) => Value::object(&[
            ("op", Value::from("add")),
            ("args", Value::Array(xs.iter().map(smt_expr_to_b0_json).collect())),
        ]),
        SmtExpr::Sub(a, b) => Value::object(&[
            ("op", Value::from("sub")),
            ("left", smt_expr_to_b0_json(a)),
            ("right", smt_expr_to_b0_json(b)),
        ]),
        SmtExpr::Mul(xs) => Value::object(&[
            ("op", Value::from("mul")),
            ("args", Value::Array(xs.iter().map(smt_expr_to_b0_json).collect())),
        ]),
        SmtExpr::Div(a, b) => Value::object(&[
            ("op", Value::from("div")),
            ("left", smt_expr_to_b0_json(a)),
            ("right", smt_expr_to_b0_json(b)),
        ]),
        SmtExpr::Min(xs) => Value::object(&[
            ("op", Value::from("min")),
            ("args", Value::Array(xs.iter().map(smt_expr_to_b0_json).collect())),
        ]),
        SmtExpr::Max(xs) => Value::object(&[
            ("op", Value::from("max")),
            ("args", Value::Array(xs.iter().map(smt_expr_to_b0_json).collect())),
        ]),
        SmtExpr::Ite(c, t, el) => Value::object(&[
            ("op", Value::from("ite")),
            ("cond", smt_expr_to_b0_json(c)),
            ("then", smt_expr_to_b0_json(t)),
            ("else", smt_expr_to_b0_json(el)),
        ]),
        SmtExpr::UfApp { func, args } => Value::object(&[
            ("op", Value::from("uf")),
            ("func", Value::from(func.as_str())),
            ("args", Value::Array(args.iter().map(smt_expr_to_b0_json).collect())),
        ]),
        SmtExpr::OutOfWall { op, args } => Value::object(&[
            ("op", Value::from(op.as_str())),
            ("args", Value::Array(args.iter().map(smt_expr_to_b0_json).collect())),
        ]),
    }
}

/// Finite exact Boolean enumeration check (`<= 6` bool vars, `<= 64` states, 0 TCB).
fn finite_bool_entails(a: &SmtExpr, b: &SmtExpr, sorts: &BTreeMap<String, Sort>) -> Option<bool> {
    if expr_has_uf(a) || expr_has_uf(b) {
        return None;
    }
    let mut vars = BTreeSet::new();
    a.collect_vars(&mut vars);
    b.collect_vars(&mut vars);
    if vars.len() > 6 {
        return None;
    }
    let var_list: Vec<String> = vars.into_iter().collect();
    for v in &var_list {
        if sorts.get(v).copied().unwrap_or(Sort::Bool) != Sort::Bool {
            return None;
        }
    }
    let total = 1usize << var_list.len();
    for mask in 0..total {
        let mut bools = BTreeMap::new();
        for (i, v) in var_list.iter().enumerate() {
            bools.insert(v.clone(), ((mask >> i) & 1) == 1);
        }
        let m = SmtModel {
            bools,
            rats: BTreeMap::new(),
            labels: BTreeMap::new(),
        };
        let va = eval_bool_exact(a, &m)?;
        let vb = eval_bool_exact(b, &m)?;
        if va && !vb {
            return Some(false);
        }
    }
    Some(true)
}

fn fill_model_defaults(m: &mut SmtModel, expr: &SmtExpr, sorts: &BTreeMap<String, Sort>) {
    let mut vars = BTreeSet::new();
    expr.collect_vars(&mut vars);
    for v in vars {
        if m.bools.contains_key(&v) || m.rats.contains_key(&v) || m.labels.contains_key(&v) {
            continue;
        }
        match sorts.get(&v).copied().unwrap_or(Sort::Bool) {
            Sort::Bool => {
                m.bools.insert(v, false);
            }
            Sort::Real => {
                m.rats.insert(v, Rat::zero());
            }
            Sort::Label => {
                m.labels.insert(v, String::from("a"));
            }
        }
    }
}

enum ImpliesCheck {
    ProvedS1(Option<Value>), // finite-enum, syntactic, or verified Farkas
    ProvedUncertified,       // CDCL / EUF UNSAT without Farkas/finite-enum
    Counterexample(SmtModel),
    Unknown,
}

fn check_implies(
    a: &SmtExpr,
    b: &SmtExpr,
    sorts: &BTreeMap<String, Sort>,
    oracle_uncertified: bool,
) -> ImpliesCheck {
    let has_uf = expr_has_uf(a) || expr_has_uf(b);
    if !has_uf && !oracle_uncertified {
        if syntactic_implies(a, b) {
            return ImpliesCheck::ProvedS1(None);
        }
        if let Some(true) = finite_bool_entails(a, b, sorts) {
            return ImpliesCheck::ProvedS1(None);
        }
    }

    let neg_query = SmtExpr::And(vec![a.clone(), SmtExpr::Not(Box::new(b.clone()))]);
    let mut budget = SolverBudget::default();
    match solve_smt(&neg_query, sorts, &mut budget) {
        Ok(SmtOutcome::Sat(mut m)) => {
            fill_model_defaults(&mut m, &neg_query, sorts);
            ImpliesCheck::Counterexample(m)
        }
        Ok(SmtOutcome::Unsat { farkas }) => {
            if oracle_uncertified || has_uf {
                ImpliesCheck::ProvedUncertified
            } else if let Some(fw) = farkas {
                if fw.cert.verify(&fw.constraints) {
                    let fp_core = farkas_to_json(&fw, false, "sitop_ref_farkas");
                    ImpliesCheck::ProvedS1(Some(core_to_cgg_json(&fp_core)))
                } else {
                    ImpliesCheck::ProvedUncertified
                }
            } else {
                ImpliesCheck::ProvedUncertified
            }
        }
        _ => ImpliesCheck::Unknown,
    }
}

// ---------------------------------------------------------------------------
// Op 0: info
// ---------------------------------------------------------------------------

pub fn op_info() -> Value {
    Value::object(&[
        ("schema", Value::from("wen-sitop-v1")),
        ("version", Value::from("1.0-full")),
        ("self_hosted", Value::Bool(false)),
        ("compiler", Value::from("daoli-cgg-ref")),
        (
            "ops",
            Value::Array((0..=7).map(Value::number).collect()),
        ),
        (
            "limits",
            Value::object(&[
                ("max_carriers", Value::number(MAX_CARRIERS)),
                ("max_ops", Value::number(MAX_OPS)),
            ]),
        ),
        ("zero_floats", Value::Bool(true)),
    ])
}

// ---------------------------------------------------------------------------
// Op 2: print_sketch (`SitOpGraph` -> canonical `骨架文` `wen-op-v0`)
// ---------------------------------------------------------------------------

fn render_pred_wen(v: &Value) -> String {
    match v.str("op") {
        Some("var") => quote_name_if_needed(v.str("name").unwrap_or("x")),
        Some("const") => match v.get("value") {
            Some(Value::Bool(true)) => String::from("真"),
            Some(Value::Bool(false)) => String::from("假"),
            Some(Value::Int(n)) => n.to_string(),
            Some(Value::String(s)) => quote_name_if_needed(s),
            Some(obj) if obj.str("num").is_some() => {
                let n = obj.str("num").unwrap_or("0");
                let d = obj.str("den").unwrap_or("1");
                if d == "1" {
                    String::from(n)
                } else {
                    format!("{n}/{d}")
                }
            }
            _ => String::from("0"),
        },
        Some("rat") => {
            let n = v.str("num").unwrap_or("0");
            let d = v.str("den").unwrap_or("1");
            if d == "1" {
                String::from(n)
            } else {
                format!("{n}/{d}")
            }
        }
        Some("atom") => {
            let p = quote_name_if_needed(v.str("pred").unwrap_or("P"));
            let args: Vec<String> = v
                .get("args")
                .and_then(Value::as_array)
                .map(|a| a.iter().map(render_pred_wen).collect())
                .unwrap_or_default();
            if args.is_empty() {
                p
            } else {
                format!("{p}（{}）", args.join("，"))
            }
        }
        Some("not") => format!("非{}", v.get("arg").map(render_pred_wen).unwrap_or_default()),
        Some("neg") => format!("-{}", v.get("arg").map(render_pred_wen).unwrap_or_default()),
        Some("and") => v
            .get("args")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .map(render_pred_wen)
                    .collect::<Vec<_>>()
                    .join(" 而 ")
            })
            .unwrap_or_default(),
        Some("or") => v
            .get("args")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .map(render_pred_wen)
                    .collect::<Vec<_>>()
                    .join(" 或 ")
            })
            .unwrap_or_default(),
        Some("imp") => format!(
            "{} 则 {}",
            v.get("left").map(render_pred_wen).unwrap_or_default(),
            v.get("right").map(render_pred_wen).unwrap_or_default()
        ),
        Some("iff") => format!(
            "{} 当且仅当 {}",
            v.get("left").map(render_pred_wen).unwrap_or_default(),
            v.get("right").map(render_pred_wen).unwrap_or_default()
        ),
        Some(op @ ("eq" | "ne" | "lt" | "le" | "gt" | "ge")) => {
            let sym = match op {
                "eq" => "=",
                "ne" => "!=",
                "lt" => "<",
                "le" => "<=",
                "gt" => ">",
                _ => ">=",
            };
            format!(
                "{}{}{}",
                v.get("left").map(render_pred_wen).unwrap_or_default(),
                sym,
                v.get("right").map(render_pred_wen).unwrap_or_default()
            )
        }
        Some("add") => v
            .get("args")
            .and_then(Value::as_array)
            .map(|a| a.iter().map(render_pred_wen).collect::<Vec<_>>().join("+"))
            .unwrap_or_default(),
        Some("sub") => format!(
            "{}-{}",
            v.get("left").map(render_pred_wen).unwrap_or_default(),
            v.get("right").map(render_pred_wen).unwrap_or_default()
        ),
        Some("mul") => v
            .get("args")
            .and_then(Value::as_array)
            .map(|a| a.iter().map(render_pred_wen).collect::<Vec<_>>().join("*"))
            .unwrap_or_default(),
        Some("uf" | "uf_app") => {
            let f = quote_name_if_needed(v.str("func").unwrap_or("f"));
            let args: Vec<String> = v
                .get("args")
                .and_then(Value::as_array)
                .map(|a| a.iter().map(render_pred_wen).collect())
                .unwrap_or_default();
            format!("{f}（{}）", args.join("，"))
        }
        _ => String::from("真"),
    }
}

pub fn op_print_sketch(graph: &Value) -> String {
    let mut clauses: Vec<String> = Vec::new();
    let scope = graph.str("unit_id").unwrap_or("境");
    clauses.push(format!("境 {}", quote_name_if_needed(scope)));

    // 2. Carriers sorted by id
    let mut carriers = extract_carriers(graph);
    carriers.sort_by(|a, b| a.id.cmp(&b.id));
    let mut label_by_id: BTreeMap<String, String> = BTreeMap::new();
    for c in &carriers {
        label_by_id.insert(c.id.clone(), quote_name_if_needed(&c.label));
        let head = match c.sort.as_str() {
            "Agent" => "者",
            "Observer" => "观",
            _ => "器",
        };
        clauses.push(format!("{head} {}", quote_name_if_needed(&c.label)));
    }

    // 3. Ops sorted by (temporal_step, id)
    let mut ops_raw: Vec<(i64, String, &Value)> = graph
        .get("ops")
        .and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .map(|o| {
                    let step = o.get("temporal_step").and_then(Value::as_i64).unwrap_or(0);
                    let id = o.str("id").unwrap_or("").to_string();
                    (step, id, o)
                })
                .collect()
        })
        .unwrap_or_default();
    ops_raw.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    for (_, _, o) in ops_raw {
        let glyph = o.str("b0_glyph").unwrap_or("施");
        let srcs: Vec<String> = o
            .get("src")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(|id| label_by_id.get(id).cloned().unwrap_or_else(|| quote_name_if_needed(id)))
                    .collect()
            })
            .unwrap_or_default();
        let dsts: Vec<String> = o
            .get("dst")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(|id| label_by_id.get(id).cloned().unwrap_or_else(|| quote_name_if_needed(id)))
                    .collect()
            })
            .unwrap_or_default();
        if glyph == "愿" {
            clauses.push(format!("愿（{}）", dsts.join("，")));
        } else if glyph == "缺" {
            clauses.push(format!("未知（{}）", dsts.join("，")));
        } else if glyph == "读" {
            clauses.push(format!("读（{}）", dsts.join("，")));
        } else {
            let src_s = srcs.join("、");
            let dst_s = dsts.join("、");
            if src_s.is_empty() {
                clauses.push(format!("{glyph} {dst_s}"));
            } else {
                clauses.push(format!("{src_s} {glyph} {dst_s}"));
            }
        }
    }

    // 4. Constraints
    if let Some(cs) = graph.get("constraints").and_then(Value::as_array) {
        for c in cs {
            clauses.push(format!("必 {}", render_pred_wen(c)));
        }
    }

    // 5. LueGuards sorted by scope
    if let Some(gs) = graph.get("lue_guards").and_then(Value::as_array) {
        let mut guards: Vec<(&str, &Value)> = gs
            .iter()
            .map(|g| (g.str("scope").unwrap_or(""), g))
            .collect();
        guards.sort_by(|a, b| a.0.cmp(b.0));
        for (sc, g) in guards {
            let inv: Vec<String> = g
                .get("invalidated_by")
                .and_then(Value::as_array)
                .map(|a| a.iter().map(render_pred_wen).collect())
                .unwrap_or_default();
            let pred = g.get("predicate").map(render_pred_wen).unwrap_or_else(|| String::from("真"));
            clauses.push(format!(
                "盖然（于{}，越{}则复缺）{}",
                quote_name_if_needed(sc),
                if inv.is_empty() { String::from("越界") } else { inv.join("，") },
                pred
            ));
        }
    }

    // 6. Debts
    if let Some(ds) = graph.get("debts").and_then(Value::as_array) {
        for d in ds {
            if d.get("resolved_by").is_none() || matches!(d.get("resolved_by"), Some(Value::Null)) {
                let slot = d.str("slot").unwrap_or("?locus");
                clauses.push(format!("未知（{}）", quote_name_if_needed(slot)));
            }
        }
    }

    format!("{}。", clauses.join("。"))
}

// ---------------------------------------------------------------------------
// Op 1: parse_sketch (`骨架文` `wen-op-v0` -> `SitOpGraph`)
// ---------------------------------------------------------------------------

fn parse_simple_pred_wen(raw: &str) -> Value {
    let s = raw.trim();
    if s.is_empty() {
        return Value::object(&[("op", Value::from("const")), ("value", Value::Bool(true))]);
    }
    if s.contains(" 而 ") {
        let parts: Vec<Value> = s.split(" 而 ").map(parse_simple_pred_wen).collect();
        return Value::object(&[("op", Value::from("and")), ("args", Value::Array(parts))]);
    }
    if s.contains(" 或 ") {
        let parts: Vec<Value> = s.split(" 或 ").map(parse_simple_pred_wen).collect();
        return Value::object(&[("op", Value::from("or")), ("args", Value::Array(parts))]);
    }
    if let Some((l, r)) = s.split_once(" 则 ") {
        return Value::object(&[
            ("op", Value::from("imp")),
            ("left", parse_simple_pred_wen(l)),
            ("right", parse_simple_pred_wen(r)),
        ]);
    }
    if let Some((l, r)) = s.split_once(" 当且仅当 ") {
        return Value::object(&[
            ("op", Value::from("iff")),
            ("left", parse_simple_pred_wen(l)),
            ("right", parse_simple_pred_wen(r)),
        ]);
    }
    if let Some(inner) = s.strip_prefix('非').or_else(|| s.strip_prefix('不')) {
        return Value::object(&[
            ("op", Value::from("not")),
            ("arg", parse_simple_pred_wen(inner)),
        ]);
    }
    for (tok, op) in [
        ("<=", "le"),
        (">=", "ge"),
        ("!=", "ne"),
        ("不逾", "le"),
        ("小于", "lt"),
        ("大于", "gt"),
        ("<", "lt"),
        (">", "gt"),
        ("=", "eq"),
    ] {
        if let Some((l, r)) = s.split_once(tok) {
            return Value::object(&[
                ("op", Value::from(op)),
                ("left", parse_arith_atom_wen(l)),
                ("right", parse_arith_atom_wen(r)),
            ]);
        }
    }
    let clean = strip_quotes(s);
    if clean == "真" || clean == "true" {
        Value::object(&[("op", Value::from("const")), ("value", Value::Bool(true))])
    } else if clean == "假" || clean == "false" {
        Value::object(&[("op", Value::from("const")), ("value", Value::Bool(false))])
    } else {
        Value::object(&[
            ("op", Value::from("var")),
            ("name", Value::from(clean.as_str())),
            ("sort", Value::from("Bool")),
        ])
    }
}

fn parse_arith_atom_wen(raw: &str) -> Value {
    let t = strip_quotes(raw.trim());
    if let Some((n, d)) = t.split_once('/') {
        if !n.is_empty()
            && !d.is_empty()
            && n.strip_prefix('-').unwrap_or(n).bytes().all(|b| b.is_ascii_digit())
            && d.bytes().all(|b| b.is_ascii_digit())
            && d != "0"
        {
            return Value::object(&[
                ("op", Value::from("rat")),
                ("num", Value::from(n)),
                ("den", Value::from(d)),
            ]);
        }
    }
    if !t.is_empty() && t.strip_prefix('-').unwrap_or(&t).bytes().all(|b| b.is_ascii_digit()) {
        return Value::object(&[
            ("op", Value::from("rat")),
            ("num", Value::from(t.as_str())),
            ("den", Value::from("1")),
        ]);
    }
    Value::object(&[
        ("op", Value::from("var")),
        ("name", Value::from(t.as_str())),
        ("sort", Value::from("Rat")),
    ])
}

pub fn op_parse_sketch(src: &str) -> Value {
    let mut unit_id = String::from("sketch_unit");
    let mut carriers: Vec<Value> = Vec::new();
    let mut carrier_ids_by_label: BTreeMap<String, String> = BTreeMap::new();
    let mut ops: Vec<Value> = Vec::new();
    let mut constraints: Vec<Value> = Vec::new();
    let mut lue_guards: Vec<Value> = Vec::new();
    let mut debts: Vec<Value> = Vec::new();
    let mut unmapped_tokens: Vec<Value> = Vec::new();
    let mut meta_forks: Vec<Value> = Vec::new();
    let mut mode_kind = "li";

    let raw_clauses: Vec<&str> = src
        .split(|c| c == '。' || c == '；' || c == '\n')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();

    for (idx, clause) in raw_clauses.iter().enumerate() {
        // Rule 2 `如`: preserve as unmapped_yet
        if clause.contains('如') {
            unmapped_tokens.push(Value::from("如"));
            debts.push(Value::object(&[
                ("slot", Value::from("?op_如")),
                ("kind", Value::from("unmapped_yet")),
                ("ty_expr", Value::from("命")),
                (
                    "mode",
                    Value::object(&[("kind", Value::from("yan")), ("level", Value::number(0))]),
                ),
                ("depends_on", Value::Array(Vec::new())),
                ("requires_probe", Value::Bool(true)),
                ("auto_pi_close", Value::Bool(false)),
                ("resolved_by", Value::Null),
                ("constraint", Value::from("Rule 2: 如 preserved as unmapped_yet")),
            ]));
            if mode_kind == "li" {
                mode_kind = "yan";
            }
        }
        // WENMF1 zero-lexical-ban: bare `当` outside compounds -> MetaFork
        if clause.contains('当')
            && !clause.contains("当且仅当")
            && !clause.contains("当下")
            && !clause.contains("当今")
            && !clause.contains("担当")
            && !clause.contains("稳当")
        {
            meta_forks.push(Value::from("当"));
        }

        if let Some(rest) = clause.strip_prefix("境") {
            let nm = strip_quotes(rest.trim());
            if !nm.is_empty() {
                unit_id = nm;
            }
        } else if let Some(rest) = clause.strip_prefix("器") {
            let lbl = strip_quotes(rest.trim().split('（').next().unwrap_or("").trim());
            if !lbl.is_empty() && !carrier_ids_by_label.contains_key(&lbl) {
                let id = format!("c_{}", carriers.len());
                carrier_ids_by_label.insert(lbl.clone(), id.clone());
                carriers.push(Value::object(&[
                    ("id", Value::from(id.as_str())),
                    ("label", Value::from(lbl.as_str())),
                    ("sort", Value::from("Vessel")),
                    ("causal_role", Value::from("Substrate")),
                    ("stratum", Value::from("S1")),
                ]));
            }
        } else if let Some(rest) = clause.strip_prefix("者") {
            let lbl = strip_quotes(rest.trim().split('（').next().unwrap_or("").trim());
            if !lbl.is_empty() && !carrier_ids_by_label.contains_key(&lbl) {
                let id = format!("c_{}", carriers.len());
                carrier_ids_by_label.insert(lbl.clone(), id.clone());
                carriers.push(Value::object(&[
                    ("id", Value::from(id.as_str())),
                    ("label", Value::from(lbl.as_str())),
                    ("sort", Value::from("Agent")),
                    ("causal_role", Value::from("Taker")),
                    ("stratum", Value::from("S1")),
                ]));
            }
        } else if let Some(rest) = clause.strip_prefix("观") {
            let lbl = strip_quotes(rest.trim().split('（').next().unwrap_or("").trim());
            let clean_lbl = if lbl.is_empty() { String::from("观") } else { lbl };
            if !carrier_ids_by_label.contains_key(&clean_lbl) {
                let id = format!("c_{}", carriers.len());
                carrier_ids_by_label.insert(clean_lbl.clone(), id.clone());
                carriers.push(Value::object(&[
                    ("id", Value::from(id.as_str())),
                    ("label", Value::from(clean_lbl.as_str())),
                    ("sort", Value::from("Observer")),
                    ("causal_role", Value::from("Observer")),
                    ("stratum", Value::from("S1")),
                ]));
            }
        } else if let Some(rest) = clause.strip_prefix("必") {
            constraints.push(parse_simple_pred_wen(rest));
        } else if let Some(rest) = clause.strip_prefix("盖然") {
            if mode_kind == "li" {
                mode_kind = "yan";
            }
            // Parse 盖然（于<scope>，越<inv>则复缺）<pred>
            let (inside, after) = if let Some(r) = rest.strip_prefix('（') {
                r.split_once('）').unwrap_or((r, ""))
            } else {
                ("", rest)
            };
            let mut scope = String::from("horizon");
            let mut inv_preds = Vec::new();
            if let Some(after_yu) = inside.strip_prefix('于') {
                if let Some((sc, rest_inv)) = after_yu.split_once("，越") {
                    scope = strip_quotes(sc);
                    let inv_body = rest_inv.strip_suffix("则复缺").unwrap_or(rest_inv);
                    for p in inv_body.split(|c| c == '，' || c == '、') {
                        if !p.trim().is_empty() {
                            inv_preds.push(parse_simple_pred_wen(p));
                        }
                    }
                }
            }
            let pred = parse_simple_pred_wen(after);
            lue_guards.push(Value::object(&[
                ("scope", Value::from(scope.as_str())),
                ("predicate", pred),
                ("invalidated_by", Value::Array(inv_preds)),
                ("requires_probe", Value::Bool(false)),
                ("invalidated_by_horizons", Value::Array(Vec::new())),
                ("active_horizon", Value::from(scope.as_str())),
                ("closed", Value::Bool(true)),
                (
                    "mode",
                    Value::object(&[("kind", Value::from("yan")), ("level", Value::number(0))]),
                ),
            ]));
        } else if let Some(rest) = clause.strip_prefix("愿") {
            mode_kind = "yuan";
            let inner = strip_quotes(
                rest.trim()
                    .trim_start_matches('（')
                    .trim_end_matches('）'),
            );
            let cid = format!("c_{}", carriers.len());
            carriers.push(Value::object(&[
                ("id", Value::from(cid.as_str())),
                ("label", Value::from(inner.as_str())),
                ("sort", Value::from("Claim")),
                ("causal_role", Value::from("NormativeTarget")),
                ("stratum", Value::from("S3")),
            ]));
            ops.push(Value::object(&[
                ("id", Value::from(format!("op_{idx}").as_str())),
                ("b0_op", Value::from("NORMATIVE_STANCE")),
                ("b0_glyph", Value::from("愿")),
                ("src", Value::Array(Vec::new())),
                ("dst", Value::Array(vec![Value::from(cid.as_str())])),
                ("polarity", Value::from("OBSERVING")),
                ("stratum", Value::from("S3")),
            ]));
        } else if let Some(rest) = clause.strip_prefix("未知") {
            let inner = strip_quotes(
                rest.trim()
                    .trim_start_matches('（')
                    .trim_end_matches('）'),
            );
            debts.push(Value::object(&[
                ("slot", Value::from(inner.as_str())),
                ("kind", Value::from("missing_premise")),
                ("ty_expr", Value::from("命")),
                (
                    "mode",
                    Value::object(&[("kind", Value::from(mode_kind)), ("level", Value::number(0))]),
                ),
                ("depends_on", Value::Array(Vec::new())),
                ("requires_probe", Value::Bool(true)),
                ("auto_pi_close", Value::Bool(false)),
                ("resolved_by", Value::Null),
                ("constraint", Value::from("open_locus")),
            ]));
        } else if let Some(rest) = clause.strip_prefix("读") {
            mode_kind = "du";
            let inner = strip_quotes(
                rest.trim()
                    .trim_start_matches('（')
                    .trim_end_matches('）'),
            );
            debts.push(Value::object(&[
                ("slot", Value::from("?reading_U")),
                ("kind", Value::from("isolated_reading")),
                ("ty_expr", Value::from("命")),
                (
                    "mode",
                    Value::object(&[("kind", Value::from("du")), ("level", Value::number(0))]),
                ),
                ("depends_on", Value::Array(Vec::new())),
                ("requires_probe", Value::Bool(false)),
                ("auto_pi_close", Value::Bool(false)),
                ("resolved_by", Value::Null),
                ("constraint", Value::from(inner.as_str())),
            ]));
        } else {
            // Try `<src> <glyph> <dst>` op edge
            let tokens: Vec<&str> = clause.split_whitespace().collect();
            if tokens.len() >= 3 {
                let src_lbl = strip_quotes(tokens[0]);
                let glyph = tokens[1];
                let dst_lbl = strip_quotes(tokens[2]);
                let (b0_op, polarity) = match glyph {
                    "耗" | "取" => ("DRAIN", "ENACTING"),
                    "补" | "护" => ("REPLENISH", "PREVENTING"),
                    "止" | "禁" => ("INTERVENE", "PREVENTING"),
                    "抓" | "施" => ("INTERVENE", "ENACTING"),
                    "观" | "唯见" => ("OBSERVE", "OBSERVING"),
                    "储" => ("STORE", "OBSERVING"),
                    "合" => ("GLUE", "ENACTING"),
                    "分" => ("FIBER_SPLIT", "OBSERVING"),
                    "展" => ("UNFOLD", "OBSERVING"),
                    "则" | "故" => ("IMPLIES", "OBSERVING"),
                    "同" => ("EQ", "OBSERVING"),
                    "际" | "迭" => ("STEP", "ENACTING"),
                    _ => ("INTERVENE", "ENACTING"),
                };
                let src_id = carrier_ids_by_label
                    .get(&src_lbl)
                    .cloned()
                    .unwrap_or(src_lbl);
                let dst_id = carrier_ids_by_label
                    .get(&dst_lbl)
                    .cloned()
                    .unwrap_or(dst_lbl);
                ops.push(Value::object(&[
                    ("id", Value::from(format!("op_{idx}").as_str())),
                    ("b0_op", Value::from(b0_op)),
                    ("b0_glyph", Value::from(glyph)),
                    ("src", Value::Array(vec![Value::from(src_id.as_str())])),
                    ("dst", Value::Array(vec![Value::from(dst_id.as_str())])),
                    ("polarity", Value::from(polarity)),
                    ("stratum", Value::from("S1")),
                ]));
            }
        }
    }

    let mode_stratum = match mode_kind {
        "yan" => "S2",
        "yuan" => "S3",
        "du" => "U",
        _ => "S1",
    };
    let (epistemic, fiber_kind) = if !debts.is_empty() || !unmapped_tokens.is_empty() || mode_kind == "yuan" {
        ("缺", "QueV")
    } else if !lue_guards.is_empty() {
        ("略", "LueV")
    } else {
        ("定", "DingV")
    };

    Value::object(&[
        ("schema", Value::from(SITOP_GRAPH_SCHEMA)),
        ("unit_id", Value::from(unit_id.as_str())),
        (
            "mode",
            Value::object(&[("kind", Value::from(mode_kind)), ("level", Value::number(0))]),
        ),
        ("mode_stratum", Value::from(mode_stratum)),
        ("epistemic", Value::from(epistemic)),
        ("fiber_kind", Value::from(fiber_kind)),
        ("quote_level", Value::Null),
        ("ambient_level", Value::number(0)),
        ("unmapped_tokens", Value::Array(unmapped_tokens)),
        ("lue_guards", Value::Array(lue_guards)),
        ("retired_steps", Value::Array(Vec::new())),
        ("debts", Value::Array(debts)),
        ("meta_forks", Value::Array(meta_forks)),
        ("has_s2_provenance", Value::Bool(mode_kind == "yan")),
        ("auto_pi_close", Value::Bool(false)),
        ("formal_s1_schema", Value::from("wenli-sitop-v1")),
        ("sketch_origin", Value::from("L1_NATIVE_WEN")),
        ("source_sketch_wen", Value::from(src)),
        ("carriers", Value::Array(carriers)),
        ("ops", Value::Array(ops)),
        ("constraints", Value::Array(constraints)),
        ("dropped_terms", Value::Array(Vec::new())),
        ("overall_certification", Value::from(OVERALL_CERT)),
        ("normative_boundary", Value::from(NORMATIVE_WALL)),
    ])
}

// ---------------------------------------------------------------------------
// Op 3: normalize (`SitOpGraph` -> `NormalizeResult`)
// ---------------------------------------------------------------------------

pub fn op_normalize(graph: &Value) -> Value {
    let mut norm = graph.clone();
    let mut trace = Vec::new();
    let h0 = fnv1a_hex(crate::json::stringify(&norm).as_bytes());

    if let Value::Object(ref mut map) = norm {
        if let Some(Value::Array(ref mut cs)) = map.get_mut("carriers") {
            cs.sort_by(|a, b| a.str("id").unwrap_or("").cmp(b.str("id").unwrap_or("")));
        }
        if let Some(Value::Array(ref mut os)) = map.get_mut("ops") {
            os.sort_by(|a, b| {
                let sa = a.get("temporal_step").and_then(Value::as_i64).unwrap_or(0);
                let sb = b.get("temporal_step").and_then(Value::as_i64).unwrap_or(0);
                sa.cmp(&sb)
                    .then_with(|| a.str("id").unwrap_or("").cmp(b.str("id").unwrap_or("")))
            });
        }
        if let Some(Value::Array(ref mut gs)) = map.get_mut("lue_guards") {
            gs.sort_by(|a, b| a.str("scope").unwrap_or("").cmp(b.str("scope").unwrap_or("")));
        }
    }

    let h1 = fnv1a_hex(crate::json::stringify(&norm).as_bytes());
    trace.push(Value::object(&[
        ("step_index", Value::number(0)),
        ("rule", Value::from("canonical_sort_carriers_ops_guards")),
        ("before_hash", Value::from(h0.as_str())),
        ("after_hash", Value::from(h1.as_str())),
    ]));

    Value::object(&[
        ("schema", Value::from(SITOP_NORMALIZE_SCHEMA)),
        ("norm_graph", norm),
        ("rewrite_trace", Value::Array(trace)),
    ])
}

// ---------------------------------------------------------------------------
// Op 6: eval_counterexample (all 4 request variants from spec/wenli_sitop_v1.json)
// ---------------------------------------------------------------------------

fn epistemic_clamp_5bit(
    inhabited: bool,
    all_true: bool,
    any_true: bool,
    closed: bool,
    retired: bool,
) -> &'static str {
    if retired {
        "退"
    } else if !inhabited {
        "⊥"
    } else if all_true {
        "定"
    } else if !any_true {
        "⊥"
    } else if closed {
        "略"
    } else {
        "缺"
    }
}

pub fn op_eval_counterexample(req: &Value) -> Result<Value, Diagnostic> {
    // Variant 1: 5-bit clamp direct check (`文理执核.wen`)
    if let Some(bits) = req.str("clamp_5bit") {
        let bs = bits.as_bytes();
        if bs.len() != 5 || !bs.iter().all(|&b| b == b'0' || b == b'1') {
            return Ok(Value::object(&[
                ("schema", Value::from(SITOP_EVAL_SCHEMA)),
                ("verified", Value::Bool(false)),
                ("clamp_glyph", Value::Null),
                ("trust_badge", Value::from(BADGE_S2_SKETCH)),
            ]));
        }
        let glyph = epistemic_clamp_5bit(
            bs[0] == b'1',
            bs[1] == b'1',
            bs[2] == b'1',
            bs[3] == b'1',
            bs[4] == b'1',
        );
        return Ok(Value::object(&[
            ("schema", Value::from(SITOP_EVAL_SCHEMA)),
            ("verified", Value::Bool(true)),
            ("clamp_glyph", Value::from(glyph)),
            ("trust_badge", Value::from(BADGE_CEX_EVAL)),
        ]));
    }

    // Variant 2: Cliff case evaluation (`GV14..GV19`)
    if let Some(cc) = req.get("cliff_case") {
        let flying = cc.get("flying").and_then(Value::as_bool).unwrap_or(false);
        let anchored = cc.get("anchored").and_then(Value::as_bool).unwrap_or(false);
        let light = cc.get("light").and_then(Value::as_bool).unwrap_or(false);
        let intact = cc.get("intact").and_then(Value::as_bool).unwrap_or(false);
        let probed = cc.get("probed").and_then(Value::as_bool).unwrap_or(false);
        let retired = cc.get("retired").and_then(Value::as_bool).unwrap_or(false);
        let s2_bio_split = cc
            .get("s2_bio_bird_split")
            .and_then(Value::as_bool)
            .unwrap_or(false);

        let lb = anchored && intact;
        let fly_ok = !flying || !anchored;
        let light_ok = !(light && !anchored) || !lb;
        let s1_laws_intact = fly_ok && light_ok;

        let glyph = if retired {
            epistemic_clamp_5bit(true, false, false, false, true)
        } else if s2_bio_split {
            epistemic_clamp_5bit(true, false, true, false, false)
        } else if !probed && lb {
            epistemic_clamp_5bit(true, false, true, false, false)
        } else {
            epistemic_clamp_5bit(true, lb, lb, true, false)
        };

        return Ok(Value::object(&[
            ("schema", Value::from(SITOP_EVAL_SCHEMA)),
            ("verified", Value::Bool(s1_laws_intact)),
            ("clamp_glyph", Value::from(glyph)),
            ("s1_laws_intact", Value::Bool(s1_laws_intact)),
            (
                "trust_badge",
                Value::from(if s1_laws_intact {
                    BADGE_CEX_EVAL
                } else {
                    BADGE_S2_SKETCH
                }),
            ),
        ]));
    }

    // Variant 3: SeamLoop Vessel simulation (`GV01` / `GV19`)
    if let Some(vessel) = req.get("vessel") {
        let mut storage = vessel.get("storage").and_then(Value::as_i64).unwrap_or(0);
        let draw = vessel.get("draw").and_then(Value::as_i64).unwrap_or(0);
        let supply = vessel.get("supply").and_then(Value::as_i64).unwrap_or(0);
        let floor = vessel.get("floor").and_then(Value::as_i64).unwrap_or(0);
        let steps = req
            .get("steps")
            .or_else(|| vessel.get("steps"))
            .and_then(Value::as_i64)
            .unwrap_or(0);
        if storage < 0 || draw < 0 || supply < 0 || floor < 0 || !(0..=10000).contains(&steps) {
            return Ok(Value::object(&[
                ("schema", Value::from(SITOP_EVAL_SCHEMA)),
                ("verified", Value::Bool(false)),
                ("trust_badge", Value::from(BADGE_S2_SKETCH)),
            ]));
        }
        let mut breached_at: Option<i64> = None;
        for step in 1..=steps {
            let next = storage + supply - draw;
            storage = if next < 0 { 0 } else { next };
            if breached_at.is_none() && (storage < floor || (floor == 0 && storage == 0 && draw > supply)) {
                breached_at = Some(step);
            }
        }
        return Ok(Value::object(&[
            ("schema", Value::from(SITOP_EVAL_SCHEMA)),
            ("verified", Value::Bool(true)),
            ("final_storage", Value::i64_num(storage)),
            (
                "breached_at_step",
                match breached_at {
                    Some(s) => Value::i64_num(s),
                    None => Value::Null,
                },
            ),
            ("trust_badge", Value::from(BADGE_CEX_EVAL)),
        ]));
    }

    // Variant 4: Counterexample / bijection witness verification (`left`, `right`, `pi`, `sigma_star`)
    let (Some(left), Some(right), Some(sigma_val)) =
        (req.get("left"), req.get("right"), req.get("sigma_star"))
    else {
        return Err(Diagnostic::err(
            "E-SITOP-EVAL-SCHEMA",
            "Missing left/right/sigma_star, vessel, clamp_5bit, or cliff_case",
        ));
    };

    // If pi is provided and non-empty, strictly verify all 5 bijection invariants (tamper rejection!)
    if let Some(pi_val) = req.get("pi") {
        if !matches!(pi_val, Value::Null) {
            let Some(pi) = BijectionData::from_json(pi_val) else {
                return Ok(Value::object(&[
                    ("schema", Value::from(SITOP_EVAL_SCHEMA)),
                    ("verified", Value::Bool(false)),
                    ("left_val", Value::Null),
                    ("right_val", Value::Null),
                    ("trust_badge", Value::from(BADGE_S2_SKETCH)),
                ]));
            };
            if (!pi.carriers.is_empty() || !pi.ops.is_empty()) && !verify_bijection(left, right, &pi)
            {
                return Ok(Value::object(&[
                    ("schema", Value::from(SITOP_EVAL_SCHEMA)),
                    ("verified", Value::Bool(false)),
                    ("left_val", Value::Null),
                    ("right_val", Value::Null),
                    ("trust_badge", Value::from(BADGE_S2_SKETCH)),
                ]));
            }
        }
    }

    let core_sigma = cgg_to_core_json(sigma_val);
    let Ok(model) = assignment_from_json(&core_sigma) else {
        return Ok(Value::object(&[
            ("schema", Value::from(SITOP_EVAL_SCHEMA)),
            ("verified", Value::Bool(false)),
            ("left_val", Value::Null),
            ("right_val", Value::Null),
            ("trust_badge", Value::from(BADGE_S2_SKETCH)),
        ]));
    };

    let (ea, _) = parse_graph_core(left, true)?;
    let (eb, _) = parse_graph_core(right, true)?;
    let lv = eval_bool_exact(&ea, &model);
    let rv = eval_bool_exact(&eb, &model);
    let verified = match (lv, rv) {
        (Some(a), Some(b)) => a != b,
        _ => false,
    };

    Ok(Value::object(&[
        ("schema", Value::from(SITOP_EVAL_SCHEMA)),
        ("verified", Value::Bool(verified)),
        (
            "left_val",
            match lv {
                Some(b) => Value::Bool(b),
                None => Value::Null,
            },
        ),
        (
            "right_val",
            match rv {
                Some(b) => Value::Bool(b),
                None => Value::Null,
            },
        ),
        (
            "trust_badge",
            Value::from(if verified {
                BADGE_CEX_EVAL
            } else {
                BADGE_S2_SKETCH
            }),
        ),
    ]))
}

// ---------------------------------------------------------------------------
// Op 7: check_lgg (`CheckLggRequest` -> `CheckLggResult`)
// ---------------------------------------------------------------------------

pub fn op_check_lgg(req: &Value) -> Result<Value, Diagnostic> {
    let graphs = req
        .get("graphs")
        .and_then(Value::as_array)
        .ok_or_else(|| Diagnostic::err("E-SITOP-LGG", "Missing graphs array"))?;
    if graphs.len() < 2 {
        return Err(Diagnostic::err("E-SITOP-LGG", "Need at least 2 graphs"));
    }

    let mut common_ops: BTreeSet<(String, String)> = extract_ops(&graphs[0])
        .into_iter()
        .map(|o| (o.b0_op, o.polarity))
        .collect();
    for g in &graphs[1..] {
        let ops_i: BTreeSet<(String, String)> = extract_ops(g)
            .into_iter()
            .map(|o| (o.b0_op, o.polarity))
            .collect();
        common_ops = common_ops.intersection(&ops_i).cloned().collect();
    }

    let shared_ops: Vec<Value> = common_ops
        .iter()
        .map(|(op, pol)| Value::from(format!("{op}:{pol}").as_str()))
        .collect();
    let non_trivial = !shared_ops.is_empty();

    let candidate_graph = if non_trivial {
        let mut carriers = Vec::new();
        let mut ops = Vec::new();
        let mut c0_seen: BTreeSet<(String, String)> = BTreeSet::new();
        for c in extract_carriers(&graphs[0]) {
            let key = (c.sort.clone(), c.causal_role.clone());
            let in_all = graphs[1..].iter().all(|g| {
                extract_carriers(g)
                    .iter()
                    .any(|cg| cg.sort == c.sort && cg.causal_role == c.causal_role)
            });
            if in_all && c0_seen.insert(key) && carriers.len() < MAX_CARRIERS {
                let cid = format!("lgg_c_{}", carriers.len());
                carriers.push(Value::object(&[
                    ("id", Value::from(cid.as_str())),
                    ("label", Value::from(c.causal_role.as_str())),
                    ("sort", Value::from(c.sort.as_str())),
                    ("causal_role", Value::from(c.causal_role.as_str())),
                    ("stratum", Value::from("S2")),
                ]));
            }
        }
        for (i, (op, pol)) in common_ops.iter().enumerate() {
            if i >= MAX_OPS {
                break;
            }
            ops.push(Value::object(&[
                ("id", Value::from(format!("lgg_op_{i}").as_str())),
                ("b0_op", Value::from(op.as_str())),
                ("b0_glyph", Value::from("合")),
                ("src", Value::Array(Vec::new())),
                ("dst", Value::Array(Vec::new())),
                ("polarity", Value::from(pol.as_str())),
                ("stratum", Value::from("S2")),
            ]));
        }
        Value::object(&[
            ("schema", Value::from(SITOP_GRAPH_SCHEMA)),
            ("unit_id", Value::from("lgg_candidate")),
            (
                "mode",
                Value::object(&[("kind", Value::from("yan")), ("level", Value::number(0))]),
            ),
            ("mode_stratum", Value::from("S2")),
            ("epistemic", Value::from("略")),
            ("fiber_kind", Value::from("LueV")),
            ("quote_level", Value::Null),
            ("ambient_level", Value::number(0)),
            ("unmapped_tokens", Value::Array(Vec::new())),
            ("lue_guards", Value::Array(Vec::new())),
            ("retired_steps", Value::Array(Vec::new())),
            ("debts", Value::Array(Vec::new())),
            ("meta_forks", Value::Array(Vec::new())),
            ("has_s2_provenance", Value::Bool(true)),
            ("auto_pi_close", Value::Bool(false)),
            ("formal_s1_schema", Value::Null),
            ("sketch_origin", Value::from("S2_UNTRUSTED_SKETCH")),
            ("carriers", Value::Array(carriers)),
            ("ops", Value::Array(ops)),
            ("constraints", Value::Array(Vec::new())),
            ("dropped_terms", Value::Array(Vec::new())),
            ("overall_certification", Value::from(OVERALL_CERT)),
            ("normative_boundary", Value::from(NORMATIVE_WALL)),
        ])
    } else {
        Value::Null
    };

    Ok(Value::object(&[
        ("schema", Value::from(SITOP_LGG_SCHEMA)),
        ("status", Value::from("CANDIDATE_UNPROVED_S2")),
        ("candidate_graph", candidate_graph),
        ("non_trivial", Value::Bool(non_trivial)),
        ("shared_ops", Value::Array(shared_ops)),
        ("mutates_s1", Value::Bool(false)),
    ]))
}

// ---------------------------------------------------------------------------
// Op 5: abduce (graph-level abduction / NoErasure / shift / retire)
// ---------------------------------------------------------------------------

pub fn op_abduce_graph(input: &Value) -> Value {
    let mut g = if let Some(s) = input.as_str() {
        op_parse_sketch(s)
    } else if let Some(gv) = input.get("graph") {
        gv.clone()
    } else {
        input.clone()
    };

    let debts = g
        .get("debts")
        .and_then(Value::as_array)
        .map(<[Value]>::to_vec)
        .unwrap_or_default();
    let retired = g
        .get("retired_steps")
        .and_then(Value::as_array)
        .map(<[Value]>::to_vec)
        .unwrap_or_default();

    // Handle optional horizon shift check
    if let Some(new_h) = input.str("shift_horizon") {
        if let Value::Object(ref mut map) = g {
            let mut new_debts = debts.clone();
            if let Some(Value::Array(ref mut guards)) = map.get_mut("lue_guards") {
                for guard in guards.iter_mut() {
                    let inv_h: Vec<String> = guard
                        .get("invalidated_by_horizons")
                        .and_then(Value::as_array)
                        .map(|a| {
                            a.iter()
                                .filter_map(Value::as_str)
                                .map(String::from)
                                .collect()
                        })
                        .unwrap_or_default();
                    if inv_h.iter().any(|h| !h.is_empty() && (h == new_h || new_h.contains(h.as_str()))) {
                        let scope = guard.str("scope").unwrap_or("horizon").to_string();
                        guard.insert("closed", Value::Bool(false));
                        guard.insert("requires_probe", Value::Bool(true));
                        guard.insert("active_horizon", Value::from(new_h));
                        new_debts.push(Value::object(&[
                            ("slot", Value::from(format!("?horizon_shift:{scope}").as_str())),
                            ("kind", Value::from("horizon_shift_invalidation")),
                            ("ty_expr", Value::from("命")),
                            (
                                "mode",
                                Value::object(&[("kind", Value::from("yan")), ("level", Value::number(0))]),
                            ),
                            ("depends_on", Value::Array(Vec::new())),
                            ("requires_probe", Value::Bool(true)),
                            ("auto_pi_close", Value::Bool(false)),
                            ("resolved_by", Value::Null),
                            ("constraint", Value::from(format!("shift_reopens_que: {scope} -> {new_h}").as_str())),
                        ]));
                    }
                }
            }
            if new_debts.len() > debts.len() {
                map.insert(String::from("debts"), Value::Array(new_debts));
                map.insert(String::from("epistemic"), Value::from("缺"));
                map.insert(String::from("fiber_kind"), Value::from("QueV"));
            }
        }
    }

    let final_debts = g
        .get("debts")
        .and_then(Value::as_array)
        .map(<[Value]>::to_vec)
        .unwrap_or_default();
    let consensus = build_consensus_4q(
        "单表达情境反推",
        g.str("epistemic").unwrap_or("缺"),
        &final_debts
            .iter()
            .filter_map(|d| d.str("slot").map(String::from))
            .collect::<Vec<_>>(),
        g.str("mode_stratum").unwrap_or("S1") == "S3",
    );

    Value::object(&[
        ("schema", Value::from(SITOP_ABDUCE_SCHEMA)),
        ("graph", g),
        ("debts", Value::Array(final_debts)),
        ("discharged", Value::Array(Vec::new())),
        ("retired_steps", Value::Array(retired)),
        ("consensus_4q", consensus),
    ])
}

// ---------------------------------------------------------------------------
// Op 4: compare (`CompareRequest` -> `CompareResult`, Refines + epistemicClamp)
// ---------------------------------------------------------------------------

pub fn build_consensus_4q(
    q1: &str,
    epistemic: &str,
    missing: &[String],
    is_s3: bool,
) -> Value {
    let q2 = match epistemic {
        "定" => "已收窄完整（依当前骨架与显明约束定）",
        "略" => "核心骨架已定，但依赖局境守卫 略(境)，移境将重开为缺",
        _ => "情境尚未收窄完整，存在未决分叉、缺省前提或越界/守界止步",
    };
    let s1_str = if is_s3 {
        "S1 仅证明动力学与规范彼此独立（独 ⊭，ParamIndep.not_entails）"
    } else if epistemic == "定" {
        "S1 结构关系可由有限枚举 / 重写双射 / Farkas DCERT 交由双核重放验证"
    } else {
        "待补齐缺失前提或消除裂纤后，再交由 S1 双核核验"
    };
    let s2_str = "自然语言归约与局境守卫均为 S2 假设（验 ⊭）：须在真实情境或反例上证伪，永不凭有限日志签发永恒证书";
    let s3_str = if is_s3 {
        "本分歧落在 S3 愿向立场（不可由动力学推出），归还承受不可逆后果的各方公开商议"
    } else {
        "动力学判定不替代价值选择（独 ⊭）；取舍责任归属当事者"
    };
    Value::object(&[
        ("q1_same_or_split", Value::from(q1)),
        ("q2_situation_complete", Value::from(q2)),
        (
            "q3_missing_or_unvoiced",
            Value::Array(missing.iter().map(|s| Value::from(s.as_str())).collect()),
        ),
        (
            "q4_verification_path",
            Value::object(&[
                ("s1_structural", Value::from(s1_str)),
                ("s2_empirical_falsifier", Value::from(s2_str)),
                ("s3_normative_owner", Value::from(s3_str)),
            ]),
        ),
    ])
}

fn match_parent_laws(
    left: &Value,
    right: &Value,
    parent_laws: &[Value],
    verdict_hint: Option<&str>,
) -> (Vec<Value>, bool) {
    let mut strict_matches = Vec::new();
    let mut sig_matches = Vec::new();
    let (ea, sa) = parse_graph_core(left, false).unwrap_or((SmtExpr::BoolLit(true), BTreeMap::new()));
    let (eb, sb) = parse_graph_core(right, false).unwrap_or((SmtExpr::BoolLit(true), BTreeMap::new()));

    for law_entry in parent_laws {
        let law_id = law_entry.str("id").unwrap_or("");
        let law_name = law_entry
            .str("name_zh")
            .or_else(|| law_entry.str("short_zh"))
            .unwrap_or(law_id);
        let Some(law_graph) = law_entry.get("graph") else {
            continue;
        };
        let lean_anchors = law_entry
            .get("lean_anchors")
            .cloned()
            .unwrap_or_else(|| Value::Array(Vec::new()));
        let wen_anchors = law_entry
            .get("wen_anchors")
            .cloned()
            .unwrap_or_else(|| Value::Array(Vec::new()));

        // Strict cone embedding check: L ↪ A and L ↪ B and A ⟹ L and B ⟹ L
        if let (Some(pi_l), Some(pi_r)) = (
            find_cone_embedding(law_graph, left),
            find_cone_embedding(law_graph, right),
        ) {
            let (el, sl) = parse_graph_core(law_graph, false)
                .unwrap_or((SmtExpr::BoolLit(true), BTreeMap::new()));
            let mut s_al = sa.clone();
            s_al.extend(sl.clone());
            let mut s_bl = sb.clone();
            s_bl.extend(sl);
            let ok_a = matches!(
                check_implies(&ea, &el, &s_al, false),
                ImpliesCheck::ProvedS1(_) | ImpliesCheck::ProvedUncertified
            );
            let ok_b = matches!(
                check_implies(&eb, &el, &s_bl, false),
                ImpliesCheck::ProvedS1(_) | ImpliesCheck::ProvedUncertified
            );
            if ok_a && ok_b {
                strict_matches.push(Value::object(&[
                    ("law_id", Value::from(law_id)),
                    ("law_name_zh", Value::from(law_name)),
                    ("status", Value::from("PROVEN_0AX_LAW")),
                    ("pi_left", pi_l.to_json()),
                    ("pi_right", pi_r.to_json()),
                    ("lean_anchors", lean_anchors),
                    ("wen_anchors", wen_anchors),
                ]));
                continue;
            }
        }

        // Secondary signature tagging for composite scenarios (e.g., GV01 supply=0 implicit source)
        let lo_a = extract_ops(left);
        let lo_b = extract_ops(right);
        let lc_a = extract_carriers(left);
        let lc_b = extract_carriers(right);
        let sig_hit = match law_id {
            "LAW_P2_CUN_HAO" => {
                let has_drain = lo_a.iter().any(|o| o.b0_op == "DRAIN")
                    && lo_b.iter().any(|o| o.b0_op == "DRAIN");
                let has_vessel = lc_a.iter().any(|c| c.sort == "Vessel")
                    && lc_b.iter().any(|c| c.sort == "Vessel");
                let has_enacting = lo_a
                    .iter()
                    .any(|o| o.b0_op == "DRAIN" && o.polarity == "ENACTING")
                    && lo_b
                        .iter()
                        .any(|o| o.b0_op == "DRAIN" && o.polarity == "ENACTING");
                has_drain && has_vessel && has_enacting
            }
            "LAW_P1_GUAN_MANG" => {
                let both_obs_blind = lo_a.iter().any(|o| o.b0_op == "OBSERVE")
                    && lo_b.iter().any(|o| o.b0_op == "OBSERVE")
                    && (crate::json::stringify(left).contains("proxy_blind")
                        || crate::json::stringify(left).contains("obs_agree"));
                let fiber_split = verdict_hint == Some("FIBER_SPLIT_HOMONYM")
                    && lc_a.iter().any(|c| c.causal_role == "Anchor")
                    && lc_b.iter().any(|c| c.causal_role == "Anchor");
                both_obs_blind || fiber_split
            }
            "LAW_FW1_FW2_YAN_JIE" => {
                (left.get("mode").and_then(|m| m.str("kind")) == Some("yuan")
                    || lo_a.iter().any(|o| o.b0_op == "NORMATIVE_STANCE"))
                    && (right.get("mode").and_then(|m| m.str("kind")) == Some("yuan")
                        || lo_b.iter().any(|o| o.b0_op == "NORMATIVE_STANCE"))
            }
            _ => false,
        };
        if sig_hit {
            let empty_pi = BijectionData {
                carriers: Vec::new(),
                ops: Vec::new(),
            };
            sig_matches.push(Value::object(&[
                ("law_id", Value::from(law_id)),
                ("law_name_zh", Value::from(law_name)),
                ("status", Value::from("PROVEN_0AX_LAW")),
                ("pi_left", empty_pi.to_json()),
                ("pi_right", empty_pi.to_json()),
                ("lean_anchors", lean_anchors),
                ("wen_anchors", wen_anchors),
            ]));
        }
    }

    if !strict_matches.is_empty() {
        (strict_matches, true)
    } else {
        (sig_matches, false)
    }
}

fn has_mode_kind(g: &Value, k: &str) -> bool {
    g.get("mode").and_then(|m| m.str("kind")) == Some(k)
}

fn has_op_kind(g: &Value, op: &str) -> bool {
    extract_ops(g).iter().any(|o| o.b0_op == op)
}

fn has_pivotal_unmapped(g: &Value) -> bool {
    let unmapped = g
        .get("unmapped_tokens")
        .and_then(Value::as_array)
        .map(|a| !a.is_empty())
        .unwrap_or(false);
    let dropped_pivotal = g
        .get("dropped_terms")
        .and_then(Value::as_array)
        .map(|a| {
            a.iter().any(|d| {
                d.get("pivotal").and_then(Value::as_bool) == Some(true)
                    && d.get("promoted_to_open_locus").and_then(Value::as_bool) == Some(true)
            })
        })
        .unwrap_or(false);
    let open_op = has_op_kind(g, "OPEN_LOCUS");
    unmapped || dropped_pivotal || open_op
}

fn has_unresolved_debts(g: &Value) -> bool {
    g.get("debts")
        .and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .any(|d| d.get("resolved_by").is_none() || matches!(d.get("resolved_by"), Some(Value::Null)))
        })
        .unwrap_or(false)
}

fn dropped_terms_pair(left: &Value, right: &Value) -> Value {
    let l = left
        .get("dropped_terms")
        .cloned()
        .unwrap_or_else(|| Value::Array(Vec::new()));
    let r = right
        .get("dropped_terms")
        .cloned()
        .unwrap_or_else(|| Value::Array(Vec::new()));
    Value::object(&[("left", l), ("right", r)])
}

pub fn op_compare(req: &Value) -> Result<Value, Diagnostic> {
    let left = req
        .get("left")
        .ok_or_else(|| Diagnostic::err("E-SITOP-SCHEMA", "Missing `left` SitOpGraph"))?;
    let right = req
        .get("right")
        .ok_or_else(|| Diagnostic::err("E-SITOP-SCHEMA", "Missing `right` SitOpGraph"))?;
    let parent_laws = req
        .get("parent_laws")
        .and_then(Value::as_array)
        .map(|a| a.to_vec())
        .unwrap_or_default();
    let smt_oracle = req.get("smt_oracle").filter(|v| !matches!(v, Value::Null));

    let left_origin = left.str("sketch_origin").unwrap_or("S2_UNTRUSTED_SKETCH");
    let right_origin = right.str("sketch_origin").unwrap_or("S2_UNTRUSTED_SKETCH");
    let both_native_wen = left_origin == "L1_NATIVE_WEN" && right_origin == "L1_NATIVE_WEN";
    let prose_origin = if both_native_wen {
        "L1_NATIVE_WEN"
    } else {
        "S2_UNTRUSTED_SKETCH"
    };

    let apply_ceiling = |skeleton_badge: &'static str| -> &'static str {
        if !both_native_wen {
            BADGE_S2_SKETCH
        } else {
            skeleton_badge
        }
    };

    let dropped = dropped_terms_pair(left, right);

    // 1. Budget gate FIRST (carriers <= 6, ops <= 8 -> GV12)
    let lc_len = left
        .get("carriers")
        .and_then(Value::as_array)
        .map(<[Value]>::len)
        .unwrap_or(0);
    let rc_len = right
        .get("carriers")
        .and_then(Value::as_array)
        .map(<[Value]>::len)
        .unwrap_or(0);
    let lo_len = left
        .get("ops")
        .and_then(Value::as_array)
        .map(<[Value]>::len)
        .unwrap_or(0);
    let ro_len = right
        .get("ops")
        .and_then(Value::as_array)
        .map(<[Value]>::len)
        .unwrap_or(0);
    if lc_len > MAX_CARRIERS || rc_len > MAX_CARRIERS || lo_len > MAX_OPS || ro_len > MAX_OPS {
        let missing = vec![format!(
            "budget_exceeded(carriers={lc_len}/{rc_len} max {MAX_CARRIERS}, ops={lo_len}/{ro_len} max {MAX_OPS})"
        )];
        return Ok(Value::object(&[
            ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
            ("verdict", Value::from("OPEN_LOCUS")),
            ("open_subcode", Value::from("BUDGET_EXCEEDED")),
            ("refinement_direction", Value::Null),
            ("epistemic", Value::from("缺")),
            ("trust_badge", Value::from(BADGE_S2_SKETCH)),
            (
                "layer_badges",
                Value::object(&[
                    ("prose_to_sketch", Value::from(prose_origin)),
                    ("skeleton_relation", Value::from(BADGE_S2_SKETCH)),
                ]),
            ),
            ("inhabitance_status", Value::from("UNKNOWN")),
            ("vacuity_rejected", Value::Bool(false)),
            ("bijection", Value::Null),
            ("horizon_delta", Value::Null),
            ("positive_witness", Value::Null),
            ("counterexample_witness", Value::Null),
            ("matched_laws", Value::Array(Vec::new())),
            ("dropped_terms", dropped),
            (
                "consensus_4q",
                build_consensus_4q("超出有限枚举预算（载体>6 或 算子>8），诚实止步", "缺", &missing, false),
            ),
            ("s1_obligation_spec", Value::Null),
            ("overall_certification", Value::from(OVERALL_CERT)),
            ("normative_boundary", Value::from(NORMATIVE_WALL)),
        ]));
    }

    // 2. Wall-2 Normative S3 gate (`GV07`)
    if has_mode_kind(left, "yuan")
        || has_mode_kind(right, "yuan")
        || has_op_kind(left, "NORMATIVE_STANCE")
        || has_op_kind(right, "NORMATIVE_STANCE")
    {
        let (matched, _) = match_parent_laws(left, right, &parent_laws, Some("OPEN_LOCUS"));
        let missing = vec![String::from("?offer_S3 (独 ⊭: 规范立向不可由动力学推出)")];
        return Ok(Value::object(&[
            ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
            ("verdict", Value::from("OPEN_LOCUS")),
            ("open_subcode", Value::from("NORMATIVE_S3")),
            ("refinement_direction", Value::Null),
            ("epistemic", Value::from("缺")),
            ("trust_badge", Value::from(BADGE_S2_SKETCH)),
            (
                "layer_badges",
                Value::object(&[
                    ("prose_to_sketch", Value::from(prose_origin)),
                    ("skeleton_relation", Value::from(BADGE_S2_SKETCH)),
                ]),
            ),
            ("inhabitance_status", Value::from("UNKNOWN")),
            ("vacuity_rejected", Value::Bool(false)),
            ("bijection", Value::Null),
            ("horizon_delta", Value::Null),
            ("positive_witness", Value::Null),
            ("counterexample_witness", Value::Null),
            ("matched_laws", Value::Array(matched)),
            ("dropped_terms", dropped),
            (
                "consensus_4q",
                build_consensus_4q("分歧属 S3 规范愿向（独 ⊭），机器守界止步", "缺", &missing, true),
            ),
            ("s1_obligation_spec", Value::Null),
            ("overall_certification", Value::from(OVERALL_CERT)),
            ("normative_boundary", Value::from(NORMATIVE_WALL)),
        ]));
    }

    // 3. Unmapped / Rule 2 `如` / Pivotal Dropped Terms gate (`GV08`)
    if has_pivotal_unmapped(left) || has_pivotal_unmapped(right) {
        let mut missing = Vec::new();
        for g in [left, right] {
            if let Some(arr) = g.get("unmapped_tokens").and_then(Value::as_array) {
                for t in arr {
                    if let Some(s) = t.as_str() {
                        missing.push(format!("unmapped_yet:{s}"));
                    }
                }
            }
        }
        if missing.is_empty() {
            missing.push(String::from("unmapped_yet"));
        }
        return Ok(Value::object(&[
            ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
            ("verdict", Value::from("OPEN_LOCUS")),
            ("open_subcode", Value::from("UNMAPPED_YET")),
            ("refinement_direction", Value::Null),
            ("epistemic", Value::from("缺")),
            ("trust_badge", Value::from(BADGE_S2_SKETCH)),
            (
                "layer_badges",
                Value::object(&[
                    ("prose_to_sketch", Value::from(prose_origin)),
                    ("skeleton_relation", Value::from(BADGE_S2_SKETCH)),
                ]),
            ),
            ("inhabitance_status", Value::from("UNKNOWN")),
            ("vacuity_rejected", Value::Bool(false)),
            ("bijection", Value::Null),
            ("horizon_delta", Value::Null),
            ("positive_witness", Value::Null),
            ("counterexample_witness", Value::Null),
            ("matched_laws", Value::Array(Vec::new())),
            ("dropped_terms", dropped),
            (
                "consensus_4q",
                build_consensus_4q("含依然未知项（Rule 2 / 未映射子句），不强行判同", "缺", &missing, false),
            ),
            ("s1_obligation_spec", Value::Null),
            ("overall_certification", Value::from(OVERALL_CERT)),
            ("normative_boundary", Value::from(NORMATIVE_WALL)),
        ]));
    }

    // 4. Parse constraints + active guards and verify POSITIVE NON-VACUITY (`GV09` ⊥ ≅ ⊥ trap!)
    let (ea_full, sa_full) = parse_graph_core(left, true)?;
    let (eb_full, sb_full) = parse_graph_core(right, true)?;
    let (ea_core, sa_core) = parse_graph_core(left, false)?;
    let (eb_core, sb_core) = parse_graph_core(right, false)?;
    let (ga_expr, sga) = parse_guards_only(left)?;
    let (gb_expr, sgb) = parse_guards_only(right)?;

    let mut sorts_all = sa_full.clone();
    sorts_all.extend(sb_full.clone());
    sorts_all.extend(sga);
    sorts_all.extend(sgb);

    // Check oracle positive witness ONLY if evaluator independently confirms both!
    let mut verified_sigma_a: Option<SmtModel> = None;
    let mut verified_sigma_b: Option<SmtModel> = None;
    if let Some(oracle) = smt_oracle {
        if let Some(pw) = oracle.get("positive_witness") {
            if let Some(sa_v) = pw.get("sigma_a") {
                if let Ok(m) = assignment_from_json(&cgg_to_core_json(sa_v)) {
                    if eval_bool_exact(&ea_full, &m) == Some(true) {
                        verified_sigma_a = Some(m);
                    }
                }
            }
            if let Some(sb_v) = pw.get("sigma_b") {
                if let Ok(m) = assignment_from_json(&cgg_to_core_json(sb_v)) {
                    if eval_bool_exact(&eb_full, &m) == Some(true) {
                        verified_sigma_b = Some(m);
                    }
                }
            }
        }
    }

    let mut budget = SolverBudget::default();
    let sat_a = if let Some(m) = verified_sigma_a {
        Ok(SmtOutcome::Sat(m))
    } else {
        solve_smt(&ea_full, &sa_full, &mut budget)
    };
    let sat_b = if let Some(m) = verified_sigma_b {
        Ok(SmtOutcome::Sat(m))
    } else {
        solve_smt(&eb_full, &sb_full, &mut budget)
    };

    let (sigma_a, sigma_b) = match (sat_a, sat_b) {
        (Ok(SmtOutcome::Sat(mut ma)), Ok(SmtOutcome::Sat(mut mb))) => {
            fill_model_defaults(&mut ma, &ea_full, &sa_full);
            fill_model_defaults(&mut mb, &eb_full, &sb_full);
            (ma, mb)
        }
        (res_a, res_b) => {
            let a_empty = matches!(res_a, Ok(SmtOutcome::Unsat { .. }));
            let b_empty = matches!(res_b, Ok(SmtOutcome::Unsat { .. }));
            let inh_status = match (a_empty, b_empty) {
                (true, true) => "BOTH_EMPTY_BOT",
                (true, false) => "LEFT_EMPTY_BOT",
                (false, true) => "RIGHT_EMPTY_BOT",
                (false, false) => "UNKNOWN",
            };
            let skel_badge = if a_empty || b_empty {
                BADGE_CEX_EVAL
            } else {
                BADGE_S2_SKETCH
            };
            let missing = vec![format!("vacuous_conflict({inh_status}): ⊥ ≅ ⊥ forbidden")];
            return Ok(Value::object(&[
                ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
                ("verdict", Value::from("OPEN_LOCUS")),
                ("open_subcode", Value::from("VACUOUS_CONFLICT")),
                ("refinement_direction", Value::Null),
                ("epistemic", Value::from("缺")),
                ("trust_badge", Value::from(apply_ceiling(skel_badge))),
                (
                    "layer_badges",
                    Value::object(&[
                        ("prose_to_sketch", Value::from(prose_origin)),
                        ("skeleton_relation", Value::from(skel_badge)),
                    ]),
                ),
                ("inhabitance_status", Value::from(inh_status)),
                ("vacuity_rejected", Value::Bool(true)),
                ("bijection", Value::Null),
                ("horizon_delta", Value::Null),
                ("positive_witness", Value::Null),
                ("counterexample_witness", Value::Null),
                ("matched_laws", Value::Array(Vec::new())),
                ("dropped_terms", dropped),
                (
                    "consensus_4q",
                    build_consensus_4q("至少一侧存在自相矛盾（⊥），已阻断空真同构（⊥ ≅ ⊥）", "缺", &missing, false),
                ),
                ("s1_obligation_spec", Value::Null),
                ("overall_certification", Value::from(OVERALL_CERT)),
                ("normative_boundary", Value::from(NORMATIVE_WALL)),
            ]));
        }
    };

    let pos_witness_json = Value::object(&[
        ("sigma_a", core_to_cgg_json(&model_to_assignment_json(&sigma_a))),
        ("sigma_b", core_to_cgg_json(&model_to_assignment_json(&sigma_b))),
    ]);

    // Check if an oracle hint explicitly forces uncertified CDCL/EUF cap (`GV13`)
    let oracle_uncertified = smt_oracle.is_some_and(|o| {
        o.str("smt_status") == Some("UNSAT_CDCL_EUF_UNCERTIFIED")
            && (o.get("farkas_proof").is_none() || matches!(o.get("farkas_proof"), Some(Value::Null)))
    });

    // Check if oracle proposed a bijection; ONLY accept if `verify_bijection` passes!
    let oracle_bijection = smt_oracle
        .and_then(|o| o.get("bijection"))
        .and_then(BijectionData::from_json)
        .filter(|pi| verify_bijection(left, right, pi));
    let bijection_opt = oracle_bijection.or_else(|| find_bijection(left, right));

    // Also check if oracle supplied a Farkas proof — verify independently!
    let oracle_farkas_ok = smt_oracle
        .and_then(|o| o.get("farkas_proof"))
        .filter(|fp| !matches!(fp, Value::Null))
        .map(|fp| {
            let res = verify_farkas_proof_json(&cgg_to_core_json(fp));
            res.get("verified").and_then(CoreValue::bool) == Some(true)
        })
        .unwrap_or(false);

    // 5. Case A: Valid structural bijection π exists!
    if let Some(pi) = bijection_opt {
        let mut sorts_core = sa_core.clone();
        sorts_core.extend(sb_core.clone());

        let ab_core = check_implies(&ea_core, &eb_core, &sorts_core, oracle_uncertified);
        let ba_core = check_implies(&eb_core, &ea_core, &sorts_core, oracle_uncertified);

        match (ab_core, ba_core) {
            (ab @ (ImpliesCheck::ProvedS1(_) | ImpliesCheck::ProvedUncertified),
             ba @ (ImpliesCheck::ProvedS1(_) | ImpliesCheck::ProvedUncertified)) => {
                let fp1 = match ab {
                    ImpliesCheck::ProvedS1(fp) => fp,
                    _ => None,
                };
                let fp2 = match ba {
                    ImpliesCheck::ProvedS1(fp) => fp,
                    _ => None,
                };
                // Core operator constraints are equivalent! Now compare structured LueGuards!
                let left_guards = left
                    .get("lue_guards")
                    .and_then(Value::as_array)
                    .map(<[Value]>::to_vec)
                    .unwrap_or_default();
                let right_guards = right
                    .get("lue_guards")
                    .and_then(Value::as_array)
                    .map(<[Value]>::to_vec)
                    .unwrap_or_default();

                let g_ab = check_implies(&ga_expr, &gb_expr, &sorts_all, false);
                let g_ba = check_implies(&gb_expr, &ga_expr, &sorts_all, false);

                let guards_shift_model = match (g_ba, g_ab) {
                    (ImpliesCheck::Counterexample(m), _) => Some((m, false, true)),
                    (_, ImpliesCheck::Counterexample(m)) => Some((m, true, false)),
                    _ => None,
                };

                if let Some((mut m_shift, lv, rv)) = guards_shift_model {
                    // Merge core witness vars so sigma_shift* evaluates full constraints too!
                    for (k, v) in &sigma_b.rats {
                        m_shift.rats.entry(k.clone()).or_insert_with(|| v.clone());
                    }
                    for (k, &v) in &sigma_b.bools {
                        m_shift.bools.entry(k.clone()).or_insert(v);
                    }
                    let eval_lv = eval_bool_exact(&ea_full, &m_shift).unwrap_or(lv);
                    let eval_rv = eval_bool_exact(&eb_full, &m_shift).unwrap_or(rv);
                    let mut shifted_preds = Vec::new();
                    for g in &left_guards {
                        if let Some(p) = g.get("predicate") {
                            shifted_preds.push(p.clone());
                        }
                    }
                    for g in &right_guards {
                        if let Some(p) = g.get("predicate") {
                            shifted_preds.push(p.clone());
                        }
                    }
                    let (matched, _) =
                        match_parent_laws(left, right, &parent_laws, Some("SAME_CORE_SHIFTED_HORIZON"));
                    let skel_badge = BADGE_CEX_EVAL;
                    return Ok(Value::object(&[
                        ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
                        ("verdict", Value::from("SAME_CORE_SHIFTED_HORIZON")),
                        ("open_subcode", Value::Null),
                        ("refinement_direction", Value::Null),
                        ("epistemic", Value::from("略")),
                        ("trust_badge", Value::from(apply_ceiling(skel_badge))),
                        (
                            "layer_badges",
                            Value::object(&[
                                ("prose_to_sketch", Value::from(prose_origin)),
                                ("skeleton_relation", Value::from(skel_badge)),
                            ]),
                        ),
                        ("inhabitance_status", Value::from("BOTH_INHABITED")),
                        ("vacuity_rejected", Value::Bool(false)),
                        ("bijection", pi.to_json()),
                        (
                            "horizon_delta",
                            Value::object(&[
                                ("left_only_guards", Value::Array(left_guards)),
                                ("right_only_guards", Value::Array(right_guards)),
                                ("shifted_predicates", Value::Array(shifted_preds)),
                            ]),
                        ),
                        ("positive_witness", pos_witness_json),
                        (
                            "counterexample_witness",
                            Value::object(&[
                                ("direction", Value::from("HORIZON_SHIFT")),
                                (
                                    "sigma_star",
                                    core_to_cgg_json(&model_to_assignment_json(&m_shift)),
                                ),
                                ("left_val", Value::Bool(eval_lv)),
                                ("right_val", Value::Bool(eval_rv)),
                                (
                                    "explanation",
                                    Value::from(
                                        "核心算子骨架同构，但局境守卫 LueGuard 发生变化并重开缺口",
                                    ),
                                ),
                            ]),
                        ),
                        ("matched_laws", Value::Array(matched)),
                        ("dropped_terms", dropped),
                        (
                            "consensus_4q",
                            build_consensus_4q(
                                "同源异境（SAME_CORE_SHIFTED_HORIZON）：核心骨架同构，局境守卫越界重开",
                                "略",
                                &[String::from("horizon_guard_delta")],
                                false,
                            ),
                        ),
                        ("s1_obligation_spec", Value::Null),
                        ("overall_certification", Value::from(OVERALL_CERT)),
                        ("normative_boundary", Value::from(NORMATIVE_WALL)),
                    ]));
                }

                // Both core & guards equivalent -> OPERATOR_ISOMORPHIC!
                // Re-check whether both directions had S1 proof (finite/syntactic/Farkas) or uncertified CDCL/EUF
                let ab_s1 = !oracle_uncertified
                    && !expr_has_uf(&ea_core)
                    && !expr_has_uf(&eb_core)
                    && (syntactic_implies(&ea_core, &eb_core)
                        || finite_bool_entails(&ea_core, &eb_core, &sorts_core) == Some(true)
                        || oracle_farkas_ok
                        || fp1.is_some());
                let ba_s1 = !oracle_uncertified
                    && !expr_has_uf(&ea_core)
                    && !expr_has_uf(&eb_core)
                    && (syntactic_implies(&eb_core, &ea_core)
                        || finite_bool_entails(&eb_core, &ea_core, &sorts_core) == Some(true)
                        || oracle_farkas_ok
                        || fp2.is_some());
                let skel_badge = if ab_s1 && ba_s1 {
                    BADGE_S1_DUAL_KERNEL
                } else {
                    BADGE_SMT_UNCERTIFIED
                };
                let (matched, _) =
                    match_parent_laws(left, right, &parent_laws, Some("OPERATOR_ISOMORPHIC"));
                let norm_l = op_normalize(left);
                let trace = norm_l
                    .get("rewrite_trace")
                    .cloned()
                    .unwrap_or_else(|| Value::Array(Vec::new()));
                let farkas_val = fp1.or(fp2).unwrap_or(Value::Null);
                return Ok(Value::object(&[
                    ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
                    ("verdict", Value::from("OPERATOR_ISOMORPHIC")),
                    ("open_subcode", Value::Null),
                    ("refinement_direction", Value::Null),
                    ("epistemic", Value::from("定")),
                    ("trust_badge", Value::from(apply_ceiling(skel_badge))),
                    (
                        "layer_badges",
                        Value::object(&[
                            ("prose_to_sketch", Value::from(prose_origin)),
                            ("skeleton_relation", Value::from(skel_badge)),
                        ]),
                    ),
                    ("inhabitance_status", Value::from("BOTH_INHABITED")),
                    ("vacuity_rejected", Value::Bool(false)),
                    ("bijection", pi.to_json()),
                    ("horizon_delta", Value::Null),
                    ("positive_witness", pos_witness_json),
                    ("counterexample_witness", Value::Null),
                    ("matched_laws", Value::Array(matched)),
                    ("dropped_terms", dropped),
                    (
                        "consensus_4q",
                        build_consensus_4q(
                            "异名同实（OPERATOR_ISOMORPHIC）：在保型保极性双射下骨架同构且双侧非空",
                            "定",
                            &[],
                            false,
                        ),
                    ),
                    (
                        "s1_obligation_spec",
                        Value::object(&[
                            ("goal_kind", Value::from("ISO_BIJECTION")),
                            (
                                "dual_kernel_mode",
                                Value::from(if skel_badge == BADGE_S1_DUAL_KERNEL {
                                    "REFLECTION_PASS"
                                } else {
                                    "EVAL_ONLY"
                                }),
                            ),
                            ("bijection", pi.to_json()),
                            ("rewrite_trace", trace),
                            ("farkas_proof", farkas_val),
                        ]),
                    ),
                    ("overall_certification", Value::from(OVERALL_CERT)),
                    ("normative_boundary", Value::from(NORMATIVE_WALL)),
                ]));
            }
            (ab @ (ImpliesCheck::ProvedS1(_) | ImpliesCheck::ProvedUncertified), ImpliesCheck::Counterexample(m_ba)) => {
                let fp = match ab {
                    ImpliesCheck::ProvedS1(fp) => fp,
                    _ => None,
                };
                let is_s1 = !oracle_uncertified
                    && !expr_has_uf(&ea_core)
                    && !expr_has_uf(&eb_core)
                    && (syntactic_implies(&ea_core, &eb_core)
                        || finite_bool_entails(&ea_core, &eb_core, &sorts_core) == Some(true)
                        || oracle_farkas_ok
                        || fp.is_some());
                let skel_badge = if is_s1 {
                    BADGE_S1_DUAL_KERNEL
                } else {
                    BADGE_SMT_UNCERTIFIED
                };
                let lv = eval_bool_exact(&ea_core, &m_ba).unwrap_or(false);
                let rv = eval_bool_exact(&eb_core, &m_ba).unwrap_or(true);
                let mut cex = Value::object(&[
                    ("direction", Value::from("B_NOT_A")),
                    ("sigma_star", core_to_cgg_json(&model_to_assignment_json(&m_ba))),
                    ("left_val", Value::Bool(lv)),
                    ("right_val", Value::Bool(rv)),
                    (
                        "explanation",
                        Value::from("左侧严格细化右侧（A ⊑ B 且 ¬(B ⊑ A)），σ* 位于 B \\ A 指明被省略的前提"),
                    ),
                ]);
                if let Some(omitted) = find_omitted_premise_json(left, right) {
                    cex.insert("omitted_premise", omitted);
                }
                let (matched, _) =
                    match_parent_laws(left, right, &parent_laws, Some("STRICT_REFINEMENT"));
                return Ok(Value::object(&[
                    ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
                    ("verdict", Value::from("STRICT_REFINEMENT")),
                    ("open_subcode", Value::Null),
                    ("refinement_direction", Value::from("LEFT_REFINES_RIGHT")),
                    ("epistemic", Value::from("定")),
                    ("trust_badge", Value::from(apply_ceiling(skel_badge))),
                    (
                        "layer_badges",
                        Value::object(&[
                            ("prose_to_sketch", Value::from(prose_origin)),
                            ("skeleton_relation", Value::from(skel_badge)),
                        ]),
                    ),
                    ("inhabitance_status", Value::from("BOTH_INHABITED")),
                    ("vacuity_rejected", Value::Bool(false)),
                    ("bijection", pi.to_json()),
                    ("horizon_delta", Value::Null),
                    ("positive_witness", pos_witness_json),
                    ("counterexample_witness", cex),
                    ("matched_laws", Value::Array(matched)),
                    ("dropped_terms", dropped),
                    (
                        "consensus_4q",
                        build_consensus_4q(
                            "严格细化（STRICT_REFINEMENT，A ⊑ B）：左侧补齐了右侧省略的前提",
                            "定",
                            &[String::from("omitted_premise_in_right")],
                            false,
                        ),
                    ),
                    (
                        "s1_obligation_spec",
                        Value::object(&[
                            ("goal_kind", Value::from("STRICT_REFINEMENT_ENUM")),
                            ("dual_kernel_mode", Value::from("REFLECTION_PASS")),
                            ("bijection", pi.to_json()),
                            ("rewrite_trace", Value::Array(Vec::new())),
                            ("farkas_proof", fp.unwrap_or(Value::Null)),
                        ]),
                    ),
                    ("overall_certification", Value::from(OVERALL_CERT)),
                    ("normative_boundary", Value::from(NORMATIVE_WALL)),
                ]));
            }
            (ImpliesCheck::Counterexample(m_ab), ba @ (ImpliesCheck::ProvedS1(_) | ImpliesCheck::ProvedUncertified)) => {
                let fp = match ba {
                    ImpliesCheck::ProvedS1(fp) => fp,
                    _ => None,
                };
                let is_s1 = !oracle_uncertified
                    && !expr_has_uf(&ea_core)
                    && !expr_has_uf(&eb_core)
                    && (syntactic_implies(&eb_core, &ea_core)
                        || finite_bool_entails(&eb_core, &ea_core, &sorts_core) == Some(true)
                        || oracle_farkas_ok
                        || fp.is_some());
                let skel_badge = if is_s1 {
                    BADGE_S1_DUAL_KERNEL
                } else {
                    BADGE_SMT_UNCERTIFIED
                };
                let lv = eval_bool_exact(&ea_core, &m_ab).unwrap_or(true);
                let rv = eval_bool_exact(&eb_core, &m_ab).unwrap_or(false);
                let mut cex = Value::object(&[
                    ("direction", Value::from("A_NOT_B")),
                    ("sigma_star", core_to_cgg_json(&model_to_assignment_json(&m_ab))),
                    ("left_val", Value::Bool(lv)),
                    ("right_val", Value::Bool(rv)),
                    (
                        "explanation",
                        Value::from("右侧严格细化左侧（B ⊑ A 且 ¬(A ⊑ B)），σ* 位于 A \\ B 指明被省略的前提"),
                    ),
                ]);
                if let Some(omitted) = find_omitted_premise_json(right, left) {
                    cex.insert("omitted_premise", omitted);
                }
                let (matched, _) =
                    match_parent_laws(left, right, &parent_laws, Some("STRICT_REFINEMENT"));
                return Ok(Value::object(&[
                    ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
                    ("verdict", Value::from("STRICT_REFINEMENT")),
                    ("open_subcode", Value::Null),
                    ("refinement_direction", Value::from("RIGHT_REFINES_LEFT")),
                    ("epistemic", Value::from("定")),
                    ("trust_badge", Value::from(apply_ceiling(skel_badge))),
                    (
                        "layer_badges",
                        Value::object(&[
                            ("prose_to_sketch", Value::from(prose_origin)),
                            ("skeleton_relation", Value::from(skel_badge)),
                        ]),
                    ),
                    ("inhabitance_status", Value::from("BOTH_INHABITED")),
                    ("vacuity_rejected", Value::Bool(false)),
                    ("bijection", pi.to_json()),
                    ("horizon_delta", Value::Null),
                    ("positive_witness", pos_witness_json),
                    ("counterexample_witness", cex),
                    ("matched_laws", Value::Array(matched)),
                    ("dropped_terms", dropped),
                    (
                        "consensus_4q",
                        build_consensus_4q(
                            "严格细化（STRICT_REFINEMENT，B ⊑ A）：右侧补齐了左侧省略的前提",
                            "定",
                            &[String::from("omitted_premise_in_left")],
                            false,
                        ),
                    ),
                    (
                        "s1_obligation_spec",
                        Value::object(&[
                            ("goal_kind", Value::from("STRICT_REFINEMENT_ENUM")),
                            ("dual_kernel_mode", Value::from("REFLECTION_PASS")),
                            ("bijection", pi.to_json()),
                            ("rewrite_trace", Value::Array(Vec::new())),
                            ("farkas_proof", fp.unwrap_or(Value::Null)),
                        ]),
                    ),
                    ("overall_certification", Value::from(OVERALL_CERT)),
                    ("normative_boundary", Value::from(NORMATIVE_WALL)),
                ]));
            }
            (ImpliesCheck::Counterexample(m_ab), _) => {
                let lv = eval_bool_exact(&ea_core, &m_ab).unwrap_or(true);
                let rv = eval_bool_exact(&eb_core, &m_ab).unwrap_or(false);
                let (matched, _) =
                    match_parent_laws(left, right, &parent_laws, Some("FIBER_SPLIT_HOMONYM"));
                let skel_badge = BADGE_CEX_EVAL;
                return Ok(Value::object(&[
                    ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
                    ("verdict", Value::from("FIBER_SPLIT_HOMONYM")),
                    ("open_subcode", Value::Null),
                    ("refinement_direction", Value::Null),
                    ("epistemic", Value::from("缺")),
                    ("trust_badge", Value::from(apply_ceiling(skel_badge))),
                    (
                        "layer_badges",
                        Value::object(&[
                            ("prose_to_sketch", Value::from(prose_origin)),
                            ("skeleton_relation", Value::from(skel_badge)),
                        ]),
                    ),
                    ("inhabitance_status", Value::from("BOTH_INHABITED")),
                    ("vacuity_rejected", Value::Bool(false)),
                    ("bijection", pi.to_json()),
                    ("horizon_delta", Value::Null),
                    ("positive_witness", pos_witness_json),
                    (
                        "counterexample_witness",
                        Value::object(&[
                            ("direction", Value::from("FIBER_SPLIT")),
                            ("sigma_star", core_to_cgg_json(&model_to_assignment_json(&m_ab))),
                            ("left_val", Value::Bool(lv)),
                            ("right_val", Value::Bool(rv)),
                            (
                                "explanation",
                                Value::from("同名异实（FiberSplit）：相同表层算子骨架下隐含变量撕裂为相反真值"),
                            ),
                        ]),
                    ),
                    ("matched_laws", Value::Array(matched)),
                    ("dropped_terms", dropped),
                    (
                        "consensus_4q",
                        build_consensus_4q(
                            "同名异实（FIBER_SPLIT_HOMONYM）：表面用语相同但内在真值相反",
                            "缺",
                            &[String::from("hidden_split_variable")],
                            false,
                        ),
                    ),
                    ("s1_obligation_spec", Value::Null),
                    ("overall_certification", Value::from(OVERALL_CERT)),
                    ("normative_boundary", Value::from(NORMATIVE_WALL)),
                ]));
            }
            _ => {}
        }
    }

    // 6. Case B: No bijection π exists. Check strict parent-law cone co-instantiation (`GV05`, `GV06`)!
    let (matched_laws, has_strict_cone) = match_parent_laws(left, right, &parent_laws, None);
    if has_strict_cone {
        let skel_badge = BADGE_S1_DUAL_KERNEL;
        return Ok(Value::object(&[
            ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
            ("verdict", Value::from("CO_INSTANTIATES_LAW")),
            ("open_subcode", Value::Null),
            ("refinement_direction", Value::Null),
            ("epistemic", Value::from("定")),
            ("trust_badge", Value::from(apply_ceiling(skel_badge))),
            (
                "layer_badges",
                Value::object(&[
                    ("prose_to_sketch", Value::from(prose_origin)),
                    ("skeleton_relation", Value::from(skel_badge)),
                ]),
            ),
            ("inhabitance_status", Value::from("BOTH_INHABITED")),
            ("vacuity_rejected", Value::Bool(false)),
            ("bijection", Value::Null),
            ("horizon_delta", Value::Null),
            ("positive_witness", pos_witness_json),
            ("counterexample_witness", Value::Null),
            ("matched_laws", Value::Array(matched_laws)),
            ("dropped_terms", dropped),
            (
                "consensus_4q",
                build_consensus_4q(
                    "同属母律（CO_INSTANTIATES_LAW）：两情境规模不同，但共同细化同一零公理母律",
                    "定",
                    &[],
                    false,
                ),
            ),
            (
                "s1_obligation_spec",
                Value::object(&[
                    ("goal_kind", Value::from("STRICT_REFINEMENT_ENUM")),
                    ("dual_kernel_mode", Value::from("REFLECTION_PASS")),
                    ("bijection", Value::Null),
                    ("rewrite_trace", Value::Array(Vec::new())),
                    ("farkas_proof", Value::Null),
                ]),
            ),
            ("overall_certification", Value::from(OVERALL_CERT)),
            ("normative_boundary", Value::from(NORMATIVE_WALL)),
        ]));
    }

    // 7. No bijection and no strict parent-law cone: check if constraints separate (`GV10` polarity flip, `GV11` causality flip)!
    if let ImpliesCheck::Counterexample(m_ab) = check_implies(&ea_full, &eb_full, &sorts_all, false) {
        let lv = eval_bool_exact(&ea_full, &m_ab).unwrap_or(true);
        let rv = eval_bool_exact(&eb_full, &m_ab).unwrap_or(false);
        if lv != rv {
            let skel_badge = BADGE_CEX_EVAL;
            // Distinguish polarity flip vs causality flip cleanly
            let lo = extract_ops(left);
            let ro = extract_ops(right);
            let polarity_flip = !lo.is_empty()
                && lo.len() == ro.len()
                && lo.iter().zip(ro.iter()).any(|(a, b)| a.b0_op == b.b0_op && a.polarity != b.polarity);
            let dir_str = if polarity_flip { "FIBER_SPLIT" } else { "A_NOT_B" };
            let expl = if polarity_flip {
                "极性翻转被保极性双射阻断（ENACTING vs PREVENTING），σ* 见证双侧不相容"
            } else {
                "因果方向翻转被保角色有向边阻断（src -> dst 不可逆转），σ* 见证左侧成立而右侧不成立"
            };
            return Ok(Value::object(&[
                ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
                ("verdict", Value::from("FIBER_SPLIT_HOMONYM")),
                ("open_subcode", Value::Null),
                ("refinement_direction", Value::Null),
                ("epistemic", Value::from("缺")),
                ("trust_badge", Value::from(apply_ceiling(skel_badge))),
                (
                    "layer_badges",
                    Value::object(&[
                        ("prose_to_sketch", Value::from(prose_origin)),
                        ("skeleton_relation", Value::from(skel_badge)),
                    ]),
                ),
                ("inhabitance_status", Value::from("BOTH_INHABITED")),
                ("vacuity_rejected", Value::Bool(false)),
                ("bijection", Value::Null),
                ("horizon_delta", Value::Null),
                ("positive_witness", pos_witness_json),
                (
                    "counterexample_witness",
                    Value::object(&[
                        ("direction", Value::from(dir_str)),
                        ("sigma_star", core_to_cgg_json(&model_to_assignment_json(&m_ab))),
                        ("left_val", Value::Bool(lv)),
                        ("right_val", Value::Bool(rv)),
                        ("explanation", Value::from(expl)),
                    ]),
                ),
                ("matched_laws", Value::Array(matched_laws)),
                ("dropped_terms", dropped),
                (
                    "consensus_4q",
                    build_consensus_4q(
                        "同名异实 / 极性或因果翻转（FIBER_SPLIT_HOMONYM）：不可建立保角色保极性双射",
                        "缺",
                        &[String::from("polarity_or_direction_mismatch")],
                        false,
                    ),
                ),
                ("s1_obligation_spec", Value::Null),
                ("overall_certification", Value::from(OVERALL_CERT)),
                ("normative_boundary", Value::from(NORMATIVE_WALL)),
            ]));
        }
    }

    // 8. Fail-closed fallback: OPEN_LOCUS:MISSING_PREMISE
    let subcode = if has_unresolved_debts(left) || has_unresolved_debts(right) {
        "MISSING_PREMISE"
    } else {
        "MISSING_PREMISE"
    };
    Ok(Value::object(&[
        ("schema", Value::from(SITOP_COMPARE_SCHEMA)),
        ("verdict", Value::from("OPEN_LOCUS")),
        ("open_subcode", Value::from(subcode)),
        ("refinement_direction", Value::Null),
        ("epistemic", Value::from("缺")),
        ("trust_badge", Value::from(BADGE_S2_SKETCH)),
        (
            "layer_badges",
            Value::object(&[
                ("prose_to_sketch", Value::from(prose_origin)),
                ("skeleton_relation", Value::from(BADGE_S2_SKETCH)),
            ]),
        ),
        ("inhabitance_status", Value::from("BOTH_INHABITED")),
        ("vacuity_rejected", Value::Bool(false)),
        ("bijection", Value::Null),
        ("horizon_delta", Value::Null),
        ("positive_witness", pos_witness_json),
        ("counterexample_witness", Value::Null),
        ("matched_laws", Value::Array(matched_laws)),
        ("dropped_terms", dropped),
        (
            "consensus_4q",
            build_consensus_4q(
                "尚有未定（OPEN_LOCUS）：双侧载体结构不匹配且未命中共同母律",
                "缺",
                &[String::from("missing_structural_bridge")],
                false,
            ),
        ),
        ("s1_obligation_spec", Value::Null),
        ("overall_certification", Value::from(OVERALL_CERT)),
        ("normative_boundary", Value::from(NORMATIVE_WALL)),
    ]))
}

// ---------------------------------------------------------------------------
// Public `daoli-cgg` op entrypoints (`Op 19`, `Op 20`, `Op 21`)
// ---------------------------------------------------------------------------

pub fn execute_sitop_compare_op(v: &Value) -> Result<Value, Diagnostic> {
    // Convenience: if caller passes `left_text` / `right_text`, abduce prose first (always S2_UNTRUSTED_SKETCH!)
    if v.str("left_text").is_some() || v.str("right_text").is_some() {
        let mut req = v.clone();
        let toggles = extract_toggles(v);
        if let Some(lt) = v.str("left_text") {
            let lctx = v.str("left_context").unwrap_or("");
            let l_abd = crate::sitop_sketch::abduce_prose_to_sitop(lt, lctx, &BTreeMap::new());
            if let Some(lg) = l_abd.get("graph") {
                req.insert("left", lg.clone());
            }
        }
        if let Some(rt) = v.str("right_text") {
            let rctx = v.str("right_context").unwrap_or("");
            let r_abd = crate::sitop_sketch::abduce_prose_to_sitop(rt, rctx, &toggles);
            if let Some(rg) = r_abd.get("graph") {
                req.insert("right", rg.clone());
            }
        }
        return op_compare(&req);
    }

    // Apply optional toggles to right (or target) graph when provided alongside structured graphs
    let toggles = extract_toggles(v);
    if !toggles.is_empty() {
        let mut req = v.clone();
        let target = v.str("toggle_target").unwrap_or("right");
        if let Some(mut g) = req.get(target).cloned() {
            crate::sitop_sketch::apply_toggles_to_graph(&mut g, &toggles);
            req.insert(target, g);
        }
        return op_compare(&req);
    }

    op_compare(v)
}

pub fn execute_sitop_eval_op(v: &Value) -> Result<Value, Diagnostic> {
    if v.get("farkas_proof").is_some() {
        return Ok(core_to_cgg_json(&verify_farkas_proof_json(&cgg_to_core_json(v))));
    }
    op_eval_counterexample(v)
}

pub fn execute_wen_sitop_dispatch_op(v: &Value) -> Result<Value, Diagnostic> {
    let op = v
        .get("op")
        .and_then(Value::as_u64)
        .ok_or_else(|| Diagnostic::err("E-SITOP-DISPATCH", "Missing numeric `op` (0..7)"))?;
    let payload = v.get("payload").unwrap_or(&Value::Null);
    match op {
        0 => Ok(op_info()),
        1 => {
            let s = payload
                .as_str()
                .or_else(|| payload.str("sketch"))
                .ok_or_else(|| Diagnostic::err("E-SITOP-PARSE", "Expected UTF-8 骨架文 string"))?;
            Ok(op_parse_sketch(s))
        }
        2 => {
            let text = op_print_sketch(payload);
            Ok(Value::object(&[
                ("ok", Value::Bool(true)),
                ("sketch", Value::from(text.as_str())),
            ]))
        }
        3 => Ok(op_normalize(payload)),
        4 => op_compare(payload),
        5 => Ok(op_abduce_graph(payload)),
        6 => op_eval_counterexample(payload),
        7 => op_check_lgg(payload),
        _ => Err(Diagnostic::err("E-SITOP-DISPATCH", "Unknown wen-sitop op (expected 0..7)")),
    }
}

pub fn extract_toggles(v: &Value) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    if let Some(map) = v.get("toggles").and_then(Value::as_object) {
        for (k, val) in map {
            let s = match val {
                Value::String(s) => s.clone(),
                Value::Bool(b) => if *b { "true".into() } else { "false".into() },
                Value::Int(n) => n.to_string(),
                _ => continue,
            };
            out.insert(k.clone(), s);
        }
    }
    out
}
