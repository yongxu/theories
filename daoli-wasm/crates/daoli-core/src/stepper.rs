//! Exact `#![no_std]` process stepper for PRC1 `run` step semantics (op 7).
//!
//! Supports all three PRC run schemas with exact `Rat` arithmetic (zero floats,
//! deterministic `BTreeMap`/`BTreeSet`, safe `#![no_std]`):
//! - `_pair_trace`: two-component weighted storage stepping (`coupledPair`)
//! - `competingclocks` / `clocks`: strict deadline `detect + switch >= min(deadlines)`
//! - `_graph_trace`: multi-step finite transition replay with optional `obs` & `storage`
//!
//! Rule 2 boundary: finite execution traces never certify eternal safety
//! (`overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"`).

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};

use crate::{json::Value as V, prc1, rat::Rat};

pub const ANTI_GREEN_LIGHT_CERTIFICATION: &str = "NEVER_CERTIFIED_BY_FINITE_LOGS";
pub const TAMPER_FORGED_CERTIFICATION: &str = "REJECTED_TAMPER:FORGED_CERTIFICATION";
pub const TAMPER_SINGLETON: &str = "REJECTED_TAMPER:DEGENERATE_SINGLETON_CARRIER";
pub const TAMPER_BOUNDS: &str = "REJECTED_TAMPER:INDEX_OUT_OF_BOUNDS";
pub const VERDICT_OBSTRUCTED: &str = "OBSTRUCTED";
pub const VERDICT_WITNESS_FOUND: &str = "WITNESS_FOUND";

pub const MAX_STEPPER_STATES: usize = 4096;
pub const MAX_STEPPER_INPUTS: usize = 4096;
pub const MAX_STEPPER_OUTPUTS: usize = 4096;
pub const MAX_STEPPER_STEPS: usize = 10_000;
const MAX_STEPPER_TABLE_CELLS: usize = 1_048_576;

const CLOCK_KEYS: [&str; 5] = ["detect", "switch", "deplete", "lockout", "self_blind"];

struct StepErr {
    verdict: &'static str,
    reason: String,
}

impl StepErr {
    fn invalid(msg: impl Into<String>) -> Self {
        Self { verdict: "INVALID_INPUT", reason: msg.into() }
    }
    fn reject(verdict: &'static str, msg: impl Into<String>) -> Self {
        Self { verdict, reason: msg.into() }
    }
}

type StepResult<T> = core::result::Result<T, StepErr>;

pub fn verdict_exit_code(verdict: &str) -> usize {
    if verdict.starts_with("COMPILE_ERROR:")
        || verdict.starts_with("REJECTED_TAMPER:")
        || matches!(verdict, "UNMONITORED" | "CONE_BLIND_SPOT")
    {
        4
    } else if matches!(verdict, "REFUTED" | "CONTESTED_READING" | "OBSTRUCTED") {
        3
    } else if matches!(
        verdict,
        "LEAN_VERIFICATION_FAILED"
            | "AXIOM_LEAK_DETECTED"
            | "TYPE_ORACLE_MISMATCH"
            | "MISSING_LEAN_ANCHOR"
    ) {
        1
    } else if verdict == "INVALID_INPUT" {
        2
    } else if matches!(
        verdict,
        "WITNESS_FOUND"
            | "UNDECIDED_BOUNDED"
            | "UNBOUNDED_DELEGATE_TO_LEAN"
            | "ACCEPTED_S3_OFFER"
            | "UNCONTESTED_READING"
            | "ACCEPTED_ARCH_ENFORCED"
            | "UNDECIDED"
            | "PASSED_TYPECHECK"
            | "VERIFIED_WITNESS"
            | "PROVED"
            | "OBLIGATION_EMITTED"
            | "SEPARATING_ESSENTIAL"
            | "REDUNDANT_WITHIN_BOUND"
            | "ABLATION_UNDECIDED"
    ) {
        0
    } else {
        2
    }
}

fn norm_key(s: &str) -> String {
    s.chars()
        .filter(|c| !c.is_whitespace() && !matches!(c, '_' | '.' | '-'))
        .flat_map(char::to_lowercase)
        .collect()
}

fn find_forged_certification(v: &V) -> Option<&V> {
    match v {
        V::Object(map) => {
            if let Some(cert) = map.get("overall_certification") {
                if cert.string() != Some(ANTI_GREEN_LIGHT_CERTIFICATION) {
                    return Some(cert);
                }
            }
            for val in map.values() {
                if let Some(found) = find_forged_certification(val) {
                    return Some(found);
                }
            }
            None
        }
        V::Array(items) => {
            for item in items {
                if let Some(found) = find_forged_certification(item) {
                    return Some(found);
                }
            }
            None
        }
        _ => None,
    }
}

fn validate_scale_sort(sort: &str) -> StepResult<&str> {
    match sort {
        "natOrderedScale" | "natEqScale" | "exactRational" | "realPeriphery" | "ratOrderedScale" => {
            Ok(sort)
        }
        _ => Err(StepErr::invalid(format!("Invalid scale_sort '{sort}'"))),
    }
}

fn scale_le(a: &Rat, b: &Rat, sort: &str) -> bool {
    if sort == "natEqScale" { a == b } else { a <= b }
}

fn rat_to_json(r: &Rat) -> V {
    let den = r.den_string();
    if den == "1" {
        V::Number(r.num_string())
    } else {
        V::String(format!("{}/{}", r.num_string(), den))
    }
}

fn rat_from_nonneg(v: &V, sort: &str) -> StepResult<Rat> {
    let r = match v {
        V::Number(s) => Rat::from_strings_normalized(s, "1")
            .map_err(|e| StepErr::invalid(format!("Invalid numeric quantity: {e}")))?,
        V::String(s) => {
            let trimmed = s.trim();
            Rat::from_value(&V::String(trimmed.into()))
                .map_err(|e| StepErr::invalid(format!("Invalid rational quantity '{trimmed}': {e}")))?
        }
        V::Object(_) if v.str("tag") == Some("Rat") => Rat::from_value(v)
            .map_err(|e| StepErr::invalid(format!("Invalid Rat wire object: {e}")))?,
        _ => return Err(StepErr::invalid("Expected exact numeric quantity")),
    };
    if r.sign() < 0 {
        return Err(StepErr::invalid("Expected nonnegative quantity"));
    }
    if matches!(sort, "natOrderedScale" | "natEqScale") && r.den_string() != "1" {
        return Err(StepErr::invalid("nonintegral Nat"));
    }
    Ok(r)
}

fn to_exact_int(v: &V, label: &str) -> StepResult<i64> {
    match v {
        V::Number(s) => s
            .parse::<i64>()
            .map_err(|_| StepErr::invalid(format!("Expected exact integer for {label}"))),
        V::String(s) => s
            .trim()
            .parse::<i64>()
            .map_err(|_| StepErr::invalid(format!("Expected exact integer for {label}"))),
        _ => Err(StepErr::invalid(format!("Expected exact integer for {label}"))),
    }
}

fn bounded_usize(val: i64, label: &str, max: usize) -> StepResult<usize> {
    if val < 0 {
        return Err(StepErr::invalid(format!("{label} must be nonnegative")));
    }
    let n = usize::try_from(val)
        .map_err(|_| StepErr::invalid(format!("{label} {val} exceeds maximum {max}")))?;
    if n > max {
        return Err(StepErr::invalid(format!("{label} {n} exceeds maximum {max}")));
    }
    Ok(n)
}

fn check_index(v: &V, size: usize) -> StepResult<usize> {
    let i = to_exact_int(v, "index")?;
    let idx = usize::try_from(i).map_err(|_| {
        StepErr::reject(TAMPER_BOUNDS, format!("index {i} outside Fin {size}"))
    })?;
    if idx >= size {
        return Err(StepErr::reject(
            TAMPER_BOUNDS,
            format!("index {i} outside Fin {size}"),
        ));
    }
    Ok(idx)
}

fn check_vector(v: &V, dims: &[usize], label: &str) -> StepResult<Vec<usize>> {
    let arr = v
        .array()
        .map_err(|_| StepErr::invalid(format!("Expected array for {label}")))?;
    if arr.len() != dims.len() {
        return Err(StepErr::invalid(format!("incomplete {label}")));
    }
    let mut out = Vec::with_capacity(dims.len());
    for (item, &dim) in arr.iter().zip(dims.iter()) {
        out.push(check_index(item, dim)?);
    }
    Ok(out)
}

fn require_bool_default(obj: &V, key: &str, default: bool) -> StepResult<bool> {
    match obj.get(key) {
        None => Ok(default),
        Some(V::Bool(b)) => Ok(*b),
        Some(_) => Err(StepErr::invalid(format!("Field '{key}' must be bool"))),
    }
}

fn pick<'a>(obj: &'a BTreeMap<String, V>, keys: &[&str]) -> Option<&'a V> {
    for k in keys {
        if let Some(v) = obj.get(*k) {
            return Some(v);
        }
    }
    None
}

fn pick_val<'a>(obj: &'a V, keys: &[&str]) -> Option<&'a V> {
    for k in keys {
        if let Some(v) = obj.get(k) {
            return Some(v);
        }
    }
    None
}

fn static_check_bundle(bundle: &V) -> StepResult<()> {
    if let Err(code) = prc1::static_check(bundle) {
        return Err(StepErr::reject(code, code));
    }
    for d in bundle.list("declarations") {
        let stratum = d.str("stratum");
        let v_set = d.list("V_set");
        let has_v = !v_set.is_empty();
        if matches!(stratum, Some("S1" | "S1/0ax" | "S1/Std3")) && has_v {
            return Err(StepErr::reject(
                "COMPILE_ERROR:TAINT_ERASURE",
                "S1 declaration cannot carry non-empty V_set",
            ));
        }
        if stratum == Some("S2") && has_v {
            return Err(StepErr::reject(
                "COMPILE_ERROR:TAINT_ERASURE",
                "S2 declaration labeled [S2] while carrying non-empty V_set",
            ));
        }
        if stratum == Some("S2@V") && !has_v {
            return Err(StepErr::reject(
                "COMPILE_ERROR:TAINT_ERASURE",
                "S2@V declaration has empty V_set",
            ));
        }
    }
    Ok(())
}

fn decl_by_id<'a>(bundle: &'a V, id: &str) -> StepResult<&'a V> {
    bundle
        .list("declarations")
        .iter()
        .find(|d| d.str("id") == Some(id))
        .ok_or_else(|| StepErr::invalid(format!("Unknown declaration '{id}'")))
}

fn query_selector_maps<'a>(query: &'a BTreeMap<String, V>) -> Vec<&'a BTreeMap<String, V>> {
    let mut sources = vec![query];
    for key in ["model", "problem"] {
        if let Some(V::Object(m)) = query.get(key) {
            sources.push(m);
        }
    }
    sources
}

fn select_decl<'a>(
    bundle: &'a V,
    query: &BTreeMap<String, V>,
    kind: &str,
    keys: &[&str],
) -> StepResult<Option<&'a V>> {
    let sources = query_selector_maps(query);
    let mut chosen_id: Option<&str> = None;
    for src in &sources {
        for key in keys {
            if let Some(val) = src.get(*key) {
                if matches!(val, V::Null) {
                    continue;
                }
                let id = val
                    .string()
                    .filter(|s| !s.is_empty())
                    .ok_or_else(|| StepErr::invalid(format!("Invalid {key} selector")))?;
                if let Some(prev) = chosen_id {
                    if prev != id {
                        return Err(StepErr::invalid(format!("Conflicting selector for {key}")));
                    }
                } else {
                    chosen_id = Some(id);
                }
            }
        }
    }
    if let Some(id) = chosen_id {
        let d = decl_by_id(bundle, id)?;
        if d.str("kind") != Some(kind) {
            return Err(StepErr::invalid(format!(
                "Declaration '{id}' has kind {:?}, expected '{kind}'",
                d.str("kind")
            )));
        }
        return Ok(Some(d));
    }
    let items: Vec<&V> = bundle
        .list("declarations")
        .iter()
        .filter(|d| d.str("kind") == Some(kind))
        .collect();
    if items.len() > 1 && matches!(kind, "pair" | "run_monitor") {
        return Err(StepErr::invalid("Ambiguous target: provide an explicit selector"));
    }
    Ok(if items.len() == 1 { Some(items[0]) } else { None })
}

fn make_step(
    before: V,
    action: V,
    after: V,
    allowed: bool,
    start: Option<&Rat>,
    end: Option<&Rat>,
    draw: Option<&Rat>,
    supply: Option<&Rat>,
    bound: Option<&Rat>,
    sort: &str,
) -> V {
    let state_after = if allowed { after } else { before.clone() };
    let storage_before = start.map(rat_to_json).unwrap_or(V::Null);
    let storage_after = if allowed {
        end.map(rat_to_json).unwrap_or(V::Null)
    } else {
        storage_before.clone()
    };
    let draw_val = if allowed {
        draw.map(rat_to_json).unwrap_or(V::Null)
    } else {
        V::number(0)
    };
    let supply_val = if allowed {
        supply.map(rat_to_json).unwrap_or(V::Null)
    } else {
        V::number(0)
    };
    let bound_val = bound.map(rat_to_json).unwrap_or(V::Null);
    let bound_exceeded = allowed
        && bound.is_some()
        && end.is_some_and(|e| !scale_le(e, bound.unwrap(), sort));
    V::object(&[
        ("state_before", before),
        ("action", action),
        ("state_after", state_after),
        ("allowed", V::Bool(allowed)),
        ("storage_before", storage_before),
        ("storage_after", storage_after),
        ("draw", draw_val),
        ("supply", supply_val),
        ("bound_R", bound_val),
        ("bound_exceeded", V::Bool(bound_exceeded)),
    ])
}

fn requested_steps(run: Option<&V>, query: &BTreeMap<String, V>) -> StepResult<Option<Vec<(V, Option<V>, V)>>> {
    if let Some(r) = run {
        if let Some(traj_v) = r.get("trajectory") {
            let traj = traj_v
                .array()
                .map_err(|_| StepErr::invalid("trajectory must be an array"))?;
            if !traj.is_empty() {
                let step_count = traj.len().saturating_sub(1);
                if step_count > MAX_STEPPER_STEPS {
                    return Err(StepErr::invalid(format!(
                        "trajectory length {step_count} exceeds maximum {MAX_STEPPER_STEPS}"
                    )));
                }
                let mut reqs = Vec::with_capacity(step_count);
                for pair in traj.windows(2) {
                    let before = pair[0]
                        .get("state")
                        .ok_or_else(|| StepErr::invalid("Trajectory row missing 'state'"))?
                        .clone();
                    let action = pair[0].get("action").cloned().filter(|v| !matches!(v, V::Null));
                    let after = pair[1]
                        .get("state")
                        .ok_or_else(|| StepErr::invalid("Trajectory row missing 'state'"))?
                        .clone();
                    reqs.push((before, action, after));
                }
                return Ok(Some(reqs));
            }
        }
    }
    if let (Some(before), Some(after)) = (query.get("before"), query.get("after")) {
        let action = query.get("action").cloned().filter(|v| !matches!(v, V::Null));
        return Ok(Some(vec![(before.clone(), action, after.clone())]));
    }
    if let Some(V::Array(items)) = query.get("trace") {
        if items.len() > MAX_STEPPER_STEPS {
            return Err(StepErr::invalid(format!(
                "trace length {} exceeds maximum {MAX_STEPPER_STEPS}",
                items.len()
            )));
        }
        let mut reqs = Vec::with_capacity(items.len());
        for item in items {
            let row = item
                .array()
                .map_err(|_| StepErr::invalid("Each trace entry must be [before, action, after]"))?;
            if row.len() != 3 {
                return Err(StepErr::invalid("Each trace entry must have 3 elements"));
            }
            let action = if matches!(row[1], V::Null) {
                None
            } else {
                Some(row[1].clone())
            };
            reqs.push((row[0].clone(), action, row[2].clone()));
        }
        return Ok(Some(reqs));
    }
    if query.contains_key("before") || query.contains_key("trace") {
        return Ok(Some(Vec::new()));
    }
    Ok(None)
}

fn parse_step_triple(
    row: &V,
    n: usize,
    actions: Option<usize>,
    labels: &[String],
) -> StepResult<(usize, usize, usize)> {
    let (s_v, a_v, t_v): (&V, Option<&V>, &V) = match row {
        V::Object(_) => (
            pick_val(row, &["s", "src", "from"])
                .ok_or_else(|| StepErr::invalid("Step object missing source state"))?,
            pick_val(row, &["a", "action"]),
            pick_val(row, &["t", "dst", "to"])
                .ok_or_else(|| StepErr::invalid("Step object missing target state"))?,
        ),
        V::Array(arr) if arr.len() == 2 => (&arr[0], None, &arr[1]),
        V::Array(arr) if arr.len() == 3 => (&arr[0], Some(&arr[1]), &arr[2]),
        _ => return Err(StepErr::invalid("Invalid step transition entry")),
    };
    let a = match a_v {
        None => 0usize,
        Some(v) => {
            let idx = if let Some(s) = v.string() {
                if let Some(pos) = labels.iter().position(|l| l == s) {
                    pos
                } else {
                    let raw = to_exact_int(v, "action")?;
                    u32::try_from(raw)
                        .ok()
                        .and_then(|u| usize::try_from(u).ok())
                        .ok_or_else(|| {
                            StepErr::reject(TAMPER_BOUNDS, "action outside its carrier")
                        })?
                }
            } else {
                let raw = to_exact_int(v, "action")?;
                u32::try_from(raw)
                    .ok()
                    .and_then(|u| usize::try_from(u).ok())
                    .ok_or_else(|| {
                        StepErr::reject(TAMPER_BOUNDS, "action outside its carrier")
                    })?
            };
            if actions.is_some_and(|lim| idx >= lim) {
                return Err(StepErr::reject(TAMPER_BOUNDS, "action outside its carrier"));
            }
            idx
        }
    };
    Ok((check_index(s_v, n)?, a, check_index(t_v, n)?))
}

fn parse_edges(val: &V, n: usize) -> StepResult<BTreeSet<(usize, usize)>> {
    let source = match val {
        V::Object(_) => pick_val(val, &["edges", "pairs", "table"])
            .ok_or_else(|| StepErr::invalid("Expected edges/pairs/table in relation"))?,
        _ => val,
    };
    let rows = source
        .array()
        .map_err(|_| StepErr::invalid("Expected array for relation"))?;
    let is_bool_matrix = !rows.is_empty()
        && rows
            .iter()
            .all(|r| r.array().is_ok_and(|a| !a.is_empty() && a[0].bool().is_some()));
    let mut result = BTreeSet::new();
    if is_bool_matrix {
        if rows.len() != n {
            return Err(StepErr::invalid("incomplete relation"));
        }
        for (s, row) in rows.iter().enumerate() {
            let bits = row
                .array()
                .map_err(|_| StepErr::invalid("Expected boolean row"))?;
            if bits.len() != n {
                return Err(StepErr::invalid(format!("expected {n} Boolean entries")));
            }
            for (t, bit) in bits.iter().enumerate() {
                let b = bit
                    .bool()
                    .ok_or_else(|| StepErr::invalid(format!("expected {n} Boolean entries")))?;
                if b {
                    result.insert((s, t));
                }
            }
        }
        return Ok(result);
    }
    for row in rows {
        let pair = row
            .array()
            .map_err(|_| StepErr::invalid("Expected edge pair array"))?;
        if pair.len() != 2 {
            return Err(StepErr::invalid("Expected 2-element edge pair"));
        }
        result.insert((check_index(&pair[0], n)?, check_index(&pair[1], n)?));
    }
    Ok(result)
}

struct Component {
    n: usize,
    n_inputs: usize,
    edges: BTreeSet<(usize, usize, usize)>,
    storage: Vec<Rat>,
    draw: Vec<Vec<Rat>>,
    supply: Vec<Vec<Rat>>,
    out: Vec<Vec<usize>>,
}

fn parse_component(raw: &V, rows: &[V], side: usize, default_sort: &str) -> StepResult<(Component, Vec<usize>)> {
    let n_val = raw
        .get("carrier")
        .and_then(|c| c.get("n"))
        .or_else(|| raw.get("n"))
        .ok_or_else(|| StepErr::invalid("Component missing carrier size n"))?;
    let n_i64 = to_exact_int(n_val, "n")?;
    if n_i64 < 1 {
        return Err(StepErr::invalid("incomplete component storage"));
    }
    let n = bounded_usize(n_i64, "component carrier size", MAX_STEPPER_STATES)?;
    let sort = validate_scale_sort(raw.str("scale_sort").unwrap_or(default_sort))?;
    let storage_arr = raw
        .get("storage")
        .and_then(|v| v.array().ok())
        .ok_or_else(|| StepErr::invalid("Component missing storage table"))?;
    if storage_arr.len() != n {
        return Err(StepErr::invalid("incomplete component storage"));
    }
    let mut storage = Vec::with_capacity(n);
    for v in storage_arr {
        storage.push(rat_from_nonneg(v, sort)?);
    }
    let src = raw
        .get("relations")
        .and_then(|r| r.get("step"))
        .or_else(|| raw.get("step"))
        .or_else(|| raw.get("steps"))
        .ok_or_else(|| StepErr::invalid("Component missing step relation"))?;

    let (nu, out, draw, supply, edges, row_actions) = if let Some(out_v) = raw.get("out") {
        let nu_i = to_exact_int(
            raw.get("n_inputs")
                .ok_or_else(|| StepErr::invalid("Component missing n_inputs"))?,
            "inputs",
        )?;
        let ny_i = to_exact_int(
            raw.get("n_outputs")
                .ok_or_else(|| StepErr::invalid("Component missing n_outputs"))?,
            "outputs",
        )?;
        if nu_i < 0 || ny_i < 0 {
            return Err(StepErr::invalid("n_inputs and n_outputs must be nonnegative"));
        }
        let nu = bounded_usize(nu_i, "n_inputs", MAX_STEPPER_INPUTS)?;
        let ny = bounded_usize(ny_i, "n_outputs", MAX_STEPPER_OUTPUTS)?;
        let out_rows = out_v
            .array()
            .map_err(|_| StepErr::invalid("Expected array for out"))?;
        if out_rows.len() != n {
            return Err(StepErr::invalid("incomplete component table"));
        }
        let ny_dims = vec![ny; nu];
        let mut out_tbl = Vec::with_capacity(n);
        for row in out_rows {
            out_tbl.push(check_vector(row, &ny_dims, "out")?);
        }
        let parse_mat = |key: &str| -> StepResult<Vec<Vec<Rat>>> {
            let mat = raw
                .get(key)
                .and_then(|v| v.array().ok())
                .ok_or_else(|| StepErr::invalid(format!("Component missing {key}")))?;
            if mat.len() != nu {
                return Err(StepErr::invalid("incomplete component table"));
            }
            let mut res = Vec::with_capacity(nu);
            for r in mat {
                let cols = r
                    .array()
                    .map_err(|_| StepErr::invalid("incomplete component table"))?;
                if cols.len() != ny {
                    return Err(StepErr::invalid("incomplete component table"));
                }
                let mut row_rats = Vec::with_capacity(ny);
                for cell in cols {
                    row_rats.push(rat_from_nonneg(cell, sort)?);
                }
                res.push(row_rats);
            }
            Ok(res)
        };
        let draw_tbl = parse_mat("draw")?;
        let supply_tbl = parse_mat("supply")?;
        let step_rows = src
            .array()
            .map_err(|_| StepErr::invalid("Expected array for component step"))?;
        let mut edges = BTreeSet::new();
        for sr in step_rows {
            edges.insert(parse_step_triple(sr, n, Some(nu), &[])?);
        }
        let mut actions = Vec::with_capacity(rows.len());
        for row in rows {
            let act_arr = row
                .get("action")
                .and_then(|v| v.array().ok())
                .ok_or_else(|| StepErr::invalid("Joint step missing action"))?;
            let a_val = act_arr
                .get(side)
                .ok_or_else(|| StepErr::invalid("Incomplete joint action"))?;
            actions.push(check_index(a_val, nu)?);
        }
        (nu, out_tbl, draw_tbl, supply_tbl, edges, actions)
    } else {
        let relation = parse_edges(src, n)?;
        let mut events: Vec<(usize, usize, Rat, Rat)> = Vec::new();
        let mut actions = Vec::with_capacity(rows.len());
        for row in rows {
            if row.get("action").is_some() {
                return Err(StepErr::invalid("labeled input requires component tables"));
            }
            let before_arr = row
                .get("before")
                .and_then(|v| v.array().ok())
                .ok_or_else(|| StepErr::invalid("Joint step missing before"))?;
            let after_arr = row
                .get("after")
                .and_then(|v| v.array().ok())
                .ok_or_else(|| StepErr::invalid("Joint step missing after"))?;
            let x = check_index(
                before_arr
                    .get(side)
                    .ok_or_else(|| StepErr::invalid("Incomplete joint before"))?,
                n,
            )?;
            let y = check_index(
                after_arr
                    .get(side)
                    .ok_or_else(|| StepErr::invalid("Incomplete joint after"))?,
                n,
            )?;
            if !relation.contains(&(x, y)) {
                return Err(StepErr::invalid("joint step outside component relation"));
            }
            let draw_arr = row
                .get("draw")
                .and_then(|v| v.array().ok())
                .ok_or_else(|| StepErr::invalid("Joint step missing draw"))?;
            let supply_arr = row
                .get("supply")
                .and_then(|v| v.array().ok())
                .ok_or_else(|| StepErr::invalid("Joint step missing supply"))?;
            let d = rat_from_nonneg(
                draw_arr
                    .get(side)
                    .ok_or_else(|| StepErr::invalid("Incomplete joint draw"))?,
                sort,
            )?;
            let s = rat_from_nonneg(
                supply_arr
                    .get(side)
                    .ok_or_else(|| StepErr::invalid("Incomplete joint supply"))?,
                sort,
            )?;
            let key = (x, y, d, s);
            let idx = if let Some(pos) = events.iter().position(|e| e == &key) {
                pos
            } else {
                let pos = events.len();
                events.push(key);
                pos
            };
            actions.push(idx);
        }
        let mut edges = BTreeSet::new();
        let mut covered = BTreeSet::new();
        for (a, (x, y, _, _)) in events.iter().enumerate() {
            edges.insert((*x, a, *y));
            covered.insert((*x, *y));
        }
        if covered != relation {
            return Err(StepErr::invalid("missing component step quantities"));
        }
        let nu = events.len();
        if nu > MAX_STEPPER_INPUTS {
            return Err(StepErr::invalid(format!(
                "n_inputs {nu} exceeds maximum {MAX_STEPPER_INPUTS}"
            )));
        }
        if n.checked_mul(nu).is_none_or(|cells| cells > MAX_STEPPER_TABLE_CELLS) {
            return Err(StepErr::invalid(format!(
                "component table size {n}x{nu} exceeds maximum {MAX_STEPPER_TABLE_CELLS}"
            )));
        }
        let draw_tbl: Vec<Vec<Rat>> = events.iter().map(|(_, _, d, _)| vec![d.clone()]).collect();
        let supply_tbl: Vec<Vec<Rat>> = events.iter().map(|(_, _, _, s)| vec![s.clone()]).collect();
        let out_tbl = vec![vec![0usize; nu]; n];
        (nu, out_tbl, draw_tbl, supply_tbl, edges, actions)
    };

    for &(x, a, y) in &edges {
        let z = out[x][a];
        if !scale_le(&storage[y].add(&supply[a][z]), &storage[x].add(&draw[a][z]), sort) {
            return Err(StepErr::invalid("component violates dissipativity"));
        }
    }

    Ok((
        Component {
            n,
            n_inputs: nu,
            edges,
            storage,
            draw,
            supply,
            out,
        },
        row_actions,
    ))
}

fn pair_trace(
    pair: &V,
    bundle: &V,
    query: &BTreeMap<String, V>,
    run: Option<&V>,
    limit: Option<usize>,
) -> StepResult<Vec<V>> {
    let sort = validate_scale_sort(pair.str("scale_sort").unwrap_or("natOrderedScale"))?;
    let bound = rat_from_nonneg(
        pair.get("bound_R")
            .ok_or_else(|| StepErr::invalid("Pair missing bound_R"))?,
        sort,
    )?;
    let weights: Vec<Rat> = match pair.get("weights") {
        None | Some(V::Null) => vec![Rat::integer(1), Rat::integer(1)],
        Some(w_v) => {
            let arr = w_v
                .array()
                .map_err(|_| StepErr::invalid("Pair weights must be an array"))?;
            let mut ws = Vec::with_capacity(arr.len());
            for item in arr {
                ws.push(rat_from_nonneg(item, sort)?);
            }
            ws
        }
    };
    if weights.len() != 2 {
        return Err(StepErr::invalid("Pair requires exactly two weights"));
    }
    let allowed_obj = pair
        .get("allowed")
        .ok_or_else(|| StepErr::invalid("Pair missing allowed"))?;
    if !matches!(allowed_obj, V::Object(_)) {
        return Err(StepErr::invalid("Pair allowed must be an object"));
    }
    let guard = allowed_obj.str("guard").unwrap_or("all");
    if !matches!(guard, "all" | "none" | "neutral" | "draw_le_supply") {
        return Err(StepErr::invalid(format!("Unknown pair guard '{guard}'")));
    }
    let rows: &[V] = match allowed_obj.get("steps") {
        None => &[],
        Some(v) => v
            .array()
            .map_err(|_| StepErr::invalid("Pair allowed.steps must be an array"))?,
    };
    let left_id = pair
        .str("left_sys")
        .ok_or_else(|| StepErr::invalid("Pair missing left_sys"))?;
    let right_id = pair
        .str("right_sys")
        .ok_or_else(|| StepErr::invalid("Pair missing right_sys"))?;
    let left_raw = decl_by_id(bundle, left_id)?;
    let right_raw = decl_by_id(bundle, right_id)?;
    let (comp0, act0) = parse_component(left_raw, rows, 0, sort)?;
    let (comp1, act1) = parse_component(right_raw, rows, 1, sort)?;
    let comps = [comp0, comp1];
    let row_actions = [act0, act1];
    let dims = [comps[0].n, comps[1].n];
    if dims == [1, 1] {
        return Err(StepErr::reject(TAMPER_SINGLETON, "Singleton pair carrier"));
    }

    let total = |vals: &[Rat; 2]| -> Rat {
        weights[0]
            .mul(&vals[0])
            .add(&weights[1].mul(&vals[1]))
    };
    let storage_of = |state: [usize; 2]| -> Rat {
        total(&[comps[0].storage[state[0]].clone(), comps[1].storage[state[1]].clone()])
    };
    let quantities = |before: [usize; 2], action: [usize; 2]| -> ([Rat; 2], [Rat; 2]) {
        let z0 = comps[0].out[before[0]][action[0]];
        let z1 = comps[1].out[before[1]][action[1]];
        (
            [comps[0].draw[action[0]][z0].clone(), comps[1].draw[action[1]][z1].clone()],
            [comps[0].supply[action[0]][z0].clone(), comps[1].supply[action[1]][z1].clone()],
        )
    };

    let mut admitted: BTreeSet<([usize; 2], [usize; 2])> = BTreeSet::new();
    for (i, row) in rows.iter().enumerate() {
        let before_v = check_vector(
            row.get("before")
                .ok_or_else(|| StepErr::invalid("Joint step missing before"))?,
            &dims,
            "before",
        )?;
        let after_v = check_vector(
            row.get("after")
                .ok_or_else(|| StepErr::invalid("Joint step missing after"))?,
            &dims,
            "after",
        )?;
        let before = [before_v[0], before_v[1]];
        let after = [after_v[0], after_v[1]];
        let action = [row_actions[0][i], row_actions[1][i]];
        for j in 0..2 {
            if !comps[j].edges.contains(&(before[j], action[j], after[j])) {
                return Err(StepErr::invalid("Joint step outside component relation"));
            }
        }
        let (draw_vals, supply_vals) = quantities(before, action);
        for (key, expected) in [("draw", &draw_vals), ("supply", &supply_vals)] {
            if let Some(rv) = row.get(key) {
                let arr = rv
                    .array()
                    .map_err(|_| StepErr::invalid(format!("Inconsistent joint {key}")))?;
                if arr.len() != 2 {
                    return Err(StepErr::invalid(format!("Inconsistent joint {key}")));
                }
                let parsed = [rat_from_nonneg(&arr[0], sort)?, rat_from_nonneg(&arr[1], sort)?];
                if parsed != *expected {
                    return Err(StepErr::invalid(format!("Inconsistent joint {key}")));
                }
            }
        }
        if require_bool_default(row, "allowed", true)? && guard != "none" {
            if guard == "all" || scale_le(&total(&draw_vals), &total(&supply_vals), sort) {
                admitted.insert((before, action));
            }
        }
    }

    let requests: Vec<(V, Option<V>, V)> = match requested_steps(run, query)? {
        Some(reqs) => reqs,
        None => {
            let mut walked = Vec::new();
            if !rows.is_empty() {
                let mut state = query
                    .get("initial")
                    .cloned()
                    .unwrap_or_else(|| rows[0].get("before").cloned().unwrap_or(V::Null));
                let steps_n = limit.unwrap_or(1);
                if steps_n > MAX_STEPPER_STEPS {
                    return Err(StepErr::invalid(format!(
                        "steps {steps_n} exceeds maximum {MAX_STEPPER_STEPS}"
                    )));
                }
                for _ in 0..steps_n {
                    let mut choices: Vec<([usize; 2], V)> = Vec::new();
                    for (i, row) in rows.iter().enumerate() {
                        if row.get("before") == Some(&state) {
                            let target = row
                                .get("after")
                                .ok_or_else(|| StepErr::invalid("Joint step missing after"))?
                                .clone();
                            choices.push(([row_actions[0][i], row_actions[1][i]], target));
                        }
                    }
                    if choices.is_empty() {
                        break;
                    }
                    let state_vec = check_vector(&state, &dims, "before")?;
                    let state_arr = [state_vec[0], state_vec[1]];
                    let chosen = choices
                        .iter()
                        .find(|(act, _)| admitted.contains(&(state_arr, *act)))
                        .unwrap_or(&choices[0]);
                    let act_v = V::Array(vec![V::number(chosen.0[0]), V::number(chosen.0[1])]);
                    let target = chosen.1.clone();
                    walked.push((state, Some(act_v), target.clone()));
                    state = target;
                }
            }
            walked
        }
    };

    let mut trace: Vec<V> = Vec::new();
    let mut prev_after: Option<[usize; 2]> = None;
    for (before_raw, action_opt, after_raw) in requests {
        if limit.is_some_and(|lim| trace.len() >= lim) {
            break;
        }
        let b_vec = check_vector(&before_raw, &dims, "before")?;
        let a_vec = check_vector(&after_raw, &dims, "after")?;
        let before = [b_vec[0], b_vec[1]];
        let after = [a_vec[0], a_vec[1]];
        if prev_after.is_some_and(|p| p != before) {
            return Err(StepErr::invalid("Discontinuous trajectory"));
        }
        let choices0: Vec<usize> = comps[0]
            .edges
            .iter()
            .filter_map(|&(s, u, t)| if s == before[0] && t == after[0] { Some(u) } else { None })
            .collect();
        let choices1: Vec<usize> = comps[1]
            .edges
            .iter()
            .filter_map(|&(s, u, t)| if s == before[1] && t == after[1] { Some(u) } else { None })
            .collect();
        let action: [usize; 2] = match action_opt {
            None => {
                if choices0.is_empty() || choices1.is_empty() {
                    return Err(StepErr::invalid("No component step between the requested states"));
                }
                let mut picked = [choices0[0], choices1[0]];
                'outer: for &u0 in &choices0 {
                    for &u1 in &choices1 {
                        if admitted.contains(&(before, [u0, u1])) {
                            picked = [u0, u1];
                            break 'outer;
                        }
                    }
                }
                picked
            }
            Some(act_raw) => {
                let act_v = check_vector(&act_raw, &[comps[0].n_inputs, comps[1].n_inputs], "action")?;
                let act = [act_v[0], act_v[1]];
                if !choices0.contains(&act[0]) || !choices1.contains(&act[1]) {
                    return Err(StepErr::invalid("Requested action outside component relation"));
                }
                act
            }
        };
        let is_allowed = admitted.contains(&(before, action));
        let (draw_vals, supply_vals) = quantities(before, action);
        let s_before = storage_of(before);
        let s_after = storage_of(after);
        let d_tot = total(&draw_vals);
        let sup_tot = total(&supply_vals);
        let row = make_step(
            V::Array(vec![V::number(before[0]), V::number(before[1])]),
            V::Array(vec![V::number(action[0]), V::number(action[1])]),
            V::Array(vec![V::number(after[0]), V::number(after[1])]),
            is_allowed,
            Some(&s_before),
            Some(&s_after),
            Some(&d_tot),
            Some(&sup_tot),
            Some(&bound),
            sort,
        );
        let bound_exceeded = row.flag("bound_exceeded");
        prev_after = Some(if is_allowed { after } else { before });
        trace.push(row);
        if !is_allowed || bound_exceeded {
            break;
        }
    }
    Ok(trace)
}

fn build_problem(
    bundle: &V,
    query: &BTreeMap<String, V>,
    run: Option<&V>,
) -> StepResult<BTreeMap<String, V>> {
    let sys = select_decl(bundle, query, "sys", &["system_id", "sys_id"])?;
    let obs = select_decl(bundle, query, "map", &["obs_map_id"])?;
    let mut p: BTreeMap<String, V> = BTreeMap::new();

    let mut relations_ns: BTreeMap<String, V> = BTreeMap::new();
    let mut predicates_ns: BTreeMap<String, V> = BTreeMap::new();

    if let Some(s) = sys {
        if let V::Object(sm) = s {
            for (k, v) in sm {
                p.insert(k.clone(), v.clone());
            }
        }
        if let Some(V::Object(cm)) = s.get("carrier") {
            for (k, v) in cm {
                p.insert(k.clone(), v.clone());
            }
        }
        for source in [s.get("carrier"), Some(s)] {
            if let Some(src) = source {
                if let Some(rel_v) = src.get("relations") {
                    let V::Object(rm) = rel_v else {
                        return Err(StepErr::invalid("relations must be a table namespace"));
                    };
                    for (name, table) in rm {
                        if let Some(existing) = relations_ns.get(name) {
                            if existing != table {
                                return Err(StepErr::invalid(format!("Conflicting table '{name}'")));
                            }
                        }
                        relations_ns.insert(name.clone(), table.clone());
                        p.insert(name.clone(), table.clone());
                    }
                }
                if let Some(pred_v) = src.get("predicates") {
                    let V::Object(pm) = pred_v else {
                        return Err(StepErr::invalid("predicates must be a table namespace"));
                    };
                    for (name, table) in pm {
                        if let Some(existing) = predicates_ns.get(name) {
                            if existing != table {
                                return Err(StepErr::invalid(format!("Conflicting table '{name}'")));
                            }
                        }
                        predicates_ns.insert(name.clone(), table.clone());
                        p.insert(name.clone(), table.clone());
                    }
                }
            }
        }
        if !relations_ns.is_empty() {
            p.insert("relations".into(), V::Object(relations_ns.clone()));
        }
        if !predicates_ns.is_empty() {
            p.insert("predicates".into(), V::Object(predicates_ns.clone()));
        }
    }

    if let Some(o) = obs {
        if o.str("map_kind") == Some("obs") {
            if let Some(mapping) = o.get("mapping") {
                if !matches!(mapping, V::Null) {
                    p.insert("obs".into(), mapping.clone());
                }
            }
        }
    }

    if let Some(r) = run {
        if let V::Object(rm) = r {
            for k in [
                "system_id",
                "pair_id",
                "obs_map_id",
                "horizon_T",
                "trajectory",
                "twin_trajectory",
                "monitor_spec",
                "premise_inventory",
                "declared_premises",
            ] {
                if let Some(v) = rm.get(k) {
                    if !matches!(v, V::Null) {
                        p.insert(k.into(), v.clone());
                    }
                }
            }
        }
    }

    // Determine schema from overlays
    let mut schema: Option<String> = None;
    for overlay in query_selector_maps(query) {
        for key in ["schema", "query_kind", "kind", "family"] {
            if let Some(v) = overlay.get(key) {
                let s = v
                    .string()
                    .map(norm_key)
                    .filter(|k| !k.is_empty())
                    .ok_or_else(|| StepErr::invalid("invalid query schema"))?;
                schema = Some(s);
            }
        }
        for (k, v) in overlay {
            if matches!(k.as_str(), "schema" | "kind" | "query_kind" | "family" | "problem" | "model") {
                continue;
            }
            let resolved = if k == "relation" {
                if let Some(name) = v.string() {
                    relations_ns
                        .get(name)
                        .cloned()
                        .ok_or_else(|| StepErr::invalid(format!("unknown declared relation reference '{name}'")))?
                } else {
                    v.clone()
                }
            } else if k == "summary" {
                if let Some(name) = v.string() {
                    if let Some(o) = obs {
                        if o.str("map_kind") == Some("obs")
                            && (o.str("id") == Some(name) || name == "obs")
                        {
                            o.get("mapping").cloned().unwrap_or_else(|| v.clone())
                        } else {
                            v.clone()
                        }
                    } else {
                        v.clone()
                    }
                } else {
                    v.clone()
                }
            } else {
                v.clone()
            };
            p.insert(k.clone(), resolved);
        }
    }

    if let Some(sc) = schema {
        p.insert("schema".into(), V::String(sc));
    } else if !p.contains_key("schema") {
        p.insert("schema".into(), V::from(""));
    }

    // Alias obs/summary/q
    if !p.contains_key("obs") {
        if let Some(v) = pick(&p, &["summary", "q"]).cloned() {
            p.insert("obs".into(), v);
        }
    }
    // Alias action_labels/actions
    if !p.contains_key("action_labels") {
        if let Some(V::Array(a)) = p.get("actions").cloned() {
            p.insert("action_labels".into(), V::Array(a));
        }
    }
    Ok(p)
}

fn clock_values(problem: &BTreeMap<String, V>) -> StepResult<[Rat; 5]> {
    let sort = validate_scale_sort(
        problem
            .get("scale_sort")
            .and_then(V::string)
            .unwrap_or("exactRational"),
    )?;
    let data = pick(problem, &["clocks", "clock", "C"]);
    let raw_vals: Vec<V> = match data {
        Some(V::Array(arr)) => arr.clone(),
        Some(V::Object(m)) => {
            let mut out = Vec::with_capacity(5);
            for k in CLOCK_KEYS {
                let tk = format!("tau_{k}");
                let gk = format!("τ_{k}");
                let v = m
                    .get(k)
                    .or_else(|| m.get(&tk))
                    .or_else(|| m.get(&gk))
                    .ok_or_else(|| StepErr::invalid("expected five clocks"))?;
                out.push(v.clone());
            }
            out
        }
        None => {
            let mut out = Vec::with_capacity(5);
            for k in CLOCK_KEYS {
                let tk = format!("tau_{k}");
                let gk = format!("τ_{k}");
                let v = problem
                    .get(k)
                    .or_else(|| problem.get(&tk))
                    .or_else(|| problem.get(&gk))
                    .ok_or_else(|| StepErr::invalid("expected five clocks"))?;
                out.push(v.clone());
            }
            out
        }
        _ => return Err(StepErr::invalid("expected five clocks")),
    };
    if raw_vals.len() != 5 {
        return Err(StepErr::invalid("expected five clocks"));
    }
    Ok([
        rat_from_nonneg(&raw_vals[0], sort)?,
        rat_from_nonneg(&raw_vals[1], sort)?,
        rat_from_nonneg(&raw_vals[2], sort)?,
        rat_from_nonneg(&raw_vals[3], sort)?,
        rat_from_nonneg(&raw_vals[4], sort)?,
    ])
}

fn observe_state(mapping: &V, state: usize) -> StepResult<V> {
    if mapping.string() == Some("identity") {
        return Ok(V::number(state));
    }
    if let V::Array(arr) = mapping {
        if state >= arr.len() {
            return Err(StepErr::reject(
                TAMPER_BOUNDS,
                format!("index {state} outside Fin {}", arr.len()),
            ));
        }
        return Ok(arr[state].clone());
    }
    if let V::Object(map) = mapping {
        let key = state.to_string();
        return map
            .get(&key)
            .cloned()
            .ok_or_else(|| StepErr::invalid(format!("State {state} absent from observation map")));
    }
    Err(StepErr::invalid("Expected an observation table or projection"))
}

enum GraphGuard {
    Const(bool),
    Set(BTreeSet<(usize, usize)>),
}

impl GraphGuard {
    fn is_allowed(&self, state: usize, action: usize) -> bool {
        match self {
            Self::Const(b) => *b,
            Self::Set(set) => set.contains(&(state, action)),
        }
    }
}

fn problem_size(problem: &BTreeMap<String, V>) -> StepResult<Option<usize>> {
    if let Some(val) = pick(problem, &["n", "n_states", "size"]) {
        if val.string() != Some("n") {
            let n = to_exact_int(val, "n")?;
            if n <= 0 {
                return Err(StepErr::invalid("graph requires a nonempty state carrier"));
            }
            let n_usize = bounded_usize(n, "graph carrier size", MAX_STEPPER_STATES)?;
            return Ok(Some(n_usize));
        }
    }
    for key in ["P", "obs", "states"] {
        if let Some(V::Array(arr)) = problem.get(key) {
            if arr.len() > MAX_STEPPER_STATES {
                return Err(StepErr::invalid(format!(
                    "graph carrier size {} exceeds maximum {MAX_STEPPER_STATES}",
                    arr.len()
                )));
            }
            return Ok(Some(arr.len()));
        }
    }
    if let Some(V::Array(live)) = problem.get("live") {
        if let Some(first) = live.first() {
            let row = first
                .array()
                .map_err(|_| StepErr::invalid("Expected array in live"))?;
            if row.len() > MAX_STEPPER_STATES {
                return Err(StepErr::invalid(format!(
                    "graph carrier size {} exceeds maximum {MAX_STEPPER_STATES}",
                    row.len()
                )));
            }
            return Ok(Some(row.len()));
        }
    }
    Ok(None)
}

fn graph_trace(
    problem: &BTreeMap<String, V>,
    query: &BTreeMap<String, V>,
    run: Option<&V>,
    limit: Option<usize>,
) -> StepResult<Vec<V>> {
    let n = problem_size(problem)?
        .filter(|&n| n > 0)
        .ok_or_else(|| StepErr::invalid("graph requires a nonempty state carrier"))?;
    if n == 1 {
        return Err(StepErr::reject(TAMPER_SINGLETON, "singleton graph"));
    }
    let initial = match pick(problem, &["s0", "initial_state", "initial"]) {
        Some(v) => check_index(v, n)?,
        None => 0,
    };
    let mut actions: Option<usize> = match pick(problem, &["n_actions", "action_count"]) {
        Some(v) => {
            let cnt = to_exact_int(v, "actions")?;
            if cnt < 0 {
                return Err(StepErr::invalid("action count must be nonnegative"));
            }
            Some(bounded_usize(cnt, "action count", MAX_STEPPER_INPUTS)?)
        }
        None => None,
    };
    let mut labels: Vec<String> = Vec::new();
    if let Some(lv) = problem.get("action_labels") {
        let arr = lv
            .array()
            .map_err(|_| StepErr::invalid("action_labels must be an array"))?;
        if arr.len() > MAX_STEPPER_INPUTS {
            return Err(StepErr::invalid(format!(
                "action_labels count {} exceeds maximum {MAX_STEPPER_INPUTS}",
                arr.len()
            )));
        }
        let mut seen = BTreeSet::new();
        for item in arr {
            let s = item
                .string()
                .ok_or_else(|| StepErr::invalid("action_labels must contain strings"))?;
            if !seen.insert(s) {
                return Err(StepErr::invalid("inconsistent action carrier"));
            }
            labels.push(s.into());
        }
        if let Some(cnt) = actions {
            if !labels.is_empty() && labels.len() != cnt {
                return Err(StepErr::invalid("inconsistent action carrier"));
            }
        }
        if !labels.is_empty() {
            actions = Some(labels.len());
        }
    }

    let raw_edges = pick(problem, &["steps", "step", "edges", "relation", "R"])
        .ok_or_else(|| StepErr::invalid("Graph missing step relation"))?;
    let edges_v = if let Some(rel_name) = raw_edges.string() {
        problem
            .get("relations")
            .and_then(|r| r.get(rel_name))
            .ok_or_else(|| StepErr::invalid(format!("Unknown relation '{rel_name}'")))?
    } else {
        raw_edges
    };
    let edge_rows = edges_v
        .array()
        .map_err(|_| StepErr::invalid("Expected array for graph edges"))?;
    let mut steps_set: BTreeSet<(usize, usize, usize)> = BTreeSet::new();
    for row in edge_rows {
        steps_set.insert(parse_step_triple(row, n, actions, &labels)?);
    }
    if n > MAX_STEPPER_STATES {
        return Err(StepErr::invalid(format!(
            "graph carrier size {n} exceeds maximum {MAX_STEPPER_STATES}"
        )));
    }
    let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
    for &(s, a, t) in &steps_set {
        adj[s].push((a, t));
    }

    let sort = validate_scale_sort(
        problem
            .get("scale_sort")
            .and_then(V::string)
            .unwrap_or("natOrderedScale"),
    )?;
    let bound = match problem.get("bound_R") {
        None | Some(V::Null) => None,
        Some(v) => Some(rat_from_nonneg(v, sort)?),
    };
    let storage: Option<Vec<Rat>> = match problem.get("storage") {
        None | Some(V::Null) => None,
        Some(sv) => {
            let arr = sv
                .array()
                .map_err(|_| StepErr::invalid("storage must be an array"))?;
            if arr.len() != n {
                return Err(StepErr::invalid("Incomplete storage table"));
            }
            let mut tbl = Vec::with_capacity(n);
            for item in arr {
                tbl.push(rat_from_nonneg(item, sort)?);
            }
            Some(tbl)
        }
    };
    if storage.is_none() && bound.is_some() {
        return Err(StepErr::invalid("A storage bound requires a storage table"));
    }

    let action_index = |v: &V| -> StepResult<usize> {
        if let Some(s) = v.string() {
            if let Some(pos) = labels.iter().position(|l| l == s) {
                return Ok(pos);
            }
        }
        let i = to_exact_int(v, "action")?;
        if i < 0 {
            return Err(StepErr::invalid("action must be nonnegative"));
        }
        let idx = u32::try_from(i)
            .ok()
            .and_then(|u| usize::try_from(u).ok())
            .ok_or_else(|| StepErr::invalid("action index out of range"))?;
        Ok(idx)
    };

    let guard = match problem.get("allowed") {
        None => GraphGuard::Const(true),
        Some(V::Bool(b)) => GraphGuard::Const(*b),
        Some(V::Object(_)) => {
            let g_obj = problem.get("allowed").unwrap();
            let name = g_obj.str("guard").unwrap_or("all");
            if name == "none" {
                GraphGuard::Const(false)
            } else if name == "all" {
                if let Some(sv) = g_obj.get("steps") {
                    let arr = sv
                        .array()
                        .map_err(|_| StepErr::invalid("Guard steps must be an array"))?;
                    let mut set = BTreeSet::new();
                    for r in arr {
                        if require_bool_default(r, "allowed", true)? {
                            let s = check_index(
                                r.get("before")
                                    .ok_or_else(|| StepErr::invalid("Guard step missing before"))?,
                                n,
                            )?;
                            let a = action_index(
                                r.get("action")
                                    .ok_or_else(|| StepErr::invalid("Guard step missing action"))?,
                            )?;
                            set.insert((s, a));
                        }
                    }
                    GraphGuard::Set(set)
                } else {
                    GraphGuard::Const(true)
                }
            } else {
                return Err(StepErr::invalid("Unknown process guard"));
            }
        }
        _ => return Err(StepErr::invalid("Expected a Boolean or a process guard")),
    };

    let requests: Vec<(V, Option<V>, V)> = match requested_steps(run, query)? {
        Some(reqs) => reqs,
        None => {
            let mut walked = Vec::new();
            let mut state = initial;
            let steps_n = limit.unwrap_or(1);
            if steps_n > MAX_STEPPER_STEPS {
                return Err(StepErr::invalid(format!(
                    "steps {steps_n} exceeds maximum {MAX_STEPPER_STEPS}"
                )));
            }
            for _ in 0..steps_n {
                if adj[state].is_empty() {
                    break;
                }
                let &(act, target) = adj[state]
                    .iter()
                    .find(|&&(a, _)| guard.is_allowed(state, a))
                    .unwrap_or(&adj[state][0]);
                walked.push((V::number(state), Some(V::number(act)), V::number(target)));
                state = target;
            }
            walked
        }
    };

    let obs_map = problem.get("obs");
    let mut trace: Vec<V> = Vec::new();
    let mut prev_after: Option<usize> = None;

    for (before_raw, action_opt, after_raw) in requests {
        if limit.is_some_and(|lim| trace.len() >= lim) {
            break;
        }
        let before = check_index(&before_raw, n)?;
        let after = check_index(&after_raw, n)?;
        if prev_after.is_some_and(|p| p != before) {
            return Err(StepErr::invalid("Discontinuous trajectory"));
        }
        let matching_actions: Vec<usize> = adj[before]
            .iter()
            .filter_map(|&(a, t)| if t == after { Some(a) } else { None })
            .collect();
        let action = match action_opt {
            None => {
                if matching_actions.is_empty() {
                    return Err(StepErr::invalid("Requested action outside step relation"));
                }
                *matching_actions
                    .iter()
                    .find(|&&a| guard.is_allowed(before, a))
                    .unwrap_or(&matching_actions[0])
            }
            Some(act_raw) => action_index(&act_raw)?,
        };
        if !matching_actions.contains(&action) {
            return Err(StepErr::invalid("Requested action outside step relation"));
        }
        let is_allowed = guard.is_allowed(before, action);
        let s_before = storage.as_ref().map(|s| &s[before]);
        let s_after = storage.as_ref().map(|s| &s[after]);
        let mut row = make_step(
            V::number(before),
            V::number(action),
            V::number(after),
            is_allowed,
            s_before,
            s_after,
            None,
            None,
            bound.as_ref(),
            sort,
        );
        let effective_after = if is_allowed { after } else { before };
        if let Some(obs) = obs_map {
            row.insert("obs_before", observe_state(obs, before)?);
            row.insert("obs_after", observe_state(obs, effective_after)?);
        }
        let bound_exceeded = row.flag("bound_exceeded");
        prev_after = Some(effective_after);
        trace.push(row);
        if !is_allowed || bound_exceeded {
            break;
        }
    }
    Ok(trace)
}

fn execute_inner(input: &V) -> StepResult<V> {
    if !matches!(input, V::Object(_)) {
        return Err(StepErr::invalid("Expected a PRC bundle object"));
    }
    if let Some(forged) = find_forged_certification(input) {
        return Err(StepErr::reject(
            TAMPER_FORGED_CERTIFICATION,
            format!(
                "Forged overall_certification {}; must be '{}'",
                crate::json::stringify(forged),
                ANTI_GREEN_LIGHT_CERTIFICATION
            ),
        ));
    }

    let (bundle, steps_val) = match (input.get("bundle"), input.get("declarations")) {
        (Some(b @ V::Object(_)), None) => (b, input.get("steps")),
        _ => (input, input.get("steps")),
    };

    static_check_bundle(bundle)?;

    let limit: Option<usize> = match steps_val {
        None | Some(V::Null) => None,
        Some(v) => {
            let n = to_exact_int(v, "steps")?;
            if n < 0 {
                return Err(StepErr::invalid("steps must be nonnegative"));
            }
            Some(bounded_usize(n, "steps", MAX_STEPPER_STEPS)?)
        }
    };

    let mut query: BTreeMap<String, V> = match bundle.get("query") {
        None | Some(V::Null) => BTreeMap::new(),
        Some(V::Object(m)) => m.clone(),
        _ => return Err(StepErr::invalid("query must be an object")),
    };

    let run = select_decl(bundle, &query, "run_monitor", &["run_id", "monitor_id"])?;
    if let Some(r) = run {
        for key in ["pair_id", "system_id", "obs_map_id"] {
            if let Some(selected) = r.str(key).filter(|s| !s.is_empty()) {
                if let Some(existing) = query.get(key).filter(|v| !matches!(v, V::Null)) {
                    if existing.string() != Some(selected) {
                        return Err(StepErr::invalid(format!(
                            "Conflicting {key} for run '{}'",
                            r.str("id").unwrap_or("")
                        )));
                    }
                }
                query.insert(key.into(), V::from(selected));
            }
        }
    }

    let pair = if query.contains_key("pair_id") || !query.contains_key("system_id") {
        select_decl(bundle, &query, "pair", &["pair_id"])?
    } else {
        None
    };

    let trace = if let Some(pair_decl) = pair {
        pair_trace(pair_decl, bundle, &query, run, limit)?
    } else {
        let problem = build_problem(bundle, &query, run)?;
        let schema = problem.get("schema").and_then(V::string).unwrap_or("");
        let is_clocks = matches!(schema, "competingclocks" | "clocks")
            || problem.contains_key("clocks")
            || problem.contains_key("clock");
        if is_clocks {
            let [detect, switch, d1, d2, d3] = clock_values(&problem)?;
            let elapsed = detect.add(&switch);
            let min_deadline = d1.min(d2).min(d3);
            let zero = Rat::zero();
            let mut row = make_step(
                V::number(0),
                V::from("detect_and_switch"),
                rat_to_json(&elapsed),
                true,
                Some(&zero),
                Some(&elapsed),
                None,
                None,
                Some(&min_deadline),
                "natOrderedScale",
            );
            row.insert("bound_exceeded", V::Bool(elapsed >= min_deadline));
            row.insert("bound_strict", V::Bool(true));
            if limit == Some(0) { Vec::new() } else { vec![row] }
        } else {
            graph_trace(&problem, &query, run, limit)?
        }
    };

    let bound_exceeded = trace
        .last()
        .is_some_and(|row| row.flag("bound_exceeded"));
    let verdict = if bound_exceeded {
        VERDICT_OBSTRUCTED
    } else {
        VERDICT_WITNESS_FOUND
    };

    let mut trajectory: Vec<V> = Vec::new();
    if let Some(first) = trace.first() {
        let initial_state = first.get("state_before").cloned().unwrap_or(V::Null);
        trajectory.push(V::object(&[("state", initial_state)]));
        for row in &trace {
            if row.flag("allowed") {
                if let Some(last_node) = trajectory.last_mut() {
                    last_node.insert("action", row.get("action").cloned().unwrap_or(V::Null));
                }
                trajectory.push(V::object(&[(
                    "state",
                    row.get("state_after").cloned().unwrap_or(V::Null),
                )]));
            }
        }
    } else if let Some(r) = run {
        if let Some(first_row) = r.list("trajectory").first() {
            trajectory.push(V::object(&[(
                "state",
                first_row.get("state").cloned().unwrap_or(V::Null),
            )]));
        }
    }

    let steps_executed = trace.iter().filter(|row| row.flag("allowed")).count();
    let last_fields: Option<Vec<(String, V)>> = match trace.last() {
        Some(V::Object(last_map)) => Some(
            last_map
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect(),
        ),
        _ => None,
    };

    let mut result = V::object(&[
        ("verdict", V::from(verdict)),
        ("exit_code", V::number(verdict_exit_code(verdict))),
        ("trace", V::Array(trace)),
        ("trajectory", V::Array(trajectory)),
        ("steps_executed", V::number(steps_executed)),
    ]);

    if let Some(fields) = last_fields {
        for (k, v) in fields {
            result.insert(&k, v);
        }
    } else {
        result.insert("bound_exceeded", V::Bool(false));
    }

    result.insert("overall_certification", V::from(ANTI_GREEN_LIGHT_CERTIFICATION));
    Ok(result)
}

/// Entrypoint for `daoli-core-wasm` op 7. Never panics; always emits
/// `verdict`, `exit_code`, and `overall_certification: "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
pub fn execute(input: &V) -> V {
    match execute_inner(input) {
        Ok(v) => v,
        Err(err) => V::object(&[
            ("verdict", V::from(err.verdict)),
            ("exit_code", V::number(verdict_exit_code(err.verdict))),
            ("reason", V::String(err.reason)),
            ("overall_certification", V::from(ANTI_GREEN_LIGHT_CERTIFICATION)),
        ]),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json;

    const G17_RUN: &str = r#"{
      "case_id": "G17",
      "sub_id": "G17.b_run_replay",
      "stage": "run",
      "declarations": [
        {
          "kind": "sys", "id": "D1",
          "carrier": {"kind": "Fin", "n": 3},
          "scale_sort": "natOrderedScale",
          "storage": [0, 1, 2],
          "relations": {"step": [[1, 0, 1], [1, 1, 2]]},
          "n_inputs": 2, "n_outputs": 1,
          "out": [[0, 0], [0, 0], [0, 0]],
          "draw": [[1], [2]], "supply": [[1], [1]]
        },
        {
          "kind": "sys", "id": "D2",
          "carrier": {"kind": "Fin", "n": 3},
          "scale_sort": "natOrderedScale",
          "storage": [0, 1, 2],
          "relations": {"step": [[1, 0, 1]]},
          "n_inputs": 1, "n_outputs": 1,
          "out": [[0], [0], [0]],
          "draw": [[1]], "supply": [[1]]
        },
        {
          "kind": "pair", "id": "D12",
          "left_sys": "D1", "right_sys": "D2",
          "scale_sort": "natOrderedScale",
          "bound_R": 2,
          "allowed": {
            "guard": "all",
            "steps": [{"before": [1, 1], "action": [1, 0], "after": [2, 1]}]
          }
        },
        {
          "kind": "run_monitor", "id": "replay", "pair_id": "D12", "horizon_T": 1,
          "trajectory": [
            {"t": 0, "state": [1, 1], "action": [1, 0]},
            {"t": 1, "state": [2, 1]}
          ]
        }
      ],
      "query": {"kind": "coupled_pair", "pair_id": "D12", "run_id": "replay", "before": [1, 1], "action": [1, 0], "after": [2, 1]}
    }"#;

    #[test]
    fn pair_crosses_bound_and_steps_limits() {
        let v = json::parse(G17_RUN).unwrap();
        let rep = execute(&v);
        assert_eq!(rep.str("verdict"), Some("OBSTRUCTED"));
        assert_eq!(rep.get("exit_code"), Some(&V::number(3)));
        assert_eq!(rep.get("storage_before"), Some(&V::number(2)));
        assert_eq!(rep.get("storage_after"), Some(&V::number(3)));
        assert_eq!(rep.get("bound_R"), Some(&V::number(2)));
        assert_eq!(rep.get("steps_executed"), Some(&V::number(1)));
        assert_eq!(rep.str("overall_certification"), Some(ANTI_GREEN_LIGHT_CERTIFICATION));

        // steps == 0 -> WITNESS_FOUND with steps_executed: 0
        let mut zero_v = v.clone();
        zero_v.insert("steps", V::number(0));
        let rep0 = execute(&zero_v);
        assert_eq!(rep0.str("verdict"), Some("WITNESS_FOUND"));
        assert_eq!(rep0.get("exit_code"), Some(&V::number(0)));
        assert_eq!(rep0.get("steps_executed"), Some(&V::number(0)));
        assert_eq!(rep0.list("trajectory").len(), 1);

        // steps == -1 -> INVALID_INPUT
        let mut neg_v = v.clone();
        neg_v.insert("steps", V::Number("-1".into()));
        let rep_neg = execute(&neg_v);
        assert_eq!(rep_neg.str("verdict"), Some("INVALID_INPUT"));
        assert_eq!(rep_neg.get("exit_code"), Some(&V::number(2)));
        assert_eq!(rep_neg.str("overall_certification"), Some(ANTI_GREEN_LIGHT_CERTIFICATION));
    }

    #[test]
    fn pair_exact_rational_and_blocked() {
        let mut v = json::parse(G17_RUN).unwrap();
        if let V::Object(ref mut m) = v {
            if let Some(V::Array(ref mut decls)) = m.get_mut("declarations") {
                decls[2].insert("scale_sort", V::from("exactRational"));
                decls[2].insert("weights", V::Array(vec![V::from("1/10"), V::from("1/5")]));
                decls[2].insert("bound_R", V::from("3/10"));
            }
        }
        let rep = execute(&v);
        assert_eq!(rep.str("verdict"), Some("OBSTRUCTED"));
        assert_eq!(rep.str("storage_before"), Some("3/10"));
        assert_eq!(rep.str("storage_after"), Some("2/5"));
        assert_eq!(rep.str("bound_R"), Some("3/10"));

        let mut blocked = json::parse(G17_RUN).unwrap();
        if let V::Object(ref mut m) = blocked {
            if let Some(V::Array(ref mut decls)) = m.get_mut("declarations") {
                if let V::Object(ref mut pair_m) = decls[2] {
                    if let Some(V::Object(ref mut allow_m)) = pair_m.get_mut("allowed") {
                        if let Some(V::Array(ref mut steps)) = allow_m.get_mut("steps") {
                            steps[0].insert("allowed", V::Bool(false));
                        }
                    }
                }
            }
        }
        let b_rep = execute(&blocked);
        assert_eq!(b_rep.str("verdict"), Some("WITNESS_FOUND"));
        assert_eq!(b_rep.get("allowed"), Some(&V::Bool(false)));
        assert_eq!(b_rep.get("steps_executed"), Some(&V::number(0)));
        assert_eq!(b_rep.get("draw"), Some(&V::number(0)));
        assert_eq!(b_rep.get("supply"), Some(&V::number(0)));
        assert_eq!(b_rep.get("storage_after"), Some(&V::number(2)));
    }

    #[test]
    fn competing_clocks_strict_deadline() {
        for (deadline, expected) in [(3usize, "OBSTRUCTED"), (4, "OBSTRUCTED"), (5, "WITNESS_FOUND")] {
            let s = format!(
                r#"{{"declarations":[{{"kind":"sys","id":"C","carrier":{{"kind":"CompetingClocks"}},"scale_sort":"natOrderedScale","clocks":[2,2,6,{deadline},7]}}],"query":{{"kind":"competing_clocks","system_id":"C"}}}}"#
            );
            let rep = execute(&json::parse(&s).unwrap());
            assert_eq!(rep.str("verdict"), Some(expected));
            assert_eq!(rep.str("action"), Some("detect_and_switch"));
            assert_eq!(rep.get("state_after"), Some(&V::number(4)));
            assert_eq!(rep.get("bound_R"), Some(&V::number(deadline)));
            assert_eq!(rep.get("bound_strict"), Some(&V::Bool(true)));
        }
    }

    #[test]
    fn graph_trace_obs_and_rational_breach() {
        let s = r#"{
          "declarations": [
            {"kind":"sys","id":"S","carrier":{"kind":"Fin","n":3},"scale_sort":"exactRational","storage":[0,"3/2","5/2"],"bound_R":2,"initial":0,"relations":{"step":[[0,0,0],[0,1,1],[1,0,1],[1,1,2]]}},
            {"kind":"map","id":"obs","map_kind":"obs","source":"S","target":"Obs","mapping":[0,1,2]},
            {"kind":"run_monitor","id":"m","system_id":"S","obs_map_id":"obs","trajectory":[{"t":0,"state":0,"action":0},{"t":1,"state":0,"action":1},{"t":2,"state":1,"action":0},{"t":3,"state":1,"action":1},{"t":4,"state":2}]}
          ],
          "query": {"kind":"monitor","system_id":"S","obs_map_id":"obs","monitor_id":"m"}
        }"#;
        let rep = execute(&json::parse(s).unwrap());
        assert_eq!(rep.str("verdict"), Some("OBSTRUCTED"));
        assert_eq!(rep.get("exit_code"), Some(&V::number(3)));
        assert_eq!(rep.get("steps_executed"), Some(&V::number(4)));
        assert_eq!(rep.str("storage_after"), Some("5/2"));
        assert_eq!(rep.get("obs_before"), Some(&V::number(1)));
        assert_eq!(rep.get("obs_after"), Some(&V::number(2)));
        assert_eq!(rep.list("trajectory").len(), 5);
    }

    #[test]
    fn tamper_forged_certification_and_compile_error() {
        let mut forged = json::parse(G17_RUN).unwrap();
        forged.insert("overall_certification", V::from("CERTIFIED_SAFE"));
        let rep = execute(&forged);
        assert_eq!(rep.str("verdict"), Some(TAMPER_FORGED_CERTIFICATION));
        assert_eq!(rep.get("exit_code"), Some(&V::number(4)));
        assert_eq!(rep.str("overall_certification"), Some(ANTI_GREEN_LIGHT_CERTIFICATION));

        let bad_s1 = json::parse(r#"{"declarations":[{"kind":"law","id":"L","stratum":"S1/0ax","V_set":["V"]}]}"#).unwrap();
        let rep_bad = execute(&bad_s1);
        assert_eq!(rep_bad.str("verdict"), Some("COMPILE_ERROR:TAINT_ERASURE"));
        assert_eq!(rep_bad.get("exit_code"), Some(&V::number(4)));
        assert_eq!(rep_bad.str("overall_certification"), Some(ANTI_GREEN_LIGHT_CERTIFICATION));
    }

    #[test]
    fn rejects_u32_wraparound_index_action_and_steps() {
        // 1. index = 2^32 (4294967296) must return TAMPER_BOUNDS, never wrap to 0 on wasm32.
        let bad_graph_init = json::parse(
            r#"{"declarations":[{"kind":"sys","id":"S","carrier":{"kind":"Fin","n":3},"initial":4294967296,"relations":{"step":[[0,0,1]]}}],"query":{"kind":"monitor","system_id":"S"}}"#,
        )
        .unwrap();
        let rep = execute(&bad_graph_init);
        assert_eq!(rep.str("verdict"), Some(TAMPER_BOUNDS));
        assert_eq!(rep.get("exit_code"), Some(&V::number(4)));

        let bad_graph_edge_src = json::parse(
            r#"{"declarations":[{"kind":"sys","id":"S","carrier":{"kind":"Fin","n":3},"initial":0,"relations":{"step":[[4294967296,0,1]]}}],"query":{"kind":"monitor","system_id":"S"}}"#,
        )
        .unwrap();
        let rep = execute(&bad_graph_edge_src);
        assert_eq!(rep.str("verdict"), Some(TAMPER_BOUNDS));
        assert_eq!(rep.get("exit_code"), Some(&V::number(4)));

        // 2. action = 2^32 (4294967296) must return TAMPER_BOUNDS in parse_step_triple (with and without n_actions).
        let bad_action_bounded = json::parse(
            r#"{"declarations":[{"kind":"sys","id":"S","carrier":{"kind":"Fin","n":3},"n_actions":2,"initial":0,"relations":{"step":[[0,4294967296,1]]}}],"query":{"kind":"monitor","system_id":"S"}}"#,
        )
        .unwrap();
        let rep = execute(&bad_action_bounded);
        assert_eq!(rep.str("verdict"), Some(TAMPER_BOUNDS));
        assert_eq!(rep.get("exit_code"), Some(&V::number(4)));

        let bad_action_unbounded = json::parse(
            r#"{"declarations":[{"kind":"sys","id":"S","carrier":{"kind":"Fin","n":3},"initial":0,"relations":{"step":[[0,4294967296,1]]}}],"query":{"kind":"monitor","system_id":"S"}}"#,
        )
        .unwrap();
        let rep = execute(&bad_action_unbounded);
        assert_eq!(rep.str("verdict"), Some(TAMPER_BOUNDS));
        assert_eq!(rep.get("exit_code"), Some(&V::number(4)));

        // 3. action = 2^32 in graph trajectory action_index must return INVALID_INPUT, never wrap to 0.
        let bad_traj_action = json::parse(
            r#"{"declarations":[{"kind":"sys","id":"S","carrier":{"kind":"Fin","n":3},"initial":0,"relations":{"step":[[0,0,1]]}},{"kind":"run_monitor","id":"m","system_id":"S","trajectory":[{"t":0,"state":0,"action":4294967296},{"t":1,"state":1}]}],"query":{"kind":"monitor","system_id":"S","monitor_id":"m"}}"#,
        )
        .unwrap();
        let rep = execute(&bad_traj_action);
        assert_eq!(rep.str("verdict"), Some("INVALID_INPUT"));
        assert_eq!(rep.get("exit_code"), Some(&V::number(2)));

        // 4. steps = 2^32 (4294967296) on an OBSTRUCTED bundle must return INVALID_INPUT, never wrap to 0 -> WITNESS_FOUND.
        let mut wrap_steps = json::parse(G17_RUN).unwrap();
        wrap_steps.insert("steps", V::Number("4294967296".into()));
        let rep = execute(&wrap_steps);
        assert_eq!(rep.str("verdict"), Some("INVALID_INPUT"));
        assert_eq!(rep.get("exit_code"), Some(&V::number(2)));
        assert_eq!(rep.str("overall_certification"), Some(ANTI_GREEN_LIGHT_CERTIFICATION));
    }

    #[test]
    fn rejects_unbounded_allocations_and_steps() {
        // Huge graph n (would OOM vec![Vec::new(); n] without bound).
        for bad_n in ["2000000000", "4294967296", "4294967299", "4097"] {
            let s = format!(
                r#"{{"declarations":[{{"kind":"sys","id":"S","carrier":{{"kind":"Fin","n":{bad_n}}},"initial":0,"relations":{{"step":[[0,0,1]]}}}}],"query":{{"kind":"monitor","system_id":"S"}}}}"#
            );
            let rep = execute(&json::parse(&s).unwrap());
            assert_eq!(rep.str("verdict"), Some("INVALID_INPUT"), "n={bad_n}");
            assert_eq!(rep.get("exit_code"), Some(&V::number(2)), "n={bad_n}");
        }

        // Huge component n / n_inputs / n_outputs (would OOM vec![ny; nu] without bound).
        let huge_inputs = json::parse(
            r#"{"declarations":[
              {"kind":"sys","id":"D1","carrier":{"kind":"Fin","n":2},"scale_sort":"natOrderedScale","storage":[0,1],"relations":{"step":[[0,0,1]]},"n_inputs":2000000000,"n_outputs":1,"out":[[0],[0]],"draw":[[1]],"supply":[[1]]},
              {"kind":"sys","id":"D2","carrier":{"kind":"Fin","n":2},"scale_sort":"natOrderedScale","storage":[0,1],"relations":{"step":[[0,0,1]]},"n_inputs":1,"n_outputs":1,"out":[[0],[0]],"draw":[[1]],"supply":[[1]]},
              {"kind":"pair","id":"P","left_sys":"D1","right_sys":"D2","scale_sort":"natOrderedScale","bound_R":2,"allowed":{"guard":"all","steps":[]}}
            ],"query":{"kind":"coupled_pair","pair_id":"P"}}"#,
        )
        .unwrap();
        let rep = execute(&huge_inputs);
        assert_eq!(rep.str("verdict"), Some("INVALID_INPUT"));
        assert_eq!(rep.get("exit_code"), Some(&V::number(2)));

        let huge_outputs = json::parse(
            r#"{"declarations":[
              {"kind":"sys","id":"D1","carrier":{"kind":"Fin","n":2},"scale_sort":"natOrderedScale","storage":[0,1],"relations":{"step":[[0,0,1]]},"n_inputs":1,"n_outputs":2000000000,"out":[[0],[0]],"draw":[[1]],"supply":[[1]]},
              {"kind":"sys","id":"D2","carrier":{"kind":"Fin","n":2},"scale_sort":"natOrderedScale","storage":[0,1],"relations":{"step":[[0,0,1]]},"n_inputs":1,"n_outputs":1,"out":[[0],[0]],"draw":[[1]],"supply":[[1]]},
              {"kind":"pair","id":"P","left_sys":"D1","right_sys":"D2","scale_sort":"natOrderedScale","bound_R":2,"allowed":{"guard":"all","steps":[]}}
            ],"query":{"kind":"coupled_pair","pair_id":"P"}}"#,
        )
        .unwrap();
        let rep = execute(&huge_outputs);
        assert_eq!(rep.str("verdict"), Some("INVALID_INPUT"));
        assert_eq!(rep.get("exit_code"), Some(&V::number(2)));

        // Huge steps on a cycle (would hang/OOM without MAX_STEPPER_STEPS cap).
        let huge_steps_cycle = json::parse(&format!(
            r#"{{"steps":{},"declarations":[{{"kind":"sys","id":"S","carrier":{{"kind":"Fin","n":2}},"initial":0,"relations":{{"step":[[0,0,1],[1,0,0]]}}}}],"query":{{"kind":"monitor","system_id":"S"}}}}"#,
            MAX_STEPPER_STEPS + 1
        ))
        .unwrap();
        let rep = execute(&huge_steps_cycle);
        assert_eq!(rep.str("verdict"), Some("INVALID_INPUT"));
        assert_eq!(rep.get("exit_code"), Some(&V::number(2)));

        let huge_n_actions = json::parse(
            r#"{"declarations":[{"kind":"sys","id":"S","carrier":{"kind":"Fin","n":2},"n_actions":2000000000,"initial":0,"relations":{"step":[[0,0,1]]}}],"query":{"kind":"monitor","system_id":"S"}}"#,
        )
        .unwrap();
        let rep = execute(&huge_n_actions);
        assert_eq!(rep.str("verdict"), Some("INVALID_INPUT"));
        assert_eq!(rep.get("exit_code"), Some(&V::number(2)));
    }
}
