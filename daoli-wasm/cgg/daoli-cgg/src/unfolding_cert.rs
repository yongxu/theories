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

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{
    encode_dcert, export_env_to_lean4, verify_dcert_against_goal_bundle, CertBundle, CtorInput,
    DeclInput, InductiveInput, KernelBudget, Level, RoleSlot as KRole, TaintEffect, Term,
    Totality,
};

use crate::ir::{Diagnostic, Stratum};
use crate::json::Value;
use crate::lower_ucic::{
    cgg_prelude_decls, CONST_CLOSED, CONST_EQ, CONST_EQ_REC, CONST_EQ_REFL,
};
use crate::wire_v1::{
    OVERALL_CERTIFICATION, ROLE_RETRACTION, STATUS_KERNEL_REJECTED, STATUS_REJECTED_FW2,
    STATUS_REJECTED_READING_U, STATUS_UNMAPPED, WIRE_SCHEMA_VERSION,
};

pub const MAX_CGG_UNFOLDING_NODES: usize = 64;
pub const MAX_CGG_COUPLINGS: usize = 128;
pub const MAX_CGG_TRAJECTORY_EDGES: usize = 256;
const MAX_RATIONAL_DIGITS: usize = 4096;

pub const STATUS_FINITE_MODEL_PROVED: &str = "FINITE_MODEL_PROPERTY_PROVED";
pub const STATUS_NORMATIVE_OFFER_UNANCHORED: &str = "NORMATIVE_OFFER_UNANCHORED";
pub const STATUS_WALL_UNDECIDABLE: &str = "WALL_UNDECIDABLE_DELEGATE";
pub const STATUS_REJECTED_COUPLED_LOCUS: &str = "REJECTED_COUPLED_LOCUS";
pub const STATUS_REJECTED_BACKACTION: &str = "REJECTED_BACKACTION_PRESENT";

const UNMAPPED_MARKERS: [&str; 3] = ["依然未知", "unmapped_yet", "UNMAPPED_YET"];

const ALL_THEOREMS: [&str; 4] = [
    "thm_unfolding_step",
    "thm_uncoupled_invariance",
    "thm_conditional_non_disturbance",
    "thm_open_future_or_capture",
];

// ---------------------------------------------------------------------------
// Parsing & Validation
// ---------------------------------------------------------------------------

fn syntax(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::err("E-CGG-SYNTAX", msg)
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

fn is_true(v: Option<&Value>) -> bool {
    v.and_then(|x| x.as_bool()) == Some(true)
}

fn is_unmapped_marker(s: &str) -> bool {
    UNMAPPED_MARKERS.contains(&s)
}

fn all_digits(s: &str) -> bool {
    !s.is_empty() && s.len() <= MAX_RATIONAL_DIGITS && s.bytes().all(|b| b.is_ascii_digit())
}

fn is_exact_rational(s: &str) -> bool {
    let Some((num, den)) = s.split_once('/') else {
        return false;
    };
    let num_digits = num.strip_prefix('-').unwrap_or(num);
    all_digits(num_digits) && all_digits(den) && den.bytes().any(|b| b != b'0')
}

fn looks_rational(s: &str) -> bool {
    s.contains('/')
        && s.bytes().any(|b| b.is_ascii_digit())
        && s.bytes()
            .all(|b| b.is_ascii_digit() || b == b'-' || b == b'/')
}

fn validate_exact_datum(v: &Value, path: &str, unmapped: &mut Vec<String>) -> Result<(), Diagnostic> {
    match v {
        Value::Null | Value::Bool(_) | Value::Int(_) => Ok(()),
        Value::String(s) => {
            if looks_rational(s) && !is_exact_rational(s) {
                return Err(syntax(format!(
                    "`{path}` = `{s}` is not an exact \"p/q\" rational (q > 0)"
                )));
            }
            if is_unmapped_marker(s) {
                push_unique(unmapped, String::from(path));
            }
            Ok(())
        }
        Value::Array(arr) => {
            for (i, item) in arr.iter().enumerate() {
                validate_exact_datum(item, &format!("{path}[{i}]"), unmapped)?;
            }
            Ok(())
        }
        Value::Object(map) => {
            for (k, item) in map.iter() {
                if is_unmapped_marker(k) {
                    push_unique(unmapped, format!("{path}.{k}"));
                }
                validate_exact_datum(item, &format!("{path}.{k}"), unmapped)?;
            }
            Ok(())
        }
    }
}

fn push_unique(items: &mut Vec<String>, s: String) {
    if !items.contains(&s) {
        items.push(s);
    }
}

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

fn parse_string_list(v: &Value, key: &str) -> Result<Vec<String>, Diagnostic> {
    match v.get(key) {
        None | Some(Value::Null) => Ok(Vec::new()),
        Some(Value::Array(arr)) => {
            let mut out = Vec::with_capacity(arr.len());
            for (i, x) in arr.iter().enumerate() {
                let s = x
                    .as_str()
                    .ok_or_else(|| syntax(format!("`{key}[{i}]` must be a string")))?;
                out.push(String::from(s));
            }
            Ok(out)
        }
        Some(_) => Err(syntax(format!("`{key}` must be an array of strings"))),
    }
}

struct ParsedLocus {
    id: String,
    #[allow(dead_code)]
    kind: String,
}

struct ParsedCoupling {
    observer: String,
    observed: String,
    has_disturbance: bool,
}

struct ParsedStep {
    #[allow(dead_code)]
    verb: String,
    preconditions_hold: bool,
    expected_step_admissible: bool,
    mutated_loci: Vec<String>,
    observed_locus: String,
    coupled_loci: Vec<String>,
    causal_edges: Vec<(String, String)>,
}

struct ParsedTrajectory {
    nodes: Vec<String>,
    initial: Option<String>,
    transitions: Vec<(String, String)>,
    viable_nodes: Vec<String>,
    captured_basin: Vec<String>,
}

struct ParsedBundle {
    stratum: Stratum,
    export_lean: bool,
    lean_anchors: Vec<String>,
    verb_schema_forbidden_anchors: Option<(Stratum, String)>,
    unmapped_slots: Vec<String>,
    unbounded: bool,
    claim_non_disturbance: bool,
    theorem_targets: Vec<String>,
    loci: Vec<ParsedLocus>,
    couplings: Vec<ParsedCoupling>,
    step: ParsedStep,
    trajectory: ParsedTrajectory,
}

fn parse_kv_pairs_or_object(
    v: Option<&Value>,
    path: &str,
    unmapped: &mut Vec<String>,
) -> Result<usize, Diagnostic> {
    match v {
        None | Some(Value::Null) => Ok(0),
        Some(Value::Object(map)) => {
            for (k, val) in map {
                if is_unmapped_marker(k) {
                    push_unique(unmapped, format!("{path}.{k}"));
                }
                validate_exact_datum(val, &format!("{path}.{k}"), unmapped)?;
            }
            Ok(map.len())
        }
        Some(Value::Array(arr)) => {
            for (i, item) in arr.iter().enumerate() {
                let pair = item
                    .as_array()
                    .ok_or_else(|| syntax(format!("`{path}[{i}]` must be a [key, value] pair")))?;
                if pair.len() != 2 {
                    return Err(syntax(format!("`{path}[{i}]` must have length 2")));
                }
                let k = pair[0]
                    .as_str()
                    .ok_or_else(|| syntax(format!("`{path}[{i}][0]` key must be a string")))?;
                if is_unmapped_marker(k) {
                    push_unique(unmapped, format!("{path}[{i}].{k}"));
                }
                validate_exact_datum(&pair[1], &format!("{path}[{i}].{k}"), unmapped)?;
            }
            Ok(arr.len())
        }
        Some(_) => Err(syntax(format!("`{path}` must be an object or array of pairs"))),
    }
}

fn parse_bundle(root: &Value) -> Result<ParsedBundle, Diagnostic> {
    if root.as_object().is_none() {
        return Err(syntax("Op 14 input must be a JSON object"));
    }
    let bundle = match root.get("bundle") {
        None => root,
        Some(b @ Value::Object(_)) => b,
        Some(_) => return Err(syntax("`bundle` must be a JSON object")),
    };
    let export_lean = is_true(root.get("export_lean")) || is_true(bundle.get("export_lean"));
    check_schema_version(bundle)?;

    let stratum = bundle
        .str("stratum")
        .and_then(parse_stratum)
        .ok_or_else(|| syntax("`stratum` must be one of S1/S2/S3/U"))?;

    let lean_anchors = parse_string_list(bundle, "lean_anchors")?;
    let mut unmapped_slots = parse_string_list(bundle, "unmapped_slots")?;
    if is_true(bundle.get("unmapped_yet"))
        || bundle
            .str("epistemic_status")
            .is_some_and(is_unmapped_marker)
    {
        push_unique(&mut unmapped_slots, String::from("status"));
    }

    let unbounded_flag = match bundle.get("unbounded") {
        None | Some(Value::Null) => false,
        Some(Value::Bool(b)) => *b,
        Some(_) => return Err(syntax("`unbounded` must be a boolean")),
    };
    let quantifier_unbounded = match bundle.get("quantifier") {
        None | Some(Value::Null) => false,
        Some(Value::String(s)) => s == "unbounded",
        Some(_) => return Err(syntax("`quantifier` must be a string")),
    };
    let unbounded = unbounded_flag || quantifier_unbounded;

    let claim_non_disturbance = match bundle.get("claim_non_disturbance") {
        None | Some(Value::Null) => false,
        Some(Value::Bool(b)) => *b,
        Some(_) => return Err(syntax("`claim_non_disturbance` must be a boolean")),
    };

    let theorem_targets = match bundle.get("theorem_targets") {
        None | Some(Value::Null) => ALL_THEOREMS.iter().map(|&s| String::from(s)).collect(),
        Some(_) => {
            let list = parse_string_list(bundle, "theorem_targets")?;
            for t in &list {
                if !ALL_THEOREMS.contains(&t.as_str()) {
                    return Err(syntax(format!("unknown theorem target `{t}`")));
                }
            }
            list
        }
    };

    // Parse optional `verb_schema` (validating rationals, unmapped markers, FW2 anchors).
    let mut verb_schema_forbidden_anchors: Option<(Stratum, String)> = None;
    if let Some(vs) = bundle.get("verb_schema") {
        if !matches!(vs, Value::Null) {
            if vs.as_object().is_none() {
                return Err(syntax("`verb_schema` must be an object"));
            }
            if is_true(vs.get("unmapped_yet"))
                || vs.str("status").is_some_and(is_unmapped_marker)
                || vs.str("epistemic_status").is_some_and(is_unmapped_marker)
            {
                push_unique(&mut unmapped_slots, String::from("verb_schema.status"));
            }
            if let Some(sv) = vs.get("schema_version") {
                if sv.as_str() != Some(WIRE_SCHEMA_VERSION) {
                    return Err(syntax("`verb_schema.schema_version` must be `cgg-wall3-v1`"));
                }
            }
            let vs_stratum = match vs.get("stratum") {
                None | Some(Value::Null) => stratum,
                Some(Value::String(s)) => parse_stratum(s)
                    .ok_or_else(|| syntax("`verb_schema.stratum` must be S1/S2/S3/U"))?,
                Some(_) => return Err(syntax("`verb_schema.stratum` must be a string")),
            };
            let vs_name = vs
                .str("verb")
                .or_else(|| vs.str("name"))
                .unwrap_or("verb_schema");
            let vs_anchors = parse_string_list(vs, "lean_anchors")?;
            if matches!(vs_stratum, Stratum::S3 | Stratum::U) && !vs_anchors.is_empty() {
                verb_schema_forbidden_anchors = Some((vs_stratum, String::from(vs_name)));
            }
            validate_exact_datum(vs, "verb_schema", &mut unmapped_slots)?;
        }
    }

    // Parse `loci`.
    let mut loci = Vec::new();
    match bundle.get("loci") {
        None | Some(Value::Null) => {}
        Some(Value::Array(arr)) => {
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`loci[{i}]` must be an object")));
                }
                let id = item
                    .str("id")
                    .or_else(|| item.str("locus_id"))
                    .ok_or_else(|| syntax(format!("`loci[{i}].id` must be a string")))?;
                if id.is_empty() {
                    return Err(syntax(format!("`loci[{i}].id` must be non-empty")));
                }
                if is_unmapped_marker(id) {
                    push_unique(&mut unmapped_slots, format!("loci[{i}].id"));
                }
                let kind = item.str("kind").unwrap_or("entity");
                if is_unmapped_marker(kind) {
                    push_unique(&mut unmapped_slots, format!("loci[{i}].kind"));
                }
                if is_true(item.get("unmapped_yet")) {
                    push_unique(&mut unmapped_slots, format!("loci[{i}]"));
                }
                let _ = parse_kv_pairs_or_object(
                    item.get("attrs"),
                    &format!("loci[{i}].attrs"),
                    &mut unmapped_slots,
                )?;
                for act in parse_string_list(item, "allowed")? {
                    if is_unmapped_marker(&act) {
                        push_unique(&mut unmapped_slots, format!("loci[{i}].allowed"));
                    }
                }
                for act in parse_string_list(item, "blocked")? {
                    if is_unmapped_marker(&act) {
                        push_unique(&mut unmapped_slots, format!("loci[{i}].blocked"));
                    }
                }
                loci.push(ParsedLocus {
                    id: String::from(id),
                    kind: String::from(kind),
                });
            }
        }
        Some(_) => return Err(syntax("`loci` must be an array")),
    }

    // Parse `couplings`.
    let mut couplings = Vec::new();
    match bundle.get("couplings") {
        None | Some(Value::Null) => {}
        Some(Value::Array(arr)) => {
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`couplings[{i}]` must be an object")));
                }
                let observer = item
                    .str("observer")
                    .or_else(|| item.str("observer_locus"))
                    .ok_or_else(|| syntax(format!("`couplings[{i}].observer` must be a string")))?;
                let observed = item
                    .str("observed")
                    .or_else(|| item.str("observed_locus"))
                    .ok_or_else(|| syntax(format!("`couplings[{i}].observed` must be a string")))?;
                if observer.is_empty() || observed.is_empty() {
                    return Err(syntax(format!(
                        "`couplings[{i}]` observer and observed must be non-empty"
                    )));
                }
                if is_unmapped_marker(observer) {
                    push_unique(&mut unmapped_slots, format!("couplings[{i}].observer"));
                }
                if is_unmapped_marker(observed) {
                    push_unique(&mut unmapped_slots, format!("couplings[{i}].observed"));
                }
                let _ = parse_kv_pairs_or_object(
                    item.get("fiber_map"),
                    &format!("couplings[{i}].fiber_map"),
                    &mut unmapped_slots,
                )?;
                let dist_len = parse_kv_pairs_or_object(
                    item.get("disturbance"),
                    &format!("couplings[{i}].disturbance"),
                    &mut unmapped_slots,
                )?;
                couplings.push(ParsedCoupling {
                    observer: String::from(observer),
                    observed: String::from(observed),
                    has_disturbance: dist_len > 0,
                });
            }
        }
        Some(_) => return Err(syntax("`couplings` must be an array")),
    }

    // Parse `unfolding_step`.
    let step_obj = match bundle.get("unfolding_step") {
        None | Some(Value::Null) => None,
        Some(s @ Value::Object(_)) => Some(s),
        Some(_) => return Err(syntax("`unfolding_step` must be an object")),
    };
    let step = if let Some(s) = step_obj {
        let verb = String::from(s.str("verb").unwrap_or("step"));
        if is_unmapped_marker(&verb) {
            push_unique(&mut unmapped_slots, String::from("unfolding_step.verb"));
        }
        let preconditions_hold = match s.get("preconditions_hold") {
            None | Some(Value::Null) => true,
            Some(Value::Bool(b)) => *b,
            Some(_) => return Err(syntax("`unfolding_step.preconditions_hold` must be a boolean")),
        };
        let expected_step_admissible = match s.get("expected_step_admissible") {
            None | Some(Value::Null) => preconditions_hold,
            Some(Value::Bool(b)) => *b,
            Some(_) => {
                return Err(syntax(
                    "`unfolding_step.expected_step_admissible` must be a boolean",
                ))
            }
        };
        let mutated_loci = parse_string_list(s, "mutated_loci")?;
        for (i, m) in mutated_loci.iter().enumerate() {
            if is_unmapped_marker(m) {
                push_unique(&mut unmapped_slots, format!("unfolding_step.mutated_loci[{i}]"));
            }
        }
        let observed_locus = match s.get("observed_locus") {
            None | Some(Value::Null) => couplings
                .first()
                .map(|c| c.observed.clone())
                .unwrap_or_else(|| String::from("_obs_locus")),
            Some(Value::String(ol)) => {
                if ol.is_empty() {
                    return Err(syntax("`unfolding_step.observed_locus` must be non-empty"));
                }
                if is_unmapped_marker(ol) {
                    push_unique(&mut unmapped_slots, String::from("unfolding_step.observed_locus"));
                }
                ol.clone()
            }
            Some(_) => return Err(syntax("`unfolding_step.observed_locus` must be a string")),
        };
        let coupled_loci = parse_string_list(s, "coupled_loci")?;
        for (i, cl) in coupled_loci.iter().enumerate() {
            if is_unmapped_marker(cl) {
                push_unique(&mut unmapped_slots, format!("unfolding_step.coupled_loci[{i}]"));
            }
        }
        let mut causal_edges = Vec::new();
        match s.get("causal_edges") {
            None | Some(Value::Null) => {}
            Some(Value::Array(arr)) => {
                for (i, edge) in arr.iter().enumerate() {
                    let pair = edge.as_array().ok_or_else(|| {
                        syntax(format!("`unfolding_step.causal_edges[{i}]` must be [src, dst]"))
                    })?;
                    if pair.len() != 2 {
                        return Err(syntax(format!(
                            "`unfolding_step.causal_edges[{i}]` must have length 2"
                        )));
                    }
                    let u = pair[0].as_str().ok_or_else(|| {
                        syntax(format!("`unfolding_step.causal_edges[{i}][0]` must be string"))
                    })?;
                    let v = pair[1].as_str().ok_or_else(|| {
                        syntax(format!("`unfolding_step.causal_edges[{i}][1]` must be string"))
                    })?;
                    if is_unmapped_marker(u) || is_unmapped_marker(v) {
                        push_unique(
                            &mut unmapped_slots,
                            format!("unfolding_step.causal_edges[{i}]"),
                        );
                    }
                    causal_edges.push((String::from(u), String::from(v)));
                }
            }
            Some(_) => return Err(syntax("`unfolding_step.causal_edges` must be an array")),
        }
        ParsedStep {
            verb,
            preconditions_hold,
            expected_step_admissible,
            mutated_loci,
            observed_locus,
            coupled_loci,
            causal_edges,
        }
    } else {
        ParsedStep {
            verb: String::from("step"),
            preconditions_hold: true,
            expected_step_admissible: true,
            mutated_loci: Vec::new(),
            observed_locus: couplings
                .first()
                .map(|c| c.observed.clone())
                .unwrap_or_else(|| String::from("_obs_locus")),
            coupled_loci: Vec::new(),
            causal_edges: Vec::new(),
        }
    };

    // Parse `trajectory`.
    let traj_obj = match bundle.get("trajectory") {
        None | Some(Value::Null) => None,
        Some(t @ Value::Object(_)) => Some(t),
        Some(_) => return Err(syntax("`trajectory` must be an object")),
    };
    let trajectory = if let Some(t) = traj_obj {
        let nodes = parse_string_list(t, "nodes")?;
        let mut node_set = BTreeSet::new();
        for (i, n) in nodes.iter().enumerate() {
            if n.is_empty() {
                return Err(syntax(format!("`trajectory.nodes[{i}]` must be non-empty")));
            }
            if is_unmapped_marker(n) {
                push_unique(&mut unmapped_slots, format!("trajectory.nodes[{i}]"));
            }
            if !node_set.insert(n.as_str()) {
                return Err(syntax(format!("duplicate trajectory node `{n}`")));
            }
        }
        let initial = match t.get("initial") {
            None | Some(Value::Null) => nodes.first().cloned(),
            Some(Value::String(s)) => {
                if is_unmapped_marker(s) {
                    push_unique(&mut unmapped_slots, String::from("trajectory.initial"));
                }
                if !nodes.is_empty() && !node_set.contains(s.as_str()) && !is_unmapped_marker(s) {
                    return Err(syntax(format!(
                        "`trajectory.initial` `{s}` is not in `trajectory.nodes`"
                    )));
                }
                Some(s.clone())
            }
            Some(_) => return Err(syntax("`trajectory.initial` must be a string")),
        };
        let mut transitions = Vec::new();
        match t.get("transitions") {
            None | Some(Value::Null) => {}
            Some(Value::Array(arr)) => {
                for (i, edge) in arr.iter().enumerate() {
                    let pair = edge.as_array().ok_or_else(|| {
                        syntax(format!("`trajectory.transitions[{i}]` must be [src, dst]"))
                    })?;
                    if pair.len() != 2 {
                        return Err(syntax(format!(
                            "`trajectory.transitions[{i}]` must have length 2"
                        )));
                    }
                    let u = pair[0].as_str().ok_or_else(|| {
                        syntax(format!("`trajectory.transitions[{i}][0]` must be string"))
                    })?;
                    let v = pair[1].as_str().ok_or_else(|| {
                        syntax(format!("`trajectory.transitions[{i}][1]` must be string"))
                    })?;
                    if is_unmapped_marker(u) || is_unmapped_marker(v) {
                        push_unique(
                            &mut unmapped_slots,
                            format!("trajectory.transitions[{i}]"),
                        );
                    } else if !nodes.is_empty() && (!node_set.contains(u) || !node_set.contains(v)) {
                        return Err(syntax(format!(
                            "`trajectory.transitions[{i}]` ({u} -> {v}) references unknown node"
                        )));
                    }
                    transitions.push((String::from(u), String::from(v)));
                }
            }
            Some(_) => return Err(syntax("`trajectory.transitions` must be an array")),
        }
        let viable_nodes = parse_string_list(t, "viable_nodes")?;
        for (i, vn) in viable_nodes.iter().enumerate() {
            if is_unmapped_marker(vn) {
                push_unique(&mut unmapped_slots, format!("trajectory.viable_nodes[{i}]"));
            } else if !nodes.is_empty() && !node_set.contains(vn.as_str()) {
                return Err(syntax(format!(
                    "`trajectory.viable_nodes[{i}]` `{vn}` is not in `trajectory.nodes`"
                )));
            }
        }
        let captured_basin = parse_string_list(t, "captured_basin")?;
        for (i, cn) in captured_basin.iter().enumerate() {
            if is_unmapped_marker(cn) {
                push_unique(&mut unmapped_slots, format!("trajectory.captured_basin[{i}]"));
            } else if !nodes.is_empty() && !node_set.contains(cn.as_str()) {
                return Err(syntax(format!(
                    "`trajectory.captured_basin[{i}]` `{cn}` is not in `trajectory.nodes`"
                )));
            }
        }
        ParsedTrajectory {
            nodes,
            initial,
            transitions,
            viable_nodes,
            captured_basin,
        }
    } else {
        ParsedTrajectory {
            nodes: Vec::new(),
            initial: None,
            transitions: Vec::new(),
            viable_nodes: Vec::new(),
            captured_basin: Vec::new(),
        }
    };

    Ok(ParsedBundle {
        stratum,
        export_lean,
        lean_anchors,
        verb_schema_forbidden_anchors,
        unmapped_slots,
        unbounded,
        claim_non_disturbance,
        theorem_targets,
        loci,
        couplings,
        step,
        trajectory,
    })
}

// ---------------------------------------------------------------------------
// `daoli-kernel` Term & Certificate Builder
// ---------------------------------------------------------------------------

fn s1() -> TaintEffect {
    TaintEffect::clean_s1()
}

fn target_taint_effect(st: Stratum) -> TaintEffect {
    match st {
        Stratum::S1 => TaintEffect::clean_s1(),
        Stratum::S2 => TaintEffect::s2(BTreeSet::new()),
        Stratum::S3 => {
            let mut offers = BTreeSet::new();
            offers.insert(1);
            TaintEffect::s3(offers)
        }
        Stratum::U => TaintEffect::reading_u(),
    }
}

fn pi(role: KRole, dom: Term, cod: Term) -> Term {
    Term::Pi {
        role,
        dom_eff: s1(),
        latent_eff: s1(),
        dom: Box::new(dom),
        cod: Box::new(cod),
    }
}

fn lam(role: KRole, dom: Term, body: Term) -> Term {
    Term::Lam {
        role,
        dom_eff: s1(),
        capture_eff: s1(),
        dom: Box::new(dom),
        body: Box::new(body),
    }
}

fn arrow(dom: Term, cod: Term) -> Term {
    pi(KRole::Any, dom, cod)
}

fn arrow_shifted(dom: Term, cod: Term) -> Term {
    let shifted = cod
        .shift(1, 0, &mut KernelBudget::default())
        .unwrap_or(cod);
    pi(KRole::Any, dom, shifted)
}

fn app(f: Term, a: Term) -> Term {
    Term::App(Box::new(f), Box::new(a))
}

fn apps(mut f: Term, args: &[Term]) -> Term {
    for a in args {
        f = app(f, a.clone());
    }
    f
}

fn c(id: u32) -> Term {
    Term::Const(id, Box::new([]), Box::new([]))
}

fn c_lvls(id: u32, lvls: Vec<Level>) -> Term {
    Term::Const(id, lvls.into_boxed_slice(), Box::new([]))
}

fn prop() -> Term {
    Term::Sort(Level::Zero)
}

fn type0() -> Term {
    Term::Sort(Level::one())
}

fn prop_rec_levels(ctor_count: usize) -> Vec<Level> {
    if ctor_count <= 1 {
        vec![Level::Zero]
    } else {
        Vec::new()
    }
}

struct CoreHelpers {
    ubool_id: u32,
    btrue_id: u32,
    bfalse_id: u32,
    ubool_rec_id: u32,
    unit_prop_id: u32,
    unit_prop_intro_id: u32,
    empty_id: u32,
    empty_rec_id: u32,
    and_id: u32,
    and_intro_id: u32,
    exists_id: u32,
    exists_intro_id: u32,
}

struct KernelBuilder {
    next_id: u32,
    decls: Vec<DeclInput>,
}

impl KernelBuilder {
    fn new() -> Self {
        Self {
            next_id: 100,
            decls: cgg_prelude_decls(),
        }
    }

    fn alloc_id(&mut self) -> u32 {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn add_enum(&mut self, name: &str, ctor_names: &[&str]) -> (u32, Vec<u32>, u32) {
        let ind_id = self.alloc_id();
        let mut ctors = Vec::with_capacity(ctor_names.len());
        let mut ctor_ids = Vec::with_capacity(ctor_names.len());
        for &cname in ctor_names {
            let cid = self.alloc_id();
            ctor_ids.push(cid);
            ctors.push(CtorInput {
                id: cid,
                name: format!("{name}.{cname}"),
                ty: c(ind_id),
            });
        }
        let rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: ind_id,
            name: String::from(name),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 0,
            mutual_count: 1,
            ty: type0(),
            ctors,
            rec_id,
            rec_name: format!("{name}.rec"),
            level_constraints: Vec::new(),
        }));
        (ind_id, ctor_ids, rec_id)
    }

    fn add_core_helpers(&mut self) -> CoreHelpers {
        let (ubool_id, ubool_ctors, ubool_rec_id) =
            self.add_enum("UBool", &["btrue", "bfalse"]);
        let btrue_id = ubool_ctors[0];
        let bfalse_id = ubool_ctors[1];

        let unit_prop_id = self.alloc_id();
        let unit_prop_intro_id = self.alloc_id();
        let unit_prop_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: unit_prop_id,
            name: String::from("UnitProp"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 0,
            mutual_count: 1,
            ty: prop(),
            ctors: vec![CtorInput {
                id: unit_prop_intro_id,
                name: String::from("UnitProp.intro"),
                ty: c(unit_prop_id),
            }],
            rec_id: unit_prop_rec_id,
            rec_name: String::from("UnitProp.rec"),
            level_constraints: Vec::new(),
        }));

        let empty_id = self.alloc_id();
        let empty_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: empty_id,
            name: String::from("Empty"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 0,
            mutual_count: 1,
            ty: prop(),
            ctors: Vec::new(),
            rec_id: empty_rec_id,
            rec_name: String::from("Empty.rec"),
            level_constraints: Vec::new(),
        }));

        let and_id = self.alloc_id();
        let and_intro_id = self.alloc_id();
        let and_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: and_id,
            name: String::from("CGGAnd"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 2,
            mutual_count: 1,
            ty: pi(KRole::Domain, prop(), pi(KRole::Domain, prop(), prop())),
            ctors: vec![CtorInput {
                id: and_intro_id,
                name: String::from("CGGAnd.intro"),
                ty: pi(
                    KRole::Domain,
                    prop(),
                    pi(
                        KRole::Domain,
                        prop(),
                        pi(
                            KRole::Witness,
                            Term::Var(1),
                            pi(
                                KRole::Witness,
                                Term::Var(1),
                                apps(c(and_id), &[Term::Var(3), Term::Var(2)]),
                            ),
                        ),
                    ),
                ),
            }],
            rec_id: and_rec_id,
            rec_name: String::from("CGGAnd.rec"),
            level_constraints: Vec::new(),
        }));

        let exists_id = self.alloc_id();
        let exists_intro_id = self.alloc_id();
        let exists_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: exists_id,
            name: String::from("CGGExists"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 2,
            mutual_count: 1,
            ty: pi(
                KRole::Domain,
                type0(),
                pi(KRole::Motive, arrow(Term::Var(0), prop()), prop()),
            ),
            ctors: vec![CtorInput {
                id: exists_intro_id,
                name: String::from("CGGExists.intro"),
                ty: pi(
                    KRole::Domain,
                    type0(),
                    pi(
                        KRole::Motive,
                        arrow(Term::Var(0), prop()),
                        pi(
                            KRole::Witness,
                            Term::Var(1),
                            pi(
                                KRole::Proof,
                                app(Term::Var(1), Term::Var(0)),
                                apps(c(exists_id), &[Term::Var(3), Term::Var(2)]),
                            ),
                        ),
                    ),
                ),
            }],
            rec_id: exists_rec_id,
            rec_name: String::from("CGGExists.rec"),
            level_constraints: Vec::new(),
        }));

        CoreHelpers {
            ubool_id,
            btrue_id,
            bfalse_id,
            ubool_rec_id,
            unit_prop_id,
            unit_prop_intro_id,
            empty_id,
            empty_rec_id,
            and_id,
            and_intro_id,
            exists_id,
            exists_intro_id,
        }
    }

    fn add_def(&mut self, name: &str, ty: Term, val: Term) -> u32 {
        let id = self.alloc_id();
        self.decls.push(DeclInput::Def {
            id,
            name: String::from(name),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            totality: Totality::Total,
            ty,
            val,
            transparent: true,
            level_constraints: Vec::new(),
        });
        id
    }

    /// Prove `Empty` from `h_eq : CGGEq.{1} enum_id ctor_a ctor_b` where `enum_id` has 2 ctors.
    fn refute_two_ctor_eq(
        &self,
        h: &CoreHelpers,
        enum_id: u32,
        ctor_a: u32,
        ctor_b: u32,
        rec_id: u32,
        a_is_first: bool,
        h_eq: Term,
    ) -> Term {
        let disc_motive = lam(KRole::Domain, c(enum_id), prop());
        let (m0, m1) = if a_is_first {
            (c(h.unit_prop_id), c(h.empty_id))
        } else {
            (c(h.empty_id), c(h.unit_prop_id))
        };
        let disc_app = |x: Term| {
            apps(
                c_lvls(rec_id, vec![Level::one()]),
                &[disc_motive.clone(), m0.clone(), m1.clone(), x],
            )
        };
        let eq_motive = lam(
            KRole::Value,
            c(enum_id),
            lam(
                KRole::Proof,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(enum_id), c(ctor_a), Term::Var(0)],
                ),
                disc_app(Term::Var(1)),
            ),
        );
        apps(
            c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
            &[
                c(enum_id),
                c(ctor_a),
                eq_motive,
                c(h.unit_prop_intro_id),
                c(ctor_b),
                h_eq,
            ],
        )
    }

    fn verify_thm(
        mut self,
        name: &str,
        branch: &str,
        becoming_anchor: &str,
        stratum: Stratum,
        ty: Term,
        proof: Term,
        export_lean: bool,
    ) -> Result<VerifiedTheorem, Diagnostic> {
        let root_id = self.alloc_id();
        let eff = target_taint_effect(stratum);
        let mut goal_decls = self.decls.clone();
        goal_decls.push(DeclInput::Thm {
            id: root_id,
            name: String::from(name),
            level_params: 0,
            eff_params: 0,
            declared_eff: eff.clone(),
            totality: Totality::Total,
            ty: ty.clone(),
            proof: Term::prop(),
            level_constraints: Vec::new(),
        });
        self.decls.push(DeclInput::Thm {
            id: root_id,
            name: String::from(name),
            level_params: 0,
            eff_params: 0,
            declared_eff: eff,
            totality: Totality::Total,
            ty,
            proof,
            level_constraints: Vec::new(),
        });

        let mut budget = KernelBudget::default();
        let cert_bytes = encode_dcert(
            &CertBundle {
                root_id,
                decls: self.decls,
            },
            &mut budget,
        )
        .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode_dcert failed: {e:?}")))?;
        let goal_bytes = encode_dcert(
            &CertBundle {
                root_id,
                decls: goal_decls,
            },
            &mut budget,
        )
        .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode goal failed: {e:?}")))?;

        let (verified, env) =
            verify_dcert_against_goal_bundle(&cert_bytes, &goal_bytes, &mut budget).map_err(|e| {
                Diagnostic::err(
                    "E-CGG-KERNEL",
                    format!("kernel verification failed for `{name}`: {e:?}"),
                )
            })?;

        let effective_export = stratum == Stratum::S1 && export_lean;
        let lean4 = if effective_export {
            Some(export_env_to_lean4(&env, root_id).map_err(|e| format!("{e:?}")))
        } else {
            None
        };
        let effective_anchor = if stratum == Stratum::S1 {
            Some(String::from(becoming_anchor))
        } else {
            None
        };

        Ok(VerifiedTheorem {
            name: String::from(name),
            branch: String::from(branch),
            kernel_stratum: Stratum::from_kernel(verified.root_eff.stratum).as_str(),
            root_id,
            dcert_len: cert_bytes.len(),
            sha256: hex_bytes(&verified.sha256),
            steps_used: verified.steps_used,
            becoming_anchor: effective_anchor,
            lean4,
        })
    }
}

struct VerifiedTheorem {
    name: String,
    branch: String,
    kernel_stratum: &'static str,
    root_id: u32,
    dcert_len: usize,
    sha256: String,
    steps_used: u64,
    becoming_anchor: Option<String>,
    lean4: Option<Result<String, String>>,
}

impl VerifiedTheorem {
    fn to_json(&self) -> Value {
        let mut obj = Value::object(&[
            ("name", Value::from(self.name.as_str())),
            ("branch", Value::from(self.branch.as_str())),
            ("kernel_stratum", Value::from(self.kernel_stratum)),
            ("root_id", Value::number(self.root_id as usize)),
            ("dcert_len", Value::number(self.dcert_len)),
            ("sha256", Value::from(self.sha256.as_str())),
            ("steps_used", Value::u64_num(self.steps_used)),
        ]);
        if let Some(anchor) = &self.becoming_anchor {
            obj.insert("becoming_anchor", Value::from(anchor.as_str()));
        }
        match &self.lean4 {
            Some(Ok(src)) => obj.insert("lean4", Value::from(src.as_str())),
            Some(Err(e)) => obj.insert("lean4_error", Value::from(e.as_str())),
            None => {}
        }
        obj
    }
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

// ---------------------------------------------------------------------------
// Theorem 1: `thm_unfolding_step`
// ---------------------------------------------------------------------------

enum StepOutcome {
    Verified(VerifiedTheorem),
    RejectedPrecondition(VerifiedTheorem),
}

fn prove_unfolding_step(bundle: &ParsedBundle) -> Result<StepOutcome, Diagnostic> {
    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    let locus_count = bundle.loci.len().max(1);
    let mut locus_ctors: Vec<String> = Vec::with_capacity(locus_count);
    for i in 0..locus_count {
        locus_ctors.push(format!("L_{i}"));
    }
    let locus_refs: Vec<&str> = locus_ctors.iter().map(|s| s.as_str()).collect();
    let (_ulocus_id, _, _) = kb.add_enum("ULocus", &locus_refs);

    let (_state_tag_id, state_ctors, _) = kb.add_enum("StateTag", &["s_pre", "s_post"]);
    let s_pre = state_ctors[0];
    let s_post = state_ctors[1];
    let state_tag_id = _state_tag_id;

    let pre_check_val = if bundle.step.preconditions_hold {
        c(h.btrue_id)
    } else {
        c(h.bfalse_id)
    };
    let pre_check_id = kb.add_def("preCheck", c(h.ubool_id), pre_check_val);
    let pre_hold_id = kb.add_def(
        "PreHold",
        prop(),
        apps(
            c_lvls(CONST_EQ, vec![Level::one()]),
            &[c(h.ubool_id), c(pre_check_id), c(h.btrue_id)],
        ),
    );

    let step_witness_id = kb.alloc_id();
    let step_witness_mk_id = kb.alloc_id();
    let step_witness_rec_id = kb.alloc_id();
    let step_ctors = if bundle.step.preconditions_hold {
        vec![CtorInput {
            id: step_witness_mk_id,
            name: String::from("StepWitness.mk"),
            ty: apps(c(step_witness_id), &[c(s_pre), c(s_post)]),
        }]
    } else {
        Vec::new()
    };
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: step_witness_id,
        name: String::from("StepWitness"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(state_tag_id), arrow(c(state_tag_id), prop())),
        ctors: step_ctors,
        rec_id: step_witness_rec_id,
        rec_name: String::from("StepWitness.rec"),
        level_constraints: Vec::new(),
    }));

    if bundle.step.preconditions_hold {
        let step_prop = apps(c(step_witness_id), &[c(s_pre), c(s_post)]);
        let thm_ty = apps(c(h.and_id), &[c(pre_hold_id), step_prop.clone()]);
        let thm_proof = apps(
            c(h.and_intro_id),
            &[
                c(pre_hold_id),
                step_prop,
                apps(
                    c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.btrue_id)],
                ),
                c(step_witness_mk_id),
            ],
        );
        let vt = kb.verify_thm(
            "thm_unfolding_step",
            "admissible",
            "Becoming.Kernel.Modal",
            bundle.stratum,
            thm_ty,
            thm_proof,
            bundle.export_lean,
        )?;
        Ok(StepOutcome::Verified(vt))
    } else {
        let thm_ty = arrow(c(pre_hold_id), c(h.empty_id));
        let refute = kb.refute_two_ctor_eq(
            &h,
            h.ubool_id,
            h.bfalse_id,
            h.btrue_id,
            h.ubool_rec_id,
            false,
            Term::Var(0),
        );
        let thm_proof = lam(KRole::Premise, c(pre_hold_id), refute);
        let vt = kb.verify_thm(
            "thm_unfolding_step",
            "precondition_blocked",
            "Becoming.Kernel.Modal",
            bundle.stratum,
            thm_ty,
            thm_proof,
            bundle.export_lean,
        )?;
        if bundle.step.expected_step_admissible {
            Ok(StepOutcome::RejectedPrecondition(vt))
        } else {
            Ok(StepOutcome::Verified(vt))
        }
    }
}

// ---------------------------------------------------------------------------
// Theorem 2: `thm_uncoupled_invariance`
// ---------------------------------------------------------------------------

enum InvarianceOutcome {
    Verified(VerifiedTheorem),
    RejectedCoupled(String),
}

fn build_locus_universe(bundle: &ParsedBundle) -> Result<(Vec<String>, BTreeMap<String, usize>), Diagnostic> {
    let mut names: Vec<String> = Vec::new();
    let mut index: BTreeMap<String, usize> = BTreeMap::new();
    let mut add = |name: &str| {
        if !name.is_empty() && !index.contains_key(name) {
            let idx = names.len();
            names.push(String::from(name));
            index.insert(String::from(name), idx);
        }
    };
    for l in &bundle.loci {
        add(&l.id);
    }
    for m in &bundle.step.mutated_loci {
        add(m);
    }
    add(&bundle.step.observed_locus);
    for c in &bundle.couplings {
        add(&c.observer);
        add(&c.observed);
    }
    for cl in &bundle.step.coupled_loci {
        add(cl);
    }
    for (u, v) in &bundle.step.causal_edges {
        add(u);
        add(v);
    }
    drop(add);
    if names.is_empty() {
        names.push(String::from("_locus_0"));
        index.insert(String::from("_locus_0"), 0);
    }
    if names.len() > MAX_CGG_UNFOLDING_NODES {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("combined loci exceed {MAX_CGG_UNFOLDING_NODES}"),
        ));
    }
    Ok((names, index))
}

fn prove_uncoupled_invariance(bundle: &ParsedBundle) -> Result<InvarianceOutcome, Diagnostic> {
    let (locus_names, locus_idx) = build_locus_universe(bundle)?;
    let n = locus_names.len();
    let obs_idx = locus_idx[&bundle.step.observed_locus];

    let mut mut_set = vec![false; n];
    for m in &bundle.step.mutated_loci {
        if let Some(&idx) = locus_idx.get(m) {
            mut_set[idx] = true;
        }
    }

    // Compute causal reachability from `mut_set` via explicit `causal_edges`,
    // `coupled_loci`, and any disturbing couplings (`disturbance != []`).
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, v) in &bundle.step.causal_edges {
        if let (Some(&ui), Some(&vi)) = (locus_idx.get(u), locus_idx.get(v)) {
            adj[ui].push(vi);
        }
    }
    for c in &bundle.couplings {
        if c.has_disturbance {
            if let (Some(&oi), Some(&di)) = (locus_idx.get(&c.observer), locus_idx.get(&c.observed)) {
                adj[oi].push(di);
                adj[di].push(oi);
            }
        }
    }
    let mut coupled_set = vec![false; n];
    let mut queue = VecDeque::new();
    for cl in &bundle.step.coupled_loci {
        if let Some(&idx) = locus_idx.get(cl) {
            coupled_set[idx] = true;
            queue.push_back(idx);
        }
    }
    for (i, &is_mut) in mut_set.iter().enumerate() {
        if is_mut {
            for &nxt in &adj[i] {
                if !coupled_set[nxt] {
                    coupled_set[nxt] = true;
                    queue.push_back(nxt);
                }
            }
        }
    }
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if !coupled_set[v] {
                coupled_set[v] = true;
                queue.push_back(v);
            }
        }
    }

    if mut_set[obs_idx] {
        return Ok(InvarianceOutcome::RejectedCoupled(format!(
            "observed_locus `{}` is in mutated_loci; cannot certify uncoupled invariance",
            bundle.step.observed_locus
        )));
    }
    if coupled_set[obs_idx] {
        return Ok(InvarianceOutcome::RejectedCoupled(format!(
            "observed_locus `{}` is causally coupled to mutated_loci; cannot certify uncoupled invariance",
            bundle.step.observed_locus
        )));
    }

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    let ctor_labels: Vec<String> = (0..n).map(|i| format!("L_{i}")).collect();
    let ctor_refs: Vec<&str> = ctor_labels.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, ulocus_rec_id) = kb.add_enum("ULocus", &ctor_refs);

    let (state_id, state_ctors, state_rec_id) = kb.add_enum("StateInd", &["s0", "s1"]);
    let s0_id = state_ctors[0];
    let _s1_id = state_ctors[1];

    let (obs_val_id, obs_val_ctors, _) = kb.add_enum("ObsVal", &["val_pre", "val_mut"]);
    let val_pre = obs_val_ctors[0];
    let val_mut = obs_val_ctors[1];

    // `overlaps : ULocus -> UBool`
    let mut overlaps_args = vec![lam(KRole::Domain, c(ulocus_id), c(h.ubool_id))];
    for &is_mut in &mut_set {
        overlaps_args.push(c(if is_mut { h.btrue_id } else { h.bfalse_id }));
    }
    overlaps_args.push(Term::Var(0));
    let overlaps_id = kb.add_def(
        "overlaps",
        arrow(c(ulocus_id), c(h.ubool_id)),
        lam(
            KRole::Domain,
            c(ulocus_id),
            apps(c_lvls(ulocus_rec_id, vec![Level::one()]), &overlaps_args),
        ),
    );

    // `HasCausalPath : ULocus -> Prop`
    let has_path_id = kb.alloc_id();
    let has_path_rec_id = kb.alloc_id();
    let mut path_ctors = Vec::new();
    for (i, &is_coupled) in coupled_set.iter().enumerate() {
        if is_coupled {
            let cid = kb.alloc_id();
            path_ctors.push(CtorInput {
                id: cid,
                name: format!("HasCausalPath.c_{i}"),
                ty: app(c(has_path_id), c(ulocus_ctors[i])),
            });
        }
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: has_path_id,
        name: String::from("HasCausalPath"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(ulocus_id), prop()),
        ctors: path_ctors,
        rec_id: has_path_rec_id,
        rec_name: String::from("HasCausalPath.rec"),
        level_constraints: Vec::new(),
    }));

    // `stateAt : StateInd -> ULocus -> ObsVal`
    let locus_to_obs = arrow(c(ulocus_id), c(obs_val_id));
    let s0_fn = lam(KRole::Domain, c(ulocus_id), c(val_pre));
    let mut s1_args = vec![lam(KRole::Domain, c(ulocus_id), c(obs_val_id))];
    for &is_mut in &mut_set {
        s1_args.push(c(if is_mut { val_mut } else { val_pre }));
    }
    s1_args.push(Term::Var(0));
    let s1_fn = lam(
        KRole::Domain,
        c(ulocus_id),
        apps(c_lvls(ulocus_rec_id, vec![Level::one()]), &s1_args),
    );
    let state_at_body = lam(
        KRole::Domain,
        c(state_id),
        lam(
            KRole::Domain,
            c(ulocus_id),
            app(
                apps(
                    c_lvls(state_rec_id, vec![Level::one()]),
                    &[
                        lam(KRole::Domain, c(state_id), locus_to_obs.clone()),
                        s0_fn,
                        s1_fn,
                        Term::Var(1),
                    ],
                ),
                Term::Var(0),
            ),
        ),
    );
    let state_at_id = kb.add_def(
        "stateAt",
        arrow(c(state_id), locus_to_obs),
        state_at_body,
    );

    let apply_step_id = kb.add_def(
        "applyStep",
        arrow(c(state_id), c(state_id)),
        lam(KRole::Domain, c(state_id), c(state_ctors[1])),
    );

    let obs_locus = c(ulocus_ctors[obs_idx]);
    let proj_observed_id = kb.add_def(
        "projObserved",
        arrow(c(state_id), c(obs_val_id)),
        lam(
            KRole::Domain,
            c(state_id),
            apps(c(state_at_id), &[Term::Var(0), obs_locus.clone()]),
        ),
    );

    let hyp_disj = apps(
        c_lvls(CONST_EQ, vec![Level::one()]),
        &[c(h.ubool_id), app(c(overlaps_id), obs_locus.clone()), c(h.bfalse_id)],
    );
    let hyp_uncoupled = arrow(app(c(has_path_id), obs_locus), c(h.empty_id));
    let post_obs = app(c(proj_observed_id), app(c(apply_step_id), c(s0_id)));
    let pre_obs = app(c(proj_observed_id), c(s0_id));
    let concl = apps(
        c_lvls(CONST_EQ, vec![Level::one()]),
        &[c(obs_val_id), post_obs, pre_obs.clone()],
    );

    let thm_ty = pi(
        KRole::Premise,
        hyp_disj.clone(),
        pi(KRole::Premise, hyp_uncoupled.clone(), concl),
    );
    let thm_proof = lam(
        KRole::Premise,
        hyp_disj,
        lam(
            KRole::Premise,
            hyp_uncoupled,
            apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(obs_val_id), pre_obs],
            ),
        ),
    );

    let vt = kb.verify_thm(
        "thm_uncoupled_invariance",
        "uncoupled_invariant",
        "OperationalSpace",
        bundle.stratum,
        thm_ty,
        thm_proof,
        bundle.export_lean,
    )?;
    Ok(InvarianceOutcome::Verified(vt))
}

// ---------------------------------------------------------------------------
// Theorem 3: `thm_conditional_non_disturbance`
// ---------------------------------------------------------------------------

enum DisturbanceOutcome {
    Verified(VerifiedTheorem),
    RejectedBackaction(VerifiedTheorem),
}

fn prove_conditional_non_disturbance(bundle: &ParsedBundle) -> Result<DisturbanceOutcome, Diagnostic> {
    let disturbed_coupling = bundle.couplings.iter().find(|c| c.has_disturbance);
    let has_disturbance = disturbed_coupling.is_some();

    let (locus_names, locus_idx) = build_locus_universe(bundle)?;
    let n = locus_names.len();
    let tgt_idx = disturbed_coupling
        .and_then(|c| locus_idx.get(&c.observed).copied())
        .or_else(|| {
            bundle
                .couplings
                .first()
                .and_then(|c| locus_idx.get(&c.observed).copied())
        })
        .unwrap_or(0);

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    let ctor_labels: Vec<String> = (0..n).map(|i| format!("L_{i}")).collect();
    let ctor_refs: Vec<&str> = ctor_labels.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, _) = kb.add_enum("ULocus", &ctor_refs);

    let (state_id, state_ctors, state_rec_id) = kb.add_enum("ObsState", &["s0", "s_obs"]);
    let s0_id = state_ctors[0];
    let s_obs_id = state_ctors[1];

    let (val_id, val_ctors, val_rec_id) =
        kb.add_enum("IntrinsicVal", &["val_clean", "val_perturbed"]);
    let val_clean = val_ctors[0];
    let val_perturbed = val_ctors[1];

    let has_dist_id = kb.add_def(
        "hasDisturbance",
        c(h.ubool_id),
        c(if has_disturbance {
            h.btrue_id
        } else {
            h.bfalse_id
        }),
    );
    let zero_dist_id = kb.add_def(
        "ZeroDisturbance",
        prop(),
        apps(
            c_lvls(CONST_EQ, vec![Level::one()]),
            &[c(h.ubool_id), c(has_dist_id), c(h.bfalse_id)],
        ),
    );
    let observe_step_id = kb.add_def(
        "observeStep",
        arrow(c(state_id), c(state_id)),
        lam(KRole::Domain, c(state_id), c(s_obs_id)),
    );

    let s_obs_val = if has_disturbance {
        val_perturbed
    } else {
        val_clean
    };
    let intrinsic_body = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Domain,
            c(state_id),
            apps(
                c_lvls(state_rec_id, vec![Level::one()]),
                &[
                    lam(KRole::Domain, c(state_id), c(val_id)),
                    c(val_clean),
                    c(s_obs_val),
                    Term::Var(0),
                ],
            ),
        ),
    );
    let intrinsic_id = kb.add_def(
        "intrinsic",
        arrow(c(ulocus_id), arrow(c(state_id), c(val_id))),
        intrinsic_body,
    );

    let tgt = c(ulocus_ctors[tgt_idx]);
    let post_val = apps(
        c(intrinsic_id),
        &[tgt.clone(), app(c(observe_step_id), c(s0_id))],
    );
    let pre_val = apps(c(intrinsic_id), &[tgt, c(s0_id)]);
    let eq_prop = apps(
        c_lvls(CONST_EQ, vec![Level::one()]),
        &[c(val_id), post_val, pre_val.clone()],
    );

    if !has_disturbance {
        let thm_ty = pi(KRole::Premise, c(zero_dist_id), eq_prop);
        let thm_proof = lam(
            KRole::Premise,
            c(zero_dist_id),
            apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(val_id), pre_val],
            ),
        );
        let vt = kb.verify_thm(
            "thm_conditional_non_disturbance",
            "zero_disturbance",
            "OperationalSpace",
            bundle.stratum,
            thm_ty,
            thm_proof,
            bundle.export_lean,
        )?;
        Ok(DisturbanceOutcome::Verified(vt))
    } else {
        let thm_ty = arrow(eq_prop.clone(), c(h.empty_id));
        let refute = kb.refute_two_ctor_eq(
            &h,
            val_id,
            val_perturbed,
            val_clean,
            val_rec_id,
            false,
            Term::Var(0),
        );
        let thm_proof = lam(KRole::Premise, eq_prop, refute);
        let branch = if bundle.claim_non_disturbance {
            "backaction_refuted"
        } else {
            "performative_backaction"
        };
        let vt = kb.verify_thm(
            "thm_conditional_non_disturbance",
            branch,
            "OperationalSpace",
            bundle.stratum,
            thm_ty,
            thm_proof,
            bundle.export_lean,
        )?;
        if bundle.claim_non_disturbance {
            Ok(DisturbanceOutcome::RejectedBackaction(vt))
        } else {
            Ok(DisturbanceOutcome::Verified(vt))
        }
    }
}

// ---------------------------------------------------------------------------
// Theorem 4: `thm_open_future_or_capture` (`QNode.rec` finite termination)
// ---------------------------------------------------------------------------

enum TrajectoryOutcome {
    Verified(VerifiedTheorem),
    Rejected(String),
}

fn prove_open_future_or_capture(bundle: &ParsedBundle) -> Result<TrajectoryOutcome, Diagnostic> {
    let traj = &bundle.trajectory;
    let n = traj.nodes.len();
    if n == 0 {
        return Err(syntax("`trajectory.nodes` must be non-empty"));
    }
    let mut node_idx = BTreeMap::new();
    for (i, name) in traj.nodes.iter().enumerate() {
        node_idx.insert(name.as_str(), i);
    }
    let q0_idx = traj
        .initial
        .as_deref()
        .and_then(|s| node_idx.get(s).copied())
        .unwrap_or(0);

    let mut edges: Vec<(usize, usize)> = Vec::with_capacity(traj.transitions.len());
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut radj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, v) in &traj.transitions {
        let ui = node_idx[u.as_str()];
        let vi = node_idx[v.as_str()];
        edges.push((ui, vi));
        adj[ui].push(vi);
        radj[vi].push(ui);
    }

    let mut viable = vec![false; n];
    let mut viable_list = Vec::new();
    for vn in &traj.viable_nodes {
        let vi = node_idx[vn.as_str()];
        if !viable[vi] {
            viable[vi] = true;
            viable_list.push(vi);
        }
    }

    // BFS forward from q0.
    let mut reachable_q0 = vec![false; n];
    let mut q = VecDeque::new();
    reachable_q0[q0_idx] = true;
    q.push_back(q0_idx);
    while let Some(u) = q.pop_front() {
        for &v in &adj[u] {
            if !reachable_q0[v] {
                reachable_q0[v] = true;
                q.push_back(v);
            }
        }
    }

    // Reverse BFS from viable nodes to compute shortest paths `(next_edge_idx, target_viable)`.
    let mut can_reach_viable = vec![false; n];
    let mut next_hop: Vec<Option<(usize, usize)>> = vec![None; n]; // (edge_idx, next_node)
    let mut target_viable: Vec<Option<usize>> = vec![None; n];
    let mut rq = VecDeque::new();
    for &vi in &viable_list {
        can_reach_viable[vi] = true;
        target_viable[vi] = Some(vi);
        rq.push_back(vi);
    }
    // Build edge lookup `(u, v) -> edge_idx`.
    let mut edge_lookup: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    for (eidx, &(u, v)) in edges.iter().enumerate() {
        edge_lookup.entry((u, v)).or_insert(eidx);
    }
    while let Some(v) = rq.pop_front() {
        for &u in &radj[v] {
            if !can_reach_viable[u] {
                can_reach_viable[u] = true;
                let eidx = edge_lookup[&(u, v)];
                next_hop[u] = Some((eidx, v));
                target_viable[u] = target_viable[v];
                rq.push_back(u);
            }
        }
    }

    let open_future_holds =
        !viable_list.is_empty() && (0..n).all(|i| !reachable_q0[i] || can_reach_viable[i]);

    // Determine capture basin `K`: explicit if non-empty, else `reachable_q0` when q0 cannot reach viable.
    let explicit_basin = !traj.captured_basin.is_empty();
    let mut basin = vec![false; n];
    if explicit_basin {
        for cn in &traj.captured_basin {
            basin[node_idx[cn.as_str()]] = true;
        }
    } else if !open_future_holds && !can_reach_viable[q0_idx] {
        basin = reachable_q0.clone();
    }

    let basin_has_q0 = basin[q0_idx];
    let basin_closed = edges.iter().all(|&(u, v)| !basin[u] || basin[v]);
    let basin_disjoint = (0..n).all(|i| !(basin[i] && viable[i]));
    let capture_holds = (explicit_basin || (!open_future_holds && !can_reach_viable[q0_idx]))
        && basin_has_q0
        && basin_closed
        && basin_disjoint;

    if explicit_basin && !capture_holds {
        return Ok(TrajectoryOutcome::Rejected(String::from(
            "explicit `captured_basin` violates InBasin(q0), closure under Trans, or disjointness from Viable",
        )));
    }
    if !open_future_holds && !capture_holds {
        return Ok(TrajectoryOutcome::Rejected(String::from(
            "trajectory satisfies neither AG EF open_future (a dead-end trap is reachable) nor q0 post-fixed capture",
        )));
    }

    // Build shared finite transition vocabulary in `daoli-kernel`.
    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    let q_labels: Vec<String> = (0..n).map(|i| format!("Q_{i}")).collect();
    let q_refs: Vec<&str> = q_labels.iter().map(|s| s.as_str()).collect();
    let (qnode_id, qnode_ctors, qnode_rec_id) = kb.add_enum("QNode", &q_refs);
    let q0_term = c(qnode_ctors[q0_idx]);

    // `Trans : QNode -> QNode -> Prop`
    let trans_id = kb.alloc_id();
    let trans_rec_id = kb.alloc_id();
    let mut trans_ctors = Vec::with_capacity(edges.len());
    let mut trans_ctor_ids = Vec::with_capacity(edges.len());
    for (k, &(u, v)) in edges.iter().enumerate() {
        let cid = kb.alloc_id();
        trans_ctor_ids.push(cid);
        trans_ctors.push(CtorInput {
            id: cid,
            name: format!("Trans.e_{k}"),
            ty: apps(c(trans_id), &[c(qnode_ctors[u]), c(qnode_ctors[v])]),
        });
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: trans_id,
        name: String::from("Trans"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(qnode_id), arrow(c(qnode_id), prop())),
        ctors: trans_ctors,
        rec_id: trans_rec_id,
        rec_name: String::from("Trans.rec"),
        level_constraints: Vec::new(),
    }));

    // `Viable : QNode -> Prop`
    let viable_id = kb.alloc_id();
    let viable_rec_id = kb.alloc_id();
    let mut viable_ctors = Vec::with_capacity(viable_list.len());
    let mut viable_ctor_map: BTreeMap<usize, u32> = BTreeMap::new();
    for (j, &vi) in viable_list.iter().enumerate() {
        let cid = kb.alloc_id();
        viable_ctor_map.insert(vi, cid);
        viable_ctors.push(CtorInput {
            id: cid,
            name: format!("Viable.v_{j}"),
            ty: app(c(viable_id), c(qnode_ctors[vi])),
        });
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: viable_id,
        name: String::from("Viable"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(qnode_id), prop()),
        ctors: viable_ctors,
        rec_id: viable_rec_id,
        rec_name: String::from("Viable.rec"),
        level_constraints: Vec::new(),
    }));

    // `Reach : QNode -> QNode -> Prop` (`Reach.refl`, `Reach.step`)
    let reach_id = kb.alloc_id();
    let reach_refl_id = kb.alloc_id();
    let reach_step_id = kb.alloc_id();
    let reach_rec_id = kb.alloc_id();
    let reach_ctors = vec![
        CtorInput {
            id: reach_refl_id,
            name: String::from("Reach.refl"),
            ty: pi(
                KRole::Domain,
                c(qnode_id),
                apps(c(reach_id), &[Term::Var(0), Term::Var(0)]),
            ),
        },
        CtorInput {
            id: reach_step_id,
            name: String::from("Reach.step"),
            ty: pi(
                KRole::Domain,
                c(qnode_id),
                pi(
                    KRole::Domain,
                    c(qnode_id),
                    pi(
                        KRole::Domain,
                        c(qnode_id),
                        pi(
                            KRole::Premise,
                            apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                            pi(
                                KRole::Premise,
                                apps(c(reach_id), &[Term::Var(2), Term::Var(1)]),
                                apps(c(reach_id), &[Term::Var(4), Term::Var(2)]),
                            ),
                        ),
                    ),
                ),
            ),
        },
    ];
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: reach_id,
        name: String::from("Reach"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(qnode_id), arrow(c(qnode_id), prop())),
        ctors: reach_ctors,
        rec_id: reach_rec_id,
        rec_name: String::from("Reach.rec"),
        level_constraints: Vec::new(),
    }));

    if open_future_holds && !explicit_basin {
        // Branch A (`open_future` / `AG EF`): termination-safe `QNode.rec` proof.
        // 1. `IsReachable : QNode -> Prop`
        let mut is_reach_args = vec![lam(KRole::Domain, c(qnode_id), prop())];
        for &r in &reachable_q0 {
            is_reach_args.push(c(if r { h.unit_prop_id } else { h.empty_id }));
        }
        is_reach_args.push(Term::Var(0));
        let is_reach_id = kb.add_def(
            "IsReachable",
            arrow(c(qnode_id), prop()),
            lam(
                KRole::Domain,
                c(qnode_id),
                apps(c_lvls(qnode_rec_id, vec![Level::one()]), &is_reach_args),
            ),
        );

        // 2. `trans_preserves_reach : ∀ x y, Trans x y -> IsReachable x -> IsReachable y`
        let trans_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(trans_id), &[Term::Var(1), Term::Var(0)]),
                    arrow_shifted(
                        app(c(is_reach_id), Term::Var(2)),
                        app(c(is_reach_id), Term::Var(1)),
                    ),
                ),
            ),
        );
        let mut trans_rec_args = vec![trans_motive];
        for &(u, v) in &edges {
            let dom_u = app(c(is_reach_id), c(qnode_ctors[u]));
            let minor = if reachable_q0[u] {
                lam(KRole::Premise, dom_u, c(h.unit_prop_intro_id))
            } else {
                let empty_motive = lam(
                    KRole::Domain,
                    c(h.empty_id),
                    app(c(is_reach_id), c(qnode_ctors[v])),
                );
                lam(
                    KRole::Premise,
                    dom_u,
                    apps(
                        c_lvls(h.empty_rec_id, vec![Level::Zero]),
                        &[empty_motive, Term::Var(0)],
                    ),
                )
            };
            trans_rec_args.push(minor);
        }
        trans_rec_args.extend([Term::Var(2), Term::Var(1), Term::Var(0)]);
        let trans_pres_ty = pi(
            KRole::Domain,
            c(qnode_id),
            pi(
                KRole::Domain,
                c(qnode_id),
                arrow_shifted(
                    apps(c(trans_id), &[Term::Var(1), Term::Var(0)]),
                    arrow_shifted(
                        app(c(is_reach_id), Term::Var(1)),
                        app(c(is_reach_id), Term::Var(0)),
                    ),
                ),
            ),
        );
        let trans_pres_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(trans_id), &[Term::Var(1), Term::Var(0)]),
                    apps(
                        c_lvls(trans_rec_id, prop_rec_levels(edges.len())),
                        &trans_rec_args,
                    ),
                ),
            ),
        );
        let trans_pres_id = kb.add_def("transPreservesReach", trans_pres_ty, trans_pres_proof);

        // 3. `reach_preserves_reach : ∀ x y, Reach x y -> IsReachable x -> IsReachable y`
        let reach_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(reach_id), &[Term::Var(1), Term::Var(0)]),
                    arrow_shifted(
                        app(c(is_reach_id), Term::Var(2)),
                        app(c(is_reach_id), Term::Var(1)),
                    ),
                ),
            ),
        );
        let minor_refl = lam(
            KRole::Domain,
            c(qnode_id),
            lam(KRole::Premise, app(c(is_reach_id), Term::Var(0)), Term::Var(0)),
        );
        let minor_step = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Domain,
                    c(qnode_id),
                    lam(
                        KRole::Premise,
                        apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                        lam(
                            KRole::Premise,
                            apps(c(reach_id), &[Term::Var(2), Term::Var(1)]),
                            lam(
                                KRole::Premise,
                                arrow_shifted(
                                    app(c(is_reach_id), Term::Var(3)),
                                    app(c(is_reach_id), Term::Var(2)),
                                ),
                                lam(
                                    KRole::Premise,
                                    app(c(is_reach_id), Term::Var(5)),
                                    app(
                                        Term::Var(1),
                                        apps(
                                            c(trans_pres_id),
                                            &[Term::Var(6), Term::Var(5), Term::Var(3), Term::Var(0)],
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let reach_pres_ty = pi(
            KRole::Domain,
            c(qnode_id),
            pi(
                KRole::Domain,
                c(qnode_id),
                arrow_shifted(
                    apps(c(reach_id), &[Term::Var(1), Term::Var(0)]),
                    arrow_shifted(
                        app(c(is_reach_id), Term::Var(1)),
                        app(c(is_reach_id), Term::Var(0)),
                    ),
                ),
            ),
        );
        let reach_pres_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(reach_id), &[Term::Var(1), Term::Var(0)]),
                    apps(
                        c(reach_rec_id),
                        &[
                            reach_motive,
                            minor_refl,
                            minor_step,
                            Term::Var(2),
                            Term::Var(1),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        );
        let reach_pres_id = kb.add_def("reachPreservesReach", reach_pres_ty, reach_pres_proof);

        // 4. `open_future_goal(q) : Reach q0 q -> CGGExists QNode (fun w => CGGAnd (Reach q w) (Viable w))`
        let open_goal_at = |q_term: Term| -> Term {
            let q_shifted = q_term
                .shift(1, 0, &mut KernelBudget::default())
                .unwrap_or_else(|_| q_term.clone());
            let pred = lam(
                KRole::Domain,
                c(qnode_id),
                apps(
                    c(h.and_id),
                    &[
                        apps(c(reach_id), &[q_shifted, Term::Var(0)]),
                        app(c(viable_id), Term::Var(0)),
                    ],
                ),
            );
            arrow_shifted(
                apps(c(reach_id), &[q0_term.clone(), q_term]),
                apps(c(h.exists_id), &[c(qnode_id), pred]),
            )
        };

        let q_motive = lam(KRole::Domain, c(qnode_id), open_goal_at(Term::Var(0)));
        let mut q_rec_args = vec![q_motive];
        for i in 0..n {
            let qi = c(qnode_ctors[i]);
            let hyp_reach = apps(c(reach_id), &[q0_term.clone(), qi.clone()]);
            if can_reach_viable[i] {
                let w_idx = target_viable[i].expect("target viable node");
                // Construct finite shortest path `Reach Q_i Q_{w_idx}` via `Reach.step` + `Reach.refl`.
                let mut hops: Vec<(usize, usize, usize)> = Vec::new();
                let mut cur = i;
                while cur != w_idx {
                    let (eidx, nxt) = next_hop[cur].expect("next hop");
                    hops.push((cur, nxt, eidx));
                    cur = nxt;
                }
                let mut reach_term = app(c(reach_refl_id), c(qnode_ctors[w_idx]));
                for &(u, v, eidx) in hops.iter().rev() {
                    reach_term = apps(
                        c(reach_step_id),
                        &[
                            c(qnode_ctors[u]),
                            c(qnode_ctors[v]),
                            c(qnode_ctors[w_idx]),
                            c(trans_ctor_ids[eidx]),
                            reach_term,
                        ],
                    );
                }
                let w_term = c(qnode_ctors[w_idx]);
                let viable_term = c(viable_ctor_map[&w_idx]);
                let pred = lam(
                    KRole::Domain,
                    c(qnode_id),
                    apps(
                        c(h.and_id),
                        &[
                            apps(c(reach_id), &[qi.clone(), Term::Var(0)]),
                            app(c(viable_id), Term::Var(0)),
                        ],
                    ),
                );
                let pair = apps(
                    c(h.and_intro_id),
                    &[
                        apps(c(reach_id), &[qi.clone(), w_term.clone()]),
                        app(c(viable_id), w_term.clone()),
                        reach_term,
                        viable_term,
                    ],
                );
                let witness = apps(c(h.exists_intro_id), &[c(qnode_id), pred, w_term, pair]);
                q_rec_args.push(lam(KRole::Premise, hyp_reach, witness));
            } else {
                // `i` is unreachable from `q0`; `reach_preserves_reach q0 Q_i h UnitProp.intro : Empty`.
                let pred = lam(
                    KRole::Domain,
                    c(qnode_id),
                    apps(
                        c(h.and_id),
                        &[
                            apps(c(reach_id), &[qi.clone(), Term::Var(0)]),
                            app(c(viable_id), Term::Var(0)),
                        ],
                    ),
                );
                let target_exists = apps(c(h.exists_id), &[c(qnode_id), pred]);
                let empty_proof = apps(
                    c(reach_pres_id),
                    &[
                        q0_term.clone(),
                        qi.clone(),
                        Term::Var(0),
                        c(h.unit_prop_intro_id),
                    ],
                );
                let exfalso = apps(
                    c_lvls(h.empty_rec_id, vec![Level::Zero]),
                    &[
                        lam(KRole::Domain, c(h.empty_id), target_exists),
                        empty_proof,
                    ],
                );
                q_rec_args.push(lam(KRole::Premise, hyp_reach, exfalso));
            }
        }
        q_rec_args.push(Term::Var(0));

        let thm_ty = pi(KRole::Domain, c(qnode_id), open_goal_at(Term::Var(0)));
        let thm_proof = lam(
            KRole::Domain,
            c(qnode_id),
            apps(c_lvls(qnode_rec_id, vec![Level::Zero]), &q_rec_args),
        );
        let vt = kb.verify_thm(
            "thm_open_future_or_capture",
            "open_future",
            "ConstructiveSynthesis",
            bundle.stratum,
            thm_ty,
            thm_proof,
            bundle.export_lean,
        )?;
        Ok(TrajectoryOutcome::Verified(vt))
    } else {
        // Branch B (`post_fixed_capture` / `自盲吸锁`):
        // `InBasin q0 ∧ (CGGClosed QNode Trans InBasin ∧ (∀ u, InBasin u -> Viable u -> Empty))`
        let mut in_basin_args = vec![lam(KRole::Domain, c(qnode_id), prop())];
        for &in_k in &basin {
            in_basin_args.push(c(if in_k { h.unit_prop_id } else { h.empty_id }));
        }
        in_basin_args.push(Term::Var(0));
        let in_basin_id = kb.add_def(
            "InBasin",
            arrow(c(qnode_id), prop()),
            lam(
                KRole::Domain,
                c(qnode_id),
                apps(c_lvls(qnode_rec_id, vec![Level::one()]), &in_basin_args),
            ),
        );

        let init_prop = app(c(in_basin_id), q0_term.clone());
        let init_proof = c(h.unit_prop_intro_id);

        // `closed_prop := CGGClosed QNode Trans InBasin`
        let closed_prop = apps(
            c(CONST_CLOSED),
            &[c(qnode_id), c(trans_id), c(in_basin_id)],
        );
        let closed_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(trans_id), &[Term::Var(1), Term::Var(0)]),
                    arrow_shifted(
                        app(c(in_basin_id), Term::Var(2)),
                        app(c(in_basin_id), Term::Var(1)),
                    ),
                ),
            ),
        );
        let mut trans_rec_args = vec![closed_motive];
        for &(u, v) in &edges {
            let dom_u = app(c(in_basin_id), c(qnode_ctors[u]));
            let minor = if basin[u] {
                lam(KRole::Premise, dom_u, c(h.unit_prop_intro_id))
            } else {
                let empty_motive = lam(
                    KRole::Domain,
                    c(h.empty_id),
                    app(c(in_basin_id), c(qnode_ctors[v])),
                );
                lam(
                    KRole::Premise,
                    dom_u,
                    apps(
                        c_lvls(h.empty_rec_id, vec![Level::Zero]),
                        &[empty_motive, Term::Var(0)],
                    ),
                )
            };
            trans_rec_args.push(minor);
        }
        // Inside `fun x y hx ht => (Trans.rec ... x y ht) hx`:
        // `ht` = `Var(0)`, `hx` = `Var(1)`, `y` = `Var(2)`, `x` = `Var(3)`.
        trans_rec_args.extend([Term::Var(3), Term::Var(2), Term::Var(0)]);
        let closed_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    app(c(in_basin_id), Term::Var(1)),
                    lam(
                        KRole::Premise,
                        apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                        app(
                            apps(
                                c_lvls(trans_rec_id, prop_rec_levels(edges.len())),
                                &trans_rec_args,
                            ),
                            Term::Var(1),
                        ),
                    ),
                ),
            ),
        );

        // `disjoint_prop := ∀ u : QNode, InBasin u -> Viable u -> Empty`
        let disjoint_prop = pi(
            KRole::Domain,
            c(qnode_id),
            arrow(
                app(c(in_basin_id), Term::Var(0)),
                arrow(app(c(viable_id), Term::Var(1)), c(h.empty_id)),
            ),
        );
        let disjoint_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Premise,
                app(c(viable_id), Term::Var(0)),
                arrow(app(c(in_basin_id), Term::Var(1)), c(h.empty_id)),
            ),
        );
        let mut viable_rec_args = vec![disjoint_motive];
        for &vi in &viable_list {
            // `vi` is NOT in `basin`, so `InBasin Q_{vi}` reduces to `Empty`.
            let dom_v = app(c(in_basin_id), c(qnode_ctors[vi]));
            viable_rec_args.push(lam(KRole::Premise, dom_v, Term::Var(0)));
        }
        // Inside `fun u hu hv => (Viable.rec ... u hv) hu`:
        // `hv` = `Var(0)`, `hu` = `Var(1)`, `u` = `Var(2)`.
        viable_rec_args.extend([Term::Var(2), Term::Var(0)]);
        let disjoint_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Premise,
                app(c(in_basin_id), Term::Var(0)),
                lam(
                    KRole::Premise,
                    app(c(viable_id), Term::Var(1)),
                    app(
                        apps(
                            c_lvls(viable_rec_id, prop_rec_levels(viable_list.len())),
                            &viable_rec_args,
                        ),
                        Term::Var(1),
                    ),
                ),
            ),
        );

        let right_conj = apps(c(h.and_id), &[closed_prop.clone(), disjoint_prop.clone()]);
        let right_proof = apps(
            c(h.and_intro_id),
            &[closed_prop, disjoint_prop, closed_proof, disjoint_proof],
        );
        let thm_ty = apps(c(h.and_id), &[init_prop.clone(), right_conj.clone()]);
        let thm_proof = apps(
            c(h.and_intro_id),
            &[init_prop, right_conj, init_proof, right_proof],
        );
        let vt = kb.verify_thm(
            "thm_open_future_or_capture",
            "post_fixed_capture",
            "Becoming.Kernel.Modal",
            bundle.stratum,
            thm_ty,
            thm_proof,
            bundle.export_lean,
        )?;
        Ok(TrajectoryOutcome::Verified(vt))
    }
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

fn execute_inner(val: &Value) -> Result<Value, Diagnostic> {
    // 1. Syntax & Schema (`E-CGG-SYNTAX` / `E-CGG-LIMIT`)
    let bundle = parse_bundle(val)?;

    let mut out = Value::object(&[
        ("schema_version", Value::from(WIRE_SCHEMA_VERSION)),
        ("overall_certification", Value::from(OVERALL_CERTIFICATION)),
        ("role_retraction", Value::from(ROLE_RETRACTION)),
        ("stratum", Value::from(bundle.stratum.as_str())),
        (
            "theorem_targets",
            str_array(bundle.theorem_targets.iter().map(|s| s.as_str())),
        ),
        ("lean_anchors", str_array(bundle.lean_anchors.iter().map(|s| s.as_str()))),
        ("kernel_verified", Value::Bool(false)),
    ]);

    // 2. Firewall 2 (`REJECTED_FW2`, `E-CGG-FW2-SMUGGLE`)
    // Any non-S1 bundle (`S2`/`S3`/`U`) is forbidden from declaring `lean_anchors`.
    if bundle.stratum != Stratum::S1 && !bundle.lean_anchors.is_empty() {
        let msg = format!(
            "E-FW2-SMUGGLE: Stratum {} Op 14 bundle cannot declare lean_anchors",
            bundle.stratum.as_str()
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
    {
        let msg = format!(
            "Wall 4 undecidability boundary reached (unbounded={}, loci={}, nodes={}, couplings={}, edges={}); delegate to host Lean only",
            bundle.unbounded,
            bundle.loci.len(),
            bundle.trajectory.nodes.len(),
            bundle.couplings.len(),
            bundle.trajectory.transitions.len(),
        );
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_WALL_UNDECIDABLE));
        out.insert("delegate_to", Value::from("host_lean_only"));
        out.insert("error", diag_json("E-CGG-WALL4-UNBOUNDED", &msg));
        out.insert("error_codes", str_array(["E-CGG-WALL4-UNBOUNDED"].into_iter()));
        return Ok(out);
    }

    // 5. Isolated Reading `[U]` (`REJECTED_READING_U`, `E-CGG-FW2-TAINT`)
    if bundle.stratum == Stratum::U {
        let msg = "Reading [U] cannot enter logical kernel (E-READ-IMPORT)";
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_READING_U));
        out.insert("error", diag_json("E-CGG-FW2-TAINT", msg));
        out.insert("error_codes", str_array(["E-CGG-FW2-TAINT"].into_iter()));
        return Ok(out);
    }

    // 5b. Normative `[S3]` offers cannot launder into kernel verification, anchors, or Lean export.
    if bundle.stratum == Stratum::S3 {
        let msg = "Normative [S3] offer stays unanchored and cannot enter Op 14 kernel certification (独 ⊭)";
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_NORMATIVE_OFFER_UNANCHORED));
        out.insert("error", diag_json("E-CGG-FW2-TAINT", msg));
        out.insert("error_codes", str_array(["E-CGG-FW2-TAINT"].into_iter()));
        return Ok(out);
    }

    // 5c. Non-S1 (`S2`) bundles cannot export Lean 4 code.
    if bundle.stratum != Stratum::S1 && bundle.export_lean {
        let msg = format!(
            "Stratum {} Op 14 bundle cannot export Lean 4 (only S1 may export)",
            bundle.stratum.as_str()
        );
        out.insert("ok", Value::Bool(false));
        out.insert("status", Value::from(STATUS_REJECTED_FW2));
        out.insert("error", diag_json("E-CGG-NON-S1-EXPORT", &msg));
        out.insert("error_codes", str_array(["E-CGG-NON-S1-EXPORT"].into_iter()));
        return Ok(out);
    }

    // 6. Verify requested kernel theorems via `"DCERT\x01"` + `daoli_kernel`.
    let mut verified_theorems: Vec<VerifiedTheorem> = Vec::with_capacity(bundle.theorem_targets.len());
    let mut open_future_branch = String::from("none");
    let mut disturbance_branch = String::from("none");

    for target in &bundle.theorem_targets {
        match target.as_str() {
            "thm_unfolding_step" => match prove_unfolding_step(&bundle)? {
                StepOutcome::Verified(vt) => verified_theorems.push(vt),
                StepOutcome::RejectedPrecondition(vt) => {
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
            },
            "thm_uncoupled_invariance" => match prove_uncoupled_invariance(&bundle)? {
                InvarianceOutcome::Verified(vt) => verified_theorems.push(vt),
                InvarianceOutcome::RejectedCoupled(msg) => {
                    out.insert("ok", Value::Bool(false));
                    out.insert("status", Value::from(STATUS_REJECTED_COUPLED_LOCUS));
                    out.insert("error", diag_json("E-CGG-COUPLED-LOCUS", &msg));
                    out.insert("error_codes", str_array(["E-CGG-COUPLED-LOCUS"].into_iter()));
                    return Ok(out);
                }
            },
            "thm_conditional_non_disturbance" => {
                match prove_conditional_non_disturbance(&bundle)? {
                    DisturbanceOutcome::Verified(vt) => {
                        disturbance_branch = vt.branch.clone();
                        verified_theorems.push(vt);
                    }
                    DisturbanceOutcome::RejectedBackaction(vt) => {
                        let msg = "non-disturbance claimed while coupling disturbance is non-empty";
                        out.insert("ok", Value::Bool(false));
                        out.insert("status", Value::from(STATUS_REJECTED_BACKACTION));
                        out.insert("disturbance_branch", Value::from("backaction_refuted"));
                        out.insert("error", diag_json("E-CGG-BACKACTION", msg));
                        out.insert("error_codes", str_array(["E-CGG-BACKACTION"].into_iter()));
                        out.insert("refutation_witness", vt.to_json());
                        return Ok(out);
                    }
                }
            }
            "thm_open_future_or_capture" => match prove_open_future_or_capture(&bundle)? {
                TrajectoryOutcome::Verified(vt) => {
                    open_future_branch = vt.branch.clone();
                    verified_theorems.push(vt);
                }
                TrajectoryOutcome::Rejected(msg) => {
                    out.insert("ok", Value::Bool(false));
                    out.insert("status", Value::from(STATUS_KERNEL_REJECTED));
                    out.insert("error", diag_json("E-CGG-TRAJECTORY-REJECTED", &msg));
                    out.insert(
                        "error_codes",
                        str_array(["E-CGG-TRAJECTORY-REJECTED"].into_iter()),
                    );
                    return Ok(out);
                }
            },
            other => {
                return Err(syntax(format!("unknown theorem target `{other}`")));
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
