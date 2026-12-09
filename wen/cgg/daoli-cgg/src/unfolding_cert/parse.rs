use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::rat::Rat as CoreRat;

use crate::ir::{Diagnostic, Stratum};
use crate::json::Value;
use crate::wire_v1::WIRE_SCHEMA_VERSION;


pub const MAX_CGG_UNFOLDING_NODES: usize = 64;
pub const MAX_CGG_COUPLINGS: usize = 128;
pub const MAX_CGG_TRAJECTORY_EDGES: usize = 256;
pub const MAX_SUPPORT_FLOW_DEN: u64 = 256;
pub const MAX_SUPPORT_FLOW_NAT: u64 = 256;
pub(super) const MAX_RATIONAL_DIGITS: usize = 4096;
pub(super) const GOAL_ROOT_ID: u32 = 10_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum TargetBranch {
    OpenFuture,
    Capture,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Op14TheoremKind {
    UnfoldingStep,
    UncoupledInvariance,
    ConditionalNonDisturbance,
    OpenFutureOrCapture,
}

impl Op14TheoremKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::UnfoldingStep => "thm_unfolding_step",
            Self::UncoupledInvariance => "thm_uncoupled_invariance",
            Self::ConditionalNonDisturbance => "thm_conditional_non_disturbance",
            Self::OpenFutureOrCapture => "thm_open_future_or_capture",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "thm_unfolding_step" => Some(Self::UnfoldingStep),
            "thm_uncoupled_invariance" => Some(Self::UncoupledInvariance),
            "thm_conditional_non_disturbance" => Some(Self::ConditionalNonDisturbance),
            "thm_open_future_or_capture" => Some(Self::OpenFutureOrCapture),
            _ => None,
        }
    }
}

pub const STATUS_FINITE_MODEL_PROVED: &str = "FINITE_MODEL_PROPERTY_PROVED";
pub const STATUS_NORMATIVE_OFFER_UNANCHORED: &str = "NORMATIVE_OFFER_UNANCHORED";
pub const STATUS_WALL_UNDECIDABLE: &str = "WALL_UNDECIDABLE_DELEGATE";
pub const STATUS_REJECTED_COUPLED_LOCUS: &str = "REJECTED_COUPLED_LOCUS";
pub const STATUS_REJECTED_BACKACTION: &str = "REJECTED_BACKACTION_PRESENT";
pub const STATUS_REJECTED_RESERVE_DEPLETED: &str = "REJECTED_RESERVE_DEPLETED";

pub(super) const UNMAPPED_MARKERS: [&str; 3] = ["依然未知", "unmapped_yet", "UNMAPPED_YET"];

pub(super) const ALL_THEOREMS: [&str; 4] = [
    "thm_unfolding_step",
    "thm_uncoupled_invariance",
    "thm_conditional_non_disturbance",
    "thm_open_future_or_capture",
];

// ---------------------------------------------------------------------------
// Parsing & Validation
// ---------------------------------------------------------------------------

pub(super) fn syntax(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::err("E-CGG-SYNTAX", msg)
}

pub(super) fn parse_stratum(s: &str) -> Option<Stratum> {
    match s {
        "S1" => Some(Stratum::S1),
        "S2" => Some(Stratum::S2),
        "S3" => Some(Stratum::S3),
        "U" => Some(Stratum::U),
        _ => None,
    }
}

pub(super) fn is_true(v: Option<&Value>) -> bool {
    v.and_then(|x| x.as_bool()) == Some(true)
}

pub(super) fn is_unmapped_marker(s: &str) -> bool {
    UNMAPPED_MARKERS.contains(&s)
}

pub(super) fn all_digits(s: &str) -> bool {
    !s.is_empty() && s.len() <= MAX_RATIONAL_DIGITS && s.bytes().all(|b| b.is_ascii_digit())
}

pub(super) fn is_exact_rational(s: &str) -> bool {
    let Some((num, den)) = s.split_once('/') else {
        return false;
    };
    let num_digits = num.strip_prefix('-').unwrap_or(num);
    all_digits(num_digits) && all_digits(den) && den.bytes().any(|b| b != b'0')
}

pub(super) fn looks_rational(s: &str) -> bool {
    s.contains('/')
        && s.bytes().any(|b| b.is_ascii_digit())
        && s.bytes()
            .all(|b| b.is_ascii_digit() || b == b'-' || b == b'/')
}

pub(super) fn is_signed_int_str(s: &str) -> bool {
    let digits = s.strip_prefix('-').unwrap_or(s);
    all_digits(digits)
}

pub(super) fn parse_rat_str(s: &str, path: &str) -> Result<CoreRat, Diagnostic> {
    if is_exact_rational(s) {
        let (num, den) = s.split_once('/').expect("checked by is_exact_rational");
        CoreRat::from_strings_normalized(num, den)
            .map_err(|e| syntax(format!("invalid exact rational `{path}` = `{s}`: {e}")))
    } else if is_signed_int_str(s) {
        CoreRat::from_strings_normalized(s, "1")
            .map_err(|e| syntax(format!("invalid exact integer `{path}` = `{s}`: {e}")))
    } else {
        Err(syntax(format!(
            "`{path}` = `{s}` is not an exact \"p/q\" rational (q > 0) or integer"
        )))
    }
}

pub(super) fn parse_optional_rat(
    v: Option<&Value>,
    path: &str,
    unmapped: &mut Vec<String>,
) -> Result<Option<(CoreRat, String)>, Diagnostic> {
    match v {
        None | Some(Value::Null) => Ok(None),
        Some(Value::Int(n)) => Ok(Some((CoreRat::integer(*n), format!("{n}/1")))),
        Some(Value::String(s)) => {
            if is_unmapped_marker(s) {
                push_unique(unmapped, String::from(path));
                return Ok(None);
            }
            let r = parse_rat_str(s, path)?;
            Ok(Some((r, s.clone())))
        }
        Some(_) => Err(syntax(format!(
            "`{path}` must be an exact \"p/q\" rational string or integer"
        ))),
    }
}

pub(super) fn validate_exact_datum(v: &Value, path: &str, unmapped: &mut Vec<String>) -> Result<(), Diagnostic> {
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

pub(super) fn push_unique(items: &mut Vec<String>, s: String) {
    if !items.contains(&s) {
        items.push(s);
    }
}

pub(super) fn check_schema_version(v: &Value) -> Result<(), Diagnostic> {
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

pub(super) fn parse_string_list(v: &Value, key: &str) -> Result<Vec<String>, Diagnostic> {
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

#[derive(Clone, Debug)]
pub(super) struct ScaledSupportFlow {
    pub(super) locus: String,
    pub(super) reserve_before: u64,
    pub(super) supply: u64,
    pub(super) draw: u64,
    pub(super) floor: u64,
}

#[derive(Clone, Debug)]
pub(super) struct SupportFlowTable {
    pub(super) common_den: u64,
    pub(super) flows: Vec<ScaledSupportFlow>,
}

impl SupportFlowTable {
    pub(super) fn empty() -> Self {
        Self {
            common_den: 1,
            flows: Vec::new(),
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.flows.is_empty()
    }

    pub(super) fn first_depleted_index(&self) -> Option<usize> {
        self.flows
            .iter()
            .position(|f| f.reserve_before + f.supply < f.draw + f.floor)
    }
}

#[derive(Clone, Debug)]
pub(super) struct FiberTableSpec {
    pub(super) states: Vec<String>,
    pub(super) obs_vals: Vec<String>,
    /// `fiber_map[s_idx] = obs_idx`
    pub(super) fiber_map: Vec<usize>,
    /// `post_step[s_idx] = next_s_idx`
    pub(super) post_step: Vec<usize>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FiberTableOutcome {
    Clean,
    DynamicFiberSplit { s1: usize, s2: usize },
    StaticCollision { s1: usize, s2: usize },
    StepDisturbed { s1: usize, s2: usize },
}

impl FiberTableSpec {
    pub(super) fn classify(&self) -> FiberTableOutcome {
        let n = self.states.len();
        // Prefer dynamic FiberSplit: same pre-observation, distinct states, distinct post-observations.
        for i in 0..n {
            for j in (i + 1)..n {
                if self.fiber_map[i] == self.fiber_map[j]
                    && self.fiber_map[self.post_step[i]] != self.fiber_map[self.post_step[j]]
                {
                    return FiberTableOutcome::DynamicFiberSplit { s1: i, s2: j };
                }
            }
        }
        // Static observational collision: distinct states merged by fiberMap.
        for i in 0..n {
            for j in (i + 1)..n {
                if self.fiber_map[i] == self.fiber_map[j] {
                    return FiberTableOutcome::StaticCollision { s1: i, s2: j };
                }
            }
        }
        // Direct postStep state disturbance.
        for i in 0..n {
            if self.post_step[i] != i {
                return FiberTableOutcome::StepDisturbed {
                    s1: i,
                    s2: self.post_step[i],
                };
            }
        }
        FiberTableOutcome::Clean
    }
}

#[derive(Clone)]
pub(super) struct ParsedLocus {
    pub(super) id: String,
    #[allow(dead_code)]
    pub(super) kind: String,
}

#[derive(Clone)]
pub(super) struct ParsedCoupling {
    pub(super) observer: String,
    pub(super) observed: String,
    pub(super) has_disturbance: bool,
    pub(super) fiber_table: Option<FiberTableSpec>,
}

#[derive(Clone)]
pub(super) struct ParsedStep {
    #[allow(dead_code)]
    pub(super) verb: String,
    pub(super) preconditions_hold: bool,
    pub(super) expected_step_admissible: bool,
    pub(super) mutated_loci: Vec<String>,
    pub(super) observed_locus: String,
    pub(super) coupled_loci: Vec<String>,
    pub(super) causal_edges: Vec<(String, String)>,
}

#[derive(Clone)]
pub(super) struct ParsedMultiStep {
    pub(super) step_index: u32,
    pub(super) stratum: Stratum,
    pub(super) lean_anchors: Vec<String>,
    pub(super) verb: String,
    pub(super) preconditions_hold: bool,
    pub(super) expected_step_admissible: bool,
    pub(super) mutated_loci: Vec<String>,
    pub(super) observed_locus: String,
    pub(super) coupled_loci: Vec<String>,
    pub(super) causal_edges: Vec<(String, String)>,
    pub(super) claim_non_disturbance: bool,
    pub(super) couplings: Vec<ParsedCoupling>,
    pub(super) raw_couplings_val: Option<Value>,
    pub(super) reserve_before: Option<(CoreRat, String)>,
    pub(super) reserve_after: Option<(CoreRat, String)>,
    pub(super) floor: Option<(CoreRat, String)>,
    pub(super) reserve_depleted: bool,
}

impl ParsedMultiStep {
    pub(super) fn to_parsed_step(&self) -> ParsedStep {
        ParsedStep {
            verb: self.verb.clone(),
            preconditions_hold: self.preconditions_hold,
            expected_step_admissible: self.expected_step_admissible,
            mutated_loci: self.mutated_loci.clone(),
            observed_locus: self.observed_locus.clone(),
            coupled_loci: self.coupled_loci.clone(),
            causal_edges: self.causal_edges.clone(),
        }
    }
}

#[derive(Clone)]
pub(super) struct ParsedTrajectory {
    pub(super) nodes: Vec<String>,
    pub(super) initial: Option<String>,
    pub(super) transitions: Vec<(String, String)>,
    pub(super) viable_nodes: Vec<String>,
    pub(super) captured_basin: Vec<String>,
}

#[derive(Clone)]
pub(super) struct ParsedBundle {
    pub(super) stratum: Stratum,
    pub(super) effective_stratum: Stratum,
    pub(super) export_lean: bool,
    pub(super) emit_goal_dcert: bool,
    pub(super) lean_anchors: Vec<String>,
    pub(super) step_forbidden_anchors: Option<(Stratum, String)>,
    pub(super) u_mixed_taint: bool,
    pub(super) verb_schema_forbidden_anchors: Option<(Stratum, String)>,
    pub(super) unmapped_slots: Vec<String>,
    pub(super) unbounded: bool,
    pub(super) claim_non_disturbance: bool,
    pub(super) target_branch: Option<TargetBranch>,
    pub(super) theorem_targets: Vec<String>,
    pub(super) caller_goal_dcert: Option<Vec<u8>>,
    pub(super) caller_goal_dcerts: BTreeMap<String, Vec<u8>>,
    pub(super) caller_goal_sha256: Option<String>,
    pub(super) caller_goal_sha256s: BTreeMap<String, String>,
    pub(super) loci: Vec<ParsedLocus>,
    pub(super) couplings: Vec<ParsedCoupling>,
    pub(super) support_flows: SupportFlowTable,
    pub(super) step: ParsedStep,
    pub(super) steps: Vec<ParsedMultiStep>,
    pub(super) trajectory: ParsedTrajectory,
}

pub(super) fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub(super) fn decode_dcert_value(v: &Value, path: &str) -> Result<Vec<u8>, Diagnostic> {
    match v {
        Value::Array(arr) => {
            let mut bytes = Vec::with_capacity(arr.len());
            for (i, item) in arr.iter().enumerate() {
                let n = item.as_i64().ok_or_else(|| {
                    syntax(format!("`{path}[{i}]` must be an integer byte 0..=255"))
                })?;
                if !(0..=255).contains(&n) {
                    return Err(syntax(format!("`{path}[{i}]` = {n} out of byte range 0..=255")));
                }
                bytes.push(n as u8);
            }
            Ok(bytes)
        }
        Value::String(s) => {
            let raw = s.as_bytes();
            if raw.len() % 2 != 0 {
                return Err(syntax(format!("`{path}` hex string must have even length")));
            }
            let mut bytes = Vec::with_capacity(raw.len() / 2);
            let mut i = 0;
            while i < raw.len() {
                let hi = hex_nibble(raw[i]).ok_or_else(|| {
                    syntax(format!("`{path}` contains non-hex character"))
                })?;
                let lo = hex_nibble(raw[i + 1]).ok_or_else(|| {
                    syntax(format!("`{path}` contains non-hex character"))
                })?;
                bytes.push((hi << 4) | lo);
                i += 2;
            }
            Ok(bytes)
        }
        _ => Err(syntax(format!(
            "`{path}` must be a byte array or hex string"
        ))),
    }
}

pub(super) fn parse_caller_goals(
    root: &Value,
    bundle: &Value,
) -> Result<
    (
        Option<Vec<u8>>,
        BTreeMap<String, Vec<u8>>,
        Option<String>,
        BTreeMap<String, String>,
    ),
    Diagnostic,
> {
    let mut flat: Option<Vec<u8>> = None;
    let mut by_thm: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut flat_sha: Option<String> = None;
    let mut sha_by_thm: BTreeMap<String, String> = BTreeMap::new();

    for (src_name, container) in [("bundle", bundle), ("root", root)] {
        if let Some(v) = container.get("goal_dcert") {
            match v {
                Value::Null => {}
                Value::Object(map) => {
                    for (k, val) in map {
                        if !matches!(val, Value::Null) {
                            by_thm.insert(
                                k.clone(),
                                decode_dcert_value(val, &format!("{src_name}.goal_dcert.{k}"))?,
                            );
                        }
                    }
                }
                _ => {
                    flat = Some(decode_dcert_value(v, &format!("{src_name}.goal_dcert"))?);
                }
            }
        }
        if let Some(v) = container.get("goal_dcerts") {
            match v {
                Value::Null => {}
                Value::Object(map) => {
                    for (k, val) in map {
                        if !matches!(val, Value::Null) {
                            by_thm.insert(
                                k.clone(),
                                decode_dcert_value(val, &format!("{src_name}.goal_dcerts.{k}"))?,
                            );
                        }
                    }
                }
                _ => {
                    return Err(syntax(format!(
                        "`{src_name}.goal_dcerts` must be a JSON object mapping theorem names to byte arrays or hex strings"
                    )));
                }
            }
        }
        if let Some(v) = container.get("goal_sha256") {
            match v {
                Value::Null => {}
                Value::String(s) => {
                    flat_sha = Some(s.to_ascii_lowercase());
                }
                Value::Object(map) => {
                    for (k, val) in map {
                        if !matches!(val, Value::Null) {
                            let s = val.as_str().ok_or_else(|| {
                                syntax(format!("`{src_name}.goal_sha256.{k}` must be a string"))
                            })?;
                            sha_by_thm.insert(k.clone(), s.to_ascii_lowercase());
                        }
                    }
                }
                _ => {
                    return Err(syntax(format!(
                        "`{src_name}.goal_sha256` must be a sha256 hex string or object"
                    )));
                }
            }
        }
        if let Some(v) = container.get("goal_sha256s") {
            match v {
                Value::Null => {}
                Value::Object(map) => {
                    for (k, val) in map {
                        if !matches!(val, Value::Null) {
                            let s = val.as_str().ok_or_else(|| {
                                syntax(format!("`{src_name}.goal_sha256s.{k}` must be a string"))
                            })?;
                            sha_by_thm.insert(k.clone(), s.to_ascii_lowercase());
                        }
                    }
                }
                _ => {
                    return Err(syntax(format!(
                        "`{src_name}.goal_sha256s` must be a JSON object mapping theorem names to sha256 hex strings"
                    )));
                }
            }
        }
    }
    Ok((flat, by_thm, flat_sha, sha_by_thm))
}

pub(super) fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

pub(super) fn lcm_u128(a: u128, b: u128) -> Option<u128> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    let g = gcd_u128(a, b);
    (a / g).checked_mul(b)
}

pub(super) fn parse_nonneg_exact_rat(
    v: &Value,
    path: &str,
    unmapped: &mut Vec<String>,
) -> Result<Option<(u128, u128)>, Diagnostic> {
    match v {
        Value::Int(n) => {
            if *n < 0 {
                return Err(syntax(format!(
                    "`{path}` = {n} must be a non-negative integer or exact \"p/q\" rational"
                )));
            }
            Ok(Some((*n as u128, 1)))
        }
        Value::String(s) => {
            if is_unmapped_marker(s) {
                push_unique(unmapped, String::from(path));
                return Ok(None);
            }
            if let Some((num_s, den_s)) = s.split_once('/') {
                if num_s.starts_with('-') {
                    return Err(syntax(format!(
                        "`{path}` = `{s}` must be non-negative"
                    )));
                }
                if !all_digits(num_s) || !all_digits(den_s) || !den_s.bytes().any(|b| b != b'0') {
                    return Err(syntax(format!(
                        "`{path}` = `{s}` is not a non-negative exact \"p/q\" rational (q > 0)"
                    )));
                }
                let num = num_s.parse::<u128>().map_err(|_| {
                    Diagnostic::err(
                        "E-CGG-LIMIT",
                        format!("`{path}` numerator exceeds bounded exact rational range"),
                    )
                })?;
                let den = den_s.parse::<u128>().map_err(|_| {
                    Diagnostic::err(
                        "E-CGG-LIMIT",
                        format!("`{path}` denominator exceeds bounded exact rational range"),
                    )
                })?;
                let g = gcd_u128(num, den);
                Ok(Some((num / g, den / g)))
            } else {
                if s.starts_with('-') {
                    return Err(syntax(format!(
                        "`{path}` = `{s}` must be non-negative"
                    )));
                }
                if !all_digits(s) {
                    return Err(syntax(format!(
                        "`{path}` = `{s}` must be a non-negative integer or exact \"p/q\" rational"
                    )));
                }
                let num = s.parse::<u128>().map_err(|_| {
                    Diagnostic::err(
                        "E-CGG-LIMIT",
                        format!("`{path}` integer exceeds bounded exact rational range"),
                    )
                })?;
                Ok(Some((num, 1)))
            }
        }
        _ => Err(syntax(format!(
            "`{path}` must be a non-negative integer or exact \"p/q\" rational string"
        ))),
    }
}

pub(super) fn parse_support_flows(
    bundle: &Value,
    step_obj: Option<&Value>,
    unmapped: &mut Vec<String>,
) -> Result<SupportFlowTable, Diagnostic> {
    let raw = match bundle.get("support_flows") {
        Some(v) if !matches!(v, Value::Null) => Some(v),
        _ => match step_obj.and_then(|s| s.get("support_flows")) {
            Some(v) if !matches!(v, Value::Null) => Some(v),
            _ => None,
        },
    };
    let Some(val) = raw else {
        return Ok(SupportFlowTable::empty());
    };
    let arr = val
        .as_array()
        .ok_or_else(|| syntax("`support_flows` must be an array"))?;
    if arr.is_empty() {
        return Ok(SupportFlowTable::empty());
    }
    if arr.len() > MAX_CGG_UNFOLDING_NODES {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!(
                "`support_flows` length {} exceeds MAX_CGG_UNFOLDING_NODES ({MAX_CGG_UNFOLDING_NODES})",
                arr.len()
            ),
        ));
    }

    let mut raw_flows: Vec<(String, (u128, u128), (u128, u128), (u128, u128), (u128, u128))> =
        Vec::with_capacity(arr.len());
    let mut saw_unmapped = false;
    let mut common_den: u128 = 1;

    for (i, item) in arr.iter().enumerate() {
        if item.as_object().is_none() {
            return Err(syntax(format!("`support_flows[{i}]` must be an object")));
        }
        let locus = item
            .str("locus")
            .ok_or_else(|| syntax(format!("`support_flows[{i}].locus` must be a string")))?;
        if locus.is_empty() {
            return Err(syntax(format!("`support_flows[{i}].locus` must be non-empty")));
        }
        if is_unmapped_marker(locus) {
            push_unique(unmapped, format!("support_flows[{i}].locus"));
            saw_unmapped = true;
        }
        let mut get_rat = |field: &str| -> Result<Option<(u128, u128)>, Diagnostic> {
            let v = item.get(field).ok_or_else(|| {
                syntax(format!("missing `support_flows[{i}].{field}`"))
            })?;
            parse_nonneg_exact_rat(v, &format!("support_flows[{i}].{field}"), unmapped)
        };
        let r = get_rat("reserve_before")?;
        let s = get_rat("supply")?;
        let d = get_rat("draw")?;
        let f = get_rat("floor")?;
        let (Some(r), Some(s), Some(d), Some(f)) = (r, s, d, f) else {
            saw_unmapped = true;
            continue;
        };
        for &(_, q) in &[r, s, d, f] {
            common_den = lcm_u128(common_den, q).ok_or_else(|| {
                Diagnostic::err(
                    "E-CGG-LIMIT",
                    format!("`support_flows` common denominator overflowed > {MAX_SUPPORT_FLOW_DEN}"),
                )
            })?;
            if common_den > MAX_SUPPORT_FLOW_DEN as u128 {
                return Err(Diagnostic::err(
                    "E-CGG-LIMIT",
                    format!(
                        "`support_flows` common denominator {common_den} exceeds limit {MAX_SUPPORT_FLOW_DEN}"
                    ),
                ));
            }
        }
        raw_flows.push((String::from(locus), r, s, d, f));
    }

    if saw_unmapped {
        return Ok(SupportFlowTable::empty());
    }

    let mut scaled = Vec::with_capacity(raw_flows.len());
    for (i, (locus, (rn, rd), (sn, sd), (dn, dd), (fn_, fd))) in raw_flows.into_iter().enumerate() {
        let scale = |num: u128, den: u128, field: &str| -> Result<u64, Diagnostic> {
            let mult = common_den / den;
            let v = num.checked_mul(mult).ok_or_else(|| {
                Diagnostic::err(
                    "E-CGG-LIMIT",
                    format!("`support_flows[{i}].{field}` scaled value overflowed > {MAX_SUPPORT_FLOW_NAT}"),
                )
            })?;
            if v > MAX_SUPPORT_FLOW_NAT as u128 {
                return Err(Diagnostic::err(
                    "E-CGG-LIMIT",
                    format!(
                        "`support_flows[{i}].{field}` scaled Nat {v} exceeds limit {MAX_SUPPORT_FLOW_NAT}"
                    ),
                ));
            }
            Ok(v as u64)
        };
        let reserve_before = scale(rn, rd, "reserve_before")?;
        let supply = scale(sn, sd, "supply")?;
        let draw = scale(dn, dd, "draw")?;
        let floor = scale(fn_, fd, "floor")?;
        if reserve_before.saturating_add(supply) > MAX_SUPPORT_FLOW_NAT {
            return Err(Diagnostic::err(
                "E-CGG-LIMIT",
                format!(
                    "`support_flows[{i}]` scaled reserve_before + supply ({}) exceeds limit {MAX_SUPPORT_FLOW_NAT}",
                    reserve_before.saturating_add(supply)
                ),
            ));
        }
        if draw.saturating_add(floor) > MAX_SUPPORT_FLOW_NAT {
            return Err(Diagnostic::err(
                "E-CGG-LIMIT",
                format!(
                    "`support_flows[{i}]` scaled draw + floor ({}) exceeds limit {MAX_SUPPORT_FLOW_NAT}",
                    draw.saturating_add(floor)
                ),
            ));
        }
        scaled.push(ScaledSupportFlow {
            locus,
            reserve_before,
            supply,
            draw,
            floor,
        });
    }

    Ok(SupportFlowTable {
        common_den: common_den as u64,
        flows: scaled,
    })
}

pub(super) fn extract_str_pairs_if_all_strings(v: Option<&Value>) -> Option<Vec<(String, String)>> {
    match v {
        Some(Value::Array(arr)) if !arr.is_empty() => {
            let mut pairs = Vec::with_capacity(arr.len());
            for item in arr {
                let pair = item.as_array()?;
                if pair.len() != 2 {
                    return None;
                }
                let k = pair[0].as_str()?;
                let val = pair[1].as_str()?;
                pairs.push((String::from(k), String::from(val)));
            }
            Some(pairs)
        }
        Some(Value::Object(map)) if !map.is_empty() => {
            let mut pairs = Vec::with_capacity(map.len());
            for (k, val) in map {
                let s = val.as_str()?;
                pairs.push((k.clone(), String::from(s)));
            }
            Some(pairs)
        }
        _ => None,
    }
}

pub(super) fn extract_str_pairs_best_effort(v: Option<&Value>) -> Vec<(String, String)> {
    let mut out = Vec::new();
    match v {
        Some(Value::Array(arr)) => {
            for item in arr {
                if let Some(pair) = item.as_array() {
                    if pair.len() == 2 {
                        if let (Some(k), Some(val)) = (pair[0].as_str(), pair[1].as_str()) {
                            out.push((String::from(k), String::from(val)));
                        }
                    }
                }
            }
        }
        Some(Value::Object(map)) => {
            for (k, val) in map {
                if let Some(s) = val.as_str() {
                    out.push((k.clone(), String::from(s)));
                }
            }
        }
        _ => {}
    }
    out
}

pub(super) fn parse_step_relation_pairs(
    v: Option<&Value>,
    path: &str,
    unmapped: &mut Vec<String>,
) -> Result<Vec<(String, String)>, Diagnostic> {
    match v {
        None | Some(Value::Null) => Ok(Vec::new()),
        Some(Value::Array(arr)) => {
            let mut out = Vec::with_capacity(arr.len());
            for (i, item) in arr.iter().enumerate() {
                let pair = item.as_array().ok_or_else(|| {
                    syntax(format!("`{path}[{i}]` must be a [state_pre, state_post] pair"))
                })?;
                if pair.len() != 2 {
                    return Err(syntax(format!("`{path}[{i}]` must have length 2")));
                }
                let u = pair[0].as_str().ok_or_else(|| {
                    syntax(format!("`{path}[{i}][0]` must be a string state label"))
                })?;
                let w = pair[1].as_str().ok_or_else(|| {
                    syntax(format!("`{path}[{i}][1]` must be a string state label"))
                })?;
                if u.is_empty() || w.is_empty() {
                    return Err(syntax(format!("`{path}[{i}]` state labels must be non-empty")));
                }
                if is_unmapped_marker(u) || is_unmapped_marker(w) {
                    push_unique(unmapped, format!("{path}[{i}]"));
                }
                out.push((String::from(u), String::from(w)));
            }
            Ok(out)
        }
        Some(Value::Object(map)) => {
            let mut out = Vec::with_capacity(map.len());
            for (k, val) in map {
                let w = val.as_str().ok_or_else(|| {
                    syntax(format!("`{path}.{k}` must be a string state label"))
                })?;
                if k.is_empty() || w.is_empty() {
                    return Err(syntax(format!("`{path}.{k}` state labels must be non-empty")));
                }
                if is_unmapped_marker(k) || is_unmapped_marker(w) {
                    push_unique(unmapped, format!("{path}.{k}"));
                }
                out.push((k.clone(), String::from(w)));
            }
            Ok(out)
        }
        Some(_) => Err(syntax(format!(
            "`{path}` must be an array of [state_pre, state_post] pairs or an object"
        ))),
    }
}

pub(super) fn parse_coupling_fiber_table(
    item: &Value,
    path: &str,
    step_obj: Option<&Value>,
    bundle: &Value,
    has_dist_entries: bool,
    unmapped: &mut Vec<String>,
) -> Result<Option<FiberTableSpec>, Diagnostic> {
    let step_rel_val = match item.get("step_relation") {
        Some(v) if !matches!(v, Value::Null) => Some((v, format!("{path}.step_relation"))),
        _ => match step_obj.and_then(|s| s.get("step_relation")) {
            Some(v) if !matches!(v, Value::Null) => {
                Some((v, String::from("unfolding_step.step_relation")))
            }
            _ => match bundle.get("step_relation") {
                Some(v) if !matches!(v, Value::Null) => Some((v, String::from("step_relation"))),
                _ => None,
            },
        },
    };

    let step_rel_pairs = match step_rel_val {
        Some((v, spath)) => parse_step_relation_pairs(Some(v), &spath, unmapped)?,
        None => Vec::new(),
    };

    let Some(fiber_pairs) = extract_str_pairs_if_all_strings(item.get("fiber_map")) else {
        return Ok(None);
    };
    // If any unmapped marker appeared in fiber_map or step_relation, let Rule 2 handle it.
    if fiber_pairs
        .iter()
        .any(|(s, o)| is_unmapped_marker(s) || is_unmapped_marker(o))
        || step_rel_pairs
            .iter()
            .any(|(u, v)| is_unmapped_marker(u) || is_unmapped_marker(v))
    {
        return Ok(None);
    }

    let mut states: Vec<String> = Vec::new();
    let mut state_idx: BTreeMap<String, usize> = BTreeMap::new();
    let mut obs_set: BTreeSet<String> = BTreeSet::new();

    for (i, (st, ob)) in fiber_pairs.iter().enumerate() {
        if st.is_empty() || ob.is_empty() {
            return Err(syntax(format!(
                "`{path}.fiber_map[{i}]` state and observation labels must be non-empty"
            )));
        }
        if state_idx.contains_key(st.as_str()) {
            return Err(syntax(format!(
                "`{path}.fiber_map` has duplicate state label `{st}`"
            )));
        }
        let s_id = states.len();
        states.push(st.clone());
        state_idx.insert(st.clone(), s_id);
        obs_set.insert(ob.clone());
    }

    let obs_vals: Vec<String> = obs_set.into_iter().collect();
    let mut obs_idx: BTreeMap<String, usize> = BTreeMap::new();
    for (oid, ob) in obs_vals.iter().enumerate() {
        obs_idx.insert(ob.clone(), oid);
    }
    let mut fiber_map: Vec<usize> = Vec::with_capacity(fiber_pairs.len());
    for (_, ob) in &fiber_pairs {
        fiber_map.push(obs_idx[ob.as_str()]);
    }

    let mut post_step: Vec<usize> = (0..states.len()).collect();
    let mut step_seen = vec![false; states.len()];
    for (i, (u, v)) in step_rel_pairs.iter().enumerate() {
        let ui = *state_idx.get(u.as_str()).ok_or_else(|| {
            syntax(format!(
                "`{path}.step_relation[{i}]` references unknown state `{u}` (not in `fiber_map`)"
            ))
        })?;
        let vi = *state_idx.get(v.as_str()).ok_or_else(|| {
            syntax(format!(
                "`{path}.step_relation[{i}]` references unknown state `{v}` (not in `fiber_map`)"
            ))
        })?;
        if step_seen[ui] && post_step[ui] != vi {
            return Err(syntax(format!(
                "`{path}.step_relation` defines conflicting transitions for state `{u}`"
            )));
        }
        step_seen[ui] = true;
        post_step[ui] = vi;
    }

    // Also allow state-to-state disturbance pairs `[["s0", "s1"]]` to specify `postStep`.
    let dist_str_pairs = extract_str_pairs_best_effort(item.get("disturbance"));
    for (u, v) in &dist_str_pairs {
        if let (Some(&ui), Some(&vi)) = (state_idx.get(u.as_str()), state_idx.get(v.as_str())) {
            if !step_seen[ui] {
                post_step[ui] = vi;
            }
        }
    }

    // If `disturbance` is non-empty with abstract non-state entries (e.g. `[["delta", "1/4"]]`)
    // and neither `fiber_map` collision nor `postStep` movement already reflects it, add an
    // explicit perturbed post-state so `postStep(S_0) = S_perturbed != S_0` is kernel-witnessed.
    let mut spec = FiberTableSpec {
        states,
        obs_vals,
        fiber_map,
        post_step,
    };
    if has_dist_entries && spec.classify() == FiberTableOutcome::Clean {
        let p_state = spec.states.len();
        let p_obs = spec.obs_vals.len();
        spec.states.push(String::from("_perturbed_state"));
        spec.obs_vals.push(String::from("_perturbed_obs"));
        spec.fiber_map.push(p_obs);
        spec.post_step.push(p_state);
        spec.post_step[0] = p_state;
    }

    if spec.states.len() > MAX_CGG_UNFOLDING_NODES || spec.obs_vals.len() > MAX_CGG_UNFOLDING_NODES {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!(
                "`{path}.fiber_map` state/observation count exceeds MAX_CGG_UNFOLDING_NODES ({MAX_CGG_UNFOLDING_NODES})"
            ),
        ));
    }

    Ok(Some(spec))
}

pub(super) fn parse_target_branch(
    root: &Value,
    bundle: &Value,
    traj_obj: Option<&Value>,
) -> Result<Option<TargetBranch>, Diagnostic> {
    let raw = match root.get("target_branch") {
        Some(v) if !matches!(v, Value::Null) => Some(v),
        _ => match bundle.get("target_branch") {
            Some(v) if !matches!(v, Value::Null) => Some(v),
            _ => match traj_obj.and_then(|t| t.get("target_branch")) {
                Some(v) if !matches!(v, Value::Null) => Some(v),
                _ => None,
            },
        },
    };
    match raw {
        None => Ok(None),
        Some(Value::String(s)) if s == "open_future" => Ok(Some(TargetBranch::OpenFuture)),
        Some(Value::String(s)) if s == "capture" => Ok(Some(TargetBranch::Capture)),
        Some(Value::String(s)) => Err(syntax(format!(
            "unsupported `target_branch` `{s}` (expected `\"open_future\"` or `\"capture\"`)"
        ))),
        Some(_) => Err(syntax(
            "`target_branch` must be a string (`\"open_future\"` or `\"capture\"`)",
        )),
    }
}

pub(super) fn parse_kv_pairs_or_object(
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

pub(super) fn parse_couplings_array(
    v: Option<&Value>,
    path: &str,
    step_obj: Option<&Value>,
    bundle: &Value,
    unmapped: &mut Vec<String>,
) -> Result<Vec<ParsedCoupling>, Diagnostic> {
    let mut couplings = Vec::new();
    match v {
        None | Some(Value::Null) => {}
        Some(Value::Array(arr)) => {
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`{path}[{i}]` must be an object")));
                }
                let observer = item
                    .str("observer")
                    .or_else(|| item.str("observer_locus"))
                    .ok_or_else(|| syntax(format!("`{path}[{i}].observer` must be a string")))?;
                let observed = item
                    .str("observed")
                    .or_else(|| item.str("observed_locus"))
                    .ok_or_else(|| syntax(format!("`{path}[{i}].observed` must be a string")))?;
                if observer.is_empty() || observed.is_empty() {
                    return Err(syntax(format!(
                        "`{path}[{i}]` observer and observed must be non-empty"
                    )));
                }
                if is_unmapped_marker(observer) {
                    push_unique(unmapped, format!("{path}[{i}].observer"));
                }
                if is_unmapped_marker(observed) {
                    push_unique(unmapped, format!("{path}[{i}].observed"));
                }
                let _ = parse_kv_pairs_or_object(
                    item.get("fiber_map"),
                    &format!("{path}[{i}].fiber_map"),
                    unmapped,
                )?;
                let dist_len = parse_kv_pairs_or_object(
                    item.get("disturbance"),
                    &format!("{path}[{i}].disturbance"),
                    unmapped,
                )?;
                let fiber_table = parse_coupling_fiber_table(
                    item,
                    &format!("{path}[{i}]"),
                    step_obj,
                    bundle,
                    dist_len > 0,
                    unmapped,
                )?;
                let step_moved = fiber_table
                    .as_ref()
                    .is_some_and(|ft| ft.post_step.iter().enumerate().any(|(s, &nxt)| nxt != s));
                couplings.push(ParsedCoupling {
                    observer: String::from(observer),
                    observed: String::from(observed),
                    has_disturbance: dist_len > 0 || step_moved,
                    fiber_table,
                });
            }
        }
        Some(_) => return Err(syntax(format!("`{path}` must be an array"))),
    }
    Ok(couplings)
}

pub(super) fn parse_causal_edges_array(
    v: Option<&Value>,
    path: &str,
    unmapped: &mut Vec<String>,
) -> Result<Vec<(String, String)>, Diagnostic> {
    let mut causal_edges = Vec::new();
    match v {
        None | Some(Value::Null) => {}
        Some(Value::Array(arr)) => {
            for (i, edge) in arr.iter().enumerate() {
                let pair = edge
                    .as_array()
                    .ok_or_else(|| syntax(format!("`{path}[{i}]` must be [src, dst]")))?;
                if pair.len() != 2 {
                    return Err(syntax(format!("`{path}[{i}]` must have length 2")));
                }
                let u = pair[0]
                    .as_str()
                    .ok_or_else(|| syntax(format!("`{path}[{i}][0]` must be string")))?;
                let v = pair[1]
                    .as_str()
                    .ok_or_else(|| syntax(format!("`{path}[{i}][1]` must be string")))?;
                if is_unmapped_marker(u) || is_unmapped_marker(v) {
                    push_unique(unmapped, format!("{path}[{i}]"));
                }
                causal_edges.push((String::from(u), String::from(v)));
            }
        }
        Some(_) => return Err(syntax(format!("`{path}` must be an array"))),
    }
    Ok(causal_edges)
}

pub(super) fn build_synthesized_trajectory(step_count: usize) -> ParsedTrajectory {
    let mut nodes = Vec::with_capacity(step_count);
    let mut transitions = Vec::with_capacity(step_count);
    for i in 0..step_count {
        nodes.push(format!("q{i}"));
    }
    for i in 0..step_count {
        let next = if i + 1 < step_count { i + 1 } else { i };
        transitions.push((format!("q{i}"), format!("q{next}")));
    }
    let last = format!("q{}", step_count - 1);
    ParsedTrajectory {
        nodes,
        initial: Some(String::from("q0")),
        transitions,
        viable_nodes: vec![last],
        captured_basin: Vec::new(),
    }
}

pub(super) fn join_strata(a: Stratum, b: Stratum) -> Stratum {
    match (a, b) {
        (Stratum::U, _) | (_, Stratum::U) => Stratum::U,
        (Stratum::S3, _) | (_, Stratum::S3) => Stratum::S3,
        (Stratum::S2, _) | (_, Stratum::S2) => Stratum::S2,
        (Stratum::S1, Stratum::S1) => Stratum::S1,
    }
}

pub(super) fn parse_bundle(root: &Value) -> Result<ParsedBundle, Diagnostic> {
    if root.as_object().is_none() {
        return Err(syntax("Op 14 input must be a JSON object"));
    }
    let bundle = match root.get("bundle") {
        None => root,
        Some(b @ Value::Object(_)) => b,
        Some(_) => return Err(syntax("`bundle` must be a JSON object")),
    };
    let export_lean = is_true(root.get("export_lean")) || is_true(bundle.get("export_lean"));
    let emit_goal_dcert = is_true(root.get("emit_goal_dcert"))
        || is_true(bundle.get("emit_goal_dcert"))
        || is_true(root.get("include_goal_dcert"))
        || is_true(bundle.get("include_goal_dcert"));
    let (caller_goal_dcert, caller_goal_dcerts, caller_goal_sha256, caller_goal_sha256s) =
        parse_caller_goals(root, bundle)?;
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

    // Parse `unfolding_step` object reference early so `couplings` & `support_flows` can inspect it.
    let step_obj = match bundle.get("unfolding_step") {
        None | Some(Value::Null) => None,
        Some(s @ Value::Object(_)) => Some(s),
        Some(_) => return Err(syntax("`unfolding_step` must be an object")),
    };

    // Parse optional `support_flows` (`[{"locus", "reserve_before", "supply", "draw", "floor"}]`).
    let support_flows = parse_support_flows(bundle, step_obj, &mut unmapped_slots)?;

    // Parse `couplings`.
    let couplings = parse_couplings_array(
        bundle.get("couplings"),
        "couplings",
        step_obj,
        bundle,
        &mut unmapped_slots,
    )?;

    // Parse `unfolding_step`.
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
        let causal_edges = parse_causal_edges_array(
            s.get("causal_edges"),
            "unfolding_step.causal_edges",
            &mut unmapped_slots,
        )?;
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

    // Parse optional multi-step `"steps"` array (`1 <= steps.len() <= MAX_CGG_UNFOLDING_NODES`).
    let mut steps = Vec::new();
    let mut effective_stratum = stratum;
    let mut saw_u = stratum == Stratum::U;
    let mut saw_non_u = stratum != Stratum::U;
    let mut step_forbidden_anchors: Option<(Stratum, String)> = None;
    match bundle.get("steps") {
        None | Some(Value::Null) => {}
        Some(Value::Array(arr)) => {
            if arr.is_empty() {
                return Err(syntax(
                    "`steps` must be non-empty when present (1 <= steps.len() <= 64)",
                ));
            }
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`steps[{i}]` must be an object")));
                }
                let step_index = match item.get("step_index") {
                    None | Some(Value::Null) => i as u32,
                    Some(x) => {
                        let idx_u64 = x.as_u64().ok_or_else(|| {
                            syntax(format!("`steps[{i}].step_index` must be a non-negative integer"))
                        })?;
                        u32::try_from(idx_u64).map_err(|_| {
                            syntax(format!("`steps[{i}].step_index` overflows u32"))
                        })?
                    }
                };
                let s_stratum = match item.get("stratum") {
                    None | Some(Value::Null) => stratum,
                    Some(Value::String(s)) => parse_stratum(s).ok_or_else(|| {
                        syntax(format!("`steps[{i}].stratum` must be S1/S2/S3/U"))
                    })?,
                    Some(_) => return Err(syntax(format!("`steps[{i}].stratum` must be a string"))),
                };
                if s_stratum == Stratum::U {
                    saw_u = true;
                } else {
                    saw_non_u = true;
                }
                effective_stratum = join_strata(effective_stratum, s_stratum);
                let s_anchors = parse_string_list(item, "lean_anchors")?;
                if s_stratum != Stratum::S1 && !s_anchors.is_empty() && step_forbidden_anchors.is_none()
                {
                    step_forbidden_anchors = Some((s_stratum, format!("steps[{i}]")));
                }
                for u_slot in parse_string_list(item, "unmapped_slots")? {
                    push_unique(&mut unmapped_slots, u_slot);
                }
                if is_true(item.get("unmapped_yet"))
                    || item.str("status").is_some_and(is_unmapped_marker)
                    || item
                        .str("epistemic_status")
                        .is_some_and(is_unmapped_marker)
                {
                    push_unique(&mut unmapped_slots, format!("steps[{i}].status"));
                }
                validate_exact_datum(item, &format!("steps[{i}]"), &mut unmapped_slots)?;

                let s_verb = String::from(item.str("verb").unwrap_or("step"));
                if is_unmapped_marker(&s_verb) {
                    push_unique(&mut unmapped_slots, format!("steps[{i}].verb"));
                }
                let s_pre = match item.get("preconditions_hold") {
                    None | Some(Value::Null) => true,
                    Some(Value::Bool(b)) => *b,
                    Some(_) => {
                        return Err(syntax(format!(
                            "`steps[{i}].preconditions_hold` must be a boolean"
                        )))
                    }
                };
                let s_exp = match item.get("expected_step_admissible") {
                    None | Some(Value::Null) => s_pre,
                    Some(Value::Bool(b)) => *b,
                    Some(_) => {
                        return Err(syntax(format!(
                            "`steps[{i}].expected_step_admissible` must be a boolean"
                        )))
                    }
                };
                let s_mutated = parse_string_list(item, "mutated_loci")?;
                for (mi, m) in s_mutated.iter().enumerate() {
                    if is_unmapped_marker(m) {
                        push_unique(&mut unmapped_slots, format!("steps[{i}].mutated_loci[{mi}]"));
                    }
                }
                let (s_couplings, raw_couplings_val) = match item.get("couplings") {
                    None | Some(Value::Null) => (couplings.clone(), None),
                    Some(cv) => {
                        let parsed = parse_couplings_array(
                            Some(cv),
                            &format!("steps[{i}].couplings"),
                            Some(item),
                            bundle,
                            &mut unmapped_slots,
                        )?;
                        (parsed, Some(cv.clone()))
                    }
                };
                let s_observed = match item.get("observed_locus") {
                    None | Some(Value::Null) => {
                        if let Some(c0) = s_couplings.first() {
                            c0.observed.clone()
                        } else {
                            step.observed_locus.clone()
                        }
                    }
                    Some(Value::String(ol)) => {
                        if ol.is_empty() {
                            return Err(syntax(format!(
                                "`steps[{i}].observed_locus` must be non-empty"
                            )));
                        }
                        if is_unmapped_marker(ol) {
                            push_unique(&mut unmapped_slots, format!("steps[{i}].observed_locus"));
                        }
                        ol.clone()
                    }
                    Some(_) => {
                        return Err(syntax(format!(
                            "`steps[{i}].observed_locus` must be a string"
                        )))
                    }
                };
                let s_coupled = parse_string_list(item, "coupled_loci")?;
                for (ci, cl) in s_coupled.iter().enumerate() {
                    if is_unmapped_marker(cl) {
                        push_unique(&mut unmapped_slots, format!("steps[{i}].coupled_loci[{ci}]"));
                    }
                }
                let s_edges = parse_causal_edges_array(
                    item.get("causal_edges"),
                    &format!("steps[{i}].causal_edges"),
                    &mut unmapped_slots,
                )?;
                let s_claim_non_dist = match item.get("claim_non_disturbance") {
                    None | Some(Value::Null) => claim_non_disturbance,
                    Some(Value::Bool(b)) => *b,
                    Some(_) => {
                        return Err(syntax(format!(
                            "`steps[{i}].claim_non_disturbance` must be a boolean"
                        )))
                    }
                };

                let reserve_before = parse_optional_rat(
                    item.get("reserve_before"),
                    &format!("steps[{i}].reserve_before"),
                    &mut unmapped_slots,
                )?;
                let reserve_after = parse_optional_rat(
                    item.get("reserve_after"),
                    &format!("steps[{i}].reserve_after"),
                    &mut unmapped_slots,
                )?;
                let floor = parse_optional_rat(
                    item.get("floor"),
                    &format!("steps[{i}].floor"),
                    &mut unmapped_slots,
                )?;
                let reserve_depleted = match (&reserve_after, &floor) {
                    (Some((ra, _)), Some((fl, _))) => ra < fl,
                    _ => false,
                };

                steps.push(ParsedMultiStep {
                    step_index,
                    stratum: s_stratum,
                    lean_anchors: s_anchors,
                    verb: s_verb,
                    preconditions_hold: s_pre,
                    expected_step_admissible: s_exp,
                    mutated_loci: s_mutated,
                    observed_locus: s_observed,
                    coupled_loci: s_coupled,
                    causal_edges: s_edges,
                    claim_non_disturbance: s_claim_non_dist,
                    couplings: s_couplings,
                    raw_couplings_val,
                    reserve_before,
                    reserve_after,
                    floor,
                    reserve_depleted,
                });
            }
            if effective_stratum != Stratum::S1 && step_forbidden_anchors.is_none() {
                for (i, st) in steps.iter().enumerate() {
                    if !st.lean_anchors.is_empty() {
                        step_forbidden_anchors = Some((effective_stratum, format!("steps[{i}]")));
                        break;
                    }
                }
            }
        }
        Some(_) => return Err(syntax("`steps` must be an array")),
    }
    let u_mixed_taint = !steps.is_empty() && saw_u && saw_non_u;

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
    } else if !steps.is_empty() && steps.len() <= MAX_CGG_UNFOLDING_NODES {
        build_synthesized_trajectory(steps.len())
    } else {
        ParsedTrajectory {
            nodes: Vec::new(),
            initial: None,
            transitions: Vec::new(),
            viable_nodes: Vec::new(),
            captured_basin: Vec::new(),
        }
    };

    let target_branch = parse_target_branch(root, bundle, traj_obj)?;

    Ok(ParsedBundle {
        stratum,
        effective_stratum,
        export_lean,
        emit_goal_dcert,
        lean_anchors,
        step_forbidden_anchors,
        u_mixed_taint,
        verb_schema_forbidden_anchors,
        unmapped_slots,
        unbounded,
        claim_non_disturbance,
        target_branch,
        theorem_targets,
        caller_goal_dcert,
        caller_goal_dcerts,
        caller_goal_sha256,
        caller_goal_sha256s,
        loci,
        couplings,
        support_flows,
        step,
        steps,
        trajectory,
    })
}

