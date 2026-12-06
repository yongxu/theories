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

use daoli_core::rat::Rat as CoreRat;
use daoli_kernel::{
    encode_dcert, export_env_to_lean4, verify_dcert_against_goal_bundle, CertBundle, CtorInput,
    DeclInput, InductiveInput, KernelBudget, Level, RoleSlot as KRole, Sha256, TaintEffect, Term,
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
pub const MAX_SUPPORT_FLOW_DEN: u64 = 256;
pub const MAX_SUPPORT_FLOW_NAT: u64 = 256;
const MAX_RATIONAL_DIGITS: usize = 4096;
const GOAL_ROOT_ID: u32 = 10_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TargetBranch {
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

fn is_signed_int_str(s: &str) -> bool {
    let digits = s.strip_prefix('-').unwrap_or(s);
    all_digits(digits)
}

fn parse_rat_str(s: &str, path: &str) -> Result<CoreRat, Diagnostic> {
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

fn parse_optional_rat(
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

#[derive(Clone, Debug)]
struct ScaledSupportFlow {
    locus: String,
    reserve_before: u64,
    supply: u64,
    draw: u64,
    floor: u64,
}

#[derive(Clone, Debug)]
struct SupportFlowTable {
    common_den: u64,
    flows: Vec<ScaledSupportFlow>,
}

impl SupportFlowTable {
    fn empty() -> Self {
        Self {
            common_den: 1,
            flows: Vec::new(),
        }
    }

    fn is_empty(&self) -> bool {
        self.flows.is_empty()
    }

    fn first_depleted_index(&self) -> Option<usize> {
        self.flows
            .iter()
            .position(|f| f.reserve_before + f.supply < f.draw + f.floor)
    }
}

#[derive(Clone, Debug)]
struct FiberTableSpec {
    states: Vec<String>,
    obs_vals: Vec<String>,
    /// `fiber_map[s_idx] = obs_idx`
    fiber_map: Vec<usize>,
    /// `post_step[s_idx] = next_s_idx`
    post_step: Vec<usize>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FiberTableOutcome {
    Clean,
    DynamicFiberSplit { s1: usize, s2: usize },
    StaticCollision { s1: usize, s2: usize },
    StepDisturbed { s1: usize, s2: usize },
}

impl FiberTableSpec {
    fn classify(&self) -> FiberTableOutcome {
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
struct ParsedLocus {
    id: String,
    #[allow(dead_code)]
    kind: String,
}

#[derive(Clone)]
struct ParsedCoupling {
    observer: String,
    observed: String,
    has_disturbance: bool,
    fiber_table: Option<FiberTableSpec>,
}

#[derive(Clone)]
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

#[derive(Clone)]
struct ParsedMultiStep {
    step_index: u32,
    stratum: Stratum,
    lean_anchors: Vec<String>,
    verb: String,
    preconditions_hold: bool,
    expected_step_admissible: bool,
    mutated_loci: Vec<String>,
    observed_locus: String,
    coupled_loci: Vec<String>,
    causal_edges: Vec<(String, String)>,
    claim_non_disturbance: bool,
    couplings: Vec<ParsedCoupling>,
    raw_couplings_val: Option<Value>,
    reserve_before: Option<(CoreRat, String)>,
    reserve_after: Option<(CoreRat, String)>,
    floor: Option<(CoreRat, String)>,
    reserve_depleted: bool,
}

impl ParsedMultiStep {
    fn to_parsed_step(&self) -> ParsedStep {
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
struct ParsedTrajectory {
    nodes: Vec<String>,
    initial: Option<String>,
    transitions: Vec<(String, String)>,
    viable_nodes: Vec<String>,
    captured_basin: Vec<String>,
}

#[derive(Clone)]
struct ParsedBundle {
    stratum: Stratum,
    effective_stratum: Stratum,
    export_lean: bool,
    emit_goal_dcert: bool,
    lean_anchors: Vec<String>,
    step_forbidden_anchors: Option<(Stratum, String)>,
    u_mixed_taint: bool,
    verb_schema_forbidden_anchors: Option<(Stratum, String)>,
    unmapped_slots: Vec<String>,
    unbounded: bool,
    claim_non_disturbance: bool,
    target_branch: Option<TargetBranch>,
    theorem_targets: Vec<String>,
    caller_goal_dcert: Option<Vec<u8>>,
    caller_goal_dcerts: BTreeMap<String, Vec<u8>>,
    caller_goal_sha256: Option<String>,
    caller_goal_sha256s: BTreeMap<String, String>,
    loci: Vec<ParsedLocus>,
    couplings: Vec<ParsedCoupling>,
    support_flows: SupportFlowTable,
    step: ParsedStep,
    steps: Vec<ParsedMultiStep>,
    trajectory: ParsedTrajectory,
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn decode_dcert_value(v: &Value, path: &str) -> Result<Vec<u8>, Diagnostic> {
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

fn parse_caller_goals(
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

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn lcm_u128(a: u128, b: u128) -> Option<u128> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    let g = gcd_u128(a, b);
    (a / g).checked_mul(b)
}

fn parse_nonneg_exact_rat(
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

fn parse_support_flows(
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

fn extract_str_pairs_if_all_strings(v: Option<&Value>) -> Option<Vec<(String, String)>> {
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

fn extract_str_pairs_best_effort(v: Option<&Value>) -> Vec<(String, String)> {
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

fn parse_step_relation_pairs(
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

fn parse_coupling_fiber_table(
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

fn parse_target_branch(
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

fn parse_couplings_array(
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

fn parse_causal_edges_array(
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

fn build_synthesized_trajectory(step_count: usize) -> ParsedTrajectory {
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

fn join_strata(a: Stratum, b: Stratum) -> Stratum {
    match (a, b) {
        (Stratum::U, _) | (_, Stratum::U) => Stratum::U,
        (Stratum::S3, _) | (_, Stratum::S3) => Stratum::S3,
        (Stratum::S2, _) | (_, Stratum::S2) => Stratum::S2,
        (Stratum::S1, Stratum::S1) => Stratum::S1,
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
    or_id: u32,
    or_inl_id: u32,
    or_inr_id: u32,
    exists_id: u32,
    exists_intro_id: u32,
    exists_rec_id: u32,
}

struct UNatHelpers {
    unat_id: u32,
    zero_id: u32,
    succ_id: u32,
    unat_rec_id: u32,
    add_id: u32,
    le_id: u32,
}

impl UNatHelpers {
    fn lit(&self, n: u64) -> Term {
        let mut t = c(self.zero_id);
        for _ in 0..n {
            t = app(c(self.succ_id), t);
        }
        t
    }
}

enum VerifyErr {
    Diag(Diagnostic),
    KernelRejected(Diagnostic),
}

impl From<Diagnostic> for VerifyErr {
    fn from(d: Diagnostic) -> Self {
        Self::Diag(d)
    }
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

        let or_id = self.alloc_id();
        let or_inl_id = self.alloc_id();
        let or_inr_id = self.alloc_id();
        let or_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: or_id,
            name: String::from("CGGOr"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 2,
            mutual_count: 1,
            ty: pi(KRole::Domain, prop(), pi(KRole::Domain, prop(), prop())),
            ctors: vec![
                CtorInput {
                    id: or_inl_id,
                    name: String::from("CGGOr.inl"),
                    ty: pi(
                        KRole::Domain,
                        prop(),
                        pi(
                            KRole::Domain,
                            prop(),
                            pi(
                                KRole::Witness,
                                Term::Var(1),
                                apps(c(or_id), &[Term::Var(2), Term::Var(1)]),
                            ),
                        ),
                    ),
                },
                CtorInput {
                    id: or_inr_id,
                    name: String::from("CGGOr.inr"),
                    ty: pi(
                        KRole::Domain,
                        prop(),
                        pi(
                            KRole::Domain,
                            prop(),
                            pi(
                                KRole::Witness,
                                Term::Var(0),
                                apps(c(or_id), &[Term::Var(2), Term::Var(1)]),
                            ),
                        ),
                    ),
                },
            ],
            rec_id: or_rec_id,
            rec_name: String::from("CGGOr.rec"),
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
            or_id,
            or_inl_id,
            or_inr_id,
            exists_id,
            exists_intro_id,
            exists_rec_id,
        }
    }

    fn add_unat_helpers(&mut self, h: &CoreHelpers) -> UNatHelpers {
        let unat_id = self.alloc_id();
        let zero_id = self.alloc_id();
        let succ_id = self.alloc_id();
        let unat_rec_id = self.alloc_id();
        self.decls.push(DeclInput::Inductive(InductiveInput {
            id: unat_id,
            name: String::from("UNat"),
            level_params: 0,
            eff_params: 0,
            declared_eff: s1(),
            num_params: 0,
            mutual_count: 1,
            ty: type0(),
            ctors: vec![
                CtorInput {
                    id: zero_id,
                    name: String::from("UNat.zero"),
                    ty: c(unat_id),
                },
                CtorInput {
                    id: succ_id,
                    name: String::from("UNat.succ"),
                    ty: arrow(c(unat_id), c(unat_id)),
                },
            ],
            rec_id: unat_rec_id,
            rec_name: String::from("UNat.rec"),
            level_constraints: Vec::new(),
        }));

        let add_id = self.add_def(
            "unatAdd",
            arrow(c(unat_id), arrow(c(unat_id), c(unat_id))),
            lam(
                KRole::Domain,
                c(unat_id),
                lam(
                    KRole::Domain,
                    c(unat_id),
                    apps(
                        c_lvls(unat_rec_id, vec![Level::one()]),
                        &[
                            lam(KRole::Domain, c(unat_id), c(unat_id)),
                            Term::Var(0),
                            lam(
                                KRole::Domain,
                                c(unat_id),
                                lam(KRole::Domain, c(unat_id), app(c(succ_id), Term::Var(0))),
                            ),
                            Term::Var(1),
                        ],
                    ),
                ),
            ),
        );

        let le_id = self.add_def(
            "UNatLe",
            arrow(c(unat_id), arrow(c(unat_id), prop())),
            lam(
                KRole::Domain,
                c(unat_id),
                lam(
                    KRole::Domain,
                    c(unat_id),
                    apps(
                        c(h.exists_id),
                        &[
                            c(unat_id),
                            lam(
                                KRole::Domain,
                                c(unat_id),
                                apps(
                                    c_lvls(CONST_EQ, vec![Level::one()]),
                                    &[
                                        c(unat_id),
                                        apps(c(add_id), &[Term::Var(2), Term::Var(0)]),
                                        Term::Var(1),
                                    ],
                                ),
                            ),
                        ],
                    ),
                ),
            ),
        );

        UNatHelpers {
            unat_id,
            zero_id,
            succ_id,
            unat_rec_id,
            add_id,
            le_id,
        }
    }

    /// Proof-only `UNat` helpers (`unatPred`, `unatDrop`, `isNonZero`) for arithmetic refutation.
    fn add_unat_refutation_helpers(&mut self, h: &CoreHelpers, u: &UNatHelpers) -> (u32, u32) {
        let pred_id = self.add_def(
            "unatPred",
            arrow(c(u.unat_id), c(u.unat_id)),
            lam(
                KRole::Domain,
                c(u.unat_id),
                apps(
                    c_lvls(u.unat_rec_id, vec![Level::one()]),
                    &[
                        lam(KRole::Domain, c(u.unat_id), c(u.unat_id)),
                        c(u.zero_id),
                        lam(
                            KRole::Domain,
                            c(u.unat_id),
                            lam(KRole::Domain, c(u.unat_id), Term::Var(1)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        );

        let drop_id = self.add_def(
            "unatDrop",
            arrow(c(u.unat_id), arrow(c(u.unat_id), c(u.unat_id))),
            lam(
                KRole::Domain,
                c(u.unat_id),
                apps(
                    c_lvls(u.unat_rec_id, vec![Level::one()]),
                    &[
                        lam(KRole::Domain, c(u.unat_id), arrow(c(u.unat_id), c(u.unat_id))),
                        lam(KRole::Domain, c(u.unat_id), Term::Var(0)),
                        lam(
                            KRole::Domain,
                            c(u.unat_id),
                            lam(
                                KRole::Domain,
                                arrow(c(u.unat_id), c(u.unat_id)),
                                lam(
                                    KRole::Domain,
                                    c(u.unat_id),
                                    app(Term::Var(1), app(c(pred_id), Term::Var(0))),
                                ),
                            ),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        );

        let is_nonzero_id = self.add_def(
            "isNonZero",
            arrow(c(u.unat_id), prop()),
            lam(
                KRole::Domain,
                c(u.unat_id),
                apps(
                    c_lvls(u.unat_rec_id, vec![Level::one()]),
                    &[
                        lam(KRole::Domain, c(u.unat_id), prop()),
                        c(h.empty_id),
                        lam(
                            KRole::Domain,
                            c(u.unat_id),
                            lam(KRole::Domain, prop(), c(h.unit_prop_id)),
                        ),
                        Term::Var(0),
                    ],
                ),
            ),
        );

        (drop_id, is_nonzero_id)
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

    /// Prove `Empty` from `h_eq : CGGEq.{1} enum_id ctor_a ctor_b` where `enum_id` has `num_ctors` ctors
    /// and `ctor_a` is at `ctor_a_idx` (`ctor_a != ctor_b`).
    fn refute_enum_eq(
        &self,
        h: &CoreHelpers,
        enum_id: u32,
        num_ctors: usize,
        ctor_a_idx: usize,
        ctor_a: u32,
        ctor_b: u32,
        rec_id: u32,
        h_eq: Term,
    ) -> Term {
        let disc_motive = lam(KRole::Domain, c(enum_id), prop());
        let mut rec_args = Vec::with_capacity(num_ctors + 2);
        rec_args.push(disc_motive);
        for idx in 0..num_ctors {
            rec_args.push(c(if idx == ctor_a_idx {
                h.unit_prop_id
            } else {
                h.empty_id
            }));
        }
        rec_args.push(Term::Var(1));
        let eq_motive = lam(
            KRole::Value,
            c(enum_id),
            lam(
                KRole::Proof,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(enum_id), c(ctor_a), Term::Var(0)],
                ),
                apps(c_lvls(rec_id, vec![Level::one()]), &rec_args),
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
        self.refute_enum_eq(
            h,
            enum_id,
            2,
            if a_is_first { 0 } else { 1 },
            ctor_a,
            ctor_b,
            rec_id,
            h_eq,
        )
    }

    fn encode_proof_cert(
        mut self,
        name: &str,
        stratum: Stratum,
        ty: Term,
        proof: Term,
    ) -> Result<(u32, Vec<u8>), Diagnostic> {
        if self.next_id >= GOAL_ROOT_ID {
            return Err(Diagnostic::err(
                "E-CGG-LIMIT",
                format!("declaration count exceeded GOAL_ROOT_ID ({GOAL_ROOT_ID})"),
            ));
        }
        let root_id = GOAL_ROOT_ID;
        let eff = target_taint_effect(stratum);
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
        let (_, cert_bytes) = encode_dcert(
            &CertBundle {
                root_id,
                decls: self.decls,
            },
            &mut budget,
        )
        .map(|b| (root_id, b))
        .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode_dcert failed: {e:?}")))?;
        Ok((root_id, cert_bytes))
    }
}

struct VerifiedTheorem {
    name: String,
    branch: String,
    kernel_stratum: &'static str,
    root_id: u32,
    dcert_len: usize,
    sha256: String,
    independent_goal_sha256: String,
    goal_sha256: String,
    caller_goal_sha256: Option<String>,
    caller_goal_verified: Option<bool>,
    goal_origin: &'static str,
    goal_dcert: Option<Vec<u8>>,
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
            (
                "independent_goal_sha256",
                Value::from(self.independent_goal_sha256.as_str()),
            ),
            ("goal_sha256", Value::from(self.goal_sha256.as_str())),
            ("goal_origin", Value::from(self.goal_origin)),
            ("steps_used", Value::u64_num(self.steps_used)),
        ]);
        if let Some(ref csha) = self.caller_goal_sha256 {
            obj.insert("caller_goal_sha256", Value::from(csha.as_str()));
        }
        if let Some(cver) = self.caller_goal_verified {
            obj.insert("caller_goal_verified", Value::Bool(cver));
        }
        if let Some(bytes) = &self.goal_dcert {
            obj.insert("goal_dcert", Value::from(hex_bytes(bytes)));
        }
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
// Independent Proof-Agnostic Goal Lowering (`Situation JSON` -> `"DCERT\x01"`)
// ---------------------------------------------------------------------------

fn extract_goal_bundle_root(situation: &Value) -> Result<(&Value, Stratum), Diagnostic> {
    if situation.as_object().is_none() {
        return Err(syntax("Op 14 situation must be a JSON object"));
    }
    let bundle = match situation.get("bundle") {
        None => situation,
        Some(b @ Value::Object(_)) => b,
        Some(_) => return Err(syntax("`bundle` must be a JSON object")),
    };
    check_schema_version(bundle)?;
    let top_stratum = bundle
        .str("stratum")
        .and_then(parse_stratum)
        .ok_or_else(|| syntax("`stratum` must be one of S1/S2/S3/U"))?;
    let mut effective_stratum = top_stratum;
    if let Some(steps_val) = bundle.get("steps") {
        if !matches!(steps_val, Value::Null) {
            let arr = steps_val
                .as_array()
                .ok_or_else(|| syntax("`steps` must be an array"))?;
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`steps[{i}]` must be an object")));
                }
                let s_stratum = match item.get("stratum") {
                    None | Some(Value::Null) => top_stratum,
                    Some(Value::String(s)) => parse_stratum(s).ok_or_else(|| {
                        syntax(format!("`steps[{i}].stratum` must be S1/S2/S3/U"))
                    })?,
                    Some(_) => {
                        return Err(syntax(format!("`steps[{i}].stratum` must be a string")))
                    }
                };
                effective_stratum = join_strata(effective_stratum, s_stratum);
            }
        }
    }
    if matches!(effective_stratum, Stratum::S3 | Stratum::U) {
        return Err(Diagnostic::err(
            "E-CGG-FW2-TAINT",
            format!(
                "Stratum {} situation cannot enter independent logical goal bundle",
                effective_stratum.as_str()
            ),
        ));
    }
    Ok((bundle, effective_stratum))
}

fn raw_goal_loci_ids(bundle: &Value) -> Result<Vec<String>, Diagnostic> {
    let mut ids = Vec::new();
    match bundle.get("loci") {
        None | Some(Value::Null) => Ok(ids),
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
                ids.push(String::from(id));
            }
            Ok(ids)
        }
        Some(_) => Err(syntax("`loci` must be an array")),
    }
}

fn raw_goal_preconditions_hold(bundle: &Value) -> Result<bool, Diagnostic> {
    if let Some(steps_val) = bundle.get("steps") {
        if !matches!(steps_val, Value::Null) {
            let arr = steps_val
                .as_array()
                .ok_or_else(|| syntax("`steps` must be an array"))?;
            if arr.is_empty() {
                return Err(syntax(
                    "`steps` must be non-empty when present (1 <= steps.len() <= 64)",
                ));
            }
            let mut all_hold = true;
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`steps[{i}]` must be an object")));
                }
                match item.get("preconditions_hold") {
                    None | Some(Value::Null) => {}
                    Some(Value::Bool(b)) => {
                        if !*b {
                            all_hold = false;
                        }
                    }
                    Some(_) => {
                        return Err(syntax(format!(
                            "`steps[{i}].preconditions_hold` must be a boolean"
                        )))
                    }
                }
            }
            return Ok(all_hold);
        }
    }
    match bundle.get("unfolding_step") {
        None | Some(Value::Null) => Ok(true),
        Some(s @ Value::Object(_)) => match s.get("preconditions_hold") {
            None | Some(Value::Null) => Ok(true),
            Some(Value::Bool(b)) => Ok(*b),
            Some(_) => Err(syntax("`unfolding_step.preconditions_hold` must be a boolean")),
        },
        Some(_) => Err(syntax("`unfolding_step` must be an object")),
    }
}

fn collect_step_locus_universe(
    loci_ids: &[String],
    support_flows: &SupportFlowTable,
) -> Result<(usize, BTreeMap<String, usize>), Diagnostic> {
    if support_flows.is_empty() {
        return Ok((loci_ids.len().max(1), BTreeMap::new()));
    }
    let mut names: Vec<String> = Vec::new();
    let mut idx: BTreeMap<String, usize> = BTreeMap::new();
    let mut add = |name: &str| {
        if !name.is_empty() && !idx.contains_key(name) {
            let k = names.len();
            names.push(String::from(name));
            idx.insert(String::from(name), k);
        }
    };
    for id in loci_ids {
        add(id);
    }
    for f in &support_flows.flows {
        add(&f.locus);
    }
    drop(add);
    if names.is_empty() {
        names.push(String::from("_locus_0"));
        idx.insert(String::from("_locus_0"), 0);
    }
    if names.len() > MAX_CGG_UNFOLDING_NODES {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("step loci + support_flows exceed {MAX_CGG_UNFOLDING_NODES}"),
        ));
    }
    Ok((names.len(), idx))
}

struct StepFlowVocab {
    unat: UNatHelpers,
    flow_id: u32,
    flow_ctors: Vec<u32>,
    flow_rec_id: u32,
    reserve_flow_id: u32,
    supply_flow_id: u32,
    draw_flow_id: u32,
    floor_flow_id: u32,
    flow_budget_holds_id: u32,
}

struct StepSharedVocab {
    s_pre: u32,
    s_post: u32,
    pre_check_id: u32,
    pre_hold_id: u32,
    step_guard_id: u32,
    step_witness_id: u32,
    step_witness_mk_id: u32,
    flows: Option<StepFlowVocab>,
}

fn add_step_shared_vocab(
    kb: &mut KernelBuilder,
    h: &CoreHelpers,
    loci_ids: &[String],
    preconditions_hold: bool,
    support_flows: &SupportFlowTable,
) -> Result<StepSharedVocab, Diagnostic> {
    let (locus_count, locus_idx) = collect_step_locus_universe(loci_ids, support_flows)?;
    let locus_ctors: Vec<String> = (0..locus_count).map(|i| format!("L_{i}")).collect();
    let locus_refs: Vec<&str> = locus_ctors.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, _) = kb.add_enum("ULocus", &locus_refs);

    let (state_tag_id, state_ctors, _) = kb.add_enum("StateTag", &["s_pre", "s_post"]);
    let s_pre = state_ctors[0];
    let s_post = state_ctors[1];

    let pre_check_id = kb.add_def(
        "preCheck",
        c(h.ubool_id),
        c(if preconditions_hold {
            h.btrue_id
        } else {
            h.bfalse_id
        }),
    );
    let pre_hold_id = kb.add_def(
        "PreHold",
        prop(),
        apps(
            c_lvls(CONST_EQ, vec![Level::one()]),
            &[c(h.ubool_id), c(h.btrue_id), c(pre_check_id)],
        ),
    );
    let step_guard_id = kb.add_def(
        "stepGuard",
        arrow(c(h.ubool_id), prop()),
        lam(
            KRole::Domain,
            c(h.ubool_id),
            apps(
                c_lvls(h.ubool_rec_id, vec![Level::one()]),
                &[
                    lam(KRole::Domain, c(h.ubool_id), prop()),
                    c(h.unit_prop_id),
                    c(h.empty_id),
                    Term::Var(0),
                ],
            ),
        ),
    );

    let step_witness_id = kb.alloc_id();
    let step_witness_mk_id = kb.alloc_id();
    let step_witness_rec_id = kb.alloc_id();
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: step_witness_id,
        name: String::from("StepWitness"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(h.ubool_id), arrow(c(state_tag_id), arrow(c(state_tag_id), prop()))),
        ctors: vec![CtorInput {
            id: step_witness_mk_id,
            name: String::from("StepWitness.mk"),
            ty: apps(c(step_witness_id), &[c(h.btrue_id), c(s_pre), c(s_post)]),
        }],
        rec_id: step_witness_rec_id,
        rec_name: String::from("StepWitness.rec"),
        level_constraints: Vec::new(),
    }));

    let flows = if support_flows.is_empty() {
        None
    } else {
        let unat = kb.add_unat_helpers(h);
        let m = support_flows.flows.len();
        let flow_labels: Vec<String> = (0..m).map(|i| format!("F_{i}")).collect();
        let flow_refs: Vec<&str> = flow_labels.iter().map(|s| s.as_str()).collect();
        let (flow_id, flow_ctors, flow_rec_id) = kb.add_enum("FlowIdx", &flow_refs);

        let _common_den_id = kb.add_def(
            "commonDenom",
            c(unat.unat_id),
            unat.lit(support_flows.common_den),
        );

        let mut fl_args = vec![lam(KRole::Domain, c(flow_id), c(ulocus_id))];
        for f in &support_flows.flows {
            let lidx = locus_idx[&f.locus];
            fl_args.push(c(ulocus_ctors[lidx]));
        }
        fl_args.push(Term::Var(0));
        let _flow_locus_id = kb.add_def(
            "flowLocus",
            arrow(c(flow_id), c(ulocus_id)),
            lam(
                KRole::Domain,
                c(flow_id),
                apps(c_lvls(flow_rec_id, vec![Level::one()]), &fl_args),
            ),
        );

        let add_nat_table = |kb: &mut KernelBuilder, name: &str, vals: Vec<u64>| -> u32 {
            let mut args = vec![lam(KRole::Domain, c(flow_id), c(unat.unat_id))];
            for v in vals {
                args.push(unat.lit(v));
            }
            args.push(Term::Var(0));
            kb.add_def(
                name,
                arrow(c(flow_id), c(unat.unat_id)),
                lam(
                    KRole::Domain,
                    c(flow_id),
                    apps(c_lvls(flow_rec_id, vec![Level::one()]), &args),
                ),
            )
        };

        let reserve_flow_id = add_nat_table(
            kb,
            "reserveFlow",
            support_flows.flows.iter().map(|f| f.reserve_before).collect(),
        );
        let supply_flow_id = add_nat_table(
            kb,
            "supplyFlow",
            support_flows.flows.iter().map(|f| f.supply).collect(),
        );
        let draw_flow_id = add_nat_table(
            kb,
            "drawFlow",
            support_flows.flows.iter().map(|f| f.draw).collect(),
        );
        let floor_flow_id = add_nat_table(
            kb,
            "floorFlow",
            support_flows.flows.iter().map(|f| f.floor).collect(),
        );

        let flow_budget_holds_id = kb.add_def(
            "FlowBudgetHolds",
            prop(),
            pi(
                KRole::Domain,
                c(flow_id),
                apps(
                    c(unat.le_id),
                    &[
                        apps(
                            c(unat.add_id),
                            &[
                                app(c(draw_flow_id), Term::Var(0)),
                                app(c(floor_flow_id), Term::Var(0)),
                            ],
                        ),
                        apps(
                            c(unat.add_id),
                            &[
                                app(c(reserve_flow_id), Term::Var(0)),
                                app(c(supply_flow_id), Term::Var(0)),
                            ],
                        ),
                    ],
                ),
            ),
        );

        Some(StepFlowVocab {
            unat,
            flow_id,
            flow_ctors,
            flow_rec_id,
            reserve_flow_id,
            supply_flow_id,
            draw_flow_id,
            floor_flow_id,
            flow_budget_holds_id,
        })
    };

    Ok(StepSharedVocab {
        s_pre,
        s_post,
        pre_check_id,
        pre_hold_id,
        step_guard_id,
        step_witness_id,
        step_witness_mk_id,
        flows,
    })
}

fn step_transport_ty(h: &CoreHelpers, v: &StepSharedVocab) -> Term {
    pi(
        KRole::Domain,
        c(h.ubool_id),
        pi(
            KRole::Premise,
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(h.ubool_id), c(h.btrue_id), Term::Var(0)],
            ),
            apps(c(v.step_witness_id), &[Term::Var(1), c(v.s_pre), c(v.s_post)]),
        ),
    )
}

fn step_theorem_ty(
    h: &CoreHelpers,
    v: &StepSharedVocab,
    preconditions_hold: bool,
    all_flows_ok: bool,
) -> Term {
    match &v.flows {
        None => {
            if preconditions_hold {
                apps(c(h.and_id), &[c(v.pre_hold_id), step_transport_ty(h, v)])
            } else {
                arrow(c(v.pre_hold_id), c(h.empty_id))
            }
        }
        Some(fv) => {
            if !all_flows_ok {
                arrow(c(fv.flow_budget_holds_id), c(h.empty_id))
            } else if preconditions_hold {
                let rhs = apps(
                    c(h.and_id),
                    &[c(fv.flow_budget_holds_id), step_transport_ty(h, v)],
                );
                apps(c(h.and_id), &[c(v.pre_hold_id), rhs])
            } else {
                arrow(c(v.pre_hold_id), c(h.empty_id))
            }
        }
    }
}

struct RawGoalLocusSpec {
    names: Vec<String>,
    mut_set: Vec<bool>,
    obs_idx: usize,
    seed_indices: Vec<usize>,
    direct_edges: Vec<(usize, usize)>,
    has_disturbance: bool,
    dist_tgt_idx: usize,
    fiber_table: Option<(FiberTableSpec, FiberTableOutcome, usize)>,
}

fn select_fiber_table<'a, T>(
    couplings: &'a [T],
    get_table: impl Fn(&'a T) -> Option<&'a FiberTableSpec>,
    get_tgt_idx: impl Fn(&'a T) -> usize,
    get_has_disturbance: impl Fn(&'a T) -> bool,
) -> Option<(&'a FiberTableSpec, FiberTableOutcome, usize)> {
    let any_disturbed = couplings.iter().any(|c| get_has_disturbance(c));
    let mut best: Option<(&'a FiberTableSpec, FiberTableOutcome, usize, u8)> = None;
    for c in couplings {
        if let Some(ft) = get_table(c) {
            let outcome = ft.classify();
            let prio = match outcome {
                FiberTableOutcome::DynamicFiberSplit { .. } => 3,
                FiberTableOutcome::StaticCollision { .. } => 2,
                FiberTableOutcome::StepDisturbed { .. } => 1,
                FiberTableOutcome::Clean => 0,
            };
            if best.as_ref().map_or(true, |b| prio > b.3) {
                best = Some((ft, outcome, get_tgt_idx(c), prio));
            }
        }
    }
    match best {
        Some((ft, outcome, tgt, _)) => {
            if outcome == FiberTableOutcome::Clean && any_disturbed {
                None
            } else {
                Some((ft, outcome, tgt))
            }
        }
        None => None,
    }
}

fn raw_goal_locus_spec(bundle: &Value) -> Result<RawGoalLocusSpec, Diagnostic> {
    let mut names: Vec<String> = Vec::new();
    let mut index: BTreeMap<String, usize> = BTreeMap::new();
    let mut push_name = |name: &str| {
        if !name.is_empty() && !index.contains_key(name) {
            let idx = names.len();
            names.push(String::from(name));
            index.insert(String::from(name), idx);
        }
    };

    let mut locus_ids: Vec<String> = Vec::new();
    if let Some(v) = bundle.get("loci") {
        if !matches!(v, Value::Null) {
            let arr = v
                .as_array()
                .ok_or_else(|| syntax("`loci` must be an array"))?;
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
                locus_ids.push(String::from(id));
            }
        }
    }

    let step_obj = match bundle.get("unfolding_step") {
        None | Some(Value::Null) => None,
        Some(s @ Value::Object(_)) => Some(s),
        Some(_) => return Err(syntax("`unfolding_step` must be an object")),
    };

    let mut couplings_raw: Vec<(String, String, bool, Option<FiberTableSpec>)> = Vec::new();
    if let Some(v) = bundle.get("couplings") {
        if !matches!(v, Value::Null) {
            let arr = v
                .as_array()
                .ok_or_else(|| syntax("`couplings` must be an array"))?;
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`couplings[{i}]` must be an object")));
                }
                let obs = item
                    .str("observer")
                    .or_else(|| item.str("observer_locus"))
                    .ok_or_else(|| syntax(format!("`couplings[{i}].observer` must be a string")))?;
                let tgt = item
                    .str("observed")
                    .or_else(|| item.str("observed_locus"))
                    .ok_or_else(|| syntax(format!("`couplings[{i}].observed` must be a string")))?;
                if obs.is_empty() || tgt.is_empty() {
                    return Err(syntax(format!(
                        "`couplings[{i}]` observer and observed must be non-empty"
                    )));
                }
                let mut dummy_unmapped = Vec::new();
                let dist_len = parse_kv_pairs_or_object(
                    item.get("disturbance"),
                    &format!("couplings[{i}].disturbance"),
                    &mut dummy_unmapped,
                )?;
                let fiber_table = parse_coupling_fiber_table(
                    item,
                    &format!("couplings[{i}]"),
                    step_obj,
                    bundle,
                    dist_len > 0,
                    &mut dummy_unmapped,
                )?;
                let step_moved = fiber_table
                    .as_ref()
                    .is_some_and(|ft| ft.post_step.iter().enumerate().any(|(s, &nxt)| nxt != s));
                couplings_raw.push((
                    String::from(obs),
                    String::from(tgt),
                    dist_len > 0 || step_moved,
                    fiber_table,
                ));
            }
        }
    }

    if let Some(steps_val) = bundle.get("steps") {
        if !matches!(steps_val, Value::Null) {
            let arr = steps_val
                .as_array()
                .ok_or_else(|| syntax("`steps` must be an array"))?;
            if arr.is_empty() {
                return Err(syntax(
                    "`steps` must be non-empty when present (1 <= steps.len() <= 64)",
                ));
            }
            let top_default_obs = match step_obj {
                None => couplings_raw
                    .first()
                    .map(|c| c.1.clone())
                    .unwrap_or_else(|| String::from("_obs_locus")),
                Some(s) => match s.get("observed_locus") {
                    None | Some(Value::Null) => couplings_raw
                        .first()
                        .map(|c| c.1.clone())
                        .unwrap_or_else(|| String::from("_obs_locus")),
                    Some(Value::String(ol)) if !ol.is_empty() => ol.clone(),
                    Some(Value::String(_)) => {
                        return Err(syntax("`unfolding_step.observed_locus` must be non-empty"))
                    }
                    Some(_) => {
                        return Err(syntax("`unfolding_step.observed_locus` must be a string"))
                    }
                },
            };

            struct RawStepSpec {
                mutated_loci: Vec<String>,
                observed_locus: String,
                coupled_loci: Vec<String>,
                causal_edges: Vec<(String, String)>,
                couplings: Vec<(String, String, bool, Option<FiberTableSpec>)>,
            }

            let mut parsed_steps = Vec::with_capacity(arr.len());
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`steps[{i}]` must be an object")));
                }
                let mut dummy_unmapped = Vec::new();
                let s_couplings = match item.get("couplings") {
                    None | Some(Value::Null) => couplings_raw.clone(),
                    Some(cv) => parse_couplings_array(
                        Some(cv),
                        &format!("steps[{i}].couplings"),
                        Some(item),
                        bundle,
                        &mut dummy_unmapped,
                    )?
                    .into_iter()
                    .map(|c| (c.observer, c.observed, c.has_disturbance, c.fiber_table))
                    .collect(),
                };
                let s_mutated = parse_string_list(item, "mutated_loci")?;
                let s_observed = match item.get("observed_locus") {
                    None | Some(Value::Null) => {
                        if let Some(c0) = s_couplings.first() {
                            c0.1.clone()
                        } else {
                            top_default_obs.clone()
                        }
                    }
                    Some(Value::String(ol)) if !ol.is_empty() => ol.clone(),
                    Some(Value::String(_)) => {
                        return Err(syntax(format!("`steps[{i}].observed_locus` must be non-empty")))
                    }
                    Some(_) => {
                        return Err(syntax(format!("`steps[{i}].observed_locus` must be a string")))
                    }
                };
                let s_coupled = parse_string_list(item, "coupled_loci")?;
                let s_edges = parse_causal_edges_array(
                    item.get("causal_edges"),
                    &format!("steps[{i}].causal_edges"),
                    &mut dummy_unmapped,
                )?;
                parsed_steps.push(RawStepSpec {
                    mutated_loci: s_mutated,
                    observed_locus: s_observed,
                    coupled_loci: s_coupled,
                    causal_edges: s_edges,
                    couplings: s_couplings,
                });
            }

            for id in &locus_ids {
                push_name(id);
            }
            for (o, t, _, _) in &couplings_raw {
                push_name(o);
                push_name(t);
            }
            for ps in &parsed_steps {
                for m in &ps.mutated_loci {
                    push_name(m);
                }
                push_name(&ps.observed_locus);
                for (o, t, _, _) in &ps.couplings {
                    push_name(o);
                    push_name(t);
                }
                for cl in &ps.coupled_loci {
                    push_name(cl);
                }
                for (u, v) in &ps.causal_edges {
                    push_name(u);
                    push_name(v);
                }
            }
            drop(push_name);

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

            let last = parsed_steps.last().expect("non-empty steps");
            let n = names.len();
            let mut mut_set = vec![false; n];
            for m in &last.mutated_loci {
                if let Some(&idx) = index.get(m) {
                    mut_set[idx] = true;
                }
            }
            let obs_idx = index[&last.observed_locus];
            let mut seed_indices = Vec::with_capacity(last.coupled_loci.len());
            for cl in &last.coupled_loci {
                if let Some(&idx) = index.get(cl) {
                    seed_indices.push(idx);
                }
            }
            let mut direct_edges = Vec::new();
            for (u, v) in &last.causal_edges {
                if let (Some(&ui), Some(&vi)) = (index.get(u), index.get(v)) {
                    direct_edges.push((ui, vi));
                }
            }
            for (o, t, has_dist, _) in &last.couplings {
                if *has_dist {
                    if let (Some(&oi), Some(&di)) = (index.get(o), index.get(t)) {
                        direct_edges.push((oi, di));
                        direct_edges.push((di, oi));
                    }
                }
            }

            let dist_step = parsed_steps
                .iter()
                .rev()
                .find(|ps| ps.couplings.iter().any(|c| c.2))
                .unwrap_or(last);
            let disturbed = dist_step.couplings.iter().find(|c| c.2);
            let has_disturbance = disturbed.is_some();
            let dist_tgt_idx = disturbed
                .and_then(|c| index.get(&c.1).copied())
                .or_else(|| dist_step.couplings.first().and_then(|c| index.get(&c.1).copied()))
                .unwrap_or(0);
            let fiber_table = select_fiber_table(
                &dist_step.couplings,
                |c| c.3.as_ref(),
                |c| index.get(&c.1).copied().unwrap_or(0),
                |c| c.2,
            )
            .map(|(ft, outcome, tgt)| (ft.clone(), outcome, tgt));

            return Ok(RawGoalLocusSpec {
                names,
                mut_set,
                obs_idx,
                seed_indices,
                direct_edges,
                has_disturbance,
                dist_tgt_idx,
                fiber_table,
            });
        }
    }
    let mutated_loci = match step_obj {
        Some(s) => parse_string_list(s, "mutated_loci")?,
        None => Vec::new(),
    };
    let observed_locus = match step_obj.and_then(|s| s.get("observed_locus")) {
        None | Some(Value::Null) => couplings_raw
            .first()
            .map(|c| c.1.clone())
            .unwrap_or_else(|| String::from("_obs_locus")),
        Some(Value::String(ol)) => {
            if ol.is_empty() {
                return Err(syntax("`unfolding_step.observed_locus` must be non-empty"));
            }
            ol.clone()
        }
        Some(_) => return Err(syntax("`unfolding_step.observed_locus` must be a string")),
    };
    let coupled_loci = match step_obj {
        Some(s) => parse_string_list(s, "coupled_loci")?,
        None => Vec::new(),
    };
    let mut causal_edges: Vec<(String, String)> = Vec::new();
    if let Some(ce) = step_obj.and_then(|s| s.get("causal_edges")) {
        if !matches!(ce, Value::Null) {
            let arr = ce
                .as_array()
                .ok_or_else(|| syntax("`unfolding_step.causal_edges` must be an array"))?;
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
                causal_edges.push((String::from(u), String::from(v)));
            }
        }
    }

    for id in &locus_ids {
        push_name(id);
    }
    for m in &mutated_loci {
        push_name(m);
    }
    push_name(&observed_locus);
    for (o, t, _, _) in &couplings_raw {
        push_name(o);
        push_name(t);
    }
    for cl in &coupled_loci {
        push_name(cl);
    }
    for (u, v) in &causal_edges {
        push_name(u);
        push_name(v);
    }
    drop(push_name);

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

    let n = names.len();
    let mut mut_set = vec![false; n];
    for m in &mutated_loci {
        if let Some(&idx) = index.get(m) {
            mut_set[idx] = true;
        }
    }
    let obs_idx = index[&observed_locus];

    let mut seed_indices = Vec::with_capacity(coupled_loci.len());
    for cl in &coupled_loci {
        if let Some(&idx) = index.get(cl) {
            seed_indices.push(idx);
        }
    }
    let mut direct_edges = Vec::new();
    for (u, v) in &causal_edges {
        if let (Some(&ui), Some(&vi)) = (index.get(u), index.get(v)) {
            direct_edges.push((ui, vi));
        }
    }
    for (o, t, has_dist, _) in &couplings_raw {
        if *has_dist {
            if let (Some(&oi), Some(&di)) = (index.get(o), index.get(t)) {
                direct_edges.push((oi, di));
                direct_edges.push((di, oi));
            }
        }
    }

    let disturbed = couplings_raw.iter().find(|c| c.2);
    let has_disturbance = disturbed.is_some();
    let dist_tgt_idx = disturbed
        .and_then(|c| index.get(&c.1).copied())
        .or_else(|| couplings_raw.first().and_then(|c| index.get(&c.1).copied()))
        .unwrap_or(0);

    let fiber_table = select_fiber_table(
        &couplings_raw,
        |c| c.3.as_ref(),
        |c| index.get(&c.1).copied().unwrap_or(0),
        |c| c.2,
    )
    .map(|(ft, outcome, tgt)| (ft.clone(), outcome, tgt));

    Ok(RawGoalLocusSpec {
        names,
        mut_set,
        obs_idx,
        seed_indices,
        direct_edges,
        has_disturbance,
        dist_tgt_idx,
        fiber_table,
    })
}

fn encode_goal_bundle(
    mut kb: KernelBuilder,
    name: &str,
    stratum: Stratum,
    ty: Term,
) -> Result<Vec<u8>, Diagnostic> {
    if kb.next_id >= GOAL_ROOT_ID {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("goal declaration count exceeded GOAL_ROOT_ID ({GOAL_ROOT_ID})"),
        ));
    }
    let eff = target_taint_effect(stratum);
    kb.decls.push(DeclInput::Thm {
        id: GOAL_ROOT_ID,
        name: String::from(name),
        level_params: 0,
        eff_params: 0,
        declared_eff: eff,
        totality: Totality::Total,
        ty,
        proof: Term::prop(),
        level_constraints: Vec::new(),
    });
    let mut budget = KernelBudget::default();
    encode_dcert(
        &CertBundle {
            root_id: GOAL_ROOT_ID,
            decls: kb.decls,
        },
        &mut budget,
    )
    .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode goal failed: {e:?}")))
}

fn build_goal_unfolding_step(bundle: &Value, stratum: Stratum) -> Result<Vec<u8>, Diagnostic> {
    let loci_ids = raw_goal_loci_ids(bundle)?;
    let preconditions_hold = raw_goal_preconditions_hold(bundle)?;
    let step_obj = match bundle.get("unfolding_step") {
        None | Some(Value::Null) => None,
        Some(s @ Value::Object(_)) => Some(s),
        Some(_) => return Err(syntax("`unfolding_step` must be an object")),
    };
    let mut dummy_unmapped = Vec::new();
    let support_flows = parse_support_flows(bundle, step_obj, &mut dummy_unmapped)?;
    let all_flows_ok = support_flows.first_depleted_index().is_none();

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();
    let vocab = add_step_shared_vocab(&mut kb, &h, &loci_ids, preconditions_hold, &support_flows)?;
    let thm_ty = step_theorem_ty(&h, &vocab, preconditions_hold, all_flows_ok);

    encode_goal_bundle(kb, "thm_unfolding_step", stratum, thm_ty)
}

fn build_goal_uncoupled_invariance(bundle: &Value, stratum: Stratum) -> Result<Vec<u8>, Diagnostic> {
    let spec = raw_goal_locus_spec(bundle)?;
    let n = spec.names.len();

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    let ctor_labels: Vec<String> = (0..n).map(|i| format!("L_{i}")).collect();
    let ctor_refs: Vec<&str> = ctor_labels.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, ulocus_rec_id) = kb.add_enum("ULocus", &ctor_refs);

    let (state_id, state_ctors, state_rec_id) = kb.add_enum("StateInd", &["s0", "s1"]);
    let s0_id = state_ctors[0];

    let (obs_val_id, obs_val_ctors, _) = kb.add_enum("ObsVal", &["val_pre", "val_mut"]);
    let val_pre = obs_val_ctors[0];
    let val_mut = obs_val_ctors[1];

    let mut overlaps_args = vec![lam(KRole::Domain, c(ulocus_id), c(h.ubool_id))];
    for &is_mut in &spec.mut_set {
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

    let direct_coupled_id = kb.alloc_id();
    let direct_coupled_rec_id = kb.alloc_id();
    let mut direct_ctors = Vec::with_capacity(spec.direct_edges.len());
    for (k, &(u, v)) in spec.direct_edges.iter().enumerate() {
        let cid = kb.alloc_id();
        direct_ctors.push(CtorInput {
            id: cid,
            name: format!("DirectCoupled.e_{k}"),
            ty: apps(c(direct_coupled_id), &[c(ulocus_ctors[u]), c(ulocus_ctors[v])]),
        });
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: direct_coupled_id,
        name: String::from("DirectCoupled"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(ulocus_id), arrow(c(ulocus_id), prop())),
        ctors: direct_ctors,
        rec_id: direct_coupled_rec_id,
        rec_name: String::from("DirectCoupled.rec"),
        level_constraints: Vec::new(),
    }));

    let seed_coupled_id = kb.alloc_id();
    let seed_coupled_rec_id = kb.alloc_id();
    let mut seed_ctors = Vec::with_capacity(spec.seed_indices.len());
    for (k, &idx) in spec.seed_indices.iter().enumerate() {
        let cid = kb.alloc_id();
        seed_ctors.push(CtorInput {
            id: cid,
            name: format!("SeedCoupled.s_{k}"),
            ty: app(c(seed_coupled_id), c(ulocus_ctors[idx])),
        });
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: seed_coupled_id,
        name: String::from("SeedCoupled"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(ulocus_id), prop()),
        ctors: seed_ctors,
        rec_id: seed_coupled_rec_id,
        rec_name: String::from("SeedCoupled.rec"),
        level_constraints: Vec::new(),
    }));

    let has_path_id = kb.alloc_id();
    let has_path_seed_id = kb.alloc_id();
    let has_path_mut_id = kb.alloc_id();
    let has_path_trans_id = kb.alloc_id();
    let has_path_rec_id = kb.alloc_id();
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: has_path_id,
        name: String::from("HasCausalPath"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(ulocus_id), prop()),
        ctors: vec![
            CtorInput {
                id: has_path_seed_id,
                name: String::from("HasCausalPath.seed"),
                ty: pi(
                    KRole::Domain,
                    c(ulocus_id),
                    pi(
                        KRole::Premise,
                        app(c(seed_coupled_id), Term::Var(0)),
                        app(c(has_path_id), Term::Var(1)),
                    ),
                ),
            },
            CtorInput {
                id: has_path_mut_id,
                name: String::from("HasCausalPath.stepMut"),
                ty: pi(
                    KRole::Domain,
                    c(ulocus_id),
                    pi(
                        KRole::Domain,
                        c(ulocus_id),
                        pi(
                            KRole::Premise,
                            apps(
                                c_lvls(CONST_EQ, vec![Level::one()]),
                                &[
                                    c(h.ubool_id),
                                    app(c(overlaps_id), Term::Var(1)),
                                    c(h.btrue_id),
                                ],
                            ),
                            pi(
                                KRole::Premise,
                                apps(c(direct_coupled_id), &[Term::Var(2), Term::Var(1)]),
                                app(c(has_path_id), Term::Var(2)),
                            ),
                        ),
                    ),
                ),
            },
            CtorInput {
                id: has_path_trans_id,
                name: String::from("HasCausalPath.stepTrans"),
                ty: pi(
                    KRole::Domain,
                    c(ulocus_id),
                    pi(
                        KRole::Domain,
                        c(ulocus_id),
                        pi(
                            KRole::Premise,
                            app(c(has_path_id), Term::Var(1)),
                            pi(
                                KRole::Premise,
                                apps(c(direct_coupled_id), &[Term::Var(2), Term::Var(1)]),
                                app(c(has_path_id), Term::Var(2)),
                            ),
                        ),
                    ),
                ),
            },
        ],
        rec_id: has_path_rec_id,
        rec_name: String::from("HasCausalPath.rec"),
        level_constraints: Vec::new(),
    }));

    let apply_by_flag_id = kb.add_def(
        "applyByFlag",
        arrow(c(h.ubool_id), arrow(c(h.ubool_id), arrow(c(obs_val_id), c(obs_val_id)))),
        lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
                KRole::Domain,
                c(h.ubool_id),
                lam(
                    KRole::Domain,
                    c(obs_val_id),
                    apps(
                        c_lvls(h.ubool_rec_id, vec![Level::one()]),
                        &[
                            lam(KRole::Domain, c(h.ubool_id), c(obs_val_id)),
                            c(val_mut),
                            apps(
                                c_lvls(h.ubool_rec_id, vec![Level::one()]),
                                &[
                                    lam(KRole::Domain, c(h.ubool_id), c(obs_val_id)),
                                    c(val_mut),
                                    Term::Var(0),
                                    Term::Var(1),
                                ],
                            ),
                            Term::Var(2),
                        ],
                    ),
                ),
            ),
        ),
    );

    let locus_to_obs = arrow(c(ulocus_id), c(obs_val_id));
    let s0_fn = lam(KRole::Domain, c(ulocus_id), c(val_pre));
    let s1_fn = lam(
        KRole::Domain,
        c(ulocus_id),
        apps(
            c(apply_by_flag_id),
            &[app(c(overlaps_id), Term::Var(0)), c(h.bfalse_id), c(val_pre)],
        ),
    );
    let state_at_id = kb.add_def(
        "stateAt",
        arrow(c(state_id), locus_to_obs.clone()),
        lam(
            KRole::Domain,
            c(state_id),
            lam(
                KRole::Domain,
                c(ulocus_id),
                app(
                    apps(
                        c_lvls(state_rec_id, vec![Level::one()]),
                        &[
                            lam(KRole::Domain, c(state_id), locus_to_obs),
                            s0_fn,
                            s1_fn,
                            Term::Var(1),
                        ],
                    ),
                    Term::Var(0),
                ),
            ),
        ),
    );

    let obs_locus = c(ulocus_ctors[spec.obs_idx]);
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
    let pre_obs = app(c(proj_observed_id), c(s0_id));
    let transport_ty = pi(
        KRole::Domain,
        c(h.ubool_id),
        pi(
            KRole::Domain,
            c(h.ubool_id),
            pi(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(1)],
                ),
                pi(
                    KRole::Premise,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[c(h.ubool_id), c(h.bfalse_id), Term::Var(1)],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(obs_val_id),
                            apps(c(apply_by_flag_id), &[Term::Var(3), Term::Var(2), pre_obs.clone()]),
                            pre_obs,
                        ],
                    ),
                ),
            ),
        ),
    );

    let thm_ty = apps(
        c(h.and_id),
        &[
            hyp_disj,
            apps(c(h.and_id), &[hyp_uncoupled, transport_ty]),
        ],
    );

    encode_goal_bundle(kb, "thm_uncoupled_invariance", stratum, thm_ty)
}

struct FiberTableVocab {
    state_id: u32,
    state_ctors: Vec<u32>,
    state_rec_id: u32,
    obs_id: u32,
    obs_ctors: Vec<u32>,
    obs_rec_id: u32,
    fiber_map_id: u32,
    post_step_id: u32,
    non_collision_id: u32,
    step_non_disturb_id: u32,
}

fn add_fiber_table_vocab(
    kb: &mut KernelBuilder,
    h: &CoreHelpers,
    locus_count: usize,
    tgt_idx: usize,
    ft: &FiberTableSpec,
) -> FiberTableVocab {
    let locus_labels: Vec<String> = (0..locus_count).map(|i| format!("L_{i}")).collect();
    let locus_refs: Vec<&str> = locus_labels.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, _) = kb.add_enum("ULocus", &locus_refs);
    let _target_locus_id = kb.add_def("targetLocus", c(ulocus_id), c(ulocus_ctors[tgt_idx]));

    let label_tag = |s: &str| -> String {
        let d = Sha256::digest(s.as_bytes());
        hex_bytes(&d[..4])
    };
    let state_labels: Vec<String> = ft
        .states
        .iter()
        .enumerate()
        .map(|(i, s)| format!("S_{i}_{}", label_tag(s)))
        .collect();
    let state_refs: Vec<&str> = state_labels.iter().map(|s| s.as_str()).collect();
    let (state_id, state_ctors, state_rec_id) = kb.add_enum("State", &state_refs);

    let obs_labels: Vec<String> = ft
        .obs_vals
        .iter()
        .enumerate()
        .map(|(i, o)| format!("O_{i}_{}", label_tag(o)))
        .collect();
    let obs_refs: Vec<&str> = obs_labels.iter().map(|s| s.as_str()).collect();
    let (obs_id, obs_ctors, obs_rec_id) = kb.add_enum("ObsVal", &obs_refs);

    let mut fm_args = vec![lam(KRole::Domain, c(state_id), c(obs_id))];
    for &oid in &ft.fiber_map {
        fm_args.push(c(obs_ctors[oid]));
    }
    fm_args.push(Term::Var(0));
    let fiber_map_id = kb.add_def(
        "fiberMap",
        arrow(c(state_id), c(obs_id)),
        lam(
            KRole::Domain,
            c(state_id),
            apps(c_lvls(state_rec_id, vec![Level::one()]), &fm_args),
        ),
    );

    let mut ps_args = vec![lam(KRole::Domain, c(state_id), c(state_id))];
    for &nxt in &ft.post_step {
        ps_args.push(c(state_ctors[nxt]));
    }
    ps_args.push(Term::Var(0));
    let post_step_id = kb.add_def(
        "postStep",
        arrow(c(state_id), c(state_id)),
        lam(
            KRole::Domain,
            c(state_id),
            apps(c_lvls(state_rec_id, vec![Level::one()]), &ps_args),
        ),
    );

    let non_collision_id = kb.add_def(
        "FiberNonCollision",
        prop(),
        pi(
            KRole::Domain,
            c(state_id),
            pi(
                KRole::Domain,
                c(state_id),
                arrow(
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(obs_id),
                            app(c(fiber_map_id), Term::Var(1)),
                            app(c(fiber_map_id), Term::Var(0)),
                        ],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[c(state_id), Term::Var(2), Term::Var(1)],
                    ),
                ),
            ),
        ),
    );

    let step_non_disturb_id = kb.add_def(
        "StepNonDisturb",
        prop(),
        pi(
            KRole::Domain,
            c(state_id),
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(state_id), app(c(post_step_id), Term::Var(0)), Term::Var(0)],
            ),
        ),
    );

    let _ = h;
    FiberTableVocab {
        state_id,
        state_ctors,
        state_rec_id,
        obs_id,
        obs_ctors,
        obs_rec_id,
        fiber_map_id,
        post_step_id,
        non_collision_id,
        step_non_disturb_id,
    }
}

fn fiber_table_theorem_ty(
    h: &CoreHelpers,
    v: &FiberTableVocab,
    outcome: FiberTableOutcome,
) -> Term {
    match outcome {
        FiberTableOutcome::Clean => apps(
            c(h.and_id),
            &[c(v.non_collision_id), c(v.step_non_disturb_id)],
        ),
        FiberTableOutcome::DynamicFiberSplit { .. } => {
            let body = apps(
                c(h.and_id),
                &[
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.obs_id),
                            app(c(v.fiber_map_id), Term::Var(1)),
                            app(c(v.fiber_map_id), Term::Var(0)),
                        ],
                    ),
                    apps(
                        c(h.and_id),
                        &[
                            arrow(
                                apps(
                                    c_lvls(CONST_EQ, vec![Level::one()]),
                                    &[c(v.state_id), Term::Var(1), Term::Var(0)],
                                ),
                                c(h.empty_id),
                            ),
                            arrow(
                                apps(
                                    c_lvls(CONST_EQ, vec![Level::one()]),
                                    &[
                                        c(v.obs_id),
                                        app(c(v.fiber_map_id), app(c(v.post_step_id), Term::Var(1))),
                                        app(c(v.fiber_map_id), app(c(v.post_step_id), Term::Var(0))),
                                    ],
                                ),
                                c(h.empty_id),
                            ),
                        ],
                    ),
                ],
            );
            apps(
                c(h.exists_id),
                &[
                    c(v.state_id),
                    lam(
                        KRole::Domain,
                        c(v.state_id),
                        apps(
                            c(h.exists_id),
                            &[c(v.state_id), lam(KRole::Domain, c(v.state_id), body)],
                        ),
                    ),
                ],
            )
        }
        FiberTableOutcome::StaticCollision { .. } => {
            let body = apps(
                c(h.and_id),
                &[
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.obs_id),
                            app(c(v.fiber_map_id), Term::Var(1)),
                            app(c(v.fiber_map_id), Term::Var(0)),
                        ],
                    ),
                    arrow(
                        apps(
                            c_lvls(CONST_EQ, vec![Level::one()]),
                            &[c(v.state_id), Term::Var(1), Term::Var(0)],
                        ),
                        c(h.empty_id),
                    ),
                ],
            );
            apps(
                c(h.exists_id),
                &[
                    c(v.state_id),
                    lam(
                        KRole::Domain,
                        c(v.state_id),
                        apps(
                            c(h.exists_id),
                            &[c(v.state_id), lam(KRole::Domain, c(v.state_id), body)],
                        ),
                    ),
                ],
            )
        }
        FiberTableOutcome::StepDisturbed { .. } => {
            let body = apps(
                c(h.and_id),
                &[
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(v.post_step_id), Term::Var(1)),
                            Term::Var(0),
                        ],
                    ),
                    arrow(
                        apps(
                            c_lvls(CONST_EQ, vec![Level::one()]),
                            &[c(v.state_id), Term::Var(1), Term::Var(0)],
                        ),
                        c(h.empty_id),
                    ),
                ],
            );
            apps(
                c(h.exists_id),
                &[
                    c(v.state_id),
                    lam(
                        KRole::Domain,
                        c(v.state_id),
                        apps(
                            c(h.exists_id),
                            &[c(v.state_id), lam(KRole::Domain, c(v.state_id), body)],
                        ),
                    ),
                ],
            )
        }
    }
}

fn build_goal_conditional_non_disturbance(
    bundle: &Value,
    stratum: Stratum,
) -> Result<Vec<u8>, Diagnostic> {
    let spec = raw_goal_locus_spec(bundle)?;
    let n = spec.names.len();

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    if let Some((ft, outcome, tgt_idx)) = spec.fiber_table {
        if outcome != FiberTableOutcome::Clean || !spec.has_disturbance {
            let v = add_fiber_table_vocab(&mut kb, &h, n, tgt_idx, &ft);
            let thm_ty = fiber_table_theorem_ty(&h, &v, outcome);
            return encode_goal_bundle(kb, "thm_conditional_non_disturbance", stratum, thm_ty);
        }
    }

    let ctor_labels: Vec<String> = (0..n).map(|i| format!("L_{i}")).collect();
    let ctor_refs: Vec<&str> = ctor_labels.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, ulocus_rec_id) = kb.add_enum("ULocus", &ctor_refs);

    let (state_id, state_ctors, state_rec_id) = kb.add_enum("ObsState", &["s0", "s_obs"]);
    let s0_id = state_ctors[0];
    let s_obs_id = state_ctors[1];

    let (val_id, val_ctors, _) = kb.add_enum("IntrinsicVal", &["val_clean", "val_perturbed"]);
    let val_clean = val_ctors[0];
    let val_perturbed = val_ctors[1];

    let has_dist_id = kb.add_def(
        "hasDisturbance",
        c(h.ubool_id),
        c(if spec.has_disturbance {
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
            &[c(h.ubool_id), c(h.bfalse_id), c(has_dist_id)],
        ),
    );
    let observe_step_id = kb.add_def(
        "observeStep",
        arrow(c(state_id), c(state_id)),
        lam(KRole::Domain, c(state_id), c(s_obs_id)),
    );

    let dist_branch = apps(
        c_lvls(h.ubool_rec_id, vec![Level::one()]),
        &[
            lam(KRole::Domain, c(h.ubool_id), c(val_id)),
            c(val_perturbed),
            c(val_clean),
            Term::Var(2),
        ],
    );
    let mut obs_locus_args = vec![lam(KRole::Domain, c(ulocus_id), c(val_id))];
    for i in 0..n {
        if i == spec.dist_tgt_idx {
            obs_locus_args.push(dist_branch.clone());
        } else {
            obs_locus_args.push(c(val_clean));
        }
    }
    obs_locus_args.push(Term::Var(1));
    let obs_locus_case = apps(c_lvls(ulocus_rec_id, vec![Level::one()]), &obs_locus_args);

    let intrinsic_at_id = kb.add_def(
        "intrinsicAt",
        arrow(c(h.ubool_id), arrow(c(ulocus_id), arrow(c(state_id), c(val_id)))),
        lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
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
                            obs_locus_case,
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
    );
    let intrinsic_id = kb.add_def(
        "intrinsic",
        arrow(c(ulocus_id), arrow(c(state_id), c(val_id))),
        app(c(intrinsic_at_id), c(has_dist_id)),
    );

    let tgt = c(ulocus_ctors[spec.dist_tgt_idx]);
    let thm_ty = if !spec.has_disturbance {
        let transport_ty = pi(
            KRole::Domain,
            c(h.ubool_id),
            pi(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
                ),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(val_id),
                        apps(
                            c(intrinsic_at_id),
                            &[Term::Var(1), tgt.clone(), app(c(observe_step_id), c(s0_id))],
                        ),
                        apps(c(intrinsic_at_id), &[Term::Var(1), tgt, c(s0_id)]),
                    ],
                ),
            ),
        );
        apps(c(h.and_id), &[c(zero_dist_id), transport_ty])
    } else {
        let post_val = apps(
            c(intrinsic_id),
            &[tgt.clone(), app(c(observe_step_id), c(s0_id))],
        );
        let pre_val = apps(c(intrinsic_id), &[tgt, c(s0_id)]);
        let eq_prop = apps(
            c_lvls(CONST_EQ, vec![Level::one()]),
            &[c(val_id), post_val, pre_val],
        );
        arrow(eq_prop, c(h.empty_id))
    };

    encode_goal_bundle(kb, "thm_conditional_non_disturbance", stratum, thm_ty)
}

fn build_goal_open_future_or_capture(
    root: &Value,
    bundle: &Value,
    stratum: Stratum,
) -> Result<Vec<u8>, Diagnostic> {
    let synth_traj: Option<Value> = match bundle.get("trajectory") {
        None | Some(Value::Null) => match bundle.get("steps") {
            Some(Value::Array(arr)) if !arr.is_empty() && arr.len() <= MAX_CGG_UNFOLDING_NODES => {
                let k = arr.len();
                let nodes: Vec<Value> = (0..k).map(|i| Value::from(format!("q{i}"))).collect();
                let transitions: Vec<Value> = (0..k)
                    .map(|i| {
                        let next = if i + 1 < k { i + 1 } else { i };
                        Value::Array(vec![
                            Value::from(format!("q{i}")),
                            Value::from(format!("q{next}")),
                        ])
                    })
                    .collect();
                let last = Value::from(format!("q{}", k - 1));
                Some(Value::object(&[
                    ("nodes", Value::Array(nodes)),
                    ("initial", Value::from("q0")),
                    ("transitions", Value::Array(transitions)),
                    ("viable_nodes", Value::Array(vec![last])),
                    ("captured_basin", Value::Array(Vec::new())),
                ]))
            }
            _ => None,
        },
        _ => None,
    };
    let traj_obj = match (bundle.get("trajectory"), synth_traj.as_ref()) {
        (Some(t @ Value::Object(_)), _) => t,
        (None | Some(Value::Null), Some(st)) => st,
        _ => return Err(syntax("`trajectory.nodes` must be non-empty")),
    };
    let target_branch = parse_target_branch(root, bundle, Some(traj_obj))?;
    let nodes = parse_string_list(traj_obj, "nodes")?;
    let n = nodes.len();
    if n == 0 {
        return Err(syntax("`trajectory.nodes` must be non-empty"));
    }
    if n > MAX_CGG_UNFOLDING_NODES {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("trajectory nodes exceed {MAX_CGG_UNFOLDING_NODES}"),
        ));
    }
    let mut node_idx = BTreeMap::new();
    for (i, name) in nodes.iter().enumerate() {
        if name.is_empty() {
            return Err(syntax(format!("`trajectory.nodes[{i}]` must be non-empty")));
        }
        if node_idx.insert(name.as_str(), i).is_some() {
            return Err(syntax(format!("duplicate trajectory node `{name}`")));
        }
    }
    let q0_idx = match traj_obj.get("initial") {
        None | Some(Value::Null) => 0,
        Some(Value::String(s)) => *node_idx
            .get(s.as_str())
            .ok_or_else(|| syntax(format!("`trajectory.initial` `{s}` is not in `trajectory.nodes`")))?,
        Some(_) => return Err(syntax("`trajectory.initial` must be a string")),
    };

    let mut edges: Vec<(usize, usize)> = Vec::new();
    if let Some(tr) = traj_obj.get("transitions") {
        if !matches!(tr, Value::Null) {
            let arr = tr
                .as_array()
                .ok_or_else(|| syntax("`trajectory.transitions` must be an array"))?;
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
                let ui = *node_idx.get(u).ok_or_else(|| {
                    syntax(format!("`trajectory.transitions[{i}]` ({u} -> {v}) references unknown node"))
                })?;
                let vi = *node_idx.get(v).ok_or_else(|| {
                    syntax(format!("`trajectory.transitions[{i}]` ({u} -> {v}) references unknown node"))
                })?;
                edges.push((ui, vi));
            }
        }
    }

    let viable_nodes = parse_string_list(traj_obj, "viable_nodes")?;
    let mut viable = vec![false; n];
    let mut viable_list = Vec::new();
    for (i, vn) in viable_nodes.iter().enumerate() {
        let vi = *node_idx.get(vn.as_str()).ok_or_else(|| {
            syntax(format!(
                "`trajectory.viable_nodes[{i}]` `{vn}` is not in `trajectory.nodes`"
            ))
        })?;
        if !viable[vi] {
            viable[vi] = true;
            viable_list.push(vi);
        }
    }

    let captured_basin = parse_string_list(traj_obj, "captured_basin")?;
    let explicit_basin = !captured_basin.is_empty();
    let mut basin = vec![false; n];
    for (i, cn) in captured_basin.iter().enumerate() {
        let ci = *node_idx.get(cn.as_str()).ok_or_else(|| {
            syntax(format!(
                "`trajectory.captured_basin[{i}]` `{cn}` is not in `trajectory.nodes`"
            ))
        })?;
        basin[ci] = true;
    }

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    let q_labels: Vec<String> = (0..n).map(|i| format!("Q_{i}")).collect();
    let q_refs: Vec<&str> = q_labels.iter().map(|s| s.as_str()).collect();
    let (qnode_id, qnode_ctors, qnode_rec_id) = kb.add_enum("QNode", &q_refs);
    let q0_term = c(qnode_ctors[q0_idx]);

    let trans_id = kb.alloc_id();
    let trans_rec_id = kb.alloc_id();
    let mut trans_ctors = Vec::with_capacity(edges.len());
    for (k, &(u, v)) in edges.iter().enumerate() {
        let cid = kb.alloc_id();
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

    let viable_id = kb.alloc_id();
    let viable_rec_id = kb.alloc_id();
    let mut viable_ctors = Vec::with_capacity(viable_list.len());
    for (j, &vi) in viable_list.iter().enumerate() {
        let cid = kb.alloc_id();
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

    let reach_id = kb.alloc_id();
    let reach_refl_id = kb.alloc_id();
    let reach_step_id = kb.alloc_id();
    let reach_rec_id = kb.alloc_id();
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: reach_id,
        name: String::from("Reach"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(qnode_id), arrow(c(qnode_id), prop())),
        ctors: vec![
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
        ],
        rec_id: reach_rec_id,
        rec_name: String::from("Reach.rec"),
        level_constraints: Vec::new(),
    }));

    let in_basin_id = if explicit_basin {
        let mut in_basin_args = vec![lam(KRole::Domain, c(qnode_id), prop())];
        for &in_k in &basin {
            in_basin_args.push(c(if in_k { h.unit_prop_id } else { h.empty_id }));
        }
        in_basin_args.push(Term::Var(0));
        kb.add_def(
            "InBasin",
            arrow(c(qnode_id), prop()),
            lam(
                KRole::Domain,
                c(qnode_id),
                apps(c_lvls(qnode_rec_id, vec![Level::one()]), &in_basin_args),
            ),
        )
    } else {
        kb.add_def(
            "InBasin",
            arrow(c(qnode_id), prop()),
            lam(
                KRole::Domain,
                c(qnode_id),
                apps(c(reach_id), &[q0_term.clone(), Term::Var(0)]),
            ),
        )
    };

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
    let open_future_prop = pi(KRole::Domain, c(qnode_id), open_goal_at(Term::Var(0)));

    let init_prop = app(c(in_basin_id), q0_term.clone());
    let closed_prop = apps(c(CONST_CLOSED), &[c(qnode_id), c(trans_id), c(in_basin_id)]);
    let disjoint_prop = pi(
        KRole::Domain,
        c(qnode_id),
        arrow(
            app(c(in_basin_id), Term::Var(0)),
            arrow(app(c(viable_id), Term::Var(1)), c(h.empty_id)),
        ),
    );
    let capture_prop = apps(
        c(h.and_id),
        &[
            init_prop,
            apps(c(h.and_id), &[closed_prop, disjoint_prop]),
        ],
    );

    let thm_ty = match target_branch {
        None => apps(c(h.or_id), &[open_future_prop, capture_prop]),
        Some(TargetBranch::OpenFuture) => {
            let witness_id = kb.add_def("OpenFutureWitness", prop(), open_future_prop);
            c(witness_id)
        }
        Some(TargetBranch::Capture) => {
            let witness_id = kb.add_def("CaptureWitness", prop(), capture_prop);
            c(witness_id)
        }
    };
    encode_goal_bundle(kb, "thm_open_future_or_capture", stratum, thm_ty)
}

/// Independently lower raw `UnfoldingSituation` JSON into a proof-agnostic
/// `"DCERT\x01"` goal bundle (`proof = Term::prop()`) without running proof search.
pub fn build_independent_goal_bundle(
    situation: &Value,
    thm_kind: Op14TheoremKind,
) -> Result<Vec<u8>, Diagnostic> {
    let (bundle, stratum) = extract_goal_bundle_root(situation)?;
    match thm_kind {
        Op14TheoremKind::UnfoldingStep => build_goal_unfolding_step(bundle, stratum),
        Op14TheoremKind::UncoupledInvariance => build_goal_uncoupled_invariance(bundle, stratum),
        Op14TheoremKind::ConditionalNonDisturbance => {
            build_goal_conditional_non_disturbance(bundle, stratum)
        }
        Op14TheoremKind::OpenFutureOrCapture => {
            build_goal_open_future_or_capture(situation, bundle, stratum)
        }
    }
}

struct GoalCheckPlan {
    independent_bytes: Vec<u8>,
    caller_bytes: Option<Vec<u8>>,
    caller_sha256: Option<String>,
    goal_origin: &'static str,
}

fn resolve_goal_bytes(
    bundle: &ParsedBundle,
    raw_val: &Value,
    thm_kind: Op14TheoremKind,
) -> Result<GoalCheckPlan, Diagnostic> {
    let independent_bytes = build_independent_goal_bundle(raw_val, thm_kind)?;
    let caller_bytes = bundle
        .caller_goal_dcerts
        .get(thm_kind.as_str())
        .cloned()
        .or_else(|| bundle.caller_goal_dcert.clone());
    let caller_sha256 = bundle
        .caller_goal_sha256s
        .get(thm_kind.as_str())
        .cloned()
        .or_else(|| bundle.caller_goal_sha256.clone());
    let goal_origin = if caller_bytes.is_some() {
        "caller"
    } else {
        "independent_situation_json"
    };
    Ok(GoalCheckPlan {
        independent_bytes,
        caller_bytes,
        caller_sha256,
        goal_origin,
    })
}

// ---------------------------------------------------------------------------
// Theorem 1: `thm_unfolding_step`
// Proves the `preCheck` gate (`PreHold` & `StepWitness` transport), AND when
// `support_flows` is non-empty, proves genuine `UNat` support-flow arithmetic
// `∀ f : FlowIdx, UNatLe (drawFlow f + floorFlow f) (reserveFlow f + supplyFlow f)`
// (or constructively refutes `FlowBudgetHolds -> Empty` when depleted).
// ---------------------------------------------------------------------------

enum StepOutcome {
    Verified(VerifiedTheorem),
    RejectedPrecondition(VerifiedTheorem),
    RejectedSupportFlow(VerifiedTheorem),
}

fn build_unfolding_step_cert(bundle: &ParsedBundle) -> Result<(&'static str, Vec<u8>), Diagnostic> {
    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();
    let loci_ids: Vec<String> = bundle.loci.iter().map(|l| l.id.clone()).collect();
    let depleted_idx = bundle.support_flows.first_depleted_index();
    let all_flows_ok = depleted_idx.is_none();

    let v = add_step_shared_vocab(
        &mut kb,
        &h,
        &loci_ids,
        bundle.step.preconditions_hold,
        &bundle.support_flows,
    )?;
    let thm_ty = step_theorem_ty(&h, &v, bundle.step.preconditions_hold, all_flows_ok);

    let build_transport_proof = || -> Term {
        let transport_motive = lam(
            KRole::Value,
            c(h.ubool_id),
            lam(
                KRole::Proof,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.btrue_id), Term::Var(0)],
                ),
                apps(c(v.step_witness_id), &[Term::Var(1), c(v.s_pre), c(v.s_post)]),
            ),
        );
        lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.btrue_id), Term::Var(0)],
                ),
                apps(
                    c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                    &[
                        c(h.ubool_id),
                        c(h.btrue_id),
                        transport_motive,
                        c(v.step_witness_mk_id),
                        Term::Var(1),
                        Term::Var(0),
                    ],
                ),
            ),
        )
    };

    let build_precondition_refute = || -> Term {
        let refute_motive = lam(
            KRole::Value,
            c(h.ubool_id),
            lam(
                KRole::Proof,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.btrue_id), Term::Var(0)],
                ),
                app(c(v.step_guard_id), Term::Var(1)),
            ),
        );
        lam(
            KRole::Premise,
            c(v.pre_hold_id),
            apps(
                c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                &[
                    c(h.ubool_id),
                    c(h.btrue_id),
                    refute_motive,
                    c(h.unit_prop_intro_id),
                    c(v.pre_check_id),
                    Term::Var(0),
                ],
            ),
        )
    };

    if let Some(fv) = &v.flows {
        if let Some(bad_idx) = depleted_idx {
            // Proof-only helpers (placed AFTER shared goal vocabulary).
            let (drop_id, is_nonzero_id) = kb.add_unat_refutation_helpers(&h, &fv.unat);
            let bad_flow = &bundle.support_flows.flows[bad_idx];
            let r_sum = bad_flow.reserve_before + bad_flow.supply;
            let r_lit = fv.unat.lit(r_sum);
            let f_bad = c(fv.flow_ctors[bad_idx]);

            let lhs_bad = apps(
                c(fv.unat.add_id),
                &[
                    app(c(fv.draw_flow_id), f_bad.clone()),
                    app(c(fv.floor_flow_id), f_bad.clone()),
                ],
            );
            let rhs_bad = apps(
                c(fv.unat.add_id),
                &[
                    app(c(fv.reserve_flow_id), f_bad.clone()),
                    app(c(fv.supply_flow_id), f_bad.clone()),
                ],
            );
            let pred_bad = lam(
                KRole::Domain,
                c(fv.unat.unat_id),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(fv.unat.unat_id),
                        apps(c(fv.unat.add_id), &[lhs_bad.clone(), Term::Var(0)]),
                        rhs_bad.clone(),
                    ],
                ),
            );
            let ex_ty = apps(c(h.exists_id), &[c(fv.unat.unat_id), pred_bad.clone()]);
            let eq_motive = lam(
                KRole::Value,
                c(fv.unat.unat_id),
                lam(
                    KRole::Proof,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(fv.unat.unat_id),
                            apps(c(fv.unat.add_id), &[lhs_bad.clone(), Term::Var(2)]),
                            Term::Var(0),
                        ],
                    ),
                    app(c(is_nonzero_id), apps(c(drop_id), &[r_lit, Term::Var(1)])),
                ),
            );
            let minor = lam(
                KRole::Domain,
                c(fv.unat.unat_id),
                lam(
                    KRole::Premise,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(fv.unat.unat_id),
                            apps(c(fv.unat.add_id), &[lhs_bad.clone(), Term::Var(0)]),
                            rhs_bad.clone(),
                        ],
                    ),
                    apps(
                        c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                        &[
                            c(fv.unat.unat_id),
                            apps(c(fv.unat.add_id), &[lhs_bad, Term::Var(1)]),
                            eq_motive,
                            c(h.unit_prop_intro_id),
                            rhs_bad,
                            Term::Var(0),
                        ],
                    ),
                ),
            );
            let thm_proof = lam(
                KRole::Premise,
                c(fv.flow_budget_holds_id),
                apps(
                    c(h.exists_rec_id),
                    &[
                        c(fv.unat.unat_id),
                        pred_bad,
                        lam(KRole::Domain, ex_ty, c(h.empty_id)),
                        minor,
                        app(Term::Var(0), f_bad),
                    ],
                ),
            );
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_unfolding_step",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            return Ok(("support_flow_depleted", cert_bytes));
        } else if bundle.step.preconditions_hold {
            let flow_motive = lam(
                KRole::Domain,
                c(fv.flow_id),
                apps(
                    c(fv.unat.le_id),
                    &[
                        apps(
                            c(fv.unat.add_id),
                            &[
                                app(c(fv.draw_flow_id), Term::Var(0)),
                                app(c(fv.floor_flow_id), Term::Var(0)),
                            ],
                        ),
                        apps(
                            c(fv.unat.add_id),
                            &[
                                app(c(fv.reserve_flow_id), Term::Var(0)),
                                app(c(fv.supply_flow_id), Term::Var(0)),
                            ],
                        ),
                    ],
                ),
            );
            let mut rec_args = Vec::with_capacity(bundle.support_flows.flows.len() + 2);
            rec_args.push(flow_motive);
            for (i, f) in bundle.support_flows.flows.iter().enumerate() {
                let fi = c(fv.flow_ctors[i]);
                let lhs_i = apps(
                    c(fv.unat.add_id),
                    &[
                        app(c(fv.draw_flow_id), fi.clone()),
                        app(c(fv.floor_flow_id), fi.clone()),
                    ],
                );
                let rhs_i = apps(
                    c(fv.unat.add_id),
                    &[
                        app(c(fv.reserve_flow_id), fi.clone()),
                        app(c(fv.supply_flow_id), fi),
                    ],
                );
                let pred_i = lam(
                    KRole::Domain,
                    c(fv.unat.unat_id),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(fv.unat.unat_id),
                            apps(c(fv.unat.add_id), &[lhs_i, Term::Var(0)]),
                            rhs_i,
                        ],
                    ),
                );
                let avail = f.reserve_before + f.supply;
                let need = f.draw + f.floor;
                let slack = avail - need;
                let witness = apps(
                    c(h.exists_intro_id),
                    &[
                        c(fv.unat.unat_id),
                        pred_i,
                        fv.unat.lit(slack),
                        apps(
                            c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                            &[c(fv.unat.unat_id), fv.unat.lit(avail)],
                        ),
                    ],
                );
                rec_args.push(witness);
            }
            rec_args.push(Term::Var(0));
            let flow_proof = lam(
                KRole::Domain,
                c(fv.flow_id),
                apps(c_lvls(fv.flow_rec_id, vec![Level::Zero]), &rec_args),
            );

            let transport_ty = step_transport_ty(&h, &v);
            let transport_proof = build_transport_proof();
            let rhs_ty = apps(
                c(h.and_id),
                &[c(fv.flow_budget_holds_id), transport_ty.clone()],
            );
            let rhs_proof = apps(
                c(h.and_intro_id),
                &[
                    c(fv.flow_budget_holds_id),
                    transport_ty,
                    flow_proof,
                    transport_proof,
                ],
            );
            let thm_proof = apps(
                c(h.and_intro_id),
                &[
                    c(v.pre_hold_id),
                    rhs_ty,
                    apps(
                        c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                        &[c(h.ubool_id), c(h.btrue_id)],
                    ),
                    rhs_proof,
                ],
            );
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_unfolding_step",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            return Ok(("admissible", cert_bytes));
        } else {
            let thm_proof = build_precondition_refute();
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_unfolding_step",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            return Ok(("precondition_blocked", cert_bytes));
        }
    }

    if bundle.step.preconditions_hold {
        let rhs_ty = step_transport_ty(&h, &v);
        let rhs_proof = build_transport_proof();
        let thm_proof = apps(
            c(h.and_intro_id),
            &[
                c(v.pre_hold_id),
                rhs_ty,
                apps(
                    c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.btrue_id)],
                ),
                rhs_proof,
            ],
        );
        let (_, cert_bytes) =
            kb.encode_proof_cert("thm_unfolding_step", bundle.stratum, thm_ty, thm_proof)?;
        Ok(("admissible", cert_bytes))
    } else {
        let thm_proof = build_precondition_refute();
        let (_, cert_bytes) =
            kb.encode_proof_cert("thm_unfolding_step", bundle.stratum, thm_ty, thm_proof)?;
        Ok(("precondition_blocked", cert_bytes))
    }
}

fn prove_unfolding_step(bundle: &ParsedBundle, raw_val: &Value) -> Result<StepOutcome, VerifyErr> {
    let (branch, cert_bytes) = build_unfolding_step_cert(bundle)?;
    let goal_plan = resolve_goal_bytes(bundle, raw_val, Op14TheoremKind::UnfoldingStep)?;
    let vt = verify_cert_against_goal_bytes(
        "thm_unfolding_step",
        branch,
        "Becoming.Kernel.Modal",
        bundle.stratum,
        cert_bytes,
        &goal_plan,
        bundle.emit_goal_dcert,
        bundle.export_lean,
    )?;
    if bundle.support_flows.first_depleted_index().is_some()
        && bundle.step.expected_step_admissible
    {
        Ok(StepOutcome::RejectedSupportFlow(vt))
    } else if !bundle.step.preconditions_hold && bundle.step.expected_step_admissible {
        Ok(StepOutcome::RejectedPrecondition(vt))
    } else {
        Ok(StepOutcome::Verified(vt))
    }
}

fn verify_cert_against_goal_bytes(
    name: &str,
    branch: &str,
    becoming_anchor: &str,
    stratum: Stratum,
    cert_bytes: Vec<u8>,
    goal_plan: &GoalCheckPlan,
    emit_goal_dcert: bool,
    export_lean: bool,
) -> Result<VerifiedTheorem, VerifyErr> {
    // Always verify against the independently lowered goal (`GOAL_ROOT_ID = 10_000`)
    // so caller-supplied goals can never weaken vocabulary or statement checks.
    let mut indep_budget = KernelBudget::default();
    let (verified, env) = verify_dcert_against_goal_bundle(
        &cert_bytes,
        &goal_plan.independent_bytes,
        &mut indep_budget,
    )
    .map_err(|e| {
        VerifyErr::KernelRejected(Diagnostic::err(
            e.code(),
            format!("kernel verification failed for `{name}` (independent goal): {e:?}"),
        ))
    })?;

    let indep_sha256 = hex_bytes(&Sha256::digest(&goal_plan.independent_bytes));

    let mut caller_goal_sha256: Option<String> = None;
    let mut caller_goal_verified: Option<bool> = None;

    if let Some(ref caller_bytes) = goal_plan.caller_bytes {
        let mut caller_budget = KernelBudget::default();
        verify_dcert_against_goal_bundle(&cert_bytes, caller_bytes, &mut caller_budget).map_err(
            |e| {
                VerifyErr::KernelRejected(Diagnostic::err(
                    e.code(),
                    format!("kernel verification failed for `{name}` (caller goal): {e:?}"),
                ))
            },
        )?;
        caller_goal_sha256 = Some(hex_bytes(&Sha256::digest(caller_bytes)));
        caller_goal_verified = Some(true);
    }

    if let Some(ref expected_sha) = goal_plan.caller_sha256 {
        let matches_indep = expected_sha == &indep_sha256;
        let matches_caller = caller_goal_sha256
            .as_ref()
            .is_some_and(|csha| expected_sha == csha);
        if goal_plan.caller_bytes.is_none() {
            if !matches_indep {
                return Err(VerifyErr::KernelRejected(Diagnostic::err(
                    "E-CERT-ROOT-MISMATCH",
                    format!(
                        "caller goal_sha256 `{expected_sha}` mismatches independent goal `{indep_sha256}` for `{name}`"
                    ),
                )));
            }
            caller_goal_sha256 = Some(expected_sha.clone());
            caller_goal_verified = Some(true);
        } else if !matches_indep && !matches_caller {
            let csha = caller_goal_sha256.as_deref().unwrap_or("");
            return Err(VerifyErr::KernelRejected(Diagnostic::err(
                "E-CERT-ROOT-MISMATCH",
                format!(
                    "caller goal_sha256 `{expected_sha}` mismatches caller goal `{csha}` and independent goal `{indep_sha256}` for `{name}`"
                ),
            )));
        }
    }

    let effective_export = stratum == Stratum::S1 && export_lean;
    let lean4 = if effective_export {
        Some(export_env_to_lean4(&env, verified.root_id).map_err(|e| format!("{e:?}")))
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
        root_id: verified.root_id,
        dcert_len: cert_bytes.len(),
        sha256: hex_bytes(&verified.sha256),
        independent_goal_sha256: indep_sha256.clone(),
        goal_sha256: indep_sha256,
        caller_goal_sha256,
        caller_goal_verified,
        goal_origin: goal_plan.goal_origin,
        goal_dcert: if emit_goal_dcert {
            Some(goal_plan.independent_bytes.clone())
        } else {
            None
        },
        steps_used: verified.steps_used,
        becoming_anchor: effective_anchor,
        lean4,
    })
}

// ---------------------------------------------------------------------------
// Theorem 2: `thm_uncoupled_invariance`
// ---------------------------------------------------------------------------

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
    if bundle.steps.is_empty() {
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
    } else {
        for l in &bundle.loci {
            add(&l.id);
        }
        for c in &bundle.couplings {
            add(&c.observer);
            add(&c.observed);
        }
        for ps in &bundle.steps {
            for m in &ps.mutated_loci {
                add(m);
            }
            add(&ps.observed_locus);
            for c in &ps.couplings {
                add(&c.observer);
                add(&c.observed);
            }
            for cl in &ps.coupled_loci {
                add(cl);
            }
            for (u, v) in &ps.causal_edges {
                add(u);
                add(v);
            }
        }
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

enum InvarianceOutcome {
    Verified(VerifiedTheorem),
    RejectedCoupled(String),
}

enum InvarianceBuild {
    Cert(Vec<u8>),
    RejectedCoupled(String),
}

fn build_uncoupled_invariance_cert(bundle: &ParsedBundle) -> Result<InvarianceBuild, Diagnostic> {
    let (locus_names, locus_idx) = build_locus_universe(bundle)?;
    let n = locus_names.len();
    let obs_idx = locus_idx[&bundle.step.observed_locus];

    let mut mut_set = vec![false; n];
    for m in &bundle.step.mutated_loci {
        if let Some(&idx) = locus_idx.get(m) {
            mut_set[idx] = true;
        }
    }

    let mut direct_edges: Vec<(usize, usize)> = Vec::new();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, v) in &bundle.step.causal_edges {
        if let (Some(&ui), Some(&vi)) = (locus_idx.get(u), locus_idx.get(v)) {
            direct_edges.push((ui, vi));
            adj[ui].push(vi);
        }
    }
    for c in &bundle.couplings {
        if c.has_disturbance {
            if let (Some(&oi), Some(&di)) = (locus_idx.get(&c.observer), locus_idx.get(&c.observed)) {
                direct_edges.push((oi, di));
                direct_edges.push((di, oi));
                adj[oi].push(di);
                adj[di].push(oi);
            }
        }
    }
    let mut seed_indices = Vec::new();
    let mut coupled_set = vec![false; n];
    let mut queue = VecDeque::new();
    for cl in &bundle.step.coupled_loci {
        if let Some(&idx) = locus_idx.get(cl) {
            seed_indices.push(idx);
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
        return Ok(InvarianceBuild::RejectedCoupled(format!(
            "observed_locus `{}` is in mutated_loci; cannot certify uncoupled invariance",
            bundle.step.observed_locus
        )));
    }
    if coupled_set[obs_idx] {
        return Ok(InvarianceBuild::RejectedCoupled(format!(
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

    let (obs_val_id, obs_val_ctors, _) = kb.add_enum("ObsVal", &["val_pre", "val_mut"]);
    let val_pre = obs_val_ctors[0];
    let val_mut = obs_val_ctors[1];

    // Spec 1: `overlaps : ULocus -> UBool`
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

    // Spec 2: `DirectCoupled`, `SeedCoupled`, `HasCausalPath`
    let direct_coupled_id = kb.alloc_id();
    let direct_coupled_rec_id = kb.alloc_id();
    let mut direct_ctors = Vec::with_capacity(direct_edges.len());
    for (k, &(u, v)) in direct_edges.iter().enumerate() {
        let cid = kb.alloc_id();
        direct_ctors.push(CtorInput {
            id: cid,
            name: format!("DirectCoupled.e_{k}"),
            ty: apps(c(direct_coupled_id), &[c(ulocus_ctors[u]), c(ulocus_ctors[v])]),
        });
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: direct_coupled_id,
        name: String::from("DirectCoupled"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(ulocus_id), arrow(c(ulocus_id), prop())),
        ctors: direct_ctors,
        rec_id: direct_coupled_rec_id,
        rec_name: String::from("DirectCoupled.rec"),
        level_constraints: Vec::new(),
    }));

    let seed_coupled_id = kb.alloc_id();
    let seed_coupled_rec_id = kb.alloc_id();
    let mut seed_ctors = Vec::with_capacity(seed_indices.len());
    for (k, &idx) in seed_indices.iter().enumerate() {
        let cid = kb.alloc_id();
        seed_ctors.push(CtorInput {
            id: cid,
            name: format!("SeedCoupled.s_{k}"),
            ty: app(c(seed_coupled_id), c(ulocus_ctors[idx])),
        });
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: seed_coupled_id,
        name: String::from("SeedCoupled"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(ulocus_id), prop()),
        ctors: seed_ctors,
        rec_id: seed_coupled_rec_id,
        rec_name: String::from("SeedCoupled.rec"),
        level_constraints: Vec::new(),
    }));

    let has_path_id = kb.alloc_id();
    let has_path_seed_id = kb.alloc_id();
    let has_path_mut_id = kb.alloc_id();
    let has_path_trans_id = kb.alloc_id();
    let has_path_rec_id = kb.alloc_id();
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: has_path_id,
        name: String::from("HasCausalPath"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(ulocus_id), prop()),
        ctors: vec![
            CtorInput {
                id: has_path_seed_id,
                name: String::from("HasCausalPath.seed"),
                ty: pi(
                    KRole::Domain,
                    c(ulocus_id),
                    pi(
                        KRole::Premise,
                        app(c(seed_coupled_id), Term::Var(0)),
                        app(c(has_path_id), Term::Var(1)),
                    ),
                ),
            },
            CtorInput {
                id: has_path_mut_id,
                name: String::from("HasCausalPath.stepMut"),
                ty: pi(
                    KRole::Domain,
                    c(ulocus_id),
                    pi(
                        KRole::Domain,
                        c(ulocus_id),
                        pi(
                            KRole::Premise,
                            apps(
                                c_lvls(CONST_EQ, vec![Level::one()]),
                                &[
                                    c(h.ubool_id),
                                    app(c(overlaps_id), Term::Var(1)),
                                    c(h.btrue_id),
                                ],
                            ),
                            pi(
                                KRole::Premise,
                                apps(c(direct_coupled_id), &[Term::Var(2), Term::Var(1)]),
                                app(c(has_path_id), Term::Var(2)),
                            ),
                        ),
                    ),
                ),
            },
            CtorInput {
                id: has_path_trans_id,
                name: String::from("HasCausalPath.stepTrans"),
                ty: pi(
                    KRole::Domain,
                    c(ulocus_id),
                    pi(
                        KRole::Domain,
                        c(ulocus_id),
                        pi(
                            KRole::Premise,
                            app(c(has_path_id), Term::Var(1)),
                            pi(
                                KRole::Premise,
                                apps(c(direct_coupled_id), &[Term::Var(2), Term::Var(1)]),
                                app(c(has_path_id), Term::Var(2)),
                            ),
                        ),
                    ),
                ),
            },
        ],
        rec_id: has_path_rec_id,
        rec_name: String::from("HasCausalPath.rec"),
        level_constraints: Vec::new(),
    }));

    // Spec 3: `applyByFlag`, `stateAt`, `projObserved`
    let apply_by_flag_id = kb.add_def(
        "applyByFlag",
        arrow(c(h.ubool_id), arrow(c(h.ubool_id), arrow(c(obs_val_id), c(obs_val_id)))),
        lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
                KRole::Domain,
                c(h.ubool_id),
                lam(
                    KRole::Domain,
                    c(obs_val_id),
                    apps(
                        c_lvls(h.ubool_rec_id, vec![Level::one()]),
                        &[
                            lam(KRole::Domain, c(h.ubool_id), c(obs_val_id)),
                            c(val_mut),
                            apps(
                                c_lvls(h.ubool_rec_id, vec![Level::one()]),
                                &[
                                    lam(KRole::Domain, c(h.ubool_id), c(obs_val_id)),
                                    c(val_mut),
                                    Term::Var(0),
                                    Term::Var(1),
                                ],
                            ),
                            Term::Var(2),
                        ],
                    ),
                ),
            ),
        ),
    );

    let locus_to_obs = arrow(c(ulocus_id), c(obs_val_id));
    let s0_fn = lam(KRole::Domain, c(ulocus_id), c(val_pre));
    let s1_fn = lam(
        KRole::Domain,
        c(ulocus_id),
        apps(
            c(apply_by_flag_id),
            &[app(c(overlaps_id), Term::Var(0)), c(h.bfalse_id), c(val_pre)],
        ),
    );
    let state_at_id = kb.add_def(
        "stateAt",
        arrow(c(state_id), locus_to_obs.clone()),
        lam(
            KRole::Domain,
            c(state_id),
            lam(
                KRole::Domain,
                c(ulocus_id),
                app(
                    apps(
                        c_lvls(state_rec_id, vec![Level::one()]),
                        &[
                            lam(KRole::Domain, c(state_id), locus_to_obs),
                            s0_fn,
                            s1_fn,
                            Term::Var(1),
                        ],
                    ),
                    Term::Var(0),
                ),
            ),
        ),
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

    // Proof-only helpers (outside goal vocabulary!)
    let mut in_coupled_args = vec![lam(KRole::Domain, c(ulocus_id), prop())];
    for &is_coupled in &coupled_set {
        in_coupled_args.push(c(if is_coupled { h.unit_prop_id } else { h.empty_id }));
    }
    in_coupled_args.push(Term::Var(0));
    let in_coupled_id = kb.add_def(
        "InCoupledSet",
        arrow(c(ulocus_id), prop()),
        lam(
            KRole::Domain,
            c(ulocus_id),
            apps(c_lvls(ulocus_rec_id, vec![Level::one()]), &in_coupled_args),
        ),
    );

    let seed_in_ty = pi(
        KRole::Domain,
        c(ulocus_id),
        arrow(
            app(c(seed_coupled_id), Term::Var(0)),
            app(c(in_coupled_id), Term::Var(1)),
        ),
    );
    let seed_motive = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Premise,
            app(c(seed_coupled_id), Term::Var(0)),
            app(c(in_coupled_id), Term::Var(1)),
        ),
    );
    let mut seed_rec_args = vec![seed_motive];
    for _ in &seed_indices {
        seed_rec_args.push(c(h.unit_prop_intro_id));
    }
    seed_rec_args.extend([Term::Var(1), Term::Var(0)]);
    let seed_in_id = kb.add_def(
        "seedInCoupled",
        seed_in_ty,
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                app(c(seed_coupled_id), Term::Var(0)),
                apps(
                    c_lvls(seed_coupled_rec_id, prop_rec_levels(seed_indices.len())),
                    &seed_rec_args,
                ),
            ),
        ),
    );

    let direct_pres_ty = pi(
        KRole::Domain,
        c(ulocus_id),
        pi(
            KRole::Domain,
            c(ulocus_id),
            arrow_shifted(
                apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                arrow_shifted(
                    app(c(in_coupled_id), Term::Var(1)),
                    app(c(in_coupled_id), Term::Var(0)),
                ),
            ),
        ),
    );
    let direct_motive = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                arrow_shifted(
                    app(c(in_coupled_id), Term::Var(2)),
                    app(c(in_coupled_id), Term::Var(1)),
                ),
            ),
        ),
    );
    let mut direct_rec_args = vec![direct_motive];
    for &(u, v) in &direct_edges {
        let dom_u = app(c(in_coupled_id), c(ulocus_ctors[u]));
        let minor = if coupled_set[u] {
            lam(KRole::Premise, dom_u, c(h.unit_prop_intro_id))
        } else {
            let empty_motive = lam(
                KRole::Domain,
                c(h.empty_id),
                app(c(in_coupled_id), c(ulocus_ctors[v])),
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
        direct_rec_args.push(minor);
    }
    direct_rec_args.extend([Term::Var(2), Term::Var(1), Term::Var(0)]);
    let direct_pres_id = kb.add_def(
        "directPreservesCoupled",
        direct_pres_ty,
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Domain,
                c(ulocus_id),
                lam(
                    KRole::Premise,
                    apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                    apps(
                        c_lvls(direct_coupled_rec_id, prop_rec_levels(direct_edges.len())),
                        &direct_rec_args,
                    ),
                ),
            ),
        ),
    );

    let mut_direct_ty = pi(
        KRole::Domain,
        c(ulocus_id),
        pi(
            KRole::Domain,
            c(ulocus_id),
            arrow_shifted(
                apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                arrow_shifted(
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(h.ubool_id),
                            app(c(overlaps_id), Term::Var(1)),
                            c(h.btrue_id),
                        ],
                    ),
                    app(c(in_coupled_id), Term::Var(0)),
                ),
            ),
        ),
    );
    let mut_direct_motive = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                arrow_shifted(
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(h.ubool_id),
                            app(c(overlaps_id), Term::Var(2)),
                            c(h.btrue_id),
                        ],
                    ),
                    app(c(in_coupled_id), Term::Var(1)),
                ),
            ),
        ),
    );
    let mut mut_direct_rec_args = vec![mut_direct_motive];
    for &(u, v) in &direct_edges {
        let hyp_u = apps(
            c_lvls(CONST_EQ, vec![Level::one()]),
            &[
                c(h.ubool_id),
                app(c(overlaps_id), c(ulocus_ctors[u])),
                c(h.btrue_id),
            ],
        );
        let minor = if mut_set[u] {
            lam(KRole::Premise, hyp_u, c(h.unit_prop_intro_id))
        } else {
            let empty_proof = kb.refute_two_ctor_eq(
                &h,
                h.ubool_id,
                h.bfalse_id,
                h.btrue_id,
                h.ubool_rec_id,
                false,
                Term::Var(0),
            );
            let empty_motive = lam(
                KRole::Domain,
                c(h.empty_id),
                app(c(in_coupled_id), c(ulocus_ctors[v])),
            );
            lam(
                KRole::Premise,
                hyp_u,
                apps(
                    c_lvls(h.empty_rec_id, vec![Level::Zero]),
                    &[empty_motive, empty_proof],
                ),
            )
        };
        mut_direct_rec_args.push(minor);
    }
    mut_direct_rec_args.extend([Term::Var(2), Term::Var(1), Term::Var(0)]);
    let mut_direct_id = kb.add_def(
        "mutDirectInCoupled",
        mut_direct_ty,
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Domain,
                c(ulocus_id),
                lam(
                    KRole::Premise,
                    apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                    apps(
                        c_lvls(direct_coupled_rec_id, prop_rec_levels(direct_edges.len())),
                        &mut_direct_rec_args,
                    ),
                ),
            ),
        ),
    );

    let has_path_motive = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Premise,
            app(c(has_path_id), Term::Var(0)),
            app(c(in_coupled_id), Term::Var(1)),
        ),
    );
    let minor_seed = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Premise,
            app(c(seed_coupled_id), Term::Var(0)),
            apps(c(seed_in_id), &[Term::Var(1), Term::Var(0)]),
        ),
    );
    let minor_step_mut = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(h.ubool_id),
                        app(c(overlaps_id), Term::Var(1)),
                        c(h.btrue_id),
                    ],
                ),
                lam(
                    KRole::Premise,
                    apps(c(direct_coupled_id), &[Term::Var(2), Term::Var(1)]),
                    apps(
                        c(mut_direct_id),
                        &[Term::Var(3), Term::Var(2), Term::Var(0), Term::Var(1)],
                    ),
                ),
            ),
        ),
    );
    let minor_step_trans = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                app(c(has_path_id), Term::Var(1)),
                lam(
                    KRole::Premise,
                    apps(c(direct_coupled_id), &[Term::Var(2), Term::Var(1)]),
                    lam(
                        KRole::Premise,
                        app(c(in_coupled_id), Term::Var(3)),
                        apps(
                            c(direct_pres_id),
                            &[Term::Var(4), Term::Var(3), Term::Var(1), Term::Var(0)],
                        ),
                    ),
                ),
            ),
        ),
    );
    let has_path_implies_id = kb.add_def(
        "hasPathImpliesInCoupled",
        pi(
            KRole::Domain,
            c(ulocus_id),
            arrow(
                app(c(has_path_id), Term::Var(0)),
                app(c(in_coupled_id), Term::Var(1)),
            ),
        ),
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                app(c(has_path_id), Term::Var(0)),
                apps(
                    c(has_path_rec_id),
                    &[
                        has_path_motive,
                        minor_seed,
                        minor_step_mut,
                        minor_step_trans,
                        Term::Var(1),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
    );

    // Theorem statement & non-vacuous proof:
    let hyp_disj = apps(
        c_lvls(CONST_EQ, vec![Level::one()]),
        &[c(h.ubool_id), app(c(overlaps_id), obs_locus.clone()), c(h.bfalse_id)],
    );
    let hyp_uncoupled = arrow(app(c(has_path_id), obs_locus.clone()), c(h.empty_id));
    let pre_obs = app(c(proj_observed_id), c(s0_id));
    let transport_ty = pi(
        KRole::Domain,
        c(h.ubool_id),
        pi(
            KRole::Domain,
            c(h.ubool_id),
            pi(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(1)],
                ),
                pi(
                    KRole::Premise,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[c(h.ubool_id), c(h.bfalse_id), Term::Var(1)],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(obs_val_id),
                            apps(c(apply_by_flag_id), &[Term::Var(3), Term::Var(2), pre_obs.clone()]),
                            pre_obs.clone(),
                        ],
                    ),
                ),
            ),
        ),
    );

    let step1_motive = lam(
        KRole::Value,
        c(h.ubool_id),
        lam(
            KRole::Proof,
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
            ),
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[
                    c(obs_val_id),
                    apps(c(apply_by_flag_id), &[Term::Var(1), c(h.bfalse_id), pre_obs.clone()]),
                    pre_obs.clone(),
                ],
            ),
        ),
    );
    let step1_proof = apps(
        c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
        &[
            c(h.ubool_id),
            c(h.bfalse_id),
            step1_motive,
            apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(obs_val_id), pre_obs.clone()],
            ),
            Term::Var(3),
            Term::Var(1),
        ],
    );
    let step2_motive = lam(
        KRole::Value,
        c(h.ubool_id),
        lam(
            KRole::Proof,
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
            ),
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[
                    c(obs_val_id),
                    apps(c(apply_by_flag_id), &[Term::Var(5), Term::Var(1), pre_obs.clone()]),
                    pre_obs,
                ],
            ),
        ),
    );
    let transport_proof = lam(
        KRole::Domain,
        c(h.ubool_id),
        lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(1)],
                ),
                lam(
                    KRole::Premise,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[c(h.ubool_id), c(h.bfalse_id), Term::Var(1)],
                    ),
                    apps(
                        c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                        &[
                            c(h.ubool_id),
                            c(h.bfalse_id),
                            step2_motive,
                            step1_proof,
                            Term::Var(2),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
    );

    let uncoupled_proof = lam(
        KRole::Premise,
        app(c(has_path_id), obs_locus.clone()),
        apps(c(has_path_implies_id), &[obs_locus, Term::Var(0)]),
    );
    let right_ty = apps(c(h.and_id), &[hyp_uncoupled.clone(), transport_ty.clone()]);
    let right_proof = apps(
        c(h.and_intro_id),
        &[hyp_uncoupled, transport_ty, uncoupled_proof, transport_proof],
    );
    let thm_ty = apps(c(h.and_id), &[hyp_disj.clone(), right_ty.clone()]);
    let thm_proof = apps(
        c(h.and_intro_id),
        &[
            hyp_disj,
            right_ty,
            apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(h.ubool_id), c(h.bfalse_id)],
            ),
            right_proof,
        ],
    );

    let (_, cert_bytes) =
        kb.encode_proof_cert("thm_uncoupled_invariance", bundle.stratum, thm_ty, thm_proof)?;
    Ok(InvarianceBuild::Cert(cert_bytes))
}

fn prove_uncoupled_invariance(
    bundle: &ParsedBundle,
    raw_val: &Value,
) -> Result<InvarianceOutcome, VerifyErr> {
    match build_uncoupled_invariance_cert(bundle)? {
        InvarianceBuild::RejectedCoupled(msg) => Ok(InvarianceOutcome::RejectedCoupled(msg)),
        InvarianceBuild::Cert(cert_bytes) => {
            let goal_plan =
                resolve_goal_bytes(bundle, raw_val, Op14TheoremKind::UncoupledInvariance)?;
            let vt = verify_cert_against_goal_bytes(
                "thm_uncoupled_invariance",
                "uncoupled_invariant",
                "OperationalSpace",
                bundle.stratum,
                cert_bytes,
                &goal_plan,
                bundle.emit_goal_dcert,
                bundle.export_lean,
            )?;
            Ok(InvarianceOutcome::Verified(vt))
        }
    }
}

// ---------------------------------------------------------------------------
// Theorem 3: `thm_conditional_non_disturbance`
// ---------------------------------------------------------------------------

enum DisturbanceOutcome {
    Verified(VerifiedTheorem),
    RejectedBackaction(VerifiedTheorem),
}

fn build_fiber_table_cert(
    bundle: &ParsedBundle,
    locus_count: usize,
    tgt_idx: usize,
    ft: &FiberTableSpec,
    outcome: FiberTableOutcome,
) -> Result<(&'static str, Vec<u8>), Diagnostic> {
    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();
    let v = add_fiber_table_vocab(&mut kb, &h, locus_count, tgt_idx, ft);
    let thm_ty = fiber_table_theorem_ty(&h, &v, outcome);

    let k = ft.states.len();
    let m = ft.obs_vals.len();

    match outcome {
        FiberTableOutcome::Clean => {
            // Proof-only left-inverse `invFiber : ObsVal -> State` + `leftInv : ∀ s, invFiber (fiberMap s) = s`
            // gives an O(k) constructive proof of `FiberNonCollision`!
            let mut inv_table = vec![0usize; m];
            for (s_i, &o_i) in ft.fiber_map.iter().enumerate() {
                inv_table[o_i] = s_i;
            }
            let mut inv_args = vec![lam(KRole::Domain, c(v.obs_id), c(v.state_id))];
            for &s_i in &inv_table {
                inv_args.push(c(v.state_ctors[s_i]));
            }
            inv_args.push(Term::Var(0));
            let inv_fiber_id = kb.add_def(
                "invFiber",
                arrow(c(v.obs_id), c(v.state_id)),
                lam(
                    KRole::Domain,
                    c(v.obs_id),
                    apps(c_lvls(v.obs_rec_id, vec![Level::one()]), &inv_args),
                ),
            );

            let left_inv_motive = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(v.state_id),
                        app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(0))),
                        Term::Var(0),
                    ],
                ),
            );
            let mut left_inv_args = vec![left_inv_motive];
            for &sc in &v.state_ctors {
                left_inv_args.push(apps(
                    c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                    &[c(v.state_id), c(sc)],
                ));
            }
            left_inv_args.push(Term::Var(0));
            let left_inv_id = kb.add_def(
                "leftInv",
                pi(
                    KRole::Domain,
                    c(v.state_id),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(0))),
                            Term::Var(0),
                        ],
                    ),
                ),
                lam(
                    KRole::Domain,
                    c(v.state_id),
                    apps(c_lvls(v.state_rec_id, vec![Level::Zero]), &left_inv_args),
                ),
            );

            // Inside `lam s1, lam s2, lam h`: h=Var(0), s2=Var(1), s1=Var(2)
            let p1_motive = lam(
                KRole::Value,
                c(v.obs_id),
                lam(
                    KRole::Proof,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.obs_id),
                            app(c(v.fiber_map_id), Term::Var(3)),
                            Term::Var(0),
                        ],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(4))),
                            app(c(inv_fiber_id), Term::Var(1)),
                        ],
                    ),
                ),
            );
            let p1 = apps(
                c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                &[
                    c(v.obs_id),
                    app(c(v.fiber_map_id), Term::Var(2)),
                    p1_motive,
                    apps(
                        c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(2))),
                        ],
                    ),
                    app(c(v.fiber_map_id), Term::Var(1)),
                    Term::Var(0),
                ],
            );
            let p2_motive = lam(
                KRole::Value,
                c(v.state_id),
                lam(
                    KRole::Proof,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(3))),
                            Term::Var(0),
                        ],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            Term::Var(1),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(3))),
                        ],
                    ),
                ),
            );
            let p2 = apps(
                c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                &[
                    c(v.state_id),
                    app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(2))),
                    p2_motive,
                    p1,
                    Term::Var(2),
                    app(c(left_inv_id), Term::Var(2)),
                ],
            );
            let p3_motive = lam(
                KRole::Value,
                c(v.state_id),
                lam(
                    KRole::Proof,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(2))),
                            Term::Var(0),
                        ],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[c(v.state_id), Term::Var(4), Term::Var(1)],
                    ),
                ),
            );
            let p3 = apps(
                c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                &[
                    c(v.state_id),
                    app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(1))),
                    p3_motive,
                    p2,
                    Term::Var(1),
                    app(c(left_inv_id), Term::Var(1)),
                ],
            );
            let non_collision_proof = lam(
                KRole::Domain,
                c(v.state_id),
                lam(
                    KRole::Domain,
                    c(v.state_id),
                    lam(
                        KRole::Premise,
                        apps(
                            c_lvls(CONST_EQ, vec![Level::one()]),
                            &[
                                c(v.obs_id),
                                app(c(v.fiber_map_id), Term::Var(1)),
                                app(c(v.fiber_map_id), Term::Var(0)),
                            ],
                        ),
                        p3,
                    ),
                ),
            );

            let ps_motive = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(v.state_id), app(c(v.post_step_id), Term::Var(0)), Term::Var(0)],
                ),
            );
            let mut ps_rec_args = vec![ps_motive];
            for &sc in &v.state_ctors {
                ps_rec_args.push(apps(
                    c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                    &[c(v.state_id), c(sc)],
                ));
            }
            ps_rec_args.push(Term::Var(0));
            let step_non_disturb_proof = lam(
                KRole::Domain,
                c(v.state_id),
                apps(c_lvls(v.state_rec_id, vec![Level::Zero]), &ps_rec_args),
            );

            let thm_proof = apps(
                c(h.and_intro_id),
                &[
                    c(v.non_collision_id),
                    c(v.step_non_disturb_id),
                    non_collision_proof,
                    step_non_disturb_proof,
                ],
            );
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_conditional_non_disturbance",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            Ok(("zero_disturbance", cert_bytes))
        }
        FiberTableOutcome::DynamicFiberSplit { s1, s2 } => {
            let s1_t = c(v.state_ctors[s1]);
            let s2_t = c(v.state_ctors[s2]);
            let o_shared = v.obs_ctors[ft.fiber_map[s1]];
            let post_o1_idx = ft.fiber_map[ft.post_step[s1]];
            let post_o2_idx = ft.fiber_map[ft.post_step[s2]];

            let obs_eq_ty = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[
                    c(v.obs_id),
                    app(c(v.fiber_map_id), s1_t.clone()),
                    app(c(v.fiber_map_id), s2_t.clone()),
                ],
            );
            let obs_eq_pf = apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(v.obs_id), c(o_shared)],
            );

            let s_eq = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(v.state_id), s1_t.clone(), s2_t.clone()],
            );
            let state_neq_ty = arrow(s_eq.clone(), c(h.empty_id));
            let state_neq_pf = lam(
                KRole::Premise,
                s_eq,
                kb.refute_enum_eq(
                    &h,
                    v.state_id,
                    k,
                    s1,
                    v.state_ctors[s1],
                    v.state_ctors[s2],
                    v.state_rec_id,
                    Term::Var(0),
                ),
            );

            let post_eq = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[
                    c(v.obs_id),
                    app(c(v.fiber_map_id), app(c(v.post_step_id), s1_t.clone())),
                    app(c(v.fiber_map_id), app(c(v.post_step_id), s2_t.clone())),
                ],
            );
            let post_neq_ty = arrow(post_eq.clone(), c(h.empty_id));
            let post_neq_pf = lam(
                KRole::Premise,
                post_eq,
                kb.refute_enum_eq(
                    &h,
                    v.obs_id,
                    m,
                    post_o1_idx,
                    v.obs_ctors[post_o1_idx],
                    v.obs_ctors[post_o2_idx],
                    v.obs_rec_id,
                    Term::Var(0),
                ),
            );

            let right_ty = apps(c(h.and_id), &[state_neq_ty.clone(), post_neq_ty.clone()]);
            let right_pf = apps(
                c(h.and_intro_id),
                &[state_neq_ty, post_neq_ty, state_neq_pf, post_neq_pf],
            );
            let body_pf = apps(
                c(h.and_intro_id),
                &[obs_eq_ty, right_ty, obs_eq_pf, right_pf],
            );

            let inner_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.and_id),
                    &[
                        apps(
                            c_lvls(CONST_EQ, vec![Level::one()]),
                            &[
                                c(v.obs_id),
                                app(c(v.fiber_map_id), s1_t.clone()),
                                app(c(v.fiber_map_id), Term::Var(0)),
                            ],
                        ),
                        apps(
                            c(h.and_id),
                            &[
                                arrow(
                                    apps(
                                        c_lvls(CONST_EQ, vec![Level::one()]),
                                        &[c(v.state_id), s1_t.clone(), Term::Var(0)],
                                    ),
                                    c(h.empty_id),
                                ),
                                arrow(
                                    apps(
                                        c_lvls(CONST_EQ, vec![Level::one()]),
                                        &[
                                            c(v.obs_id),
                                            app(c(v.fiber_map_id), app(c(v.post_step_id), s1_t.clone())),
                                            app(c(v.fiber_map_id), app(c(v.post_step_id), Term::Var(0))),
                                        ],
                                    ),
                                    c(h.empty_id),
                                ),
                            ],
                        ),
                    ],
                ),
            );
            let inner_ex = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), inner_pred, s2_t, body_pf],
            );

            let outer_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.exists_id),
                    &[
                        c(v.state_id),
                        lam(
                            KRole::Domain,
                            c(v.state_id),
                            apps(
                                c(h.and_id),
                                &[
                                    apps(
                                        c_lvls(CONST_EQ, vec![Level::one()]),
                                        &[
                                            c(v.obs_id),
                                            app(c(v.fiber_map_id), Term::Var(1)),
                                            app(c(v.fiber_map_id), Term::Var(0)),
                                        ],
                                    ),
                                    apps(
                                        c(h.and_id),
                                        &[
                                            arrow(
                                                apps(
                                                    c_lvls(CONST_EQ, vec![Level::one()]),
                                                    &[c(v.state_id), Term::Var(1), Term::Var(0)],
                                                ),
                                                c(h.empty_id),
                                            ),
                                            arrow(
                                                apps(
                                                    c_lvls(CONST_EQ, vec![Level::one()]),
                                                    &[
                                                        c(v.obs_id),
                                                        app(
                                                            c(v.fiber_map_id),
                                                            app(c(v.post_step_id), Term::Var(1)),
                                                        ),
                                                        app(
                                                            c(v.fiber_map_id),
                                                            app(c(v.post_step_id), Term::Var(0)),
                                                        ),
                                                    ],
                                                ),
                                                c(h.empty_id),
                                            ),
                                        ],
                                    ),
                                ],
                            ),
                        ),
                    ],
                ),
            );
            let thm_proof = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), outer_pred, s1_t, inner_ex],
            );
            let branch = if bundle.claim_non_disturbance {
                "backaction_refuted"
            } else {
                "fiber_split_witness"
            };
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_conditional_non_disturbance",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            Ok((branch, cert_bytes))
        }
        FiberTableOutcome::StaticCollision { s1, s2 } => {
            let s1_t = c(v.state_ctors[s1]);
            let s2_t = c(v.state_ctors[s2]);
            let o_shared = v.obs_ctors[ft.fiber_map[s1]];

            let obs_eq_ty = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[
                    c(v.obs_id),
                    app(c(v.fiber_map_id), s1_t.clone()),
                    app(c(v.fiber_map_id), s2_t.clone()),
                ],
            );
            let obs_eq_pf = apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(v.obs_id), c(o_shared)],
            );

            let s_eq = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(v.state_id), s1_t.clone(), s2_t.clone()],
            );
            let state_neq_ty = arrow(s_eq.clone(), c(h.empty_id));
            let state_neq_pf = lam(
                KRole::Premise,
                s_eq,
                kb.refute_enum_eq(
                    &h,
                    v.state_id,
                    k,
                    s1,
                    v.state_ctors[s1],
                    v.state_ctors[s2],
                    v.state_rec_id,
                    Term::Var(0),
                ),
            );
            let body_pf = apps(
                c(h.and_intro_id),
                &[obs_eq_ty, state_neq_ty, obs_eq_pf, state_neq_pf],
            );
            let inner_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.and_id),
                    &[
                        apps(
                            c_lvls(CONST_EQ, vec![Level::one()]),
                            &[
                                c(v.obs_id),
                                app(c(v.fiber_map_id), s1_t.clone()),
                                app(c(v.fiber_map_id), Term::Var(0)),
                            ],
                        ),
                        arrow(
                            apps(
                                c_lvls(CONST_EQ, vec![Level::one()]),
                                &[c(v.state_id), s1_t.clone(), Term::Var(0)],
                            ),
                            c(h.empty_id),
                        ),
                    ],
                ),
            );
            let inner_ex = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), inner_pred, s2_t, body_pf],
            );
            let outer_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.exists_id),
                    &[
                        c(v.state_id),
                        lam(
                            KRole::Domain,
                            c(v.state_id),
                            apps(
                                c(h.and_id),
                                &[
                                    apps(
                                        c_lvls(CONST_EQ, vec![Level::one()]),
                                        &[
                                            c(v.obs_id),
                                            app(c(v.fiber_map_id), Term::Var(1)),
                                            app(c(v.fiber_map_id), Term::Var(0)),
                                        ],
                                    ),
                                    arrow(
                                        apps(
                                            c_lvls(CONST_EQ, vec![Level::one()]),
                                            &[c(v.state_id), Term::Var(1), Term::Var(0)],
                                        ),
                                        c(h.empty_id),
                                    ),
                                ],
                            ),
                        ),
                    ],
                ),
            );
            let thm_proof = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), outer_pred, s1_t, inner_ex],
            );
            let branch = if bundle.claim_non_disturbance {
                "backaction_refuted"
            } else {
                "fiber_split_witness"
            };
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_conditional_non_disturbance",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            Ok((branch, cert_bytes))
        }
        FiberTableOutcome::StepDisturbed { s1, s2 } => {
            let s1_t = c(v.state_ctors[s1]);
            let s2_t = c(v.state_ctors[s2]);

            let step_eq_ty = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(v.state_id), app(c(v.post_step_id), s1_t.clone()), s2_t.clone()],
            );
            let step_eq_pf = apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(v.state_id), s2_t.clone()],
            );

            let s_eq = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(v.state_id), s1_t.clone(), s2_t.clone()],
            );
            let state_neq_ty = arrow(s_eq.clone(), c(h.empty_id));
            let state_neq_pf = lam(
                KRole::Premise,
                s_eq,
                kb.refute_enum_eq(
                    &h,
                    v.state_id,
                    k,
                    s1,
                    v.state_ctors[s1],
                    v.state_ctors[s2],
                    v.state_rec_id,
                    Term::Var(0),
                ),
            );
            let body_pf = apps(
                c(h.and_intro_id),
                &[step_eq_ty, state_neq_ty, step_eq_pf, state_neq_pf],
            );
            let inner_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.and_id),
                    &[
                        apps(
                            c_lvls(CONST_EQ, vec![Level::one()]),
                            &[c(v.state_id), app(c(v.post_step_id), s1_t.clone()), Term::Var(0)],
                        ),
                        arrow(
                            apps(
                                c_lvls(CONST_EQ, vec![Level::one()]),
                                &[c(v.state_id), s1_t.clone(), Term::Var(0)],
                            ),
                            c(h.empty_id),
                        ),
                    ],
                ),
            );
            let inner_ex = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), inner_pred, s2_t, body_pf],
            );
            let outer_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.exists_id),
                    &[
                        c(v.state_id),
                        lam(
                            KRole::Domain,
                            c(v.state_id),
                            apps(
                                c(h.and_id),
                                &[
                                    apps(
                                        c_lvls(CONST_EQ, vec![Level::one()]),
                                        &[
                                            c(v.state_id),
                                            app(c(v.post_step_id), Term::Var(1)),
                                            Term::Var(0),
                                        ],
                                    ),
                                    arrow(
                                        apps(
                                            c_lvls(CONST_EQ, vec![Level::one()]),
                                            &[c(v.state_id), Term::Var(1), Term::Var(0)],
                                        ),
                                        c(h.empty_id),
                                    ),
                                ],
                            ),
                        ),
                    ],
                ),
            );
            let thm_proof = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), outer_pred, s1_t, inner_ex],
            );
            let branch = if bundle.claim_non_disturbance {
                "backaction_refuted"
            } else {
                "performative_backaction"
            };
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_conditional_non_disturbance",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            Ok((branch, cert_bytes))
        }
    }
}

fn build_conditional_non_disturbance_cert(
    bundle: &ParsedBundle,
) -> Result<(&'static str, Vec<u8>), Diagnostic> {
    let (locus_names, locus_idx) = build_locus_universe(bundle)?;
    let n = locus_names.len();

    let has_any_disturbance = bundle.couplings.iter().any(|c| c.has_disturbance);
    if let Some((ft, outcome, tgt_idx)) = select_fiber_table(
        &bundle.couplings,
        |c| c.fiber_table.as_ref(),
        |c| locus_idx.get(&c.observed).copied().unwrap_or(0),
        |c| c.has_disturbance,
    ) {
        if outcome != FiberTableOutcome::Clean || !has_any_disturbance {
            return build_fiber_table_cert(bundle, n, tgt_idx, ft, outcome);
        }
    }

    let disturbed_coupling = bundle.couplings.iter().find(|c| c.has_disturbance);
    let has_disturbance = disturbed_coupling.is_some();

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
    let (ulocus_id, ulocus_ctors, ulocus_rec_id) = kb.add_enum("ULocus", &ctor_refs);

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
            &[c(h.ubool_id), c(h.bfalse_id), c(has_dist_id)],
        ),
    );
    let observe_step_id = kb.add_def(
        "observeStep",
        arrow(c(state_id), c(state_id)),
        lam(KRole::Domain, c(state_id), c(s_obs_id)),
    );

    let dist_branch = apps(
        c_lvls(h.ubool_rec_id, vec![Level::one()]),
        &[
            lam(KRole::Domain, c(h.ubool_id), c(val_id)),
            c(val_perturbed),
            c(val_clean),
            Term::Var(2),
        ],
    );
    let mut obs_locus_args = vec![lam(KRole::Domain, c(ulocus_id), c(val_id))];
    for i in 0..n {
        if i == tgt_idx {
            obs_locus_args.push(dist_branch.clone());
        } else {
            obs_locus_args.push(c(val_clean));
        }
    }
    obs_locus_args.push(Term::Var(1));
    let obs_locus_case = apps(c_lvls(ulocus_rec_id, vec![Level::one()]), &obs_locus_args);

    let intrinsic_at_id = kb.add_def(
        "intrinsicAt",
        arrow(c(h.ubool_id), arrow(c(ulocus_id), arrow(c(state_id), c(val_id)))),
        lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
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
                            obs_locus_case,
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
    );
    let intrinsic_id = kb.add_def(
        "intrinsic",
        arrow(c(ulocus_id), arrow(c(state_id), c(val_id))),
        app(c(intrinsic_at_id), c(has_dist_id)),
    );

    let tgt = c(ulocus_ctors[tgt_idx]);

    if !has_disturbance {
        let transport_ty = pi(
            KRole::Domain,
            c(h.ubool_id),
            pi(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
                ),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(val_id),
                        apps(
                            c(intrinsic_at_id),
                            &[Term::Var(1), tgt.clone(), app(c(observe_step_id), c(s0_id))],
                        ),
                        apps(c(intrinsic_at_id), &[Term::Var(1), tgt.clone(), c(s0_id)]),
                    ],
                ),
            ),
        );
        let thm_ty = apps(c(h.and_id), &[c(zero_dist_id), transport_ty.clone()]);
        let transport_motive = lam(
            KRole::Value,
            c(h.ubool_id),
            lam(
                KRole::Proof,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
                ),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(val_id),
                        apps(
                            c(intrinsic_at_id),
                            &[Term::Var(1), tgt.clone(), app(c(observe_step_id), c(s0_id))],
                        ),
                        apps(c(intrinsic_at_id), &[Term::Var(1), tgt, c(s0_id)]),
                    ],
                ),
            ),
        );
        let transport_proof = lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
                ),
                apps(
                    c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                    &[
                        c(h.ubool_id),
                        c(h.bfalse_id),
                        transport_motive,
                        apps(
                            c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                            &[c(val_id), c(val_clean)],
                        ),
                        Term::Var(1),
                        Term::Var(0),
                    ],
                ),
            ),
        );
        let thm_proof = apps(
            c(h.and_intro_id),
            &[
                c(zero_dist_id),
                transport_ty,
                apps(
                    c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id)],
                ),
                transport_proof,
            ],
        );
        let (_, cert_bytes) = kb.encode_proof_cert(
            "thm_conditional_non_disturbance",
            bundle.stratum,
            thm_ty,
            thm_proof,
        )?;
        Ok(("zero_disturbance", cert_bytes))
    } else {
        let post_val = apps(
            c(intrinsic_id),
            &[tgt.clone(), app(c(observe_step_id), c(s0_id))],
        );
        let pre_val = apps(c(intrinsic_id), &[tgt, c(s0_id)]);
        let eq_prop = apps(
            c_lvls(CONST_EQ, vec![Level::one()]),
            &[c(val_id), post_val, pre_val],
        );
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
        let (_, cert_bytes) = kb.encode_proof_cert(
            "thm_conditional_non_disturbance",
            bundle.stratum,
            thm_ty,
            thm_proof,
        )?;
        Ok((branch, cert_bytes))
    }
}

fn prove_conditional_non_disturbance(
    bundle: &ParsedBundle,
    raw_val: &Value,
) -> Result<DisturbanceOutcome, VerifyErr> {
    let fiber_violated = bundle.couplings.iter().any(|c| {
        c.fiber_table
            .as_ref()
            .is_some_and(|ft| ft.classify() != FiberTableOutcome::Clean)
    });
    let has_disturbance = fiber_violated || bundle.couplings.iter().any(|c| c.has_disturbance);
    let (branch, cert_bytes) = build_conditional_non_disturbance_cert(bundle)?;
    let goal_plan =
        resolve_goal_bytes(bundle, raw_val, Op14TheoremKind::ConditionalNonDisturbance)?;
    let vt = verify_cert_against_goal_bytes(
        "thm_conditional_non_disturbance",
        branch,
        "OperationalSpace",
        bundle.stratum,
        cert_bytes,
        &goal_plan,
        bundle.emit_goal_dcert,
        bundle.export_lean,
    )?;
    if has_disturbance && bundle.claim_non_disturbance {
        Ok(DisturbanceOutcome::RejectedBackaction(vt))
    } else {
        Ok(DisturbanceOutcome::Verified(vt))
    }
}

// ---------------------------------------------------------------------------
// Theorem 4: `thm_open_future_or_capture` (`QNode.rec` finite graph disjunction)
// Rule 1 calibration: the kernel goal type is `Or OpenFuture Capture` over
// the finite `QNode`/`Trans`/`Viable` graph; `open_future_branch` in the JSON
// response records which disjunct (`Or.inl` vs `Or.inr`) was constructed.
// ---------------------------------------------------------------------------

enum TrajectoryOutcome {
    Verified(VerifiedTheorem),
    Rejected(String),
}

enum TrajectoryBuild {
    Cert { branch: &'static str, becoming_anchor: &'static str, cert_bytes: Vec<u8> },
    Rejected(String),
}

fn build_open_future_or_capture_cert(bundle: &ParsedBundle) -> Result<TrajectoryBuild, Diagnostic> {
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
    let mut next_hop: Vec<Option<(usize, usize)>> = vec![None; n];
    let mut target_viable: Vec<Option<usize>> = vec![None; n];
    let mut rq = VecDeque::new();
    for &vi in &viable_list {
        can_reach_viable[vi] = true;
        target_viable[vi] = Some(vi);
        rq.push_back(vi);
    }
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
        return Ok(TrajectoryBuild::Rejected(String::from(
            "explicit `captured_basin` violates InBasin(q0), closure under Trans, or disjointness from Viable",
        )));
    }
    match bundle.target_branch {
        Some(TargetBranch::OpenFuture) => {
            if !open_future_holds || explicit_basin {
                return Ok(TrajectoryBuild::Rejected(String::from(
                    "target_branch is `open_future` but trajectory does not satisfy AG EF open_future",
                )));
            }
        }
        Some(TargetBranch::Capture) => {
            if !capture_holds {
                return Ok(TrajectoryBuild::Rejected(String::from(
                    "target_branch is `capture` but trajectory does not satisfy post-fixed capture",
                )));
            }
        }
        None => {
            if !open_future_holds && !capture_holds {
                return Ok(TrajectoryBuild::Rejected(String::from(
                    "trajectory satisfies neither AG EF open_future (a dead-end trap is reachable) nor q0 post-fixed capture",
                )));
            }
        }
    }

    // Shared specification declarations (matching `build_goal_open_future_or_capture` ConstIds).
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

    // `Reach : QNode -> QNode -> Prop`
    let reach_id = kb.alloc_id();
    let reach_refl_id = kb.alloc_id();
    let reach_step_id = kb.alloc_id();
    let reach_rec_id = kb.alloc_id();
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: reach_id,
        name: String::from("Reach"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(qnode_id), arrow(c(qnode_id), prop())),
        ctors: vec![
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
        ],
        rec_id: reach_rec_id,
        rec_name: String::from("Reach.rec"),
        level_constraints: Vec::new(),
    }));

    // `InBasin : QNode -> Prop` (from `captured_basin` when explicit, else `fun q => Reach q0 q`).
    let in_basin_id = if explicit_basin {
        let mut in_basin_args = vec![lam(KRole::Domain, c(qnode_id), prop())];
        for &in_k in &basin {
            in_basin_args.push(c(if in_k { h.unit_prop_id } else { h.empty_id }));
        }
        in_basin_args.push(Term::Var(0));
        kb.add_def(
            "InBasin",
            arrow(c(qnode_id), prop()),
            lam(
                KRole::Domain,
                c(qnode_id),
                apps(c_lvls(qnode_rec_id, vec![Level::one()]), &in_basin_args),
            ),
        )
    } else {
        kb.add_def(
            "InBasin",
            arrow(c(qnode_id), prop()),
            lam(
                KRole::Domain,
                c(qnode_id),
                apps(c(reach_id), &[q0_term.clone(), Term::Var(0)]),
            ),
        )
    };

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
    let open_future_prop = pi(KRole::Domain, c(qnode_id), open_goal_at(Term::Var(0)));

    let init_prop = app(c(in_basin_id), q0_term.clone());
    let closed_prop = apps(c(CONST_CLOSED), &[c(qnode_id), c(trans_id), c(in_basin_id)]);
    let disjoint_prop = pi(
        KRole::Domain,
        c(qnode_id),
        arrow(
            app(c(in_basin_id), Term::Var(0)),
            arrow(app(c(viable_id), Term::Var(1)), c(h.empty_id)),
        ),
    );
    let capture_prop = apps(
        c(h.and_id),
        &[
            init_prop.clone(),
            apps(c(h.and_id), &[closed_prop.clone(), disjoint_prop.clone()]),
        ],
    );
    let thm_ty = match bundle.target_branch {
        None => apps(
            c(h.or_id),
            &[open_future_prop.clone(), capture_prop.clone()],
        ),
        Some(TargetBranch::OpenFuture) => {
            let witness_id = kb.add_def("OpenFutureWitness", prop(), open_future_prop.clone());
            c(witness_id)
        }
        Some(TargetBranch::Capture) => {
            let witness_id = kb.add_def("CaptureWitness", prop(), capture_prop.clone());
            c(witness_id)
        }
    };

    // Proof-only helper defs (`IsReachable`, `transPreservesReach`, `reachPreservesReach`)
    let add_reach_helpers = |kb: &mut KernelBuilder| -> u32 {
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
        kb.add_def("reachPreservesReach", reach_pres_ty, reach_pres_proof)
    };

    if open_future_holds && !explicit_basin {
        let reach_pres_id = add_reach_helpers(&mut kb);
        let q_motive = lam(KRole::Domain, c(qnode_id), open_goal_at(Term::Var(0)));
        let mut q_rec_args = vec![q_motive];
        for i in 0..n {
            let qi = c(qnode_ctors[i]);
            let hyp_reach = apps(c(reach_id), &[q0_term.clone(), qi.clone()]);
            if can_reach_viable[i] {
                let w_idx = target_viable[i].expect("target viable node");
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

        let open_proof = lam(
            KRole::Domain,
            c(qnode_id),
            apps(c_lvls(qnode_rec_id, vec![Level::Zero]), &q_rec_args),
        );
        let thm_proof = match bundle.target_branch {
            Some(TargetBranch::OpenFuture) => open_proof,
            _ => apps(
                c(h.or_inl_id),
                &[open_future_prop, capture_prop, open_proof],
            ),
        };
        let (_, cert_bytes) = kb.encode_proof_cert(
            "thm_open_future_or_capture",
            bundle.stratum,
            thm_ty,
            thm_proof,
        )?;
        Ok(TrajectoryBuild::Cert {
            branch: "open_future",
            becoming_anchor: "ConstructiveSynthesis",
            cert_bytes,
        })
    } else if explicit_basin {
        let init_proof = c(h.unit_prop_intro_id);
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
            let dom_v = app(c(in_basin_id), c(qnode_ctors[vi]));
            viable_rec_args.push(lam(KRole::Premise, dom_v, Term::Var(0)));
        }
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
        let capture_proof = apps(
            c(h.and_intro_id),
            &[init_prop, right_conj, init_proof, right_proof],
        );
        let thm_proof = match bundle.target_branch {
            Some(TargetBranch::Capture) => capture_proof,
            _ => apps(
                c(h.or_inr_id),
                &[open_future_prop, capture_prop, capture_proof],
            ),
        };
        let (_, cert_bytes) = kb.encode_proof_cert(
            "thm_open_future_or_capture",
            bundle.stratum,
            thm_ty,
            thm_proof,
        )?;
        Ok(TrajectoryBuild::Cert {
            branch: "post_fixed_capture",
            becoming_anchor: "Becoming.Kernel.Modal",
            cert_bytes,
        })
    } else {
        // Implicit capture (`InBasin := fun q => Reach q0 q`).
        let reach_pres_id = add_reach_helpers(&mut kb);
        let append_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(reach_id), &[Term::Var(1), Term::Var(0)]),
                    pi(
                        KRole::Domain,
                        c(qnode_id),
                        arrow(
                            apps(c(trans_id), &[Term::Var(2), Term::Var(0)]),
                            apps(c(reach_id), &[Term::Var(4), Term::Var(1)]),
                        ),
                    ),
                ),
            ),
        );
        let append_minor_refl = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(trans_id), &[Term::Var(1), Term::Var(0)]),
                    apps(
                        c(reach_step_id),
                        &[
                            Term::Var(2),
                            Term::Var(1),
                            Term::Var(1),
                            Term::Var(0),
                            app(c(reach_refl_id), Term::Var(1)),
                        ],
                    ),
                ),
            ),
        );
        let append_minor_step = lam(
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
                                pi(
                                    KRole::Domain,
                                    c(qnode_id),
                                    arrow(
                                        apps(c(trans_id), &[Term::Var(3), Term::Var(0)]),
                                        apps(c(reach_id), &[Term::Var(5), Term::Var(1)]),
                                    ),
                                ),
                                lam(
                                    KRole::Domain,
                                    c(qnode_id),
                                    lam(
                                        KRole::Premise,
                                        apps(c(trans_id), &[Term::Var(4), Term::Var(0)]),
                                        apps(
                                            c(reach_step_id),
                                            &[
                                                Term::Var(7),
                                                Term::Var(6),
                                                Term::Var(1),
                                                Term::Var(4),
                                                apps(Term::Var(2), &[Term::Var(1), Term::Var(0)]),
                                            ],
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let reach_append_ty = pi(
            KRole::Domain,
            c(qnode_id),
            pi(
                KRole::Domain,
                c(qnode_id),
                pi(
                    KRole::Domain,
                    c(qnode_id),
                    arrow(
                        apps(c(reach_id), &[Term::Var(2), Term::Var(1)]),
                        arrow(
                            apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                            apps(c(reach_id), &[Term::Var(4), Term::Var(2)]),
                        ),
                    ),
                ),
            ),
        );
        let reach_append_proof = lam(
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
                        apps(c(reach_id), &[Term::Var(2), Term::Var(1)]),
                        lam(
                            KRole::Premise,
                            apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                            apps(
                                apps(
                                    c(reach_rec_id),
                                    &[
                                        append_motive,
                                        append_minor_refl,
                                        append_minor_step,
                                        Term::Var(4),
                                        Term::Var(3),
                                        Term::Var(1),
                                    ],
                                ),
                                &[Term::Var(2), Term::Var(0)],
                            ),
                        ),
                    ),
                ),
            ),
        );
        let reach_append_id = kb.add_def("reachAppend", reach_append_ty, reach_append_proof);

        let init_proof = app(c(reach_refl_id), q0_term.clone());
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
                        apps(
                            c(reach_append_id),
                            &[q0_term.clone(), Term::Var(3), Term::Var(2), Term::Var(1), Term::Var(0)],
                        ),
                    ),
                ),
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
            let dom_v = app(c(in_basin_id), c(qnode_ctors[vi]));
            viable_rec_args.push(lam(
                KRole::Premise,
                dom_v,
                apps(
                    c(reach_pres_id),
                    &[
                        q0_term.clone(),
                        c(qnode_ctors[vi]),
                        Term::Var(0),
                        c(h.unit_prop_intro_id),
                    ],
                ),
            ));
        }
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
        let capture_proof = apps(
            c(h.and_intro_id),
            &[init_prop, right_conj, init_proof, right_proof],
        );
        let thm_proof = match bundle.target_branch {
            Some(TargetBranch::Capture) => capture_proof,
            _ => apps(
                c(h.or_inr_id),
                &[open_future_prop, capture_prop, capture_proof],
            ),
        };
        let (_, cert_bytes) = kb.encode_proof_cert(
            "thm_open_future_or_capture",
            bundle.stratum,
            thm_ty,
            thm_proof,
        )?;
        Ok(TrajectoryBuild::Cert {
            branch: "post_fixed_capture",
            becoming_anchor: "Becoming.Kernel.Modal",
            cert_bytes,
        })
    }
}

fn prove_open_future_or_capture(
    bundle: &ParsedBundle,
    raw_val: &Value,
) -> Result<TrajectoryOutcome, VerifyErr> {
    match build_open_future_or_capture_cert(bundle)? {
        TrajectoryBuild::Rejected(msg) => Ok(TrajectoryOutcome::Rejected(msg)),
        TrajectoryBuild::Cert {
            branch,
            becoming_anchor,
            cert_bytes,
        } => {
            let goal_plan =
                resolve_goal_bytes(bundle, raw_val, Op14TheoremKind::OpenFutureOrCapture)?;
            let vt = verify_cert_against_goal_bytes(
                "thm_open_future_or_capture",
                branch,
                becoming_anchor,
                bundle.stratum,
                cert_bytes,
                &goal_plan,
                bundle.emit_goal_dcert,
                bundle.export_lean,
            )?;
            Ok(TrajectoryOutcome::Verified(vt))
        }
    }
}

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
