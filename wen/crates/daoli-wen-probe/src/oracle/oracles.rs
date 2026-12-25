//! Built-in untrusted oracles (`FiniteExhaustiveOracle`, `JsonCandidateOracle`)
//! and tiny zero-dep, zero-float `no_std` JSON parser.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::counterexample::{
    search_with_stats, CounterexampleFamily, NonCommutingGeneratorsWitness,
    PrefixSplitMonitorFailureWitness, SearchBounds, WitnessPayload,
};
use crate::grammar_runtime::{ExactRat, GradableVerdict};

use super::query::{CounterexampleOracle, OracleCandidate, OracleOutcome, OracleQuery};

// ============================================================================
// 5. Built-in untrusted oracles
// ============================================================================

/// Built-in untrusted finite-carrier exhaustive oracle delegating directly to
/// [`crate::counterexample::search_with_stats`].
#[derive(Clone, Debug, Default)]
pub struct FiniteExhaustiveOracle;

impl FiniteExhaustiveOracle {
    pub const fn new() -> Self {
        Self
    }
}

impl CounterexampleOracle for FiniteExhaustiveOracle {
    fn oracle_name(&self) -> &'static str {
        "finite-exhaustive"
    }

    fn search(&mut self, query: &OracleQuery) -> OracleOutcome {
        match query {
            OracleQuery::NonCommutingActionSplit { max_n } => {
                let outcome = search_with_stats(
                    CounterexampleFamily::NonCommutingGeneratorsBreakConservation,
                    SearchBounds::new(*max_n),
                );
                match outcome.found {
                    Some(ce) => match ce.witness {
                        WitnessPayload::NonCommutingGeneratorsBreakConservation(w) => {
                            OracleOutcome::Candidate(OracleCandidate::NonCommutingActionSplit(w))
                        }
                        _ => OracleOutcome::Exhausted {
                            searched_note: "unexpected witness payload".into(),
                        },
                    },
                    None => OracleOutcome::Exhausted {
                        searched_note: format!(
                            "no non-commuting witness in n=1..={max_n} (checked={})",
                            outcome.candidates_checked
                        ),
                    },
                }
            }
            OracleQuery::PrefixSplitTrace {
                max_trace_len,
                max_alpha,
            } => {
                let outcome = search_with_stats(
                    CounterexampleFamily::PrefixSplitMonitorFailure,
                    SearchBounds::with_aux(*max_trace_len, *max_alpha),
                );
                match outcome.found {
                    Some(ce) => match ce.witness {
                        WitnessPayload::PrefixSplitMonitorFailure(w) => {
                            OracleOutcome::Candidate(OracleCandidate::PrefixSplitTrace(w))
                        }
                        _ => OracleOutcome::Exhausted {
                            searched_note: "unexpected witness payload".into(),
                        },
                    },
                    None => OracleOutcome::Exhausted {
                        searched_note: format!(
                            "no prefix-split witness in len=1..={max_trace_len}, alpha=1..={max_alpha} (checked={})",
                            outcome.candidates_checked
                        ),
                    },
                }
            }
            _ => OracleOutcome::Exhausted {
                searched_note: format!(
                    "finite exhaustive oracle does not search `{}`",
                    query.as_slug()
                ),
            },
        }
    }
}

/// Built-in untrusted oracle that parses external/AI-proposed JSON witnesses
/// without external crates or floating-point numbers.
#[derive(Clone, Debug)]
pub struct JsonCandidateOracle {
    raw_json: String,
}

impl JsonCandidateOracle {
    pub fn new(raw_json: impl Into<String>) -> Self {
        Self {
            raw_json: raw_json.into(),
        }
    }

    /// Parse the JSON payload into an untrusted [`OracleCandidate`].
    pub fn parse_candidate(&self, query: &OracleQuery) -> Result<OracleCandidate, String> {
        let val = parse_json(&self.raw_json)?;
        let obj = match &val {
            JsonVal::Obj(m) => m,
            _ => return Err("candidate JSON must be an object".into()),
        };

        if let Some(kind) = obj_str(obj, "kind") {
            let expected = query.as_slug();
            if kind != expected {
                return Err(format!("JSON kind `{kind}` does not match query `{expected}`"));
            }
        }

        match query {
            OracleQuery::MonotoneScaleContradiction { .. } => {
                let step_index = obj_usize(obj, "step_index").unwrap_or(0);
                let x = obj_rat(obj, "x")?;
                let x_verdict = obj_verdict(obj, "x_verdict")?;
                let y = obj_rat(obj, "y")?;
                let y_verdict = obj_verdict(obj, "y_verdict")?;
                Ok(OracleCandidate::MonotoneScaleContradiction {
                    step_index,
                    x,
                    x_verdict,
                    y,
                    y_verdict,
                })
            }
            OracleQuery::ThresholdDriftInvalidation { .. } => {
                let state = obj_rat(obj, "state")?;
                let from_step = obj_usize(obj, "from_step")?;
                let to_step = obj_usize(obj, "to_step")?;
                let from_verdict = obj_verdict(obj, "from_verdict")?;
                let to_verdict = obj_verdict(obj, "to_verdict")?;
                Ok(OracleCandidate::ThresholdDriftInvalidation {
                    state,
                    from_step,
                    to_step,
                    from_verdict,
                    to_verdict,
                })
            }
            OracleQuery::LinearMarginExhaustion { .. } => {
                let initial_reserve = obj_rat(obj, "initial_reserve")?;
                let cost_per_step = obj_rat(obj, "cost_per_step")?;
                let steps = obj_u64(obj, "steps")?;
                let claimed_final_reserve = if obj.contains_key("final_reserve") {
                    Some(obj_rat(obj, "final_reserve")?)
                } else {
                    None
                };
                Ok(OracleCandidate::LinearMarginExhaustion {
                    initial_reserve,
                    cost_per_step,
                    steps,
                    claimed_final_reserve,
                })
            }
            OracleQuery::NonCommutingActionSplit { .. } => {
                let carrier_size = obj_usize(obj, "carrier_size")?;
                let gen_f = obj_usize_vec(obj, "gen_f")?;
                let gen_g = obj_usize_vec(obj, "gen_g")?;
                let obs = obj_bool_vec(obj, "obs")?;
                let obs_a = obj_usize(obj, "obs_a")?;
                let obs_b = obj_usize(obj, "obs_b")?;
                let non_comm_x = obj_usize(obj, "non_comm_x")?;
                let break_x = obj_usize(obj, "break_x")?;
                let obs_non_comm_x = obj_usize(obj, "obs_non_comm_x")?;
                Ok(OracleCandidate::NonCommutingActionSplit(
                    NonCommutingGeneratorsWitness {
                        carrier_size,
                        gen_f,
                        gen_g,
                        obs,
                        obs_a,
                        obs_b,
                        non_comm_x,
                        break_x,
                        obs_non_comm_x,
                    },
                ))
            }
            OracleQuery::PrefixSplitTrace { .. } => {
                let trace_len = obj_usize(obj, "trace_len")?;
                let alphabet_size = obj_usize(obj, "alphabet_size")?;
                let prefix_len = obj_usize(obj, "prefix_len")?;
                let t1 = obj_usize_vec(obj, "t1")?;
                let t2 = obj_usize_vec(obj, "t2")?;
                let safe_table = obj_bool_vec(obj, "safe_table")?;
                let t1_idx = obj_usize(obj, "t1_idx")?;
                let t2_idx = obj_usize(obj, "t2_idx")?;
                Ok(OracleCandidate::PrefixSplitTrace(
                    PrefixSplitMonitorFailureWitness {
                        trace_len,
                        alphabet_size,
                        prefix_len,
                        t1,
                        t2,
                        safe_table,
                        t1_idx,
                        t2_idx,
                    },
                ))
            }
        }
    }
}

impl CounterexampleOracle for JsonCandidateOracle {
    fn oracle_name(&self) -> &'static str {
        "json-candidate"
    }

    fn search(&mut self, query: &OracleQuery) -> OracleOutcome {
        match self.parse_candidate(query) {
            Ok(c) => OracleOutcome::Candidate(c),
            Err(reason) => OracleOutcome::Candidate(OracleCandidate::InvalidPayload { reason }),
        }
    }
}

// ============================================================================
// 6. Tiny zero-dep, zero-float JSON parser & writer (`no_std`)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(String),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

const MAX_JSON_BYTES: usize = 131_072;
const MAX_JSON_DEPTH: usize = 32;

struct JsonReader<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> JsonReader<'a> {
    fn skip_ws(&mut self) {
        while self
            .src
            .as_bytes()
            .get(self.pos)
            .is_some_and(|b| matches!(b, b' ' | b'\n' | b'\r' | b'\t'))
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.as_bytes().get(self.pos).copied()
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        match self.peek() {
            Some(b) if b == expected => {
                self.pos += 1;
                Ok(())
            }
            _ => Err(format!("expected '{}' at byte {}", expected as char, self.pos)),
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while self.pos < self.src.len() {
            let ch = self.src[self.pos..].chars().next().unwrap();
            self.pos += ch.len_utf8();
            match ch {
                '"' => return Ok(out),
                '\\' => {
                    let esc = *self
                        .src
                        .as_bytes()
                        .get(self.pos)
                        .ok_or_else(|| String::from("unterminated escape"))?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{08}'),
                        b'f' => out.push('\u{0c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let bytes = self
                                .src
                                .as_bytes()
                                .get(self.pos..self.pos + 4)
                                .ok_or_else(|| String::from("truncated \\u escape"))?;
                            let mut cp = 0u32;
                            for &b in bytes {
                                let d = (b as char)
                                    .to_digit(16)
                                    .ok_or_else(|| String::from("invalid \\u hex digit"))?;
                                cp = cp * 16 + d;
                            }
                            self.pos += 4;
                            let c = char::from_u32(cp)
                                .ok_or_else(|| String::from("invalid unicode scalar"))?;
                            out.push(c);
                        }
                        _ => return Err(String::from("unsupported JSON escape")),
                    }
                }
                c if (c as u32) < 0x20 => return Err(String::from("control char in JSON string")),
                c => out.push(c),
            }
        }
        Err(String::from("unterminated JSON string"))
    }

    fn parse_val(&mut self, depth: usize) -> Result<JsonVal, String> {
        if depth > MAX_JSON_DEPTH {
            return Err(String::from("JSON nesting depth exceeded"));
        }
        self.skip_ws();
        let Some(b) = self.peek() else {
            return Err(String::from("unexpected EOF in JSON"));
        };
        match b {
            b'"' => self.parse_string().map(JsonVal::Str),
            b'{' => {
                self.pos += 1;
                let mut map = BTreeMap::new();
                self.skip_ws();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(map));
                }
                loop {
                    self.skip_ws();
                    let k = self.parse_string()?;
                    self.skip_ws();
                    self.expect_byte(b':')?;
                    let v = self.parse_val(depth + 1)?;
                    if map.insert(k.clone(), v).is_some() {
                        return Err(format!("duplicate JSON key `{k}`"));
                    }
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(JsonVal::Obj(map));
                        }
                        _ => return Err(String::from("expected ',' or '}' in JSON object")),
                    }
                }
            }
            b'[' => {
                self.pos += 1;
                let mut arr = Vec::new();
                self.skip_ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(arr));
                }
                loop {
                    arr.push(self.parse_val(depth + 1)?);
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(JsonVal::Arr(arr));
                        }
                        _ => return Err(String::from("expected ',' or ']' in JSON array")),
                    }
                }
            }
            _ if self.src[self.pos..].starts_with("true") => {
                self.pos += 4;
                Ok(JsonVal::Bool(true))
            }
            _ if self.src[self.pos..].starts_with("false") => {
                self.pos += 5;
                Ok(JsonVal::Bool(false))
            }
            _ if self.src[self.pos..].starts_with("null") => {
                self.pos += 4;
                Ok(JsonVal::Null)
            }
            b'-' | b'0'..=b'9' => {
                let start = self.pos;
                if b == b'-' {
                    self.pos += 1;
                }
                let digits_start = self.pos;
                while self
                    .src
                    .as_bytes()
                    .get(self.pos)
                    .is_some_and(u8::is_ascii_digit)
                {
                    self.pos += 1;
                }
                if self.pos == digits_start {
                    return Err(String::from("invalid JSON integer"));
                }
                if self
                    .src
                    .as_bytes()
                    .get(self.pos)
                    .is_some_and(|c| matches!(c, b'.' | b'e' | b'E'))
                {
                    return Err(String::from(
                        "non-integer decimal or exponent forbidden; use exact integer or \"n/d\" string",
                    ));
                }
                Ok(JsonVal::Int(self.src[start..self.pos].to_string()))
            }
            _ => Err(format!("unexpected byte '{}' at {}", b as char, self.pos)),
        }
    }
}

fn parse_json(src: &str) -> Result<JsonVal, String> {
    if src.len() > MAX_JSON_BYTES {
        return Err(String::from("JSON candidate exceeds byte limit"));
    }
    let mut r = JsonReader { src, pos: 0 };
    let v = r.parse_val(0)?;
    r.skip_ws();
    if r.pos != src.len() {
        return Err(format!("trailing bytes after JSON value at byte {}", r.pos));
    }
    Ok(v)
}

fn obj_str<'a>(obj: &'a BTreeMap<String, JsonVal>, key: &str) -> Option<&'a str> {
    match obj.get(key) {
        Some(JsonVal::Str(s)) => Some(s.as_str()),
        _ => None,
    }
}

fn obj_u64(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<u64, String> {
    match obj.get(key) {
        Some(JsonVal::Int(s)) => s
            .parse::<u64>()
            .map_err(|_| format!("field `{key}` is not a valid u64 integer")),
        _ => Err(format!("missing or non-integer field `{key}`")),
    }
}

fn obj_usize(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<usize, String> {
    match obj.get(key) {
        Some(JsonVal::Int(s)) => s
            .parse::<usize>()
            .map_err(|_| format!("field `{key}` is not a valid usize integer")),
        _ => Err(format!("missing or non-integer field `{key}`")),
    }
}

fn obj_rat(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<ExactRat, String> {
    match obj.get(key) {
        Some(JsonVal::Str(s)) | Some(JsonVal::Int(s)) => {
            ExactRat::parse(s).map_err(|e| format!("field `{key}` invalid rational: {e}"))
        }
        Some(JsonVal::Obj(m)) => {
            let num_s = match m.get("num") {
                Some(JsonVal::Str(s)) | Some(JsonVal::Int(s)) => s.as_str(),
                _ => return Err(format!("field `{key}.num` missing or invalid")),
            };
            let den_s = match m.get("den") {
                Some(JsonVal::Str(s)) | Some(JsonVal::Int(s)) => s.as_str(),
                _ => return Err(format!("field `{key}.den` missing or invalid")),
            };
            let n: i128 = num_s
                .parse()
                .map_err(|_| format!("field `{key}.num` invalid i128"))?;
            let d: i128 = den_s
                .parse()
                .map_err(|_| format!("field `{key}.den` invalid i128"))?;
            ExactRat::new(n, d).map_err(|e| format!("field `{key}` invalid rational: {e}"))
        }
        _ => Err(format!("missing or invalid rational field `{key}`")),
    }
}

fn obj_verdict(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<GradableVerdict, String> {
    let s = obj_str(obj, key).ok_or_else(|| format!("missing or non-string field `{key}`"))?;
    GradableVerdict::parse(s)
        .ok_or_else(|| format!("field `{key}` invalid verdict `{s}`"))
}

fn obj_usize_vec(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<Vec<usize>, String> {
    let Some(JsonVal::Arr(arr)) = obj.get(key) else {
        return Err(format!("missing or non-array field `{key}`"));
    };
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        match item {
            JsonVal::Int(s) => out.push(
                s.parse::<usize>()
                    .map_err(|_| format!("field `{key}[{i}]` invalid usize"))?,
            ),
            _ => return Err(format!("field `{key}[{i}]` is not an integer")),
        }
    }
    Ok(out)
}

fn obj_bool_vec(obj: &BTreeMap<String, JsonVal>, key: &str) -> Result<Vec<bool>, String> {
    let Some(JsonVal::Arr(arr)) = obj.get(key) else {
        return Err(format!("missing or non-array field `{key}`"));
    };
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        match item {
            JsonVal::Bool(b) => out.push(*b),
            _ => return Err(format!("field `{key}[{i}]` is not a boolean")),
        }
    }
    Ok(out)
}
