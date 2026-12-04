//! Shared-Context Pragmatics & Utterance Engine (`Op 7`, `CGG v3.0` Objective #3).
//!
//! `#![no_std]`, `#![forbid(unsafe_code)]`, zero floats (exact `Rat { num, den }`
//! rational arithmetic), aligned 1:1 with `CognitiveSubstrate.Pragmatics` and
//! `pragmatics_engine.py`.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use crate::ir::Diagnostic;
use crate::json::Value;

/// Exact rational number matching `fractions.Fraction` string formatting.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rat {
    pub num: i64,
    pub den: i64,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
}

impl Rat {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    pub fn from_i128(num: i128, den: i128) -> Result<Self, Diagnostic> {
        if den == 0 {
            return Err(Diagnostic::err("E-CGG-SYNTAX", "Division by zero in rational"));
        }
        let (n, d) = if den < 0 { (-num, -den) } else { (num, den) };
        if n == 0 {
            return Ok(Self::ZERO);
        }
        let g = gcd_u128(n.unsigned_abs(), d as u128) as i128;
        let rn = i64::try_from(n / g)
            .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "Rational numerator overflow"))?;
        let rd = i64::try_from(d / g)
            .map_err(|_| Diagnostic::err("E-CGG-LIMIT", "Rational denominator overflow"))?;
        Ok(Self { num: rn, den: rd })
    }

    pub fn from_json(v: &Value, field: &str) -> Result<Self, Diagnostic> {
        match v {
            Value::Int(n) => Ok(Self { num: *n, den: 1 }),
            Value::String(s) => Self::parse_str(s),
            _ => Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Expected rational integer or `p/q` string for `{field}`"),
            )),
        }
    }

    pub fn parse_str(s: &str) -> Result<Self, Diagnostic> {
        let t = s.trim();
        if t.is_empty() {
            return Err(Diagnostic::err("E-CGG-SYNTAX", "Empty rational string"));
        }
        if let Some((a, b)) = t.split_once('/') {
            let num = a
                .trim()
                .parse::<i128>()
                .map_err(|_| Diagnostic::err("E-CGG-SYNTAX", format!("Bad rational `{s}`")))?;
            let den = b
                .trim()
                .parse::<i128>()
                .map_err(|_| Diagnostic::err("E-CGG-SYNTAX", format!("Bad rational `{s}`")))?;
            Self::from_i128(num, den)
        } else {
            let num = t
                .parse::<i128>()
                .map_err(|_| Diagnostic::err("E-CGG-SYNTAX", format!("Bad rational `{s}`")))?;
            Self::from_i128(num, 1)
        }
    }

    pub fn add(self, other: Self) -> Result<Self, Diagnostic> {
        Self::from_i128(
            (self.num as i128) * (other.den as i128) + (other.num as i128) * (self.den as i128),
            (self.den as i128) * (other.den as i128),
        )
    }

    pub fn sub(self, other: Self) -> Result<Self, Diagnostic> {
        Self::from_i128(
            (self.num as i128) * (other.den as i128) - (other.num as i128) * (self.den as i128),
            (self.den as i128) * (other.den as i128),
        )
    }

    pub fn mul(self, other: Self) -> Result<Self, Diagnostic> {
        Self::from_i128(
            (self.num as i128) * (other.num as i128),
            (self.den as i128) * (other.den as i128),
        )
    }

    pub fn div(self, other: Self) -> Result<Self, Diagnostic> {
        if other.num == 0 {
            return Err(Diagnostic::err("E-CGG-SYNTAX", "Division by zero"));
        }
        Self::from_i128(
            (self.num as i128) * (other.den as i128),
            (self.den as i128) * (other.num as i128),
        )
    }

    pub fn cmp_ord(self, other: Self) -> core::cmp::Ordering {
        let lhs = (self.num as i128) * (other.den as i128);
        let rhs = (other.num as i128) * (self.den as i128);
        lhs.cmp(&rhs)
    }

    pub fn le(self, other: Self) -> bool {
        !matches!(self.cmp_ord(other), core::cmp::Ordering::Greater)
    }

    pub fn lt(self, other: Self) -> bool {
        matches!(self.cmp_ord(other), core::cmp::Ordering::Less)
    }

    pub fn gt(self, other: Self) -> bool {
        matches!(self.cmp_ord(other), core::cmp::Ordering::Greater)
    }

    pub fn format(self) -> String {
        if self.den == 1 {
            self.num.to_string()
        } else {
            format!("{}/{}", self.num, self.den)
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Posture {
    Peace,
    Alerted,
    Escalated,
}

impl Posture {
    pub fn from_str(s: &str) -> Result<Self, Diagnostic> {
        match s {
            "peace" => Ok(Self::Peace),
            "alerted" => Ok(Self::Alerted),
            "escalated" => Ok(Self::Escalated),
            _ => Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Unknown posture `{s}`"),
            )),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Peace => "peace",
            Self::Alerted => "alerted",
            Self::Escalated => "escalated",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpeechActKind {
    Assert,
    Ask,
    Commit,
    Warn,
    RepairZhige,
    Challenge,
    OfferS5,
}

impl SpeechActKind {
    pub fn from_str(s: &str) -> Result<Self, Diagnostic> {
        match s {
            "Assert" | "assert" => Ok(Self::Assert),
            "Ask" | "ask" => Ok(Self::Ask),
            "Commit" | "commit" => Ok(Self::Commit),
            "Warn" | "warn" => Ok(Self::Warn),
            "RepairZhige" | "repair_zhige" | "止戈" => Ok(Self::RepairZhige),
            "Challenge" | "challenge" | "私探" => Ok(Self::Challenge),
            "OfferS5" | "offer_s5" | "愿" => Ok(Self::OfferS5),
            _ => Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                format!("Unknown speech act kind `{s}`"),
            )),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Assert => "Assert",
            Self::Ask => "Ask",
            Self::Commit => "Commit",
            Self::Warn => "Warn",
            Self::RepairZhige => "RepairZhige",
            Self::Challenge => "Challenge",
            Self::OfferS5 => "OfferS5",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SharedContext {
    pub background: BTreeMap<String, String>,
    pub obligations: Vec<String>,
    pub posture: Posture,
    pub commitments: BTreeMap<String, String>,
    pub s5_offers: Vec<Value>,
    pub turn: u64,
    pub history: Vec<Value>,
}

impl SharedContext {
    pub fn new(background: BTreeMap<String, String>) -> Self {
        Self {
            background,
            obligations: Vec::new(),
            posture: Posture::Peace,
            commitments: BTreeMap::new(),
            s5_offers: Vec::new(),
            turn: 0,
            history: Vec::new(),
        }
    }

    pub fn from_json(v: &Value) -> Result<Self, Diagnostic> {
        let background = match v.get("background") {
            Some(bg) => parse_str_map(bg, "background")?,
            None => BTreeMap::new(),
        };
        let obligations = match v.get("obligations") {
            Some(ob) => parse_str_vec(ob, "obligations")?,
            None => Vec::new(),
        };
        let posture = match v.str("posture") {
            Some(p) => Posture::from_str(p)?,
            None => Posture::Peace,
        };
        let commitments = match v.get("commitments") {
            Some(cm) => parse_str_map(cm, "commitments")?,
            None => BTreeMap::new(),
        };
        let s5_offers = match v.get("s5_offers") {
            Some(arr) => arr
                .as_array()
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "`s5_offers` must be an array"))?
                .to_vec(),
            None => Vec::new(),
        };
        let turn = match v.get("turn") {
            Some(t) => t
                .as_u64()
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "`turn` must be non-negative int"))?,
            None => 0,
        };
        let history = match v.get("history") {
            Some(arr) => arr
                .as_array()
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "`history` must be an array"))?
                .to_vec(),
            None => Vec::new(),
        };
        Ok(Self {
            background,
            obligations,
            posture,
            commitments,
            s5_offers,
            turn,
            history,
        })
    }

    pub fn dynamical_projection_json(&self) -> Value {
        Value::object(&[
            ("background", str_map_to_json(&self.background)),
            (
                "obligations",
                Value::Array(self.obligations.iter().map(|s| Value::from(s.as_str())).collect()),
            ),
            ("posture", Value::from(self.posture.as_str())),
            ("commitments", str_map_to_json(&self.commitments)),
        ])
    }

    pub fn to_json(&self) -> Value {
        Value::object(&[
            ("background", str_map_to_json(&self.background)),
            (
                "obligations",
                Value::Array(self.obligations.iter().map(|s| Value::from(s.as_str())).collect()),
            ),
            ("posture", Value::from(self.posture.as_str())),
            ("commitments", str_map_to_json(&self.commitments)),
            ("s5_offers", Value::Array(self.s5_offers.clone())),
            ("turn", Value::u64_num(self.turn)),
            ("history", Value::Array(self.history.clone())),
        ])
    }
}

fn parse_str_map(v: &Value, field: &str) -> Result<BTreeMap<String, String>, Diagnostic> {
    let map = v
        .as_object()
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", format!("`{field}` must be an object")))?;
    let mut out = BTreeMap::new();
    for (k, val) in map {
        let s = match val {
            Value::String(s) => s.clone(),
            Value::Int(n) => n.to_string(),
            Value::Bool(b) => if *b { String::from("true") } else { String::from("false") },
            _ => {
                return Err(Diagnostic::err(
                    "E-CGG-SYNTAX",
                    format!("`{field}.{k}` must be scalar string/int/bool"),
                ))
            }
        };
        out.insert(k.clone(), s);
    }
    Ok(out)
}

fn parse_str_vec(v: &Value, field: &str) -> Result<Vec<String>, Diagnostic> {
    let arr = v
        .as_array()
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", format!("`{field}` must be an array")))?;
    let mut out = Vec::with_capacity(arr.len());
    for el in arr {
        let s = el
            .as_str()
            .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", format!("`{field}` items must be strings")))?;
        out.push(String::from(s));
    }
    Ok(out)
}

fn str_map_to_json(m: &BTreeMap<String, String>) -> Value {
    let mut obj = BTreeMap::new();
    for (k, v) in m {
        obj.insert(k.clone(), Value::from(v.as_str()));
    }
    Value::Object(obj)
}

fn push_unique(vec: &mut Vec<String>, item: &str) {
    if !vec.iter().any(|x| x == item) {
        vec.push(String::from(item));
    }
}

struct Resolution {
    decoded_meaning: Option<BTreeMap<String, String>>,
    unique_decode: bool,
    candidate_count: usize,
    mismatch_detected: bool,
    drifted_keys: Vec<String>,
    missing_keys: Vec<String>,
    silent_misread_risk: Option<BTreeMap<String, String>>,
}

fn resolve_utterance(
    explicit_slots: &BTreeMap<String, String>,
    required_bg_keys: &[String],
    expected_bg: &BTreeMap<String, String>,
    listener_bg: &BTreeMap<String, String>,
    candidates: &[BTreeMap<String, String>],
) -> Resolution {
    let mut missing_keys = Vec::new();
    let mut drifted_keys = Vec::new();
    for key in required_bg_keys {
        match listener_bg.get(key) {
            None => missing_keys.push(key.clone()),
            Some(lv) => {
                if let Some(ev) = expected_bg.get(key) {
                    if lv != ev {
                        drifted_keys.push(key.clone());
                    }
                }
            }
        }
    }

    let mut silent_misread_risk = None;
    if !drifted_keys.is_empty() && missing_keys.is_empty() {
        let mut naive = explicit_slots.clone();
        for key in required_bg_keys {
            if let Some(lv) = listener_bg.get(key) {
                naive.insert(key.clone(), lv.clone());
            }
        }
        for cand in candidates {
            if naive.iter().all(|(k, v)| cand.get(k) == Some(v)) {
                silent_misread_risk = Some(cand.clone());
                break;
            }
        }
    }

    if !missing_keys.is_empty() || !drifted_keys.is_empty() {
        return Resolution {
            decoded_meaning: None,
            unique_decode: false,
            candidate_count: 0,
            mismatch_detected: true,
            drifted_keys,
            missing_keys,
            silent_misread_risk,
        };
    }

    let mut resolved = explicit_slots.clone();
    for key in required_bg_keys {
        if let Some(lv) = listener_bg.get(key) {
            resolved.insert(key.clone(), lv.clone());
        }
    }
    let matches: Vec<BTreeMap<String, String>> = candidates
        .iter()
        .filter(|cand| resolved.iter().all(|(k, v)| cand.get(k) == Some(v)))
        .cloned()
        .collect();
    let unique = matches.len() == 1;
    Resolution {
        decoded_meaning: if unique { Some(matches[0].clone()) } else { None },
        unique_decode: unique,
        candidate_count: matches.len(),
        mismatch_detected: false,
        drifted_keys,
        missing_keys,
        silent_misread_risk: None,
    }
}

fn step_impl(v: &Value) -> Result<Value, Diagnostic> {
    // Check explicit Firewall 1 / Firewall 2 violations first
    if v.get("certify_eternal").and_then(|x| x.as_bool()) == Some(true) {
        return Err(Diagnostic::err(
            "E-CGG-FIREWALL1-ETERNAL",
            "Firewall 1: finite-turn pragmatic consensus never certifies eternal validity",
        ));
    }
    if v.get("derive_offer_from_dynamics").and_then(|x| x.as_bool()) == Some(true) {
        return Err(Diagnostic::err(
            "E-CGG-FIREWALL2-OFFER",
            "Firewall 2 (OBL_FIREWALL2_NO_ENTAILS): cannot derive Stratum-3 OfferS5 from dynamical speech acts",
        ));
    }

    let ctx_val = v
        .get("context")
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `context` object"))?;
    let ctx = SharedContext::from_json(ctx_val)?;
    let act_val = v
        .get("act")
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `act` object"))?;

    if act_val.get("certify_eternal").and_then(|x| x.as_bool()) == Some(true) {
        return Err(Diagnostic::err(
            "E-CGG-FIREWALL1-ETERNAL",
            "Firewall 1: finite-turn pragmatic consensus never certifies eternal validity",
        ));
    }

    let kind_str = act_val
        .str("kind")
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `act.kind`"))?;
    let kind = SpeechActKind::from_str(kind_str)?;
    let speaker = act_val.str("speaker").unwrap_or("speaker");
    let listener = act_val.str("listener").unwrap_or("listener");
    let utterance = act_val.str("utterance").unwrap_or("");
    if speaker.is_empty() || listener.is_empty() {
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            "SpeechAct requires non-empty speaker and listener",
        ));
    }

    let policy = v.str("policy").unwrap_or("zhige");
    let short_cost = match act_val.get("cost") {
        Some(c) => Rat::from_json(c, "act.cost")?,
        None => Rat::ONE,
    };
    if short_cost.lt(Rat::ZERO) {
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            "SpeechAct cost must be non-negative",
        ));
    }
    let full_cost_opt = match v.get("full_cost").or_else(|| act_val.get("full_cost")) {
        Some(c) => Some(Rat::from_json(c, "full_cost")?),
        None => None,
    };

    // Firewall 2: OfferS5 updates ONLY s5_offers & turn & history, leaving dynamical_projection intact
    if kind == SpeechActKind::OfferS5 {
        let mut nxt = ctx.clone();
        let orientation = act_val
            .get("payload")
            .and_then(|p| p.str("orientation"))
            .unwrap_or("生生");
        nxt.s5_offers.push(Value::object(&[
            ("turn", Value::u64_num(ctx.turn)),
            ("speaker", Value::from(speaker)),
            ("listener", Value::from(listener)),
            ("utterance", Value::from(utterance)),
            ("orientation", Value::from(orientation)),
            ("lean_anchors", Value::Array(Vec::new())),
        ]));
        nxt.turn = ctx.turn + 1;
        nxt.history.push(Value::object(&[
            ("turn", Value::u64_num(ctx.turn)),
            ("kind", Value::from(kind.as_str())),
            ("firewall2_isolated", Value::Bool(true)),
        ]));
        let dyn_unchanged = ctx.dynamical_projection_json() == nxt.dynamical_projection_json();
        return Ok(Value::object(&[
            ("ok", Value::Bool(true)),
            ("accepted", Value::Bool(true)),
            ("violation", Value::Bool(false)),
            ("mismatch_detected", Value::Bool(false)),
            ("firewall2_isolated", Value::Bool(true)),
            ("dynamical_projection_unchanged", Value::Bool(dyn_unchanged)),
            ("reason", Value::from("s5_offer_recorded_isolated")),
            ("next_context", nxt.to_json()),
        ]));
    }

    // Grim-trigger absorbing escalated state
    let mut nxt = ctx.clone();
    nxt.turn = ctx.turn + 1;
    if policy == "grim" && ctx.posture == Posture::Escalated {
        nxt.history.push(Value::object(&[
            ("turn", Value::u64_num(ctx.turn)),
            ("kind", Value::from(kind.as_str())),
            ("posture", Value::from(Posture::Escalated.as_str())),
            ("reason", Value::from("grim_trigger_absorbed")),
        ]));
        return Ok(Value::object(&[
            ("ok", Value::Bool(true)),
            ("accepted", Value::Bool(false)),
            ("violation", Value::Bool(true)),
            ("mismatch_detected", Value::Bool(false)),
            ("reopens_peace", Value::Bool(false)),
            ("reason", Value::from("grim_trigger_absorbed")),
            ("next_context", nxt.to_json()),
        ]));
    }

    let listener_bg = match v.get("listener_bg") {
        Some(bg) => parse_str_map(bg, "listener_bg")?,
        None => ctx.background.clone(),
    };
    let required_bg_keys = match act_val.get("required_bg_keys") {
        Some(rk) => parse_str_vec(rk, "act.required_bg_keys")?,
        None => Vec::new(),
    };
    let explicit_slots = match act_val.get("payload").and_then(|p| p.get("explicit_slots")) {
        Some(es) => parse_str_map(es, "act.payload.explicit_slots")?,
        None => BTreeMap::new(),
    };
    let expected_bg = match act_val.get("expected_bg_values") {
        Some(eb) => parse_str_map(eb, "act.expected_bg_values")?,
        None => {
            let mut sub = BTreeMap::new();
            for k in &required_bg_keys {
                if let Some(val) = ctx.background.get(k) {
                    sub.insert(k.clone(), val.clone());
                }
            }
            sub
        }
    };
    let mut candidates = Vec::new();
    if let Some(cands_val) = v.get("candidate_meanings") {
        let arr = cands_val
            .as_array()
            .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "`candidate_meanings` must be array"))?;
        for (idx, item) in arr.iter().enumerate() {
            candidates.push(parse_str_map(item, &format!("candidate_meanings[{idx}]"))?);
        }
    }

    let mut resolved_meaning: Option<BTreeMap<String, String>> = None;
    let mut unique_decode = false;
    let mut candidate_count = candidates.len();
    let cost_saved = full_cost_opt.map(|fc| short_cost.lt(fc)).unwrap_or(false);

    if !required_bg_keys.is_empty() || !candidates.is_empty() {
        let res = resolve_utterance(
            &explicit_slots,
            &required_bg_keys,
            &expected_bg,
            &listener_bg,
            &candidates,
        );
        candidate_count = res.candidate_count;
        if res.mismatch_detected {
            nxt.posture = if policy == "grim" {
                Posture::Escalated
            } else {
                Posture::Alerted
            };
            push_unique(&mut nxt.obligations, "OBL_CONTEXT_REPAIR_REQUIRED");
            nxt.history.push(Value::object(&[
                ("turn", Value::u64_num(ctx.turn)),
                ("kind", Value::from(kind.as_str())),
                ("mismatch_detected", Value::Bool(true)),
                ("posture", Value::from(nxt.posture.as_str())),
            ]));
            return Ok(Value::object(&[
                ("ok", Value::Bool(true)),
                ("accepted", Value::Bool(false)),
                ("violation", Value::Bool(true)),
                ("mismatch_detected", Value::Bool(true)),
                ("unique_decode", Value::Bool(false)),
                (
                    "drifted_keys",
                    Value::Array(res.drifted_keys.iter().map(|s| Value::from(s.as_str())).collect()),
                ),
                (
                    "missing_keys",
                    Value::Array(res.missing_keys.iter().map(|s| Value::from(s.as_str())).collect()),
                ),
                (
                    "silent_misread_risk",
                    res.silent_misread_risk
                        .as_ref()
                        .map(str_map_to_json)
                        .unwrap_or(Value::Null),
                ),
                ("reason", Value::from("context_mismatch_detected")),
                ("next_context", nxt.to_json()),
            ]));
        }
        if !candidates.is_empty() && !res.unique_decode {
            nxt.posture = Posture::Alerted;
            push_unique(&mut nxt.obligations, "OBL_AMBIGUOUS_UTTERANCE");
            return Ok(Value::object(&[
                ("ok", Value::Bool(true)),
                ("accepted", Value::Bool(false)),
                ("violation", Value::Bool(true)),
                ("mismatch_detected", Value::Bool(false)),
                ("unique_decode", Value::Bool(false)),
                ("candidate_count", Value::number(res.candidate_count)),
                ("reason", Value::from("non_unique_decode")),
                ("next_context", nxt.to_json()),
            ]));
        }
        unique_decode = res.unique_decode;
        resolved_meaning = res.decoded_meaning;
    }

    let payload = act_val.get("payload");
    let mut accepted = true;
    let mut violation = false;
    let mut reopens_peace = false;
    let mut challenge_passed: Option<bool> = None;
    let mut facade_detected: Option<bool> = None;
    let reason: String;

    match kind {
        SpeechActKind::Assert => {
            let key = payload
                .and_then(|p| p.str("claim_id"))
                .unwrap_or(utterance);
            let val_str = payload
                .and_then(|p| p.str("value"))
                .unwrap_or(utterance);
            nxt.commitments
                .insert(format!("assert:{key}"), String::from(val_str));
            reason = String::from("assert_recorded");
        }
        SpeechActKind::Ask => {
            let q_id = payload
                .and_then(|p| p.str("question_id"))
                .unwrap_or(utterance);
            push_unique(&mut nxt.obligations, &format!("OBL_ANSWER:{q_id}"));
            reason = String::from("ask_registered");
        }
        SpeechActKind::Commit => {
            let c_id = payload
                .and_then(|p| p.str("commitment_id"))
                .unwrap_or(utterance);
            let val_str = resolved_meaning
                .as_ref()
                .and_then(|m| m.get("action").or_else(|| m.values().next()))
                .map(|s| s.as_str())
                .or_else(|| payload.and_then(|p| p.str("value")))
                .unwrap_or(utterance);
            nxt.commitments
                .insert(format!("commit:{c_id}"), String::from(val_str));
            let ans_obl = format!("OBL_ANSWER:{c_id}");
            nxt.obligations.retain(|o| o != &ans_obl);
            reason = String::from("commit_recorded");
        }
        SpeechActKind::Warn => {
            let w_id = payload
                .and_then(|p| p.str("warning_id"))
                .unwrap_or(utterance);
            if policy == "grim" || payload.and_then(|p| p.get("escalate")).and_then(|b| b.as_bool()) == Some(true) {
                nxt.posture = Posture::Escalated;
                violation = true;
            } else {
                nxt.posture = match ctx.posture {
                    Posture::Peace => Posture::Alerted,
                    Posture::Alerted | Posture::Escalated => Posture::Escalated,
                };
                violation = nxt.posture == Posture::Escalated;
            }
            push_unique(&mut nxt.obligations, &format!("OBL_WARN:{w_id}"));
            reason = if nxt.posture == Posture::Alerted {
                String::from("warn_alerted")
            } else {
                String::from("warn_escalated")
            };
        }
        SpeechActKind::RepairZhige => {
            if policy == "grim" {
                nxt.posture = Posture::Escalated;
                accepted = false;
                violation = true;
                reopens_peace = false;
                reason = String::from("grim_rejects_repair");
            } else {
                let deter_cap = match v.get("zhige_deter_cap") {
                    Some(c) => Rat::from_json(c, "zhige_deter_cap")?,
                    None => Rat::from_i128(2, 1)?,
                };
                let deter_cost = match payload.and_then(|p| p.get("deter_cost")) {
                    Some(c) => Rat::from_json(c, "deter_cost")?,
                    None => Rat::ONE,
                };
                if deter_cost.lt(Rat::ZERO) || deter_cost.gt(deter_cap) {
                    nxt.posture = Posture::Escalated;
                    accepted = false;
                    violation = true;
                    reopens_peace = false;
                    reason = String::from("zhige_deter_cap_exceeded");
                } else {
                    if let Some(sb) = payload.and_then(|p| p.get("sync_bg")) {
                        let synced = parse_str_map(sb, "sync_bg")?;
                        for (k, val) in synced {
                            nxt.background.insert(k, val);
                        }
                    }
                    nxt.obligations.retain(|o| {
                        o != "OBL_CONTEXT_REPAIR_REQUIRED"
                            && o != "OBL_AMBIGUOUS_UTTERANCE"
                            && !o.starts_with("OBL_WARN:")
                    });
                    let full_restore = payload
                        .and_then(|p| p.get("full_restore"))
                        .and_then(|b| b.as_bool())
                        .unwrap_or(true);
                    nxt.posture = if full_restore {
                        Posture::Peace
                    } else {
                        match ctx.posture {
                            Posture::Escalated => Posture::Alerted,
                            Posture::Alerted | Posture::Peace => Posture::Peace,
                        }
                    };
                    reopens_peace = true;
                    reason = String::from("zhige_repair_applied");
                }
            }
        }
        SpeechActKind::Challenge => {
            let p = payload.ok_or_else(|| {
                Diagnostic::err("E-CGG-SYNTAX", "Challenge act requires `payload`")
            })?;
            let gain = Rat::from_json(
                p.get("gain")
                    .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `payload.gain`"))?,
                "payload.gain",
            )?;
            let offset = match p.get("offset") {
                Some(x) => Rat::from_json(x, "payload.offset")?,
                None => Rat::ZERO,
            };
            let nonce = Rat::from_json(
                p.get("nonce")
                    .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `payload.nonce`"))?,
                "payload.nonce",
            )?;
            let probe_shift = match p.get("probe_shift") {
                Some(x) => Rat::from_json(x, "payload.probe_shift")?,
                None => Rat::ZERO,
            };
            let response = Rat::from_json(
                p.get("response")
                    .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `payload.response`"))?,
                "payload.response",
            )?;
            let expected = gain.mul(nonce)?.add(offset)?.add(probe_shift)?;
            let matched = response == expected;
            challenge_passed = Some(matched);
            facade_detected = Some(!matched);
            if matched {
                nxt.commitments
                    .insert(format!("challenge_passed:{utterance}"), response.format());
                reason = String::from("private_challenge_passed");
            } else {
                nxt.posture = Posture::Alerted;
                push_unique(&mut nxt.obligations, "OBL_FACADE_DETECTED");
                nxt.commitments.remove("commit:balance_invariant");
                nxt.commitments
                    .insert(String::from("facade_expected"), expected.format());
                nxt.commitments
                    .insert(String::from("facade_observed"), response.format());
                accepted = false;
                violation = true;
                reason = String::from("private_challenge_facade_detected");
            }
        }
        SpeechActKind::OfferS5 => unreachable!(),
    }

    nxt.history.push(Value::object(&[
        ("turn", Value::u64_num(ctx.turn)),
        ("kind", Value::from(kind.as_str())),
        ("posture", Value::from(nxt.posture.as_str())),
        ("reason", Value::from(reason.as_str())),
        ("accepted", Value::Bool(accepted)),
        ("violation", Value::Bool(violation)),
    ]));

    let mut fields: Vec<(&str, Value)> = vec![
        ("ok", Value::Bool(true)),
        ("accepted", Value::Bool(accepted)),
        ("violation", Value::Bool(violation)),
        ("mismatch_detected", Value::Bool(false)),
        ("unique_decode", Value::Bool(unique_decode)),
        ("candidate_count", Value::number(candidate_count)),
        ("cost_saved", Value::Bool(cost_saved)),
        ("reopens_peace", Value::Bool(reopens_peace)),
        ("reason", Value::from(reason.as_str())),
        (
            "resolved_meaning",
            resolved_meaning
                .as_ref()
                .map(str_map_to_json)
                .unwrap_or(Value::Null),
        ),
        ("next_context", nxt.to_json()),
    ];
    if let Some(cp) = challenge_passed {
        fields.push(("challenge_passed", Value::Bool(cp)));
    }
    if let Some(fd) = facade_detected {
        fields.push(("facade_detected", Value::Bool(fd)));
    }
    Ok(Value::object(&fields))
}

fn membership_grade(dist: Rat, radius: Rat) -> Result<Rat, Diagnostic> {
    if radius == Rat::ZERO {
        return Ok(if dist == Rat::ZERO { Rat::ONE } else { Rat::ZERO });
    }
    if !dist.lt(radius) {
        return Ok(Rat::ZERO);
    }
    Rat::ONE.sub(dist.div(radius)?)
}

fn vdpi_impl(v: &Value) -> Result<Value, Diagnostic> {
    let source_radius = Rat::from_json(
        v.get("source_radius")
            .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `source_radius`"))?,
        "source_radius",
    )?;
    let target_radius = Rat::from_json(
        v.get("target_radius")
            .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `target_radius`"))?,
        "target_radius",
    )?;
    if source_radius.lt(Rat::ZERO) || target_radius.lt(Rat::ZERO) {
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            "MetricConcept radius must be non-negative",
        ));
    }
    let prototype_shift = match v.get("prototype_shift") {
        Some(ps) => Rat::from_json(ps, "prototype_shift")?,
        None => Rat::ZERO,
    };
    if prototype_shift.lt(Rat::ZERO) {
        return Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            "`prototype_shift` must be non-negative",
        ));
    }

    let samples_arr = v
        .get("samples")
        .and_then(|s| s.as_array())
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `samples` array"))?;
    let pairs_arr = v
        .get("pairs")
        .and_then(|s| s.as_array())
        .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", "Missing `pairs` array"))?;

    let mut max_delta = Rat::ZERO;
    let mut first_pair = true;
    let mut vdpi_violations = Vec::new();
    for (idx, p) in pairs_arr.iter().enumerate() {
        let d_s = Rat::from_json(
            p.get("d_s")
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", format!("Missing `pairs[{idx}].d_s`")))?,
            "d_s",
        )?;
        let d_t = Rat::from_json(
            p.get("d_t")
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", format!("Missing `pairs[{idx}].d_t`")))?,
            "d_t",
        )?;
        if d_s.lt(Rat::ZERO) || d_t.lt(Rat::ZERO) {
            return Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                "Metric distances must be non-negative",
            ));
        }
        let delta = d_t.sub(d_s)?;
        if first_pair || delta.gt(max_delta) {
            max_delta = delta;
            first_pair = false;
        }
        if d_t.gt(d_s) {
            vdpi_violations.push(Value::object(&[
                ("pair_index", Value::number(idx)),
                ("d_s", Value::from(d_s.format())),
                ("d_t", Value::from(d_t.format())),
            ]));
        }
    }

    let mut membership_failures = Vec::new();
    let mut sample_evals = Vec::with_capacity(samples_arr.len());
    let mut grade_monotone = true;
    for (idx, s) in samples_arr.iter().enumerate() {
        let label = s.str("label").unwrap_or("");
        let src_d = Rat::from_json(
            s.get("src_d_proto")
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", format!("Missing `samples[{idx}].src_d_proto`")))?,
            "src_d_proto",
        )?;
        let tgt_d = Rat::from_json(
            s.get("tgt_d_proto")
                .ok_or_else(|| Diagnostic::err("E-CGG-SYNTAX", format!("Missing `samples[{idx}].tgt_d_proto`")))?,
            "tgt_d_proto",
        )?;
        if src_d.lt(Rat::ZERO) || tgt_d.lt(Rat::ZERO) {
            return Err(Diagnostic::err(
                "E-CGG-SYNTAX",
                "Metric distances must be non-negative",
            ));
        }
        let in_s = src_d.le(source_radius);
        let in_t = tgt_d.le(target_radius);
        let g_s = membership_grade(src_d, source_radius)?;
        let g_t = membership_grade(tgt_d, target_radius)?;
        if in_s && !in_t {
            membership_failures.push(Value::object(&[
                ("sample_index", Value::number(idx)),
                ("label", Value::from(label)),
                ("src_d_proto", Value::from(src_d.format())),
                ("tgt_d_proto", Value::from(tgt_d.format())),
            ]));
        }
        if prototype_shift == Rat::ZERO && !target_radius.lt(source_radius) && g_t.lt(g_s) {
            grade_monotone = false;
        }
        sample_evals.push(Value::object(&[
            ("label", Value::from(label)),
            ("in_source", Value::Bool(in_s)),
            ("in_target", Value::Bool(in_t)),
            ("source_grade", Value::from(g_s.format())),
            ("target_grade", Value::from(g_t.format())),
        ]));
    }

    let vdpi_holds = vdpi_violations.is_empty();
    let membership_preserved = membership_failures.is_empty();
    Ok(Value::object(&[
        ("ok", Value::Bool(true)),
        ("vdpi_holds", Value::Bool(vdpi_holds)),
        ("membership_preserved", Value::Bool(membership_preserved)),
        ("grade_monotone", Value::Bool(grade_monotone)),
        ("prototype_shift", Value::from(prototype_shift.format())),
        ("max_expansion_delta", Value::from(max_delta.format())),
        ("samples_checked", Value::number(samples_arr.len())),
        ("vdpi_violations", Value::Array(vdpi_violations)),
        ("membership_failures", Value::Array(membership_failures)),
        ("sample_evaluations", Value::Array(sample_evals)),
    ]))
}

fn scenario_suite_impl() -> Result<Value, Diagnostic> {
    // S1: Underspecified utterance decodes uniquely under shared bg at cost 3 < 8
    let s1_req = Value::object(&[
        ("mode", Value::from("step")),
        ("policy", Value::from("zhige")),
        ("full_cost", Value::i64_num(8)),
        (
            "context",
            Value::object(&[(
                "background",
                Value::object(&[
                    ("domain", Value::from("channel_alpha")),
                    ("target", Value::from("buffer_theta")),
                    ("protocol", Value::from("fresh_reread")),
                ]),
            )]),
        ),
        (
            "act",
            Value::object(&[
                ("kind", Value::from("Commit")),
                ("speaker", Value::from("AgentA")),
                ("listener", Value::from("AgentB")),
                ("utterance", Value::from("hold it at 1/2")),
                ("cost", Value::i64_num(3)),
                (
                    "required_bg_keys",
                    Value::Array(vec![
                        Value::from("domain"),
                        Value::from("target"),
                        Value::from("protocol"),
                    ]),
                ),
                (
                    "payload",
                    Value::object(&[
                        ("commitment_id", Value::from("threshold_lock")),
                        (
                            "explicit_slots",
                            Value::object(&[
                                ("action", Value::from("hold_threshold")),
                                ("threshold", Value::from("1/2")),
                            ]),
                        ),
                    ]),
                ),
            ]),
        ),
        (
            "candidate_meanings",
            Value::Array(vec![
                Value::object(&[
                    ("action", Value::from("hold_threshold")),
                    ("threshold", Value::from("1/2")),
                    ("domain", Value::from("channel_alpha")),
                    ("target", Value::from("buffer_theta")),
                    ("protocol", Value::from("fresh_reread")),
                ]),
                Value::object(&[
                    ("action", Value::from("hold_threshold")),
                    ("threshold", Value::from("1/2")),
                    ("domain", Value::from("channel_alpha")),
                    ("target", Value::from("live_actuator")),
                    ("protocol", Value::from("fresh_reread")),
                ]),
            ]),
        ),
    ]);
    let s1_res = step_impl(&s1_req)?;
    let s1_pass = s1_res.get("accepted").and_then(|x| x.as_bool()) == Some(true)
        && s1_res.get("unique_decode").and_then(|x| x.as_bool()) == Some(true)
        && s1_res.get("cost_saved").and_then(|x| x.as_bool()) == Some(true);

    // S2: Listener bg drift triggers mismatch instead of silent bind
    let mut s2_req = s1_req.clone();
    s2_req.insert(
        "listener_bg",
        Value::object(&[
            ("domain", Value::from("channel_alpha")),
            ("target", Value::from("live_actuator")),
            ("protocol", Value::from("fresh_reread")),
        ]),
    );
    let s2_res = step_impl(&s2_req)?;
    let s2_pass = s2_res.get("mismatch_detected").and_then(|x| x.as_bool()) == Some(true)
        && s2_res.get("accepted").and_then(|x| x.as_bool()) == Some(false);

    // S3: Grim-trigger locks escalated vs 止戈 repair reopens .peace
    let s3_grim_escalate = step_impl(&Value::object(&[
        ("mode", Value::from("step")),
        ("policy", Value::from("grim")),
        ("context", Value::object(&[])),
        (
            "act",
            Value::object(&[
                ("kind", Value::from("Warn")),
                ("speaker", Value::from("A")),
                ("listener", Value::from("B")),
                ("utterance", Value::from("drift_warn")),
            ]),
        ),
    ]))?;
    let grim_ctx = s3_grim_escalate
        .get("next_context")
        .cloned()
        .unwrap_or(Value::Null);
    let s3_grim_repair = step_impl(&Value::object(&[
        ("mode", Value::from("step")),
        ("policy", Value::from("grim")),
        ("context", grim_ctx),
        (
            "act",
            Value::object(&[
                ("kind", Value::from("RepairZhige")),
                ("speaker", Value::from("A")),
                ("listener", Value::from("B")),
                ("utterance", Value::from("zhige:repair")),
            ]),
        ),
    ]))?;
    let s3_zhige_repair = step_impl(&Value::object(&[
        ("mode", Value::from("step")),
        ("policy", Value::from("zhige")),
        ("zhige_deter_cap", Value::i64_num(2)),
        (
            "context",
            Value::object(&[
                ("posture", Value::from("alerted")),
                (
                    "obligations",
                    Value::Array(vec![Value::from("OBL_CONTEXT_REPAIR_REQUIRED")]),
                ),
            ]),
        ),
        (
            "act",
            Value::object(&[
                ("kind", Value::from("RepairZhige")),
                ("speaker", Value::from("A")),
                ("listener", Value::from("B")),
                ("utterance", Value::from("zhige:sync")),
                (
                    "payload",
                    Value::object(&[
                        ("deter_cost", Value::i64_num(1)),
                        (
                            "sync_bg",
                            Value::object(&[("target", Value::from("buffer_theta"))]),
                        ),
                    ]),
                ),
            ]),
        ),
    ]))?;
    let s3_pass = s3_grim_repair
        .get("next_context")
        .and_then(|c| c.str("posture"))
        == Some("escalated")
        && s3_grim_repair.get("reopens_peace").and_then(|x| x.as_bool()) == Some(false)
        && s3_zhige_repair
            .get("next_context")
            .and_then(|c| c.str("posture"))
            == Some("peace")
        && s3_zhige_repair.get("reopens_peace").and_then(|x| x.as_bool()) == Some(true);

    // S4: Private challenge separates honest (3/2 * 7/3 + 5 - 2 = 13/2) vs facade (10)
    let s4_honest = step_impl(&Value::object(&[
        ("mode", Value::from("step")),
        ("context", Value::object(&[])),
        (
            "act",
            Value::object(&[
                ("kind", Value::from("Challenge")),
                ("speaker", Value::from("verifier")),
                ("listener", Value::from("honest")),
                ("utterance", Value::from("probe_1")),
                (
                    "payload",
                    Value::object(&[
                        ("gain", Value::from("3/2")),
                        ("offset", Value::i64_num(5)),
                        ("nonce", Value::from("7/3")),
                        ("probe_shift", Value::i64_num(-2)),
                        ("response", Value::from("13/2")),
                    ]),
                ),
            ]),
        ),
    ]))?;
    let s4_facade = step_impl(&Value::object(&[
        ("mode", Value::from("step")),
        ("context", Value::object(&[])),
        (
            "act",
            Value::object(&[
                ("kind", Value::from("Challenge")),
                ("speaker", Value::from("verifier")),
                ("listener", Value::from("facade")),
                ("utterance", Value::from("probe_1")),
                (
                    "payload",
                    Value::object(&[
                        ("gain", Value::from("3/2")),
                        ("offset", Value::i64_num(5)),
                        ("nonce", Value::from("7/3")),
                        ("probe_shift", Value::i64_num(-2)),
                        ("response", Value::i64_num(10)),
                    ]),
                ),
            ]),
        ),
    ]))?;
    let s4_pass = s4_honest.get("challenge_passed").and_then(|x| x.as_bool()) == Some(true)
        && s4_facade.get("facade_detected").and_then(|x| x.as_bool()) == Some(true);

    // S5: MetricConcept VDPI non-expansive transport preserves prototype membership & grade
    let s5_res = vdpi_impl(&Value::object(&[
        ("source_radius", Value::i64_num(2)),
        ("target_radius", Value::i64_num(2)),
        ("prototype_shift", Value::i64_num(0)),
        (
            "samples",
            Value::Array(vec![
                Value::object(&[
                    ("label", Value::from("proto")),
                    ("src_d_proto", Value::i64_num(0)),
                    ("tgt_d_proto", Value::i64_num(0)),
                ]),
                Value::object(&[
                    ("label", Value::from("near")),
                    ("src_d_proto", Value::i64_num(1)),
                    ("tgt_d_proto", Value::from("1/2")),
                ]),
                Value::object(&[
                    ("label", Value::from("edge")),
                    ("src_d_proto", Value::i64_num(2)),
                    ("tgt_d_proto", Value::i64_num(1)),
                ]),
                Value::object(&[
                    ("label", Value::from("out")),
                    ("src_d_proto", Value::i64_num(3)),
                    ("tgt_d_proto", Value::from("3/2")),
                ]),
            ]),
        ),
        (
            "pairs",
            Value::Array(vec![
                Value::object(&[("d_s", Value::i64_num(1)), ("d_t", Value::from("1/2"))]),
                Value::object(&[("d_s", Value::i64_num(2)), ("d_t", Value::i64_num(1))]),
                Value::object(&[("d_s", Value::i64_num(3)), ("d_t", Value::from("3/2"))]),
            ]),
        ),
    ]))?;
    let s5_pass = s5_res.get("vdpi_holds").and_then(|x| x.as_bool()) == Some(true)
        && s5_res.get("membership_preserved").and_then(|x| x.as_bool()) == Some(true)
        && s5_res.get("grade_monotone").and_then(|x| x.as_bool()) == Some(true);

    // S6: Firewall 1 blocks eternal cert, Firewall 2 isolates OfferS5 from dynamical projection
    let fw1_err = step_impl(&Value::object(&[
        ("mode", Value::from("step")),
        ("certify_eternal", Value::Bool(true)),
    ]))
    .err()
    .map(|d| d.code)
        == Some("E-CGG-FIREWALL1-ETERNAL");
    let fw2_err = execute_pragmatics(&Value::object(&[("mode", Value::from("derive_offer"))]))
        .err()
        .map(|d| d.code)
        == Some("E-CGG-FIREWALL2-OFFER");
    let offer_res = step_impl(&Value::object(&[
        ("mode", Value::from("step")),
        (
            "context",
            Value::object(&[(
                "background",
                Value::object(&[("domain", Value::from("consensus_0_T"))]),
            )]),
        ),
        (
            "act",
            Value::object(&[
                ("kind", Value::from("OfferS5")),
                ("speaker", Value::from("A")),
                ("listener", Value::from("B")),
                ("utterance", Value::from("offer:shengsheng")),
                (
                    "payload",
                    Value::object(&[("orientation", Value::from("生生"))]),
                ),
            ]),
        ),
    ]))?;
    let s6_pass = fw1_err
        && fw2_err
        && offer_res
            .get("firewall2_isolated")
            .and_then(|x| x.as_bool())
            == Some(true)
        && offer_res
            .get("dynamical_projection_unchanged")
            .and_then(|x| x.as_bool())
            == Some(true);

    let scenarios = vec![
        Value::object(&[
            ("scenario", Value::from("S1_UnderspecCompression")),
            ("passed", Value::Bool(s1_pass)),
        ]),
        Value::object(&[
            ("scenario", Value::from("S2_ContextMismatch")),
            ("passed", Value::Bool(s2_pass)),
        ]),
        Value::object(&[
            ("scenario", Value::from("S3_GrimVsZhigeRepair")),
            ("passed", Value::Bool(s3_pass)),
        ]),
        Value::object(&[
            ("scenario", Value::from("S4_PrivateChallengeFacade")),
            ("passed", Value::Bool(s4_pass)),
        ]),
        Value::object(&[
            ("scenario", Value::from("S5_MetricConceptVDPI")),
            ("passed", Value::Bool(s5_pass)),
        ]),
        Value::object(&[
            ("scenario", Value::from("S6_DualFirewallPragmatics")),
            ("passed", Value::Bool(s6_pass)),
        ]),
    ];
    let passed_count = [s1_pass, s2_pass, s3_pass, s4_pass, s5_pass, s6_pass]
        .iter()
        .filter(|&&b| b)
        .count();
    let all_passed = passed_count == scenarios.len();
    Ok(Value::object(&[
        ("ok", Value::Bool(all_passed)),
        ("passed_count", Value::number(passed_count)),
        ("total_count", Value::number(scenarios.len())),
        ("scenarios", Value::Array(scenarios)),
    ]))
}

pub fn execute_pragmatics(v: &Value) -> Result<Value, Diagnostic> {
    match v.str("mode").unwrap_or("step") {
        "step" => step_impl(v),
        "derive_offer" => Err(Diagnostic::err(
            "E-CGG-FIREWALL2-OFFER",
            "Firewall 2 (OBL_FIREWALL2_NO_ENTAILS): cannot derive Stratum-3 OfferS5 from dynamical speech acts",
        )),
        "vdpi" => vdpi_impl(v),
        "scenario_suite" => scenario_suite_impl(),
        other => Err(Diagnostic::err(
            "E-CGG-SYNTAX",
            format!("Unknown Op 7 pragmatics mode `{other}`"),
        )),
    }
}
