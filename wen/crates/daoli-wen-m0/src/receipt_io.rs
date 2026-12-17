//! Pure `no_std` JSON receipt & quad-draft intake for `daoli-wen-m0` (zero floats).
//!
//! Parses:
//! - `"EBS-SNOW-CRAB-V1-BALANCE-REJECTION"` empirical balance-rejection reports into
//!   [`EmpiricalReceipt`] with exact rational `(num, den)` and SHA-256 `raw_digest`.
//! - `"m0-receipt/v1"` structured empirical receipt files (`verified` | `stale` | `refuted`).
//! - `"m0-quad-draft/v1"` untrusted `S2` drafts emitted by `mirror/m0_draft_bridge.py` into
//!   [`QuadDraft`], failing closed on incomplete drafts before constructing [`SerialTurn`].

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use daoli_wen_ti::sha256::Sha256;

use crate::reality::EmpiricalReceipt;
use crate::stream::{CoverPatch, SerialTurn, StreamVerdict};

const MAX_JSON_DEPTH: usize = 8;

/// Errors emitted when parsing receipt or quad-draft JSON payloads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptParseError {
    MalformedJson(String),
    FloatNotAllowed(String),
    DuplicateKey(String),
    MissingField(&'static str),
    InvalidFieldType { field: &'static str, expected: &'static str },
    InvalidFieldValue { field: &'static str, detail: String },
    ZeroDenominator(String),
    UnknownSchema(String),
    InconsistentStatus(String),
}

/// Errors emitted when converting an untrusted [`QuadDraft`] into a [`SerialTurn`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DraftIntakeError {
    NotUntrustedSource,
    NotReadyForS1 { missing_keys: Vec<String> },
    MissingOrEmptyField(&'static str),
    NonEmptyMissingKeys(Vec<String>),
    InvalidCoverSpan { start: u32, end: u32 },
    EmptyAltEntry,
    StreamRejected(StreamVerdict),
}

/// Result of parsing an empirical receipt JSON document.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedReceipt {
    pub schema: String,
    pub item_name: Option<String>,
    pub raw_digest: [u8; 32],
    pub receipt: EmpiricalReceipt,
    pub ratio_exact: Option<(u64, u64)>,
    pub observed_drop_million_lbs: Option<u64>,
    pub phase1_status: Option<String>,
}

/// Untrusted `S2` quad-draft parsed from `"m0-quad-draft/v1"` JSON.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuadDraft {
    pub schema: String,
    pub untrusted_source: bool,
    pub cover: Option<String>,
    pub token: String,
    pub prior0: Option<String>,
    pub alt: Option<String>,
    pub missing_keys: Vec<String>,
    pub ready_for_s1: bool,
}

impl QuadDraft {
    /// Convert a complete, `ready_for_s1` draft into a [`SerialTurn`].
    ///
    /// Fails closed whenever `cover`, `token`, `prior0`, or `alt` is missing or empty,
    /// `missing_keys` is non-empty, `!ready_for_s1`, `!untrusted_source`, or `cover_start >= cover_end`.
    pub fn into_serial_turn(
        &self,
        cover_start: u32,
        cover_end: u32,
    ) -> Result<SerialTurn, DraftIntakeError> {
        if !self.untrusted_source {
            return Err(DraftIntakeError::NotUntrustedSource);
        }
        if cover_start >= cover_end {
            return Err(DraftIntakeError::InvalidCoverSpan {
                start: cover_start,
                end: cover_end,
            });
        }
        if !self.missing_keys.is_empty() {
            return Err(DraftIntakeError::NonEmptyMissingKeys(
                self.missing_keys.clone(),
            ));
        }
        if !self.ready_for_s1 {
            return Err(DraftIntakeError::NotReadyForS1 {
                missing_keys: self.missing_keys.clone(),
            });
        }
        let cover = self
            .cover
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .ok_or(DraftIntakeError::MissingOrEmptyField("cover"))?;
        let token = self.token.trim();
        if token.is_empty() {
            return Err(DraftIntakeError::MissingOrEmptyField("token"));
        }
        let prior0 = self
            .prior0
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .ok_or(DraftIntakeError::MissingOrEmptyField("prior0"))?;
        let alt_raw = self
            .alt
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .ok_or(DraftIntakeError::MissingOrEmptyField("alt"))?;

        let alt_entries = parse_alt_entries(alt_raw)?;
        let turn = SerialTurn {
            token: token.to_string(),
            cover: Some(cover.to_string()),
            prior_hash: Some(prior_hash_from_label(prior0)),
            alt: Some(alt_entries),
        };
        match turn.admit() {
            StreamVerdict::Ding => Ok(turn),
            other => Err(DraftIntakeError::StreamRejected(other)),
        }
    }

    /// Build a [`CoverPatch`] over `[cover_start, cover_end)` from a validated draft.
    pub fn into_cover_patch(
        &self,
        patch_id: &str,
        cover_start: u32,
        cover_end: u32,
    ) -> Result<CoverPatch, DraftIntakeError> {
        let turn = self.into_serial_turn(cover_start, cover_end)?;
        let mut bindings = BTreeMap::new();
        if let Some(cover) = &turn.cover {
            bindings.insert("cover".to_string(), cover.clone());
        }
        bindings.insert("token".to_string(), turn.token);
        if let Some(prior0) = &self.prior0 {
            bindings.insert("prior0".to_string(), prior0.trim().to_string());
        }
        if let Some(alt) = &self.alt {
            bindings.insert("alt".to_string(), alt.trim().to_string());
        }
        Ok(CoverPatch {
            id: patch_id.to_string(),
            spans: alloc::vec![(cover_start as usize, cover_end as usize)],
            bindings,
        })
    }
}

/// Deterministic SHA-256 `Prior0` digest from a canonical prior label.
pub fn prior_hash_from_label(label: &str) -> [u8; 32] {
    Sha256::digest(label.trim().as_bytes())
}

/// Split an `Alt` field (`a, b` / `a | b` / `a; b` or single entry) without inventing entries.
pub fn parse_alt_entries(raw: &str) -> Result<Vec<String>, DraftIntakeError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(DraftIntakeError::MissingOrEmptyField("alt"));
    }
    if trimmed.contains(',') || trimmed.contains(';') || trimmed.contains('|') {
        let mut out = Vec::new();
        for part in trimmed.split([',', ';', '|']) {
            let p = part.trim();
            if p.is_empty() {
                return Err(DraftIntakeError::EmptyAltEntry);
            }
            out.push(p.to_string());
        }
        if out.is_empty() {
            return Err(DraftIntakeError::EmptyAltEntry);
        }
        Ok(out)
    } else {
        Ok(alloc::vec![trimmed.to_string()])
    }
}

/// Parse an exact `"num/den"` unsigned rational with `den > 0`.
pub fn parse_exact_rational(raw: &str) -> Result<(u64, u64), ReceiptParseError> {
    let mut parts = raw.split('/');
    let Some(num_s) = parts.next() else {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "rational",
            detail: "empty rational string".to_string(),
        });
    };
    let Some(den_s) = parts.next() else {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "rational",
            detail: format!("expected `num/den`, got `{}`", raw),
        });
    };
    if parts.next().is_some() {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "rational",
            detail: format!("extra `/` in `{}`", raw),
        });
    }
    let num = parse_strict_u64_digits(num_s).ok_or_else(|| ReceiptParseError::InvalidFieldValue {
        field: "rational",
        detail: format!("invalid numerator in `{}`", raw),
    })?;
    let den = parse_strict_u64_digits(den_s).ok_or_else(|| ReceiptParseError::InvalidFieldValue {
        field: "rational",
        detail: format!("invalid denominator in `{}`", raw),
    })?;
    if den == 0 {
        return Err(ReceiptParseError::ZeroDenominator(raw.to_string()));
    }
    Ok((num, den))
}

/// Parse a 64-character hexadecimal SHA-256 digest string.
pub fn parse_hex_32(raw: &str) -> Result<[u8; 32], ReceiptParseError> {
    let bytes = raw.as_bytes();
    if bytes.len() != 64 {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "digest_hex",
            detail: format!("expected 64 hex chars, got {}", bytes.len()),
        });
    }
    let mut out = [0u8; 32];
    for (i, pair) in bytes.chunks_exact(2).enumerate() {
        let hi = hex_nibble(pair[0]).ok_or_else(|| ReceiptParseError::InvalidFieldValue {
            field: "digest_hex",
            detail: "non-hex character in digest".to_string(),
        })?;
        let lo = hex_nibble(pair[1]).ok_or_else(|| ReceiptParseError::InvalidFieldValue {
            field: "digest_hex",
            detail: "non-hex character in digest".to_string(),
        })?;
        out[i] = (hi << 4) | lo;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn parse_strict_u64_digits(s: &str) -> Option<u64> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    if s.len() > 1 && s.as_bytes()[0] == b'0' {
        return None;
    }
    s.parse::<u64>().ok()
}

// ---------------------------------------------------------------------------
// Pure no_std strict JSON reader (zero floats, duplicate keys rejected)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(u64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(raw: &'a str) -> Self {
        Self {
            bytes: raw.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<u8> {
        let b = self.bytes.get(self.pos).copied()?;
        self.pos += 1;
        Some(b)
    }

    fn parse_root_object(&mut self) -> Result<BTreeMap<String, JsonVal>, ReceiptParseError> {
        self.skip_ws();
        let obj = match self.parse_value(0)? {
            JsonVal::Obj(map) => map,
            _ => {
                return Err(ReceiptParseError::MalformedJson(
                    "root JSON value must be an object".to_string(),
                ));
            }
        };
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err(ReceiptParseError::MalformedJson(format!(
                "trailing characters at byte {}",
                self.pos
            )));
        }
        Ok(obj)
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonVal, ReceiptParseError> {
        if depth > MAX_JSON_DEPTH {
            return Err(ReceiptParseError::MalformedJson(
                "JSON nesting depth exceeded".to_string(),
            ));
        }
        self.skip_ws();
        let b = self.peek().ok_or_else(|| {
            ReceiptParseError::MalformedJson("unexpected end of JSON input".to_string())
        })?;
        match b {
            b'{' => self.parse_object(depth + 1).map(JsonVal::Obj),
            b'[' => self.parse_array(depth + 1).map(JsonVal::Arr),
            b'"' => self.parse_string().map(JsonVal::Str),
            b't' => {
                self.expect_literal(b"true")?;
                Ok(JsonVal::Bool(true))
            }
            b'f' => {
                self.expect_literal(b"false")?;
                Ok(JsonVal::Bool(false))
            }
            b'n' => {
                self.expect_literal(b"null")?;
                Ok(JsonVal::Null)
            }
            b'-' | b'0'..=b'9' => self.parse_integer(),
            other => Err(ReceiptParseError::MalformedJson(format!(
                "unexpected byte `{}` at {}",
                other as char, self.pos
            ))),
        }
    }

    fn expect_literal(&mut self, lit: &[u8]) -> Result<(), ReceiptParseError> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(ReceiptParseError::MalformedJson(format!(
                "invalid literal at byte {}",
                self.pos
            )))
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<BTreeMap<String, JsonVal>, ReceiptParseError> {
        if self.bump() != Some(b'{') {
            return Err(ReceiptParseError::MalformedJson("expected `{`".to_string()));
        }
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.bump();
            return Ok(map);
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(ReceiptParseError::MalformedJson(format!(
                    "expected object string key at byte {}",
                    self.pos
                )));
            }
            let key = self.parse_string()?;
            if map.contains_key(&key) {
                return Err(ReceiptParseError::DuplicateKey(key));
            }
            self.skip_ws();
            if self.bump() != Some(b':') {
                return Err(ReceiptParseError::MalformedJson(format!(
                    "expected `:` after key `{}`",
                    key
                )));
            }
            let val = self.parse_value(depth)?;
            map.insert(key, val);
            self.skip_ws();
            match self.bump() {
                Some(b',') => {
                    self.skip_ws();
                    if self.peek() == Some(b'}') {
                        return Err(ReceiptParseError::MalformedJson(
                            "trailing comma in JSON object".to_string(),
                        ));
                    }
                }
                Some(b'}') => break,
                _ => {
                    return Err(ReceiptParseError::MalformedJson(format!(
                        "expected `,` or `}}` at byte {}",
                        self.pos
                    )));
                }
            }
        }
        Ok(map)
    }

    fn parse_array(&mut self, depth: usize) -> Result<Vec<JsonVal>, ReceiptParseError> {
        if self.bump() != Some(b'[') {
            return Err(ReceiptParseError::MalformedJson("expected `[`".to_string()));
        }
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.bump();
            return Ok(items);
        }
        loop {
            let val = self.parse_value(depth)?;
            items.push(val);
            self.skip_ws();
            match self.bump() {
                Some(b',') => {
                    self.skip_ws();
                    if self.peek() == Some(b']') {
                        return Err(ReceiptParseError::MalformedJson(
                            "trailing comma in JSON array".to_string(),
                        ));
                    }
                }
                Some(b']') => break,
                _ => {
                    return Err(ReceiptParseError::MalformedJson(format!(
                        "expected `,` or `]` at byte {}",
                        self.pos
                    )));
                }
            }
        }
        Ok(items)
    }

    fn parse_string(&mut self) -> Result<String, ReceiptParseError> {
        if self.bump() != Some(b'"') {
            return Err(ReceiptParseError::MalformedJson("expected `\"`".to_string()));
        }
        let mut out = String::new();
        loop {
            let b = self.peek().ok_or_else(|| {
                ReceiptParseError::MalformedJson("unterminated string".to_string())
            })?;
            if b == b'"' {
                self.bump();
                return Ok(out);
            }
            if b == b'\\' {
                self.bump();
                let esc = self.bump().ok_or_else(|| {
                    ReceiptParseError::MalformedJson("unterminated escape".to_string())
                })?;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                return Err(ReceiptParseError::MalformedJson(
                                    "unpaired high surrogate in JSON string".to_string(),
                                ));
                            }
                            self.pos += 2;
                            let low = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err(ReceiptParseError::MalformedJson(
                                    "invalid low surrogate in JSON string".to_string(),
                                ));
                            }
                            let cp = 0x10000
                                + (((u32::from(code) - 0xD800) << 10)
                                    | (u32::from(low) - 0xDC00));
                            let ch = char::from_u32(cp).ok_or_else(|| {
                                ReceiptParseError::MalformedJson("invalid unicode scalar".to_string())
                            })?;
                            out.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err(ReceiptParseError::MalformedJson(
                                "unpaired low surrogate in JSON string".to_string(),
                            ));
                        } else {
                            let ch = char::from_u32(u32::from(code)).ok_or_else(|| {
                                ReceiptParseError::MalformedJson("invalid unicode scalar".to_string())
                            })?;
                            out.push(ch);
                        }
                    }
                    other => {
                        return Err(ReceiptParseError::MalformedJson(format!(
                            "invalid escape `\\{}`",
                            other as char
                        )));
                    }
                }
            } else if b < 0x20 {
                return Err(ReceiptParseError::MalformedJson(
                    "unescaped control character in string".to_string(),
                ));
            } else {
                // Consume valid UTF-8 sequence starting at self.pos.
                let rest = core::str::from_utf8(&self.bytes[self.pos..]).map_err(|_| {
                    ReceiptParseError::MalformedJson("invalid UTF-8 in string".to_string())
                })?;
                let ch = rest.chars().next().ok_or_else(|| {
                    ReceiptParseError::MalformedJson("unexpected EOF in string".to_string())
                })?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, ReceiptParseError> {
        let slice = self.bytes.get(self.pos..self.pos + 4).ok_or_else(|| {
            ReceiptParseError::MalformedJson("truncated \\uXXXX escape".to_string())
        })?;
        let mut val: u16 = 0;
        for &b in slice {
            let nib = hex_nibble(b).ok_or_else(|| {
                ReceiptParseError::MalformedJson("invalid hex in \\uXXXX escape".to_string())
            })?;
            val = (val << 4) | u16::from(nib);
        }
        self.pos += 4;
        Ok(val)
    }

    fn parse_integer(&mut self) -> Result<JsonVal, ReceiptParseError> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            return Err(ReceiptParseError::MalformedJson(
                "negative numbers are not permitted".to_string(),
            ));
        }
        while let Some(&b) = self.bytes.get(self.pos) {
            if b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-') {
                self.pos += 1;
            } else {
                break;
            }
        }
        let slice = core::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| {
            ReceiptParseError::MalformedJson("invalid UTF-8 in number".to_string())
        })?;
        if slice.contains('.') || slice.contains('e') || slice.contains('E') {
            return Err(ReceiptParseError::FloatNotAllowed(slice.to_string()));
        }
        let n = parse_strict_u64_digits(slice).ok_or_else(|| {
            ReceiptParseError::MalformedJson(format!("invalid unsigned integer `{}`", slice))
        })?;
        Ok(JsonVal::Int(n))
    }
}

fn req_str<'a>(
    obj: &'a BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<&'a str, ReceiptParseError> {
    match obj.get(field) {
        None => Err(ReceiptParseError::MissingField(field)),
        Some(JsonVal::Str(s)) => Ok(s.as_str()),
        Some(_) => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "string",
        }),
    }
}

fn opt_nullable_str(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<Option<String>, ReceiptParseError> {
    match obj.get(field) {
        None | Some(JsonVal::Null) => Ok(None),
        Some(JsonVal::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "string or null",
        }),
    }
}

fn req_nullable_str(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<Option<String>, ReceiptParseError> {
    match obj.get(field) {
        None => Err(ReceiptParseError::MissingField(field)),
        Some(JsonVal::Null) => Ok(None),
        Some(JsonVal::Str(s)) => Ok(Some(s.clone())),
        Some(_) => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "string or null",
        }),
    }
}

fn req_bool(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<bool, ReceiptParseError> {
    match obj.get(field) {
        None => Err(ReceiptParseError::MissingField(field)),
        Some(JsonVal::Bool(b)) => Ok(*b),
        Some(_) => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "boolean",
        }),
    }
}

fn req_u64(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<u64, ReceiptParseError> {
    match obj.get(field) {
        None => Err(ReceiptParseError::MissingField(field)),
        Some(JsonVal::Int(n)) => Ok(*n),
        Some(_) => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "unsigned integer",
        }),
    }
}

fn req_str_array(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<Vec<String>, ReceiptParseError> {
    match obj.get(field) {
        None => Err(ReceiptParseError::MissingField(field)),
        Some(JsonVal::Arr(items)) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                match item {
                    JsonVal::Str(s) => out.push(s.clone()),
                    _ => {
                        return Err(ReceiptParseError::InvalidFieldType {
                            field,
                            expected: "array of strings",
                        });
                    }
                }
            }
            Ok(out)
        }
        Some(_) => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "array of strings",
        }),
    }
}

/// Parse an empirical receipt JSON payload (`"EBS-SNOW-CRAB-V1-BALANCE-REJECTION"` or `"m0-receipt/v1"`).
pub fn parse_receipt_json(raw: &str) -> Result<ParsedReceipt, ReceiptParseError> {
    let mut parser = JsonParser::new(raw);
    let obj = parser.parse_root_object()?;
    let schema = req_str(&obj, "schema")?.to_string();
    let raw_digest = Sha256::digest(raw.as_bytes());

    match schema.as_str() {
        "EBS-SNOW-CRAB-V1-BALANCE-REJECTION" => {
            let closed_rejected = req_bool(&obj, "closed_bay_balance_rejected")?;
            let phase1_status = req_str(&obj, "phase1_status")?.to_string();
            let ratio_str = req_str(&obj, "loss_to_harvest_ratio_exact")?;
            let (residual_num, residual_den) = parse_exact_rational(ratio_str)?;
            let observed_drop = req_u64(&obj, "observed_drop_million_lbs")?;

            // Validate optional exact rational fields if present so corrupted fields fail closed.
            for exact_field in [
                "cumulative_harvest_exact",
                "non_harvest_drop_exact",
                "non_harvest_share_exact",
            ] {
                if let Some(s) = opt_nullable_str(&obj, exact_field)? {
                    let _ = parse_exact_rational(&s)?;
                }
            }

            let item_name = opt_nullable_str(&obj, "item_name")?;
            let premise = opt_nullable_str(&obj, "formal_premise_tested")?;

            let receipt = match (closed_rejected, phase1_status.as_str()) {
                (true, "PREMISE_REJECTED_VERIFIED") => {
                    let note = match premise {
                        Some(p) if !p.is_empty() => format!(
                            "{}: {} (ratio {}/{}, drop {}M lbs)",
                            phase1_status, p, residual_num, residual_den, observed_drop
                        ),
                        _ => format!(
                            "{} (ratio {}/{}, drop {}M lbs)",
                            phase1_status, residual_num, residual_den, observed_drop
                        ),
                    };
                    EmpiricalReceipt::Refuted {
                        residual_num,
                        residual_den,
                        threshold_num: 1,
                        threshold_den: 1,
                        note,
                    }
                }
                (false, "VERIFIED") => EmpiricalReceipt::Verified { digest: raw_digest },
                _ => {
                    return Err(ReceiptParseError::InconsistentStatus(format!(
                        "closed_bay_balance_rejected={} inconsistent with phase1_status={}",
                        closed_rejected, phase1_status
                    )));
                }
            };

            Ok(ParsedReceipt {
                schema,
                item_name,
                raw_digest,
                receipt,
                ratio_exact: Some((residual_num, residual_den)),
                observed_drop_million_lbs: Some(observed_drop),
                phase1_status: Some(phase1_status),
            })
        }
        "m0-receipt/v1" => {
            let status = req_str(&obj, "status")?;
            let item_name = opt_nullable_str(&obj, "item_name")?;
            let digest_opt = opt_nullable_str(&obj, "digest_hex")?
                .map(|s| parse_hex_32(&s))
                .transpose()?;
            let expected_opt = opt_nullable_str(&obj, "expected_digest_hex")?
                .map(|s| parse_hex_32(&s))
                .transpose()?;
            let residual_opt = opt_nullable_str(&obj, "residual_exact")?
                .map(|s| parse_exact_rational(&s))
                .transpose()?;
            let threshold_opt = opt_nullable_str(&obj, "threshold_exact")?
                .map(|s| parse_exact_rational(&s))
                .transpose()?;
            let note_opt = opt_nullable_str(&obj, "note")?;

            let receipt = match status {
                "verified" => {
                    let digest = digest_opt.unwrap_or(raw_digest);
                    if let Some(exp) = expected_opt {
                        if exp != digest {
                            return Err(ReceiptParseError::InconsistentStatus(
                                "verified receipt has expected_digest_hex != digest".to_string(),
                            ));
                        }
                    }
                    if residual_opt.is_some() {
                        return Err(ReceiptParseError::InconsistentStatus(
                            "verified receipt cannot carry residual_exact".to_string(),
                        ));
                    }
                    EmpiricalReceipt::Verified { digest }
                }
                "stale" => {
                    let expected_digest =
                        expected_opt.ok_or(ReceiptParseError::MissingField("expected_digest_hex"))?;
                    let actual_digest = digest_opt.unwrap_or(raw_digest);
                    if expected_digest == actual_digest {
                        return Err(ReceiptParseError::InconsistentStatus(
                            "stale receipt has expected_digest == actual_digest".to_string(),
                        ));
                    }
                    EmpiricalReceipt::Stale {
                        expected_digest,
                        actual_digest,
                    }
                }
                "refuted" => {
                    let (residual_num, residual_den) =
                        residual_opt.ok_or(ReceiptParseError::MissingField("residual_exact"))?;
                    let (threshold_num, threshold_den) = threshold_opt.unwrap_or((1, 1));
                    let note = note_opt.unwrap_or_else(|| "refuted".to_string());
                    EmpiricalReceipt::Refuted {
                        residual_num,
                        residual_den,
                        threshold_num,
                        threshold_den,
                        note,
                    }
                }
                other => {
                    return Err(ReceiptParseError::InconsistentStatus(format!(
                        "unknown m0-receipt/v1 status `{}`",
                        other
                    )));
                }
            };

            Ok(ParsedReceipt {
                schema,
                item_name,
                raw_digest,
                receipt,
                ratio_exact: residual_opt,
                observed_drop_million_lbs: None,
                phase1_status: Some(status.to_string()),
            })
        }
        other => Err(ReceiptParseError::UnknownSchema(other.to_string())),
    }
}

/// Parse an untrusted `"m0-quad-draft/v1"` JSON payload emitted by `mirror/m0_draft_bridge.py`.
pub fn parse_quad_draft_json(raw: &str) -> Result<QuadDraft, ReceiptParseError> {
    let mut parser = JsonParser::new(raw);
    let obj = parser.parse_root_object()?;
    let schema = req_str(&obj, "schema")?.to_string();
    if schema != "m0-quad-draft/v1" {
        return Err(ReceiptParseError::UnknownSchema(schema));
    }
    let untrusted_source = req_bool(&obj, "untrusted_source")?;
    if !untrusted_source {
        return Err(ReceiptParseError::InconsistentStatus(
            "m0-quad-draft/v1 requires untrusted_source == true".to_string(),
        ));
    }
    let cover = req_nullable_str(&obj, "cover")?;
    let token = req_nullable_str(&obj, "token")?.unwrap_or_default();
    let prior0 = req_nullable_str(&obj, "prior0")?;
    let alt = req_nullable_str(&obj, "alt")?;
    let missing_keys = req_str_array(&obj, "missing_keys")?;
    let ready_for_s1 = req_bool(&obj, "ready_for_s1")?;

    if ready_for_s1 && !missing_keys.is_empty() {
        return Err(ReceiptParseError::InconsistentStatus(
            "ready_for_s1 == true is inconsistent with non-empty missing_keys".to_string(),
        ));
    }

    Ok(QuadDraft {
        schema,
        untrusted_source,
        cover,
        token,
        prior0,
        alt,
        missing_keys,
        ready_for_s1,
    })
}
