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

use daoli_wen_skin::Skin;
use daoli_wen_ti::sha256::Sha256;

use crate::evolve::EvolutionProposal;
use crate::reality::{
    ActualState, DomainOp, DomainRule, DomainSpec, DomainVal, DomainWitness, EmpiricalReceipt,
};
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

/// Encode a 32-byte digest as 64 lowercase hex characters.
pub fn hex32_lower(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Append a JSON-escaped string (with surrounding quotes) to `out`.
pub fn push_json_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{0008}' => out.push_str("\\b"),
            '\u{000C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let code = c as u32;
                let _ = core::fmt::Write::write_fmt(out, format_args!("\\u{:04x}", code));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

// ---------------------------------------------------------------------------
// Pure no_std strict JSON reader (zero floats, duplicate keys rejected)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum JsonVal {
    Null,
    Bool(bool),
    Int(u64),
    NegInt(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

pub(crate) struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    pub(crate) fn new(raw: &'a str) -> Self {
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

    pub(crate) fn parse_root_object(&mut self) -> Result<BTreeMap<String, JsonVal>, ReceiptParseError> {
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
        if let Some(rest) = slice.strip_prefix('-') {
            if rest.is_empty()
                || rest == "0"
                || (rest.len() > 1 && rest.starts_with('0'))
                || !rest.bytes().all(|b| b.is_ascii_digit())
            {
                return Err(ReceiptParseError::MalformedJson(format!(
                    "invalid signed integer `{}`",
                    slice
                )));
            }
            let n = slice.parse::<i64>().map_err(|_| {
                ReceiptParseError::MalformedJson(format!("signed integer out of i64 range `{}`", slice))
            })?;
            Ok(JsonVal::NegInt(n))
        } else {
            let n = parse_strict_u64_digits(slice).ok_or_else(|| {
                ReceiptParseError::MalformedJson(format!("invalid unsigned integer `{}`", slice))
            })?;
            Ok(JsonVal::Int(n))
        }
    }
}

pub(crate) fn req_str<'a>(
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

pub(crate) fn opt_nullable_str(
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

pub(crate) fn req_nullable_str(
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

pub(crate) fn req_bool(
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

pub(crate) fn req_u64(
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

pub(crate) fn req_obj<'a>(
    obj: &'a BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<&'a BTreeMap<String, JsonVal>, ReceiptParseError> {
    match obj.get(field) {
        None => Err(ReceiptParseError::MissingField(field)),
        Some(JsonVal::Obj(map)) => Ok(map),
        Some(_) => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "object",
        }),
    }
}

pub(crate) fn req_arr<'a>(
    obj: &'a BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<&'a [JsonVal], ReceiptParseError> {
    match obj.get(field) {
        None => Err(ReceiptParseError::MissingField(field)),
        Some(JsonVal::Arr(items)) => Ok(items.as_slice()),
        Some(_) => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "array",
        }),
    }
}

pub(crate) fn req_str_array(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<Vec<String>, ReceiptParseError> {
    let items = req_arr(obj, field)?;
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

pub(crate) fn opt_str_array(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<Vec<String>, ReceiptParseError> {
    match obj.get(field) {
        None | Some(JsonVal::Null) => Ok(Vec::new()),
        Some(_) => req_str_array(obj, field),
    }
}

fn parse_i64_val(val: &JsonVal, field: &'static str) -> Result<i64, ReceiptParseError> {
    match val {
        JsonVal::Int(n) => i64::try_from(*n).map_err(|_| ReceiptParseError::InvalidFieldValue {
            field,
            detail: format!("integer `{}` overflows i64", n),
        }),
        JsonVal::NegInt(n) => Ok(*n),
        _ => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "signed i64 integer",
        }),
    }
}

fn parse_domain_val(val: &JsonVal, field: &'static str) -> Result<DomainVal, ReceiptParseError> {
    match val {
        JsonVal::Bool(b) => Ok(DomainVal::Bool(*b)),
        JsonVal::Int(_) | JsonVal::NegInt(_) => Ok(DomainVal::Int(parse_i64_val(val, field)?)),
        _ => Err(ReceiptParseError::InvalidFieldType {
            field,
            expected: "signed i64 integer or boolean",
        }),
    }
}

fn parse_actual_state_obj(
    map: &BTreeMap<String, JsonVal>,
) -> Result<ActualState, ReceiptParseError> {
    let mut out = BTreeMap::new();
    for (k, v) in map {
        if k.trim().is_empty() {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "state_key",
                detail: "state key must not be empty".to_string(),
            });
        }
        out.insert(k.clone(), parse_domain_val(v, "state_value")?);
    }
    Ok(ActualState(out))
}

pub(crate) fn parse_skin_str(raw: &str, field: &'static str) -> Result<Skin, ReceiptParseError> {
    match raw {
        "zh" => Ok(Skin::Zh),
        "en" => Ok(Skin::En),
        other => Err(ReceiptParseError::InvalidFieldValue {
            field,
            detail: format!("expected `zh` or `en`, got `{}`", other),
        }),
    }
}

/// Parse an empirical receipt JSON payload (`"EBS-SNOW-CRAB-V1-BALANCE-REJECTION"` or `"m0-receipt/v1"`).
pub fn parse_receipt_json(raw: &str) -> Result<ParsedReceipt, ReceiptParseError> {
    let mut parser = JsonParser::new(raw);
    let obj = parser.parse_root_object()?;
    let raw_digest = Sha256::digest(raw.as_bytes());
    parse_receipt_obj(&obj, raw_digest)
}

fn parse_receipt_obj(
    obj: &BTreeMap<String, JsonVal>,
    raw_digest: [u8; 32],
) -> Result<ParsedReceipt, ReceiptParseError> {
    let schema = req_str(obj, "schema")?.to_string();

    match schema.as_str() {
        "EBS-SNOW-CRAB-V1-BALANCE-REJECTION" => {
            let closed_rejected = req_bool(obj, "closed_bay_balance_rejected")?;
            let phase1_status = req_str(obj, "phase1_status")?.to_string();
            let ratio_str = req_str(obj, "loss_to_harvest_ratio_exact")?;
            let (residual_num, residual_den) = parse_exact_rational(ratio_str)?;
            let observed_drop = req_u64(obj, "observed_drop_million_lbs")?;

            // Validate optional exact rational fields if present so corrupted fields fail closed.
            for exact_field in [
                "cumulative_harvest_exact",
                "non_harvest_drop_exact",
                "non_harvest_share_exact",
            ] {
                if let Some(s) = opt_nullable_str(obj, exact_field)? {
                    let _ = parse_exact_rational(&s)?;
                }
            }

            let item_name = opt_nullable_str(obj, "item_name")?;
            let premise = opt_nullable_str(obj, "formal_premise_tested")?;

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
            let status = req_str(obj, "status")?;
            let item_name = opt_nullable_str(obj, "item_name")?;
            let digest_opt = opt_nullable_str(obj, "digest_hex")?
                .map(|s| parse_hex_32(&s))
                .transpose()?;
            let expected_opt = opt_nullable_str(obj, "expected_digest_hex")?
                .map(|s| parse_hex_32(&s))
                .transpose()?;
            let residual_opt = opt_nullable_str(obj, "residual_exact")?
                .map(|s| parse_exact_rational(&s))
                .transpose()?;
            let threshold_opt = opt_nullable_str(obj, "threshold_exact")?
                .map(|s| parse_exact_rational(&s))
                .transpose()?;
            let note_opt = opt_nullable_str(obj, "note")?;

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

/// External domain bundle parsed from `"m0-domain-bundle/v1"` JSON (`actual_state ∈ D`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainBundle {
    pub schema: String,
    pub domain: DomainSpec,
    pub actual_state: ActualState,
    pub witness: DomainWitness,
    pub raw_digest: [u8; 32],
}

/// Parse and digest-verify an `"m0-domain-bundle/v1"` JSON payload (strict `i64` & `bool` only).
pub fn parse_domain_bundle_json(raw: &str) -> Result<DomainBundle, ReceiptParseError> {
    let mut parser = JsonParser::new(raw);
    let obj = parser.parse_root_object()?;
    let schema = req_str(&obj, "schema")?.to_string();
    if schema != "m0-domain-bundle/v1" {
        return Err(ReceiptParseError::UnknownSchema(schema));
    }
    let raw_digest = Sha256::digest(raw.as_bytes());
    let domain_id = req_str(&obj, "domain_id")?.to_string();
    if domain_id.trim().is_empty() {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "domain_id",
            detail: "domain_id must not be empty".to_string(),
        });
    }

    let raw_rules = req_arr(&obj, "rules")?;
    let mut rules = Vec::with_capacity(raw_rules.len());
    for entry in raw_rules {
        let JsonVal::Obj(rule_obj) = entry else {
            return Err(ReceiptParseError::InvalidFieldType {
                field: "rules",
                expected: "array of rule objects",
            });
        };
        let field = req_str(rule_obj, "field")?.to_string();
        if field.trim().is_empty() {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "field",
                detail: "rule field must not be empty".to_string(),
            });
        }
        let op_str = req_str(rule_obj, "op")?;
        let (op, value) = match op_str {
            "eq" | "gt" | "ge" | "le" => {
                if matches!(rule_obj.get("rhs_field"), Some(v) if *v != JsonVal::Null) {
                    return Err(ReceiptParseError::InconsistentStatus(format!(
                        "scalar op `{}` cannot carry rhs_field",
                        op_str
                    )));
                }
                let raw_val = rule_obj
                    .get("value")
                    .ok_or(ReceiptParseError::MissingField("value"))?;
                let dv = if op_str == "eq" {
                    parse_domain_val(raw_val, "value")?
                } else {
                    DomainVal::Int(parse_i64_val(raw_val, "value")?)
                };
                let op = match op_str {
                    "eq" => DomainOp::Eq,
                    "gt" => DomainOp::Gt,
                    "ge" => DomainOp::Ge,
                    _ => DomainOp::Le,
                };
                (op, Some(dv))
            }
            "ge_field" | "le_field" => {
                if matches!(rule_obj.get("value"), Some(v) if *v != JsonVal::Null) {
                    return Err(ReceiptParseError::InconsistentStatus(format!(
                        "field op `{}` cannot carry value",
                        op_str
                    )));
                }
                let rhs = req_str(rule_obj, "rhs_field")?.to_string();
                if rhs.trim().is_empty() {
                    return Err(ReceiptParseError::InvalidFieldValue {
                        field: "rhs_field",
                        detail: "rhs_field must not be empty".to_string(),
                    });
                }
                let op = if op_str == "ge_field" {
                    DomainOp::GeField(rhs)
                } else {
                    DomainOp::LeField(rhs)
                };
                (op, None)
            }
            other => {
                return Err(ReceiptParseError::InvalidFieldValue {
                    field: "op",
                    detail: format!("unknown domain op `{}`", other),
                });
            }
        };
        rules.push(DomainRule { field, op, value });
    }

    let non_empty_witness = parse_actual_state_obj(req_obj(&obj, "non_empty_witness")?)?;
    let actual_state = parse_actual_state_obj(req_obj(&obj, "actual_state")?)?;

    let domain = DomainSpec {
        domain_id,
        rules,
        non_empty_witness,
    };

    let computed_domain_digest = domain.digest();
    let computed_state_digest = actual_state.digest();

    let domain_digest = match opt_nullable_str(&obj, "domain_digest_hex")? {
        None => computed_domain_digest,
        Some(hex) => {
            let parsed = parse_hex_32(&hex)?;
            if parsed != computed_domain_digest {
                return Err(ReceiptParseError::InconsistentStatus(format!(
                    "domain_digest_hex mismatch: expected {}, got {}",
                    hex32_lower(&computed_domain_digest),
                    hex32_lower(&parsed)
                )));
            }
            parsed
        }
    };
    let actual_state_digest = match opt_nullable_str(&obj, "actual_state_digest_hex")? {
        None => computed_state_digest,
        Some(hex) => {
            let parsed = parse_hex_32(&hex)?;
            if parsed != computed_state_digest {
                return Err(ReceiptParseError::InconsistentStatus(format!(
                    "actual_state_digest_hex mismatch: expected {}, got {}",
                    hex32_lower(&computed_state_digest),
                    hex32_lower(&parsed)
                )));
            }
            parsed
        }
    };

    Ok(DomainBundle {
        schema,
        domain,
        actual_state,
        witness: DomainWitness {
            domain_digest,
            actual_state_digest,
        },
        raw_digest,
    })
}

/// Untrusted evolution proposal parsed from `"m0-evolution-proposal/v1"` JSON.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedEvolutionProposal {
    pub schema: String,
    pub untrusted_source: bool,
    pub superseded_law_name: String,
    pub new_law_name: String,
    pub new_split_at: usize,
    pub new_posit_names: Vec<String>,
    pub evolved_wenz_path: Option<String>,
    pub evolved_wenz_source: Option<String>,
    pub skin: Skin,
    pub verified_receipts: Vec<(String, EmpiricalReceipt)>,
    pub dropped_keys: Vec<String>,
    pub recovered_keys: Vec<String>,
    pub explicit_collision_reason: Option<String>,
    pub mdl_before: u64,
    pub mdl_after: u64,
    pub reuse_count: u64,
    pub raw_digest: [u8; 32],
}

impl ParsedEvolutionProposal {
    /// Materialize a `no_std` [`EvolutionProposal`] using the inline or host-resolved `.wenz` source.
    pub fn into_evolution_proposal(self, resolved_wenz_source: String) -> EvolutionProposal {
        EvolutionProposal {
            superseded_law_name: self.superseded_law_name,
            new_law_name: self.new_law_name,
            new_split_at: self.new_split_at,
            new_posit_names: self.new_posit_names,
            evolved_wenz_source: resolved_wenz_source,
            skin: self.skin,
            verified_receipts: self.verified_receipts,
            recovered_keys: self.recovered_keys,
            explicit_collision_reason: self.explicit_collision_reason,
            mdl_before: self.mdl_before,
            mdl_after: self.mdl_after,
            reuse_count: self.reuse_count,
        }
    }
}

/// Parse an untrusted `"m0-evolution-proposal/v1"` JSON payload.
pub fn parse_evolution_proposal_json(
    raw: &str,
) -> Result<ParsedEvolutionProposal, ReceiptParseError> {
    let mut parser = JsonParser::new(raw);
    let obj = parser.parse_root_object()?;
    let schema = req_str(&obj, "schema")?.to_string();
    if schema != "m0-evolution-proposal/v1" {
        return Err(ReceiptParseError::UnknownSchema(schema));
    }
    let raw_digest = Sha256::digest(raw.as_bytes());
    let untrusted_source = req_bool(&obj, "untrusted_source")?;
    if !untrusted_source {
        return Err(ReceiptParseError::InconsistentStatus(
            "m0-evolution-proposal/v1 requires untrusted_source == true".to_string(),
        ));
    }

    let superseded_law_name = req_str(&obj, "superseded_law_name")?.to_string();
    if superseded_law_name.trim().is_empty() {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "superseded_law_name",
            detail: "must not be empty".to_string(),
        });
    }
    let new_law_name = req_str(&obj, "new_law_name")?.to_string();
    if new_law_name.trim().is_empty() {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "new_law_name",
            detail: "must not be empty".to_string(),
        });
    }
    let split_u64 = req_u64(&obj, "new_split_at")?;
    let new_split_at = usize::try_from(split_u64).map_err(|_| {
        ReceiptParseError::InvalidFieldValue {
            field: "new_split_at",
            detail: "new_split_at overflows usize".to_string(),
        }
    })?;
    let new_posit_names = req_str_array(&obj, "new_posit_names")?;
    for p in &new_posit_names {
        if p.trim().is_empty() {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "new_posit_names",
                detail: "posit name must not be empty".to_string(),
            });
        }
    }

    let evolved_wenz_path = opt_nullable_str(&obj, "evolved_wenz_path")?;
    if matches!(&evolved_wenz_path, Some(s) if s.trim().is_empty()) {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "evolved_wenz_path",
            detail: "must be non-empty when non-null".to_string(),
        });
    }
    let evolved_wenz_source = opt_nullable_str(&obj, "evolved_wenz_source")?;
    if matches!(&evolved_wenz_source, Some(s) if s.trim().is_empty()) {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "evolved_wenz_source",
            detail: "must be non-empty when non-null".to_string(),
        });
    }
    if evolved_wenz_path.is_some() == evolved_wenz_source.is_some() {
        return Err(ReceiptParseError::InconsistentStatus(
            "exactly one of evolved_wenz_path or evolved_wenz_source must be non-null and non-empty"
                .to_string(),
        ));
    }

    let skin = parse_skin_str(req_str(&obj, "skin")?, "skin")?;

    let raw_receipts = req_arr(&obj, "verified_receipts")?;
    let mut verified_receipts = Vec::with_capacity(raw_receipts.len());
    for entry in raw_receipts {
        let JsonVal::Obj(entry_obj) = entry else {
            return Err(ReceiptParseError::InvalidFieldType {
                field: "verified_receipts",
                expected: "array of {item_name, receipt} objects",
            });
        };
        let item_name = req_str(entry_obj, "item_name")?.to_string();
        if item_name.trim().is_empty() {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "item_name",
                detail: "verified_receipts item_name must not be empty".to_string(),
            });
        }
        let receipt_obj = req_obj(entry_obj, "receipt")?;
        let parsed = parse_receipt_obj(receipt_obj, raw_digest)?;
        if parsed.schema != "m0-receipt/v1" {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "receipt",
                detail: format!("expected m0-receipt/v1, got `{}`", parsed.schema),
            });
        }
        if let Some(inner_name) = &parsed.item_name {
            if inner_name != &item_name {
                return Err(ReceiptParseError::InconsistentStatus(format!(
                    "verified_receipts item_name `{}` mismatches receipt.item_name `{}`",
                    item_name, inner_name
                )));
            }
        }
        verified_receipts.push((item_name, parsed.receipt));
    }

    let dropped_keys = opt_str_array(&obj, "dropped_keys")?;
    for k in &dropped_keys {
        if k.trim().is_empty() {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "dropped_keys",
                detail: "dropped key must not be empty".to_string(),
            });
        }
    }
    let recovered_keys = opt_str_array(&obj, "recovered_keys")?;
    let explicit_collision_reason = opt_nullable_str(&obj, "explicit_collision_reason")?;
    let mdl_before = req_u64(&obj, "mdl_before")?;
    let mdl_after = req_u64(&obj, "mdl_after")?;
    let reuse_count = req_u64(&obj, "reuse_count")?;

    Ok(ParsedEvolutionProposal {
        schema,
        untrusted_source,
        superseded_law_name,
        new_law_name,
        new_split_at,
        new_posit_names,
        evolved_wenz_path,
        evolved_wenz_source,
        skin,
        verified_receipts,
        dropped_keys,
        recovered_keys,
        explicit_collision_reason,
        mdl_before,
        mdl_after,
        reuse_count,
        raw_digest,
    })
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

/// Patch specification parsed from `"m0-cover-check/v1"`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverCheckPatchSpec {
    pub id: String,
    pub start: usize,
    pub end: usize,
    pub bindings: BTreeMap<String, String>,
}

/// ScopedChart operation parsed from `"m0-cover-check/v1"`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoverChartOp {
    Push {
        label: String,
    },
    Assign {
        key: String,
        value: String,
    },
    Seal {
        retained: Vec<String>,
        dropped: Vec<String>,
    },
    Rollback,
}

/// Full `"m0-cover-check/v1"` CLI/workbench request payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverCheckSpec {
    pub schema: String,
    pub patches: Vec<CoverCheckPatchSpec>,
    pub chart_ops: Vec<CoverChartOp>,
}

/// Parse an `"m0-cover-check/v1"` JSON payload (strict zero-float).
pub fn parse_cover_check_json(raw: &str) -> Result<CoverCheckSpec, ReceiptParseError> {
    let mut parser = JsonParser::new(raw);
    let obj = parser.parse_root_object()?;
    let schema = req_str(&obj, "schema")?.to_string();
    if schema != "m0-cover-check/v1" {
        return Err(ReceiptParseError::UnknownSchema(schema));
    }

    let raw_patches = req_arr(&obj, "patches")?;
    let mut patches = Vec::with_capacity(raw_patches.len());
    for (idx, entry) in raw_patches.iter().enumerate() {
        let JsonVal::Obj(m) = entry else {
            return Err(ReceiptParseError::InvalidFieldType {
                field: "patches",
                expected: "array of patch objects",
            });
        };
        let id = opt_nullable_str(m, "id")?.unwrap_or_else(|| format!("P{idx}"));
        let start_u64 = req_u64(m, "start")?;
        let end_u64 = req_u64(m, "end")?;
        let start = usize::try_from(start_u64).map_err(|_| ReceiptParseError::InvalidFieldValue {
            field: "start",
            detail: "start overflows usize".to_string(),
        })?;
        let end = usize::try_from(end_u64).map_err(|_| ReceiptParseError::InvalidFieldValue {
            field: "end",
            detail: "end overflows usize".to_string(),
        })?;
        let mut bindings = BTreeMap::new();
        if let Some(JsonVal::Obj(bmap)) = m.get("bindings") {
            for (k, v) in bmap {
                let JsonVal::Str(vs) = v else {
                    return Err(ReceiptParseError::InvalidFieldType {
                        field: "bindings",
                        expected: "object mapping strings to strings",
                    });
                };
                bindings.insert(k.clone(), vs.clone());
            }
        } else {
            let key = req_str(m, "key")?.to_string();
            let value = req_str(m, "value")?.to_string();
            bindings.insert(key, value);
        }
        patches.push(CoverCheckPatchSpec {
            id,
            start,
            end,
            bindings,
        });
    }

    let chart_ops = match obj.get("chart_ops") {
        None | Some(JsonVal::Null) => Vec::new(),
        Some(_) => {
            let raw_ops = req_arr(&obj, "chart_ops")?;
            let mut ops = Vec::with_capacity(raw_ops.len());
            for entry in raw_ops {
                let JsonVal::Obj(m) = entry else {
                    return Err(ReceiptParseError::InvalidFieldType {
                        field: "chart_ops",
                        expected: "array of chart_op objects",
                    });
                };
                let op = req_str(m, "op")?;
                match op {
                    "push" => {
                        let label = opt_nullable_str(m, "label")?.unwrap_or_else(|| "frame".to_string());
                        ops.push(CoverChartOp::Push { label });
                    }
                    "assign" => {
                        let key = req_str(m, "key")?.to_string();
                        let value = req_str(m, "value")?.to_string();
                        ops.push(CoverChartOp::Assign { key, value });
                    }
                    "seal" => {
                        let retained = opt_str_array(m, "retained")?;
                        let dropped = opt_str_array(m, "dropped")?;
                        ops.push(CoverChartOp::Seal { retained, dropped });
                    }
                    "rollback" => ops.push(CoverChartOp::Rollback),
                    other => {
                        return Err(ReceiptParseError::InvalidFieldValue {
                            field: "op",
                            detail: format!("unknown chart_op `{other}`"),
                        });
                    }
                }
            }
            ops
        }
    };

    Ok(CoverCheckSpec {
        schema,
        patches,
        chart_ops,
    })
}

/// Finite transition environment parsed from `"m0-genesis-env/v1"`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenesisEnvSpec {
    pub schema: String,
    pub actions: Vec<String>,
    pub states: Vec<String>,
    pub init_a: usize,
    pub init_b: usize,
    pub transitions: Vec<(usize, String, usize)>,
    pub obs: Vec<(usize, String)>,
    pub halted_obs: Vec<String>,
    pub prior_incidents: Vec<(usize, usize)>,
    pub max_depth: usize,
    pub k_reuse: u64,
}

fn parse_state_idx(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
    state_count: usize,
) -> Result<usize, ReceiptParseError> {
    let raw = req_u64(obj, field)?;
    let idx = usize::try_from(raw).map_err(|_| ReceiptParseError::InvalidFieldValue {
        field,
        detail: "state index overflows usize".to_string(),
    })?;
    if idx >= state_count {
        return Err(ReceiptParseError::InvalidFieldValue {
            field,
            detail: format!("state index {idx} out of bounds (states={state_count})"),
        });
    }
    Ok(idx)
}

/// Parse an `"m0-genesis-env/v1"` JSON payload (strict zero-float).
pub fn parse_genesis_env_json(raw: &str) -> Result<GenesisEnvSpec, ReceiptParseError> {
    let mut parser = JsonParser::new(raw);
    let obj = parser.parse_root_object()?;
    let schema = req_str(&obj, "schema")?.to_string();
    if schema != "m0-genesis-env/v1" {
        return Err(ReceiptParseError::UnknownSchema(schema));
    }
    let actions = req_str_array(&obj, "actions")?;
    for a in &actions {
        if a.is_empty() {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "actions",
                detail: "action name must not be empty".to_string(),
            });
        }
    }
    let states = req_str_array(&obj, "states")?;
    if states.is_empty() {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "states",
            detail: "states must not be empty".to_string(),
        });
    }
    let n_states = states.len();
    let init_a = parse_state_idx(&obj, "init_a", n_states)?;
    let init_b = parse_state_idx(&obj, "init_b", n_states)?;

    let raw_trans = req_arr(&obj, "transitions")?;
    let mut transitions = Vec::with_capacity(raw_trans.len());
    for entry in raw_trans {
        let JsonVal::Obj(m) = entry else {
            return Err(ReceiptParseError::InvalidFieldType {
                field: "transitions",
                expected: "array of {state, action, next} objects",
            });
        };
        let state = parse_state_idx(m, "state", n_states)?;
        let action = req_str(m, "action")?.to_string();
        if !actions.iter().any(|a| a == &action) {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "action",
                detail: format!("transition action `{action}` not declared in actions"),
            });
        }
        let next = parse_state_idx(m, "next", n_states)?;
        transitions.push((state, action, next));
    }

    let raw_obs = req_arr(&obj, "obs")?;
    let mut obs = Vec::with_capacity(raw_obs.len());
    for entry in raw_obs {
        let JsonVal::Obj(m) = entry else {
            return Err(ReceiptParseError::InvalidFieldType {
                field: "obs",
                expected: "array of {state, label} objects",
            });
        };
        let state = parse_state_idx(m, "state", n_states)?;
        let label = req_str(m, "label")?.to_string();
        obs.push((state, label));
    }

    let halted_obs = req_str_array(&obj, "halted_obs")?;

    let prior_incidents = match obj.get("prior_incidents") {
        None | Some(JsonVal::Null) => Vec::new(),
        Some(_) => {
            let raw_priors = req_arr(&obj, "prior_incidents")?;
            let mut priors = Vec::with_capacity(raw_priors.len());
            for entry in raw_priors {
                let JsonVal::Obj(m) = entry else {
                    return Err(ReceiptParseError::InvalidFieldType {
                        field: "prior_incidents",
                        expected: "array of {init_a, init_b} objects",
                    });
                };
                let pa = parse_state_idx(m, "init_a", n_states)?;
                let pb = parse_state_idx(m, "init_b", n_states)?;
                priors.push((pa, pb));
            }
            priors
        }
    };

    let max_depth_u64 = match obj.get("max_depth") {
        None | Some(JsonVal::Null) => 3,
        Some(_) => req_u64(&obj, "max_depth")?,
    };
    let max_depth =
        usize::try_from(max_depth_u64).map_err(|_| ReceiptParseError::InvalidFieldValue {
            field: "max_depth",
            detail: "max_depth overflows usize".to_string(),
        })?;

    let k_reuse = match obj.get("k_reuse") {
        None | Some(JsonVal::Null) => 3,
        Some(_) => req_u64(&obj, "k_reuse")?,
    };

    Ok(GenesisEnvSpec {
        schema,
        actions,
        states,
        init_a,
        init_b,
        transitions,
        obs,
        halted_obs,
        prior_incidents,
        max_depth,
        k_reuse,
    })
}

// ---------------------------------------------------------------------------
// `"wen-dong-audit-request/v1"` strict zero-float request parser
// ---------------------------------------------------------------------------

/// Law inspection and optional premise-ablation refutation (`悖`) spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DongAuditLawSpec {
    pub law: String,
    pub drop_idx: Option<usize>,
    pub inline_interior: bool,
    pub counter_item: Option<String>,
}

/// Kernel-checked opposing-witness fiber split (`缺`) spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DongAuditKernelSplitSpec {
    pub claim_item: Option<String>,
    pub claim_law: Option<String>,
    pub claim_drop_idx: Option<usize>,
    pub context_len: usize,
    pub pos_item: String,
    pub neg_item: String,
}

/// One finite world observation trace for coarsest `验` probe extraction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DongAuditWorldTrace {
    pub id: String,
    pub window_obs: Vec<String>,
    pub features: Vec<(String, String)>,
    pub safe: bool,
}

/// Irreversible deadline evaluation spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DongAuditDeadlineSpec {
    Undeclared {
        current_step: usize,
    },
    Declared {
        last_safe_step: usize,
        irreversible_action: String,
        current_step: usize,
    },
}

/// Fiber split (`缺`), coarsest `验` probe, and deadline audit spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DongAuditFiberSplitSpec {
    pub kernel_split: Option<DongAuditKernelSplitSpec>,
    pub worlds: Vec<DongAuditWorldTrace>,
    pub deadline: Option<DongAuditDeadlineSpec>,
}

/// Candidate entry for the three-layer Pareto frontier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DongAuditFrontierCandidate {
    pub label: String,
    pub item_name: Option<String>,
    pub wall_bits: Option<u8>,
    pub missing_obligations: usize,
    pub generality_rank: usize,
}

/// Preference axis for explicit `愿` stance selection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DongAuditStancePreference {
    PureWall,
    FewestMissing,
    MostGeneral,
}

/// Explicit normative stance (`愿` wall) selection request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DongAuditYuanStance {
    pub name: String,
    pub preference: DongAuditStancePreference,
    pub wall_bits: u8,
}

/// Three-layer Pareto frontier and explicit `愿` stance spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DongAuditYuanFrontierSpec {
    pub candidates: Vec<DongAuditFrontierCandidate>,
    pub stance: Option<DongAuditYuanStance>,
}

/// Full `"wen-dong-audit-request/v1"` payload for `wen_m0 dong-audit`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DongAuditRequest {
    pub schema: String,
    pub corpus_files: Vec<String>,
    pub inline_gwen: Vec<String>,
    pub dong: Option<DongAuditLawSpec>,
    pub fiber_split: Option<DongAuditFiberSplitSpec>,
    pub yuan_frontier: Option<DongAuditYuanFrontierSpec>,
}

fn reject_unknown_keys(
    obj: &BTreeMap<String, JsonVal>,
    allowed: &[&str],
    field: &'static str,
) -> Result<(), ReceiptParseError> {
    for k in obj.keys() {
        if !allowed.iter().any(|a| *a == k.as_str()) {
            return Err(ReceiptParseError::InvalidFieldValue {
                field,
                detail: format!("unknown key `{k}`"),
            });
        }
    }
    Ok(())
}

fn parse_usize_req(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<usize, ReceiptParseError> {
    let raw = req_u64(obj, field)?;
    usize::try_from(raw).map_err(|_| ReceiptParseError::InvalidFieldValue {
        field,
        detail: "integer overflows usize".to_string(),
    })
}

fn parse_usize_opt(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<Option<usize>, ReceiptParseError> {
    match obj.get(field) {
        None | Some(JsonVal::Null) => Ok(None),
        Some(_) => parse_usize_req(obj, field).map(Some),
    }
}

fn parse_bool_opt(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
    default: bool,
) -> Result<bool, ReceiptParseError> {
    match obj.get(field) {
        None | Some(JsonVal::Null) => Ok(default),
        Some(_) => req_bool(obj, field),
    }
}

fn parse_wall_bits_u8(raw: u64, field: &'static str) -> Result<u8, ReceiptParseError> {
    if raw > 0x0f {
        return Err(ReceiptParseError::InvalidFieldValue {
            field,
            detail: format!("wall_bits {raw} out of 4-bit wall lattice range 0..=15"),
        });
    }
    Ok(raw as u8)
}

fn parse_wall_bits_opt(
    obj: &BTreeMap<String, JsonVal>,
    field: &'static str,
) -> Result<Option<u8>, ReceiptParseError> {
    match obj.get(field) {
        None | Some(JsonVal::Null) => Ok(None),
        Some(_) => parse_wall_bits_u8(req_u64(obj, field)?, field).map(Some),
    }
}

fn parse_dong_law_spec(obj: &BTreeMap<String, JsonVal>) -> Result<DongAuditLawSpec, ReceiptParseError> {
    reject_unknown_keys(
        obj,
        &["law", "drop_idx", "inline_interior", "counter_item"],
        "dong",
    )?;
    let law = req_str(obj, "law")?.trim().to_string();
    if law.is_empty() {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "law",
            detail: "law name must not be empty".to_string(),
        });
    }
    let drop_idx = parse_usize_opt(obj, "drop_idx")?;
    let inline_interior = parse_bool_opt(obj, "inline_interior", false)?;
    let counter_item = opt_nullable_str(obj, "counter_item")?
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    if counter_item.is_some() && drop_idx.is_none() {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "counter_item",
            detail: "counter_item requires drop_idx".to_string(),
        });
    }
    Ok(DongAuditLawSpec {
        law,
        drop_idx,
        inline_interior,
        counter_item,
    })
}

fn parse_dong_kernel_split(
    obj: &BTreeMap<String, JsonVal>,
) -> Result<DongAuditKernelSplitSpec, ReceiptParseError> {
    reject_unknown_keys(
        obj,
        &[
            "claim_item",
            "claim_law",
            "claim_drop_idx",
            "context_len",
            "pos_item",
            "neg_item",
        ],
        "kernel_split",
    )?;
    let claim_item = opt_nullable_str(obj, "claim_item")?
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let claim_law = opt_nullable_str(obj, "claim_law")?
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let claim_drop_idx = parse_usize_opt(obj, "claim_drop_idx")?;
    match (&claim_item, &claim_law, claim_drop_idx) {
        (Some(_), None, None) => {}
        (None, Some(_), Some(_)) => {}
        _ => {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "kernel_split",
                detail: "specify either claim_item OR (claim_law + claim_drop_idx)".to_string(),
            });
        }
    }
    let context_len = parse_usize_req(obj, "context_len")?;
    let pos_item = req_str(obj, "pos_item")?.trim().to_string();
    let neg_item = req_str(obj, "neg_item")?.trim().to_string();
    if pos_item.is_empty() || neg_item.is_empty() {
        return Err(ReceiptParseError::InvalidFieldValue {
            field: "kernel_split",
            detail: "pos_item and neg_item must not be empty".to_string(),
        });
    }
    Ok(DongAuditKernelSplitSpec {
        claim_item,
        claim_law,
        claim_drop_idx,
        context_len,
        pos_item,
        neg_item,
    })
}

fn parse_dong_worlds(
    arr: &[JsonVal],
) -> Result<Vec<DongAuditWorldTrace>, ReceiptParseError> {
    let mut out = Vec::with_capacity(arr.len());
    for entry in arr {
        let JsonVal::Obj(m) = entry else {
            return Err(ReceiptParseError::InvalidFieldType {
                field: "worlds",
                expected: "array of world trace objects",
            });
        };
        reject_unknown_keys(m, &["id", "window_obs", "features", "safe"], "worlds")?;
        let id = req_str(m, "id")?.trim().to_string();
        if id.is_empty() {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "worlds",
                detail: "world id must not be empty".to_string(),
            });
        }
        let window_obs = req_str_array(m, "window_obs")?;
        let feat_obj = req_obj(m, "features")?;
        let mut features = Vec::with_capacity(feat_obj.len());
        for (k, v) in feat_obj {
            let JsonVal::Str(vs) = v else {
                return Err(ReceiptParseError::InvalidFieldType {
                    field: "features",
                    expected: "object mapping feature names to string values",
                });
            };
            features.push((k.clone(), vs.clone()));
        }
        let safe = req_bool(m, "safe")?;
        out.push(DongAuditWorldTrace {
            id,
            window_obs,
            features,
            safe,
        });
    }
    Ok(out)
}

fn parse_dong_deadline(
    obj: &BTreeMap<String, JsonVal>,
) -> Result<DongAuditDeadlineSpec, ReceiptParseError> {
    reject_unknown_keys(
        obj,
        &["kind", "last_safe_step", "irreversible_action", "current_step"],
        "deadline",
    )?;
    let kind = req_str(obj, "kind")?;
    let current_step = parse_usize_opt(obj, "current_step")?.unwrap_or(0);
    match kind {
        "undeclared" => Ok(DongAuditDeadlineSpec::Undeclared { current_step }),
        "declared" => {
            let last_safe_step = parse_usize_req(obj, "last_safe_step")?;
            let irreversible_action = req_str(obj, "irreversible_action")?.trim().to_string();
            if irreversible_action.is_empty() {
                return Err(ReceiptParseError::InvalidFieldValue {
                    field: "irreversible_action",
                    detail: "irreversible_action must not be empty".to_string(),
                });
            }
            Ok(DongAuditDeadlineSpec::Declared {
                last_safe_step,
                irreversible_action,
                current_step,
            })
        }
        other => Err(ReceiptParseError::InvalidFieldValue {
            field: "kind",
            detail: format!("unknown deadline kind `{other}` (expected declared|undeclared)"),
        }),
    }
}

fn parse_dong_fiber_split(
    obj: &BTreeMap<String, JsonVal>,
) -> Result<DongAuditFiberSplitSpec, ReceiptParseError> {
    reject_unknown_keys(obj, &["kernel_split", "worlds", "deadline"], "fiber_split")?;
    let kernel_split = match obj.get("kernel_split") {
        None | Some(JsonVal::Null) => None,
        Some(_) => Some(parse_dong_kernel_split(req_obj(obj, "kernel_split")?)?),
    };
    let worlds = match obj.get("worlds") {
        None | Some(JsonVal::Null) => Vec::new(),
        Some(_) => parse_dong_worlds(req_arr(obj, "worlds")?)?,
    };
    let deadline = match obj.get("deadline") {
        None | Some(JsonVal::Null) => None,
        Some(_) => Some(parse_dong_deadline(req_obj(obj, "deadline")?)?),
    };
    Ok(DongAuditFiberSplitSpec {
        kernel_split,
        worlds,
        deadline,
    })
}

fn parse_dong_yuan_frontier(
    obj: &BTreeMap<String, JsonVal>,
) -> Result<DongAuditYuanFrontierSpec, ReceiptParseError> {
    reject_unknown_keys(obj, &["candidates", "stance"], "yuan_frontier")?;
    let raw_cands = req_arr(obj, "candidates")?;
    let mut candidates = Vec::with_capacity(raw_cands.len());
    for entry in raw_cands {
        let JsonVal::Obj(m) = entry else {
            return Err(ReceiptParseError::InvalidFieldType {
                field: "candidates",
                expected: "array of frontier candidate objects",
            });
        };
        reject_unknown_keys(
            m,
            &[
                "label",
                "item_name",
                "wall_bits",
                "missing_obligations",
                "generality_rank",
            ],
            "candidates",
        )?;
        let label = req_str(m, "label")?.trim().to_string();
        if label.is_empty() {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "candidates",
                detail: "candidate label must not be empty".to_string(),
            });
        }
        let item_name = opt_nullable_str(m, "item_name")?
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty());
        let wall_bits = parse_wall_bits_opt(m, "wall_bits")?;
        if item_name.is_none() && wall_bits.is_none() {
            return Err(ReceiptParseError::InvalidFieldValue {
                field: "candidates",
                detail: "candidate requires item_name or wall_bits".to_string(),
            });
        }
        let missing_obligations = parse_usize_opt(m, "missing_obligations")?.unwrap_or(0);
        let generality_rank = parse_usize_opt(m, "generality_rank")?.unwrap_or(0);
        candidates.push(DongAuditFrontierCandidate {
            label,
            item_name,
            wall_bits,
            missing_obligations,
            generality_rank,
        });
    }

    let stance = match obj.get("stance") {
        None | Some(JsonVal::Null) => None,
        Some(_) => {
            let s = req_obj(obj, "stance")?;
            reject_unknown_keys(s, &["name", "preference", "wall_bits"], "stance")?;
            let name = req_str(s, "name")?.trim().to_string();
            if name.is_empty() {
                return Err(ReceiptParseError::InvalidFieldValue {
                    field: "stance",
                    detail: "stance name must not be empty".to_string(),
                });
            }
            let pref_raw = req_str(s, "preference")?;
            let preference = match pref_raw {
                "pure_wall" => DongAuditStancePreference::PureWall,
                "fewest_missing" => DongAuditStancePreference::FewestMissing,
                "most_general" => DongAuditStancePreference::MostGeneral,
                other => {
                    return Err(ReceiptParseError::InvalidFieldValue {
                        field: "preference",
                        detail: format!(
                            "unknown preference `{other}` (expected pure_wall|fewest_missing|most_general)"
                        ),
                    });
                }
            };
            let wall_bits = parse_wall_bits_u8(req_u64(s, "wall_bits")?, "wall_bits")?;
            Some(DongAuditYuanStance {
                name,
                preference,
                wall_bits,
            })
        }
    };

    Ok(DongAuditYuanFrontierSpec { candidates, stance })
}

/// Parse a `"wen-dong-audit-request/v1"` JSON payload (strict zero-float, duplicate-key rejecting).
pub fn parse_dong_audit_request_json(raw: &str) -> Result<DongAuditRequest, ReceiptParseError> {
    let mut parser = JsonParser::new(raw);
    let obj = parser.parse_root_object()?;
    reject_unknown_keys(
        &obj,
        &[
            "schema",
            "corpus_files",
            "inline_gwen",
            "dong",
            "fiber_split",
            "yuan_frontier",
        ],
        "dong_audit",
    )?;
    let schema = req_str(&obj, "schema")?.to_string();
    if schema != "wen-dong-audit-request/v1" {
        return Err(ReceiptParseError::UnknownSchema(schema));
    }
    let corpus_files = opt_str_array(&obj, "corpus_files")?;
    let inline_gwen = opt_str_array(&obj, "inline_gwen")?;
    let dong = match obj.get("dong") {
        None | Some(JsonVal::Null) => None,
        Some(_) => Some(parse_dong_law_spec(req_obj(&obj, "dong")?)?),
    };
    let fiber_split = match obj.get("fiber_split") {
        None | Some(JsonVal::Null) => None,
        Some(_) => Some(parse_dong_fiber_split(req_obj(&obj, "fiber_split")?)?),
    };
    let yuan_frontier = match obj.get("yuan_frontier") {
        None | Some(JsonVal::Null) => None,
        Some(_) => Some(parse_dong_yuan_frontier(req_obj(&obj, "yuan_frontier")?)?),
    };
    Ok(DongAuditRequest {
        schema,
        corpus_files,
        inline_gwen,
        dong,
        fiber_split,
        yuan_frontier,
    })
}
