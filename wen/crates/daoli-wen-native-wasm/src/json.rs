//! Minimal zero-dependency, zero-float `#![no_std]` JSON parser and writer.
//! Rejects float literals (`.`, `e`, `E`) and negative integers at parse time.

use alloc::string::String;
use alloc::vec::Vec;

const MAX_DEPTH: usize = 32;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Uint(u64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    pub fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            JsonVal::Uint(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            JsonVal::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    pub fn as_obj(&self) -> Option<&[(String, JsonVal)]> {
        match self {
            JsonVal::Obj(entries) => Some(entries.as_slice()),
            _ => None,
        }
    }
}

fn parse_dec_u64(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() || (bytes.len() > 1 && bytes[0] == b'0') {
        return None;
    }
    let mut acc: u64 = 0;
    for &b in bytes {
        if !b.is_ascii_digit() {
            return None;
        }
        acc = acc.checked_mul(10)?.checked_add(u64::from(b - b'0'))?;
    }
    Some(acc)
}

fn parse_hex4(bytes: &[u8]) -> Option<u16> {
    if bytes.len() != 4 {
        return None;
    }
    let mut acc = 0u16;
    for &b in bytes {
        let digit = match b {
            b'0'..=b'9' => u16::from(b - b'0'),
            b'a'..=b'f' => u16::from(b - b'a') + 10,
            b'A'..=b'F' => u16::from(b - b'A') + 10,
            _ => return None,
        };
        acc = (acc << 4) | digit;
    }
    Some(acc)
}

struct Parser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a [u8]) -> Self {
        Self { src, pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.src.len() {
            match self.src[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn expect(&mut self, expected: u8) -> Result<(), &'static str> {
        if self.peek() == Some(expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err("JSON_SYNTAX_ERROR")
        }
    }

    fn parse_val(&mut self, depth: usize) -> Result<JsonVal, &'static str> {
        if depth > MAX_DEPTH {
            return Err("JSON_DEPTH_EXCEEDED");
        }
        self.skip_ws();
        let b = self.peek().ok_or("JSON_UNEXPECTED_EOF")?;
        match b {
            b'{' => self.parse_obj(depth + 1),
            b'[' => self.parse_arr(depth + 1),
            b'"' => Ok(JsonVal::Str(self.parse_str()?)),
            b't' => self.parse_lit(b"true", JsonVal::Bool(true)),
            b'f' => self.parse_lit(b"false", JsonVal::Bool(false)),
            b'n' => self.parse_lit(b"null", JsonVal::Null),
            b'0'..=b'9' => Ok(JsonVal::Uint(self.parse_uint()?)),
            b'-' => Err("JSON_NEGATIVE_OR_FLOAT_FORBIDDEN"),
            _ => Err("JSON_SYNTAX_ERROR"),
        }
    }

    fn parse_lit(&mut self, lit: &[u8], val: JsonVal) -> Result<JsonVal, &'static str> {
        if self.src[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err("JSON_SYNTAX_ERROR")
        }
    }

    fn parse_uint(&mut self) -> Result<u64, &'static str> {
        let start = self.pos;
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if let Some(next) = self.peek() {
            if next == b'.' || next == b'e' || next == b'E' {
                return Err("ZERO_FLOAT_VIOLATION");
            }
        }
        parse_dec_u64(&self.src[start..self.pos]).ok_or("JSON_INVALID_UINT")
    }

    fn parse_u_escape(&mut self) -> Result<char, &'static str> {
        let end = self.pos.checked_add(4).ok_or("JSON_UNEXPECTED_EOF")?;
        if end > self.src.len() {
            return Err("JSON_UNEXPECTED_EOF");
        }
        let code = parse_hex4(&self.src[self.pos..end]).ok_or("JSON_INVALID_UNICODE_ESCAPE")?;
        self.pos = end;
        if (0xD800..=0xDBFF).contains(&code) {
            if !self.src[self.pos..].starts_with(b"\\u") {
                return Err("JSON_INVALID_SURROGATE");
            }
            self.pos += 2;
            let end2 = self.pos.checked_add(4).ok_or("JSON_UNEXPECTED_EOF")?;
            if end2 > self.src.len() {
                return Err("JSON_UNEXPECTED_EOF");
            }
            let low = parse_hex4(&self.src[self.pos..end2]).ok_or("JSON_INVALID_UNICODE_ESCAPE")?;
            self.pos = end2;
            if !(0xDC00..=0xDFFF).contains(&low) {
                return Err("JSON_INVALID_SURROGATE");
            }
            let scalar = 0x10000 + ((u32::from(code - 0xD800)) << 10) + u32::from(low - 0xDC00);
            char::from_u32(scalar).ok_or("JSON_INVALID_UNICODE_ESCAPE")
        } else {
            char::from_u32(u32::from(code)).ok_or("JSON_INVALID_UNICODE_ESCAPE")
        }
    }

    fn parse_str(&mut self) -> Result<String, &'static str> {
        self.expect(b'"')?;
        let mut bytes = Vec::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            self.pos += 1;
            match b {
                b'"' => return String::from_utf8(bytes).map_err(|_| "JSON_INVALID_UTF8"),
                b'\\' => {
                    let esc = self.peek().ok_or("JSON_UNEXPECTED_EOF")?;
                    self.pos += 1;
                    match esc {
                        b'"' => bytes.push(b'"'),
                        b'\\' => bytes.push(b'\\'),
                        b'/' => bytes.push(b'/'),
                        b'b' => bytes.push(0x08),
                        b'f' => bytes.push(0x0c),
                        b'n' => bytes.push(b'\n'),
                        b'r' => bytes.push(b'\r'),
                        b't' => bytes.push(b'\t'),
                        b'u' => {
                            let ch = self.parse_u_escape()?;
                            let mut buf = [0u8; 4];
                            bytes.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                        }
                        _ => return Err("JSON_UNSUPPORTED_ESCAPE"),
                    }
                }
                0..=31 => return Err("JSON_CONTROL_CHAR"),
                _ => bytes.push(b),
            }
        }
        Err("JSON_UNTERMINATED_STRING")
    }

    fn parse_arr(&mut self, depth: usize) -> Result<JsonVal, &'static str> {
        self.expect(b'[')?;
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                _ => return Err("JSON_SYNTAX_ERROR"),
            }
        }
    }

    fn parse_obj(&mut self, depth: usize) -> Result<JsonVal, &'static str> {
        self.expect(b'{')?;
        self.skip_ws();
        let mut entries = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_str()?;
            self.skip_ws();
            self.expect(b':')?;
            let val = self.parse_val(depth)?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                _ => return Err("JSON_SYNTAX_ERROR"),
            }
        }
    }
}

pub fn parse_json(src: &[u8]) -> Result<JsonVal, &'static str> {
    let mut parser = Parser::new(src);
    let val = parser.parse_val(0)?;
    parser.skip_ws();
    if parser.pos != src.len() {
        return Err("JSON_TRAILING_BYTES");
    }
    Ok(val)
}

pub struct JsonWriter {
    pub out: Vec<u8>,
}

impl JsonWriter {
    pub fn new() -> Self {
        Self { out: Vec::new() }
    }

    pub fn push_raw(&mut self, s: &str) {
        self.out.extend_from_slice(s.as_bytes());
    }

    pub fn push_bool(&mut self, b: bool) {
        self.push_raw(if b { "true" } else { "false" });
    }

    pub fn push_u64(&mut self, mut n: u64) {
        if n == 0 {
            self.out.push(b'0');
            return;
        }
        let mut buf = [0u8; 20];
        let mut i = 0usize;
        while n > 0 {
            buf[i] = b'0' + (n % 10) as u8;
            n /= 10;
            i += 1;
        }
        while i > 0 {
            i -= 1;
            self.out.push(buf[i]);
        }
    }

    pub fn push_str(&mut self, s: &str) {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        self.out.push(b'"');
        for ch in s.chars() {
            match ch {
                '"' => self.push_raw("\\\""),
                '\\' => self.push_raw("\\\\"),
                '\n' => self.push_raw("\\n"),
                '\r' => self.push_raw("\\r"),
                '\t' => self.push_raw("\\t"),
                '\u{08}' => self.push_raw("\\b"),
                '\u{0c}' => self.push_raw("\\f"),
                c if (c as u32) < 0x20 => {
                    let b = c as u8;
                    self.push_raw("\\u00");
                    self.out.push(HEX[(b >> 4) as usize]);
                    self.out.push(HEX[(b & 0x0F) as usize]);
                }
                c => {
                    let mut buf = [0u8; 4];
                    self.out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
                }
            }
        }
        self.out.push(b'"');
    }

    pub fn push_key(&mut self, first: &mut bool, key: &str) {
        if !*first {
            self.out.push(b',');
        }
        *first = false;
        self.push_str(key);
        self.out.push(b':');
    }
}
