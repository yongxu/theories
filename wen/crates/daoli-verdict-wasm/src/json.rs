//! Minimal zero-dependency, zero-float `#![no_std]` JSON parser and decimal writer.
//! Rejects any float syntax (`.`, `e`, `E`) or negative integers at the parse boundary.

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
            JsonVal::Obj(entries) => {
                for (k, v) in entries {
                    if k == key {
                        return Some(v);
                    }
                }
                None
            }
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            JsonVal::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            JsonVal::Uint(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_u64_or_dec_str(&self) -> Option<u64> {
        match self {
            JsonVal::Uint(n) => Some(*n),
            JsonVal::Str(s) => parse_dec_u64(s.as_bytes()),
            _ => None,
        }
    }

    pub fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(items) => Some(items.as_slice()),
            _ => None,
        }
    }
}

pub fn parse_dec_u64(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() {
        return None;
    }
    if bytes.len() > 1 && bytes[0] == b'0' {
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

    fn parse_str(&mut self) -> Result<String, &'static str> {
        self.expect(b'"')?;
        let mut bytes = Vec::new();
        while self.pos < self.src.len() {
            let b = self.src[self.pos];
            self.pos += 1;
            match b {
                b'"' => {
                    return String::from_utf8(bytes).map_err(|_| "JSON_INVALID_UTF8");
                }
                b'\\' => {
                    let esc = self.peek().ok_or("JSON_UNEXPECTED_EOF")?;
                    self.pos += 1;
                    match esc {
                        b'"' => bytes.push(b'"'),
                        b'\\' => bytes.push(b'\\'),
                        b'/' => bytes.push(b'/'),
                        b'n' => bytes.push(b'\n'),
                        b'r' => bytes.push(b'\r'),
                        b't' => bytes.push(b'\t'),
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

pub fn push_u64(out: &mut Vec<u8>, mut n: u64) {
    if n == 0 {
        out.push(b'0');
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
        out.push(buf[i]);
    }
}

pub fn push_bool(out: &mut Vec<u8>, b: bool) {
    out.extend_from_slice(if b { b"true" } else { b"false" });
}
