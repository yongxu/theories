//! Bounded iterative JSON codec for `daoli-cgg` (`#![no_std]`, zero floats).

use alloc::collections::BTreeMap;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

pub const MAX_JSON_BYTES: usize = 1_048_576;
pub const MAX_JSON_DEPTH: usize = 128;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    Int(i64),
    String(String),
    Array(Vec<Value>),
    Object(BTreeMap<String, Value>),
}

impl From<&str> for Value {
    fn from(s: &str) -> Self {
        Self::String(String::from(s))
    }
}

impl From<String> for Value {
    fn from(s: String) -> Self {
        Self::String(s)
    }
}

impl From<bool> for Value {
    fn from(b: bool) -> Self {
        Self::Bool(b)
    }
}

impl Value {
    pub fn object(items: &[(&str, Value)]) -> Self {
        let mut map = BTreeMap::new();
        for (k, v) in items {
            map.insert(String::from(*k), v.clone());
        }
        Self::Object(map)
    }

    pub fn number(n: usize) -> Self {
        Self::Int(n as i64)
    }

    pub fn u64_num(n: u64) -> Self {
        Self::Int(n as i64)
    }

    pub fn i64_num(n: i64) -> Self {
        Self::Int(n)
    }

    pub fn get(&self, k: &str) -> Option<&Value> {
        match self {
            Self::Object(m) => m.get(k),
            _ => None,
        }
    }

    pub fn str(&self, k: &str) -> Option<&str> {
        self.get(k).and_then(|v| match v {
            Self::String(s) => Some(s.as_str()),
            _ => None,
        })
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Int(n) if *n >= 0 => Some(*n as u64),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Int(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[Value]> {
        match self {
            Self::Array(a) => Some(a.as_slice()),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&BTreeMap<String, Value>> {
        match self {
            Self::Object(m) => Some(m),
            _ => None,
        }
    }

    pub fn insert(&mut self, k: &str, v: Value) {
        if let Self::Object(m) = self {
            m.insert(String::from(k), v);
        }
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\n' | b'\r' | b'\t') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn parse_str(&mut self) -> Result<String, &'static str> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err("E-CGG-SYNTAX");
        }
        self.pos += 1;
        let start = self.pos;
        let mut out = String::new();
        let mut chunk_start = start;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == b'"' {
                if let Ok(s) = core::str::from_utf8(&self.bytes[chunk_start..self.pos]) {
                    out.push_str(s);
                } else {
                    return Err("E-CGG-SYNTAX");
                }
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                if let Ok(s) = core::str::from_utf8(&self.bytes[chunk_start..self.pos]) {
                    out.push_str(s);
                } else {
                    return Err("E-CGG-SYNTAX");
                }
                self.pos += 1;
                let esc = *self.bytes.get(self.pos).ok_or("E-CGG-SYNTAX")?;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let hex = self.bytes.get(self.pos + 1..self.pos + 5).ok_or("E-CGG-SYNTAX")?;
                        let hex_str = core::str::from_utf8(hex).map_err(|_| "E-CGG-SYNTAX")?;
                        let code = u32::from_str_radix(hex_str, 16).map_err(|_| "E-CGG-SYNTAX")?;
                        let ch = char::from_u32(code).ok_or("E-CGG-SYNTAX")?;
                        out.push(ch);
                        self.pos += 4;
                    }
                    _ => return Err("E-CGG-SYNTAX"),
                }
                self.pos += 1;
                chunk_start = self.pos;
                continue;
            }
            if b < 0x20 {
                return Err("E-CGG-SYNTAX");
            }
            self.pos += 1;
        }
        Err("E-CGG-SYNTAX")
    }

    fn parse_int(&mut self) -> Result<i64, &'static str> {
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        let digit_start = self.pos;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b.is_ascii_digit() {
                self.pos += 1;
            } else if matches!(b, b'.' | b'e' | b'E') {
                return Err("E-CGG-SYNTAX");
            } else {
                break;
            }
        }
        if self.pos == digit_start {
            return Err("E-CGG-SYNTAX");
        }
        let s = core::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| "E-CGG-SYNTAX")?;
        s.parse::<i64>().map_err(|_| "E-CGG-LIMIT")
    }

    fn parse_value(&mut self, depth: usize) -> Result<Value, &'static str> {
        if depth > MAX_JSON_DEPTH {
            return Err("E-CGG-LIMIT");
        }
        let b = self.peek().ok_or("E-CGG-SYNTAX")?;
        match b {
            b'n' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"null") {
                    self.pos += 4;
                    Ok(Value::Null)
                } else {
                    Err("E-CGG-SYNTAX")
                }
            }
            b't' => {
                if self.bytes.get(self.pos..self.pos + 4) == Some(b"true") {
                    self.pos += 4;
                    Ok(Value::Bool(true))
                } else {
                    Err("E-CGG-SYNTAX")
                }
            }
            b'f' => {
                if self.bytes.get(self.pos..self.pos + 5) == Some(b"false") {
                    self.pos += 5;
                    Ok(Value::Bool(false))
                } else {
                    Err("E-CGG-SYNTAX")
                }
            }
            b'"' => Ok(Value::String(self.parse_str()?)),
            b'-' | b'0'..=b'9' => Ok(Value::Int(self.parse_int()?)),
            b'[' => {
                self.pos += 1;
                let mut arr = Vec::new();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(Value::Array(arr));
                }
                loop {
                    arr.push(self.parse_value(depth + 1)?);
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(Value::Array(arr));
                        }
                        _ => return Err("E-CGG-SYNTAX"),
                    }
                }
            }
            b'{' => {
                self.pos += 1;
                let mut map = BTreeMap::new();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(Value::Object(map));
                }
                loop {
                    self.skip_ws();
                    let k = self.parse_str()?;
                    if self.peek() != Some(b':') {
                        return Err("E-CGG-SYNTAX");
                    }
                    self.pos += 1;
                    let v = self.parse_value(depth + 1)?;
                    map.insert(k, v);
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(Value::Object(map));
                        }
                        _ => return Err("E-CGG-SYNTAX"),
                    }
                }
            }
            _ => Err("E-CGG-SYNTAX"),
        }
    }
}

pub fn parse(input: &str) -> Result<Value, &'static str> {
    if input.len() > MAX_JSON_BYTES {
        return Err("E-CGG-LIMIT");
    }
    let mut p = Parser {
        bytes: input.as_bytes(),
        pos: 0,
    };
    let val = p.parse_value(0)?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err("E-CGG-SYNTAX");
    }
    Ok(val)
}

fn push_escaped(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str("\\u00");
                let b = c as u8;
                let hex = b"0123456789abcdef";
                out.push(hex[(b >> 4) as usize] as char);
                out.push(hex[(b & 0xf) as usize] as char);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

pub fn stringify(v: &Value) -> String {
    let mut out = String::new();
    enum Item<'a> {
        Val(&'a Value),
        Text(&'static str),
        Key(&'a str),
    }
    let mut stack = vec![Item::Val(v)];
    while let Some(item) = stack.pop() {
        match item {
            Item::Text(t) => out.push_str(t),
            Item::Key(k) => {
                push_escaped(&mut out, k);
                out.push(':');
            }
            Item::Val(val) => match val {
                Value::Null => out.push_str("null"),
                Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
                Value::Int(n) => out.push_str(&n.to_string()),
                Value::String(s) => push_escaped(&mut out, s),
                Value::Array(arr) => {
                    out.push('[');
                    stack.push(Item::Text("]"));
                    for (i, el) in arr.iter().enumerate().rev() {
                        stack.push(Item::Val(el));
                        if i > 0 {
                            stack.push(Item::Text(","));
                        }
                    }
                }
                Value::Object(map) => {
                    out.push('{');
                    stack.push(Item::Text("}"));
                    let entries: Vec<_> = map.iter().collect();
                    for (i, (k, el)) in entries.iter().enumerate().rev() {
                        stack.push(Item::Val(el));
                        stack.push(Item::Key(k.as_str()));
                        if i > 0 {
                            stack.push(Item::Text(","));
                        }
                    }
                }
            },
        }
    }
    out
}
