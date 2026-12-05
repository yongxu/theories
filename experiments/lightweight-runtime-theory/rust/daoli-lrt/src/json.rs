use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

const MAX_JSON_DEPTH: usize = 64;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Int(i128),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    pub fn get(&self, key: &str) -> Option<&JsonVal> {
        match self {
            JsonVal::Obj(map) => map.get(key),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            JsonVal::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            JsonVal::Int(v) => i64::try_from(*v).ok(),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            JsonVal::Int(v) => u64::try_from(*v).ok(),
            _ => None,
        }
    }

    pub fn as_u128(&self) -> Option<u128> {
        match self {
            JsonVal::Int(v) => u128::try_from(*v).ok(),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(xs) => Some(xs.as_slice()),
            _ => None,
        }
    }

    pub fn as_label(&self) -> Option<String> {
        match self {
            JsonVal::Str(s) => Some(s.clone()),
            JsonVal::Int(v) => Some(format!("{}", v)),
            _ => None,
        }
    }
}

pub fn escape_json_str(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let code = c as u32;
                out.push_str(&format!("\\u{:04x}", code));
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

pub fn encode_json(val: &JsonVal) -> String {
    let mut out = String::new();
    write_json(val, &mut out);
    out
}

fn write_json(val: &JsonVal, out: &mut String) {
    match val {
        JsonVal::Null => out.push_str("null"),
        JsonVal::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        JsonVal::Int(v) => out.push_str(&format!("{}", v)),
        JsonVal::Str(s) => escape_json_str(s, out),
        JsonVal::Arr(xs) => {
            out.push('[');
            for (i, item) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_json(item, out);
            }
            out.push(']');
        }
        JsonVal::Obj(map) => {
            out.push('{');
            for (i, (k, v)) in map.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                escape_json_str(k, out);
                out.push(':');
                write_json(v, out);
            }
            out.push('}');
        }
    }
}

pub fn parse_json(input: &str) -> Result<JsonVal, &'static str> {
    let mut parser = Parser {
        bytes: input.as_bytes(),
        pos: 0,
    };
    let val = parser.parse_value(0)?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err("ERR_JSON_TRAILING_BYTES");
    }
    Ok(val)
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\n' | b'\r' | b'\t' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonVal, &'static str> {
        if depth > MAX_JSON_DEPTH {
            return Err("ERR_JSON_DEPTH_LIMIT");
        }
        self.skip_ws();
        match self.peek() {
            Some(b'n') => self.parse_null(),
            Some(b't') => self.parse_true(),
            Some(b'f') => self.parse_false(),
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'-') | Some(b'0'..=b'9') => self.parse_int(),
            _ => Err("ERR_JSON_SYNTAX"),
        }
    }

    fn expect_bytes(&mut self, expected: &[u8]) -> Result<(), &'static str> {
        if self.bytes.len().saturating_sub(self.pos) < expected.len() {
            return Err("ERR_JSON_EOF");
        }
        if &self.bytes[self.pos..self.pos + expected.len()] != expected {
            return Err("ERR_JSON_SYNTAX");
        }
        self.pos += expected.len();
        Ok(())
    }

    fn parse_null(&mut self) -> Result<JsonVal, &'static str> {
        self.expect_bytes(b"null")?;
        Ok(JsonVal::Null)
    }

    fn parse_true(&mut self) -> Result<JsonVal, &'static str> {
        self.expect_bytes(b"true")?;
        Ok(JsonVal::Bool(true))
    }

    fn parse_false(&mut self) -> Result<JsonVal, &'static str> {
        self.expect_bytes(b"false")?;
        Ok(JsonVal::Bool(false))
    }

    fn parse_hex4(&mut self) -> Result<u32, &'static str> {
        if self.bytes.len().saturating_sub(self.pos) < 4 {
            return Err("ERR_JSON_ESCAPE");
        }
        let mut val: u32 = 0;
        for i in 0..4 {
            let b = self.bytes[self.pos + i];
            let digit = match b {
                b'0'..=b'9' => (b - b'0') as u32,
                b'a'..=b'f' => (b - b'a' + 10) as u32,
                b'A'..=b'F' => (b - b'A' + 10) as u32,
                _ => return Err("ERR_JSON_ESCAPE"),
            };
            val = (val << 4) | digit;
        }
        self.pos += 4;
        Ok(val)
    }

    fn parse_string(&mut self) -> Result<String, &'static str> {
        self.expect_bytes(b"\"")?;
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                let s = core::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "ERR_UTF8")?
                    .to_string();
                self.pos += 1;
                return Ok(s);
            }
            if b == b'\\' || b < 0x20 {
                break;
            }
            self.pos += 1;
        }
        self.pos = start;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err("ERR_JSON_CONTROL_CHAR");
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self.bytes.get(self.pos).ok_or("ERR_JSON_EOF")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{08}'),
                    b'f' => out.push('\u{0C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.parse_hex4()?;
                        let ch = char::from_u32(code).unwrap_or('\u{FFFD}');
                        out.push(ch);
                    }
                    _ => return Err("ERR_JSON_ESCAPE"),
                }
            } else {
                let rest = &self.bytes[self.pos..];
                let s = core::str::from_utf8(rest).map_err(|_| "ERR_UTF8")?;
                let ch = s.chars().next().ok_or("ERR_JSON_EOF")?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("ERR_JSON_UNTERMINATED_STR")
    }

    fn parse_int(&mut self) -> Result<JsonVal, &'static str> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digit_start = self.pos;
        while let Some(b'0'..=b'9') = self.peek() {
            self.pos += 1;
        }
        if self.pos == digit_start {
            return Err("ERR_JSON_INT");
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err("ERR_FLOAT_FORBIDDEN");
        }
        let s = core::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| "ERR_UTF8")?;
        let val = s.parse::<i128>().map_err(|_| "ERR_JSON_INT_OVERFLOW")?;
        Ok(JsonVal::Int(val))
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonVal, &'static str> {
        self.expect_bytes(b"[")?;
        let mut arr = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Arr(arr));
        }
        loop {
            arr.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(arr));
                }
                _ => return Err("ERR_JSON_ARRAY"),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonVal, &'static str> {
        self.expect_bytes(b"{")?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_bytes(b":")?;
            let val = self.parse_value(depth)?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(map));
                }
                _ => return Err("ERR_JSON_OBJECT"),
            }
        }
    }
}
