//! Bounded, iterative exact JSON. Object keys are serialized in lexical order.
use alloc::{
    collections::BTreeMap, string::{String, ToString},
    vec, vec::Vec, format,
};
pub type Result<T> = core::result::Result<T, &'static str>;
pub const MAX_BYTES: usize = 1_048_576;
pub const MAX_DEPTH: usize = 256;
#[derive(Clone,Debug,PartialEq,Eq)]
pub enum Value {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<Value>),
    Object(BTreeMap<String, Value>),
}
impl From<&str> for Value {
    fn from(s: &str) -> Self { Self::String(s.into()) }
}
impl From<bool> for Value {
    fn from(b: bool) -> Self { Self::Bool(b) }
}
impl Value {
    pub fn object(items: &[(&str, Value)]) -> Self {
        Self::Object(items.iter().map(|(k, v)|
                        (k.to_string(), v.clone())).collect())
    }
    pub fn number(n: usize) -> Self { Self::Number(n.to_string()) }
    pub fn get(&self, k: &str) -> Option<&Value> {
        if let Self::Object(m) = self { m.get(k) } else { None }
    }
    pub fn at(&self, k: &str) -> Result<&Value> {
        self.get(k).ok_or("E-SCHEMA:MISSING-FIELD")
    }
    pub fn string(&self) -> Option<&str> {
        if let Self::String(s) = self { Some(s) } else { None }
    }
    pub fn str(&self, k: &str) -> Option<&str> {
        self.get(k).and_then(Self::string)
    }
    pub fn text(&self, k: &str) -> Result<&str> {
        self.str(k).ok_or("E-SCHEMA:STRING")
    }
    pub fn bool(&self) -> Option<bool> {
        if let Self::Bool(b) = self { Some(*b) } else { None }
    }
    pub fn flag(&self, k: &str) -> bool {
        self.get(k).and_then(Self::bool) == Some(true)
    }
    pub fn usize(&self) -> Result<usize> {
        if let Self::Number(s) = self {
            s.parse().map_err(|_| "E-SCHEMA:INTEGER")
        } else { Err("E-SCHEMA:INTEGER") }
    }
    pub fn array(&self) -> Result<&[Value]> {
        if let Self::Array(a) = self { Ok(a) } else { Err("E-SCHEMA:ARRAY") }
    }
    pub fn list(&self, k: &str) -> &[Value] {
        self.get(k).and_then(|x| x.array().ok()).unwrap_or(&[])
    }
    pub fn insert(&mut self, k: &str, v: Value) {
        if let Self::Object(m) = self { m.insert(k.into(), v); }
    }
}
struct Reader<'a> {
    s: &'a str,
    p: usize,
    tokens: usize,
}
impl Reader<'_> {
    fn ws(&mut self) {
        while self.s.as_bytes().get(self.p).is_some_and(|c|
                    matches!(c,b' '|b'\n'|b'\r'|b'\t')) {
            self.p += 1;
        }
    }
    fn string(&mut self) -> Result<String> {
        self.p += 1;
        let mut out = String::new();
        while self.p < self.s.len() {
            let ch = self.s[self.p..].chars().next().unwrap();
            self.p += ch.len_utf8();
            match ch {
                '"' => return Ok(out),
                '\\' => {
                    let c =
                        *self.s.as_bytes().get(self.p).ok_or("E-JSON:STRING")?;
                    self.p += 1;
                    match c {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\x08'),
                        b'f' => out.push('\x0c'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let mut cp = self.hex4()?;
                            if (0xd800..=0xdbff).contains(&cp) {
                                if self.s.as_bytes().get(self.p..self.p + 2) != Some(b"\\u")
                                    {
                                    return Err("E-JSON:SURROGATE");
                                }
                                self.p += 2;
                                let lo = self.hex4()?;
                                if !(0xdc00..=0xdfff).contains(&lo) {
                                    return Err("E-JSON:SURROGATE");
                                }
                                cp = 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00);
                            }
                            out.push(char::from_u32(cp).ok_or("E-JSON:SURROGATE")?);
                        }
                        _ => return Err("E-JSON:ESCAPE"),
                    }
                }
                c if c < ' ' => return Err("E-JSON:CONTROL"),
                c => out.push(c),
            }
        }
        Err("E-JSON:STRING")
    }
    fn hex4(&mut self) -> Result<u32> {
        let bytes =
            self.s.as_bytes().get(self.p..self.p + 4).ok_or("E-JSON:ESCAPE")?;
        let mut n = 0;
        for &b in bytes {
            n = n * 16 + (b as char).to_digit(16).ok_or("E-JSON:ESCAPE")?;
        }
        self.p += 4;
        Ok(n)
    }
    fn scalar(&mut self) -> Result<Value> {
        self.tokens += 1;
        if self.tokens > 65536 { return Err("E-LIMIT:TOKENS"); }
        let b = *self.s.as_bytes().get(self.p).ok_or("E-JSON:EOF")?;
        if b == b'"' { return self.string().map(Value::String); }
        for (word, val) in
            [("true", Value::Bool(true)), ("false", Value::Bool(false)),
                    ("null", Value::Null)] {
            if self.s[self.p..].starts_with(word) {
                self.p += word.len();
                return Ok(val);
            }
        }
        let start = self.p;
        if b == b'-' { self.p += 1; }
        let digits = self.p;
        while self.s.as_bytes().get(self.p).is_some_and(u8::is_ascii_digit) {
            self.p += 1;
        }
        if self.p == digits { return Err("E-JSON:VALUE"); }
        if self.p - digits > 1024 { return Err("E-LIMIT:DIGITS"); }
        if self.p - digits > 1 && self.s.as_bytes()[digits] == b'0' {
            return Err("E-JSON:LEADING-ZERO");
        }
        if self.s.as_bytes().get(self.p).is_some_and(|b|
                    matches!(b,b'.'|b'e'|b'E')) {
            return Err("E-JSON:EXACT-NUMBER");
        }
        Ok(Value::Number(self.s[start..self.p].into()))
    }
}
enum Frame {
    Array(Vec<Value>, u8),
    Object(BTreeMap<String, Value>, Option<String>, u8),
}
pub fn parse(s: &str) -> Result<Value> {
    if s.len() > MAX_BYTES { return Err("E-LIMIT:BYTES"); }
    let mut r = Reader { s, p: 0, tokens: 0 };
    let mut frames: Vec<Frame> = Vec::new();
    let mut value = None;
    loop {
        r.ws();
        if let Some(v) = value.take() {
            match frames.last_mut() {
                Some(Frame::Array(a, state)) => { a.push(v); *state = 1; }
                Some(Frame::Object(m, key, state)) => {
                    let k = key.take().ok_or("E-JSON:KEY")?;
                    if m.insert(k, v).is_some() {
                        return Err("E-JSON:DUPLICATE-KEY");
                    }
                    *state = 3;
                }
                None => {
                    if r.p != s.len() { return Err("E-JSON:TRAILING"); }
                    return Ok(v)
                }
            }
            continue;
        }
        let b = r.s.as_bytes().get(r.p).copied();
        let mut close = false;
        match frames.last_mut() {
            Some(Frame::Array(_, state)) =>
                match *state {
                    0 if b == Some(b']') => close = true,
                    1 =>
                        match b {
                            Some(b']') => close = true,
                            Some(b',') => { r.p += 1; *state = 2; continue; }
                            _ => return Err("E-JSON:COMMA"),
                        },
                    _ => {}
                },
            Some(Frame::Object(_, key, state)) =>
                match *state {
                    0 | 4 => {
                        if *state == 0 && b == Some(b'}') {
                            close = true;
                        } else if b == Some(b'"') {
                            r.tokens += 1;
                            if r.tokens > 65536 { return Err("E-LIMIT:TOKENS"); }
                            *key = Some(r.string()?);
                            *state = 1;
                            continue;
                        } else { return Err("E-JSON:KEY"); }
                    }
                    1 => {
                        if b != Some(b':') { return Err("E-JSON:COLON"); }
                        r.p += 1;
                        *state = 2;
                        continue;
                    }
                    3 =>
                        match b {
                            Some(b'}') => close = true,
                            Some(b',') => { r.p += 1; *state = 4; continue; }
                            _ => return Err("E-JSON:COMMA"),
                        },
                    _ => {}
                },
            None => {}
        }
        if close {
            r.p += 1;
            value =
                Some(match frames.pop().unwrap() {
                        Frame::Array(a, _) => Value::Array(a),
                        Frame::Object(m, _, _) => Value::Object(m),
                    });
            continue;
        }
        match b {
            Some(b'[') | Some(b'{') => {
                if frames.len() >= MAX_DEPTH { return Err("E-LIMIT:DEPTH"); }
                r.tokens += 1;
                if r.tokens > 65536 { return Err("E-LIMIT:TOKENS"); }
                r.p += 1;
                frames.push(if b == Some(b'[') {
                        Frame::Array(Vec::new(), 0)
                    } else { Frame::Object(BTreeMap::new(), None, 0) });
            }
            _ => value = Some(r.scalar()?),
        }
    }
}
fn escaped(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c < ' ' => out.push_str(&format!("\\u{:04x}",c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}
pub fn stringify(value: &Value) -> String {
    enum Work<'a> { Val(&'a Value), Text(&'a str), Key(&'a str), }
    let mut stack = vec![Work::Val(value)];
    let mut out = String::new();
    while let Some(w) = stack.pop() {
        match w {
            Work::Text(s) => out.push_str(s),
            Work::Key(s) => escaped(s, &mut out),
            Work::Val(v) =>
                match v {
                    Value::Null => out.push_str("null"),
                    Value::Bool(b) =>
                        out.push_str(if *b { "true" } else { "false" }),
                    Value::Number(s) => out.push_str(s),
                    Value::String(s) => escaped(s, &mut out),
                    Value::Array(a) => {
                        out.push('[');
                        stack.push(Work::Text("]"));
                        for (i, v) in a.iter().enumerate().rev() {
                            stack.push(Work::Val(v));
                            if i != 0 { stack.push(Work::Text(",")); }
                        }
                    }
                    Value::Object(m) => {
                        out.push('{');
                        stack.push(Work::Text("}"));
                        for (i, (k, v)) in m.iter().enumerate().rev() {
                            stack.push(Work::Val(v));
                            stack.push(Work::Text(":"));
                            stack.push(Work::Key(k));
                            if i != 0 { stack.push(Work::Text(",")); }
                        }
                    }
                },
        }
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact() {
        let s =
            format!("{{\"n\":{},\"s\":\"\\ud83d\\ude00\"}}","9".repeat(1024));
        let v = parse(&s).unwrap();
        assert_eq!(parse(&stringify(&v)).unwrap(),v);
        assert_eq!(v.str("s"),Some("😀"));
    }
    #[test]
    fn hostile() {
        for s in
            ["[1,]", "{\"x\":1,}", "{\"x\":1,\"x\":2}", "01", "1e2", "1.5",
                    "\"\\ud800\"", "[true false]", "true false"] {
            assert!(parse(s).is_err(),"{s}");
        }
        assert_eq!(parse(&"[".repeat(5000)),Err("E-LIMIT:DEPTH"));
    }
    #[test]
    fn ordering() {
        assert_eq!(stringify(&parse("{\"z\":[1,-2],\"a\":null}").unwrap()),"{\"a\":null,\"z\":[1,-2]}");
    }
}
