//! Small helpers: stable error text and a hand-written JSON writer.

/// Replace every `Xxx([b0, b1, …])` byte array of a `Debug` string (face hashes, law ids)
/// with `Xxx(..)`, so that refusal texts are short and do not move when a hash does.
pub fn scrub_faces(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(i) = rest.find("([") {
        out.push_str(&rest[..i]);
        let after = &rest[i + 2..];
        match after.find("])") {
            Some(j) if after[..j].chars().all(|c| c.is_ascii_digit() || c == ',' || c == ' ') => {
                out.push_str("(..)");
                rest = &after[j + 2..];
            }
            _ => {
                out.push_str("([");
                rest = after;
            }
        }
    }
    out.push_str(rest);
    out
}

/// A JSON string literal.
pub fn jstr(s: &str) -> String {
    let mut o = String::from("\"");
    for ch in s.chars() {
        match ch {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

/// A minimal JSON value, rendered with sorted object keys and two-space indentation.
#[derive(Clone, Debug)]
pub enum J {
    N(u64),
    S(String),
    Arr(Vec<J>),
    Obj(std::collections::BTreeMap<String, J>),
}

impl J {
    pub fn obj() -> Self {
        J::Obj(Default::default())
    }

    pub fn set(&mut self, k: &str, v: J) -> &mut Self {
        if let J::Obj(m) = self {
            m.insert(String::from(k), v);
        }
        self
    }

    pub fn render(&self, out: &mut String, ind: usize) {
        let pad = |n: usize| "  ".repeat(n);
        match self {
            J::N(n) => out.push_str(&n.to_string()),
            J::S(s) => out.push_str(&jstr(s)),
            J::Arr(v) if v.is_empty() => out.push_str("[]"),
            J::Arr(v) => {
                out.push_str("[\n");
                for (i, x) in v.iter().enumerate() {
                    out.push_str(&pad(ind + 1));
                    x.render(out, ind + 1);
                    out.push_str(if i + 1 < v.len() { ",\n" } else { "\n" });
                }
                out.push_str(&pad(ind));
                out.push(']');
            }
            J::Obj(m) if m.is_empty() => out.push_str("{}"),
            J::Obj(m) => {
                out.push_str("{\n");
                for (i, (k, x)) in m.iter().enumerate() {
                    out.push_str(&pad(ind + 1));
                    out.push_str(&jstr(k));
                    out.push_str(": ");
                    x.render(out, ind + 1);
                    out.push_str(if i + 1 < m.len() { ",\n" } else { "\n" });
                }
                out.push_str(&pad(ind));
                out.push('}');
            }
        }
    }

    pub fn to_string_pretty(&self) -> String {
        let mut s = String::new();
        self.render(&mut s, 0);
        s.push('\n');
        s
    }
}

/// A parsed JSON value (for the tests that read committed ledgers; no dependency).
#[derive(Clone, Debug, PartialEq)]
pub enum V {
    Null,
    Bool(bool),
    /// The number's text, as written.
    Num(String),
    Str(String),
    Arr(Vec<V>),
    Obj(std::collections::BTreeMap<String, V>),
}

impl V {
    pub fn get(&self, k: &str) -> Option<&V> {
        match self {
            V::Obj(m) => m.get(k),
            _ => None,
        }
    }
    pub fn as_obj(&self) -> Option<&std::collections::BTreeMap<String, V>> {
        match self {
            V::Obj(m) => Some(m),
            _ => None,
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            V::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            V::Num(s) => s.parse().ok(),
            _ => None,
        }
    }
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while self.i < self.b.len() && matches!(self.b[self.i], b' ' | b'\t' | b'\n' | b'\r') {
            self.i += 1;
        }
    }

    fn err<T>(&self, what: &str) -> Result<T, String> {
        Err(format!("JSON: {what} at byte {}", self.i))
    }

    fn eat(&mut self, w: &[u8]) -> bool {
        if self.b[self.i..].starts_with(w) {
            self.i += w.len();
            true
        } else {
            false
        }
    }

    fn hex4(&mut self) -> Result<u32, String> {
        let h = self.b.get(self.i..self.i + 4).ok_or("JSON: short \\u escape")?;
        self.i += 4;
        u32::from_str_radix(std::str::from_utf8(h).map_err(|e| e.to_string())?, 16).map_err(|e| e.to_string())
    }

    fn string(&mut self) -> Result<String, String> {
        if !self.eat(b"\"") {
            return self.err("expected a string");
        }
        let mut out: Vec<u8> = Vec::new();
        loop {
            let Some(&c) = self.b.get(self.i) else { return self.err("unterminated string") };
            self.i += 1;
            match c {
                b'"' => break,
                b'\\' => {
                    let Some(&e) = self.b.get(self.i) else { return self.err("bad escape") };
                    self.i += 1;
                    let ch = match e {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let mut u = self.hex4()?;
                            if (0xD800..0xDC00).contains(&u) && self.eat(b"\\u") {
                                let lo = self.hex4()?;
                                u = 0x10000 + ((u - 0xD800) << 10) + (lo.wrapping_sub(0xDC00) & 0x3FF);
                            }
                            char::from_u32(u).ok_or("JSON: bad code point")?
                        }
                        _ => return self.err("bad escape"),
                    };
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                }
                c => out.push(c),
            }
        }
        String::from_utf8(out).map_err(|e| e.to_string())
    }

    fn value(&mut self) -> Result<V, String> {
        self.ws();
        let Some(&c) = self.b.get(self.i) else { return self.err("unexpected end") };
        Ok(match c {
            b'{' => {
                self.i += 1;
                let mut m = std::collections::BTreeMap::new();
                self.ws();
                if !self.eat(b"}") {
                    loop {
                        self.ws();
                        let k = self.string()?;
                        self.ws();
                        if !self.eat(b":") {
                            return self.err("expected ':'");
                        }
                        let v = self.value()?;
                        m.insert(k, v);
                        self.ws();
                        if self.eat(b"}") {
                            break;
                        }
                        if !self.eat(b",") {
                            return self.err("expected ',' or '}'");
                        }
                    }
                }
                V::Obj(m)
            }
            b'[' => {
                self.i += 1;
                let mut v = Vec::new();
                self.ws();
                if !self.eat(b"]") {
                    loop {
                        v.push(self.value()?);
                        self.ws();
                        if self.eat(b"]") {
                            break;
                        }
                        if !self.eat(b",") {
                            return self.err("expected ',' or ']'");
                        }
                    }
                }
                V::Arr(v)
            }
            b'"' => V::Str(self.string()?),
            b't' if self.eat(b"true") => V::Bool(true),
            b'f' if self.eat(b"false") => V::Bool(false),
            b'n' if self.eat(b"null") => V::Null,
            b'-' | b'0'..=b'9' => {
                let st = self.i;
                while self.i < self.b.len() && matches!(self.b[self.i], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
                    self.i += 1;
                }
                V::Num(String::from_utf8_lossy(&self.b[st..self.i]).into_owned())
            }
            _ => return self.err("unexpected character"),
        })
    }
}

/// Parse JSON text (numbers kept as their text).
pub fn parse_json(s: &str) -> Result<V, String> {
    let mut p = Parser { b: s.as_bytes(), i: 0 };
    let v = p.value()?;
    p.ws();
    if p.i != p.b.len() {
        return p.err("trailing text");
    }
    Ok(v)
}
