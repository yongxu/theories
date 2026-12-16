//! Test-only reader for the fixture grammar (unsigned integers, UTF-8 strings).
use std::{collections::BTreeMap, ops::Index};

#[derive(Debug, PartialEq, Eq)]
pub enum Json {
    Null,
    Bool(bool),
    Num(u64),
    Str(String),
    Arr(Vec<Json>),
    Obj(BTreeMap<String, Json>),
}

impl Json {
    pub fn get(&self, key: &str) -> Option<&Self> {
        if let Self::Obj(map) = self { map.get(key) } else { None }
    }
    pub fn string(&self) -> &str { if let Self::Str(s) = self { s } else { panic!("expected string") } }
    pub fn optional_str(&self) -> Option<&str> { if let Self::Str(s) = self { Some(s) } else { None } }
    pub fn num(&self) -> u64 { if let Self::Num(n) = self { *n } else { panic!("expected integer") } }
    pub fn word(&self) -> u32 { self.num().try_into().unwrap() }
    pub fn boolean(&self) -> bool { if let Self::Bool(b) = self { *b } else { panic!("expected flag") } }
    pub fn list(&self) -> &[Self] { if let Self::Arr(xs) = self { xs } else { panic!("expected list") } }
    pub fn tag(&self) -> (&str, &Self) {
        let Self::Obj(map) = self else { panic!("expected tagged object") };
        assert_eq!(map.len(), 1);
        let (key, value) = map.first_key_value().unwrap();
        (key.as_str(), value)
    }
}

impl Index<&str> for Json {
    type Output = Json;
    fn index(&self, key: &str) -> &Self { self.get(key).unwrap_or_else(|| panic!("missing {key}")) }
}

struct Parser<'a>(&'a [u8]);

impl Parser<'_> {
    fn space(&mut self) { self.0 = self.0.trim_ascii_start(); }

    fn eat(&mut self, token: &[u8]) -> bool {
        if let Some(rest) = self.0.strip_prefix(token) { self.0 = rest; true } else { false }
    }

    fn string(&mut self) -> String {
        assert!(self.eat(b"\""));
        let mut out = Vec::new();
        loop {
            let n = self.0.iter().position(|&b| matches!(b, b'"' | b'\\' | 0..=31)).unwrap();
            out.extend_from_slice(&self.0[..n]);
            self.0 = &self.0[n..];
            if self.eat(b"\"") { break; }
            assert!(self.eat(b"\\"));
            let escape = self.0[0];
            self.0 = &self.0[1..];
            out.push(match escape {
                b'"' | b'/' | b'\\' => escape, b'n' => b'\n', b'r' => b'\r',
                b't' => b'\t', b'f' => 12, b'b' => 8,
                _ => panic!("unexpected fixture escape"),
            });
        }
        String::from_utf8(out).unwrap()
    }

    fn value(&mut self) -> Json {
        self.space();
        if self.eat(b"null") { return Json::Null; }
        if self.eat(b"true") { return Json::Bool(true); }
        if self.eat(b"false") { return Json::Bool(false); }
        match self.0[0] {
            b'"' => Json::Str(self.string()),
            b'[' => {
                self.0 = &self.0[1..];
                let mut xs = Vec::new();
                self.space();
                if self.eat(b"]") { return Json::Arr(xs); }
                loop {
                    xs.push(self.value());
                    self.space();
                    if self.eat(b"]") { break; }
                    assert!(self.eat(b","));
                }
                Json::Arr(xs)
            }
            b'{' => {
                self.0 = &self.0[1..];
                let mut map = BTreeMap::new();
                self.space();
                if self.eat(b"}") { return Json::Obj(map); }
                loop {
                    self.space();
                    let key = self.string();
                    self.space();
                    assert!(self.eat(b":"));
                    assert!(map.insert(key, self.value()).is_none());
                    self.space();
                    if self.eat(b"}") { break; }
                    assert!(self.eat(b","));
                }
                Json::Obj(map)
            }
            b'0'..=b'9' => {
                let n = self.0.iter().take_while(|x| x.is_ascii_digit()).count();
                let num = std::str::from_utf8(&self.0[..n]).unwrap().parse().unwrap();
                self.0 = &self.0[n..];
                Json::Num(num)
            }
            c => panic!("unexpected fixture byte {c}"),
        }
    }
}

pub fn parse(src: &[u8]) -> Json {
    let mut p = Parser(src);
    let value = p.value();
    p.space();
    assert!(p.0.is_empty());
    value
}
