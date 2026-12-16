//! Shared test support: a small JSON reader (the crate has no dependencies), the
//! vector files, and a builder from the vectors' structured descriptions
//! (`wen/spec/kernel_vectors/README.md` §3) to items.

#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use daoli_wen_kernel::law::{self, disc_from_text, Digest, LAW, LAW_VECTOR_DIR};
use daoli_wen_kernel::{
    Constructor, Family, Field, Item, ItemKind, Label, Level, Selector, TermId, Terms, Visibility,
};

// ---------------------------------------------------------------- JSON

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    /// Kept as written; tests only need integers.
    Num(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(kv) => kv.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn at(&self, key: &str) -> &Json {
        self.get(key)
            .unwrap_or_else(|| panic!("missing key {key:?} in {self:?}"))
    }
    pub fn str(&self) -> &str {
        match self {
            Json::Str(s) => s,
            _ => panic!("not a string: {self:?}"),
        }
    }
    pub fn opt_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn arr(&self) -> &[Json] {
        match self {
            Json::Arr(a) => a,
            _ => panic!("not an array: {self:?}"),
        }
    }
    pub fn u64(&self) -> u64 {
        match self {
            Json::Num(n) => n.parse().unwrap_or_else(|_| panic!("not a u64: {n}")),
            _ => panic!("not a number: {self:?}"),
        }
    }
    pub fn is_null(&self) -> bool {
        matches!(self, Json::Null)
    }
    pub fn entries(&self) -> &[(String, Json)] {
        match self {
            Json::Obj(kv) => kv,
            _ => panic!("not an object: {self:?}"),
        }
    }
    /// The single `(key, value)` of a one-key object.
    pub fn single(&self) -> (&str, &Json) {
        let kv = self.entries();
        assert_eq!(kv.len(), 1, "expected a one-key object: {self:?}");
        (&kv[0].0, &kv[0].1)
    }
}

pub fn parse_json(text: &str) -> Json {
    let mut p = Parser {
        s: text.as_bytes(),
        i: 0,
    };
    let v = p.value();
    p.ws();
    assert_eq!(p.i, p.s.len(), "trailing text after JSON");
    v
}

struct Parser<'a> {
    s: &'a [u8],
    i: usize,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\n' | b'\r' | b'\t') {
            self.i += 1;
        }
    }
    fn eat(&mut self, c: u8) {
        self.ws();
        assert_eq!(self.s[self.i], c, "JSON: expected {:?} at {}", c as char, self.i);
        self.i += 1;
    }
    fn value(&mut self) -> Json {
        self.ws();
        match self.s[self.i] {
            b'{' => {
                self.i += 1;
                let mut kv = Vec::new();
                self.ws();
                if self.s[self.i] == b'}' {
                    self.i += 1;
                    return Json::Obj(kv);
                }
                loop {
                    self.ws();
                    let k = self.string();
                    self.eat(b':');
                    let v = self.value();
                    kv.push((k, v));
                    self.ws();
                    let c = self.s[self.i];
                    self.i += 1;
                    match c {
                        b',' => continue,
                        b'}' => return Json::Obj(kv),
                        _ => panic!("JSON: bad object at {}", self.i),
                    }
                }
            }
            b'[' => {
                self.i += 1;
                let mut a = Vec::new();
                self.ws();
                if self.s[self.i] == b']' {
                    self.i += 1;
                    return Json::Arr(a);
                }
                loop {
                    a.push(self.value());
                    self.ws();
                    let c = self.s[self.i];
                    self.i += 1;
                    match c {
                        b',' => continue,
                        b']' => return Json::Arr(a),
                        _ => panic!("JSON: bad array at {}", self.i),
                    }
                }
            }
            b'"' => Json::Str(self.string()),
            b't' => self.word("true", Json::Bool(true)),
            b'f' => self.word("false", Json::Bool(false)),
            b'n' => self.word("null", Json::Null),
            _ => {
                let start = self.i;
                while self.i < self.s.len()
                    && matches!(self.s[self.i], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')
                {
                    self.i += 1;
                }
                assert!(self.i > start, "JSON: unexpected byte at {start}");
                Json::Num(String::from_utf8(self.s[start..self.i].to_vec()).unwrap())
            }
        }
    }
    fn word(&mut self, w: &str, v: Json) -> Json {
        assert!(self.s[self.i..].starts_with(w.as_bytes()));
        self.i += w.len();
        v
    }
    fn hex4(&mut self) -> u32 {
        let h = std::str::from_utf8(&self.s[self.i..self.i + 4]).unwrap();
        self.i += 4;
        u32::from_str_radix(h, 16).unwrap()
    }
    fn string(&mut self) -> String {
        assert_eq!(self.s[self.i], b'"');
        self.i += 1;
        let mut out: Vec<u8> = Vec::new();
        loop {
            let c = self.s[self.i];
            self.i += 1;
            match c {
                b'"' => break,
                b'\\' => {
                    let e = self.s[self.i];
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
                            let hi = self.hex4();
                            let code = if (0xD800..0xDC00).contains(&hi) {
                                assert_eq!(&self.s[self.i..self.i + 2], b"\\u");
                                self.i += 2;
                                let lo = self.hex4();
                                0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)
                            } else {
                                hi
                            };
                            char::from_u32(code).expect("JSON: bad \\u escape")
                        }
                        _ => panic!("JSON: bad escape"),
                    };
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                }
                _ => out.push(c),
            }
        }
        String::from_utf8(out).expect("JSON string is not UTF-8")
    }
}

// ---------------------------------------------------------------- hex

pub fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len() % 2 == 0, "odd hex length");
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("bad hex"))
        .collect()
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn digest_hex(s: &str) -> Digest {
    let b = unhex(s);
    assert_eq!(b.len(), 32);
    let mut d = [0u8; 32];
    d.copy_from_slice(&b);
    Digest(d)
}

// ---------------------------------------------------------------- files

pub fn wen_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn law_dir() -> PathBuf {
    wen_dir().join("spec/kernel_vectors").join(LAW_VECTOR_DIR)
}

pub fn cert_dir() -> PathBuf {
    wen_dir().join("tests/kernel0/closed_cert")
}

pub fn spec_path() -> PathBuf {
    wen_dir().join("../docs/design/wen-unification/SPEC-0.zh.md")
}

pub fn read_json(path: &Path) -> Json {
    parse_json(&std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path:?}: {e}")))
}

/// Every vector of the law directory and of the closed-certificate corpus, by id.
pub struct Vectors {
    pub all: BTreeMap<String, Json>,
    pub law_id: Digest,
}

impl Vectors {
    pub fn load() -> Vectors {
        let mut all = BTreeMap::new();
        for dir in [law_dir(), cert_dir()] {
            let mut paths: Vec<PathBuf> = std::fs::read_dir(&dir)
                .unwrap_or_else(|e| panic!("{dir:?}: {e}"))
                .map(|e| e.unwrap().path())
                .filter(|p| p.extension().is_some_and(|x| x == "json"))
                .filter(|p| p.file_name().unwrap() != "LAW.json")
                .collect();
            paths.sort();
            for p in paths {
                let v = read_json(&p);
                let id = v.at("id").str().to_string();
                assert_eq!(p.file_stem().unwrap().to_str().unwrap(), id);
                assert!(all.insert(id.clone(), v).is_none(), "duplicate id {id}");
            }
        }
        Vectors {
            all,
            law_id: LAW.id(),
        }
    }

    pub fn of_kind(&self, kind: &str) -> Vec<(&String, &Json)> {
        self.all
            .iter()
            .filter(|(_, v)| v.at("kind").str() == kind)
            .collect()
    }

    pub fn parts(&self, id: &str) -> (Vec<u8>, Vec<u8>) {
        let v = &self.all[id];
        (unhex(v.at("public_hex").str()), unhex(v.at("hidden_hex").str()))
    }

    /// The face of an item vector, computed here from its public bytes.
    pub fn face_of(&self, id: &str) -> Digest {
        law::face(&self.law_id, &self.parts(id).0)
    }

    /// Every verdict a `run` gives an item: `(outcome, reason, limits)`, where
    /// `limits` are the pinned checker's public and hidden length limits
    /// (README §2.4: `run.limits`, present exactly when `run.checker` is).
    #[allow(clippy::type_complexity)]
    pub fn item_verdicts(&self) -> BTreeMap<String, BTreeSet<(String, Option<String>, Option<(usize, usize)>)>> {
        let mut out: BTreeMap<_, BTreeSet<_>> = BTreeMap::new();
        for (_, run) in self.of_kind("run") {
            let limits = run_limits(run).map(|l| (l.0, l.1));
            let e = run.at("expected");
            let Some(items) = e.get("items") else { continue };
            for row in items.arr() {
                out.entry(row.at("item").str().to_string()).or_default().insert((
                    row.at("outcome").str().to_string(),
                    row.at("reason").opt_str().map(String::from),
                    limits,
                ));
            }
        }
        out
    }
}

/// A pinned run's length limits `(public, hidden, probe, frame)` (README
/// §2.4); `None` for a run that is not pinned to a checker.
pub fn run_limits(run: &Json) -> Option<(usize, usize, usize, usize)> {
    let pinned = run.get("checker").is_some_and(|c| !c.is_null());
    let limits = run.get("limits");
    assert_eq!(pinned, limits.is_some(), "README §2.4: limits exactly with a checker");
    let l = limits?;
    Some((
        l.at("public").u64() as usize,
        l.at("hidden").u64() as usize,
        l.at("probe").u64() as usize,
        l.at("frame").u64() as usize,
    ))
}

// ---------------------------------------------------------------- descriptions

pub fn level(j: &Json) -> Level {
    if let Json::Str(s) = j {
        assert_eq!(s, "zero");
        return Level::Zero;
    }
    let (op, a) = j.single();
    match op {
        "succ" => Level::succ(level(a)),
        "max" => Level::max(level(&a.arr()[0]), level(&a.arr()[1])),
        "imax" => Level::imax(level(&a.arr()[0]), level(&a.arr()[1])),
        "param" => Level::Param(a.u64() as u32),
        _ => panic!("unknown level {op}"),
    }
}

pub fn digest_value(j: &Json) -> Digest {
    let (k, v) = j.single();
    match k {
        "text" => disc_from_text(v.str()),
        "hex" => digest_hex(v.str()),
        _ => panic!("bad digest value {j:?}"),
    }
}

/// Builds items from README §3 descriptions; references by vector id resolve to
/// faces through `face`.
pub struct Builder<'a> {
    pub terms: Terms,
    pub face: &'a dyn Fn(&str) -> Digest,
    pub shared: Option<&'a Json>,
}

impl Builder<'_> {
    pub fn term(&mut self, j: &Json) -> TermId {
        let (op, a) = j.single();
        match op {
            "use" => {
                let t = self.shared.expect("use without shared").at(a.str()).clone();
                self.term(&t)
            }
            "sort" => {
                let l = level(a);
                self.terms.sort(l)
            }
            "var" => self.terms.var(a.u64() as u32),
            "ref" => {
                let face = match a.get("to") {
                    Some(to) => (self.face)(to.str()),
                    None => digest_hex(a.at("face_hex").str()),
                };
                let sel = a.at("sel");
                let selector = match sel {
                    Json::Str(s) if s == "item" => Selector::Item,
                    Json::Str(s) if s == "rec" => Selector::Rec,
                    _ => Selector::Ctor(sel.at("ctor").u64() as u32),
                };
                let levels = a.at("levels").arr().iter().map(level).collect();
                self.terms.reference(face, selector, levels)
            }
            "pi" | "lam" | "app" => {
                let x = self.term(&a.arr()[0]);
                let y = self.term(&a.arr()[1]);
                match op {
                    "pi" => self.terms.pi(x, y),
                    "lam" => self.terms.lam(x, y),
                    _ => self.terms.app(x, y),
                }
            }
            "let" => {
                let x = self.term(&a.arr()[0]);
                let y = self.term(&a.arr()[1]);
                let z = self.term(&a.arr()[2]);
                self.terms.let_(x, y, z)
            }
            _ => panic!("unknown term {op}"),
        }
    }

    fn terms_of(&mut self, j: &Json) -> Vec<TermId> {
        j.arr().iter().map(|t| self.term(t)).collect()
    }

    pub fn item(mut self, d: &Json) -> Item {
        let universes = d.at("universes").u64() as u32;
        let mut posits: Vec<Digest> = d
            .at("posits_declared")
            .arr()
            .iter()
            .map(|p| (self.face)(p.str()))
            .collect();
        // README §3: the generator sorts the declared set by face bytes.
        posits.sort();
        let visibility = || match d.at("visibility").str() {
            "shown" => Visibility::Shown,
            "hidden" => Visibility::Hidden,
            v => panic!("bad visibility {v}"),
        };
        let discriminator = || {
            let j = d.at("discriminator");
            (!j.is_null()).then(|| digest_value(j))
        };
        let kind = match d.at("kind").str() {
            "definition" => {
                let signature = self.term(d.at("signature"));
                let body = self.term(d.at("body"));
                ItemKind::Definition {
                    visibility: visibility(),
                    discriminator: discriminator(),
                    signature,
                    body,
                }
            }
            "posit" => {
                let label = match d.at("label").str() {
                    "验" => Label::Yan,
                    "愿" => Label::Yuan,
                    "闻" => Label::Wen,
                    l => panic!("bad label {l}"),
                };
                let signature = self.term(d.at("signature"));
                ItemKind::Posit {
                    label,
                    identifier: digest_value(d.at("identifier")),
                    signature,
                }
            }
            "family" => {
                let params = self.terms_of(d.at("params"));
                let indices = self.terms_of(d.at("indices"));
                let mut constructors = Vec::new();
                for c in d.at("constructors").arr() {
                    let mut fields = Vec::new();
                    for f in c.at("fields").arr() {
                        let (k, v) = f.single();
                        fields.push(match k {
                            "ordinary" => Field::Ordinary(self.term(v)),
                            "recursive" => Field::Recursive {
                                binders: self.terms_of(v.at("binders")),
                                indices: self.terms_of(v.at("indices")),
                            },
                            _ => panic!("bad field {k}"),
                        });
                    }
                    let indices = self.terms_of(c.at("indices"));
                    constructors.push(Constructor { fields, indices });
                }
                ItemKind::Family(Family {
                    visibility: visibility(),
                    discriminator: discriminator(),
                    params,
                    indices,
                    sort: level(d.at("sort")),
                    constructors,
                })
            }
            k => panic!("bad kind {k}"),
        };
        Item {
            universes,
            posits,
            terms: self.terms,
            kind,
        }
    }
}
