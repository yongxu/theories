//! Statement-fidelity ledger and ratchet for every active `.wen4` module.
//!
//! Elaborates each active module (every `.wen4` under `wen/` outside `history/` and `target/`,
//! the set `wen/tests/verify_m6_zero_western_gate.py` checks) that declares a theorem, a `开维`
//! stage or an open `须` operator, and records, per theorem, the route that produced its kernel
//! goal and that route's fidelity class (`typed` / `template` / `skeleton`), plus every open
//! operator registered with kernel type `True`. Imports (`引`) resolve by file stem among the
//! active modules. A module that fails to parse or elaborate is listed with its error code.
//!
//! The committed ledger is `wen/spec/statement_fidelity_ledger.json`.
//! - Default: recompute and compare. These fail `FIDELITY REGRESSION`: a theorem whose class
//!   got worse than the ledger; a theorem absent from the ledger whose class is not `typed`; a
//!   file that elaborated in the ledger and now fails or is no longer listed; a ledger theorem
//!   gone from a file that still elaborates (removing or renaming a theorem counts too); a new
//!   file that fails; a True-typed open operator absent from the ledger. A theorem whose class
//!   improved, or any other difference, fails `LEDGER STALE`.
//! - `WEN4_WRITE_FIDELITY_LEDGER=1`: write the ledger; refused on any of the regressions above
//!   unless `WEN4_FIDELITY_ALLOW_REGRESSION=1`.
//!
//! The walk includes untracked `.wen4` files (as the m6 gate does), so a scratch `.wen4` left in
//! a worktree enters the ledger. A change to a theorem, stage or open operator in any `.wen4`
//! file means regenerating this one JSON: land it serially and regenerate after a rebase.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use daoli_wen4_elab::ast::TopDecl;
use daoli_wen4_elab::{
    elaborate_wen4_module_with_resolver, parse_module, FidelityClass, MapModuleResolver,
};

fn wen_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn ledger_path() -> PathBuf {
    wen_dir().join("spec/statement_fidelity_ledger.json")
}

fn collect_wen4(dir: &Path, root: &Path, out: &mut Vec<String>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {}", dir.display(), e))
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for p in entries {
        let rel = p.strip_prefix(root).unwrap();
        let first = rel.components().next().unwrap().as_os_str().to_string_lossy().into_owned();
        if first == "history" || first == "target" {
            continue;
        }
        if p.is_dir() {
            collect_wen4(&p, root, out);
        } else if p.extension().map_or(false, |x| x == "wen4") {
            out.push(rel.to_string_lossy().replace('\\', "/"));
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ThmEntry {
    route: String,
    class: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct OpEntry {
    name: String,
    refines: Option<String>,
    precond_clauses: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum FileEntry {
    Ok {
        theorems: BTreeMap<String, ThmEntry>,
        true_typed_open_ops: Vec<OpEntry>,
    },
    Error(String),
}

fn class_rank(c: &str) -> u8 {
    match c {
        "typed" => 0,
        "template" => 1,
        "skeleton" => 2,
        other => panic!("unknown fidelity class '{other}'"),
    }
}

fn build_ledger() -> BTreeMap<String, FileEntry> {
    let root = wen_dir().canonicalize().unwrap();
    let mut files = Vec::new();
    collect_wen4(&root, &root, &mut files);
    assert!(!files.is_empty(), "no active .wen4 files found under {}", root.display());

    let mut resolver = MapModuleResolver::new();
    let mut sources = BTreeMap::new();
    for rel in &files {
        let src = fs::read_to_string(root.join(rel)).unwrap();
        let stem = Path::new(rel).file_stem().unwrap().to_string_lossy().into_owned();
        resolver.insert(stem, src.clone());
        sources.insert(rel.clone(), src);
    }

    let mut ledger = BTreeMap::new();
    for (rel, src) in &sources {
        let decls = match parse_module(src) {
            Ok(d) => d,
            Err(e) => {
                ledger.insert(rel.clone(), FileEntry::Error(String::from(e.code)));
                continue;
            }
        };
        let relevant = decls.iter().any(|d| match d {
            TopDecl::Theorem { .. } | TopDecl::StageOpen { .. } => true,
            TopDecl::Def { refines, precond_clauses, .. } => {
                refines.is_some() || !precond_clauses.is_empty()
            }
            _ => false,
        });
        if !relevant {
            continue;
        }
        match elaborate_wen4_module_with_resolver(src, &resolver) {
            Ok(report) => {
                let mut theorems = BTreeMap::new();
                for t in &report.theorems {
                    let mut key = t.name.clone();
                    let mut n = 2;
                    while theorems.contains_key(&key) {
                        key = format!("{}#{}", t.name, n);
                        n += 1;
                    }
                    theorems.insert(
                        key,
                        ThmEntry {
                            route: String::from(t.route.as_str()),
                            class: String::from(t.route.class().as_str()),
                        },
                    );
                }
                let true_typed_open_ops = report
                    .true_typed_open_ops
                    .iter()
                    .map(|o| OpEntry {
                        name: o.name.clone(),
                        refines: o.refines.clone(),
                        precond_clauses: o.precond_clauses.clone(),
                    })
                    .collect();
                ledger.insert(rel.clone(), FileEntry::Ok { theorems, true_typed_open_ops });
            }
            Err(e) => {
                ledger.insert(rel.clone(), FileEntry::Error(String::from(e.code)));
            }
        }
    }
    ledger
}

// ---------------------------------------------------------------------------------------------
// JSON (written by hand: the crate has no external dependencies).
// ---------------------------------------------------------------------------------------------

fn jstr(s: &str) -> String {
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

#[derive(Default, Clone)]
struct Totals {
    files: usize,
    files_failed: usize,
    typed: usize,
    template: usize,
    skeleton: usize,
    true_typed_open_ops: usize,
}

impl Totals {
    fn add(&mut self, f: &FileEntry) {
        self.files += 1;
        match f {
            FileEntry::Error(_) => self.files_failed += 1,
            FileEntry::Ok { theorems, true_typed_open_ops } => {
                for t in theorems.values() {
                    match t.class.as_str() {
                        "typed" => self.typed += 1,
                        "template" => self.template += 1,
                        _ => self.skeleton += 1,
                    }
                }
                self.true_typed_open_ops += true_typed_open_ops.len();
            }
        }
    }

    fn json(&self, ind: &str) -> String {
        format!(
            "{{\n{i}  \"files\": {},\n{i}  \"files_failed\": {},\n{i}  \"skeleton\": {},\n{i}  \"template\": {},\n{i}  \"true_typed_open_ops\": {},\n{i}  \"typed\": {}\n{i}}}",
            self.files,
            self.files_failed,
            self.skeleton,
            self.template,
            self.true_typed_open_ops,
            self.typed,
            i = ind
        )
    }
}

fn dir_of(rel: &str) -> String {
    match rel.rfind('/') {
        Some(i) => String::from(&rel[..i]),
        None => String::from("."),
    }
}

fn render(ledger: &BTreeMap<String, FileEntry>) -> String {
    let mut overall = Totals::default();
    let mut by_dir: BTreeMap<String, Totals> = BTreeMap::new();
    let mut by_route: BTreeMap<String, usize> = BTreeMap::new();
    for (rel, f) in ledger {
        overall.add(f);
        by_dir.entry(dir_of(rel)).or_default().add(f);
        if let FileEntry::Ok { theorems, .. } = f {
            for t in theorems.values() {
                *by_route.entry(t.route.clone()).or_default() += 1;
            }
        }
    }

    let mut o = String::from("{\n  \"files\": {");
    let mut first_file = true;
    for (rel, f) in ledger {
        o.push_str(if first_file { "\n" } else { ",\n" });
        first_file = false;
        o.push_str(&format!("    {}: ", jstr(rel)));
        match f {
            FileEntry::Error(code) => {
                o.push_str(&format!("{{\n      \"error\": {}\n    }}", jstr(code)));
            }
            FileEntry::Ok { theorems, true_typed_open_ops } => {
                o.push_str("{\n      \"theorems\": {");
                let mut first = true;
                for (name, t) in theorems {
                    o.push_str(if first { "\n" } else { ",\n" });
                    first = false;
                    o.push_str(&format!(
                        "        {}: {{\n          \"class\": {},\n          \"route\": {}\n        }}",
                        jstr(name),
                        jstr(&t.class),
                        jstr(&t.route)
                    ));
                }
                o.push_str(if first { "},\n" } else { "\n      },\n" });
                o.push_str("      \"true_typed_open_ops\": [");
                let mut first = true;
                for op in true_typed_open_ops {
                    o.push_str(if first { "\n" } else { ",\n" });
                    first = false;
                    let clauses: Vec<String> = op.precond_clauses.iter().map(|c| jstr(c)).collect();
                    o.push_str(&format!(
                        "        {{\n          \"name\": {},\n          \"precond_clauses\": [{}],\n          \"refines\": {}\n        }}",
                        jstr(&op.name),
                        clauses.join(", "),
                        op.refines.as_deref().map_or(String::from("null"), jstr)
                    ));
                }
                o.push_str(if first { "]\n    }" } else { "\n      ]\n    }" });
            }
        }
    }
    o.push_str("\n  },\n  \"schema\": \"wen4-statement-fidelity-ledger/v1\",\n  \"totals\": {\n    \"by_directory\": {");
    let mut first = true;
    for (d, t) in &by_dir {
        o.push_str(if first { "\n" } else { ",\n" });
        first = false;
        o.push_str(&format!("      {}: {}", jstr(d), t.json("      ")));
    }
    o.push_str("\n    },\n    \"by_route\": {");
    let mut first = true;
    for (r, n) in &by_route {
        o.push_str(if first { "\n" } else { ",\n" });
        first = false;
        o.push_str(&format!("      {}: {}", jstr(r), n));
    }
    o.push_str(&format!("\n    }},\n    \"overall\": {}\n  }}\n}}\n", overall.json("    ")));
    o
}

/// Minimal JSON value and parser, enough to read the ledger back.
#[allow(dead_code)]
#[derive(Clone, Debug)]
enum J {
    Null,
    Bool,
    Num,
    Str(String),
    Arr(Vec<J>),
    Obj(BTreeMap<String, J>),
}

struct P<'a> {
    s: &'a [u8],
    i: usize,
}

impl<'a> P<'a> {
    fn ws(&mut self) {
        while self.i < self.s.len() && matches!(self.s[self.i], b' ' | b'\n' | b'\r' | b'\t') {
            self.i += 1;
        }
    }
    fn eat(&mut self, c: u8) {
        self.ws();
        assert_eq!(self.s.get(self.i), Some(&c), "ledger JSON: expected '{}' at byte {}", c as char, self.i);
        self.i += 1;
    }
    fn val(&mut self) -> J {
        self.ws();
        match self.s[self.i] {
            b'{' => {
                self.i += 1;
                let mut m = BTreeMap::new();
                self.ws();
                if self.s[self.i] == b'}' {
                    self.i += 1;
                    return J::Obj(m);
                }
                loop {
                    self.ws();
                    let J::Str(k) = self.val() else { panic!("ledger JSON: object key") };
                    self.eat(b':');
                    let v = self.val();
                    m.insert(k, v);
                    self.ws();
                    if self.s[self.i] == b',' {
                        self.i += 1;
                    } else {
                        self.eat(b'}');
                        return J::Obj(m);
                    }
                }
            }
            b'[' => {
                self.i += 1;
                let mut v = Vec::new();
                self.ws();
                if self.s[self.i] == b']' {
                    self.i += 1;
                    return J::Arr(v);
                }
                loop {
                    v.push(self.val());
                    self.ws();
                    if self.s[self.i] == b',' {
                        self.i += 1;
                    } else {
                        self.eat(b']');
                        return J::Arr(v);
                    }
                }
            }
            b'"' => {
                self.i += 1;
                let mut out = Vec::new();
                loop {
                    let c = self.s[self.i];
                    self.i += 1;
                    match c {
                        b'"' => break,
                        b'\\' => {
                            let e = self.s[self.i];
                            self.i += 1;
                            match e {
                                b'n' => out.push(b'\n'),
                                b'r' => out.push(b'\r'),
                                b't' => out.push(b'\t'),
                                b'u' => {
                                    let h = std::str::from_utf8(&self.s[self.i..self.i + 4]).unwrap();
                                    let cp = u32::from_str_radix(h, 16).unwrap();
                                    self.i += 4;
                                    let mut buf = [0u8; 4];
                                    out.extend_from_slice(
                                        char::from_u32(cp).unwrap().encode_utf8(&mut buf).as_bytes(),
                                    );
                                }
                                other => out.push(other),
                            }
                        }
                        other => out.push(other),
                    }
                }
                J::Str(String::from_utf8(out).unwrap())
            }
            b'n' => {
                self.i += 4;
                J::Null
            }
            b't' => {
                self.i += 4;
                J::Bool
            }
            b'f' => {
                self.i += 5;
                J::Bool
            }
            _ => {
                while self.i < self.s.len() && matches!(self.s[self.i], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
                    self.i += 1;
                }
                J::Num
            }
        }
    }
}

fn obj(j: &J) -> &BTreeMap<String, J> {
    match j {
        J::Obj(m) => m,
        other => panic!("ledger JSON: expected object, got {other:?}"),
    }
}

fn s(j: &J) -> &str {
    match j {
        J::Str(x) => x,
        other => panic!("ledger JSON: expected string, got {other:?}"),
    }
}

/// What the committed ledger says about one file.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Committed {
    /// The file elaborated: its theorems (`name -> class`) and its True-typed open operators.
    Ok { theorems: BTreeMap<String, String>, open_ops: Vec<String> },
    /// The file was listed with this error code.
    #[allow(dead_code)]
    Error(String),
}

fn committed_ledger(text: &str) -> BTreeMap<String, Committed> {
    let root = P { s: text.as_bytes(), i: 0 }.val();
    let mut out = BTreeMap::new();
    for (file, entry) in obj(obj(&root).get("files").expect("ledger JSON: files")) {
        let e = obj(entry);
        if let Some(code) = e.get("error") {
            out.insert(file.clone(), Committed::Error(String::from(s(code))));
            continue;
        }
        let mut theorems = BTreeMap::new();
        if let Some(t) = e.get("theorems") {
            for (name, te) in obj(t) {
                theorems.insert(name.clone(), String::from(s(obj(te).get("class").expect("class"))));
            }
        }
        let mut open_ops = Vec::new();
        if let Some(J::Arr(ops)) = e.get("true_typed_open_ops") {
            for op in ops {
                open_ops.push(String::from(s(obj(op).get("name").expect("name"))));
            }
        }
        out.insert(file.clone(), Committed::Ok { theorems, open_ops });
    }
    out
}

/// `(regressions, improvements)` of `current` against the committed ledger.
///
/// Regressions (the writer needs `WEN4_FIDELITY_ALLOW_REGRESSION=1` to pass them):
/// - a theorem whose class got worse, or a new theorem that is not `typed`;
/// - a file that elaborated in the committed ledger and now fails, or is no longer listed;
/// - a theorem in the committed ledger that is gone while its file still elaborates (a removed
///   or renamed theorem counts too: the message says so, and the override is the way through);
/// - a new file that fails to parse or elaborate;
/// - a True-typed open operator `(file, name)` absent from the committed ledger.
fn compare(
    committed: &BTreeMap<String, Committed>,
    current: &BTreeMap<String, FileEntry>,
) -> (Vec<String>, Vec<String>) {
    let mut regressions = Vec::new();
    let mut improvements = Vec::new();
    for (file, old) in committed {
        let Committed::Ok { theorems: old_thms, .. } = old else { continue };
        match current.get(file) {
            None => regressions.push(format!(
                "{file}: elaborated in the ledger, now not listed (gone, or no longer declares a theorem, stage or open operator)"
            )),
            Some(FileEntry::Error(code)) => regressions.push(format!(
                "{file}: elaborated in the ledger, now fails with {code} ({} theorem(s) lost)",
                old_thms.len()
            )),
            Some(FileEntry::Ok { theorems, .. }) => {
                for (name, class) in old_thms {
                    if !theorems.contains_key(name) {
                        regressions.push(format!(
                            "{file} :: {name}: {class} theorem in the ledger is gone (removed or renamed?)"
                        ));
                    }
                }
            }
        }
    }
    for (file, entry) in current {
        let old = committed.get(file);
        let (theorems, ops) = match entry {
            FileEntry::Error(code) => {
                if old.is_none() {
                    regressions.push(format!("{file}: new file fails with {code}"));
                }
                continue;
            }
            FileEntry::Ok { theorems, true_typed_open_ops } => (theorems, true_typed_open_ops),
        };
        let (old_thms, old_ops) = match old {
            Some(Committed::Ok { theorems, open_ops }) => (Some(theorems), Some(open_ops)),
            _ => (None, None),
        };
        for (name, t) in theorems {
            match old_thms.and_then(|m| m.get(name)) {
                Some(old) => {
                    let (o, n) = (class_rank(old), class_rank(&t.class));
                    if n > o {
                        regressions.push(format!(
                            "{file} :: {name}: {old} -> {} (route {})",
                            t.class, t.route
                        ));
                    } else if n < o {
                        improvements.push(format!(
                            "{file} :: {name}: {old} -> {} (route {})",
                            t.class, t.route
                        ));
                    }
                }
                None => {
                    if t.class != FidelityClass::Typed.as_str() {
                        regressions.push(format!(
                            "{file} :: {name}: new theorem of class {} (route {})",
                            t.class, t.route
                        ));
                    }
                }
            }
        }
        for op in ops {
            if !old_ops.map_or(false, |o| o.contains(&op.name)) {
                regressions.push(format!(
                    "{file} :: {}: new open operator with kernel type True",
                    op.name
                ));
            }
        }
    }
    (regressions, improvements)
}

/// The ratchet decision shared by compare mode and the writer.
/// `Ok(Some(text))`: write `text`; `Ok(None)`: the committed ledger is current;
/// `Err(msg)`: fail with `msg`.
fn ratchet(
    committed_text: Option<&str>,
    current: &BTreeMap<String, FileEntry>,
    write: bool,
    allow_regression: bool,
    path: &Path,
) -> Result<Option<String>, String> {
    let rendered = render(current);
    let committed = committed_text.map(committed_ledger).unwrap_or_default();
    let (regressions, improvements) = compare(&committed, current);

    if write {
        if committed_text.is_some() && !regressions.is_empty() && !allow_regression {
            return Err(format!(
                "FIDELITY REGRESSION: refusing to write {} ({} item(s) would worsen or add to the non-typed set, lose an elaborated file or theorem, add a failing file or add a True-typed open operator; set WEN4_FIDELITY_ALLOW_REGRESSION=1 to override):\n  {}",
                path.display(),
                regressions.len(),
                regressions.join("\n  ")
            ));
        }
        return Ok(Some(rendered));
    }

    let Some(committed_text) = committed_text else {
        return Err(format!(
            "LEDGER STALE: {} is missing (regenerate with WEN4_WRITE_FIDELITY_LEDGER=1)",
            path.display()
        ));
    };
    if !regressions.is_empty() {
        return Err(format!(
            "FIDELITY REGRESSION: {} item(s) against {} (worse or new non-typed theorems, lost files or theorems, new failing files, new True-typed open operators):\n  {}",
            regressions.len(),
            path.display(),
            regressions.join("\n  ")
        ));
    }
    if !improvements.is_empty() {
        return Err(format!(
            "LEDGER STALE (regenerate with WEN4_WRITE_FIDELITY_LEDGER=1): {} theorem(s) improved:\n  {}",
            improvements.len(),
            improvements.join("\n  ")
        ));
    }
    if committed_text != rendered {
        let old: Vec<&str> = committed_text.lines().collect();
        let new: Vec<&str> = rendered.lines().collect();
        let first = old
            .iter()
            .zip(new.iter())
            .position(|(a, b)| a != b)
            .unwrap_or(old.len().min(new.len()));
        return Err(format!(
            "LEDGER STALE (regenerate with WEN4_WRITE_FIDELITY_LEDGER=1): {} differs from the recomputed ledger at line {}:\n  committed: {}\n  computed:  {}",
            path.display(),
            first + 1,
            old.get(first).unwrap_or(&"<end>"),
            new.get(first).unwrap_or(&"<end>")
        ));
    }
    Ok(None)
}

#[test]
fn statement_fidelity_ledger_ratchet() {
    let current = build_ledger();
    let path = ledger_path();
    let committed_text = fs::read_to_string(&path).ok();
    let write = std::env::var("WEN4_WRITE_FIDELITY_LEDGER").as_deref() == Ok("1");
    let allow = std::env::var("WEN4_FIDELITY_ALLOW_REGRESSION").as_deref() == Ok("1");
    match ratchet(committed_text.as_deref(), &current, write, allow, &path) {
        Ok(Some(text)) => {
            fs::write(&path, text).unwrap_or_else(|e| panic!("write {}: {}", path.display(), e))
        }
        Ok(None) => {}
        Err(msg) => panic!("{msg}"),
    }
}

/// Synthetic probes of the ratchet: every case must fail `FIDELITY REGRESSION` in compare mode,
/// be refused by the writer, and pass the writer only with the override.
#[test]
fn ratchet_probes() {
    fn ok(thms: &[(&str, &str)], ops: &[&str]) -> FileEntry {
        FileEntry::Ok {
            theorems: thms
                .iter()
                .map(|(n, c)| {
                    (String::from(*n), ThmEntry { route: String::from("Probe"), class: String::from(*c) })
                })
                .collect(),
            true_typed_open_ops: ops
                .iter()
                .map(|n| OpEntry { name: String::from(*n), refines: None, precond_clauses: vec![] })
                .collect(),
        }
    }
    fn err(code: &str) -> FileEntry {
        FileEntry::Error(String::from(code))
    }
    fn ledger(files: Vec<(&str, FileEntry)>) -> BTreeMap<String, FileEntry> {
        files.into_iter().map(|(f, e)| (String::from(f), e)).collect()
    }
    let path = Path::new("probe.json");
    let a_base = || ok(&[("t1", "typed"), ("t2", "template")], &["op"]);
    let base = ledger(vec![("a.wen4", a_base()), ("b.wen4", err("E-OLD"))]);
    let committed = render(&base);

    // Unchanged: passes, nothing to write.
    assert_eq!(ratchet(Some(&committed), &base, false, false, path), Ok(None));

    let cases: Vec<(&str, BTreeMap<String, FileEntry>)> = vec![
        (
            "A: worse class",
            ledger(vec![
                ("a.wen4", ok(&[("t1", "skeleton"), ("t2", "template")], &["op"])),
                ("b.wen4", err("E-OLD")),
            ]),
        ),
        (
            "B: new non-typed theorem",
            ledger(vec![
                ("a.wen4", ok(&[("t1", "typed"), ("t2", "template"), ("t3", "skeleton")], &["op"])),
                ("b.wen4", err("E-OLD")),
            ]),
        ),
        ("C: ok file now fails", ledger(vec![("a.wen4", err("E-NEW")), ("b.wen4", err("E-OLD"))])),
        ("D: ok file no longer listed", ledger(vec![("b.wen4", err("E-OLD"))])),
        (
            "E: theorem gone from an ok file",
            ledger(vec![("a.wen4", ok(&[("t1", "typed")], &["op"])), ("b.wen4", err("E-OLD"))]),
        ),
        (
            "F: new failing file",
            ledger(vec![("a.wen4", a_base()), ("b.wen4", err("E-OLD")), ("c.wen4", err("E-NEW"))]),
        ),
        (
            "G: new True-typed open operator",
            ledger(vec![
                ("a.wen4", ok(&[("t1", "typed"), ("t2", "template")], &["op", "op2"])),
                ("b.wen4", err("E-OLD")),
            ]),
        ),
    ];
    for (label, cur) in &cases {
        for write in [false, true] {
            match ratchet(Some(&committed), cur, write, false, path) {
                Err(m) if m.starts_with("FIDELITY REGRESSION") => {}
                other => panic!(
                    "probe {label} (write={write}): expected FIDELITY REGRESSION, got {other:?}"
                ),
            }
        }
        assert!(
            matches!(ratchet(Some(&committed), cur, true, true, path), Ok(Some(_))),
            "probe {label}: the override must let the writer through"
        );
    }

    // Improvements and benign drift: LEDGER STALE, and the writer accepts without the override.
    let improved = ledger(vec![
        ("a.wen4", ok(&[("t1", "typed"), ("t2", "typed")], &["op"])),
        ("b.wen4", err("E-OLD")),
    ]);
    let fixed = ledger(vec![
        ("a.wen4", ok(&[("t1", "typed"), ("t2", "template")], &[])),
        ("b.wen4", ok(&[("u", "typed")], &[])),
    ]);
    let recoded = ledger(vec![("a.wen4", a_base()), ("b.wen4", err("E-OTHER"))]);
    for (label, cur) in [
        ("improved", &improved),
        ("failing file fixed, operator closed", &fixed),
        ("failing file's error code changed", &recoded),
    ] {
        match ratchet(Some(&committed), cur, false, false, path) {
            Err(m) if m.starts_with("LEDGER STALE") => {}
            other => panic!("probe {label}: expected LEDGER STALE, got {other:?}"),
        }
        assert!(
            matches!(ratchet(Some(&committed), cur, true, false, path), Ok(Some(_))),
            "probe {label}: the writer must accept without the override"
        );
    }
}

/// The class order the ratchet relies on: typed is best, skeleton is worst.
#[test]
fn fidelity_class_order() {
    assert!(FidelityClass::Typed < FidelityClass::Template);
    assert!(FidelityClass::Template < FidelityClass::Skeleton);
    for c in [FidelityClass::Typed, FidelityClass::Template, FidelityClass::Skeleton] {
        assert_eq!(class_rank(c.as_str()) as usize, c as usize);
    }
}
