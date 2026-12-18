//! Silent-drop ledger for every `立运曰` routine in the repository (`wen/spec/exec_noop_ledger.json`).
//!
//! The execution compiler turns an unrecognised clause into a no-op and an unresolved name into a
//! read of a zeroed local, without an error. This test counts both over every `.wen4` file under
//! `wen/` that declares at least one `立运曰` routine, and ratchets the count:
//!
//! - default: recompute and compare with the ledger. A dropped clause, fallback read or compile
//!   error that the ledger does not list fails with `NOOP REGRESSION`; an entry the ledger lists
//!   that no longer occurs fails with `LEDGER STALE` (an improvement: rewrite the ledger to lock
//!   it in). Clause totals that drift without any entry changing only print a note.
//! - `WEN4_WRITE_NOOP_LEDGER=1`: rewrite the ledger. Refuses if it would add entries, unless
//!   `WEN4_NOOP_ALLOW_REGRESSION=1`.
//!
//! Grouping follows `src/bin/emit_wen4_dist.rs`: the 6 kernel files and the 6 compiler files are
//! each compiled as one module (routines call across files); every other file is compiled alone.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use daoli_wen4_exec::{
    compile_wen4_to_wasm, compile_wen4_to_wasm_strict, compile_wen4_to_wasm_with_diagnostics,
    ExecError, FallbackKind,
};

const KERNEL_FILES: [&str; 6] = [
    "核格壁.wen4",
    "核施域.wen4",
    "核层阶.wen4",
    "核项归约.wen4",
    "核境校验.wen4",
    "核证解码.wen4",
];

const COMPILER_FILES: [&str; 6] = [
    "编词法.wen4",
    "编句法.wen4",
    "编一动擦除.wen4",
    "编规范形.wen4",
    "编机码发射.wen4",
    "编主入口.wen4",
];

fn wen_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .canonicalize()
        .expect("canonical wen root")
}

fn ledger_path() -> PathBuf {
    wen_root().join("spec").join("exec_noop_ledger.json")
}

// ---------------------------------------------------------------------------------------------
// Collection
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Default)]
struct RoutineEntry {
    clauses: usize,
    comments: usize,
    noop: Vec<String>,
    skipped: Vec<String>,
    fallbacks: Vec<String>,
}

#[derive(Clone, Debug, Default)]
struct FileEntry {
    compiled_with: Vec<String>,
    compile_error: Option<String>,
    routines: Vec<(String, RoutineEntry)>,
}

fn walk_wen4(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else { return };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    entries.sort();
    for p in entries {
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if p.is_dir() {
            if matches!(name, "target" | "node_modules" | "dist" | ".git" | ".lake") {
                continue;
            }
            walk_wen4(&p, out);
        } else if name.ends_with(".wen4") {
            out.push(p);
        }
    }
}

fn rel(p: &Path) -> String {
    p.strip_prefix(wen_root())
        .expect("under wen/")
        .to_string_lossy()
        .replace('\\', "/")
}

fn fallback_text(kind: FallbackKind, text: &str) -> String {
    format!("{}:{}", kind.as_str(), text)
}

/// Compile one group and attribute each routine to its file.
fn collect_group(files: &[PathBuf], out: &mut BTreeMap<String, FileEntry>) {
    let names: Vec<String> = files.iter().map(|p| rel(p)).collect();
    let srcs: Vec<String> = files
        .iter()
        .map(|p| fs::read_to_string(p).unwrap_or_else(|e| panic!("read {}: {}", p.display(), e)))
        .collect();
    let refs: Vec<(&str, &str)> = names
        .iter()
        .zip(&srcs)
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();
    let compiled_with = if names.len() > 1 { names.clone() } else { Vec::new() };
    for n in &names {
        out.insert(
            n.clone(),
            FileEntry {
                compiled_with: compiled_with.clone(),
                ..FileEntry::default()
            },
        );
    }
    match compile_wen4_to_wasm_with_diagnostics(&refs) {
        Ok((art, diags)) => {
            // The diagnostics path must be byte-identical to the ordinary compiler.
            let plain = compile_wen4_to_wasm(&refs).expect("plain compile after diagnostics");
            assert_eq!(art.wasm_bytes, plain.wasm_bytes, "diagnostics changed bytes for {:?}", names);
            for r in diags.routines {
                let entry = out.get_mut(&names[r.source_index]).unwrap();
                let mut key = r.name.clone();
                let mut k = 2;
                while entry.routines.iter().any(|(n, _)| *n == key) {
                    key = format!("{}#{}", r.name, k);
                    k += 1;
                }
                entry.routines.push((
                    key,
                    RoutineEntry {
                        clauses: r.total_clauses,
                        comments: r.comment_clauses,
                        noop: r.noop_clauses.clone(),
                        skipped: r.skipped_clauses.clone(),
                        fallbacks: r
                            .fallbacks
                            .iter()
                            .map(|f| fallback_text(f.kind, &f.text))
                            .collect(),
                    },
                ));
            }
        }
        Err(e) => {
            for n in &names {
                out.get_mut(n).unwrap().compile_error = Some(e.code().to_string());
            }
        }
    }
}

fn has_routine(src: &str, name: &str) -> bool {
    daoli_wen4_exec::parse_wen4_sources(&[(name, src)])
        .map(|m| !m.exec_fns.is_empty())
        .unwrap_or(src.contains("立运曰"))
}

fn collect_all() -> BTreeMap<String, FileEntry> {
    let root = wen_root();
    let mut all = Vec::new();
    walk_wen4(&root, &mut all);

    let kernel: Vec<PathBuf> = KERNEL_FILES.iter().map(|f| root.join("wen4-kernel").join(f)).collect();
    let compiler: Vec<PathBuf> =
        COMPILER_FILES.iter().map(|f| root.join("wen4-compiler").join(f)).collect();

    let mut out = BTreeMap::new();
    collect_group(&kernel, &mut out);
    collect_group(&compiler, &mut out);
    for p in all {
        if kernel.contains(&p) || compiler.contains(&p) {
            continue;
        }
        let src = fs::read_to_string(&p).unwrap_or_default();
        if !src.contains("立运曰") || !has_routine(&src, &rel(&p)) {
            continue;
        }
        collect_group(&[p], &mut out);
    }
    out
}

// ---------------------------------------------------------------------------------------------
// JSON writing (deterministic, no dependencies)
// ---------------------------------------------------------------------------------------------

fn jstr(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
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

fn jarr(items: &[String], indent: &str) -> String {
    if items.is_empty() {
        return "[]".into();
    }
    let inner: Vec<String> = items.iter().map(|s| format!("{}  {}", indent, jstr(s))).collect();
    format!("[\n{}\n{}]", inner.join(",\n"), indent)
}

#[derive(Default, Clone, Copy)]
struct Totals {
    files: usize,
    routines: usize,
    routines_with_dropped_clauses: usize,
    routines_with_drops_or_fallbacks: usize,
    clauses: usize,
    dropped: usize,
    fallbacks: usize,
    compile_errors: usize,
}

impl Totals {
    fn add_file(&mut self, f: &FileEntry) {
        self.files += 1;
        if f.compile_error.is_some() {
            self.compile_errors += 1;
        }
        for (_, r) in &f.routines {
            self.routines += 1;
            self.clauses += r.clauses;
            let d = r.noop.len() + r.skipped.len();
            self.dropped += d;
            self.fallbacks += r.fallbacks.len();
            if d > 0 {
                self.routines_with_dropped_clauses += 1;
            }
            if d + r.fallbacks.len() > 0 {
                self.routines_with_drops_or_fallbacks += 1;
            }
        }
    }

    fn frac(n: usize, d: usize) -> String {
        if d == 0 {
            "0.0000".into()
        } else {
            format!("{:.4}", n as f64 / d as f64)
        }
    }

    fn json(&self, indent: &str) -> String {
        format!(
            "{{\n{i}  \"files\": {},\n{i}  \"routines\": {},\n{i}  \"routines_with_dropped_clauses\": {},\n{i}  \"routines_with_drops_or_fallbacks\": {},\n{i}  \"clauses\": {},\n{i}  \"dropped_clauses\": {},\n{i}  \"dropped_fraction\": {},\n{i}  \"fallback_reads\": {},\n{i}  \"fallback_reads_per_clause\": {},\n{i}  \"compile_errors\": {}\n{i}}}",
            self.files,
            self.routines,
            self.routines_with_dropped_clauses,
            self.routines_with_drops_or_fallbacks,
            self.clauses,
            self.dropped,
            Self::frac(self.dropped, self.clauses),
            self.fallbacks,
            Self::frac(self.fallbacks, self.clauses),
            self.compile_errors,
            i = indent
        )
    }
}

fn dir_of(path: &str) -> String {
    match path.rsplit_once('/') {
        Some((d, _)) => d.to_string(),
        None => ".".into(),
    }
}

fn render(all: &BTreeMap<String, FileEntry>) -> String {
    let mut total = Totals::default();
    let mut by_dir: BTreeMap<String, Totals> = BTreeMap::new();
    for (path, f) in all {
        total.add_file(f);
        by_dir.entry(dir_of(path)).or_default().add_file(f);
    }

    let mut ranked: Vec<(usize, usize, String, String)> = Vec::new();
    for (path, f) in all {
        for (name, r) in &f.routines {
            let d = r.noop.len() + r.skipped.len();
            if d > 0 {
                ranked.push((d, r.clauses, path.clone(), name.clone()));
            }
        }
    }
    ranked.sort_by(|a, b| b.0.cmp(&a.0).then(a.2.cmp(&b.2)).then(a.3.cmp(&b.3)));

    let mut o = String::new();
    o.push_str("{\n");
    o.push_str("  \"schema\": \"wen4-exec-noop-ledger/2\",\n");
    o.push_str("  \"generated_by\": \"wen/crates/daoli-wen4-exec/tests/noop_ledger.rs (WEN4_WRITE_NOOP_LEDGER=1)\",\n");
    o.push_str(&format!(
        "  \"meaning\": {},\n",
        jstr("Silent drops of the 立运曰 execution compiler. noop: clauses parsed to ExecStmt::NoOp (no bytes emitted). skipped: raw clauses the structured parser stepped over (never in the AST; one entry may hold several statements), plus 分（无臂） for a 分 whose arms were all skipped. fallbacks, every occurrence: var:/field: a read of a local no parameter or earlier store defined (reads 0; flow-insensitive, so a lower bound); tag: an unknown 或属 tag (compared with 0); tagless-arm: a 或属 arm under a 分 without subject (always taken, later arms unreachable); arity: callee:given/arity, missing args passed as 0, extra args never emitted; ctor-arity: ctor:given/fields, heap cell laid out by the args given; unknown-call: emitted as 0; fn-as-value: a routine of arity > 0 read as its function index; record-pad / record-truncate: record literal fields filled with 0 / values never stored; empty: an empty expression read as 0 (text: enclosing clause). clauses: a rough denominator in mixed units: statement nodes of the body, recursively (comma pieces, and each 若/循至/分 once; 或 guards not counted), excluding 辞曰 comments, plus skipped entries. routines_with_dropped_clauses counts noop/skipped only; routines_with_drops_or_fallbacks also counts fallbacks. Files that fail to compile add no routines or clauses. Kernel and compiler files are compiled as one module per directory, as emit_wen4_dist does; other files alone.")
    ));
    o.push_str(&format!("  \"totals\": {},\n", total.json("  ")));
    o.push_str("  \"by_directory\": {\n");
    let dirs: Vec<String> = by_dir
        .iter()
        .map(|(d, t)| format!("    {}: {}", jstr(d), t.json("    ")))
        .collect();
    o.push_str(&dirs.join(",\n"));
    o.push_str("\n  },\n");
    o.push_str("  \"most_dropped_routines\": [\n");
    let top: Vec<String> = ranked
        .iter()
        .take(10)
        .map(|(d, c, p, n)| {
            format!(
                "    {{\"file\": {}, \"routine\": {}, \"dropped_clauses\": {}, \"clauses\": {}}}",
                jstr(p),
                jstr(n),
                d,
                c
            )
        })
        .collect();
    o.push_str(&top.join(",\n"));
    o.push_str("\n  ],\n");
    o.push_str("  \"files\": {\n");
    let mut file_parts = Vec::new();
    for (path, f) in all {
        let mut fp = format!("    {}: {{\n", jstr(path));
        if !f.compiled_with.is_empty() {
            fp.push_str(&format!("      \"compiled_with\": {},\n", jarr(&f.compiled_with, "      ")));
        }
        fp.push_str(&format!(
            "      \"compile_error\": {},\n",
            f.compile_error.as_deref().map(jstr).unwrap_or_else(|| "null".into())
        ));
        let mut rparts = Vec::new();
        for (name, r) in &f.routines {
            rparts.push(format!(
                "        {}: {{\n          \"clauses\": {},\n          \"comments\": {},\n          \"noop\": {},\n          \"skipped\": {},\n          \"fallbacks\": {}\n        }}",
                jstr(name),
                r.clauses,
                r.comments,
                jarr(&r.noop, "          "),
                jarr(&r.skipped, "          "),
                jarr(&r.fallbacks, "          ")
            ));
        }
        if rparts.is_empty() {
            fp.push_str("      \"routines\": {}\n    }");
        } else {
            fp.push_str(&format!("      \"routines\": {{\n{}\n      }}\n    }}", rparts.join(",\n")));
        }
        file_parts.push(fp);
    }
    o.push_str(&file_parts.join(",\n"));
    o.push_str("\n  }\n}\n");
    o
}

// ---------------------------------------------------------------------------------------------
// Minimal JSON reader (enough for the ledger)
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum J {
    Null,
    Bool,
    Num,
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

impl J {
    fn get(&self, k: &str) -> Option<&J> {
        match self {
            J::Obj(v) => v.iter().find(|(kk, _)| kk == k).map(|(_, v)| v),
            _ => None,
        }
    }
}

struct Rd<'a> {
    c: Vec<char>,
    i: usize,
    _s: &'a str,
}

impl<'a> Rd<'a> {
    fn ws(&mut self) {
        while self.i < self.c.len() && self.c[self.i].is_whitespace() {
            self.i += 1;
        }
    }
    fn val(&mut self) -> J {
        self.ws();
        match self.c[self.i] {
            '{' => {
                self.i += 1;
                let mut v = Vec::new();
                self.ws();
                if self.c[self.i] == '}' {
                    self.i += 1;
                    return J::Obj(v);
                }
                loop {
                    self.ws();
                    let J::Str(k) = self.val() else { panic!("ledger: object key") };
                    self.ws();
                    assert_eq!(self.c[self.i], ':', "ledger: expected ':'");
                    self.i += 1;
                    let x = self.val();
                    v.push((k, x));
                    self.ws();
                    let ch = self.c[self.i];
                    self.i += 1;
                    if ch == '}' {
                        return J::Obj(v);
                    }
                    assert_eq!(ch, ',', "ledger: expected ','");
                }
            }
            '[' => {
                self.i += 1;
                let mut v = Vec::new();
                self.ws();
                if self.c[self.i] == ']' {
                    self.i += 1;
                    return J::Arr(v);
                }
                loop {
                    v.push(self.val());
                    self.ws();
                    let ch = self.c[self.i];
                    self.i += 1;
                    if ch == ']' {
                        return J::Arr(v);
                    }
                    assert_eq!(ch, ',', "ledger: expected ','");
                }
            }
            '"' => {
                self.i += 1;
                let mut s = String::new();
                loop {
                    let ch = self.c[self.i];
                    self.i += 1;
                    match ch {
                        '"' => return J::Str(s),
                        '\\' => {
                            let e = self.c[self.i];
                            self.i += 1;
                            match e {
                                'n' => s.push('\n'),
                                'r' => s.push('\r'),
                                't' => s.push('\t'),
                                'u' => {
                                    let h: String = self.c[self.i..self.i + 4].iter().collect();
                                    self.i += 4;
                                    s.push(char::from_u32(u32::from_str_radix(&h, 16).unwrap()).unwrap());
                                }
                                other => s.push(other),
                            }
                        }
                        c => s.push(c),
                    }
                }
            }
            'n' => {
                self.i += 4;
                J::Null
            }
            't' => {
                self.i += 4;
                J::Bool
            }
            'f' => {
                self.i += 5;
                J::Bool
            }
            _ => {
                while self.i < self.c.len() && "+-0123456789.eE".contains(self.c[self.i]) {
                    self.i += 1;
                }
                J::Num
            }
        }
    }
}

fn parse_json(s: &str) -> J {
    let mut r = Rd {
        c: s.chars().collect(),
        i: 0,
        _s: s,
    };
    r.val()
}

// ---------------------------------------------------------------------------------------------
// Ratchet
// ---------------------------------------------------------------------------------------------

/// Multiset of ledger entries: `file \t routine \t category \t text` -> count.
type Entries = BTreeMap<String, usize>;

fn entries_of(all: &BTreeMap<String, FileEntry>) -> Entries {
    let mut e = Entries::new();
    for (path, f) in all {
        if let Some(err) = &f.compile_error {
            *e.entry(format!("{}\t-\tcompile_error\t{}", path, err)).or_default() += 1;
        }
        for (name, r) in &f.routines {
            for (cat, list) in [("noop", &r.noop), ("skipped", &r.skipped), ("fallback", &r.fallbacks)] {
                for t in list {
                    *e.entry(format!("{}\t{}\t{}\t{}", path, name, cat, t)).or_default() += 1;
                }
            }
        }
    }
    e
}

fn strs(j: Option<&J>) -> Vec<String> {
    match j {
        Some(J::Arr(v)) => v
            .iter()
            .filter_map(|x| if let J::Str(s) = x { Some(s.clone()) } else { None })
            .collect(),
        _ => Vec::new(),
    }
}

fn entries_of_ledger(j: &J) -> Entries {
    let mut e = Entries::new();
    let Some(J::Obj(files)) = j.get("files") else { panic!("ledger: missing files") };
    for (path, f) in files {
        if let Some(J::Str(err)) = f.get("compile_error") {
            *e.entry(format!("{}\t-\tcompile_error\t{}", path, err)).or_default() += 1;
        }
        if let Some(J::Obj(rs)) = f.get("routines") {
            for (name, r) in rs {
                for (cat, key) in [("noop", "noop"), ("skipped", "skipped"), ("fallback", "fallbacks")] {
                    for t in strs(r.get(key)) {
                        *e.entry(format!("{}\t{}\t{}\t{}", path, name, cat, t)).or_default() += 1;
                    }
                }
            }
        }
    }
    e
}

/// `(a - b)` as multiset, rendered one line per surplus occurrence.
fn surplus(a: &Entries, b: &Entries) -> Vec<String> {
    let mut out = Vec::new();
    for (k, &n) in a {
        let m = b.get(k).copied().unwrap_or(0);
        if n > m {
            out.push(format!("{} (x{})", k.replace('\t', " | "), n - m));
        }
    }
    out
}

#[test]
fn noop_ledger_ratchet() {
    let all = collect_all();
    let rendered = render(&all);
    let now = entries_of(&all);
    let path = ledger_path();
    let old_text = fs::read_to_string(&path).ok();
    let old = old_text.as_deref().map(|t| entries_of_ledger(&parse_json(t)));

    let write = std::env::var("WEN4_WRITE_NOOP_LEDGER").as_deref() == Ok("1");
    let allow = std::env::var("WEN4_NOOP_ALLOW_REGRESSION").as_deref() == Ok("1");

    if write {
        if let Some(old) = &old {
            let grown = surplus(&now, old);
            if !grown.is_empty() && !allow {
                panic!(
                    "NOOP REGRESSION: refusing to write a ledger with {} new silent drop(s); set WEN4_NOOP_ALLOW_REGRESSION=1 to accept them:\n{}",
                    grown.len(),
                    grown.join("\n")
                );
            }
        }
        fs::write(&path, &rendered).expect("write ledger");
        eprintln!("wrote {}", path.display());
        return;
    }

    let Some(old) = old else {
        panic!(
            "LEDGER STALE: {} is missing; run with WEN4_WRITE_NOOP_LEDGER=1",
            path.display()
        );
    };
    let grown = surplus(&now, &old);
    if !grown.is_empty() {
        panic!(
            "NOOP REGRESSION: {} silent drop(s) not in {}:\n{}",
            grown.len(),
            path.display(),
            grown.join("\n")
        );
    }
    let shrunk = surplus(&old, &now);
    if !shrunk.is_empty() {
        panic!(
            "LEDGER STALE: {} ledger entr(ies) no longer occur (an improvement); lock it in with WEN4_WRITE_NOOP_LEDGER=1:\n{}",
            shrunk.len(),
            shrunk.join("\n")
        );
    }
    if old_text.as_deref() != Some(rendered.as_str()) {
        eprintln!(
            "note: {} entries match, but clause totals or layout drifted; rewrite with WEN4_WRITE_NOOP_LEDGER=1 to refresh the counts",
            path.display()
        );
    }
}

// ---------------------------------------------------------------------------------------------
// Strict entry point
// ---------------------------------------------------------------------------------------------

#[test]
fn strict_accepts_clean_subtractive_gcd() {
    let src = fs::read_to_string(
        wen_root()
            .join("tests")
            .join("wen4_corpus")
            .join("08_turing_gcd_subtractive.wen4"),
    )
    .expect("read 08");
    let srcs = [("08_turing_gcd_subtractive.wen4", src.as_str())];
    let (_, diags) = compile_wen4_to_wasm_with_diagnostics(&srcs).expect("diagnose 08");
    assert!(diags.is_clean(), "08 is expected clean: {:?}", diags);
    let strict = compile_wen4_to_wasm_strict(&srcs).expect("strict 08");
    let plain = compile_wen4_to_wasm(&srcs).expect("plain 08");
    assert_eq!(strict.wasm_bytes, plain.wasm_bytes);
}

const DIRTY: &str = "立运曰加一，入甲属自然数：
  令乙为甲益一；
  默念乙之数；
  返乙益丙。乃止。
";

#[test]
fn strict_names_first_dropped_clause() {
    let srcs = [("dirty.wen4", DIRTY)];
    // The ordinary compiler accepts it silently.
    compile_wen4_to_wasm(&srcs).expect("plain compile accepts dirty routine");

    let (_, diags) = compile_wen4_to_wasm_with_diagnostics(&srcs).expect("diagnose dirty");
    let r = &diags.routines[0];
    assert_eq!(r.name, "加一");
    assert_eq!(r.noop_clauses, vec!["默念乙之数".to_string()]);
    assert_eq!(r.total_clauses, 3);
    assert_eq!(r.fallbacks.len(), 1);
    assert_eq!(r.fallbacks[0].kind, FallbackKind::Var);
    assert_eq!(r.fallbacks[0].text, "丙");
    assert!(r.fallbacks[0].fresh_slot);

    match compile_wen4_to_wasm_strict(&srcs) {
        Err(ExecError::SilentDrop { routine, kind, text }) => {
            assert_eq!(routine, "加一");
            assert_eq!(kind, "noop");
            assert_eq!(text, "默念乙之数");
        }
        other => panic!("expected SilentDrop, got {:?}", other),
    }
}

#[test]
fn strict_names_fallback_when_no_clause_is_dropped() {
    let src = "立运曰读前，入甲属自然数：
  令乙为乙益甲；
  返乙。乃止。
";
    let srcs = [("fallback.wen4", src)];
    match compile_wen4_to_wasm_strict(&srcs) {
        Err(e @ ExecError::SilentDrop { .. }) => {
            assert_eq!(e.code(), "E-EXEC-SILENT-DROP");
            let ExecError::SilentDrop { routine, kind, text } = e else { unreachable!() };
            assert_eq!((routine.as_str(), kind, text.as_str()), ("读前", "fallback-var", "乙"));
        }
        other => panic!("expected SilentDrop, got {:?}", other),
    }
    // `乙` exists as a slot (created by the enclosing `令`) but holds nothing yet.
    let (_, d) = compile_wen4_to_wasm_with_diagnostics(&srcs).unwrap();
    assert!(!d.routines[0].fallbacks[0].fresh_slot);
}

#[test]
fn strict_names_over_applied_call_and_bytes_are_unchanged() {
    // `加一` takes one argument; the call passes two. The second argument (with its own
    // undefined read of `丁`) is never emitted.
    let src = "立运曰加一，入甲属自然数：
  返甲益一。乃止。

立运曰用之，入乙属自然数：
  令丙为加一以乙、丁；
  返丙。乃止。
";
    let srcs = [("arity.wen4", src)];
    let plain = compile_wen4_to_wasm(&srcs).expect("plain compile accepts over-applied call");
    let (art, diags) = compile_wen4_to_wasm_with_diagnostics(&srcs).expect("diagnose");
    assert_eq!(art.wasm_bytes, plain.wasm_bytes);
    let r = diags.routines.iter().find(|r| r.name == "用之").expect("用之");
    let arity: Vec<&str> = r
        .fallbacks
        .iter()
        .filter(|f| f.kind == FallbackKind::CallArity)
        .map(|f| f.text.as_str())
        .collect();
    assert_eq!(arity, vec!["加一:2/1"], "{:?}", r);
    match compile_wen4_to_wasm_strict(&srcs) {
        Err(ExecError::SilentDrop { routine, kind, text }) => {
            assert_eq!((routine.as_str(), kind, text.as_str()), ("用之", "fallback-arity", "加一:2/1"));
        }
        other => panic!("expected SilentDrop, got {:?}", other),
    }
}

#[test]
fn record_padding_and_empty_return_are_reported() {
    let src = "立定域曰对，具左属自然数、右属自然数。

立运曰造，入甲属自然数：
  令乙为对以甲；
  返。乃止。
";
    let srcs = [("pad.wen4", src)];
    let (_, diags) = compile_wen4_to_wasm_with_diagnostics(&srcs).expect("diagnose");
    let r = &diags.routines[0];
    let kinds: Vec<(FallbackKind, &str)> = r.fallbacks.iter().map(|f| (f.kind, f.text.as_str())).collect();
    assert!(kinds.contains(&(FallbackKind::RecordPad, "对:1/2")), "{:?}", kinds);
    assert!(kinds.iter().any(|(k, _)| *k == FallbackKind::EmptyExpr), "{:?}", kinds);
}
