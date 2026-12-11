//! The ledger (`wen/spec/elab_native_ledger.json`) and the statement tables
//! (`tests/data/*.tsv`) rendered from a [`Measurement`]. Nothing here is timed.

use std::collections::{BTreeMap, BTreeSet};

use crate::measure::{DeclRec, Faith, FileRec, Limit, Measurement, ThmRec, ASPECTS};
use crate::port::Refusal;
use crate::util::J;

pub const SCHEMA: &str = "wen4-elab-native-ledger/v3";

fn n(x: usize) -> J {
    J::N(x as u64)
}

fn s(x: &str) -> J {
    J::S(String::from(x))
}

fn bump(m: &mut BTreeMap<String, usize>, k: &str) {
    *m.entry(String::from(k)).or_default() += 1;
}

fn map_j(m: &BTreeMap<String, usize>) -> J {
    let mut o = J::obj();
    for (k, v) in m {
        o.set(k, n(*v));
    }
    o
}

/// What one record's refusal says, as `(kind, detail)`.
pub fn refusal_text(r: &Refusal, name_of: &dyn Fn(u32) -> String) -> (&'static str, String) {
    match r {
        Refusal::Construct(c) => ("construct", String::from(c.as_str())),
        Refusal::DependsOnRefused { dep } => ("depends-on-refused", format!("{} {}", dep, name_of(*dep))),
        Refusal::DependsOnUnadmitted { dep } => ("depends-on-unadmitted", format!("{} {}", dep, name_of(*dep))),
        Refusal::DependsOnUnoffered { dep } => ("depends-on-unoffered", format!("{} {}", dep, name_of(*dep))),
        Refusal::Admission(m) => ("admission", m.clone()),
    }
}

/// The kernel declaration kind as the ledger names it. A kernel `Theorem` declaration is a
/// certificate, not a count of theorems: historical certificates of sentences that are not yet
/// formalised are kernel theorem declarations too, so the ledger never calls them `theorem`.
pub fn ledger_kind(kind: &str) -> &str {
    match kind {
        "theorem" => "kernel_theorem_declaration",
        k => k,
    }
}

/// Counts over a group of declaration records.
#[derive(Clone, Debug, Default)]
pub struct Counts {
    pub declarations: usize,
    pub by_kind: BTreeMap<String, usize>,
    pub translated: usize,
    pub admitted: usize,
    pub pure_admitted: usize,
    pub refereed: usize,
    /// Of those, taken only at raised size limits.
    pub refereed_raised: usize,
    pub faith: BTreeMap<String, usize>,
    /// aspect → verdict → count, over the declarations that came back from the referee.
    pub faith_by_aspect: BTreeMap<String, BTreeMap<String, usize>>,
    /// `none`, `zero`, `positive`: the source declarations' strata as kernel-v2 has them.
    pub source_stratum: BTreeMap<String, usize>,
    /// Admitted declarations whose non-top precondition header was left behind.
    pub precondition_headers_set_aside: usize,
    /// Of those, the ones whose header named a declaration it refines (`refines_decl`).
    pub refines_decl_set_aside: usize,
    pub refused: BTreeMap<String, usize>,
    pub referee_refused: usize,
    pub said: usize,
    pub said_with_placeholders: usize,
}

impl Counts {
    pub fn add(&mut self, d: &DeclRec) {
        self.declarations += 1;
        bump(&mut self.by_kind, ledger_kind(d.kind));
        self.translated += d.translated as usize;
        if d.admitted() {
            self.admitted += 1;
            if d.wall.map_or(false, |w| w.is_pure_li()) {
                self.pure_admitted += 1;
            }
        }
        if let Some(r) = &d.refusal {
            bump(&mut self.refused, refusal_text(r, &|_| String::new()).0);
        }
        match &d.referee {
            Some(Ok(l)) => {
                self.refereed += 1;
                if *l == Limit::Raised {
                    self.refereed_raised += 1;
                }
            }
            Some(Err(_)) => self.referee_refused += 1,
            None => {}
        }
        if let Some(f) = d.faith {
            bump(&mut self.faith, f.as_str());
        }
        for (a, f) in &d.aspects {
            bump(self.faith_by_aspect.entry(String::from(*a)).or_default(), f.as_str());
        }
        bump(
            &mut self.source_stratum,
            match d.stratum_src {
                None => "none",
                Some(0) => "zero",
                Some(_) => "positive",
            },
        );
        if d.admitted() && d.precond {
            self.precondition_headers_set_aside += 1;
            self.refines_decl_set_aside += d.refines as usize;
        }
        self.said += matches!(d.classical, Some(Ok(_))) as usize;
        self.said_with_placeholders += matches!(d.classical_ph, Some(Ok(_))) as usize;
    }

    pub fn faithful(&self) -> usize {
        [Faith::Identical, Faith::IdenticalUpToRoles]
            .iter()
            .map(|f| self.faith.get(f.as_str()).copied().unwrap_or(0))
            .sum()
    }

    pub fn json(&self) -> J {
        let mut o = J::obj();
        o.set("declarations", n(self.declarations))
            .set("by_kernel_declaration_kind", map_j(&self.by_kind))
            .set("translated", n(self.translated))
            .set("admitted_by_wen_li", n(self.admitted))
            .set("admitted_pure", n(self.pure_admitted))
            .set("through_referee", n(self.refereed))
            .set("through_referee_only_at_raised_limits", n(self.refereed_raised))
            .set("referee_refused", n(self.referee_refused))
            .set("statement_back_from_kernel", map_j(&self.faith))
            .set("faithfulness_by_aspect", {
                let mut o = J::obj();
                for (a, m) in &self.faith_by_aspect {
                    o.set(a, map_j(m));
                }
                o
            })
            .set("source_stratum", map_j(&self.source_stratum))
            .set("precondition_headers_set_aside", n(self.precondition_headers_set_aside))
            .set("refines_decl_set_aside", n(self.refines_decl_set_aside))
            .set("faithful_identical", n(self.faithful()))
            .set("refused", map_j(&self.refused))
            .set("classical_said", n(self.said))
            .set("classical_said_with_placeholders", n(self.said_with_placeholders));
        o
    }
}

/// Theorem counts by fidelity class and stage.
#[derive(Clone, Debug, Default)]
pub struct ThmCounts {
    /// class → stage → count.
    pub by_class: BTreeMap<String, BTreeMap<String, usize>>,
}

pub const STAGES: [&str; 10] = [
    "certificates",
    "theorems",
    "not_yet_formalised",
    "translated",
    "admitted_by_wen_li",
    "through_referee",
    "through_referee_at_default_limits",
    "faithful_identical",
    "classical_said",
    "classical_said_with_placeholders",
];

impl ThmCounts {
    pub fn add(&mut self, t: &ThmRec, d: &DeclRec) {
        let m = self.by_class.entry(String::from(t.class)).or_insert_with(|| {
            STAGES.iter().map(|s| (String::from(*s), 0)).collect()
        });
        let hits = [
            true,
            t.disposition == "checks_the_written_sentence",
            t.disposition == "not_yet_formalised",
            d.translated,
            d.admitted(),
            d.refereed(),
            matches!(d.referee, Some(Ok(Limit::Default))),
            d.faithful(),
            matches!(d.classical, Some(Ok(_))),
            matches!(d.classical_ph, Some(Ok(_))),
        ];
        for (st, h) in STAGES.iter().zip(hits) {
            *m.get_mut(*st).unwrap() += h as usize;
        }
    }

    pub fn merge(&mut self, o: &ThmCounts) {
        for (c, m) in &o.by_class {
            let e = self.by_class.entry(c.clone()).or_default();
            for (k, v) in m {
                *e.entry(k.clone()).or_default() += v;
            }
        }
    }

    pub fn json(&self) -> J {
        let mut o = J::obj();
        let mut all: BTreeMap<String, usize> = BTreeMap::new();
        for (c, m) in &self.by_class {
            o.set(c, map_j(m));
            for (k, v) in m {
                *all.entry(k.clone()).or_default() += v;
            }
        }
        o.set("all", map_j(&all));
        o
    }
}

fn refusals(recs: &[DeclRec], name_of: &dyn Fn(u32) -> String) -> J {
    let mut v = Vec::new();
    for d in recs {
        let mut push = |stage: &str, kind: &str, detail: String| {
            let mut o = J::obj();
            o.set("id", J::N(u64::from(d.id)))
                .set("name", s(&d.name))
                .set("decl_kind", s(ledger_kind(d.kind)))
                .set("stage", s(stage))
                .set("refusal", s(kind))
                .set("detail", J::S(detail));
            v.push(o);
        };
        if let Some(r) = &d.refusal {
            let (k, detail) = refusal_text(r, name_of);
            let stage = if r.is_translation() { "translation" } else { "admission" };
            push(stage, k, detail);
        }
        if let Some(Err(e)) = &d.referee {
            push("referee", "referee", e.clone());
        }
        if let Some(f) = d.faith {
            if !f.is_identical() {
                let off: Vec<String> = d
                    .aspects
                    .iter()
                    .filter(|(_, g)| !g.is_identical())
                    .map(|(a, g)| format!("{a}: {}", g.as_str()))
                    .collect();
                push("faithfulness", f.as_str(), off.join("; "));
            }
        }
    }
    J::Arr(v)
}

fn group_json(recs: &[DeclRec], name_of: &dyn Fn(u32) -> String) -> J {
    let mut c = Counts::default();
    recs.iter().for_each(|d| c.add(d));
    let mut o = c.json();
    o.set("refusals", refusals(recs, name_of));
    o
}

fn thm_counts(ts: &[ThmRec], set_aside: bool) -> ThmCounts {
    let mut c = ThmCounts::default();
    for t in ts {
        c.add(t, if set_aside { &t.set_aside } else { &t.strict });
    }
    c
}

/// One file's ledger entry.
pub fn file_json(f: &FileRec) -> J {
    let mut o = J::obj();
    match &f.body {
        Err(code) => {
            o.set("error", s(code));
        }
        Ok(b) => {
            let names: BTreeMap<u32, String> = b.strict.iter().map(|d| (d.id, d.name.clone())).collect();
            let name_of = |id: u32| names.get(&id).cloned().unwrap_or_default();
            o.set("strict", group_json(&b.strict, &name_of))
                .set("precondition_set_aside", group_json(&b.set_aside, &name_of))
                .set(
                    "certificates_with_precondition_header",
                    n(b.theorems.iter().filter(|t| t.precond_header).count()),
                );
            let mut th = J::obj();
            th.set("strict", thm_counts(&b.theorems, false).json())
                .set("precondition_set_aside", thm_counts(&b.theorems, true).json());
            o.set("kernel_certificates", th);
        }
    }
    o
}

/// The prelude's ledger entry.
pub fn prelude_json(m: &Measurement) -> J {
    let names: BTreeMap<u32, String> = m.prelude_recs().map(|d| (d.id, d.name.clone())).collect();
    let name_of = |id: u32| names.get(&id).cloned().unwrap_or_default();
    let mut secs = J::obj();
    for (label, recs) in &m.sections {
        secs.set(label, group_json(recs, &name_of));
    }
    let all: Vec<DeclRec> = m.prelude_recs().cloned().collect();
    let mut tot = Counts::default();
    all.iter().for_each(|d| tot.add(d));
    let mut o = J::obj();
    o.set("sections", secs)
        .set("totals", tot.json())
        .set("constants_with_ctors_and_recursors", n(m.prelude.env.len()))
        .set("surface_names", n(m.prelude.names.len()));
    o
}

/// The whole ledger.
pub fn ledger(m: &Measurement) -> J {
    let mut files = J::obj();
    let (mut ok, mut failed) = (0usize, 0usize);
    let (mut strict, mut aside) = (Counts::default(), Counts::default());
    let (mut ts, mut ta) = (ThmCounts::default(), ThmCounts::default());
    let mut hdr = 0usize;
    for f in &m.files {
        files.set(&f.rel, file_json(f));
        match &f.body {
            Err(_) => failed += 1,
            Ok(b) => {
                ok += 1;
                b.strict.iter().for_each(|d| strict.add(d));
                b.set_aside.iter().for_each(|d| aside.add(d));
                ts.merge(&thm_counts(&b.theorems, false));
                ta.merge(&thm_counts(&b.theorems, true));
                hdr += b.theorems.iter().filter(|t| t.precond_header).count();
            }
        }
    }
    let mut thm = J::obj();
    thm.set("strict", ts.json()).set("precondition_set_aside", ta.json());
    let mut tot = J::obj();
    tot.set("files", n(ok + failed))
        .set("files_elaborated", n(ok))
        .set("files_failed", n(failed))
        .set("file_declarations_strict", strict.json())
        .set("file_declarations_precondition_set_aside", aside.json())
        .set("kernel_certificates", thm)
        .set("certificates_with_precondition_header", n(hdr));
    let mut o = J::obj();
    o.set("faithfulness_compares", J::Arr(ASPECTS.iter().map(|a| s(a)).collect()));
    o.set("schema", s(SCHEMA)).set("prelude", prelude_json(m)).set("files", files).set("totals", tot);
    o
}

fn cell(x: &str) -> String {
    x.replace(['\t', '\r'], " ").replace('\n', " ")
}

fn fate(d: &DeclRec) -> String {
    match &d.refusal {
        Some(r) => {
            let (k, detail) = refusal_text(r, &|_| String::new());
            format!("no: {k} {}", detail.trim())
        }
        None => match (&d.referee, d.faith) {
            (Some(Ok(l)), Some(f)) => format!(
                "yes; referee yes{}; statement {}",
                if *l == Limit::Raised { " (raised size limits)" } else { "" },
                f.as_str()
            ),
            (Some(Err(e)), _) => format!("yes; referee no: {e}"),
            _ => String::from("yes; walled, not sent to the referee"),
        },
    }
}

/// The classical text of a theorem row. The skin says every kernel theorem declaration with the
/// heading `立律曰`, which announces a law; a historical certificate of a sentence that is not
/// yet formalised gets a heading that says what it is instead.
fn said_thm(t: &ThmRec) -> (String, String) {
    let fix = |c: &Option<Result<String, String>>| -> String {
        let text = said(c);
        if t.disposition != "not_yet_formalised" {
            return text;
        }
        let Some(rest) = text.strip_prefix("立律曰历史证") else { return text };
        let Some((name, body)) = rest.split_once('。') else { return text };
        let what = if t.class == "template" { "模板" } else { "恒真骨架" };
        format!("历史证书曰{name}，所证者为{what}，非所写之句，尚未形式化：{}", body.trim_start())
    };
    (fix(&t.set_aside.classical), fix(&t.set_aside.classical_ph))
}

fn said(c: &Option<Result<String, String>>) -> String {
    match c {
        Some(Ok(t)) => cell(t.trim_end()),
        Some(Err(e)) => cell(&format!("(none: {e})")),
        None => String::from("(none: not admitted)"),
    }
}

pub const TSV_HEADER: &str = "file\tstatement\tfidelity_class\troute\tdisposition\tcertificate_admitted_strict\tcertificate_admitted_precondition_set_aside\tcertificate_classical_elaborator_names\tcertificate_classical_with_placeholders\n";

/// The statement table: one row per theorem of the fidelity ledger. Texts come from the run
/// with precondition headers set aside (the strict run admits no theorem with a header).
pub fn statements_tsv(m: &Measurement) -> String {
    let mut o = String::from(TSV_HEADER);
    for f in &m.files {
        let Ok(b) = &f.body else { continue };
        for t in &b.theorems {
            let (said_names, said_ph) = said_thm(t);
            o.push_str(&format!(
                "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                f.rel,
                t.key,
                t.class,
                t.route,
                t.disposition,
                cell(&fate(&t.strict)),
                cell(&fate(&t.set_aside)),
                said_names,
                said_ph,
            ));
        }
    }
    o
}

/// The placeholder legend: scope, placeholder, kernel name.
pub fn legend_tsv(m: &Measurement) -> String {
    let rows: BTreeSet<&(String, String, String)> = m.legend.iter().collect();
    let mut o = String::from("scope\tplaceholder\tkernel_name\n");
    for (sc, p, k) in rows {
        o.push_str(&format!("{sc}\t{p}\t{k}\n"));
    }
    o
}
