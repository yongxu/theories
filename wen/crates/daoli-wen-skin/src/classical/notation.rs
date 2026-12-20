//! The notation table of the classical skin's second layer (`CLASSICAL-NOTATION.md` §4).
//!
//! A notation says how one registered item is written in a sentence: as the
//! conjunction `甲且乙`, the disjunction `甲或乙`, the negation `非甲`, the
//! quantifier `有甲属型使句`, a relation `甲同乙`, an operator `甲益乙`, a
//! possessive `甲之继`, or a role sentence `大极以丁于戊` / `庚闭于丙`. The table
//! is a side table keyed by item name, outside the content-addressed nodes:
//! nothing in it reaches a face. The grammar has a fixed set of sentence
//! forms; the table only fills words into them, so where a sentence ends is
//! decided by the grammar, never by the table.
//!
//! Each entry says, for every argument of the item, whether it is said
//! (and where) or left unsaid and filled in again by the reader: by type
//! (`型k`: read off the declared type of said argument `k`) or by context
//! (`境`: the one named binder in scope of the type it must have). Universe
//! levels are never said in a notation form; they are read (`阶二`).
//!
//! [`Notation::for_table`] checks candidate rows against the full registry and
//! sealed declarations. S0 has no notation productions: candidates stay in the
//! report until their own form passes the fresh-variable print/read probe.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, Reach, Role, StoreView};

use super::complete::{complete_item, complete_omit_check, tm_to_ast};
use super::lexer::{is_local_name, numeral, numeral_value, reserved_keyword, Lexicon, CLASSICAL_KEYWORDS};
use super::parser::parse_raw_signature;
use super::printer::candidate_item_signature_with_hook;
use super::ClassicalError;
use crate::ast::{Binder, BodyKind, DeclAst, DualName, LevelAst, Term, UnitAst, WallTag};
use crate::elab::elaborate_unit;
use crate::table::{NameRef, SkinSideTable};
use crate::tm::{decode, inst_univ, tick, DNode, GRef, Tm, T};

/// The trunk's notation table, hand-written and reviewed (`notation/trunk.tsv`).
pub const TRUNK_NOTATION: &str = include_str!("../../notation/trunk.tsv");

/// The class of a notation: which fixed sentence form it fills.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NoteClass {
    /// `甲且乙` (the slot of 且).
    And,
    /// `甲或乙`.
    Or,
    /// `非甲`.
    Not,
    /// `有甲属型使句`.
    Exists,
    /// `左 词 右`, a proposition.
    Rel,
    /// `左 词 右`, a thing (left-associative, one operator per expression).
    Op,
    /// `甲、乙之词`.
    Poss,
    /// `词以…于…`, or with a subject: `主 词 于…`.
    Role,
}

impl NoteClass {
    fn parse(s: &str) -> Option<NoteClass> {
        Some(match s {
            "且" => NoteClass::And,
            "或" => NoteClass::Or,
            "非" => NoteClass::Not,
            "有" => NoteClass::Exists,
            "关系" => NoteClass::Rel,
            "算子" => NoteClass::Op,
            "之式" => NoteClass::Poss,
            "角色" => NoteClass::Role,
            _ => return None,
        })
    }

    /// The table's word for the class.
    pub fn text(self) -> &'static str {
        match self {
            NoteClass::And => "且",
            NoteClass::Or => "或",
            NoteClass::Not => "非",
            NoteClass::Exists => "有",
            NoteClass::Rel => "关系",
            NoteClass::Op => "算子",
            NoteClass::Poss => "之式",
            NoteClass::Role => "角色",
        }
    }

    /// Classes that stand right after a finished object (`甲 词 …`): a word
    /// may hold at most one of them.
    pub fn after_object(self) -> bool {
        matches!(self, NoteClass::Rel | NoteClass::Op)
    }
}

/// How an unsaid argument is filled in again.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Omit {
    /// Read off the declared type of said argument `k` (省一).
    Type(usize),
    /// The one named binder in scope of the type it must have (省二).
    Ctx,
}

/// One notation: one item, one class, one word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Note {
    /// The item's zh name (an item, a constructor).
    pub item: String,
    pub class: NoteClass,
    /// The word written in the sentence.
    pub word: String,
    /// How many arguments the form stands for.
    pub arity: usize,
    /// The said arguments in the order the sentence says them (a role's
    /// subject first, then its `以` arguments, then its `于` arguments).
    pub said: Vec<usize>,
    /// A role's subject.
    pub subject: Option<usize>,
    /// A role's `以` arguments.
    pub yi: Vec<usize>,
    /// A role's `于` arguments.
    pub yu: Vec<usize>,
    /// The default role form (`CLASSICAL-NOTATION.md` 句九): the declared
    /// parameters follow `以` and any number of further arguments `于`.
    pub open: bool,
    /// The unsaid arguments.
    pub omit: Vec<(usize, Omit)>,
}

impl Note {
    /// How argument `k` is filled, when it is unsaid.
    pub fn omitted(&self, k: usize) -> Option<Omit> {
        self.omit.iter().find(|(i, _)| *i == k).map(|(_, o)| *o)
    }

    /// Does this form leave any argument unsaid?
    pub fn omits(&self) -> bool {
        !self.omit.is_empty()
    }
}

/// The result of checking the complete table, before any visibility filtering.
#[derive(Clone, Debug)]
pub struct Admission {
    /// Only forms that have passed their own print/read identity probe.
    pub runtime: Notation,
    /// Structurally checked proposals awaiting their sentence productions and probes.
    pub provisional: Vec<Note>,
    /// Overlaps between a notation word and a registered name, each with a
    /// witness string that splits two ways; left to the per-text checks.
    pub overlaps: Vec<(String, String, String)>,
}

/// The notation table: entries by item and by word.
#[derive(Clone, Debug, Default)]
pub struct Notation {
    entries: Vec<Note>,
    by_word: BTreeMap<String, Vec<usize>>,
}

fn terr<X>(msg: String) -> Result<X, ClassicalError> {
    Err(ClassicalError { code: "E-CLS-TABLE", pos: 0, msg })
}

fn indices(s: &str) -> Option<Vec<usize>> {
    if s.is_empty() || s == "-" {
        return Some(Vec::new());
    }
    s.split(',').map(|x| x.trim().parse::<usize>().ok()).collect()
}

impl Notation {
    /// The empty table: the first layer.
    pub fn new() -> Self {
        Self::default()
    }

    pub fn entries(&self) -> &[Note] {
        &self.entries
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Every entry written with `word`.
    pub fn by_word(&self, word: &str) -> impl Iterator<Item = &Note> {
        self.by_word.get(word).into_iter().flatten().map(move |i| &self.entries[*i])
    }

    /// The entries of `word` in `class`.
    pub fn of(&self, word: &str, class: NoteClass) -> Vec<&Note> {
        self.by_word(word).filter(|n| n.class == class).collect()
    }

    /// The entry of `item` in `class`, if any.
    pub fn for_item(&self, item: &str, class: NoteClass) -> Option<&Note> {
        self.entries.iter().find(|n| n.item == item && n.class == class)
    }

    /// The item bound to a fixed slot (且, 或, 非, 有).
    pub fn slot(&self, class: NoteClass) -> Option<&Note> {
        self.entries.iter().find(|n| n.class == class)
    }

    /// Every word of the table.
    pub fn words(&self) -> impl Iterator<Item = &str> {
        self.by_word.keys().map(|s| s.as_str())
    }

    fn push(&mut self, n: Note) {
        let i = self.entries.len();
        self.by_word.entry(n.word.clone()).or_default().push(i);
        self.entries.push(n);
    }

    /// Read a table: one entry per line, `item  class  word  n  said  omitted`
    /// separated by tabs; `#` starts a comment. `said` is `0,1` (in order) or,
    /// for a role, `主=k 以=i,j 于=m`; `omitted` is `k=型i` or `k=境`, comma
    /// separated, or `-`. Shape errors are refused with `E-CLS-TABLE`; the
    /// caller then checks the rows against the store and registry.
    fn parse(src: &str) -> Result<Notation, ClassicalError> {
        let mut out = Notation::new();
        for (ln, line) in src.lines().enumerate() {
            let line = line.trim_end();
            if line.trim().is_empty() || line.trim_start().starts_with('#') {
                continue;
            }
            let c: Vec<&str> = line.split('\t').map(|x| x.trim()).collect();
            if c.len() != 6 {
                return terr(format!("line {}: six tab-separated columns, found {}", ln + 1, c.len()));
            }
            let class = NoteClass::parse(c[1]).ok_or_else(|| ClassicalError {
                code: "E-CLS-TABLE",
                pos: 0,
                msg: format!("line {}: unknown class `{}`", ln + 1, c[1]),
            })?;
            let arity: usize =
                c[3].parse().map_err(|_| ClassicalError { code: "E-CLS-TABLE", pos: 0, msg: format!("line {}: n", ln + 1) })?;
            let (mut said, mut subject, mut yi, mut yu) = (Vec::new(), None, Vec::new(), Vec::new());
            if class == NoteClass::Role {
                let mut fields = BTreeSet::new();
                for part in c[4].split_whitespace() {
                    let (k, v) = part.split_once('=').ok_or_else(|| ClassicalError {
                        code: "E-CLS-TABLE",
                        pos: 0,
                        msg: format!("line {}: a role says `主=k 以=i,j 于=m`", ln + 1),
                    })?;
                    if !fields.insert(k) {
                        return terr(format!("line {}: repeated role field `{}`", ln + 1, k));
                    }
                    let v = indices(v)
                        .ok_or_else(|| ClassicalError { code: "E-CLS-TABLE", pos: 0, msg: format!("line {}", ln + 1) })?;
                    match k {
                        "主" if v.len() == 1 => subject = Some(v[0]),
                        "以" => yi = v,
                        "于" => yu = v,
                        _ => return terr(format!("line {}: `{}`", ln + 1, part)),
                    }
                }
                said.extend(subject);
                said.extend(yi.iter().copied());
                said.extend(yu.iter().copied());
            } else {
                said = indices(c[4]).ok_or_else(|| ClassicalError {
                    code: "E-CLS-TABLE",
                    pos: 0,
                    msg: format!("line {}: said `{}`", ln + 1, c[4]),
                })?;
            }
            let mut omit = Vec::new();
            if c[5] != "-" {
                for part in c[5].split(',') {
                    let (k, how) = part.trim().split_once('=').ok_or_else(|| ClassicalError {
                        code: "E-CLS-TABLE",
                        pos: 0,
                        msg: format!("line {}: omitted `{}`", ln + 1, part),
                    })?;
                    let k: usize = k
                        .parse()
                        .map_err(|_| ClassicalError { code: "E-CLS-TABLE", pos: 0, msg: format!("line {}", ln + 1) })?;
                    let how = if how == "境" {
                        Omit::Ctx
                    } else if let Some(i) = how.strip_prefix('型') {
                        Omit::Type(i.parse().map_err(|_| ClassicalError {
                            code: "E-CLS-TABLE",
                            pos: 0,
                            msg: format!("line {}: `{}`", ln + 1, how),
                        })?)
                    } else {
                        return terr(format!("line {}: an unsaid argument is `型k` or `境`, found `{}`", ln + 1, how));
                    };
                    omit.push((k, how));
                }
            }
            out.push(Note {
                item: String::from(c[0]),
                class,
                word: String::from(c[2]),
                arity,
                said,
                subject,
                yi,
                yu,
                open: false,
                omit,
            });
        }
        Ok(out)
    }

    /// The entries whose items `keep` holds.
    pub(super) fn restricted(&self, keep: impl Fn(&str) -> bool) -> Notation {
        let mut out = Notation::new();
        for n in &self.entries {
            if keep(&n.item) {
                out.push(n.clone());
            }
        }
        out
    }

    /// Build a table from already-checked [`Note`] entries.
    pub fn from_notes(notes: Vec<Note>) -> Self {
        let mut out = Self::new();
        for n in notes {
            out.push(n);
        }
        out
    }

    /// The notation bound to `word` as a relation or operator (at most one by 表四).
    pub fn rel_or_op(&self, word: &str) -> Option<&Note> {
        self.by_word(word).find(|n| matches!(n.class, NoteClass::Rel | NoteClass::Op))
    }

    /// The subject-first role notation bound to `word`, if any.
    pub fn subj_role(&self, word: &str) -> Option<&Note> {
        self.by_word(word).find(|n| n.class == NoteClass::Role && n.subject.is_some())
    }

    /// The head-first (`以…于…`, including default open) role notation for `item`.
    pub fn head_role(&self, item: &str) -> Option<&Note> {
        self.entries.iter().find(|n| n.item == item && n.class == NoteClass::Role && n.subject.is_none())
    }

    /// The possessive notations written with `word` (may hold >1 for same-word).
    pub fn poss_by_word(&self, word: &str) -> Vec<&Note> {
        self.of(word, NoteClass::Poss)
    }

    /// The possessive notation for `item`, if any.
    pub fn poss_for_item(&self, item: &str) -> Option<&Note> {
        self.for_item(item, NoteClass::Poss)
    }

    /// Does `word` stand for a fixed-slot `非` notation?
    pub fn is_not_word(&self, word: &str) -> Option<&Note> {
        self.slot(NoteClass::Not).filter(|n| n.word == word)
    }

    /// Does `word` stand for a fixed-slot `有` notation?
    pub fn is_exists_word(&self, word: &str) -> Option<&Note> {
        self.slot(NoteClass::Exists).filter(|n| n.word == word)
    }

    /// Check the authored rows and generated defaults against the entire side
    /// table. Readers and printers take only the runtime table in the report.
    ///
    /// Runs the live fresh-variable round-trip probe (`表三` #6) on each
    /// candidate row: elaborate a fresh-variable declaration -> print with
    /// S1–S3 (`complete_omit_check`) -> `parse_raw_signature` (A1) ->
    /// `complete_item` -> `graft` -> `elaborate_unit` -> exact `FaceId`/`RootId`
    /// equality. Any row that fails stays in [`Admission::provisional`].
    pub fn for_table(src: &str, view: StoreView<'_, Xing>, table: &SkinSideTable) -> Result<Admission, ClassicalError> {
        Self::for_table_with_probe(src, view, table, probe_note_row)
    }

    /// Run the live `表三` #6 fresh-variable round-trip probe for one row.
    pub fn probe_row(row: &Note, view: StoreView<'_, Xing>, table: &SkinSideTable) -> Result<(), String> {
        probe_note_row_inner(row, view, table)
    }

    /// As [`Self::for_table`], admitting every candidate row for which `probe`
    /// returns `true` into [`Admission::runtime`] and keeping the rest in
    /// [`Admission::provisional`].
    pub fn for_table_with_probe<F>(
        src: &str,
        view: StoreView<'_, Xing>,
        table: &SkinSideTable,
        mut probe: F,
    ) -> Result<Admission, ClassicalError>
    where
        F: FnMut(&Note, StoreView<'_, Xing>, &SkinSideTable) -> bool,
    {
        let mut candidates = Self::parse(src)?;
        let mut univs = BTreeMap::new();
        for u in table.units() {
            for it in &u.items {
                univs.insert(it.name.zh.as_str(), it.univs.len());
                for c in &it.ctors {
                    univs.insert(c.name.zh.as_str(), it.univs.len());
                }
                if let Some(r) = &it.rec {
                    univs.insert(r.zh.as_str(), it.univs.len() + 1);
                }
                candidates.add_default_role(&it.name.zh, it.params.len());
            }
        }
        let overlaps = candidates.check_rows(&univs)?;
        check_declarations(&candidates.entries, view, table)?;
        let mut runtime = Self::new();
        let mut provisional = Vec::new();
        for row in candidates.entries {
            if probe(&row, view, table) {
                runtime.push(row);
            } else {
                provisional.push(row);
            }
        }
        Ok(Admission { runtime, provisional, overlaps })
    }

    /// Add the default role form (`头以参…于参…`: the declared parameters
    /// follow `以`) for an item that has declared parameters and no role entry
    /// of its own.
    fn add_default_role(&mut self, item: &str, declared: usize) {
        if declared == 0 || self.for_item(item, NoteClass::Role).is_some() {
            return;
        }
        let yi: Vec<usize> = (0..declared).collect();
        self.push(Note {
            item: String::from(item),
            class: NoteClass::Role,
            word: String::from(item),
            arity: declared,
            said: yi.clone(),
            subject: None,
            yi,
            yu: Vec::new(),
            open: true,
            omit: Vec::new(),
        });
    }

    fn check_rows(&self, univs: &BTreeMap<&str, usize>) -> Result<Vec<Overlap>, ClassicalError> {
        let names: BTreeSet<&str> = univs.keys().copied().collect();
        let mut slots: BTreeMap<NoteClass, &str> = BTreeMap::new();
        let mut word_class: BTreeMap<&str, Vec<(NoteClass, &str)>> = BTreeMap::new();
        let mut item_class: BTreeSet<(&str, NoteClass)> = BTreeSet::new();
        for n in &self.entries {
            let who = format!("`{}` ({} `{}`)", n.item, n.class.text(), n.word);
            if !names.contains(n.item.as_str()) {
                return terr(format!("{}: no registered item has this name", who));
            }
            if !item_class.insert((n.item.as_str(), n.class)) {
                return terr(format!("{}: an item has at most one notation of each class", who));
            }
            // 表四: collision with the fixed words.
            let w = n.word.as_str();
            if w.is_empty() || !w.chars().all(super::lexer::is_han) {
                return terr(format!("{}: a word is made of Han characters", who));
            }
            if reserved_keyword(w) && !matches!(n.class, NoteClass::And | NoteClass::Or) {
                return terr(format!("{}: the word is a keyword", who));
            }
            if is_local_name(w) || numeral_value(w).is_some() || w.strip_prefix('设').map_or(false, |r| numeral_value(r).is_some())
            {
                return terr(format!("{}: the word is a local name, a numeral or a hypothesis ordinal", who));
            }
            if w != n.item && names.contains(w) {
                return terr(format!("{}: the word is the registered name of another item", who));
            }
            // 表三 1: class and the number of said arguments.
            let said = n.said.len();
            let ok = match n.class {
                NoteClass::And | NoteClass::Or => said == 2 && n.arity == 2 && n.omit.is_empty(),
                NoteClass::Not => said == 1 && n.arity == 1 && n.omit.is_empty(),
                NoteClass::Exists => n.said == [0, 1] && n.arity == 2 && n.omit.is_empty(),
                NoteClass::Rel | NoteClass::Op => said == 2,
                NoteClass::Poss => said >= 1,
                NoteClass::Role => n.subject.is_some() || !n.yi.is_empty(),
            };
            if !ok {
                return terr(format!("{}: the class does not fit the said arguments", who));
            }
            match n.class {
                NoteClass::And => {
                    if n.word != "且" {
                        return terr(format!("{}: the conjunction is written 且", who));
                    }
                }
                NoteClass::Or => {
                    if n.word != "或" {
                        return terr(format!("{}: the disjunction is written 或", who));
                    }
                }
                NoteClass::Not | NoteClass::Exists => {
                    if n.word != n.item {
                        return terr(format!("{}: 非 and 有 are written with the item's own name", who));
                    }
                }
                _ => {}
            }
            if matches!(n.class, NoteClass::And | NoteClass::Or | NoteClass::Not | NoteClass::Exists) {
                if let Some(other) = slots.insert(n.class, n.item.as_str()) {
                    return terr(format!("{}: the slot of {} is already bound to `{}`", who, n.class.text(), other));
                }
            }
            // 表三 2: every argument exactly once, said or unsaid.
            if !n.open {
                if n.said.len().checked_add(n.omit.len()) != Some(n.arity) {
                    return terr(format!("{}: the said and unsaid slot counts must cover arity {}", who, n.arity));
                }
                let mut seen = alloc::vec![false; n.arity];
                for k in n.said.iter().copied().chain(n.omit.iter().map(|(k, _)| *k)) {
                    if k >= n.arity || core::mem::replace(&mut seen[k], true) {
                        return terr(format!("{}: argument {} is out of range or given twice", who, k));
                    }
                }
            }
            // 表三 3: the said arguments in the item's own order (a role's
            // subject excepted).
            let ordered: Vec<usize> = n.said.iter().copied().filter(|k| Some(*k) != n.subject).collect();
            if ordered.windows(2).any(|w| w[0] >= w[1]) {
                return terr(format!("{}: the said arguments must keep the item's own order", who));
            }
            for (k, o) in &n.omit {
                if let Omit::Type(i) = o {
                    if !n.said.contains(i) {
                        return terr(format!("{}: argument {} is read off argument {}, which is not said", who, k, i));
                    }
                }
            }
            // 表三 5: a possessive by the item's own name that leaves an
            // argument unsaid must be told apart from the plain chain.
            if n.class == NoteClass::Poss && n.word == n.item && n.omits() && univs.get(n.item.as_str()) == Some(&0) {
                return terr(format!(
                    "{}: a possessive under the name of an item without universe levels leaves nothing unsaid; use a short word",
                    who
                ));
            }
            word_class.entry(w).or_default().push((n.class, n.item.as_str()));
        }
        // 表四: one word, one class across items (one item may hold one word
        // in several classes that stand in different places); the same class
        // on two items is the same-word case.
        for (w, uses) in &word_class {
            for (i, (c1, it1)) in uses.iter().enumerate() {
                for (c2, it2) in &uses[i + 1..] {
                    if it1 == it2 {
                        if c1.after_object() && c2.after_object() {
                            return terr(format!("`{}`: one word cannot be both {} and {}", w, c1.text(), c2.text()));
                        }
                        continue;
                    }
                    if c1 != c2 {
                        return terr(format!("`{}` is {} for `{}` and {} for `{}`", w, c1.text(), it1, c2.text(), it2));
                    }
                    return terr(format!("`{}` is written for both `{}` and `{}` (same word, not admitted)", w, it1, it2));
                }
            }
        }
        // 词三: a notation spelled like a registered name is lexed as that
        // name. Keep its notation role as well when looking for witnesses.
        let notes: BTreeSet<_> = self.words().collect();
        let ordinals: Vec<_> = (1..=99).filter_map(numeral).map(|n| format!("{}曰", n)).collect();
        let keywords: BTreeSet<_> = CLASSICAL_KEYWORDS.iter().map(|(_, k)| *k).chain(ordinals.iter().map(String::as_str)).collect();
        let all = notes.iter().chain(&names).chain(&keywords).copied().collect();
        let overlaps = overlaps(&all, &notes);
        for (a, b, witness) in &overlaps {
            if !names.contains(a.as_str()) && !names.contains(b.as_str()) {
                return terr(format!("`{}` and `{}` overlap: `{}` splits into words in two ways", a, b, witness));
            }
        }
        Ok(overlaps)
    }
}

type Overlap = (String, String, String);

/// A witness per divergent prefix pair, including pairs where notation first
/// occurs in the suffix. Once the sides meet they have witnessed a split:
/// appending an unrelated notation word to both is not another overlap.
fn overlaps(words: &BTreeSet<&str>, notation: &BTreeSet<&str>) -> Vec<Overlap> {
    let mut out = Vec::new();
    for &long in words {
        for (i, _) in long.char_indices().skip(1) {
            let short = &long[..i];
            if !words.contains(short) {
                continue;
            }
            let uses_note = notation.contains(short) || notation.contains(long);
            if let Some(witness) = split_witness(&long[i..], long, uses_note, words, notation) {
                out.push((short.into(), long.into(), witness));
            }
        }
    }
    out
}

/// Each state is a nonempty suffix of a dictionary word and a bit recording
/// notation in either decomposition. This finite search needs no cutoff.
fn split_witness<'a>(
    suffix: &'a str,
    text: &str,
    uses_note: bool,
    words: &BTreeSet<&'a str>,
    notation: &BTreeSet<&str>,
) -> Option<String> {
    let mut queue = VecDeque::from([(suffix, uses_note, text.to_string())]);
    let mut seen = BTreeSet::new();
    while let Some((suffix, used, text)) = queue.pop_front() {
        if !seen.insert((suffix, used)) {
            continue;
        }
        if words.contains(suffix) && (used || notation.contains(suffix)) {
            return Some(text);
        }
        for (i, _) in suffix.char_indices().skip(1) {
            let word = &suffix[..i];
            if words.contains(word) {
                queue.push_back((&suffix[i..], used || notation.contains(word), text.clone()));
            }
        }
        for &word in words.range(suffix..).take_while(|w| w.starts_with(suffix)) {
            let rest = &word[suffix.len()..];
            if !rest.is_empty() {
                queue.push_back((rest, used || notation.contains(word), format!("{}{}", text, rest)));
            }
        }
    }
    None
}

fn probe_note_row(row: &Note, view: StoreView<'_, Xing>, table: &SkinSideTable) -> bool {
    probe_note_row_inner(row, view, table).is_ok()
}

fn probe_uses_note(tokens: &[super::lexer::Tok], row: &Note) -> bool {
    use super::lexer::{Ck, Tok};
    match row.class {
        NoteClass::And => tokens.iter().any(|t| matches!(t, Tok::Kw(Ck::And))),
        NoteClass::Or => tokens.iter().any(|t| matches!(t, Tok::Kw(Ck::Or))),
        NoteClass::Poss => tokens.windows(2).any(|w| {
            matches!(&w[0], Tok::Kw(Ck::Poss))
                && matches!(&w[1], Tok::Note(s) | Tok::Global(s) if s == &row.word)
        }),
        NoteClass::Role if row.subject.is_none() => tokens.windows(2).any(|w| {
            matches!(&w[0], Tok::Global(s) if s == &row.item) && matches!(&w[1], Tok::Kw(Ck::By))
        }),
        _ => tokens.iter().any(|t| matches!(t, Tok::Note(s) | Tok::Global(s) if s == &row.word)),
    }
}

/// Live `表三` #6 fresh-variable probe for one candidate notation row:
/// elaborate -> print (S1–S3) -> `parse_raw_signature` (A1) -> `complete_item`
/// -> `graft` -> `elaborate_unit` -> bit-identical `FaceId` & `RootId`.
fn probe_note_row_inner(row: &Note, view: StoreView<'_, Xing>, table: &SkinSideTable) -> Result<(), String> {
    let (face, item_idx, ctor_idx) = match table.lookup(&row.item) {
        Some(NameRef::Item { face, item }) => (face, item, None),
        Some(NameRef::Ctor { face, item, ctor }) => (face, item, Some(ctor)),
        _ => return Err(String::from("not an item or constructor")),
    };
    let owner = view.get(face).ok_or_else(|| String::from("owner face missing"))?;
    let owner_names = table.unit(face).ok_or_else(|| String::from("owner unit names missing"))?;
    let meta = owner.items().get(item_idx.0 as usize).ok_or_else(|| String::from("item meta missing"))?;
    if meta.reach != Reach::Out {
        return Err(String::from("private item cannot be imported by a fresh-variable probe"));
    }
    let item_names =
        owner_names.items.get(item_idx.0 as usize).ok_or_else(|| String::from("item names missing"))?;
    let nodes = decode(owner.nodes(), owner.imports(), None)?;
    let univ_count = meta.univ_params as usize;
    let univs: Vec<String> = (0..univ_count).map(|i| format!("u{}", i)).collect();
    let ident_levels: Vec<Level> = (0..univ_count).map(|i| Level::Param(i as u16)).collect();
    let self_ind_name = item_names.name.zh.as_str();
    let mut ty: T = match ctor_idx {
        None => nodes.0.get(meta.sig.0 as usize).and_then(|n| n.term().ok()).cloned(),
        Some(c) => match meta.body {
            Body::Shown(loc) => match nodes.0.get(loc.0 as usize) {
                Some(DNode::Ind(ind)) => {
                    let raw_ct = ind.ctor_tys.get(c as usize).ok_or_else(|| String::from("ctor missing"))?;
                    let mut steps = 0u64;
                    let inst = inst_univ(raw_ct, &ident_levels, Some(GRef::Local(item_idx.0)), 0, &mut steps)?;
                    Some(inst)
                }
                _ => None,
            },
            _ => None,
        },
    }
    .ok_or_else(|| String::from("declared type missing"))?;

    let mut binder_names = Vec::with_capacity(row.arity + 1);
    let mut params = Vec::with_capacity(row.arity + 1);
    for k in 0..row.arity {
        let Tm::Pi(dom, body) = ty.as_ref() else {
            return Err(String::from("telescope shorter than row.arity"));
        };
        let dom_ast = tm_to_ast(
            dom,
            &binder_names,
            &univs,
            table,
            Some(face),
            ctor_idx.map(|_| (item_idx.0, self_ind_name)),
        )
        .map_err(|e| e.to_string())?;
        let p = format!("p{}", k);
        params.push(Binder { name: p.clone(), ty: dom_ast });
        binder_names.push(p);
        ty = body.clone();
    }
    let head = if univ_count == 0 {
        Term::Ident(row.item.clone())
    } else {
        Term::Inst {
            name: row.item.clone(),
            levels: univs.iter().map(|u| LevelAst::Param(u.clone())).collect(),
        }
    };
    let app = Term::App {
        head: Box::new(head),
        args: (0..row.arity).map(|k| Term::Ident(format!("p{}", k))).collect(),
    };
    let decl_ty = if matches!(&*ty, Tm::Sort(_)) {
        Term::Arrow { doms: alloc::vec![app.clone()], cod: Box::new(app) }
    } else {
        let cod_ast = tm_to_ast(
            &ty,
            &binder_names,
            &univs,
            table,
            Some(face),
            ctor_idx.map(|_| (item_idx.0, self_ind_name)),
        )
        .map_err(|e| e.to_string())?;
        let pred_name = String::from("pred");
        let val_name = String::from("probe_val");
        params.push(Binder {
            name: pred_name.clone(),
            ty: Term::Arrow { doms: alloc::vec![cod_ast.clone()], cod: Box::new(Term::Prop) },
        });
        let papp = Term::App {
            head: Box::new(Term::Ident(pred_name)),
            args: alloc::vec![Term::Ident(val_name.clone())],
        };
        Term::Let {
            name: val_name,
            ty: Box::new(cod_ast),
            val: Box::new(app),
            body: Box::new(Term::Arrow { doms: alloc::vec![papp.clone()], cod: Box::new(papp) }),
        }
    };
    let decl = DeclAst {
        reach: Reach::In,
        role: Role::Lv,
        body: BodyKind::Posited,
        name: DualName::new("探针", "Probe"),
        rec_name: None,
        univs: univs.clone(),
        walls: alloc::vec![WallTag::Li],
        params,
        ty: decl_ty,
        ctors: Vec::new(),
        value: None,
    };
    let probe_unit = UnitAst {
        id: String::from("PROBE-NOTE"),
        zh_label: String::from("探针"),
        en_label: String::from("Probe"),
        stratum: owner_names.stratum,
        decls: alloc::vec![decl.clone()],
    };
    let want = elaborate_unit(view, table, &probe_unit).map_err(|e| e.to_string())?;
    let single = Notation::from_notes(alloc::vec![row.clone()]);
    let base_lex = Lexicon::visible(view, table, face, item_idx.0 as usize);
    let note_lex = base_lex.clone().with_notation(&single);
    let mut hook = complete_omit_check;
    let sig = candidate_item_signature_with_hook(
        view,
        table,
        &want.candidate,
        &want.names,
        0,
        &base_lex,
        &single,
        &mut hook,
    )
    .map_err(|e| e.to_string())?;
    if !probe_uses_note(&sig.tokens, row) {
        return Err(format!("printed probe did not use notation `{}` ({}): {}", row.word, row.class.text(), sig.text));
    }
    let raw = parse_raw_signature(&sig.text, &note_lex).map_err(|e| e.to_string())?;
    let (completed, _) = complete_item(&raw, view, table, None, 0).map_err(|e| e.to_string())?;
    let grafted_decl = completed.graft(&decl).map_err(|e| e.to_string())?;
    let mut grafted_unit = probe_unit;
    grafted_unit.decls[0] = grafted_decl;
    let got = elaborate_unit(view, table, &grafted_unit).map_err(|e| e.to_string())?;
    if got.names.face != want.names.face || got.names.root != want.names.root {
        return Err(String::from("face/root mismatch after notation round-trip"));
    }
    Ok(())
}

/// Check the original declaration syntax (including private items), with no
/// unfolding or type inference. Decode a unit only when it owns an authored
/// row; generated roles already use the unit's declared parameter count.
fn check_declarations(rows: &[Note], view: StoreView<'_, Xing>, table: &SkinSideTable) -> Result<(), ClassicalError> {
    let mut decoded = BTreeMap::new();
    for row in rows.iter().filter(|row| !row.open) {
        let error = |msg: &str| ClassicalError { code: "E-CLS-TABLE", pos: 0, msg: format!("`{}`: {}", row.item, msg) };
        let (face, item, ctor) = match table.lookup(&row.item) {
            Some(NameRef::Item { face, item }) => (face, item, None),
            Some(NameRef::Ctor { face, item, ctor }) => (face, item, Some(ctor)),
            _ => return Err(error("a notation needs an item or constructor declaration")),
        };
        let unit = view.get(face).ok_or_else(|| error("declaration missing from store"))?;
        let meta = unit.items().get(item.0 as usize).ok_or_else(|| error("item missing from unit"))?;
        let nodes = match decoded.entry(face) {
            alloc::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
            alloc::collections::btree_map::Entry::Vacant(e) => {
                e.insert(decode(unit.nodes(), unit.imports(), None).map_err(|msg| error(&msg))?)
            }
        };
        let mut ty = match ctor {
            None => nodes.0.get(meta.sig.0 as usize).and_then(|node| node.term().ok()),
            Some(c) => match meta.body {
                Body::Shown(loc) => match nodes.0.get(loc.0 as usize) {
                    Some(DNode::Ind(ind)) => ind.ctor_tys.get(c as usize),
                    _ => None,
                },
                _ => None,
            },
        }.ok_or_else(|| error("missing declared type"))?;
        for i in 0..row.arity {
            let Tm::Pi(dom, body) = ty.as_ref() else {
                return Err(error("form takes more arguments than its declared telescope"));
            };
            if row.omit.iter().any(|(_, o)| *o == Omit::Type(i)) {
                let slots = pattern_slots(dom, i, row).map_err(|msg| error(&msg))?;
                for &(k, source) in &row.omit {
                    if source == Omit::Type(i) && !slots.contains(&k) {
                        return Err(error(&format!("argument {} does not occur in argument {}'s declared type", k, i)));
                    }
                }
            }
            ty = body;
        }
    }
    Ok(())
}

/// 省一 patterns admit constant-headed applications, nondependent arrows,
/// sorts, and bare omitted parameters. Under an arrow its anonymous binder
/// shifts the de Bruijn indices of the declaration's earlier slots.
fn pattern_slots(dom: &T, source: usize, row: &Note) -> Result<BTreeSet<usize>, String> {
    let mut slots = BTreeSet::new();
    let mut todo = alloc::vec![(dom, 0usize, false)];
    let mut steps = 0;
    while let Some((t, depth, head)) = todo.pop() {
        tick(&mut steps)?;
        match t.as_ref() {
            Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {}
            Tm::Sort(_) if !head => {}
            Tm::Var(v) if !head => {
                let slot = (*v as usize).checked_sub(depth).and_then(|i| source.checked_sub(i)?.checked_sub(1));
                if let Some(k) = slot.filter(|k| row.omitted(*k).is_some()) {
                    slots.insert(k);
                } else {
                    return Err(format!("argument {}'s pattern requires a bare omitted parameter", source));
                }
            }
            Tm::App(f, x) => {
                todo.push((f, depth, true));
                todo.push((x, depth, false));
            }
            Tm::Pi(a, b) if !head => {
                todo.push((a, depth, false));
                todo.push((b, depth + 1, false));
            }
            _ => return Err(format!("argument {}'s declared type is not a recovery pattern", source)),
        }
    }
    Ok(slots)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_overlap_can_first_use_notation_beyond_the_divergent_prefix() {
        let words = BTreeSet::from(["灵", "灵远", "远行", "行"]);
        let notes = BTreeSet::from(["行"]);
        assert!(overlaps(&words, &notes).contains(&("灵".into(), "灵远".into(), "灵远行".into())));
    }
}
