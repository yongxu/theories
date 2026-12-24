//! Kernel elaboration bridge (`GenTerm` -> `crate::ast::Term` -> `elaborate_unit`
//! -> `Store<Xing, WenLiLaw>`), type/level/context completion (`省型`/`省阶`/`省境`),
//! derived inference rules (`推曰` with G6 unused-hypothesis rejection),
//! kernel-checked `问读`, kernel-checked `回填核对`, cross-chapter `续篇`
//! persistence, and dual-edition (`Skin::Zh` / `Skin::En`) bit-identity sealing.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::RefCell;

use daoli_wen_li::level::level_is_always_zero;
use daoli_wen_li::{Level, LiError, WenLiLaw, Xing};
use daoli_wen_ti::{Body, FaceId, Fuel, ItemIdx, Law, Reach, Role, RootId, Store, StoreView};

use crate::ast::{Arm, Binder, BodyKind, CtorAst, DeclAst, DualName, LevelAst, Term, UnitAst, WallTag, said, written};
use crate::classical::complete::level_to_ast;
use crate::elab::{admit_source, admit_unit, elaborate_unit};
use crate::engine::{Entry, ItemSem, Sem, SemBody};
use crate::error::SkinError;
use crate::keywords::Skin;
use crate::parser::parse_wenz;
use crate::printer::zi_to_wenz;
use crate::table::{CtorNames, ItemNames, NameRef, SkinSideTable};
use crate::tm::{app, apps, decode, deeper, has_var, inst_univ, level_literal, mk, shift, spine, tick, DNode, GRef, IndNode, Tm, STEPS_SPENT, T};
use crate::STEP_BUDGET;

use super::bundle::{
    DerivedRuleSnapshot, GeneralBundle, ReadingClass, ReadingEntry, ReadingReport, VerifiedChapter,
};
use super::library::{library_fuel, Library, LibraryUnit, PUBLIC_CHAPTERS};
use super::notation::{
    close_template, collect_slots, fmt_gen_term, free_idents, instantiate_template, Around, EqJustification, GenBinder, GenLevel,
    GenTerm, NotationTable,
};
use super::parser::{parse_statement, split_statements, GenCtorDecl, ParseError, Stmt};
use super::precedence::PrecTable;
use super::rewrite::{def_eq_ground, plan_rewrite, plan_transport, EqCombinators};
use super::unify::{
    fits, inspect_single_ctor, plan_construct_arity, stopped, ConstructPlan, MetaCtx, ULevel, UTm,
};

/// Standard Wen C0 bootstrap corpus (`LogicPrimitives`, `Prod`/`Sigma`, `Nat`, `Scale`).
pub const BOOTSTRAP_WENZ: &str = include_str!("../../../../../wen-native/00_c0_bootstrap.wenz");

/// Error from compiling or verifying a general Wen document.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneralError {
    pub code: &'static str,
    pub pos: usize,
    pub msg: String,
}

impl GeneralError {
    pub fn new(code: &'static str, pos: usize, msg: impl Into<String>) -> Self {
        Self { code, pos, msg: msg.into() }
    }
}

impl core::fmt::Display for GeneralError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{} at {}: {}", self.code, self.pos, self.msg)
    }
}

impl From<ParseError> for GeneralError {
    fn from(e: ParseError) -> Self {
        Self { code: e.code, pos: e.pos, msg: e.msg }
    }
}

type R<T> = Result<T, GeneralError>;

/// A derived inference rule (`推曰`), strictly backed by a kernel-checked theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DerivedRule {
    pub name: String,
    pub theorem: String,
    pub params: Vec<String>,
    pub body: Option<GenTerm>,
    pub theorem_univs: usize,
    pub hypothesis_count: usize,
}

/// Report of a kernel-checked `回填核对` theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FillBackReport {
    pub theorem_name: String,
    pub orig_name: String,
    pub gen_name: String,
    pub concrete_args: Vec<String>,
    pub verified: bool,
}

#[derive(Clone, Copy, Debug)]
enum LocalTarget {
    Item(GRef),
    Ctor(GRef, u16),
    Rec(GRef),
}

#[path = "carry.rs"]
mod carry;
pub(super) use carry::ASK;

struct ChapterDraft {
    id: String,
    zh_label: String,
    en_label: String,
    stratum: Option<u16>,
    decls: Vec<DeclAst>,
    readings: Vec<ReadingReport>,
    fill_backs: Vec<FillBackReport>,
    source_chunks: Vec<String>,
    carried: Vec<carry::Draft>,
}

/// Stateful multi-chapter session for the real general Wen compiler.
///
/// Persists the kernel `Store<Xing, WenLiLaw>`, `SkinSideTable`, author
/// notations (`记法`/`句曰`), precedence DAG (`定读`), and derived inference
/// rules (`推曰`) faithfully across chapters (`续篇`), making silent fallback
/// to built-in conventions structurally impossible.
/// Built-in opt-in notation prelude activated strictly by `引 通用记法。`.
const STD_NOTATION_PRELUDE: &str = "\
记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。
记法 前缀 ¬ 〔P〕 := 非 〔P〕。
记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。
记法 中缀 〔P〕 ∨ 〔Q〕 := 分命 〔P〕 〔Q〕。
记法 中缀 〔P〕 ↔ 〔Q〕 := 合 (〔P〕 → 〔Q〕) (〔Q〕 → 〔P〕)。
记法 中缀 〔a〕 ≤ 〔b〕 := 不逾 〔a〕 〔b〕。
记法 中缀 〔a〕 < 〔b〕 := 严小 〔a〕 〔b〕。
记法 中缀 〔a〕 + 〔b〕 := 数加 〔a〕 〔b〕。
定读 + 先于 =。
定读 + 先于 ≤。
定读 + 先于 <。
定读 = 先于 ∧。
定读 ≤ 先于 ∧。
定读 < 先于 ∧。
定读 ∧ 先于 ∨。
定读 ∨ 先于 ↔。
定读 + 左结合。
定读 ∧ 右结合。
定读 ∨ 右结合。
定读 = 不结合。
定读 ≤ 不结合。
定读 < 不结合。
定读 ↔ 不结合。
";

/// Why the kernel did not take a declaration.
struct Refusal {
    why: String,
    /// A limit stopped it before it could tell.
    undecided: bool,
}

impl Refusal {
    fn says(self) -> String {
        if self.undecided { format!("内核未及判定：{}", self.why) } else { self.why }
    }
}

pub struct GeneralSession {
    with_bootstrap: bool,
    store: Store<Xing, WenLiLaw>,
    table: SkinSideTable,
    notations: NotationTable,
    prec: PrecTable,
    derived_rules: BTreeMap<String, DerivedRule>,
    implicits: BTreeMap<String, Vec<bool>>,
    imported_chapters: Vec<String>,
    known_words: BTreeSet<String>,
    chapters: Vec<VerifiedChapter>,
    verbatim_sources: Vec<String>,
    fillback_counter: usize,
    /// What the chapter at hand has stated (`设`).
    carry: carry::Carry,
    /// Why a limit stopped the kernel on a question that the statement at hand asked, if one did.
    undecided: RefCell<Option<String>>,
    /// The library as far as it has been read; `None` until a text imports from it.
    library: Option<Rc<Library>>,
    /// Library units this session has admitted, in library order of each import.
    library_units: Vec<LibraryUnit>,
    /// How many public chapters `引` may reach (a public chapter reaches those before it).
    public_limit: usize,
}

impl GeneralSession {
    /// Start a new session preloaded with the standard Wen C0 bootstrap (`00_c0_bootstrap.wenz`).
    pub fn with_bootstrap() -> R<Self> {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        let mut fuel = Fuel::new(STEP_BUDGET);
        admit_source(&mut store, &mut table, BOOTSTRAP_WENZ, Skin::Zh, &mut fuel)
            .map_err(|e| GeneralError::new("E-GEN-BOOTSTRAP", 0, format!("基础库载入失败: {e}")))?;
        let known_words: BTreeSet<String> = table.all_names().map(String::from).collect();
        Ok(Self {
            with_bootstrap: true,
            store,
            table,
            notations: NotationTable::new(),
            prec: PrecTable::new(),
            derived_rules: BTreeMap::new(),
            implicits: BTreeMap::new(),
            imported_chapters: Vec::new(),
            known_words,
            chapters: Vec::new(),
            verbatim_sources: Vec::new(),
            fillback_counter: 0,
            carry: carry::Carry::default(),
            undecided: RefCell::default(),
            library: None,
            library_units: Vec::new(),
            public_limit: PUBLIC_CHAPTERS.len(),
        })
    }

    /// A session in which a public chapter is compiled: it reaches `library` as it
    /// stands and no chapter after it.
    pub(crate) fn over_library(library: Rc<Library>) -> R<Self> {
        let mut s = Self::with_bootstrap()?;
        s.public_limit = library.public_loaded();
        s.library = Some(library);
        Ok(s)
    }

    /// Start a completely empty session (no bootstrap preloaded).
    pub fn empty() -> Self {
        Self {
            with_bootstrap: false,
            store: Store::new(WenLiLaw),
            table: SkinSideTable::new(),
            notations: NotationTable::new(),
            prec: PrecTable::new(),
            derived_rules: BTreeMap::new(),
            implicits: BTreeMap::new(),
            imported_chapters: Vec::new(),
            known_words: BTreeSet::new(),
            chapters: Vec::new(),
            verbatim_sources: Vec::new(),
            fillback_counter: 0,
            carry: carry::Carry::default(),
            undecided: RefCell::default(),
            library: None,
            library_units: Vec::new(),
            public_limit: PUBLIC_CHAPTERS.len(),
        }
    }

    pub fn store(&self) -> &Store<Xing, WenLiLaw> {
        &self.store
    }

    /// Expose `&mut Store<Xing, WenLiLaw>` solely for `Store::lin` scoped
    /// rehearsal (such as `daoli-wen-dong` analyses that rehearse candidate
    /// witnesses without committing).
    ///
    /// Asserts on normal return that both the committed log length and the
    /// store chain hash are unchanged. Panic safety is not enforced in
    /// `#![no_std]`.
    pub fn with_rehearsal_store<T>(&mut self, f: impl FnOnce(&mut Store<Xing, WenLiLaw>) -> T) -> T {
        let log_len = self.store.log().len();
        let chain = self.store.chain();
        let out = f(&mut self.store);
        assert_eq!(
            self.store.log().len(),
            log_len,
            "rehearsal mutated committed store log length"
        );
        assert_eq!(
            self.store.chain(),
            chain,
            "rehearsal mutated committed store chain hash"
        );
        out
    }

    pub fn table(&self) -> &SkinSideTable {
        &self.table
    }

    pub fn notations(&self) -> &NotationTable {
        &self.notations
    }

    pub fn prec(&self) -> &PrecTable {
        &self.prec
    }

    pub fn derived_rules(&self) -> &BTreeMap<String, DerivedRule> {
        &self.derived_rules
    }

    pub fn implicits(&self) -> &BTreeMap<String, Vec<bool>> {
        &self.implicits
    }

    pub fn imported_chapters(&self) -> &[String] {
        &self.imported_chapters
    }

    pub fn chapters(&self) -> &[VerifiedChapter] {
        &self.chapters
    }

    /// Library units admitted through `引`.
    pub fn library_units(&self) -> &[LibraryUnit] {
        &self.library_units
    }

    /// Compile and admit one or more chapters in `src`, persisting all
    /// definitions, notations, precedence rules, and derived rules into `self`.
    /// Fully transactional: if any statement or seal fails, `self` is rolled
    /// back cleanly so failed drafts can never pollute subsequent compiles.
    pub fn compile(&mut self, src: &str) -> R<GeneralBundle> {
        let saved_notations = self.notations.clone();
        let saved_prec = self.prec.clone();
        let saved_rules = self.derived_rules.clone();
        let saved_implicits = self.implicits.clone();
        let saved_imports = self.imported_chapters.clone();
        let saved_words = self.known_words.clone();
        let saved_chapters_len = self.chapters.len();
        let saved_verbatim_len = self.verbatim_sources.len();
        let saved_fb = self.fillback_counter;
        let saved_carry = self.carry.clone();
        let saved_library_len = self.library_units.len();
        let mut store_touched = false;

        let res = self.compile_inner(src, &mut store_touched);
        if let Err(e) = res {
            self.notations = saved_notations;
            self.prec = saved_prec;
            self.derived_rules = saved_rules;
            self.implicits = saved_implicits;
            self.imported_chapters = saved_imports;
            self.known_words = saved_words;
            self.fillback_counter = saved_fb;
            self.carry = saved_carry;
            self.verbatim_sources.truncate(saved_verbatim_len);
            if store_touched
                || self.chapters.len() > saved_chapters_len
                || self.library_units.len() > saved_library_len
            {
                self.library_units.truncate(saved_library_len);
                self.chapters.truncate(saved_chapters_len);
                if let Err(rb_err) = self.rebuild_store_from_chapters() {
                    return Err(GeneralError::new(
                        "E-GEN-ROLLBACK",
                        e.pos,
                        format!("编译失败 ({})，且回滚核库失败 ({})", e.msg, rb_err.msg),
                    ));
                }
            }
            return Err(e);
        }
        res
    }

    fn rebuild_store_from_chapters(&mut self) -> R<()> {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        let mut fuel = Fuel::new(STEP_BUDGET);
        if self.with_bootstrap {
            admit_source(&mut store, &mut table, BOOTSTRAP_WENZ, Skin::Zh, &mut fuel)
                .map_err(|e| GeneralError::new("E-GEN-ROLLBACK", 0, format!("回滚基础库失败: {e}")))?;
        }
        if let Some(lib) = &self.library {
            lib.replay(&self.library_units, &mut store, &mut table, &mut library_fuel())?;
        }
        for ch in &self.chapters {
            let units = parse_wenz(&ch.canonical_zh_wenz, Skin::Zh)
                .map_err(|e| GeneralError::new("E-GEN-ROLLBACK", 0, format!("回滚解析失败: {e}")))?;
            for u in units {
                admit_unit(&mut store, &mut table, &u, &mut fuel)
                    .map_err(|e| GeneralError::new("E-GEN-ROLLBACK", 0, format!("回滚入库失败: {e}")))?;
            }
        }
        self.store = store;
        self.table = table;
        Ok(())
    }

    fn compile_inner(&mut self, src: &str, store_touched: &mut bool) -> R<GeneralBundle> {
        let stmts_raw = split_statements(src)?;
        self.verbatim_sources.push(String::from(src));

        let mut draft: Option<ChapterDraft> = None;

        for (offset, slice) in stmts_raw {
            let stmt = parse_statement(slice, offset, &self.notations, &self.prec, &self.known_words)?;
            match stmt {
                Stmt::Chapter { id, zh_label, en_label, stratum, is_continuation } => {
                    if let Some(prev) = draft.take() {
                        *store_touched = true;
                        self.seal_chapter(prev)?;
                    }
                    if is_continuation && self.chapters.is_empty() {
                        return Err(GeneralError::new(
                            "E-GEN-CONTINUATION",
                            offset,
                            "「续篇」之前尚无已封存的前篇",
                        ));
                    }
                    draft = Some(ChapterDraft {
                        id,
                        zh_label,
                        en_label,
                        stratum,
                        decls: Vec::new(),
                        readings: Vec::new(),
                        fill_backs: Vec::new(),
                        source_chunks: vec![String::from(slice)],
                        carried: Vec::new(),
                    });
                }
                other => {
                    if draft.is_none() {
                        let idx = self.chapters.len() + 1;
                        draft = Some(ChapterDraft {
                            id: format!("GEN-CH{idx}"),
                            zh_label: format!("第{idx}篇"),
                            en_label: format!("Chapter{idx}"),
                            stratum: None,
                            decls: Vec::new(),
                            readings: Vec::new(),
                            fill_backs: Vec::new(),
                            source_chunks: Vec::new(),
                            carried: Vec::new(),
                        });
                    }
                    let d = draft.as_mut().unwrap();
                    d.source_chunks.push(String::from(slice));
                    self.process_statement(d, other, offset)?;
                }
            }
        }

        if let Some(last) = draft.take() {
            *store_touched = true;
            self.seal_chapter(last)?;
        }

        Ok(self.snapshot_bundle())
    }

    /// Produce the current verified [`GeneralBundle`] snapshot of this session.
    pub fn snapshot_bundle(&self) -> GeneralBundle {
        let active_derived_rules: Vec<DerivedRuleSnapshot> = self
            .derived_rules
            .values()
            .map(|r| DerivedRuleSnapshot {
                name: r.name.clone(),
                theorem: r.theorem.clone(),
                params: r.params.clone(),
                expansion: r.body.as_ref().map(fmt_gen_term),
            })
            .collect();

        GeneralBundle {
            verbatim_source: self.verbatim_sources.join("\n\n"),
            chapters: self.chapters.clone(),
            active_notations: self.notations.snapshot(),
            active_precedence: self.prec.snapshot(),
            active_derived_rules,
            active_implicits: self.implicits.clone(),
            imported_chapters: self.imported_chapters.clone(),
            library_units: self.library_units.clone(),
        }
    }

    fn process_import(&mut self, draft: &mut ChapterDraft, name: &str, pos: usize) -> R<()> {
        if name == "通用记法" {
            if !self.imported_chapters.iter().any(|s| s == name) {
                let stmts = split_statements(STD_NOTATION_PRELUDE)?;
                for (off, slice) in stmts {
                    let st = parse_statement(slice, off, &self.notations, &self.prec, &self.known_words)?;
                    self.process_statement(draft, st, pos)?;
                }
                self.imported_chapters.push(String::from(name));
            }
            return Ok(());
        }
        if let Some(ch) = self
            .chapters
            .iter()
            .find(|c| c.id == name || c.zh_label == name || c.en_label == name)
            .cloned()
        {
            for (k, v) in ch.implicits_after {
                self.implicits.entry(k).or_insert(v);
            }
            if !self.imported_chapters.iter().any(|s| s == name) {
                self.imported_chapters.push(String::from(name));
            }
            return Ok(());
        }
        self.import_from_library(draft, name, pos)
    }

    /// `引 裂蕴。`: admit the library unit that declares the word (or has that id or
    /// label) together with the units it rests on.
    fn import_from_library(&mut self, draft: &ChapterDraft, name: &str, pos: usize) -> R<()> {
        let at = |e: GeneralError| GeneralError { pos, ..e };
        let mut lib = match &self.library {
            Some(l) => l.clone(),
            None => Rc::new(Library::native().map_err(at)?),
        };
        let mut found = lib.find(name);
        while found.is_none() && lib.public_loaded() < self.public_limit {
            lib = Rc::new(lib.with_next_public().map_err(at)?);
            found = lib.find(name);
        }
        self.library = Some(lib.clone());
        let Some(idx) = found else {
            return Err(GeneralError::new(
                "E-GEN-IMPORT",
                pos,
                format!("未知引入「{name}」（可引入「通用记法」、本会话已封存的篇名，或公共库中的字与单元名）"),
            ));
        };
        if !self.with_bootstrap {
            return Err(GeneralError::new("E-GEN-IMPORT", pos, "空会话未载入基础库，不能引公共库"));
        }
        if lib.unit(idx).preloaded {
            return Ok(());
        }
        if self.library_units.is_empty() {
            let late = if draft.decls.iter().any(|d| d.rec_name.is_some()) {
                "要写在本篇第一个「立型」之前"
            } else if self.table.inductive_count() != lib.preloaded_inductives() {
                "来得太晚：同一会话里，前面的篇已经「立型」而没有引过公共库。把引库的篇放到最前面，或另开会话"
            } else {
                ""
            };
            if !late.is_empty() {
                return Err(GeneralError::new("E-GEN-IMPORT-LATE", pos, format!("「引 {name}」{late}")));
            }
        }
        let closure = lib.closure(idx);
        let need: Vec<usize> = closure
            .iter()
            .copied()
            .filter(|&i| !self.library_units.iter().any(|u| u.id == lib.unit(i).ast.id))
            .collect();
        for &i in &need {
            let unit = &lib.unit(i).ast;
            let taken = |w: &&str| {
                self.table.lookup(w).is_some()
                    || find_prior_decl_idx(&draft.decls, w).is_some()
                    || self.carry.states(w)
                    || self.notations.is_operator(w)
            };
            if let Some(w) = unit_words(unit).find(taken) {
                return Err(GeneralError::new(
                    "E-GEN-IMPORT-NAME",
                    pos,
                    format!("「引 {name}」要带入单元「{}」，其中的「{w}」本文已另有所指", unit.zh_label),
                ));
            }
            // Whoever writes 「引 倍」 knows that 倍 is now the library's.
            if let Some(w) = unit_words(unit).find(|w| *w != name && self.carry.ended(w)) {
                return Err(GeneralError::new(
                    "E-GEN-IMPORT-NAME",
                    pos,
                    format!("「引 {name}」要带入单元「{}」，其中也有「{w}」，与前面一篇所说的「{w}」不是一回事；请给前面的换个名字，或直接写「引 {w}」", unit.zh_label),
                ));
            }
        }
        let mut fuel = library_fuel();
        for &i in &need {
            let admitted = lib.admit(i, &mut self.store, &mut self.table, &mut fuel).map_err(at)?;
            self.library_units.push(admitted);
            self.known_words.extend(unit_words(&lib.unit(i).ast).map(String::from));
        }
        // Also for units that were here before this text asked for them.
        for &i in &closure {
            for (k, v) in &lib.unit(i).implicits {
                self.implicits.entry(k.clone()).or_insert_with(|| v.clone());
            }
        }
        let label = &lib.unit(idx).ast.zh_label;
        if !self.imported_chapters.iter().any(|s| s == label) {
            self.imported_chapters.push(label.clone());
        }
        Ok(())
    }

    /// Admit the library units a finished bundle rests on, and return every name that
    /// bundle could use without declaring it: `bootstrap_names` and the units' words.
    fn admit_recorded_library(
        &mut self,
        recorded: &[LibraryUnit],
        bootstrap_names: &BTreeSet<String>,
    ) -> R<BTreeSet<String>> {
        let mut given = bootstrap_names.clone();
        if recorded.is_empty() {
            return Ok(given);
        }
        let mut lib = match &self.library {
            Some(l) => l.clone(),
            None => Rc::new(Library::native()?),
        };
        while lib.public_loaded() < self.public_limit && recorded.iter().any(|u| lib.find(&u.id).is_none()) {
            lib = Rc::new(lib.with_next_public()?);
        }
        lib.replay(recorded, &mut self.store, &mut self.table, &mut library_fuel())?;
        for u in recorded {
            if let Some(i) = lib.find(&u.id) {
                given.extend(unit_words(&lib.unit(i).ast).map(String::from));
            }
            if !self.library_units.contains(u) {
                self.library_units.push(u.clone());
            }
        }
        self.known_words.extend(given.iter().cloned());
        self.library = Some(lib);
        Ok(given)
    }

    /// A question to the kernel that a limit stopped has no answer. What was read on the
    /// strength of one may be wrong, so the statement is refused.
    fn process_statement(&mut self, draft: &mut ChapterDraft, stmt: Stmt, pos: usize) -> R<()> {
        self.undecided.take();
        let done = self.process_hinted(draft, stmt, pos);
        match self.undecided.take() {
            Some(why) => Err(GeneralError::new("E-GEN-KERNEL", pos, why)),
            None => done,
        }
    }

    fn process_hinted(&mut self, draft: &mut ChapterDraft, stmt: Stmt, pos: usize) -> R<()> {
        let left_behind = self.carry.left_behind(&stmt);
        let (Some(hint), before) = (left_behind, draft.decls.len()) else {
            return self.process_written(draft, stmt, pos);
        };
        // Ask the kernel right away, so that its refusal comes with the hint.
        let done = self.process_written(draft, stmt, pos).and_then(|()| match &draft.decls[before..] {
            [decl] => self.kernel_admits(&draft.decls[..before], decl.clone()).map_err(|e| GeneralError::new("E-GEN-KERNEL", pos, e)),
            _ => Ok(()),
        });
        done.map_err(|e| GeneralError { msg: format!("{}。{hint}", e.msg), ..e })
    }

    fn process_written(&mut self, draft: &mut ChapterDraft, stmt: Stmt, pos: usize) -> R<()> {
        let Some((stmt, after)) = self.write_out(&draft.decls, stmt, pos)? else { return Ok(()) };
        let hint = after.as_ref().and_then(|a| a.to_bring(self));
        let untyped = after.as_ref().and_then(|a| a.untyped(pos));
        self.process_plain(draft, stmt, after, pos).map_err(|e| match (untyped, hint) {
            (Some(untyped), _) if e.code == "E-GEN-UNSOLVED-META" => untyped,
            (_, Some(hint)) => GeneralError { msg: format!("{}。{hint}", e.msg), ..e },
            _ => e,
        })
    }

    fn process_plain(&mut self, draft: &mut ChapterDraft, stmt: Stmt, after: Option<carry::After>, pos: usize) -> R<()> {
        match stmt {
            Stmt::Chapter { .. } | Stmt::State { .. } | Stmt::Example { .. } => unreachable!(),
            Stmt::Import(name) => self.process_import(draft, &name, pos),
            Stmt::Notation(note) => {
                self.notations
                    .add_op(note)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(())
            }
            Stmt::Mixfix(tmpl) => {
                self.notations
                    .add_mixfix(tmpl)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(())
            }
            Stmt::PrecOrder { tighter, looser } => {
                if !self.notations.has_infix(&tighter) {
                    return Err(GeneralError::new(
                        "E-GEN-PREC",
                        pos,
                        format!("定读所指算符「{}」尚未以中缀记法定义", tighter),
                    ));
                }
                if !self.notations.has_infix(&looser) {
                    return Err(GeneralError::new(
                        "E-GEN-PREC",
                        pos,
                        format!("定读所指算符「{}」尚未以中缀记法定义", looser),
                    ));
                }
                self.prec
                    .declare_tighter(&tighter, &looser)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(())
            }
            Stmt::PrecAssoc { op, assoc } => {
                if !self.notations.has_infix(&op) {
                    return Err(GeneralError::new(
                        "E-GEN-PREC",
                        pos,
                        format!("定读所指算符「{}」尚未以中缀记法定义", op),
                    ));
                }
                self.prec
                    .declare_assoc(&op, assoc)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(())
            }
            Stmt::Ind { reach, body_kind, name, rec_name, univs, walls, params, arity, ctors } => {
                let imp_mask: Vec<bool> = params.iter().map(|b| b.implicit).collect();
                let decl = self.lower_ind(
                    &draft.decls,
                    reach,
                    body_kind,
                    name,
                    rec_name,
                    univs,
                    walls,
                    params,
                    arity,
                    ctors,
                    pos,
                )?;
                self.record_decl_words(&decl);
                self.record_implicits(&decl.name, &imp_mask);
                draft.decls.push(decl);
                Ok(())
            }
            Stmt::Def { reach, body_kind, name, univs, walls, params, ty, value } => {
                let imp_mask: Vec<bool> = params.iter().map(|b| b.implicit).collect();
                let decl = self.lower_def(
                    &draft.decls,
                    reach,
                    body_kind,
                    Role::Yong,
                    name,
                    univs,
                    walls,
                    params,
                    ty,
                    value,
                    pos,
                )?;
                self.record_decl_words(&decl);
                self.record_implicits(&decl.name, &imp_mask);
                if let Some(after) = after {
                    self.carried(draft, after, &decl, pos)?;
                }
                draft.decls.push(decl);
                Ok(())
            }
            Stmt::Theorem { reach, body_kind, name, univs, walls, params, ty, proof } => {
                let imp_mask: Vec<bool> = params.iter().map(|b| b.implicit).collect();
                let decl = self.lower_def(
                    &draft.decls,
                    reach,
                    body_kind,
                    Role::Lv,
                    name,
                    univs,
                    walls,
                    params,
                    ty,
                    Some(proof),
                    pos,
                )?;
                self.record_decl_words(&decl);
                self.record_implicits(&decl.name, &imp_mask);
                if let Some(after) = after {
                    self.carried(draft, after, &decl, pos)?;
                }
                draft.decls.push(decl);
                Ok(())
            }
            Stmt::DerivedRule { name, theorem, params, body } => {
                self.register_derived_rule(&draft.decls, name, theorem, params, body, pos)
            }
            Stmt::AskReadings { univs, params, operand_labels, groupings, .. } => {
                let report = self.evaluate_ask_readings(
                    &draft.decls,
                    &univs,
                    &params,
                    &operand_labels,
                    &groupings,
                    pos,
                )?;
                draft.readings.push(report);
                Ok(())
            }
            Stmt::FillBack { orig_name, gen_name, concrete_args, extra_params, proof, label } => {
                let (decl, report) = self.build_fill_back(
                    &draft.decls,
                    orig_name,
                    gen_name,
                    concrete_args,
                    extra_params,
                    proof,
                    label,
                    pos,
                )?;
                self.record_decl_words(&decl);
                draft.decls.push(decl);
                draft.fill_backs.push(report);
                Ok(())
            }
        }
    }

    fn record_decl_words(&mut self, decl: &DeclAst) {
        self.known_words.insert(decl.name.zh.clone());
        self.known_words.insert(decl.name.en.clone());
        if let Some(r) = &decl.rec_name {
            self.known_words.insert(r.zh.clone());
            self.known_words.insert(r.en.clone());
        }
        for c in &decl.ctors {
            self.known_words.insert(c.name.zh.clone());
            self.known_words.insert(c.name.en.clone());
        }
    }

    fn record_implicits(&mut self, name: &DualName, mask: &[bool]) {
        if mask.iter().any(|&b| b) {
            self.implicits.insert(name.zh.clone(), mask.to_vec());
            if name.en != name.zh {
                self.implicits.insert(name.en.clone(), mask.to_vec());
            }
        }
    }

    // ------------------------------------------------------------ lowering with Sem

    fn build_lowerer<'a>(&'a self, prior_decls: &[DeclAst]) -> R<Lowerer<'a>> {
        let mut l = Lowerer::new(self.store.view(), &self.table, &self.derived_rules, &self.implicits);
        for d in prior_decls {
            l.load_local_decl(d)?;
        }
        Ok(l)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_ind(
        &self,
        prior_decls: &[DeclAst],
        reach: Reach,
        body_kind: BodyKind,
        name: DualName,
        rec_name: DualName,
        univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        arity: GenTerm,
        ctors: Vec<GenCtorDecl>,
        pos: usize,
    ) -> R<DeclAst> {
        let mut l = self.build_lowerer(prior_decls)?;
        let mut sc = LowerScope::default();
        let mut ast_params = Vec::with_capacity(params.len());
        let mut param_tms = Vec::with_capacity(params.len());
        for b in &params {
            let (ty_ast, ty_tm) = l.lower_term(&univs, None, &mut sc, &b.ty, pos)?;
            let name = sc.push(&b.name, ty_tm.clone());
            ast_params.push(Binder { name, ty: ty_ast });
            param_tms.push(ty_tm);
        }
        let (arity_ast, arity_rest_tm) = l.lower_term(&univs, None, &mut sc, &arity, pos)?;
        let full_arity = wrap_pi(&param_tms, arity_rest_tm);
        let imp_mask: Vec<bool> = params.iter().map(|b| b.implicit).collect();
        if imp_mask.iter().any(|&b| b) {
            l.implicits.insert(name.zh.clone(), imp_mask.clone());
            if name.en != name.zh {
                l.implicits.insert(name.en.clone(), imp_mask);
            }
        }
        l.sem.locals.push(Rc::new(ItemSem {
            univ: univs.len(),
            sig: full_arity,
            body: SemBody::Opaque,
        }));
        let mut ast_ctors = Vec::with_capacity(ctors.len());
        for c in &ctors {
            let mut sc2 = sc.clone();
            let mut fields = Vec::with_capacity(c.fields.len());
            for f in &c.fields {
                let (fty_ast, fty_tm) = l.lower_term(&univs, Some(&name), &mut sc2, &f.ty, pos)?;
                let name = sc2.push(&f.name, fty_tm);
                fields.push(Binder { name, ty: fty_ast });
            }
            let (ret_ast, _) = l.lower_term(&univs, Some(&name), &mut sc2, &c.ret, pos)?;
            ast_ctors.push(CtorAst { name: c.name.clone(), fields, ret: ret_ast });
        }
        l.finished(pos)?;
        Ok(DeclAst {
            reach,
            role: Role::Ti,
            body: body_kind,
            name,
            rec_name: Some(rec_name),
            univs,
            walls,
            params: ast_params,
            ty: arity_ast,
            ctors: ast_ctors,
            value: None,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_def(
        &self,
        prior_decls: &[DeclAst],
        reach: Reach,
        body_kind: BodyKind,
        role: Role,
        name: DualName,
        univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        ty: GenTerm,
        value: Option<GenTerm>,
        pos: usize,
    ) -> R<DeclAst> {
        self.lower_def_asking(prior_decls, reach, body_kind, role, name, univs, walls, params, ty, value, pos, None)
    }

    /// The same, and answer every question that `carry.rs` left in the text.
    #[allow(clippy::too_many_arguments)]
    fn lower_def_asking(
        &self,
        prior_decls: &[DeclAst],
        reach: Reach,
        body_kind: BodyKind,
        role: Role,
        name: DualName,
        univs: Vec<String>,
        walls: Vec<WallTag>,
        params: Vec<GenBinder>,
        ty: GenTerm,
        value: Option<GenTerm>,
        pos: usize,
        answers: Option<&mut Vec<Answer>>,
    ) -> R<DeclAst> {
        let mut l = self.build_lowerer(prior_decls)?;
        let mut sc = LowerScope::default();
        let use_bidir = answers.is_some()
            || params.iter().any(|b| l.term_uses_bidir(&sc, &b.ty))
            || l.term_uses_bidir(&sc, &ty)
            || value.as_ref().is_some_and(|v| l.term_uses_bidir(&sc, v));

        if !use_bidir {
            let mut ast_params = Vec::with_capacity(params.len());
            for b in &params {
                let (ty_ast, ty_tm) = l.lower_term(&univs, None, &mut sc, &b.ty, pos)?;
                let name = sc.push(&b.name, ty_tm);
                ast_params.push(Binder { name, ty: ty_ast });
            }
            let (ty_ast, _) = l.lower_term(&univs, None, &mut sc, &ty, pos)?;
            let val_ast = match value {
                Some(v) => Some(l.lower_term(&univs, None, &mut sc, &v, pos)?.0),
                None => None,
            };
            l.finished(pos)?;
            return Ok(DeclAst {
                reach,
                role,
                body: body_kind,
                name,
                rec_name: None,
                univs,
                walls,
                params: ast_params,
                ty: ty_ast,
                ctors: Vec::new(),
                value: val_ast,
            });
        }

        // Bidirectional meta-assisted lowering (single-declaration `MetaCtx`).
        let mut mctx = MetaCtx::new();
        let mut param_us = Vec::with_capacity(params.len());
        for b in &params {
            let ty_u = if b.ty.is_omitted() {
                let u = mctx.fresh_level_meta();
                let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                UTm::Meta(m, vec![])
            } else {
                l.lower_term_bidir(&mut mctx, &univs, None, &mut sc, &b.ty, None, pos)?
            };
            sc.push_u(&b.name, ty_u.clone());
            param_us.push(ty_u);
        }
        let body_ctx_len = sc.ctx.len();
        let ty_u = if ty.is_omitted() {
            let u = mctx.fresh_level_meta();
            let m = mctx.fresh_term_meta(body_ctx_len, UTm::Sort(ULevel::Meta(u)));
            UTm::Meta(m, vec![])
        } else {
            l.lower_term_bidir(&mut mctx, &univs, None, &mut sc, &ty, None, pos)?
        };
        let val_u = match value {
            Some(v) => {
                let vu = l.lower_term_bidir(&mut mctx, &univs, None, &mut sc, &v, Some(&ty_u), pos)?;
                // Only unify inferred type against `ty_u` when either side still contains
                // an unsolved meta (the kernel `WenLiLaw` remains sole judge of well-typedness).
                if ty_u.has_any_meta() || vu.has_any_meta() || ty.is_omitted() {
                    if let Ok(vt) = l.infer_utm(&mut mctx, &mut sc, &vu, pos) {
                        let _ = mctx.unify_tm(&mut l.sem, &sc.ctx, &vt, &ty_u);
                    }
                }
                Some(vu)
            }
            None => None,
        };

        // Zonk strictly at declaration boundary — fail closed on ANY unsolved meta!
        let mut ast_params = Vec::with_capacity(param_us.len());
        for (idx, pu) in param_us.iter().enumerate() {
            let pt = mctx
                .zonk_tm_at(pu, idx)
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            let pa = l.tm_to_ast(&pt, &sc.names[..idx], &univs, pos)?;
            ast_params.push(Binder { name: sc.names[idx].clone(), ty: pa });
        }
        let ty_tm = mctx
            .zonk_tm_at(&ty_u, body_ctx_len)
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        let ty_ast = l.tm_to_ast(&ty_tm, &sc.names, &univs, pos)?;
        let val_ast = match val_u {
            Some(vu) => {
                let vtm = mctx
                    .zonk_tm_at(&vu, body_ctx_len)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Some(l.tm_to_ast(&vtm, &sc.names, &univs, pos)?)
            }
            None => None,
        };
        if let Some(answers) = answers {
            for q in core::mem::take(&mut l.asked) {
                let mut plain = |t: &UTm, depth: usize| -> R<Term> {
                    let t = mctx.zonk_tm_at(t, depth).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    l.tm_to_ast(&t, &q.names[..depth], &univs, pos)
                };
                let mut around = Vec::with_capacity(q.names.len());
                for (at, ty) in q.around.iter().enumerate() {
                    around.push(Binder { name: q.names[at].clone(), ty: plain(ty, at)? });
                }
                let depth = q.names.len();
                let (is, like) = (plain(&q.is, depth)?, plain(&q.like, depth)?);
                let mut speaks_of = BTreeSet::new();
                [&is, &like].into_iter().for_each(|t| collect_term_free_ast_refs(t, &BTreeSet::new(), &mut speaks_of));
                answers.push(Answer { number: q.number, unclear: !speaks_of.is_disjoint(&q.short_for), is, like, around });
            }
        }

        l.finished(pos)?;
        Ok(DeclAst {
            reach,
            role,
            body: body_kind,
            name,
            rec_name: None,
            univs,
            walls,
            params: ast_params,
            ty: ty_ast,
            ctors: Vec::new(),
            value: val_ast,
        })
    }

    // ------------------------------------------------------------ 推曰 (derived rules + G6 unused hyp check)

    fn register_derived_rule(
        &mut self,
        prior_decls: &[DeclAst],
        name: String,
        theorem: String,
        params: Vec<String>,
        body: Option<GenTerm>,
        pos: usize,
    ) -> R<()> {
        if self.derived_rules.contains_key(&name) {
            return Err(GeneralError::new(
                "E-GEN-RULE-CONFLICT",
                pos,
                format!("推法「{}」已定义，不得重复声明", name),
            ));
        }

        // Locate backing theorem in current chapter OR committed store, verify it is
        // proved (NOT Body::Posited!), and check G6: no declared Prop hypothesis may be unused!
        let (theorem_univs, hypothesis_count, theorem_dual) =
            self.audit_rule_theorem(prior_decls, &theorem, pos)?;

        // Audit custom rule template body (BUG-2): reject duplicate params, undeclared
        // slots, bodies that ignore `theorem`, or bodies smuggling a `Posited` item.
        if let Some(b) = &body {
            let mut seen_params = BTreeSet::new();
            for p in &params {
                if !seen_params.insert(p.as_str()) {
                    return Err(GeneralError::new(
                        "E-GEN-RULE",
                        pos,
                        format!("推法「{}」的参数「{}」重复声明", name, p),
                    ));
                }
            }
            let mut used_slots = BTreeSet::new();
            collect_slots(b, &mut used_slots);
            for s in &used_slots {
                if !seen_params.contains(s.as_str()) {
                    return Err(GeneralError::new(
                        "E-GEN-RULE",
                        pos,
                        format!("推法「{}」展开式引用了未声明的占位符「{}」", name, s),
                    ));
                }
            }
            // Audit the unreduced source for posited dependencies, even in dead code.
            let mut refs = Around::default();
            free_idents(b, &BTreeSet::new(), &mut refs);
            // What comes later could rest on anything, also on this very rule.
            let to_come = refs.names.iter()
                .find(|r| find_prior_decl_idx(prior_decls, r).is_none() && self.table.lookup(r).is_none())
                .or_else(|| refs.rules.iter().find(|r| !self.derived_rules.contains_key(*r)));
            if let Some(r) = to_come {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNKNOWN",
                    pos,
                    format!("推法「{name}」展开式里的「{r}」此时尚未定义，无从核对其根据"),
                ));
            }
            for r in &refs.names {
                if let Some(ax) = self.find_posited_dep(prior_decls, r) {
                    let msg = if &ax == r {
                        format!(
                            "推法「{}」展开式夹带了无证公设（立）「{}」，不得充作推法根据",
                            name, r
                        )
                    } else {
                        format!(
                            "推法「{}」展开式引用「{}」，其传递依赖于无证公设（立）「{}」，不得充作推法根据",
                            name, r, ax
                        )
                    };
                    return Err(GeneralError::new("E-GEN-RULE-UNPROVED", pos, msg));
                }
            }
            let mut lowerer = self.build_lowerer(prior_decls)?;
            let mut audit = TemplateUsage { lowerer: &mut lowerer, theorem: &theorem_dual, params: &params, bound: Vec::new() };
            let used = audit.check(b).map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?;
            if !used[0] {
                return Err(GeneralError::new(
                    "E-GEN-RULE", pos,
                    format!("推法「{name}」的展开式化简后未引用所依律「{theorem}」"),
                ));
            }
            for (p, live) in params.iter().zip(&used[1..]) {
                if !live {
                    return Err(GeneralError::new(
                        "E-GEN-RULE", pos,
                        format!("推法「{name}」的展开式化简后未使用参数「{p}」"),
                    ));
                }
            }
        } else if !params.is_empty() {
            return Err(GeneralError::new(
                "E-GEN-RULE",
                pos,
                format!("推法「{}」声明了参数列表却未给出 `:=` 展开式（禁止静默忽略参数）", name),
            ));
        }

        self.derived_rules.insert(
            name.clone(),
            DerivedRule { name, theorem, params, body: body.as_ref().map(close_template), theorem_univs, hypothesis_count },
        );
        Ok(())
    }

    /// Resolve `name` (in `prior_decls` or committed `store`) and walk its full
    /// transitive dependency cone (both signatures and bodies, same-chapter and
    /// cross-chapter), returning the name of the first `Body::Posited` item found.
    fn find_posited_dep(&self, prior_decls: &[DeclAst], name: &str) -> Option<String> {
        self.posited_deps(prior_decls, [name].into_iter()).into_iter().next()
    }

    /// The names of all `Body::Posited` items that one of `names` rests on, in that way.
    fn posited_deps<'n>(&self, prior_decls: &[DeclAst], names: impl Iterator<Item = &'n str>) -> Vec<String> {
        let mut visited_local: BTreeSet<usize> = BTreeSet::new();
        let mut visited_store: BTreeSet<(FaceId, u16)> = BTreeSet::new();
        let mut found = Vec::new();
        for name in names {
            self.posited_deps_of(prior_decls, name, &mut visited_local, &mut visited_store, &mut found);
        }
        found
    }

    fn posited_deps_of(
        &self,
        prior_decls: &[DeclAst],
        name: &str,
        visited_local: &mut BTreeSet<usize>,
        visited_store: &mut BTreeSet<(FaceId, u16)>,
        found: &mut Vec<String>,
    ) {
        if let Some(idx) = find_prior_decl_idx(prior_decls, name) {
            if !visited_local.insert(idx) {
                return;
            }
            let d = &prior_decls[idx];
            if d.body == BodyKind::Posited || (d.rec_name.is_none() && d.value.is_none()) {
                found.push(d.name.zh.clone());
            }
            let mut refs = BTreeSet::new();
            collect_decl_free_refs(d, &mut refs);
            for r in refs {
                self.posited_deps_of(prior_decls, &r, visited_local, visited_store, found);
            }
            return;
        }
        let (face, item) = match self.table.lookup(name) {
            Some(NameRef::Item { face, item } | NameRef::Ctor { face, item, .. } | NameRef::Rec { face, item }) => (face, item),
            None => return,
        };
        if let Some(zi) = self.store.get(face) {
            self.posited_in_unit(zi.items(), zi.nodes(), zi.imports(), Some(face), None, item, visited_store, found);
        }
    }

    /// Walk the full transitive dependency cone of a committed store item
    /// `(root_face, root_item)`, returning the first `Body::Posited` item name found.
    pub(crate) fn find_posited_in_store_cone(
        &self,
        root_face: FaceId,
        root_item: ItemIdx,
    ) -> Option<String> {
        let zi = self.store.get(root_face)?;
        let mut visited_store: BTreeSet<(FaceId, u16)> = BTreeSet::new();
        let mut found = Vec::new();
        self.posited_in_unit(
            zi.items(),
            zi.nodes(),
            zi.imports(),
            Some(root_face),
            None,
            root_item,
            &mut visited_store,
            &mut found,
        );
        found.into_iter().next()
    }

    /// Iterative O(V+E) transitive `Body::Posited` audit over a sealed unit's
    /// `Xing` DAG (follows `visit_locals`, `visit_items`, and `visit_imports`
    /// into committed `Store` units, inspecting BOTH `sig` and `body`).
    #[allow(clippy::too_many_arguments)]
    fn posited_in_unit(
        &self,
        items: &[daoli_wen_ti::ItemMeta],
        nodes: &[Xing],
        imports: &[daoli_wen_ti::Import],
        self_face: Option<FaceId>,
        local_decls: Option<&[DeclAst]>,
        root_item: ItemIdx,
        visited_store: &mut BTreeSet<(FaceId, u16)>,
        found: &mut Vec<String>,
    ) {
        use daoli_wen_ti::Node;
        let mut local_queue: Vec<ItemIdx> = vec![root_item];
        let mut visited_local: BTreeSet<u16> = BTreeSet::new();
        let mut visited_nodes: Vec<bool> = vec![false; nodes.len()];
        let mut node_stack: Vec<u32> = Vec::new();
        let mut ext_deps: Vec<(FaceId, ItemIdx)> = Vec::new();

        let item_display = |idx: ItemIdx| -> String {
            if let Some(f) = self_face {
                if let Some(n) = self.table.item_names(f, idx) {
                    return n.name.zh.clone();
                }
            }
            if let Some(ds) = local_decls {
                if let Some(d) = ds.get(idx.0 as usize) {
                    return d.name.zh.clone();
                }
            }
            format!("#{}", idx.0)
        };

        while let Some(it) = local_queue.pop() {
            if !visited_local.insert(it.0) {
                continue;
            }
            if let Some(f) = self_face {
                if !visited_store.insert((f, it.0)) {
                    continue;
                }
            }
            let Some(meta) = items.get(it.0 as usize) else {
                continue;
            };
            if matches!(meta.body, Body::Posited) {
                found.push(item_display(it));
            }
            node_stack.push(meta.sig.0);
            if let Body::Shown(l) | Body::Hidden(l) = meta.body {
                node_stack.push(l.0);
            }
            while let Some(nid) = node_stack.pop() {
                let ni = nid as usize;
                if ni >= nodes.len() || visited_nodes[ni] {
                    continue;
                }
                visited_nodes[ni] = true;
                let node = &nodes[ni];
                node.visit_locals(&mut |l| node_stack.push(l.0));
                node.visit_items(&mut |dep_it| local_queue.push(dep_it));
                node.visit_imports(&mut |imp_idx| {
                    if let Some(imp) = imports.get(imp_idx.0 as usize) {
                        ext_deps.push((imp.face, imp.item));
                    }
                });
            }
        }

        for (dep_face, dep_item) in ext_deps {
            if visited_store.contains(&(dep_face, dep_item.0)) {
                continue;
            }
            if let Some(zi) = self.store.get(dep_face) {
                self.posited_in_unit(
                    zi.items(),
                    zi.nodes(),
                    zi.imports(),
                    Some(dep_face),
                    None,
                    dep_item,
                    visited_store,
                    found,
                );
            }
        }
    }

    /// Audit that `theorem` is an existing, proved (transitively non-posited) theorem
    /// whose proof body genuinely uses EVERY declared proposition hypothesis (G6).
    fn audit_rule_theorem(&self, prior_decls: &[DeclAst], theorem: &str, pos: usize) -> R<(usize, usize, DualName)> {
        // Case 1: declared earlier in the current chapter.
        if let Some(idx) = prior_decls.iter().position(|d| d.name.is(theorem)) {
            let decl = &prior_decls[idx];
            if decl.body == BodyKind::Posited || decl.value.is_none() {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNPROVED",
                    pos,
                    format!("推法所依「{}」系无证公设（立），不得充作推法根据", theorem),
                ));
            }
            // Elaborate the partial unit up through `idx` so we inspect the real kernel nodes!
            let partial = UnitAst {
                id: String::from("__AUDIT_RULE__"),
                zh_label: String::from("审推"),
                en_label: String::from("AuditRule"),
                stratum: None,
                decls: prior_decls[..=idx].to_vec(),
            };
            let elab = elaborate_unit(self.store.view(), &self.table, &partial)
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, format!("审核推法「{}」失败: {e}", theorem)))?;
            let mut fuel = Fuel::new(STEP_BUDGET);
            <WenLiLaw as Law<Xing>>::admit(&WenLiLaw, &self.store.view(), &elab.candidate, &mut fuel)
                .map_err(|e| {
                    GeneralError::new(
                        "E-GEN-RULE-ILLTYPED",
                        pos,
                        format!("推法所依「{}」未通过内核核验: {:?}", theorem, e),
                    )
                })?;
            let zi = &elab.candidate;
            let mut found = Vec::new();
            self.posited_in_unit(
                zi.items(),
                zi.nodes(),
                zi.imports(),
                None,
                Some(&prior_decls[..=idx]),
                ItemIdx(idx as u16),
                &mut BTreeSet::new(),
                &mut found,
            );
            if let Some(ax) = found.into_iter().next() {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNPROVED",
                    pos,
                    format!(
                        "推法所依「{}」传递依赖于无证公设（立）「{}」，不得充作推法根据",
                        theorem, ax
                    ),
                ));
            }
            let meta = &zi.items()[idx];
            let nodes = decode(zi.nodes(), zi.imports(), None)
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?;
            let sig = nodes.0[meta.sig.0 as usize]
                .term()
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
                .clone();
            let body_loc = match meta.body {
                Body::Shown(l) | Body::Hidden(l) => l,
                Body::Posited => {
                    return Err(GeneralError::new(
                        "E-GEN-RULE-UNPROVED",
                        pos,
                        format!("推法所依「{}」无证明体", theorem),
                    ));
                }
            };
            let body = nodes.0[body_loc.0 as usize]
                .term()
                .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
                .clone();
            let mut l = self.build_lowerer(&prior_decls[..idx])?;
            let hyps = check_hypotheses_used(&mut l.sem, &sig, &body, theorem, pos)?;
            return Ok((decl.univs.len(), hyps, decl.name.clone()));
        }

        // Case 2: already admitted in the store.
        let Some((face, item_idx)) = self.table.item_by_name(theorem) else {
            return Err(GeneralError::new(
                "E-GEN-RULE-UNKNOWN",
                pos,
                format!("推法所依已证律「{}」尚未定义或未入库", theorem),
            ));
        };
        let zi = self
            .store
            .get(face)
            .ok_or_else(|| GeneralError::new("E-GEN-RULE", pos, "引用单元不在核库中"))?;
        let meta = zi
            .items()
            .get(item_idx.0 as usize)
            .ok_or_else(|| GeneralError::new("E-GEN-RULE", pos, "引用项索引越界"))?;
        let body_loc = match meta.body {
            Body::Shown(l) | Body::Hidden(l) => l,
            Body::Posited => {
                return Err(GeneralError::new(
                    "E-GEN-RULE-UNPROVED",
                    pos,
                    format!("推法所依「{}」系无证公设（立），不得充作推法根据", theorem),
                ));
            }
        };
        if let Some(ax) = self.find_posited_in_store_cone(face, item_idx) {
            return Err(GeneralError::new(
                "E-GEN-RULE-UNPROVED",
                pos,
                format!(
                    "推法所依「{}」传递依赖于无证公设（立）「{}」，不得充作推法根据",
                    theorem, ax
                ),
            ));
        }
        let nodes = decode(zi.nodes(), zi.imports(), Some(face))
            .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?;
        let sig = nodes.0[meta.sig.0 as usize]
            .term()
            .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
            .clone();
        let body = nodes.0[body_loc.0 as usize]
            .term()
            .map_err(|e| GeneralError::new("E-GEN-RULE", pos, e))?
            .clone();
        let mut sem = Sem::new(self.store.view());
        let hyps = check_hypotheses_used(&mut sem, &sig, &body, theorem, pos)?;
        let dual = self
            .table
            .item_names(face, item_idx)
            .map(|n| n.name.clone())
            .unwrap_or_else(|| DualName::new(theorem, theorem));
        Ok((meta.univ_params as usize, hyps, dual))
    }

    // ------------------------------------------------------------ 问读 (kernel-checked groupings)

    fn evaluate_ask_readings(
        &self,
        prior_decls: &[DeclAst],
        univs: &[String],
        params: &[GenBinder],
        operand_labels: &[String],
        groupings: &[(super::precedence::GroupTree, GenTerm)],
        pos: usize,
    ) -> R<ReadingReport> {
        let mut l = self.build_lowerer(prior_decls)?;
        let mut sc = LowerScope::default();
        let mut ast_params = Vec::with_capacity(params.len());
        for b in params {
            let (ty_ast, ty_tm) = l.lower_term(univs, None, &mut sc, &b.ty, pos)?;
            let name = sc.push(&b.name, ty_tm);
            ast_params.push(Binder { name, ty: ty_ast });
        }

        let mut lowered: Vec<(String, Term, Term, LevelAst)> = Vec::with_capacity(groupings.len());
        for (tree, gterm) in groupings {
            let display = tree.display_with(operand_labels);
            let (term_ast, term_tm) = l.lower_term(univs, None, &mut sc, gterm, pos)?;
            let ty_tm = l
                .sem
                .infer(&mut sc.ctx, &term_tm, 0)
                .map_err(|e| GeneralError::new("E-GEN-ASK", pos, format!("问读推断类型失败: {e}")))?;
            let sort_lvl = l
                .sem
                .sort_of(&mut sc.ctx, &ty_tm)
                .map_err(|e| GeneralError::new("E-GEN-ASK", pos, format!("问读推断宇宙阶失败: {e}")))?;
            let ty_ast = l.tm_to_ast(&ty_tm, &sc.names, univs, pos)?;
            let lvl_ast = level_to_ast(&sort_lvl, univs)
                .map_err(|e| GeneralError::new("E-GEN-ASK", pos, e.msg))?;
            lowered.push((display, term_ast, ty_ast, lvl_ast));
        }

        l.finished(pos)?;

        // Partition ALL groupings into kernel definitional equivalence classes via `WenLiLaw` `Eq.refl`!
        let mut class_reps: Vec<(Term, Term, LevelAst)> = Vec::new();
        let mut class_members: Vec<Vec<usize>> = Vec::new();
        let mut entries = Vec::with_capacity(lowered.len());

        for (idx, (display, term_ast, ty_ast, lvl_ast)) in lowered.iter().enumerate() {
            let mut assigned = None;
            for (cid, (rep_term, rep_ty, rep_lvl)) in class_reps.iter().enumerate() {
                let same = self.kernel_def_eq_probe(
                    prior_decls,
                    univs,
                    &ast_params,
                    rep_lvl,
                    rep_ty,
                    rep_term,
                    term_ast,
                );
                if same.map_err(|e| GeneralError::new("E-GEN-ASK", pos, e))? {
                    assigned = Some(cid);
                    break;
                }
            }
            let cid = match assigned {
                Some(c) => {
                    class_members[c].push(idx);
                    c
                }
                None => {
                    let c = class_reps.len();
                    class_reps.push((term_ast.clone(), ty_ast.clone(), lvl_ast.clone()));
                    class_members.push(vec![idx]);
                    c
                }
            };
            entries.push(ReadingEntry {
                index: idx,
                grouping: display.clone(),
                class_id: cid,
                term_repr: fmt_ast_term(term_ast),
            });
        }

        let classes: Vec<ReadingClass> = class_members
            .into_iter()
            .enumerate()
            .map(|(cid, indices)| ReadingClass {
                class_id: cid,
                representative: fmt_ast_term(&class_reps[cid].0),
                groupings: indices.iter().map(|&i| lowered[i].0.clone()).collect(),
            })
            .collect();

        Ok(ReadingReport {
            total_groupings: lowered.len(),
            all_equivalent: classes.len() == 1,
            classes,
            entries,
        })
    }

    /// Ask the REAL `WenLiLaw` kernel whether `lhs` and `rhs` of type `ty : Sort lvl`
    /// under `univs` and `params` are definitionally equal (`Eq.refl` type-checks!).
    /// An error means a limit stopped the check, so nothing was decided.
    #[allow(clippy::too_many_arguments)]
    fn kernel_def_eq_probe(
        &self,
        prior_decls: &[DeclAst],
        univs: &[String],
        params: &[Binder],
        lvl: &LevelAst,
        ty: &Term,
        lhs: &Term,
        rhs: &Term,
    ) -> Result<bool, String> {
        let eq_ty = Term::App {
            head: Box::new(Term::Inst { name: String::from("同"), levels: vec![lvl.clone()] }),
            args: vec![ty.clone(), lhs.clone(), rhs.clone()],
        };
        let refl = Term::App {
            head: Box::new(Term::Inst { name: String::from("同反"), levels: vec![lvl.clone()] }),
            args: vec![ty.clone(), lhs.clone()],
        };
        let probe = DeclAst {
            reach: Reach::In,
            role: Role::Lv,
            body: BodyKind::Hidden,
            name: DualName::new("@问读核", "@ask_probe"),
            rec_name: None,
            univs: univs.to_vec(),
            walls: vec![WallTag::Li],
            params: params.to_vec(),
            ty: eq_ty,
            ctors: Vec::new(),
            value: Some(refl),
        };
        match self.kernel_judges(prior_decls, probe) {
            Ok(()) => Ok(true),
            Err(refusal) if refusal.undecided => Err(refusal.says()),
            Err(_) => Ok(false),
        }
    }

    /// Does the kernel take `decl` after `prior_decls`? Nothing is kept.
    ///
    /// If a limit stopped it, nothing was decided, and `undecided` keeps that until the
    /// statement at hand is refused for it, whatever the caller makes of the error.
    fn kernel_admits(&self, prior_decls: &[DeclAst], decl: DeclAst) -> Result<(), String> {
        self.kernel_judges(prior_decls, decl).map_err(|refusal| {
            let undecided = refusal.undecided;
            let why = refusal.says();
            if undecided {
                *self.undecided.borrow_mut() = Some(why.clone());
            }
            why
        })
    }

    fn kernel_judges(&self, prior_decls: &[DeclAst], decl: DeclAst) -> Result<(), Refusal> {
        let mut decls = prior_decls.to_vec();
        decls.push(decl);
        let unit = UnitAst {
            id: String::from("__ASK_PROBE__"),
            zh_label: String::from("问读核"),
            en_label: String::from("AskProbe"),
            stratum: None,
            decls,
        };
        let elab = elaborate_unit(self.store.view(), &self.table, &unit).map_err(|e| Refusal {
            undecided: matches!(&e, SkinError::Elab { msg, .. } if stopped(msg)),
            why: format!("{e}"),
        })?;
        let mut fuel = Fuel::new(STEP_BUDGET);
        <WenLiLaw as Law<Xing>>::admit(&WenLiLaw, &self.store.view(), &elab.candidate, &mut fuel)
            .map(|_| ())
            .map_err(|e| Refusal {
                undecided: matches!(e.error, LiError::Budget(_) | LiError::DepthExceeded | LiError::LevelTooDeep),
                why: format!("{e:?}"),
            })
    }

    // ------------------------------------------------------------ 回填核对 (general kernel fill-back)

    #[allow(clippy::too_many_arguments)]
    fn build_fill_back(
        &mut self,
        prior_decls: &[DeclAst],
        orig_name: String,
        gen_name: String,
        concrete_args: Vec<GenTerm>,
        extra_params: Vec<GenBinder>,
        proof: Option<GenTerm>,
        label: Option<String>,
        pos: usize,
    ) -> R<(DeclAst, FillBackReport)> {
        self.fillback_counter += 1;
        let idx = self.fillback_counter;
        let thm_zh = label
            .clone()
            .unwrap_or_else(|| format!("回填核_{}_{}", orig_name, idx));
        let thm_en = label
            .map(|l| format!("fillback_{}", l))
            .unwrap_or_else(|| format!("fillback_{}_{}", idx, self.chapters.len() + 1));

        let mut l = self.build_lowerer(prior_decls)?;
        let (orig_univs, gen_univs) = l.resolve_fillback_univs(&orig_name, &gen_name, pos)?;
        let univs: Vec<String> = (0..orig_univs).map(|i| format!("u{i}")).collect();
        let mut sc = LowerScope::default();
        let mut ast_params = Vec::new();

        if !extra_params.is_empty() {
            for b in &extra_params {
                let (ty_ast, ty_tm) = l.lower_term(&univs, None, &mut sc, &b.ty, pos)?;
                let name = sc.push(&b.name, ty_tm);
                ast_params.push(Binder { name, ty: ty_ast });
            }
        } else {
            // Auto-extract parameters from `orig_name`'s declared signature!
            let orig_sig = l.resolve_item_sig(&orig_name, pos)?;
            let mut cur = orig_sig;
            while let Tm::Pi(dom, cod) = &*cur {
                let pname = own_var(&sc.names);
                let dom_ast = l.tm_to_ast(dom, &sc.names, &univs, pos)?;
                sc.enter(&pname, dom.clone(), None);
                ast_params.push(Binder { name: pname, ty: dom_ast });
                cur = cod.clone();
            }
        }

        let mut arg_asts = Vec::with_capacity(concrete_args.len() + ast_params.len());
        let mut arg_tms = Vec::with_capacity(concrete_args.len() + ast_params.len());
        let mut concrete_reprs = Vec::with_capacity(concrete_args.len());
        for a in &concrete_args {
            concrete_reprs.push(fmt_gen_term(a));
            let (a_ast, a_tm) = l.lower_term(&univs, None, &mut sc, a, pos)?;
            arg_asts.push(a_ast);
            arg_tms.push(a_tm);
        }

        let mut orig_call_args = Vec::with_capacity(ast_params.len());
        let mut orig_call_tms = Vec::with_capacity(ast_params.len());
        for i in (0..ast_params.len() as u32).rev() {
            let (p_ast, p_tm) = (sc.at(i), mk(Tm::Var(i)));
            arg_asts.push(p_ast.clone());
            arg_tms.push(p_tm.clone());
            orig_call_args.push(p_ast);
            orig_call_tms.push(p_tm);
        }

        let lvl_params: Vec<LevelAst> = univs.iter().map(|u| LevelAst::Param(u.clone())).collect();
        let gen_head_ast = if gen_univs > 0 {
            Term::Inst { name: gen_name.clone(), levels: lvl_params.clone() }
        } else {
            Term::Ident(gen_name.clone())
        };
        let orig_head_ast = if orig_univs > 0 {
            Term::Inst { name: orig_name.clone(), levels: lvl_params.clone() }
        } else {
            Term::Ident(orig_name.clone())
        };

        let lhs_ast = if arg_asts.is_empty() {
            gen_head_ast.clone()
        } else {
            Term::App { head: Box::new(gen_head_ast), args: arg_asts }
        };
        let rhs_ast = if orig_call_args.is_empty() {
            orig_head_ast
        } else {
            Term::App { head: Box::new(orig_head_ast), args: orig_call_args }
        };

        let gen_tg = l.resolve(&gen_name).ok_or_else(|| {
            GeneralError::new("E-GEN-FILLBACK", pos, format!("未找到声明「{}」", gen_name))
        })?;
        let ls = (0..gen_univs).map(|i| Level::Param(i as u16)).collect();
        let gen_head_tm = l.build_target(&gen_name, gen_tg, Some(ls), pos)?;
        let lhs_tm = apps(gen_head_tm, &arg_tms);
        let ret_ty_tm = l
            .sem
            .infer(&mut sc.ctx, &lhs_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-FILLBACK", pos, format!("回填目标类型推断失败: {e}")))?;
        let ret_lvl = l
            .sem
            .sort_of(&mut sc.ctx, &ret_ty_tm)
            .map_err(|e| GeneralError::new("E-GEN-FILLBACK", pos, format!("回填目标宇宙阶推断失败: {e}")))?;
        let ret_ty_ast = l.tm_to_ast(&ret_ty_tm, &sc.names, &univs, pos)?;
        let ret_lvl_ast = level_to_ast(&ret_lvl, &univs)
            .map_err(|e| GeneralError::new("E-GEN-FILLBACK", pos, e.msg))?;

        let eq_ty = Term::App {
            head: Box::new(Term::Inst { name: String::from("同"), levels: vec![ret_lvl_ast.clone()] }),
            args: vec![ret_ty_ast.clone(), lhs_ast.clone(), rhs_ast],
        };
        let pf_ast = match proof {
            Some(p) => l.lower_term(&univs, None, &mut sc, &p, pos)?.0,
            None => Term::App {
                head: Box::new(Term::Inst { name: String::from("同反"), levels: vec![ret_lvl_ast] }),
                args: vec![ret_ty_ast, lhs_ast],
            },
        };

        l.finished(pos)?;
        let decl = DeclAst {
            reach: Reach::Out,
            role: Role::Lv,
            body: BodyKind::Hidden,
            name: DualName::new(thm_zh.clone(), thm_en),
            rec_name: None,
            univs,
            walls: vec![WallTag::Li],
            params: ast_params,
            ty: eq_ty,
            ctors: Vec::new(),
            value: Some(pf_ast),
        };
        let report = FillBackReport {
            theorem_name: thm_zh,
            orig_name,
            gen_name,
            concrete_args: concrete_reprs,
            verified: true,
        };
        Ok((decl, report))
    }

    // ------------------------------------------------------------ chapter sealing + dual-edition check

    fn seal_chapter(&mut self, draft: ChapterDraft) -> R<()> {
        let unit = UnitAst {
            id: draft.id.clone(),
            zh_label: draft.zh_label.clone(),
            en_label: draft.en_label.clone(),
            stratum: draft.stratum,
            decls: draft.decls,
        };

        let mut fuel = Fuel::new(STEP_BUDGET);
        let receipt = admit_unit(&mut self.store, &mut self.table, &unit, &mut fuel)
            .map_err(|e| GeneralError::new("E-GEN-KERNEL", 0, format!("内核拒收单元「{}」: {e}", unit.id)))?;

        let zi = self
            .store
            .get(receipt.face)
            .ok_or_else(|| GeneralError::new("E-GEN-KERNEL", 0, "已入库单元无法读回"))?;
        let canonical_zh_wenz = zi_to_wenz(&self.table, zi, Skin::Zh)
            .map_err(|e| GeneralError::new("E-GEN-PRINT", 0, format!("无法印出中文 .wenz: {e}")))?;
        let canonical_en_wenz = zi_to_wenz(&self.table, zi, Skin::En)
            .map_err(|e| GeneralError::new("E-GEN-PRINT", 0, format!("无法印出英文 .wenz: {e}")))?;

        let face = zi.face_hash();
        let root = zi.root();

        let chapter = VerifiedChapter {
            id: draft.id,
            zh_label: draft.zh_label,
            en_label: draft.en_label,
            face,
            root,
            face_hex: hex_32(&face.0),
            root_hex: hex_32(&root.0),
            wall_bits: zi.wall().bits(),
            stratum: zi.stratum(),
            canonical_zh_wenz,
            canonical_en_wenz,
            dual_edition_verified: false,
            readings: draft.readings,
            fill_backs: draft.fill_backs,
            verbatim_chapter_source: draft.source_chunks.join("\n"),
            notations_after: self.notations.snapshot(),
            precedence_after: self.prec.snapshot(),
            implicits_after: self.implicits.clone(),
            imported_chapters: self.imported_chapters.clone(),
            stated: Vec::new(),
            carried: Vec::new(),
        };
        let implicits = self.implicits.clone();
        let (stated, carried) = self.put_down(draft.carried, &implicits);
        self.chapters.push(VerifiedChapter { stated, carried, ..chapter });

        // Independent dual-edition reload verification from an EMPTY store!
        if let Err(e) = self.verify_dual_edition_all() {
            self.chapters.pop();
            return Err(e);
        }
        if let Some(last) = self.chapters.last_mut() {
            last.dual_edition_verified = true;
        }
        Ok(())
    }

    fn verify_dual_edition_all(&self) -> R<()> {
        let zh_all: String = self
            .chapters
            .iter()
            .map(|c| c.canonical_zh_wenz.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        let en_all: String = self
            .chapters
            .iter()
            .map(|c| c.canonical_en_wenz.as_str())
            .collect::<Vec<_>>()
            .join("\n");

        let zh_ids = self.reload_wenz_ids(&zh_all, Skin::Zh)?;
        let en_ids = self.reload_wenz_ids(&en_all, Skin::En)?;

        if zh_ids.len() != self.chapters.len() || en_ids.len() != self.chapters.len() {
            return Err(GeneralError::new("E-GEN-DUAL", 0, "双语独立回读篇数不一致"));
        }
        for ((ch, (zid, zf, zr)), (eid, ef, er)) in self.chapters.iter().zip(&zh_ids).zip(&en_ids) {
            if zid != &ch.id || eid != &ch.id || *zf != ch.face || *ef != ch.face || *zr != ch.root || *er != ch.root {
                return Err(GeneralError::new(
                    "E-GEN-DUAL",
                    0,
                    format!("单元「{}」中英双版独立回读 FaceId/RootId 不一致", ch.id),
                ));
            }
        }
        Ok(())
    }

    fn reload_wenz_ids(&self, src: &str, skin: Skin) -> R<Vec<(String, FaceId, RootId)>> {
        let mut store = Store::new(WenLiLaw);
        let mut table = SkinSideTable::new();
        let mut fuel = Fuel::new(STEP_BUDGET);
        if self.with_bootstrap {
            admit_source(&mut store, &mut table, BOOTSTRAP_WENZ, Skin::Zh, &mut fuel)
                .map_err(|e| GeneralError::new("E-GEN-DUAL", 0, format!("独立回读基础库失败: {e}")))?;
        }
        if let Some(lib) = &self.library {
            lib.replay(&self.library_units, &mut store, &mut table, &mut library_fuel())?;
        }
        let units = parse_wenz(src, skin)
            .map_err(|e| GeneralError::new("E-GEN-DUAL", 0, format!("独立回读解析失败: {e}")))?;
        let mut out = Vec::with_capacity(units.len());
        for u in units {
            let receipt = admit_unit(&mut store, &mut table, &u, &mut fuel)
                .map_err(|e| GeneralError::new("E-GEN-DUAL", 0, format!("独立回读核验失败: {e}")))?;
            let zi = store
                .get(receipt.face)
                .ok_or_else(|| GeneralError::new("E-GEN-DUAL", 0, "独立回读缺失单元"))?;
            out.push((u.id, zi.face_hash(), zi.root()));
        }
        Ok(out)
    }
}

/// Mark telescope variables that survive reduction of this proof. Visit arguments
/// and nested bodies too: reducing only the outermost redex misses dead lets inside
/// an application. Lambda annotations alone are not uses of a premise.
fn mark_rule_uses(
    sem: &mut Sem<'_>,
    ctx: &mut Vec<Entry>,
    term: &T,
    used: &mut [bool],
    depth: u32,
) -> Result<(), String> {
    let depth = deeper(depth)?;
    let reduced = sem.whnf(ctx, term)?;
    match &*reduced {
        Tm::Var(i) => {
            let idx = ctx.len().checked_sub(*i as usize + 1)
                .ok_or_else(|| String::from("unbound variable in rule proof"))?;
            if let Some(slot) = used.get_mut(idx) {
                *slot = true;
            }
        }
        Tm::App(f, arg) => {
            mark_rule_uses(sem, ctx, f, used, depth)?;
            mark_rule_uses(sem, ctx, arg, used, depth)?;
        }
        Tm::Lam(ty, body) | Tm::Pi(ty, body) | Tm::Fix(ty, body) => {
            if matches!(&*reduced, Tm::Pi(..)) {
                mark_rule_uses(sem, ctx, ty, used, depth)?;
            }
            ctx.push(Entry { ty: ty.clone(), val: None });
            let result = mark_rule_uses(sem, ctx, body, used, depth);
            ctx.pop();
            result?;
        }
        Tm::Let(..) => return Err(String::from("unreduced let in rule proof")),
        Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {}
    }
    Ok(())
}

/// G6 checks this proof modulo β/ζ, transparent δ and computable ι. An
/// occurrence under an opaque constant is still a citation. This check cannot
/// establish that every proof of the conclusion needs the premise.
fn check_hypotheses_used(
    sem: &mut Sem<'_>,
    sig: &T,
    body: &T,
    theorem: &str,
    pos: usize,
) -> R<usize> {
    let mut ctx: Vec<Entry> = Vec::new();
    let mut cur_sig = sig.clone();
    let mut cur_body = body.clone();
    let mut hypotheses = Vec::new();
    let audit_error = |e| GeneralError::new("E-GEN-RULE", pos, e);
    let mut fuel = Fuel::new(1 << 20);
    // A transparent type alias can hide a premise in the remaining telescope.
    while let Tm::Pi(dom, next_sig) = &*sem.whnf(&ctx, &cur_sig).map_err(audit_error)? {
        let level = sem.sort_of(&mut ctx, dom).map_err(audit_error)?;
        if level_is_always_zero(&level, &mut fuel).map_err(|e| audit_error(format!("{e:?}")))? {
            hypotheses.push(ctx.len());
        }
        // A function-valued proof may not have a syntactic lambda prefix.
        let proof = sem.whnf(&ctx, &cur_body).map_err(audit_error)?;
        cur_body = match &*proof {
            Tm::Lam(_, body) => body.clone(),
            _ => app(shift(&proof, 1, 0, 0, sem.steps()).map_err(audit_error)?, mk(Tm::Var(0))),
        };
        ctx.push(Entry { ty: dom.clone(), val: None });
        cur_sig = next_sig.clone();
    }
    if hypotheses.is_empty() {
        return Ok(0);
    }
    let mut used = vec![false; ctx.len()];
    mark_rule_uses(sem, &mut ctx, &cur_body, &mut used, 0).map_err(audit_error)?;
    for &idx in &hypotheses {
        if !used[idx] {
            return Err(GeneralError::new(
                "E-GEN-RULE-UNUSED-HYP",
                pos,
                format!("推法所依律「{theorem}」的证明体化简后未引用第 {} 个参数（G6）", idx + 1),
            ));
        }
    }
    Ok(hypotheses.len())
}

// ------------------------------------------------------------ GenTerm -> Term Lowerer

#[derive(Clone, Default)]
struct LowerScope {
    /// Each variable as it is written into the unit (see [`written`]).
    names: Vec<String>,
    ctx: Vec<Entry>,
    utys: Vec<UTm>,
    /// Where the variables stand that belong to a form, while what was said in one
    /// of its blanks is read.
    unseen: BTreeSet<usize>,
}

impl LowerScope {
    /// Bind a variable under the very name it is written with.
    fn enter(&mut self, var: &str, ty: T, val: Option<T>) {
        self.names.push(String::from(var));
        self.utys.push(UTm::from_tm(&ty));
        self.ctx.push(Entry { ty, val });
    }

    /// Bind what the reader calls `name`; returns how it is written.
    fn push(&mut self, name: &str, ty: T) -> String {
        let var = self.var(name);
        self.enter(&var, ty, None);
        var
    }

    /// The reader's `name`, bound here, as it is written; `""` stays nameless.
    fn var(&self, name: &str) -> String {
        if name.is_empty() { String::new() } else { written(name, self.names.len()) }
    }

    fn push_u(&mut self, name: &str, ty_u: UTm) {
        let fallback_ty = ty_u.to_tm().unwrap_or_else(|_| mk(Tm::Sort(Level::Zero)));
        self.names.push(self.var(name));
        self.utys.push(ty_u);
        self.ctx.push(Entry { ty: fallback_ty, val: None });
    }

    fn push_let(&mut self, name: &str, ty: T, val: T) -> String {
        let var = self.var(name);
        self.enter(&var, ty, Some(val));
        var
    }

    fn push_let_u(&mut self, name: &str, ty_u: UTm, val_u: UTm) {
        let fallback_ty = ty_u.to_tm().unwrap_or_else(|_| mk(Tm::Sort(Level::Zero)));
        let fallback_val = val_u.to_tm().ok();
        self.names.push(self.var(name));
        self.utys.push(ty_u);
        self.ctx.push(Entry { ty: fallback_ty, val: fallback_val });
    }

    fn pop(&mut self, n: usize) {
        let k = self.names.len().saturating_sub(n);
        self.names.truncate(k);
        self.utys.truncate(k);
        self.ctx.truncate(k);
    }

    /// The innermost variable the reader calls `name`.
    fn lookup(&self, name: &str) -> Option<u32> {
        let is = |v: &String| v == name || v.split_once('@').is_some_and(|(said, _)| said == name);
        self.names.iter().rev().position(is).map(|i| i as u32)
    }

    /// Where the variables stand that whoever is speaking can see, innermost first.
    /// (The compiler's own have no name before the `@`, and nobody sees them.)
    fn visible(&self) -> impl Iterator<Item = usize> + '_ {
        let named = |at: &usize| !self.names[*at].split('@').next().unwrap_or("").is_empty();
        (0..self.names.len()).rev().filter(named).filter(|at| !self.unseen.contains(at))
    }

    /// The same variables, counted from the innermost.
    fn in_sight(&self) -> Vec<u32> {
        self.visible().map(|at| (self.names.len() - 1 - at) as u32).collect()
    }

    /// Hide the nearest `binders` variables in sight; returns what was hidden before.
    fn step_out(&mut self, binders: usize) -> BTreeSet<usize> {
        let before = self.unseen.clone();
        let own: Vec<usize> = self.visible().take(binders).collect();
        self.unseen.extend(own);
        before
    }

    /// The binders of one arm, as they are written.
    fn vars(&self, binders: &[String]) -> Vec<String> {
        binders.iter().zip(self.names.len()..).map(|(b, k)| written(b, k)).collect()
    }

    /// How variable `i` is written.
    fn at(&self, i: u32) -> Term {
        Term::Ident(self.names[self.names.len() - 1 - i as usize].clone())
    }

    /// The word `t` says, and the binder it stands for, if it stands for one.
    fn word<'t>(&self, t: &'t GenTerm) -> Option<(&'t str, Option<u32>)> {
        match t {
            GenTerm::Ident(name) => Some((name, self.lookup(name))),
            GenTerm::Word(name) => Some((name, None)),
            _ => None,
        }
    }
}

struct Lowerer<'v> {
    /// The questions met so far (`carry::ASK`).
    asked: Vec<Asked>,
    sem: Sem<'v>,
    table: &'v SkinSideTable,
    rules: &'v BTreeMap<String, DerivedRule>,
    implicits: BTreeMap<String, Vec<bool>>,
    local_names: BTreeMap<String, LocalTarget>,
    local_items: Vec<ItemNames>,
    local_inductives: u32,
}

/// `置 问#n : T 为 x; …`: is `x` of the type `T`? `carry.rs` asks, and nothing of it stays.
struct Asked {
    number: usize,
    names: Vec<String>,
    around: Vec<UTm>,
    /// Those of `names` that a 置 gave a value.
    short_for: BTreeSet<String>,
    is: UTm,
    like: UTm,
}

/// The two types to compare, under the variables `around`.
struct Answer {
    number: usize,
    around: Vec<Binder>,
    is: Term,
    like: Term,
    /// One of the two speaks of a variable whose value is not in `around`.
    unclear: bool,
}

fn wrap_pi(doms: &[T], body: T) -> T {
    doms.iter().rev().fold(body, |acc, d| mk(Tm::Pi(d.clone(), acc)))
}

fn wrap_lam(doms: &[T], body: T) -> T {
    doms.iter().rev().fold(body, |acc, d| mk(Tm::Lam(d.clone(), acc)))
}

fn wrap_pi_u(doms: &[UTm], body: UTm) -> UTm {
    doms.iter().rev().fold(body, |acc, d| UTm::Pi(Box::new(d.clone()), Box::new(acc)))
}

fn wrap_lam_u(doms: &[UTm], body: UTm) -> UTm {
    doms.iter().rev().fold(body, |acc, d| UTm::Lam(Box::new(d.clone()), Box::new(acc)))
}

impl<'v> Lowerer<'v> {
    fn new(
        view: StoreView<'v, Xing>,
        table: &'v SkinSideTable,
        rules: &'v BTreeMap<String, DerivedRule>,
        implicits: &BTreeMap<String, Vec<bool>>,
    ) -> Self {
        Self {
            asked: Vec::new(),
            sem: Sem::new(view),
            table,
            rules,
            implicits: implicits.clone(),
            local_names: BTreeMap::new(),
            local_items: Vec::new(),
            local_inductives: 0,
        }
    }

    fn load_local_decl(&mut self, decl: &DeclAst) -> R<()> {
        let idx = self.local_items.len() as u16;
        let g = GRef::Local(idx);
        let mut sc = LowerScope::default();
        let mut ptys = Vec::with_capacity(decl.params.len());
        for b in &decl.params {
            let x = self.ast_to_tm(&decl.univs, None, &mut sc, &b.ty)?;
            sc.enter(&b.name, x.clone(), None);
            ptys.push(x);
        }
        let mut names = ItemNames {
            name: decl.name.clone(),
            rec: decl.rec_name.clone(),
            ctors: Vec::new(),
            univs: decl.univs.clone(),
            params: decl.params.iter().map(|b| said(&b.name)).collect(),
        };
        if let Some(rec) = &decl.rec_name {
            let rest = self.ast_to_tm(&decl.univs, None, &mut sc, &decl.ty)?;
            let arity = wrap_pi(&ptys, rest);
            self.sem.locals.push(Rc::new(ItemSem {
                univ: decl.univs.len(),
                sig: arity.clone(),
                body: SemBody::Opaque,
            }));
            let mut ctor_tys = Vec::with_capacity(decl.ctors.len());
            for c in &decl.ctors {
                let mut sc2 = sc.clone();
                let mut ftys = Vec::with_capacity(c.fields.len());
                for f in &c.fields {
                    let x = self.ast_to_tm(&decl.univs, Some(&decl.name), &mut sc2, &f.ty)?;
                    sc2.enter(&f.name, x.clone(), None);
                    ftys.push(x);
                }
                let ret = self.ast_to_tm(&decl.univs, Some(&decl.name), &mut sc2, &c.ret)?;
                ctor_tys.push(wrap_pi(&ptys, wrap_pi(&ftys, ret)));
                names.ctors.push(CtorNames {
                    name: c.name.clone(),
                    fields: c.fields.iter().map(|f| said(&f.name)).collect(),
                });
            }
            let tag = (self.table.inductive_count() + self.local_inductives) as u16;
            self.local_inductives += 1;
            let node = IndNode { tag, num_params: ptys.len() as u16, arity: arity.clone(), ctor_tys };
            if decl.body == BodyKind::Shown {
                if let Ok(is) = self.sem.ind_sem(g, decl.univs.len(), &node) {
                    self.sem.locals[idx as usize] = Rc::new(ItemSem {
                        univ: decl.univs.len(),
                        sig: arity,
                        body: SemBody::Ind(Rc::new(is)),
                    });
                }
            }
            self.register_dual(&decl.name, LocalTarget::Item(g));
            self.register_dual(rec, LocalTarget::Rec(g));
            for (c, cn) in decl.ctors.iter().enumerate() {
                self.register_dual(&cn.name, LocalTarget::Ctor(g, c as u16));
            }
        } else {
            let ty = self.ast_to_tm(&decl.univs, None, &mut sc, &decl.ty)?;
            let sig_t = wrap_pi(&ptys, ty);
            let sem_body = match (&decl.value, decl.body) {
                (Some(v), BodyKind::Shown) => match self.ast_to_tm(&decl.univs, None, &mut sc, v) {
                    Ok(vtm) => SemBody::Def(wrap_lam(&ptys, vtm)),
                    Err(_) => SemBody::Opaque,
                },
                _ => SemBody::Opaque,
            };
            self.sem.locals.push(Rc::new(ItemSem {
                univ: decl.univs.len(),
                sig: sig_t,
                body: sem_body,
            }));
            self.register_dual(&decl.name, LocalTarget::Item(g));
        }
        self.local_items.push(names);
        Ok(())
    }

    fn register_dual(&mut self, n: &DualName, t: LocalTarget) {
        self.local_names.insert(n.zh.clone(), t);
        if n.en != n.zh {
            self.local_names.insert(n.en.clone(), t);
        }
    }

    fn resolve(&self, name: &str) -> Option<LocalTarget> {
        if let Some(&t) = self.local_names.get(name) {
            return Some(t);
        }
        match self.table.lookup(name)? {
            NameRef::Item { face, item } => Some(LocalTarget::Item(GRef::Ext(face, item.0))),
            NameRef::Ctor { face, item, ctor } => Some(LocalTarget::Ctor(GRef::Ext(face, item.0), ctor)),
            NameRef::Rec { face, item } => Some(LocalTarget::Rec(GRef::Ext(face, item.0))),
        }
    }

    fn resolve_item_sig(&mut self, name: &str, pos: usize) -> R<T> {
        match self.resolve(name) {
            Some(LocalTarget::Item(g)) => Ok(self
                .sem
                .item(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?
                .sig
                .clone()),
            _ => Err(GeneralError::new("E-GEN-ELAB", pos, format!("未找到声明「{}」", name))),
        }
    }

    fn resolve_item_univ_count(&mut self, name: &str, pos: usize) -> R<usize> {
        match self.resolve(name) {
            Some(LocalTarget::Item(g)) => Ok(self
                .sem
                .item(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?
                .univ),
            _ => Err(GeneralError::new("E-GEN-ELAB", pos, format!("未找到声明「{}」", name))),
        }
    }

    fn resolve_fillback_univs(&mut self, orig_name: &str, gen_name: &str, pos: usize) -> R<(usize, usize)> {
        let ou = self.resolve_item_univ_count(orig_name, pos)?;
        let gu = self.resolve_item_univ_count(gen_name, pos)?;
        if gu != 0 && gu != ou {
            return Err(GeneralError::new(
                "E-GEN-FILLBACK",
                pos,
                format!(
                    "回填核对宇宙阶参数个数不匹配：「{}」需 {} 个，「{}」需 {} 个",
                    orig_name, ou, gen_name, gu
                ),
            ));
        }
        Ok((ou, gu))
    }

    fn eval_level_ast(&self, univs: &[String], l: &LevelAst, pos: usize) -> R<Level> {
        Ok(match l {
            LevelAst::Zero => Level::Zero,
            LevelAst::Lit(n) => level_literal(*n).map_err(|m| GeneralError::new("E-GEN-LEVEL", pos, m))?,
            LevelAst::Succ(a) => Level::succ(self.eval_level_ast(univs, a, pos)?),
            LevelAst::Max(a, b) => Level::max(
                self.eval_level_ast(univs, a, pos)?,
                self.eval_level_ast(univs, b, pos)?,
            ),
            LevelAst::IMax(a, b) => Level::imax(
                self.eval_level_ast(univs, a, pos)?,
                self.eval_level_ast(univs, b, pos)?,
            ),
            LevelAst::Param(p) => match univs.iter().position(|u| u == p) {
                Some(i) => Level::Param(i as u16),
                None => return Err(GeneralError::new("E-GEN-LEVEL", pos, format!("未知宇宙阶参数「{}」", p))),
            },
        })
    }

    fn lower_level(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        l: &GenLevel,
        pos: usize,
    ) -> R<(LevelAst, Level)> {
        match l {
            GenLevel::Concrete(ast) => {
                let lv = self.eval_level_ast(univs, ast, pos)?;
                Ok((ast.clone(), lv))
            }
            GenLevel::Succ(a) => {
                let (aa, al) = self.lower_level(univs, self_ind, sc, a, pos)?;
                Ok((LevelAst::Succ(Box::new(aa)), Level::succ(al)))
            }
            GenLevel::Max(a, b) => {
                let (aa, al) = self.lower_level(univs, self_ind, sc, a, pos)?;
                let (ba, bl) = self.lower_level(univs, self_ind, sc, b, pos)?;
                Ok((LevelAst::Max(Box::new(aa), Box::new(ba)), Level::max(al, bl)))
            }
            GenLevel::IMax(a, b) => {
                let (aa, al) = self.lower_level(univs, self_ind, sc, a, pos)?;
                let (ba, bl) = self.lower_level(univs, self_ind, sc, b, pos)?;
                Ok((LevelAst::IMax(Box::new(aa), Box::new(ba)), Level::imax(al, bl)))
            }
            GenLevel::InferOf(e) => {
                let (_, tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let ty = self
                    .sem
                    .infer(&mut sc.ctx, &tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省阶推断类型失败: {m}")))?;
                let lv = self
                    .sem
                    .sort_of(&mut sc.ctx, &ty)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省阶推断宇宙阶失败: {m}")))?;
                let ast = level_to_ast(&lv, univs)
                    .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?;
                Ok((ast, lv))
            }
            GenLevel::InferSortOf(e) => {
                let (_, tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let lv = self
                    .sem
                    .sort_of(&mut sc.ctx, &tm)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省型阶推断宇宙阶失败: {m}")))?;
                let ast = level_to_ast(&lv, univs)
                    .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?;
                Ok((ast, lv))
            }
        }
    }

    fn build_target(&mut self, name: &str, t: LocalTarget, levels: Option<Vec<Level>>, pos: usize) -> R<T> {
        let want = match t {
            LocalTarget::Item(g) => self.sem.item(g).map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?.univ,
            LocalTarget::Ctor(g, _) => self.sem.ind(g).map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?.univ,
            LocalTarget::Rec(g) => self
                .sem
                .ind(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?
                .rec_levels(),
        };
        let ls: Rc<[Level]> = match levels {
            None if want == 0 => Rc::from(Vec::new()),
            None => {
                return Err(GeneralError::new(
                    "E-GEN-ELAB",
                    pos,
                    format!("「{}」需要 {} 个宇宙阶参数，请用 `(@ {} ...)` 显式给出", name, want, name),
                ));
            }
            Some(v) if v.len() == want => v.into(),
            Some(v) => {
                return Err(GeneralError::new(
                    "E-GEN-ELAB",
                    pos,
                    format!("「{}」需要 {} 个宇宙阶参数，实给 {} 个", name, want, v.len()),
                ));
            }
        };
        Ok(mk(match t {
            LocalTarget::Item(g) => Tm::Const(g, ls),
            LocalTarget::Ctor(g, c) => Tm::Ctor(g, c, ls),
            LocalTarget::Rec(g) => Tm::Rec(g, ls),
        }))
    }

    fn lower_word(&mut self, self_ind: Option<&DualName>, name: &str, pos: usize) -> R<T> {
        if self_ind.is_some_and(|s| s.is(name)) {
            return Ok(mk(Tm::SelfInd));
        }
        let Some(tg) = self.resolve(name) else {
            return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{}」", name)));
        };
        self.build_target(name, tg, None, pos)
    }

    fn lower_term(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        t: &GenTerm,
        pos: usize,
    ) -> R<(Term, T)> {
        match t {
            GenTerm::Prop => Ok((Term::Prop, mk(Tm::Sort(Level::Zero)))),
            GenTerm::Type(l) => {
                let (la, lv) = self.lower_level(univs, self_ind, sc, l, pos)?;
                Ok((Term::Type(la), mk(Tm::Sort(Level::succ(lv)))))
            }
            GenTerm::Sort(l) => {
                let (la, lv) = self.lower_level(univs, self_ind, sc, l, pos)?;
                Ok((Term::Sort(la), mk(Tm::Sort(lv))))
            }
            GenTerm::Ident(name) | GenTerm::Word(name) => match sc.word(t) {
                Some((_, Some(i))) => Ok((sc.at(i), mk(Tm::Var(i)))),
                _ => Ok((Term::Ident(name.clone()), self.lower_word(self_ind, name, pos)?)),
            },
            GenTerm::Slot(s) => Err(GeneralError::new(
                "E-GEN-SYNTAX",
                pos,
                format!("未展开的占位符〔{}〕", s),
            )),
            GenTerm::Phrase { body: e, .. } | GenTerm::Bracketed(e) | GenTerm::Blank { said: e, .. } => self.lower_term(univs, self_ind, sc, e, pos),
            GenTerm::Change { what, .. } => Err(not_stated(what, pos)),
            GenTerm::Inst { name, levels } => {
                let mut ast_ls = Vec::with_capacity(levels.len());
                let mut lvs = Vec::with_capacity(levels.len());
                for l in levels {
                    let (la, lv) = self.lower_level(univs, self_ind, sc, l, pos)?;
                    ast_ls.push(la);
                    lvs.push(lv);
                }
                if self_ind.is_some_and(|s| s.is(name)) {
                    return Ok((Term::Inst { name: name.clone(), levels: ast_ls }, mk(Tm::SelfInd)));
                }
                let Some(tg) = self.resolve(name) else {
                    return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{}」", name)));
                };
                let tm = self.build_target(name, tg, Some(lvs), pos)?;
                Ok((Term::Inst { name: name.clone(), levels: ast_ls }, tm))
            }
            GenTerm::Arrow { doms, cod } => {
                let mut ast_doms = Vec::with_capacity(doms.len());
                let mut tm_doms = Vec::with_capacity(doms.len());
                for dm in doms {
                    let (da, dt) = self.lower_term(univs, self_ind, sc, dm, pos)?;
                    sc.push("", dt.clone());
                    ast_doms.push(da);
                    tm_doms.push(dt);
                }
                let res = self.lower_term(univs, self_ind, sc, cod, pos);
                sc.pop(tm_doms.len());
                let (ca, ct) = res?;
                Ok((Term::Arrow { doms: ast_doms, cod: Box::new(ca) }, wrap_pi(&tm_doms, ct)))
            }
            GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
                let is_pi = matches!(t, GenTerm::Forall { .. });
                let mut ast_bs = Vec::with_capacity(binders.len());
                let mut tm_ds = Vec::with_capacity(binders.len());
                for b in binders {
                    let (ta, tt) = self.lower_term(univs, self_ind, sc, &b.ty, pos)?;
                    let name = sc.push(&b.name, tt.clone());
                    ast_bs.push(Binder { name, ty: ta });
                    tm_ds.push(tt);
                }
                let res = self.lower_term(univs, self_ind, sc, body, pos);
                sc.pop(tm_ds.len());
                let (ba, bt) = res?;
                if is_pi {
                    Ok((Term::Forall { binders: ast_bs, body: Box::new(ba) }, wrap_pi(&tm_ds, bt)))
                } else {
                    Ok((Term::Fun { binders: ast_bs, body: Box::new(ba) }, wrap_lam(&tm_ds, bt)))
                }
            }
            GenTerm::App { head, args } => {
                if let Some((name, None)) = sc.word(head) {
                    if let Some(res) = self.try_lower_eq_sugar(univs, self_ind, sc, name, args, pos)? {
                        return Ok(res);
                    }
                }
                let (ha, mut ht) = self.lower_term(univs, self_ind, sc, head, pos)?;
                let mut ast_args = Vec::with_capacity(args.len());
                for a in args {
                    let (aa, at) = self.lower_term(univs, self_ind, sc, a, pos)?;
                    ht = app(ht, at);
                    ast_args.push(aa);
                }
                Ok((Term::App { head: Box::new(ha), args: ast_args }, ht))
            }
            GenTerm::Let { name, ty, val, body } => {
                let (ta, tt) = self.lower_term(univs, self_ind, sc, ty, pos)?;
                let (va, vt) = self.lower_term(univs, self_ind, sc, val, pos)?;
                let name = sc.push_let(name, tt.clone(), vt.clone());
                let res = self.lower_term(univs, self_ind, sc, body, pos);
                sc.pop(1);
                let (ba, bt) = res?;
                Ok((
                    Term::Let {
                        name,
                        ty: Box::new(ta),
                        val: Box::new(va),
                        body: Box::new(ba),
                    },
                    mk(Tm::Let(tt, vt, bt)),
                ))
            }
            GenTerm::Fix { name, ty, body } => {
                let (ta, tt) = self.lower_term(univs, self_ind, sc, ty, pos)?;
                let name = sc.push(name, tt.clone());
                let res = self.lower_term(univs, self_ind, sc, body, pos);
                sc.pop(1);
                let (ba, bt) = res?;
                Ok((
                    Term::Fix { name, ty: Box::new(ta), body: Box::new(ba) },
                    mk(Tm::Fix(tt, bt)),
                ))
            }
            GenTerm::Match { scrutinee, motive, arms } => {
                let (sa, s_tm) = self.lower_term(univs, self_ind, sc, scrutinee, pos)?;
                let (ma, m_tm) = self.lower_term(univs, self_ind, sc, motive, pos)?;
                let (ast_arms, rec_tm) =
                    self.lower_match_gen(univs, self_ind, sc, &s_tm, &m_tm, arms, pos)?;
                Ok((
                    Term::Match { scrutinee: Box::new(sa), motive: Box::new(ma), arms: ast_arms },
                    rec_tm,
                ))
            }
            GenTerm::InferType(e) => {
                let (_, tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let ty = self
                    .sem
                    .infer(&mut sc.ctx, &tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, format!("省型推断失败: {m}")))?;
                let ast = self.tm_to_ast(&ty, &sc.names, univs, pos)?;
                Ok((ast, ty))
            }
            GenTerm::InferCtx(ty_expr) => {
                let (_, want_ty) = self.lower_term(univs, self_ind, sc, ty_expr, pos)?;
                let mut matches = Vec::new();
                for i in sc.in_sight() {
                    let at = sc.names.len() - 1 - i as usize;
                    let lifted = shift(&sc.ctx[at].ty, i + 1, 0, 0, self.sem.steps())
                        .map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
                    if def_eq_ground(&mut self.sem, &sc.ctx, &lifted, &want_ty)
                        .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?
                    {
                        matches.push((said(&sc.names[at]), i));
                    }
                }
                match matches.len() {
                    1 => Ok((sc.at(matches[0].1), mk(Tm::Var(matches[0].1)))),
                    0 => Err(GeneralError::new("E-GEN-OMIT", pos, "省境：上下文中无此类型的绑定变量")),
                    _ => Err(GeneralError::new(
                        "E-GEN-AMBIGUOUS",
                        pos,
                        format!(
                            "规则 A1 拒收省境歧义：上下文中有多个匹配该类型的变量（{} 与 {}）",
                            matches[0].0, matches[1].0
                        ),
                    )),
                }
            }
            GenTerm::InBlank { binders, said } => {
                let before = sc.step_out(*binders);
                let r = self.lower_term(univs, self_ind, sc, said, pos);
                sc.unseen = before;
                r
            }
            GenTerm::EqChain { start, steps } => {
                // Lower `起 e0 = e1 由 pf1 = e2 由 pf2 ... 止` to nested `(@ 同传 u) T e0 e_{k-1} e_k acc pf_k`.
                let (e0_ast, e0_tm) = self.lower_term(univs, self_ind, sc, start, pos)?;
                let ty_tm = self
                    .sem
                    .infer(&mut sc.ctx, &e0_tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-EQCHAIN", pos, format!("步证起点类型推断失败: {m}")))?;
                let sort_lvl = self
                    .sem
                    .sort_of(&mut sc.ctx, &ty_tm)
                    .map_err(|m| GeneralError::new("E-GEN-EQCHAIN", pos, format!("步证宇宙阶推断失败: {m}")))?;
                let ty_ast = self.tm_to_ast(&ty_tm, &sc.names, univs, pos)?;
                let lvl_ast = level_to_ast(&sort_lvl, univs)
                    .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;

                let mut prev_ast = e0_ast.clone();
                let mut acc_ast: Option<Term> = None;
                let mut acc_tm: Option<T> = None;

                let eq_target = self.resolve("同").ok_or_else(|| {
                    GeneralError::new("E-GEN-EQCHAIN", pos, "步证需要「同」(Eq) 在作用域内")
                })?;

                for st in steps {
                    let (rhs_ast, rhs_tm) = self.lower_term(univs, self_ind, sc, &st.rhs, pos)?;
                    let (pf_ast, pf_tm) = match &st.justification {
                        EqJustification::Proof(pf) => self.lower_term(univs, self_ind, sc, pf, pos)?,
                        EqJustification::DefEq
                        | EqJustification::SymProof(_)
                        | EqJustification::Rewrite { .. } => {
                            let mut mctx = MetaCtx::new();
                            let out_u = self.lower_eq_chain_bidir(
                                &mut mctx, univs, self_ind, sc, start, steps, pos,
                            )?;
                            let out_tm = mctx
                                .zonk_tm_at(&out_u, sc.ctx.len())
                                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                            let out_ast = self.tm_to_ast(&out_tm, &sc.names, univs, pos)?;
                            return Ok((out_ast, out_tm));
                        }
                    };
                    match acc_ast {
                        None => {
                            // Explicitly annotate step 0 with `e0 = rhs_0` so a single-step
                            // `步证` NEVER silently ignores `start` or `rhs`!
                            let step0_eq_ty_ast = Term::App {
                                head: Box::new(Term::Inst {
                                    name: String::from("同"),
                                    levels: vec![lvl_ast.clone()],
                                }),
                                args: vec![ty_ast.clone(), e0_ast.clone(), rhs_ast.clone()],
                            };
                            let step0 = own_var(&sc.names);
                            let checked_pf_ast = Term::Let {
                                name: step0.clone(),
                                ty: Box::new(step0_eq_ty_ast),
                                val: Box::new(pf_ast),
                                body: Box::new(Term::Ident(step0)),
                            };
                            let eq_head_tm = self.build_target(
                                "同",
                                eq_target,
                                Some(vec![sort_lvl.clone()]),
                                pos,
                            )?;
                            let step0_eq_ty_tm = apps(eq_head_tm, &[ty_tm.clone(), e0_tm.clone(), rhs_tm]);
                            let checked_pf_tm = mk(Tm::Let(step0_eq_ty_tm, pf_tm, mk(Tm::Var(0))));
                            acc_ast = Some(checked_pf_ast);
                            acc_tm = Some(checked_pf_tm);
                        }
                        Some(prev_pf_ast) => {
                            let trans_head = Term::Inst {
                                name: String::from("同传"),
                                levels: vec![lvl_ast.clone()],
                            };
                            let combined = Term::App {
                                head: Box::new(trans_head),
                                args: vec![
                                    ty_ast.clone(),
                                    e0_ast.clone(),
                                    prev_ast.clone(),
                                    rhs_ast.clone(),
                                    prev_pf_ast,
                                    pf_ast,
                                ],
                            };
                            let trans_tm = self.resolve("同传").ok_or_else(|| {
                                GeneralError::new("E-GEN-EQCHAIN", pos, "步证需要「同传」(eq_trans) 在作用域内")
                            })?;
                            let trans_head_tm = self.build_target("同传", trans_tm, Some(vec![sort_lvl.clone()]), pos)?;
                            let prev_e_tm = self.ast_to_tm(univs, self_ind, sc, &prev_ast)?;
                            let combined_tm = apps(
                                trans_head_tm,
                                &[
                                    ty_tm.clone(),
                                    e0_tm.clone(),
                                    prev_e_tm,
                                    rhs_tm,
                                    acc_tm.unwrap(),
                                    pf_tm,
                                ],
                            );
                            acc_ast = Some(combined);
                            acc_tm = Some(combined_tm);
                        }
                    }
                    prev_ast = rhs_ast;
                }
                Ok((acc_ast.unwrap(), acc_tm.unwrap()))
            }
            GenTerm::RuleCall { rule, args } => {
                let Some(def) = self.rules.get(rule) else {
                    return Err(GeneralError::new("E-GEN-RULE", pos, format!("未知推法「{}」", rule)));
                };
                if let Some(body) = &def.body {
                    if args.len() != def.params.len() {
                        return Err(GeneralError::new(
                            "E-GEN-RULE",
                            pos,
                            format!("推法「{}」需要 {} 个实参，实给 {} 个", rule, def.params.len(), args.len()),
                        ));
                    }
                    let mut env = BTreeMap::new();
                    for (p, a) in def.params.iter().zip(args) {
                        env.insert(p.clone(), a.clone());
                    }
                    let expanded = instantiate_template(body, &env);
                    self.lower_term(univs, self_ind, sc, &expanded, pos)
                } else {
                    // Direct application of the backing kernel theorem.
                    let head = GenTerm::Word(def.theorem.clone());
                    let call = if args.is_empty() {
                        head
                    } else {
                        GenTerm::App { head: Box::new(head), args: args.clone() }
                    };
                    self.lower_term(univs, self_ind, sc, &call, pos)
                }
            }
            GenTerm::Unpack { scrutinee, binders, body } => {
                self.lower_unpack(univs, self_ind, sc, scrutinee, binders, body, pos)
            }
            GenTerm::Hole | GenTerm::Omitted | GenTerm::Construct(_) | GenTerm::Refl | GenTerm::Rewrite { .. } => {
                let mut mctx = MetaCtx::new();
                let out_u = self.lower_term_bidir(&mut mctx, univs, self_ind, sc, t, None, pos)?;
                let out_tm = mctx
                    .zonk_tm_at(&out_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let out_ast = self.tm_to_ast(&out_tm, &sc.names, univs, pos)?;
                Ok((out_ast, out_tm))
            }
        }
    }

    // ------------------------------------------------------------ Bidirectional / meta-assisted elaboration

    /// Lowering tries some comparisons only to learn more and goes on when they fail. If the
    /// budget is spent, one of them may have failed for that reason alone, so nothing is accepted.
    fn finished(&self, pos: usize) -> R<()> {
        if self.sem.exhausted() {
            return Err(GeneralError::new("E-GEN-ELAB", pos, STEPS_SPENT));
        }
        Ok(())
    }

    /// Returns `true` when `t` (or any subterm) requires the `MetaCtx`-backed
    /// bidirectional elaborator. Keeping explicit legacy `.gwen` terms on
    /// `lower_term` guarantees 100% bit-identical output for all 19 existing files.
    fn term_uses_bidir(&mut self, sc: &LowerScope, t: &GenTerm) -> bool {
        match t {
            GenTerm::Hole
            | GenTerm::Omitted
            | GenTerm::Construct(_)
            | GenTerm::Refl
            | GenTerm::Rewrite { .. } => true,
            GenTerm::Ident(_) | GenTerm::Word(_) => {
                let Some((name, None)) = sc.word(t) else {
                    return false;
                };
                if let Some(tg) = self.resolve(name) {
                    return self.resolve_implicit_mask(name, tg).is_some();
                }
                false
            }
            GenTerm::Inst { name, levels } => {
                if levels.is_empty() {
                    if let Some(tg) = self.resolve(name) {
                        return self.target_univ_count(tg).unwrap_or(0) > 0;
                    }
                }
                false
            }
            GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
                binders.iter().any(|b| b.ty.is_omitted() || self.term_uses_bidir(sc, &b.ty))
                    || self.term_uses_bidir(sc, body)
            }
            GenTerm::Arrow { doms, cod } => {
                doms.iter().any(|d| self.term_uses_bidir(sc, d)) || self.term_uses_bidir(sc, cod)
            }
            GenTerm::App { head, args } => {
                if let Some((name, None)) = sc.word(head) {
                    if let Some(tg) = self.resolve(name) {
                        if self.resolve_implicit_mask(name, tg).is_some() {
                            return true;
                        }
                        // Only treat bare universe-polymorphic heads as bidir when
                        // NOT intercepted by the legacy `eq_sugar_target` fast path.
                        let is_eq_sugar = matches!(
                            (name, args.len()),
                            ("同反", 1) | ("同对", 1) | ("同传", 2) | ("同映", 2) | ("同延", 3)
                        ) && self
                            .eq_sugar_target(name, if name == "同映" { 2 } else { 1 })
                            .is_some();
                        if !is_eq_sugar && self.target_univ_count(tg).unwrap_or(0) > 0 {
                            return true;
                        }
                    }
                }
                self.term_uses_bidir(sc, head) || args.iter().any(|a| self.term_uses_bidir(sc, a))
            }
            GenTerm::Let { ty, val, body, .. } => {
                self.term_uses_bidir(sc, ty)
                    || self.term_uses_bidir(sc, val)
                    || self.term_uses_bidir(sc, body)
            }
            GenTerm::Fix { ty, body, .. } => {
                self.term_uses_bidir(sc, ty) || self.term_uses_bidir(sc, body)
            }
            GenTerm::Match { scrutinee, motive, arms } => {
                motive.is_omitted()
                    || self.term_uses_bidir(sc, scrutinee)
                    || self.term_uses_bidir(sc, motive)
                    || arms.iter().any(|a| self.term_uses_bidir(sc, &a.body))
            }
            GenTerm::EqChain { start, steps } => {
                self.term_uses_bidir(sc, start)
                    || steps.iter().any(|st| {
                        self.term_uses_bidir(sc, &st.rhs)
                            || match &st.justification {
                                EqJustification::DefEq | EqJustification::SymProof(_) | EqJustification::Rewrite { .. } => true,
                                EqJustification::Proof(pf) => self.term_uses_bidir(sc, pf),
                            }
                    })
            }
            GenTerm::RuleCall { rule, args } => {
                self.rules
                    .get(rule)
                    .and_then(|d| d.body.as_ref())
                    .is_some_and(|b| self.term_uses_bidir(sc, b))
                    || args.iter().any(|a| self.term_uses_bidir(sc, a))
            }
            GenTerm::Unpack { scrutinee, binders, body } => {
                binders.len() == 1
                    || self.term_uses_bidir(sc, scrutinee)
                    || self.term_uses_bidir(sc, body)
            }
            GenTerm::InferType(e) | GenTerm::InferCtx(e) | GenTerm::InBlank { said: e, .. }
            | GenTerm::Phrase { body: e, .. } | GenTerm::Bracketed(e) | GenTerm::Blank { said: e, .. } | GenTerm::Change { body: e, .. } => {
                self.term_uses_bidir(sc, e)
            }
            GenTerm::Prop | GenTerm::Type(_) | GenTerm::Sort(_) | GenTerm::Slot(_) => false,
        }
    }

    fn resolve_implicit_mask(&self, name: &str, tg: LocalTarget) -> Option<Vec<bool>> {
        if let Some(m) = self.implicits.get(name) {
            return Some(m.clone());
        }
        if let LocalTarget::Ctor(g, _) = tg {
            let parent_name = match g {
                GRef::Local(i) => self.local_items.get(i as usize).map(|n| n.name.zh.as_str()),
                GRef::Ext(f, i) => self.table.item_names(f, ItemIdx(i)).map(|n| n.name.zh.as_str()),
            }?;
            if let Some(m) = self.implicits.get(parent_name) {
                return Some(m.clone());
            }
        }
        None
    }

    fn target_univ_count(&mut self, tg: LocalTarget) -> R<usize> {
        match tg {
            LocalTarget::Item(g) => Ok(self
                .sem
                .item(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", 0, e))?
                .univ),
            LocalTarget::Ctor(g, _) => Ok(self
                .sem
                .ind(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", 0, e))?
                .univ),
            LocalTarget::Rec(g) => Ok(self
                .sem
                .ind(g)
                .map_err(|e| GeneralError::new("E-GEN-ELAB", 0, e))?
                .rec_levels()),
        }
    }

    fn target_sig_utm(&mut self, tg: LocalTarget, ls: &[ULevel], pos: usize) -> R<UTm> {
        let (raw_sig, self_ref) = match tg {
            LocalTarget::Item(g) => (
                self.sem
                    .item(g)
                    .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?
                    .sig
                    .clone(),
                None,
            ),
            LocalTarget::Ctor(g, ci) => {
                let ind = self
                    .sem
                    .ind(g)
                    .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?;
                let ct = ind
                    .ctor_tys
                    .get(ci as usize)
                    .ok_or_else(|| GeneralError::new("E-GEN-ELAB", pos, "构造子索引越界"))?
                    .clone();
                (ct, Some(g))
            }
            LocalTarget::Rec(_) => {
                return Err(GeneralError::new("E-GEN-ELAB", pos, "不可推断未应用归算子签名"));
            }
        };
        subst_univ_self_utm(&UTm::from_tm(&raw_sig), ls, self_ref, 0, self.sem.steps())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))
    }

    fn eq_combinators(&self, pos: usize) -> R<EqCombinators> {
        let req = |name: &str| -> R<GRef> {
            match self.resolve(name) {
                Some(LocalTarget::Item(g)) => Ok(g),
                _ => Err(GeneralError::new(
                    "E-GEN-EQSUGAR",
                    pos,
                    format!("需要基础等式项「{name}」在作用域内"),
                )),
            }
        };
        let eq = req("同")?;
        Ok(EqCombinators {
            eq,
            eq_symm: req("同对")?,
            eq_cong: req("同映")?,
            eq_subst: req("同延")?,
        })
    }

    fn whnf_utm(&mut self, mctx: &MetaCtx, sc: &LowerScope, t: &UTm, pos: usize) -> R<UTm> {
        let mut cur = mctx
            .zonk_utm_at(t, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        for _ in 0..super::unify::MAX_UNIFY_UNFOLD_STEPS {
            match super::unify::whnf_step_utm(&mut self.sem, &sc.ctx, &cur)
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?
            {
                Some(next) => {
                    cur = mctx
                        .zonk_utm_at(&next, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                }
                None => return Ok(cur),
            }
        }
        Ok(cur)
    }

    fn sort_of_utm(&mut self, mctx: &mut MetaCtx, sc: &mut LowerScope, t: &UTm, pos: usize) -> R<ULevel> {
        let ty = self.infer_utm(mctx, sc, t, pos)?;
        let w = self.whnf_utm(mctx, sc, &ty, pos)?;
        match w {
            UTm::Sort(l) => Ok(l),
            UTm::Meta(m, args) if args.is_empty() => {
                let u = mctx.fresh_level_meta();
                mctx.unify_tm(&mut self.sem, &sc.ctx, &UTm::Meta(m, vec![]), &UTm::Sort(ULevel::Meta(u)))
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(ULevel::Meta(u))
            }
            _ => Err(GeneralError::new("E-GEN-ELAB", pos, "期望类型（Sort）")),
        }
    }

    /// Trusting `UTm` type inferencer that preserves unsolved term/level metas.
    fn infer_utm(&mut self, mctx: &mut MetaCtx, sc: &mut LowerScope, t: &UTm, pos: usize) -> R<UTm> {
        let z = mctx
            .zonk_utm_at(t, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        match &z {
            UTm::Sort(l) => Ok(UTm::Sort(ULevel::succ(l.clone()))),
            UTm::Var(i) => {
                let idx = sc
                    .utys
                    .len()
                    .checked_sub(*i as usize + 1)
                    .ok_or_else(|| GeneralError::new("E-GEN-UNBOUND", pos, "变量索引越界"))?;
                let shifted = sc.utys[idx]
                    .shift(*i + 1, 0, 0)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                mctx.zonk_utm_at(&shifted, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            }
            UTm::Const(g, ls) => self.target_sig_utm(LocalTarget::Item(*g), ls, pos),
            UTm::Ctor(g, c, ls) => self.target_sig_utm(LocalTarget::Ctor(*g, *c), ls, pos),
            UTm::Rec(..) => Err(GeneralError::new("E-GEN-ELAB", pos, "不可推断未应用归算子类型")),
            UTm::SelfInd => Err(GeneralError::new("E-GEN-ELAB", pos, "正在声明的归纳类型尚无独立类型")),
            UTm::Meta(m, _) => {
                let Some(mty) = mctx.term_meta_ty(*m).cloned() else {
                    return Err(GeneralError::new("E-GEN-ELAB", pos, format!("未知元变量 ?{}", m.0)));
                };
                let mlen = mctx.term_meta_ctx_len(*m).unwrap_or(0);
                let delta = sc.ctx.len().saturating_sub(mlen) as u32;
                let lifted = mty.shift(delta, 0, 0).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                mctx.zonk_utm_at(&lifted, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            }
            UTm::Pi(a, b) => {
                let la = self.sort_of_utm(mctx, sc, a, pos)?;
                sc.push_u("", (**a).clone());
                let lb = self.sort_of_utm(mctx, sc, b, pos);
                sc.pop(1);
                Ok(UTm::Sort(ULevel::imax(la, lb?).normalize()))
            }
            UTm::Lam(a, b) => {
                sc.push_u("", (**a).clone());
                let tb = self.infer_utm(mctx, sc, b, pos);
                sc.pop(1);
                Ok(UTm::Pi(a.clone(), Box::new(tb?)))
            }
            UTm::Let(a, v, b) => {
                sc.push_let_u("", (**a).clone(), (**v).clone());
                let tb = self.infer_utm(mctx, sc, b, pos);
                sc.pop(1);
                tb?.inst(v).map_err(|e| GeneralError::new(e.code, pos, e.msg))
            }
            UTm::Fix(a, _) => Ok((**a).clone()),
            UTm::App(..) => {
                let (h, args) = z.spine();
                let (mut ty, rest) = match &h {
                    UTm::Rec(g, _) => {
                        let info = self
                            .sem
                            .ind(*g)
                            .map_err(|e| GeneralError::new("E-GEN-ELAB", pos, e))?;
                        let (p, c, m) = (info.params, info.ctors.len(), info.indices);
                        let major = p + 1 + c + m;
                        if args.len() <= major {
                            return Err(GeneralError::new("E-GEN-ELAB", pos, "不可推断未完全应用的归算子"));
                        }
                        let mut r = args[p].clone();
                        for a in &args[p + 1 + c..=major] {
                            r = UTm::app(r, a.clone());
                        }
                        (r, &args[major + 1..])
                    }
                    _ => (self.infer_utm(mctx, sc, &h, pos)?, &args[..]),
                };
                for a in rest {
                    let w = self.whnf_utm(mctx, sc, &ty, pos)?;
                    let UTm::Pi(_, cod) = w else {
                        return Err(GeneralError::new("E-GEN-ELAB", pos, "应用了非函数项"));
                    };
                    ty = cod.inst(a).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                }
                Ok(ty)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_term_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        t: &GenTerm,
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        match t {
            GenTerm::Prop => Ok(UTm::Sort(ULevel::Zero)),
            GenTerm::Type(l) => {
                let (_, lv) = self.lower_level_bidir(mctx, univs, self_ind, sc, l, pos)?;
                Ok(UTm::Sort(ULevel::succ(lv)))
            }
            GenTerm::Sort(l) => {
                let (_, lv) = self.lower_level_bidir(mctx, univs, self_ind, sc, l, pos)?;
                Ok(UTm::Sort(lv))
            }
            GenTerm::Slot(s) => Err(GeneralError::new(
                "E-GEN-SYNTAX",
                pos,
                format!("未展开的占位符〔{s}〕"),
            )),
            GenTerm::Phrase { body: e, .. } | GenTerm::Bracketed(e) | GenTerm::Blank { said: e, .. } => self.lower_term_bidir(mctx, univs, self_ind, sc, e, expected, pos),
            GenTerm::Change { what, .. } => Err(not_stated(what, pos)),
            GenTerm::Hole | GenTerm::Omitted => {
                let exp_ty = match expected {
                    Some(e) => e.clone(),
                    None => {
                        let u = mctx.fresh_level_meta();
                        let tm = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                        UTm::Meta(tm, vec![])
                    }
                };
                let m = mctx.fresh_term_meta(sc.ctx.len(), exp_ty);
                if matches!(t, GenTerm::Hole) {
                    mctx.hide_from(m, &sc.unseen);
                }
                Ok(UTm::Meta(m, vec![]))
            }
            GenTerm::Ident(name) | GenTerm::Word(name) => {
                if let Some((_, Some(i))) = sc.word(t) {
                    return Ok(UTm::Var(i));
                }
                if self_ind.is_some_and(|s| s.is(name)) {
                    return Ok(UTm::SelfInd);
                }
                let Some(tg) = self.resolve(name) else {
                    return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{name}」")));
                };
                self.apply_head_bidir(mctx, univs, self_ind, sc, name, tg, None, &[], expected, pos)
            }
            GenTerm::Inst { name, levels } => {
                if self_ind.is_some_and(|s| s.is(name)) {
                    return Ok(UTm::SelfInd);
                }
                let Some(tg) = self.resolve(name) else {
                    return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{name}」")));
                };
                let explicit_ls = if levels.is_empty() {
                    let want = self.target_univ_count(tg)?;
                    let ls: Vec<ULevel> = (0..want).map(|_| ULevel::Meta(mctx.fresh_level_meta())).collect();
                    Some(ls)
                } else {
                    let mut out = Vec::with_capacity(levels.len());
                    for l in levels {
                        out.push(self.lower_level_bidir(mctx, univs, self_ind, sc, l, pos)?.1);
                    }
                    Some(out)
                };
                // `@name` explicitly disables implicit insertion!
                self.apply_head_explicit_bidir(mctx, univs, self_ind, sc, name, tg, explicit_ls, &[], expected, pos)
            }
            GenTerm::Arrow { doms, cod } => {
                let mut u_doms = Vec::with_capacity(doms.len());
                for dm in doms {
                    let dt = self.lower_term_bidir(mctx, univs, self_ind, sc, dm, None, pos)?;
                    sc.push_u("", dt.clone());
                    u_doms.push(dt);
                }
                let cod_exp = expected.and_then(|e| {
                    let w = self.whnf_utm(mctx, sc, e, pos).ok()?;
                    matches!(w, UTm::Sort(ULevel::Zero)).then_some(UTm::Sort(ULevel::Zero))
                });
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, cod, cod_exp.as_ref(), pos);
                sc.pop(u_doms.len());
                Ok(wrap_pi_u(&u_doms, res?))
            }
            GenTerm::Forall { binders, body } => {
                let mut u_doms = Vec::with_capacity(binders.len());
                for b in binders {
                    let dt = if b.ty.is_omitted() {
                        let u = mctx.fresh_level_meta();
                        let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                        UTm::Meta(m, vec![])
                    } else {
                        self.lower_term_bidir(mctx, univs, self_ind, sc, &b.ty, None, pos)?
                    };
                    sc.push_u(&b.name, dt.clone());
                    u_doms.push(dt);
                }
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, body, None, pos);
                sc.pop(u_doms.len());
                Ok(wrap_pi_u(&u_doms, res?))
            }
            GenTerm::Fun { binders, body } => {
                let mut u_doms = Vec::with_capacity(binders.len());
                let mut cur_exp = expected.cloned();
                for b in binders {
                    let exp_pi = match &cur_exp {
                        Some(e) => match self.whnf_utm(mctx, sc, e, pos) {
                            Ok(UTm::Pi(d, c)) => Some((*d, *c)),
                            _ => None,
                        },
                        None => None,
                    };
                    let dt = if b.ty.is_omitted() {
                        if let Some((ref dom, _)) = exp_pi {
                            dom.clone()
                        } else {
                            let u = mctx.fresh_level_meta();
                            let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                            UTm::Meta(m, vec![])
                        }
                    } else {
                        let explicit_d = self.lower_term_bidir(mctx, univs, self_ind, sc, &b.ty, None, pos)?;
                        if let Some((ref dom, _)) = exp_pi {
                            let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, &explicit_d, dom);
                        }
                        explicit_d
                    };
                    cur_exp = exp_pi.map(|(_, cod)| cod);
                    sc.push_u(&b.name, dt.clone());
                    u_doms.push(dt);
                }
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, body, cur_exp.as_ref(), pos);
                sc.pop(u_doms.len());
                Ok(wrap_lam_u(&u_doms, res?))
            }
            GenTerm::App { head, args } => {
                if let Some((name, None)) = sc.word(head) {
                    if let Some(eq_u) =
                        self.try_lower_eq_sugar_bidir(mctx, univs, self_ind, sc, name, args, pos)?
                    {
                        return Ok(eq_u);
                    }
                    if let Some(tg) = self.resolve(name) {
                        return self.apply_head_bidir(
                            mctx, univs, self_ind, sc, name, tg, None, args, expected, pos,
                        );
                    }
                } else if let GenTerm::Inst { name, levels } = head.as_ref() {
                    if !self_ind.is_some_and(|s| s.is(name)) {
                        let Some(tg) = self.resolve(name) else {
                            return Err(GeneralError::new("E-GEN-UNBOUND", pos, format!("未绑定名称「{name}」")));
                        };
                        let explicit_ls = if levels.is_empty() {
                            let want = self.target_univ_count(tg)?;
                            Some((0..want).map(|_| ULevel::Meta(mctx.fresh_level_meta())).collect())
                        } else {
                            let mut out = Vec::with_capacity(levels.len());
                            for l in levels {
                                out.push(self.lower_level_bidir(mctx, univs, self_ind, sc, l, pos)?.1);
                            }
                            Some(out)
                        };
                        return self.apply_head_explicit_bidir(
                            mctx, univs, self_ind, sc, name, tg, explicit_ls, args, expected, pos,
                        );
                    }
                }
                let mut f_u = self.lower_term_bidir(mctx, univs, self_ind, sc, head, None, pos)?;
                let mut f_ty = self.infer_utm(mctx, sc, &f_u, pos).ok();
                for a in args {
                    let dom_cod = match &f_ty {
                        Some(ty) => match self.whnf_utm(mctx, sc, ty, pos) {
                            Ok(UTm::Pi(d, c)) => Some((*d, *c)),
                            Ok(UTm::Meta(m, margs)) if margs.is_empty() => {
                                let m_ctx_len = mctx.term_meta_ctx_len(m).unwrap_or(sc.ctx.len());
                                let delta = sc.ctx.len().saturating_sub(m_ctx_len) as u32;
                                let ud = mctx.fresh_level_meta();
                                let dm = mctx.fresh_term_meta(m_ctx_len, UTm::Sort(ULevel::Meta(ud)));
                                let dom_at_m = UTm::Meta(dm, vec![]);
                                let uc = mctx.fresh_level_meta();
                                let cm = mctx.fresh_term_meta(m_ctx_len + 1, UTm::Sort(ULevel::Meta(uc)));
                                let cod_at_m = UTm::Meta(cm, vec![]);
                                let pi_at_m = UTm::Pi(Box::new(dom_at_m.clone()), Box::new(cod_at_m.clone()));
                                if mctx.assign_term_meta(m, pi_at_m).is_ok() {
                                    let dom_here = dom_at_m.shift(delta, 0, 0).ok();
                                    let cod_here = cod_at_m.shift(delta, 1, 0).ok();
                                    dom_here.zip(cod_here)
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        },
                        None => None,
                    };
                    let a_u = self.lower_term_bidir(
                        mctx,
                        univs,
                        self_ind,
                        sc,
                        a,
                        dom_cod.as_ref().map(|(d, _)| d),
                        pos,
                    )?;
                    if let Some((ref dom, _)) = dom_cod {
                        if let Ok(aty) = self.infer_utm(mctx, sc, &a_u, pos) {
                            let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, &aty, dom);
                            self.propagate_meta_sorts(mctx, sc);
                        }
                    }
                    f_ty = dom_cod.and_then(|(_, cod)| cod.inst(&a_u).ok());
                    f_u = UTm::app(f_u, a_u);
                }
                if let (Some(exp_u), Some(ref ret_ty)) = (expected, &f_ty) {
                    let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, ret_ty, exp_u);
                    self.propagate_meta_sorts(mctx, sc);
                }
                Ok(f_u)
            }
            GenTerm::Let { name, ty, val, body } if name.starts_with(ASK) => {
                let number = name[ASK.len()..].parse().expect("written by `carry.rs`");
                let like = self.lower_term_bidir(mctx, univs, self_ind, sc, ty, None, pos)?;
                let var = self.lower_term_bidir(mctx, univs, self_ind, sc, val, None, pos)?;
                let is = self.infer_utm(mctx, sc, &var, pos)?;
                let short_for = sc.names.iter().zip(&sc.ctx).filter(|(_, e)| e.val.is_some()).map(|(n, _)| n.clone()).collect();
                self.asked.push(Asked { number, names: sc.names.clone(), around: sc.utys.clone(), short_for, is, like });
                self.lower_term_bidir(mctx, univs, self_ind, sc, body, expected, pos)
            }
            GenTerm::Let { name, ty, val, body } => {
                let ty_u = if ty.is_omitted() {
                    let u = mctx.fresh_level_meta();
                    let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                    UTm::Meta(m, vec![])
                } else {
                    self.lower_term_bidir(mctx, univs, self_ind, sc, ty, None, pos)?
                };
                let val_u = self.lower_term_bidir(mctx, univs, self_ind, sc, val, Some(&ty_u), pos)?;
                if ty_u.has_any_meta() {
                    if let Ok(vt) = self.infer_utm(mctx, sc, &val_u, pos) {
                        let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, &vt, &ty_u);
                    }
                }
                sc.push_let_u(name, ty_u.clone(), val_u.clone());
                let exp_shifted = expected.and_then(|e| e.shift(1, 0, 0).ok());
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, body, exp_shifted.as_ref(), pos);
                sc.pop(1);
                Ok(UTm::Let(Box::new(ty_u), Box::new(val_u), Box::new(res?)))
            }
            GenTerm::Fix { name, ty, body } => {
                let ty_u = self.lower_term_bidir(mctx, univs, self_ind, sc, ty, None, pos)?;
                sc.push_u(name, ty_u.clone());
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, body, None, pos);
                sc.pop(1);
                Ok(UTm::Fix(Box::new(ty_u), Box::new(res?)))
            }
            GenTerm::Construct(elems) => {
                self.lower_construct_bidir(mctx, univs, self_ind, sc, elems, expected, pos)
            }
            GenTerm::Refl => {
                let exp_u = expected.ok_or_else(|| {
                    GeneralError::new("E-GEN-REFL", pos, "自反简写「展」需要期望的等式类型 `a = b`")
                })?;
                let eq_g = self.eq_combinators(pos)?.eq;
                let w = self.whnf_utm(mctx, sc, exp_u, pos)?;
                let (h, sp) = w.spine();
                let (u_lv, a_ty, lhs, rhs) = match (h, sp.as_slice()) {
                    (UTm::Const(g, ls), [a_ty, lhs, rhs]) if g == eq_g && ls.len() == 1 => {
                        (ls[0].clone(), a_ty.clone(), lhs.clone(), rhs.clone())
                    }
                    _ => {
                        return Err(GeneralError::new(
                            "E-GEN-REFL",
                            pos,
                            "自反简写「展」仅适用于等式目标 `(@ 同 u) A a b`",
                        ));
                    }
                };
                mctx.unify_tm(&mut self.sem, &sc.ctx, &lhs, &rhs)
                    .map_err(|e| GeneralError::new("E-GEN-REFL", pos, format!("「展」两边不等: {}", e.msg)))?;
                Ok(UTm::apps(UTm::Ctor(eq_g, 0, vec![u_lv]), &[a_ty, lhs]))
            }
            GenTerm::Rewrite { eq, reverse, body } => {
                let exp_u = expected.ok_or_else(|| {
                    GeneralError::new(
                        "E-GEN-REWRITE",
                        pos,
                        "「换`/`逆换 ... 得 ...」需要期望目标类型",
                    )
                })?;
                let exp_tm = mctx
                    .zonk_tm_at(exp_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let eq_u = self.lower_term_bidir(mctx, univs, self_ind, sc, eq, None, pos)?;
                let eq_tm = mctx
                    .zonk_tm_at(&eq_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let body_u = self.lower_term_bidir(mctx, univs, self_ind, sc, body, None, pos)?;
                let body_tm = mctx
                    .zonk_tm_at(&body_u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let comb = self.eq_combinators(pos)?;
                self.propagate_meta_sorts(mctx, sc);
                let zctx = zonked_ctx(mctx, sc);
                let sol = plan_transport(
                    &mut self.sem,
                    &zctx,
                    comb,
                    &exp_tm,
                    &body_tm,
                    &eq_tm,
                    *reverse,
                )
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                Ok(UTm::from_tm(&sol.proof_tm))
            }
            GenTerm::Match { scrutinee, motive, arms } => {
                self.lower_match_bidir(mctx, univs, self_ind, sc, scrutinee, motive, arms, expected, pos)
            }
            GenTerm::Unpack { scrutinee, binders, body } => {
                self.lower_unpack_bidir(mctx, univs, self_ind, sc, scrutinee, binders, body, expected, pos)
            }
            GenTerm::EqChain { start, steps } => {
                self.lower_eq_chain_bidir(mctx, univs, self_ind, sc, start, steps, pos)
            }
            GenTerm::InBlank { binders, said } => {
                let before = sc.step_out(*binders);
                let r = self.lower_term_bidir(mctx, univs, self_ind, sc, said, expected, pos);
                sc.unseen = before;
                r
            }
            GenTerm::InferType(e) => {
                let u = self.lower_term_bidir(mctx, univs, self_ind, sc, e, None, pos)?;
                self.infer_utm(mctx, sc, &u, pos)
            }
            GenTerm::InferCtx(ty_expr) => {
                let want_u = self.lower_term_bidir(mctx, univs, self_ind, sc, ty_expr, None, pos)?;
                let mut matches = Vec::new();
                for i in sc.in_sight() {
                    let at = sc.names.len() - 1 - i as usize;
                    let lifted = sc.utys[at]
                        .shift(i + 1, 0, 0)
                        .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?;
                    // A variable whose type is not worked out yet may turn out to fit.
                    if fits(mctx.clone().unify_tm(&mut self.sem, &sc.ctx, &lifted, &want_u))
                        .map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?
                    {
                        matches.push((said(&sc.names[at]), i));
                    }
                }
                match matches.len() {
                    1 => Ok(UTm::Var(matches[0].1)),
                    0 => Err(GeneralError::new("E-GEN-OMIT", pos, "省境：上下文中无此类型的绑定变量")),
                    _ => Err(GeneralError::new(
                        "E-GEN-AMBIGUOUS",
                        pos,
                        format!(
                            "规则 A1 拒收省境歧义：上下文中有多个匹配该类型的变量（{} 与 {}）",
                            matches[0].0, matches[1].0
                        ),
                    )),
                }
            }
            GenTerm::RuleCall { rule, args } => {
                let Some(def) = self.rules.get(rule) else {
                    return Err(GeneralError::new("E-GEN-RULE", pos, format!("未知推法「{rule}」")));
                };
                if let Some(body) = &def.body {
                    if args.len() != def.params.len() {
                        return Err(GeneralError::new(
                            "E-GEN-RULE",
                            pos,
                            format!("推法「{rule}」需要 {} 个实参，实给 {} 个", def.params.len(), args.len()),
                        ));
                    }
                    let mut env = BTreeMap::new();
                    for (p, a) in def.params.iter().zip(args) {
                        env.insert(p.clone(), a.clone());
                    }
                    let expanded = instantiate_template(body, &env);
                    self.lower_term_bidir(mctx, univs, self_ind, sc, &expanded, expected, pos)
                } else {
                    let head = GenTerm::Word(def.theorem.clone());
                    let call = if args.is_empty() {
                        head
                    } else {
                        GenTerm::App { head: Box::new(head), args: args.clone() }
                    };
                    self.lower_term_bidir(mctx, univs, self_ind, sc, &call, expected, pos)
                }
            }
        }
    }

    fn extract_eq_args_utm(
        &mut self,
        mctx: &mut MetaCtx,
        sc: &mut LowerScope,
        h_u: &UTm,
        combinator: &str,
        pos: usize,
    ) -> R<(ULevel, UTm, UTm, UTm)> {
        let eq_g = self.eq_combinators(pos)?.eq;
        let h_ty = self.infer_utm(mctx, sc, h_u, pos)?;
        let w = self.whnf_utm(mctx, sc, &h_ty, pos)?;
        let (h, sp) = w.spine();
        match (h, sp.as_slice()) {
            (UTm::Const(g, ls), [a_ty, lhs, rhs]) if g == eq_g && ls.len() == 1 => {
                Ok((ls[0].clone(), a_ty.clone(), lhs.clone(), rhs.clone()))
            }
            _ => Err(GeneralError::new(
                "E-GEN-EQSUGAR",
                pos,
                format!("「{combinator}」期望等式证明项 `(@ 同 u) A a b`"),
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn try_lower_eq_sugar_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        name: &str,
        args: &[GenTerm],
        pos: usize,
    ) -> R<Option<UTm>> {
        match (name, args) {
            ("同反", [e]) => {
                let Some(tg) = self.eq_sugar_target("同反", 1) else {
                    return Ok(None);
                };
                let e_u = self.lower_term_bidir(mctx, univs, self_ind, sc, e, None, pos)?;
                let ty_u = self.infer_utm(mctx, sc, &e_u, pos)?;
                let u_lv = self.sort_of_utm(mctx, sc, &ty_u, pos)?;
                Ok(Some(UTm::apps(Self::build_head_utm(tg, vec![u_lv]), &[ty_u, e_u])))
            }
            ("同对", [h]) => {
                let Some(tg) = self.eq_sugar_target("同对", 1) else {
                    return Ok(None);
                };
                let h_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h, None, pos)?;
                let (u_lv, a_u, lhs_u, rhs_u) = self.extract_eq_args_utm(mctx, sc, &h_u, "同对", pos)?;
                Ok(Some(UTm::apps(
                    Self::build_head_utm(tg, vec![u_lv]),
                    &[a_u, lhs_u, rhs_u, h_u],
                )))
            }
            ("同传", [h1, h2]) => {
                let Some(tg) = self.eq_sugar_target("同传", 1) else {
                    return Ok(None);
                };
                let h1_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h1, None, pos)?;
                let h2_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h2, None, pos)?;
                let (u1, a_u, lhs_u, mid_u) = self.extract_eq_args_utm(mctx, sc, &h1_u, "同传", pos)?;
                let (_u2, _a2, _mid2, rhs_u) = self.extract_eq_args_utm(mctx, sc, &h2_u, "同传", pos)?;
                Ok(Some(UTm::apps(
                    Self::build_head_utm(tg, vec![u1]),
                    &[a_u, lhs_u, mid_u, rhs_u, h1_u, h2_u],
                )))
            }
            ("同映", [f, h]) => {
                let Some(tg) = self.eq_sugar_target("同映", 2) else {
                    return Ok(None);
                };
                let f_u = self.lower_term_bidir(mctx, univs, self_ind, sc, f, None, pos)?;
                let h_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h, None, pos)?;
                let (u_lv, a_u, lhs_u, rhs_u) = self.extract_eq_args_utm(mctx, sc, &h_u, "同映", pos)?;
                let f_ty = self.infer_utm(mctx, sc, &f_u, pos)?;
                let f_w = self.whnf_utm(mctx, sc, &f_ty, pos)?;
                let UTm::Pi(_, cod) = f_w else {
                    return Err(GeneralError::new("E-GEN-EQSUGAR", pos, "「同映」首参须为函数 `A → B`"));
                };
                let cod_tm = mctx
                    .zonk_tm_at(&cod, sc.ctx.len() + 1)
                    .map_err(|e| GeneralError::new("E-GEN-EQSUGAR", pos, e.msg))?;
                if has_var(&cod_tm, 0, 0, self.sem.steps())
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, m))?
                {
                    return Err(GeneralError::new(
                        "E-GEN-EQSUGAR",
                        pos,
                        "「同映」仅适用于非依赖函数 `A → B`；依赖映射请改用显式 `(@ 同延 ...)`",
                    ));
                }
                let b_tm = unshift(&cod_tm, 1, 0, 0, self.sem.steps())
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, m))?;
                let b_u = UTm::from_tm(&b_tm);
                let v_lv = self.sort_of_utm(mctx, sc, &b_u, pos)?;
                Ok(Some(UTm::apps(
                    Self::build_head_utm(tg, vec![u_lv, v_lv]),
                    &[a_u, b_u, f_u, lhs_u, rhs_u, h_u],
                )))
            }
            ("同延", [pred, h, pa]) => {
                let Some(tg) = self.eq_sugar_target("同延", 1) else {
                    return Ok(None);
                };
                let pred_u = self.lower_term_bidir(mctx, univs, self_ind, sc, pred, None, pos)?;
                let h_u = self.lower_term_bidir(mctx, univs, self_ind, sc, h, None, pos)?;
                let (u_lv, a_u, lhs_u, rhs_u) = self.extract_eq_args_utm(mctx, sc, &h_u, "同延", pos)?;
                let pa_exp = UTm::app(pred_u.clone(), lhs_u.clone());
                let pa_u = self.lower_term_bidir(mctx, univs, self_ind, sc, pa, Some(&pa_exp), pos)?;
                Ok(Some(UTm::apps(
                    Self::build_head_utm(tg, vec![u_lv]),
                    &[a_u, pred_u, lhs_u, rhs_u, h_u, pa_u],
                )))
            }
            _ => Ok(None),
        }
    }

    fn lower_level_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        l: &GenLevel,
        pos: usize,
    ) -> R<(LevelAst, ULevel)> {
        match l {
            GenLevel::Concrete(ast) => {
                let lv = self.eval_level_ast(univs, ast, pos)?;
                Ok((ast.clone(), ULevel::from_level(&lv)))
            }
            GenLevel::Succ(a) => {
                let (aa, al) = self.lower_level_bidir(mctx, univs, self_ind, sc, a, pos)?;
                Ok((LevelAst::Succ(Box::new(aa)), ULevel::succ(al)))
            }
            GenLevel::Max(a, b) => {
                let (aa, al) = self.lower_level_bidir(mctx, univs, self_ind, sc, a, pos)?;
                let (ba, bl) = self.lower_level_bidir(mctx, univs, self_ind, sc, b, pos)?;
                Ok((LevelAst::Max(Box::new(aa), Box::new(ba)), ULevel::max(al, bl)))
            }
            GenLevel::IMax(a, b) => {
                let (aa, al) = self.lower_level_bidir(mctx, univs, self_ind, sc, a, pos)?;
                let (ba, bl) = self.lower_level_bidir(mctx, univs, self_ind, sc, b, pos)?;
                Ok((LevelAst::IMax(Box::new(aa), Box::new(ba)), ULevel::imax(al, bl)))
            }
            GenLevel::InferOf(e) => {
                let u = self.lower_term_bidir(mctx, univs, self_ind, sc, e, None, pos)?;
                let ty = self.infer_utm(mctx, sc, &u, pos)?;
                let lv = self.sort_of_utm(mctx, sc, &ty, pos)?;
                let ast = lv
                    .to_level()
                    .ok()
                    .and_then(|cl| level_to_ast(&cl, univs).ok())
                    .unwrap_or(LevelAst::Zero);
                Ok((ast, lv))
            }
            GenLevel::InferSortOf(e) => {
                let u = self.lower_term_bidir(mctx, univs, self_ind, sc, e, None, pos)?;
                let lv = self.sort_of_utm(mctx, sc, &u, pos)?;
                let ast = lv
                    .to_level()
                    .ok()
                    .and_then(|cl| level_to_ast(&cl, univs).ok())
                    .unwrap_or(LevelAst::Zero);
                Ok((ast, lv))
            }
        }
    }

    /// After term metas are assigned, propagate their inferred sorts back into
    /// any `LevelMeta`s inside each solved term meta's expected type (so e.g.
    /// solving `?X := X` inside `?X → ?X` automatically solves `?u` in `?X : Type ?u`).
    fn propagate_meta_sorts(&mut self, mctx: &mut MetaCtx, sc: &LowerScope) {
        for _ in 0..8 {
            let mut progressed = false;
            let count = mctx.term_meta_count();
            for id in 0..count {
                let m = super::unify::TermMeta(id as u32);
                let Some(mty) = mctx.term_meta_ty(m).cloned() else {
                    continue;
                };
                let mlen = mctx.term_meta_ctx_len(m).unwrap_or(0);
                if mlen > sc.ctx.len() {
                    continue;
                }
                let Ok(z_mty) = mctx.zonk_utm_at(&mty, mlen) else {
                    continue;
                };
                let mut tms = BTreeSet::new();
                let mut lms = BTreeSet::new();
                z_mty.collect_metas(&mut tms, &mut lms);
                if lms.is_empty() {
                    continue;
                }
                let Ok(sol) = mctx.zonk_utm_at(&UTm::Meta(m, vec![]), mlen) else {
                    continue;
                };
                if matches!(sol, UTm::Meta(..)) {
                    continue;
                }
                let mut sub_sc = LowerScope {
                    names: sc.names[..mlen].to_vec(),
                    ctx: sc.ctx[..mlen].to_vec(),
                    utys: sc.utys[..mlen].to_vec(),
                    unseen: BTreeSet::new(),
                };
                if let Ok(sol_ty) = self.infer_utm(mctx, &mut sub_sc, &sol, 0) {
                    if mctx.unify_tm(&mut self.sem, &sub_sc.ctx, &z_mty, &sol_ty).is_ok() {
                        if let Ok(after) = mctx.zonk_utm_at(&mty, mlen) {
                            let mut t2 = BTreeSet::new();
                            let mut l2 = BTreeSet::new();
                            after.collect_metas(&mut t2, &mut l2);
                            if l2.len() < lms.len() {
                                progressed = true;
                            }
                        }
                    }
                }
            }
            if !progressed {
                break;
            }
        }
    }

    fn build_head_utm(tg: LocalTarget, ls: Vec<ULevel>) -> UTm {
        match tg {
            LocalTarget::Item(g) => UTm::Const(g, ls),
            LocalTarget::Ctor(g, c) => UTm::Ctor(g, c, ls),
            LocalTarget::Rec(g) => UTm::Rec(g, ls),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_head_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        name: &str,
        tg: LocalTarget,
        explicit_ls: Option<Vec<ULevel>>,
        args: &[GenTerm],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let mask = self.resolve_implicit_mask(name, tg).unwrap_or_default();
        let want_u = self.target_univ_count(tg)?;
        let ls = match explicit_ls {
            Some(v) if v.len() == want_u => v,
            Some(v) => {
                return Err(GeneralError::new(
                    "E-GEN-ELAB",
                    pos,
                    format!("「{name}」需要 {want_u} 个宇宙阶参数，实给 {} 个", v.len()),
                ));
            }
            None => (0..want_u).map(|_| ULevel::Meta(mctx.fresh_level_meta())).collect(),
        };
        let mut head_u = Self::build_head_utm(tg, ls.clone());
        let mut head_ty = if matches!(tg, LocalTarget::Rec(_)) {
            None
        } else {
            Some(self.target_sig_utm(tg, &ls, pos)?)
        };

        let mut arg_idx = 0usize;
        let mut param_idx = 0usize;
        let mut deferred: Vec<(UTm, UTm)> = Vec::new();

        while arg_idx < args.len() || (param_idx < mask.len() && mask[param_idx]) {
            let is_imp = mask.get(param_idx).copied().unwrap_or(false);
            let dom_cod = match &head_ty {
                Some(ty) => match self.whnf_utm(mctx, sc, ty, pos) {
                    Ok(UTm::Pi(d, c)) => Some((*d, *c)),
                    _ => None,
                },
                None => None,
            };
            if is_imp {
                let dom_ty = dom_cod.as_ref().map(|(d, _)| d.clone()).unwrap_or_else(|| {
                    let u = mctx.fresh_level_meta();
                    let m = mctx.fresh_term_meta(sc.ctx.len(), UTm::Sort(ULevel::Meta(u)));
                    UTm::Meta(m, vec![])
                });
                let m = mctx.fresh_term_meta(sc.ctx.len(), dom_ty);
                let mu = UTm::Meta(m, vec![]);
                head_u = UTm::app(head_u, mu.clone());
                head_ty = dom_cod.and_then(|(_, cod)| cod.inst(&mu).ok());
                param_idx += 1;
            } else {
                let a = &args[arg_idx];
                arg_idx += 1;
                param_idx += 1;
                let a_u = self.lower_term_bidir(
                    mctx,
                    univs,
                    self_ind,
                    sc,
                    a,
                    dom_cod.as_ref().map(|(d, _)| d),
                    pos,
                )?;
                if let Some((ref dom, _)) = dom_cod {
                    if let Ok(aty) = self.infer_utm(mctx, sc, &a_u, pos) {
                        if mctx.unify_tm(&mut self.sem, &sc.ctx, &aty, dom).is_ok() {
                            self.propagate_meta_sorts(mctx, sc);
                        } else {
                            deferred.push((aty, dom.clone()));
                        }
                    }
                }
                head_u = UTm::app(head_u, a_u.clone());
                head_ty = dom_cod.and_then(|(_, cod)| cod.inst(&a_u).ok());
            }
        }

        if let (Some(exp_u), Some(ref ret_ty)) = (expected, &head_ty) {
            if mctx.unify_tm(&mut self.sem, &sc.ctx, ret_ty, exp_u).is_ok() {
                self.propagate_meta_sorts(mctx, sc);
            } else {
                deferred.push((ret_ty.clone(), exp_u.clone()));
            }
        }

        // Fixed-point replay of constraints that were initially non-pattern
        // (e.g. `?D ?g = D g`) once later arguments or the expected type pin
        // the head/index metavariables. `unify_tm` is transactional and Rule-A1 strict.
        while !deferred.is_empty() {
            let mut next = Vec::new();
            let mut progressed = false;
            for (lhs, rhs) in deferred {
                if mctx.unify_tm(&mut self.sem, &sc.ctx, &lhs, &rhs).is_ok() {
                    self.propagate_meta_sorts(mctx, sc);
                    progressed = true;
                } else {
                    next.push((lhs, rhs));
                }
            }
            if !progressed {
                break;
            }
            deferred = next;
        }
        Ok(head_u)
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_head_explicit_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        name: &str,
        tg: LocalTarget,
        explicit_ls: Option<Vec<ULevel>>,
        args: &[GenTerm],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let want_u = self.target_univ_count(tg)?;
        let ls = match explicit_ls {
            Some(v) if v.len() == want_u => v,
            Some(v) => {
                return Err(GeneralError::new(
                    "E-GEN-ELAB",
                    pos,
                    format!("「{name}」需要 {want_u} 个宇宙阶参数，实给 {} 个", v.len()),
                ));
            }
            None => (0..want_u).map(|_| ULevel::Meta(mctx.fresh_level_meta())).collect(),
        };
        let mut head_u = Self::build_head_utm(tg, ls.clone());
        let mut head_ty = if matches!(tg, LocalTarget::Rec(_)) {
            None
        } else {
            Some(self.target_sig_utm(tg, &ls, pos)?)
        };
        for a in args {
            let dom_cod = match &head_ty {
                Some(ty) => match self.whnf_utm(mctx, sc, ty, pos) {
                    Ok(UTm::Pi(d, c)) => Some((*d, *c)),
                    _ => None,
                },
                None => None,
            };
            let a_u = self.lower_term_bidir(
                mctx,
                univs,
                self_ind,
                sc,
                a,
                dom_cod.as_ref().map(|(d, _)| d),
                pos,
            )?;
            if let Some((ref dom, _)) = dom_cod {
                if let Ok(aty) = self.infer_utm(mctx, sc, &a_u, pos) {
                    let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, &aty, dom);
                    self.propagate_meta_sorts(mctx, sc);
                }
            }
            head_u = UTm::app(head_u, a_u.clone());
            head_ty = dom_cod.and_then(|(_, cod)| cod.inst(&a_u).ok());
        }
        if let (Some(exp_u), Some(ref ret_ty)) = (expected, &head_ty) {
            let _ = mctx.unify_tm(&mut self.sem, &sc.ctx, ret_ty, exp_u);
            self.propagate_meta_sorts(mctx, sc);
        }
        Ok(head_u)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_construct_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        elems: &[GenTerm],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let exp_u = expected.ok_or_else(|| {
            GeneralError::new(
                "E-GEN-CONSTRUCT",
                pos,
                "「成(...)」/「⟨...⟩」需要期望的单构造子归纳类型",
            )
        })?;
        let exp_tm = mctx
            .zonk_tm_at(exp_u, sc.ctx.len())
            .map_err(|e| GeneralError::new("E-GEN-CONSTRUCT", pos, format!("构造目标类型未决: {}", e.msg)))?;
        let zctx = zonked_ctx(mctx, sc);
        let info = inspect_single_ctor(&mut self.sem, &zctx, &exp_tm)
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        let plan = plan_construct_arity(&info, elems.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;

        let ctor_head = UTm::Ctor(
            info.gref,
            info.ctor_idx,
            info.levels.iter().map(ULevel::from_level).collect(),
        );
        let mut out = ctor_head;
        for p in &info.params {
            out = UTm::app(out, UTm::from_tm(p));
        }

        match plan {
            ConstructPlan::Flat => {
                // Instantiate field types sequentially with previously lowered field values.
                let mut cur_field_tys: Vec<UTm> = info.field_tys.iter().map(UTm::from_tm).collect();
                for (k, el) in elems.iter().enumerate() {
                    let fty = cur_field_tys[k].clone();
                    let eu = self.lower_term_bidir(mctx, univs, self_ind, sc, el, Some(&fty), pos)?;
                    // Substitute `eu` into remaining field types (dependent records like `有`/`依积`).
                    for later in cur_field_tys.iter_mut().skip(k + 1) {
                        *later = later.inst(&eu).map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    }
                    out = UTm::app(out, eu);
                }
                Ok(out)
            }
            ConstructPlan::RightNested => {
                let f0_ty = UTm::from_tm(&info.field_tys[0]);
                let e0 = self.lower_term_bidir(mctx, univs, self_ind, sc, &elems[0], Some(&f0_ty), pos)?;
                let f1_ty = UTm::from_tm(&info.field_tys[1])
                    .inst(&e0)
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                let rest = self.lower_construct_bidir(
                    mctx,
                    univs,
                    self_ind,
                    sc,
                    &elems[1..],
                    Some(&f1_ty),
                    pos,
                )?;
                Ok(UTm::apps(out, &[e0, rest]))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_match_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        scrutinee: &GenTerm,
        motive: &GenTerm,
        arms: &[super::notation::GenArm],
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        let s_u = self.lower_term_bidir(mctx, univs, self_ind, sc, scrutinee, None, pos)?;
        let s_tm = mctx
            .zonk_tm_at(&s_u, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;

        let m_tm = if motive.is_omitted() {
            let exp_u = expected.ok_or_else(|| {
                GeneralError::new("E-GEN-MATCH", pos, "省略「归 motive」时需要期望目标类型")
            })?;
            let exp_tm = mctx
                .zonk_tm_at(exp_u, sc.ctx.len())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            let mut zctx = zonked_ctx(mctx, sc);
            let sty = self
                .sem
                .infer(&mut zctx, &s_tm, 0)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let sw = self
                .sem
                .whnf(&zctx, &sty)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let (sh, sargs) = spine(&sw);
            let Tm::Const(sg, _) = &*sh else {
                return Err(GeneralError::new("E-GEN-MATCH", pos, "析之对象非归纳类型"));
            };
            let sinfo = self
                .sem
                .ind(*sg)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            if sinfo.indices == 0 {
                // Abstract scrutinee out of `exp_tm` if it occurs; otherwise constant motive.
                let (mbody, _) = abstract_all_tm(&exp_tm, &s_tm, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                mk(Tm::Lam(sty, mbody))
            } else {
                // Indexed inductive: build non-dependent motive over indices + scrutinee.
                let mut mbody = shift(&exp_tm, (sinfo.indices + 1) as u32, 0, 0, self.sem.steps())
                    .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                mbody = mk(Tm::Lam(sty, mbody));
                for idx_tm in sargs[sinfo.params..].iter().rev() {
                    let ity = self
                        .sem
                        .infer(&mut zctx, idx_tm, 0)
                        .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
                    mbody = mk(Tm::Lam(ity, mbody));
                }
                mbody
            }
        } else {
            let mu = self.lower_term_bidir(mctx, univs, self_ind, sc, motive, None, pos)?;
            mctx.zonk_tm_at(&mu, sc.ctx.len())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?
        };

        // The variables whose types were left out have them by now.
        let zctx = zonked_ctx(mctx, sc);
        let saved_ctx = core::mem::replace(&mut sc.ctx, zctx);
        let prepared = self.prepare_match(sc, &s_tm, &m_tm, pos);
        sc.ctx = saved_ctx;
        let (g, ls, info, params_tm, idx_tm, rec_ls) = prepared?;
        let (p, nc) = (info.params, info.ctors.len());
        let mut by_ctor: Vec<Option<usize>> = vec![None; nc];
        for (idx, arm) in arms.iter().enumerate() {
            let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(&arm.ctor) else {
                return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「{}」不是构造子", arm.ctor)));
            };
            if cg != g {
                return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「{}」不是被析归纳类型的构造子", arm.ctor)));
            }
            if by_ctor[ci as usize].replace(idx).is_some() {
                return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「析」中构造子「{}」重复分支", arm.ctor)));
            }
        }
        let mut minors: Vec<Option<T>> = vec![None; nc];
        for (ci, maybe_idx) in by_ctor.iter().enumerate() {
            let Some(orig_idx) = maybe_idx else {
                return Err(GeneralError::new("E-GEN-MATCH", pos, format!("「析」缺少第 {ci} 个构造子分支")));
            };
            let arm = &arms[*orig_idx];
            let cs = &info.ctors[ci];
            let vars = sc.vars(&arm.binders);
            let doms = self.push_match_arm_binders(
                sc, g, ci as u16, &ls, &params_tm, &m_tm, cs, p, &vars, pos,
            )?;
            let arm_exp = self.compute_arm_expected(&m_tm, g, ci as u16, &ls, &params_tm, cs, doms.len(), sc, pos);
            let res = self.lower_term_bidir(mctx, univs, self_ind, sc, &arm.body, arm_exp.as_ref(), pos);
            let arm_bt = res.and_then(|u| {
                mctx.zonk_tm_at(&u, sc.ctx.len())
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))
            });
            sc.pop(doms.len());
            minors[ci] = Some(wrap_lam(&doms, arm_bt?));
        }
        let mut all = params_tm;
        all.push(m_tm);
        for m in minors {
            all.push(m.unwrap());
        }
        all.extend(idx_tm);
        all.push(s_tm);
        Ok(UTm::from_tm(&apps(mk(Tm::Rec(g, rec_ls)), &all)))
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_arm_expected(
        &mut self,
        m_tm: &T,
        g: GRef,
        ci: u16,
        ls: &[Level],
        params_tm: &[T],
        cs: &crate::engine::CtorSem,
        arm_binders: usize,
        sc: &LowerScope,
        _pos: usize,
    ) -> Option<UTm> {
        let shifted_m = shift(m_tm, arm_binders as u32, 0, 0, self.sem.steps()).ok()?;
        let mut c_app = mk(Tm::Ctor(g, ci, ls.to_vec().into()));
        for p in params_tm {
            let ps = shift(p, arm_binders as u32, 0, 0, self.sem.steps()).ok()?;
            c_app = app(c_app, ps);
        }
        for fi in 0..cs.fields {
            c_app = app(c_app, mk(Tm::Var((arm_binders - 1 - fi) as u32)));
        }
        let applied = app(shifted_m, c_app);
        let w = self.sem.whnf(&sc.ctx, &applied).ok()?;
        Some(UTm::from_tm(&w))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_unpack_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        scrutinee: &GenTerm,
        binders: &[String],
        body: &GenTerm,
        expected: Option<&UTm>,
        pos: usize,
    ) -> R<UTm> {
        if binders.is_empty() {
            return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解至少需要一个绑定名"));
        }
        let s_u = self.lower_term_bidir(mctx, univs, self_ind, sc, scrutinee, None, pos)?;
        let s_tm = mctx
            .zonk_tm_at(&s_u, sc.ctx.len())
            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
        let mut zctx = zonked_ctx(mctx, sc);
        let sty = self
            .sem
            .infer(&mut zctx, &s_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解对象推断类型失败: {e}")))?;
        let info = inspect_single_ctor(&mut self.sem, &zctx, &sty)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e.msg))?;
        if info.is_recursive || !info.indices.is_empty() {
            return Err(GeneralError::new(
                "E-GEN-UNPACK",
                pos,
                "「拆 … 得 (…)」仅适用于非递归、无索引的单构造子归纳类型；请改用显式「析 … 归」",
            ));
        }
        let plan = plan_construct_arity(&info, binders.len())
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e.msg))?;

        match plan {
            ConstructPlan::Flat => {
                let k = info.fields;
                let doms = info.field_tys.clone();
                for (bname, d) in binders.iter().zip(&doms) {
                    sc.push(bname, d.clone());
                }
                let inner_exp = expected.and_then(|e| e.shift(k as u32, 0, 0).ok());
                let res = self.lower_term_bidir(mctx, univs, self_ind, sc, body, inner_exp.as_ref(), pos);
                let bt_and_ty = res.and_then(|bu| {
                    let btm = mctx
                        .zonk_tm_at(&bu, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    let bty = match expected {
                        Some(eu) => mctx
                            .zonk_tm_at(eu, sc.ctx.len() - k)
                            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?,
                        None => {
                            let inferred = self
                                .sem
                                .infer(&mut sc.ctx, &btm, 0)
                                .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解体推断类型失败: {e}")))?;
                            let iw = self.sem.whnf(&sc.ctx, &inferred).unwrap_or(inferred);
                            for vi in 0..k {
                                if has_var(&iw, vi as u32, 0, self.sem.steps()).unwrap_or(true) {
                                    return Err(GeneralError::new(
                                        "E-GEN-UNPACK",
                                        pos,
                                        "拆解结果的结论类型依赖于被拆出的内部变量，请改用显式「析 … 归」",
                                    ));
                                }
                            }
                            unshift(&iw, k as u32, 0, 0, self.sem.steps())
                                .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?
                        }
                    };
                    Ok((btm, bty))
                });
                sc.pop(k);
                let (body_tm, outer_ty) = bt_and_ty?;
                let m_tm = mk(Tm::Lam(
                    sty.clone(),
                    shift(&outer_ty, 1, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?,
                ));
                let zctx = zonked_ctx(mctx, sc);
                let saved_ctx = core::mem::replace(&mut sc.ctx, zctx);
                let pm = self.prepare_match(sc, &s_tm, &m_tm, pos);
                sc.ctx = saved_ctx;
                let (_, _, _, _, _, rec_ls) = pm?;
                let minor = wrap_lam(&doms, body_tm);
                let mut all = info.params;
                all.push(m_tm);
                all.push(minor);
                all.push(s_tm);
                Ok(UTm::from_tm(&apps(mk(Tm::Rec(info.gref, rec_ls)), &all)))
            }
            ConstructPlan::RightNested => {
                let dom0 = info.field_tys[0].clone();
                let dom1 = info.field_tys[1].clone();
                sc.push(&binders[0], dom0.clone());
                let tmp_name = own_var(&sc.names);
                sc.enter(&tmp_name, dom1.clone(), None);
                let next_scrut = GenTerm::Ident(tmp_name.clone());
                let inner_exp = expected.and_then(|e| e.shift(2, 0, 0).ok());
                let res = self.lower_unpack_bidir(
                    mctx,
                    univs,
                    self_ind,
                    sc,
                    &next_scrut,
                    &binders[1..],
                    body,
                    inner_exp.as_ref(),
                    pos,
                );
                let bt_and_ty = res.and_then(|bu| {
                    let btm = mctx
                        .zonk_tm_at(&bu, sc.ctx.len())
                        .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    let bty = match expected {
                        Some(eu) => mctx
                            .zonk_tm_at(eu, sc.ctx.len() - 2)
                            .map_err(|e| GeneralError::new(e.code, pos, e.msg))?,
                        None => {
                            let inferred = self
                                .sem
                                .infer(&mut sc.ctx, &btm, 0)
                                .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解体推断类型失败: {e}")))?;
                            let iw = self.sem.whnf(&sc.ctx, &inferred).unwrap_or(inferred);
                            if has_var(&iw, 0, 0, self.sem.steps()).unwrap_or(true)
                                || has_var(&iw, 1, 0, self.sem.steps()).unwrap_or(true)
                            {
                                return Err(GeneralError::new(
                                    "E-GEN-UNPACK",
                                    pos,
                                    "拆解结果的结论类型依赖于被拆出的内部变量，请改用显式「析 … 归」",
                                ));
                            }
                            unshift(&iw, 2, 0, 0, self.sem.steps())
                                .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?
                        }
                    };
                    Ok((btm, bty))
                });
                sc.pop(2);
                let (body_tm, outer_ty) = bt_and_ty?;
                let m_tm = mk(Tm::Lam(
                    sty.clone(),
                    shift(&outer_ty, 1, 0, 0, self.sem.steps())
                        .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?,
                ));
                let zctx = zonked_ctx(mctx, sc);
                let saved_ctx = core::mem::replace(&mut sc.ctx, zctx);
                let pm = self.prepare_match(sc, &s_tm, &m_tm, pos);
                sc.ctx = saved_ctx;
                let (_, _, _, _, _, rec_ls) = pm?;
                let minor = wrap_lam(&[dom0, dom1], body_tm);
                let mut all = info.params;
                all.push(m_tm);
                all.push(minor);
                all.push(s_tm);
                Ok(UTm::from_tm(&apps(mk(Tm::Rec(info.gref, rec_ls)), &all)))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_eq_chain_bidir(
        &mut self,
        mctx: &mut MetaCtx,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        start: &GenTerm,
        steps: &[super::notation::EqStep],
        pos: usize,
    ) -> R<UTm> {
        let comb = self.eq_combinators(pos)?;
        let e0_u = self.lower_term_bidir(mctx, univs, self_ind, sc, start, None, pos)?;
        let ty_u = self.infer_utm(mctx, sc, &e0_u, pos)?;
        let sort_ul = self.sort_of_utm(mctx, sc, &ty_u, pos)?;
        let sort_lvl = mctx
            .zonk_level(&sort_ul)
            .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;
        let e0_tm = mctx
            .zonk_tm_at(&e0_u, sc.ctx.len())
            .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;
        let ty_tm = mctx
            .zonk_tm_at(&ty_u, sc.ctx.len())
            .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;

        let mut prev_u = e0_u.clone();
        let mut prev_tm = e0_tm.clone();
        let mut acc_tm: Option<T> = None;

        for st in steps {
            let rhs_u = self.lower_term_bidir(mctx, univs, self_ind, sc, &st.rhs, Some(&ty_u), pos)?;
            let rhs_tm = mctx
                .zonk_tm_at(&rhs_u, sc.ctx.len())
                .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;

            let step_pf_tm = match &st.justification {
                EqJustification::DefEq => {
                    mctx.unify_tm(&mut self.sem, &sc.ctx, &prev_u, &rhs_u).map_err(|e| {
                        GeneralError::new(
                            "E-GEN-EQCHAIN",
                            pos,
                            format!("步证定义相等/`由 展` 失败: {}", e.msg),
                        )
                    })?;
                    apps(
                        mk(Tm::Ctor(comb.eq, 0, vec![sort_lvl.clone()].into())),
                        &[ty_tm.clone(), prev_tm.clone()],
                    )
                }
                EqJustification::Proof(pf) => {
                    let step_eq_u = UTm::apps(
                        UTm::Const(comb.eq, vec![ULevel::from_level(&sort_lvl)]),
                        &[ty_u.clone(), prev_u.clone(), rhs_u.clone()],
                    );
                    let pf_u =
                        self.lower_term_bidir(mctx, univs, self_ind, sc, pf, Some(&step_eq_u), pos)?;
                    mctx.zonk_tm_at(&pf_u, sc.ctx.len())
                        .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?
                }
                EqJustification::SymProof(pf) => {
                    let rev_eq_u = UTm::apps(
                        UTm::Const(comb.eq, vec![ULevel::from_level(&sort_lvl)]),
                        &[ty_u.clone(), rhs_u.clone(), prev_u.clone()],
                    );
                    let pf_u =
                        self.lower_term_bidir(mctx, univs, self_ind, sc, pf, Some(&rev_eq_u), pos)?;
                    let pf_tm = mctx
                        .zonk_tm_at(&pf_u, sc.ctx.len())
                        .map_err(|e| GeneralError::new("E-GEN-EQCHAIN", pos, e.msg))?;
                    apps(
                        mk(Tm::Const(comb.eq_symm, vec![sort_lvl.clone()].into())),
                        &[ty_tm.clone(), rhs_tm.clone(), prev_tm.clone(), pf_tm],
                    )
                }
                EqJustification::Rewrite { eq, reverse } => {
                    let eq_u = self.lower_term_bidir(mctx, univs, self_ind, sc, eq, None, pos)?;
                    let eq_tm = mctx
                        .zonk_tm_at(&eq_u, sc.ctx.len())
                        .map_err(|e| GeneralError::new("E-GEN-REWRITE", pos, e.msg))?;
                    let zctx = zonked_ctx(mctx, sc);
                    let sol = plan_rewrite(
                        &mut self.sem,
                        &zctx,
                        comb.eq,
                        &prev_tm,
                        &rhs_tm,
                        &eq_tm,
                        *reverse,
                        comb,
                    )
                    .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
                    sol.proof_tm
                }
            };

            match acc_tm {
                None => {
                    let eq_ty_tm = apps(
                        mk(Tm::Const(comb.eq, vec![sort_lvl.clone()].into())),
                        &[ty_tm.clone(), e0_tm.clone(), rhs_tm.clone()],
                    );
                    acc_tm = Some(mk(Tm::Let(eq_ty_tm, step_pf_tm, mk(Tm::Var(0)))));
                }
                Some(prev_acc) => {
                    let trans_head = self.resolve("同传").ok_or_else(|| {
                        GeneralError::new("E-GEN-EQCHAIN", pos, "步证需要「同传」(eq_trans) 在作用域内")
                    })?;
                    let trans_tm = self.build_target(
                        "同传",
                        trans_head,
                        Some(vec![sort_lvl.clone()]),
                        pos,
                    )?;
                    acc_tm = Some(apps(
                        trans_tm,
                        &[
                            ty_tm.clone(),
                            e0_tm.clone(),
                            prev_tm.clone(),
                            rhs_tm.clone(),
                            prev_acc,
                            step_pf_tm,
                        ],
                    ));
                }
            }
            prev_u = rhs_u;
            prev_tm = rhs_tm;
        }
        Ok(UTm::from_tm(&acc_tm.unwrap()))
    }

    /// Match a bootstrap equality combinator living in the same unit as `同`.
    fn eq_sugar_target(&mut self, name: &str, expected_univs: usize) -> Option<LocalTarget> {
        if self.local_names.contains_key(name) {
            return None;
        }
        let eq_face = match self.resolve("同")? {
            LocalTarget::Item(GRef::Ext(f, _)) => f,
            _ => return None,
        };
        let tg = self.resolve(name)?;
        let (face, item, is_ctor) = match tg {
            LocalTarget::Item(GRef::Ext(f, i)) => (f, i, false),
            LocalTarget::Ctor(GRef::Ext(f, i), _) => (f, i, true),
            _ => return None,
        };
        if face != eq_face {
            return None;
        }
        let univ_count = if is_ctor {
            self.sem.ind(GRef::Ext(face, item)).ok()?.univ
        } else {
            self.sem.item(GRef::Ext(face, item)).ok()?.univ
        };
        if univ_count == expected_univs {
            Some(tg)
        } else {
            None
        }
    }

    /// Infer `(u, A, a, b)` from the type of an equality proof term `h : (@ 同 u) A a b`.
    fn extract_eq_args(
        &mut self,
        sc: &mut LowerScope,
        h_tm: &T,
        combinator: &str,
        pos: usize,
    ) -> R<(Level, T, T, T)> {
        let eq_g = match self.resolve("同") {
            Some(LocalTarget::Item(g)) => g,
            _ => {
                return Err(GeneralError::new(
                    "E-GEN-EQSUGAR",
                    pos,
                    format!("「{}」需要「同」(Eq) 在作用域内", combinator),
                ));
            }
        };
        let h_ty = self
            .sem
            .infer(&mut sc.ctx, h_tm, 0)
            .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("{}推断等式类型失败: {m}", combinator)))?;
        let w = self
            .sem
            .whnf(&sc.ctx, &h_ty)
            .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("{}归约等式类型失败: {m}", combinator)))?;
        let (head, sp) = spine(&w);
        match (&*head, sp.as_slice()) {
            (Tm::Const(g, ls), [a_ty, lhs, rhs]) if *g == eq_g && ls.len() == 1 => {
                Ok((ls[0].clone(), a_ty.clone(), lhs.clone(), rhs.clone()))
            }
            _ => Err(GeneralError::new(
                "E-GEN-EQSUGAR",
                pos,
                format!("「{}」期望等式证明项 `(@ 同 u) A a b`", combinator),
            )),
        }
    }

    /// `Sem`-backed sugar for standard equality combinators:
    /// - `同反(e)`       -> `(@ 同反 u) T e`
    /// - `同对(h)`       -> `(@ 同对 u) T a b h`
    /// - `同传(h1, h2)`  -> `(@ 同传 u) T a b c h1 h2`
    /// - `同映(f, h)`    -> `(@ 同映 u v) A B f a b h`
    /// - `同延(P, h, pa)` -> `(@ 同延 u) A P a b h pa`
    ///
    /// Explicit `(@ 同映 ...)` uses `GenTerm::Inst`, never `GenTerm::Ident`, so it
    /// is never intercepted here.
    fn try_lower_eq_sugar(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        name: &str,
        args: &[GenTerm],
        pos: usize,
    ) -> R<Option<(Term, T)>> {
        match (name, args) {
            ("同反", [e]) => {
                let Some(tg) = self.eq_sugar_target("同反", 1) else {
                    return Ok(None);
                };
                let (e_ast, e_tm) = self.lower_term(univs, self_ind, sc, e, pos)?;
                let ty_tm = self
                    .sem
                    .infer(&mut sc.ctx, &e_tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("同反推断类型失败: {m}")))?;
                let u_lv = self
                    .sem
                    .sort_of(&mut sc.ctx, &ty_tm)
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("同反推断宇宙阶失败: {m}")))?;
                let ty_ast = self.tm_to_ast(&ty_tm, &sc.names, univs, pos)?;
                let u_ast = level_to_ast(&u_lv, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err.msg))?;
                let head_tm = self.build_target("同反", tg, Some(vec![u_lv]), pos)?;
                Ok(Some((
                    Term::App {
                        head: Box::new(Term::Inst {
                            name: String::from("同反"),
                            levels: vec![u_ast],
                        }),
                        args: vec![ty_ast, e_ast],
                    },
                    apps(head_tm, &[ty_tm, e_tm]),
                )))
            }
            ("同对", [h]) => {
                let Some(tg) = self.eq_sugar_target("同对", 1) else {
                    return Ok(None);
                };
                let (h_ast, h_tm) = self.lower_term(univs, self_ind, sc, h, pos)?;
                let (u_lv, a_tm, lhs_tm, rhs_tm) = self.extract_eq_args(sc, &h_tm, "同对", pos)?;
                let u_ast = level_to_ast(&u_lv, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err.msg))?;
                let a_ast = self.tm_to_ast(&a_tm, &sc.names, univs, pos)?;
                let lhs_ast = self.tm_to_ast(&lhs_tm, &sc.names, univs, pos)?;
                let rhs_ast = self.tm_to_ast(&rhs_tm, &sc.names, univs, pos)?;
                let head_tm = self.build_target("同对", tg, Some(vec![u_lv]), pos)?;
                Ok(Some((
                    Term::App {
                        head: Box::new(Term::Inst {
                            name: String::from("同对"),
                            levels: vec![u_ast],
                        }),
                        args: vec![a_ast, lhs_ast, rhs_ast, h_ast],
                    },
                    apps(head_tm, &[a_tm, lhs_tm, rhs_tm, h_tm]),
                )))
            }
            ("同传", [h1, h2]) => {
                let Some(tg) = self.eq_sugar_target("同传", 1) else {
                    return Ok(None);
                };
                let (h1_ast, h1_tm) = self.lower_term(univs, self_ind, sc, h1, pos)?;
                let (h2_ast, h2_tm) = self.lower_term(univs, self_ind, sc, h2, pos)?;
                let (u1, a_tm, lhs_tm, mid_tm) = self.extract_eq_args(sc, &h1_tm, "同传", pos)?;
                let (_u2, _a2_tm, _mid2_tm, rhs_tm) = self.extract_eq_args(sc, &h2_tm, "同传", pos)?;
                let u_ast = level_to_ast(&u1, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err.msg))?;
                let a_ast = self.tm_to_ast(&a_tm, &sc.names, univs, pos)?;
                let lhs_ast = self.tm_to_ast(&lhs_tm, &sc.names, univs, pos)?;
                let mid_ast = self.tm_to_ast(&mid_tm, &sc.names, univs, pos)?;
                let rhs_ast = self.tm_to_ast(&rhs_tm, &sc.names, univs, pos)?;
                let head_tm = self.build_target("同传", tg, Some(vec![u1]), pos)?;
                Ok(Some((
                    Term::App {
                        head: Box::new(Term::Inst {
                            name: String::from("同传"),
                            levels: vec![u_ast],
                        }),
                        args: vec![a_ast, lhs_ast, mid_ast, rhs_ast, h1_ast, h2_ast],
                    },
                    apps(head_tm, &[a_tm, lhs_tm, mid_tm, rhs_tm, h1_tm, h2_tm]),
                )))
            }
            ("同映", [f, h]) => {
                let Some(tg) = self.eq_sugar_target("同映", 2) else {
                    return Ok(None);
                };
                let (f_ast, f_tm) = self.lower_term(univs, self_ind, sc, f, pos)?;
                let (h_ast, h_tm) = self.lower_term(univs, self_ind, sc, h, pos)?;
                let (u_lv, a_tm, lhs_tm, rhs_tm) = self.extract_eq_args(sc, &h_tm, "同映", pos)?;
                let f_ty = self
                    .sem
                    .infer(&mut sc.ctx, &f_tm, 0)
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("同映推断函数类型失败: {m}")))?;
                let f_whnf = self
                    .sem
                    .whnf(&sc.ctx, &f_ty)
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("同映归约函数类型失败: {m}")))?;
                let Tm::Pi(_dom, cod) = &*f_whnf else {
                    return Err(GeneralError::new("E-GEN-EQSUGAR", pos, "「同映」首参须为函数 `A → B`"));
                };
                if has_var(cod, 0, 0, self.sem.steps())
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, m))?
                {
                    return Err(GeneralError::new(
                        "E-GEN-EQSUGAR",
                        pos,
                        "「同映」仅适用于非依赖函数 `A → B`；依赖映射请改用显式 `(@ 同延 ...)`",
                    ));
                }
                let b_tm = unshift(cod, 1, 0, 0, self.sem.steps())
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, m))?;
                let v_lv = self
                    .sem
                    .sort_of(&mut sc.ctx, &b_tm)
                    .map_err(|m| GeneralError::new("E-GEN-EQSUGAR", pos, format!("同映推断值域宇宙阶失败: {m}")))?;
                let u_ast = level_to_ast(&u_lv, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err.msg))?;
                let v_ast = level_to_ast(&v_lv, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err.msg))?;
                let a_ast = self.tm_to_ast(&a_tm, &sc.names, univs, pos)?;
                let b_ast = self.tm_to_ast(&b_tm, &sc.names, univs, pos)?;
                let lhs_ast = self.tm_to_ast(&lhs_tm, &sc.names, univs, pos)?;
                let rhs_ast = self.tm_to_ast(&rhs_tm, &sc.names, univs, pos)?;
                let head_tm = self.build_target("同映", tg, Some(vec![u_lv, v_lv]), pos)?;
                Ok(Some((
                    Term::App {
                        head: Box::new(Term::Inst {
                            name: String::from("同映"),
                            levels: vec![u_ast, v_ast],
                        }),
                        args: vec![a_ast, b_ast, f_ast, lhs_ast, rhs_ast, h_ast],
                    },
                    apps(head_tm, &[a_tm, b_tm, f_tm, lhs_tm, rhs_tm, h_tm]),
                )))
            }
            ("同延", [pred, h, pa]) => {
                let Some(tg) = self.eq_sugar_target("同延", 1) else {
                    return Ok(None);
                };
                let (pred_ast, pred_tm) = self.lower_term(univs, self_ind, sc, pred, pos)?;
                let (h_ast, h_tm) = self.lower_term(univs, self_ind, sc, h, pos)?;
                let (pa_ast, pa_tm) = self.lower_term(univs, self_ind, sc, pa, pos)?;
                let (u_lv, a_tm, lhs_tm, rhs_tm) = self.extract_eq_args(sc, &h_tm, "同延", pos)?;
                let u_ast = level_to_ast(&u_lv, univs)
                    .map_err(|err| GeneralError::new("E-GEN-EQSUGAR", pos, err.msg))?;
                let a_ast = self.tm_to_ast(&a_tm, &sc.names, univs, pos)?;
                let lhs_ast = self.tm_to_ast(&lhs_tm, &sc.names, univs, pos)?;
                let rhs_ast = self.tm_to_ast(&rhs_tm, &sc.names, univs, pos)?;
                let head_tm = self.build_target("同延", tg, Some(vec![u_lv]), pos)?;
                Ok(Some((
                    Term::App {
                        head: Box::new(Term::Inst {
                            name: String::from("同延"),
                            levels: vec![u_ast],
                        }),
                        args: vec![a_ast, pred_ast, lhs_ast, rhs_ast, h_ast, pa_ast],
                    },
                    apps(head_tm, &[a_tm, pred_tm, lhs_tm, rhs_tm, h_tm, pa_tm]),
                )))
            }
            _ => Ok(None),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_unpack(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        scrutinee: &GenTerm,
        binders: &[String],
        body: &GenTerm,
        pos: usize,
    ) -> R<(Term, T)> {
        if binders.is_empty() {
            return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解至少需要一个绑定名"));
        }
        if binders.len() != 2 {
            let mut mctx = MetaCtx::new();
            let out_u = self.lower_unpack_bidir(
                &mut mctx, univs, self_ind, sc, scrutinee, binders, body, None, pos,
            )?;
            let out_tm = mctx
                .zonk_tm_at(&out_u, sc.ctx.len())
                .map_err(|e| GeneralError::new(e.code, pos, e.msg))?;
            let out_ast = self.tm_to_ast(&out_tm, &sc.names, univs, pos)?;
            return Ok((out_ast, out_tm));
        }
        let (sa, s_tm) = self.lower_term(univs, self_ind, sc, scrutinee, pos)?;
        let sty = self
            .sem
            .infer(&mut sc.ctx, &s_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解对象推断类型失败: {e}")))?;
        let sw = self
            .sem
            .whnf(&sc.ctx, &sty)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
        let (h, sargs) = spine(&sw);
        let Tm::Const(g, ls) = &*h else {
            return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解对象不是归纳类型"));
        };
        let (g, ls) = (*g, ls.clone());
        let info = self
            .sem
            .ind(g)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
        if info.ctors.len() != 1 || info.ctors[0].fields != 2 || !info.ctors[0].rec.is_empty() {
            return Err(GeneralError::new(
                "E-GEN-UNPACK",
                pos,
                "「拆 … 得 (a, b)」仅适用于单构造子、双字段、非递归的归纳类型（如 合/有/积）",
            ));
        }
        let p = info.params;
        if sargs.len() != p + info.indices || info.indices != 0 {
            return Err(GeneralError::new(
                "E-GEN-UNPACK",
                pos,
                "「拆 … 得」暂不支持带索引的归纳类型，请改用显式「析 … 归」",
            ));
        }
        let params_tm = sargs[..p].to_vec();
        let ctor_name = self.resolve_gref_name(g, Some(0), false, pos)?;

        let mut cur = self
            .sem
            .ctor_type(g, 0, &ls)
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
        for pa in &params_tm {
            let cw = self
                .sem
                .whnf(&sc.ctx, &cur)
                .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
            let Tm::Pi(_, b) = &*cw else {
                return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解构造子参数缺失"));
            };
            cur = crate::tm::inst(b, pa, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
        }
        let b0_name = sc.var(&binders[0]);
        let (b1_name, inner_res) = if binders.len() == 2 {
            let cw0 = self.sem.whnf(&sc.ctx, &cur).map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
            let Tm::Pi(dom0, b0) = &*cw0 else {
                return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解构造子缺少首字段"));
            };
            let dom0 = dom0.clone();
            sc.enter(&b0_name, dom0.clone(), None);
            let cw1 = self.sem.whnf(&sc.ctx, b0).map_err(|e| {
                sc.pop(1);
                GeneralError::new("E-GEN-UNPACK", pos, e)
            })?;
            let Tm::Pi(dom1, _) = &*cw1 else {
                sc.pop(1);
                return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解构造子缺少次字段"));
            };
            let dom1 = dom1.clone();
            let b1_n = sc.push(&binders[1], dom1.clone());
            let r = self.lower_term(univs, self_ind, sc, body, pos);
            let b_ty_res = r.and_then(|(ba, bt)| {
                let bty = self
                    .sem
                    .infer(&mut sc.ctx, &bt, 0)
                    .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解体推断类型失败: {e}")))?;
                let bty = self.sem.whnf(&sc.ctx, &bty).unwrap_or(bty);
                Ok((ba, bt, bty, dom0, dom1))
            });
            sc.pop(2);
            (b1_n, b_ty_res)
        } else {
            let cw0 = self.sem.whnf(&sc.ctx, &cur).map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
            let Tm::Pi(dom0, b0) = &*cw0 else {
                return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解构造子缺少首字段"));
            };
            let dom0 = dom0.clone();
            sc.enter(&b0_name, dom0.clone(), None);
            let cw1 = self.sem.whnf(&sc.ctx, b0).map_err(|e| {
                sc.pop(1);
                GeneralError::new("E-GEN-UNPACK", pos, e)
            })?;
            let Tm::Pi(dom1, _) = &*cw1 else {
                sc.pop(1);
                return Err(GeneralError::new("E-GEN-UNPACK", pos, "拆解构造子缺少次字段"));
            };
            let dom1 = dom1.clone();
            let tmp_name = own_var(&sc.names);
            sc.enter(&tmp_name, dom1.clone(), None);
            let next_scrut = GenTerm::Ident(tmp_name.clone());
            let r = self.lower_unpack(univs, self_ind, sc, &next_scrut, &binders[1..], body, pos);
            let b_ty_res = r.and_then(|(ba, bt)| {
                let bty = self
                    .sem
                    .infer(&mut sc.ctx, &bt, 0)
                    .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, format!("拆解体推断类型失败: {e}")))?;
                let bty = self.sem.whnf(&sc.ctx, &bty).unwrap_or(bty);
                Ok((ba, bt, bty, dom0, dom1))
            });
            sc.pop(2);
            (tmp_name, b_ty_res)
        };
        let (body_ast, body_tm, inner_ty, dom0, dom1) = inner_res?;

        // Check non-dependency of the motive return type on the two unpacked binders!
        if has_var(&inner_ty, 0, 0, self.sem.steps()).unwrap_or(true)
            || has_var(&inner_ty, 1, 0, self.sem.steps()).unwrap_or(true)
        {
            return Err(GeneralError::new(
                "E-GEN-UNPACK",
                pos,
                format!(
                    "拆解结果的结论类型依赖于被拆出的内部变量 ({} / {})，请改用显式「析 … 归」给出依赖动机",
                    said(&b0_name), said(&b1_name)
                ),
            ));
        }
        let outer_ty = unshift(&inner_ty, 2, 0, 0, self.sem.steps())
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?;
        let sty_ast = self.tm_to_ast(&sty, &sc.names, univs, pos)?;
        let outer_ty_ast = self.tm_to_ast(&outer_ty, &sc.names, univs, pos)?;

        let motive_ast = Term::Fun {
            binders: vec![Binder { name: String::new(), ty: sty_ast }],
            body: Box::new(outer_ty_ast),
        };
        let m_tm = mk(Tm::Lam(sty.clone(), shift(&outer_ty, 1, 0, 0, self.sem.steps())
            .map_err(|e| GeneralError::new("E-GEN-UNPACK", pos, e))?));

        // Build `rec params m_tm (λ b0 b1 => body_tm) s_tm` using `prepare_match`.
        let (_, _, _, _, _, rec_ls) = self.prepare_match(sc, &s_tm, &m_tm, pos)?;
        let minor = wrap_lam(&[dom0, dom1], body_tm);
        let mut all = params_tm;
        all.push(m_tm);
        all.push(minor);
        all.push(s_tm);
        let rec_tm = apps(mk(Tm::Rec(g, rec_ls)), &all);

        let match_ast = Term::Match {
            scrutinee: Box::new(sa),
            motive: Box::new(motive_ast),
            arms: vec![Arm {
                ctor: ctor_name,
                binders: vec![b0_name, b1_name],
                body: body_ast,
            }],
        };
        Ok((match_ast, rec_tm))
    }

    fn ast_to_tm(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        t: &Term,
    ) -> R<T> {
        match t {
            Term::Prop => Ok(mk(Tm::Sort(Level::Zero))),
            Term::Type(l) => Ok(mk(Tm::Sort(Level::succ(self.eval_level_ast(univs, l, 0)?)))),
            Term::Sort(l) => Ok(mk(Tm::Sort(self.eval_level_ast(univs, l, 0)?))),
            Term::Ident(n) => match sc.names.iter().rev().position(|v| v == n) {
                Some(i) => Ok(mk(Tm::Var(i as u32))),
                None => self.lower_word(self_ind, n, 0),
            },
            Term::Inst { name, levels } => {
                if self_ind.is_some_and(|s| s.is(name)) {
                    return Ok(mk(Tm::SelfInd));
                }
                let lvs = levels
                    .iter()
                    .map(|l| self.eval_level_ast(univs, l, 0))
                    .collect::<R<Vec<_>>>()?;
                let Some(tg) = self.resolve(name) else {
                    return Err(GeneralError::new("E-GEN-UNBOUND", 0, format!("未绑定名称「{}」", name)));
                };
                self.build_target(name, tg, Some(lvs), 0)
            }
            Term::Arrow { doms, cod } => {
                let mut ds = Vec::with_capacity(doms.len());
                for d in doms {
                    let dt = self.ast_to_tm(univs, self_ind, sc, d)?;
                    sc.push("", dt.clone());
                    ds.push(dt);
                }
                let c = self.ast_to_tm(univs, self_ind, sc, cod);
                sc.pop(ds.len());
                Ok(wrap_pi(&ds, c?))
            }
            Term::Forall { binders, body } | Term::Fun { binders, body } => {
                let is_pi = matches!(t, Term::Forall { .. });
                let mut ds = Vec::with_capacity(binders.len());
                for b in binders {
                    let dt = self.ast_to_tm(univs, self_ind, sc, &b.ty)?;
                    sc.enter(&b.name, dt.clone(), None);
                    ds.push(dt);
                }
                let b = self.ast_to_tm(univs, self_ind, sc, body);
                sc.pop(ds.len());
                Ok(if is_pi { wrap_pi(&ds, b?) } else { wrap_lam(&ds, b?) })
            }
            Term::App { head, args } => {
                let mut f = self.ast_to_tm(univs, self_ind, sc, head)?;
                for a in args {
                    let x = self.ast_to_tm(univs, self_ind, sc, a)?;
                    f = app(f, x);
                }
                Ok(f)
            }
            Term::Let { name, ty, val, body } => {
                let tt = self.ast_to_tm(univs, self_ind, sc, ty)?;
                let vt = self.ast_to_tm(univs, self_ind, sc, val)?;
                sc.enter(name, tt.clone(), Some(vt.clone()));
                let bt = self.ast_to_tm(univs, self_ind, sc, body);
                sc.pop(1);
                Ok(mk(Tm::Let(tt, vt, bt?)))
            }
            Term::Fix { name, ty, body } => {
                let tt = self.ast_to_tm(univs, self_ind, sc, ty)?;
                sc.enter(name, tt.clone(), None);
                let bt = self.ast_to_tm(univs, self_ind, sc, body);
                sc.pop(1);
                Ok(mk(Tm::Fix(tt, bt?)))
            }
            Term::Match { scrutinee, motive, arms } => {
                let s_tm = self.ast_to_tm(univs, self_ind, sc, scrutinee)?;
                let m_tm = self.ast_to_tm(univs, self_ind, sc, motive)?;
                self.lower_match_ast(univs, self_ind, sc, &s_tm, &m_tm, arms, 0)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_match_gen(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        s_tm: &T,
        m_tm: &T,
        arms: &[super::notation::GenArm],
        pos: usize,
    ) -> R<(Vec<Arm>, T)> {
        let (g, ls, info, params_tm, idx_tm, rec_ls) = self.prepare_match(sc, s_tm, m_tm, pos)?;
        let (p, nc) = (info.params, info.ctors.len());
        let mut by_ctor: Vec<Option<usize>> = vec![None; nc];
        for (idx, arm) in arms.iter().enumerate() {
            let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(&arm.ctor) else {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「{}」不是构造子", arm.ctor),
                ));
            };
            if cg != g {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「{}」不是被析归纳类型的构造子", arm.ctor),
                ));
            }
            if by_ctor[ci as usize].replace(idx).is_some() {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「析」中构造子「{}」重复分支", arm.ctor),
                ));
            }
        }
        let mut minors: Vec<Option<T>> = vec![None; nc];
        let mut ast_arms = Vec::with_capacity(arms.len());
        for (ci, maybe_idx) in by_ctor.iter().enumerate() {
            let Some(orig_idx) = maybe_idx else {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「析」缺少第 {} 个构造子分支", ci),
                ));
            };
            let arm = &arms[*orig_idx];
            let cs = &info.ctors[ci];
            let vars = sc.vars(&arm.binders);
            let doms = self.push_match_arm_binders(sc, g, ci as u16, &ls, &params_tm, m_tm, cs, p, &vars, pos)?;
            let res = self.lower_term(univs, self_ind, sc, &arm.body, pos);
            sc.pop(doms.len());
            let (ba, bt) = res?;
            minors[ci] = Some(wrap_lam(&doms, bt));
            ast_arms.push(Arm {
                ctor: arm.ctor.clone(),
                binders: vars,
                body: ba,
            });
        }
        let mut all = params_tm;
        all.push(m_tm.clone());
        for m in minors {
            all.push(m.unwrap());
        }
        all.extend(idx_tm);
        all.push(s_tm.clone());
        Ok((ast_arms, apps(mk(Tm::Rec(g, rec_ls)), &all)))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_match_ast(
        &mut self,
        univs: &[String],
        self_ind: Option<&DualName>,
        sc: &mut LowerScope,
        s_tm: &T,
        m_tm: &T,
        arms: &[Arm],
        pos: usize,
    ) -> R<T> {
        let (g, ls, info, params_tm, idx_tm, rec_ls) = self.prepare_match(sc, s_tm, m_tm, pos)?;
        let (p, nc) = (info.params, info.ctors.len());
        let mut by_ctor: Vec<Option<&Arm>> = vec![None; nc];
        for arm in arms {
            let Some(LocalTarget::Ctor(cg, ci)) = self.resolve(&arm.ctor) else {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「{}」不是构造子", arm.ctor),
                ));
            };
            if cg != g {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「{}」不是被析归纳类型的构造子", arm.ctor),
                ));
            }
            if by_ctor[ci as usize].replace(arm).is_some() {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    format!("「析」中构造子「{}」重复分支", arm.ctor),
                ));
            }
        }
        let mut minors = Vec::with_capacity(nc);
        for (ci, arm_opt) in by_ctor.iter().enumerate() {
            let arm = arm_opt.ok_or_else(|| {
                GeneralError::new("E-GEN-MATCH", pos, format!("「析」缺少第 {} 个构造子分支", ci))
            })?;
            let cs = &info.ctors[ci];
            let doms = self.push_match_arm_binders(sc, g, ci as u16, &ls, &params_tm, m_tm, cs, p, &arm.binders, pos)?;
            let res = self.ast_to_tm(univs, self_ind, sc, &arm.body);
            sc.pop(doms.len());
            let bt = res?;
            minors.push(wrap_lam(&doms, bt));
        }
        let mut all = params_tm;
        all.push(m_tm.clone());
        all.extend(minors);
        all.extend(idx_tm);
        all.push(s_tm.clone());
        Ok(apps(mk(Tm::Rec(g, rec_ls)), &all))
    }

    fn prepare_match(
        &mut self,
        sc: &mut LowerScope,
        s_tm: &T,
        m_tm: &T,
        pos: usize,
    ) -> R<(GRef, Rc<[Level]>, Rc<crate::engine::IndSem>, Vec<T>, Vec<T>, Rc<[Level]>)> {
        let sty = self
            .sem
            .infer(&mut sc.ctx, s_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let w = self
            .sem
            .whnf(&sc.ctx, &sty)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let (h, sargs) = spine(&w);
        let Tm::Const(g, ls) = &*h else {
            return Err(GeneralError::new("E-GEN-MATCH", pos, "析之对象非归纳类型"));
        };
        let (g, ls) = (*g, ls.clone());
        let info = self
            .sem
            .ind(g)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let (p, m) = (info.params, info.indices);
        if sargs.len() != p + m {
            return Err(GeneralError::new("E-GEN-MATCH", pos, "析之对象类型未完全应用"));
        }
        let params_tm = sargs[..p].to_vec();
        let idx_tm = sargs[p..].to_vec();

        // Infer motive sort level: `Π indices, Π major, Sort lvl`.
        let mty = self
            .sem
            .infer(&mut sc.ctx, m_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let base = sc.ctx.len();
        let mut t = mty;
        let mut ok = true;
        for _ in 0..=m {
            let mw = self
                .sem
                .whnf(&sc.ctx, &t)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            match &*mw {
                Tm::Pi(a, b) => {
                    sc.ctx.push(Entry { ty: a.clone(), val: None });
                    t = b.clone();
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        let lvl_res = if ok { self.sem.whnf(&sc.ctx, &t) } else { Ok(t) };
        sc.ctx.truncate(base);
        let lvl_tm = lvl_res.map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        let lvl = match (ok, &*lvl_tm) {
            (true, Tm::Sort(l)) => l.clone(),
            _ => {
                return Err(GeneralError::new(
                    "E-GEN-MATCH",
                    pos,
                    "析之「归」(motive) 须为从索引及被析项映向某个界/理境的函数",
                ));
            }
        };
        let rec_ls: Rc<[Level]> = if info.large {
            let mut v = vec![lvl];
            v.extend(ls.iter().cloned());
            v.into()
        } else {
            ls.clone()
        };
        Ok((g, ls, info, params_tm, idx_tm, rec_ls))
    }

    #[allow(clippy::too_many_arguments)]
    fn push_match_arm_binders(
        &mut self,
        sc: &mut LowerScope,
        g: GRef,
        ci: u16,
        ls: &[Level],
        params_tm: &[T],
        m_tm: &T,
        cs: &crate::engine::CtorSem,
        p: usize,
        binders: &[String],
        pos: usize,
    ) -> R<Vec<T>> {
        let nf = cs.fields;
        let nr = cs.rec.len();
        if binders.len() != nf + nr {
            return Err(GeneralError::new(
                "E-GEN-MATCH",
                pos,
                format!(
                    "「析」分支绑定了 {} 个名字，实际需要 {} 个字段与 {} 个归纳假设",
                    binders.len(),
                    nf,
                    nr
                ),
            ));
        }
        let mut cur = self
            .sem
            .ctor_type(g, ci, ls)
            .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        for pa in params_tm {
            let cw = self
                .sem
                .whnf(&sc.ctx, &cur)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let Tm::Pi(_, b) = &*cw else {
                return Err(GeneralError::new("E-GEN-MATCH", pos, "构造子参数缺失"));
            };
            cur = crate::tm::inst(b, pa, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
        }
        let mut doms = Vec::with_capacity(nf + nr);
        for f in 0..nf {
            let cw = self
                .sem
                .whnf(&sc.ctx, &cur)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let Tm::Pi(a, b) = &*cw else {
                return Err(GeneralError::new("E-GEN-MATCH", pos, "构造子字段缺失"));
            };
            doms.push(a.clone());
            sc.enter(&binders[f], a.clone(), None);
            cur = b.clone();
        }
        for (r, &(j, k)) in cs.rec.iter().enumerate() {
            let lift = (nf - j + r) as u32;
            let fty = shift(&doms[j], lift, 0, 0, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let (bdoms, idx) = self
                .sem
                .field_telescope(&mut sc.ctx, &fty, k, p)
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            let k32 = k as u32;
            let mut target = shift(m_tm, (nf + r) as u32 + k32, 0, 0, self.sem.steps())
                .map_err(|e| GeneralError::new("E-GEN-MATCH", pos, e))?;
            target = apps(target, &idx);
            let mut fb = mk(Tm::Var((nf - 1 - j + r) as u32 + k32));
            for b in 0..k32 {
                fb = app(fb, mk(Tm::Var(k32 - 1 - b)));
            }
            let ih = wrap_pi(&bdoms, app(target, fb));
            doms.push(ih.clone());
            sc.enter(&binders[nf + r], ih, None);
        }
        Ok(doms)
    }

    /// Convert a kernel `T` back into a surface `Term` (supporting both external
    /// committed items and current-chapter local items).
    fn tm_to_ast(&mut self, t: &T, names: &[String], univs: &[String], pos: usize) -> R<Term> {
        let mut scope = names.to_vec();
        let mut steps = 0u64;
        self.tm_to_ast_d(t, &mut scope, univs, 0, &mut steps, pos)
    }

    fn resolve_gref_name(&self, g: GRef, ctor: Option<u16>, is_rec: bool, pos: usize) -> R<String> {
        let inames = match g {
            GRef::Local(i) => self
                .local_items
                .get(i as usize)
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, format!("本篇项 {} 缺失", i)))?,
            GRef::Ext(face, i) => self
                .table
                .item_names(face, ItemIdx(i))
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, format!("外部项 {} 缺失", i)))?,
        };
        if is_rec {
            inames
                .rec
                .as_ref()
                .map(|r| r.zh.clone())
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, "缺少归名"))
        } else if let Some(c) = ctor {
            inames
                .ctors
                .get(c as usize)
                .map(|cn| cn.name.zh.clone())
                .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, "构造子名缺失"))
        } else {
            Ok(inames.name.zh.clone())
        }
    }

    fn tm_to_ast_d(
        &mut self,
        t: &T,
        names: &mut Vec<String>,
        univs: &[String],
        d: u32,
        steps: &mut u64,
        pos: usize,
    ) -> R<Term> {
        let d = deeper(d).map_err(|m| GeneralError::new("E-GEN-DEPTH", pos, m))?;
        tick(steps).map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
        let ref_ast = |name: String, ls: &[Level]| -> R<Term> {
            if ls.is_empty() {
                Ok(Term::Ident(name))
            } else {
                let levels = ls
                    .iter()
                    .map(|l| level_to_ast(l, univs).map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg)))
                    .collect::<R<Vec<_>>>()?;
                Ok(Term::Inst { name, levels })
            }
        };
        Ok(match &**t {
            Tm::Sort(Level::Zero) => Term::Prop,
            Tm::Sort(Level::Succ(inner)) => Term::Type(
                level_to_ast(inner, univs).map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?,
            ),
            Tm::Sort(l) => Term::Sort(
                level_to_ast(l, univs).map_err(|e| GeneralError::new("E-GEN-OMIT", pos, e.msg))?,
            ),
            Tm::Var(i) => {
                let idx = names
                    .len()
                    .checked_sub(*i as usize + 1)
                    .ok_or_else(|| GeneralError::new("E-GEN-OMIT", pos, format!("变量索引 {} 越界", i)))?;
                Term::Ident(names[idx].clone())
            }
            Tm::Const(g, ls) => ref_ast(self.resolve_gref_name(*g, None, false, pos)?, ls)?,
            Tm::Ctor(g, c, ls) => ref_ast(self.resolve_gref_name(*g, Some(*c), false, pos)?, ls)?,
            Tm::Rec(g, ls) => ref_ast(self.resolve_gref_name(*g, None, true, pos)?, ls)?,
            Tm::SelfInd => return Err(GeneralError::new("E-GEN-OMIT", pos, "SelfInd 不可导出")),
            Tm::App(..) => {
                let (h, args) = spine(t);
                let head = Box::new(self.tm_to_ast_d(&h, names, univs, d, steps, pos)?);
                let args = args
                    .iter()
                    .map(|a| self.tm_to_ast_d(a, names, univs, d, steps, pos))
                    .collect::<R<Vec<_>>>()?;
                Term::App { head, args }
            }
            Tm::Pi(a, b) => {
                let dom = self.tm_to_ast_d(a, names, univs, d, steps, pos)?;
                let dep = has_var(b, 0, 0, steps).map_err(|m| GeneralError::new("E-GEN-OMIT", pos, m))?;
                if dep {
                    let bn = own_var(names);
                    names.push(bn.clone());
                    let body = self.tm_to_ast_d(b, names, univs, d, steps, pos);
                    names.pop();
                    Term::Forall { binders: vec![Binder { name: bn, ty: dom }], body: Box::new(body?) }
                } else {
                    names.push(String::new());
                    let cod = self.tm_to_ast_d(b, names, univs, d, steps, pos);
                    names.pop();
                    Term::Arrow { doms: vec![dom], cod: Box::new(cod?) }
                }
            }
            Tm::Lam(a, b) => {
                let dom = self.tm_to_ast_d(a, names, univs, d, steps, pos)?;
                let bn = own_var(names);
                names.push(bn.clone());
                let body = self.tm_to_ast_d(b, names, univs, d, steps, pos);
                names.pop();
                Term::Fun { binders: vec![Binder { name: bn, ty: dom }], body: Box::new(body?) }
            }
            Tm::Let(a, v, b) => {
                let ty = self.tm_to_ast_d(a, names, univs, d, steps, pos)?;
                let val = self.tm_to_ast_d(v, names, univs, d, steps, pos)?;
                let bn = own_var(names);
                names.push(bn.clone());
                let body = self.tm_to_ast_d(b, names, univs, d, steps, pos);
                names.pop();
                Term::Let { name: bn, ty: Box::new(ty), val: Box::new(val), body: Box::new(body?) }
            }
            Tm::Fix(a, b) => {
                let ty = self.tm_to_ast_d(a, names, univs, d, steps, pos)?;
                let bn = own_var(names);
                names.push(bn.clone());
                let body = self.tm_to_ast_d(b, names, univs, d, steps, pos);
                names.pop();
                Term::Fix { name: bn, ty: Box::new(ty), body: Box::new(body?) }
            }
        })
    }
}

/// A `改` that no `设` stands behind.
fn not_stated(what: &[(String, GenTerm)], pos: usize) -> GeneralError {
    let names: Vec<&str> = what.iter().map(|(n, _)| n.as_str()).collect();
    GeneralError::new(
        "E-GEN-CARRY",
        pos,
        format!("「改」只能改指立着的所设，此处没有立着「{}」；请先写「设 …」", names.join("、")),
    )
}

/// A variable the compiler itself binds under `names`, as it is written. (What
/// it declares for a check of its own likewise starts with `@`.)
fn own_var(names: &[String]) -> String {
    written("", names.len())
}

pub(crate) fn hex_32(bytes: &[u8; 32]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(DIGITS[(b >> 4) as usize] as char);
        out.push(DIGITS[(b & 15) as usize] as char);
    }
    out
}

pub(crate) fn fmt_ast_term(t: &Term) -> String {
    match t {
        Term::Prop => String::from("Prop"),
        Term::Type(l) => format!("(Type {:?})", l),
        Term::Sort(l) => format!("(Sort {:?})", l),
        Term::Ident(s) => said(s),
        Term::Inst { name, levels } => format!("(@ {} {:?})", name, levels),
        Term::Arrow { doms, cod } => {
            let mut ps: Vec<String> = doms.iter().map(fmt_ast_term).collect();
            ps.push(fmt_ast_term(cod));
            format!("({})", ps.join(" → "))
        }
        Term::Forall { binders, body } => {
            let bs: Vec<String> = binders.iter().map(|b| format!("({}:{})", said(&b.name), fmt_ast_term(&b.ty))).collect();
            format!("(∀ {}, {})", bs.join(" "), fmt_ast_term(body))
        }
        Term::Fun { binders, body } => {
            let bs: Vec<String> = binders.iter().map(|b| format!("({}:{})", said(&b.name), fmt_ast_term(&b.ty))).collect();
            format!("(λ {} => {})", bs.join(" "), fmt_ast_term(body))
        }
        Term::App { head, args } => {
            let mut ps = vec![fmt_ast_term(head)];
            ps.extend(args.iter().map(fmt_ast_term));
            format!("({})", ps.join(" "))
        }
        Term::Let { name, ty, val, body } => {
            format!("(let {}:{} := {} in {})", said(name), fmt_ast_term(ty), fmt_ast_term(val), fmt_ast_term(body))
        }
        Term::Match { scrutinee, .. } => format!("(match {} ...)", fmt_ast_term(scrutinee)),
        Term::Fix { name, .. } => format!("(fix {} ...)", name),
    }
}

fn unshift(t: &T, by: u32, cutoff: u32, d: u32, steps: &mut u64) -> Result<T, String> {
    let d = deeper(d)?;
    tick(steps)?;
    Ok(match &**t {
        Tm::Var(i) if *i >= cutoff => {
            if *i < cutoff + by {
                return Err(format!("unshift underflow: var {} < cutoff {} + by {}", i, cutoff, by));
            }
            mk(Tm::Var(i - by))
        }
        Tm::Var(_) | Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => t.clone(),
        Tm::App(f, a) => mk(Tm::App(
            unshift(f, by, cutoff, d, steps)?,
            unshift(a, by, cutoff, d, steps)?,
        )),
        Tm::Pi(a, b) => mk(Tm::Pi(
            unshift(a, by, cutoff, d, steps)?,
            unshift(b, by, cutoff + 1, d, steps)?,
        )),
        Tm::Lam(a, b) => mk(Tm::Lam(
            unshift(a, by, cutoff, d, steps)?,
            unshift(b, by, cutoff + 1, d, steps)?,
        )),
        Tm::Let(a, v, b) => mk(Tm::Let(
            unshift(a, by, cutoff, d, steps)?,
            unshift(v, by, cutoff, d, steps)?,
            unshift(b, by, cutoff + 1, d, steps)?,
        )),
        Tm::Fix(a, b) => mk(Tm::Fix(
            unshift(a, by, cutoff, d, steps)?,
            unshift(b, by, cutoff + 1, d, steps)?,
        )),
    })
}

/// Evaluate whether two admitted items `name_a` and `name_b` in `session` are:
/// - definitionally equal everywhere (kernel `Eq.refl`),
/// - propositionally equal everywhere (verified non-posited `proof_thm`),
/// - witnessed divergent on one of `sample_arg_lists`,
/// - unresolved (at an opaque/stuck sample or when no sample was given), or
/// - agreed on all tested sample inputs only (`tested_count >= 1`).
pub(crate) fn probe_definition_equivalence(
    session: &GeneralSession,
    name_a: &str,
    name_b: &str,
    proof_thm: Option<&str>,
    sample_arg_lists: &[Vec<&str>],
) -> R<super::bundle::DefinitionComparison> {
    let mut l = Lowerer::new(session.store().view(), session.table(), session.derived_rules(), session.implicits());
    let univ_a = l.resolve_item_univ_count(name_a, 0)?;
    let univ_b = l.resolve_item_univ_count(name_b, 0)?;
    if univ_a != univ_b {
        return Err(GeneralError::new(
            "E-GEN-CMP",
            0,
            format!(
                "待比较的两项「{}」与「{}」宇宙阶参数个数不匹配（{} vs {}）",
                name_a, name_b, univ_a, univ_b
            ),
        ));
    }
    let univs: Vec<String> = (0..univ_a).map(|i| format!("u{i}")).collect();
    let lvl_params: Vec<LevelAst> = univs.iter().map(|u| LevelAst::Param(u.clone())).collect();
    let sig_a = l.resolve_item_sig(name_a, 0)?;

    // Build universally quantified parameters matching `name_a`'s signature.
    let mut sc = LowerScope::default();
    let mut params = Vec::new();
    let mut cur = sig_a;
    while let Tm::Pi(dom, cod) = &*cur {
        let pname = own_var(&sc.names);
        let dom_ast = l.tm_to_ast(dom, &sc.names, &univs, 0)?;
        sc.enter(&pname, dom.clone(), None);
        params.push(Binder { name: pname, ty: dom_ast });
        cur = cod.clone();
    }

    let head_a = if univ_a > 0 {
        Term::Inst { name: String::from(name_a), levels: lvl_params.clone() }
    } else {
        Term::Ident(String::from(name_a))
    };
    let head_b = if univ_b > 0 {
        Term::Inst { name: String::from(name_b), levels: lvl_params.clone() }
    } else {
        Term::Ident(String::from(name_b))
    };
    let call_args: Vec<Term> = params.iter().map(|p| Term::Ident(p.name.clone())).collect();
    let lhs = if call_args.is_empty() {
        head_a.clone()
    } else {
        Term::App { head: Box::new(head_a.clone()), args: call_args.clone() }
    };
    let rhs = if call_args.is_empty() {
        head_b.clone()
    } else {
        Term::App { head: Box::new(head_b.clone()), args: call_args.clone() }
    };
    let lhs_tm = l.ast_to_tm(&univs, None, &mut sc, &lhs)?;
    let ret_ty_tm = l
        .sem
        .infer(&mut sc.ctx, &lhs_tm, 0)
        .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
    let ret_lvl = l
        .sem
        .sort_of(&mut sc.ctx, &ret_ty_tm)
        .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
    let ret_ty_ast = l.tm_to_ast(&ret_ty_tm, &sc.names, &univs, 0)?;
    let ret_lvl_ast = level_to_ast(&ret_lvl, &univs)
        .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e.msg))?;

    // 0. Verify both `name_a` and `name_b` actually type-check at the shared signature!
    let undecided = |e: String| GeneralError::new("E-GEN-CMP", 0, e);
    let same = |x: &Term, y: &Term| {
        session.kernel_def_eq_probe(&[], &univs, &params, &ret_lvl_ast, &ret_ty_ast, x, y).map_err(undecided)
    };
    if !same(&lhs, &lhs)? || !same(&rhs, &rhs)?
    {
        return Err(GeneralError::new(
            "E-GEN-CMP",
            0,
            format!("待比较的两项「{}」与「{}」签名类型不相容", name_a, name_b),
        ));
    }

    // 1. Check universal definitional equality via real `WenLiLaw` `Eq.refl` probe!
    if same(&lhs, &rhs)? {
        return Ok(super::bundle::DefinitionComparison {
            name_a: String::from(name_a),
            name_b: String::from(name_b),
            verdict: super::bundle::EquivalenceVerdict::DefinitionallyEquivalent,
        });
    }

    // 1b. If caller supplied a propositional equivalence proof theorem, verify that it
    // is a genuine proved (transitively non-Posited) theorem proving `∀ params, lhs = rhs` in `WenLiLaw`.
    if let Some(thm_name) = proof_thm {
        if let Some((face, item_idx)) = session.table().item_by_name(thm_name) {
            if let Some(ax) = session.find_posited_in_store_cone(face, item_idx) {
                let msg = if ax == thm_name {
                    format!("等价证明「{}」系无证公设（立），不得用于证明两项等价", thm_name)
                } else {
                    format!(
                        "等价证明「{}」传递依赖于无证公设（立）「{}」，不得用于证明两项等价",
                        thm_name, ax
                    )
                };
                return Err(GeneralError::new("E-GEN-CMP", 0, msg));
            }
        }
        let thm_univs = l.resolve_item_univ_count(thm_name, 0).map_err(|_| {
            GeneralError::new("E-GEN-CMP", 0, format!("未找到等价证明定理「{}」", thm_name))
        })?;
        if thm_univs != univ_a {
            return Err(GeneralError::new(
                "E-GEN-CMP",
                0,
                format!(
                    "等价证明「{}」的宇宙阶参数个数不匹配（需 {}，实为 {}）",
                    thm_name, univ_a, thm_univs
                ),
            ));
        }
        let thm_head = if thm_univs > 0 {
            Term::Inst { name: String::from(thm_name), levels: lvl_params.clone() }
        } else {
            Term::Ident(String::from(thm_name))
        };
        let thm_call = if call_args.is_empty() {
            thm_head
        } else {
            Term::App { head: Box::new(thm_head), args: call_args.clone() }
        };
        let eq_ty = Term::App {
            head: Box::new(Term::Inst { name: String::from("同"), levels: vec![ret_lvl_ast.clone()] }),
            args: vec![ret_ty_ast.clone(), lhs.clone(), rhs.clone()],
        };
        let probe_unit = UnitAst {
            id: String::from("__CMP_PROP_EQ__"),
            zh_label: String::from("辨同证"),
            en_label: String::from("CmpPropEq"),
            stratum: None,
            decls: vec![DeclAst {
                reach: Reach::In,
                role: Role::Lv,
                body: BodyKind::Hidden,
                name: DualName::new("@辨同核", "@cmp_prop_probe"),
                rec_name: None,
                univs: univs.clone(),
                walls: vec![WallTag::Li],
                params: params.clone(),
                ty: eq_ty,
                ctors: Vec::new(),
                value: Some(thm_call),
            }],
        };
        let elab = elaborate_unit(session.store().view(), session.table(), &probe_unit).map_err(|e| {
            GeneralError::new(
                "E-GEN-CMP",
                0,
                format!("等价证明「{}」无法应用于待比较的两项: {e}", thm_name),
            )
        })?;
        let mut fuel = Fuel::new(STEP_BUDGET);
        <WenLiLaw as Law<Xing>>::admit(&WenLiLaw, &session.store().view(), &elab.candidate, &mut fuel)
            .map_err(|e| {
                GeneralError::new(
                    "E-GEN-CMP",
                    0,
                    format!("等价证明「{}」未通过内核核验: {:?}", thm_name, e),
                )
            })?;
        return Ok(super::bundle::DefinitionComparison {
            name_a: String::from(name_a),
            name_b: String::from(name_b),
            verdict: super::bundle::EquivalenceVerdict::PropositionallyEquivalent {
                proof_theorem: String::from(thm_name),
            },
        });
    }

    // 2. Test concrete sample inputs:
    //    - Universe-polymorphic functions require concrete type arguments; skip only if empty.
    //    - Reject ill-typed samples with `Err(E-GEN-CMP)` (never conflate type errors with divergence!)
    //    - Only report `WitnessedDivergence` when WHNF separates distinct constructors;
    //      otherwise report `Unresolved` (preserving 定/悖/未 epistemic discipline).
    let mut tested = 0usize;
    let mut unresolved: Option<(String, String, String)> = None;
    let sample_univs: Vec<String> = Vec::new();
    for sample in sample_arg_lists {
        if univ_a > 0 {
            return Err(GeneralError::new(
                "E-GEN-CMP",
                0,
                "宇宙多态定义暂不支持按无阶样例试算；请改用 `compare_definitions_with_proof` 给出全称证明",
            ));
        }
        if sample.len() != params.len() {
            return Err(GeneralError::new(
                "E-GEN-CMP",
                0,
                format!("样例参数个数不符：需要 {} 个，实给 {} 个", params.len(), sample.len()),
            ));
        }
        let mut s_args = Vec::with_capacity(sample.len());
        let mut s_labels = Vec::with_capacity(sample.len());
        for &arg_src in sample {
            s_labels.push(String::from(arg_src));
            // Parse each sample argument using the session's active notations & precedence!
            let stmt_src = format!("定义 __sample_arg : 理境 := {}。", arg_src);
            let parsed = parse_statement(&stmt_src, 0, session.notations(), session.prec(), &session.known_words)?;
            let Stmt::Def { value: Some(gt), .. } = parsed else {
                return Err(GeneralError::new("E-GEN-CMP", 0, "样例参数解析失败"));
            };
            let mut empty_sc = LowerScope::default();
            let (ast, _) = l.lower_term(&sample_univs, None, &mut empty_sc, &gt, 0)?;
            s_args.push(ast);
        }
        let s_lhs = if s_args.is_empty() {
            Term::Ident(String::from(name_a))
        } else {
            Term::App { head: Box::new(Term::Ident(String::from(name_a))), args: s_args.clone() }
        };
        let s_rhs = if s_args.is_empty() {
            Term::Ident(String::from(name_b))
        } else {
            Term::App { head: Box::new(Term::Ident(String::from(name_b))), args: s_args }
        };
        let mut empty_sc = LowerScope::default();
        let sl_tm = l.ast_to_tm(&sample_univs, None, &mut empty_sc, &s_lhs)?;
        let sr_tm = l.ast_to_tm(&sample_univs, None, &mut empty_sc, &s_rhs)?;
        let sty = l
            .sem
            .infer(&mut empty_sc.ctx, &sl_tm, 0)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
        let slvl = l
            .sem
            .sort_of(&mut empty_sc.ctx, &sty)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e))?;
        let sty_ast = l.tm_to_ast(&sty, &empty_sc.names, &sample_univs, 0)?;
        let slvl_ast = level_to_ast(&slvl, &sample_univs)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, e.msg))?;

        // Validate that BOTH applications are individually well-typed in `WenLiLaw`!
        let same = |x: &Term, y: &Term| {
            session.kernel_def_eq_probe(&[], &sample_univs, &[], &slvl_ast, &sty_ast, x, y).map_err(undecided)
        };
        let lhs_ok = same(&s_lhs, &s_lhs)?;
        let rhs_ok = same(&s_rhs, &s_rhs)?;
        if !lhs_ok || !rhs_ok {
            return Err(GeneralError::new(
                "E-GEN-CMP",
                0,
                format!("样例 ({}) 类型不合法，无法送入内核比较", s_labels.join(", ")),
            ));
        }

        let agrees = same(&s_lhs, &s_rhs)?;
        if !agrees {
            let l_nf = l
                .sem
                .whnf(&empty_sc.ctx, &sl_tm)
                .and_then(|w| l.tm_to_ast(&w, &empty_sc.names, &sample_univs, 0).map_err(|e| e.msg))
                .map(|a| fmt_ast_term(&a))
                .unwrap_or_else(|_| fmt_ast_term(&s_lhs));
            let r_nf = l
                .sem
                .whnf(&empty_sc.ctx, &sr_tm)
                .and_then(|w| l.tm_to_ast(&w, &empty_sc.names, &sample_univs, 0).map_err(|e| e.msg))
                .map(|a| fmt_ast_term(&a))
                .unwrap_or_else(|_| fmt_ast_term(&s_rhs));
            if ctors_definitely_distinct(&mut l.sem, &empty_sc.ctx, &sl_tm, &sr_tm, 0) {
                return Ok(super::bundle::DefinitionComparison {
                    name_a: String::from(name_a),
                    name_b: String::from(name_b),
                    verdict: super::bundle::EquivalenceVerdict::WitnessedDivergence {
                        witness: s_labels.join(", "),
                        lhs_whnf: l_nf,
                        rhs_whnf: r_nf,
                    },
                });
            }
            if unresolved.is_none() {
                unresolved = Some((s_labels.join(", "), l_nf, r_nf));
            }
            continue;
        }
        tested += 1;
    }

    if let Some((sample, lhs_whnf, rhs_whnf)) = unresolved {
        return Ok(super::bundle::DefinitionComparison {
            name_a: String::from(name_a),
            name_b: String::from(name_b),
            verdict: super::bundle::EquivalenceVerdict::Unresolved {
                sample,
                lhs_whnf,
                rhs_whnf,
            },
        });
    }

    // Zero samples tested is NEVER "agreed on samples" — honestly report `Unresolved` (未)!
    if tested == 0 {
        return Ok(super::bundle::DefinitionComparison {
            name_a: String::from(name_a),
            name_b: String::from(name_b),
            verdict: super::bundle::EquivalenceVerdict::Unresolved {
                sample: String::from("<未提供样例>"),
                lhs_whnf: fmt_ast_term(&lhs),
                rhs_whnf: fmt_ast_term(&rhs),
            },
        });
    }

    Ok(super::bundle::DefinitionComparison {
        name_a: String::from(name_a),
        name_b: String::from(name_b),
        verdict: super::bundle::EquivalenceVerdict::AgreedOnSamplesOnly { tested_count: tested },
    })
}

/// Compile two genuinely independent documents into fresh sessions, compute their
/// bundle diff, admit both into a collision-free joint session using capture-avoiding
/// renaming (`甲__`/`乙__`, so BOTH authors may declare `倍`!), optionally admit a
/// bridging proof chapter, and execute G7 definition comparison.
pub(crate) fn run_compare_independent_authors(
    author_a_src: &str,
    author_b_src: &str,
    symbol_a: &str,
    symbol_b: &str,
    sample_arg_lists: &[Vec<&str>],
    equiv_proof_chapter: Option<(&str, &str)>,
) -> R<super::bundle::IndependentAuthorComparison> {
    let bundle_a = super::compile_document(author_a_src)?;
    let bundle_b = super::compile_document(author_b_src)?;
    let bundle_comparison = super::bundle::compare_bundles(&bundle_a, &bundle_b);

    let mut joint = GeneralSession::with_bootstrap()?;
    let bootstrap_names: BTreeSet<String> = joint.table.all_names().map(String::from).collect();
    // A library word keeps its name on the side that imported it; a word of the same
    // name that the other author declared is still that author's own.
    let given_a = joint.admit_recorded_library(&bundle_a.library_units, &bootstrap_names)?;
    let given_b = joint.admit_recorded_library(&bundle_b.library_units, &bootstrap_names)?;

    let (units_a, map_a) = load_and_rename_corpus(&bundle_a, "甲__", "authorA__", "A-", &given_a)?;
    let (units_b, map_b) = load_and_rename_corpus(&bundle_b, "乙__", "authorB__", "B-", &given_b)?;

    let mut fuel = Fuel::new(STEP_BUDGET);
    for u in units_a {
        let receipt = admit_unit(&mut joint.store, &mut joint.table, &u, &mut fuel)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, format!("并入甲稿单元「{}」失败: {e}", u.id)))?;
        record_unit_words(&mut joint.known_words, &u);
        push_admitted_chapter(&mut joint, u, receipt.face)?;
    }
    for u in units_b {
        let receipt = admit_unit(&mut joint.store, &mut joint.table, &u, &mut fuel)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, format!("并入乙稿单元「{}」失败: {e}", u.id)))?;
        record_unit_words(&mut joint.known_words, &u);
        push_admitted_chapter(&mut joint, u, receipt.face)?;
    }

    let locate = |map: &BTreeMap<String, String>, given: &BTreeSet<String>, symbol: &str, who: &str| {
        map.get(symbol)
            .cloned()
            .or_else(|| (given.contains(symbol) && !bootstrap_names.contains(symbol)).then(|| String::from(symbol)))
            .ok_or_else(|| GeneralError::new("E-GEN-CMP", 0, format!("{who}稿中未找到声明「{symbol}」")))
    };
    let mapped_a = locate(&map_a, &given_a, symbol_a, "甲")?;
    let mapped_b = locate(&map_b, &given_b, symbol_b, "乙")?;

    let proof_thm = if let Some((proof_src, thm_name)) = equiv_proof_chapter {
        joint.compile(proof_src)?;
        Some(thm_name)
    } else {
        None
    };

    let definition_comparison =
        probe_definition_equivalence(&joint, &mapped_a, &mapped_b, proof_thm, sample_arg_lists)?;

    Ok(super::bundle::IndependentAuthorComparison {
        bundle_a,
        bundle_b,
        bundle_comparison,
        definition_comparison,
    })
}

fn push_admitted_chapter(session: &mut GeneralSession, u: UnitAst, face: FaceId) -> R<()> {
    let zi = session
        .store
        .get(face)
        .ok_or_else(|| GeneralError::new("E-GEN-CMP", 0, "并入单元后无法读回"))?;
    let canonical_zh_wenz = zi_to_wenz(&session.table, zi, Skin::Zh)
        .map_err(|e| GeneralError::new("E-GEN-PRINT", 0, format!("无法印出中文 .wenz: {e}")))?;
    let canonical_en_wenz = zi_to_wenz(&session.table, zi, Skin::En)
        .map_err(|e| GeneralError::new("E-GEN-PRINT", 0, format!("无法印出英文 .wenz: {e}")))?;
    let root = zi.root();
    session.chapters.push(VerifiedChapter {
        id: u.id,
        zh_label: u.zh_label,
        en_label: u.en_label,
        face,
        root,
        face_hex: hex_32(&face.0),
        root_hex: hex_32(&root.0),
        wall_bits: zi.wall().bits(),
        stratum: zi.stratum(),
        canonical_zh_wenz,
        canonical_en_wenz,
        dual_edition_verified: true,
        readings: Vec::new(),
        fill_backs: Vec::new(),
        verbatim_chapter_source: String::new(),
        notations_after: session.notations.snapshot(),
        precedence_after: session.prec.snapshot(),
        implicits_after: session.implicits.clone(),
        imported_chapters: session.imported_chapters.clone(),
        stated: Vec::new(),
        carried: Vec::new(),
    });
    Ok(())
}

fn record_unit_words(words: &mut BTreeSet<String>, unit: &UnitAst) {
    words.extend(unit_words(unit).map(String::from));
}

/// Every name a unit declares, both editions, recursors and constructors included.
pub(crate) fn unit_words(unit: &UnitAst) -> impl Iterator<Item = &str> {
    unit.decls.iter().flat_map(|d| {
        core::iter::once(&d.name)
            .chain(d.rec_name.iter())
            .chain(d.ctors.iter().map(|c| &c.name))
            .flat_map(|n| [n.zh.as_str(), n.en.as_str()])
    })
}

fn load_and_rename_corpus(
    bundle: &GeneralBundle,
    zh_prefix: &str,
    en_prefix: &str,
    id_prefix: &str,
    bootstrap_names: &BTreeSet<String>,
) -> R<(Vec<UnitAst>, BTreeMap<String, String>)> {
    let mut parsed_units = Vec::new();
    let mut rename_map = BTreeMap::new();
    for ch in &bundle.chapters {
        let units = parse_wenz(&ch.canonical_zh_wenz, Skin::Zh)
            .map_err(|e| GeneralError::new("E-GEN-CMP", 0, format!("解析独立来稿失败: {e}")))?;
        for u in units {
            for d in &u.decls {
                if !bootstrap_names.contains(&d.name.zh) {
                    rename_map.insert(d.name.zh.clone(), format!("{zh_prefix}{}", d.name.zh));
                }
                if d.name.en != d.name.zh && !bootstrap_names.contains(&d.name.en) {
                    rename_map.insert(d.name.en.clone(), format!("{en_prefix}{}", d.name.en));
                }
                if let Some(r) = &d.rec_name {
                    if !bootstrap_names.contains(&r.zh) {
                        rename_map.insert(r.zh.clone(), format!("{zh_prefix}{}", r.zh));
                    }
                    if r.en != r.zh && !bootstrap_names.contains(&r.en) {
                        rename_map.insert(r.en.clone(), format!("{en_prefix}{}", r.en));
                    }
                }
                for c in &d.ctors {
                    if !bootstrap_names.contains(&c.name.zh) {
                        rename_map.insert(c.name.zh.clone(), format!("{zh_prefix}{}", c.name.zh));
                    }
                    if c.name.en != c.name.zh && !bootstrap_names.contains(&c.name.en) {
                        rename_map.insert(c.name.en.clone(), format!("{en_prefix}{}", c.name.en));
                    }
                }
            }
            parsed_units.push(u);
        }
    }
    let renamed = parsed_units
        .into_iter()
        .map(|u| rename_unit_ast(u, id_prefix, zh_prefix, en_prefix, &rename_map))
        .collect();
    Ok((renamed, rename_map))
}

fn rename_dual(d: DualName, zh_prefix: &str, en_prefix: &str, map: &BTreeMap<String, String>) -> DualName {
    DualName {
        zh: map.get(&d.zh).cloned().unwrap_or_else(|| format!("{zh_prefix}{}", d.zh)),
        en: map.get(&d.en).cloned().unwrap_or_else(|| format!("{en_prefix}{}", d.en)),
    }
}

fn rename_unit_ast(
    unit: UnitAst,
    id_prefix: &str,
    zh_prefix: &str,
    en_prefix: &str,
    map: &BTreeMap<String, String>,
) -> UnitAst {
    let decls = unit
        .decls
        .into_iter()
        .map(|d| {
            let mut bound = BTreeSet::new();
            let params = d
                .params
                .into_iter()
                .map(|b| {
                    let ty = rename_term_ast(b.ty, &bound, map);
                    bound.insert(b.name.clone());
                    Binder { name: b.name, ty }
                })
                .collect();
            let ty = rename_term_ast(d.ty, &bound, map);
            let ctors = d
                .ctors
                .into_iter()
                .map(|c| {
                    let mut cbound = bound.clone();
                    let fields = c
                        .fields
                        .into_iter()
                        .map(|f| {
                            let fty = rename_term_ast(f.ty, &cbound, map);
                            cbound.insert(f.name.clone());
                            Binder { name: f.name, ty: fty }
                        })
                        .collect();
                    let ret = rename_term_ast(c.ret, &cbound, map);
                    CtorAst { name: rename_dual(c.name, zh_prefix, en_prefix, map), fields, ret }
                })
                .collect();
            let value = d.value.map(|v| rename_term_ast(v, &bound, map));
            DeclAst {
                reach: d.reach,
                role: d.role,
                body: d.body,
                name: rename_dual(d.name, zh_prefix, en_prefix, map),
                rec_name: d.rec_name.map(|r| rename_dual(r, zh_prefix, en_prefix, map)),
                univs: d.univs,
                walls: d.walls,
                params,
                ty,
                ctors,
                value,
            }
        })
        .collect();
    UnitAst {
        id: format!("{id_prefix}{}", unit.id),
        zh_label: format!("{zh_prefix}{}", unit.zh_label),
        en_label: format!("{en_prefix}{}", unit.en_label),
        stratum: unit.stratum,
        decls,
    }
}

fn rename_term_ast(t: Term, bound: &BTreeSet<String>, map: &BTreeMap<String, String>) -> Term {
    match t {
        Term::Prop | Term::Type(_) | Term::Sort(_) => t,
        Term::Ident(s) => {
            if bound.contains(&s) {
                Term::Ident(s)
            } else {
                Term::Ident(map.get(&s).cloned().unwrap_or(s))
            }
        }
        Term::Inst { name, levels } => {
            let n = if bound.contains(&name) {
                name
            } else {
                map.get(&name).cloned().unwrap_or(name)
            };
            Term::Inst { name: n, levels }
        }
        Term::Arrow { doms, cod } => Term::Arrow {
            doms: doms.into_iter().map(|d| rename_term_ast(d, bound, map)).collect(),
            cod: Box::new(rename_term_ast(*cod, bound, map)),
        },
        Term::Forall { binders, body } => {
            let mut b2 = bound.clone();
            let new_bs = binders
                .into_iter()
                .map(|b| {
                    let ty = rename_term_ast(b.ty, &b2, map);
                    b2.insert(b.name.clone());
                    Binder { name: b.name, ty }
                })
                .collect();
            Term::Forall { binders: new_bs, body: Box::new(rename_term_ast(*body, &b2, map)) }
        }
        Term::Fun { binders, body } => {
            let mut b2 = bound.clone();
            let new_bs = binders
                .into_iter()
                .map(|b| {
                    let ty = rename_term_ast(b.ty, &b2, map);
                    b2.insert(b.name.clone());
                    Binder { name: b.name, ty }
                })
                .collect();
            Term::Fun { binders: new_bs, body: Box::new(rename_term_ast(*body, &b2, map)) }
        }
        Term::App { head, args } => Term::App {
            head: Box::new(rename_term_ast(*head, bound, map)),
            args: args.into_iter().map(|a| rename_term_ast(a, bound, map)).collect(),
        },
        Term::Let { name, ty, val, body } => {
            let ty = Box::new(rename_term_ast(*ty, bound, map));
            let val = Box::new(rename_term_ast(*val, bound, map));
            let mut b2 = bound.clone();
            b2.insert(name.clone());
            Term::Let { name, ty, val, body: Box::new(rename_term_ast(*body, &b2, map)) }
        }
        Term::Fix { name, ty, body } => {
            let ty = Box::new(rename_term_ast(*ty, bound, map));
            let mut b2 = bound.clone();
            b2.insert(name.clone());
            Term::Fix { name, ty, body: Box::new(rename_term_ast(*body, &b2, map)) }
        }
        Term::Match { scrutinee, motive, arms } => {
            let scrutinee = Box::new(rename_term_ast(*scrutinee, bound, map));
            let motive = Box::new(rename_term_ast(*motive, bound, map));
            let arms = arms
                .into_iter()
                .map(|a| {
                    let mut b2 = bound.clone();
                    for bn in &a.binders {
                        b2.insert(bn.clone());
                    }
                    let ctor = map.get(&a.ctor).cloned().unwrap_or(a.ctor);
                    Arm { ctor, binders: a.binders, body: rename_term_ast(a.body, &b2, map) }
                })
                .collect();
            Term::Match { scrutinee, motive, arms }
        }
    }
}

/// Recursively check whether two closed terms reduce via WHNF to distinct
/// constructors of the same **non-Prop** inductive type (genuine constructive
/// separation, respecting proof irrelevance for `Prop`-valued inductives).
fn ctors_definitely_distinct(
    sem: &mut Sem<'_>,
    ctx: &[Entry],
    a: &T,
    b: &T,
    depth: u32,
) -> bool {
    if depth >= 64 {
        return false;
    }
    if let Ok(ty_a) = sem.infer(&mut ctx.to_vec(), a, 0) {
        if let Ok(lvl) = sem.sort_of(&mut ctx.to_vec(), &ty_a) {
            if level_is_always_zero(&lvl, &mut Fuel::new(1 << 16)).unwrap_or(true) {
                return false;
            }
        }
    }
    let (Ok(wa), Ok(wb)) = (sem.whnf(ctx, a), sem.whnf(ctx, b)) else {
        return false;
    };
    let (ha, args_a) = spine(&wa);
    let (hb, args_b) = spine(&wb);
    match (&*ha, &*hb) {
        (Tm::Ctor(g1, c1, _), Tm::Ctor(g2, c2, _)) if g1 == g2 => {
            if c1 != c2 {
                return true;
            }
            if args_a.len() == args_b.len() {
                return args_a
                    .iter()
                    .zip(&args_b)
                    .any(|(x, y)| ctors_definitely_distinct(sem, ctx, x, y, depth + 1));
            }
            false
        }
        _ => false,
    }
}

fn find_prior_decl_idx(prior_decls: &[DeclAst], name: &str) -> Option<usize> {
    prior_decls.iter().position(|d| {
        d.name.is(name)
            || d.rec_name.as_ref().is_some_and(|r| r.is(name))
            || d.ctors.iter().any(|c| c.name.is(name))
    })
}

pub(crate) fn collect_decl_free_refs(d: &DeclAst, out: &mut BTreeSet<String>) {
    let mut bound = BTreeSet::new();
    for p in &d.params {
        collect_term_free_ast_refs(&p.ty, &bound, out);
        bound.insert(p.name.clone());
    }
    collect_term_free_ast_refs(&d.ty, &bound, out);
    for c in &d.ctors {
        let mut cbound = bound.clone();
        for f in &c.fields {
            collect_term_free_ast_refs(&f.ty, &cbound, out);
            cbound.insert(f.name.clone());
        }
        collect_term_free_ast_refs(&c.ret, &cbound, out);
    }
    if let Some(v) = &d.value {
        collect_term_free_ast_refs(v, &bound, out);
    }
}

pub(crate) fn collect_term_free_ast_refs(t: &Term, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match t {
        Term::Prop | Term::Type(_) | Term::Sort(_) => {}
        Term::Ident(s) | Term::Inst { name: s, .. } => {
            if !bound.contains(s) {
                out.insert(s.clone());
            }
        }
        Term::Arrow { doms, cod } => {
            for dm in doms {
                collect_term_free_ast_refs(dm, bound, out);
            }
            collect_term_free_ast_refs(cod, bound, out);
        }
        Term::Forall { binders, body } | Term::Fun { binders, body } => {
            let mut b2 = bound.clone();
            for b in binders {
                collect_term_free_ast_refs(&b.ty, &b2, out);
                b2.insert(b.name.clone());
            }
            collect_term_free_ast_refs(body, &b2, out);
        }
        Term::App { head, args } => {
            collect_term_free_ast_refs(head, bound, out);
            for a in args {
                collect_term_free_ast_refs(a, bound, out);
            }
        }
        Term::Let { name, ty, val, body } => {
            collect_term_free_ast_refs(ty, bound, out);
            collect_term_free_ast_refs(val, bound, out);
            let mut b2 = bound.clone();
            b2.insert(name.clone());
            collect_term_free_ast_refs(body, &b2, out);
        }
        Term::Fix { name, ty, body } => {
            collect_term_free_ast_refs(ty, bound, out);
            let mut b2 = bound.clone();
            b2.insert(name.clone());
            collect_term_free_ast_refs(body, &b2, out);
        }
        Term::Match { scrutinee, motive, arms } => {
            collect_term_free_ast_refs(scrutinee, bound, out);
            collect_term_free_ast_refs(motive, bound, out);
            for arm in arms {
                if !bound.contains(&arm.ctor) {
                    out.insert(arm.ctor.clone());
                }
                let mut b2 = bound.clone();
                for bn in &arm.binders {
                    b2.insert(bn.clone());
                }
                collect_term_free_ast_refs(&arm.body, &b2, out);
            }
        }
    }
}

/// Slots have no types until a call. For a registration-time *use* check only,
/// give the declared theorem and each slot distinct free variables. Preserve
/// lambda/let binding and visible helper applications so the proof walker can
/// eliminate dead arguments. Other surface constructs are neutral containers;
/// this projection is never submitted to the kernel or used as an expansion.
struct TemplateUsage<'a, 'v> {
    lowerer: &'a mut Lowerer<'v>,
    theorem: &'a DualName,
    params: &'a [String],
    bound: Vec<String>,
}

impl TemplateUsage<'_, '_> {
    fn check(&mut self, template: &GenTerm) -> Result<Vec<bool>, String> {
        let term = self.project(template, 0)?;
        let mut used = vec![false; self.params.len() + 1];
        let mut ctx = vec![Entry { ty: mk(Tm::Sort(Level::Zero)), val: None }; used.len()];
        mark_rule_uses(&mut self.lowerer.sem, &mut ctx, &term, &mut used, 0)?;
        Ok(used)
    }

    fn under(&mut self, names: &[String], body: &GenTerm, depth: u32) -> Result<T, String> {
        let outer = self.bound.len();
        self.bound.extend_from_slice(names);
        let mut term = self.project(body, depth)?;
        self.bound.truncate(outer);
        for _ in names {
            term = mk(Tm::Lam(mk(Tm::Sort(Level::Zero)), term));
        }
        Ok(term)
    }

    fn project(&mut self, t: &GenTerm, depth: u32) -> Result<T, String> {
        self.lowerer.sem.tick()?;
        let d = deeper(depth)?;
        if let GenTerm::InBlank { said, .. } | GenTerm::Blank { said, .. } | GenTerm::Phrase { body: said, .. } | GenTerm::Bracketed(said) = t {
            return self.project(said, d);
        }
        let neutral = || mk(Tm::Sort(Level::Zero));
        let mut result = neutral();
        match t {
            GenTerm::Slot(s) => {
                let i = self.params.iter().rev().position(|p| p == s)
                    .ok_or_else(|| format!("undeclared slot {s}"))?;
                result = mk(Tm::Var((self.bound.len() + i) as u32));
            }
            GenTerm::Ident(name) | GenTerm::Word(name) | GenTerm::Inst { name, .. } => {
                let own = self.bound.iter().rev().position(|n| n == name);
                if let (GenTerm::Ident(_), Some(i)) = (t, own) {
                    result = mk(Tm::Var(i as u32));
                } else if self.theorem.is(name) {
                    result = mk(Tm::Var((self.bound.len() + self.params.len()) as u32));
                } else if let Some(LocalTarget::Item(g)) = self.lowerer.resolve(name) {
                    let n = self.lowerer.sem.item(g)?.univ;
                    let levels = (0..n).map(|i| Level::Param(i as u16)).collect();
                    result = mk(Tm::Const(g, levels));
                }
            }
            GenTerm::Let { name, val, body, .. } => {
                let val = self.project(val, d)?;
                result = app(self.under(core::slice::from_ref(name), body, d)?, val);
            }
            GenTerm::Fun { binders, body } => {
                let names: Vec<_> = binders.iter().map(|b| b.name.clone()).collect();
                result = self.under(&names, body, d)?;
            }
            GenTerm::App { head, args } => {
                result = self.project(head, d)?;
                let mut mask = match &**head {
                    GenTerm::Ident(n) if !self.bound.contains(n) => self.lowerer.implicits.get(n).cloned(),
                    GenTerm::Word(n) => self.lowerer.implicits.get(n).cloned(),
                    _ => None,
                }.unwrap_or_default().into_iter().peekable();
                for arg in args {
                    while mask.next_if_eq(&true).is_some() {
                        result = app(result, neutral());
                    }
                    mask.next();
                    result = app(result, self.project(arg, d)?);
                }
            }
            GenTerm::Forall { binders, body } => {
                let outer = self.bound.len();
                let mut doms = Vec::new();
                for b in binders {
                    doms.push(self.project(&b.ty, d)?);
                    self.bound.push(b.name.clone());
                }
                result = wrap_pi(&doms, self.project(body, d)?);
                self.bound.truncate(outer);
            }
            GenTerm::Arrow { doms, cod } => {
                for a in doms { result = app(result, self.project(a, d)?); }
                result = app(result, self.project(cod, d)?);
            }
            GenTerm::Match { scrutinee, arms, .. } => {
                result = app(result, self.project(scrutinee, d)?);
                for arm in arms { result = app(result, self.under(&arm.binders, &arm.body, d)?); }
            }
            GenTerm::Fix { name, body, .. } => {
                result = app(result, self.under(core::slice::from_ref(name), body, d)?);
            }
            GenTerm::EqChain { start, steps } => {
                result = app(result, self.project(start, d)?);
                for step in steps {
                    result = app(result, self.project(&step.rhs, d)?);
                    let proof = match &step.justification {
                        EqJustification::DefEq => continue,
                        EqJustification::Proof(p) | EqJustification::SymProof(p) => p,
                        EqJustification::Rewrite { eq, .. } => eq,
                    };
                    result = app(result, self.project(proof, d)?);
                }
            }
            GenTerm::RuleCall { args, .. } | GenTerm::Construct(args) => {
                for a in args { result = app(result, self.project(a, d)?); }
            }
            GenTerm::Unpack { scrutinee, binders, body } => {
                result = app(result, self.project(scrutinee, d)?);
                result = app(result, self.under(binders, body, d)?);
            }
            GenTerm::Rewrite { eq, body, .. } => {
                result = app(result, self.project(eq, d)?);
                result = app(result, self.project(body, d)?);
            }
            GenTerm::Prop | GenTerm::Type(_) | GenTerm::Sort(_) | GenTerm::InferType(_)
            | GenTerm::InferCtx(_) | GenTerm::InBlank { .. } | GenTerm::Hole | GenTerm::Omitted | GenTerm::Refl
            | GenTerm::Phrase { .. } | GenTerm::Bracketed(_) | GenTerm::Blank { .. } | GenTerm::Change { .. } => {}
        }
        Ok(result)
    }
}

fn zonked_ctx(mctx: &MetaCtx, sc: &LowerScope) -> Vec<Entry> {
    let mut out = Vec::with_capacity(sc.ctx.len());
    for (i, entry) in sc.ctx.iter().enumerate() {
        let ty = mctx
            .zonk_tm_at(&sc.utys[i], i)
            .unwrap_or_else(|_| entry.ty.clone());
        out.push(Entry { ty, val: entry.val.clone() });
    }
    out
}

fn subst_univ_self_utm(
    t: &UTm,
    ls: &[ULevel],
    self_ref: Option<GRef>,
    d: u32,
    steps: &mut u64,
) -> Result<UTm, super::unify::UnifyError> {
    let d = deeper(d).map_err(super::unify::UnifyError::unify)?;
    let map_ls = |v: &[ULevel], steps: &mut u64| -> Result<Vec<ULevel>, super::unify::UnifyError> {
        v.iter().map(|l| l.inst_params(ls, 0, steps)).collect()
    };
    Ok(match t {
        UTm::Sort(l) => UTm::Sort(l.inst_params(ls, 0, steps)?),
        UTm::Const(g, v) => UTm::Const(*g, map_ls(v, steps)?),
        UTm::Ctor(g, c, v) => UTm::Ctor(*g, *c, map_ls(v, steps)?),
        UTm::Rec(g, v) => UTm::Rec(*g, map_ls(v, steps)?),
        UTm::SelfInd => match self_ref {
            Some(g) => {
                let own = ls.iter().map(|l| l.copied(0, steps)).collect::<Result<Vec<_>, _>>()?;
                UTm::Const(g, own)
            }
            None => t.clone(),
        },
        UTm::Var(_) => t.clone(),
        UTm::Pi(a, b) => UTm::Pi(
            Box::new(subst_univ_self_utm(a, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(b, ls, self_ref, d, steps)?),
        ),
        UTm::Lam(a, b) => UTm::Lam(
            Box::new(subst_univ_self_utm(a, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(b, ls, self_ref, d, steps)?),
        ),
        UTm::Fix(a, b) => UTm::Fix(
            Box::new(subst_univ_self_utm(a, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(b, ls, self_ref, d, steps)?),
        ),
        UTm::App(f, a) => UTm::App(
            Box::new(subst_univ_self_utm(f, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(a, ls, self_ref, d, steps)?),
        ),
        UTm::Let(a, v, b) => UTm::Let(
            Box::new(subst_univ_self_utm(a, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(v, ls, self_ref, d, steps)?),
            Box::new(subst_univ_self_utm(b, ls, self_ref, d, steps)?),
        ),
        UTm::Meta(m, args) => UTm::Meta(
            *m,
            args.iter()
                .map(|a| subst_univ_self_utm(a, ls, self_ref, d, steps))
                .collect::<Result<Vec<_>, _>>()?,
        ),
    })
}

fn abstract_all_tm(
    t: &T,
    target: &T,
    depth: u32,
    rec_d: u32,
    steps: &mut u64,
) -> Result<(T, usize), String> {
    let rec_d = deeper(rec_d)?;
    tick(steps)?;
    let lifted = shift(target, depth, 0, rec_d, steps)?;
    if **t == *lifted {
        return Ok((mk(Tm::Var(depth)), 1));
    }
    Ok(match &**t {
        Tm::Var(i) if *i >= depth => (mk(Tm::Var(*i + 1)), 0),
        Tm::Var(_) | Tm::Sort(_) | Tm::Const(..) | Tm::Ctor(..) | Tm::Rec(..) | Tm::SelfInd => {
            (t.clone(), 0)
        }
        Tm::App(f, a) => {
            let (f2, c1) = abstract_all_tm(f, target, depth, rec_d, steps)?;
            let (a2, c2) = abstract_all_tm(a, target, depth, rec_d, steps)?;
            (mk(Tm::App(f2, a2)), c1 + c2)
        }
        Tm::Lam(a, b) => {
            let (a2, c1) = abstract_all_tm(a, target, depth, rec_d, steps)?;
            let (b2, c2) = abstract_all_tm(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Lam(a2, b2)), c1 + c2)
        }
        Tm::Pi(a, b) => {
            let (a2, c1) = abstract_all_tm(a, target, depth, rec_d, steps)?;
            let (b2, c2) = abstract_all_tm(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Pi(a2, b2)), c1 + c2)
        }
        Tm::Fix(a, b) => {
            let (a2, c1) = abstract_all_tm(a, target, depth, rec_d, steps)?;
            let (b2, c2) = abstract_all_tm(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Fix(a2, b2)), c1 + c2)
        }
        Tm::Let(a, v, b) => {
            let (a2, c1) = abstract_all_tm(a, target, depth, rec_d, steps)?;
            let (v2, c2) = abstract_all_tm(v, target, depth, rec_d, steps)?;
            let (b2, c3) = abstract_all_tm(b, target, depth + 1, rec_d, steps)?;
            (mk(Tm::Let(a2, v2, b2)), c1 + c2 + c3)
        }
    })
}

/// Silence unused import lint when `inst_univ`/`DNode` are used only via sibling modules.
const _: fn() = || {
    let _ = (inst_univ, core::mem::size_of::<DNode>());
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_term;

    #[test]
    fn a_kernel_probe_that_ran_out_does_not_say_different() {
        let mut doc = String::from("篇 LEVELS 「阶链」 「Levels」。\n定义 甲0|A0 设阶 u : 界 (升 (升 u)) := 界 (升 u)。\n");
        for i in 1..=20 {
            let sig = (0..i + 2).fold(String::from("u"), |l, _| format!("(升 {l})"));
            doc += &format!("定义 甲{i}|A{i} 设阶 u : 界 {sig} := (@ 甲{} (大 u (升 u)))。\n", i - 1);
        }
        let mut session = GeneralSession::with_bootstrap().unwrap();
        session.compile(&doc).unwrap();
        let term = |s: &str| parse_term(s, Skin::Zh).unwrap();
        let param = |ty: &str| [Binder { name: String::from("x"), ty: term(ty) }];
        let probe = |ty: &str, a: &Term, b: &Term| {
            session.kernel_def_eq_probe(&[], &[], &param(ty), &LevelAst::Succ(Box::new(LevelAst::Zero)), &term("数"), a, b)
        };
        assert_eq!(probe("数", &term("x"), &term("x")), Ok(true));
        assert_eq!(probe("数", &term("x"), &term("数零")), Ok(false));
        let costly = term("(析 x : (函 ([_ : (@ 甲20 0)]) 数))");
        assert!(probe("(@ 甲20 0)", &costly, &costly).unwrap_err().contains(STEPS_SPENT));
    }
}
