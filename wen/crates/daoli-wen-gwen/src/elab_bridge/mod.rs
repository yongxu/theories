//! Kernel elaboration bridge (`GenTerm` -> `daoli_wen_skin::ast::Term` -> `elaborate_unit`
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

use daoli_wen_skin::ast::{Arm, Binder, BodyKind, CtorAst, DeclAst, DualName, LevelAst, Term, UnitAst, WallTag, said, written};
use daoli_wen_skin::tm::level_to_ast;
use daoli_wen_skin::elab::{admit_source, admit_unit, elaborate_unit};
use daoli_wen_skin::engine::{Entry, ItemSem, Sem, SemBody};
use daoli_wen_skin::error::SkinError;
use daoli_wen_skin::keywords::Skin;
use daoli_wen_skin::parser::parse_wenz;
use daoli_wen_skin::printer::zi_to_wenz;
use daoli_wen_skin::table::{CtorNames, ItemNames, NameRef, SkinSideTable};
use daoli_wen_skin::tm::{app, apps, decode, deeper, has_var, inst_univ, level_literal, mk, shift, spine, tick, DNode, GRef, IndNode, Tm, STEPS_SPENT, T};
use daoli_wen_skin::STEP_BUDGET;

use super::{bundle, compile_document, notation, precedence, unify};
use super::bundle::{
    DerivedRuleSnapshot, GeneralBundle, ReadingClass, ReadingEntry, ReadingReport, VerifiedChapter,
};
use super::instances::{
    resolve_instance, InstanceEntry, InstanceError, InstanceTable, InstantiatedGlobal,
    ResolveOutcome,
};
use super::library::{library_fuel, Library, LibraryUnit, PUBLIC_CHAPTERS};
use super::notation::{
    close_template, collect_slots, fmt_gen_term, free_idents, instantiate_template, Around, EqJustification, GenBinder, GenLevel,
    GenTerm, NotationTable,
};
use super::parser::{parse_statement, split_statements, GenCtorDecl, ParseError, Stmt};
use super::precedence::PrecTable;
use super::rewrite::{
    def_eq_ground, eq_carrier_hint, plan_contextual_rewrite, plan_contextual_transport, plan_rewrite,
    plan_rewrite_chain, plan_transport, plan_transport_chain, EqCombinators,
};
use super::unify::{
    fits, inspect_single_ctor, plan_construct_arity, stopped, ConstructPlan, MetaCtx, ULevel, UTm,
};

/// Standard Wen C0 bootstrap corpus (`LogicPrimitives`, `Prod`/`Sigma`, `Nat`, `Scale`).
/// Slimmed and `WLZ1`-compressed at build time by `build.rs`.
pub fn bootstrap_wenz() -> String {
    super::wlz::decompress_wlz1(super::library::NATIVE_LIBRARY_WLZ[0])
        .expect("native_0.wenz.wlz valid")
}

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

#[path = "../carry/mod.rs"]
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
    instance_masks: BTreeMap<String, Vec<bool>>,
    instances: InstanceTable,
    imported_chapters: Vec<String>,
    known_words: BTreeSet<String>,
    chapters: Vec<VerifiedChapter>,
    verbatim_sources: Vec<String>,
    fillback_counter: usize,
    /// What the chapter at hand has stated (`设`).
    carry: carry::Carry,
    /// Saved read-only carry snapshots keyed by sealed chapter id (for explicit `续篇 ... 承设`).
    chapter_carries: BTreeMap<String, carry::SavedCarry>,
    /// Most recently sealed chapter id (default source for bare `承设`).
    last_chapter_id: Option<String>,
    /// Why a limit stopped the kernel on a question that the statement at hand asked, if one did.
    undecided: RefCell<Option<String>>,
    /// The library as far as it has been read; `None` until a text imports from it.
    library: Option<Rc<Library>>,
    /// Library units this session has admitted, in library order of each import.
    library_units: Vec<LibraryUnit>,
    /// How many public chapters `引` may reach (a public chapter reaches those before it).
    public_limit: usize,
}


mod ast_util;
mod bidir;
mod bidir_sugar;
mod compare;
mod lower;
mod queries;
mod rules;
mod session;
mod sugar;

pub(crate) use ast_util::{
    collect_decl_free_refs, collect_term_free_ast_refs, fmt_ast_term, hex_32, unit_words,
};
use ast_util::{
    abstract_all_tm, find_prior_decl_idx, not_stated, own_var, record_unit_words,
    subst_univ_self_utm, unshift, zonked_ctx, TemplateUsage,
};
pub(crate) use compare::{probe_definition_equivalence, run_compare_independent_authors};
use lower::{wrap_lam, wrap_lam_u, wrap_pi, wrap_pi_u, Answer, Asked, LowerScope, Lowerer};
use rules::mark_rule_uses;
use session::push_admitted_chapter;
