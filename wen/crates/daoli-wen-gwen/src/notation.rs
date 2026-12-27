//! General author-defined notations (`记法`) and arbitrary-arity mixfix
//! sentence templates (`句曰`), expanding to arbitrary dependent-type [`GenTerm`]s.
//!
//! Features:
//! - Prefix (`前缀`), infix (`中缀`), postfix (`后缀`), and arbitrary-arity
//!   mixfix templates (`句曰 「lit0 〔p0〕 lit1 〔p1〕 ...」 := template`).
//! - Arbitrary argument reordering and repeated slot usage.
//! - Type/level/context omission markers (`省型(e)`, `省阶(e)`, `省境(T)`) inside
//!   any template body, resolved against `daoli_wen_skin::engine::Sem`.
//! - Capture-avoiding template instantiation (alpha-renames bound variables in a
//!   template body whenever they would capture free variables of an argument).
//! - Non-retroactive snapshotting: earlier chapters/declarations are never
//!   rewritten by later notations.
//! - Rule A1 strict ambiguity refusal: duplicate operator roles or overlapping
//!   mixfix matches are refused with explicit diagnostics.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_skin::ast::LevelAst;

/// Surface level expression before `省阶(...)` completion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenLevel {
    Concrete(LevelAst),
    Succ(Box<GenLevel>),
    Max(Box<GenLevel>, Box<GenLevel>),
    IMax(Box<GenLevel>, Box<GenLevel>),
    /// `省阶(e)`: infer universe `u` where `type_of(e) : Sort u`.
    InferOf(Box<GenTerm>),
    /// `省型阶(T)`: infer universe `u` where `T : Sort u`.
    InferSortOf(Box<GenTerm>),
    /// Bare `型` / omitted universe level: allocated as a fresh `LevelMeta`
    /// and generalized at the declaration signature boundary when unconstrained.
    Omitted,
}

impl GenLevel {
    pub fn contains_omitted(&self) -> bool {
        match self {
            GenLevel::Omitted => true,
            GenLevel::Concrete(_) => false,
            GenLevel::Succ(a) => a.contains_omitted(),
            GenLevel::Max(a, b) | GenLevel::IMax(a, b) => a.contains_omitted() || b.contains_omitted(),
            GenLevel::InferOf(_) | GenLevel::InferSortOf(_) => false,
        }
    }
}

/// Origin of a binder in a [`GenTerm`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum BinderOrigin {
    /// Ordinary binder (user-written directly, or template's own binder).
    #[default]
    Own,
    /// Uninstantiated binder slot `〔x〕` inside a `句曰` template body.
    Slot,
    /// Instantiated binder coming from a user binder slot in an expanded `句曰`.
    FromSlot,
}

/// Calling convention / synthesis kind of a binder in a [`GenTerm`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum ArgKind {
    /// Ordinary explicit argument `(x : T)` or `[x : T]`.
    #[default]
    Explicit,
    /// Unification-inferred implicit argument `{x : T}` or `{x}`.
    Implicit,
    /// Depth-0 canonical instance argument `{{x : T}}` or `{{T}}`.
    Instance,
}

/// Synthetic non-`_` binder name assigned to anonymous instance binders `{{T}}`
/// so `LowerScope::in_sight()` keeps them visible for instance synthesis.
pub const ANON_INSTANCE_BINDER: &str = "__inst";

/// Binder in a [`GenTerm`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenBinder {
    pub name: String,
    pub ty: GenTerm,
    pub implicit: bool,
    pub instance: bool,
    pub origin: BinderOrigin,
}

impl GenBinder {
    pub fn plain(name: String, ty: GenTerm, implicit: bool) -> Self {
        Self { name, ty, implicit, instance: false, origin: BinderOrigin::Own }
    }

    pub fn instance_binder(name: String, ty: GenTerm, origin: BinderOrigin) -> Self {
        Self { name, ty, implicit: true, instance: true, origin }
    }

    pub fn arg_kind(&self) -> ArgKind {
        if self.instance {
            ArgKind::Instance
        } else if self.implicit {
            ArgKind::Implicit
        } else {
            ArgKind::Explicit
        }
    }
}

/// Pattern inside a [`GenArm`] (used for nested constructors, wildcards, and
/// multi-scrutinee matches).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenPat {
    /// Wildcard pattern `_` (matches anything, binds nothing).
    Wild,
    /// Variable pattern `x` (or a bare nullary constructor resolved during elaboration).
    Var(String),
    /// Constructor pattern `C (p1, p2, ...)` (or `C ()` for explicit 0-arg constructor).
    Ctor {
        ctor: String,
        args: Vec<GenPat>,
    },
}

impl GenPat {
    /// Collect all constructor names explicitly written in `self`.
    pub fn collect_ctors(&self, out: &mut Vec<String>) {
        if let GenPat::Ctor { ctor, args } = self {
            out.push(ctor.clone());
            for a in args {
                a.collect_ctors(out);
            }
        }
    }

    /// Collect all `GenPat::Var` names in left-to-right order.
    pub fn collect_vars(&self, out: &mut Vec<String>) {
        match self {
            GenPat::Wild => {}
            GenPat::Var(v) => out.push(v.clone()),
            GenPat::Ctor { args, .. } => {
                for a in args {
                    a.collect_vars(out);
                }
            }
        }
    }

    /// Format pattern concisely for diagnostics and structural printing.
    pub fn fmt_pat(&self) -> String {
        match self {
            GenPat::Wild => String::from("_"),
            GenPat::Var(v) => v.clone(),
            GenPat::Ctor { ctor, args } if args.is_empty() => ctor.clone(),
            GenPat::Ctor { ctor, args } => {
                let ps: Vec<String> = args.iter().map(GenPat::fmt_pat).collect();
                format!("{} ({})", ctor, ps.join(", "))
            }
        }
    }
}

/// Match arm in a [`GenTerm`].
///
/// For legacy single-scrutinee flat arms (`| C (x y) => e`), `pats` is empty and
/// `ctor` + `binders` hold the constructor name and binder names directly.
/// For nested, wildcard, or multi-scrutinee arms, `pats` holds one pattern per
/// scrutinee, `ctor` holds the leading constructor name (or `"_"`), and `binders`
/// holds the collected pattern variable names in left-to-right order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenArm {
    pub ctor: String,
    pub binders: Vec<String>,
    pub pats: Vec<GenPat>,
    pub body: GenTerm,
}

/// One item inside a sequential rewrite/transport chain (`换 [r1, r2, ...]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteItem {
    pub eq: GenTerm,
    pub reverse: bool,
    pub ctx: Option<GenTerm>,
}

/// One constructor arm inside a tactic `归 x { | Ctor (fs...) => ... }` step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenTacticArm {
    pub ctor: String,
    pub binders: Vec<String>,
    pub body: Vec<GenTacticStep>,
}

/// One deterministic step inside a sequential zero-TCB `由证 { ... }` tactic block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenTacticStep {
    Intros(Vec<String>),
    Assumption,
    Rfl,
    Exact(GenTerm),
    Simp {
        lemmas: Vec<RewriteItem>,
        unfold: bool,
    },
    Omega {
        hints: Option<Vec<GenTerm>>,
    },
    SplitCtor {
        subgoals: Vec<Vec<GenTacticStep>>,
    },
    Induction {
        target: String,
        arms: Vec<GenTacticArm>,
    },
}

/// Justification for a step in an equational proof chain (`步证`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EqJustification {
    /// Definitional equality (omitted `由` or `由 展`).
    DefEq,
    /// Explicit equality proof (`由 <pf>`).
    Proof(GenTerm),
    /// Reversed equality proof (`由 逆 <pf>`).
    SymProof(GenTerm),
    /// Single-step equational rewrite (`由 换 <eq> [于 <ctx>]` / `由 逆换 <eq> [于 <ctx>]`).
    Rewrite { eq: GenTerm, reverse: bool, ctx: Option<GenTerm> },
    /// Sequential equational rewrite chain (`由 换 [r1, r2, ...]`).
    RewriteChain(Vec<RewriteItem>),
}

/// A step in an equational proof chain (`步证`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EqStep {
    pub rhs: GenTerm,
    pub justification: EqJustification,
}

/// General dependent-type surface term (extends `daoli_wen_skin::ast::Term` with
/// template slots, omission markers, equational chains, and derived rule calls).
/// Support `GenTerm::Unpack` (`拆 s 得 (a, b, ...); body`) as readable general
/// destructuring sugar over any single-constructor 2-field non-recursive inductive.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenTerm {
    Prop,
    Type(GenLevel),
    Sort(GenLevel),
    Ident(String),
    /// A word written by a numeral, by a phrase (记法, 句曰) or by a 推 rule. It is
    /// always the defined word, whatever a binder around it is called.
    Word(String),
    /// Placeholder slot inside a notation/mixfix template body.
    Slot(String),
    /// `(@ name l...)`.
    Inst {
        name: String,
        levels: Vec<GenLevel>,
    },
    Arrow {
        doms: Vec<GenTerm>,
        cod: Box<GenTerm>,
    },
    Forall {
        binders: Vec<GenBinder>,
        body: Box<GenTerm>,
    },
    Fun {
        binders: Vec<GenBinder>,
        body: Box<GenTerm>,
    },
    App {
        head: Box<GenTerm>,
        args: Vec<GenTerm>,
    },
    Let {
        name: String,
        ty: Box<GenTerm>,
        val: Box<GenTerm>,
        body: Box<GenTerm>,
        origin: BinderOrigin,
    },
    Match {
        scrutinee: Box<GenTerm>,
        convoy: Vec<String>,
        motive: Box<GenTerm>,
        arms: Vec<GenArm>,
    },
    Fix {
        name: String,
        ty: Box<GenTerm>,
        body: Box<GenTerm>,
        origin: BinderOrigin,
    },
    /// `省型(e)`: recover the inferred type of `e`.
    InferType(Box<GenTerm>),
    /// `省境(T)`: the one variable of type `T` among those its writer can see.
    InferCtx(Box<GenTerm>),
    /// What was said in a blank of a form (`said`): of the variables in sight there,
    /// those at 0-based innermost offsets `hidden` are the form's own, and whoever
    /// said it cannot see them.
    InBlank {
        hidden: Vec<usize>,
        said: Box<GenTerm>,
    },
    /// `步证`: `起 e0 = e1 由 pf1 = e2 由 pf2 止`.
    EqChain {
        start: Box<GenTerm>,
        steps: Vec<EqStep>,
    },
    /// `推 rule(arg1, arg2, ...)`: derived inference rule call.
    RuleCall {
        rule: String,
        args: Vec<GenTerm>,
    },
    /// `拆 e 得 (a, b, ...); body`: readable nested destructuring over any
    /// single-constructor, 2-field, non-recursive inductive (`合`/`有`/`积`/custom).
    Unpack {
        scrutinee: Box<GenTerm>,
        binders: Vec<String>,
        body: Box<GenTerm>,
    },
    /// A `_` that was written.
    Hole,
    /// A type or motive that was left out.
    Omitted,
    /// `成(e1, e2, ...)` or `⟨e1, e2, ...⟩`: single-constructor introduction sugar.
    Construct(Vec<GenTerm>),
    /// `展`: definitional reflexivity.
    Refl,
    /// `反` / `rfl`: goal-directed reflexivity tactic requiring an expected equality goal.
    Rfl,
    /// `简证 [h1, 逆 h2, ...] [展]` / `simp [h1, sym h2, ...] [unfold]`:
    /// explicit user-ordered bounded rewrite normalizer + closer.
    Simp {
        lemmas: Vec<RewriteItem>,
        unfold: bool,
    },
    /// `算证 [[h1, h2, ...]]` / `omega [[h1, h2, ...]]`:
    /// bounded Tier-1 Peano `数` AC/cancel/inequality certificate synthesizer.
    Omega {
        hints: Option<Vec<GenTerm>>,
    },
    /// `由证 { s1; s2; ... }` / `by { s1; s2; ... }`:
    /// sequential zero-TCB tactic block elaborated before `.wenz` serialization.
    By(Vec<GenTacticStep>),
    /// `换 <eq> [于 <pred>] 得 <body>` or `逆换 <eq> [于 <pred>] 得 <body>`: predicate transport / rewrite.
    Rewrite {
        eq: Box<GenTerm>,
        reverse: bool,
        ctx: Option<Box<GenTerm>>,
        body: Box<GenTerm>,
    },
    /// `换 [r1, r2, ...] 得 <body>`: sequential predicate transport chain.
    RewriteChain {
        steps: Vec<RewriteItem>,
        body: Box<GenTerm>,
    },
    /// `改 甲、乙 为 v、w; body`: in `body` the stated 甲 and 乙, and the words that carry
    /// them, are about `v` and `w`. Gone once a statement has been written out in full
    /// (see `carry.rs`), like the next three.
    Change {
        what: Vec<(String, GenTerm)>,
        body: Box<GenTerm>,
    },
    /// What a 记法 or 句曰 says, with every blank still marked. `words[i]`: it has words of its
    /// own right before blank `i` (the last: after all blanks).
    Phrase {
        words: Vec<bool>,
        body: Box<GenTerm>,
    },
    /// What was said in blank number `at` of the nearest `Phrase`, in the order of the text.
    Blank {
        at: usize,
        said: Box<GenTerm>,
    },
    /// Something in brackets: one sees where it ends.
    Bracketed(Box<GenTerm>),
}

impl GenTerm {
    /// A type or motive left for the compiler to work out, by `_` or by silence.
    pub(super) fn is_omitted(&self) -> bool {
        match self {
            GenTerm::Hole | GenTerm::Omitted => true,
            GenTerm::InBlank { said, .. } | GenTerm::Blank { said, .. } => said.is_omitted(),
            _ => false,
        }
    }
}

/// Fixity of a single-operator notation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Fixity {
    Prefix,
    Infix,
    Postfix,
}

impl Fixity {
    pub fn label_zh(self) -> &'static str {
        match self {
            Fixity::Prefix => "前缀",
            Fixity::Infix => "中缀",
            Fixity::Postfix => "后缀",
        }
    }
}

/// One prefix, infix, or postfix notation rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpNotation {
    pub fixity: Fixity,
    pub symbol: String,
    /// Slot names in surface order (1 for Prefix/Postfix, 2 for Infix).
    pub slots: Vec<String>,
    /// Expansion template (may reference `GenTerm::Slot(...)`).
    pub body: GenTerm,
}

impl OpNotation {
    /// Where its sign stands (see [`GenTerm::Phrase`]).
    pub(super) fn words(&self) -> Vec<bool> {
        match self.fixity {
            Fixity::Prefix => vec![true, false],
            Fixity::Infix => vec![false, true, false],
            Fixity::Postfix => vec![false, true],
        }
    }
}

/// One element of a mixfix sentence template pattern.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MixfixPart {
    /// Literal keyword/symbol token(s) that must match verbatim.
    Lit(String),
    /// Named expression hole `〔name〕`.
    Hole(String),
    /// Named binder slot `〔定 name〕` or `〔定 name : ty〕`.
    Binder { name: String, ty: Option<String> },
}

/// One general mixfix sentence template (`句曰 「...」 := body`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MixfixTemplate {
    pub raw_pattern: String,
    pub parts: Vec<MixfixPart>,
    pub slots: Vec<String>,
    pub body: GenTerm,
}

impl MixfixTemplate {
    /// Where its own words stand, other than commas and the like (see [`GenTerm::Phrase`]).
    pub(super) fn words(&self) -> Vec<bool> {
        let mut words = vec![false];
        for p in &self.parts {
            match p {
                MixfixPart::Lit(w) => {
                    if let Some(last) = words.last_mut() {
                        *last |= w.chars().any(char::is_alphanumeric);
                    }
                }
                MixfixPart::Hole(_) => words.push(false),
                MixfixPart::Binder { ty: Some(_), .. } => words.push(false),
                MixfixPart::Binder { ty: None, .. } => {}
            }
        }
        words
    }

    pub(super) fn has_binder_slots(&self) -> bool {
        self.parts.iter().any(|p| matches!(p, MixfixPart::Binder { .. }))
    }

    /// Declared binder-name slots.
    pub(super) fn binder_slot_names(&self) -> BTreeSet<String> {
        self.parts
            .iter()
            .filter_map(|p| match p {
                MixfixPart::Binder { name, .. } => Some(name.clone()),
                _ => None,
            })
            .collect()
    }

    /// Map from binder type slot name -> owning binder slot name.
    pub(super) fn binder_ty_owners(&self) -> BTreeMap<String, String> {
        self.parts
            .iter()
            .filter_map(|p| match p {
                MixfixPart::Binder { name, ty: Some(t) } => Some((t.clone(), name.clone())),
                _ => None,
            })
            .collect()
    }

    /// Compute for each expression/type slot which binder slots enclose it in `body`.
    /// A binder type slot `T` of `〔定 x : T〕` is never captured by `x`.
    pub(super) fn bound_by_map(&self) -> BTreeMap<String, BTreeSet<String>> {
        let binders = self.binder_slot_names();
        let ty_owners = self.binder_ty_owners();
        let mut out: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut active = Vec::new();
        collect_slot_enclosing(&self.body, &binders, &ty_owners, &mut active, &mut out);
        out
    }
}

/// Canonical snapshot of a notation for bundle archival and divergence detection.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct NotationSnapshot {
    pub kind: String,
    pub surface: String,
    pub expansion: String,
}

/// Notation table error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotationError {
    pub code: &'static str,
    pub msg: String,
}

impl NotationError {
    fn new(code: &'static str, msg: impl Into<String>) -> Self {
        Self { code, msg: msg.into() }
    }
}

/// Active author-defined notations & mixfix templates, persisted across chapters.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NotationTable {
    prefix: BTreeMap<String, OpNotation>,
    infix: BTreeMap<String, OpNotation>,
    postfix: BTreeMap<String, OpNotation>,
    mixfix: Vec<MixfixTemplate>,
    /// All custom symbolic tokens (for longest-match lexing).
    symbols: BTreeSet<String>,
    /// Keep the blanks of a phrase apart ([`GenTerm::Phrase`]): something is stated.
    pub(super) mark_blanks: bool,
}

impl NotationTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn extra_symbols(&self) -> &BTreeSet<String> {
        &self.symbols
    }

    pub fn get_prefix(&self, sym: &str) -> Option<&OpNotation> {
        self.prefix.get(sym)
    }

    pub fn get_infix(&self, sym: &str) -> Option<&OpNotation> {
        self.infix.get(sym)
    }

    pub fn get_postfix(&self, sym: &str) -> Option<&OpNotation> {
        self.postfix.get(sym)
    }

    pub fn prefix_ops(&self) -> impl Iterator<Item = &OpNotation> {
        self.prefix.values()
    }

    pub fn infix_ops(&self) -> impl Iterator<Item = &OpNotation> {
        self.infix.values()
    }

    pub fn postfix_ops(&self) -> impl Iterator<Item = &OpNotation> {
        self.postfix.values()
    }

    pub fn has_infix(&self, sym: &str) -> bool {
        self.infix.contains_key(sym)
    }

    /// Is `word` an operator in force? Such a word cannot be the name of anything.
    pub fn is_operator(&self, word: &str) -> bool {
        self.prefix.contains_key(word) || self.infix.contains_key(word) || self.postfix.contains_key(word)
    }

    pub fn mixfix_templates(&self) -> &[MixfixTemplate] {
        &self.mixfix
    }

    /// Register a prefix, infix, or postfix notation.
    pub fn add_op(&mut self, note: OpNotation) -> Result<(), NotationError> {
        let note = OpNotation { body: close_template(&note.body), ..note };
        if note.symbol.is_empty() {
            return Err(NotationError::new("E-GEN-NOTE", "记法符号不能为空"));
        }
        let expected_slots = match note.fixity {
            Fixity::Prefix | Fixity::Postfix => 1,
            Fixity::Infix => 2,
        };
        if note.slots.len() != expected_slots {
            return Err(NotationError::new(
                "E-GEN-NOTE",
                format!(
                    "{}记法「{}」需要 {} 个占位符，实际给了 {} 个",
                    note.fixity.label_zh(),
                    note.symbol,
                    expected_slots,
                    note.slots.len()
                ),
            ));
        }
        // Check duplicate slot names.
        if note.slots.len() == 2 && note.slots[0] == note.slots[1] {
            return Err(NotationError::new(
                "E-GEN-NOTE",
                format!("记法「{}」的两个占位符不能同名（「{}」）", note.symbol, note.slots[0]),
            ));
        }
        // Check that OpNotation body contains no binder slots (only `句曰` supports binder slots).
        let mut binder_slot_refs = BTreeSet::new();
        collect_binder_slot_positions(&note.body, &mut binder_slot_refs);
        if let Some(bs) = binder_slot_refs.iter().next() {
            return Err(NotationError::new(
                "E-GEN-NOTE",
                format!("记法「{}」不支持绑定变量槽〔{}〕，请使用「句曰」声明带绑定槽的句式", note.symbol, bs),
            ));
        }
        // Check that all slots referenced in body are declared.
        let mut refs = BTreeSet::new();
        collect_slots(&note.body, &mut refs);
        for r in &refs {
            if !note.slots.contains(r) {
                return Err(NotationError::new(
                    "E-GEN-NOTE",
                    format!("记法「{}」展开式引用了未声明的占位符「{}」", note.symbol, r),
                ));
            }
        }
        // Check that every declared slot is actually used in body (zero silent drops).
        for s in &note.slots {
            if !refs.contains(s) {
                return Err(NotationError::new(
                    "E-GEN-NOTE",
                    format!(
                        "记法「{}」声明了占位符「{}」，但在展开式中未使用（禁止静默忽略参数）",
                        note.symbol, s
                    ),
                ));
            }
        }
        // Refuse duplicate registration in the same fixity, or infix+postfix conflict.
        match note.fixity {
            Fixity::Prefix => {
                if self.prefix.contains_key(&note.symbol) {
                    return Err(NotationError::new(
                        "E-GEN-NOTE-CONFLICT",
                        format!("前缀记法「{}」已定义，不得重复声明", note.symbol),
                    ));
                }
                self.symbols.insert(note.symbol.clone());
                self.prefix.insert(note.symbol.clone(), note);
            }
            Fixity::Infix => {
                if self.infix.contains_key(&note.symbol) {
                    return Err(NotationError::new(
                        "E-GEN-NOTE-CONFLICT",
                        format!("中缀记法「{}」已定义，不得重复声明", note.symbol),
                    ));
                }
                if self.postfix.contains_key(&note.symbol) {
                    return Err(NotationError::new(
                        "E-GEN-NOTE-CONFLICT",
                        format!("符号「{}」已作后缀记法，不得再作中缀记法（防断句歧义）", note.symbol),
                    ));
                }
                self.symbols.insert(note.symbol.clone());
                self.infix.insert(note.symbol.clone(), note);
            }
            Fixity::Postfix => {
                if self.postfix.contains_key(&note.symbol) {
                    return Err(NotationError::new(
                        "E-GEN-NOTE-CONFLICT",
                        format!("后缀记法「{}」已定义，不得重复声明", note.symbol),
                    ));
                }
                if self.infix.contains_key(&note.symbol) {
                    return Err(NotationError::new(
                        "E-GEN-NOTE-CONFLICT",
                        format!("符号「{}」已作中缀记法，不得再作后缀记法（防断句歧义）", note.symbol),
                    ));
                }
                self.symbols.insert(note.symbol.clone());
                self.postfix.insert(note.symbol.clone(), note);
            }
        }
        Ok(())
    }

    /// Register a general mixfix sentence template (`句曰`).
    pub fn add_mixfix(&mut self, tmpl: MixfixTemplate) -> Result<(), NotationError> {
        let tmpl = MixfixTemplate { body: close_template(&tmpl.body), ..tmpl };
        if tmpl.slots.is_empty() {
            return Err(NotationError::new(
                "E-GEN-NOTE",
                format!("句式「{}」至少须含一个〔占位符〕", tmpl.raw_pattern),
            ));
        }
        // Require at least one literal token so the mixfix is syntactically anchored.
        let has_lit = tmpl.parts.iter().any(|p| matches!(p, MixfixPart::Lit(_)));
        if !has_lit {
            return Err(NotationError::new(
                "E-GEN-NOTE",
                format!("句式「{}」须包含至少一个固定词/记号以锚定句式", tmpl.raw_pattern),
            ));
        }
        // Forbid two adjacent non-literal slots with no separator literal between them (always ambiguous).
        if tmpl.parts.windows(2).any(|w| !matches!(w[0], MixfixPart::Lit(_)) && !matches!(w[1], MixfixPart::Lit(_))) {
            return Err(NotationError::new(
                "E-GEN-NOTE",
                format!("句式「{}」中两个〔占位符/绑定槽〕不得直接相邻（缺乏分隔词必生歧义）", tmpl.raw_pattern),
            ));
        }
        // Check duplicate slot names across holes, binder names, and binder type slots.
        let mut seen = BTreeSet::new();
        for s in &tmpl.slots {
            if !seen.insert(s.clone()) {
                return Err(NotationError::new(
                    "E-GEN-NOTE",
                    format!("句式「{}」中占位符「{}」重复出现", tmpl.raw_pattern, s),
                ));
            }
        }
        // Audit binder slots, binder type slots, and expression holes (scope + zero silent drops).
        let binder_slots = tmpl.binder_slot_names();
        let ty_owners = tmpl.binder_ty_owners();
        let mut audit = SlotAudit {
            pattern: &tmpl.raw_pattern,
            declared: &seen,
            binder_slots: &binder_slots,
            ty_owners: &ty_owners,
            active_binders: Vec::new(),
            used_binders: BTreeSet::new(),
            used_expr_slots: BTreeSet::new(),
            hole_scopes: BTreeMap::new(),
        };
        audit.check(&tmpl.body)?;
        // Zero silent slot drops: every declared binder slot must be bound >= 1 time,
        // and every declared expression / binder-type slot must be referenced >= 1 time.
        for b in &binder_slots {
            if !audit.used_binders.contains(b) {
                return Err(NotationError::new(
                    "E-GEN-NOTE",
                    format!(
                        "句式「{}」声明了绑定槽「{}」，但在展开式中未作为绑定变量使用（禁止静默忽略参数）",
                        tmpl.raw_pattern, b
                    ),
                ));
            }
        }
        for s in &tmpl.slots {
            if !binder_slots.contains(s) && !audit.used_expr_slots.contains(s) {
                return Err(NotationError::new(
                    "E-GEN-NOTE",
                    format!(
                        "句式「{}」声明了占位符「{}」，但在展开式中未使用（禁止静默忽略参数）",
                        tmpl.raw_pattern, s
                    ),
                ));
            }
        }
        // Refuse structurally identical skeleton (same sequence of literals & hole/binder positions).
        let skel = mixfix_skeleton(&tmpl.parts);
        for existing in &self.mixfix {
            if mixfix_skeleton(&existing.parts) == skel {
                return Err(NotationError::new(
                    "E-GEN-NOTE-CONFLICT",
                    format!(
                        "句式「{}」与已有句式「{}」骨架相同（规则 A1 禁止重叠句式）",
                        tmpl.raw_pattern, existing.raw_pattern
                    ),
                ));
            }
        }
        for p in &tmpl.parts {
            if let MixfixPart::Lit(lit) = p {
                self.symbols.insert(lit.clone());
            }
        }
        self.mixfix.push(tmpl);
        Ok(())
    }

    /// Every body in force, with the sign or the pattern it stands for.
    pub(super) fn bodies(&self) -> impl Iterator<Item = (&str, &GenTerm)> {
        let ops = self.prefix.values().chain(self.infix.values()).chain(self.postfix.values());
        ops.map(|o| (o.symbol.as_str(), &o.body))
            .chain(self.mixfix.iter().map(|m| (m.raw_pattern.as_str(), &m.body)))
    }

    /// Every sign and every word of a phrase in force.
    pub(super) fn signs(&self) -> BTreeSet<String> {
        let ops = self.prefix.keys().chain(self.infix.keys()).chain(self.postfix.keys());
        let words = self.mixfix.iter().flat_map(|m| &m.parts).filter_map(|p| match p {
            MixfixPart::Lit(w) => Some(w),
            MixfixPart::Hole(_) | MixfixPart::Binder { .. } => None,
        });
        ops.chain(words).cloned().collect()
    }

    /// Take back every 记法 and 句曰 whose body `gone` picks out, returning the
    /// withdrawn `OpNotation`s, `MixfixTemplate`s, and infix signs that no longer exist.
    pub(super) fn take_matching(
        &mut self,
        gone: impl Fn(&GenTerm) -> bool,
    ) -> (Vec<OpNotation>, Vec<MixfixTemplate>, Vec<String>) {
        let before: Vec<String> = self.infix.keys().cloned().collect();
        let mut ops = Vec::new();
        for o in self.prefix.values().chain(self.infix.values()).chain(self.postfix.values()) {
            if gone(&o.body) {
                ops.push(o.clone());
            }
        }
        let mut mix = Vec::new();
        for m in &self.mixfix {
            if gone(&m.body) {
                mix.push(m.clone());
            }
        }
        self.prefix.retain(|_, o| !gone(&o.body));
        self.infix.retain(|_, o| !gone(&o.body));
        self.postfix.retain(|_, o| !gone(&o.body));
        self.mixfix.retain(|m| !gone(&m.body));
        self.symbols = self.signs();
        let lost_infix = before.into_iter().filter(|s| !self.infix.contains_key(s)).collect();
        (ops, mix, lost_infix)
    }

    /// Put `said` (what stands in each blank, in the order of the text) into `body`.
    pub(super) fn fill(&self, body: &GenTerm, slots: &[String], words: Vec<bool>, said: Vec<GenTerm>) -> GenTerm {
        let marked = self.mark_blanks;
        let blank = |(at, said): (usize, GenTerm)| match marked {
            true => GenTerm::Blank { at, said: Box::new(said) },
            false => said,
        };
        let env = slots.iter().cloned().zip(said.into_iter().enumerate().map(blank)).collect();
        let term = instantiate_template(body, &env);
        if marked { GenTerm::Phrase { words, body: Box::new(term) } } else { term }
    }

    /// Instantiate a [`MixfixTemplate`] that may declare binder slots as well as expression holes.
    pub(super) fn fill_mixfix(
        &self,
        tmpl: &MixfixTemplate,
        expr_said: Vec<(String, GenTerm)>,
        binder_env: BTreeMap<String, String>,
    ) -> GenTerm {
        let marked = self.mark_blanks;
        let mut expr_env = BTreeMap::new();
        for (at, (slot, said)) in expr_said.into_iter().enumerate() {
            let val = if marked {
                GenTerm::Blank { at, said: Box::new(said) }
            } else {
                said
            };
            expr_env.insert(slot, val);
        }
        let bound_by = tmpl.bound_by_map();
        let term = instantiate_template_with_binders(&tmpl.body, &expr_env, &binder_env, &bound_by);
        if marked {
            GenTerm::Phrase { words: tmpl.words(), body: Box::new(term) }
        } else {
            term
        }
    }

    /// Snapshot all active notations in deterministic canonical order.
    pub fn snapshot(&self) -> Vec<NotationSnapshot> {
        let mut out = Vec::new();
        for n in self.prefix.values() {
            out.push(NotationSnapshot {
                kind: String::from("前缀"),
                surface: format!("{} 〔{}〕", n.symbol, n.slots[0]),
                expansion: fmt_gen_term(&n.body),
            });
        }
        for n in self.infix.values() {
            out.push(NotationSnapshot {
                kind: String::from("中缀"),
                surface: format!("〔{}〕 {} 〔{}〕", n.slots[0], n.symbol, n.slots[1]),
                expansion: fmt_gen_term(&n.body),
            });
        }
        for n in self.postfix.values() {
            out.push(NotationSnapshot {
                kind: String::from("后缀"),
                surface: format!("〔{}〕 {}", n.slots[0], n.symbol),
                expansion: fmt_gen_term(&n.body),
            });
        }
        for m in &self.mixfix {
            out.push(NotationSnapshot {
                kind: String::from("句式"),
                surface: m.raw_pattern.clone(),
                expansion: fmt_gen_term(&m.body),
            });
        }
        out.sort();
        out
    }
}

fn mixfix_skeleton(parts: &[MixfixPart]) -> Vec<Option<&str>> {
    parts
        .iter()
        .map(|p| match p {
            MixfixPart::Lit(s) => Some(s.as_str()),
            MixfixPart::Hole(_) | MixfixPart::Binder { .. } => None,
        })
        .collect()
}

/// Collect all binder-slot names appearing in binder positions of `t`.
fn collect_binder_slot_positions(t: &GenTerm, out: &mut BTreeSet<String>) {
    each_part(t, &mut |p| match p {
        GenTerm::Forall { binders, .. } | GenTerm::Fun { binders, .. } => {
            for b in binders {
                if b.origin == BinderOrigin::Slot {
                    out.insert(b.name.clone());
                }
            }
        }
        GenTerm::Let { name, origin: BinderOrigin::Slot, .. }
        | GenTerm::Fix { name, origin: BinderOrigin::Slot, .. } => {
            out.insert(name.clone());
        }
        _ => {}
    });
}

struct SlotAudit<'a> {
    pattern: &'a str,
    declared: &'a BTreeSet<String>,
    binder_slots: &'a BTreeSet<String>,
    ty_owners: &'a BTreeMap<String, String>,
    active_binders: Vec<String>,
    used_binders: BTreeSet<String>,
    used_expr_slots: BTreeSet<String>,
    hole_scopes: BTreeMap<String, BTreeSet<String>>,
}

impl<'a> SlotAudit<'a> {
    fn check(&mut self, t: &GenTerm) -> Result<(), NotationError> {
        match t {
            GenTerm::Prop
            | GenTerm::Ident(_)
            | GenTerm::Word(_)
            | GenTerm::Hole
            | GenTerm::Omitted
            | GenTerm::Refl
            | GenTerm::Rfl => Ok(()),
            GenTerm::Simp { lemmas, .. } => {
                for item in lemmas {
                    self.check(&item.eq)?;
                    if let Some(c) = &item.ctx {
                        self.check(c)?;
                    }
                }
                Ok(())
            }
            GenTerm::Omega { hints } => {
                if let Some(hs) = hints {
                    for h in hs {
                        self.check(h)?;
                    }
                }
                Ok(())
            }
            GenTerm::By(steps) => self.check_tactic_steps(steps),
            GenTerm::Type(l) | GenTerm::Sort(l) => self.check_level(l),
            GenTerm::Slot(s) => {
                if !self.declared.contains(s) {
                    return Err(NotationError::new(
                        "E-GEN-NOTE",
                        format!("句式「{}」展开式引用了未声明的占位符「{}」", self.pattern, s),
                    ));
                }
                if self.binder_slots.contains(s) {
                    if !self.active_binders.iter().any(|b| b == s) {
                        return Err(NotationError::new(
                            "E-GEN-NOTE",
                            format!(
                                "句式「{}」的绑定槽「{}」只能在其绑定作用域内引用，不得在作用域外使用",
                                self.pattern, s
                            ),
                        ));
                    }
                    return Ok(());
                }
                self.used_expr_slots.insert(s.clone());
                if !self.ty_owners.contains_key(s) {
                    let cur_scope: BTreeSet<String> = self.active_binders.iter().cloned().collect();
                    if let Some(prev) = self.hole_scopes.get(s) {
                        if *prev != cur_scope {
                            return Err(NotationError::new(
                                "E-GEN-NOTE",
                                format!(
                                    "句式「{}」的占位符「{}」在展开式中同时出现在不同绑定槽作用域下（作用域不一致）",
                                    self.pattern, s
                                ),
                            ));
                        }
                    } else {
                        self.hole_scopes.insert(s.clone(), cur_scope);
                    }
                }
                Ok(())
            }
            GenTerm::Inst { levels, .. } => {
                for l in levels {
                    self.check_level(l)?;
                }
                Ok(())
            }
            GenTerm::Arrow { doms, cod } => {
                for d in doms {
                    self.check(d)?;
                }
                self.check(cod)
            }
            GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
                let outer = self.active_binders.len();
                for b in binders {
                    self.check(&b.ty)?;
                    if b.origin == BinderOrigin::Slot {
                        self.push_binder_slot(&b.name)?;
                    }
                }
                let res = self.check(body);
                self.active_binders.truncate(outer);
                res
            }
            GenTerm::App { head, args } => {
                self.check(head)?;
                for a in args {
                    self.check(a)?;
                }
                Ok(())
            }
            GenTerm::Let { name, ty, val, body, origin } => {
                self.check(ty)?;
                self.check(val)?;
                let outer = self.active_binders.len();
                if *origin == BinderOrigin::Slot {
                    self.push_binder_slot(name)?;
                }
                let res = self.check(body);
                self.active_binders.truncate(outer);
                res
            }
            GenTerm::Fix { name, ty, body, origin } => {
                self.check(ty)?;
                let outer = self.active_binders.len();
                if *origin == BinderOrigin::Slot {
                    self.push_binder_slot(name)?;
                }
                let res = self.check(body);
                self.active_binders.truncate(outer);
                res
            }
            GenTerm::Match { scrutinee, motive, arms, .. } => {
                self.check(scrutinee)?;
                self.check(motive)?;
                for arm in arms {
                    self.check(&arm.body)?;
                }
                Ok(())
            }
            GenTerm::InferType(e)
            | GenTerm::InferCtx(e)
            | GenTerm::InBlank { said: e, .. }
            | GenTerm::Phrase { body: e, .. }
            | GenTerm::Bracketed(e)
            | GenTerm::Blank { said: e, .. } => self.check(e),
            GenTerm::Change { what, body } => {
                for (_, val) in what {
                    self.check(val)?;
                }
                self.check(body)
            }
            GenTerm::EqChain { start, steps } => {
                self.check(start)?;
                for st in steps {
                    self.check(&st.rhs)?;
                    match &st.justification {
                        EqJustification::DefEq => {}
                        EqJustification::Proof(pf) | EqJustification::SymProof(pf) => self.check(pf)?,
                        EqJustification::Rewrite { eq, ctx, .. } => {
                            self.check(eq)?;
                            if let Some(c) = ctx {
                                self.check(c)?;
                            }
                        }
                        EqJustification::RewriteChain(items) => {
                            for item in items {
                                self.check(&item.eq)?;
                                if let Some(c) = &item.ctx {
                                    self.check(c)?;
                                }
                            }
                        }
                    }
                }
                Ok(())
            }
            GenTerm::RuleCall { args, .. } | GenTerm::Construct(args) => {
                for a in args {
                    self.check(a)?;
                }
                Ok(())
            }
            GenTerm::Unpack { scrutinee, body, .. } => {
                self.check(scrutinee)?;
                self.check(body)
            }
            GenTerm::Rewrite { eq, ctx, body, .. } => {
                self.check(eq)?;
                if let Some(c) = ctx {
                    self.check(c)?;
                }
                self.check(body)
            }
            GenTerm::RewriteChain { steps, body } => {
                for item in steps {
                    self.check(&item.eq)?;
                    if let Some(c) = &item.ctx {
                        self.check(c)?;
                    }
                }
                self.check(body)
            }
        }
    }

    fn push_binder_slot(&mut self, name: &str) -> Result<(), NotationError> {
        if !self.binder_slots.contains(name) {
            return Err(NotationError::new(
                "E-GEN-NOTE",
                format!(
                    "句式「{}」展开式将「{}」用作绑定变量槽，但它未以「〔定 {}〕」声明为绑定槽",
                    self.pattern, name, name
                ),
            ));
        }
        if self.active_binders.iter().any(|b| b == name) {
            return Err(NotationError::new(
                "E-GEN-NOTE",
                format!(
                    "句式「{}」展开式在同一作用域内嵌套重复绑定了绑定槽「{}」（仅允许互不相交的兄弟作用域）",
                    self.pattern, name
                ),
            ));
        }
        self.used_binders.insert(String::from(name));
        self.active_binders.push(String::from(name));
        Ok(())
    }

    fn check_level(&mut self, l: &GenLevel) -> Result<(), NotationError> {
        match l {
            GenLevel::Concrete(_) => Ok(()),
            GenLevel::Succ(a) => self.check_level(a),
            GenLevel::Max(a, b) | GenLevel::IMax(a, b) => {
                self.check_level(a)?;
                self.check_level(b)
            }
            GenLevel::InferOf(e) | GenLevel::InferSortOf(e) => self.check(e),
            GenLevel::Omitted => Ok(()),
        }
    }
}

fn collect_slot_enclosing(
    t: &GenTerm,
    binders: &BTreeSet<String>,
    ty_owners: &BTreeMap<String, String>,
    active: &mut Vec<String>,
    out: &mut BTreeMap<String, BTreeSet<String>>,
) {
    match t {
        GenTerm::Prop | GenTerm::Ident(_) | GenTerm::Word(_) | GenTerm::Hole | GenTerm::Omitted | GenTerm::Refl | GenTerm::Rfl => {}
        GenTerm::Simp { lemmas, .. } => {
            for item in lemmas {
                collect_slot_enclosing(&item.eq, binders, ty_owners, active, out);
                if let Some(c) = &item.ctx {
                    collect_slot_enclosing(c, binders, ty_owners, active, out);
                }
            }
        }
        GenTerm::Omega { hints } => {
            if let Some(hs) = hints {
                for h in hs {
                    collect_slot_enclosing(h, binders, ty_owners, active, out);
                }
            }
        }
        GenTerm::By(steps) => collect_slot_enclosing_steps(steps, binders, ty_owners, active, out),
        GenTerm::Type(l) | GenTerm::Sort(l) => collect_level_enclosing(l, binders, ty_owners, active, out),
        GenTerm::Slot(s) => {
            if !binders.contains(s) {
                let mut set: BTreeSet<String> = active.iter().cloned().collect();
                if let Some(owner) = ty_owners.get(s) {
                    set.remove(owner);
                }
                out.entry(s.clone()).or_default().extend(set);
            }
        }
        GenTerm::Inst { levels, .. } => {
            for l in levels {
                collect_level_enclosing(l, binders, ty_owners, active, out);
            }
        }
        GenTerm::Arrow { doms, cod } => {
            for d in doms {
                collect_slot_enclosing(d, binders, ty_owners, active, out);
            }
            collect_slot_enclosing(cod, binders, ty_owners, active, out);
        }
        GenTerm::Forall { binders: bs, body } | GenTerm::Fun { binders: bs, body } => {
            let outer = active.len();
            for b in bs {
                collect_slot_enclosing(&b.ty, binders, ty_owners, active, out);
                if b.origin == BinderOrigin::Slot {
                    active.push(b.name.clone());
                }
            }
            collect_slot_enclosing(body, binders, ty_owners, active, out);
            active.truncate(outer);
        }
        GenTerm::App { head, args } => {
            collect_slot_enclosing(head, binders, ty_owners, active, out);
            for a in args {
                collect_slot_enclosing(a, binders, ty_owners, active, out);
            }
        }
        GenTerm::Let { name, ty, val, body, origin } => {
            collect_slot_enclosing(ty, binders, ty_owners, active, out);
            collect_slot_enclosing(val, binders, ty_owners, active, out);
            let outer = active.len();
            if *origin == BinderOrigin::Slot {
                active.push(name.clone());
            }
            collect_slot_enclosing(body, binders, ty_owners, active, out);
            active.truncate(outer);
        }
        GenTerm::Fix { name, ty, body, origin } => {
            collect_slot_enclosing(ty, binders, ty_owners, active, out);
            let outer = active.len();
            if *origin == BinderOrigin::Slot {
                active.push(name.clone());
            }
            collect_slot_enclosing(body, binders, ty_owners, active, out);
            active.truncate(outer);
        }
        GenTerm::Match { scrutinee, motive, arms, .. } => {
            collect_slot_enclosing(scrutinee, binders, ty_owners, active, out);
            collect_slot_enclosing(motive, binders, ty_owners, active, out);
            for arm in arms {
                collect_slot_enclosing(&arm.body, binders, ty_owners, active, out);
            }
        }
        GenTerm::InferType(e)
        | GenTerm::InferCtx(e)
        | GenTerm::InBlank { said: e, .. }
        | GenTerm::Phrase { body: e, .. }
        | GenTerm::Bracketed(e)
        | GenTerm::Blank { said: e, .. } => collect_slot_enclosing(e, binders, ty_owners, active, out),
        GenTerm::Change { what, body } => {
            for (_, v) in what {
                collect_slot_enclosing(v, binders, ty_owners, active, out);
            }
            collect_slot_enclosing(body, binders, ty_owners, active, out);
        }
        GenTerm::EqChain { start, steps } => {
            collect_slot_enclosing(start, binders, ty_owners, active, out);
            for st in steps {
                collect_slot_enclosing(&st.rhs, binders, ty_owners, active, out);
                match &st.justification {
                    EqJustification::DefEq => {}
                    EqJustification::Proof(pf) | EqJustification::SymProof(pf) => {
                        collect_slot_enclosing(pf, binders, ty_owners, active, out);
                    }
                    EqJustification::Rewrite { eq, ctx, .. } => {
                        collect_slot_enclosing(eq, binders, ty_owners, active, out);
                        if let Some(c) = ctx {
                            collect_slot_enclosing(c, binders, ty_owners, active, out);
                        }
                    }
                    EqJustification::RewriteChain(items) => {
                        for item in items {
                            collect_slot_enclosing(&item.eq, binders, ty_owners, active, out);
                            if let Some(c) = &item.ctx {
                                collect_slot_enclosing(c, binders, ty_owners, active, out);
                            }
                        }
                    }
                }
            }
        }
        GenTerm::RuleCall { args, .. } | GenTerm::Construct(args) => {
            for a in args {
                collect_slot_enclosing(a, binders, ty_owners, active, out);
            }
        }
        GenTerm::Unpack { scrutinee, body, .. } => {
            collect_slot_enclosing(scrutinee, binders, ty_owners, active, out);
            collect_slot_enclosing(body, binders, ty_owners, active, out);
        }
        GenTerm::Rewrite { eq, ctx, body, .. } => {
            collect_slot_enclosing(eq, binders, ty_owners, active, out);
            if let Some(c) = ctx {
                collect_slot_enclosing(c, binders, ty_owners, active, out);
            }
            collect_slot_enclosing(body, binders, ty_owners, active, out);
        }
        GenTerm::RewriteChain { steps, body } => {
            for item in steps {
                collect_slot_enclosing(&item.eq, binders, ty_owners, active, out);
                if let Some(c) = &item.ctx {
                    collect_slot_enclosing(c, binders, ty_owners, active, out);
                }
            }
            collect_slot_enclosing(body, binders, ty_owners, active, out);
        }
    }
}

fn collect_level_enclosing(
    l: &GenLevel,
    binders: &BTreeSet<String>,
    ty_owners: &BTreeMap<String, String>,
    active: &mut Vec<String>,
    out: &mut BTreeMap<String, BTreeSet<String>>,
) {
    match l {
        GenLevel::Concrete(_) | GenLevel::Omitted => {}
        GenLevel::Succ(a) => collect_level_enclosing(a, binders, ty_owners, active, out),
        GenLevel::Max(a, b) | GenLevel::IMax(a, b) => {
            collect_level_enclosing(a, binders, ty_owners, active, out);
            collect_level_enclosing(b, binders, ty_owners, active, out);
        }
        GenLevel::InferOf(e) | GenLevel::InferSortOf(e) => {
            collect_slot_enclosing(e, binders, ty_owners, active, out);
        }
    }
}

/// Collect all `GenTerm::Slot` names referenced in `t`.
pub fn collect_slots(t: &GenTerm, out: &mut BTreeSet<String>) {
    match t {
        GenTerm::Prop | GenTerm::Ident(_) | GenTerm::Word(_) | GenTerm::Hole | GenTerm::Omitted | GenTerm::Refl | GenTerm::Rfl => {}
        GenTerm::Simp { lemmas, .. } => {
            for item in lemmas {
                collect_slots(&item.eq, out);
                if let Some(c) = &item.ctx {
                    collect_slots(c, out);
                }
            }
        }
        GenTerm::Omega { hints } => {
            if let Some(hs) = hints {
                for h in hs {
                    collect_slots(h, out);
                }
            }
        }
        GenTerm::By(steps) => collect_slots_steps(steps, out),
        GenTerm::Type(l) | GenTerm::Sort(l) => collect_level_slots(l, out),
        GenTerm::Slot(s) => {
            out.insert(s.clone());
        }
        GenTerm::Inst { levels, .. } => {
            for l in levels {
                collect_level_slots(l, out);
            }
        }
        GenTerm::Arrow { doms, cod } => {
            for d in doms {
                collect_slots(d, out);
            }
            collect_slots(cod, out);
        }
        GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
            for b in binders {
                collect_slots(&b.ty, out);
            }
            collect_slots(body, out);
        }
        GenTerm::App { head, args } => {
            collect_slots(head, out);
            for a in args {
                collect_slots(a, out);
            }
        }
        GenTerm::Let { ty, val, body, .. } => {
            collect_slots(ty, out);
            collect_slots(val, out);
            collect_slots(body, out);
        }
        GenTerm::Match { scrutinee, motive, arms, .. } => {
            collect_slots(scrutinee, out);
            collect_slots(motive, out);
            for arm in arms {
                collect_slots(&arm.body, out);
            }
        }
        GenTerm::Fix { ty, body, .. } => {
            collect_slots(ty, out);
            collect_slots(body, out);
        }
        GenTerm::InferType(e) | GenTerm::InferCtx(e) | GenTerm::InBlank { said: e, .. }
        | GenTerm::Phrase { body: e, .. } | GenTerm::Bracketed(e) | GenTerm::Blank { said: e, .. } => {
            collect_slots(e, out);
        }
        GenTerm::Change { what, body } => {
            for (_, val) in what {
                collect_slots(val, out);
            }
            collect_slots(body, out);
        }
        GenTerm::EqChain { start, steps } => {
            collect_slots(start, out);
            for st in steps {
                collect_slots(&st.rhs, out);
                match &st.justification {
                    EqJustification::DefEq => {}
                    EqJustification::Proof(pf) | EqJustification::SymProof(pf) => {
                        collect_slots(pf, out);
                    }
                    EqJustification::Rewrite { eq, ctx, .. } => {
                        collect_slots(eq, out);
                        if let Some(c) = ctx {
                            collect_slots(c, out);
                        }
                    }
                    EqJustification::RewriteChain(items) => {
                        for item in items {
                            collect_slots(&item.eq, out);
                            if let Some(c) = &item.ctx {
                                collect_slots(c, out);
                            }
                        }
                    }
                }
            }
        }
        GenTerm::RuleCall { args, .. } => {
            for a in args {
                collect_slots(a, out);
            }
        }
        GenTerm::Unpack { scrutinee, body, .. } => {
            collect_slots(scrutinee, out);
            collect_slots(body, out);
        }
        GenTerm::Construct(elems) => {
            for e in elems {
                collect_slots(e, out);
            }
        }
        GenTerm::Rewrite { eq, ctx, body, .. } => {
            collect_slots(eq, out);
            if let Some(c) = ctx {
                collect_slots(c, out);
            }
            collect_slots(body, out);
        }
        GenTerm::RewriteChain { steps, body } => {
            for item in steps {
                collect_slots(&item.eq, out);
                if let Some(c) = &item.ctx {
                    collect_slots(c, out);
                }
            }
            collect_slots(body, out);
        }
    }
}

fn collect_level_slots(l: &GenLevel, out: &mut BTreeSet<String>) {
    match l {
        GenLevel::Concrete(_) | GenLevel::Omitted => {}
        GenLevel::Succ(a) => collect_level_slots(a, out),
        GenLevel::Max(a, b) | GenLevel::IMax(a, b) => {
            collect_level_slots(a, out);
            collect_level_slots(b, out);
        }
        GenLevel::InferOf(e) | GenLevel::InferSortOf(e) => collect_slots(e, out),
    }
}

/// Show `see` every part of `t`, itself first, also those inside universe levels.
pub(super) fn each_part(t: &GenTerm, see: &mut dyn FnMut(&GenTerm)) {
    see(t);
    match t {
        GenTerm::Prop | GenTerm::Ident(_) | GenTerm::Word(_) | GenTerm::Slot(_) | GenTerm::Hole
        | GenTerm::Omitted | GenTerm::Refl | GenTerm::Rfl => {}
        GenTerm::Simp { lemmas, .. } => {
            for item in lemmas {
                each_part(&item.eq, see);
                if let Some(c) = &item.ctx {
                    each_part(c, see);
                }
            }
        }
        GenTerm::Omega { hints } => {
            if let Some(hs) = hints {
                for h in hs {
                    each_part(h, see);
                }
            }
        }
        GenTerm::By(steps) => each_part_steps(steps, see),
        GenTerm::Type(l) | GenTerm::Sort(l) => each_part_of_level(l, see),
        GenTerm::Inst { levels, .. } => levels.iter().for_each(|l| each_part_of_level(l, see)),
        GenTerm::Arrow { doms, cod } => {
            doms.iter().for_each(|d| each_part(d, see));
            each_part(cod, see);
        }
        GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
            binders.iter().for_each(|b| each_part(&b.ty, see));
            each_part(body, see);
        }
        GenTerm::App { head, args } => {
            each_part(head, see);
            args.iter().for_each(|a| each_part(a, see));
        }
        GenTerm::Let { ty, val, body, .. } => [ty, val, body].into_iter().for_each(|e| each_part(e, see)),
        GenTerm::Match { scrutinee, motive, arms, .. } => {
            each_part(scrutinee, see);
            each_part(motive, see);
            arms.iter().for_each(|a| each_part(&a.body, see));
        }
        GenTerm::Fix { ty, body, .. } => [ty, body].into_iter().for_each(|e| each_part(e, see)),
        GenTerm::InferType(e) | GenTerm::InferCtx(e) | GenTerm::InBlank { said: e, .. }
        | GenTerm::Phrase { body: e, .. } | GenTerm::Bracketed(e) | GenTerm::Blank { said: e, .. } => each_part(e, see),
        GenTerm::EqChain { start, steps } => {
            each_part(start, see);
            for st in steps {
                each_part(&st.rhs, see);
                match &st.justification {
                    EqJustification::DefEq => {}
                    EqJustification::Proof(e) | EqJustification::SymProof(e) => each_part(e, see),
                    EqJustification::Rewrite { eq: e, ctx, .. } => {
                        each_part(e, see);
                        if let Some(c) = ctx {
                            each_part(c, see);
                        }
                    }
                    EqJustification::RewriteChain(items) => {
                        for item in items {
                            each_part(&item.eq, see);
                            if let Some(c) = &item.ctx {
                                each_part(c, see);
                            }
                        }
                    }
                }
            }
        }
        GenTerm::RuleCall { args, .. } | GenTerm::Construct(args) => args.iter().for_each(|a| each_part(a, see)),
        GenTerm::Unpack { scrutinee, body, .. } => [scrutinee, body].into_iter().for_each(|e| each_part(e, see)),
        GenTerm::Rewrite { eq, ctx, body, .. } => {
            each_part(eq, see);
            if let Some(c) = ctx {
                each_part(c, see);
            }
            each_part(body, see);
        }
        GenTerm::RewriteChain { steps, body } => {
            for item in steps {
                each_part(&item.eq, see);
                if let Some(c) = &item.ctx {
                    each_part(c, see);
                }
            }
            each_part(body, see);
        }
        GenTerm::Change { what, body } => {
            what.iter().for_each(|(_, v)| each_part(v, see));
            each_part(body, see);
        }
    }
}

fn each_part_of_level(l: &GenLevel, see: &mut dyn FnMut(&GenTerm)) {
    match l {
        GenLevel::Concrete(_) | GenLevel::Omitted => {}
        GenLevel::Succ(a) => each_part_of_level(a, see),
        GenLevel::Max(a, b) | GenLevel::IMax(a, b) => [a, b].into_iter().for_each(|l| each_part_of_level(l, see)),
        GenLevel::InferOf(e) | GenLevel::InferSortOf(e) => each_part(e, see),
    }
}

/// The names that `t` itself binds, not those of its parts.
pub(super) fn own_binders(t: &GenTerm) -> Vec<&str> {
    match t {
        GenTerm::Forall { binders, .. } | GenTerm::Fun { binders, .. } => {
            binders.iter().map(|b| b.name.as_str()).collect()
        }
        GenTerm::Let { name, .. } | GenTerm::Fix { name, .. } => vec![name.as_str()],
        GenTerm::Match { arms, .. } => arms.iter().flat_map(|a| &a.binders).map(String::as_str).collect(),
        GenTerm::Unpack { binders, .. } => binders.iter().map(String::as_str).collect(),
        _ => Vec::new(),
    }
}

/// What a term takes from around it.
#[derive(Default)]
pub(super) struct Around {
    /// The words and variables it names.
    pub names: BTreeSet<String>,
    /// The 推 rules it calls.
    pub rules: BTreeSet<String>,
    /// It has a 省境 or a `_`, which can take a variable without naming it.
    pub looks: bool,
}

/// Collect what `t` takes from around it (for capture-avoiding substitution).
/// A `Word` and a `(@ 词 …)` name the defined word also under a binder of that name.
pub(super) fn free_idents(t: &GenTerm, bound: &BTreeSet<String>, out: &mut Around) {
    match t {
        GenTerm::Hole => out.looks = true,
        GenTerm::Prop | GenTerm::Slot(_) | GenTerm::Omitted | GenTerm::Refl | GenTerm::Rfl => {}
        GenTerm::Simp { lemmas, .. } => {
            for item in lemmas {
                free_idents(&item.eq, bound, out);
                if let Some(c) = &item.ctx {
                    free_idents(c, bound, out);
                }
            }
        }
        GenTerm::Omega { hints } => {
            if let Some(hs) = hints {
                for h in hs {
                    free_idents(h, bound, out);
                }
            }
        }
        GenTerm::By(steps) => free_idents_steps(steps, bound, out),
        GenTerm::InBlank { said, .. } | GenTerm::Blank { said, .. } | GenTerm::Phrase { body: said, .. } | GenTerm::Bracketed(said) => {
            free_idents(said, bound, out);
        }
        GenTerm::Change { what, body } => {
            for (name, val) in what {
                out.names.insert(name.clone());
                free_idents(val, bound, out);
            }
            free_idents(body, bound, out);
        }
        GenTerm::Type(l) | GenTerm::Sort(l) => free_idents_level(l, bound, out),
        GenTerm::Ident(s) => {
            if !bound.contains(s) {
                out.names.insert(s.clone());
            }
        }
        GenTerm::Word(s) => {
            out.names.insert(s.clone());
        }
        GenTerm::Inst { name, levels } => {
            out.names.insert(name.clone());
            for l in levels {
                free_idents_level(l, bound, out);
            }
        }
        GenTerm::Arrow { doms, cod } => {
            for d in doms {
                free_idents(d, bound, out);
            }
            free_idents(cod, bound, out);
        }
        GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
            let mut b2 = bound.clone();
            for b in binders {
                free_idents(&b.ty, &b2, out);
                if b.origin != BinderOrigin::Slot {
                    b2.insert(b.name.clone());
                }
            }
            free_idents(body, &b2, out);
        }
        GenTerm::App { head, args } => {
            free_idents(head, bound, out);
            for a in args {
                free_idents(a, bound, out);
            }
        }
        GenTerm::Let { name, ty, val, body, origin } => {
            free_idents(ty, bound, out);
            free_idents(val, bound, out);
            let mut b2 = bound.clone();
            if *origin != BinderOrigin::Slot {
                b2.insert(name.clone());
            }
            free_idents(body, &b2, out);
        }
        GenTerm::Match { scrutinee, convoy, motive, arms } => {
            free_idents(scrutinee, bound, out);
            for h in convoy {
                if !bound.contains(h) {
                    out.names.insert(h.clone());
                }
            }
            free_idents(motive, bound, out);
            for arm in arms {
                if arm.pats.is_empty() {
                    out.names.insert(arm.ctor.clone());
                } else {
                    let mut ctors = Vec::new();
                    for p in &arm.pats {
                        p.collect_ctors(&mut ctors);
                    }
                    for c in ctors {
                        out.names.insert(c);
                    }
                }
                let mut b2 = bound.clone();
                for bn in &arm.binders {
                    b2.insert(bn.clone());
                }
                free_idents(&arm.body, &b2, out);
            }
        }
        GenTerm::Fix { name, ty, body, origin } => {
            free_idents(ty, bound, out);
            let mut b2 = bound.clone();
            if *origin != BinderOrigin::Slot {
                b2.insert(name.clone());
            }
            free_idents(body, &b2, out);
        }
        GenTerm::InferType(e) => free_idents(e, bound, out),
        GenTerm::InferCtx(e) => {
            out.looks = true;
            free_idents(e, bound, out);
        }
        GenTerm::EqChain { start, steps } => {
            free_idents(start, bound, out);
            for st in steps {
                free_idents(&st.rhs, bound, out);
                match &st.justification {
                    EqJustification::DefEq => {}
                    EqJustification::Proof(pf) | EqJustification::SymProof(pf) => {
                        free_idents(pf, bound, out);
                    }
                    EqJustification::Rewrite { eq, ctx, .. } => {
                        free_idents(eq, bound, out);
                        if let Some(c) = ctx {
                            free_idents(c, bound, out);
                        }
                    }
                    EqJustification::RewriteChain(items) => {
                        for item in items {
                            free_idents(&item.eq, bound, out);
                            if let Some(c) = &item.ctx {
                                free_idents(c, bound, out);
                            }
                        }
                    }
                }
            }
        }
        GenTerm::RuleCall { rule, args } => {
            out.rules.insert(rule.clone());
            for a in args {
                free_idents(a, bound, out);
            }
        }
        GenTerm::Unpack { scrutinee, binders, body } => {
            free_idents(scrutinee, bound, out);
            let mut inner = bound.clone();
            for b in binders {
                inner.insert(b.clone());
            }
            free_idents(body, &inner, out);
        }
        GenTerm::Construct(elems) => {
            for e in elems {
                free_idents(e, bound, out);
            }
        }
        GenTerm::Rewrite { eq, ctx, body, .. } => {
            free_idents(eq, bound, out);
            if let Some(c) = ctx {
                free_idents(c, bound, out);
            }
            free_idents(body, bound, out);
        }
        GenTerm::RewriteChain { steps, body } => {
            for item in steps {
                free_idents(&item.eq, bound, out);
                if let Some(c) = &item.ctx {
                    free_idents(c, bound, out);
                }
            }
            free_idents(body, bound, out);
        }
    }
}

fn free_idents_level(l: &GenLevel, bound: &BTreeSet<String>, out: &mut Around) {
    match l {
        GenLevel::Concrete(_) | GenLevel::Omitted => {}
        GenLevel::Succ(a) => free_idents_level(a, bound, out),
        GenLevel::Max(a, b) | GenLevel::IMax(a, b) => {
            free_idents_level(a, bound, out);
            free_idents_level(b, bound, out);
        }
        GenLevel::InferOf(e) | GenLevel::InferSortOf(e) => free_idents(e, bound, out),
    }
}

/// Settle a template by itself: its own words become [`GenTerm::Word`], a
/// binder that shares a name with one of them is renamed, any `FromSlot` from
/// an inner expanded template becomes `Own` (it belongs to this template's body),
/// and `BinderOrigin::Slot` stays untouched for later instantiation.
pub(super) fn close_template(template: &GenTerm) -> GenTerm {
    instantiate_template_inner(
        template,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &BTreeMap::new(),
        true,
    )
}

/// Capture-avoiding instantiation of `GenTerm::Slot(k)` using `env`. What the
/// template says outside its own binders stays its author's, never the reader's.
pub fn instantiate_template(
    template: &GenTerm,
    env: &BTreeMap<String, GenTerm>,
) -> GenTerm {
    instantiate_template_inner(template, env, &BTreeMap::new(), &BTreeMap::new(), false)
}

/// Capture-avoiding instantiation supporting both expression slots (`expr_env`)
/// and binder slots (`binder_env`), where `bound_by[slot]` lists the binder
/// slots that capture into `slot`.
pub fn instantiate_template_with_binders(
    template: &GenTerm,
    expr_env: &BTreeMap<String, GenTerm>,
    binder_env: &BTreeMap<String, String>,
    bound_by: &BTreeMap<String, BTreeSet<String>>,
) -> GenTerm {
    instantiate_template_inner(template, expr_env, binder_env, bound_by, false)
}

fn instantiate_template_inner(
    template: &GenTerm,
    expr_env: &BTreeMap<String, GenTerm>,
    binder_env: &BTreeMap<String, String>,
    bound_by: &BTreeMap<String, BTreeSet<String>>,
    closing: bool,
) -> GenTerm {
    let empty = BTreeSet::new();
    let mut template_around = Around::default();
    free_idents(template, &empty, &mut template_around);
    let mut avoid = template_around.names.clone();
    let mut slot_frees: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (k, v) in expr_env {
        let mut ar = Around::default();
        free_idents(v, &empty, &mut ar);
        avoid.extend(ar.names.iter().cloned());
        slot_frees.insert(k.clone(), ar.names);
    }
    for u in binder_env.values() {
        if u != "_" {
            avoid.insert(u.clone());
        }
    }
    let ctx = SubstCtx {
        expr_env,
        binder_env,
        bound_by,
        template_words: &template_around.names,
        slot_frees: &slot_frees,
        avoid: &avoid,
        closing,
    };
    let mut state = SubstState::default();
    subst_slots(template, &ctx, &mut state)
}

struct SubstCtx<'a> {
    expr_env: &'a BTreeMap<String, GenTerm>,
    binder_env: &'a BTreeMap<String, String>,
    bound_by: &'a BTreeMap<String, BTreeSet<String>>,
    template_words: &'a BTreeSet<String>,
    slot_frees: &'a BTreeMap<String, BTreeSet<String>>,
    avoid: &'a BTreeSet<String>,
    closing: bool,
}

struct OwnEntry {
    said: String,
    now: String,
    is_user_slot: bool,
    hidden_here: bool,
}

#[derive(Default)]
struct SubstState {
    own: Vec<OwnEntry>,
    /// Active instantiated binder-slot renames `(slot_name, user_name, actual_name)`.
    active_slot_renames: Vec<(String, String, String)>,
}

/// Bind a template-own binder `name`, under a fresh name if `name` is spoken for.
fn bind_own_name(name: &str, state: &mut SubstState, avoid: &BTreeSet<String>) -> String {
    let mut new = String::from(name);
    let mut k = 0u32;
    while name != "_"
        && (avoid.contains(&new)
            || state
                .own
                .iter()
                .any(|e| (!e.is_user_slot && e.said != name && e.now == new) || (e.is_user_slot && e.now == new)))
    {
        new = format!("{name}_g{k}");
        k += 1;
    }
    state.own.push(OwnEntry {
        said: String::from(name),
        now: new.clone(),
        is_user_slot: false,
        hidden_here: false,
    });
    new
}

/// Bind a `BinderOrigin::Slot` named `slot` (or keep it intact during `close_template`).
fn bind_slot_name(slot: &str, ctx: &SubstCtx<'_>, state: &mut SubstState) -> (String, BinderOrigin) {
    let Some(user_name) = ctx.binder_env.get(slot) else {
        // Closing template: keep binder slot intact, do not rename.
        state.own.push(OwnEntry {
            said: String::from(slot),
            now: String::from(slot),
            is_user_slot: true,
            hidden_here: false,
        });
        return (String::from(slot), BinderOrigin::Slot);
    };
    if user_name == "_" {
        state.own.push(OwnEntry {
            said: String::from(slot),
            now: String::from("_"),
            is_user_slot: true,
            hidden_here: false,
        });
        return (String::from("_"), BinderOrigin::FromSlot);
    }
    let collides_unbound_slot = ctx.slot_frees.iter().any(|(k, frees)| {
        let is_bound = ctx.bound_by.get(k).is_some_and(|bs| bs.contains(slot));
        !is_bound && frees.contains(user_name)
    });
    let collides_active = state.own.iter().any(|e| e.now == *user_name);
    let needs_rename = ctx.template_words.contains(user_name) || collides_unbound_slot || collides_active;
    let actual = if !needs_rename {
        user_name.clone()
    } else {
        let mut cand = format!("{user_name}_g0");
        let mut k = 1u32;
        while ctx.avoid.contains(&cand) || state.own.iter().any(|e| e.now == cand) {
            cand = format!("{user_name}_g{k}");
            k += 1;
        }
        cand
    };
    state.own.push(OwnEntry {
        said: String::from(slot),
        now: actual.clone(),
        is_user_slot: true,
        hidden_here: false,
    });
    state
        .active_slot_renames
        .push((String::from(slot), user_name.clone(), actual.clone()));
    (actual, BinderOrigin::FromSlot)
}

/// Capture-avoidingly rename free occurrences of `from -> to` in `t` (skipping
/// `Word`, `Inst`, `Hole`, and any inner binder that shadows `from`).
fn rename_free_idents(t: &GenTerm, renames: &BTreeMap<String, String>) -> GenTerm {
    if renames.is_empty() {
        return t.clone();
    }
    let mut blocked = BTreeSet::new();
    let mut avoid: BTreeSet<String> = renames.values().cloned().collect();
    let mut ar = Around::default();
    free_idents(t, &BTreeSet::new(), &mut ar);
    avoid.extend(ar.names);
    rename_rec(t, renames, &mut blocked, &avoid)
}

fn rename_level_rec(
    l: &GenLevel,
    renames: &BTreeMap<String, String>,
    blocked: &mut BTreeSet<String>,
    avoid: &BTreeSet<String>,
) -> GenLevel {
    match l {
        GenLevel::Concrete(c) => GenLevel::Concrete(c.clone()),
        GenLevel::Omitted => GenLevel::Omitted,
        GenLevel::Succ(a) => GenLevel::Succ(Box::new(rename_level_rec(a, renames, blocked, avoid))),
        GenLevel::Max(a, b) => GenLevel::Max(
            Box::new(rename_level_rec(a, renames, blocked, avoid)),
            Box::new(rename_level_rec(b, renames, blocked, avoid)),
        ),
        GenLevel::IMax(a, b) => GenLevel::IMax(
            Box::new(rename_level_rec(a, renames, blocked, avoid)),
            Box::new(rename_level_rec(b, renames, blocked, avoid)),
        ),
        GenLevel::InferOf(e) => GenLevel::InferOf(Box::new(rename_rec(e, renames, blocked, avoid))),
        GenLevel::InferSortOf(e) => GenLevel::InferSortOf(Box::new(rename_rec(e, renames, blocked, avoid))),
    }
}

fn rename_rec(
    t: &GenTerm,
    renames: &BTreeMap<String, String>,
    blocked: &mut BTreeSet<String>,
    avoid: &BTreeSet<String>,
) -> GenTerm {
    match t {
        GenTerm::Prop | GenTerm::Word(_) | GenTerm::Slot(_) | GenTerm::Hole | GenTerm::Omitted | GenTerm::Refl | GenTerm::Rfl => {
            t.clone()
        }
        GenTerm::Simp { lemmas, unfold } => GenTerm::Simp {
            lemmas: lemmas
                .iter()
                .map(|it| RewriteItem {
                    eq: rename_rec(&it.eq, renames, blocked, avoid),
                    reverse: it.reverse,
                    ctx: it.ctx.as_ref().map(|c| rename_rec(c, renames, blocked, avoid)),
                })
                .collect(),
            unfold: *unfold,
        },
        GenTerm::Omega { hints } => GenTerm::Omega {
            hints: hints
                .as_ref()
                .map(|hs| hs.iter().map(|h| rename_rec(h, renames, blocked, avoid)).collect()),
        },
        GenTerm::By(steps) => GenTerm::By(rename_steps(steps, renames, blocked, avoid)),
        GenTerm::Type(l) => GenTerm::Type(rename_level_rec(l, renames, blocked, avoid)),
        GenTerm::Sort(l) => GenTerm::Sort(rename_level_rec(l, renames, blocked, avoid)),
        GenTerm::Ident(s) => {
            if !blocked.contains(s) {
                if let Some(to) = renames.get(s) {
                    return GenTerm::Ident(to.clone());
                }
            }
            t.clone()
        }
        GenTerm::Inst { name, levels } => GenTerm::Inst {
            name: name.clone(),
            levels: levels.iter().map(|l| rename_level_rec(l, renames, blocked, avoid)).collect(),
        },
        GenTerm::Arrow { doms, cod } => GenTerm::Arrow {
            doms: doms.iter().map(|d| rename_rec(d, renames, blocked, avoid)).collect(),
            cod: Box::new(rename_rec(cod, renames, blocked, avoid)),
        },
        GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
            let is_pi = matches!(t, GenTerm::Forall { .. });
            let mut local_blocked = blocked.clone();
            let mut local_renames = renames.clone();
            let mut new_bs = Vec::with_capacity(binders.len());
            for b in binders {
                let ty = rename_rec(&b.ty, &local_renames, &mut local_blocked, avoid);
                let new_name = if b.name != "_" && local_renames.values().any(|v| v == &b.name) {
                    let mut cand = format!("{}_r0", b.name);
                    let mut k = 1u32;
                    while avoid.contains(&cand) || local_renames.values().any(|v| v == &cand) {
                        cand = format!("{}_r{k}", b.name);
                        k += 1;
                    }
                    local_renames.insert(b.name.clone(), cand.clone());
                    local_blocked.remove(&b.name);
                    cand
                } else {
                    local_blocked.insert(b.name.clone());
                    b.name.clone()
                };
                new_bs.push(GenBinder { name: new_name, ty, implicit: b.implicit, instance: b.instance, origin: b.origin });
            }
            let new_body = Box::new(rename_rec(body, &local_renames, &mut local_blocked, avoid));
            if is_pi {
                GenTerm::Forall { binders: new_bs, body: new_body }
            } else {
                GenTerm::Fun { binders: new_bs, body: new_body }
            }
        }
        GenTerm::App { head, args } => GenTerm::App {
            head: Box::new(rename_rec(head, renames, blocked, avoid)),
            args: args.iter().map(|a| rename_rec(a, renames, blocked, avoid)).collect(),
        },
        GenTerm::Let { name, ty, val, body, origin } => {
            let ty = Box::new(rename_rec(ty, renames, blocked, avoid));
            let val = Box::new(rename_rec(val, renames, blocked, avoid));
            let mut local_blocked = blocked.clone();
            let mut local_renames = renames.clone();
            let new_name = if name != "_" && local_renames.values().any(|v| v == name) {
                let mut cand = format!("{name}_r0");
                let mut k = 1u32;
                while avoid.contains(&cand) || local_renames.values().any(|v| v == &cand) {
                    cand = format!("{name}_r{k}");
                    k += 1;
                }
                local_renames.insert(name.clone(), cand.clone());
                local_blocked.remove(name);
                cand
            } else {
                local_blocked.insert(name.clone());
                name.clone()
            };
            let body = Box::new(rename_rec(body, &local_renames, &mut local_blocked, avoid));
            GenTerm::Let { name: new_name, ty, val, body, origin: *origin }
        }
        GenTerm::Fix { name, ty, body, origin } => {
            let ty = Box::new(rename_rec(ty, renames, blocked, avoid));
            let mut local_blocked = blocked.clone();
            let mut local_renames = renames.clone();
            let new_name = if name != "_" && local_renames.values().any(|v| v == name) {
                let mut cand = format!("{name}_r0");
                let mut k = 1u32;
                while avoid.contains(&cand) || local_renames.values().any(|v| v == &cand) {
                    cand = format!("{name}_r{k}");
                    k += 1;
                }
                local_renames.insert(name.clone(), cand.clone());
                local_blocked.remove(name);
                cand
            } else {
                local_blocked.insert(name.clone());
                name.clone()
            };
            let body = Box::new(rename_rec(body, &local_renames, &mut local_blocked, avoid));
            GenTerm::Fix { name: new_name, ty, body, origin: *origin }
        }
        GenTerm::Match { scrutinee, convoy, motive, arms } => GenTerm::Match {
            scrutinee: Box::new(rename_rec(scrutinee, renames, blocked, avoid)),
            convoy: convoy
                .iter()
                .map(|h| {
                    if blocked.contains(h) {
                        h.clone()
                    } else {
                        renames.get(h).cloned().unwrap_or_else(|| h.clone())
                    }
                })
                .collect(),
            motive: Box::new(rename_rec(motive, renames, blocked, avoid)),
            arms: arms
                .iter()
                .map(|arm| {
                    let mut lb = blocked.clone();
                    for bn in &arm.binders {
                        lb.insert(bn.clone());
                    }
                    GenArm {
                        ctor: arm.ctor.clone(),
                        binders: arm.binders.clone(),
                        pats: arm.pats.clone(),
                        body: rename_rec(&arm.body, renames, &mut lb, avoid),
                    }
                })
                .collect(),
        },
        GenTerm::InferType(e) => GenTerm::InferType(Box::new(rename_rec(e, renames, blocked, avoid))),
        GenTerm::InferCtx(e) => GenTerm::InferCtx(Box::new(rename_rec(e, renames, blocked, avoid))),
        GenTerm::InBlank { hidden, said } => GenTerm::InBlank {
            hidden: hidden.clone(),
            said: Box::new(rename_rec(said, renames, blocked, avoid)),
        },
        GenTerm::EqChain { start, steps } => GenTerm::EqChain {
            start: Box::new(rename_rec(start, renames, blocked, avoid)),
            steps: steps
                .iter()
                .map(|st| EqStep {
                    rhs: rename_rec(&st.rhs, renames, blocked, avoid),
                    justification: match &st.justification {
                        EqJustification::DefEq => EqJustification::DefEq,
                        EqJustification::Proof(pf) => EqJustification::Proof(rename_rec(pf, renames, blocked, avoid)),
                        EqJustification::SymProof(pf) => EqJustification::SymProof(rename_rec(pf, renames, blocked, avoid)),
                        EqJustification::Rewrite { eq, reverse, ctx } => EqJustification::Rewrite {
                            eq: rename_rec(eq, renames, blocked, avoid),
                            reverse: *reverse,
                            ctx: ctx.as_ref().map(|c| rename_rec(c, renames, blocked, avoid)),
                        },
                        EqJustification::RewriteChain(items) => EqJustification::RewriteChain(
                            items
                                .iter()
                                .map(|item| RewriteItem {
                                    eq: rename_rec(&item.eq, renames, blocked, avoid),
                                    reverse: item.reverse,
                                    ctx: item.ctx.as_ref().map(|c| rename_rec(c, renames, blocked, avoid)),
                                })
                                .collect(),
                        ),
                    },
                })
                .collect(),
        },
        GenTerm::RuleCall { rule, args } => GenTerm::RuleCall {
            rule: rule.clone(),
            args: args.iter().map(|a| rename_rec(a, renames, blocked, avoid)).collect(),
        },
        GenTerm::Unpack { scrutinee, binders, body } => {
            let scrutinee = Box::new(rename_rec(scrutinee, renames, blocked, avoid));
            let mut lb = blocked.clone();
            for bn in binders {
                lb.insert(bn.clone());
            }
            let body = Box::new(rename_rec(body, renames, &mut lb, avoid));
            GenTerm::Unpack { scrutinee, binders: binders.clone(), body }
        }
        GenTerm::Construct(elems) => GenTerm::Construct(
            elems.iter().map(|e| rename_rec(e, renames, blocked, avoid)).collect(),
        ),
        GenTerm::Rewrite { eq, reverse, ctx, body } => GenTerm::Rewrite {
            eq: Box::new(rename_rec(eq, renames, blocked, avoid)),
            reverse: *reverse,
            ctx: ctx.as_ref().map(|c| Box::new(rename_rec(c, renames, blocked, avoid))),
            body: Box::new(rename_rec(body, renames, blocked, avoid)),
        },
        GenTerm::RewriteChain { steps, body } => GenTerm::RewriteChain {
            steps: steps
                .iter()
                .map(|item| RewriteItem {
                    eq: rename_rec(&item.eq, renames, blocked, avoid),
                    reverse: item.reverse,
                    ctx: item.ctx.as_ref().map(|c| rename_rec(c, renames, blocked, avoid)),
                })
                .collect(),
            body: Box::new(rename_rec(body, renames, blocked, avoid)),
        },
        GenTerm::Change { what, body } => GenTerm::Change {
            what: what.iter().map(|(n, v)| (n.clone(), rename_rec(v, renames, blocked, avoid))).collect(),
            body: Box::new(rename_rec(body, renames, blocked, avoid)),
        },
        GenTerm::Phrase { words, body } => GenTerm::Phrase {
            words: words.clone(),
            body: Box::new(rename_rec(body, renames, blocked, avoid)),
        },
        GenTerm::Blank { at, said } => GenTerm::Blank {
            at: *at,
            said: Box::new(rename_rec(said, renames, blocked, avoid)),
        },
        GenTerm::Bracketed(e) => GenTerm::Bracketed(Box::new(rename_rec(e, renames, blocked, avoid))),
    }
}

/// What the reader said, put into a blank with `state.own` around it. It is
/// only marked if it can take a variable without naming it, by itself or by a rule,
/// and only hides template-own binders (keeping user binder-slot variables visible).
fn in_blank(said: &GenTerm, state: &SubstState) -> GenTerm {
    let hidden: Vec<usize> = state
        .own
        .iter()
        .rev()
        .filter(|e| !e.hidden_here)
        .enumerate()
        .filter(|(_, e)| !e.is_user_slot)
        .map(|(off, _)| off)
        .collect();
    if hidden.is_empty() {
        return said.clone();
    }
    let mut around = Around::default();
    free_idents(said, &BTreeSet::new(), &mut around);
    if !(around.looks || !around.rules.is_empty()) {
        return said.clone();
    }
    GenTerm::InBlank { hidden, said: Box::new(said.clone()) }
}

fn subst_slots_level(l: &GenLevel, ctx: &SubstCtx<'_>, state: &mut SubstState) -> GenLevel {
    match l {
        GenLevel::Concrete(c) => GenLevel::Concrete(c.clone()),
        GenLevel::Omitted => GenLevel::Omitted,
        GenLevel::Succ(a) => GenLevel::Succ(Box::new(subst_slots_level(a, ctx, state))),
        GenLevel::Max(a, b) => GenLevel::Max(
            Box::new(subst_slots_level(a, ctx, state)),
            Box::new(subst_slots_level(b, ctx, state)),
        ),
        GenLevel::IMax(a, b) => GenLevel::IMax(
            Box::new(subst_slots_level(a, ctx, state)),
            Box::new(subst_slots_level(b, ctx, state)),
        ),
        GenLevel::InferOf(e) => GenLevel::InferOf(Box::new(subst_slots(e, ctx, state))),
        GenLevel::InferSortOf(e) => GenLevel::InferSortOf(Box::new(subst_slots(e, ctx, state))),
    }
}

fn subst_slots(t: &GenTerm, ctx: &SubstCtx<'_>, state: &mut SubstState) -> GenTerm {
    match t {
        GenTerm::Prop => GenTerm::Prop,
        GenTerm::Hole => GenTerm::Hole,
        GenTerm::Omitted => GenTerm::Omitted,
        GenTerm::Refl => GenTerm::Refl,
        GenTerm::Rfl => GenTerm::Rfl,
        GenTerm::Simp { lemmas, unfold } => GenTerm::Simp {
            lemmas: lemmas
                .iter()
                .map(|it| RewriteItem {
                    eq: subst_slots(&it.eq, ctx, state),
                    reverse: it.reverse,
                    ctx: it.ctx.as_ref().map(|c| subst_slots(c, ctx, state)),
                })
                .collect(),
            unfold: *unfold,
        },
        GenTerm::Omega { hints } => GenTerm::Omega {
            hints: hints
                .as_ref()
                .map(|hs| hs.iter().map(|h| subst_slots(h, ctx, state)).collect()),
        },
        GenTerm::By(steps) => GenTerm::By(subst_slots_steps(steps, ctx, state)),
        GenTerm::Type(l) => GenTerm::Type(subst_slots_level(l, ctx, state)),
        GenTerm::Sort(l) => GenTerm::Sort(subst_slots_level(l, ctx, state)),
        GenTerm::Ident(s) => match state.own.iter().rev().find(|e| !e.hidden_here && !e.is_user_slot && e.said == *s) {
            Some(e) => GenTerm::Ident(e.now.clone()),
            None => GenTerm::Word(s.clone()),
        },
        GenTerm::Word(s) => GenTerm::Word(s.clone()),
        GenTerm::Slot(s) => {
            if ctx.binder_env.contains_key(s) {
                if let Some(e) = state.own.iter().rev().find(|e| !e.hidden_here && e.is_user_slot && e.said == *s) {
                    return GenTerm::Ident(e.now.clone());
                }
            }
            if let Some(said) = ctx.expr_env.get(s) {
                let mut renames = BTreeMap::new();
                if let Some(enclosing) = ctx.bound_by.get(s) {
                    for (slot_name, user_name, actual_name) in &state.active_slot_renames {
                        if enclosing.contains(slot_name) && user_name != actual_name && user_name != "_" {
                            renames.insert(user_name.clone(), actual_name.clone());
                        }
                    }
                }
                let renamed = rename_free_idents(said, &renames);
                return in_blank(&renamed, state);
            }
            t.clone()
        }
        GenTerm::InBlank { hidden, said } => {
            // `said` cannot see the entries at active reverse offsets `hidden`.
            let visible_indices: Vec<usize> = state
                .own
                .iter()
                .enumerate()
                .rev()
                .filter(|(_, e)| !e.hidden_here)
                .map(|(idx, _)| idx)
                .collect();
            let mut masked = Vec::new();
            for &off in hidden {
                if let Some(&idx) = visible_indices.get(off) {
                    state.own[idx].hidden_here = true;
                    masked.push(idx);
                }
            }
            let said = Box::new(subst_slots(said, ctx, state));
            for idx in masked {
                state.own[idx].hidden_here = false;
            }
            GenTerm::InBlank { hidden: hidden.clone(), said }
        }
        GenTerm::Inst { name, levels } => GenTerm::Inst {
            name: name.clone(),
            levels: levels.iter().map(|l| subst_slots_level(l, ctx, state)).collect(),
        },
        GenTerm::Arrow { doms, cod } => GenTerm::Arrow {
            doms: doms.iter().map(|d| subst_slots(d, ctx, state)).collect(),
            cod: Box::new(subst_slots(cod, ctx, state)),
        },
        GenTerm::Forall { binders, body } | GenTerm::Fun { binders, body } => {
            let is_pi = matches!(t, GenTerm::Forall { .. });
            let outer_own = state.own.len();
            let outer_ren = state.active_slot_renames.len();
            let mut new_binders = Vec::with_capacity(binders.len());
            for b in binders {
                let ty = subst_slots(&b.ty, ctx, state);
                let (new_name, new_origin) = match b.origin {
                    BinderOrigin::Slot => bind_slot_name(&b.name, ctx, state),
                    BinderOrigin::Own | BinderOrigin::FromSlot => {
                        let n = bind_own_name(&b.name, state, ctx.avoid);
                        let orig = if ctx.closing { BinderOrigin::Own } else { b.origin };
                        (n, orig)
                    }
                };
                new_binders.push(GenBinder { name: new_name, ty, implicit: b.implicit, instance: b.instance, origin: new_origin });
            }
            let new_body = Box::new(subst_slots(body, ctx, state));
            state.own.truncate(outer_own);
            state.active_slot_renames.truncate(outer_ren);
            if is_pi {
                GenTerm::Forall { binders: new_binders, body: new_body }
            } else {
                GenTerm::Fun { binders: new_binders, body: new_body }
            }
        }
        GenTerm::App { head, args } => GenTerm::App {
            head: Box::new(subst_slots(head, ctx, state)),
            args: args.iter().map(|a| subst_slots(a, ctx, state)).collect(),
        },
        GenTerm::Let { name, ty, val, body, origin } => {
            let ty = Box::new(subst_slots(ty, ctx, state));
            let val = Box::new(subst_slots(val, ctx, state));
            let outer_own = state.own.len();
            let outer_ren = state.active_slot_renames.len();
            let (new_name, new_origin) = match origin {
                BinderOrigin::Slot => bind_slot_name(name, ctx, state),
                BinderOrigin::Own | BinderOrigin::FromSlot => {
                    let n = bind_own_name(name, state, ctx.avoid);
                    let orig = if ctx.closing { BinderOrigin::Own } else { *origin };
                    (n, orig)
                }
            };
            let body = Box::new(subst_slots(body, ctx, state));
            state.own.truncate(outer_own);
            state.active_slot_renames.truncate(outer_ren);
            GenTerm::Let { name: new_name, ty, val, body, origin: new_origin }
        }
        GenTerm::Match { scrutinee, convoy, motive, arms } => {
            let scrutinee = Box::new(subst_slots(scrutinee, ctx, state));
            let convoy = convoy
                .iter()
                .map(|h| {
                    state
                        .own
                        .iter()
                        .rev()
                        .find(|e| !e.hidden_here && !e.is_user_slot && e.said == *h)
                        .map(|e| e.now.clone())
                        .unwrap_or_else(|| h.clone())
                })
                .collect();
            let motive = Box::new(subst_slots(motive, ctx, state));
            let mut new_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                let outer = state.own.len();
                let (new_bs, new_pats) = if arm.pats.is_empty() {
                    let mut bs = Vec::with_capacity(arm.binders.len());
                    for bn in &arm.binders {
                        bs.push(bind_own_name(bn, state, ctx.avoid));
                    }
                    (bs, Vec::new())
                } else {
                    fn subst_pat(
                        p: &GenPat,
                        ctx: &SubstCtx<'_>,
                        state: &mut SubstState,
                        out_bs: &mut Vec<String>,
                    ) -> GenPat {
                        match p {
                            GenPat::Wild => GenPat::Wild,
                            GenPat::Var(v) => {
                                let nv = bind_own_name(v, state, ctx.avoid);
                                out_bs.push(nv.clone());
                                GenPat::Var(nv)
                            }
                            GenPat::Ctor { ctor, args } => GenPat::Ctor {
                                ctor: ctor.clone(),
                                args: args.iter().map(|a| subst_pat(a, ctx, state, out_bs)).collect(),
                            },
                        }
                    }
                    let mut bs = Vec::with_capacity(arm.binders.len());
                    let pats = arm.pats.iter().map(|p| subst_pat(p, ctx, state, &mut bs)).collect();
                    (bs, pats)
                };
                let body = subst_slots(&arm.body, ctx, state);
                state.own.truncate(outer);
                new_arms.push(GenArm { ctor: arm.ctor.clone(), binders: new_bs, pats: new_pats, body });
            }
            GenTerm::Match { scrutinee, convoy, motive, arms: new_arms }
        }
        GenTerm::Fix { name, ty, body, origin } => {
            let ty = Box::new(subst_slots(ty, ctx, state));
            let outer_own = state.own.len();
            let outer_ren = state.active_slot_renames.len();
            let (new_name, new_origin) = match origin {
                BinderOrigin::Slot => bind_slot_name(name, ctx, state),
                BinderOrigin::Own | BinderOrigin::FromSlot => {
                    let n = bind_own_name(name, state, ctx.avoid);
                    let orig = if ctx.closing { BinderOrigin::Own } else { *origin };
                    (n, orig)
                }
            };
            let body = Box::new(subst_slots(body, ctx, state));
            state.own.truncate(outer_own);
            state.active_slot_renames.truncate(outer_ren);
            GenTerm::Fix { name: new_name, ty, body, origin: new_origin }
        }
        GenTerm::InferType(e) => GenTerm::InferType(Box::new(subst_slots(e, ctx, state))),
        GenTerm::InferCtx(e) => GenTerm::InferCtx(Box::new(subst_slots(e, ctx, state))),
        GenTerm::EqChain { start, steps } => GenTerm::EqChain {
            start: Box::new(subst_slots(start, ctx, state)),
            steps: steps
                .iter()
                .map(|st| EqStep {
                    rhs: subst_slots(&st.rhs, ctx, state),
                    justification: match &st.justification {
                        EqJustification::DefEq => EqJustification::DefEq,
                        EqJustification::Proof(pf) => EqJustification::Proof(subst_slots(pf, ctx, state)),
                        EqJustification::SymProof(pf) => EqJustification::SymProof(subst_slots(pf, ctx, state)),
                        EqJustification::Rewrite { eq, reverse, ctx: rw_ctx } => EqJustification::Rewrite {
                            eq: subst_slots(eq, ctx, state),
                            reverse: *reverse,
                            ctx: rw_ctx.as_ref().map(|c| subst_slots(c, ctx, state)),
                        },
                        EqJustification::RewriteChain(items) => EqJustification::RewriteChain(
                            items
                                .iter()
                                .map(|item| RewriteItem {
                                    eq: subst_slots(&item.eq, ctx, state),
                                    reverse: item.reverse,
                                    ctx: item.ctx.as_ref().map(|c| subst_slots(c, ctx, state)),
                                })
                                .collect(),
                        ),
                    },
                })
                .collect(),
        },
        GenTerm::RuleCall { rule, args } => GenTerm::RuleCall {
            rule: rule.clone(),
            args: args.iter().map(|a| subst_slots(a, ctx, state)).collect(),
        },
        GenTerm::Unpack { scrutinee, binders, body } => {
            let scrutinee = Box::new(subst_slots(scrutinee, ctx, state));
            let outer = state.own.len();
            let mut new_bs = Vec::with_capacity(binders.len());
            for bn in binders {
                new_bs.push(bind_own_name(bn, state, ctx.avoid));
            }
            let body = Box::new(subst_slots(body, ctx, state));
            state.own.truncate(outer);
            GenTerm::Unpack { scrutinee, binders: new_bs, body }
        }
        GenTerm::Construct(elems) => GenTerm::Construct(
            elems.iter().map(|e| subst_slots(e, ctx, state)).collect(),
        ),
        GenTerm::Change { what, body } => GenTerm::Change {
            what: what.iter().map(|(n, v)| (n.clone(), subst_slots(v, ctx, state))).collect(),
            body: Box::new(subst_slots(body, ctx, state)),
        },
        // Which blank is which matters where a phrase is used, not inside another's body.
        GenTerm::Phrase { body: e, .. } | GenTerm::Bracketed(e) | GenTerm::Blank { said: e, .. } => {
            subst_slots(e, ctx, state)
        }
        GenTerm::Rewrite { eq, reverse, ctx: rw_ctx, body } => GenTerm::Rewrite {
            eq: Box::new(subst_slots(eq, ctx, state)),
            reverse: *reverse,
            ctx: rw_ctx.as_ref().map(|c| Box::new(subst_slots(c, ctx, state))),
            body: Box::new(subst_slots(body, ctx, state)),
        },
        GenTerm::RewriteChain { steps, body } => GenTerm::RewriteChain {
            steps: steps
                .iter()
                .map(|item| RewriteItem {
                    eq: subst_slots(&item.eq, ctx, state),
                    reverse: item.reverse,
                    ctx: item.ctx.as_ref().map(|c| subst_slots(c, ctx, state)),
                })
                .collect(),
            body: Box::new(subst_slots(body, ctx, state)),
        },
    }
}

/// Canonical deterministic display of a [`GenLevel`].
pub fn fmt_gen_level(l: &GenLevel) -> String {
    match l {
        GenLevel::Concrete(LevelAst::Zero) => String::from("0"),
        GenLevel::Concrete(LevelAst::Lit(n)) => format!("{n}"),
        GenLevel::Concrete(LevelAst::Succ(a)) => format!("(succ {})", fmt_gen_level(&GenLevel::Concrete((**a).clone()))),
        GenLevel::Concrete(LevelAst::Max(a, b)) => format!(
            "(max {} {})",
            fmt_gen_level(&GenLevel::Concrete((**a).clone())),
            fmt_gen_level(&GenLevel::Concrete((**b).clone()))
        ),
        GenLevel::Concrete(LevelAst::IMax(a, b)) => format!(
            "(imax {} {})",
            fmt_gen_level(&GenLevel::Concrete((**a).clone())),
            fmt_gen_level(&GenLevel::Concrete((**b).clone()))
        ),
        GenLevel::Concrete(LevelAst::Param(p)) => p.clone(),
        GenLevel::Succ(a) => format!("(succ {})", fmt_gen_level(a)),
        GenLevel::Max(a, b) => format!("(max {} {})", fmt_gen_level(a), fmt_gen_level(b)),
        GenLevel::IMax(a, b) => format!("(imax {} {})", fmt_gen_level(a), fmt_gen_level(b)),
        GenLevel::InferOf(e) => format!("省阶({})", fmt_gen_term(e)),
        GenLevel::InferSortOf(e) => format!("省型阶({})", fmt_gen_term(e)),
        GenLevel::Omitted => String::from("_"),
    }
}

/// Canonical deterministic display of a [`GenTerm`] (for snapshots & diagnostics).
pub fn fmt_gen_term(t: &GenTerm) -> String {
    match t {
        GenTerm::Prop => String::from("Prop"),
        GenTerm::Type(l) => format!("(Type {})", fmt_gen_level(l)),
        GenTerm::Sort(l) => format!("(Sort {})", fmt_gen_level(l)),
        GenTerm::Ident(s) | GenTerm::Word(s) => s.clone(),
        GenTerm::Slot(s) => format!("〔{s}〕"),
        GenTerm::Inst { name, levels } => {
            let ls: Vec<String> = levels.iter().map(fmt_gen_level).collect();
            format!("(@ {} {})", name, ls.join(" "))
        }
        GenTerm::Arrow { doms, cod } => {
            let mut ps: Vec<String> = doms.iter().map(fmt_gen_term).collect();
            ps.push(fmt_gen_term(cod));
            format!("({})", ps.join(" → "))
        }
        GenTerm::Forall { binders, body } => {
            let bs: Vec<String> = binders.iter().map(fmt_gen_binder).collect();
            format!("(∀ {}, {})", bs.join(" "), fmt_gen_term(body))
        }
        GenTerm::Fun { binders, body } => {
            let bs: Vec<String> = binders.iter().map(fmt_gen_binder).collect();
            format!("(λ {} => {})", bs.join(" "), fmt_gen_term(body))
        }
        GenTerm::App { head, args } => {
            let mut ps = vec![fmt_gen_term(head)];
            ps.extend(args.iter().map(fmt_gen_term));
            format!("({})", ps.join(" "))
        }
        // A question of `carry.rs` is no part of what was said.
        GenTerm::Let { name, body, .. } if name.starts_with(super::elab_bridge::ASK) => fmt_gen_term(body),
        GenTerm::Let { name, ty, val, body, origin } => {
            let nm = fmt_binder_name(name, *origin);
            format!("(let {} : {} := {} in {})", nm, fmt_gen_term(ty), fmt_gen_term(val), fmt_gen_term(body))
        }
        GenTerm::Match { scrutinee, convoy, motive, arms } => {
            let as_: Vec<String> = arms
                .iter()
                .map(|a| {
                    if a.pats.is_empty() {
                        format!("| {} ({}) => {}", a.ctor, a.binders.join(" "), fmt_gen_term(&a.body))
                    } else {
                        let ps: Vec<String> = a.pats.iter().map(GenPat::fmt_pat).collect();
                        format!("| {} => {}", ps.join(", "), fmt_gen_term(&a.body))
                    }
                })
                .collect();
            let convoy_s = if convoy.is_empty() {
                String::new()
            } else {
                format!(" generalizing ({})", convoy.join(", "))
            };
            format!("(match {}{} : {} {{ {} }})", fmt_gen_term(scrutinee), convoy_s, fmt_gen_term(motive), as_.join(" "))
        }
        GenTerm::Fix { name, ty, body, origin } => {
            let nm = fmt_binder_name(name, *origin);
            format!("(fix ({} : {}) => {})", nm, fmt_gen_term(ty), fmt_gen_term(body))
        }
        GenTerm::InferType(e) => format!("省型({})", fmt_gen_term(e)),
        GenTerm::InferCtx(e) => format!("省境({})", fmt_gen_term(e)),
        GenTerm::InBlank { hidden, said } => format!("空格{}({})", hidden.len(), fmt_gen_term(said)),
        GenTerm::EqChain { start, steps } => {
            let mut s = format!("步证[{}", fmt_gen_term(start));
            for st in steps {
                let just = match &st.justification {
                    EqJustification::DefEq => String::from("展"),
                    EqJustification::Proof(pf) => fmt_gen_term(pf),
                    EqJustification::SymProof(pf) => format!("逆 {}", fmt_gen_term(pf)),
                    EqJustification::Rewrite { eq, reverse, ctx } => {
                        let kw = if *reverse { "逆换" } else { "换" };
                        match ctx {
                            Some(c) => format!("{} {} 于 {}", kw, fmt_gen_term(eq), fmt_gen_term(c)),
                            None => format!("{} {}", kw, fmt_gen_term(eq)),
                        }
                    }
                    EqJustification::RewriteChain(items) => {
                        let ps: Vec<String> = items.iter().map(fmt_rewrite_item).collect();
                        format!("换 [{}]", ps.join(", "))
                    }
                };
                s.push_str(&format!(" = {} 由 {}", fmt_gen_term(&st.rhs), just));
            }
            s.push(']');
            s
        }
        GenTerm::RuleCall { rule, args } => {
            let ps: Vec<String> = args.iter().map(fmt_gen_term).collect();
            format!("推 {}({})", rule, ps.join(", "))
        }
        GenTerm::Unpack { scrutinee, binders, body } => {
            format!("拆 {} 得 ({}) ; {}", fmt_gen_term(scrutinee), binders.join(", "), fmt_gen_term(body))
        }
        GenTerm::Hole | GenTerm::Omitted => String::from("_"),
        GenTerm::Construct(elems) => {
            let ps: Vec<String> = elems.iter().map(fmt_gen_term).collect();
            format!("成({})", ps.join(", "))
        }
        GenTerm::Refl => String::from("展"),
        GenTerm::Rfl => String::from("反"),
        GenTerm::Simp { lemmas, unfold } => {
            let ps: Vec<String> = lemmas.iter().map(fmt_rewrite_item).collect();
            if *unfold {
                format!("简证 [{}] 展", ps.join(", "))
            } else {
                format!("简证 [{}]", ps.join(", "))
            }
        }
        GenTerm::Omega { hints } => match hints {
            Some(hs) => {
                let ps: Vec<String> = hs.iter().map(fmt_gen_term).collect();
                format!("算证 [{}]", ps.join(", "))
            }
            None => String::from("算证"),
        },
        GenTerm::By(steps) => {
            let ps: Vec<String> = steps.iter().map(fmt_tactic_step).collect();
            format!("由证 {{ {} }}", ps.join("; "))
        }
        GenTerm::Rewrite { eq, reverse, ctx, body } => {
            let kw = if *reverse { "逆换" } else { "换" };
            match ctx {
                Some(c) => format!("{} {} 于 {} 得 {}", kw, fmt_gen_term(eq), fmt_gen_term(c), fmt_gen_term(body)),
                None => format!("{} {} 得 {}", kw, fmt_gen_term(eq), fmt_gen_term(body)),
            }
        }
        GenTerm::RewriteChain { steps, body } => {
            let ps: Vec<String> = steps.iter().map(fmt_rewrite_item).collect();
            format!("换 [{}] 得 {}", ps.join(", "), fmt_gen_term(body))
        }
        GenTerm::Change { what, body } => {
            let names: Vec<&str> = what.iter().map(|(n, _)| n.as_str()).collect();
            let vals: Vec<String> = what.iter().map(|(_, v)| fmt_gen_term(v)).collect();
            format!("(改 {} 为 {}; {})", names.join("、"), vals.join("、"), fmt_gen_term(body))
        }
        GenTerm::Phrase { body: e, .. } | GenTerm::Bracketed(e) | GenTerm::Blank { said: e, .. } => fmt_gen_term(e),
    }
}

fn fmt_rewrite_item(item: &RewriteItem) -> String {
    let prefix = if item.reverse { "逆 " } else { "" };
    match &item.ctx {
        Some(c) => format!("{}{} 于 {}", prefix, fmt_gen_term(&item.eq), fmt_gen_term(c)),
        None => format!("{}{}", prefix, fmt_gen_term(&item.eq)),
    }
}

fn fmt_binder_name(name: &str, origin: BinderOrigin) -> String {
    if origin == BinderOrigin::Slot {
        format!("〔{name}〕")
    } else {
        String::from(name)
    }
}

fn fmt_gen_binder(b: &GenBinder) -> String {
    let nm = fmt_binder_name(&b.name, b.origin);
    if b.implicit {
        format!("{{{} : {}}}", nm, fmt_gen_term(&b.ty))
    } else {
        format!("({} : {})", nm, fmt_gen_term(&b.ty))
    }
}

impl SlotAudit<'_> {
    fn check_tactic_steps(&mut self, steps: &[GenTacticStep]) -> Result<(), NotationError> {
        for s in steps {
            match s {
                GenTacticStep::Intros(_) | GenTacticStep::Assumption | GenTacticStep::Rfl => {}
                GenTacticStep::Exact(e) => self.check(e)?,
                GenTacticStep::Simp { lemmas, .. } => {
                    for it in lemmas {
                        self.check(&it.eq)?;
                        if let Some(c) = &it.ctx {
                            self.check(c)?;
                        }
                    }
                }
                GenTacticStep::Omega { hints } => {
                    if let Some(hs) = hints {
                        for h in hs {
                            self.check(h)?;
                        }
                    }
                }
                GenTacticStep::SplitCtor { subgoals } => {
                    for sub in subgoals {
                        self.check_tactic_steps(sub)?;
                    }
                }
                GenTacticStep::Induction { arms, .. } => {
                    for arm in arms {
                        self.check_tactic_steps(&arm.body)?;
                    }
                }
            }
        }
        Ok(())
    }
}

fn collect_slot_enclosing_steps(
    steps: &[GenTacticStep],
    binders: &BTreeSet<String>,
    ty_owners: &BTreeMap<String, String>,
    active: &mut Vec<String>,
    out: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for s in steps {
        match s {
            GenTacticStep::Intros(_) | GenTacticStep::Assumption | GenTacticStep::Rfl => {}
            GenTacticStep::Exact(e) => collect_slot_enclosing(e, binders, ty_owners, active, out),
            GenTacticStep::Simp { lemmas, .. } => {
                for it in lemmas {
                    collect_slot_enclosing(&it.eq, binders, ty_owners, active, out);
                    if let Some(c) = &it.ctx {
                        collect_slot_enclosing(c, binders, ty_owners, active, out);
                    }
                }
            }
            GenTacticStep::Omega { hints } => {
                if let Some(hs) = hints {
                    for h in hs {
                        collect_slot_enclosing(h, binders, ty_owners, active, out);
                    }
                }
            }
            GenTacticStep::SplitCtor { subgoals } => {
                for sub in subgoals {
                    collect_slot_enclosing_steps(sub, binders, ty_owners, active, out);
                }
            }
            GenTacticStep::Induction { arms, .. } => {
                for arm in arms {
                    collect_slot_enclosing_steps(&arm.body, binders, ty_owners, active, out);
                }
            }
        }
    }
}

fn collect_slots_steps(steps: &[GenTacticStep], out: &mut BTreeSet<String>) {
    for s in steps {
        match s {
            GenTacticStep::Intros(_) | GenTacticStep::Assumption | GenTacticStep::Rfl => {}
            GenTacticStep::Exact(e) => collect_slots(e, out),
            GenTacticStep::Simp { lemmas, .. } => {
                for it in lemmas {
                    collect_slots(&it.eq, out);
                    if let Some(c) = &it.ctx {
                        collect_slots(c, out);
                    }
                }
            }
            GenTacticStep::Omega { hints } => {
                if let Some(hs) = hints {
                    for h in hs {
                        collect_slots(h, out);
                    }
                }
            }
            GenTacticStep::SplitCtor { subgoals } => {
                for sub in subgoals {
                    collect_slots_steps(sub, out);
                }
            }
            GenTacticStep::Induction { arms, .. } => {
                for arm in arms {
                    collect_slots_steps(&arm.body, out);
                }
            }
        }
    }
}

fn each_part_steps(steps: &[GenTacticStep], see: &mut dyn FnMut(&GenTerm)) {
    for s in steps {
        match s {
            GenTacticStep::Intros(_) | GenTacticStep::Assumption | GenTacticStep::Rfl => {}
            GenTacticStep::Exact(e) => each_part(e, see),
            GenTacticStep::Simp { lemmas, .. } => {
                for it in lemmas {
                    each_part(&it.eq, see);
                    if let Some(c) = &it.ctx {
                        each_part(c, see);
                    }
                }
            }
            GenTacticStep::Omega { hints } => {
                if let Some(hs) = hints {
                    for h in hs {
                        each_part(h, see);
                    }
                }
            }
            GenTacticStep::SplitCtor { subgoals } => {
                for sub in subgoals {
                    each_part_steps(sub, see);
                }
            }
            GenTacticStep::Induction { arms, .. } => {
                for arm in arms {
                    each_part_steps(&arm.body, see);
                }
            }
        }
    }
}

fn free_idents_steps(steps: &[GenTacticStep], bound: &BTreeSet<String>, out: &mut Around) {
    let mut inner = bound.clone();
    for s in steps {
        match s {
            GenTacticStep::Intros(names) => {
                for n in names {
                    inner.insert(n.clone());
                }
            }
            GenTacticStep::Assumption | GenTacticStep::Rfl => {}
            GenTacticStep::Exact(e) => free_idents(e, &inner, out),
            GenTacticStep::Simp { lemmas, .. } => {
                for it in lemmas {
                    free_idents(&it.eq, &inner, out);
                    if let Some(c) = &it.ctx {
                        free_idents(c, &inner, out);
                    }
                }
            }
            GenTacticStep::Omega { hints } => {
                if let Some(hs) = hints {
                    for h in hs {
                        free_idents(h, &inner, out);
                    }
                }
            }
            GenTacticStep::SplitCtor { subgoals } => {
                for sub in subgoals {
                    free_idents_steps(sub, &inner, out);
                }
            }
            GenTacticStep::Induction { target, arms } => {
                if !inner.contains(target) {
                    out.names.insert(target.clone());
                }
                for arm in arms {
                    let mut arm_bound = inner.clone();
                    for b in &arm.binders {
                        arm_bound.insert(b.clone());
                    }
                    free_idents_steps(&arm.body, &arm_bound, out);
                }
            }
        }
    }
}

fn rename_steps(
    steps: &[GenTacticStep],
    renames: &BTreeMap<String, String>,
    blocked: &mut BTreeSet<String>,
    avoid: &BTreeSet<String>,
) -> Vec<GenTacticStep> {
    let mut newly_blocked = Vec::new();
    let mut out = Vec::with_capacity(steps.len());
    for s in steps {
        let mapped = match s {
            GenTacticStep::Intros(names) => {
                for n in names {
                    if blocked.insert(n.clone()) {
                        newly_blocked.push(n.clone());
                    }
                }
                GenTacticStep::Intros(names.clone())
            }
            GenTacticStep::Assumption => GenTacticStep::Assumption,
            GenTacticStep::Rfl => GenTacticStep::Rfl,
            GenTacticStep::Exact(e) => GenTacticStep::Exact(rename_rec(e, renames, blocked, avoid)),
            GenTacticStep::Simp { lemmas, unfold } => GenTacticStep::Simp {
                lemmas: lemmas
                    .iter()
                    .map(|it| RewriteItem {
                        eq: rename_rec(&it.eq, renames, blocked, avoid),
                        reverse: it.reverse,
                        ctx: it.ctx.as_ref().map(|c| rename_rec(c, renames, blocked, avoid)),
                    })
                    .collect(),
                unfold: *unfold,
            },
            GenTacticStep::Omega { hints } => GenTacticStep::Omega {
                hints: hints
                    .as_ref()
                    .map(|hs| hs.iter().map(|h| rename_rec(h, renames, blocked, avoid)).collect()),
            },
            GenTacticStep::SplitCtor { subgoals } => GenTacticStep::SplitCtor {
                subgoals: subgoals
                    .iter()
                    .map(|sub| rename_steps(sub, renames, blocked, avoid))
                    .collect(),
            },
            GenTacticStep::Induction { target, arms } => {
                let new_target = if !blocked.contains(target) {
                    renames.get(target).cloned().unwrap_or_else(|| target.clone())
                } else {
                    target.clone()
                };
                let new_arms = arms
                    .iter()
                    .map(|arm| {
                        let mut arm_new = Vec::new();
                        for b in &arm.binders {
                            if blocked.insert(b.clone()) {
                                arm_new.push(b.clone());
                            }
                        }
                        let body = rename_steps(&arm.body, renames, blocked, avoid);
                        for b in arm_new {
                            blocked.remove(&b);
                        }
                        GenTacticArm {
                            ctor: arm.ctor.clone(),
                            binders: arm.binders.clone(),
                            body,
                        }
                    })
                    .collect();
                GenTacticStep::Induction { target: new_target, arms: new_arms }
            }
        };
        out.push(mapped);
    }
    for n in newly_blocked {
        blocked.remove(&n);
    }
    out
}

fn subst_slots_steps(
    steps: &[GenTacticStep],
    ctx: &SubstCtx<'_>,
    state: &mut SubstState,
) -> Vec<GenTacticStep> {
    let saved = state.own.len();
    let mut out = Vec::with_capacity(steps.len());
    for s in steps {
        let mapped = match s {
            GenTacticStep::Intros(names) => {
                let mut new_names = Vec::with_capacity(names.len());
                for n in names {
                    let chosen = bind_own_name(n, state, &ctx.avoid);
                    new_names.push(chosen);
                }
                GenTacticStep::Intros(new_names)
            }
            GenTacticStep::Assumption => GenTacticStep::Assumption,
            GenTacticStep::Rfl => GenTacticStep::Rfl,
            GenTacticStep::Exact(e) => GenTacticStep::Exact(subst_slots(e, ctx, state)),
            GenTacticStep::Simp { lemmas, unfold } => GenTacticStep::Simp {
                lemmas: lemmas
                    .iter()
                    .map(|it| RewriteItem {
                        eq: subst_slots(&it.eq, ctx, state),
                        reverse: it.reverse,
                        ctx: it.ctx.as_ref().map(|c| subst_slots(c, ctx, state)),
                    })
                    .collect(),
                unfold: *unfold,
            },
            GenTacticStep::Omega { hints } => GenTacticStep::Omega {
                hints: hints
                    .as_ref()
                    .map(|hs| hs.iter().map(|h| subst_slots(h, ctx, state)).collect()),
            },
            GenTacticStep::SplitCtor { subgoals } => GenTacticStep::SplitCtor {
                subgoals: subgoals.iter().map(|sub| subst_slots_steps(sub, ctx, state)).collect(),
            },
            GenTacticStep::Induction { target, arms } => {
                let new_target = match state
                    .own
                    .iter()
                    .rev()
                    .find(|e| !e.hidden_here && !e.is_user_slot && e.said == *target)
                {
                    Some(e) => e.now.clone(),
                    None => target.clone(),
                };
                let new_arms = arms
                    .iter()
                    .map(|arm| {
                        let arm_saved = state.own.len();
                        let binders = arm
                            .binders
                            .iter()
                            .map(|b| bind_own_name(b, state, &ctx.avoid))
                            .collect();
                        let body = subst_slots_steps(&arm.body, ctx, state);
                        state.own.truncate(arm_saved);
                        GenTacticArm { ctor: arm.ctor.clone(), binders, body }
                    })
                    .collect();
                GenTacticStep::Induction { target: new_target, arms: new_arms }
            }
        };
        out.push(mapped);
    }
    state.own.truncate(saved);
    out
}

fn fmt_tactic_step(step: &GenTacticStep) -> String {
    match step {
        GenTacticStep::Intros(names) => format!("入 {}", names.join(", ")),
        GenTacticStep::Assumption => String::from("假"),
        GenTacticStep::Rfl => String::from("反"),
        GenTacticStep::Exact(e) => format!("即 {}", fmt_gen_term(e)),
        GenTacticStep::Simp { lemmas, unfold } => {
            let ps: Vec<String> = lemmas.iter().map(fmt_rewrite_item).collect();
            if *unfold {
                format!("简证 [{}] 展", ps.join(", "))
            } else {
                format!("简证 [{}]", ps.join(", "))
            }
        }
        GenTacticStep::Omega { hints } => match hints {
            Some(hs) => {
                let ps: Vec<String> = hs.iter().map(fmt_gen_term).collect();
                format!("算证 [{}]", ps.join(", "))
            }
            None => String::from("算证"),
        },
        GenTacticStep::SplitCtor { subgoals } => {
            let ps: Vec<String> = subgoals
                .iter()
                .map(|sub| {
                    let inner: Vec<String> = sub.iter().map(fmt_tactic_step).collect();
                    format!("{{ {} }}", inner.join("; "))
                })
                .collect();
            format!("成 {{ {} }}", ps.join("; "))
        }
        GenTacticStep::Induction { target, arms } => {
            let ps: Vec<String> = arms
                .iter()
                .map(|a| {
                    let inner: Vec<String> = a.body.iter().map(fmt_tactic_step).collect();
                    format!("| {} ({}) => {}", a.ctor, a.binders.join(" "), inner.join("; "))
                })
                .collect();
            format!("归 {} {{ {} }}", target, ps.join(" "))
        }
    }
}
