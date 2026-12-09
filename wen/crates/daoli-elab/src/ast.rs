//! Surface AST, elaboration IR (`ETerm`), and declaration metadata.

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_kernel::{ConstId, Level, RoleSlot, Stratum, TaintEffect, Totality};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SurfaceLang {
    En,
    Zh,
    Wen,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinderKind {
    Explicit,
    Implicit,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SLevel {
    Zero,
    Succ(Box<SLevel>),
    Max(Box<SLevel>, Box<SLevel>),
    IMax(Box<SLevel>, Box<SLevel>),
    Param(String),
    Num(u32),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SEff {
    pub stratum: Stratum,
    pub offers: BTreeSet<u32>,
    pub eff_vars: BTreeSet<String>,
}

impl SEff {
    pub fn clean_s1() -> Self {
        Self {
            stratum: Stratum::S1,
            offers: BTreeSet::new(),
            eff_vars: BTreeSet::new(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SBinder {
    pub name: String,
    pub kind: BinderKind,
    pub role: RoleSlot,
    pub dom_eff: Option<SEff>,
    pub ty: Option<SExpr>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SCtor {
    pub name: String,
    pub fields: Vec<SBinder>,
    pub ret: Option<SExpr>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RcasesPat {
    Name(String),
    Tuple(Vec<RcasesPat>),
    Alts(Vec<RcasesPat>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum STactic {
    Intro(Vec<(String, BinderKind)>),
    Apply(SExpr),
    Exact(SExpr),
    Cases(SExpr),
    Induction(SExpr),
    Rfl,
    Decide,
    Rewrite { rev: bool, eq: SExpr },
    Unify(SExpr, SExpr),
    /// `化` / `simp [h₁, …]`: bounded rewriting (`DEq.rec`) + definitional normalization.
    Simp(Vec<SExpr>),
    /// `得 h : T := p` / `have h : T` (explicit type; proof term or new first subgoal).
    Have {
        name: String,
        ty: SExpr,
        proof: Option<SExpr>,
    },
    /// `链 [a = b := p₁; _ = c := p₂]` / `calc`: `DEq` transitivity chain.
    Calc(Vec<(SExpr, SExpr)>),
    /// `算` / `smt`: decidable `Bool`/`DNat`/`QF_LRA` goal via the `daoli-smt` oracle,
    /// re-elaborated into a kernel-checked proof term.
    Smt,
    /// `拆` / `rcases`: zero-TCB recursive destruct of conjunction/exists/struct/sum.
    Rcases {
        scrut: SExpr,
        pat: Option<RcasesPat>,
    },
    /// `立` / `constructor` / `refine`: zero-TCB constructor / witness introduction.
    Constructor(Vec<SExpr>),
    /// `推` / `forward`: bounded 2–4 step forward chaining / modus ponens.
    Forward {
        steps: Option<u32>,
        lemmas: Vec<SExpr>,
    },
    /// `反` / `contradiction` / `exfalso`: zero-TCB contradiction / `False.elim`.
    Contradict(Option<SExpr>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SExpr {
    Sort(SLevel),
    Ident {
        name: String,
        explicit: bool,
        levels: Option<Vec<SLevel>>,
        effs: Option<Vec<SEff>>,
    },
    NatLit(u32),
    Hole(Option<String>),
    AnonCtor(Vec<SExpr>),
    Pi {
        binder: Box<SBinder>,
        latent_eff: Option<SEff>,
        cod: Box<SExpr>,
    },
    Lam {
        binder: Box<SBinder>,
        capture_eff: Option<SEff>,
        body: Box<SExpr>,
    },
    App(Box<SExpr>, Box<SExpr>),
    Proj(Box<SExpr>, String),
    Let {
        name: String,
        ty: Option<Box<SExpr>>,
        val: Box<SExpr>,
        body: Box<SExpr>,
    },
    Eq(Box<SExpr>, Box<SExpr>),
    And(Box<SExpr>, Box<SExpr>),
    Or(Box<SExpr>, Box<SExpr>),
    Iff(Box<SExpr>, Box<SExpr>),
    Not(Box<SExpr>),
    By(Vec<STactic>),
    Asc(Box<SExpr>, Box<SExpr>),
    UnifyCheck {
        lhs: Box<SExpr>,
        rhs: Box<SExpr>,
        body: Box<SExpr>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SDecl {
    Prelude,
    Inductive {
        name: String,
        level_params: Vec<String>,
        eff_params: Vec<String>,
        declared_eff: Option<SEff>,
        params: Vec<SBinder>,
        ty: SExpr,
        ctors: Vec<SCtor>,
    },
    Def {
        name: String,
        level_params: Vec<String>,
        eff_params: Vec<String>,
        declared_eff: Option<SEff>,
        totality: Totality,
        transparent: bool,
        params: Vec<SBinder>,
        ty: SExpr,
        val: SExpr,
        is_thm: bool,
    },
    Offer {
        id: u32,
        name: String,
        summary: String,
        has_lean_anchors: bool,
    },
    Reading {
        id: u32,
        name: String,
        summary: String,
    },
    /// `引 M;` / `import M [eff];` — resolved by `module_graph::compile_module_graph`.
    /// `ack_eff` is the importer's acknowledged taint of `M` (monotone: never below `M`'s own).
    Import {
        module: String,
        ack_eff: Option<SEff>,
    },
    /// `构` / `struct` (and `类` / `class` when `is_class`): a single-constructor
    /// inductive `Name.mk` plus one kernel-checked projection `Name.field` per field.
    Struct {
        name: String,
        level_params: Vec<String>,
        eff_params: Vec<String>,
        declared_eff: Option<SEff>,
        params: Vec<SBinder>,
        ty: Option<SExpr>,
        fields: Vec<SBinder>,
        is_class: bool,
    },
    /// `域 主 客。` / `域.{u, v} (α 为 Type u) (r 为 α 即 α 即 命) 曰 { ... }` — contextual domain parameters
    /// (open or scoped block) auto-prepended to declarations that mention them.
    Domain {
        level_params: Vec<String>,
        binders: Vec<SBinder>,
        body: Option<Vec<SDecl>>,
    },
    /// `出域。` / `end_domain`: closes open contextual domain parameters.
    EndDomain,
    /// `例` / `instance`: a transparent definition registered for bounded `类` resolution.
    /// `inst_premises[i]` marks parameter `i` as an instance premise `[C A]`.
    Instance {
        name: String,
        level_params: Vec<String>,
        declared_eff: Option<SEff>,
        params: Vec<SBinder>,
        inst_premises: Vec<bool>,
        ty: SExpr,
        val: SExpr,
    },
    /// `归图 Sym.{u} (params) : Type 曰 域桩("...")` — Wall-3 outside host-delegated domain stub.
    Guitu {
        name: String,
        level_params: Vec<String>,
        eff_params: Vec<String>,
        declared_eff: Option<SEff>,
        params: Vec<SBinder>,
        ty: SExpr,
        stub_desc: Option<String>,
        val_fallback: Option<SExpr>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SModule {
    pub decls: Vec<SDecl>,
}

/// Internal elaboration term (the 7 kernel constructors + contextual Miller `Meta`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ETerm {
    Sort(Level),
    Var(u32),
    Const(ConstId, Box<[Level]>, Box<[TaintEffect]>),
    Pi {
        role: RoleSlot,
        dom_eff: TaintEffect,
        latent_eff: TaintEffect,
        dom: Box<ETerm>,
        cod: Box<ETerm>,
    },
    Lam {
        role: RoleSlot,
        dom_eff: TaintEffect,
        capture_eff: TaintEffect,
        dom: Box<ETerm>,
        body: Box<ETerm>,
    },
    App(Box<ETerm>, Box<ETerm>),
    Let {
        dom: Box<ETerm>,
        val: Box<ETerm>,
        body: Box<ETerm>,
    },
    /// Contextual metavariable `?m` applied to its local scope spine `[arg_0, ..., arg_{k-1}]`.
    Meta(u32, Vec<ETerm>),
}

impl ETerm {
    pub fn prop() -> Self {
        Self::Sort(Level::Zero)
    }

    pub fn type0() -> Self {
        Self::Sort(Level::one())
    }

    pub fn pi_clean(role: RoleSlot, dom: ETerm, cod: ETerm) -> Self {
        Self::Pi {
            role,
            dom_eff: TaintEffect::clean_s1(),
            latent_eff: TaintEffect::clean_s1(),
            dom: Box::new(dom),
            cod: Box::new(cod),
        }
    }

    pub fn lam_clean(role: RoleSlot, dom: ETerm, body: ETerm) -> Self {
        Self::Lam {
            role,
            dom_eff: TaintEffect::clean_s1(),
            capture_eff: TaintEffect::clean_s1(),
            dom: Box::new(dom),
            body: Box::new(body),
        }
    }

    pub fn app(f: ETerm, a: ETerm) -> Self {
        Self::App(Box::new(f), Box::new(a))
    }
}

/// Per-constant metadata tracked by the elaborator (outside the kernel TCB).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclElabMeta {
    pub id: ConstId,
    pub name: String,
    pub binder_kinds: Vec<BinderKind>,
}
