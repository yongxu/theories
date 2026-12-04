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
