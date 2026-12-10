//! Representation-agnostic `Wen-Core` surface AST.

use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;
use daoli_kernel_v2::{PrecondExpr, WallTaint};

/// Bijective skin selection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Skin {
    Zh,
    En,
}

/// Bijective dual symbol name (`zh` single-character / classical 《文》 ↔ `en` canonical ASCII).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DualName {
    pub zh: String,
    pub en: String,
}

impl DualName {
    pub fn new(zh: impl Into<String>, en: impl Into<String>) -> Self {
        Self {
            zh: zh.into(),
            en: en.into(),
        }
    }

    pub fn same(name: impl Into<String>) -> Self {
        let s = name.into();
        Self {
            zh: s.clone(),
            en: s,
        }
    }

    pub fn for_skin(&self, skin: Skin) -> &str {
        match skin {
            Skin::Zh => &self.zh,
            Skin::En => &self.en,
        }
    }
}

/// Epistemic wall tag in `Wen-Core` surface syntax.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WallTag {
    S1,
    S2,
    S3,
    U,
    Eff,
}

impl WallTag {
    pub fn to_taint(self) -> WallTaint {
        match self {
            Self::S1 => WallTaint::pure_s1(),
            Self::S2 => WallTaint::s2(),
            Self::S3 => WallTaint::s3(),
            Self::U => WallTaint::u(),
            Self::Eff => WallTaint::eff(),
        }
    }
}

/// Combine multiple wall tags into a `WallTaint` join.
pub fn wall_tags_to_taint(tags: &[WallTag]) -> WallTaint {
    let mut acc = WallTaint::pure_s1();
    for t in tags {
        acc = acc.join(t.to_taint());
    }
    acc
}

/// Surface universe level expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LevelExpr {
    Zero,
    Succ(Box<LevelExpr>),
    Max(Box<LevelExpr>, Box<LevelExpr>),
    IMax(Box<LevelExpr>, Box<LevelExpr>),
    Param(String),
    Lit(u32),
}

/// Surface binder `[name : ty]`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Binder {
    pub name: String,
    pub ty: TermExpr,
}

/// Surface pattern-match arm `[ctor (field_or_ih_names...) => body]`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MatchArm {
    pub ctor: String,
    pub binders: Vec<String>,
    pub body: TermExpr,
}

/// Representation-agnostic `Wen-Core` surface term AST.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TermExpr {
    Prop,
    Type(LevelExpr),
    Sort(LevelExpr),
    Ident(String),
    ConstInst {
        name: String,
        levels: Vec<LevelExpr>,
    },
    Arrow {
        doms: Vec<TermExpr>,
        cod: Box<TermExpr>,
    },
    Forall {
        binders: Vec<Binder>,
        body: Box<TermExpr>,
    },
    Fun {
        binders: Vec<Binder>,
        body: Box<TermExpr>,
    },
    App {
        head: Box<TermExpr>,
        args: Vec<TermExpr>,
    },
    Let {
        name: String,
        ty: Box<TermExpr>,
        val: Box<TermExpr>,
        body: Box<TermExpr>,
    },
    Match {
        scrutinee: Box<TermExpr>,
        motive: Box<TermExpr>,
        arms: Vec<MatchArm>,
    },
    Quote {
        meta_stratum: u32,
        target_stratum: u32,
        inner: Box<TermExpr>,
    },
}

/// Surface precondition header attached to declarations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PrecondAst {
    pub refines: Option<String>,
    pub expr: PrecondExpr,
}

impl Default for PrecondAst {
    fn default() -> Self {
        Self {
            refines: None,
            expr: PrecondExpr::Top,
        }
    }
}

/// Constructor declaration inside an inductive type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CtorAst {
    pub name: DualName,
    pub fields: Vec<Binder>,
    pub ret_ty: TermExpr,
}

/// Coalescence contract (`凝` / `coalesce`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoalesceDecl {
    pub node_id: String,
    pub zh_handle: String,
    pub en_handle: String,
    pub owns: Vec<String>,
    pub laws: Vec<String>,
}

/// Top-level `Wen-Core` declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Decl {
    Inductive {
        name: DualName,
        rec_name: DualName,
        level_params: Vec<String>,
        walls: Vec<WallTag>,
        stratum: Option<u32>,
        precond: PrecondAst,
        params: Vec<Binder>,
        ty: TermExpr,
        ctors: Vec<CtorAst>,
    },
    Def {
        name: DualName,
        level_params: Vec<String>,
        walls: Vec<WallTag>,
        stratum: Option<u32>,
        precond: PrecondAst,
        transparent: bool,
        binders: Vec<Binder>,
        ty: TermExpr,
        val: TermExpr,
    },
    Thm {
        name: DualName,
        level_params: Vec<String>,
        walls: Vec<WallTag>,
        stratum: Option<u32>,
        precond: PrecondAst,
        binders: Vec<Binder>,
        ty: TermExpr,
        proof: TermExpr,
    },
    Coalesce(CoalesceDecl),
}

/// A parsed `Wen-Core` module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Module {
    pub decls: Vec<Decl>,
}
