//! The surface syntax tree, independent of the skin it was read in.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_ti::{Reach, Role, Wall};

use crate::keywords::Skin;

/// A name in both skins (`zh|en`; a single atom names both sides).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DualName {
    pub zh: String,
    pub en: String,
}

impl DualName {
    pub fn new(zh: impl Into<String>, en: impl Into<String>) -> Self {
        Self { zh: zh.into(), en: en.into() }
    }

    pub fn for_skin(&self, skin: Skin) -> &str {
        match skin {
            Skin::Zh => &self.zh,
            Skin::En => &self.en,
        }
    }

    pub fn other(&self, skin: Skin) -> &str {
        match skin {
            Skin::Zh => &self.en,
            Skin::En => &self.zh,
        }
    }

    pub fn is(&self, s: &str) -> bool {
        self.zh == s || self.en == s
    }
}

/// Largest numeric level literal accepted, in `.wenz` and `.gwen` alike. Each unit becomes one
/// `succ` node, and levels must stay far below the law's depth cap.
pub(crate) const MAX_LEVEL_LIT: u32 = 128;

/// A universe level as written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LevelAst {
    Zero,
    Lit(u32),
    Succ(Box<LevelAst>),
    Max(Box<LevelAst>, Box<LevelAst>),
    IMax(Box<LevelAst>, Box<LevelAst>),
    Param(String),
}

/// `[name : ty]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub name: String,
    pub ty: Term,
}

/// `[ctor (field… ih…) => body]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arm {
    pub ctor: String,
    pub binders: Vec<String>,
    pub body: Term,
}

/// A surface term.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// `理境` / `Prop`.
    Prop,
    /// `(型 l)` = `Sort (l+1)`.
    Type(LevelAst),
    /// `(界 l)` = `Sort l`.
    Sort(LevelAst),
    Ident(String),
    /// `(@ name l…)`.
    Inst { name: String, levels: Vec<LevelAst> },
    /// `(箭 A B … R)`.
    Arrow { doms: Vec<Term>, cod: Box<Term> },
    /// `(全 ([x : A] …) B)`.
    Forall { binders: Vec<Binder>, body: Box<Term> },
    /// `(函 ([x : A] …) b)`.
    Fun { binders: Vec<Binder>, body: Box<Term> },
    /// `(f a …)`.
    App { head: Box<Term>, args: Vec<Term> },
    /// `(若 [x : T := v] body)`.
    Let { name: String, ty: Box<Term>, val: Box<Term>, body: Box<Term> },
    /// `(析 scrutinee : motive arm…)`, compiled to the recursor.
    Match { scrutinee: Box<Term>, motive: Box<Term>, arms: Vec<Arm> },
    /// `(驻 [x : T] body)`: a 运-walled fixpoint.
    Fix { name: String, ty: Box<Term>, body: Box<Term> },
}

/// 透 · 藏 · 立.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyKind {
    Shown,
    Hidden,
    Posited,
}

/// 理 · 验 · 愿 · 闻 · 运.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WallTag {
    Li,
    Yan,
    Yuan,
    Wen,
    Yun,
}

impl WallTag {
    pub fn wall(self) -> Wall {
        match self {
            WallTag::Li => Wall::LI,
            WallTag::Yan => Wall::YAN,
            WallTag::Yuan => Wall::YUAN,
            WallTag::Wen => Wall::WEN,
            WallTag::Yun => Wall::YUN,
        }
    }
}

/// `(构 name ([field : T] …) : ret)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorAst {
    pub name: DualName,
    pub fields: Vec<Binder>,
    pub ret: Term,
}

/// One declaration of a unit.
///
/// An inductive (`体` with a recursor name) has `ctors` and no `value`; a
/// definition or theorem has a `value` unless it is posited (`立`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclAst {
    pub reach: Reach,
    pub role: Role,
    pub body: BodyKind,
    pub name: DualName,
    pub rec_name: Option<DualName>,
    pub univs: Vec<String>,
    pub walls: Vec<WallTag>,
    pub params: Vec<Binder>,
    pub ty: Term,
    pub ctors: Vec<CtorAst>,
    pub value: Option<Term>,
}

/// `(子 ID|"zh"|"en" [(格 n)] decl…)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitAst {
    pub id: String,
    pub zh_label: String,
    pub en_label: String,
    pub stratum: Option<u16>,
    pub decls: Vec<DeclAst>,
}

/// How the general layer writes a variable bound at `depth`: `n@3`, or `@3` for
/// one the compiler binds itself. A word cannot contain `@`, and variables in
/// scope differ in depth, so what is written is never read as a word or as
/// another variable, whatever the reader named them.
pub fn written(name: &str, depth: usize) -> String {
    format!("{name}@{depth}")
}

/// A variable's name as a reader knows it.
pub fn said(var: &str) -> String {
    match var.split_once('@') {
        Some(("", depth)) => format!("_x{depth}"),
        Some((name, _)) => String::from(name),
        None => String::from(var),
    }
}
