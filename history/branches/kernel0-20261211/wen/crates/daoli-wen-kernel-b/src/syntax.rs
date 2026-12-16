use crate::sha256::Digest;

/// Wire-format de Bruijn variables and universe parameters are zero-based.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
    Param(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Selector {
    Item,
    Constructor(u32),
    Recursor,
}

/// Index into an item's (or probe's) term arena. Children precede their parents.
/// The canonical encoder assigns its own indices and interns equal terms.
pub type Slot = u32;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Sort(Level),
    Var(u32),
    Ref { face: Digest, selector: Selector, levels: Vec<Level> },
    Pi([Slot; 2]),
    Lam([Slot; 2]),
    App([Slot; 2]),
    Let([Slot; 3]),
}

impl Term {
    pub(crate) fn children(&self) -> &[Slot] {
        match self {
            Self::Pi(pair) | Self::Lam(pair) | Self::App(pair) => pair,
            Self::Let(triple) => triple,
            _ => &[],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility { Shown, Hidden }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    pub visibility: Visibility,
    pub discriminator: Option<Digest>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Label { Yan, Yuan, Wen }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Field {
    Ordinary(Slot),
    Recursive { binders: Vec<Slot>, indices: Vec<Slot> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constructor {
    pub fields: Vec<Field>,
    pub indices: Vec<Slot>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Definition { access: Access, signature: Slot, body: Slot },
    Family {
        access: Access,
        params: Vec<Slot>,
        indices: Vec<Slot>,
        sort: Level,
        constructors: Vec<Constructor>,
    },
    Posit { label: Label, identifier: Digest, signature: Slot },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub universes: u8,
    pub posits: Vec<Digest>,
    pub nodes: Vec<Term>,
    pub kind: Kind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Probe {
    pub nodes: Vec<Term>,
    pub operands: Vec<Slot>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeOp { Infer, Convert }

impl ProbeOp {
    pub(crate) fn arity(self) -> u32 {
        match self { Self::Infer => 1, Self::Convert => 2 }
    }
}
