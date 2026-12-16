//! Test kit for the typing slice: a small named-binder term language that is
//! turned into de Bruijn terms (so the hand-written types in the tests can be
//! read), item builders, and admission helpers that assert atomicity.

#![allow(dead_code)]

use daoli_wen_kernel::law::{self, disc_from_text, Digest, LAW};
use daoli_wen_kernel::{
    Constructor, Environment, Family, Field, Fuel, Item, ItemKind, Label, Level, Outcome, Reason,
    Selector, TermId, Terms, Verdict, Visibility,
};

// ---------------------------------------------------------------- terms with names

/// A term with named binders. `V("x")` is the nearest enclosing binder named
/// `x` (or a name of the initial context).
#[derive(Clone, Debug)]
pub enum Ex {
    V(&'static str),
    S(Level),
    R(Digest, Selector, Vec<Level>),
    Pi(&'static str, Box<Ex>, Box<Ex>),
    Lam(&'static str, Box<Ex>, Box<Ex>),
    App(Box<Ex>, Box<Ex>),
    Let(&'static str, Box<Ex>, Box<Ex>, Box<Ex>),
}

pub fn v(x: &'static str) -> Ex {
    Ex::V(x)
}
pub fn sort(l: Level) -> Ex {
    Ex::S(l)
}
pub fn prop() -> Ex {
    Ex::S(Level::Zero)
}
pub fn ty1() -> Ex {
    Ex::S(Level::one())
}
pub fn item(f: Digest, ls: Vec<Level>) -> Ex {
    Ex::R(f, Selector::Item, ls)
}
pub fn ctor(f: Digest, k: u32, ls: Vec<Level>) -> Ex {
    Ex::R(f, Selector::Ctor(k), ls)
}
pub fn rec(f: Digest, ls: Vec<Level>) -> Ex {
    Ex::R(f, Selector::Rec, ls)
}
pub fn pi(x: &'static str, a: Ex, b: Ex) -> Ex {
    Ex::Pi(x, Box::new(a), Box::new(b))
}
/// A non-dependent arrow.
pub fn arr(a: Ex, b: Ex) -> Ex {
    Ex::Pi("_", Box::new(a), Box::new(b))
}
pub fn lam(x: &'static str, a: Ex, b: Ex) -> Ex {
    Ex::Lam(x, Box::new(a), Box::new(b))
}
pub fn let_(x: &'static str, a: Ex, val: Ex, b: Ex) -> Ex {
    Ex::Let(x, Box::new(a), Box::new(val), Box::new(b))
}
pub fn app(f: Ex, args: Vec<Ex>) -> Ex {
    args.into_iter()
        .fold(f, |acc, a| Ex::App(Box::new(acc), Box::new(a)))
}
pub fn p(i: u32) -> Level {
    Level::Param(i)
}
pub fn lsucc(l: Level) -> Level {
    Level::succ(l)
}

/// Turn a named term into de Bruijn terms in `t`, under the context `ctx`
/// (outermost first).
pub fn build(t: &mut Terms, ctx: &[&'static str], e: &Ex) -> TermId {
    fn go(t: &mut Terms, names: &mut Vec<&'static str>, e: &Ex) -> TermId {
        match e {
            Ex::V(x) => {
                let pos = names
                    .iter()
                    .rposition(|n| n == x)
                    .unwrap_or_else(|| panic!("unbound name {x}"));
                t.var((names.len() - 1 - pos) as u32)
            }
            Ex::S(l) => t.sort(l.clone()),
            Ex::R(f, s, ls) => t.reference(*f, *s, ls.clone()),
            Ex::Pi(x, a, b) | Ex::Lam(x, a, b) => {
                let a = go(t, names, a);
                names.push(x);
                let b2 = go(t, names, b);
                names.pop();
                match e {
                    Ex::Pi(..) => t.pi(a, b2),
                    _ => t.lam(a, b2),
                }
            }
            Ex::App(f, a) => {
                let f = go(t, names, f);
                let a = go(t, names, a);
                t.app(f, a)
            }
            Ex::Let(x, a, val, b) => {
                let a = go(t, names, a);
                let val = go(t, names, val);
                names.push(x);
                let b = go(t, names, b);
                names.pop();
                t.let_(a, val, b)
            }
        }
    }
    let mut names = ctx.to_vec();
    go(t, &mut names, e)
}

/// A closed term in its own arena.
pub fn closed(e: &Ex) -> (Terms, TermId) {
    let mut t = Terms::new();
    let id = build(&mut t, &[], e);
    (t, id)
}

// ---------------------------------------------------------------- items

pub fn disc(text: &str) -> Option<Digest> {
    Some(disc_from_text(text))
}

pub fn face_of(item: &Item) -> Digest {
    let (public, _) = item.encode().expect("encodable");
    law::face(&LAW.id(), &public)
}

pub fn definition(
    universes: u32,
    visibility: Visibility,
    discriminator: Option<Digest>,
    posits: Vec<Digest>,
    sig: Ex,
    body: Ex,
) -> Item {
    let mut terms = Terms::new();
    let signature = build(&mut terms, &[], &sig);
    let body = build(&mut terms, &[], &body);
    let mut posits = posits;
    posits.sort();
    Item {
        universes,
        posits,
        terms,
        kind: ItemKind::Definition {
            visibility,
            discriminator,
            signature,
            body,
        },
    }
}

/// A shown definition with no discriminator and no posits.
pub fn shown(universes: u32, sig: Ex, body: Ex) -> Item {
    definition(universes, Visibility::Shown, None, vec![], sig, body)
}

/// A hidden proof (no discriminator) with the given posits.
pub fn law_item(universes: u32, posits: Vec<Digest>, sig: Ex, body: Ex) -> Item {
    definition(universes, Visibility::Hidden, None, posits, sig, body)
}

pub fn posit(universes: u32, label: Label, id: &str, posits: Vec<Digest>, sig: Ex) -> Item {
    let mut terms = Terms::new();
    let signature = build(&mut terms, &[], &sig);
    let mut posits = posits;
    posits.sort();
    Item {
        universes,
        posits,
        terms,
        kind: ItemKind::Posit {
            label,
            identifier: disc_from_text(id),
            signature,
        },
    }
}

/// A field of a constructor, written with names: an ordinary field `x : A`, or
/// a recursive field `x : Π (b : B)…, I params j…` written as its binders and
/// result indices.
pub enum Fd {
    Ord(&'static str, Ex),
    Rec(&'static str, Vec<(&'static str, Ex)>, Vec<Ex>),
}

pub struct Ct {
    pub fields: Vec<Fd>,
    pub indices: Vec<Ex>,
}

/// A family: parameters and indices with names; constructors with names.
pub struct Fam {
    pub universes: u32,
    pub visibility: Visibility,
    pub discriminator: Option<Digest>,
    pub posits: Vec<Digest>,
    pub params: Vec<(&'static str, Ex)>,
    pub indices: Vec<(&'static str, Ex)>,
    pub sort: Level,
    pub ctors: Vec<Ct>,
}

impl Fam {
    pub fn item(&self) -> Item {
        let mut t = Terms::new();
        let mut names: Vec<&'static str> = Vec::new();
        let mut params = Vec::new();
        for (x, a) in &self.params {
            params.push(build(&mut t, &names, a));
            names.push(x);
        }
        let pnames = names.clone();
        let mut indices = Vec::new();
        for (x, a) in &self.indices {
            indices.push(build(&mut t, &names, a));
            names.push(x);
        }
        let mut constructors = Vec::new();
        for c in &self.ctors {
            let mut names = pnames.clone();
            let mut fields = Vec::new();
            for f in &c.fields {
                match f {
                    Fd::Ord(x, a) => {
                        fields.push(Field::Ordinary(build(&mut t, &names, a)));
                        names.push(x);
                    }
                    Fd::Rec(x, bs, js) => {
                        let mut inner = names.clone();
                        let mut binders = Vec::new();
                        for (b, dom) in bs {
                            binders.push(build(&mut t, &inner, dom));
                            inner.push(b);
                        }
                        let indices = js.iter().map(|j| build(&mut t, &inner, j)).collect();
                        fields.push(Field::Recursive { binders, indices });
                        names.push(x);
                    }
                }
            }
            let indices = c.indices.iter().map(|e| build(&mut t, &names, e)).collect();
            constructors.push(Constructor { fields, indices });
        }
        let mut posits = self.posits.clone();
        posits.sort();
        Item {
            universes: self.universes,
            posits,
            terms: t,
            kind: ItemKind::Family(Family {
                visibility: self.visibility,
                discriminator: self.discriminator,
                params,
                indices,
                sort: self.sort.clone(),
                constructors,
            }),
        }
    }
}

// ---------------------------------------------------------------- admission

pub const BUDGET: u64 = 10_000_000;

pub fn fuel() -> Fuel {
    Fuel::new(BUDGET)
}

/// Admit an item; on anything but acceptance, assert the environment is
/// exactly as it was.
pub fn admit(env: &mut Environment, item: &Item) -> Verdict {
    let (public, hidden) = item.encode().expect("encodable");
    admit_bytes(env, &public, &hidden, &mut fuel())
}

pub fn admit_bytes(env: &mut Environment, public: &[u8], hidden: &[u8], fuel: &mut Fuel) -> Verdict {
    let before = env.clone();
    let v = env.admit(public, hidden, fuel);
    if v.result.is_err() {
        assert!(*env == before, "a non-accepted admission changed the environment: {v:?}");
    }
    v
}

/// Admit and require acceptance; returns the face.
pub fn accept(env: &mut Environment, item: &Item) -> Digest {
    let v = admit(env, item);
    assert_eq!(v.result, Ok(()), "expected acceptance: {v:?}");
    v.face
}

/// Admit and require the given reason.
pub fn refuse(env: &mut Environment, item: &Item, want: Reason) {
    let v = admit(env, item);
    assert_eq!(v.result, Err(want), "expected {want}: {v:?}");
    if want.outcome() == Outcome::Refused {
        assert_eq!(v.outcome(), "rejected");
    }
}

// ---------------------------------------------------------------- the usual families

pub struct Base {
    pub nat: Digest,
    pub eq: Digest,
}

pub fn nat_family() -> Item {
    Fam {
        universes: 0,
        visibility: Visibility::Shown,
        discriminator: disc("test/Nat"),
        posits: vec![],
        params: vec![],
        indices: vec![],
        sort: Level::one(),
        ctors: vec![
            Ct { fields: vec![], indices: vec![] },
            Ct { fields: vec![Fd::Rec("n", vec![], vec![])], indices: vec![] },
        ],
    }
    .item()
}

/// `Eq.{u} (A : Sort u) (a : A) : A → Prop`, `refl : Eq A a a`.
pub fn eq_family() -> Item {
    Fam {
        universes: 1,
        visibility: Visibility::Shown,
        discriminator: disc("test/Eq"),
        posits: vec![],
        params: vec![("A", sort(p(0))), ("a", v("A"))],
        indices: vec![("b", v("A"))],
        sort: Level::Zero,
        ctors: vec![Ct { fields: vec![], indices: vec![v("a")] }],
    }
    .item()
}

pub fn base(env: &mut Environment) -> Base {
    let nat = accept(env, &nat_family());
    let eq = accept(env, &eq_family());
    Base { nat, eq }
}

impl Base {
    pub fn nat(&self) -> Ex {
        item(self.nat, vec![])
    }
    pub fn zero(&self) -> Ex {
        ctor(self.nat, 0, vec![])
    }
    pub fn succ(&self, n: Ex) -> Ex {
        app(ctor(self.nat, 1, vec![]), vec![n])
    }
    /// `Eq.{u} A a b`
    pub fn eq(&self, u: Level, a: Ex, x: Ex, y: Ex) -> Ex {
        app(item(self.eq, vec![u]), vec![a, x, y])
    }
    /// `refl.{u} A a`
    pub fn refl(&self, u: Level, a: Ex, x: Ex) -> Ex {
        app(ctor(self.eq, 0, vec![u]), vec![a, x])
    }
}
