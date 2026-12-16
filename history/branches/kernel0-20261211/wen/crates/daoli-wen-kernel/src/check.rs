//! Typing of the seven terms (SPEC-0 rule 1.8), bidirectional, over values.
//!
//! Adapted from `daoli-wen-li/src/check.rs`: a context holds the values and
//! the types of the variables in scope, both as values, so a type read from
//! the context is valid at any deeper binder without adjustment. What changed:
//! the scope (arena and level instantiation) is passed beside the context,
//! because one context is extended with terms from two arenas (an item's own
//! table and its family's derived terms); a reference is typed by its face and
//! selector (rules 1.6, 1.8, 3.3, 3.7, 4.4); Π-chains, λ-chains and application
//! spines are walked iteratively, so their length does not count against the
//! nesting limit.

use std::rc::Rc;

use crate::level::{pi_sort, Level};
use crate::nbe::{fresh, nest, Clo, Const, Edge, Env, Machine, Scope, Val, R};
use crate::reason::Reason;
use crate::term::{Node, Selector, TermId, Terms};

#[derive(Clone, Debug, Default)]
pub(crate) struct Ctx {
    pub env: Env,
    pub tys: Env,
    pub depth: u32,
}

impl Ctx {
    /// Extend with a fresh variable of type `ty`.
    pub fn bind(&self, ty: Val) -> Ctx {
        self.define(ty, fresh(self.depth))
    }

    /// Extend with a variable of type `ty` whose value is `v` (a `let`).
    pub fn define(&self, ty: Val, v: Val) -> Ctx {
        Ctx {
            env: self.env.push(v),
            tys: self.tys.push(ty),
            depth: self.depth + 1,
        }
    }
}

impl Machine<'_, '_> {
    pub fn eval_in(&mut self, sc: &Rc<Scope>, cx: &Ctx, t: TermId) -> R<Val> {
        self.eval(sc, &cx.env, t)
    }

    /// `t` is a type; returns its universe.
    pub fn sort_of(&mut self, sc: &Rc<Scope>, cx: &Ctx, t: TermId) -> R<Level> {
        let ty = self.infer(sc, cx, t)?;
        match self.whnf(ty)? {
            Val::Sort(s) => Ok(s),
            _ => Err(Reason::Type),
        }
    }

    pub fn check(&mut self, sc: &Rc<Scope>, cx: &Ctx, t: TermId, ty: Val) -> R<()> {
        nest!(self, self.check_(sc, cx, t, ty))
    }

    fn check_(&mut self, sc: &Rc<Scope>, cx: &Ctx, t: TermId, ty: Val) -> R<()> {
        // A λ-chain against a Π-chain, binder by binder, without nesting.
        let mut cx = cx.clone();
        let mut t = t;
        let mut ty = ty;
        loop {
            match sc.terms.get(t) {
                Node::Lam(dom, body) => {
                    self.sort_of(sc, &cx, *dom)?;
                    let dv = self.eval_in(sc, &cx, *dom)?;
                    let Val::Pi(d, c) = self.whnf(ty)? else {
                        return Err(Reason::Type);
                    };
                    if !self.conv(cx.depth, dv.clone(), (*d).clone())? {
                        return Err(Reason::Type);
                    }
                    ty = self.inst(&c, fresh(cx.depth))?;
                    cx = cx.bind(dv);
                    t = *body;
                }
                Node::Let(lt, val, body) => {
                    self.sort_of(sc, &cx, *lt)?;
                    let tv = self.eval_in(sc, &cx, *lt)?;
                    self.check(sc, &cx, *val, tv.clone())?;
                    let vv = self.eval_in(sc, &cx, *val)?;
                    cx = cx.define(tv, vv);
                    t = *body;
                }
                _ => {
                    let it = self.infer(sc, &cx, t)?;
                    return if self.conv(cx.depth, it, ty)? {
                        Ok(())
                    } else {
                        Err(Reason::Type)
                    };
                }
            }
        }
    }

    pub fn infer(&mut self, sc: &Rc<Scope>, cx: &Ctx, t: TermId) -> R<Val> {
        nest!(self, self.infer_(sc, cx, t))
    }

    fn infer_(&mut self, sc: &Rc<Scope>, cx: &Ctx, t: TermId) -> R<Val> {
        Ok(match sc.terms.get(t) {
            Node::Sort(_) => match self.eval_in(sc, cx, t)? {
                Val::Sort(s) => Val::Sort(Level::succ(s)),
                _ => return Err(Reason::Type),
            },
            Node::Var(i) => cx.tys.get(*i).cloned().ok_or(Reason::Limit)?,
            Node::Ref {
                face,
                selector,
                levels,
            } => {
                let face = *face;
                let selector = *selector;
                let ls: Rc<[Level]> = match &sc.lvls {
                    None => levels.clone().into(),
                    Some(s) => {
                        let s = s.clone();
                        levels
                            .iter()
                            .map(|l| l.instantiate(&s, self.fuel))
                            .collect::<R<Vec<_>>>()?
                            .into()
                    }
                };
                self.ref_type(&face, selector, ls)?
            }
            Node::Pi(..) => {
                // Π x₁:A₁ … Π xₖ:Aₖ. B : Sort (imax u₁ (… (imax uₖ v))),
                // built in one pass of bounded depth (`pi_sort`).
                let mut cx = cx.clone();
                let mut t = t;
                let mut sorts = Vec::new();
                while let Node::Pi(dom, cod) = sc.terms.get(t) {
                    sorts.push(self.sort_of(sc, &cx, *dom)?);
                    let dv = self.eval_in(sc, &cx, *dom)?;
                    cx = cx.bind(dv);
                    t = *cod;
                }
                let v = self.sort_of(sc, &cx, t)?;
                Val::Sort(pi_sort(sorts, v, self.fuel)?)
            }
            Node::Lam(dom, body) => {
                // Only reached for a λ with no expected type (a β-redex head):
                // read the body's type back and close over it.
                self.sort_of(sc, cx, *dom)?;
                let dv = self.eval_in(sc, cx, *dom)?;
                let inner = cx.bind(dv.clone());
                let bt = self.infer(sc, &inner, *body)?;
                let mut out = Terms::new();
                let node = self.quote(&mut out, inner.depth, &bt)?;
                let sc2 = Scope::new(Rc::new(out), None);
                Val::Pi(
                    Edge::new(dv),
                    Clo {
                        sc: sc2,
                        env: cx.env.clone(),
                        node,
                    },
                )
            }
            Node::App(..) => {
                let mut args = Vec::new();
                let mut h = t;
                while let Node::App(f, a) = sc.terms.get(h) {
                    args.push(*a);
                    h = *f;
                }
                let mut ft = self.infer(sc, cx, h)?;
                for a in args.into_iter().rev() {
                    let Val::Pi(d, c) = self.whnf(ft)? else {
                        return Err(Reason::Type);
                    };
                    self.check(sc, cx, a, (*d).clone())?;
                    let av = self.eval_in(sc, cx, a)?;
                    ft = self.inst(&c, av)?;
                }
                ft
            }
            Node::Let(lt, val, body) => {
                self.sort_of(sc, cx, *lt)?;
                let tv = self.eval_in(sc, cx, *lt)?;
                self.check(sc, cx, *val, tv.clone())?;
                let vv = self.eval_in(sc, cx, *val)?;
                self.infer(sc, &cx.define(tv, vv), *body)?
            }
        })
    }

    /// The type of a reference with instantiated levels `ls` (rule 1.8).
    fn ref_type(&mut self, face: &crate::law::Digest, sel: Selector, ls: Rc<[Level]>) -> R<Val> {
        let (terms, ty, want): (Rc<Terms>, TermId, u64) = match self.konst(face).ok_or(Reason::Unresolved)? {
            Const::Def {
                universes, terms, sig, ..
            }
            | Const::Posit {
                universes, terms, sig, ..
            } => {
                if sel != Selector::Item {
                    return Err(Reason::Selector);
                }
                (terms.clone(), *sig, u64::from(*universes))
            }
            Const::Family(f) => match sel {
                Selector::Item => (f.arena.clone(), f.ty, u64::from(f.universes)),
                Selector::Ctor(k) => {
                    let ctors = f.ctors.as_ref().ok_or(Reason::Selector)?;
                    let c = ctors.get(k as usize).ok_or(Reason::Selector)?;
                    (f.arena.clone(), c.ty, u64::from(f.universes))
                }
                Selector::Rec => {
                    let r = f.rec.ok_or(Reason::Selector)?;
                    (f.arena.clone(), r.ty, f.rec_universes().unwrap_or(0))
                }
            },
        };
        if ls.len() as u64 != want {
            return Err(Reason::LevelCount);
        }
        let sc = Scope::new(terms, Some(ls));
        self.eval(&sc, &Env::default(), ty)
    }
}
