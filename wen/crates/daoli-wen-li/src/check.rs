//! Bidirectional type checking over values.
//!
//! A context holds the values (`env`) and the types (`tys`) of the variables in
//! scope; both are values, so a type read from the context is valid at any
//! deeper binder without adjustment.

use alloc::rc::Rc;

use daoli_wen_ti::Local;

use crate::level::Level;
use crate::nbe::{fresh, Clo, Edge, Env, Key, Li, Scope, Seg, Val, R};
use crate::xing::Xing;
use crate::LiError;

#[derive(Clone, Debug)]
pub(crate) struct Ctx {
    pub sc: Rc<Scope>,
    pub env: Env,
    pub tys: Env,
    pub depth: u32,
    /// The arity of the inductive whose constructors are being checked.
    pub self_ty: Option<Val>,
}

impl Ctx {
    pub fn new(sc: Rc<Scope>) -> Ctx {
        Ctx { sc, env: Env::default(), tys: Env::default(), depth: 0, self_ty: None }
    }

    /// Extend with a fresh variable of type `ty`.
    pub fn bind(&self, ty: Val) -> Ctx {
        self.define(ty, fresh(self.depth))
    }

    /// Extend with a variable of type `ty` whose value is `v` (a `let`).
    pub fn define(&self, ty: Val, v: Val) -> Ctx {
        Ctx {
            sc: self.sc.clone(),
            env: self.env.push(v),
            tys: self.tys.push(ty),
            depth: self.depth + 1,
            self_ty: self.self_ty.clone(),
        }
    }
}

impl<'a, 'f> Li<'a, 'f> {
    pub fn eval_in(&mut self, cx: &Ctx, l: Local) -> R<Val> {
        self.eval(&cx.sc, &cx.env, l)
    }

    /// `l` is a type; returns its universe.
    pub fn sort_of(&mut self, cx: &Ctx, l: Local) -> R<Level> {
        let t = self.infer(cx, l)?;
        match self.whnf(t)? {
            Val::Sort(s) => Ok(s),
            _ => Err(LiError::NotASort),
        }
    }

    pub fn check(&mut self, cx: &Ctx, l: Local, ty: Val) -> R<()> {
        nest!(self, self.check_(cx, l, ty))
    }

    fn check_(&mut self, cx: &Ctx, l: Local, ty: Val) -> R<()> {
        match self.node(cx.sc.seg, l)? {
            Xing::Lam { dom, body } => {
                self.sort_of(cx, dom)?;
                let dv = self.eval_in(cx, dom)?;
                let Val::Pi(d, c) = self.whnf(ty)? else {
                    return Err(LiError::TypeMismatch);
                };
                if !self.conv(cx.depth, dv.clone(), (*d).clone())? {
                    return Err(LiError::TypeMismatch);
                }
                let cod = self.inst(&c, fresh(cx.depth))?;
                self.check(&cx.bind(dv), body, cod)
            }
            Xing::Let { ty: t, val, body } => {
                self.sort_of(cx, t)?;
                let tv = self.eval_in(cx, t)?;
                self.check(cx, val, tv.clone())?;
                let vv = self.eval_in(cx, val)?;
                self.check(&cx.define(tv, vv), body, ty)
            }
            _ => {
                let it = self.infer(cx, l)?;
                if self.conv(cx.depth, it, ty)? {
                    Ok(())
                } else {
                    Err(LiError::TypeMismatch)
                }
            }
        }
    }

    pub fn infer(&mut self, cx: &Ctx, l: Local) -> R<Val> {
        nest!(self, self.infer_(cx, l))
    }

    fn infer_(&mut self, cx: &Ctx, l: Local) -> R<Val> {
        let seg = cx.sc.seg;
        Ok(match self.node(seg, l)? {
            Xing::Sort(_) => match self.eval_in(cx, l)? {
                Val::Sort(s) => Val::Sort(Level::succ(s)),
                _ => return Err(LiError::NotASort),
            },
            Xing::Var(i) => cx.tys.get(i).cloned().ok_or(LiError::UnboundVar(i))?,
            Xing::Ext { .. } | Xing::ItemRef { .. } => match self.eval_in(cx, l)? {
                Val::Neu(crate::nbe::Head::Const(k, ls), _) => self.const_type(k, ls)?,
                _ => return Err(LiError::NotAnInductive),
            },
            Xing::Pi { dom, cod } => {
                let l1 = self.sort_of(cx, dom)?;
                let dv = self.eval_in(cx, dom)?;
                let l2 = self.sort_of(&cx.bind(dv), cod)?;
                Val::Sort(Level::imax(l1, l2).normalize())
            }
            Xing::Lam { dom, body } => {
                // Only reached for a λ with no expected type (e.g. a β-redex head):
                // read the body's type back into scratch to close over it.
                self.sort_of(cx, dom)?;
                let dv = self.eval_in(cx, dom)?;
                let inner = cx.bind(dv.clone());
                let bt = self.infer(&inner, body)?;
                let node = self.quote(inner.depth, &bt)?;
                let sc = Scope::new(Seg::Scratch, None, cx.sc.self_ind);
                Val::Pi(Edge::new(dv), Clo::Syn { sc, env: cx.env.clone(), node })
            }
            Xing::App { fun, arg } => {
                let ft = self.infer(cx, fun)?;
                let Val::Pi(d, c) = self.whnf(ft)? else {
                    return Err(LiError::NotAFunction);
                };
                self.check(cx, arg, (*d).clone())?;
                let av = self.eval_in(cx, arg)?;
                self.inst(&c, av)?
            }
            Xing::Let { ty, val, body } => {
                self.sort_of(cx, ty)?;
                let tv = self.eval_in(cx, ty)?;
                self.check(cx, val, tv.clone())?;
                let vv = self.eval_in(cx, val)?;
                self.infer(&cx.define(tv, vv), body)?
            }
            Xing::Ind { .. } => return Err(LiError::IndNotAtRoot),
            Xing::SelfInd => cx.self_ty.clone().ok_or(LiError::SelfIndEscape)?,
            Xing::ExtCtor { .. } | Xing::ItemCtor { .. } => match self.eval_in(cx, l)? {
                Val::Neu(crate::nbe::Head::Ctor(k, c, ls), _) => {
                    let info = self.ind_info(k)?;
                    let count = info.ctors.len();
                    if c as usize >= count {
                        return Err(LiError::CtorOutOfRange { ctor_idx: c, count });
                    }
                    if ls.len() != info.univ {
                        return Err(LiError::LevelArity { expected: info.univ, found: ls.len() });
                    }
                    self.ctor_type(&info, c as usize, ls)?
                }
                _ => return Err(LiError::NotAnInductive),
            },
            Xing::ExtRec { .. } | Xing::ItemRec { .. } => match self.eval_in(cx, l)? {
                Val::Neu(crate::nbe::Head::Rec(k, ls), _) => {
                    let info = self.ind_info(k)?;
                    let inst = self.ind_inst(info, ls)?;
                    self.rec_type(inst)?
                }
                _ => return Err(LiError::NotAnInductive),
            },
            Xing::Fix { ty, body } => {
                self.sort_of(cx, ty)?;
                let tv = self.eval_in(cx, ty)?;
                self.check(&cx.bind(tv.clone()), body, tv.clone())?;
                tv
            }
        })
    }

    /// The type of item `k` at universe levels `ls`.
    fn const_type(&mut self, k: Key, ls: Rc<[Level]>) -> R<Val> {
        let m = self.meta(k)?;
        if ls.len() != m.univ_params as usize {
            return Err(LiError::LevelArity { expected: m.univ_params as usize, found: ls.len() });
        }
        let sc = Scope::new(k.seg, Some(ls), None);
        self.eval(&sc, &Env::default(), m.sig)
    }
}
