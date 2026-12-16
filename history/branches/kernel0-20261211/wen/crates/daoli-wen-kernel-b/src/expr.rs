use std::{collections::HashMap, sync::Arc};
use crate::{sha256::Digest, syntax::{Level, Probe, Selector, Term}, universe::{self, Fuel}, wire::{Reason, Result}};

pub const HEIGHT: usize = 1024;

#[derive(Clone, Debug)]
pub struct E(Arc<Data>);
#[derive(Debug)]
struct Data { kind: Form, height: usize, loose: usize }

#[derive(Debug)]
pub enum Form {
    Sort(Level), Var(usize), Ref(Digest, Selector, Vec<Level>),
    Pi(E, E), Lam(E, E), App(E, E), Let(E, E, E),
}
use Form::*;

impl E {
    pub fn kind(&self) -> &Form { &self.0.kind }
    pub fn same(&self, other: &Self) -> bool { Arc::ptr_eq(&self.0, &other.0) }
    fn key(&self) -> *const Data { Arc::as_ptr(&self.0) }

    pub fn new(kind: Form, fuel: &mut Fuel) -> Result<Self> {
        match &kind {
            Sort(l) => { universe::validate(l,fuel)?; }
            Ref(_,_,ls) => { for l in ls { universe::validate(l,fuel)?; } }
            _ => {}
        }
        Self::node(kind)
    }

    // Leaves containing levels enter through new. Compound nodes reuse checked children.
    fn node(kind: Form) -> Result<Self> {
        let (height, loose) = match &kind {
            Sort(_) | Ref(..) => (1, 0),
            Var(i) => (1, i.checked_add(1).ok_or(Reason::Limit)?),
            Pi(a, b) | Lam(a, b) => (1 + a.0.height.max(b.0.height), a.0.loose.max(b.0.loose.saturating_sub(1))),
            App(a, b) => (1 + a.0.height.max(b.0.height), a.0.loose.max(b.0.loose)),
            Let(a, v, b) => (1 + a.0.height.max(v.0.height).max(b.0.height),
                a.0.loose.max(v.0.loose).max(b.0.loose.saturating_sub(1))),
        };
        if height > HEIGHT { return Err(Reason::Limit); }
        Ok(Self(Arc::new(Data { kind, height, loose })))
    }
}

pub fn var(index: usize) -> E {
    // All callers use wire u32 indices or offsets in a bounded telescope.
    E::node(Var(index)).expect("bounded variable index")
}
pub fn apps(mut head: E, args: impl IntoIterator<Item=E>) -> Result<E> {
    for arg in args { head = E::node(App(head, arg))?; }
    Ok(head)
}
pub fn bind(domains: Vec<E>, mut body: E, lambda: bool) -> Result<E> {
    for dom in domains.into_iter().rev() {
        body = E::node(if lambda { Lam(dom, body) } else { Pi(dom, body) })?;
    }
    Ok(body)
}
pub fn spine(t: &E) -> (E, Vec<E>) {
    let mut head = t;
    let mut args = Vec::new();
    while let App(fun, arg) = head.kind() { args.push(arg.clone()); head = fun; }
    args.reverse();
    (head.clone(), args)
}

pub fn import(nodes: &[Term], fuel: &mut Fuel) -> Result<Vec<E>> {
    let mut out: Vec<E> = Vec::new();
    for node in nodes {
        let get = |i: u32| out[i as usize].clone();
        out.push(E::new(match node {
            Term::Sort(l) => Sort(l.clone()),
            Term::Var(i) => Var(*i as usize),
            Term::Ref { face, selector, levels } => Ref(*face, *selector, levels.clone()),
            Term::Pi([a,b]) => Pi(get(*a), get(*b)),
            Term::Lam([a,b]) => Lam(get(*a), get(*b)),
            Term::App([a,b]) => App(get(*a), get(*b)),
            Term::Let([a,v,b]) => Let(get(*a), get(*v), get(*b)),
        }, fuel)?);
    }
    Ok(out)
}

// A shared term may occur at different binder depths. Schedule an exit
// after its children so reconstruction uses the transformed children.
enum Visit<'a> { Enter(&'a E, usize), Exit(&'a E, usize) }

fn descend<'a>(stack: &mut Vec<Visit<'a>>, term: &'a E, local: usize, binder: usize) {
    use Visit::*;
    stack.push(Exit(term, local));
    match term.kind() {
        Pi(a,b) | Lam(a,b) => {
            stack.push(Enter(b, local + binder));
            stack.push(Enter(a, local));
        }
        App(f,x) => {
            stack.push(Enter(x, local));
            stack.push(Enter(f, local));
        }
        Let(a,v,b) => {
            stack.push(Enter(b, local + binder));
            stack.push(Enter(v, local));
            stack.push(Enter(a, local));
        }
        Sort(_) | Ref(..) | Var(_) => {}
    }
}

pub fn as_probe(root: &E) -> Result<Probe> {
    let mut nodes = Vec::new();
    let mut slots = HashMap::new();
    let mut stack = vec![Visit::Enter(root,0)];
    while let Some(visit) = stack.pop() {
        let t = match visit {
            Visit::Enter(t,_) => {
                if !slots.contains_key(&t.key()) { descend(&mut stack,t,0,0); }
                continue;
            }
            Visit::Exit(t,_) => t,
        };
        let slot = |s: &E| slots[&s.key()];
        let term = match t.kind() {
            Sort(l) => Term::Sort(l.clone()),
            Var(i) => Term::Var((*i).try_into().map_err(|_| Reason::Bound)?),
            Ref(f,s,l) => Term::Ref { face: *f, selector: *s, levels: l.clone() },
            Pi(a,b) => Term::Pi([slot(a), slot(b)]),
            Lam(a,b) => Term::Lam([slot(a), slot(b)]),
            App(a,b) => Term::App([slot(a), slot(b)]),
            Let(a,v,b) => Term::Let([slot(a), slot(v), slot(b)]),
        };
        let id = nodes.len().try_into().map_err(|_| Reason::Bound)?;
        nodes.push(term);
        slots.insert(t.key(), id);
    }
    Ok(Probe { nodes, operands: vec![slots[&root.key()]] })
}

enum Rewrite<'a> { Lift(usize), Replace(&'a [E]), Levels(&'a [Level]) }

fn rewrite(root: &E, op: &Rewrite<'_>, start: usize, fuel: &mut Fuel) -> Result<E> {
    let binder = usize::from(!matches!(op, Rewrite::Levels(_)));
    if binder == 1 && root.0.loose <= start { return Ok(root.clone()); }
    let mut memo: HashMap<_, E> = HashMap::new();
    let mut stack = vec![Visit::Enter(root,start)];
    while let Some(visit) = stack.pop() {
        let (t,local) = match visit {
            Visit::Enter(t,local) => {
                let key = (t.key(),local);
                if memo.contains_key(&key) { continue; }
                if binder == 1 && t.0.loose <= local {
                    memo.insert(key,t.clone());
                } else {
                    fuel.step()?;
                    descend(&mut stack,t,local,binder);
                }
                continue;
            }
            Visit::Exit(t,local) => (t,local),
        };
        let child = |x: &E, more| memo[&(x.key(), local + more)].clone();
        let out = match (t.kind(), op) {
            (Var(i), Rewrite::Lift(amount)) if *i >= local =>
                var(i.checked_add(*amount).ok_or(Reason::Limit)?),
            (Var(i), Rewrite::Replace(values)) if *i >= local => {
                let offset = i - local;
                if offset < values.len() {
                    lift(&values[values.len() - 1 - offset], local, fuel)?
                } else { var(i - values.len()) }
            }
            (Sort(l), Rewrite::Levels(v)) => E::new(Sort(universe::instantiate(l,v,fuel)?),fuel)?,
            (Ref(f,s,ls), Rewrite::Levels(v)) => {
                let ls = ls.iter().map(|l| universe::instantiate(l,v,fuel)).collect::<Result<_>>()?;
                E::new(Ref(*f,*s,ls),fuel)?
            }
            (Pi(a,b), _) => E::node(Pi(child(a,0), child(b,binder)))?,
            (Lam(a,b), _) => E::node(Lam(child(a,0), child(b,binder)))?,
            (App(a,b), _) => E::node(App(child(a,0), child(b,0)))?,
            (Let(a,v,b), _) => E::node(Let(child(a,0), child(v,0), child(b,binder)))?,
            _ => t.clone(),
        };
        memo.insert((t.key(),local),out);
    }
    Ok(memo.remove(&(root.key(),start)).expect("root was visited"))
}

pub fn lift(t: &E, amount: usize, fuel: &mut Fuel) -> Result<E> {
    if amount == 0 { return Ok(t.clone()); }
    rewrite(t, &Rewrite::Lift(amount), 0, fuel)
}

/// Simultaneously replace the source telescope (outermost first), preserving
/// 'local' inner binders. Substitution never reduces its result.
pub fn replace(t: &E, values: &[E], local: usize, fuel: &mut Fuel) -> Result<E> {
    if values.is_empty() { return Ok(t.clone()); }
    rewrite(t, &Rewrite::Replace(values), local, fuel)
}
pub fn levels(t: &E, values: &[Level], fuel: &mut Fuel) -> Result<E> {
    if values.is_empty() { return Ok(t.clone()); }
    rewrite(t, &Rewrite::Levels(values), 0, fuel)
}
