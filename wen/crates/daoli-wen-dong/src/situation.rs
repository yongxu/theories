//! 处境 (situation): a question asked of a law, about posits in the store.
//!
//! **Built for the first conversation** (`KERNEL-0-PLAN.zh.md` §4, step 1.1).
//! Its gates are `tests/read_ask_exact_support.rs` and the transcript of
//! `examples/read_ask`.
//!
//! A *posit* (设定) is a committed `Out` item with no body, standing under a
//! wall other than `理`; the wall is its label (`验` observed, `愿` a stance,
//! `闻` heard). It is a labelled free variable that the store holds as an
//! item: two posits of the same type are two items, so two observations are
//! never merged into one. Its identifier is the pair (face, item).
//!
//! A [`Situation`] is an ordered list of posits, each typed only with the
//! posits before it. Asking a law about it ([`ask`]):
//!
//! 1. the situation is read as a context `Δ` (each posit a variable) and
//!    [`crate::recognize`] fills the law's 境 from it;
//! 2. every σ it finds is closed again over the posits themselves, and
//!    [`crate::recognize::apply`] seals and checks, over the posits, either
//!    the instance (`定`: the law's conclusion about *these* posits) or the
//!    residual law (`未`: "for every missing entry, the conclusion"): the
//!    system asking for what is still needed, as a checked sentence.
//!
//! [`support`] then reads which posits an answer stands on, by walking the
//! cone of its statement and proof through the store (hidden bodies
//! included, through the proof selected for a face when one is). **This walk
//! is an untrusted analysis**; the kernel of `KERNEL-0` is to compute the
//! same set at admission. [`abstract_posits`] turns those posits, in a
//! dependency order, back into binders, reading through any labelled helper
//! whose body stood on them: the answer becomes a closed conditional law,
//! sealed and re-checked by the law, whose wall is empty when every posit
//! reached was abstracted. In the law's own order ([`law_order`]) it is the
//! law's statement again ([`law_statement`]) at the universe levels the
//! posits fixed: an observation `U : 型 零` gives the law at level `零`, not
//! the law over every universe. That is `道理 = 理 + 境` on today's stack.

use alloc::collections::BTreeMap;
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, CandidateZi, FaceId, Fuel, Import, ItemIdx, Local, Node, Reach, Role, RootId, Wall};

use crate::ask;
use crate::pool::{Home, Pool, Shape, Sub, Tm};
use crate::recognize::{apply, recognize_report, Context, ContextEntry, Limits, MatchRule, Sigma};
use crate::telescope::{EntryKind, Telescope};
use crate::verdict::{seal_checked, Floor, Verdict, Witness};
use crate::{DongError, ItemAt, View, WenStore, MAX_DEPTH};

/// One posit of a situation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Posit {
    /// Its identifier: the item in the store.
    pub at: ItemAt,
    /// The wall it stands under (`验`, `愿`, `闻`).
    pub label: Wall,
    /// Its type, a closed pool term (earlier posits appear as constants).
    pub ty: Tm,
    pub kind: EntryKind,
    /// A display name. Never checked.
    pub name: Option<String>,
}

/// An ordered list of posits, each typed only with the posits before it.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Situation {
    pub posits: Vec<Posit>,
}

impl Situation {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.posits.len()
    }

    pub fn is_empty(&self) -> bool {
        self.posits.is_empty()
    }

    /// The identifiers in order.
    pub fn items(&self) -> Vec<ItemAt> {
        self.posits.iter().map(|p| p.at).collect()
    }

    /// The position of a posit, if it is in the situation.
    pub fn position(&self, at: ItemAt) -> Option<usize> {
        self.posits.iter().position(|p| p.at == at)
    }

    /// Append the posit `at`. Refused when it is not a posit
    /// ([`DongError::NotAPosit`]: unknown, interior, with a body, under `理`,
    /// or universe-polymorphic), when it is already in the situation, or when
    /// its type cites a posit that is not before it ([`DongError::PositOrder`]).
    pub fn push(
        &mut self,
        view: View<'_>,
        pool: &mut Pool,
        at: ItemAt,
        name: Option<String>,
        fuel: &mut Fuel,
    ) -> Result<usize, DongError> {
        let meta = view.item_meta(at.face, at.item).ok_or(DongError::UnknownItem(at))?;
        if meta.reach != Reach::Out || meta.body != Body::Posited || meta.wall == Wall::LI || meta.univ_params != 0 {
            return Err(DongError::NotAPosit(at));
        }
        if self.position(at).is_some() {
            return Err(DongError::PositRepeated(at));
        }
        let zi = view.get(at.face).ok_or(DongError::UnknownItem(at))?;
        let ty = pool.graft_zi(zi, meta.sig)?;
        for cited in pool.cited(&[ty]) {
            if is_posit(view, cited) && self.position(cited).is_none() {
                return Err(DongError::PositOrder(at));
            }
        }
        let sort = ask::sort_in(view, pool, &[], ty, fuel)?;
        let kind = ask::kind_of_sort(&sort, fuel)?;
        self.posits.push(Posit { at, label: meta.wall, ty, kind, name });
        Ok(self.posits.len() - 1)
    }

    /// The situation without the posit `at` (`PositOrder` when a later posit
    /// is typed with it; `NotAPosit` when it is not in the situation).
    pub fn without(&self, pool: &Pool, at: ItemAt) -> Result<Situation, DongError> {
        let k = self.position(at).ok_or(DongError::NotAPosit(at))?;
        for p in &self.posits[k + 1..] {
            if pool.cited(&[p.ty]).contains(&at) {
                return Err(DongError::PositOrder(p.at));
            }
        }
        let mut out = self.clone();
        out.posits.remove(k);
        Ok(out)
    }

    /// The situation read as a context: posit `i` is entry `i`, its type with
    /// every earlier posit turned into the variable of its entry.
    pub fn context(&self, pool: &mut Pool, fuel: &mut Fuel) -> Result<Context, DongError> {
        let items = self.items();
        let mut ctx = Context::new(0);
        for (i, p) in self.posits.iter().enumerate() {
            let ty = abstract_items(pool, p.ty, &items[..i], fuel)?;
            ctx.entries.push(ContextEntry { ty, kind: p.kind, name: p.name.clone() });
        }
        Ok(ctx)
    }
}

/// Is `at` a posit of the store (an `Out` item with no body under a labelled wall)?
pub fn is_posit(view: View<'_>, at: ItemAt) -> bool {
    view.item_meta(at.face, at.item)
        .is_some_and(|m| m.reach == Reach::Out && m.body == Body::Posited && m.wall != Wall::LI)
}

/// Every posit of the committed unit `face`, in item order.
pub fn posits_of_unit(view: View<'_>, face: daoli_wen_ti::FaceId) -> Vec<ItemAt> {
    let Some(zi) = view.get(face) else { return Vec::new() };
    (0..zi.items().len())
        .map(|i| ItemAt::new(face, ItemIdx(i as u16)))
        .filter(|at| is_posit(view, *at))
        .collect()
}

/// `t` with every constant `targets[j]` replaced by the variable that binds it
/// when `targets` are bound in order outside `t` (`targets[j]` is index
/// `k - 1 - j` at the top of `t`, `k = targets.len()`); `t`'s own free
/// variables are lifted past those `k` binders.
pub fn abstract_items(pool: &mut Pool, t: Tm, targets: &[ItemAt], fuel: &mut Fuel) -> Result<Tm, DongError> {
    let k = u16::try_from(targets.len()).map_err(|_| DongError::Capacity)?;
    let lifted = pool.lift(t, k, fuel)?;
    let mut memo = BTreeMap::new();
    replace_consts(pool, lifted, 0, targets, k, &mut memo, fuel, 0)
}

#[allow(clippy::too_many_arguments)]
fn replace_consts(
    pool: &mut Pool,
    t: Tm,
    d: u16,
    targets: &[ItemAt],
    k: u16,
    memo: &mut BTreeMap<(Tm, u16), Tm>,
    fuel: &mut Fuel,
    depth: u32,
) -> Result<Tm, DongError> {
    if depth >= MAX_DEPTH {
        return Err(DongError::TooDeep);
    }
    if let Some(r) = memo.get(&(t, d)) {
        return Ok(*r);
    }
    fuel.charge(1)?;
    let depth = depth + 1;
    let up = |d: u16| d.checked_add(1).ok_or(DongError::Capacity);
    let r = match pool.shape(t) {
        Shape::Const { at, levels } => match targets.iter().position(|x| *x == at) {
            Some(j) => {
                if !levels.is_empty() {
                    return Err(DongError::NotAPosit(at));
                }
                let i = d.checked_add(k - 1 - j as u16).ok_or(DongError::Capacity)?;
                pool.var(i)
            }
            None => t,
        },
        Shape::Pi { dom, cod } => {
            let a = replace_consts(pool, dom, d, targets, k, memo, fuel, depth)?;
            let b = replace_consts(pool, cod, up(d)?, targets, k, memo, fuel, depth)?;
            pool.pi(a, b)
        }
        Shape::Lam { dom, body } => {
            let a = replace_consts(pool, dom, d, targets, k, memo, fuel, depth)?;
            let b = replace_consts(pool, body, up(d)?, targets, k, memo, fuel, depth)?;
            pool.lam(a, b)
        }
        Shape::Fix { ty, body } => {
            let a = replace_consts(pool, ty, d, targets, k, memo, fuel, depth)?;
            let b = replace_consts(pool, body, up(d)?, targets, k, memo, fuel, depth)?;
            pool.fix(a, b)
        }
        Shape::App { fun, arg } => {
            let a = replace_consts(pool, fun, d, targets, k, memo, fuel, depth)?;
            let b = replace_consts(pool, arg, d, targets, k, memo, fuel, depth)?;
            pool.app(a, b)
        }
        Shape::Let { ty, val, body } => {
            let a = replace_consts(pool, ty, d, targets, k, memo, fuel, depth)?;
            let v = replace_consts(pool, val, d, targets, k, memo, fuel, depth)?;
            let b = replace_consts(pool, body, up(d)?, targets, k, memo, fuel, depth)?;
            pool.let_(a, v, b)
        }
        Shape::Sort(_) | Shape::Var(_) | Shape::Ctor { .. } | Shape::Rec { .. } => t,
    };
    memo.insert((t, d), r);
    Ok(r)
}

/// One answer to a question about a situation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Answer {
    /// `(law entry, posit)` for every hypothesis of the law met by a posit, in
    /// matching order.
    pub matched: Vec<(usize, ItemAt)>,
    /// Per pair of `matched`, the rule that met it (commentary).
    pub rules: Vec<MatchRule>,
    /// The assignment, closed: terms over the posits (as constants).
    pub sigma: Sigma,
    /// The law's entries no posit supplied, ascending.
    pub missing: Vec<usize>,
    /// `定` with the instance over the posits, or `未` with the residual law
    /// over the posits; sealed and checked by the law, standing under the
    /// labels of the posits they cite.
    pub verdict: Verdict,
}

impl Answer {
    /// The witness the answer carries: the instance (定) or the residual law (未).
    pub fn witness(&self) -> Option<&Witness> {
        match &self.verdict {
            Verdict::Ding(w) => Some(w),
            Verdict::Wei(r) => r.law.as_ref(),
            _ => None,
        }
    }
}

/// Ask `law` about `sit`: every way the search finds its 境 among the posits,
/// each answered over the posits themselves and checked. An empty list is
/// `未` by silence, never a negative.
pub fn ask(
    store: &mut WenStore,
    pool: &mut Pool,
    law: &Telescope,
    sit: &Situation,
    limits: &Limits,
    fuel: &mut Fuel,
) -> Result<Vec<Answer>, DongError> {
    let ctx = sit.context(pool, fuel)?;
    let report = recognize_report(store, pool, law, &ctx, limits, fuel)?;
    let m = sit.len();
    let consts: Vec<Tm> = sit.posits.iter().map(|p| pool.cst(p.at, &[])).collect();
    let mut out = Vec::with_capacity(report.recognitions.len());
    for r in report.recognitions {
        let mut terms = Vec::with_capacity(r.sigma.terms.len());
        for t in &r.sigma.terms {
            terms.push(match t {
                Some(t) => Some(pool.rebind(
                    *t,
                    &mut |v| {
                        let v = usize::from(v);
                        (v < m).then(|| Sub::Term(consts[m - 1 - v]))
                    },
                    fuel,
                )?),
                None => None,
            });
        }
        let sigma = Sigma { levels: r.sigma.levels.clone(), terms };
        let verdict = apply(store, pool, law, &Context::new(0), &sigma, fuel)?;
        out.push(Answer {
            matched: r.matched.iter().map(|(e, j)| (*e, sit.posits[*j].at)).collect(),
            rules: r.rules,
            sigma,
            missing: r.missing,
            verdict,
        });
    }
    Ok(out)
}

/// What an answer stands on, read off its cone.
///
/// `posits` and `cone` are printed, so their order is the content's alone:
/// every item after everything it depends on (its signature and body), ties
/// broken by first occurrence when the statement and then the proof are read
/// left to right (an item's own signature and body read when it is met).
/// Never by an identifier: a face hash moves whenever a unit gains an
/// unrelated item, and what a person reads must not.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Support {
    /// The posits reached, in that order (a dependency order).
    pub posits: Vec<ItemAt>,
    /// The other items reached (definitions, inductives, laws), in that order.
    pub cone: Vec<ItemAt>,
    /// For every unit of the cone, the root whose nodes were read: the
    /// store's own unit, or the proof chosen for that face. Ascending by face.
    pub read: Vec<(FaceId, RootId)>,
}

/// The items named under `roots` (an item's signature, then its body, hidden
/// bodies included), read off the node array: each once, in the order of
/// first occurrence when the terms are read left to right (a preorder walk).
/// The order is the terms' own, never an identifier's.
fn item_deps(
    nodes: &[Xing],
    imports: &[Import],
    face: daoli_wen_ti::FaceId,
    roots: &[Local],
    fuel: &mut Fuel,
) -> Result<Vec<ItemAt>, DongError> {
    let mut seen = BTreeSet::new();
    let mut met = BTreeSet::new();
    let mut out = Vec::new();
    let mut stack: Vec<Local> = roots.iter().rev().copied().collect();
    while let Some(l) = stack.pop() {
        if !seen.insert(l.0) {
            continue;
        }
        fuel.charge(1)?;
        let node = nodes.get(l.0 as usize).ok_or(DongError::NodeOutOfRange)?;
        let mut bad = false;
        let mut here = Vec::new();
        node.visit_imports(&mut |k| match imports.get(k.0 as usize) {
            Some(imp) => here.push(ItemAt::new(imp.face, imp.item)),
            None => bad = true,
        });
        node.visit_items(&mut |i| here.push(ItemAt::new(face, i)));
        if bad {
            return Err(DongError::NodeOutOfRange);
        }
        for at in here {
            if met.insert(at) {
                out.push(at);
            }
        }
        // Children pushed right to left, so the leftmost is read first.
        let mut children = Vec::new();
        node.visit_locals(&mut |c| children.push(c));
        stack.extend(children.into_iter().rev());
    }
    Ok(out)
}

/// The posits `witness` stands on: walk the cone of its statement and proof
/// through the store, reading every item's signature and body (hidden bodies
/// included). `chosen` names proofs to read in place of the store's own, one
/// per face (a twin with the same face and another root,
/// [`crate::proofs::Proofs`]). Untrusted: an analysis, not a judgment.
pub fn support(
    view: View<'_>,
    witness: &Witness,
    chosen: &[&CandidateZi<Xing>],
    fuel: &mut Fuel,
) -> Result<Support, DongError> {
    let unit = &witness.unit;
    let meta = unit.items().get(witness.item.0 as usize).ok_or(DongError::NodeOutOfRange)?;
    let mut roots = alloc::vec![meta.sig];
    if let Body::Shown(b) | Body::Hidden(b) = meta.body {
        roots.push(b);
    }
    // A derived unit has no same-unit references; its face is never a store face.
    let first = item_deps(unit.nodes(), unit.imports(), unit.face_hash(), &roots, fuel)?;
    // Depth first, in the order of first occurrence: an item newly met is
    // ranked, and its signature and body (from the proof chosen for its face,
    // else the store's) are read at once, before the term that met it goes on.
    let mut met: Vec<ItemAt> = Vec::new();
    let mut deps: BTreeMap<ItemAt, Vec<ItemAt>> = BTreeMap::new();
    let mut read: BTreeMap<FaceId, RootId> = BTreeMap::new();
    let mut frames: Vec<(Vec<ItemAt>, usize)> = alloc::vec![(first, 0)];
    while let Some((list, i)) = frames.last_mut() {
        let Some(&at) = list.get(*i) else {
            frames.pop();
            continue;
        };
        *i += 1;
        if deps.contains_key(&at) {
            continue;
        }
        if frames.len() > MAX_DEPTH as usize {
            return Err(DongError::TooDeep);
        }
        let zi = view.get(at.face).ok_or(DongError::UnknownItem(at))?;
        let twin = chosen.iter().find(|c| c.face_hash() == at.face);
        let (nodes, imports, items, root) = match twin {
            Some(c) => (c.nodes(), c.imports(), c.items(), c.root()),
            None => (zi.nodes(), zi.imports(), zi.items(), zi.root()),
        };
        read.insert(at.face, root);
        let m = items.get(at.item.0 as usize).ok_or(DongError::UnknownItem(at))?;
        let mut r = alloc::vec![m.sig];
        if let Body::Shown(b) | Body::Hidden(b) = m.body {
            r.push(b);
        }
        let ds: Vec<ItemAt> = item_deps(nodes, imports, at.face, &r, fuel)?.into_iter().filter(|d| *d != at).collect();
        met.push(at);
        deps.insert(at, ds.clone());
        frames.push((ds, 0));
    }
    // Every item after everything it depends on; among the ready ones, the
    // first met. Then split into posits and the rest, keeping that order.
    let mut placed: BTreeSet<ItemAt> = BTreeSet::new();
    let mut ordered: Vec<ItemAt> = Vec::with_capacity(met.len());
    while ordered.len() < met.len() {
        fuel.charge(1)?;
        let next = met
            .iter()
            .find(|at| !placed.contains(*at) && deps[*at].iter().all(|d| placed.contains(d)))
            .copied()
            // Committed items cannot cite each other in a cycle.
            .ok_or(DongError::PositOrder(met[0]))?;
        placed.insert(next);
        ordered.push(next);
    }
    let (posits, cone) = ordered.into_iter().partition(|at| is_posit(view, *at));
    Ok(Support { posits, cone, read: read.into_iter().collect() })
}

/// The type of the posit `at`, grafted onto `pool`.
fn posit_type(view: View<'_>, pool: &mut Pool, at: ItemAt) -> Result<Tm, DongError> {
    let meta = view.item_meta(at.face, at.item).ok_or(DongError::UnknownItem(at))?;
    let zi = view.get(at.face).ok_or(DongError::UnknownItem(at))?;
    pool.graft_zi(zi, meta.sig)
}

/// `posits` in a dependency order (a posit after every posit its type cites),
/// choosing among the posits that are ready the one with the least `key`
/// (given the posit and its position in `posits`, repeats dropped after the
/// first). `PositOrder` on a cycle (impossible for committed items) or when
/// a cited posit is not in the list.
fn order_by<K: Ord>(
    view: View<'_>,
    pool: &mut Pool,
    posits: &[ItemAt],
    key: impl Fn(ItemAt, usize) -> K,
) -> Result<Vec<ItemAt>, DongError> {
    let mut sorted: Vec<ItemAt> = Vec::with_capacity(posits.len());
    for at in posits {
        if !sorted.contains(at) {
            sorted.push(*at);
        }
    }
    let mut deps: BTreeMap<ItemAt, Vec<ItemAt>> = BTreeMap::new();
    for at in &sorted {
        let ty = posit_type(view, pool, *at)?;
        let mut ds = Vec::new();
        for c in pool.cited(&[ty]) {
            if is_posit(view, c) {
                if !sorted.contains(&c) {
                    return Err(DongError::PositOrder(*at));
                }
                ds.push(c);
            }
        }
        deps.insert(*at, ds);
    }
    let mut out: Vec<ItemAt> = Vec::with_capacity(sorted.len());
    while out.len() < sorted.len() {
        let next = sorted
            .iter()
            .enumerate()
            .filter(|(_, at)| !out.contains(at) && deps[*at].iter().all(|d| out.contains(d)))
            .min_by_key(|(k, at)| key(**at, *k))
            .map(|(_, at)| *at)
            .ok_or(DongError::PositOrder(sorted[0]))?;
        out.push(next);
    }
    Ok(out)
}

/// `posits` in dependency order: a posit comes after every posit its type
/// cites; ties keep the order of the input (a support's own order). Never an
/// identifier's. `PositOrder` on a cycle (impossible for committed items) or
/// when a cited posit is not in the list.
pub fn dependency_order(view: View<'_>, pool: &mut Pool, posits: &[ItemAt]) -> Result<Vec<ItemAt>, DongError> {
    order_by(view, pool, posits, |_, k| k)
}

/// `posits` (an answer's support) in the order of the law the answer
/// instantiates: a posit that the checked substitution `answer.sigma` puts
/// at entry `i` of the law comes at rank `i`. Posits the substitution does
/// not name (reached through the proof alone) come first, in the order of
/// `posits`; ties are broken by that order too. The result is a dependency order; when every posit is the image of
/// an entry, it is the law's own telescope order.
pub fn law_order(view: View<'_>, pool: &mut Pool, answer: &Answer, posits: &[ItemAt]) -> Result<Vec<ItemAt>, DongError> {
    let mut rank: BTreeMap<ItemAt, usize> = BTreeMap::new();
    for (i, t) in answer.sigma.terms.iter().enumerate() {
        if let Some(t) = t {
            if let Shape::Const { at, .. } = pool.shape(*t) {
                rank.entry(at).or_insert(i);
            }
        }
    }
    order_by(view, pool, posits, |at, k| match rank.get(&at) {
        None => (0, 0, k),
        Some(i) => (1, *i, k),
    })
}

/// The statement of `law` (its whole signature) at the universe levels `levels`.
pub fn law_statement(
    view: View<'_>,
    pool: &mut Pool,
    law: &Telescope,
    levels: &[Level],
    fuel: &mut Fuel,
) -> Result<Tm, DongError> {
    let meta = view.item_meta(law.at.face, law.at.item).ok_or(DongError::UnknownItem(law.at))?;
    let zi = view.get(law.at.face).ok_or(DongError::UnknownItem(law.at))?;
    let sig = pool.graft_zi(zi, meta.sig)?;
    pool.inst_levels(sig, levels, fuel)
}

/// Is `at` a labelled item with a body (a definition or law of the store
/// standing on something under a wall other than `理`)? Such an item, cited
/// by an answer, keeps its label after the posits are abstracted; it is read
/// through instead ([`abstract_posits`]).
fn is_labelled_helper(view: View<'_>, at: ItemAt) -> bool {
    view.item_meta(at.face, at.item)
        .is_some_and(|m| m.reach == Reach::Out && m.wall != Wall::LI && m.body != Body::Posited)
}

/// The body of the item `at` as a closed pool term at its own universe
/// parameters, read from the proof chosen for its face or from the store.
fn body_of(view: View<'_>, pool: &mut Pool, at: ItemAt, chosen: &[&CandidateZi<Xing>]) -> Result<Tm, DongError> {
    let zi = view.get(at.face).ok_or(DongError::UnknownItem(at))?;
    let (nodes, imports, items) = match chosen.iter().find(|c| c.face_hash() == at.face) {
        Some(c) => (c.nodes(), c.imports(), c.items()),
        None => (zi.nodes(), zi.imports(), zi.items()),
    };
    let m = items.get(at.item.0 as usize).ok_or(DongError::UnknownItem(at))?;
    let (Body::Shown(b) | Body::Hidden(b)) = m.body else {
        return Err(DongError::Posited(at));
    };
    match pool.graft(nodes, imports, Home::Unit(at.face), b) {
        Err(DongError::NotATerm) => Err(DongError::NotYet("abstracting through a labelled inductive")),
        other => other,
    }
}

/// `t` with every occurrence of the constant `at` (at levels `ls`) replaced
/// by `body` instantiated at `ls`. `body` is closed, so no lifting is needed.
fn unfold(
    pool: &mut Pool,
    t: Tm,
    at: ItemAt,
    body: Tm,
    memo: &mut BTreeMap<Tm, Tm>,
    fuel: &mut Fuel,
    depth: u32,
) -> Result<Tm, DongError> {
    if depth >= MAX_DEPTH {
        return Err(DongError::TooDeep);
    }
    if let Some(r) = memo.get(&t) {
        return Ok(*r);
    }
    fuel.charge(1)?;
    let depth = depth + 1;
    let r = match pool.shape(t) {
        Shape::Const { at: a, levels } if a == at => {
            let levels: Vec<Level> = levels.to_vec();
            pool.inst_levels(body, &levels, fuel)?
        }
        Shape::Pi { dom, cod } => {
            let a = unfold(pool, dom, at, body, memo, fuel, depth)?;
            let b = unfold(pool, cod, at, body, memo, fuel, depth)?;
            pool.pi(a, b)
        }
        Shape::Lam { dom, body: lb } => {
            let a = unfold(pool, dom, at, body, memo, fuel, depth)?;
            let b = unfold(pool, lb, at, body, memo, fuel, depth)?;
            pool.lam(a, b)
        }
        Shape::Fix { ty, body: fb } => {
            let a = unfold(pool, ty, at, body, memo, fuel, depth)?;
            let b = unfold(pool, fb, at, body, memo, fuel, depth)?;
            pool.fix(a, b)
        }
        Shape::App { fun, arg } => {
            let a = unfold(pool, fun, at, body, memo, fuel, depth)?;
            let b = unfold(pool, arg, at, body, memo, fuel, depth)?;
            pool.app(a, b)
        }
        Shape::Let { ty, val, body: lb } => {
            let a = unfold(pool, ty, at, body, memo, fuel, depth)?;
            let v = unfold(pool, val, at, body, memo, fuel, depth)?;
            let b = unfold(pool, lb, at, body, memo, fuel, depth)?;
            pool.let_(a, v, b)
        }
        Shape::Const { .. } | Shape::Sort(_) | Shape::Var(_) | Shape::Ctor { .. } | Shape::Rec { .. } => t,
    };
    memo.insert(t, r);
    Ok(r)
}

/// The answer with `posits` (in this order) turned back into binders: from
/// `S := p` over the posits to `Π posits. S := λ posits. p`, sealed and
/// re-checked by the law. Each posit's type is abstracted over the posits
/// before it, so the order must be a dependency order ([`dependency_order`],
/// [`law_order`]); `PositOrder` otherwise.
///
/// The support ([`support`]) reaches posits through hidden bodies too. An
/// item with a body that stands under a label (a helper whose proof cites a
/// posit) is therefore read through first: every such item the statement or
/// the proof cites is replaced by its body (from the proof `chosen` for its
/// face, else the store's), until none is left, so that the posits it stood
/// on become visible and can be abstracted. A labelled inductive cannot be
/// read through (`NotYet`). The result stands under the join of what it still
/// cites: empty (`理`) exactly when every posit reached was abstracted.
pub fn abstract_posits(
    store: &mut WenStore,
    pool: &mut Pool,
    witness: &Witness,
    posits: &[ItemAt],
    chosen: &[&CandidateZi<Xing>],
    fuel: &mut Fuel,
) -> Result<Witness, DongError> {
    let meta = *witness.unit.items().get(witness.item.0 as usize).ok_or(DongError::NodeOutOfRange)?;
    let (Body::Hidden(b) | Body::Shown(b)) = meta.body else {
        return Err(DongError::Posited(ItemAt::new(witness.unit.face_hash(), witness.item)));
    };
    let mut statement = witness.statement(pool)?;
    let mut proof = pool.graft(witness.unit.nodes(), witness.unit.imports(), Home::Nowhere, b)?;
    // Read labelled helpers through.
    let mut rounds = 0u32;
    loop {
        let helpers: Vec<ItemAt> =
            pool.cited(&[statement, proof]).into_iter().filter(|at| is_labelled_helper(store.view(), *at)).collect();
        if helpers.is_empty() {
            break;
        }
        rounds += 1;
        if rounds > MAX_DEPTH {
            return Err(DongError::TooDeep);
        }
        for h in helpers {
            let body = body_of(store.view(), pool, h, chosen)?;
            let mut memo = BTreeMap::new();
            statement = unfold(pool, statement, h, body, &mut memo, fuel, 0)?;
            proof = unfold(pool, proof, h, body, &mut memo, fuel, 0)?;
        }
    }
    // A posit left as a constant must not be typed with one that becomes a
    // binder: its type would no longer match what the binders say.
    for at in pool.cited(&[statement, proof]) {
        if is_posit(store.view(), at) && !posits.contains(&at) {
            let ty = posit_type(store.view(), pool, at)?;
            if pool.cited(&[ty]).iter().any(|c| posits.contains(c)) {
                return Err(DongError::PositOrder(at));
            }
        }
    }
    let mut doms = Vec::with_capacity(posits.len());
    for (i, at) in posits.iter().enumerate() {
        let ty = posit_type(store.view(), pool, *at)?;
        // Each posit is typed with the posits before it only.
        if pool.cited(&[ty]).iter().any(|c| posits[i..].contains(c)) {
            return Err(DongError::PositOrder(*at));
        }
        doms.push(abstract_items(pool, ty, &posits[..i], fuel)?);
    }
    let s = abstract_items(pool, statement, posits, fuel)?;
    let p = abstract_items(pool, proof, posits, fuel)?;
    let sig = pool.pis(&doms, s);
    let body = pool.lams(&doms, p);
    let role = if meta.role == Role::Lv { Role::Lv } else { Role::Yong };
    seal_checked(store, pool, sig, body, role, Floor::NONE, meta.univ_params, fuel)
}
