//! 辨认 (recognition): match the 境 a law requires against a given context,
//! in whole or in part.
//!
//! **Stage 1, built.** The algorithm is `DESIGN.md` §7–§8; its tests are
//! `tests/stage1_recognize_speak.rs` (R1–R8) and `tests/shuo_recognize.rs`.
//!
//! Given a law `L : Π x₀:A₀ … xₙ₋₁:Aₙ₋₁. C` and a context `Δ`, recognition
//! looks for `σ`: terms over `Δ` for some of the `xᵢ`.
//!
//! * A total `σ` gives the **instance** `Δ ⊢ L σ : C[σ]`, sealed and checked:
//!   `定`.
//! * A partial `σ` gives the **residual law**
//!   `Δ ⧺ (missing entries, typed under σ) ⊢ C[σ]`, proved by applying `L`,
//!   sealed and checked: `未`, whose obligations are exactly the missing
//!   entries. "What is still needed" is a checked sentence.
//!
//! The search ([`recognize`]) is first-order matching of the law's hypothesis
//! types against the context's hypotheses, in a readiness order, with one
//! higher-order rule (abstraction over distinct variables). It is untrusted
//! and incomplete; a `σ` it proposes counts only once [`apply`] has had the
//! law check the unit built from it, and a `σ` the law refuses is dropped.
//! The law's conversion enters twice: as a question during matching
//! ([`crate::ask::convertible_in`]) and, decisively, when the instance or the
//! residual law is checked.
//!
//! [`apply`] is the checkable half on its own: a caller that already has a
//! `σ` (for instance one read off a proof by [`crate::usage::Citation`]) gets
//! the same verdicts without any search.

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::level::level_eq;
use daoli_wen_li::{Level, Xing};
use daoli_wen_ti::{Body, Fuel, Role};

use crate::ask;
use crate::pool::{Pool, Shape, Sub, Tm};
use crate::telescope::{EntryKind, Telescope};
use crate::verdict::{seal_checked, Floor, Obligation, Residue, Source, Verdict};
use crate::{DongError, ItemAt, View, WenStore, MAX_DEPTH};

/// One entry of a context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContextEntry {
    /// Its type, in the context of the entries before it.
    pub ty: Tm,
    pub kind: EntryKind,
    /// A display name. Never checked.
    pub name: Option<String>,
}

/// 境 as given: an ordered list of typed data and hypotheses over some
/// universe parameters. The simplest source is the telescope of an item
/// (a law's own 境, or a "situation" declared as an item); entries can be
/// appended.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Context {
    pub univ_params: u8,
    pub entries: Vec<ContextEntry>,
}

impl Context {
    /// The empty context over `univ_params` universe parameters.
    pub fn new(univ_params: u8) -> Self {
        Context { univ_params, entries: Vec::new() }
    }

    /// The telescope of an item, read as a context (same order, kinds, names
    /// and universe parameters).
    pub fn of_telescope(tel: &Telescope) -> Self {
        Context {
            univ_params: tel.meta.univ_params,
            entries: tel
                .entries
                .iter()
                .map(|e| ContextEntry { ty: e.ty, kind: e.kind, name: e.name.clone() })
                .collect(),
        }
    }

    /// The entry types in order.
    pub fn types(&self) -> Vec<Tm> {
        self.entries.iter().map(|e| e.ty).collect()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Append an entry of type `ty` (a term in the context so far). Its kind
    /// is asked of the law, which also rejects an ill-formed type. Returns the
    /// new entry's position.
    pub fn push(
        &mut self,
        view: View<'_>,
        pool: &mut Pool,
        ty: Tm,
        name: Option<String>,
        fuel: &mut Fuel,
    ) -> Result<usize, DongError> {
        let sort = crate::ask::sort_in(view, pool, &self.types(), ty, fuel)?;
        let kind = crate::ask::kind_of_sort(&sort, fuel)?;
        self.entries.push(ContextEntry { ty, kind, name });
        Ok(self.entries.len() - 1)
    }

    /// The context without entry `k`: later types are re-indexed past it.
    /// `Err(DongError::Escapes)` when a later type mentions `k` (then there is
    /// no such context); `NoSuchEntry` when `k` is out of range.
    pub fn remove(&mut self, pool: &mut Pool, k: usize, fuel: &mut Fuel) -> Result<(), DongError> {
        let len = self.entries.len();
        if k >= len {
            return Err(DongError::NoSuchEntry { entry: k, len });
        }
        let mut later = Vec::with_capacity(len - k - 1);
        for (j, e) in self.entries.iter().enumerate().skip(k + 1) {
            // Under entries `0 .. j`, entry `x` is index `j - 1 - x`; `k` is `j - 1 - k`.
            let gone = (j - 1 - k) as u16;
            let ty = pool.rebind(
                e.ty,
                &mut |v| match v.cmp(&gone) {
                    core::cmp::Ordering::Less => Some(Sub::Var(v)),
                    core::cmp::Ordering::Equal => None,
                    core::cmp::Ordering::Greater => Some(Sub::Var(v - 1)),
                },
                fuel,
            )?;
            later.push(ty);
        }
        self.entries.remove(k);
        for (e, ty) in self.entries[k..].iter_mut().zip(later) {
            e.ty = ty;
        }
        Ok(())
    }
}

/// Bounds and switches of the search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// At most this many recognitions are returned per law. When the search
    /// stops at this cap with work left, [`Report::truncated`] says so: the
    /// list is then "every recognition up to limits", and which ones survive
    /// depends on search order, not on any preference.
    pub max_recognitions: usize,
    /// Use the abstraction rule (`?F y₁ … yₙ ≐ T` with distinct variables `yᵢ`).
    pub abstraction: bool,
    /// Unfold shown definitions when two rigid heads differ.
    pub unfold: bool,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { max_recognitions: 8, abstraction: true, unfold: true }
    }
}

/// An assignment for the entries of a law, total or partial.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Sigma {
    /// Per universe parameter of the law: a level over the context's
    /// parameters (`None`: left open, becomes a fresh parameter of the
    /// residual law).
    pub levels: Vec<Option<Level>>,
    /// Per entry of the law: a term in the context (`None`: missing).
    pub terms: Vec<Option<Tm>>,
}

/// One way a law's 境 was found in a context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recognition {
    pub law: ItemAt,
    pub sigma: Sigma,
    /// `(law entry, context entry)` for every hypothesis of the law that was
    /// matched against a hypothesis of the context, in matching order.
    pub matched: Vec<(usize, usize)>,
    /// Per pair of `matched`, the rule that met it. Commentary: the law
    /// checked the σ, not the way it was found.
    pub rules: Vec<MatchRule>,
    /// The missing entries of the law, ascending.
    pub missing: Vec<usize>,
    /// `定` with the instance (nothing missing) or `未` with the residual law
    /// (obligations = `missing`, in order).
    pub verdict: Verdict,
}

/// How a matched pair of hypotheses was met.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatchRule {
    /// First-order matching (with the law's conversion as a question).
    FirstOrder,
    /// At least one entry was assigned by the abstraction rule U3a
    /// (`?F y₁ … yₙ ≐ T`). Such a σ is law-checked like any other, but the
    /// abstraction may have read an unrelated fact as the premise; the search
    /// therefore also explores the branch that leaves that hypothesis owed,
    /// and a caller's preorder can set these readings aside.
    Abstraction,
}

/// What one search did: the recognitions the law accepted, how many
/// assignments the search proposed that the law refused (dropped, and
/// counted: a refusal means the search's matching was wrong, not the law),
/// how many could not be built into a unit at all, and whether the cap cut it.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Report {
    pub recognitions: Vec<Recognition>,
    /// Assignments the law refused (`DongError::Refused`).
    pub refused: usize,
    /// Assignments for which no unit could be built (sealing, an interior
    /// citation, capacity, depth). Not a refusal by the law.
    pub unbuilt: usize,
    /// The search stopped at `Limits::max_recognitions` with work left.
    pub truncated: bool,
}

/// Find the ways `law`'s 境 is recognised in `ctx`. Deterministic; every
/// recognition this search finds up to `limits.max_recognitions` (use
/// [`recognize_report`] to learn whether the cap cut the list); every returned recognition has at least one
/// matched hypothesis, and its verdict has been checked by the law.
/// An empty list means "not recognised by this search" and nothing more:
/// it is `未` by silence, never a negative.
pub fn recognize(
    store: &mut WenStore,
    pool: &mut Pool,
    law: &Telescope,
    ctx: &Context,
    limits: &Limits,
    fuel: &mut Fuel,
) -> Result<Vec<Recognition>, DongError> {
    Ok(recognize_report(store, pool, law, ctx, limits, fuel)?.recognitions)
}

/// [`recognize`], also counting the assignments the law refused.
pub fn recognize_report(
    store: &mut WenStore,
    pool: &mut Pool,
    law: &Telescope,
    ctx: &Context,
    limits: &Limits,
    fuel: &mut Fuel,
) -> Result<Report, DongError> {
    let mut s = Search::new(pool, law, ctx, limits, fuel)?;
    if s.hyps.is_empty() || s.dhyps.is_empty() {
        return Ok(Report::default());
    }
    if limits.max_recognitions == 0 {
        return Ok(Report { truncated: true, ..Report::default() });
    }
    let start = State {
        levels: vec![None; usize::from(law.meta.univ_params)],
        terms: vec![None; law.len()],
        matched: Vec::new(),
        rules: Vec::new(),
        abstracted: false,
        given_up: vec![false; law.len()],
        settled: vec![false; law.len()],
    };
    s.search(store, pool, start, fuel, 0)?;
    Ok(Report { recognitions: s.out, refused: s.refused, unbuilt: s.unbuilt, truncated: s.truncated })
}

/// Build and check the instance (total `sigma`) or the residual law (partial
/// `sigma`) of `law` in `ctx`. No search: `sigma` is taken as given and the
/// law decides. `Err(DongError::Refused(_))` when the law refuses the unit.
///
/// `ctx` must be the context the terms of `sigma` live in. A σ read off a
/// citation under local binders ([`crate::usage::Citation`] at depth > 0)
/// lives in the item's 境 extended by those binders: push them onto the
/// context first ([`Context::push`]).
pub fn apply(
    store: &mut WenStore,
    pool: &mut Pool,
    law: &Telescope,
    ctx: &Context,
    sigma: &Sigma,
    fuel: &mut Fuel,
) -> Result<Verdict, DongError> {
    let n = law.len();
    if sigma.terms.len() != n {
        return Err(DongError::NoSuchEntry { entry: sigma.terms.len(), len: n });
    }
    let lp = usize::from(law.meta.univ_params);
    if sigma.levels.len() > lp {
        return Err(DongError::NoSuchEntry { entry: sigma.levels.len(), len: lp });
    }
    // 1. Levels: given, or a fresh parameter of the derived item.
    let mut ls = Vec::with_capacity(lp);
    let mut extra: u16 = 0;
    for q in 0..lp {
        match sigma.levels.get(q).cloned().flatten() {
            Some(l) => ls.push(l),
            None => {
                let p = u16::from(ctx.univ_params).checked_add(extra).ok_or(DongError::Capacity)?;
                ls.push(Level::Param(p));
                extra += 1;
            }
        }
    }
    let univ_params = u8::try_from(u16::from(ctx.univ_params) + extra).map_err(|_| DongError::Capacity)?;

    // 2. Walk the entries: `env[e]` is entry `e`'s image in `Δ ⧺ missing so far`.
    let mut env: Vec<Tm> = Vec::with_capacity(n);
    let mut missing_tys: Vec<Tm> = Vec::new();
    let mut obligations = Vec::new();
    for (e, entry) in law.entries.iter().enumerate() {
        match sigma.terms[e] {
            Some(t) => {
                let by = u16::try_from(missing_tys.len()).map_err(|_| DongError::Capacity)?;
                let lifted = pool.lift(t, by, fuel)?;
                env.push(lifted);
            }
            None => {
                let a = pool.inst_levels(entry.ty, &ls, fuel)?;
                let ty = substitute(pool, a, &env, e, fuel)?;
                // The kind in the residual context `Δ ⧺ missing so far`, asked of
                // the law: under σ an entry's kind can change (a level assigned).
                let mut here = ctx.types();
                here.extend(missing_tys.iter().copied());
                let kind = match ask::sort_in(store.view(), pool, &here, ty, fuel)
                    .and_then(|s| ask::kind_of_sort(&s, fuel))
                {
                    Ok(kd) => kd,
                    Err(DongError::Budget(b)) => return Err(DongError::Budget(b)),
                    Err(_) => entry.kind,
                };
                missing_tys.push(ty);
                for x in env.iter_mut() {
                    *x = pool.lift(*x, 1, fuel)?;
                }
                env.push(pool.var(0));
                obligations.push(Obligation {
                    ty,
                    kind,
                    source: Source::MissingEntry { law: law.at, entry: e },
                    name: entry.name.clone(),
                });
            }
        }
    }
    // 3. The conclusion under σ.
    let c = pool.inst_levels(law.conclusion, &ls, fuel)?;
    let concl = substitute(pool, c, &env, n, fuel)?;

    // 4. Statement and proof.
    let mut doms = ctx.types();
    doms.extend(missing_tys.iter().copied());
    let sig = pool.pis(&doms, concl);
    let head = pool.cst(law.at, &ls);
    let applied = pool.apps(head, &env);
    let body = pool.lams(&doms, applied);

    // 5. Seal one item and let the law decide.
    let role = match ask::sort_in(store.view(), pool, &[], sig, fuel) {
        Ok(sort) => match ask::kind_of_sort(&sort, fuel)? {
            EntryKind::Hypothesis => Role::Lv,
            _ => Role::Yong,
        },
        Err(DongError::Budget(b)) => return Err(DongError::Budget(b)),
        // An ill-formed statement: the law refuses the unit below, with its reason.
        Err(_) => Role::Lv,
    };
    let witness = seal_checked(store, pool, sig, body, role, Floor::NONE, univ_params, fuel)?;

    // 6. The answer.
    if obligations.is_empty() {
        Ok(Verdict::Ding(witness))
    } else {
        Ok(Verdict::Wei(Residue { obligations, law: Some(witness) }))
    }
}

/// `t` (a term in the context of the first `scope` entries of a telescope)
/// with entry `x` replaced by `env[x]`, β-normal.
fn substitute(pool: &mut Pool, t: Tm, env: &[Tm], scope: usize, fuel: &mut Fuel) -> Result<Tm, DongError> {
    let images: Vec<Tm> = env[..scope].to_vec();
    let r = pool.rebind(
        t,
        &mut |v| {
            let v = usize::from(v);
            if v < scope {
                Some(Sub::Term(images[scope - 1 - v]))
            } else {
                None
            }
        },
        fuel,
    )?;
    pool.beta_normal(r, fuel)
}

// ---------------------------------------------------------------- the search

/// Universe parameters of the law are metavariables during the search; they
/// are renamed past every parameter a context can have (`u8`).
const LEVEL_META: u16 = 0x4000;

fn to_meta(l: &Level) -> Level {
    match l {
        Level::Param(q) => Level::Param(LEVEL_META + q),
        Level::Succ(a) => Level::succ(to_meta(a)),
        Level::Max(a, b) => Level::max(to_meta(a), to_meta(b)),
        Level::IMax(a, b) => Level::imax(to_meta(a), to_meta(b)),
        Level::Zero => Level::Zero,
    }
}

fn level_resolve(l: &Level, assigned: &[Option<Level>]) -> Level {
    match l {
        Level::Param(q) if *q >= LEVEL_META => match assigned.get(usize::from(q - LEVEL_META)) {
            Some(Some(v)) => v.clone(),
            _ => l.clone(),
        },
        Level::Succ(a) => Level::succ(level_resolve(a, assigned)),
        Level::Max(a, b) => Level::max(level_resolve(a, assigned), level_resolve(b, assigned)),
        Level::IMax(a, b) => Level::imax(level_resolve(a, assigned), level_resolve(b, assigned)),
        Level::Param(_) | Level::Zero => l.clone(),
    }
}

fn level_has_meta(l: &Level) -> bool {
    match l {
        Level::Param(q) => *q >= LEVEL_META,
        Level::Succ(a) => level_has_meta(a),
        Level::Max(a, b) | Level::IMax(a, b) => level_has_meta(a) || level_has_meta(b),
        Level::Zero => false,
    }
}

/// A budget is the only error a search passes on; any other failure of a
/// helper (a variable that would escape, a question the law could not
/// answer) is a failed match.
fn soft<T>(r: Result<T, DongError>) -> Result<Option<T>, DongError> {
    match r {
        Ok(x) => Ok(Some(x)),
        Err(DongError::Budget(b)) => Err(DongError::Budget(b)),
        Err(_) => Ok(None),
    }
}

#[derive(Clone, Debug)]
struct State {
    /// Per universe parameter of the law: a level over `Δ`'s parameters.
    levels: Vec<Option<Level>>,
    /// Per entry of the law: a term in `Δ`.
    terms: Vec<Option<Tm>>,
    matched: Vec<(usize, usize)>,
    rules: Vec<MatchRule>,
    /// Set by U3a while one pair is being matched; read and cleared by `try_match`.
    abstracted: bool,
    given_up: Vec<bool>,
    /// Entries whose type has been matched against the type of their value.
    settled: Vec<bool>,
}

/// Patterns live in the context `Δ ⧺ Γ_L`: under `d` local binders, indices
/// `< d` are locals, `[d, d+n)` are the law's entries (entry `e` is
/// `d + n - 1 - e`), and `>= d + n` are `Δ`.
struct Search<'a> {
    law: &'a Telescope,
    ctx: &'a Context,
    limits: &'a Limits,
    n: usize,
    m: usize,
    /// Entry types of the law in `Δ ⧺ Γ_L`, levels as metavariables, β-normal.
    pats: Vec<Tm>,
    /// Entry types of `Δ` in `Δ ⧺ Γ_L` at depth 0, β-normal.
    dtys: Vec<Tm>,
    /// `Δ`'s entry types in `Δ` (for questions to the law).
    ctx_types: Vec<Tm>,
    hyps: Vec<usize>,
    dhyps: Vec<usize>,
    out: Vec<Recognition>,
    refused: usize,
    unbuilt: usize,
    truncated: bool,
    tried: Vec<Sigma>,
}

impl<'a> Search<'a> {
    fn new(
        pool: &mut Pool,
        law: &'a Telescope,
        ctx: &'a Context,
        limits: &'a Limits,
        fuel: &mut Fuel,
    ) -> Result<Self, DongError> {
        let (n, m) = (law.len(), ctx.len());
        if n + m >= usize::from(LEVEL_META) {
            return Err(DongError::Capacity);
        }
        let mut pats = Vec::with_capacity(n);
        for (e, entry) in law.entries.iter().enumerate() {
            let t = pool.map_levels(entry.ty, &mut |l, _| Ok(to_meta(l)), fuel)?;
            let t = pool.lift(t, (n - e) as u16, fuel)?;
            pats.push(pool.beta_normal(t, fuel)?);
        }
        let mut dtys = Vec::with_capacity(m);
        for (j, entry) in ctx.entries.iter().enumerate() {
            let t = pool.lift(entry.ty, (n + m - j) as u16, fuel)?;
            dtys.push(pool.beta_normal(t, fuel)?);
        }
        let hyps = law.entries.iter().filter(|e| e.kind == EntryKind::Hypothesis).map(|e| e.index).collect();
        let dhyps = (0..m).filter(|j| ctx.entries[*j].kind == EntryKind::Hypothesis).collect();
        Ok(Search {
            law,
            ctx,
            limits,
            n,
            m,
            pats,
            dtys,
            ctx_types: ctx.types(),
            hyps,
            dhyps,
            out: Vec::new(),
            refused: 0,
            unbuilt: 0,
            truncated: false,
            tried: Vec::new(),
        })
    }

    /// The law entry a variable at depth `d` stands for, if any.
    fn entry_of(&self, pool: &Pool, t: Tm, d: u16) -> Option<usize> {
        match pool.shape(t) {
            Shape::Var(i) if i >= d && usize::from(i - d) < self.n => Some(self.n - 1 - usize::from(i - d)),
            _ => None,
        }
    }

    // ------------------------------------------------------------ search

    fn search(
        &mut self,
        store: &mut WenStore,
        pool: &mut Pool,
        st: State,
        fuel: &mut Fuel,
        depth: u32,
    ) -> Result<(), DongError> {
        if self.out.len() >= self.limits.max_recognitions {
            self.truncated = true;
            return Ok(());
        }
        if depth >= MAX_DEPTH {
            return Err(DongError::TooDeep);
        }
        let open: Vec<usize> =
            self.hyps.iter().copied().filter(|h| st.terms[*h].is_none() && !st.given_up[*h]).collect();
        let mut pick = None;
        for h in &open {
            if self.ready(pool, &st, *h, fuel)? {
                pick = Some(*h);
                break;
            }
        }
        let Some(h) = pick.or_else(|| open.first().copied()) else {
            return self.finish(store, pool, st, fuel);
        };
        let mut cands = Vec::new();
        for j in self.dhyps.clone() {
            if let Some(next) = self.try_match(store, pool, &st, h, j, fuel)? {
                cands.push(next);
            }
        }
        // When a match was met by abstraction, the reading where `h` is still
        // owed is explored too (after the matches): abstraction can read an
        // unrelated fact as the premise.
        let also_owed = cands.is_empty() || cands.iter().any(|c| c.rules.last() == Some(&MatchRule::Abstraction));
        for next in cands {
            if self.out.len() >= self.limits.max_recognitions {
                self.truncated = true;
                return Ok(());
            }
            self.search(store, pool, next, fuel, depth + 1)?;
        }
        if also_owed {
            let mut st = st;
            st.given_up[h] = true;
            return self.search(store, pool, st, fuel, depth + 1);
        }
        Ok(())
    }

    /// A hypothesis is ready when the head of its type, under the current
    /// assignment, is not an unassigned entry.
    fn ready(&self, pool: &mut Pool, st: &State, h: usize, fuel: &mut Fuel) -> Result<bool, DongError> {
        let Some(p) = soft(self.head_resolve(pool, st, self.pats[h], 0, fuel))? else {
            return Ok(false);
        };
        let (head, _) = pool.spine(p);
        Ok(self.entry_of(pool, head, 0).is_none())
    }

    fn finish(&mut self, store: &mut WenStore, pool: &mut Pool, st: State, fuel: &mut Fuel) -> Result<(), DongError> {
        if st.matched.is_empty() {
            return Ok(());
        }
        let sigma = Sigma { levels: st.levels, terms: st.terms };
        if self.tried.contains(&sigma) {
            return Ok(());
        }
        self.tried.push(sigma.clone());
        match apply(store, pool, self.law, self.ctx, &sigma, fuel) {
            Ok(verdict) => {
                let missing = (0..self.n).filter(|e| sigma.terms[*e].is_none()).collect();
                self.out.push(Recognition {
                    law: self.law.at,
                    sigma,
                    matched: st.matched,
                    rules: st.rules,
                    missing,
                    verdict,
                });
                Ok(())
            }
            Err(DongError::Budget(b)) => Err(DongError::Budget(b)),
            Err(DongError::Refused(_)) => {
                self.refused += 1;
                Ok(())
            }
            Err(_) => {
                self.unbuilt += 1;
                Ok(())
            }
        }
    }

    /// Match law hypothesis `h` against `Δ`'s hypothesis `j`, then settle
    /// the types of everything that became assigned.
    fn try_match(
        &self,
        store: &WenStore,
        pool: &mut Pool,
        st: &State,
        h: usize,
        j: usize,
        fuel: &mut Fuel,
    ) -> Result<Option<State>, DongError> {
        let mut s = st.clone();
        s.abstracted = false;
        let mut locals = Vec::new();
        if !self.unify(store, pool, &mut s, self.pats[h], self.dtys[j], 0, &mut locals, fuel, 0)? {
            return Ok(None);
        }
        s.terms[h] = Some(pool.var((self.m - 1 - j) as u16));
        s.settled[h] = true;
        s.matched.push((h, j));
        while let Some(e) = (0..self.n).find(|e| s.terms[*e].is_some() && !s.settled[*e]) {
            s.settled[e] = true;
            let Some(val) = s.terms[e] else { break };
            let Some(ty) = soft(self.type_of_value(store, pool, val, fuel))? else {
                return Ok(None);
            };
            let ty = pool.lift(ty, self.n as u16, fuel)?;
            let ty = pool.beta_normal(ty, fuel)?;
            if !self.unify(store, pool, &mut s, self.pats[e], ty, 0, &mut locals, fuel, 0)? {
                return Ok(None);
            }
        }
        s.rules.push(if s.abstracted { MatchRule::Abstraction } else { MatchRule::FirstOrder });
        s.abstracted = false;
        Ok(Some(s))
    }

    /// The type of a term in `Δ`, as a term in `Δ`: a variable's declared
    /// type, else the law's answer.
    fn type_of_value(&self, store: &WenStore, pool: &mut Pool, val: Tm, fuel: &mut Fuel) -> Result<Tm, DongError> {
        if let Shape::Var(x) = pool.shape(val) {
            let x = usize::from(x);
            if x < self.m {
                let y = self.m - 1 - x;
                return pool.lift(self.ctx.entries[y].ty, (self.m - y) as u16, fuel);
            }
        }
        ask::type_in(store.view(), pool, &self.ctx_types, val, fuel)
    }

    // ------------------------------------------------------------ terms

    /// Substitute assigned entries at the head of `p` and β-reduce, until the
    /// head is not an assigned entry.
    fn head_resolve(&self, pool: &mut Pool, st: &State, mut p: Tm, d: u16, fuel: &mut Fuel) -> Result<Tm, DongError> {
        loop {
            let (head, args) = pool.spine(p);
            let Some(e) = self.entry_of(pool, head, d) else {
                return Ok(p);
            };
            let Some(val) = st.terms[e] else {
                return Ok(p);
            };
            fuel.charge(1)?;
            let v = pool.lift(val, d + self.n as u16, fuel)?;
            let a = pool.apps(v, &args);
            p = pool.beta_normal(a, fuel)?;
        }
    }

    /// Substitute every assigned entry and level of `p`, β-normal.
    fn full_resolve(&self, pool: &mut Pool, st: &State, p: Tm, d: u16, fuel: &mut Fuel) -> Result<Tm, DongError> {
        let mut vals: Vec<Option<Tm>> = Vec::with_capacity(self.n);
        for t in &st.terms {
            vals.push(match t {
                Some(t) => Some(pool.lift(*t, d + self.n as u16, fuel)?),
                None => None,
            });
        }
        let n = self.n as u16;
        let r = pool.rebind(
            p,
            &mut |v| {
                if v >= d && v - d < n {
                    let e = usize::from(n - 1 - (v - d));
                    Some(match vals[e] {
                        Some(t) => Sub::Term(t),
                        None => Sub::Var(v),
                    })
                } else {
                    Some(Sub::Var(v))
                }
            },
            fuel,
        )?;
        let levels = st.levels.clone();
        let r = pool.map_levels(r, &mut |l, _| Ok(level_resolve(l, &levels)), fuel)?;
        pool.beta_normal(r, fuel)
    }

    /// `t` (no locals, no entries) moved from depth `d` of `Δ ⧺ Γ_L` into `Δ`.
    fn lower(&self, pool: &mut Pool, t: Tm, d: u16, fuel: &mut Fuel) -> Result<Tm, DongError> {
        let cut = d + self.n as u16;
        pool.rebind(t, &mut |v| if v < cut { None } else { Some(Sub::Var(v - cut)) }, fuel)
    }

    /// `unify(P, T)` under `d` local binders whose types (target side) are
    /// `locals`. `P` may contain unassigned entries; `T` never does.
    #[allow(clippy::too_many_arguments)]
    fn unify(
        &self,
        store: &WenStore,
        pool: &mut Pool,
        st: &mut State,
        p: Tm,
        t: Tm,
        d: u16,
        locals: &mut Vec<Tm>,
        fuel: &mut Fuel,
        depth: u32,
    ) -> Result<bool, DongError> {
        if depth >= MAX_DEPTH {
            return Ok(false);
        }
        let depth = depth + 1;
        fuel.charge(1)?;
        let Some(p) = soft(self.head_resolve(pool, st, p, d, fuel))? else {
            return Ok(false);
        };
        // U1.
        if p == t {
            return Ok(true);
        }
        let (ph, pargs) = pool.spine(p);
        if let Some(e) = self.entry_of(pool, ph, d) {
            // U2 / U3: an unassigned entry at the head.
            if pargs.is_empty() {
                return self.assign(pool, st, e, t, d, fuel);
            }
            return self.flex(store, pool, st, e, &pargs, t, d, locals, fuel, depth);
        }
        // U4 / U5.
        if let Some(ok) = self.rigid(store, pool, st, p, t, d, locals, fuel, depth)? {
            return Ok(ok);
        }
        // U6.
        if self.limits.unfold {
            if let Some(p2) = soft(self.unfold(store, pool, p, fuel))?.flatten() {
                return self.unify(store, pool, st, p2, t, d, locals, fuel, depth);
            }
            if let Some(t2) = soft(self.unfold(store, pool, t, fuel))?.flatten() {
                return self.unify(store, pool, st, p, t2, d, locals, fuel, depth);
            }
        }
        // U7.
        Ok(soft(self.ask_conv(store, pool, st, p, t, d, locals, fuel))?.unwrap_or(false))
    }

    /// U2: `?e := T`, when `T` mentions no local.
    fn assign(&self, pool: &mut Pool, st: &mut State, e: usize, t: Tm, d: u16, fuel: &mut Fuel) -> Result<bool, DongError> {
        if pool.free_vars(t)?.iter().any(|v| *v < d) {
            return Ok(false);
        }
        let Some(val) = soft(self.lower(pool, t, d, fuel))? else {
            return Ok(false);
        };
        st.terms[e] = Some(val);
        Ok(true)
    }

    /// U3: `?e a₁ … a_k ≐ T`.
    #[allow(clippy::too_many_arguments)]
    fn flex(
        &self,
        store: &WenStore,
        pool: &mut Pool,
        st: &mut State,
        e: usize,
        pargs: &[Tm],
        t: Tm,
        d: u16,
        locals: &mut Vec<Tm>,
        fuel: &mut Fuel,
        depth: u32,
    ) -> Result<bool, DongError> {
        // (a) abstraction.
        if self.limits.abstraction {
            if let Some(val) = soft(self.abstraction(pool, st, pargs, t, d, locals, fuel))?.flatten() {
                st.terms[e] = Some(val);
                st.abstracted = true;
                return Ok(true);
            }
        }
        // (b) first order.
        let (g, bs) = pool.spine(t);
        let k = pargs.len();
        if bs.len() < k {
            return Ok(false);
        }
        let cut = bs.len() - k;
        let head = pool.apps(g, &bs[..cut]);
        if !self.assign(pool, st, e, head, d, fuel)? {
            return Ok(false);
        }
        for (a, b) in pargs.iter().zip(&bs[cut..]) {
            if !self.unify(store, pool, st, *a, *b, d, locals, fuel, depth)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// U3a: every argument (under σ) is a variable, a local or one of `Δ`,
    /// pairwise distinct, and occurs in `T`; `T` mentions no other local.
    /// Then `?e := λ y₁ … y_k. T[aᵢ ↦ yᵢ]`, η-contracted. `None`: not applicable.
    #[allow(clippy::too_many_arguments)]
    fn abstraction(
        &self,
        pool: &mut Pool,
        st: &State,
        pargs: &[Tm],
        t: Tm,
        d: u16,
        locals: &[Tm],
        fuel: &mut Fuel,
    ) -> Result<Option<Tm>, DongError> {
        let cut = d + self.n as u16;
        let mut xs: Vec<u16> = Vec::with_capacity(pargs.len());
        for a in pargs {
            let a = self.head_resolve(pool, st, *a, d, fuel)?;
            let Shape::Var(x) = pool.shape(a) else { return Ok(None) };
            if (x >= d && x < cut) || xs.contains(&x) || !pool.occurs(t, x)? {
                return Ok(None);
            }
            xs.push(x);
        }
        if pool.free_vars(t)?.iter().any(|v| *v < d && !xs.contains(v)) {
            return Ok(None);
        }
        let k = xs.len() as u16;
        // Domains: the type of aᵢ, in `Δ ⧺ y₀ … yᵢ₋₁`.
        let mut doms = Vec::with_capacity(xs.len());
        for (i, x) in xs.iter().enumerate() {
            let ty = if *x < d {
                let pos = usize::from(d - 1 - x);
                pool.lift(locals[pos], x + 1, fuel)?
            } else {
                let y = self.m - 1 - usize::from(x - cut);
                pool.lift(self.ctx.entries[y].ty, cut + (self.m - y) as u16, fuel)?
            };
            let earlier = &xs[..i];
            let iu = i as u16;
            let dom = pool.rebind(
                ty,
                &mut |v| {
                    if let Some(jj) = earlier.iter().position(|w| *w == v) {
                        Some(Sub::Var(iu - 1 - jj as u16))
                    } else if v < cut {
                        None
                    } else {
                        Some(Sub::Var(v - cut + iu))
                    }
                },
                fuel,
            );
            match soft(dom)? {
                Some(dom) => doms.push(dom),
                None => return Ok(None),
            }
        }
        let body = pool.rebind(
            t,
            &mut |v| {
                if let Some(jj) = xs.iter().position(|w| *w == v) {
                    Some(Sub::Var(k - 1 - jj as u16))
                } else if v < cut {
                    None
                } else {
                    Some(Sub::Var(v - cut + k))
                }
            },
            fuel,
        )?;
        let lam = pool.lams(&doms, body);
        Ok(Some(eta(pool, lam, fuel)?))
    }

    /// U4 and U5. `None`: the heads differ (a rigid mismatch).
    #[allow(clippy::too_many_arguments)]
    fn rigid(
        &self,
        store: &WenStore,
        pool: &mut Pool,
        st: &mut State,
        p: Tm,
        t: Tm,
        d: u16,
        locals: &mut Vec<Tm>,
        fuel: &mut Fuel,
        depth: u32,
    ) -> Result<Option<bool>, DongError> {
        // Binders: domains at `d`, bodies at `d + 1` with the target's domain as the local.
        let pair = match (pool.shape(p), pool.shape(t)) {
            (Shape::Sort(a), Shape::Sort(b)) => {
                let (a, b) = (a.clone(), b.clone());
                return Ok(Some(self.unify_level(st, &a, &b, fuel)?));
            }
            (Shape::Pi { dom: pa, cod: pb }, Shape::Pi { dom: ta, cod: tb })
            | (Shape::Lam { dom: pa, body: pb }, Shape::Lam { dom: ta, body: tb })
            | (Shape::Fix { ty: pa, body: pb }, Shape::Fix { ty: ta, body: tb }) => Some((pa, pb, ta, tb, None)),
            (Shape::Let { ty: pa, val: pv, body: pb }, Shape::Let { ty: ta, val: tv, body: tb }) => {
                Some((pa, pb, ta, tb, Some((pv, tv))))
            }
            _ => None,
        };
        if let Some((pa, pb, ta, tb, vals)) = pair {
            if !self.unify(store, pool, st, pa, ta, d, locals, fuel, depth)? {
                return Ok(Some(false));
            }
            if let Some((pv, tv)) = vals {
                if !self.unify(store, pool, st, pv, tv, d, locals, fuel, depth)? {
                    return Ok(Some(false));
                }
            }
            locals.push(ta);
            let r = self.unify(store, pool, st, pb, tb, d + 1, locals, fuel, depth);
            locals.pop();
            return Ok(Some(r?));
        }
        let (ph, pargs) = pool.spine(p);
        let (th, targs) = pool.spine(t);
        if pargs.len() != targs.len() {
            return Ok(None);
        }
        let levels = match (pool.shape(ph), pool.shape(th)) {
            (Shape::Var(a), Shape::Var(b)) if a == b => None,
            (Shape::Const { at: a, levels: la }, Shape::Const { at: b, levels: lb })
            | (Shape::Rec { at: a, levels: la }, Shape::Rec { at: b, levels: lb })
                if a == b && la.len() == lb.len() =>
            {
                Some((la.to_vec(), lb.to_vec()))
            }
            (Shape::Ctor { at: a, ctor: ca, levels: la }, Shape::Ctor { at: b, ctor: cb, levels: lb })
                if a == b && ca == cb && la.len() == lb.len() =>
            {
                Some((la.to_vec(), lb.to_vec()))
            }
            _ => return Ok(None),
        };
        if let Some((la, lb)) = levels {
            for (x, y) in la.iter().zip(&lb) {
                if !self.unify_level(st, x, y, fuel)? {
                    return Ok(Some(false));
                }
            }
        }
        for (a, b) in pargs.iter().zip(&targs) {
            if !self.unify(store, pool, st, *a, *b, d, locals, fuel, depth)? {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }

    /// Levels: an unassigned parameter of the law takes the target; a pattern
    /// without open parameters is compared by `level_eq`; else componentwise.
    fn unify_level(&self, st: &mut State, p: &Level, t: &Level, fuel: &mut Fuel) -> Result<bool, DongError> {
        let p = level_resolve(p, &st.levels);
        if let Level::Param(q) = p {
            if q >= LEVEL_META {
                st.levels[usize::from(q - LEVEL_META)] = Some(t.clone());
                return Ok(true);
            }
        }
        if !level_has_meta(&p) {
            return Ok(soft(level_eq(&p, t, fuel).map_err(DongError::from))?.unwrap_or(false));
        }
        match (&p, t) {
            (Level::Succ(a), Level::Succ(b)) => self.unify_level(st, a, b, fuel),
            (Level::Max(a1, a2), Level::Max(b1, b2)) | (Level::IMax(a1, a2), Level::IMax(b1, b2)) => {
                Ok(self.unify_level(st, a1, b1, fuel)? && self.unify_level(st, a2, b2, fuel)?)
            }
            _ => Ok(false),
        }
    }

    /// U6: unfold a shown, non-inductive item at the head of `t`, once.
    fn unfold(&self, store: &WenStore, pool: &mut Pool, t: Tm, fuel: &mut Fuel) -> Result<Option<Tm>, DongError> {
        let (head, args) = pool.spine(t);
        let Shape::Const { at, levels } = pool.shape(head) else {
            return Ok(None);
        };
        let levels = levels.to_vec();
        let view = store.view();
        let Some(zi) = view.get(at.face) else { return Ok(None) };
        let Some(meta) = zi.items().get(usize::from(at.item.0)) else { return Ok(None) };
        let Body::Shown(b) = meta.body else { return Ok(None) };
        if !matches!(zi.nodes().get(b.0 as usize), Some(node) if !matches!(node, Xing::Ind { .. } | Xing::SelfInd)) {
            return Ok(None);
        }
        fuel.charge(1)?;
        let body = pool.graft_zi(zi, b)?;
        let body = pool.inst_levels(body, &levels, fuel)?;
        let applied = pool.apps(body, &args);
        Ok(Some(pool.beta_normal(applied, fuel)?))
    }

    /// U7: when `P` has nothing open, the law's own conversion decides.
    #[allow(clippy::too_many_arguments)]
    fn ask_conv(
        &self,
        store: &WenStore,
        pool: &mut Pool,
        st: &State,
        p: Tm,
        t: Tm,
        d: u16,
        locals: &[Tm],
        fuel: &mut Fuel,
    ) -> Result<bool, DongError> {
        let p = self.full_resolve(pool, st, p, d, fuel)?;
        let n = self.n as u16;
        if pool.free_vars(p)?.iter().any(|v| *v >= d && *v - d < n) {
            return Ok(false);
        }
        let mut open = false;
        pool.map_levels(
            p,
            &mut |l, _| {
                open |= level_has_meta(l);
                Ok(l.clone())
            },
            fuel,
        )?;
        if open {
            return Ok(false);
        }
        // Remove the entry band: the context becomes `Δ ⧺ locals`.
        let drop_band = |pool: &mut Pool, x: Tm, at: u16, fuel: &mut Fuel| {
            pool.rebind(
                x,
                &mut |v| {
                    if v < at {
                        Some(Sub::Var(v))
                    } else if v - at < n {
                        None
                    } else {
                        Some(Sub::Var(v - n))
                    }
                },
                fuel,
            )
        };
        let p = drop_band(pool, p, d, fuel)?;
        let t = drop_band(pool, t, d, fuel)?;
        let mut ctx = self.ctx_types.clone();
        for (i, l) in locals.iter().enumerate() {
            ctx.push(drop_band(pool, *l, i as u16, fuel)?);
        }
        ask::convertible_in(store.view(), pool, &ctx, p, t, fuel)
    }
}

/// η-contract `λ y. f y` to `f` (when `f` does not mention `y`), innermost first.
fn eta(pool: &mut Pool, t: Tm, fuel: &mut Fuel) -> Result<Tm, DongError> {
    let Shape::Lam { dom, body } = pool.shape(t) else {
        return Ok(t);
    };
    let body = eta(pool, body, fuel)?;
    if let Shape::App { fun, arg } = pool.shape(body) {
        if pool.shape(arg) == Shape::Var(0) && !pool.occurs(fun, 0)? {
            return pool.rebind(fun, &mut |v| v.checked_sub(1).map(Sub::Var), fuel);
        }
    }
    Ok(pool.lam(dom, body))
}

