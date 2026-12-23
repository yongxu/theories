//! 移境 (shift by deletion): drop one entry of a law's telescope and say what
//! becomes of the law.
//!
//! Built at stage 1. The algorithm is `DESIGN.md` §6; its gates are
//! `tests/stage1_usage_shift.rs` (S1–S6) and `tests/dong_shift.rs`.
//!
//! Three outcomes, by where the entry is used ([`DropClass`]):
//!
//! * **cited nowhere** — the law without the entry is built (signature and
//!   proof re-indexed) and the law re-checks it: `定`, the new item is the witness.
//! * **cited in the proof only** — every step that cites it becomes a typed
//!   [`Hole`]; the *residual law* (the telescope without the entry, one
//!   hypothesis per distinct hole, the same conclusion, the proof with each
//!   hole replaced by its hypothesis) is built and the law checks it: `未`
//!   whose obligations are the holes and whose `law` is that checked statement.
//!   "What is missing" is then itself a checked sentence.
//! * **part of the statement** (a later entry's type or the conclusion
//!   mentions it) — the statement without it is not a statement: `未` with one
//!   `Source::InStatement` obligation naming the dependents. No residual law.
//!
//! A hole is the *step that cites* the entry, not the bare variable: the
//! largest application `f a₀ … aₙ` in which the entry is the head or one of
//! the `aᵢ` themselves. Its type is asked of the law ([`crate::ask`]). Its
//! hypothesis abstracts every local binder in scope at the step, because all
//! of them are available to whoever fills the hole: that is the weakest
//! obligation, and it makes the residual law the strongest one this proof
//! supports. Which of those binders the step itself used is reported beside
//! it ([`LocalBinder::used`]).
//!
//! Deleting an entry from a proof never shows that the law fails without it:
//! another proof might not cite it. That takes a counterexample:
//! [`dropped_claim`] gives the statement without the entry, for
//! [`crate::attest_bei`]. Even then a weaker or a different premise may do.

use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::Xing;
use daoli_wen_ti::{Body, FaceId, Fuel, ItemIdx, Reach};

use crate::ask;
use crate::pool::{Pool, Shape, Sub, Tm};
use crate::telescope::{EntryKind, Split, Telescope};
use crate::usage::{usage, Site, Usage};
use crate::verdict::{seal_checked, Claim, Floor, Obligation, Residue, Source, Verdict, Witness};
use crate::{DongError, ItemAt, View, WenStore, MAX_DEPTH};

/// Options controlling how [`drop_entry_with_options`] prepares a law before
/// shifting. The default keeps `drop_entry`'s strict zero-inlining behaviour.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ShiftOptions {
    /// When `true`, inline non-inductive `Body::Shown` `Reach::In` helper items
    /// belonging to the law's *own* unit (`at.face`). Cross-unit interiors,
    /// hidden (`Body::Hidden`) items, posited items, and inductive declarations
    /// are never inlined or leaked.
    pub inline_interior: bool,
}

/// Where the dropped entry is used; decides the outcome.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropClass {
    /// Not in the proof, not in a later type, not in the conclusion.
    Unused,
    /// In the proof only.
    ProofOnly,
    /// In a later entry's type or in the conclusion.
    InStatement,
    /// The proof could not be read against this entry: the item is posited,
    /// or its body does not bind the entry with a leading λ.
    Unread,
}

/// How a local variable of a hole came into scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderKind {
    Lam,
    Pi,
    Fix,
    /// A `let`: it has a value, is not abstracted by the hole's hypothesis and
    /// is not passed to it (the law's read-back has its value in place).
    Let,
}

/// One binder between the proof's λ-prefix and a hole, outermost first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalBinder {
    pub kind: BinderKind,
    /// Its type, in the context of the telescope and the binders before it.
    pub ty: Tm,
    /// Whether the step depends on it: its term or its type mentions it, or
    /// the type of a later used binder does. Derived commentary; the
    /// hypothesis abstracts every non-`let` binder either way.
    pub used: bool,
}

/// One step of the proof that cited the dropped entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hole {
    pub site: Site,
    /// The citing step, in the context of the telescope and `locals`.
    pub term: Tm,
    pub locals: Vec<LocalBinder>,
    /// The type of `term` as the law infers it, in the context of the
    /// telescope and the non-`let` locals. `None` when the law could not give
    /// it (then the hole is kept, so its site is still reported, and the
    /// verdict is the floor with an `Unread` obligation).
    pub ty: Option<Tm>,
    /// The hole as a hypothesis: `Π (non-let locals). ty`, in the context of
    /// the telescope *without* the dropped entry. `None` when it cannot be
    /// stated there (the type, or a local's type, mentions the dropped entry).
    pub hypothesis: Option<Tm>,
    /// Which obligation of the verdict this hole became (holes with one
    /// hypothesis share an obligation).
    pub obligation: Option<usize>,
}

/// The answer of [`drop_entry`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shifted {
    pub of: ItemAt,
    pub dropped: usize,
    pub class: DropClass,
    /// Empty unless `class` is `ProofOnly`. In path order.
    pub holes: Vec<Hole>,
    /// `定` (the law without the entry, checked) or `未` (see the module docs).
    pub verdict: Verdict,
}

/// Drop entry `k` of item `at` and report.
///
/// Takes the store mutably only to rehearse the derived unit (`Store::lin`);
/// the store is unchanged on return.
pub fn drop_entry(
    store: &mut WenStore,
    pool: &mut Pool,
    at: ItemAt,
    split: Split,
    k: usize,
    fuel: &mut Fuel,
) -> Result<Shifted, DongError> {
    drop_entry_with_options(store, pool, at, split, k, ShiftOptions::default(), fuel)
}

/// Drop entry `k` of item `at` with same-unit `Reach::In` non-inductive helper
/// inlining enabled (convenience wrapper over [`drop_entry_with_options`]).
pub fn drop_entry_inlining(
    store: &mut WenStore,
    pool: &mut Pool,
    at: ItemAt,
    split: Split,
    k: usize,
    fuel: &mut Fuel,
) -> Result<Shifted, DongError> {
    drop_entry_with_options(store, pool, at, split, k, ShiftOptions { inline_interior: true }, fuel)
}

/// Drop entry `k` of item `at` under explicit [`ShiftOptions`].
///
/// When `options.inline_interior` is `true`, non-inductive `Body::Shown`
/// `Reach::In` helpers from `at.face` itself are inlined into the law's
/// statement and proof before analysis and sealing; private interiors of any
/// other committed unit are never read or leaked.
///
/// When a proof body is present but not η-long (`bound < n`), the body is
/// safely η-expanded before building holes and the residual law, eliminating
/// the solvable `NotYet` paths without weakening any check: the law must still
/// admit the resulting unit via `Store::lin`.
///
/// Takes the store mutably only to rehearse the derived unit (`Store::lin`);
/// the store is unchanged on return.
pub fn drop_entry_with_options(
    store: &mut WenStore,
    pool: &mut Pool,
    at: ItemAt,
    split: Split,
    k: usize,
    options: ShiftOptions,
    fuel: &mut Fuel,
) -> Result<Shifted, DongError> {
    let mut u = usage(store.view(), pool, at, split, fuel)?;
    let n = u.telescope.len();
    if k >= n {
        return Err(DongError::NoSuchEntry { entry: k, len: n });
    }
    let entry = &u.telescope.entries[k];
    let use_k = &u.uses[k];
    let done = |class, holes, verdict| Ok(Shifted { of: at, dropped: k, class, holes, verdict });

    // 2. Part of the statement: there is no statement without it.
    if use_k.in_statement() {
        let ob = Obligation {
            ty: entry.ty,
            kind: entry.kind,
            source: Source::InStatement { entries: use_k.in_types.clone(), conclusion: use_k.in_conclusion },
            name: entry.name.clone(),
        };
        return done(DropClass::InStatement, Vec::new(), Verdict::Wei(Residue { obligations: vec![ob], law: None }));
    }
    let mut proper = match u.proper {
        Some(p) => p,
        None => {
            let ob = unread(&u, k, DongError::Posited(at));
            return done(DropClass::Unread, Vec::new(), Verdict::Wei(Residue { obligations: vec![ob], law: None }));
        }
    };
    let mut bound = u.bound;
    let mut sites_override: Option<Vec<Site>> = None;

    // Controlled same-unit `Reach::In` inlining (never leaks other units).
    if options.inline_interior {
        let inlined_proper = inline_same_unit_in(store.view(), pool, at.face, proper, fuel)?;
        if inlined_proper != proper {
            proper = inlined_proper;
            sites_override = Some(sites_in_proper(pool, proper, bound, k, fuel)?);
        }
        inline_telescope(store.view(), pool, at.face, &mut u.telescope, fuel)?;
    }

    // 3. Cited nowhere (and bound by the body): the law without it, re-checked.
    let is_unused = match &sites_override {
        Some(s) => s.is_empty(),
        None => u.uses[k].sites.is_empty(),
    };
    if k < bound && is_unused {
        let (types, concl) = without(pool, &u.telescope, k, fuel)?;
        let proper2 = past(pool, proper, bound, k, fuel)?;
        let body = pool.lams(&types[..bound - 1], proper2);
        let sig = pool.pis(&types, concl);
        let verdict = match seal_law(store, pool, &u.telescope, sig, body, fuel) {
            Ok(w) => Verdict::Ding(w),
            Err(e) if floorable(&e) => Verdict::Wei(Residue { obligations: vec![unread(&u, k, e)], law: None }),
            Err(e) => return Err(e),
        };
        return done(DropClass::Unused, Vec::new(), verdict);
    }

    // Safe η-expansion when the proof body binds fewer than `n` leading λs:
    // resolves both `k >= bound` and `bound != n` residual-law cases while
    // leaving `bound == n` laws untouched.
    if bound < n {
        proper = eta_expand(pool, proper, bound, n, fuel)?;
        bound = n;
        sites_override = Some(sites_in_proper(pool, proper, bound, k, fuel)?);
    }

    // 4. Cited in the proof only: typed holes and the residual law.
    let sites = sites_override.as_deref().unwrap_or(&u.uses[k].sites);
    let (holes, verdict) = proof_only(store, pool, &u, proper, bound, sites, k, fuel)?;
    done(DropClass::ProofOnly, holes, verdict)
}

/// Inline non-inductive `Body::Shown` `Reach::In` helper items belonging to
/// `home` inside `term`.
///
/// Visibility rules (strict):
/// - References to any unit other than `home` (`at.face != home`) are left
///   untouched so another committed unit's private interior is never leaked
///   (`Pool::standing` / `WenLiLaw` will refuse it if it is `Reach::In`).
/// - Only `Reach::In` items with `Body::Shown` whose node is not `Xing::Ind`
///   or `Xing::SelfInd` are inlined; `Body::Hidden` and `Body::Posited` items
///   are never unfolded.
/// - Cycles are rejected with [`DongError::InteriorItem`], depth is bounded by
///   [`MAX_DEPTH`], and every step charges `fuel`.
pub fn inline_same_unit_in(
    view: View<'_>,
    pool: &mut Pool,
    home: FaceId,
    term: Tm,
    fuel: &mut Fuel,
) -> Result<Tm, DongError> {
    let mut memo = BTreeMap::new();
    let mut visiting = Vec::new();
    inline_at(view, pool, home, term, &mut memo, &mut visiting, fuel, 0)
}

/// Inline same-unit `Reach::In` helpers across a telescope's entry types and
/// conclusion (preserving entry metadata and indices).
fn inline_telescope(
    view: View<'_>,
    pool: &mut Pool,
    home: FaceId,
    tel: &mut Telescope,
    fuel: &mut Fuel,
) -> Result<(), DongError> {
    for entry in &mut tel.entries {
        entry.ty = inline_same_unit_in(view, pool, home, entry.ty, fuel)?;
    }
    tel.conclusion = inline_same_unit_in(view, pool, home, tel.conclusion, fuel)?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn inline_at(
    view: View<'_>,
    pool: &mut Pool,
    home: FaceId,
    t: Tm,
    memo: &mut BTreeMap<u32, Tm>,
    visiting: &mut Vec<ItemIdx>,
    fuel: &mut Fuel,
    depth: u32,
) -> Result<Tm, DongError> {
    if depth >= MAX_DEPTH {
        return Err(DongError::TooDeep);
    }
    if let Some(&r) = memo.get(&t.index()) {
        return Ok(r);
    }
    fuel.charge(1)?;
    let r = match pool.shape(t) {
        Shape::Const { at, levels } if at.face == home => {
            let levels_owned = levels.to_vec();
            let Some(zi) = view.get(home) else {
                return Ok(t);
            };
            let Some(meta) = zi.items().get(at.item.0 as usize).copied() else {
                return Ok(t);
            };
            if meta.reach != Reach::In {
                t
            } else if let Body::Shown(b) = meta.body {
                match zi.nodes().get(b.0 as usize) {
                    Some(Xing::Ind { .. } | Xing::SelfInd) | None => t,
                    Some(_) => {
                        if visiting.contains(&at.item) {
                            return Err(DongError::InteriorItem(at));
                        }
                        visiting.push(at.item);
                        let res = (|| -> Result<Tm, DongError> {
                            let grafted = pool.graft_zi(zi, b)?;
                            let free_bound = pool.free_bound(grafted);
                            if free_bound != 0 {
                                return Err(DongError::Open { free_bound });
                            }
                            let inst = if levels_owned.is_empty() {
                                grafted
                            } else {
                                pool.inst_levels(grafted, &levels_owned, fuel)?
                            };
                            inline_at(view, pool, home, inst, memo, visiting, fuel, depth + 1)
                        })();
                        visiting.pop();
                        res?
                    }
                }
            } else {
                // Never unfold `Body::Hidden` or `Body::Posited` interior items.
                t
            }
        }
        Shape::Pi { dom, cod } => {
            let a = inline_at(view, pool, home, dom, memo, visiting, fuel, depth + 1)?;
            let b = inline_at(view, pool, home, cod, memo, visiting, fuel, depth + 1)?;
            if a == dom && b == cod { t } else { pool.pi(a, b) }
        }
        Shape::Lam { dom, body } => {
            let a = inline_at(view, pool, home, dom, memo, visiting, fuel, depth + 1)?;
            let b = inline_at(view, pool, home, body, memo, visiting, fuel, depth + 1)?;
            if a == dom && b == body { t } else { pool.lam(a, b) }
        }
        Shape::Fix { ty, body } => {
            let a = inline_at(view, pool, home, ty, memo, visiting, fuel, depth + 1)?;
            let b = inline_at(view, pool, home, body, memo, visiting, fuel, depth + 1)?;
            if a == ty && b == body { t } else { pool.fix(a, b) }
        }
        Shape::App { fun, arg } => {
            let a = inline_at(view, pool, home, fun, memo, visiting, fuel, depth + 1)?;
            let b = inline_at(view, pool, home, arg, memo, visiting, fuel, depth + 1)?;
            if a == fun && b == arg { t } else { pool.app(a, b) }
        }
        Shape::Let { ty, val, body } => {
            let a = inline_at(view, pool, home, ty, memo, visiting, fuel, depth + 1)?;
            let v = inline_at(view, pool, home, val, memo, visiting, fuel, depth + 1)?;
            let b = inline_at(view, pool, home, body, memo, visiting, fuel, depth + 1)?;
            if a == ty && v == val && b == body { t } else { pool.let_(a, v, b) }
        }
        // Cross-unit constants, constructors, recursors, sorts and variables stay untouched.
        Shape::Sort(_) | Shape::Var(_) | Shape::Const { .. } | Shape::Ctor { .. } | Shape::Rec { .. } => t,
    };
    memo.insert(t.index(), r);
    Ok(r)
}

/// η-expand a proof body with `bound < n` leading λs to bind all `n`
/// telescope entries: `p` becomes `lift(p, n - bound) #(n-bound-1) … #0`.
fn eta_expand(pool: &mut Pool, proper: Tm, bound: usize, n: usize, fuel: &mut Fuel) -> Result<Tm, DongError> {
    let extra = n - bound;
    let extra_u16 = u16::try_from(extra).map_err(|_| DongError::Capacity)?;
    let lifted = pool.lift(proper, extra_u16, fuel)?;
    let args: Vec<Tm> = (0..extra).map(|i| pool.var((extra - 1 - i) as u16)).collect();
    Ok(pool.apps(lifted, &args))
}

/// Recompute the occurrence sites of entry `k` in `proper` (under `bound`
/// leading λs), in preorder lexicographic path order.
fn sites_in_proper(pool: &Pool, proper: Tm, bound: usize, k: usize, fuel: &mut Fuel) -> Result<Vec<Site>, DongError> {
    let mut sites = Vec::new();
    let mut path = vec![1u8; bound];
    collect_sites(pool, proper, bound, k, &mut path, 0, &mut sites, fuel, 0)?;
    Ok(sites)
}

#[allow(clippy::too_many_arguments)]
fn collect_sites(
    pool: &Pool,
    t: Tm,
    bound: usize,
    k: usize,
    path: &mut Vec<u8>,
    d: u16,
    sites: &mut Vec<Site>,
    fuel: &mut Fuel,
    depth: u32,
) -> Result<(), DongError> {
    if depth >= MAX_DEPTH {
        return Err(DongError::TooDeep);
    }
    fuel.charge(1)?;
    if let Shape::Var(j) = pool.shape(t) {
        if j >= d && usize::from(j - d) < bound && bound - 1 - usize::from(j - d) == k {
            sites.push(Site { path: path.clone(), depth: d });
        }
        return Ok(());
    }
    for (i, (c, binds)) in pool.children(t).into_iter().enumerate() {
        let cd = if binds { d.checked_add(1).ok_or(DongError::Capacity)? } else { d };
        path.push(i as u8);
        let r = collect_sites(pool, c, bound, k, path, cd, sites, fuel, depth + 1);
        path.pop();
        r?;
    }
    Ok(())
}

/// The statement of `tel` without entry `k`: `Π (entries ≠ k). conclusion`,
/// closed, over the item's own universe parameters.
/// `Err(DongError::Escapes { .. })` when a later type or the conclusion
/// mentions `k` (there is no such statement).
pub fn dropped_claim(pool: &mut Pool, tel: &Telescope, k: usize, fuel: &mut Fuel) -> Result<Claim, DongError> {
    if k >= tel.len() {
        return Err(DongError::NoSuchEntry { entry: k, len: tel.len() });
    }
    let (types, concl) = without(pool, tel, k, fuel)?;
    Ok(Claim { statement: pool.pis(&types, concl), univ_params: tel.meta.univ_params })
}

// ---------------------------------------------------------------- helpers

/// Errors that make an answer the floor (`未` with an `Unread` obligation)
/// rather than end the analysis: the budget and the desk's own limits end it.
fn floorable(e: &DongError) -> bool {
    !matches!(e, DongError::Budget(_) | DongError::TooDeep | DongError::Capacity)
}

/// The `Unread` obligation of the floor: the dropped entry's own type (in the
/// context of the entries before it), and why nothing better was read.
fn unread(u: &Usage, k: usize, why: DongError) -> Obligation {
    let e = &u.telescope.entries[k];
    Obligation { ty: e.ty, kind: e.kind, source: Source::Unread(why), name: e.name.clone() }
}

/// Re-index a term under entries `0 .. scope` past entry `k`: entries after
/// `k` keep their index, entries before it move one in. `k` itself has no
/// image (`Escapes`).
fn past(pool: &mut Pool, t: Tm, scope: usize, k: usize, fuel: &mut Fuel) -> Result<Tm, DongError> {
    pool.rebind(
        t,
        &mut |v| {
            let v_ = usize::from(v);
            if v_ >= scope {
                // Not an entry (a closed telescope has none); keep it consistent.
                return Some(Sub::Var(if scope > k { v - 1 } else { v }));
            }
            let x = scope - 1 - v_;
            if x == k {
                None
            } else if x < k && scope > k {
                Some(Sub::Var(v - 1))
            } else {
                Some(Sub::Var(v))
            }
        },
        fuel,
    )
}

/// The entry types and the conclusion of `tel` without entry `k`.
fn without(pool: &mut Pool, tel: &Telescope, k: usize, fuel: &mut Fuel) -> Result<(Vec<Tm>, Tm), DongError> {
    let mut types = Vec::with_capacity(tel.len().saturating_sub(1));
    for (j, e) in tel.entries.iter().enumerate() {
        if j != k {
            types.push(past(pool, e.ty, j, k, fuel)?);
        }
    }
    let concl = past(pool, tel.conclusion, tel.len(), k, fuel)?;
    Ok((types, concl))
}

/// Seal one derived law `sig := body` standing as `tel`'s item does (its
/// declared wall is the floor, never dropped), and have the law re-check it.
fn seal_law(
    store: &mut WenStore,
    pool: &mut Pool,
    tel: &Telescope,
    sig: Tm,
    body: Tm,
    fuel: &mut Fuel,
) -> Result<Witness, DongError> {
    let floor = Floor { wall: tel.meta.wall, stratum: tel.meta.stratum };
    seal_checked(store, pool, sig, body, tel.meta.role, floor, tel.meta.univ_params, fuel)
}

/// One binder on the way from the proof proper to a hole, with a `let`'s value.
struct Local {
    binder: LocalBinder,
    val: Option<Tm>,
}

fn is_app(pool: &Pool, root: Tm, path: &[u8]) -> bool {
    matches!(pool.at_path(root, path).map(|(t, _)| pool.shape(t)), Some(Shape::App { .. }))
}

/// The citing step of an occurrence at `p` (relative to `proper`): the top of
/// the largest application in which the occurrence is the head or a direct
/// argument; the occurrence itself when its parent is no application.
fn citing_step(pool: &Pool, proper: Tm, p: &[u8]) -> Vec<u8> {
    let mut q = p.to_vec();
    if q.is_empty() || !is_app(pool, proper, &q[..q.len() - 1]) {
        return q;
    }
    q.pop();
    while let Some(&last) = q.last() {
        if last == 0 && is_app(pool, proper, &q[..q.len() - 1]) {
            q.pop();
        } else {
            break;
        }
    }
    q
}

/// §6 step 4: holes, their hypotheses, the residual law (or the floor).
#[allow(clippy::too_many_arguments)]
fn proof_only(
    store: &mut WenStore,
    pool: &mut Pool,
    u: &Usage,
    proper: Tm,
    bound: usize,
    sites: &[Site],
    k: usize,
    fuel: &mut Fuel,
) -> Result<(Vec<Hole>, Verdict), DongError> {
    let tel = &u.telescope;
    let n = tel.len();
    let gamma: Vec<Tm> = tel.types()[..bound].to_vec();

    // a. The citing steps, deduplicated, outermost only, in path order.
    let mut tops: Vec<Vec<u8>> = sites.iter().map(|s| citing_step(pool, proper, &s.path[bound..])).collect();
    tops.sort();
    tops.dedup();
    let tops: Vec<Vec<u8>> =
        tops.iter().filter(|t| !tops.iter().any(|o| o.len() < t.len() && t.starts_with(o))).cloned().collect();

    let mut holes: Vec<Hole> = Vec::new();
    let mut hyps: Vec<Tm> = Vec::new();
    let mut first_path: Vec<Vec<u8>> = Vec::new();
    let mut failure: Option<DongError> = None;
    for top in &tops {
        // b. Locals.
        let mut locals: Vec<Local> = Vec::new();
        let mut t = proper;
        for &step in top {
            let (c, binds) = *pool.children(t).get(step as usize).ok_or(DongError::NodeOutOfRange)?;
            if binds {
                let (kind, ty, val) = match pool.shape(t) {
                    Shape::Lam { dom, .. } => (BinderKind::Lam, dom, None),
                    Shape::Pi { dom, .. } => (BinderKind::Pi, dom, None),
                    Shape::Fix { ty, .. } => (BinderKind::Fix, ty, None),
                    Shape::Let { ty, val, .. } => (BinderKind::Let, ty, Some(val)),
                    _ => return Err(DongError::NodeOutOfRange),
                };
                locals.push(Local { binder: LocalBinder { kind, ty, used: false }, val });
            }
            t = c;
        }
        let term = t;
        let m = locals.len();
        let non_let: Vec<usize> = (0..m).filter(|&a| locals[a].binder.kind != BinderKind::Let).collect();
        let m1 = non_let.len();

        // c. The type of the step, asked of the law.
        let mut wrapped = term;
        for l in locals.iter().rev() {
            wrapped = match l.val {
                Some(val) => pool.let_(l.binder.ty, val, wrapped),
                None => pool.lam(l.binder.ty, wrapped),
            };
        }
        let closed = pool.lams(&gamma, wrapped);
        let read = ask::type_of_closed(store.view(), pool, closed, fuel).and_then(|tc| {
            let (_, all) = pool.strip_pis(tc, bound).ok_or(DongError::Law(daoli_wen_li::LiError::NotAFunction))?;
            let (_, ty) = pool.strip_pis(all, m1).ok_or(DongError::Law(daoli_wen_li::LiError::NotAFunction))?;
            Ok((all, ty))
        });
        let mut site_path = vec![1u8; bound];
        site_path.extend_from_slice(top);
        let (all, ty) = match read {
            Ok(x) => x,
            Err(e) if floorable(&e) => {
                failure.get_or_insert(e);
                holes.push(Hole {
                    site: Site { path: site_path, depth: m as u16 },
                    term,
                    locals: locals.iter().map(|l| l.binder).collect(),
                    ty: None,
                    hypothesis: None,
                    obligation: None,
                });
                continue;
            }
            Err(e) => return Err(e),
        };

        // d. Which locals the step depends on.
        let mut used = vec![false; m];
        for j in (0..m).rev() {
            let mut b = pool.occurs(term, (m - 1 - j) as u16)?;
            if !b {
                if let Some(r) = non_let.iter().position(|&a| a == j) {
                    b = pool.occurs(ty, (m1 - 1 - r) as u16)?;
                }
            }
            for a in j + 1..m {
                if b {
                    break;
                }
                b = used[a] && pool.occurs(locals[a].binder.ty, (a - 1 - j) as u16)?;
            }
            used[j] = b;
        }
        for (l, b) in locals.iter_mut().zip(&used) {
            l.binder.used = *b;
        }

        // e. The hole as a hypothesis over Γ∖k.
        let hypothesis = match pool.rebind(
            all,
            &mut |v| {
                let v_ = usize::from(v);
                if v_ >= bound {
                    return Some(Sub::Var(v - 1));
                }
                let x = bound - 1 - v_;
                if x == k {
                    return None;
                }
                let x1 = if x < k { x } else { x - 1 };
                Some(Sub::Var((bound - 2 - x1) as u16))
            },
            fuel,
        ) {
            Ok(h) => Some(h),
            Err(e @ DongError::Escapes { .. }) => {
                failure.get_or_insert(e);
                None
            }
            Err(e) => return Err(e),
        };

        // f (first half). Deduplicate hypotheses by handle.
        let obligation = hypothesis.map(|h| match hyps.iter().position(|x| *x == h) {
            Some(i) => i,
            None => {
                hyps.push(h);
                first_path.push(site_path.clone());
                hyps.len() - 1
            }
        });
        holes.push(Hole {
            site: Site { path: site_path, depth: m as u16 },
            term,
            locals: locals.iter().map(|l| l.binder).collect(),
            ty: Some(ty),
            hypothesis,
            obligation,
        });
    }

    // The obligations that could be stated, each typed after the ones before it.
    let h = hyps.len();
    let (types, concl) = without(pool, tel, k, fuel)?;
    let mut obligations = Vec::with_capacity(h + 1);
    for (i, hy) in hyps.iter().enumerate() {
        let ty = pool.lift(*hy, i as u16, fuel)?;
        let mut ctx = types.clone();
        for prev in obligations.iter().map(|o: &Obligation| o.ty) {
            ctx.push(prev);
        }
        let kind = match ask::sort_in(store.view(), pool, &ctx, ty, fuel).and_then(|s| ask::kind_of_sort(&s, fuel)) {
            Ok(kd) => kd,
            Err(e) if floorable(&e) => EntryKind::Undecided,
            Err(e) => return Err(e),
        };
        obligations.push(Obligation { ty, kind, source: Source::Hole { path: first_path[i].clone() }, name: None });
    }
    if let Some(e) = failure {
        obligations.push(unread(u, k, e));
        return Ok((holes, Verdict::Wei(Residue { obligations, law: None })));
    }

    // f (second half). The residual law: Γ∖k ⧺ H ⊢ C, its proof rebuilt by path.
    let mut doms = types;
    doms.extend(obligations.iter().map(|o| o.ty));
    let concl = pool.lift(concl, h as u16, fuel)?;
    let sig = pool.pis(&doms, concl);
    let slots: Vec<(Vec<u8>, usize, Vec<bool>)> = tops
        .iter()
        .zip(&holes)
        .map(|(top, hole)| {
            let lets = hole.locals.iter().map(|b| b.kind == BinderKind::Let).collect();
            (top.clone(), hole.obligation.unwrap_or(0), lets)
        })
        .collect();
    let mut path = Vec::new();
    let rebuilt = rebuild(pool, proper, &mut path, 0, &Plan { slots: &slots, n, k, h }, fuel, 0)?;
    let body = pool.lams(&doms, rebuilt);
    match seal_law(store, pool, tel, sig, body, fuel) {
        Ok(w) => Ok((holes, Verdict::Wei(Residue { obligations, law: Some(w) }))),
        Err(e) if floorable(&e) => {
            obligations.push(unread(u, k, e));
            Ok((holes, Verdict::Wei(Residue { obligations, law: None })))
        }
        Err(e) => Err(e),
    }
}

/// What the rebuild of the proof needs: the hole tops with their slots and
/// which of their locals are `let`s; the telescope length, the dropped entry
/// and the number of hypotheses.
struct Plan<'a> {
    slots: &'a [(Vec<u8>, usize, Vec<bool>)],
    n: usize,
    k: usize,
    h: usize,
}

/// Rebuild the subterm `t` of the proof proper at `path`, under `d` local
/// binders, into the context `Γ∖k ⧺ H`.
fn rebuild(pool: &mut Pool, t: Tm, path: &mut Vec<u8>, d: u16, plan: &Plan<'_>, fuel: &mut Fuel, depth: u32) -> Result<Tm, DongError> {
    if depth >= crate::MAX_DEPTH {
        return Err(DongError::TooDeep);
    }
    fuel.charge(1)?;
    let (n, k, h) = (plan.n, plan.k, plan.h);
    if let Some((_, s, lets)) = plan.slots.iter().find(|(top, _, _)| top == path) {
        // The hypothesis applied to the non-let locals, outermost first.
        let m = lets.len();
        let head = pool.var(d + (h - 1 - s) as u16);
        let args: Vec<Tm> = (0..m).filter(|&a| !lets[a]).map(|a| pool.var((m - 1 - a) as u16)).collect();
        return Ok(pool.apps(head, &args));
    }
    if !plan.slots.iter().any(|(top, _, _)| top.starts_with(path)) {
        return pool.rebind(
            t,
            &mut |v| {
                if v < d {
                    return Some(Sub::Var(v));
                }
                if usize::from(v - d) >= n {
                    return Some(Sub::Var(v - 1 + h as u16));
                }
                let x = n - 1 - usize::from(v - d);
                if x == k {
                    return None;
                }
                let x1 = if x < k { x } else { x - 1 };
                Some(Sub::Var(d + (h + (n - 2 - x1)) as u16))
            },
            fuel,
        );
    }
    let kids = pool.children(t);
    let mut out = Vec::with_capacity(kids.len());
    for (i, (c, binds)) in kids.into_iter().enumerate() {
        path.push(i as u8);
        let r = rebuild(pool, c, path, d + binds as u16, plan, fuel, depth + 1);
        path.pop();
        out.push(r?);
    }
    Ok(match pool.shape(t) {
        Shape::Pi { .. } => pool.pi(out[0], out[1]),
        Shape::Lam { .. } => pool.lam(out[0], out[1]),
        Shape::Fix { .. } => pool.fix(out[0], out[1]),
        Shape::App { .. } => pool.app(out[0], out[1]),
        Shape::Let { .. } => pool.let_(out[0], out[1], out[2]),
        _ => t,
    })
}

