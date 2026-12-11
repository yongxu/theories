//! 裁决: four answers, each with what makes it more than an opinion.
//!
//! * `定` — settled: a [`Witness`], a sealed unit whose item states and proves it.
//! * `缺` — shown undecided *in this context*: two witnesses, one refuting
//!   "it holds everywhere in the context", one refuting "it fails everywhere".
//! * `悖` — refuted: a witness of `claim → F` for an empty proposition `F`.
//!   `逾` is the sub-kind that also names an excess.
//! * `未` — no witness: the [`Obligation`]s left, and, when it could be built,
//!   the weaker law "obligations ⊢ conclusion" as a witness of its own.
//!
//! "Shown undecided here" and "the search found nothing" are different facts
//! and never share a value: only `未` is what a failed search returns.
//!
//! **Trust.** A witness is untrusted until [`Witness::recheck`] has put it
//! before the law: the unit is committed inside a scoped rehearsal
//! (`Store::lin`), so it passes the membrane's structural gates (walls,
//! strata, imports) and `WenLiLaw` exactly as a corpus unit would, and the
//! store is left bit-for-bit as it was. (A unit that restates one the store
//! already holds has that unit's face and cannot be rehearsed; it goes
//! through the same gates but the duplicate face ([`twin_gates`]), on its own
//! nodes, and then before the law, and the answer says `held`, with the
//! witness's own root: what was checked is the witness, not the stored unit.) What
//! the law then vouches for is the
//! witness item's own statement; [`Verdict::recheck`] also checks that the
//! statement has the form its verdict needs (a refutation ends in an empty
//! proposition; the two halves of a `缺` oppose each other). Everything else
//! a verdict says about itself is commentary to be read against the statement.
//!
//! In this crate a search produces only `定` and `未`. `缺` and `悖` are
//! *attested*: built from counter-witness items the caller supplies
//! ([`attest_que`], [`attest_bei`], [`attest_yu`]), which the law checks.

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_wen_li::{Level, Rejection, Xing};
use daoli_wen_li::WenLiLaw;
use daoli_wen_ti::{
    Body, CandidateZi, CommitError, Delta, FaceId, Fuel, ItemIdx, Law, Reach, Role, RootId, Wall,
};

use crate::ask;
use crate::pool::{Draft, DraftBody, Pool, Shape, Tm};
use crate::telescope::EntryKind;
use crate::{DongError, ItemAt, View, WenStore};

/// A unit an analysis built, and the item of it that states and proves a claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    pub unit: CandidateZi<Xing>,
    pub item: ItemIdx,
}

/// What the law vouched for when a witness was re-checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checked {
    pub face: FaceId,
    /// The root of the unit that was checked: always the witness's own. When
    /// the face was already `held` the store's unit may have another root
    /// (another proof of the same statements); this is not that root.
    pub root: RootId,
    pub item: ItemIdx,
    /// The wall the statement stands under (the store checked it is not
    /// narrower than what the proof cites).
    pub wall: Wall,
    pub stratum: u16,
    /// The face is held: the store already holds a unit with this very face
    /// (the same public statements). This says nothing about the proofs: the
    /// witness's own nodes went through [`twin_gates`] and the law, and
    /// `root` is still the witness's own.
    pub held: bool,
}

/// A witness whose statement does not have the form its verdict needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShapeError {
    /// The statement could not be read as a term.
    Unreadable,
    /// The statement is not `Π (_ : claim). F`.
    NotARefutation,
    /// `F` is not an empty inductive proposition of the store.
    NotFalsum,
    /// A `缺` whose context is longer than the leading Π of its claim.
    ContextTooLong,
    /// The two halves of a `缺` do not refute `Π Δ. S` and `Π Δ. (S → F)`.
    NotOpposite,
    /// A `逾` whose excess is not an `Out` item of the store.
    NoExcess,
}

/// Why a witness does not stand.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The store's gates or the law refused the unit.
    Commit(CommitError<Rejection>),
    /// The witness names no `Out` item of its unit.
    NoSuchItem(ItemIdx),
    Shape(ShapeError),
    /// Offered as another proof of a face the store does not hold.
    NoTwin(FaceId),
    /// Read as a proof, but the item has no body: a posit proves nothing.
    NoProof(ItemIdx),
}

/// The store's gates for a unit whose face it already holds: every check of
/// `Store::commit` on a `宁` except the duplicate face and the law, in the
/// same order, on the unit's own imports and nodes (`daoli-wen-ti`'s
/// `admit_ning`, which is private; this is a copy of it, to be replaced by
/// a public entry of that crate). The face fixes each item's declared wall
/// and stratum; the hidden bodies, and the imports only they use, are the
/// unit's own, so what they cite is checked here against what is declared.
pub fn twin_gates(
    view: View<'_>,
    cand: &CandidateZi<Xing>,
    fuel: &mut Fuel,
) -> Result<(), CommitError<Rejection>> {
    use daoli_wen_ti::{EpochState, ImportIdx, Node};
    let (nodes, items, imports) = (cand.nodes(), cand.items(), cand.imports());
    fuel.charge((nodes.len() + items.len() + imports.len()) as u64)?;
    if cand.law_id() != <WenLiLaw as Law<Xing>>::LAW_ID {
        return Err(CommitError::LawMismatch {
            expected: <WenLiLaw as Law<Xing>>::LAW_ID,
            found: cand.law_id(),
        });
    }
    if !items.iter().any(|m| m.reach == Reach::Out) {
        return Err(CommitError::NoOutItem);
    }
    let mut imp_wall = Vec::with_capacity(imports.len());
    let mut imp_stratum = Vec::with_capacity(imports.len());
    for (k, imp) in imports.iter().enumerate() {
        let import = ImportIdx(k as u16);
        let dep = view.get(imp.face).ok_or(CommitError::DepMissing { import, face: imp.face })?;
        if dep.epoch() != EpochState::Active {
            return Err(CommitError::DepRetired { import, face: imp.face });
        }
        let meta = dep.items().get(imp.item.0 as usize).ok_or(CommitError::DepItemMissing { import })?;
        if meta.reach != Reach::Out {
            return Err(CommitError::ImportOfInItem { import });
        }
        if meta.wall.contains(Wall::WEN) {
            return Err(CommitError::ImportOfWen { import });
        }
        imp_wall.push(meta.wall);
        imp_stratum.push(meta.stratum);
    }
    let mut cone_wall = vec![Wall::LI; nodes.len()];
    let mut cone_stratum = vec![0u16; nodes.len()];
    let mut cone_bad: Vec<Option<ItemIdx>> = vec![None; nodes.len()];
    for (i, node) in nodes.iter().enumerate() {
        let (mut w, mut s, mut bad) = (Wall::LI, 0u16, None);
        node.visit_imports(&mut |k| {
            let k = k.0 as usize;
            w = w.join(imp_wall.get(k).copied().unwrap_or(Wall::LI));
            s = s.max(imp_stratum.get(k).copied().unwrap_or(0));
        });
        node.visit_items(&mut |t| match items.get(t.0 as usize) {
            Some(target) => {
                w = w.join(target.wall);
                s = s.max(target.stratum);
            }
            None => bad = bad.or(Some(t)),
        });
        node.visit_locals(&mut |l| {
            let c = l.0 as usize;
            if c < i {
                w = w.join(cone_wall[c]);
                s = s.max(cone_stratum[c]);
                bad = bad.or(cone_bad[c]);
            }
        });
        cone_wall[i] = w;
        cone_stratum[i] = s;
        cone_bad[i] = bad;
    }
    for (i, m) in items.iter().enumerate() {
        let item = ItemIdx(i as u16);
        let at = |l: daoli_wen_ti::Local| l.0 as usize;
        let mut inferred = cone_wall[at(m.sig)];
        let mut dep_stratum = cone_stratum[at(m.sig)];
        let mut bad = cone_bad[at(m.sig)];
        if let Body::Shown(b) | Body::Hidden(b) = m.body {
            inferred = inferred.join(cone_wall[at(b)]);
            dep_stratum = dep_stratum.max(cone_stratum[at(b)]);
            bad = bad.or(cone_bad[at(b)]);
        }
        if let Some(target) = bad {
            return Err(CommitError::SameUnitDepOutOfRange { item, target });
        }
        if dep_stratum > m.stratum {
            return Err(CommitError::StratumViolation { item, dep_stratum, item_stratum: m.stratum });
        }
        if !inferred.le(m.wall) {
            return Err(CommitError::TaintDropped { item, inferred, declared: m.wall });
        }
        if m.wall.is_pure_li() && m.body == Body::Posited {
            return Err(CommitError::PositedUnderLi { item });
        }
        if m.wall.contains(Wall::WEN) && m.body != Body::Posited {
            return Err(CommitError::WenNotPosited { item });
        }
        if m.wall.contains(Wall::YUN) && m.role == Role::Lv && matches!(m.body, Body::Hidden(_)) {
            return Err(CommitError::YunHiddenLv { item });
        }
    }
    Ok(())
}

impl Witness {
    fn meta(&self) -> Result<daoli_wen_ti::ItemMeta, Refusal> {
        match self.unit.items().get(self.item.0 as usize) {
            Some(m) if m.reach == Reach::Out => Ok(*m),
            _ => Err(Refusal::NoSuchItem(self.item)),
        }
    }

    /// Put the unit before the store's gates and the law, in a rehearsal that
    /// leaves the store untouched.
    ///
    /// A face is a unit's public statements (its `Out` signatures, shown
    /// bodies, walls and strata), and the store holds one unit per face. A
    /// derived unit that restates a corpus unit has that unit's face: the
    /// instance of a one-law unit at its own context, a bridge to items that
    /// already state the claim, another proof of the same statements. It
    /// cannot be rehearsed (the store would refuse a duplicate face), so it
    /// goes through [`twin_gates`] (every gate of the store but the duplicate
    /// face, run on the witness's own imports and nodes, hidden bodies
    /// included: what a hidden body cites can differ between twins) and then
    /// before the law. The answer then says `held: true` and gives the
    /// witness's own root: the proofs checked are the witness's, which can
    /// differ from the store's (`crate::proofs`).
    pub fn recheck(&self, store: &mut WenStore, fuel: &mut Fuel) -> Result<Checked, Refusal> {
        let meta = self.meta()?;
        let face = self.unit.face_hash();
        let checked = |root, held| Checked { face, root, item: self.item, wall: meta.wall, stratum: meta.stratum, held };
        if store.get(face).is_some() {
            twin_gates(store.view(), &self.unit, fuel).map_err(Refusal::Commit)?;
            store
                .law()
                .admit(&store.view(), &self.unit, fuel)
                .map_err(|rejection| Refusal::Commit(CommitError::Law(rejection)))?;
            return Ok(checked(self.unit.root(), true));
        }
        let mut lin = store.lin();
        lin.commit(Delta::Ning(self.unit.clone()), fuel).map_err(Refusal::Commit)?;
        Ok(checked(self.unit.root(), false))
    }

    /// The statement the witness item proves, grafted onto `pool`.
    pub fn statement(&self, pool: &mut Pool) -> Result<Tm, DongError> {
        let meta = self.unit.items().get(self.item.0 as usize).ok_or(DongError::NodeOutOfRange)?;
        pool.graft_candidate(&self.unit, meta.sig)
    }

    /// Whether the witness states exactly `expected` (syntactic identity).
    pub fn states(&self, pool: &mut Pool, expected: Tm) -> Result<bool, DongError> {
        Ok(self.statement(pool)? == expected)
    }

    /// Read the statement as a refutation `Π (_ : claim). F` with `F` an empty
    /// proposition of the store, and return `claim` and `F`.
    pub fn refutes(&self, view: View<'_>, pool: &mut Pool) -> Result<(Tm, Tm), Refusal> {
        let sig = self.statement(pool).map_err(|_| Refusal::Shape(ShapeError::Unreadable))?;
        let Shape::Pi { dom, cod } = pool.shape(sig) else {
            return Err(Refusal::Shape(ShapeError::NotARefutation));
        };
        match pool.shape(cod) {
            Shape::Const { at, levels } if levels.is_empty() && is_falsum(view, at) => Ok((dom, cod)),
            _ => Err(Refusal::Shape(ShapeError::NotFalsum)),
        }
    }
}

/// Is `at` an empty inductive proposition: an `Out` item with no universe
/// parameters, signature `Sort 0`, and a shown `Ind` body with no constructor?
/// This is what "false" means here; no name is consulted.
pub fn is_falsum(view: View<'_>, at: ItemAt) -> bool {
    let Some(zi) = view.get(at.face) else {
        return false;
    };
    let Some(m) = zi.items().get(at.item.0 as usize) else {
        return false;
    };
    let Body::Shown(b) = m.body else {
        return false;
    };
    let node = |l: daoli_wen_ti::Local| zi.nodes().get(l.0 as usize);
    m.reach == Reach::Out
        && m.univ_params == 0
        && matches!(node(m.sig), Some(Xing::Sort(Level::Zero)))
        && matches!(node(b), Some(Xing::Ind { ctor_tys, .. }) if ctor_tys.is_empty())
}

/// A closed statement to be judged, with the universe parameters it is written over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Claim {
    /// A closed pool term (a type; a proposition for 律-like claims).
    pub statement: Tm,
    pub univ_params: u8,
}

/// Where an obligation came from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    /// Entry `entry` of `law` that the context did not supply (recognition).
    MissingEntry { law: ItemAt, entry: usize },
    /// A step of a proof that cited a dropped entry (shift): the path of that
    /// step from the root of the proof body.
    Hole { path: Vec<u8> },
    /// The dropped entry is part of the statement itself: these later entries
    /// are typed with it, and/or the conclusion mentions it.
    InStatement { entries: Vec<usize>, conclusion: bool },
    /// The analysis could not read what it needed (no body, an interior
    /// citation, a budget): the question stays open as asked.
    Unread(DongError),
}

/// One thing still owed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Obligation {
    /// What is asked for, as a pool term. Obligation `i` of a [`Residue`] is
    /// typed in the context its analysis documents, followed by obligations
    /// `0 .. i` (as the entries of the residual law are).
    pub ty: Tm,
    pub kind: EntryKind,
    pub source: Source,
    /// A display name, when one is known. Never checked.
    pub name: Option<String>,
}

/// What `未` carries: the obligations, and the weaker law they would discharge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Residue {
    pub obligations: Vec<Obligation>,
    /// "context ⧺ obligations ⊢ conclusion", proved; `None` when it could not
    /// be built (then the obligations are the floor, and are not checked).
    pub law: Option<Witness>,
}

/// An answer. See the module documentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// 定.
    Ding(Witness),
    /// 缺: `fails` proves `(Π Δ. S) → F`, `holds` proves `(Π Δ. (S → F)) → F`,
    /// where `Δ` is the first `ctx_len` binders of the claim.
    Que { ctx_len: usize, fails: Witness, holds: Witness },
    /// 悖; with `yu`, 逾: the item naming the excess.
    Bei { witness: Witness, yu: Option<ItemAt> },
    /// 未.
    Wei(Residue),
}

impl Verdict {
    /// The one-character name of the answer.
    pub fn name(&self) -> &'static str {
        match self {
            Verdict::Ding(_) => "定",
            Verdict::Que { .. } => "缺",
            Verdict::Bei { yu: None, .. } => "悖",
            Verdict::Bei { yu: Some(_), .. } => "逾",
            Verdict::Wei(_) => "未",
        }
    }

    pub fn is_ding(&self) -> bool {
        matches!(self, Verdict::Ding(_))
    }

    /// The obligations of a `未` (empty for the other answers).
    pub fn obligations(&self) -> &[Obligation] {
        match self {
            Verdict::Wei(r) => &r.obligations,
            _ => &[],
        }
    }

    /// Re-check every witness the answer carries, and that each statement has
    /// the form the answer needs. A `未` without a residual law carries
    /// nothing to check and returns an empty list.
    pub fn recheck(&self, store: &mut WenStore, fuel: &mut Fuel) -> Result<Vec<Checked>, Refusal> {
        match self {
            Verdict::Ding(w) => Ok(vec![w.recheck(store, fuel)?]),
            Verdict::Bei { witness, yu } => {
                let c = witness.recheck(store, fuel)?;
                let view = store.view();
                witness.refutes(view, &mut Pool::new())?;
                if let Some(excess) = yu {
                    if !view.item_meta(excess.face, excess.item).is_some_and(|m| m.reach == Reach::Out) {
                        return Err(Refusal::Shape(ShapeError::NoExcess));
                    }
                }
                Ok(vec![c])
            }
            Verdict::Que { ctx_len, fails, holds } => {
                let c0 = fails.recheck(store, fuel)?;
                let c1 = holds.recheck(store, fuel)?;
                let view = store.view();
                let mut pool = Pool::new();
                let (all, f0) = fails.refutes(view, &mut pool)?;
                let (none, f1) = holds.refutes(view, &mut pool)?;
                let Some((ctx, s)) = pool.strip_pis(all, *ctx_len) else {
                    return Err(Refusal::Shape(ShapeError::ContextTooLong));
                };
                let not_s = pool.pi(s, f0);
                let expected = pool.pis(&ctx, not_s);
                if f0 != f1 || none != expected {
                    return Err(Refusal::Shape(ShapeError::NotOpposite));
                }
                Ok(vec![c0, c1])
            }
            Verdict::Wei(residue) => match &residue.law {
                Some(w) => Ok(vec![w.recheck(store, fuel)?]),
                None => Ok(Vec::new()),
            },
        }
    }
}

/// The universe levels `Param(0) … Param(n-1)`.
fn identity_levels(n: u8) -> Vec<Level> {
    (0..u16::from(n)).map(Level::Param).collect()
}

/// Seal one unit whose items state `sigs[i]` and prove it by the committed
/// item `by[i]` (at its own universe parameters). The law decides whether each
/// item's signature really is convertible with the statement.
fn bridge(
    view: View<'_>,
    pool: &mut Pool,
    sigs: &[Tm],
    by: &[ItemAt],
    univ_params: u8,
    fuel: &mut Fuel,
) -> Result<CandidateZi<Xing>, DongError> {
    let mut drafts = Vec::with_capacity(sigs.len());
    for (sig, prover) in sigs.iter().zip(by) {
        let pm = view.item_meta(prover.face, prover.item).ok_or(DongError::UnknownItem(*prover))?;
        let body = pool.cst(*prover, &identity_levels(pm.univ_params));
        let sort = ask::sort_in(view, pool, &[], *sig, fuel)?;
        let role = match ask::kind_of_sort(&sort, fuel)? {
            EntryKind::Hypothesis => Role::Lv,
            _ => Role::Yong,
        };
        let (wall, stratum) = pool.standing(view, &[*sig, body])?;
        drafts.push(Draft {
            sig: *sig,
            body: DraftBody::Hidden(body),
            role,
            reach: Reach::Out,
            wall,
            stratum,
            univ_params: univ_params.max(pm.univ_params),
        });
    }
    pool.seal(&drafts)
}

/// How a derived item stands at least: the floor of its wall and stratum.
/// The sealed item stands at the join of this floor and what its terms cite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Floor {
    pub wall: Wall,
    pub stratum: u16,
}

impl Floor {
    /// No floor beyond what the terms cite (`理`, stratum 0).
    pub const NONE: Floor = Floor { wall: Wall::LI, stratum: 0 };
}

/// Seal one derived item `sig := body` with `role` and `univ_params`,
/// standing at `floor` joined with what `sig` and `body` cite, and have the
/// law re-check it. The one sealing rule of the crate (shift and recognition
/// both use it): a source's declared wall is never dropped (the caller puts
/// it in `floor`), and the body of a `律` under `运` is shown, because the
/// store refuses a hidden one (`YunHiddenLv`); every other body is hidden.
/// `Err(DongError::Refused(_))` when the law refuses the unit; any other error
/// means no unit could be built and says nothing about the law.
#[allow(clippy::too_many_arguments)]
pub fn seal_checked(
    store: &mut WenStore,
    pool: &mut Pool,
    sig: Tm,
    body: Tm,
    role: Role,
    floor: Floor,
    univ_params: u8,
    fuel: &mut Fuel,
) -> Result<Witness, DongError> {
    let (wall, stratum) = pool.standing(store.view(), &[sig, body])?;
    let (wall, stratum) = (floor.wall.join(wall), floor.stratum.max(stratum));
    let body = if wall.contains(Wall::YUN) && role == Role::Lv {
        DraftBody::Shown(body)
    } else {
        DraftBody::Hidden(body)
    };
    let unit = pool.seal(&[Draft { sig, body, role, reach: Reach::Out, wall, stratum, univ_params }])?;
    let witness = Witness { unit, item: ItemIdx(0) };
    witness.recheck(store, fuel).map_err(DongError::Refused)?;
    Ok(witness)
}

fn stand(w: &Witness, store: &mut WenStore, fuel: &mut Fuel) -> Result<(), DongError> {
    w.recheck(store, fuel).map(|_| ()).map_err(DongError::Refused)
}

/// 定 from a supplied item: `prover` is a committed item whose signature the
/// law finds convertible with `claim`.
pub fn attest_ding(
    store: &mut WenStore,
    pool: &mut Pool,
    claim: Claim,
    prover: ItemAt,
    fuel: &mut Fuel,
) -> Result<Verdict, DongError> {
    let unit = bridge(store.view(), pool, &[claim.statement], &[prover], claim.univ_params, fuel)?;
    let witness = Witness { unit, item: ItemIdx(0) };
    stand(&witness, store, fuel)?;
    Ok(Verdict::Ding(witness))
}

/// 悖 from a supplied counter-witness: `refuter` is a committed item whose
/// signature the law finds convertible with `claim → falsum`, and `falsum` is
/// an empty proposition ([`is_falsum`]).
pub fn attest_bei(
    store: &mut WenStore,
    pool: &mut Pool,
    claim: Claim,
    falsum: ItemAt,
    refuter: ItemAt,
    fuel: &mut Fuel,
) -> Result<Verdict, DongError> {
    let view = store.view();
    if !is_falsum(view, falsum) {
        return Err(DongError::NotFalsum(falsum));
    }
    let f = pool.cst(falsum, &[]);
    let sig = pool.pi(claim.statement, f);
    let unit = bridge(view, pool, &[sig], &[refuter], claim.univ_params, fuel)?;
    let witness = Witness { unit, item: ItemIdx(0) };
    stand(&witness, store, fuel)?;
    Ok(Verdict::Bei { witness, yu: None })
}

/// 逾: a refutation as in [`attest_bei`] that also names `excess`, an `Out`
/// item of the store standing for the amount by which the claim is exceeded.
/// What relates the excess to the counterexample is not checked in this batch.
pub fn attest_yu(
    store: &mut WenStore,
    pool: &mut Pool,
    claim: Claim,
    falsum: ItemAt,
    refuter: ItemAt,
    excess: ItemAt,
    fuel: &mut Fuel,
) -> Result<Verdict, DongError> {
    if !store.view().item_meta(excess.face, excess.item).is_some_and(|m| m.reach == Reach::Out) {
        return Err(DongError::UnknownItem(excess));
    }
    match attest_bei(store, pool, claim, falsum, refuter, fuel)? {
        Verdict::Bei { witness, .. } => Ok(Verdict::Bei { witness, yu: Some(excess) }),
        other => Ok(other),
    }
}

/// 缺 from two supplied counter-witnesses: in the context `ctx`, the claim
/// `claim` (a term in `ctx`) neither holds everywhere nor fails everywhere.
/// `fails` is a committed item of type `(Π ctx. claim) → falsum`; `holds` one
/// of type `(Π ctx. (claim → falsum)) → falsum`.
#[allow(clippy::too_many_arguments)]
pub fn attest_que(
    store: &mut WenStore,
    pool: &mut Pool,
    ctx: &[Tm],
    claim: Tm,
    univ_params: u8,
    falsum: ItemAt,
    fails: ItemAt,
    holds: ItemAt,
    fuel: &mut Fuel,
) -> Result<Verdict, DongError> {
    let view = store.view();
    if !is_falsum(view, falsum) {
        return Err(DongError::NotFalsum(falsum));
    }
    let f = pool.cst(falsum, &[]);
    let all = pool.pis(ctx, claim);
    let not_claim = pool.pi(claim, f);
    let none = pool.pis(ctx, not_claim);
    let sig_fails = pool.pi(all, f);
    let sig_holds = pool.pi(none, f);
    let unit = bridge(view, pool, &[sig_fails, sig_holds], &[fails, holds], univ_params, fuel)?;
    let fails = Witness { unit: unit.clone(), item: ItemIdx(0) };
    let holds = Witness { unit, item: ItemIdx(1) };
    stand(&fails, store, fuel)?;
    Ok(Verdict::Que { ctx_len: ctx.len(), fails, holds })
}
