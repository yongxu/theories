//! 一面多证: one statement, several checked proofs, and which one is read.
//!
//! **Built for the first conversation** (`KERNEL-0-PLAN.zh.md` §4, step 1.3).
//! Its gate is `tests/two_roots_one_face.rs`.
//!
//! A unit's *face* commits its public statements; its *root* also commits the
//! hidden proofs. The store holds one unit per face. Another proof of the
//! same statements is a *twin*: a sealed unit with the same face and another
//! root. [`Proofs`] keeps the twins a reader has admitted beside the store
//! (each put before the law), and every reading of a proof names the root it
//! read: [`crate::usage::usage_in`] reads the selected unit's body,
//! [`crate::verdict::Witness::recheck`] returns the root it checked, and an
//! [`Evidence`] binds a root to the usage read from it, so that the usage of
//! one proof can never be passed off under the root of another. Only an item
//! with a body is a proof: a posit is refused ([`Refusal::NoProof`]).
//!
//! An answer that cites a face is one unit whichever proof of that face is
//! read, but what it stands on through hidden bodies follows the proof.
//! [`AnswerEvidence`] therefore carries the selection beside the answer's own
//! root, and the support read through it ([`answer_evidence`],
//! [`verify_answer`]): swapping only a selected root does not verify.
//!
//! [`conjuncts`] reads, for a proof of a conjunction built with the
//! conjunction's constructor, which entries each part of the proof cites,
//! directly or through a shared `let` the part uses.

use alloc::string::String;
use alloc::vec::Vec;

use daoli_wen_li::Xing;
use daoli_wen_ti::{Body, CandidateZi, FaceId, Fuel, ItemIdx, Reach, RootId};

use crate::pool::{Pool, Shape, Tm};
use crate::situation::{support, Support};
use crate::telescope::Split;
use crate::usage::{usage_in, EntryUse, Path, Usage};
use crate::verdict::{Checked, Refusal, Witness};
use crate::{DongError, View, WenStore, MAX_DEPTH};

/// The proofs a reader has admitted, by root. Each restates a unit the store
/// holds (the same face); the store's own unit can be admitted too, as itself.
#[derive(Clone, Debug, Default)]
pub struct Proofs {
    units: Vec<CandidateZi<Xing>>,
}

impl Proofs {
    pub fn new() -> Self {
        Self::default()
    }

    /// Admit `unit` as a proof of a face the store holds: the law checks its
    /// proofs ([`Witness::recheck`] on item `item`), and the receipt names
    /// `unit`'s own root. Refused when the store holds no unit with that face
    /// ([`Refusal::NoTwin`]) or when the law refuses it.
    pub fn admit(
        &mut self,
        store: &mut WenStore,
        unit: CandidateZi<Xing>,
        item: ItemIdx,
        fuel: &mut Fuel,
    ) -> Result<Checked, Refusal> {
        let face = unit.face_hash();
        if store.get(face).is_none() {
            return Err(Refusal::NoTwin(face));
        }
        has_proof(&unit, item)?;
        let receipt = Witness { unit: unit.clone(), item }.recheck(store, fuel)?;
        if self.get(unit.root()).is_none() {
            self.units.push(unit);
        }
        Ok(receipt)
    }

    /// The admitted proofs of `face`, in admission order.
    pub fn roots(&self, face: FaceId) -> Vec<RootId> {
        self.units.iter().filter(|u| u.face_hash() == face).map(|u| u.root()).collect()
    }

    /// The admitted unit with root `root`.
    pub fn get(&self, root: RootId) -> Option<&CandidateZi<Xing>> {
        self.units.iter().find(|u| u.root() == root)
    }
}

/// What a reader is handed about one proof of one item: the root, the law's
/// receipt for it, and the usage read from that very root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evidence {
    pub face: FaceId,
    pub root: RootId,
    pub item: ItemIdx,
    pub receipt: Checked,
    /// Per telescope entry, where the proof cites it.
    pub uses: Vec<EntryUse>,
}

/// Why evidence does not stand.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvidenceError {
    /// No admitted proof has this root.
    NotAdmitted(RootId),
    /// The law refused the proof.
    Refused(Refusal),
    /// The usage could not be read.
    Analysis(DongError),
    /// Two selected proofs of one face.
    TwoForOneFace(FaceId),
    /// The evidence says something the proof with its root does not: the
    /// named field differs from what is read again.
    Mismatch(&'static str),
}

/// Read the evidence for item `item` of the admitted proof with root `root`.
pub fn evidence(
    store: &mut WenStore,
    pool: &mut Pool,
    proofs: &Proofs,
    root: RootId,
    item: ItemIdx,
    split: Split,
    fuel: &mut Fuel,
) -> Result<Evidence, EvidenceError> {
    let unit = proofs.get(root).ok_or(EvidenceError::NotAdmitted(root))?.clone();
    // `Proofs` keeps whole units by root: the item is checked again here.
    has_proof(&unit, item).map_err(EvidenceError::Refused)?;
    let receipt = Witness { unit: unit.clone(), item }.recheck(store, fuel).map_err(EvidenceError::Refused)?;
    let usage = usage_in(store.view(), pool, &unit, item, split, fuel).map_err(EvidenceError::Analysis)?;
    Ok(Evidence { face: unit.face_hash(), root, item, receipt, uses: usage.uses })
}

/// Check `ev` against the admitted proof its root names: the law re-checks
/// that proof, and the receipt and the usage read from it must be the ones
/// `ev` carries.
pub fn verify(
    store: &mut WenStore,
    pool: &mut Pool,
    proofs: &Proofs,
    ev: &Evidence,
    split: Split,
    fuel: &mut Fuel,
) -> Result<(), EvidenceError> {
    let again = evidence(store, pool, proofs, ev.root, ev.item, split, fuel)?;
    if again.face != ev.face {
        return Err(EvidenceError::Mismatch("face"));
    }
    if again.receipt != ev.receipt {
        return Err(EvidenceError::Mismatch("receipt"));
    }
    if again.uses != ev.uses {
        return Err(EvidenceError::Mismatch("usage"));
    }
    Ok(())
}

/// Item `item` of `unit` is an `Out` item with a body: something that proves.
fn has_proof(unit: &CandidateZi<Xing>, item: ItemIdx) -> Result<(), Refusal> {
    match unit.items().get(item.0 as usize) {
        Some(m) if m.reach == Reach::Out => match m.body {
            Body::Shown(_) | Body::Hidden(_) => Ok(()),
            Body::Posited => Err(Refusal::NoProof(item)),
        },
        _ => Err(Refusal::NoSuchItem(item)),
    }
}

/// What a reader is handed about an answer that cites committed items by
/// face: the answer's own unit (its *wrapper*: face, root, the law's
/// receipt), the admitted proofs selected for the faces it reaches, and what
/// it stands on read through those proofs.
///
/// The wrapper imports by face, so it is one unit whichever proof of a face
/// is selected; what it stands on through hidden bodies is not. The selection
/// is part of the evidence, and [`Support::read`] names, for every unit of
/// the cone, the root whose nodes were read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnswerEvidence {
    /// The wrapper.
    pub face: FaceId,
    pub root: RootId,
    pub item: ItemIdx,
    pub receipt: Checked,
    /// Roots of admitted proofs read in place of the store's units of their
    /// faces, at most one per face; the store's own unit for every other face.
    pub selected: Vec<RootId>,
    /// The posits and items reached, and the root read for each unit.
    pub support: Support,
}

/// Read the evidence for `answer` with the admitted proofs `selected` read in
/// place of the store's units of their faces. Each selected proof is checked
/// again (the store's gates on its own nodes, and the law), and so is the answer.
pub fn answer_evidence(
    store: &mut WenStore,
    proofs: &Proofs,
    answer: &Witness,
    selected: &[RootId],
    fuel: &mut Fuel,
) -> Result<AnswerEvidence, EvidenceError> {
    let mut chosen: Vec<&CandidateZi<Xing>> = Vec::with_capacity(selected.len());
    for root in selected {
        let unit = proofs.get(*root).ok_or(EvidenceError::NotAdmitted(*root))?;
        if chosen.iter().any(|c| c.face_hash() == unit.face_hash()) {
            return Err(EvidenceError::TwoForOneFace(unit.face_hash()));
        }
        let item = (0..unit.items().len())
            .map(|i| ItemIdx(i as u16))
            .find(|i| has_proof(unit, *i).is_ok())
            .ok_or(EvidenceError::Refused(Refusal::NoProof(ItemIdx(0))))?;
        Witness { unit: unit.clone(), item }.recheck(store, fuel).map_err(EvidenceError::Refused)?;
        chosen.push(unit);
    }
    let receipt = answer.recheck(store, fuel).map_err(EvidenceError::Refused)?;
    let support = support(store.view(), answer, &chosen, fuel).map_err(EvidenceError::Analysis)?;
    Ok(AnswerEvidence {
        face: answer.unit.face_hash(),
        root: answer.unit.root(),
        item: answer.item,
        receipt,
        selected: selected.to_vec(),
        support,
    })
}

/// Check `ev` against `answer` and the admitted proofs its selection names:
/// everything is read again, and must be what `ev` carries.
pub fn verify_answer(
    store: &mut WenStore,
    proofs: &Proofs,
    answer: &Witness,
    ev: &AnswerEvidence,
    fuel: &mut Fuel,
) -> Result<(), EvidenceError> {
    if (answer.unit.face_hash(), answer.unit.root(), answer.item) != (ev.face, ev.root, ev.item) {
        return Err(EvidenceError::Mismatch("answer"));
    }
    let again = answer_evidence(store, proofs, answer, &ev.selected, fuel)?;
    if again.receipt != ev.receipt {
        return Err(EvidenceError::Mismatch("receipt"));
    }
    if again.support != ev.support {
        return Err(EvidenceError::Mismatch("support"));
    }
    Ok(())
}

/// A `let` at the top of a proof: a step shared by the parts below it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shared {
    /// The path of its value from the root of the body.
    pub path: Path,
    /// The entries its value cites (directly), ascending.
    pub entries: Vec<usize>,
}

/// One part of a proof of a conjunction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conjunct {
    /// Which conjunct: the 1-based field numbers from the outside in
    /// (`"1"`, `"21"`, `"22"` for `A ∧ (B ∧ C)`); empty for a proof that is
    /// not split.
    pub label: String,
    /// The path of this part from the root of the body.
    pub path: Path,
    /// The entries this part cites itself, ascending.
    pub direct: Vec<usize>,
    /// The shared steps it uses (indices into [`Parts::shared`]), with the
    /// ones those use in turn.
    pub lets: Vec<usize>,
    /// The entries it reaches only through those shared steps, ascending.
    pub through: Vec<usize>,
}

impl Conjunct {
    /// Every entry this part depends on, ascending.
    pub fn all(&self) -> Vec<usize> {
        let mut v = self.direct.clone();
        v.extend(self.through.iter().copied());
        v.sort_unstable();
        v.dedup();
        v
    }
}

/// A proof read part by part.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parts {
    pub shared: Vec<Shared>,
    pub conjuncts: Vec<Conjunct>,
}

/// Read `usage`'s proof part by part: peel the `let`s at the top of the proof
/// proper, then split applications of the constructor of a one-constructor
/// inductive with at least two fields (a conjunction) into their fields,
/// recursively. Every other subterm is one part.
pub fn conjuncts(view: View<'_>, pool: &Pool, usage: &Usage) -> Result<Parts, DongError> {
    let proper = usage.proper.ok_or(DongError::Posited(usage.telescope.at))?;
    let mut path: Path = alloc::vec![1u8; usage.bound];
    let mut cur = proper;
    let mut lets: Vec<(Path, Tm)> = Vec::new();
    while let Shape::Let { val, body, .. } = pool.shape(cur) {
        let mut vp = path.clone();
        vp.push(1);
        lets.push((vp, val));
        path.push(2);
        cur = body;
        if lets.len() > MAX_DEPTH as usize {
            return Err(DongError::TooDeep);
        }
    }
    let cited_under = |p: &Path| -> Vec<usize> {
        usage
            .uses
            .iter()
            .filter(|u| u.sites.iter().any(|s| s.path.starts_with(p)))
            .map(|u| u.entry)
            .collect()
    };
    let shared: Vec<Shared> = lets.iter().map(|(p, _)| Shared { path: p.clone(), entries: cited_under(p) }).collect();

    // Which lets a let's value uses (let `i` is index `j - 1 - i` in value `j`).
    let n = lets.len();
    let mut let_uses: Vec<Vec<usize>> = Vec::with_capacity(n);
    for (j, (_, val)) in lets.iter().enumerate() {
        let mut u = Vec::new();
        for i in 0..j {
            if pool.occurs(*val, (j - 1 - i) as u16)? {
                u.push(i);
            }
        }
        let_uses.push(u);
    }

    let mut leaves: Vec<(String, Path, Tm)> = Vec::new();
    split_parts(view, pool, cur, path, String::new(), &mut leaves, 0)?;
    let mut conjuncts = Vec::with_capacity(leaves.len());
    for (label, p, t) in leaves {
        let direct = cited_under(&p);
        let mut used: Vec<usize> = Vec::new();
        for i in 0..n {
            if pool.occurs(t, (n - 1 - i) as u16)? {
                used.push(i);
            }
        }
        // Close under the lets' own uses.
        let mut k = 0;
        while k < used.len() {
            for i in &let_uses[used[k]] {
                if !used.contains(i) {
                    used.push(*i);
                }
            }
            k += 1;
        }
        used.sort_unstable();
        let mut through: Vec<usize> = Vec::new();
        for i in &used {
            for e in &shared[*i].entries {
                if !direct.contains(e) && !through.contains(e) {
                    through.push(*e);
                }
            }
        }
        through.sort_unstable();
        conjuncts.push(Conjunct { label, path: p, direct, lets: used, through });
    }
    Ok(Parts { shared, conjuncts })
}

fn split_parts(
    view: View<'_>,
    pool: &Pool,
    t: Tm,
    path: Path,
    label: String,
    out: &mut Vec<(String, Path, Tm)>,
    depth: u32,
) -> Result<(), DongError> {
    if depth >= MAX_DEPTH {
        return Err(DongError::TooDeep);
    }
    let (head, args) = pool.spine(t);
    if let Shape::Ctor { at, ctor: 0, .. } = pool.shape(head) {
        if let Some(params) = structure_params(view, at) {
            let k = args.len();
            if k >= params + 2 {
                for (f, a) in args.iter().enumerate().skip(params) {
                    // Argument `a` of a spine of `k`: `k - 1 - a` steps of 0, then 1.
                    let mut p = path.clone();
                    p.extend(core::iter::repeat(0u8).take(k - 1 - f));
                    p.push(1);
                    let mut l = label.clone();
                    let field = f - params + 1;
                    l.push_str(&alloc::format!("{field}"));
                    split_parts(view, pool, *a, p, l, out, depth + 1)?;
                }
                return Ok(());
            }
        }
    }
    out.push((label, path, t));
    Ok(())
}

/// The number of parameters of `at` when it is an inductive with exactly one
/// constructor.
fn structure_params(view: View<'_>, at: crate::ItemAt) -> Option<usize> {
    let zi = view.get(at.face)?;
    let meta = zi.items().get(at.item.0 as usize)?;
    let Body::Shown(b) = meta.body else { return None };
    match zi.nodes().get(b.0 as usize)? {
        Xing::Ind { num_params, ctor_tys, .. } if ctor_tys.len() == 1 => Some(usize::from(*num_params)),
        _ => None,
    }
}
