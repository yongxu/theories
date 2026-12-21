//! Groups of kernel declarations → native units, committed through `Store<Xing, WenLiLaw>`.
//!
//! A group is split into at most two units: its pure `理` declarations, then its walled ones
//! (which may import the pure unit), so that the second key can take every pure unit whole.
//! When the store refuses a unit for one item, that item is recorded as refused (with the
//! error), the unit is rebuilt without it and committed again; declarations that named it are
//! then recorded as depending on an unadmitted declaration. A per-declaration record therefore
//! exists even though the store admits whole units.

use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

use daoli_kernel_v2::{ConstId, DeclKindV2};
use daoli_wen_li::{Rejection, WenLiLaw, Xing};
use daoli_wen_ti::{
    CommitError, Delta, FaceId, Fuel, ItemIdx, Lin, Receipt, Store, StoreView, Wall, Zi,
};

use crate::translate::{wall_of, Construct, DeclSource, LocalRef, Miss, NativeRef, UnitBuilder};
use crate::util::scrub_faces;

/// Fuel for one unit's admission.
pub const UNIT_FUEL: u64 = 200_000_000_000;

/// Somewhere units can be committed: the store itself or a rehearsal over it.
pub trait Target {
    fn commit_unit(&mut self, delta: Delta<Xing>, fuel: &mut Fuel) -> Result<Receipt, CommitError<Rejection>>;
    fn store_view(&self) -> StoreView<'_, Xing>;
    fn zi(&self, face: FaceId) -> Option<&Zi<Xing>>;
}

impl Target for Store<Xing, WenLiLaw> {
    fn commit_unit(&mut self, delta: Delta<Xing>, fuel: &mut Fuel) -> Result<Receipt, CommitError<Rejection>> {
        self.commit(delta, fuel)
    }
    fn store_view(&self) -> StoreView<'_, Xing> {
        self.view()
    }
    fn zi(&self, face: FaceId) -> Option<&Zi<Xing>> {
        self.get(face)
    }
}

impl<'a> Target for Lin<'a, Xing, WenLiLaw> {
    fn commit_unit(&mut self, delta: Delta<Xing>, fuel: &mut Fuel) -> Result<Receipt, CommitError<Rejection>> {
        self.commit(delta, fuel)
    }
    fn store_view(&self) -> StoreView<'_, Xing> {
        self.view()
    }
    fn zi(&self, face: FaceId) -> Option<&Zi<Xing>> {
        self.get(face)
    }
}

/// Why a declaration has no admitted native item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The translator refused a construct of the declaration itself.
    Construct(Construct),
    /// It names a declaration the translator refused (directly or in turn).
    DependsOnRefused { dep: ConstId },
    /// The store (structural gates or `WenLiLaw`) refused its item.
    Admission(String),
    /// It names a declaration that translated but was not admitted (directly or in turn).
    DependsOnUnadmitted { dep: ConstId },
    /// It names a constant that was never offered to the translator.
    DependsOnUnoffered { dep: ConstId },
}

impl Refusal {
    /// `construct`, `depends-on-refused`, `admission`, `depends-on-unadmitted`, `depends-on-unoffered`.
    pub fn kind(&self) -> &'static str {
        match self {
            Refusal::Construct(_) => "construct",
            Refusal::DependsOnRefused { .. } => "depends-on-refused",
            Refusal::Admission(_) => "admission",
            Refusal::DependsOnUnadmitted { .. } => "depends-on-unadmitted",
            Refusal::DependsOnUnoffered { .. } => "depends-on-unoffered",
        }
    }

    /// Did the translator (rather than the store) refuse it?
    pub fn is_translation(&self) -> bool {
        matches!(self, Refusal::Construct(_) | Refusal::DependsOnRefused { .. } | Refusal::DependsOnUnoffered { .. })
    }
}

/// The fate of one declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    Admitted(NativeRef),
    Refused(Refusal),
}

/// One committed unit.
#[derive(Clone, Debug)]
pub struct UnitRecord {
    pub label: String,
    pub face: FaceId,
    /// Primary kernel constant of every item, in item order.
    pub items: Vec<ConstId>,
    pub pure: bool,
}

/// What the porter knows: the constant table, every declaration's fate, timings.
#[derive(Clone, Debug, Default)]
pub struct PortState {
    pub table: BTreeMap<ConstId, NativeRef>,
    pub status: BTreeMap<ConstId, Status>,
    /// Declarations the translator could translate the first time they were offered.
    pub translated: BTreeSet<ConstId>,
    pub units: Vec<UnitRecord>,
    pub next_tag: u16,
    pub translate_time: Duration,
    pub admit_time: Duration,
    /// `(unit label, items, admission time)` of every commit attempt, in order.
    pub admit_curve: Vec<(String, usize, Duration)>,
    /// Set non-top precondition headers aside instead of refusing them.
    pub set_aside_precond: bool,
}

/// The inductive a constructor or recursor belongs to (or the constant itself).
fn owner<S: DeclSource + ?Sized>(src: &S, id: ConstId) -> ConstId {
    match src.decl(id).map(|d| &d.kind) {
        Some(DeclKindV2::Ctor(c)) => c.ind_id,
        Some(DeclKindV2::Recursor(r)) => r.ind_id,
        _ => id,
    }
}

/// The store's refusal, without face hashes.
pub fn commit_error_str(e: &CommitError<Rejection>) -> String {
    match e {
        CommitError::Law(Rejection { item, error }) => match item {
            Some(i) => format!("wen-li: item {}: {:?}", i.0, error),
            None => format!("wen-li: unit: {:?}", error),
        },
        other => format!("store: {}", scrub_faces(&format!("{:?}", other))),
    }
}

fn item_of(e: &CommitError<Rejection>) -> Option<ItemIdx> {
    match e {
        CommitError::Law(Rejection { item, .. }) => *item,
        CommitError::SameUnitDepOutOfRange { item, .. }
        | CommitError::StratumViolation { item, .. }
        | CommitError::TaintDropped { item, .. }
        | CommitError::PositedUnderLi { item }
        | CommitError::WenNotPosited { item }
        | CommitError::YunHiddenLv { item } => Some(*item),
        _ => None,
    }
}

impl PortState {
    pub fn new() -> Self {
        Self::default()
    }

    fn dep_refusal<S: DeclSource + ?Sized>(&self, src: &S, dep: ConstId) -> Refusal {
        match self.status.get(&owner(src, dep)) {
            Some(Status::Refused(r)) if r.is_translation() => Refusal::DependsOnRefused { dep: owner(src, dep) },
            Some(Status::Refused(_)) => Refusal::DependsOnUnadmitted { dep: owner(src, dep) },
            _ => Refusal::DependsOnUnoffered { dep },
        }
    }

    /// Port the declarations `ids` (primary constants, in dependency order) as unit(s) `label`.
    pub fn port_group<T: Target + ?Sized, S: DeclSource + ?Sized>(
        &mut self,
        target: &mut T,
        src: &S,
        label: &str,
        ids: &[ConstId],
    ) {
        let (pure, walled): (Vec<ConstId>, Vec<ConstId>) =
            ids.iter().partition(|id| src.decl(**id).map_or(true, |d| wall_of(d) == Wall::LI));
        if !pure.is_empty() {
            self.port_unit(target, src, label, &pure, true);
        }
        if !walled.is_empty() {
            self.port_unit(target, src, &format!("{} [walled]", label), &walled, false);
        }
    }

    fn port_unit<T: Target + ?Sized, S: DeclSource + ?Sized>(
        &mut self,
        target: &mut T,
        src: &S,
        label: &str,
        ids: &[ConstId],
        pure: bool,
    ) {
        let mut first = true;
        loop {
            let t0 = Instant::now();
            let mut b = UnitBuilder::new(&self.table, self.next_tag);
            b.set_aside_precond = self.set_aside_precond;
            for &id in ids {
                if self.status.contains_key(&id) {
                    continue;
                }
                // Refusals are recorded at once, so later declarations of this round see them.
                match b.add(src, id) {
                    Ok(_) => {
                        if first {
                            self.translated.insert(id);
                        }
                    }
                    Err(Miss::Construct(c)) => {
                        self.status.insert(id, Status::Refused(Refusal::Construct(c)));
                    }
                    Err(Miss::Dep(dep)) => {
                        let r = self.dep_refusal(src, dep);
                        self.status.insert(id, Status::Refused(r));
                    }
                }
            }
            first = false;
            let items = b.items().to_vec();
            let locals: Vec<(ConstId, LocalRef)> = b.local_refs().iter().map(|(k, v)| (*k, *v)).collect();
            let next_tag = b.next_tag();
            let closed = if items.is_empty() { None } else { Some(b.close()) };
            self.translate_time += t0.elapsed();
            let cand = match closed {
                None => return,
                Some(Ok(c)) => c,
                Some(Err(e)) => {
                    for id in items {
                        self.status.insert(id, Status::Refused(Refusal::Admission(format!("close: {:?}", e))));
                    }
                    return;
                }
            };
            let t1 = Instant::now();
            // The same content offered twice (two `.wen4` files elaborating to the same
            // declarations) has the same face: the store holds it once, and it is admitted.
            let face = cand.face_hash();
            let r = if target.store_view().contains(face) {
                Ok(face)
            } else {
                target.commit_unit(Delta::Ning(cand), &mut Fuel::new(UNIT_FUEL)).map(|r| r.face)
            };
            let dt = t1.elapsed();
            self.admit_time += dt;
            self.admit_curve.push((String::from(label), items.len(), dt));
            match r {
                Ok(face) => {
                    for (cid, lr) in locals {
                        self.table.insert(cid, lr.at(face));
                    }
                    for (i, id) in items.iter().enumerate() {
                        self.status.insert(*id, Status::Admitted(NativeRef::Item { face, item: ItemIdx(i as u16) }));
                    }
                    self.next_tag = next_tag;
                    self.units.push(UnitRecord { label: String::from(label), face, items, pure });
                    return;
                }
                Err(e) => {
                    let msg = commit_error_str(&e);
                    match item_of(&e).and_then(|i| items.get(i.0 as usize)) {
                        Some(bad) => {
                            self.status.insert(*bad, Status::Refused(Refusal::Admission(msg)));
                        }
                        None => {
                            for id in items {
                                self.status.insert(id, Status::Refused(Refusal::Admission(msg.clone())));
                            }
                            return;
                        }
                    }
                }
            }
        }
    }
}
