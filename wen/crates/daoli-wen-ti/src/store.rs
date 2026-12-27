//! The membrane: committed units, the law gate, scoped rehearsal and replay.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::rc::Rc;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use crate::node::{Body, ItemMeta, Node, Reach, Role};
use crate::sha256::Sha256;
use crate::types::{
    Addr, BudgetExhausted, FaceId, Fuel, Import, ImportIdx, ItemIdx, LawId, Local, RootId,
};
use crate::wall::Wall;
use crate::yun::{CandidateZi, Sealed};

const GENESIS_TAG: &[u8] = b"WEN_TI_GENESIS_V1";
const CHAIN_TAG: &[u8] = b"WEN_TI_CHAIN_V1";

/// Whether a unit may still be imported by new commits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EpochState {
    Active,
    Retired { heir: Option<FaceId> },
}

/// Structural description-length ledger of one unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MdlEntry {
    pub face_nodes: u32,
    pub total_nodes: u32,
    /// Number of committed units that import this unit directly.
    pub direct_face_uses: u32,
}

/// A committed unit.
#[derive(Clone, Debug)]
pub struct Zi<N> {
    sealed: Rc<Sealed<N>>,
    epoch: EpochState,
    mdl: MdlEntry,
}

impl<N> Zi<N> {
    fn admitted(cand: &CandidateZi<N>) -> Self {
        let s = &cand.sealed;
        Self {
            sealed: Rc::clone(s),
            epoch: EpochState::Active,
            mdl: MdlEntry {
                face_nodes: s.face_len as u32,
                total_nodes: s.nodes.len() as u32,
                direct_face_uses: 0,
            },
        }
    }
    pub fn face_hash(&self) -> FaceId {
        self.sealed.face_hash
    }
    pub fn root(&self) -> RootId {
        self.sealed.root
    }
    pub fn wall(&self) -> Wall {
        self.sealed.wall
    }
    pub fn stratum(&self) -> u16 {
        self.sealed.stratum
    }
    pub fn law_id(&self) -> LawId {
        self.sealed.law_id
    }
    pub fn format_version(&self) -> u32 {
        self.sealed.format_version
    }
    pub fn imports(&self) -> &[Import] {
        &self.sealed.imports
    }
    pub fn face_import_count(&self) -> usize {
        self.sealed.face_import_count
    }
    pub fn nodes(&self) -> &[N] {
        &self.sealed.nodes
    }
    pub fn face_len(&self) -> usize {
        self.sealed.face_len
    }
    pub fn items(&self) -> &[ItemMeta] {
        &self.sealed.items
    }
    pub fn in_degree(&self) -> &[u32] {
        &self.sealed.in_degree
    }
    pub fn epoch(&self) -> EpochState {
        self.epoch
    }
    pub fn mdl_stats(&self) -> MdlEntry {
        self.mdl
    }
}

/// A read-only view of committed units (and, inside [`Lin`], rehearsed ones).
pub struct StoreView<'a, N> {
    base: &'a BTreeMap<FaceId, Zi<N>>,
    overlay: Option<&'a BTreeMap<FaceId, Zi<N>>>,
}

impl<'a, N> Clone for StoreView<'a, N> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<'a, N> Copy for StoreView<'a, N> {}

impl<'a, N> StoreView<'a, N> {
    pub fn get(&self, face: FaceId) -> Option<&'a Zi<N>> {
        self.overlay
            .and_then(|o| o.get(&face))
            .or_else(|| self.base.get(&face))
    }

    pub fn contains(&self, face: FaceId) -> bool {
        self.get(face).is_some()
    }

    pub fn item_meta(&self, face: FaceId, item: ItemIdx) -> Option<&'a ItemMeta> {
        self.get(face)?.items().get(item.0 as usize)
    }

    /// The face band of a unit, addressed by opaque [`Addr`]s.
    pub fn tan(&self, face: FaceId) -> Option<TanView<'a, N>> {
        self.get(face).map(|zi| TanView { face, zi })
    }
}

/// Read-only access to one unit's face band. Interior nodes are not reachable
/// through it, and its addresses cannot be turned into local handles.
pub struct TanView<'a, N> {
    face: FaceId,
    zi: &'a Zi<N>,
}

impl<'a, N: Node> TanView<'a, N> {
    pub fn face(&self) -> FaceId {
        self.face
    }

    pub fn face_len(&self) -> usize {
        self.zi.face_len()
    }

    /// All face addresses, in canonical order.
    pub fn addrs(&self) -> impl Iterator<Item = Addr> + 'a {
        let face = self.face;
        (0..self.zi.face_len() as u32).map(move |i| Addr::new(face, Local(i)))
    }

    fn own(&self, addr: Addr) -> Option<usize> {
        let i = addr.local().0 as usize;
        (addr.face() == self.face && i < self.zi.face_len()).then_some(i)
    }

    pub fn node(&self, addr: Addr) -> Option<&'a N> {
        let zi = self.zi;
        self.own(addr).map(|i| &zi.nodes()[i])
    }

    pub fn in_degree(&self, addr: Addr) -> Option<u32> {
        self.own(addr).map(|i| self.zi.in_degree()[i])
    }

    /// Visit the addresses of a face node's children.
    pub fn children(&self, addr: Addr, f: &mut impl FnMut(Addr)) {
        if let Some(n) = self.node(addr) {
            let face = self.face;
            n.visit_locals(&mut |l| f(Addr::new(face, l)));
        }
    }

    /// What an import slot of a face node names (face imports only).
    pub fn import(&self, k: ImportIdx) -> Option<Import> {
        let i = k.0 as usize;
        (i < self.zi.face_import_count()).then(|| self.zi.imports()[i])
    }

    fn out_item(&self, item: ItemIdx) -> Option<&'a ItemMeta> {
        let zi = self.zi;
        zi.items()
            .get(item.0 as usize)
            .filter(|m| m.reach == Reach::Out)
    }

    /// Signature of an `Out` item.
    pub fn sig(&self, item: ItemIdx) -> Option<Addr> {
        self.out_item(item).map(|m| Addr::new(self.face, m.sig))
    }

    /// Shown body of an `Out` item; hidden and posited bodies give `None`.
    pub fn shown_body(&self, item: ItemIdx) -> Option<Addr> {
        match self.out_item(item)?.body {
            Body::Shown(l) => Some(Addr::new(self.face, l)),
            _ => None,
        }
    }
}

/// A pluggable checker that runs after the structural gates.
pub trait Law<N: Node> {
    const LAW_ID: LawId;
    type Reject: fmt::Debug;
    fn admit(
        &self,
        view: &StoreView<'_, N>,
        cand: &CandidateZi<N>,
        fuel: &mut Fuel,
    ) -> Result<(), Self::Reject>;
}

/// One entry of the append-only log: 凝 (seal in) or 退 (retire).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Delta<N> {
    Ning(CandidateZi<N>),
    Tui { face: FaceId, heir: Option<FaceId> },
}

/// Proof of one accepted delta.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receipt {
    /// Position of the delta in the log.
    pub seq: u64,
    pub face: FaceId,
    /// Chain digest after this delta.
    pub chain: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CommitError<R> {
    Budget(BudgetExhausted),
    LawMismatch { expected: LawId, found: LawId },
    DuplicateFace(FaceId),
    NoOutItem,
    DepMissing { import: ImportIdx, face: FaceId },
    DepRetired { import: ImportIdx, face: FaceId },
    DepItemMissing { import: ImportIdx },
    /// 境: only `Out` items can be imported.
    ImportOfInItem { import: ImportIdx },
    /// 闻不入理: a 闻 item can never be imported.
    ImportOfWen { import: ImportIdx },
    /// A node in the cone of `item` names `target`, which is not an item of this unit.
    SameUnitDepOutOfRange { item: ItemIdx, target: ItemIdx },
    StratumViolation { item: ItemIdx, dep_stratum: u16, item_stratum: u16 },
    /// The declared wall is narrower than the wall inferred from imports and
    /// from the items of the same unit that it names.
    TaintDropped { item: ItemIdx, inferred: Wall, declared: Wall },
    PositedUnderLi { item: ItemIdx },
    WenNotPosited { item: ItemIdx },
    YunHiddenLv { item: ItemIdx },
    UnknownFace(FaceId),
    AlreadyRetired(FaceId),
    HeirIsSelf(FaceId),
    HeirMissing(FaceId),
    HeirRetired(FaceId),
    Law(R),
}

impl<R> From<BudgetExhausted> for CommitError<R> {
    fn from(b: BudgetExhausted) -> Self {
        CommitError::Budget(b)
    }
}

/// A replayed log failed at `index`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayError<R> {
    pub index: usize,
    pub error: CommitError<R>,
}

/// Every check of a delta, read-only. Returns the faces whose use count rises.
fn admit_delta<N: Node, L: Law<N>>(
    law: &L,
    view: &StoreView<'_, N>,
    delta: &Delta<N>,
    fuel: &mut Fuel,
) -> Result<BTreeSet<FaceId>, CommitError<L::Reject>> {
    match delta {
        Delta::Ning(cand) => admit_ning(law, view, cand, fuel),
        Delta::Tui { face, heir } => {
            fuel.charge(1)?;
            let zi = view.get(*face).ok_or(CommitError::UnknownFace(*face))?;
            if zi.epoch() != EpochState::Active {
                return Err(CommitError::AlreadyRetired(*face));
            }
            if let Some(h) = heir {
                if h == face {
                    return Err(CommitError::HeirIsSelf(*h));
                }
                let hz = view.get(*h).ok_or(CommitError::HeirMissing(*h))?;
                if hz.epoch() != EpochState::Active {
                    return Err(CommitError::HeirRetired(*h));
                }
            }
            Ok(BTreeSet::new())
        }
    }
}

/// Structural admission gates shared by `Store::commit` (on `宁`) and
/// `Store::recheck_twin`: every check except `DuplicateFace` and `law.admit`.
/// Returns the imported face IDs referenced by `cand`.
pub fn check_ning_gates<N: Node, R>(
    expected_law: LawId,
    view: &StoreView<'_, N>,
    cand: &CandidateZi<N>,
    fuel: &mut Fuel,
) -> Result<BTreeSet<FaceId>, CommitError<R>> {
    let nodes = cand.nodes();
    let items = cand.items();
    let imports = cand.imports();
    fuel.charge((nodes.len() + items.len() + imports.len()) as u64)?;

    if cand.law_id() != expected_law {
        return Err(CommitError::LawMismatch {
            expected: expected_law,
            found: cand.law_id(),
        });
    }
    if !items.iter().any(|m| m.reach == Reach::Out) {
        return Err(CommitError::NoOutItem);
    }

    // Imports: present, active, `Out`, not 闻.
    let mut imp_wall = Vec::with_capacity(imports.len());
    let mut imp_stratum = Vec::with_capacity(imports.len());
    let mut deps = BTreeSet::new();
    for (k, imp) in imports.iter().enumerate() {
        let import = ImportIdx(k as u16);
        let dep = view.get(imp.face).ok_or(CommitError::DepMissing {
            import,
            face: imp.face,
        })?;
        if dep.epoch() != EpochState::Active {
            return Err(CommitError::DepRetired {
                import,
                face: imp.face,
            });
        }
        let meta = dep
            .items()
            .get(imp.item.0 as usize)
            .ok_or(CommitError::DepItemMissing { import })?;
        if meta.reach != Reach::Out {
            return Err(CommitError::ImportOfInItem { import });
        }
        if meta.wall.contains(Wall::WEN) {
            return Err(CommitError::ImportOfWen { import });
        }
        imp_wall.push(meta.wall);
        imp_stratum.push(meta.stratum);
        deps.insert(imp.face);
    }

    // Per-node cone of imports and same-unit items, bottom-up (children have
    // smaller locals). A named item of this unit contributes its declared wall
    // and stratum, to which its own row below holds it; an out-of-range name
    // is carried up to the items that reach it.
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
        let mut inferred = cone_wall[m.sig.0 as usize];
        let mut dep_stratum = cone_stratum[m.sig.0 as usize];
        let mut bad = cone_bad[m.sig.0 as usize];
        if let Some(b) = m.body_local() {
            inferred = inferred.join(cone_wall[b.0 as usize]);
            dep_stratum = dep_stratum.max(cone_stratum[b.0 as usize]);
            bad = bad.or(cone_bad[b.0 as usize]);
        }
        if let Some(target) = bad {
            return Err(CommitError::SameUnitDepOutOfRange { item, target });
        }
        if dep_stratum > m.stratum {
            return Err(CommitError::StratumViolation {
                item,
                dep_stratum,
                item_stratum: m.stratum,
            });
        }
        if !inferred.le(m.wall) {
            return Err(CommitError::TaintDropped {
                item,
                inferred,
                declared: m.wall,
            });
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

    Ok(deps)
}

fn admit_ning<N: Node, L: Law<N>>(
    law: &L,
    view: &StoreView<'_, N>,
    cand: &CandidateZi<N>,
    fuel: &mut Fuel,
) -> Result<BTreeSet<FaceId>, CommitError<L::Reject>> {
    if view.contains(cand.face_hash()) {
        return Err(CommitError::DuplicateFace(cand.face_hash()));
    }
    let deps = check_ning_gates(L::LAW_ID, view, cand, fuel)?;
    law.admit(view, cand, fuel).map_err(CommitError::Law)?;
    Ok(deps)
}

fn delta_face<N>(delta: &Delta<N>) -> FaceId {
    match delta {
        Delta::Ning(c) => c.face_hash(),
        Delta::Tui { face, .. } => *face,
    }
}

fn chain_step<N>(prev: &[u8; 32], delta: &Delta<N>) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(CHAIN_TAG);
    h.update(prev);
    match delta {
        Delta::Ning(c) => {
            h.update(&[0]);
            h.update(&c.face_hash().0);
            h.update(&c.root().0);
        }
        Delta::Tui { face, heir } => {
            h.update(&[1]);
            h.update(&face.0);
            match heir {
                Some(f) => {
                    h.update(&[1]);
                    h.update(&f.0);
                }
                None => h.update(&[0]),
            }
        }
    }
    h.finalize()
}

/// The committed units, their log and chain digest, under one law.
#[derive(Clone)]
pub struct Store<N, L> {
    law: L,
    units: BTreeMap<FaceId, Zi<N>>,
    log: Vec<Delta<N>>,
    chain: [u8; 32],
}

impl<N, L> fmt::Debug for Store<N, L> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Store")
            .field("units", &self.units.len())
            .field("log", &self.log.len())
            .field("chain", &self.chain)
            .finish()
    }
}

fn genesis(law_id: LawId) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(GENESIS_TAG);
    h.update(&law_id.0);
    h.finalize()
}

impl<N: Node, L: Law<N>> Store<N, L> {
    pub fn new(law: L) -> Self {
        Self {
            law,
            units: BTreeMap::new(),
            log: Vec::new(),
            chain: genesis(L::LAW_ID),
        }
    }

    pub fn law(&self) -> &L {
        &self.law
    }

    pub fn view(&self) -> StoreView<'_, N> {
        StoreView {
            base: &self.units,
            overlay: None,
        }
    }

    pub fn get(&self, face: FaceId) -> Option<&Zi<N>> {
        self.units.get(&face)
    }

    pub fn len(&self) -> usize {
        self.units.len()
    }

    pub fn is_empty(&self) -> bool {
        self.units.is_empty()
    }

    pub fn log(&self) -> &[Delta<N>] {
        &self.log
    }

    /// Digest of the whole log since genesis.
    pub fn chain(&self) -> [u8; 32] {
        self.chain
    }

    pub fn commit(
        &mut self,
        delta: Delta<N>,
        fuel: &mut Fuel,
    ) -> Result<Receipt, CommitError<L::Reject>> {
        let deps = admit_delta(&self.law, &self.view(), &delta, fuel)?;
        match &delta {
            Delta::Ning(cand) => {
                for d in &deps {
                    if let Some(z) = self.units.get_mut(d) {
                        z.mdl.direct_face_uses = z.mdl.direct_face_uses.saturating_add(1);
                    }
                }
                self.units.insert(cand.face_hash(), Zi::admitted(cand));
            }
            Delta::Tui { face, heir } => {
                if let Some(z) = self.units.get_mut(face) {
                    z.epoch = EpochState::Retired { heir: *heir };
                }
            }
        }
        self.chain = chain_step(&self.chain, &delta);
        let receipt = Receipt {
            seq: self.log.len() as u64,
            face: delta_face(&delta),
            chain: self.chain,
        };
        self.log.push(delta);
        Ok(receipt)
    }

    /// Recheck a candidate whose face is already held by the store: runs every
    /// structural gate of `宁` (via [`check_ning_gates`], skipping only
    /// `DuplicateFace`) on the candidate's own imports and nodes, then checks
    /// the candidate under `self.law`, without mutating the store.
    pub fn recheck_twin(
        &self,
        cand: &CandidateZi<N>,
        fuel: &mut Fuel,
    ) -> Result<(), CommitError<L::Reject>> {
        check_ning_gates(L::LAW_ID, &self.view(), cand, fuel)?;
        self.law
            .admit(&self.view(), cand, fuel)
            .map_err(CommitError::Law)
    }

    /// Open a scoped rehearsal. Its commits land in an overlay; dropping (or
    /// forgetting) the `Lin` leaves this store exactly as it was.
    pub fn lin(&mut self) -> Lin<'_, N, L> {
        let chain = self.chain;
        Lin {
            base: self,
            overlay: BTreeMap::new(),
            log: Vec::new(),
            chain,
        }
    }

    /// Rebuild a store by committing `log` in order under a fresh copy of `law`.
    pub fn replay(
        law: &L,
        log: &[Delta<N>],
        fuel: &mut Fuel,
    ) -> Result<Self, ReplayError<L::Reject>>
    where
        L: Clone,
    {
        let mut store = Self::new(law.clone());
        for (index, delta) in log.iter().enumerate() {
            store
                .commit(delta.clone(), fuel)
                .map_err(|error| ReplayError { index, error })?;
        }
        Ok(store)
    }
}

/// A scoped rehearsal over a [`Store`] (練). Holds the store's exclusive
/// borrow, so nothing else can commit meanwhile; writes go to its own overlay.
pub struct Lin<'a, N, L> {
    base: &'a mut Store<N, L>,
    overlay: BTreeMap<FaceId, Zi<N>>,
    log: Vec<Delta<N>>,
    chain: [u8; 32],
}

impl<'a, N: Node, L: Law<N>> Lin<'a, N, L> {
    pub fn view(&self) -> StoreView<'_, N> {
        StoreView {
            base: &self.base.units,
            overlay: Some(&self.overlay),
        }
    }

    pub fn get(&self, face: FaceId) -> Option<&Zi<N>> {
        self.overlay.get(&face).or_else(|| self.base.units.get(&face))
    }

    /// Chain digest including the rehearsed deltas.
    pub fn chain(&self) -> [u8; 32] {
        self.chain
    }

    /// The rehearsed deltas, in order.
    pub fn log(&self) -> &[Delta<N>] {
        &self.log
    }

    /// End the rehearsal, keeping only its deltas (e.g. to commit them for real).
    pub fn into_log(self) -> Vec<Delta<N>> {
        self.log
    }

    fn slot(&mut self, face: FaceId) -> Option<&mut Zi<N>> {
        if !self.overlay.contains_key(&face) {
            let z = self.base.units.get(&face)?.clone();
            self.overlay.insert(face, z);
        }
        self.overlay.get_mut(&face)
    }

    pub fn commit(
        &mut self,
        delta: Delta<N>,
        fuel: &mut Fuel,
    ) -> Result<Receipt, CommitError<L::Reject>> {
        let view = StoreView {
            base: &self.base.units,
            overlay: Some(&self.overlay),
        };
        let deps = admit_delta(&self.base.law, &view, &delta, fuel)?;
        match &delta {
            Delta::Ning(cand) => {
                for d in &deps {
                    if let Some(z) = self.slot(*d) {
                        z.mdl.direct_face_uses = z.mdl.direct_face_uses.saturating_add(1);
                    }
                }
                self.overlay.insert(cand.face_hash(), Zi::admitted(cand));
            }
            Delta::Tui { face, heir } => {
                if let Some(z) = self.slot(*face) {
                    z.epoch = EpochState::Retired { heir: *heir };
                }
            }
        }
        self.chain = chain_step(&self.chain, &delta);
        let receipt = Receipt {
            seq: (self.base.log.len() + self.log.len()) as u64,
            face: delta_face(&delta),
            chain: self.chain,
        };
        self.log.push(delta);
        Ok(receipt)
    }
}
