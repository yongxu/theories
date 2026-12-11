//! Topological linearization of a unit cone into kernel-v2 declarations.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel_v2::{
    ConstId, CtorInputV2, DeclInputV2, InductiveInputV2, Level as KLevel, PrecondHeader, RoleSlot,
    Term, WallTaint,
};
use daoli_wen_li::level::MAX_LEVEL_DEPTH;
use daoli_wen_li::{Level as WLevel, WenLiLaw, Xing};
use daoli_wen_ti::{Body, FaceId, ImportIdx, ItemIdx, Law, Local, Node, Reach, Role, Zi};

use crate::error::RefereeError;
use crate::names::{NameRegistry, SymbolNames};
use crate::source::ZiSource;

/// Hard bounds; exceeding any of them fails closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Units in the transitive cone.
    pub max_units: usize,
    /// Kernel constants (items, constructors and recursors).
    pub max_consts: u32,
    /// Depth of one translated term (also bounds the kernel's and the Lean
    /// exporter's native recursion).
    pub max_term_depth: u32,
    /// Tree size of one translated term (the DAG unfolded).
    pub max_term_size: u64,
    /// Sum of all translated terms.
    pub max_total_size: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_units: 4_096,
            max_consts: 1 << 24,
            max_term_depth: 1_024,
            max_term_size: 1 << 20,
            max_total_size: 1 << 20,
        }
    }
}

/// How an item was emitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemKind {
    /// `Def`; transparent iff the body is `Shown`.
    Def { transparent: bool },
    /// `Theorem` (a hidden `Role::Lv` body).
    Theorem,
    /// `Inductive`; constructors and recursor usable iff `shown`.
    Inductive { shown: bool },
}

/// The kernel constants of one item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemConsts {
    pub face: FaceId,
    pub item: ItemIdx,
    pub id: ConstId,
    pub kind: ItemKind,
    /// Constructor ids, in constructor order (inductives only).
    pub ctors: Vec<ConstId>,
    /// Recursor id (inductives only).
    pub rec: Option<ConstId>,
    /// Lean 4 identifier.
    pub name: String,
    pub univ_params: u32,
    pub reach: Reach,
    pub role: Role,
}

/// An inductive item signature with an obligation beyond kernel arity admission.
#[derive(Clone, Debug)]
pub struct InductiveSignature {
    pub id: ConstId,
    pub sig: Term,
    pub role: Role,
}

/// A cone of units as kernel-v2 declarations, dependencies first.
#[derive(Clone, Debug)]
pub struct Linearization {
    /// Units in topological order (every import before its importer).
    pub units: Vec<FaceId>,
    /// Declarations in the same order, items `0 .. n` of each unit.
    pub decls: Vec<DeclInputV2>,
    /// `(FaceId, ItemIdx) ↦` constants, for every item of every unit.
    pub items: BTreeMap<(FaceId, ItemIdx), ItemConsts>,
    /// Separate signatures and law-role families, checked before goal conversion.
    pub sig_checks: Vec<InductiveSignature>,
    /// Sum of the tree sizes of all emitted terms.
    pub total_size: u64,
    pub limits: Limits,
}

impl Linearization {
    pub fn consts(&self, face: FaceId, item: ItemIdx) -> Option<&ItemConsts> {
        self.items.get(&(face, item))
    }

    pub fn const_id(&self, face: FaceId, item: ItemIdx) -> Option<ConstId> {
        self.consts(face, item).map(|c| c.id)
    }
}

/// [`linearize_with`] under [`Limits::default`].
pub fn linearize<S: ZiSource + ?Sized>(
    src: &S,
    targets: &[FaceId],
    names: Option<&SymbolNames>,
) -> Result<Linearization, RefereeError> {
    linearize_with(src, targets, names, &Limits::default())
}

/// Linearize the transitive import cone of `targets`.
///
/// Every unit is validated first (law, walls, bodies, `Fix`, node order);
/// then items are translated unit by unit, item by item, with sequential
/// constant ids starting at `1`, so every reference points backwards.
pub fn linearize_with<S: ZiSource + ?Sized>(
    src: &S,
    targets: &[FaceId],
    names: Option<&SymbolNames>,
    limits: &Limits,
) -> Result<Linearization, RefereeError> {
    if targets.is_empty() {
        return Err(RefereeError::EmptyTargets);
    }
    let order = topo_units(src, targets, limits)?;
    let mut measures = Vec::with_capacity(order.len());
    for &(face, zi) in &order {
        measures.push(measure(face, zi.nodes())?);
        check_items(face, zi)?;
    }

    let mut reg = NameRegistry::new(names);
    let mut lin = Linearization {
        units: order.iter().map(|(f, _)| *f).collect(),
        decls: Vec::new(),
        items: BTreeMap::new(),
        sig_checks: Vec::new(),
        total_size: 0,
        limits: *limits,
    };
    let mut next: ConstId = 1;
    let mut alloc_id = || -> Result<ConstId, RefereeError> {
        let id = next;
        if id > limits.max_consts {
            return Err(RefereeError::TooManyConsts { limit: limits.max_consts });
        }
        next = next.checked_add(1).ok_or(RefereeError::TooManyConsts { limit: limits.max_consts })?;
        Ok(id)
    };

    for (&(face, zi), m) in order.iter().zip(&measures) {
        for (i, meta) in zi.items().iter().enumerate() {
            let item = ItemIdx(i as u16);
            let (body, shown) = match meta.body {
                Body::Shown(l) => (l, true),
                Body::Hidden(l) => (l, false),
                Body::Posited => return Err(RefereeError::PositedBody { face, item }),
            };
            let name = reg.item_name(face, item)?;
            let univ = u32::from(meta.univ_params);
            let tr = Tr {
                face,
                zi,
                nodes: zi.nodes(),
                import_limit: zi.imports().len(),
                face_only: false,
                m,
                items: &lin.items,
                limits,
            };
            let mut charge = |root: Local| -> Result<(), RefereeError> {
                lin.total_size = lin.total_size.saturating_add(m.size[root.0 as usize]);
                if lin.total_size > limits.max_total_size {
                    return Err(RefereeError::CertTooLarge { size: lin.total_size });
                }
                Ok(())
            };

            let consts = if let Xing::Ind { num_params, arity, ctor_tys, .. } = &zi.nodes()[body.0 as usize] {
                let id = alloc_id()?;
                let ctor_ids = (0..ctor_tys.len()).map(|_| alloc_id()).collect::<Result<Vec<_>, _>>()?;
                let rec = alloc_id()?;
                charge(*arity)?;
                charge(meta.sig)?;
                let ty = tr.term(*arity, item, None)?;
                let sig = tr.term(meta.sig, item, None)?;
                let self_ind = Term::const_with(id, (0..univ).map(KLevel::Param).collect());
                let leaves = reg.ctor_leaves(face, item, ctor_tys.len())?;
                let mut ctors = Vec::with_capacity(ctor_tys.len());
                for ((&ct, &cid), leaf) in ctor_tys.iter().zip(&ctor_ids).zip(&leaves) {
                    charge(ct)?;
                    ctors.push(CtorInputV2 {
                        id: cid,
                        name: format!("{}.{}", name, leaf),
                        ty: tr.term(ct, item, Some(&self_ind))?,
                    });
                }
                if sig != ty || meta.role == Role::Lv {
                    lin.sig_checks.push(InductiveSignature { id, sig, role: meta.role });
                }
                lin.decls.push(DeclInputV2::Inductive(InductiveInputV2 {
                    id,
                    name: name.clone(),
                    level_params: univ,
                    level_constraints: Vec::new(),
                    taint: WallTaint::pure_s1(),
                    precond: PrecondHeader::top(),
                    stratum: None,
                    num_params: u32::from(*num_params),
                    ty,
                    ctors,
                    rec_id: rec,
                    rec_name: format!("{}.rec", name),
                }));
                ItemConsts {
                    face,
                    item,
                    id,
                    kind: ItemKind::Inductive { shown },
                    ctors: ctor_ids,
                    rec: Some(rec),
                    name,
                    univ_params: univ,
                    reach: meta.reach,
                    role: meta.role,
                }
            } else {
                charge(meta.sig)?;
                charge(body)?;
                let ty = tr.term(meta.sig, item, None)?;
                let val = tr.term(body, item, None)?;
                let id = alloc_id()?;
                let kind = match (shown, meta.role) {
                    (true, _) => ItemKind::Def { transparent: true },
                    (false, Role::Lv) => ItemKind::Theorem,
                    (false, _) => ItemKind::Def { transparent: false },
                };
                let (taint, precond) = (WallTaint::pure_s1(), PrecondHeader::top());
                lin.decls.push(match kind {
                    ItemKind::Theorem => DeclInputV2::Theorem {
                        id,
                        name: name.clone(),
                        level_params: univ,
                        level_constraints: Vec::new(),
                        taint,
                        precond,
                        stratum: None,
                        ty,
                        proof: val,
                    },
                    _ => DeclInputV2::Def {
                        id,
                        name: name.clone(),
                        level_params: univ,
                        level_constraints: Vec::new(),
                        taint,
                        precond,
                        stratum: None,
                        ty,
                        val,
                        transparent: shown,
                    },
                });
                ItemConsts {
                    face,
                    item,
                    id,
                    kind,
                    ctors: Vec::new(),
                    rec: None,
                    name,
                    univ_params: univ,
                    reach: meta.reach,
                    role: meta.role,
                }
            };
            lin.items.insert((face, item), consts);
        }
    }
    Ok(lin)
}

// ---------------------------------------------------------------- cone

/// A unit from the source, admitted under `WenLiLaw`.
pub(crate) fn fetch<S: ZiSource + ?Sized>(src: &S, face: FaceId) -> Result<&Zi<Xing>, RefereeError> {
    let zi = src.zi(face).ok_or(RefereeError::MissingFace(face))?;
    if zi.law_id() != <WenLiLaw as Law<Xing>>::LAW_ID {
        return Err(RefereeError::LawMismatch { face, found: zi.law_id() });
    }
    Ok(zi)
}

/// Iterative DFS post-order over imports (face and interior), from each target in turn.
fn topo_units<'s, S: ZiSource + ?Sized>(
    src: &'s S,
    targets: &[FaceId],
    limits: &Limits,
) -> Result<Vec<(FaceId, &'s Zi<Xing>)>, RefereeError> {
    // false = on the DFS path, true = emitted.
    let mut mark: BTreeMap<FaceId, bool> = BTreeMap::new();
    let mut order = Vec::new();
    for &t in targets {
        if mark.contains_key(&t) {
            continue;
        }
        if mark.len() >= limits.max_units {
            return Err(RefereeError::TooManyUnits { limit: limits.max_units });
        }
        let z = fetch(src, t)?;
        mark.insert(t, false);
        let mut stack = vec![(t, z, 0usize)];
        while let Some(top) = stack.last_mut() {
            let (f, z, k) = *top;
            match z.imports().get(k) {
                Some(imp) => {
                    top.2 += 1;
                    match mark.get(&imp.face) {
                        Some(false) => return Err(RefereeError::DependencyCycle(imp.face)),
                        Some(true) => {}
                        None => {
                            if mark.len() >= limits.max_units {
                                return Err(RefereeError::TooManyUnits { limit: limits.max_units });
                            }
                            let d = fetch(src, imp.face)?;
                            mark.insert(imp.face, false);
                            stack.push((imp.face, d, 0));
                        }
                    }
                }
                None => {
                    mark.insert(f, true);
                    order.push((f, z));
                    stack.pop();
                }
            }
        }
    }
    Ok(order)
}

// ---------------------------------------------------------------- validation

/// Tree size and depth of every node of a unit, bottom-up.
pub(crate) struct Measure {
    pub size: Vec<u64>,
    pub depth: Vec<u32>,
}

/// Measure `nodes`, refusing `Fix` and any child that is not strictly earlier.
pub(crate) fn measure(face: FaceId, nodes: &[Xing]) -> Result<Measure, RefereeError> {
    let mut size: Vec<u64> = Vec::with_capacity(nodes.len());
    let mut depth: Vec<u32> = Vec::with_capacity(nodes.len());
    for (i, node) in nodes.iter().enumerate() {
        let local = Local(i as u32);
        if matches!(node, Xing::Fix { .. }) {
            return Err(RefereeError::FixForbidden { face, local });
        }
        let (mut s, mut d, mut bad) = (1u64, 0u32, false);
        node.visit_locals(&mut |c| match (size.get(c.0 as usize), depth.get(c.0 as usize)) {
            (Some(cs), Some(cd)) => {
                s = s.saturating_add(*cs);
                d = d.max(*cd);
            }
            _ => bad = true,
        });
        if bad {
            return Err(RefereeError::NodeOutOfRange { face, local });
        }
        size.push(s);
        depth.push(d.saturating_add(1));
    }
    Ok(Measure { size, depth })
}

/// Every item: a body, a pure 理 wall, signature and body in range.
fn check_items(face: FaceId, zi: &Zi<Xing>) -> Result<(), RefereeError> {
    let n = zi.nodes().len();
    for (i, m) in zi.items().iter().enumerate() {
        let item = ItemIdx(i as u16);
        let body = match m.body {
            Body::Posited => return Err(RefereeError::PositedBody { face, item }),
            Body::Shown(l) | Body::Hidden(l) => l,
        };
        if !m.wall.is_pure_li() {
            return Err(RefereeError::NotPureLi { face, item, wall: m.wall });
        }
        for l in [m.sig, body] {
            if l.0 as usize >= n {
                return Err(RefereeError::NodeOutOfRange { face, local: l });
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------- translation

fn conv_level(l: &WLevel) -> KLevel {
    match l {
        WLevel::Zero => KLevel::Zero,
        WLevel::Succ(a) => KLevel::succ(conv_level(a)),
        WLevel::Max(a, b) => KLevel::max(conv_level(a), conv_level(b)),
        WLevel::IMax(a, b) => KLevel::imax(conv_level(a), conv_level(b)),
        WLevel::Param(p) => KLevel::Param(u32::from(*p)),
    }
}

enum Frame {
    Visit(u32),
    Pi,
    Lam,
    App,
    Let,
}

/// Translator for one unit (or, with `face_only`, for its face band alone).
pub(crate) struct Tr<'a> {
    pub face: FaceId,
    pub zi: &'a Zi<Xing>,
    pub nodes: &'a [Xing],
    pub import_limit: usize,
    pub face_only: bool,
    pub m: &'a Measure,
    pub items: &'a BTreeMap<(FaceId, ItemIdx), ItemConsts>,
    pub limits: &'a Limits,
}

impl<'a> Tr<'a> {
    fn out_of_range(&self, cur: ItemIdx, local: Local) -> RefereeError {
        if self.face_only {
            RefereeError::GoalOutsideFace { face: self.face, item: cur }
        } else {
            RefereeError::NodeOutOfRange { face: self.face, local }
        }
    }

    fn levels(&self, ls: &[WLevel], cur: ItemIdx) -> Result<Vec<KLevel>, RefereeError> {
        ls.iter()
            .map(|l| {
                if l.depth_within(MAX_LEVEL_DEPTH) {
                    Ok(conv_level(l))
                } else {
                    Err(RefereeError::LevelTooDeep { face: self.face, item: cur })
                }
            })
            .collect()
    }

    fn import_target(&self, k: ImportIdx, cur: ItemIdx) -> Result<&'a ItemConsts, RefereeError> {
        let i = k.0 as usize;
        let imp = match self.zi.imports().get(i) {
            Some(imp) if i < self.import_limit => *imp,
            _ if self.face_only => return Err(RefereeError::GoalOutsideFace { face: self.face, item: cur }),
            _ => return Err(RefereeError::ImportOutOfRange { face: self.face, import: k }),
        };
        let ic = self
            .items
            .get(&(imp.face, imp.item))
            .ok_or(RefereeError::UnresolvedImport { face: self.face, import: imp })?;
        if ic.reach != Reach::Out {
            return Err(RefereeError::ImportOfInItem { face: self.face, import: imp });
        }
        Ok(ic)
    }

    fn local_target(&self, target: ItemIdx, cur: ItemIdx) -> Result<&'a ItemConsts, RefereeError> {
        if target.0 >= cur.0 {
            return Err(RefereeError::ForwardItemRef { face: self.face, item: cur, target });
        }
        let ic = self
            .items
            .get(&(self.face, target))
            .ok_or(RefereeError::ItemOutOfRange { face: self.face, item: target })?;
        if self.face_only && ic.reach != Reach::Out {
            return Err(RefereeError::GoalOutsideFace { face: self.face, item: cur });
        }
        Ok(ic)
    }

    fn ind_part(&self, ic: &ItemConsts, cur: ItemIdx, ctor: Option<u16>) -> Result<ConstId, RefereeError> {
        match ic.kind {
            ItemKind::Inductive { shown: true } => match ctor {
                None => ic.rec.ok_or(RefereeError::Internal("inductive without recursor")),
                Some(c) => ic.ctors.get(c as usize).copied().ok_or(RefereeError::CtorOutOfRange {
                    face: self.face,
                    item: cur,
                    ctor_idx: c,
                    count: ic.ctors.len(),
                }),
            },
            ItemKind::Inductive { shown: false } => Err(RefereeError::HiddenInductiveTarget {
                face: self.face,
                item: cur,
                target_face: ic.face,
                target_item: ic.item,
            }),
            _ => Err(RefereeError::NotAnInductiveTarget {
                face: self.face,
                item: cur,
                target_face: ic.face,
                target_item: ic.item,
            }),
        }
    }

    /// The term rooted at `root`, for item `cur`; `self_ind` replaces `SelfInd`
    /// (constructor types only). Size and depth are checked before building.
    pub fn term(&self, root: Local, cur: ItemIdx, self_ind: Option<&Term>) -> Result<Term, RefereeError> {
        let r = root.0 as usize;
        if r >= self.nodes.len() {
            return Err(self.out_of_range(cur, root));
        }
        let (size, depth) = (self.m.size[r], self.m.depth[r]);
        if depth > self.limits.max_term_depth {
            return Err(RefereeError::TermTooDeep { face: self.face, item: cur, depth });
        }
        if size > self.limits.max_term_size {
            return Err(RefereeError::TermTooLarge { face: self.face, item: cur, size });
        }

        let underflow = RefereeError::Internal("term stack underflow");
        let mut stack = vec![Frame::Visit(root.0)];
        let mut vals: Vec<Term> = Vec::new();
        while let Some(frame) = stack.pop() {
            let built = match frame {
                Frame::Visit(l) => {
                    let node = self.nodes.get(l as usize).ok_or_else(|| self.out_of_range(cur, Local(l)))?;
                    match node {
                        Xing::Sort(lv) => {
                            let mut v = self.levels(core::slice::from_ref(lv), cur)?;
                            Term::Sort(v.pop().ok_or(RefereeError::Internal("level"))?)
                        }
                        Xing::Var(i) => Term::Var(u32::from(*i)),
                        Xing::Pi { dom, cod } => {
                            stack.extend([Frame::Pi, Frame::Visit(cod.0), Frame::Visit(dom.0)]);
                            continue;
                        }
                        Xing::Lam { dom, body } => {
                            stack.extend([Frame::Lam, Frame::Visit(body.0), Frame::Visit(dom.0)]);
                            continue;
                        }
                        Xing::App { fun, arg } => {
                            stack.extend([Frame::App, Frame::Visit(arg.0), Frame::Visit(fun.0)]);
                            continue;
                        }
                        Xing::Let { ty, val, body } => {
                            stack.extend([Frame::Let, Frame::Visit(body.0), Frame::Visit(val.0), Frame::Visit(ty.0)]);
                            continue;
                        }
                        Xing::Ext { import, levels } => {
                            let ic = self.import_target(*import, cur)?;
                            Term::Const(ic.id, self.levels(levels, cur)?)
                        }
                        Xing::ItemRef { item, levels } => {
                            let ic = self.local_target(*item, cur)?;
                            Term::Const(ic.id, self.levels(levels, cur)?)
                        }
                        Xing::ExtCtor { import, ctor_idx, levels } => {
                            let ic = self.import_target(*import, cur)?;
                            Term::Const(self.ind_part(ic, cur, Some(*ctor_idx))?, self.levels(levels, cur)?)
                        }
                        Xing::ItemCtor { item, ctor_idx, levels } => {
                            let ic = self.local_target(*item, cur)?;
                            Term::Const(self.ind_part(ic, cur, Some(*ctor_idx))?, self.levels(levels, cur)?)
                        }
                        Xing::ExtRec { import, levels } => {
                            let ic = self.import_target(*import, cur)?;
                            Term::Const(self.ind_part(ic, cur, None)?, self.levels(levels, cur)?)
                        }
                        Xing::ItemRec { item, levels } => {
                            let ic = self.local_target(*item, cur)?;
                            Term::Const(self.ind_part(ic, cur, None)?, self.levels(levels, cur)?)
                        }
                        Xing::SelfInd => self_ind
                            .cloned()
                            .ok_or(RefereeError::SelfIndEscape { face: self.face, item: cur })?,
                        Xing::Ind { .. } => return Err(RefereeError::IndNotAtRoot { face: self.face, item: cur }),
                        Xing::Fix { .. } => {
                            return Err(RefereeError::FixForbidden { face: self.face, local: Local(l) })
                        }
                    }
                }
                Frame::Pi | Frame::Lam | Frame::App => {
                    let b = vals.pop().ok_or(underflow.clone())?;
                    let a = vals.pop().ok_or(underflow.clone())?;
                    match frame {
                        Frame::Pi => Term::pi(RoleSlot::Any, a, b),
                        Frame::Lam => Term::lam(RoleSlot::Any, a, b),
                        _ => Term::app(a, b),
                    }
                }
                Frame::Let => {
                    let body = vals.pop().ok_or(underflow.clone())?;
                    let val = vals.pop().ok_or(underflow.clone())?;
                    let ty = vals.pop().ok_or(underflow.clone())?;
                    Term::let_in(ty, val, body)
                }
            };
            vals.push(built);
        }
        match (vals.pop(), vals.is_empty()) {
            (Some(t), true) => Ok(t),
            _ => Err(underflow),
        }
    }
}
