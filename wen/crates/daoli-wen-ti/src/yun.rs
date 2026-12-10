//! The open workspace (运) and its two-band canonical sealing.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::rc::Rc;
use alloc::vec;
use alloc::vec::Vec;

use crate::node::{Body, ItemMeta, Node, Reach, Role};
use crate::sha256::Sha256;
use crate::types::{FaceId, Import, ImportIdx, ItemIdx, LawId, Local, RootId, TiError};
use crate::wall::Wall;

const FACE_TAG: &[u8] = b"WEN_TI_FACE_V1";
const ROOT_TAG: &[u8] = b"WEN_TI_ROOT_V1";

/// An open, mutable workspace. Nothing in it is canonical until [`Yun::close`].
#[derive(Clone, Debug)]
pub struct Yun<N: Node> {
    imports: Vec<Import>,
    nodes: Vec<N>,
    items: Vec<ItemMeta>,
    overflow: bool,
}

impl<N: Node> Default for Yun<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<N: Node> Yun<N> {
    pub fn new() -> Self {
        Self {
            imports: Vec::new(),
            nodes: Vec::new(),
            items: Vec::new(),
            overflow: false,
        }
    }

    pub fn add_import(&mut self, face: FaceId, item: ItemIdx) -> ImportIdx {
        let idx = self.imports.len();
        if idx > u16::MAX as usize {
            self.overflow = true;
        }
        self.imports.push(Import { face, item });
        ImportIdx(idx as u16)
    }

    pub fn push_node(&mut self, node: N) -> Local {
        let idx = self.nodes.len();
        if idx > u32::MAX as usize {
            self.overflow = true;
        }
        self.nodes.push(node);
        Local(idx as u32)
    }

    pub fn add_item(&mut self, meta: ItemMeta) -> ItemIdx {
        let idx = self.items.len();
        if idx > u16::MAX as usize {
            self.overflow = true;
        }
        self.items.push(meta);
        ItemIdx(idx as u16)
    }

    /// Validate, canonicalise into two bands and seal.
    ///
    /// Item order is kept (it is the unit's interface). Node and import
    /// insertion order, duplicate nodes, unreachable nodes and unused imports
    /// do not affect the result.
    pub fn close(self, format_version: u32, law_id: LawId) -> Result<CandidateZi<N>, TiError> {
        if self.overflow {
            return Err(TiError::CapacityExceeded);
        }
        let n = self.nodes.len();

        // 1. Bounds of items, node children and node imports.
        for (i, it) in self.items.iter().enumerate() {
            let item = ItemIdx(i as u16);
            if it.sig.0 as usize >= n {
                return Err(TiError::ItemSigOutOfRange { item, local: it.sig });
            }
            if let Some(l) = it.body_local() {
                if l.0 as usize >= n {
                    return Err(TiError::ItemBodyOutOfRange { item, local: l });
                }
            }
        }
        let mut kids: Vec<Vec<u32>> = Vec::with_capacity(n);
        for (i, node) in self.nodes.iter().enumerate() {
            let me = Local(i as u32);
            let mut ks = Vec::new();
            let mut bad_local = None;
            node.visit_locals(&mut |l| {
                if l.0 as usize >= n {
                    bad_local.get_or_insert(l);
                }
                ks.push(l.0);
            });
            if let Some(local) = bad_local {
                return Err(TiError::NodeLocalOutOfRange { node: me, local });
            }
            let mut bad_import = None;
            node.visit_imports(&mut |k| {
                if k.0 as usize >= self.imports.len() {
                    bad_import.get_or_insert(k);
                }
            });
            if let Some(import) = bad_import {
                return Err(TiError::NodeImportOutOfRange { node: me, import });
            }
            kids.push(ks);
        }

        // 2. Acyclicity over every node (unreachable cycles fail too).
        check_acyclic(&kids)?;

        // Roots of the two bands.
        let mut face_roots = Vec::new();
        let mut inner_roots = Vec::new();
        for it in &self.items {
            match it.reach {
                Reach::Out => {
                    face_roots.push(it.sig.0);
                    match it.body {
                        Body::Shown(l) => face_roots.push(l.0),
                        Body::Hidden(l) => inner_roots.push(l.0),
                        Body::Posited => {}
                    }
                }
                Reach::In => {
                    inner_roots.push(it.sig.0);
                    if let Some(l) = it.body_local() {
                        inner_roots.push(l.0);
                    }
                }
            }
        }
        let in_face = closure(&kids, &face_roots, None);
        // A hidden body must not be part of what the face shows.
        for (i, it) in self.items.iter().enumerate() {
            if let Body::Hidden(l) = it.body {
                if in_face[l.0 as usize] {
                    return Err(TiError::FaceClosureViolation {
                        item: ItemIdx(i as u16),
                        local: l,
                    });
                }
            }
        }
        let in_inner = closure(&kids, &inner_roots, Some(&in_face));

        // Imports: face imports first, then interior-only imports, each sorted.
        let mut face_imps = BTreeSet::new();
        let mut inner_imps = BTreeSet::new();
        for (i, node) in self.nodes.iter().enumerate() {
            if in_face[i] {
                node.visit_imports(&mut |k| {
                    face_imps.insert(self.imports[k.0 as usize]);
                });
            } else if in_inner[i] {
                node.visit_imports(&mut |k| {
                    inner_imps.insert(self.imports[k.0 as usize]);
                });
            }
        }
        let face_import_count = face_imps.len();
        let mut canon_imports: Vec<Import> = face_imps.iter().copied().collect();
        canon_imports.extend(inner_imps.iter().filter(|i| !face_imps.contains(*i)).copied());
        if canon_imports.len() > u16::MAX as usize + 1 {
            return Err(TiError::CapacityExceeded);
        }
        let by_value: BTreeMap<Import, u16> = canon_imports
            .iter()
            .enumerate()
            .map(|(k, imp)| (*imp, k as u16))
            .collect();
        let import_map: Vec<u16> = self
            .imports
            .iter()
            .map(|imp| by_value.get(imp).copied().unwrap_or(u16::MAX))
            .collect();

        // 3. Two-band post-order numbering with hash-consing.
        let mut numbering = Numbering {
            canon: vec![None; n],
            table: BTreeMap::new(),
            out: Vec::new(),
        };
        numbering.run(&self.nodes, &kids, &import_map, &face_roots)?;
        let face_len = numbering.out.len();
        numbering.run(&self.nodes, &kids, &import_map, &inner_roots)?;
        let Numbering { canon, out: nodes, .. } = numbering;

        // Physical face closure: no face node points into the interior band.
        for (i, node) in nodes.iter().take(face_len).enumerate() {
            let mut leak = false;
            node.visit_locals(&mut |l| leak |= l.0 as usize >= face_len);
            node.visit_imports(&mut |k| leak |= k.0 as usize >= face_import_count);
            if leak {
                return Err(TiError::BandLeak {
                    node: Local(i as u32),
                });
            }
        }

        let to_canon = |l: Local| Local(canon[l.0 as usize].unwrap_or(u32::MAX));
        let items: Vec<ItemMeta> = self
            .items
            .iter()
            .map(|it| ItemMeta {
                sig: to_canon(it.sig),
                body: match it.body {
                    Body::Shown(l) => Body::Shown(to_canon(l)),
                    Body::Hidden(l) => Body::Hidden(to_canon(l)),
                    Body::Posited => Body::Posited,
                },
                ..*it
            })
            .collect();

        // 4. In-degree: references from nodes and from items.
        let mut in_degree = vec![0u32; nodes.len()];
        for node in &nodes {
            node.visit_locals(&mut |l| bump(&mut in_degree, l));
        }
        for it in &items {
            bump(&mut in_degree, it.sig);
            if let Some(l) = it.body_local() {
                bump(&mut in_degree, l);
            }
        }

        // 5. Face hash, then root hash.
        let mut buf = Vec::new();
        let mut h = Sha256::new();
        h.update(FACE_TAG);
        h.update(&format_version.to_le_bytes());
        h.update(&law_id.0);
        let outs: Vec<(usize, &ItemMeta)> = items
            .iter()
            .enumerate()
            .filter(|(_, it)| it.reach == Reach::Out)
            .collect();
        h.update(&(outs.len() as u32).to_le_bytes());
        for (i, it) in &outs {
            buf.clear();
            buf.extend_from_slice(&(*i as u16).to_le_bytes());
            encode_meta(&mut buf, it, false);
            h.update(&buf);
        }
        hash_imports(&mut h, &canon_imports[..face_import_count]);
        hash_nodes(&mut h, &nodes[..face_len], &mut buf);
        let face_hash = FaceId(h.finalize());

        let mut h = Sha256::new();
        h.update(ROOT_TAG);
        h.update(&face_hash.0);
        let inner_items: Vec<(usize, &ItemMeta)> = items
            .iter()
            .enumerate()
            .filter(|(_, it)| it.reach == Reach::In || matches!(it.body, Body::Hidden(_)))
            .collect();
        h.update(&(inner_items.len() as u32).to_le_bytes());
        for (i, it) in &inner_items {
            buf.clear();
            buf.extend_from_slice(&(*i as u16).to_le_bytes());
            match (it.reach, it.body) {
                (Reach::Out, Body::Hidden(l)) => {
                    buf.push(1);
                    buf.extend_from_slice(&l.0.to_le_bytes());
                }
                _ => {
                    buf.push(0);
                    encode_meta(&mut buf, it, true);
                }
            }
            h.update(&buf);
        }
        hash_imports(&mut h, &canon_imports[face_import_count..]);
        hash_nodes(&mut h, &nodes[face_len..], &mut buf);
        let root = RootId(h.finalize());

        let wall = items.iter().fold(Wall::LI, |w, it| w.join(it.wall));
        let stratum = items.iter().map(|it| it.stratum).max().unwrap_or(0);

        // 6.
        Ok(CandidateZi {
            sealed: Rc::new(Sealed {
                format_version,
                law_id,
                face_hash,
                root,
                imports: canon_imports.into_boxed_slice(),
                face_import_count,
                nodes: nodes.into_boxed_slice(),
                face_len,
                items: items.into_boxed_slice(),
                in_degree: in_degree.into_boxed_slice(),
                wall,
                stratum,
            }),
        })
    }
}

fn bump(deg: &mut [u32], l: Local) {
    if let Some(d) = deg.get_mut(l.0 as usize) {
        *d = d.saturating_add(1);
    }
}

fn check_acyclic(kids: &[Vec<u32>]) -> Result<(), TiError> {
    // 0 = unseen, 1 = on the path, 2 = done.
    let mut color = vec![0u8; kids.len()];
    for start in 0..kids.len() {
        if color[start] != 0 {
            continue;
        }
        let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
        color[start] = 1;
        while let Some(top) = stack.last_mut() {
            let (v, next) = *top;
            if let Some(&c) = kids[v].get(next) {
                top.1 += 1;
                let c = c as usize;
                match color[c] {
                    0 => {
                        color[c] = 1;
                        stack.push((c, 0));
                    }
                    1 => {
                        return Err(TiError::Cycle {
                            node: Local(c as u32),
                        })
                    }
                    _ => {}
                }
            } else {
                color[v] = 2;
                stack.pop();
            }
        }
    }
    Ok(())
}

/// Nodes reachable from `roots`, skipping those already in `skip`.
fn closure(kids: &[Vec<u32>], roots: &[u32], skip: Option<&[bool]>) -> Vec<bool> {
    let mut seen = vec![false; kids.len()];
    let skipped = |i: usize| skip.map_or(false, |s| s[i]);
    let mut stack: Vec<usize> = Vec::new();
    for &r in roots {
        let r = r as usize;
        if !seen[r] && !skipped(r) {
            seen[r] = true;
            stack.push(r);
        }
        while let Some(v) = stack.pop() {
            for &c in &kids[v] {
                let c = c as usize;
                if !seen[c] && !skipped(c) {
                    seen[c] = true;
                    stack.push(c);
                }
            }
        }
    }
    seen
}

struct Numbering<N> {
    canon: Vec<Option<u32>>,
    table: BTreeMap<Vec<u8>, u32>,
    out: Vec<N>,
}

impl<N: Node> Numbering<N> {
    /// Deterministic DFS post-order from `roots`, children in content order;
    /// structurally equal nodes receive one number.
    fn run(
        &mut self,
        nodes: &[N],
        kids: &[Vec<u32>],
        import_map: &[u16],
        roots: &[u32],
    ) -> Result<(), TiError> {
        for &root in roots {
            if self.canon[root as usize].is_some() {
                continue;
            }
            let mut stack: Vec<(usize, usize)> = vec![(root as usize, 0)];
            while let Some(top) = stack.last_mut() {
                let (v, next) = *top;
                if let Some(&c) = kids[v].get(next) {
                    top.1 += 1;
                    if self.canon[c as usize].is_none() {
                        stack.push((c as usize, 0));
                    }
                    continue;
                }
                stack.pop();
                if self.canon[v].is_some() {
                    continue;
                }
                let mut node = nodes[v].clone();
                let canon = &self.canon;
                node.remap_locals(&mut |l| Local(canon[l.0 as usize].unwrap_or(u32::MAX)));
                node.remap_imports(&mut |k| ImportIdx(import_map[k.0 as usize]));
                let mut key = Vec::new();
                node.encode_canonical(&mut key);
                let id = match self.table.get(&key) {
                    Some(&id) => {
                        if self.out[id as usize] != node {
                            return Err(TiError::NonInjectiveEncoding {
                                node: Local(v as u32),
                            });
                        }
                        id
                    }
                    None => {
                        let id = self.out.len() as u32;
                        self.out.push(node);
                        self.table.insert(key, id);
                        id
                    }
                };
                self.canon[v] = Some(id);
            }
        }
        Ok(())
    }
}

fn encode_meta(out: &mut Vec<u8>, it: &ItemMeta, with_hidden_local: bool) {
    out.extend_from_slice(&it.sig.0.to_le_bytes());
    match it.body {
        Body::Shown(l) => {
            out.push(0);
            out.extend_from_slice(&l.0.to_le_bytes());
        }
        Body::Hidden(l) => {
            out.push(1);
            if with_hidden_local {
                out.extend_from_slice(&l.0.to_le_bytes());
            }
        }
        Body::Posited => out.push(2),
    }
    out.push(match it.role {
        Role::Ti => 0,
        Role::Yong => 1,
        Role::Lv => 2,
    });
    out.push(match it.reach {
        Reach::Out => 0,
        Reach::In => 1,
    });
    out.push(it.wall.bits());
    out.extend_from_slice(&it.stratum.to_le_bytes());
    out.push(it.univ_params);
}

fn hash_imports(h: &mut Sha256, imports: &[Import]) {
    h.update(&(imports.len() as u32).to_le_bytes());
    for imp in imports {
        h.update(&imp.face.0);
        h.update(&imp.item.0.to_le_bytes());
    }
}

fn hash_nodes<N: Node>(h: &mut Sha256, nodes: &[N], buf: &mut Vec<u8>) {
    h.update(&(nodes.len() as u32).to_le_bytes());
    for node in nodes {
        buf.clear();
        node.encode_canonical(buf);
        h.update(&(buf.len() as u32).to_le_bytes());
        h.update(buf);
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Sealed<N> {
    pub(crate) format_version: u32,
    pub(crate) law_id: LawId,
    pub(crate) face_hash: FaceId,
    pub(crate) root: RootId,
    pub(crate) imports: Box<[Import]>,
    pub(crate) face_import_count: usize,
    pub(crate) nodes: Box<[N]>,
    pub(crate) face_len: usize,
    pub(crate) items: Box<[ItemMeta]>,
    pub(crate) in_degree: Box<[u32]>,
    pub(crate) wall: Wall,
    pub(crate) stratum: u16,
}

/// A sealed but not yet admitted unit. Only [`Yun::close`] makes one.
///
/// Nodes are topologically ordered (every child has a smaller [`Local`]);
/// `nodes()[..face_len()]` is the face band and `imports()[..face_import_count()]`
/// the face imports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CandidateZi<N> {
    pub(crate) sealed: Rc<Sealed<N>>,
}

impl<N> CandidateZi<N> {
    pub fn face_hash(&self) -> FaceId {
        self.sealed.face_hash
    }
    pub fn root(&self) -> RootId {
        self.sealed.root
    }
    pub fn format_version(&self) -> u32 {
        self.sealed.format_version
    }
    pub fn law_id(&self) -> LawId {
        self.sealed.law_id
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
    /// Join of all items' walls.
    pub fn wall(&self) -> Wall {
        self.sealed.wall
    }
    /// Highest item stratum.
    pub fn stratum(&self) -> u16 {
        self.sealed.stratum
    }
}
