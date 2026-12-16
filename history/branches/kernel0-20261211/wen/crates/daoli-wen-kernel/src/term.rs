//! The seven terms of law v1 (SPEC-0 rule 1.1, §8.3.3), held as a node table.
//!
//! A term is a [`TermId`] into a [`Terms`] arena. Every child id is smaller than
//! its parent's, so the arena is acyclic by construction and can be walked
//! without recursion. A decoded item's arena is exactly its canonical node table
//! (public segment, then hidden segment); an arena built through the API may hold
//! duplicates or unused nodes, which the encoder's canonical walk removes.
//!
//! There is no self node, no family node and no `Fix` (rule 1.2): a reference is
//! always (face, selector, levels).

use crate::law::Digest;
use crate::level::Level;

/// An index into a [`Terms`] arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermId(pub u32);

/// What a reference selects in the referenced item (§8.3.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Selector {
    /// The item itself.
    Item,
    /// The k-th constructor of a family (from 0).
    Ctor(u32),
    /// The recursor of a family.
    Rec,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Sort(Level),
    /// de Bruijn index; 0 is the innermost binder.
    Var(u32),
    Ref {
        face: Digest,
        selector: Selector,
        levels: Vec<Level>,
    },
    /// Domain, codomain (one more binder).
    Pi(TermId, TermId),
    /// Domain, body (one more binder).
    Lam(TermId, TermId),
    /// Function, argument.
    App(TermId, TermId),
    /// Type, value, body (one more binder, with a value).
    Let(TermId, TermId, TermId),
}

pub(crate) const NODE_SORT: u8 = 0x00;
pub(crate) const NODE_VAR: u8 = 0x01;
pub(crate) const NODE_REF: u8 = 0x02;
pub(crate) const NODE_PI: u8 = 0x03;
pub(crate) const NODE_LAM: u8 = 0x04;
pub(crate) const NODE_APP: u8 = 0x05;
pub(crate) const NODE_LET: u8 = 0x06;

pub(crate) const SEL_ITEM: u8 = 0x00;
pub(crate) const SEL_CTOR: u8 = 0x01;
pub(crate) const SEL_REC: u8 = 0x02;

impl Node {
    /// Children in the order of §8.3.3, with the binders each one adds.
    pub fn children(&self) -> ChildIter {
        let (ids, extra): ([TermId; 3], [u32; 3]) = match *self {
            Node::Sort(_) | Node::Var(_) | Node::Ref { .. } => return ChildIter::empty(),
            Node::Pi(a, b) | Node::Lam(a, b) => ([a, b, a], [0, 1, 0]),
            Node::App(a, b) => ([a, b, a], [0, 0, 0]),
            Node::Let(a, b, c) => ([a, b, c], [0, 0, 1]),
        };
        let len = if matches!(self, Node::Let(..)) { 3 } else { 2 };
        ChildIter {
            ids,
            extra,
            len,
            at: 0,
        }
    }
}

/// Iterator over `(child, binders added)` of a node.
pub struct ChildIter {
    ids: [TermId; 3],
    extra: [u32; 3],
    len: usize,
    at: usize,
}

impl ChildIter {
    fn empty() -> ChildIter {
        ChildIter {
            ids: [TermId(0); 3],
            extra: [0; 3],
            len: 0,
            at: 0,
        }
    }
}

impl Iterator for ChildIter {
    type Item = (TermId, u32);
    fn next(&mut self) -> Option<(TermId, u32)> {
        if self.at == self.len {
            return None;
        }
        let r = (self.ids[self.at], self.extra[self.at]);
        self.at += 1;
        Some(r)
    }
}

/// An acyclic node arena: every child id is smaller than its parent's id.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Terms {
    nodes: Vec<Node>,
}

impl Terms {
    pub fn new() -> Terms {
        Terms { nodes: Vec::new() }
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// The node `id`. Panics if `id` is not in the arena ([`Terms::contains`]);
    /// the environment's questions check the handles they are given first.
    pub fn get(&self, id: TermId) -> &Node {
        &self.nodes[id.0 as usize]
    }

    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }

    /// Append a node. Panics if a child id is not already in the arena (that
    /// would break the acyclicity every walk relies on) or the arena is full.
    pub fn push(&mut self, node: Node) -> TermId {
        let id = u32::try_from(self.nodes.len()).expect("term arena exceeds u32 ids");
        for (c, _) in node.children() {
            assert!(c.0 < id, "child {} is not before node {}", c.0, id);
        }
        self.nodes.push(node);
        TermId(id)
    }

    /// Append without the child check: only for the decoder, which has checked.
    pub(crate) fn push_checked(&mut self, node: Node) {
        self.nodes.push(node);
    }

    /// Append, with `unsupported.limit` instead of a panic when the arena has
    /// no id left (the checker's own derived arenas). Children must be in the
    /// arena already.
    pub(crate) fn try_push(&mut self, node: Node) -> Result<TermId, crate::reason::Reason> {
        let id = u32::try_from(self.nodes.len()).map_err(|_| crate::reason::Reason::Limit)?;
        for (c, _) in node.children() {
            assert!(c.0 < id, "child {} is not before node {}", c.0, id);
        }
        self.nodes.push(node);
        Ok(TermId(id))
    }

    /// Whether `id` names a node of this arena.
    pub fn contains(&self, id: TermId) -> bool {
        (id.0 as usize) < self.nodes.len()
    }

    pub fn sort(&mut self, l: Level) -> TermId {
        self.push(Node::Sort(l))
    }
    pub fn var(&mut self, i: u32) -> TermId {
        self.push(Node::Var(i))
    }
    pub fn reference(&mut self, face: Digest, selector: Selector, levels: Vec<Level>) -> TermId {
        self.push(Node::Ref {
            face,
            selector,
            levels,
        })
    }
    pub fn pi(&mut self, dom: TermId, cod: TermId) -> TermId {
        self.push(Node::Pi(dom, cod))
    }
    pub fn lam(&mut self, dom: TermId, body: TermId) -> TermId {
        self.push(Node::Lam(dom, body))
    }
    pub fn app(&mut self, f: TermId, a: TermId) -> TermId {
        self.push(Node::App(f, a))
    }
    pub fn let_(&mut self, ty: TermId, val: TermId, body: TermId) -> TermId {
        self.push(Node::Let(ty, val, body))
    }
}

/// Whether term `x` of `a` and term `y` of `b` are the same syntax, node for
/// node (levels as written, faces by bytes). Iterative.
pub fn same_term(a: &Terms, x: TermId, b: &Terms, y: TermId) -> bool {
    let mut seen = std::collections::HashSet::new();
    let mut stack = vec![(x, y)];
    while let Some((x, y)) = stack.pop() {
        if !seen.insert((x, y)) {
            continue;
        }
        let (nx, ny) = (a.get(x), b.get(y));
        let shallow = match (nx, ny) {
            (Node::Sort(l), Node::Sort(m)) => l == m,
            (Node::Var(i), Node::Var(j)) => i == j,
            (Node::Ref { .. }, Node::Ref { .. }) => nx == ny,
            (Node::Pi(..), Node::Pi(..))
            | (Node::Lam(..), Node::Lam(..))
            | (Node::App(..), Node::App(..))
            | (Node::Let(..), Node::Let(..)) => true,
            _ => false,
        };
        if !shallow {
            return false;
        }
        stack.extend(nx.children().map(|c| c.0).zip(ny.children().map(|c| c.0)));
    }
    true
}

/// A readable rendering of a term (for test messages): de Bruijn indices,
/// faces abbreviated to their first four bytes.
pub fn show_term(t: &Terms, id: TermId) -> String {
    fn lv(l: &Level) -> String {
        match l {
            Level::Zero => "0".into(),
            Level::Succ(a) => format!("(succ {})", lv(a)),
            Level::Max(a, b) => format!("(max {} {})", lv(a), lv(b)),
            Level::IMax(a, b) => format!("(imax {} {})", lv(a), lv(b)),
            Level::Param(i) => format!("u{i}"),
        }
    }
    fn go(t: &Terms, id: TermId, out: &mut String, budget: &mut u32) {
        if *budget == 0 {
            out.push('…');
            return;
        }
        *budget -= 1;
        match t.get(id) {
            Node::Sort(l) => out.push_str(&format!("Sort {}", lv(l))),
            Node::Var(i) => out.push_str(&format!("#{i}")),
            Node::Ref { face, selector, levels } => {
                out.push_str(&face.hex()[..8]);
                match selector {
                    Selector::Item => {}
                    Selector::Ctor(k) => out.push_str(&format!(".c{k}")),
                    Selector::Rec => out.push_str(".rec"),
                }
                if !levels.is_empty() {
                    let ls: Vec<String> = levels.iter().map(lv).collect();
                    out.push_str(&format!(".{{{}}}", ls.join(",")));
                }
            }
            Node::Pi(a, b) | Node::Lam(a, b) => {
                out.push_str(if matches!(t.get(id), Node::Pi(..)) { "(Π " } else { "(λ " });
                go(t, *a, out, budget);
                out.push_str(". ");
                go(t, *b, out, budget);
                out.push(')');
            }
            Node::App(f, a) => {
                out.push('(');
                go(t, *f, out, budget);
                out.push(' ');
                go(t, *a, out, budget);
                out.push(')');
            }
            Node::Let(a, v, b) => {
                out.push_str("(let ");
                go(t, *a, out, budget);
                out.push_str(" := ");
                go(t, *v, out, budget);
                out.push_str(" in ");
                go(t, *b, out, budget);
                out.push(')');
            }
        }
    }
    let mut out = String::new();
    let mut budget = 2000;
    go(t, id, &mut out, &mut budget);
    out
}
