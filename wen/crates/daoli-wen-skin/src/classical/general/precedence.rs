//! General precedence & associativity DAG (`定读`) with Rule A1 strict
//! ambiguity refusal and unconstrained grouping enumeration (`问读`).
//!
//! No operator receives a silent default precedence or associativity:
//! - Declaring `a 先于 b` adds a strict edge `a > b` (meaning `a` binds tighter
//!   than `b`) and maintains the transitive closure.
//! - Any cycle (direct or transitive) is refused with `E-GEN-PREC-CYCLE`.
//! - Any redundant or conflicting redeclaration is refused with `E-GEN-PREC-CONFLICT`.
//! - Resolving an unparenthesized operator chain enumerates every binary tree
//!   permitted by the partial order and associativity table:
//!   - 0 legal trees -> refused (`E-GEN-AMBIGUOUS`, naming the unordered pair or
//!     missing associativity).
//!   - 1 legal tree -> accepted uniquely.
//!   - >= 2 legal trees -> refused (`E-GEN-AMBIGUOUS`, exhibiting two distinct trees).

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

/// Associativity declared for an infix operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Assoc {
    Left,
    Right,
    NonAssoc,
}

impl Assoc {
    pub fn label_zh(self) -> &'static str {
        match self {
            Assoc::Left => "左结合",
            Assoc::Right => "右结合",
            Assoc::NonAssoc => "不结合",
        }
    }
}

/// Snapshot entry of a precedence edge (`tighter` binds tighter than `looser`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PrecEdge {
    pub tighter: String,
    pub looser: String,
}

/// Snapshot of the active precedence and associativity rules at a point in time.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct PrecedenceSnapshot {
    pub edges: Vec<PrecEdge>,
    pub assoc: Vec<(String, Assoc)>,
}

/// Binary grouping tree over an operator chain of `n + 1` operands (`0..=n`)
/// and `n` operator occurrences (`0..n`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GroupTree {
    Leaf(usize),
    Node {
        op_idx: usize,
        op: String,
        left: Box<GroupTree>,
        right: Box<GroupTree>,
    },
}

impl GroupTree {
    /// Render this grouping with explicit parentheses over operand labels.
    pub fn display_with(&self, operands: &[String]) -> String {
        match self {
            GroupTree::Leaf(i) => operands.get(*i).cloned().unwrap_or_else(|| format!("#{i}")),
            GroupTree::Node { op, left, right, .. } => {
                format!("({} {} {})", left.display_with(operands), op, right.display_with(operands))
            }
        }
    }

    fn root_op(&self) -> Option<&str> {
        match self {
            GroupTree::Leaf(_) => None,
            GroupTree::Node { op, .. } => Some(op.as_str()),
        }
    }
}

/// Error produced by precedence declarations or chain resolution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrecError {
    pub code: &'static str,
    pub msg: String,
}

impl PrecError {
    fn new(code: &'static str, msg: impl Into<String>) -> Self {
        Self { code, msg: msg.into() }
    }
}

/// Strict partial order + associativity table for arbitrary operator symbols.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PrecTable {
    /// Direct edges `a -> {b}` where `a` binds tighter than `b`.
    direct: BTreeMap<String, BTreeSet<String>>,
    /// Transitive closure `a -> {b}` where `a` binds strictly tighter than `b`.
    closure: BTreeMap<String, BTreeSet<String>>,
    /// Declared associativity per operator.
    assoc: BTreeMap<String, Assoc>,
}

/// Cap on the number of operator occurrences in unconstrained `问读` enumeration
/// so Catalan explosion cannot exhaust memory.
pub const MAX_ASK_CHAIN_OPS: usize = 6;

/// Cap on trees collected when checking uniqueness under `PrecTable`.
const MAX_RESOLVE_TREES: usize = 3;

impl PrecTable {
    pub fn new() -> Self {
        Self::default()
    }

    /// Does `a` bind strictly tighter than `b` (directly or transitively)?
    pub fn is_tighter(&self, a: &str, b: &str) -> bool {
        self.closure.get(a).is_some_and(|set| set.contains(b))
    }

    /// Associativity declared for `op`, if any.
    pub fn assoc_of(&self, op: &str) -> Option<Assoc> {
        self.assoc.get(op).copied()
    }

    /// Snapshot of direct precedence edges and associativity declarations.
    pub fn snapshot(&self) -> PrecedenceSnapshot {
        let mut edges = Vec::new();
        for (a, bs) in &self.direct {
            for b in bs {
                edges.push(PrecEdge { tighter: a.clone(), looser: b.clone() });
            }
        }
        let assoc = self.assoc.iter().map(|(k, &v)| (k.clone(), v)).collect();
        PrecedenceSnapshot { edges, assoc }
    }

    /// Declare associativity for `op`. Refuses conflicting or duplicate declarations.
    pub fn declare_assoc(&mut self, op: &str, assoc: Assoc) -> Result<String, PrecError> {
        if let Some(&old) = self.assoc.get(op) {
            return Err(PrecError::new(
                "E-GEN-PREC-CONFLICT",
                format!(
                    "算符「{}」已约定为{}，不得重复或改订为{}",
                    op,
                    old.label_zh(),
                    assoc.label_zh()
                ),
            ));
        }
        self.assoc.insert(String::from(op), assoc);
        Ok(format!("「{}」定为{}。", op, assoc.label_zh()))
    }

    /// Snapshot direct precedence edges and associativity rules touching any operator in `ops`.
    pub(super) fn rules_involving(&self, ops: &BTreeSet<String>) -> (Vec<PrecEdge>, Vec<(String, Assoc)>) {
        let mut edges = Vec::new();
        for (a, bs) in &self.direct {
            for b in bs {
                if ops.contains(a) || ops.contains(b) {
                    edges.push(PrecEdge { tighter: a.clone(), looser: b.clone() });
                }
            }
        }
        let assoc = self
            .assoc
            .iter()
            .filter(|(k, _)| ops.contains(*k))
            .map(|(k, &v)| (k.clone(), v))
            .collect();
        (edges, assoc)
    }

    /// `op` is no sign any more: what was settled about it goes too.
    pub(super) fn forget(&mut self, op: &str) {
        self.assoc.remove(op);
        let beyond = self.direct.remove(op).unwrap_or_default();
        for looser in self.direct.values_mut() {
            if looser.remove(op) {
                // What it settled between two signs that remain stays settled.
                looser.extend(beyond.iter().cloned());
            }
        }
        self.direct.retain(|_, looser| !looser.is_empty());
        self.closure.clear();
        for start in self.direct.keys() {
            let mut reached = BTreeSet::new();
            let mut next: Vec<&String> = self.direct[start].iter().collect();
            while let Some(op) = next.pop() {
                if reached.insert(op.clone()) {
                    next.extend(self.direct.get(op).into_iter().flatten());
                }
            }
            self.closure.insert(start.clone(), reached);
        }
    }

    /// Declare `tighter` binds strictly tighter than `looser` (`tighter 先于 looser`).
    /// Enforces irreflexivity, acyclicity (DAG), and non-redundancy.
    pub fn declare_tighter(&mut self, tighter: &str, looser: &str) -> Result<String, PrecError> {
        if tighter == looser {
            return Err(PrecError::new(
                "E-GEN-PREC-CYCLE",
                format!("算符「{}」不得先于自身结合（自环）；连用请约定左结合或右结合", tighter),
            ));
        }
        if self.is_tighter(tighter, looser) {
            return Err(PrecError::new(
                "E-GEN-PREC-CONFLICT",
                format!("依前文已知「{}」先于「{}」结合，请勿重订", tighter, looser),
            ));
        }
        if self.is_tighter(looser, tighter) {
            let path = self.find_path(looser, tighter);
            let chain = if path.is_empty() {
                format!("{} 先于 {}", looser, tighter)
            } else {
                path.join(" 先于 ")
            };
            return Err(PrecError::new(
                "E-GEN-PREC-CYCLE",
                format!(
                    "定读成环：依前文已有 {}，再约「{}」先于「{}」将构成循环",
                    chain, tighter, looser
                ),
            ));
        }

        self.direct
            .entry(String::from(tighter))
            .or_default()
            .insert(String::from(looser));

        // Update transitive closure.
        let mut reachable_from_looser = self.closure.get(looser).cloned().unwrap_or_default();
        reachable_from_looser.insert(String::from(looser));

        self.closure.entry(String::from(tighter)).or_default();
        let mut derived = Vec::new();
        let keys: Vec<String> = self.closure.keys().cloned().collect();
        for node in keys {
            let reaches_tighter = node == tighter
                || self.closure.get(&node).is_some_and(|s| s.contains(tighter));
            if reaches_tighter {
                let row = self.closure.entry(node.clone()).or_default();
                for target in &reachable_from_looser {
                    if row.insert(target.clone()) && !(node == tighter && target == looser) {
                        derived.push(format!("「{}」先于「{}」", node, target));
                    }
                }
            }
        }

        let mut note = format!("「{}」先于「{}」结合。", tighter, looser);
        if !derived.is_empty() {
            note.push_str(&format!("由传递律推得：{}。", derived.join("、")));
        }
        Ok(note)
    }

    /// Find one directed path from `start` to `goal` in `direct` for diagnostics.
    fn find_path(&self, start: &str, goal: &str) -> Vec<String> {
        let mut stack: Vec<(String, Vec<String>)> = vec![(String::from(start), vec![String::from(start)])];
        let mut visited = BTreeSet::new();
        while let Some((cur, path)) = stack.pop() {
            if cur == goal {
                return path;
            }
            if !visited.insert(cur.clone()) {
                continue;
            }
            if let Some(nexts) = self.direct.get(&cur) {
                for nxt in nexts {
                    let mut p2 = path.clone();
                    p2.push(nxt.clone());
                    stack.push((nxt.clone(), p2));
                }
            }
        }
        Vec::new()
    }

    /// Check whether `child_op` is allowed as the direct left child of `parent_op`.
    fn legal_left_child(&self, child_op: &str, parent_op: &str) -> bool {
        if child_op == parent_op {
            self.assoc_of(parent_op) == Some(Assoc::Left)
        } else {
            self.is_tighter(child_op, parent_op)
        }
    }

    /// Check whether `child_op` is allowed as the direct right child of `parent_op`.
    fn legal_right_child(&self, child_op: &str, parent_op: &str) -> bool {
        if child_op == parent_op {
            self.assoc_of(parent_op) == Some(Assoc::Right)
        } else {
            self.is_tighter(child_op, parent_op)
        }
    }

    /// May `child` stand unbracketed on that side of `parent`? Where 定读 is silent, or says
    /// 不结合, either may stand under the other, so that such a chain has several readings.
    pub fn may_be_child(&self, child: &str, parent: &str, left: bool) -> bool {
        if child != parent {
            return !self.is_tighter(parent, child);
        }
        match self.assoc_of(parent) {
            Some(Assoc::Left) => left,
            Some(Assoc::Right) => !left,
            _ => true,
        }
    }

    /// Rule A1 chain resolver: enumerate legal binary trees for `ops` (length >= 1)
    /// over `ops.len() + 1` operands. Accepts iff there is EXACLY ONE legal tree.
    pub fn resolve_chain(&self, ops: &[String]) -> Result<GroupTree, PrecError> {
        if ops.is_empty() {
            return Ok(GroupTree::Leaf(0));
        }
        if ops.len() == 1 {
            return Ok(GroupTree::Node {
                op_idx: 0,
                op: ops[0].clone(),
                left: Box::new(GroupTree::Leaf(0)),
                right: Box::new(GroupTree::Leaf(1)),
            });
        }
        let n = ops.len();
        // DP table: cell[l][r] holds up to MAX_RESOLVE_TREES legal trees for operand span l..=r.
        let mut dp: Vec<Vec<Vec<GroupTree>>> = vec![vec![Vec::new(); n + 1]; n + 1];
        for i in 0..=n {
            dp[i][i].push(GroupTree::Leaf(i));
        }
        for len in 1..=n {
            for l in 0..=(n - len) {
                let r = l + len;
                let mut cell = Vec::new();
                'split: for m in l..r {
                    let parent = &ops[m];
                    for lt in &dp[l][m] {
                        if let Some(lop) = lt.root_op() {
                            if !self.legal_left_child(lop, parent) {
                                continue;
                            }
                        }
                        for rt in &dp[m + 1][r] {
                            if let Some(rop) = rt.root_op() {
                                if !self.legal_right_child(rop, parent) {
                                    continue;
                                }
                            }
                            cell.push(GroupTree::Node {
                                op_idx: m,
                                op: parent.clone(),
                                left: Box::new(lt.clone()),
                                right: Box::new(rt.clone()),
                            });
                            if cell.len() >= MAX_RESOLVE_TREES {
                                break 'split;
                            }
                        }
                    }
                }
                dp[l][r] = cell;
            }
        }

        let trees = &dp[0][n];
        match trees.len() {
            1 => Ok(trees[0].clone()),
            0 => Err(self.diagnose_no_parse(ops)),
            _ => {
                let labels: Vec<String> = (0..=n).map(|i| format!("项{}", i + 1)).collect();
                Err(PrecError::new(
                    "E-GEN-AMBIGUOUS",
                    format!(
                        "规则 A1 拒收歧义断句：存在多种合法读法，例如 {} 与 {}；请加括号或明确「定读」",
                        trees[0].display_with(&labels),
                        trees[1].display_with(&labels)
                    ),
                ))
            }
        }
    }

    /// Explain specifically why `ops` had zero legal groupings.
    fn diagnose_no_parse(&self, ops: &[String]) -> PrecError {
        for w in ops.windows(2) {
            let (a, b) = (&w[0], &w[1]);
            if a == b {
                match self.assoc_of(a) {
                    None => {
                        return PrecError::new(
                            "E-GEN-AMBIGUOUS",
                            format!(
                                "规则 A1 拒收歧义断句：算符「{}」连用时尚未定结合性（左结合/右结合），请加括号或先写「定读 {} 左结合/右结合。」",
                                a, a
                            ),
                        );
                    }
                    Some(Assoc::NonAssoc) => {
                        return PrecError::new(
                            "E-GEN-AMBIGUOUS",
                            format!(
                                "规则 A1 拒收歧义断句：算符「{}」已定为不结合，连用时必须加括号",
                                a
                            ),
                        );
                    }
                    _ => {}
                }
            } else if !self.is_tighter(a, b) && !self.is_tighter(b, a) {
                return PrecError::new(
                    "E-GEN-AMBIGUOUS",
                    format!(
                        "规则 A1 拒收歧义断句：算符「{}」与「{}」尚未约定先后次序，请加括号或先写「定读 {} 先于 {}。」",
                        a, b, a, b
                    ),
                );
            }
        }
        PrecError::new(
            "E-GEN-AMBIGUOUS",
            format!(
                "规则 A1 拒收歧义断句：算符链 [{}] 在当前「定读」下无唯一合法断法，请加括号或补充「定读」",
                ops.join(", ")
            ),
        )
    }
}

/// Enumerate ALL unconstrained binary groupings (Catalan trees) of `ops`
/// over `ops.len() + 1` operands, for `问读` inspection.
pub fn enumerate_all_groupings(ops: &[String]) -> Result<Vec<GroupTree>, PrecError> {
    if ops.is_empty() {
        return Ok(vec![GroupTree::Leaf(0)]);
    }
    if ops.len() > MAX_ASK_CHAIN_OPS {
        return Err(PrecError::new(
            "E-GEN-ASK-LIMIT",
            format!(
                "问读单链至多枚举 {} 个中缀算符（当前 {} 个），请分段加括号",
                MAX_ASK_CHAIN_OPS,
                ops.len()
            ),
        ));
    }
    Ok(enum_span(ops, 0, ops.len()))
}

fn enum_span(ops: &[String], l: usize, r: usize) -> Vec<GroupTree> {
    if l == r {
        return vec![GroupTree::Leaf(l)];
    }
    let mut out = Vec::new();
    // Try outermost split from right to left so left-associated tree appears first.
    for m in (l..r).rev() {
        let lefts = enum_span(ops, l, m);
        let rights = enum_span(ops, m + 1, r);
        for lt in &lefts {
            for rt in &rights {
                out.push(GroupTree::Node {
                    op_idx: m,
                    op: ops[m].clone(),
                    left: Box::new(lt.clone()),
                    right: Box::new(rt.clone()),
                });
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dag_transitivity_and_cycle_rejection() {
        let mut p = PrecTable::new();
        p.declare_tighter("*", "+").unwrap();
        p.declare_tighter("+", "=").unwrap();
        assert!(p.is_tighter("*", "="));
        let err = p.declare_tighter("=", "*").unwrap_err();
        assert_eq!(err.code, "E-GEN-PREC-CYCLE");
        assert!(err.msg.contains("环"));
    }

    #[test]
    fn rule_a1_refuses_unordered_and_unassociated() {
        let mut p = PrecTable::new();
        let err = p.resolve_chain(&["+".into(), "*".into()]).unwrap_err();
        assert_eq!(err.code, "E-GEN-AMBIGUOUS");
        let err2 = p.resolve_chain(&["+".into(), "+".into()]).unwrap_err();
        assert_eq!(err2.code, "E-GEN-AMBIGUOUS");
        p.declare_tighter("*", "+").unwrap();
        // `a * b + c * d` is uniquely grouped even without assoc on `+` or `*`!
        let tree = p.resolve_chain(&["*".into(), "+".into(), "*".into()]).unwrap();
        assert_eq!(
            tree.display_with(&["a".into(), "b".into(), "c".into(), "d".into()]),
            "((a * b) + (c * d))"
        );
    }

    #[test]
    fn catalan_enumeration_counts_match() {
        assert_eq!(enumerate_all_groupings(&["⊕".into(), "⊕".into()]).unwrap().len(), 2);
        assert_eq!(
            enumerate_all_groupings(&["⊕".into(), "⊕".into(), "⊕".into()]).unwrap().len(),
            5
        );
    }
}
