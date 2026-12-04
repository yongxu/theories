//! Congruence closure (EUF) with proof-forest minimal conflict explanation.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::rat::Rat;

use crate::budget::{SmtError, SolverBudget};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum EufSort {
    Real,
    Bool,
    Label,
    Opaque,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum EufNode {
    Var(String, EufSort),
    RatConst(Rat),
    LabelConst(String),
    BoolConst(bool),
    App(String, Vec<usize>),
}

#[derive(Clone, Debug)]
pub struct EufArena {
    pub nodes: Vec<EufNode>,
    pub sorts: Vec<EufSort>,
    intern: BTreeMap<EufNode, usize>,
}

impl Default for EufArena {
    fn default() -> Self {
        Self::new()
    }
}

impl EufArena {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            sorts: Vec::new(),
            intern: BTreeMap::new(),
        }
    }

    pub fn intern(&mut self, node: EufNode, sort: EufSort) -> usize {
        if let Some(&id) = self.intern.get(&node) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(node.clone());
        self.sorts.push(sort);
        self.intern.insert(node, id);
        id
    }
}

#[derive(Clone, Copy, Debug)]
enum ProofReason {
    Asserted(usize), // index into asserted equalities slice (carries literal)
    Congruence(usize, usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EufConflict {
    /// Indices of asserted equalities used in the conflict proof.
    pub eq_reasons: Vec<usize>,
    /// Optional index of asserted disequality violated (None if distinct constants merged).
    pub neq_reason: Option<usize>,
}

pub struct EufState {
    pub rep: Vec<usize>,
}

impl EufState {
    pub fn find(&self, mut x: usize) -> usize {
        while self.rep[x] != x {
            x = self.rep[x];
        }
        x
    }
}

/// Run congruence closure over `arena` with asserted equalities `(eq_idx, lhs, rhs)` and
/// asserted disequalities `(neq_idx, lhs, rhs)`.
pub fn check_euf(
    arena: &EufArena,
    equalities: &[(usize, usize, usize)],
    disequalities: &[(usize, usize, usize)],
    budget: &mut SolverBudget,
) -> Result<Result<EufState, EufConflict>, SmtError> {
    let n = arena.nodes.len();
    let mut rep: Vec<usize> = (0..n).collect();
    let mut class_members: Vec<Vec<usize>> = (0..n).map(|i| vec![i]).collect();
    let mut parent: Vec<Option<(usize, ProofReason)>> = vec![None; n];
    let mut depth_hint: Vec<usize> = vec![0; n];

    // Signature table: (func_name, rep_args) -> representative app term id.
    let mut sig_table: BTreeMap<(String, Vec<usize>), usize> = BTreeMap::new();
    let mut use_list: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut pending: Vec<(usize, usize, ProofReason)> = Vec::new();

    for (id, node) in arena.nodes.iter().enumerate() {
        if let EufNode::App(f, args) = node {
            for &a in args {
                use_list[a].push(id);
            }
            let sig = (f.clone(), args.clone());
            if let Some(&other) = sig_table.get(&sig) {
                pending.push((id, other, ProofReason::Congruence(id, other)));
            } else {
                sig_table.insert(sig, id);
            }
        }
    }

    for &(eq_idx, u, v) in equalities {
        pending.push((u, v, ProofReason::Asserted(eq_idx)));
    }

    let find = |rep: &[usize], mut x: usize| -> usize {
        while rep[x] != x {
            x = rep[x];
        }
        x
    };

    while let Some((u, v, reason)) = pending.pop() {
        budget.charge_euf()?;
        let ru = find(&rep, u);
        let rv = find(&rep, v);
        if ru == rv {
            continue;
        }
        // Union smaller class into larger class; orient proof edge from u's tree toward v.
        let (small_r, _large_r, from_node, to_node) =
            if class_members[ru].len() <= class_members[rv].len() {
                (ru, rv, u, v)
            } else {
                (rv, ru, v, u)
            };
        let large_r = if small_r == ru { rv } else { ru };

        // Reverse proof edges along path `from_node -> ... -> small_r` so `from_node` becomes root of its proof tree,
        // then link `from_node -> to_node`.
        reorient_proof_root(&mut parent, from_node);
        parent[from_node] = Some((to_node, reason));

        // Update representatives and re-hash parent applications.
        let moved = core::mem::take(&mut class_members[small_r]);
        let mut apps_to_recheck = Vec::new();
        for m in moved {
            rep[m] = large_r;
            class_members[large_r].push(m);
            for &app_id in &use_list[m] {
                apps_to_recheck.push(app_id);
            }
        }
        let _ = &mut depth_hint;

        for app_id in apps_to_recheck {
            if let EufNode::App(f, args) = &arena.nodes[app_id] {
                let sig: (String, Vec<usize>) = (
                    f.clone(),
                    args.iter().map(|&a| find(&rep, a)).collect(),
                );
                if let Some(&existing) = sig_table.get(&sig) {
                    if find(&rep, existing) != find(&rep, app_id) {
                        pending.push((
                            app_id,
                            existing,
                            ProofReason::Congruence(app_id, existing),
                        ));
                    }
                } else {
                    sig_table.insert(sig, app_id);
                }
            }
        }
    }

    // Check explicit disequalities.
    for &(neq_idx, u, v) in disequalities {
        budget.charge_euf()?;
        if find(&rep, u) == find(&rep, v) {
            let eq_reasons = explain_path(&arena.nodes, &parent, u, v, budget)?;
            return Ok(Err(EufConflict {
                eq_reasons,
                neq_reason: Some(neq_idx),
            }));
        }
    }

    // Check distinct constants merged into the same equivalence class.
    for members in &class_members {
        if members.len() < 2 {
            continue;
        }
        let mut first_const: Option<usize> = None;
        for &m in members {
            let is_const = matches!(
                arena.nodes[m],
                EufNode::RatConst(_) | EufNode::LabelConst(_) | EufNode::BoolConst(_)
            );
            if is_const {
                if let Some(prev) = first_const {
                    if arena.nodes[prev] != arena.nodes[m] {
                        let eq_reasons = explain_path(&arena.nodes, &parent, prev, m, budget)?;
                        return Ok(Err(EufConflict {
                            eq_reasons,
                            neq_reason: None,
                        }));
                    }
                } else {
                    first_const = Some(m);
                }
            }
        }
    }

    Ok(Ok(EufState { rep }))
}

fn reorient_proof_root(parent: &mut [Option<(usize, ProofReason)>], start: usize) {
    let mut chain: Vec<(usize, usize, ProofReason)> = Vec::new();
    let mut cur = start;
    while let Some((next, r)) = parent[cur] {
        chain.push((cur, next, r));
        cur = next;
    }
    parent[start] = None;
    for (child, par, r) in chain.into_iter().rev() {
        parent[par] = Some((child, r));
    }
}

fn explain_path(
    nodes: &[EufNode],
    parent: &[Option<(usize, ProofReason)>],
    start_u: usize,
    start_v: usize,
    budget: &mut SolverBudget,
) -> Result<Vec<usize>, SmtError> {
    let mut out = BTreeSet::new();
    let mut todo = vec![(start_u, start_v)];
    while let Some((u, v)) = todo.pop() {
        budget.charge_euf()?;
        if u == v {
            continue;
        }
        let mut path_u = Vec::new();
        let mut cur = u;
        let mut ancestors_u = BTreeSet::new();
        ancestors_u.insert(cur);
        while let Some((p, r)) = parent[cur] {
            path_u.push((cur, p, r));
            cur = p;
            ancestors_u.insert(cur);
        }
        let mut path_v = Vec::new();
        cur = v;
        while !ancestors_u.contains(&cur) {
            if let Some((p, r)) = parent[cur] {
                path_v.push((cur, p, r));
                cur = p;
            } else {
                break;
            }
        }
        let lca = cur;
        if u != lca {
            for (_, p, r) in path_u {
                match r {
                    ProofReason::Asserted(idx) => {
                        out.insert(idx);
                    }
                    ProofReason::Congruence(a, b) => {
                        push_congruence_args(nodes, a, b, &mut todo);
                    }
                }
                if p == lca {
                    break;
                }
            }
        }
        for (_, _, r) in path_v {
            match r {
                ProofReason::Asserted(idx) => {
                    out.insert(idx);
                }
                ProofReason::Congruence(a, b) => {
                    push_congruence_args(nodes, a, b, &mut todo);
                }
            }
        }
    }
    Ok(out.into_iter().collect())
}

fn push_congruence_args(
    nodes: &[EufNode],
    a: usize,
    b: usize,
    todo: &mut Vec<(usize, usize)>,
) {
    if let (EufNode::App(_, args_a), EufNode::App(_, args_b)) = (&nodes[a], &nodes[b]) {
        for (&x, &y) in args_a.iter().zip(args_b.iter()) {
            if x != y {
                todo.push((x, y));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn congruence_conflict_minimal_explanation() {
        let mut arena = EufArena::new();
        let x = arena.intern(EufNode::Var("x".into(), EufSort::Real), EufSort::Real);
        let y = arena.intern(EufNode::Var("y".into(), EufSort::Real), EufSort::Real);
        let z = arena.intern(EufNode::Var("z".into(), EufSort::Real), EufSort::Real);
        let fx = arena.intern(EufNode::App("f".into(), vec![x]), EufSort::Real);
        let fy = arena.intern(EufNode::App("f".into(), vec![y]), EufSort::Real);
        let mut b = SolverBudget::default();
        // x = y (0), y = z (1), f(x) != f(y) (0)
        let res = check_euf(&arena, &[(0, x, y), (1, y, z)], &[(0, fx, fy)], &mut b).unwrap();
        let conflict = res.err().expect("expected EUF conflict");
        assert_eq!(conflict.eq_reasons, vec![0]);
        assert_eq!(conflict.neq_reason, Some(0));
    }
}
