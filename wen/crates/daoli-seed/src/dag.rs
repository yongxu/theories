//! Hash-consed `《理经》` + inline user `def_env` acyclic DAG unfolder.
//! Enforces `MAX_DAG_NODES = 512`, `MAX_DAG_DEPTH = 32`, `E_CIRCULAR_DISCHARGE`
//! (non-short-circuiting on independent clauses), and `S2_GUARD_STRIPPED` / `S2_GUARD_REQUIRED`.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::canon::{lookup_canon, CustomDefInfo, StratumTag};

pub const MAX_DAG_NODES: usize = 512;
pub const MAX_DAG_DEPTH: usize = 32;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DagNode {
    pub id: usize,
    pub sym: String,
    pub rank: u8,
    pub stratum: StratumTag,
    pub expr: String,
    pub deps: Vec<usize>,
    pub s2_guard: String,
    pub guard_stripped: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DagReport {
    pub nodes_used: usize,
    pub max_depth: usize,
    pub circular_syms: Vec<String>,
    pub s2_guard_stripped: Vec<String>,
    pub s2_guard_required: Vec<String>,
    pub budget_exceeded: bool,
}

pub struct HashConsedSeedDAG {
    pub nodes: Vec<DagNode>,
    pub index: BTreeMap<String, usize>,
}

impl HashConsedSeedDAG {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            index: BTreeMap::new(),
        }
    }

    pub fn unfold_all(
        &mut self,
        roots: &[String],
        custom_defs: &BTreeMap<String, CustomDefInfo>,
        stripped_guards: &BTreeSet<String>,
    ) -> DagReport {
        let mut circular_syms = Vec::new();
        let mut s2_guard_stripped = Vec::new();
        let mut s2_guard_required = Vec::new();
        let mut max_depth = 0usize;
        let mut budget_exceeded = false;

        for root in roots {
            let mut visiting = Vec::new();
            let res = self.unfold_one(
                root,
                0,
                custom_defs,
                stripped_guards,
                &mut visiting,
                &mut circular_syms,
                &mut s2_guard_stripped,
                &mut s2_guard_required,
                &mut max_depth,
            );
            if res.is_err() {
                budget_exceeded = true;
                break;
            }
        }

        // Also check all custom_defs directly so disconnected cycles are caught
        // without short-circuiting independent clauses.
        for sym in custom_defs.keys() {
            if !self.index.contains_key(sym) && !budget_exceeded {
                let mut visiting = Vec::new();
                if self
                    .unfold_one(
                        sym,
                        0,
                        custom_defs,
                        stripped_guards,
                        &mut visiting,
                        &mut circular_syms,
                        &mut s2_guard_stripped,
                        &mut s2_guard_required,
                        &mut max_depth,
                    )
                    .is_err()
                {
                    budget_exceeded = true;
                }
            }
        }

        DagReport {
            nodes_used: self.nodes.len(),
            max_depth,
            circular_syms,
            s2_guard_stripped,
            s2_guard_required,
            budget_exceeded,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn unfold_one(
        &mut self,
        sym: &str,
        depth: usize,
        custom_defs: &BTreeMap<String, CustomDefInfo>,
        stripped_guards: &BTreeSet<String>,
        visiting: &mut Vec<String>,
        circular_syms: &mut Vec<String>,
        s2_guard_stripped: &mut Vec<String>,
        s2_guard_required: &mut Vec<String>,
        max_depth: &mut usize,
    ) -> Result<usize, &'static str> {
        if depth > *max_depth {
            *max_depth = depth;
        }
        if depth > MAX_DAG_DEPTH || self.nodes.len() >= MAX_DAG_NODES {
            return Err("OUT_OF_DECIDABLE_WINDOW");
        }
        if let Some(&id) = self.index.get(sym) {
            return Ok(id);
        }
        if visiting.iter().any(|v| v == sym) {
            if !circular_syms.iter().any(|c| c == sym) {
                circular_syms.push(sym.to_string());
            }
            return Ok(usize::MAX);
        }

        visiting.push(sym.to_string());

        let (rank, stratum, expr, dep_names, s2_guard, is_stripped) =
            if let Some(c) = custom_defs.get(sym) {
                let stripped = c.guard_stripped || stripped_guards.contains(sym);
                if c.stratum == StratumTag::S2 && stripped {
                    if !s2_guard_stripped.iter().any(|s| s == sym) {
                        s2_guard_stripped.push(sym.to_string());
                    }
                } else if c.stratum == StratumTag::S2 && c.s2_guard.is_empty() {
                    if !s2_guard_required.iter().any(|s| s == sym) {
                        s2_guard_required.push(sym.to_string());
                    }
                }
                (
                    c.rank,
                    c.stratum,
                    c.expr.clone(),
                    c.deps.clone(),
                    c.s2_guard.clone(),
                    stripped,
                )
            } else if let Some(canon) = lookup_canon(sym) {
                let deps: Vec<String> = canon.deps.iter().map(|s| (*s).to_string()).collect();
                (
                    canon.rank,
                    canon.stratum,
                    String::from(canon.expr),
                    deps,
                    String::from(canon.s2_guard),
                    false,
                )
            } else {
                (
                    0,
                    StratumTag::S1,
                    format!("FreeSym({})", sym),
                    Vec::new(),
                    String::new(),
                    false,
                )
            };

        let mut dep_ids = Vec::new();
        for dep in &dep_names {
            let child_id = self.unfold_one(
                dep,
                depth + 1,
                custom_defs,
                stripped_guards,
                visiting,
                circular_syms,
                s2_guard_stripped,
                s2_guard_required,
                max_depth,
            )?;
            if child_id != usize::MAX {
                dep_ids.push(child_id);
                if let Some(child_node) = self.nodes.get(child_id) {
                    if stratum == StratumTag::S1
                        && child_node.stratum == StratumTag::S2
                        && !s2_guard_required.iter().any(|s| s == sym)
                    {
                        s2_guard_required.push(sym.to_string());
                    }
                }
            }
        }

        visiting.pop();

        if self.nodes.len() >= MAX_DAG_NODES {
            return Err("OUT_OF_DECIDABLE_WINDOW");
        }
        let id = self.nodes.len();
        self.nodes.push(DagNode {
            id,
            sym: sym.to_string(),
            rank,
            stratum,
            expr,
            deps: dep_ids,
            s2_guard,
            guard_stripped: is_stripped,
        });
        self.index.insert(sym.to_string(), id);
        Ok(id)
    }
}
