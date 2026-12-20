//! Coalescence Contract (`凝` / `coalesce`) verification and reuse-aware MDL accounting.
//!
//! Every coalescence contract registers:
//! - Canonical node ID (e.g., `C1-NAT`, `C2-HORIZON`, `C3-ZI`), matching
//!   `wen/spec/compression_tree_v1.json`;
//! - Bijective `zh` and `en` handles (collision-free);
//! - Associated type/ctor/def `ConstId`s (`owns` / `辖`);
//! - Required interface theorem `ConstId`s (`laws` / `律`), verified present and
//!   kernel-checked as `DeclKindV2::Theorem` in `Env`.
//!
//! ## Leverage accounting
//!
//! Mirrors `Dao.Core.Structure.CausalCompression.EarnsCoalescence`
//! (`c_def + k * c_ref + c_drift < k * c_inline`) with `c_ref = 1`, `c_drift = 0`, in exact
//! integer arithmetic (zero floats). The *members* of a contract are its owned declarations
//! and its laws; the *closure* adds the constructors and recursor of every member inductive.
//!
//! - `def_cost` (`c_def`): raw kernel AST nodes of every member (type + body; an inductive
//!   counts its type and constructor types). Laws are members: a downstream site that cites a
//!   law relies on the law having been written once, so its proof is part of the price.
//! - `downstream_uses` (`k`): every `Term::Const` occurrence of a closure symbol inside a
//!   declaration that is *outside* the closure.
//! - `downstream_inline_cost` (`Σ c_inline`): for each such occurrence, the cost of writing it
//!   out if this one contract were removed from the codebook (see [`MemberCosts`]): a `Def`
//!   becomes its body, a `Theorem` its proof, and every member cited inside those is expanded
//!   in turn; an inductive costs its declaration, a constructor/recursor its type. Handles of
//!   *other* contracts stay one node, so no contract is credited with another's savings.
//! - `downstream_coalesced_cost = def_cost + downstream_uses * 1`.
//! - `earns_leverage = downstream_coalesced_cost < downstream_inline_cost`.
//! - `is_terminal = downstream_uses == 0` (a capstone nothing else cites).
//!
//! ## Gates
//!
//! [`verify_coalescence`] rejects fail-closed every symbol/handle/law defect and every
//! non-terminal *zero-leverage alias*: a contract all of whose downstream sites inline to at most
//! `c_ref = 1` node (`c_inline <= c_ref`), which by
//! `Dao.Core.Structure.CausalCompression.zeroLeverageAliasNotOptimal` can never earn, however often used.
//! [`verify_coalescence_strict`] additionally rejects every non-terminal contract that does not
//! earn leverage.
//!
//! ## Opaque barriers (`立封` / `opaque`)
//!
//! An owned `Def` declared with `transparent: false` is an abstraction barrier: `daoli-kernel-v2`
//! never delta-unfolds it, so every downstream proof can reach its body only through the
//! contract's laws. Each contract reports how many it owns (`opaque_barrier_count`); the
//! leverage accounting itself is unchanged (an opaque `Def` is costed by its body like any `Def`,
//! and [`CoalescenceReport::total_expanded_nodes`] never unfolds it).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel_v2::{ConstId, DeclKindV2, Env, Term};

use crate::elab::ElaboratedWorkspace;
use crate::error::WenCoreError;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedCoalesceNode {
    pub node_id: String,
    pub zh_handle: String,
    pub en_handle: String,
    pub owned_ids: Vec<ConstId>,
    pub law_ids: Vec<ConstId>,
    /// Raw kernel AST nodes of all members (same quantity as `def_cost`).
    pub raw_kernel_nodes: u64,
    /// AST nodes of all members with every transparent `Def` in the workspace unfolded.
    pub raw_expanded_nodes: u64,
    /// Handle-table entries the contract introduces: `1 + |owns| + |laws|` (a count of names,
    /// not a compression measure).
    pub coalesced_nodes: u64,
    /// `c_def`.
    pub def_cost: u64,
    /// `k`: downstream reference sites into the contract's closure.
    pub downstream_uses: u64,
    /// `Σ_sites c_inline(site)`.
    pub downstream_inline_cost: u64,
    /// `def_cost + downstream_uses * c_ref` with `c_ref = 1`.
    pub downstream_coalesced_cost: u64,
    /// `downstream_inline_cost - downstream_coalesced_cost`, saturating at `0`.
    pub net_savings: u64,
    /// `downstream_coalesced_cost < downstream_inline_cost` (`EarnsCoalescence`).
    pub earns_leverage: bool,
    /// `downstream_uses == 0`.
    pub is_terminal: bool,
    /// `downstream_inline_cost * 100 / downstream_coalesced_cost`.
    pub leverage_ratio_x100: u64,
    /// Owned `Def`s sealed with `transparent: false` (`立封` / `opaque` abstraction barriers).
    pub opaque_barrier_count: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CoalescenceReport {
    pub nodes: Vec<VerifiedCoalesceNode>,
    /// Raw kernel AST nodes of every top-level declaration in the workspace.
    pub total_kernel_nodes: u64,
    /// The same declarations with every transparent `Def` unfolded.
    pub total_expanded_nodes: u64,
    /// `total_expanded_nodes * 100 / total_kernel_nodes`.
    pub total_expansion_ratio_x100: u64,
    pub total_def_cost: u64,
    pub total_downstream_uses: u64,
    pub total_downstream_inline_cost: u64,
    pub total_downstream_coalesced_cost: u64,
    /// Sum of per-contract `net_savings` (contracts that do not earn contribute `0`).
    pub total_net_savings: u64,
    pub earning_node_count: u64,
    pub terminal_node_count: u64,
    /// Sum of per-contract `opaque_barrier_count`.
    pub total_opaque_barriers: u64,
}

/// Count exact AST nodes in a single `daoli_kernel_v2::Term` (iterative, stack-safe).
pub fn count_term_nodes(term: &Term) -> u64 {
    count_with(term, &mut |_| 1)
}

/// Count AST nodes of `term`, charging `const_cost(cid)` for each `Term::Const(cid, _)` and one
/// node for every other constructor (iterative, stack-safe).
fn count_with(term: &Term, const_cost: &mut impl FnMut(ConstId) -> u64) -> u64 {
    let mut total = 0u64;
    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        match node {
            Term::Const(cid, _) => total = total.saturating_add(const_cost(*cid)),
            Term::Sort(_) | Term::Var(_) => total = total.saturating_add(1),
            Term::Pi { dom, cod, .. } => {
                total = total.saturating_add(1);
                stack.push(cod);
                stack.push(dom);
            }
            Term::Lam { dom, body, .. } => {
                total = total.saturating_add(1);
                stack.push(body);
                stack.push(dom);
            }
            Term::App(f, a) => {
                total = total.saturating_add(1);
                stack.push(a);
                stack.push(f);
            }
            Term::Let { dom, val, body } => {
                total = total.saturating_add(1);
                stack.push(body);
                stack.push(val);
                stack.push(dom);
            }
            Term::Quote { inner, .. } => {
                total = total.saturating_add(1);
                stack.push(inner);
            }
        }
    }
    total
}

/// Visit every `Term::Const` occurrence in `term` (iterative, stack-safe).
fn for_each_const(term: &Term, f: &mut impl FnMut(ConstId)) {
    count_with(term, &mut |cid| {
        f(cid);
        0
    });
}

/// The terms a declaration is written with: type plus body (`val` / `proof`), or for an
/// inductive its type plus every constructor type. Ctors/recursors contribute nothing on their
/// own (they are counted inside their parent inductive or generated by the kernel).
fn decl_source_terms(env: &Env, id: ConstId) -> Vec<&Term> {
    let Some(d) = env.get(id) else {
        return Vec::new();
    };
    match &d.kind {
        DeclKindV2::Ctor(_) | DeclKindV2::Recursor(_) => Vec::new(),
        DeclKindV2::Def { val, .. } => vec![&d.ty, val],
        DeclKindV2::Theorem { proof } => vec![&d.ty, proof],
        DeclKindV2::Inductive(info) => {
            let mut out = vec![&d.ty];
            for &cid in &info.ctor_ids {
                if let Some(cd) = env.get(cid) {
                    out.push(&cd.ty);
                }
            }
            out
        }
        _ => vec![&d.ty],
    }
}

fn count_decl_raw_nodes(env: &Env, id: ConstId) -> u64 {
    decl_source_terms(env, id)
        .into_iter()
        .fold(0u64, |acc, t| acc.saturating_add(count_term_nodes(t)))
}

/// Expanded AST node count of `term` when every transparent `Def` in `def_sizes` is unfolded.
fn count_expanded_term_nodes(term: &Term, def_sizes: &BTreeMap<ConstId, u64>) -> u64 {
    count_with(term, &mut |cid| def_sizes.get(&cid).copied().unwrap_or(1))
}

fn compute_def_expanded_sizes(env: &Env) -> BTreeMap<ConstId, u64> {
    let mut sizes = BTreeMap::new();
    for &id in env.decl_order() {
        if let Some(d) = env.get(id) {
            if let DeclKindV2::Def {
                val,
                transparent: true,
            } = &d.kind
            {
                let sz = count_expanded_term_nodes(val, &sizes);
                sizes.insert(id, sz);
            }
        }
    }
    sizes
}

fn count_decl_expanded_nodes(env: &Env, id: ConstId, def_sizes: &BTreeMap<ConstId, u64>) -> u64 {
    decl_source_terms(env, id).into_iter().fold(0u64, |acc, t| {
        acc.saturating_add(count_expanded_term_nodes(t, def_sizes))
    })
}

/// Inline cost `c_inline` of every symbol in one contract's closure, i.e. what a single
/// reference to it costs when this contract is removed from the codebook:
/// - `Def`: its body, with every closure symbol cited inside replaced by its own cost;
/// - `Theorem`: its proof term, expanded the same way (the statement is recovered by
///   conversion, so it is not charged);
/// - `Inductive`: its declaration (type + constructor types);
/// - `Ctor` / `Recursor`: its kernel type.
///
/// Symbols outside the closure (other contracts' handles, local helpers) cost one node.
/// Declarations only cite earlier declarations, so one pass in `decl_order` suffices.
struct MemberCosts {
    cost: BTreeMap<ConstId, u64>,
}

impl MemberCosts {
    fn new(env: &Env, closure: &BTreeSet<ConstId>) -> Self {
        let mut cost: BTreeMap<ConstId, u64> = BTreeMap::new();
        for &id in env.decl_order() {
            if !closure.contains(&id) {
                continue;
            }
            let Some(d) = env.get(id) else { continue };
            let c = match &d.kind {
                DeclKindV2::Def { val, .. } => {
                    count_with(val, &mut |cid| cost.get(&cid).copied().unwrap_or(1))
                }
                DeclKindV2::Theorem { proof } => {
                    count_with(proof, &mut |cid| cost.get(&cid).copied().unwrap_or(1))
                }
                DeclKindV2::Inductive(_) => count_decl_raw_nodes(env, id),
                _ => count_term_nodes(&d.ty),
            };
            cost.insert(id, c);
        }
        Self { cost }
    }

    fn site_cost(&self, target: ConstId) -> u64 {
        self.cost.get(&target).copied().unwrap_or(1)
    }
}

/// Leverage measurement of a set of member declarations against the rest of the workspace.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Leverage {
    def_cost: u64,
    uses: u64,
    inline_cost: u64,
}

fn measure_leverage(env: &Env, members: &BTreeSet<ConstId>) -> Leverage {
    // Closure = members plus the ctors/recursor of every member inductive.
    let mut closure = members.clone();
    for &id in members {
        if let Some(DeclKindV2::Inductive(info)) = env.get(id).map(|d| &d.kind) {
            closure.extend(info.ctor_ids.iter().copied());
            closure.insert(info.rec_id);
        }
    }

    let def_cost = members
        .iter()
        .fold(0u64, |acc, &id| acc.saturating_add(count_decl_raw_nodes(env, id)));

    let costs = MemberCosts::new(env, &closure);
    let mut uses = 0u64;
    let mut inline_cost = 0u64;
    for &id in env.decl_order() {
        if closure.contains(&id) {
            continue;
        }
        for t in decl_source_terms(env, id) {
            for_each_const(t, &mut |target| {
                if closure.contains(&target) {
                    uses = uses.saturating_add(1);
                    inline_cost = inline_cost.saturating_add(costs.site_cost(target));
                }
            });
        }
    }

    Leverage {
        def_cost,
        uses,
        inline_cost,
    }
}

fn ratio_x100(num: u64, den: u64) -> u64 {
    if den > 0 {
        num.saturating_mul(100) / den
    } else {
        100
    }
}

/// Verify all registered coalescence contracts against the kernel-checked `Env`, rejecting
/// fail-closed any missing/unverified symbol, non-theorem law, duplicate node ID/handle, or
/// non-terminal zero-leverage alias (Razor 3), and measure each contract's reuse leverage.
pub fn verify_coalescence(ws: &ElaboratedWorkspace) -> Result<CoalescenceReport, WenCoreError> {
    let mut seen_ids = BTreeSet::new();
    let mut seen_zh = BTreeSet::new();
    let mut seen_en = BTreeSet::new();

    let def_sizes = compute_def_expanded_sizes(&ws.env);

    let mut total_kernel_nodes = 0u64;
    let mut total_expanded_nodes = 0u64;
    for &id in ws.env.decl_order() {
        total_kernel_nodes = total_kernel_nodes.saturating_add(count_decl_raw_nodes(&ws.env, id));
        total_expanded_nodes = total_expanded_nodes
            .saturating_add(count_decl_expanded_nodes(&ws.env, id, &def_sizes));
    }

    let mut nodes = Vec::with_capacity(ws.coalesces.len());
    let mut total_def_cost = 0u64;
    let mut total_downstream_uses = 0u64;
    let mut total_downstream_inline_cost = 0u64;
    let mut total_downstream_coalesced_cost = 0u64;
    let mut total_net_savings = 0u64;
    let mut earning_node_count = 0u64;
    let mut terminal_node_count = 0u64;
    let mut total_opaque_barriers = 0u64;

    for c in &ws.coalesces {
        let err = |msg: String| WenCoreError::Coalesce {
            node_id: c.node_id.clone(),
            msg,
        };
        if !seen_ids.insert(c.node_id.clone()) {
            return Err(err(String::from("duplicate coalescence node_id")));
        }
        if !seen_zh.insert(c.zh_handle.clone()) {
            return Err(err(format!("duplicate zh_handle `{}`", c.zh_handle)));
        }
        if !seen_en.insert(c.en_handle.clone()) {
            return Err(err(format!("duplicate en_handle `{}`", c.en_handle)));
        }
        if c.laws.is_empty() {
            return Err(err(String::from(
                "coalescence contract requires at least one verified interface theorem",
            )));
        }

        let mut owned_ids = Vec::with_capacity(c.owns.len());
        let mut unique_members = BTreeSet::new();
        let mut opaque_barrier_count = 0u64;
        for sym in &c.owns {
            let cid = ws
                .resolve_id(sym)
                .ok_or_else(|| err(format!("owned symbol `{}` is not present in verified Env", sym)))?;
            let owned = ws
                .env
                .get(cid)
                .ok_or_else(|| err(format!("owned ConstId {} missing from Env", cid)))?;
            if matches!(owned.kind, DeclKindV2::Def { transparent: false, .. })
                && unique_members.insert(cid)
            {
                opaque_barrier_count += 1;
            }
            owned_ids.push(cid);
            unique_members.insert(cid);
        }

        let mut law_ids = Vec::with_capacity(c.laws.len());
        for sym in &c.laws {
            let cid = ws.resolve_id(sym).ok_or_else(|| {
                err(format!(
                    "required interface theorem `{}` is not present in verified Env",
                    sym
                ))
            })?;
            let decl = ws
                .env
                .get(cid)
                .ok_or_else(|| err(format!("required theorem ConstId {} missing from Env", cid)))?;
            if !matches!(decl.kind, DeclKindV2::Theorem { .. }) {
                return Err(err(format!(
                    "required interface law `{}` (ConstId {}) is not a verified Theorem",
                    sym, cid
                )));
            }
            law_ids.push(cid);
            unique_members.insert(cid);
        }

        let mut raw_expanded_nodes = 0u64;
        for &cid in &unique_members {
            raw_expanded_nodes = raw_expanded_nodes
                .saturating_add(count_decl_expanded_nodes(&ws.env, cid, &def_sizes));
        }

        let lev = measure_leverage(&ws.env, &unique_members);
        let is_terminal = lev.uses == 0;
        // Razor 3 (`zeroLeverageAliasNotOptimal`): every site inlines to `<= c_ref = 1` node, so
        // `c_inline <= c_ref` and no number of uses can ever pay for the handle.
        if !is_terminal && lev.inline_cost <= lev.uses {
            return Err(err(format!(
                "zero-leverage alias: {} downstream use(s) inline to {} node(s) in total \
                 (c_inline <= c_ref = 1 per site; zeroLeverageAliasNotOptimal)",
                lev.uses, lev.inline_cost
            )));
        }
        let downstream_coalesced_cost = lev.def_cost.saturating_add(lev.uses);
        let earns_leverage = downstream_coalesced_cost < lev.inline_cost;
        let net_savings = lev.inline_cost.saturating_sub(downstream_coalesced_cost);
        let leverage_ratio_x100 = ratio_x100(lev.inline_cost, downstream_coalesced_cost);
        let coalesced_nodes = 1u64
            .saturating_add(c.owns.len() as u64)
            .saturating_add(c.laws.len() as u64);

        total_def_cost = total_def_cost.saturating_add(lev.def_cost);
        total_downstream_uses = total_downstream_uses.saturating_add(lev.uses);
        total_downstream_inline_cost = total_downstream_inline_cost.saturating_add(lev.inline_cost);
        total_downstream_coalesced_cost =
            total_downstream_coalesced_cost.saturating_add(downstream_coalesced_cost);
        total_net_savings = total_net_savings.saturating_add(net_savings);
        if earns_leverage {
            earning_node_count += 1;
        }
        if is_terminal {
            terminal_node_count += 1;
        }
        total_opaque_barriers = total_opaque_barriers.saturating_add(opaque_barrier_count);

        nodes.push(VerifiedCoalesceNode {
            node_id: c.node_id.clone(),
            zh_handle: c.zh_handle.clone(),
            en_handle: c.en_handle.clone(),
            owned_ids,
            law_ids,
            raw_kernel_nodes: lev.def_cost,
            raw_expanded_nodes,
            coalesced_nodes,
            def_cost: lev.def_cost,
            downstream_uses: lev.uses,
            downstream_inline_cost: lev.inline_cost,
            downstream_coalesced_cost,
            net_savings,
            earns_leverage,
            is_terminal,
            leverage_ratio_x100,
            opaque_barrier_count,
        });
    }

    Ok(CoalescenceReport {
        nodes,
        total_kernel_nodes,
        total_expanded_nodes,
        total_expansion_ratio_x100: ratio_x100(total_expanded_nodes, total_kernel_nodes),
        total_def_cost,
        total_downstream_uses,
        total_downstream_inline_cost,
        total_downstream_coalesced_cost,
        total_net_savings,
        earning_node_count,
        terminal_node_count,
        total_opaque_barriers,
    })
}

/// [`verify_coalescence`] plus the strict `EarnsCoalescence` gate: every non-terminal contract
/// (one that some declaration outside it cites) must earn leverage. Terminal capstones
/// (`downstream_uses == 0`) are admitted and reported as such.
pub fn verify_coalescence_strict(
    ws: &ElaboratedWorkspace,
) -> Result<CoalescenceReport, WenCoreError> {
    let report = verify_coalescence(ws)?;
    if let Some(n) = report
        .nodes
        .iter()
        .find(|n| !n.is_terminal && !n.earns_leverage)
    {
        return Err(WenCoreError::Coalesce {
            node_id: n.node_id.clone(),
            msg: format!(
                "non-terminal contract does not earn leverage: c_def + k = {} >= k * c_inline = {} \
                 (k = {})",
                n.downstream_coalesced_cost, n.downstream_inline_cost, n.downstream_uses
            ),
        });
    }
    Ok(report)
}

/// Format an integer-scaled `x100` ratio as `N.MM` without any floating-point types.
pub fn format_ratio_x100(ratio_x100: u64) -> String {
    format!("{}.{:02}", ratio_x100 / 100, ratio_x100 % 100)
}

