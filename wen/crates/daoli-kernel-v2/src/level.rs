//! Symbolic universe level algebra (`0, succ, max, imax, param`).
//!
//! Complete decision procedure via `{=0, >=1}` branching on parameters occurring in
//! any `IMax` right-hand side, followed by exact symbolic offset comparison
//! `{const_offset} ∪ {Param(p) + k_p}`.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::error::KernelErrorV2;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
    Param(u32),
}

impl Level {
    pub fn zero() -> Self {
        Self::Zero
    }

    pub fn one() -> Self {
        Self::Succ(Box::new(Self::Zero))
    }

    pub fn succ(l: Level) -> Self {
        Self::Succ(Box::new(l))
    }

    pub fn max(a: Level, b: Level) -> Self {
        Self::Max(Box::new(a), Box::new(b))
    }

    pub fn imax(a: Level, b: Level) -> Self {
        Self::IMax(Box::new(a), Box::new(b))
    }

    pub fn param(p: u32) -> Self {
        Self::Param(p)
    }

    pub fn check_scope(&self, param_count: u32, budget: &mut KernelBudget) -> Result<(), KernelErrorV2> {
        let mut stack: Vec<(&Level, u32)> = vec![(self, 0)];
        while let Some((node, depth)) = stack.pop() {
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            match node {
                Level::Zero => {}
                Level::Param(p) => {
                    if *p >= param_count {
                        return Err(KernelErrorV2::LevelParamOutOfScope {
                            param: *p,
                            scope: param_count,
                        });
                    }
                }
                Level::Succ(inner) => stack.push((inner, depth + 1)),
                Level::Max(a, b) | Level::IMax(a, b) => {
                    stack.push((b, depth + 1));
                    stack.push((a, depth + 1));
                }
            }
        }
        Ok(())
    }

    /// Replace every `Param(p)` by `args[p]`. The budget is charged for the result as built:
    /// each argument is walked at the depth where it will sit before it is cloned, so both
    /// its size and its depth count.
    pub fn subst(&self, args: &[Level], budget: &mut KernelBudget) -> Result<Level, KernelErrorV2> {
        enum Frame<'a> {
            Visit(&'a Level, u32),
            BuildSucc,
            BuildMax,
            BuildIMax,
        }
        let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(self, 0)];
        let mut vals: Vec<Level> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Visit(node, depth) => {
                    budget.check_depth(depth)?;
                    budget.charge_traversal()?;
                    match node {
                        Level::Zero => vals.push(Level::Zero),
                        Level::Param(p) => {
                            let rep = args.get(*p as usize).ok_or(
                                KernelErrorV2::LevelParamOutOfScope {
                                    param: *p,
                                    scope: args.len() as u32,
                                },
                            )?;
                            charge_copy(rep, depth, budget)?;
                            vals.push(rep.clone());
                        }
                        Level::Succ(inner) => {
                            stack.push(Frame::BuildSucc);
                            stack.push(Frame::Visit(inner, depth + 1));
                        }
                        Level::Max(a, b) => {
                            stack.push(Frame::BuildMax);
                            stack.push(Frame::Visit(b, depth + 1));
                            stack.push(Frame::Visit(a, depth + 1));
                        }
                        Level::IMax(a, b) => {
                            stack.push(Frame::BuildIMax);
                            stack.push(Frame::Visit(b, depth + 1));
                            stack.push(Frame::Visit(a, depth + 1));
                        }
                    }
                }
                Frame::BuildSucc => {
                    let v = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Level::Succ(Box::new(v)));
                }
                Frame::BuildMax => {
                    let vb = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let va = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Level::Max(Box::new(va), Box::new(vb)));
                }
                Frame::BuildIMax => {
                    let vb = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    let va = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                    vals.push(Level::IMax(Box::new(va), Box::new(vb)));
                }
            }
        }
        vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)
    }

    pub fn collect_params(
        &self,
        out: &mut BTreeSet<u32>,
        budget: &mut KernelBudget,
    ) -> Result<(), KernelErrorV2> {
        let mut stack: Vec<(&Level, u32)> = vec![(self, 0)];
        while let Some((node, depth)) = stack.pop() {
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            match node {
                Level::Zero => {}
                Level::Param(p) => {
                    out.insert(*p);
                }
                Level::Succ(inner) => stack.push((inner, depth + 1)),
                Level::Max(a, b) | Level::IMax(a, b) => {
                    stack.push((b, depth + 1));
                    stack.push((a, depth + 1));
                }
            }
        }
        Ok(())
    }
}

/// Pay for cloning `rep` at `depth`. Its root was already charged as the `Param` it replaces.
fn charge_copy(rep: &Level, depth: u32, budget: &mut KernelBudget) -> Result<(), KernelErrorV2> {
    let mut stack: Vec<(&Level, u32)> = vec![(rep, depth)];
    let mut root = true;
    while let Some((node, d)) = stack.pop() {
        budget.check_depth(d)?;
        if !root {
            budget.charge_traversal()?;
        }
        root = false;
        match node {
            Level::Zero | Level::Param(_) => {}
            Level::Succ(inner) => stack.push((inner, d + 1)),
            Level::Max(a, b) | Level::IMax(a, b) => {
                stack.push((b, d + 1));
                stack.push((a, d + 1));
            }
        }
    }
    Ok(())
}

/// Symbolic normal form inside a single `{=0, >=1}` branch:
/// represents `max(const_offset, max_{(p, k) in params} (v(p) + k))` over free `v(p) in N`.
#[derive(Clone, Debug, Eq, PartialEq)]
struct NormLevel {
    const_offset: u64,
    params: BTreeMap<u32, u64>,
}

impl NormLevel {
    fn zero() -> Self {
        Self {
            const_offset: 0,
            params: BTreeMap::new(),
        }
    }

    fn constant(c: u64) -> Self {
        Self {
            const_offset: c,
            params: BTreeMap::new(),
        }
    }

    fn param(p: u32, offset: u64) -> Self {
        let mut params = BTreeMap::new();
        params.insert(p, offset);
        Self {
            const_offset: offset,
            params,
        }
    }

    fn is_zero(&self) -> bool {
        self.const_offset == 0 && self.params.is_empty()
    }

    fn is_pos(&self) -> bool {
        self.const_offset >= 1
    }

    fn succ(mut self) -> Self {
        self.const_offset = self.const_offset.saturating_add(1);
        for val in self.params.values_mut() {
            *val = val.saturating_add(1);
        }
        self
    }

    fn max(mut self, other: Self) -> Self {
        if other.const_offset > self.const_offset {
            self.const_offset = other.const_offset;
        }
        for (p, k) in other.params {
            self.params
                .entry(p)
                .and_modify(|cur| {
                    if k > *cur {
                        *cur = k;
                    }
                })
                .or_insert(k);
        }
        self
    }

    /// Exact symbolic `self <= other` for all free assignments `v(p) in N`.
    fn leq(&self, other: &Self) -> bool {
        if self.const_offset > other.const_offset {
            return false;
        }
        for (&p, &k) in &self.params {
            match other.params.get(&p) {
                Some(&ok) if k <= ok => {}
                _ => return false,
            }
        }
        true
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum ParamAssign {
    Zero,
    Pos, // represents `p' + 1` with fresh free `p' in N`
}

fn collect_imax_rhs_params(
    l: &Level,
    out: &mut BTreeSet<u32>,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    let mut stack: Vec<(&Level, u32)> = vec![(l, 0)];
    while let Some((node, depth)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            Level::Zero | Level::Param(_) => {}
            Level::Succ(inner) => stack.push((inner, depth + 1)),
            Level::Max(a, b) => {
                stack.push((b, depth + 1));
                stack.push((a, depth + 1));
            }
            Level::IMax(a, b) => {
                b.collect_params(out, budget)?;
                stack.push((b, depth + 1));
                stack.push((a, depth + 1));
            }
        }
    }
    Ok(())
}

fn eval_branch(
    l: &Level,
    assign: &BTreeMap<u32, ParamAssign>,
    budget: &mut KernelBudget,
) -> Result<NormLevel, KernelErrorV2> {
    enum Frame<'a> {
        Visit(&'a Level, u32),
        BuildSucc,
        BuildMax,
        BuildIMax,
    }
    let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(l, 0)];
    let mut vals: Vec<NormLevel> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(node, depth) => {
                budget.check_depth(depth)?;
                budget.charge_traversal()?;
                match node {
                    Level::Zero => vals.push(NormLevel::zero()),
                    Level::Param(p) => match assign.get(p) {
                        Some(ParamAssign::Zero) => vals.push(NormLevel::zero()),
                        Some(ParamAssign::Pos) => vals.push(NormLevel::param(*p, 1)),
                        None => vals.push(NormLevel::param(*p, 0)),
                    },
                    Level::Succ(inner) => {
                        stack.push(Frame::BuildSucc);
                        stack.push(Frame::Visit(inner, depth + 1));
                    }
                    Level::Max(a, b) => {
                        stack.push(Frame::BuildMax);
                        stack.push(Frame::Visit(b, depth + 1));
                        stack.push(Frame::Visit(a, depth + 1));
                    }
                    Level::IMax(a, b) => {
                        stack.push(Frame::BuildIMax);
                        stack.push(Frame::Visit(b, depth + 1));
                        stack.push(Frame::Visit(a, depth + 1));
                    }
                }
            }
            Frame::BuildSucc => {
                let v = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                vals.push(v.succ());
            }
            Frame::BuildMax => {
                let vb = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                let va = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                vals.push(va.max(vb));
            }
            Frame::BuildIMax => {
                let vb = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                let va = vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)?;
                if vb.is_zero() {
                    vals.push(NormLevel::zero());
                } else if vb.is_pos() {
                    vals.push(va.max(vb));
                } else {
                    // Since every param in b was branched, vb is either zero or pos.
                    vals.push(va.max(vb));
                }
            }
        }
    }
    vals.pop().ok_or(KernelErrorV2::BudgetDepthExceeded)
}

fn forall_branches<F>(
    branch_params: &[u32],
    budget: &mut KernelBudget,
    mut pred: F,
) -> Result<bool, KernelErrorV2>
where
    F: FnMut(&BTreeMap<u32, ParamAssign>, &mut KernelBudget) -> Result<bool, KernelErrorV2>,
{
    let mut assign = BTreeMap::new();
    let mut stack: Vec<(usize, Option<(u32, ParamAssign)>)> = vec![(0, None)];
    while let Some((idx, set_entry)) = stack.pop() {
        if let Some((p, val)) = set_entry {
            assign.insert(p, val);
        }
        if idx == branch_params.len() {
            budget.charge_level_branch()?;
            if !pred(&assign, budget)? {
                return Ok(false);
            }
        } else {
            let p = branch_params[idx];
            stack.push((idx + 1, Some((p, ParamAssign::Pos))));
            stack.push((idx + 1, Some((p, ParamAssign::Zero))));
        }
    }
    Ok(true)
}

/// Exact decision procedure for `a <= b` under all universe parameter valuations.
pub fn level_leq(a: &Level, b: &Level, budget: &mut KernelBudget) -> Result<bool, KernelErrorV2> {
    let mut params = BTreeSet::new();
    collect_imax_rhs_params(a, &mut params, budget)?;
    collect_imax_rhs_params(b, &mut params, budget)?;
    let branch_params: Vec<u32> = params.into_iter().collect();
    forall_branches(&branch_params, budget, |assign, bgt| {
        let na = eval_branch(a, assign, bgt)?;
        let nb = eval_branch(b, assign, bgt)?;
        Ok(na.leq(&nb))
    })
}

/// Exact decision procedure for `a == b` under all universe parameter valuations.
pub fn level_eq(a: &Level, b: &Level, budget: &mut KernelBudget) -> Result<bool, KernelErrorV2> {
    if a == b {
        return Ok(true);
    }
    let mut params = BTreeSet::new();
    collect_imax_rhs_params(a, &mut params, budget)?;
    collect_imax_rhs_params(b, &mut params, budget)?;
    let branch_params: Vec<u32> = params.into_iter().collect();
    forall_branches(&branch_params, budget, |assign, bgt| {
        let na = eval_branch(a, assign, bgt)?;
        let nb = eval_branch(b, assign, bgt)?;
        Ok(na.leq(&nb) && nb.leq(&na))
    })
}

/// True iff `l == 0` under EVERY parameter valuation.
pub fn level_is_always_zero(l: &Level, budget: &mut KernelBudget) -> Result<bool, KernelErrorV2> {
    level_eq(l, &Level::Zero, budget)
}

/// True iff there exists some parameter valuation where `l == 0`.
pub fn level_can_be_zero(l: &Level, budget: &mut KernelBudget) -> Result<bool, KernelErrorV2> {
    let mut params = BTreeSet::new();
    l.collect_params(&mut params, budget)?;
    let mut assign = BTreeMap::new();
    for p in params {
        assign.insert(p, ParamAssign::Zero);
    }
    let norm = eval_branch(l, &assign, budget)?;
    Ok(norm.is_zero())
}

/// Verify universe level constraints `[(u_i, rhs_i)]` (meaning `u_i <= rhs_i`) have no
/// strict self-cycle `u < u` via positive offsets.
pub fn check_constraints_acyclic(
    constraints: &[(u32, Level)],
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    // Build weighted directed graph: `param -> target` with weight `k` if `param <= target + k`.
    // Reject any direct strict self-inequality `Param(p) < Param(p)` (e.g. `p <= succ(p)` is fine,
    // `succ(p) <= p` is impossible; constraints are `Param(p) <= rhs`, so check cycle consistency
    // by disallowing explicit cycles `u_1 -> u_2 -> ... -> u_1` in constraint dependencies).
    let mut adj: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for (p, rhs) in constraints {
        let mut deps = BTreeSet::new();
        rhs.collect_params(&mut deps, budget)?;
        let entry = adj.entry(*p).or_default();
        for d in deps {
            if d == *p {
                // `p <= rhs(p)` is safe only if `rhs` does not drop below `p`, which is always
                // true for monotone levels; skip trivial self-edge.
                continue;
            }
            entry.insert(d);
        }
    }
    // Standard 3-color DFS cycle check on explicit inter-parameter constraints.
    let mut state: BTreeMap<u32, u8> = BTreeMap::new(); // 0=unvisited, 1=visiting, 2=done
    let keys: Vec<u32> = adj.keys().copied().collect();
    for start in keys {
        if state.get(&start).copied().unwrap_or(0) != 0 {
            continue;
        }
        let mut stack: Vec<(u32, bool)> = vec![(start, false)];
        while let Some((u, exiting)) = stack.pop() {
            budget.charge_traversal()?;
            if exiting {
                state.insert(u, 2);
                continue;
            }
            match state.get(&u).copied().unwrap_or(0) {
                2 => continue,
                1 => return Err(KernelErrorV2::LevelConstraintCycle),
                _ => {}
            }
            state.insert(u, 1);
            stack.push((u, true));
            if let Some(neighbors) = adj.get(&u) {
                for &v in neighbors {
                    match state.get(&v).copied().unwrap_or(0) {
                        1 => return Err(KernelErrorV2::LevelConstraintCycle),
                        0 => stack.push((v, false)),
                        _ => {}
                    }
                }
            }
        }
    }
    Ok(())
}

/// Helper: constant offset constructor `Level::Zero` wrapped `n` times in `Succ`.
pub fn level_from_nat(n: u32) -> Level {
    let mut acc = Level::Zero;
    for _ in 0..n {
        acc = Level::succ(acc);
    }
    acc
}

/// Expose constant helper for tests.
#[allow(dead_code)]
fn _keep_constant_used() -> NormLevel {
    NormLevel::constant(0)
}
