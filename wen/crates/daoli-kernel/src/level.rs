//! Symbolic universe level algebra (DESIGN.md §1.1, K-ATK-1 & K-ATK-10).
//!
//! Complete decision procedure for `(0, succ, max, imax, param)` via `{=0, >=1}`
//! branching on parameters occurring inside any `IMax` right-hand side, followed
//! by exact symbolic offset comparison `{const_offset} U {Param(p) + k_p}`.
//! All traversals are strictly iterative under `KernelBudget`.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::error::KernelError;
use crate::term::push_pending;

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

    /// Check all universe parameters are in `[0, param_count)` iteratively.
    pub fn check_scope(&self, param_count: u32, budget: &mut KernelBudget) -> Result<(), KernelError> {
        let mut stack: Vec<(&Level, u32)> = vec![(self, 0)];
        while let Some((node, depth)) = stack.pop() {
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            match node {
                Level::Zero => {}
                Level::Param(p) => {
                    if *p >= param_count {
                        return Err(KernelError::LevelParamOutOfScope {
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

    /// Iterative substitution of universe parameters `Param(p) -> args[p]`.
    pub fn subst(&self, args: &[Level], budget: &mut KernelBudget) -> Result<Level, KernelError> {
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
                            let idx = *p as usize;
                            let rep = args.get(idx).ok_or(KernelError::LevelParamOutOfScope {
                                param: *p,
                                scope: args.len() as u32,
                            })?;
                            budget.charge_alloc(32)?;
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
                    let v = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(24)?;
                    vals.push(Level::Succ(Box::new(v)));
                }
                Frame::BuildMax => {
                    let vb = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let va = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(32)?;
                    vals.push(Level::Max(Box::new(va), Box::new(vb)));
                }
                Frame::BuildIMax => {
                    let vb = vals.pop().ok_or(KernelError::LimitDepth)?;
                    let va = vals.pop().ok_or(KernelError::LimitDepth)?;
                    budget.charge_alloc(32)?;
                    vals.push(Level::IMax(Box::new(va), Box::new(vb)));
                }
            }
        }
        vals.pop().ok_or(KernelError::LimitDepth)
    }

    /// Collect all parameters appearing anywhere in `self`.
    pub fn collect_params(&self, out: &mut BTreeSet<u32>, budget: &mut KernelBudget) -> Result<(), KernelError> {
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

    fn param(p: u32, offset: u64) -> Self {
        let mut params = BTreeMap::new();
        params.insert(p, offset);
        Self {
            const_offset: 0,
            params,
        }
    }

    fn succ(mut self) -> Result<Self, KernelError> {
        self.const_offset = self
            .const_offset
            .checked_add(1)
            .ok_or(KernelError::LevelOverflow)?;
        for v in self.params.values_mut() {
            *v = v.checked_add(1).ok_or(KernelError::LevelOverflow)?;
        }
        Ok(self)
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

    fn min_value(&self) -> u64 {
        let mut m = self.const_offset;
        for &k in self.params.values() {
            if k > m {
                m = k;
            }
        }
        m
    }

    fn is_always_zero(&self) -> bool {
        self.const_offset == 0 && self.params.is_empty()
    }

    fn is_always_positive(&self) -> bool {
        self.min_value() >= 1
    }

    /// Exact algebraic criterion: `(forall v : Param -> N, self(v) <= rhs(v))` iff:
    /// 1. `self.const_offset <= rhs.min_value()`, AND
    /// 2. `forall (p, k) in self.params, exists m, (p, m) in rhs.params && k <= m`.
    fn leq(&self, rhs: &Self) -> bool {
        if self.const_offset > rhs.min_value() {
            return false;
        }
        for (p, &k) in &self.params {
            match rhs.params.get(p) {
                Some(&m) if k <= m => {}
                _ => return false,
            }
        }
        true
    }
}

fn collect_imax_rhs_params(
    root: &Level,
    out: &mut BTreeSet<u32>,
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    let mut stack: Vec<(&Level, u32, bool)> = vec![(root, 0, false)];
    while let Some((node, depth, in_rhs)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            Level::Zero => {}
            Level::Param(p) => {
                if in_rhs {
                    out.insert(*p);
                }
            }
            Level::Succ(inner) => stack.push((inner, depth + 1, in_rhs)),
            Level::Max(a, b) => {
                stack.push((b, depth + 1, in_rhs));
                stack.push((a, depth + 1, in_rhs));
            }
            Level::IMax(a, b) => {
                stack.push((b, depth + 1, true));
                stack.push((a, depth + 1, in_rhs));
            }
        }
    }
    Ok(())
}

/// Evaluate `root` to a `NormLevel` under branch `mask` for `branch_params`:
/// bit `i == 0` => `Param(p) = 0`; bit `i == 1` => `Param(p) = p' + 1` (arbitrary `>= 1`).
fn eval_branch(
    root: &Level,
    branch_params: &[u32],
    mask: u64,
    budget: &mut KernelBudget,
) -> Result<NormLevel, KernelError> {
    enum Frame<'a> {
        Visit(&'a Level, u32),
        BuildSucc,
        BuildMax,
        BuildIMax,
    }
    let mut stack: Vec<Frame<'_>> = vec![Frame::Visit(root, 0)];
    let mut vals: Vec<NormLevel> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(node, depth) => {
                budget.check_depth(depth)?;
                budget.charge_traversal()?;
                match node {
                    Level::Zero => vals.push(NormLevel::zero()),
                    Level::Param(p) => {
                        if let Ok(pos) = branch_params.binary_search(p) {
                            if (mask >> pos) & 1 == 0 {
                                vals.push(NormLevel::zero());
                            } else {
                                vals.push(NormLevel::param(*p, 1));
                            }
                        } else {
                            vals.push(NormLevel::param(*p, 0));
                        }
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
                let v = vals.pop().ok_or(KernelError::LimitDepth)?;
                vals.push(v.succ()?);
            }
            Frame::BuildMax => {
                let vb = vals.pop().ok_or(KernelError::LimitDepth)?;
                let va = vals.pop().ok_or(KernelError::LimitDepth)?;
                vals.push(va.max(vb));
            }
            Frame::BuildIMax => {
                let vb = vals.pop().ok_or(KernelError::LimitDepth)?;
                let va = vals.pop().ok_or(KernelError::LimitDepth)?;
                if vb.is_always_zero() {
                    vals.push(NormLevel::zero());
                } else {
                    debug_assert!(vb.is_always_positive());
                    vals.push(va.max(vb));
                }
            }
        }
    }
    vals.pop().ok_or(KernelError::LimitDepth)
}

fn prepare_branch_params(
    a: &Level,
    b: Option<&Level>,
    budget: &mut KernelBudget,
) -> Result<Vec<u32>, KernelError> {
    let mut set = BTreeSet::new();
    collect_imax_rhs_params(a, &mut set, budget)?;
    if let Some(b_lvl) = b {
        collect_imax_rhs_params(b_lvl, &mut set, budget)?;
    }
    let vec: Vec<u32> = set.into_iter().collect();
    if vec.len() >= 63 {
        return Err(KernelError::LimitLevelBranch);
    }
    Ok(vec)
}

/// Complete check: `forall v, a(v) <= b(v)`.
pub fn level_leq(a: &Level, b: &Level, budget: &mut KernelBudget) -> Result<bool, KernelError> {
    compare_branches(a, b, false, budget)
}

/// Iterative syntactic equality fast-path (sound by reflexivity).
pub(crate) fn level_structurally_eq(
    mut a: &Level,
    mut b: &Level,
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    let mut stack: Vec<(&Level, &Level, u32)> = Vec::new();
    let mut depth = 0u32;
    loop {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match (a, b) {
            (Level::Zero, Level::Zero) => {}
            (Level::Param(p1), Level::Param(p2)) if p1 == p2 => {}
            (Level::Succ(l), Level::Succ(r)) => {
                a = l;
                b = r;
                depth += 1;
                continue;
            }
            (Level::Max(a1, b1), Level::Max(a2, b2))
            | (Level::IMax(a1, b1), Level::IMax(a2, b2)) => {
                push_pending(&mut stack, (b1.as_ref(), b2.as_ref(), depth + 1), budget)?;
                a = a1;
                b = a2;
                depth += 1;
                continue;
            }
            _ => return Ok(false),
        }
        match stack.pop() {
            Some((na, nb, nd)) => {
                a = na;
                b = nb;
                depth = nd;
            }
            None => return Ok(true),
        }
    }
}

/// Complete check: `forall v, a(v) == b(v)`.
pub fn level_eq(a: &Level, b: &Level, budget: &mut KernelBudget) -> Result<bool, KernelError> {
    if matches!((a, b), (Level::Zero, Level::Succ(_)) | (Level::Succ(_), Level::Zero)) {
        budget.charge_traversal()?;
        return Ok(false);
    }
    if level_structurally_eq(a, b, budget)? {
        return Ok(true);
    }
    compare_branches(a, b, true, budget)
}

fn compare_branches(
    a: &Level,
    b: &Level,
    equality: bool,
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    let params = prepare_branch_params(a, Some(b), budget)?;
    let count = 1u64 << params.len();
    for mask in 0..count {
        if mask > 0 {
            budget.charge_level_branch()?;
        }
        let na = eval_branch(a, &params, mask, budget)?;
        let nb = eval_branch(b, &params, mask, budget)?;
        if !na.leq(&nb) || (equality && !nb.leq(&na)) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Returns true iff there exists some valuation `v : Param -> N` where `l(v) == 0`.
/// Used to enforce Lean 4 `Prop` subsingleton elimination whenever an inductive's
/// result universe can specialize to `Sort 0` (DESIGN.md §1.4, K-ATK-3).
pub fn level_can_be_zero(l: &Level, budget: &mut KernelBudget) -> Result<bool, KernelError> {
    let params = prepare_branch_params(l, None, budget)?;
    let count = 1u64 << params.len();
    for mask in 0..count {
        if mask > 0 {
            budget.charge_level_branch()?;
        }
        let nl = eval_branch(l, &params, mask, budget)?;
        if nl.min_value() == 0 {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Returns true iff `forall v, l(v) == 0` (strictly `Prop`).
pub fn level_is_always_zero(l: &Level, budget: &mut KernelBudget) -> Result<bool, KernelError> {
    level_eq(l, &Level::Zero, budget)
}

/// Reject any cyclic universe parameter constraint `u = ... u ...` (e.g., `u = succ u`,
/// `u = v /\ v = succ u`), per DESIGN.md §1.1 & K-ATK-1.
pub fn check_constraints_acyclic(
    constraints: &[(u32, Level)],
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    let mut adj: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for (lhs, rhs) in constraints {
        let mut deps = BTreeSet::new();
        rhs.collect_params(&mut deps, budget)?;
        adj.entry(*lhs).or_default().extend(deps);
    }
    // Iterative 3-color cycle detection (0 = unvisited, 1 = on stack, 2 = done)
    let mut color: BTreeMap<u32, u8> = BTreeMap::new();
    let roots: Vec<u32> = adj.keys().copied().collect();
    for root in roots {
        if *color.get(&root).unwrap_or(&0) != 0 {
            continue;
        }
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        while let Some((node, exiting)) = stack.pop() {
            budget.charge_traversal()?;
            if exiting {
                color.insert(node, 2);
                continue;
            }
            match *color.get(&node).unwrap_or(&0) {
                2 => continue,
                1 => return Err(KernelError::LevelCycle),
                _ => {
                    color.insert(node, 1);
                    stack.push((node, true));
                    if let Some(neighbors) = adj.get(&node) {
                        for &n in neighbors {
                            match *color.get(&n).unwrap_or(&0) {
                                1 => return Err(KernelError::LevelCycle),
                                0 => stack.push((n, false)),
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}
