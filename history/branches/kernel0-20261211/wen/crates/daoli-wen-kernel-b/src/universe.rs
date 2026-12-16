use std::collections::{BTreeMap, BTreeSet};
use crate::syntax::Level;
use crate::wire::{Reason, Result};

#[derive(Debug)]
pub(crate) struct Fuel(pub u64);
impl Fuel {
    pub fn step(&mut self) -> Result<()> {
        self.0 = self.0.checked_sub(1).ok_or(Reason::Fuel)?;
        Ok(())
    }
}

pub const LEVEL_DEPTH: usize = 1024;
pub const GUARD_LIMIT: usize = 12;
pub const LEVEL_NODES: usize = 32768;

/// Validate one computed level and return its number of tree nodes.
pub fn validate(level: &Level, fuel: &mut Fuel) -> Result<usize> {
    let mut stack = vec![(level, 1)];
    let mut count = 0;
    while let Some((l, d)) = stack.pop() {
        fuel.step()?;
        count += 1;
        if d > LEVEL_DEPTH || count > LEVEL_NODES { return Err(Reason::Limit); }
        match l {
            Level::Succ(x) => stack.push((x, d + 1)),
            Level::Max(x, y) | Level::IMax(x, y) => {
                stack.push((x, d + 1));
                stack.push((y, d + 1));
            }
            _ => {}
        }
    }
    Ok(count)
}

pub fn instantiate(l: &Level, args: &[Level], fuel: &mut Fuel) -> Result<Level> {
    fn copy(l: &Level, args: Option<&[Level]>, depth: usize, left: &mut usize, fuel: &mut Fuel) -> Result<Level> {
        fuel.step()?;
        if let (Level::Param(i), Some(values)) = (l, args) {
            // The argument belongs to the caller's universe context.
            return copy(values.get(*i as usize).ok_or(Reason::LevelCount)?, None, depth, left, fuel);
        }
        if depth > LEVEL_DEPTH || *left == 0 { return Err(Reason::Limit); }
        *left -= 1;
        let mut child = |x| copy(x, args, depth + 1, left, fuel).map(Box::new);
        Ok(match l {
            Level::Zero => Level::Zero,
            Level::Param(i) => Level::Param(*i),
            Level::Succ(x) => Level::Succ(child(x)?),
            Level::Max(x, y) => Level::Max(child(x)?, child(y)?),
            Level::IMax(x, y) => Level::IMax(child(x)?, child(y)?),
        })
    }
    let mut left = LEVEL_NODES;
    copy(l, Some(args), 1, &mut left, fuel)
}

/// Positivity is monotone; evaluating at all zero gives "always positive",
/// evaluating at all positive gives "can be positive".
fn positive(l: &Level, param: &impl Fn(u32) -> bool, fuel: &mut Fuel) -> Result<bool> {
    fuel.step()?;
    Ok(match l {
        Level::Zero => false,
        Level::Succ(_) => true,
        Level::Param(i) => param(*i),
        Level::Max(x, y) => positive(x, param, fuel)? || positive(y, param, fuel)?,
        Level::IMax(_, y) => positive(y, param, fuel)?,
    })
}

pub fn always_positive(l: &Level, fuel: &mut Fuel) -> Result<bool> { positive(l, &|_| false, fuel) }
pub fn always_zero(l: &Level, fuel: &mut Fuel) -> Result<bool> { Ok(!positive(l, &|_| true, fuel)?) }

fn guards(l: &Level, set: &mut BTreeSet<u32>, fuel: &mut Fuel) -> Result<()> {
    fn dependencies(l: &Level, set: &mut BTreeSet<u32>, fuel: &mut Fuel) -> Result<()> {
        fuel.step()?;
        if always_positive(l,fuel)? { return Ok(()); }
        match l {
            Level::Param(i) => { set.insert(*i); }
            Level::Max(x, y) => { dependencies(x,set,fuel)?; dependencies(y,set,fuel)?; }
            Level::IMax(_, y) => dependencies(y,set,fuel)?,
            _ => {}
        }
        Ok(())
    }
    fuel.step()?;
    match l {
        Level::Succ(x) => guards(x,set,fuel)?,
        Level::Max(x, y) => { guards(x,set,fuel)?; guards(y,set,fuel)?; }
        Level::IMax(x, y) => {
            if always_zero(y,fuel)? { return Ok(()); }
            dependencies(y,set,fuel)?;
            guards(x,set,fuel)?;
            guards(y,set,fuel)?;
        }
        _ => {}
    }
    Ok(())
}

fn same_syntax(a: &Level, b: &Level, fuel: &mut Fuel) -> Result<bool> {
    use Level::*;
    fuel.step()?;
    Ok(match (a,b) {
        (Zero,Zero) => true,
        (Param(i),Param(j)) => i == j,
        (Succ(x),Succ(y)) => same_syntax(x,y,fuel)?,
        (Max(x,y),Max(u,v)) | (IMax(x,y),IMax(u,v)) =>
            same_syntax(x,u,fuel)? && same_syntax(y,v,fuel)?,
        _ => false,
    })
}

// In a zero/positive case each imax is decided. The remaining maximum consists
// of a constant and terms (parameter + offset). Parameters still range without
// upper bound, so only the same parameter can dominate a variable term.
#[derive(Default)]
struct Maximum { constant: u32, offsets: BTreeMap<u32, u32> }

impl Maximum {
    fn collect(&mut self, l: &Level, offset: u32, cases: &BTreeMap<u32, bool>, fuel: &mut Fuel) -> Result<()> {
        fuel.step()?;
        match l {
            Level::Zero => self.constant = self.constant.max(offset),
            Level::Param(i) if cases.get(i) == Some(&false) => self.constant = self.constant.max(offset),
            Level::Param(i) => {
                let old = self.offsets.entry(*i).or_default();
                *old = (*old).max(offset);
            }
            Level::Succ(x) => self.collect(x, offset + 1, cases, fuel)?,
            Level::IMax(_, y) if !positive(y, &|i| cases.get(&i).copied().unwrap_or(false),fuel)? =>
                self.constant = self.constant.max(offset),
            Level::Max(x, y) | Level::IMax(x, y) => {
                self.collect(x, offset, cases, fuel)?;
                self.collect(y, offset, cases, fuel)?;
            }
        }
        Ok(())
    }
}

pub fn leq(a: &Level, b: &Level, fuel: &mut Fuel) -> Result<bool> {
    fuel.step()?;
    if same_syntax(a,b,fuel)? || always_zero(a,fuel)? { return Ok(true); }
    let mut params = BTreeSet::new();
    guards(a, &mut params,fuel)?;
    guards(b, &mut params,fuel)?;
    if params.len() > GUARD_LIMIT { return Err(Reason::Limit); }
    for bits in 0..(1u32 << params.len()) {
        fuel.step()?;
        let cases: BTreeMap<_, _> = params.iter().enumerate().map(|(i, &p)| (p, bits & (1 << i) != 0)).collect();
        let mut left = Maximum::default();
        let mut right = Maximum::default();
        left.collect(a, 0, &cases, fuel)?;
        right.collect(b, 0, &cases, fuel)?;
        let minimum = right.offsets.iter().fold(right.constant, |m, (p, k)| {
            m.max(k + u32::from(cases.get(p) == Some(&true)))
        });
        if left.constant > minimum || left.offsets.iter().any(|(p, k)| right.offsets.get(p).is_none_or(|v| v < k)) {
            return Ok(false);
        }
    }
    Ok(true)
}

pub fn equal(a: &Level, b: &Level, fuel: &mut Fuel) -> Result<bool> {
    Ok(leq(a, b, fuel)? && leq(b, a, fuel)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use Level::*;

    fn value(l: &Level, params: &[u32]) -> u32 {
        match l {
            Zero => 0,
            Param(i) => params[*i as usize],
            Succ(x) => 1 + value(x, params),
            Max(x,y) => value(x, params).max(value(y, params)),
            IMax(x,y) => match value(y,params) { 0 => 0, n => n.max(value(x,params)) },
        }
    }

    #[test]
    fn universal_order_with_conditional_and_unbounded_variables() {
        let base = [Zero,Param(0),Param(1),Succ(Box::new(Param(0))),Succ(Box::new(Zero))];
        let mut terms = base.to_vec();
        for a in &base {
            for b in &base {
                terms.push(Max(Box::new(a.clone()),Box::new(b.clone())));
                terms.push(IMax(Box::new(a.clone()),Box::new(b.clone())));
            }
        }
        let guard = IMax(Box::new(Param(0)),Box::new(Param(1)));
        terms.push(IMax(Box::new(Succ(Box::new(guard.clone()))),Box::new(guard)));
        let mut fuel = Fuel(u64::MAX);
        for a in &terms {
            for b in &terms {
                let expected = (0..=5).all(|x| (0..=5).all(|y| value(a,&[x,y]) <= value(b,&[x,y])));
                assert_eq!(leq(a,b,&mut fuel).unwrap(),expected,"{a:?} <= {b:?}");
            }
        }
        let mut high = Zero;
        for _ in 0..100 { high = Succ(Box::new(high)); }
        assert!(!leq(&Param(0),&high,&mut fuel).unwrap());
        assert!(!leq(&high,&Param(0),&mut fuel).unwrap());
    }
}

#[cfg(test)]
#[test]
fn review_large_level_comparison_exhausts_small_fuel() {
    let mut a = Level::Param(0);
    for _ in 0..96 { a = Level::IMax(Box::new(Level::Param(1)),Box::new(a)); }
    assert_eq!(leq(&a,&Level::Param(0),&mut Fuel(12)),Err(Reason::Fuel));
}

#[cfg(test)]
#[test]
fn validation_and_instantiation_meter_each_node() {
    let mut level = Level::Param(0);
    for _ in 0..60 { level = Level::Succ(Box::new(level)); }
    let mut fuel = Fuel(60);
    assert_eq!(validate(&level, &mut fuel),Err(Reason::Fuel));
    assert_eq!(fuel.0,0);
    let mut fuel = Fuel(60);
    assert_eq!(instantiate(&Level::Param(0), &[level], &mut fuel),Err(Reason::Fuel));
    assert_eq!(fuel.0,0);
}
