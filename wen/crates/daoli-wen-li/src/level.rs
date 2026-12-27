//! Universe levels (`0, succ, max, imax, param`) and their exact decision procedure.
//!
//! Same algebra as `daoli-kernel-v2` and Lean 4: `imax a b = 0` when `b = 0`,
//! else `max a b`. Comparison branches every parameter that occurs on the right
//! of some `imax` over `{= 0, ≥ 1}`, then compares the symbolic normal forms
//! `max(c, p₁ + k₁, …)` exactly. There are no level constraints.

use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use daoli_wen_ti::Fuel;

use crate::LiError;

/// Deepest level tree the law accepts (also bounds every recursion below).
pub const MAX_LEVEL_DEPTH: u32 = 256;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
    Param(u16),
}

impl Level {
    pub fn succ(l: Level) -> Level {
        Level::Succ(Box::new(l))
    }
    pub fn max(a: Level, b: Level) -> Level {
        Level::Max(Box::new(a), Box::new(b))
    }
    pub fn imax(a: Level, b: Level) -> Level {
        Level::IMax(Box::new(a), Box::new(b))
    }
    pub fn one() -> Level {
        Level::succ(Level::Zero)
    }

    /// `true` iff the tree is at most `cap` deep (recursion stops at `cap`).
    pub fn depth_within(&self, cap: u32) -> bool {
        if cap == 0 {
            return false;
        }
        match self {
            Level::Zero | Level::Param(_) => true,
            Level::Succ(a) => a.depth_within(cap - 1),
            Level::Max(a, b) | Level::IMax(a, b) => a.depth_within(cap - 1) && b.depth_within(cap - 1),
        }
    }

    /// Highest parameter index occurring in the level.
    pub fn max_param(&self) -> Option<u16> {
        match self {
            Level::Zero => None,
            Level::Param(p) => Some(*p),
            Level::Succ(a) => a.max_param(),
            Level::Max(a, b) | Level::IMax(a, b) => a.max_param().max(b.max_param()),
        }
    }

    /// Canonical, prefix-free bytes: a tag, then children or the little-endian index.
    pub fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Level::Zero => out.push(0),
            Level::Succ(a) => {
                out.push(1);
                a.encode(out);
            }
            Level::Max(a, b) => {
                out.push(2);
                a.encode(out);
                b.encode(out);
            }
            Level::IMax(a, b) => {
                out.push(3);
                a.encode(out);
                b.encode(out);
            }
            Level::Param(p) => {
                out.push(4);
                out.extend_from_slice(&p.to_le_bytes());
            }
        }
    }

    /// Substitute `args[p]` for every `Param(p)`. Charges one step per node built, the nodes of
    /// each copied argument included: a chain of definitions can double an argument at every
    /// step while adding only two to its depth.
    pub fn instantiate(&self, args: &[Level], fuel: &mut Fuel) -> Result<Level, LiError> {
        fn copy(l: &Level, fuel: &mut Fuel) -> Result<Level, LiError> {
            fuel.charge(1).map_err(LiError::Budget)?;
            Ok(match l {
                Level::Zero => Level::Zero,
                Level::Param(p) => Level::Param(*p),
                Level::Succ(a) => Level::succ(copy(a, fuel)?),
                Level::Max(a, b) => Level::max(copy(a, fuel)?, copy(b, fuel)?),
                Level::IMax(a, b) => Level::imax(copy(a, fuel)?, copy(b, fuel)?),
            })
        }
        fn go(l: &Level, args: &[Level], fuel: &mut Fuel) -> Result<Level, LiError> {
            if let Level::Param(p) = l {
                let bound = args.len();
                let arg = args.get(*p as usize);
                return copy(arg.ok_or(LiError::LevelParamOutOfRange { param: *p, bound })?, fuel);
            }
            fuel.charge(1).map_err(LiError::Budget)?;
            Ok(match l {
                Level::Zero | Level::Param(_) => l.clone(),
                Level::Succ(a) => Level::succ(go(a, args, fuel)?),
                Level::Max(a, b) => Level::max(go(a, args, fuel)?, go(b, args, fuel)?),
                Level::IMax(a, b) => Level::imax(go(a, args, fuel)?, go(b, args, fuel)?),
            })
        }
        let r = go(self, args, fuel)?;
        if r.depth_within(MAX_LEVEL_DEPTH) {
            Ok(r)
        } else {
            Err(LiError::LevelTooDeep)
        }
    }

    /// Sound local simplification (`max 0 b = b`, `imax a 0 = 0`,
    /// `imax a (succ b) = max a (succ b)`, `imax 0 b = b`, `max a a = a`).
    pub fn normalize(&self) -> Level {
        match self {
            Level::Zero | Level::Param(_) => self.clone(),
            Level::Succ(a) => Level::succ(a.normalize()),
            Level::Max(a, b) => norm_max(a.normalize(), b.normalize()),
            Level::IMax(a, b) => {
                let (a, b) = (a.normalize(), b.normalize());
                match b {
                    Level::Zero => Level::Zero,
                    Level::Succ(_) => norm_max(a, b),
                    _ if a == Level::Zero || a == b => b,
                    _ => Level::imax(a, b),
                }
            }
        }
    }
}

fn norm_max(a: Level, b: Level) -> Level {
    if a == Level::Zero || a == b {
        b
    } else if b == Level::Zero {
        a
    } else {
        Level::max(a, b)
    }
}

/// `max(c, max_p (v(p) + k_p))` inside one branch; `c ≥ every k_p`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Norm {
    c: u64,
    ps: BTreeMap<u16, u64>,
}

impl Norm {
    fn zero() -> Self {
        Norm { c: 0, ps: BTreeMap::new() }
    }
    fn param(p: u16, k: u64) -> Self {
        let mut ps = BTreeMap::new();
        ps.insert(p, k);
        Norm { c: k, ps }
    }
    fn is_zero(&self) -> bool {
        self.c == 0 && self.ps.is_empty()
    }
    fn succ(mut self) -> Result<Self, LiError> {
        self.c = self.c.checked_add(1).ok_or(LiError::LevelTooDeep)?;
        for k in self.ps.values_mut() {
            *k = k.checked_add(1).ok_or(LiError::LevelTooDeep)?;
        }
        Ok(self)
    }
    fn max(mut self, o: Self) -> Self {
        self.c = self.c.max(o.c);
        for (p, k) in o.ps {
            let e = self.ps.entry(p).or_insert(k);
            *e = (*e).max(k);
        }
        self
    }
    fn leq(&self, o: &Self) -> bool {
        self.c <= o.c && self.ps.iter().all(|(p, k)| o.ps.get(p).map_or(false, |ok| k <= ok))
    }
}

fn collect_params(l: &Level, out: &mut BTreeSet<u16>) {
    match l {
        Level::Zero => {}
        Level::Param(p) => {
            out.insert(*p);
        }
        Level::Succ(a) => collect_params(a, out),
        Level::Max(a, b) | Level::IMax(a, b) => {
            collect_params(a, out);
            collect_params(b, out);
        }
    }
}

fn imax_rhs_params(l: &Level, out: &mut BTreeSet<u16>) {
    match l {
        Level::Zero | Level::Param(_) => {}
        Level::Succ(a) => imax_rhs_params(a, out),
        Level::Max(a, b) => {
            imax_rhs_params(a, out);
            imax_rhs_params(b, out);
        }
        Level::IMax(a, b) => {
            collect_params(b, out);
            imax_rhs_params(a, out);
            imax_rhs_params(b, out);
        }
    }
}

/// `pos[p] = false` means `p = 0`; `true` means `p = p' + 1`; absent means free.
fn eval_branch(l: &Level, pos: &BTreeMap<u16, bool>, fuel: &mut Fuel) -> Result<Norm, LiError> {
    fuel.charge(1).map_err(LiError::Budget)?;
    Ok(match l {
        Level::Zero => Norm::zero(),
        Level::Param(p) => match pos.get(p) {
            Some(false) => Norm::zero(),
            Some(true) => Norm::param(*p, 1),
            None => Norm::param(*p, 0),
        },
        Level::Succ(a) => eval_branch(a, pos, fuel)?.succ()?,
        Level::Max(a, b) => eval_branch(a, pos, fuel)?.max(eval_branch(b, pos, fuel)?),
        Level::IMax(a, b) => {
            let vb = eval_branch(b, pos, fuel)?;
            if vb.is_zero() {
                Norm::zero()
            } else {
                eval_branch(a, pos, fuel)?.max(vb)
            }
        }
    })
}

fn forall_branches(
    a: &Level,
    b: &Level,
    fuel: &mut Fuel,
    pred: impl Fn(&Norm, &Norm) -> bool,
) -> Result<bool, LiError> {
    if !a.depth_within(MAX_LEVEL_DEPTH) || !b.depth_within(MAX_LEVEL_DEPTH) {
        return Err(LiError::LevelTooDeep);
    }
    let mut set = BTreeSet::new();
    imax_rhs_params(a, &mut set);
    imax_rhs_params(b, &mut set);
    let params: Vec<u16> = set.into_iter().collect();
    if params.len() > 32 {
        return Err(LiError::LevelTooDeep);
    }
    for mask in 0..(1u64 << params.len()) {
        let pos: BTreeMap<u16, bool> =
            params.iter().enumerate().map(|(i, p)| (*p, mask >> i & 1 == 1)).collect();
        let (na, nb) = (eval_branch(a, &pos, fuel)?, eval_branch(b, &pos, fuel)?);
        if !pred(&na, &nb) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `a ≤ b` under every assignment of the parameters.
pub fn level_leq(a: &Level, b: &Level, fuel: &mut Fuel) -> Result<bool, LiError> {
    forall_branches(a, b, fuel, |x, y| x.leq(y))
}

/// `a = b` under every assignment of the parameters.
pub fn level_eq(a: &Level, b: &Level, fuel: &mut Fuel) -> Result<bool, LiError> {
    if a == b {
        return Ok(true);
    }
    forall_branches(a, b, fuel, |x, y| x.leq(y) && y.leq(x))
}

/// `l = 0` under every assignment (`l` is `Prop` for sure).
pub fn level_is_always_zero(l: &Level, fuel: &mut Fuel) -> Result<bool, LiError> {
    level_eq(l, &Level::Zero, fuel)
}

/// `l = 0` under some assignment (all parameters zero is the witness to try).
pub fn level_can_be_zero(l: &Level, fuel: &mut Fuel) -> Result<bool, LiError> {
    if !l.depth_within(MAX_LEVEL_DEPTH) {
        return Err(LiError::LevelTooDeep);
    }
    let mut set = BTreeSet::new();
    collect_params(l, &mut set);
    let pos = set.into_iter().map(|p| (p, false)).collect();
    Ok(eval_branch(l, &pos, fuel)?.is_zero())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_fuel() -> Fuel {
        Fuel::new(100_000)
    }

    fn max_of_params(count: u16) -> Level {
        let mut acc = Level::Param(0);
        for p in 1..count {
            acc = Level::max(acc, Level::Param(p));
        }
        acc
    }

    #[test]
    fn norm_succ_increments_below_max() {
        let one = Norm::zero().succ().expect("0 + 1 fits in u64");
        assert_eq!(one.c, 1);
        assert!(one.ps.is_empty());

        let n = Norm::param(3, 5).succ().expect("5 + 1 fits in u64");
        assert_eq!(n.c, 6);
        assert_eq!(n.ps.get(&3), Some(&6));

        let edge = Norm::param(0, u64::MAX - 1).succ().expect("u64::MAX fits");
        assert_eq!(edge.c, u64::MAX);
        assert_eq!(edge.ps.get(&0), Some(&u64::MAX));
        assert_eq!(edge.succ(), Err(LiError::LevelTooDeep));
    }

    #[test]
    fn norm_succ_overflow_fails_closed_on_c_and_ps() {
        let overflow_c = Norm { c: u64::MAX, ps: BTreeMap::new() };
        assert_eq!(overflow_c.succ(), Err(LiError::LevelTooDeep));

        // Keep `c < u64::MAX` to verify `ps` entry overflow is checked independently.
        let mut ps_only = BTreeMap::new();
        ps_only.insert(2, u64::MAX);
        let overflow_ps = Norm { c: 0, ps: ps_only };
        assert_eq!(overflow_ps.succ(), Err(LiError::LevelTooDeep));

        let mut ps_mixed = BTreeMap::new();
        ps_mixed.insert(0, 1);
        ps_mixed.insert(1, u64::MAX);
        let overflow_mixed = Norm { c: 42, ps: ps_mixed };
        assert_eq!(overflow_mixed.succ(), Err(LiError::LevelTooDeep));
    }

    #[test]
    fn level_algebraic_identities() {
        let mut fuel = test_fuel();
        let u = Level::Param(0);
        let v = Level::Param(1);

        assert_eq!(
            level_eq(&Level::max(u.clone(), v.clone()), &Level::max(v.clone(), u.clone()), &mut fuel),
            Ok(true)
        );
        assert_eq!(level_eq(&Level::imax(u.clone(), Level::Zero), &Level::Zero, &mut fuel), Ok(true));
        assert_eq!(level_is_always_zero(&Level::imax(u.clone(), Level::Zero), &mut fuel), Ok(true));

        // `imax 0 u = u` (0 when u = 0, u when u ≥ 1); it is NOT identically 0.
        assert_eq!(level_eq(&Level::imax(Level::Zero, u.clone()), &u, &mut fuel), Ok(true));
        assert_eq!(level_is_always_zero(&Level::imax(Level::Zero, u.clone()), &mut fuel), Ok(false));
        assert_eq!(level_eq(&Level::imax(Level::Zero, Level::one()), &Level::one(), &mut fuel), Ok(true));

        assert_eq!(level_leq(&u, &Level::max(u.clone(), v.clone()), &mut fuel), Ok(true));
        assert_eq!(
            level_leq(&Level::imax(u.clone(), v.clone()), &Level::max(u.clone(), v.clone()), &mut fuel),
            Ok(true)
        );
        assert_eq!(level_leq(&u, &Level::succ(u.clone()), &mut fuel), Ok(true));
        assert_eq!(
            level_eq(
                &Level::imax(u.clone(), Level::succ(v.clone())),
                &Level::max(u, Level::succ(v)),
                &mut fuel
            ),
            Ok(true)
        );
    }

    #[test]
    fn too_many_imax_split_params_fails_closed() {
        let mut fuel = test_fuel();
        let rhs_33 = max_of_params(33);
        let l = Level::imax(Level::Zero, rhs_33);
        assert!(l.depth_within(MAX_LEVEL_DEPTH));
        assert_eq!(level_leq(&l, &Level::Zero, &mut fuel), Err(LiError::LevelTooDeep));
        assert_eq!(level_eq(&l, &Level::Zero, &mut fuel), Err(LiError::LevelTooDeep));
        assert_eq!(level_is_always_zero(&l, &mut fuel), Err(LiError::LevelTooDeep));
    }
}
