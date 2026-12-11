//! Constructive zero-`DNE`, 0-axiom Farkas LCF prover for linear (in)equalities over `DNat`,
//! `DInt` and `DSRat` (`算得` on `≤`/`<` goals, `反设…遂悖`, derived nonzero denominators).
//!
//! **Decide (untrusted, exact).** Every hypothesis of the local context that is a carrier
//! relation (`DLe`/`dlt`/`DEq DNat`, `DIntLe`/`DIntLt`/`DIntEq`, `DSRatLe`/`DSRatLt`/`DSRatEq`) is
//! linearized over carrier atoms (non-linear or opaque subterms become atoms; closed subterms are
//! evaluated exactly). Integer strictness is tightened (`a < b` ⇔ `a + 1 ≤ b`); rational strictness
//! is an infinitesimal (`InfRat = val + eps·ε`). A general simplex with Bland's rule (pivot cap
//! [`FARKAS_PIVOT_CAP`]) over arbitrary-precision [`BigRat`] either finds a model
//! (`E-WEN4-FARKAS-COUNTERMODEL`) or a conflict row whose coefficients are the Farkas multipliers.
//!
//! **Replay (trusted, kernel).** Each constraint's own type head-reduces to a `DNat` fact
//! `DLe A B` (`DSRatLe e f ≡ DLe (pos(num e·den f) + neg(num f·den e)) (…)`). Every multiplier is
//! turned into a `DNat` weight `K_j` (integer part times the missing positive `dsrat_den_val`
//! factors of a common denominator monomial), so `Σ K_j·A_j = Σ K_j·B_j + S` holds as a polynomial
//! identity with a nonzero slack `S` of nonnegative coefficients. The proof is
//! `dnat_le_mul_left` → `dle_add_le_add` → one semiring identity (`prove_nat_eq_with_slack`) →
//! `DEq.rec` → `dnat_add_succ_not_le : a + succ s ≤ a → DFalse`, where `S` head-reduces to
//! `succ s` because it is built from positive numerals and `den_val v ≡ succ (den_pred v)`.
//! Goals `A ≤ B` are closed by the decidable split `dle_dec A B : DLe A B ∨ dlt B A`, refuting the
//! second branch — constructive case analysis on a decidable `DNat` order, no `DNE`, no
//! `byContradiction`, no axioms.

use alloc::{collections::BTreeMap, format, string::String, vec, vec::Vec};
use core::cmp::Ordering;
use daoli_kernel_v2::{
    is_def_eq_with_ctx, whnf_with_ctx, DeclKindV2, Env, KernelBudget, Level, LocalEntry, RoleSlot,
    Term,
};

use crate::diff_expr::prove_nat_eq_with_slack;
use crate::error::Wen4ElabError;
use crate::prelude::{
    apps, eq_ty, nat, nat_lit, zero, CID_ADD, CID_AND, CID_AND_LEFT, CID_AND_RIGHT, CID_DNAT_ADD_SUCC_NOT_LE,
    CID_DNAT_LE_MUL_LEFT, CID_EQ, CID_EQ_REC, CID_EQ_SYMM, CID_FALSE, CID_FALSE_REC, CID_INT_ADD,
    CID_INT_EQ, CID_INT_LE, CID_INT_LT, CID_INT_MK, CID_INT_MUL, CID_INT_NEG, CID_INT_NEG_PART,
    CID_INT_OF_NAT, CID_INT_POS, CID_INT_SUB, CID_LE, CID_LE_ADD_LE_ADD, CID_LE_DEC, CID_LE_REFL,
    CID_DNAT_LE_ANTISYMM, CID_LE_ZERO, CID_LT, CID_MUL, CID_OR_REC, CID_SRAT_ADD, CID_SRAT_DEN_VAL, CID_SRAT_DIV,
    CID_SRAT_EQ, CID_SRAT_INV, CID_SRAT_LE, CID_SRAT_LT, CID_SRAT_MUL, CID_SRAT_NEG, CID_SRAT_NUM,
    CID_SRAT_OF_INT, CID_SRAT_OF_NAT, CID_SRAT_SUB, CID_SUCC, CID_ZERO, USER_CONST_FLOOR,
};
use crate::rat_diff_expr::has_loose_var;

/// Pivot cap of the simplex; exceeding it fails closed with `E-WEN4-TACTIC-ARITH-FAIL`.
pub const FARKAS_PIVOT_CAP: usize = 2048;
/// Largest `DNat` weight emitted as a unary numeral in a certificate.
const MAX_WEIGHT: u64 = 1 << 16;
/// Largest ground numeral evaluated while linearizing closed subterms.
const MAX_GROUND: u64 = 1 << 20;

const E_COUNTERMODEL: &str = "E-WEN4-FARKAS-COUNTERMODEL";
const E_ARITH: &str = "E-WEN4-TACTIC-ARITH-FAIL";

/// δβ-unfold a proposition headed by a user predicate — a transparent `立定曰` definition
/// (`cid ≥ USER_CONST_FLOOR`) of type `Π params, Prop`, fully applied — repeatedly, to the
/// proposition its body states; `None` when `t` is not so headed. Only those definitions are
/// unfolded: the carrier relations the body uses (`DIntLe`, `DSRatEq`, …) keep their heads, which
/// is what the provers classify (a full `whnf` would unfold them too).
pub(crate) fn unfold_defined_prop(
    env: &Env,
    t: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let mut cur = t.clone();
    let mut unfolded = false;
    loop {
        budget.charge_step()?;
        let (hd, args) = cur.collect_app_spine();
        let Term::Const(cid, lvls) = hd else { break };
        if *cid < USER_CONST_FLOOR {
            break;
        }
        let Some(decl) = env.get(*cid) else { break };
        let DeclKindV2::Def { val, transparent: true } = &decl.kind else { break };
        let mut arity = 0usize;
        let mut cod = &decl.ty;
        while let Term::Pi { cod: c, .. } = cod {
            arity += 1;
            cod = c;
        }
        if arity != args.len() || *cod != Term::prop() {
            break;
        }
        let mut next = val.subst_levels(lvls, budget)?;
        for a in args {
            next = match next {
                Term::Lam { body, .. } => body.subst_var(0, a, budget)?,
                other => Term::app(other, a.clone()),
            };
        }
        cur = next;
        unfolded = true;
    }
    Ok(unfolded.then_some(cur))
}

// ---------------------------------------------------------------------------------------------
// Exact arithmetic: sign-magnitude `BigInt`, reduced `BigRat`, lexicographic `InfRat`.
// ---------------------------------------------------------------------------------------------

/// Arbitrary-precision signed integer (little-endian `u32` limbs, no trailing zero limbs).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigInt {
    neg: bool,
    mag: Vec<u32>,
}

fn trim(v: &mut Vec<u32>) {
    while v.last() == Some(&0) {
        v.pop();
    }
}

fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
    if a.len() != b.len() {
        return a.len().cmp(&b.len());
    }
    for i in (0..a.len()).rev() {
        if a[i] != b[i] {
            return a[i].cmp(&b[i]);
        }
    }
    Ordering::Equal
}

fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len().max(b.len()) + 1);
    let mut carry = 0u64;
    for i in 0..a.len().max(b.len()) {
        let s = carry + *a.get(i).unwrap_or(&0) as u64 + *b.get(i).unwrap_or(&0) as u64;
        out.push(s as u32);
        carry = s >> 32;
    }
    if carry > 0 {
        out.push(carry as u32);
    }
    trim(&mut out);
    out
}

/// `a - b` for `a >= b`.
fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0i64;
    for i in 0..a.len() {
        let mut d = a[i] as i64 - borrow - *b.get(i).unwrap_or(&0) as i64;
        if d < 0 {
            d += 1 << 32;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out.push(d as u32);
    }
    trim(&mut out);
    out
}

fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u32; a.len() + b.len()];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u64;
        for (j, &y) in b.iter().enumerate() {
            let cur = out[i + j] as u64 + x as u64 * y as u64 + carry;
            out[i + j] = cur as u32;
            carry = cur >> 32;
        }
        let mut k = i + b.len();
        while carry > 0 {
            let cur = out[k] as u64 + carry;
            out[k] = cur as u32;
            carry = cur >> 32;
            k += 1;
        }
    }
    trim(&mut out);
    out
}

/// Binary long division `(a / b, a % b)` for `b != 0`.
fn divrem_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let mut q = vec![0u32; a.len()];
    let mut r: Vec<u32> = Vec::new();
    for i in (0..a.len() * 32).rev() {
        let bit = (a[i / 32] >> (i % 32)) & 1;
        // r = 2r + bit
        let mut carry = bit;
        for limb in r.iter_mut() {
            let next = *limb >> 31;
            *limb = (*limb << 1) | carry;
            carry = next;
        }
        if carry > 0 {
            r.push(carry);
        }
        if cmp_mag(&r, b) != Ordering::Less {
            r = sub_mag(&r, b);
            q[i / 32] |= 1 << (i % 32);
        }
    }
    trim(&mut q);
    trim(&mut r);
    (q, r)
}

impl BigInt {
    pub fn zero() -> Self {
        Self {
            neg: false,
            mag: Vec::new(),
        }
    }

    pub fn from_u64(v: u64) -> Self {
        let mut mag = vec![v as u32, (v >> 32) as u32];
        trim(&mut mag);
        Self { neg: false, mag }
    }

    pub fn from_i64(v: i64) -> Self {
        let mut out = Self::from_u64(v.unsigned_abs());
        out.neg = v < 0 && !out.mag.is_empty();
        out
    }

    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }

    pub fn is_neg(&self) -> bool {
        self.neg
    }

    pub fn neg(&self) -> Self {
        Self {
            neg: !self.neg && !self.mag.is_empty(),
            mag: self.mag.clone(),
        }
    }

    pub fn abs(&self) -> Self {
        Self {
            neg: false,
            mag: self.mag.clone(),
        }
    }

    pub fn add(&self, o: &Self) -> Self {
        if self.neg == o.neg {
            return Self {
                neg: self.neg,
                mag: add_mag(&self.mag, &o.mag),
            };
        }
        match cmp_mag(&self.mag, &o.mag) {
            Ordering::Equal => Self::zero(),
            Ordering::Greater => Self {
                neg: self.neg,
                mag: sub_mag(&self.mag, &o.mag),
            },
            Ordering::Less => Self {
                neg: o.neg,
                mag: sub_mag(&o.mag, &self.mag),
            },
        }
    }

    pub fn sub(&self, o: &Self) -> Self {
        self.add(&o.neg())
    }

    pub fn mul(&self, o: &Self) -> Self {
        let mag = mul_mag(&self.mag, &o.mag);
        Self {
            neg: (self.neg != o.neg) && !mag.is_empty(),
            mag,
        }
    }

    /// Truncating division (`o != 0`).
    pub fn div(&self, o: &Self) -> Self {
        let (q, _) = divrem_mag(&self.mag, &o.mag);
        Self {
            neg: (self.neg != o.neg) && !q.is_empty(),
            mag: q,
        }
    }

    /// Nonnegative greatest common divisor (`gcd(0, 0) = 0`).
    pub fn gcd(&self, o: &Self) -> Self {
        let mut a = self.mag.clone();
        let mut b = o.mag.clone();
        while !b.is_empty() {
            let (_, r) = divrem_mag(&a, &b);
            a = b;
            b = r;
        }
        Self { neg: false, mag: a }
    }

    pub fn to_u64(&self) -> Option<u64> {
        if self.neg || self.mag.len() > 2 {
            return None;
        }
        Some(self.mag.first().copied().unwrap_or(0) as u64 | ((self.mag.get(1).copied().unwrap_or(0) as u64) << 32))
    }

    fn to_string_dec(&self) -> String {
        if self.mag.is_empty() {
            return String::from("0");
        }
        let mut digits = Vec::new();
        let mut cur = self.mag.clone();
        let ten = [10u32];
        while !cur.is_empty() {
            let (q, r) = divrem_mag(&cur, &ten);
            digits.push(b'0' + r.first().copied().unwrap_or(0) as u8);
            cur = q;
        }
        if self.neg {
            digits.push(b'-');
        }
        digits.reverse();
        String::from_utf8(digits).unwrap_or_default()
    }
}

impl Ord for BigInt {
    fn cmp(&self, o: &Self) -> Ordering {
        match (self.neg, o.neg) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => cmp_mag(&self.mag, &o.mag),
            (true, true) => cmp_mag(&o.mag, &self.mag),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

/// Exact rational `num / den` with `den > 0` and `gcd(num, den) = 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BigRat {
    num: BigInt,
    den: BigInt,
}

impl BigRat {
    /// `num / den`; `None` when `den == 0`.
    pub fn new(num: BigInt, den: BigInt) -> Option<Self> {
        if den.is_zero() {
            return None;
        }
        let (num, den) = if den.is_neg() { (num.neg(), den.neg()) } else { (num, den) };
        let g = num.gcd(&den);
        if g.is_zero() || g == BigInt::from_u64(1) {
            return Some(Self { num, den });
        }
        Some(Self {
            num: num.div(&g),
            den: den.div(&g),
        })
    }

    pub fn from_int(v: BigInt) -> Self {
        Self {
            num: v,
            den: BigInt::from_u64(1),
        }
    }

    pub fn zero() -> Self {
        Self::from_int(BigInt::zero())
    }

    pub fn one() -> Self {
        Self::from_int(BigInt::from_u64(1))
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_pos(&self) -> bool {
        !self.num.is_zero() && !self.num.is_neg()
    }

    pub fn numer(&self) -> &BigInt {
        &self.num
    }

    pub fn denom(&self) -> &BigInt {
        &self.den
    }

    pub fn neg(&self) -> Self {
        Self {
            num: self.num.neg(),
            den: self.den.clone(),
        }
    }

    pub fn add(&self, o: &Self) -> Self {
        Self::new(
            self.num.mul(&o.den).add(&o.num.mul(&self.den)),
            self.den.mul(&o.den),
        )
        .unwrap_or_else(Self::zero)
    }

    pub fn sub(&self, o: &Self) -> Self {
        self.add(&o.neg())
    }

    pub fn mul(&self, o: &Self) -> Self {
        Self::new(self.num.mul(&o.num), self.den.mul(&o.den)).unwrap_or_else(Self::zero)
    }

    /// `self / o`; `None` when `o == 0`.
    pub fn div(&self, o: &Self) -> Option<Self> {
        Self::new(self.num.mul(&o.den), self.den.mul(&o.num))
    }

    fn to_string_frac(&self) -> String {
        if self.den == BigInt::from_u64(1) {
            self.num.to_string_dec()
        } else {
            format!("{}/{}", self.num.to_string_dec(), self.den.to_string_dec())
        }
    }
}

impl Ord for BigRat {
    fn cmp(&self, o: &Self) -> Ordering {
        self.num.mul(&o.den).cmp(&o.num.mul(&self.den))
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

/// `val + eps·ε` for a positive infinitesimal `ε`, ordered lexicographically.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InfRat {
    val: BigRat,
    eps: BigRat,
}

impl InfRat {
    fn zero() -> Self {
        Self {
            val: BigRat::zero(),
            eps: BigRat::zero(),
        }
    }

    fn add(&self, o: &Self) -> Self {
        Self {
            val: self.val.add(&o.val),
            eps: self.eps.add(&o.eps),
        }
    }

    fn sub(&self, o: &Self) -> Self {
        Self {
            val: self.val.sub(&o.val),
            eps: self.eps.sub(&o.eps),
        }
    }

    fn scale(&self, c: &BigRat) -> Self {
        Self {
            val: self.val.mul(c),
            eps: self.eps.mul(c),
        }
    }
}

impl Ord for InfRat {
    fn cmp(&self, o: &Self) -> Ordering {
        self.val.cmp(&o.val).then_with(|| self.eps.cmp(&o.eps))
    }
}

impl PartialOrd for InfRat {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

// ---------------------------------------------------------------------------------------------
// Linear forms over carrier atoms.
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct Lin {
    co: BTreeMap<usize, BigRat>,
    k: BigRat,
}

impl Lin {
    fn constant(k: BigRat) -> Self {
        Self {
            co: BTreeMap::new(),
            k,
        }
    }

    fn atom(i: usize) -> Self {
        let mut co = BTreeMap::new();
        co.insert(i, BigRat::one());
        Self {
            co,
            k: BigRat::zero(),
        }
    }

    fn add(&self, o: &Self) -> Self {
        let mut co = self.co.clone();
        for (i, c) in &o.co {
            let v = co.get(i).cloned().unwrap_or_else(BigRat::zero).add(c);
            if v.is_zero() {
                co.remove(i);
            } else {
                co.insert(*i, v);
            }
        }
        Self {
            co,
            k: self.k.add(&o.k),
        }
    }

    fn scale(&self, c: &BigRat) -> Self {
        if c.is_zero() {
            return Self::constant(BigRat::zero());
        }
        Self {
            co: self.co.iter().map(|(i, v)| (*i, v.mul(c))).collect(),
            k: self.k.mul(c),
        }
    }

    fn sub(&self, o: &Self) -> Self {
        self.add(&o.scale(&BigRat::one().neg()))
    }

    fn as_const(&self) -> Option<&BigRat> {
        if self.co.is_empty() {
            Some(&self.k)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Carrier {
    Nat,
    Int,
    Rat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Rel {
    Le,
    Lt,
    Eq,
}

/// A linear constraint `lin ≤ 0` (`< 0` when `strict`, rational strictness only) together with
/// its kernel evidence: `proof : T` where `T` head-reduces to `DLe a_nat b_nat`.
#[derive(Clone)]
struct Cons {
    lin: Lin,
    strict: bool,
    /// Denominator monomial `M = den(lhs)·den(rhs)` (`(1, [])` outside `DSRat`): numeric part and
    /// the multiset of `dsrat_den_val _` factor terms.
    mono: (BigInt, Vec<Term>),
    a_nat: Term,
    b_nat: Term,
    proof: Term,
}

fn app_n(cid: u32, args: Vec<Term>) -> Term {
    apps(Term::const_simple(cid), args)
}

fn den_val_of(t: Term) -> Term {
    Term::app(Term::const_simple(CID_SRAT_DEN_VAL), t)
}

struct Builder<'a> {
    env: &'a Env,
    ctx: &'a [LocalEntry],
    atoms: Vec<(Carrier, Term)>,
    cons: Vec<Cons>,
}

impl<'a> Builder<'a> {
    fn new(env: &'a Env, ctx: &'a [LocalEntry]) -> Self {
        Self {
            env,
            ctx,
            atoms: Vec::new(),
            cons: Vec::new(),
        }
    }

    fn intern(&mut self, car: Carrier, t: &Term, budget: &mut KernelBudget) -> Result<usize, Wen4ElabError> {
        for (i, (c, a)) in self.atoms.iter().enumerate() {
            if *c == car && a == t {
                return Ok(i);
            }
        }
        for (i, (c, a)) in self.atoms.iter().enumerate() {
            if *c == car && is_def_eq_with_ctx(self.env, self.ctx, a, t, budget)? {
                return Ok(i);
            }
        }
        self.atoms.push((car, t.clone()));
        Ok(self.atoms.len() - 1)
    }

    fn eval_nat(&self, t: &Term, budget: &mut KernelBudget) -> Result<Option<BigInt>, Wen4ElabError> {
        let mut n = 0u64;
        let mut cur = t.clone();
        loop {
            let w = whnf_with_ctx(self.env, self.ctx, &cur, budget)?;
            let (hd, args) = w.collect_app_spine();
            match (hd, args.as_slice()) {
                (Term::Const(CID_ZERO, _), []) => return Ok(Some(BigInt::from_u64(n))),
                (Term::Const(CID_SUCC, _), [a]) => {
                    n += 1;
                    if n > MAX_GROUND {
                        return Ok(None);
                    }
                    cur = (*a).clone();
                }
                _ => return Ok(None),
            }
        }
    }

    fn eval_int(&self, t: &Term, budget: &mut KernelBudget) -> Result<Option<BigInt>, Wen4ElabError> {
        let p = self.eval_nat(&Term::app(Term::const_simple(CID_INT_POS), t.clone()), budget)?;
        let n = self.eval_nat(&Term::app(Term::const_simple(CID_INT_NEG_PART), t.clone()), budget)?;
        Ok(p.zip(n).map(|(p, n)| p.sub(&n)))
    }

    fn eval_rat(&self, t: &Term, budget: &mut KernelBudget) -> Result<Option<BigRat>, Wen4ElabError> {
        let num = self.eval_int(&Term::app(Term::const_simple(CID_SRAT_NUM), t.clone()), budget)?;
        let den = self.eval_nat(&den_val_of(t.clone()), budget)?;
        Ok(num.zip(den).and_then(|(n, d)| BigRat::new(n, d)))
    }

    fn lin_nat(&mut self, t: &Term, budget: &mut KernelBudget) -> Result<Lin, Wen4ElabError> {
        let (hd, args) = t.collect_app_spine();
        match (hd, args.as_slice()) {
            (Term::Const(CID_ZERO, _), []) => return Ok(Lin::constant(BigRat::zero())),
            (Term::Const(CID_SUCC, _), [a]) => {
                return Ok(self.lin_nat(a, budget)?.add(&Lin::constant(BigRat::one())))
            }
            (Term::Const(CID_ADD, _), [a, b]) => {
                let la = self.lin_nat(a, budget)?;
                let lb = self.lin_nat(b, budget)?;
                return Ok(la.add(&lb));
            }
            (Term::Const(CID_MUL, _), [a, b]) => {
                let la = self.lin_nat(a, budget)?;
                let lb = self.lin_nat(b, budget)?;
                if let Some(c) = la.as_const() {
                    return Ok(lb.scale(c));
                }
                if let Some(c) = lb.as_const() {
                    return Ok(la.scale(c));
                }
            }
            _ => {}
        }
        if !has_loose_var(t, 0) {
            if let Some(v) = self.eval_nat(t, budget)? {
                return Ok(Lin::constant(BigRat::from_int(v)));
            }
        }
        Ok(Lin::atom(self.intern(Carrier::Nat, t, budget)?))
    }

    fn lin_int(&mut self, t: &Term, budget: &mut KernelBudget) -> Result<Lin, Wen4ElabError> {
        let (hd, args) = t.collect_app_spine();
        match (hd, args.as_slice()) {
            (Term::Const(CID_INT_ADD, _), [a, b]) => {
                let la = self.lin_int(a, budget)?;
                return Ok(la.add(&self.lin_int(b, budget)?));
            }
            (Term::Const(CID_INT_SUB, _), [a, b]) => {
                let la = self.lin_int(a, budget)?;
                return Ok(la.sub(&self.lin_int(b, budget)?));
            }
            (Term::Const(CID_INT_NEG, _), [a]) => {
                return Ok(self.lin_int(a, budget)?.scale(&BigRat::one().neg()))
            }
            (Term::Const(CID_INT_MUL, _), [a, b]) => {
                let la = self.lin_int(a, budget)?;
                let lb = self.lin_int(b, budget)?;
                if let Some(c) = la.as_const() {
                    return Ok(lb.scale(c));
                }
                if let Some(c) = lb.as_const() {
                    return Ok(la.scale(c));
                }
            }
            (Term::Const(CID_INT_OF_NAT, _), [n]) => return self.lin_nat(n, budget),
            (Term::Const(CID_INT_MK, _), [p, n]) => {
                let lp = self.lin_nat(p, budget)?;
                return Ok(lp.sub(&self.lin_nat(n, budget)?));
            }
            _ => {}
        }
        if !has_loose_var(t, 0) {
            if let Some(v) = self.eval_int(t, budget)? {
                return Ok(Lin::constant(BigRat::from_int(v)));
            }
        }
        Ok(Lin::atom(self.intern(Carrier::Int, t, budget)?))
    }

    fn lin_rat(&mut self, t: &Term, budget: &mut KernelBudget) -> Result<Lin, Wen4ElabError> {
        let (hd, args) = t.collect_app_spine();
        match (hd, args.as_slice()) {
            (Term::Const(CID_SRAT_ADD, _), [a, b]) => {
                let la = self.lin_rat(a, budget)?;
                return Ok(la.add(&self.lin_rat(b, budget)?));
            }
            (Term::Const(CID_SRAT_SUB, _), [a, b]) => {
                let la = self.lin_rat(a, budget)?;
                return Ok(la.sub(&self.lin_rat(b, budget)?));
            }
            (Term::Const(CID_SRAT_NEG, _), [a]) => {
                return Ok(self.lin_rat(a, budget)?.scale(&BigRat::one().neg()))
            }
            (Term::Const(CID_SRAT_MUL, _), [a, b]) => {
                let la = self.lin_rat(a, budget)?;
                let lb = self.lin_rat(b, budget)?;
                if let Some(c) = la.as_const() {
                    return Ok(lb.scale(c));
                }
                if let Some(c) = lb.as_const() {
                    return Ok(la.scale(c));
                }
            }
            (Term::Const(CID_SRAT_DIV, _), [a, b]) => {
                let lb = self.lin_rat(b, budget)?;
                if let Some(c) = lb.as_const() {
                    if let Some(inv) = BigRat::one().div(c) {
                        return Ok(self.lin_rat(a, budget)?.scale(&inv));
                    }
                }
            }
            (Term::Const(CID_SRAT_OF_NAT, _), [n]) => return self.lin_nat(n, budget),
            (Term::Const(CID_SRAT_OF_INT, _), [z]) => return self.lin_int(z, budget),
            _ => {}
        }
        if !has_loose_var(t, 0) {
            if let Some(v) = self.eval_rat(t, budget)? {
                return Ok(Lin::constant(v));
            }
        }
        Ok(Lin::atom(self.intern(Carrier::Rat, t, budget)?))
    }

    /// Denominator monomial of a `DSRat` term, mirroring the definitional factoring
    /// `den_val (a ⊕ b) ≡ den_val a * den_val b` used by the semiring prover.
    fn den_mono(&self, t: &Term, budget: &mut KernelBudget) -> Result<(BigInt, Vec<Term>), Wen4ElabError> {
        let (hd, args) = t.collect_app_spine();
        let prod = |x: (BigInt, Vec<Term>), y: (BigInt, Vec<Term>)| {
            let mut atoms = x.1;
            atoms.extend(y.1);
            (x.0.mul(&y.0), atoms)
        };
        match (hd, args.as_slice()) {
            (Term::Const(CID_SRAT_ADD | CID_SRAT_SUB | CID_SRAT_MUL, _), [a, b]) => {
                let x = self.den_mono(a, budget)?;
                Ok(prod(x, self.den_mono(b, budget)?))
            }
            (Term::Const(CID_SRAT_DIV, _), [a, b]) => {
                let x = self.den_mono(a, budget)?;
                let inv_b = Term::app(Term::const_simple(CID_SRAT_INV), (*b).clone());
                Ok(prod(x, self.den_mono(&inv_b, budget)?))
            }
            (Term::Const(CID_SRAT_NEG, _), [a]) => self.den_mono(a, budget),
            (Term::Const(CID_SRAT_OF_NAT | CID_SRAT_OF_INT, _), [_]) => Ok((BigInt::from_u64(1), Vec::new())),
            _ => {
                if !has_loose_var(t, 0) {
                    if let Some(d) = self.eval_nat(&den_val_of(t.clone()), budget)? {
                        return Ok((d, Vec::new()));
                    }
                }
                Ok((BigInt::from_u64(1), vec![den_val_of(t.clone())]))
            }
        }
    }

    /// Carrier-level difference `lhs - rhs` and the denominator monomial of the relation.
    fn rel_diff(
        &mut self,
        car: Carrier,
        a: &Term,
        b: &Term,
        budget: &mut KernelBudget,
    ) -> Result<(Lin, (BigInt, Vec<Term>)), Wen4ElabError> {
        Ok(match car {
            Carrier::Nat => {
                let la = self.lin_nat(a, budget)?;
                (la.sub(&self.lin_nat(b, budget)?), (BigInt::from_u64(1), Vec::new()))
            }
            Carrier::Int => {
                let la = self.lin_int(a, budget)?;
                (la.sub(&self.lin_int(b, budget)?), (BigInt::from_u64(1), Vec::new()))
            }
            Carrier::Rat => {
                let la = self.lin_rat(a, budget)?;
                let d = la.sub(&self.lin_rat(b, budget)?);
                let ma = self.den_mono(a, budget)?;
                let mb = self.den_mono(b, budget)?;
                let mut atoms = ma.1;
                atoms.extend(mb.1);
                (d, (ma.0.mul(&mb.0), atoms))
            }
        })
    }

    /// Register the hypothesis `proof : ty` (`ty` a recognized carrier relation in `self.ctx`).
    fn add_hyp(&mut self, ty: &Term, proof: Term, budget: &mut KernelBudget) -> Result<(), Wen4ElabError> {
        if let Some(body) = unfold_defined_prop(self.env, ty, budget)? {
            return self.add_hyp(&body, proof, budget);
        }
        let conj = match ty.collect_app_spine() {
            (Term::Const(CID_AND, _), args) if args.len() == 2 => Some((args[0].clone(), args[1].clone())),
            _ => None,
        };
        if let Some((p, q)) = conj {
            let left = apps(Term::const_simple(CID_AND_LEFT), vec![p.clone(), q.clone(), proof.clone()]);
            let right = apps(Term::const_simple(CID_AND_RIGHT), vec![p.clone(), q.clone(), proof]);
            self.add_hyp(&p, left, budget)?;
            return self.add_hyp(&q, right, budget);
        }
        let Some((car, rel, a, b)) = classify_rel(ty) else {
            return Ok(());
        };
        let tw = whnf_with_ctx(self.env, self.ctx, ty, budget)?;
        match rel {
            Rel::Le | Rel::Lt => {
                let Some((an, bn)) = decompose_le(&tw) else {
                    return Ok(());
                };
                let (lin, mono) = if car == Carrier::Nat {
                    // `DLe`/`dlt` on `DNat`: linearize the head-reduced sides (strictness is the `succ`).
                    let la = self.lin_nat(&an, budget)?;
                    (la.sub(&self.lin_nat(&bn, budget)?), (BigInt::from_u64(1), Vec::new()))
                } else {
                    self.rel_diff(car, &a, &b, budget)?
                };
                let (lin, strict) = match (car, rel) {
                    (Carrier::Int, Rel::Lt) => (lin.add(&Lin::constant(BigRat::one())), false),
                    (Carrier::Rat, Rel::Lt) => (lin, true),
                    _ => (lin, false),
                };
                self.cons.push(Cons {
                    lin,
                    strict,
                    mono,
                    a_nat: an,
                    b_nat: bn,
                    proof,
                });
            }
            Rel::Eq => {
                let Some((x, y)) = decompose_nat_eq(&tw) else {
                    return Ok(());
                };
                let (lin, mono) = if car == Carrier::Nat {
                    let lx = self.lin_nat(&x, budget)?;
                    (lx.sub(&self.lin_nat(&y, budget)?), (BigInt::from_u64(1), Vec::new()))
                } else {
                    self.rel_diff(car, &a, &b, budget)?
                };
                let le_xy = le_of_eq(x.clone(), y.clone(), proof.clone(), budget)?;
                let yx = apps(
                    Term::const_with(CID_EQ_SYMM, vec![Level::one()]),
                    vec![nat(), x.clone(), y.clone(), proof],
                );
                let le_yx = le_of_eq(y.clone(), x.clone(), yx, budget)?;
                self.cons.push(Cons {
                    lin: lin.clone(),
                    strict: false,
                    mono: mono.clone(),
                    a_nat: x.clone(),
                    b_nat: y.clone(),
                    proof: le_xy,
                });
                self.cons.push(Cons {
                    lin: lin.scale(&BigRat::one().neg()),
                    strict: false,
                    mono,
                    a_nat: y,
                    b_nat: x,
                    proof: le_yx,
                });
            }
        }
        Ok(())
    }

    /// Register all recognized hypotheses of `self.ctx` from de Bruijn index `from_db` outward.
    fn add_ctx_hyps(&mut self, from_db: usize, budget: &mut KernelBudget) -> Result<(), Wen4ElabError> {
        for db in from_db..self.ctx.len() {
            let ty = self.ctx[self.ctx.len() - 1 - db].ty.shift(db as u32 + 1, 0, budget)?;
            self.add_hyp(&ty, Term::Var(db as u32), budget)?;
        }
        Ok(())
    }

    /// `0 ≤ u` for every `DNat` atom (`dle_zero u`).
    fn add_nat_atom_bounds(&mut self) {
        for i in 0..self.atoms.len() {
            if self.atoms[i].0 == Carrier::Nat {
                let u = self.atoms[i].1.clone();
                self.cons.push(Cons {
                    lin: Lin::atom(i).scale(&BigRat::one().neg()),
                    strict: false,
                    mono: (BigInt::from_u64(1), Vec::new()),
                    a_nat: zero(),
                    b_nat: u.clone(),
                    proof: Term::app(Term::const_simple(CID_LE_ZERO), u),
                });
            }
        }
    }
}

fn decompose_le(t: &Term) -> Option<(Term, Term)> {
    let (hd, args) = t.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_LE, _), [a, b]) => Some(((*a).clone(), (*b).clone())),
        _ => None,
    }
}

fn decompose_nat_eq(t: &Term) -> Option<(Term, Term)> {
    let (hd, args) = t.collect_app_spine();
    match (hd, args.as_slice()) {
        (Term::Const(CID_EQ, _), [ty, a, b]) if **ty == nat() => Some(((*a).clone(), (*b).clone())),
        _ => None,
    }
}

/// Syntactic carrier relation `(carrier, rel, lhs, rhs)` of a proposition.
pub(crate) fn classify_rel(t: &Term) -> Option<(Carrier, Rel, Term, Term)> {
    let (hd, args) = t.collect_app_spine();
    let (car, rel) = match hd {
        Term::Const(CID_LE, _) => (Carrier::Nat, Rel::Le),
        Term::Const(CID_LT, _) => (Carrier::Nat, Rel::Lt),
        Term::Const(CID_INT_LE, _) => (Carrier::Int, Rel::Le),
        Term::Const(CID_INT_LT, _) => (Carrier::Int, Rel::Lt),
        Term::Const(CID_INT_EQ, _) => (Carrier::Int, Rel::Eq),
        Term::Const(CID_SRAT_LE, _) => (Carrier::Rat, Rel::Le),
        Term::Const(CID_SRAT_LT, _) => (Carrier::Rat, Rel::Lt),
        Term::Const(CID_SRAT_EQ, _) => (Carrier::Rat, Rel::Eq),
        Term::Const(CID_EQ, _) => {
            return match args.as_slice() {
                [ty, a, b] if **ty == nat() => Some((Carrier::Nat, Rel::Eq, (*a).clone(), (*b).clone())),
                _ => None,
            }
        }
        _ => return None,
    };
    match args.as_slice() {
        [a, b] => Some((car, rel, (*a).clone(), (*b).clone())),
        _ => None,
    }
}

/// `DLe x y` from `h : DEq DNat x y` (`DEq.rec` transporting `dle_refl x`).
fn le_of_eq(x: Term, y: Term, h: Term, budget: &mut KernelBudget) -> Result<Term, Wen4ElabError> {
    let motive = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::lam(
            RoleSlot::Premise,
            eq_ty(Level::one(), nat(), x.shift(1, 0, budget)?, Term::Var(0)),
            app_n(CID_LE, vec![x.shift(2, 0, budget)?, Term::Var(1)]),
        ),
    );
    Ok(apps(
        Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
        vec![nat(), x.clone(), motive, Term::app(Term::const_simple(CID_LE_REFL), x), y, h],
    ))
}

// ---------------------------------------------------------------------------------------------
// General simplex (upper bounds on slacks only) with conflict explanation.
// ---------------------------------------------------------------------------------------------

enum Simplex {
    /// Farkas multipliers, one per constraint.
    Unsat(Vec<BigRat>),
    /// Values of the atoms in a satisfying assignment.
    Sat(Vec<InfRat>),
}

fn run_simplex(n: usize, cons: &[Cons]) -> Result<Simplex, Wen4ElabError> {
    let m = cons.len();
    let total = n + m;
    let mut rows: Vec<Option<BTreeMap<usize, BigRat>>> = vec![None; total];
    let mut upper: Vec<Option<InfRat>> = vec![None; total];
    let mut val: Vec<InfRat> = vec![InfRat::zero(); total];
    for (j, c) in cons.iter().enumerate() {
        rows[n + j] = Some(c.lin.co.clone());
        upper[n + j] = Some(InfRat {
            val: c.lin.k.neg(),
            eps: if c.strict { BigRat::one().neg() } else { BigRat::zero() },
        });
    }
    let mut pivots = 0usize;
    loop {
        let viol = (0..total).find(|&v| {
            rows[v].is_some() && upper[v].as_ref().is_some_and(|u| val[v] > *u)
        });
        let Some(i) = viol else {
            return Ok(Simplex::Sat(val[..n].to_vec()));
        };
        let row_i = rows[i].clone().unwrap_or_default();
        let enter = row_i.iter().find(|(k, a)| {
            a.is_pos() || upper[**k].as_ref().map_or(true, |u| val[**k] < *u)
        });
        let Some((&k, a_ik)) = enter else {
            let mut lam = vec![BigRat::zero(); m];
            lam[i - n] = BigRat::one();
            for (&k, a) in &row_i {
                if k < n {
                    return Err(Wen4ElabError::new(E_ARITH, "simplex conflict row mentions a free atom"));
                }
                lam[k - n] = a.neg();
            }
            return Ok(Simplex::Unsat(lam));
        };
        pivots += 1;
        if pivots > FARKAS_PIVOT_CAP {
            return Err(Wen4ElabError::new(
                E_ARITH,
                format!("Farkas simplex exceeded pivot cap {}", FARKAS_PIVOT_CAP),
            ));
        }
        let a_ik = a_ik.clone();
        let target = upper[i].clone().unwrap_or_else(InfRat::zero);
        let inv_a = BigRat::one()
            .div(&a_ik)
            .ok_or_else(|| Wen4ElabError::new(E_ARITH, "zero pivot"))?;
        let theta = target.sub(&val[i]).scale(&inv_a);
        val[i] = target;
        val[k] = val[k].add(&theta);
        for j in 0..total {
            if j == i {
                continue;
            }
            if let Some(r) = &rows[j] {
                if let Some(c) = r.get(&k) {
                    val[j] = val[j].add(&theta.scale(c));
                }
            }
        }
        // x_k = (1/a_ik)·x_i - Σ_{l≠k} (a_il/a_ik)·x_l
        let mut new_row: BTreeMap<usize, BigRat> = BTreeMap::new();
        new_row.insert(i, inv_a.clone());
        for (&l, a_il) in &row_i {
            if l != k {
                new_row.insert(l, a_il.mul(&inv_a).neg());
            }
        }
        rows[i] = None;
        for j in 0..total {
            if let Some(r) = rows[j].as_mut() {
                if let Some(c) = r.remove(&k) {
                    for (l, v) in &new_row {
                        let nv = r.get(l).cloned().unwrap_or_else(BigRat::zero).add(&c.mul(v));
                        if nv.is_zero() {
                            r.remove(l);
                        } else {
                            r.insert(*l, nv);
                        }
                    }
                }
            }
        }
        rows[k] = Some(new_row);
    }
}

// ---------------------------------------------------------------------------------------------
// Certificate replay.
// ---------------------------------------------------------------------------------------------

fn lcm(a: &BigInt, b: &BigInt) -> BigInt {
    let g = a.gcd(b);
    if g.is_zero() {
        return BigInt::zero();
    }
    a.div(&g).mul(b).abs()
}

fn weight_lit(w: &BigInt) -> Result<Term, Wen4ElabError> {
    let v = w
        .to_u64()
        .filter(|v| *v >= 1 && *v <= MAX_WEIGHT)
        .ok_or_else(|| Wen4ElabError::new(E_ARITH, "Farkas weight exceeds numeral cap"))?;
    Ok(nat_lit(v as u32))
}

/// Replay the Farkas multipliers `lam` as a 0-ax proof of `DFalse` in `ctx`.
fn replay(
    env: &Env,
    ctx: &[LocalEntry],
    cons: &[Cons],
    lam: &[BigRat],
    budget: &mut KernelBudget,
) -> Result<Term, Wen4ElabError> {
    let part: Vec<usize> = (0..cons.len()).filter(|j| lam[*j].is_pos()).collect();
    if part.is_empty() {
        return Err(Wen4ElabError::new(E_ARITH, "empty Farkas certificate"));
    }
    // Integer weights `w_j = L·λ_j`, reduced by their gcd.
    let mut l = BigInt::from_u64(1);
    for &j in &part {
        l = lcm(&l, lam[j].denom());
    }
    let mut ws: Vec<BigInt> = part
        .iter()
        .map(|&j| lam[j].numer().mul(&l.div(lam[j].denom())))
        .collect();
    let mut g = BigInt::zero();
    for w in &ws {
        g = g.gcd(w);
    }
    if !g.is_zero() && g != BigInt::from_u64(1) {
        ws = ws.iter().map(|w| w.div(&g)).collect();
    }
    // Common denominator monomial `Q = lcm_j M_j`.
    let mut q_coef = BigInt::from_u64(1);
    let mut q_atoms: Vec<(Term, usize)> = Vec::new();
    for &j in &part {
        let (c, atoms) = &cons[j].mono;
        q_coef = lcm(&q_coef, c);
        let mut counts: Vec<(Term, usize)> = Vec::new();
        for a in atoms {
            match counts.iter_mut().find(|(t, _)| t == a) {
                Some(e) => e.1 += 1,
                None => counts.push((a.clone(), 1)),
            }
        }
        for (t, n) in counts {
            match q_atoms.iter_mut().find(|(u, _)| *u == t) {
                Some(e) => e.1 = e.1.max(n),
                None => q_atoms.push((t, n)),
            }
        }
    }
    let mut sum_l: Option<Term> = None;
    let mut sum_r: Option<Term> = None;
    let mut h_sum: Option<Term> = None;
    for (idx, &j) in part.iter().enumerate() {
        let c = &cons[j];
        let (mc, matoms) = &c.mono;
        let coef = ws[idx].mul(&q_coef.div(mc));
        let mut k_term = weight_lit(&coef)?;
        for (t, n) in &q_atoms {
            let have = matoms.iter().filter(|a| *a == t).count();
            for _ in have..*n {
                k_term = apps(Term::const_simple(CID_MUL), vec![k_term, t.clone()]);
            }
        }
        let ka = apps(Term::const_simple(CID_MUL), vec![k_term.clone(), c.a_nat.clone()]);
        let kb = apps(Term::const_simple(CID_MUL), vec![k_term.clone(), c.b_nat.clone()]);
        let s_j = apps(
            Term::const_simple(CID_DNAT_LE_MUL_LEFT),
            vec![k_term, c.a_nat.clone(), c.b_nat.clone(), c.proof.clone()],
        );
        match (sum_l.take(), sum_r.take(), h_sum.take()) {
            (Some(l0), Some(r0), Some(h0)) => {
                h_sum = Some(apps(
                    Term::const_simple(CID_LE_ADD_LE_ADD),
                    vec![l0.clone(), r0.clone(), ka.clone(), kb.clone(), h0, s_j],
                ));
                sum_l = Some(apps(Term::const_simple(CID_ADD), vec![l0, ka]));
                sum_r = Some(apps(Term::const_simple(CID_ADD), vec![r0, kb]));
            }
            _ => {
                sum_l = Some(ka);
                sum_r = Some(kb);
                h_sum = Some(s_j);
            }
        }
    }
    let (Some(sum_l), Some(sum_r), Some(h_sum)) = (sum_l, sum_r, h_sum) else {
        return Err(Wen4ElabError::new(E_ARITH, "empty Farkas sum"));
    };
    let (slack, h_id) = prove_nat_eq_with_slack(env, ctx, &sum_l, &sum_r, budget)?.ok_or_else(|| {
        Wen4ElabError::new(E_ARITH, "Farkas certificate failed DNat semiring replay")
    })?;
    let slack_w = whnf_with_ctx(env, ctx, &slack, budget)?;
    let slack_pred = match slack_w.collect_app_spine() {
        (Term::Const(CID_SUCC, _), args) if args.len() == 1 => args[0].clone(),
        _ => {
            return Err(Wen4ElabError::new(
                E_ARITH,
                "Farkas slack is not provably positive",
            ))
        }
    };
    // `DLe (sum_r + slack) sum_r` by transporting `h_sum` along `sum_l = sum_r + slack`.
    let target = apps(Term::const_simple(CID_ADD), vec![sum_r.clone(), slack]);
    let motive = Term::lam(
        RoleSlot::Value,
        nat(),
        Term::lam(
            RoleSlot::Premise,
            eq_ty(Level::one(), nat(), sum_l.shift(1, 0, budget)?, Term::Var(0)),
            app_n(CID_LE, vec![Term::Var(1), sum_r.shift(2, 0, budget)?]),
        ),
    );
    let h_slack = apps(
        Term::const_with(CID_EQ_REC, vec![Level::Zero, Level::one()]),
        vec![nat(), sum_l, motive, h_sum, target, h_id],
    );
    Ok(apps(
        Term::const_simple(CID_DNAT_ADD_SUCC_NOT_LE),
        vec![sum_r, slack_pred, h_slack],
    ))
}

fn countermodel_msg(b: &Builder<'_>, model: &[InfRat]) -> String {
    let mut parts = Vec::new();
    for (i, (car, _)) in b.atoms.iter().enumerate() {
        let v = &model[i];
        let mut s = format!("{:?}#{} = {}", car, i, v.val.to_string_frac());
        if !v.eps.is_zero() {
            s.push_str(&format!(" + ({})ε", v.eps.to_string_frac()));
        }
        parts.push(s);
    }
    format!(
        "linear constraints are satisfiable (rational relaxation countermodel: {})",
        if parts.is_empty() { String::from("∅") } else { parts.join(", ") }
    )
}

/// Decide the collected constraints; `Ok(Ok(pf : DFalse))` or `Ok(Err(countermodel message))`.
fn decide(b: &mut Builder<'_>, budget: &mut KernelBudget) -> Result<Result<Term, String>, Wen4ElabError> {
    b.add_nat_atom_bounds();
    match run_simplex(b.atoms.len(), &b.cons)? {
        Simplex::Sat(model) => Ok(Err(countermodel_msg(b, &model))),
        Simplex::Unsat(lam) => Ok(Ok(replay(b.env, b.ctx, &b.cons, &lam, budget)?)),
    }
}

// ---------------------------------------------------------------------------------------------
// Public entry points.
// ---------------------------------------------------------------------------------------------

/// Derive `DFalse` from the linear hypotheses of `ctx`; `Ok(None)` if they are satisfiable.
pub fn refute_ctx(
    env: &Env,
    ctx: &[LocalEntry],
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let mut b = Builder::new(env, ctx);
    b.add_ctx_hyps(0, budget)?;
    if b.cons.is_empty() {
        return Ok(None);
    }
    Ok(decide(&mut b, budget)?.ok())
}

/// `true` iff `goal` is a `≤`/`<`/`DFalse` shape handled by [`prove_linear_goal`]. Equalities are
/// excluded on purpose: `算得` sends identities to the ring provers first.
pub fn is_linear_goal(goal: &Term) -> bool {
    matches!(goal, Term::Const(CID_FALSE, _))
        || classify_rel(goal).is_some_and(|(_, rel, _, _)| rel != Rel::Eq)
}

/// Prove a linear goal (`DFalse`, `DLe`/`dlt`, `DIntLe`/`DIntLt`, `DSRatLe`/`DSRatLt`, and the
/// equalities `DEq DNat`/`DIntEq`/`DSRatEq` by antisymmetry) from the linear hypotheses of
/// `ctx`. Returns `Ok(None)` for unsupported goal shapes and fails closed
/// with `E-WEN4-FARKAS-COUNTERMODEL` when hypotheses + negated goal are satisfiable.
pub fn prove_linear_goal(
    env: &Env,
    ctx: &[LocalEntry],
    goal: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    if let Some(body) = unfold_defined_prop(env, goal, budget)? {
        let pf = prove_linear_goal(env, ctx, &body, budget)?;
        return Ok(pf.map(|pf| crate::rat_diff_expr::ascribe(goal.clone(), pf)));
    }
    if matches!(goal, Term::Const(CID_FALSE, _)) {
        let mut b = Builder::new(env, ctx);
        b.add_ctx_hyps(0, budget)?;
        return match decide(&mut b, budget)? {
            Ok(pf) => Ok(Some(pf)),
            Err(msg) => Err(Wen4ElabError::new(E_COUNTERMODEL, msg)),
        };
    }
    let Some((car, rel, a, b)) = classify_rel(goal) else {
        return Ok(None);
    };
    if rel == Rel::Eq {
        return prove_eq_goal(env, ctx, car, &a, &b, goal, budget);
    }
    let gw = whnf_with_ctx(env, ctx, goal, budget)?;
    let Some((ag, bg)) = decompose_le(&gw) else {
        return Ok(None);
    };
    // Constructive split `dle_dec ag bg : DLe ag bg ∨ dlt bg ag`; refute the second branch.
    let neg_ty = app_n(CID_LT, vec![bg.clone(), ag.clone()]);
    let mut ctx2 = ctx.to_vec();
    ctx2.push(LocalEntry {
        ty: neg_ty.clone(),
        val: None,
    });
    let false_pf = {
        let mut bld = Builder::new(env, &ctx2);
        bld.add_ctx_hyps(1, budget)?;
        let (a1, b1) = (a.shift(1, 0, budget)?, b.shift(1, 0, budget)?);
        let neg_w = whnf_with_ctx(env, &ctx2, &neg_ty.shift(1, 0, budget)?, budget)?;
        let Some((na, nb)) = decompose_le(&neg_w) else {
            return Ok(None);
        };
        // Negated goal `succ bg ≤ ag` at the carrier level.
        let (lin, mono, strict) = match car {
            Carrier::Nat => {
                let ln = bld.lin_nat(&na, budget)?;
                (ln.sub(&bld.lin_nat(&nb, budget)?), (BigInt::from_u64(1), Vec::new()), false)
            }
            Carrier::Int | Carrier::Rat => {
                let (d, mono) = bld.rel_diff(car, &b1, &a1, budget)?;
                match (car, rel) {
                    (Carrier::Int, Rel::Le) => (d.add(&Lin::constant(BigRat::one())), mono, false),
                    (Carrier::Rat, Rel::Le) => (d, mono, true),
                    _ => (d, mono, false),
                }
            }
        };
        bld.cons.push(Cons {
            lin,
            strict,
            mono,
            a_nat: na,
            b_nat: nb,
            proof: Term::Var(0),
        });
        match decide(&mut bld, budget)? {
            Ok(pf) => pf,
            Err(msg) => return Err(Wen4ElabError::new(E_COUNTERMODEL, msg)),
        }
    };
    let pos_ty = app_n(CID_LE, vec![ag.clone(), bg.clone()]);
    let goal1 = goal.shift(1, 0, budget)?;
    let l_pf = Term::lam(RoleSlot::Premise, pos_ty.clone(), Term::Var(0));
    let ex_falso = apps(
        Term::const_with(CID_FALSE_REC, vec![Level::zero()]),
        vec![
            Term::lam(RoleSlot::Motive, Term::const_simple(CID_FALSE), goal.shift(2, 0, budget)?),
            false_pf,
        ],
    );
    let r_pf = Term::lam(RoleSlot::Premise, neg_ty.clone(), ex_falso);
    let or_ty = app_n(crate::prelude::CID_OR, vec![pos_ty.clone(), neg_ty.clone()]);
    let motive = Term::lam(RoleSlot::Motive, or_ty, goal1);
    let scrut = app_n(CID_LE_DEC, vec![ag, bg]);
    let pf = apps(
        Term::const_simple(CID_OR_REC),
        vec![pos_ty, neg_ty, motive, l_pf, r_pf, scrut],
    );
    Ok(Some(crate::rat_diff_expr::ascribe(goal.clone(), pf)))
}

/// `a = b` over `DNat` / `DInt` / `DSRat` by antisymmetry: both `a ≤ b` and `b ≤ a` by Farkas,
/// joined with `dnat_le_antisymm` on the head-reduced `DNat` sides. `DIntEq a b` unfolds to
/// `DEq DNat (pos a + neg b) (pos b + neg a)` and `DIntLe a b` / `DIntLe b a` to `DLe` on exactly
/// those sides in the two orders (`DSRat` goes through the same `DInt` cross-multiplication).
fn prove_eq_goal(
    env: &Env,
    ctx: &[LocalEntry],
    car: Carrier,
    a: &Term,
    b: &Term,
    goal: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let le = |x: &Term, y: &Term| {
        let cid = match car {
            Carrier::Nat => CID_LE,
            Carrier::Int => CID_INT_LE,
            Carrier::Rat => CID_SRAT_LE,
        };
        app_n(cid, vec![x.clone(), y.clone()])
    };
    let gw = whnf_with_ctx(env, ctx, goal, budget)?;
    let Some((x, y)) = decompose_nat_eq(&gw) else {
        return Ok(None);
    };
    let Some(p_ab) = prove_linear_goal(env, ctx, &le(a, b), budget)? else {
        return Ok(None);
    };
    let Some(p_ba) = prove_linear_goal(env, ctx, &le(b, a), budget)? else {
        return Ok(None);
    };
    let pf = app_n(CID_DNAT_LE_ANTISYMM, vec![x, y, p_ab, p_ba]);
    Ok(Some(crate::rat_diff_expr::ascribe(goal.clone(), pf)))
}

/// Linear reasoning from extra facts: extend `ctx` with the propositions of `facts` (each given
/// in `ctx`), prove `goal` (given in `ctx`) with [`prove_linear_goal`] there, and return
/// `(λ facts. pf) proofs…`. Equalities among facts make this transitivity and transport.
pub fn prove_linear_with_facts(
    env: &Env,
    ctx: &[LocalEntry],
    facts: &[(Term, Term)],
    goal: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<Term>, Wen4ElabError> {
    let mut ctx2 = ctx.to_vec();
    let mut tys = Vec::with_capacity(facts.len());
    for (i, (_, prop)) in facts.iter().enumerate() {
        let ty = prop.shift(i as u32, 0, budget)?;
        ctx2.push(LocalEntry {
            ty: ty.clone(),
            val: None,
        });
        tys.push(ty);
    }
    let goal_n = goal.shift(facts.len() as u32, 0, budget)?;
    let Some(pf) = prove_linear_goal(env, &ctx2, &goal_n, budget)? else {
        return Ok(None);
    };
    let mut lam = pf;
    for ty in tys.into_iter().rev() {
        lam = Term::lam(RoleSlot::Premise, ty, lam);
    }
    Ok(Some(apps(lam, facts.iter().map(|(p, _)| p.clone()).collect())))
}
