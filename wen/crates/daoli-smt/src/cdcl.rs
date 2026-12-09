//! CDCL(T) solver combining Boolean 1-UIP CDCL, Exact Rational Simplex (`lra`), and EUF (`euf`).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use daoli_core::rat::Rat;

use crate::budget::{ResidualObligation, SmtError, SolverBudget};
use crate::euf::{check_euf, EufArena, EufNode, EufSort};
use crate::expr::{SmtExpr, Sort};
use crate::lra::{solve_lra, FarkasCert, LinConstraint, LraResult};

/// Literals are 1-based signed integers (`+v` = var `v-1` true, `-v` = var `v-1` false).
pub type Lit = i32;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScalarVal {
    Bool(bool),
    Rat(Rat),
    Label(String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SmtModel {
    pub bools: BTreeMap<String, bool>,
    pub rats: BTreeMap<String, Rat>,
    pub labels: BTreeMap<String, String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FarkasWitness {
    pub var_names: Vec<String>,
    pub constraints: Vec<LinConstraint>,
    pub cert: FarkasCert,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SmtOutcome {
    Sat(SmtModel),
    Unsat { farkas: Option<FarkasWitness> },
    OutsideWall(ResidualObligation),
}

#[derive(Clone, Debug)]
enum AtomKind {
    BoolVar,
    Tseitin,
    LinIneq(LinConstraint),
    EufEq(usize, usize), // EufArena term ids
    // Combined Real equality `a == b` over EUF/LRA: asserts EUF eq AND (a-b <= 0 ∧ b-a <= 0).
    MixedEq {
        euf_a: usize,
        euf_b: usize,
        le_ab: LinConstraint,
        le_ba: LinConstraint,
    },
}

struct Lowerer {
    var_sorts: BTreeMap<String, Sort>,
    bool_vars: BTreeMap<String, usize>,
    real_vars: BTreeMap<String, usize>,
    real_var_names: Vec<String>,
    label_vars: BTreeSet<String>,
    euf: EufArena,
    atoms: Vec<AtomKind>,
    clauses: Vec<Vec<Lit>>,
    fresh_counter: usize,
    uf_arg_real_terms: Vec<(usize, LinExpr)>,
}

#[derive(Clone, Debug)]
struct LinExpr {
    coeffs: BTreeMap<usize, Rat>,
    constant: Rat,
}

impl LinExpr {
    fn zero() -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: Rat::zero(),
        }
    }

    fn from_rat(r: Rat) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: r,
        }
    }

    fn from_var(v: usize) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(v, Rat::integer(1));
        Self {
            coeffs,
            constant: Rat::zero(),
        }
    }

    fn add(&self, other: &Self) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (&v, c) in &other.coeffs {
            let sum = match coeffs.get(&v) {
                Some(prev) => prev.add(c),
                None => c.clone(),
            };
            if sum.sign() == 0 {
                coeffs.remove(&v);
            } else {
                coeffs.insert(v, sum);
            }
        }
        Self {
            coeffs,
            constant: self.constant.add(&other.constant),
        }
    }

    fn neg(&self) -> Self {
        Self {
            coeffs: self.coeffs.iter().map(|(&v, c)| (v, c.neg())).collect(),
            constant: self.constant.neg(),
        }
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn scale(&self, k: &Rat) -> Self {
        if k.sign() == 0 {
            return Self::zero();
        }
        Self {
            coeffs: self
                .coeffs
                .iter()
                .map(|(&v, c)| (v, c.mul(k)))
                .collect(),
            constant: self.constant.mul(k),
        }
    }

    /// `self <= 0` (or `< 0` if `strict`) becomes `Σ coeffs[v]*x_v <= -constant`.
    fn le_zero_constraint(&self, strict: bool) -> LinConstraint {
        LinConstraint::new(self.coeffs.clone(), self.constant.neg(), strict)
    }
}

impl Lowerer {
    fn new(var_sorts: BTreeMap<String, Sort>) -> Self {
        Self {
            var_sorts,
            bool_vars: BTreeMap::new(),
            real_vars: BTreeMap::new(),
            real_var_names: Vec::new(),
            label_vars: BTreeSet::new(),
            euf: EufArena::new(),
            atoms: Vec::new(),
            clauses: Vec::new(),
            fresh_counter: 0,
            uf_arg_real_terms: Vec::new(),
        }
    }

    fn fresh_name(&mut self, prefix: &str) -> String {
        let id = self.fresh_counter;
        self.fresh_counter += 1;
        format!("__smt_{prefix}_{id}")
    }

    fn new_atom(&mut self, kind: AtomKind) -> Lit {
        self.atoms.push(kind);
        self.atoms.len() as Lit
    }

    fn tseitin_lit(&mut self) -> Lit {
        self.new_atom(AtomKind::Tseitin)
    }

    fn bool_var_lit(&mut self, name: &str) -> Lit {
        if let Some(&idx) = self.bool_vars.get(name) {
            return (idx + 1) as Lit;
        }
        let lit = self.new_atom(AtomKind::BoolVar);
        self.bool_vars.insert(name.to_string(), (lit - 1) as usize);
        lit
    }

    fn real_var_id(&mut self, name: &str) -> usize {
        if let Some(&id) = self.real_vars.get(name) {
            return id;
        }
        let id = self.real_var_names.len();
        self.real_var_names.push(name.to_string());
        self.real_vars.insert(name.to_string(), id);
        id
    }

    fn infer_sort(&self, expr: &SmtExpr) -> Sort {
        match expr {
            SmtExpr::BoolLit(_)
            | SmtExpr::Not(_)
            | SmtExpr::And(_)
            | SmtExpr::Or(_)
            | SmtExpr::Imp(_, _)
            | SmtExpr::Iff(_, _)
            | SmtExpr::Eq(_, _)
            | SmtExpr::Ne(_, _)
            | SmtExpr::Lt(_, _)
            | SmtExpr::Le(_, _)
            | SmtExpr::Gt(_, _)
            | SmtExpr::Ge(_, _) => Sort::Bool,
            SmtExpr::RatLit(_)
            | SmtExpr::Add(_)
            | SmtExpr::Sub(_, _)
            | SmtExpr::Neg(_)
            | SmtExpr::Mul(_)
            | SmtExpr::Div(_, _)
            | SmtExpr::Min(_)
            | SmtExpr::Max(_) => Sort::Real,
            SmtExpr::LabelLit(_) => Sort::Label,
            SmtExpr::Var(n) => self.var_sorts.get(n).copied().unwrap_or(Sort::Real),
            SmtExpr::Ite(_, t, _) => self.infer_sort(t),
            SmtExpr::UfApp { .. } => Sort::Real,
            SmtExpr::OutOfWall { .. } => Sort::Bool,
        }
    }

    fn emit_and(&mut self, lits: &[Lit]) -> Lit {
        if lits.is_empty() {
            return self.emit_true();
        }
        if lits.len() == 1 {
            return lits[0];
        }
        let out = self.tseitin_lit();
        // out -> l_i  <=>  ~out \/ l_i
        let mut back = Vec::with_capacity(lits.len() + 1);
        back.push(out);
        for &l in lits {
            self.clauses.push(vec![-out, l]);
            back.push(-l);
        }
        // (/\ l_i) -> out
        self.clauses.push(back);
        out
    }

    fn emit_or(&mut self, lits: &[Lit]) -> Lit {
        if lits.is_empty() {
            return self.emit_false();
        }
        if lits.len() == 1 {
            return lits[0];
        }
        let out = self.tseitin_lit();
        let mut fwd = Vec::with_capacity(lits.len() + 1);
        fwd.push(-out);
        for &l in lits {
            fwd.push(l);
            self.clauses.push(vec![out, -l]);
        }
        self.clauses.push(fwd);
        out
    }

    fn emit_iff(&mut self, a: Lit, b: Lit) -> Lit {
        let out = self.tseitin_lit();
        // out <-> (a <-> b)
        self.clauses.push(vec![-out, -a, b]);
        self.clauses.push(vec![-out, a, -b]);
        self.clauses.push(vec![out, a, b]);
        self.clauses.push(vec![out, -a, -b]);
        out
    }

    fn emit_true(&mut self) -> Lit {
        let l = self.tseitin_lit();
        self.clauses.push(vec![l]);
        l
    }

    fn emit_false(&mut self) -> Lit {
        let l = self.tseitin_lit();
        self.clauses.push(vec![-l]);
        l
    }

    fn lower_bool(&mut self, expr: &SmtExpr, budget: &mut SolverBudget) -> Result<Lit, SmtError> {
        budget.charge_ast(0)?;
        match expr {
            SmtExpr::BoolLit(true) => Ok(self.emit_true()),
            SmtExpr::BoolLit(false) => Ok(self.emit_false()),
            SmtExpr::Var(name) => Ok(self.bool_var_lit(name)),
            SmtExpr::Not(a) => Ok(-self.lower_bool(a, budget)?),
            SmtExpr::And(args) => {
                let mut lits = Vec::with_capacity(args.len());
                for a in args {
                    lits.push(self.lower_bool(a, budget)?);
                }
                Ok(self.emit_and(&lits))
            }
            SmtExpr::Or(args) => {
                let mut lits = Vec::with_capacity(args.len());
                for a in args {
                    lits.push(self.lower_bool(a, budget)?);
                }
                Ok(self.emit_or(&lits))
            }
            SmtExpr::Imp(a, b) => {
                let la = self.lower_bool(a, budget)?;
                let lb = self.lower_bool(b, budget)?;
                Ok(self.emit_or(&[-la, lb]))
            }
            SmtExpr::Iff(a, b) => {
                let la = self.lower_bool(a, budget)?;
                let lb = self.lower_bool(b, budget)?;
                Ok(self.emit_iff(la, lb))
            }
            SmtExpr::Ite(c, t, e) => {
                let lc = self.lower_bool(c, budget)?;
                let lt = self.lower_bool(t, budget)?;
                let le = self.lower_bool(e, budget)?;
                let out = self.tseitin_lit();
                // (c -> (out <-> lt)) /\ (~c -> (out <-> le))
                self.clauses.push(vec![-lc, -lt, out]);
                self.clauses.push(vec![-lc, lt, -out]);
                self.clauses.push(vec![lc, -le, out]);
                self.clauses.push(vec![lc, le, -out]);
                Ok(out)
            }
            SmtExpr::Lt(a, b) | SmtExpr::Le(a, b) | SmtExpr::Gt(a, b) | SmtExpr::Ge(a, b) => {
                let (la, _) = self.lower_real(a, budget)?;
                let (lb, _) = self.lower_real(b, budget)?;
                let (diff, strict) = match expr {
                    SmtExpr::Lt(_, _) => (la.sub(&lb), true),  // a - b < 0
                    SmtExpr::Le(_, _) => (la.sub(&lb), false), // a - b <= 0
                    SmtExpr::Gt(_, _) => (lb.sub(&la), true),  // b - a < 0
                    _ => (lb.sub(&la), false),                 // b - a <= 0
                };
                Ok(self.new_atom(AtomKind::LinIneq(diff.le_zero_constraint(strict))))
            }
            SmtExpr::Eq(a, b) | SmtExpr::Ne(a, b) => {
                let is_ne = matches!(expr, SmtExpr::Ne(_, _));
                let sa = self.infer_sort(a);
                let sb = self.infer_sort(b);
                if sa == Sort::Bool && sb == Sort::Bool {
                    let la = self.lower_bool(a, budget)?;
                    let lb = self.lower_bool(b, budget)?;
                    let eq_lit = self.emit_iff(la, lb);
                    return Ok(if is_ne { -eq_lit } else { eq_lit });
                }
                if sa == Sort::Label || sb == Sort::Label {
                    let ea = self.lower_euf_term(a, Sort::Label, budget)?;
                    let eb = self.lower_euf_term(b, Sort::Label, budget)?;
                    let eq_lit = self.new_atom(AtomKind::EufEq(ea, eb));
                    return Ok(if is_ne { -eq_lit } else { eq_lit });
                }
                // Real equality/disequality (supports both pure LRA and mixed EUF+LRA).
                let (la, ea) = self.lower_real(a, budget)?;
                let (lb, eb) = self.lower_real(b, budget)?;
                let diff_ab = la.sub(&lb);
                let diff_ba = lb.sub(&la);
                let eq_lit = if matches!(self.euf.nodes[ea], EufNode::App(..))
                    || matches!(self.euf.nodes[eb], EufNode::App(..))
                {
                    let mix = self.new_atom(AtomKind::MixedEq {
                        euf_a: ea,
                        euf_b: eb,
                        le_ab: diff_ab.le_zero_constraint(false),
                        le_ba: diff_ba.le_zero_constraint(false),
                    });
                    // Ensure negation also forces LRA disequality: ~mix -> (a < b \/ b < a).
                    let lt_ab = self.new_atom(AtomKind::LinIneq(diff_ab.le_zero_constraint(true)));
                    let lt_ba = self.new_atom(AtomKind::LinIneq(diff_ba.le_zero_constraint(true)));
                    self.clauses.push(vec![mix, lt_ab, lt_ba]);
                    mix
                } else {
                    let le_ab = self.new_atom(AtomKind::LinIneq(diff_ab.le_zero_constraint(false)));
                    let le_ba = self.new_atom(AtomKind::LinIneq(diff_ba.le_zero_constraint(false)));
                    self.emit_and(&[le_ab, le_ba])
                };
                Ok(if is_ne { -eq_lit } else { eq_lit })
            }
            _ => Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID")),
        }
    }

    fn lower_euf_term(
        &mut self,
        expr: &SmtExpr,
        expected_sort: Sort,
        budget: &mut SolverBudget,
    ) -> Result<usize, SmtError> {
        match expr {
            SmtExpr::Var(n) => {
                if expected_sort == Sort::Label {
                    self.label_vars.insert(n.clone());
                    Ok(self.euf.intern(EufNode::Var(n.clone(), EufSort::Label), EufSort::Label))
                } else {
                    let (_, eid) = self.lower_real(expr, budget)?;
                    Ok(eid)
                }
            }
            SmtExpr::LabelLit(s) => {
                Ok(self.euf.intern(EufNode::LabelConst(s.clone()), EufSort::Label))
            }
            SmtExpr::RatLit(r) => {
                Ok(self.euf.intern(EufNode::RatConst(r.clone()), EufSort::Real))
            }
            SmtExpr::UfApp { func, args } => {
                let mut arg_ids = Vec::with_capacity(args.len());
                for a in args {
                    let s = self.infer_sort(a);
                    if s == Sort::Real {
                        let (lin, eid) = self.lower_real(a, budget)?;
                        self.uf_arg_real_terms.push((eid, lin));
                        arg_ids.push(eid);
                    } else {
                        arg_ids.push(self.lower_euf_term(a, s, budget)?);
                    }
                }
                Ok(self.euf.intern(EufNode::App(func.clone(), arg_ids), EufSort::Opaque))
            }
            _ => {
                let (_, eid) = self.lower_real(expr, budget)?;
                Ok(eid)
            }
        }
    }

    fn lower_real(
        &mut self,
        expr: &SmtExpr,
        budget: &mut SolverBudget,
    ) -> Result<(LinExpr, usize), SmtError> {
        budget.charge_ast(0)?;
        match expr {
            SmtExpr::Var(name) => {
                let vid = self.real_var_id(name);
                let eid = self
                    .euf
                    .intern(EufNode::Var(name.clone(), EufSort::Real), EufSort::Real);
                Ok((LinExpr::from_var(vid), eid))
            }
            SmtExpr::RatLit(r) => {
                let eid = self.euf.intern(EufNode::RatConst(r.clone()), EufSort::Real);
                Ok((LinExpr::from_rat(r.clone()), eid))
            }
            SmtExpr::Neg(a) => {
                let (la, _) = self.lower_real(a, budget)?;
                let neg = la.neg();
                let eid = self.intern_lin_euf(&neg);
                Ok((neg, eid))
            }
            SmtExpr::Add(args) => {
                let mut acc = LinExpr::zero();
                for a in args {
                    let (la, _) = self.lower_real(a, budget)?;
                    acc = acc.add(&la);
                }
                let eid = self.intern_lin_euf(&acc);
                Ok((acc, eid))
            }
            SmtExpr::Sub(a, b) => {
                let (la, _) = self.lower_real(a, budget)?;
                let (lb, _) = self.lower_real(b, budget)?;
                let diff = la.sub(&lb);
                let eid = self.intern_lin_euf(&diff);
                Ok((diff, eid))
            }
            SmtExpr::Mul(args) => {
                let mut lin_part: Option<LinExpr> = None;
                let mut scalar = Rat::integer(1);
                for a in args {
                    let (la, _) = self.lower_real(a, budget)?;
                    if la.coeffs.is_empty() {
                        scalar = scalar.mul(&la.constant);
                    } else if lin_part.is_none() {
                        lin_part = Some(la);
                    } else {
                        return Err(SmtError::Unsupported("WALL_UNDECIDABLE_DELEGATE"));
                    }
                }
                let out = match lin_part {
                    Some(l) => l.scale(&scalar),
                    None => LinExpr::from_rat(scalar),
                };
                let eid = self.intern_lin_euf(&out);
                Ok((out, eid))
            }
            SmtExpr::Div(a, b) => {
                let (la, _) = self.lower_real(a, budget)?;
                let (lb, _) = self.lower_real(b, budget)?;
                if !lb.coeffs.is_empty() {
                    return Err(SmtError::Unsupported("WALL_UNDECIDABLE_DELEGATE"));
                }
                if lb.constant.sign() == 0 {
                    return Err(SmtError::DivByZero);
                }
                let inv = Rat::integer(1)
                    .div(&lb.constant)
                    .map_err(|_| SmtError::DivByZero)?;
                let out = la.scale(&inv);
                let eid = self.intern_lin_euf(&out);
                Ok((out, eid))
            }
            SmtExpr::Min(args) | SmtExpr::Max(args) => {
                let is_min = matches!(expr, SmtExpr::Min(_));
                if args.is_empty() {
                    return Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID"));
                }
                let (mut cur, mut cur_eid) = self.lower_real(&args[0], budget)?;
                for a in &args[1..] {
                    let (rhs, _) = self.lower_real(a, budget)?;
                    let m_name = self.fresh_name(if is_min { "min" } else { "max" });
                    let m_id = self.real_var_id(&m_name);
                    let m_lin = LinExpr::from_var(m_id);
                    // choose_cur <-> (cur <= rhs) if min else (rhs <= cur)
                    let cond_diff = if is_min { cur.sub(&rhs) } else { rhs.sub(&cur) };
                    let cond = self.new_atom(AtomKind::LinIneq(cond_diff.le_zero_constraint(false)));
                    let m_eq_cur_1 = self.new_atom(AtomKind::LinIneq(m_lin.sub(&cur).le_zero_constraint(false)));
                    let m_eq_cur_2 = self.new_atom(AtomKind::LinIneq(cur.sub(&m_lin).le_zero_constraint(false)));
                    let m_eq_rhs_1 = self.new_atom(AtomKind::LinIneq(m_lin.sub(&rhs).le_zero_constraint(false)));
                    let m_eq_rhs_2 = self.new_atom(AtomKind::LinIneq(rhs.sub(&m_lin).le_zero_constraint(false)));
                    // cond -> m = cur ; ~cond -> m = rhs
                    self.clauses.push(vec![-cond, m_eq_cur_1]);
                    self.clauses.push(vec![-cond, m_eq_cur_2]);
                    self.clauses.push(vec![cond, m_eq_rhs_1]);
                    self.clauses.push(vec![cond, m_eq_rhs_2]);
                    cur = m_lin;
                    cur_eid = self.euf.intern(EufNode::Var(m_name, EufSort::Real), EufSort::Real);
                }
                Ok((cur, cur_eid))
            }
            SmtExpr::Ite(c, t, e) => {
                let lc = self.lower_bool(c, budget)?;
                let (lt, _) = self.lower_real(t, budget)?;
                let (le, _) = self.lower_real(e, budget)?;
                let r_name = self.fresh_name("ite");
                let r_id = self.real_var_id(&r_name);
                let r_lin = LinExpr::from_var(r_id);
                let r_eq_t1 = self.new_atom(AtomKind::LinIneq(r_lin.sub(&lt).le_zero_constraint(false)));
                let r_eq_t2 = self.new_atom(AtomKind::LinIneq(lt.sub(&r_lin).le_zero_constraint(false)));
                let r_eq_e1 = self.new_atom(AtomKind::LinIneq(r_lin.sub(&le).le_zero_constraint(false)));
                let r_eq_e2 = self.new_atom(AtomKind::LinIneq(le.sub(&r_lin).le_zero_constraint(false)));
                self.clauses.push(vec![-lc, r_eq_t1]);
                self.clauses.push(vec![-lc, r_eq_t2]);
                self.clauses.push(vec![lc, r_eq_e1]);
                self.clauses.push(vec![lc, r_eq_e2]);
                let eid = self.euf.intern(EufNode::Var(r_name, EufSort::Real), EufSort::Real);
                Ok((r_lin, eid))
            }
            SmtExpr::UfApp { func, args } => {
                let mut arg_ids = Vec::with_capacity(args.len());
                for a in args {
                    let s = self.infer_sort(a);
                    if s == Sort::Real {
                        let (lin, eid) = self.lower_real(a, budget)?;
                        self.uf_arg_real_terms.push((eid, lin));
                        arg_ids.push(eid);
                    } else {
                        arg_ids.push(self.lower_euf_term(a, s, budget)?);
                    }
                }
                let eid = self.euf.intern(EufNode::App(func.clone(), arg_ids), EufSort::Real);
                let u_name = format!("__uf_val_{eid}");
                let vid = self.real_var_id(&u_name);
                let lin = LinExpr::from_var(vid);
                self.uf_arg_real_terms.push((eid, lin.clone()));
                Ok((lin, eid))
            }
            _ => Err(SmtError::SchemaInvalid("COMPILE_ERROR:SCHEMA_INVALID")),
        }
    }

    fn intern_lin_euf(&mut self, lin: &LinExpr) -> usize {
        if lin.coeffs.is_empty() {
            return self
                .euf
                .intern(EufNode::RatConst(lin.constant.clone()), EufSort::Real);
        }
        if lin.coeffs.len() == 1 && lin.constant.sign() == 0 {
            let (&vid, c) = lin.coeffs.iter().next().unwrap();
            if c == &Rat::integer(1) {
                let name = self.real_var_names[vid].clone();
                return self
                    .euf
                    .intern(EufNode::Var(name, EufSort::Real), EufSort::Real);
            }
        }
        let desc = format!("{:?}:{:?}", lin.coeffs, lin.constant);
        self.euf
            .intern(EufNode::Var(format!("__lin_{desc}"), EufSort::Real), EufSort::Real)
    }
}

/// Solve an SMT formula over `Bool + QF_LRA + EUF` with optional variable sort hints.
pub fn solve_smt(
    formula: &SmtExpr,
    var_sorts: &BTreeMap<String, Sort>,
    budget: &mut SolverBudget,
) -> Result<SmtOutcome, SmtError> {
    if let Err(residual) = formula.check_decidable_wall() {
        return Ok(SmtOutcome::OutsideWall(residual));
    }

    let mut lowerer = Lowerer::new(var_sorts.clone());
    let top_lit = lowerer.lower_bool(formula, budget)?;
    lowerer.clauses.push(vec![top_lit]);

    // Deduplicate EUF real term pairs for Nelson-Oppen equality splitting.
    let mut uf_real_terms: Vec<(usize, LinExpr)> = Vec::new();
    let mut seen_eids = BTreeSet::new();
    for (eid, lin) in core::mem::take(&mut lowerer.uf_arg_real_terms) {
        if seen_eids.insert(eid) {
            uf_real_terms.push((eid, lin));
        }
    }
    let mut split_pairs = BTreeSet::new();
    let mut bridged_pairs = BTreeSet::new();

    let mut num_vars = lowerer.atoms.len();
    let mut clauses = lowerer.clauses;
    let mut atoms = lowerer.atoms;
    let real_var_names = lowerer.real_var_names;
    let mut assigns: Vec<Option<bool>> = vec![None; num_vars];
    let mut levels: Vec<u32> = vec![0; num_vars];
    let mut reasons: Vec<Option<usize>> = vec![None; num_vars];
    let mut trail: Vec<Lit> = Vec::new();
    let mut trail_lim: Vec<usize> = Vec::new();
    let mut qhead: usize = 0;

    loop {
        // 1. Unit propagation.
        let mut conflict_clause: Option<Vec<Lit>> = None;
        'prop: while qhead <= trail.len() {
            qhead = trail.len();
            let mut propagated = false;
            for (c_idx, clause) in clauses.iter().enumerate() {
                budget.charge_propagation()?;
                let mut sat = false;
                let mut unassigned: Option<Lit> = None;
                let mut num_unassigned = 0usize;
                for &lit in clause {
                    let v = (lit.unsigned_abs() as usize) - 1;
                    match assigns[v] {
                        Some(val) if val == (lit > 0) => {
                            sat = true;
                            break;
                        }
                        None => {
                            unassigned = Some(lit);
                            num_unassigned += 1;
                            if num_unassigned > 1 {
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                if sat {
                    continue;
                }
                if num_unassigned == 0 {
                    conflict_clause = Some(clause.clone());
                    break 'prop;
                }
                if num_unassigned == 1 {
                    let lit = unassigned.unwrap();
                    let v = (lit.unsigned_abs() as usize) - 1;
                    let cur_lvl = trail_lim.len() as u32;
                    assigns[v] = Some(lit > 0);
                    levels[v] = cur_lvl;
                    reasons[v] = Some(c_idx);
                    trail.push(lit);
                    propagated = true;
                }
            }
            if !propagated {
                break;
            }
        }

        // 2. If Boolean conflict, analyze 1-UIP or return UNSAT.
        if let Some(conf) = conflict_clause {
            if trail_lim.is_empty() {
                return Ok(SmtOutcome::Unsat { farkas: None });
            }
            let (learned, back_lvl) = analyze_1uip(&conf, &trail, &levels, &reasons, &clauses)?;
            backjump(
                back_lvl,
                &mut assigns,
                &mut levels,
                &mut reasons,
                &mut trail,
                &mut trail_lim,
                &mut qhead,
            );
            let c_idx = clauses.len();
            clauses.push(learned.clone());
            // Learned clause is guaranteed unit (or empty if back_lvl == 0? 1-UIP always produces unit at back_lvl).
            if let Some(unit) = find_unit(&learned, &assigns) {
                let v = (unit.unsigned_abs() as usize) - 1;
                assigns[v] = Some(unit > 0);
                levels[v] = back_lvl;
                reasons[v] = Some(c_idx);
                trail.push(unit);
            }
            continue;
        }

        // 3. Theory check (EUF + QF_LRA) on current trail.
        let mut eqs: Vec<(usize, usize, usize)> = Vec::new(); // (trail_idx, euf_a, euf_b)
        let mut neqs: Vec<(usize, usize, usize)> = Vec::new();
        let mut lra_cons: Vec<LinConstraint> = Vec::new();
        let mut lra_sources: Vec<Lit> = Vec::new();

        for (t_idx, &lit) in trail.iter().enumerate() {
            let v = (lit.unsigned_abs() as usize) - 1;
            let pos = lit > 0;
            match &atoms[v] {
                AtomKind::BoolVar | AtomKind::Tseitin => {}
                AtomKind::LinIneq(c) => {
                    lra_cons.push(if pos { c.clone() } else { c.negated() });
                    lra_sources.push(lit);
                }
                AtomKind::EufEq(a, b) => {
                    if pos {
                        eqs.push((t_idx, *a, *b));
                    } else {
                        neqs.push((t_idx, *a, *b));
                    }
                }
                AtomKind::MixedEq {
                    euf_a,
                    euf_b,
                    le_ab,
                    le_ba,
                } => {
                    if pos {
                        eqs.push((t_idx, *euf_a, *euf_b));
                        lra_cons.push(le_ab.clone());
                        lra_sources.push(lit);
                        lra_cons.push(le_ba.clone());
                        lra_sources.push(lit);
                    } else {
                        neqs.push((t_idx, *euf_a, *euf_b));
                    }
                }
            }
        }

        // 3a. EUF check.
        let euf_state = match check_euf(&lowerer.euf, &eqs, &neqs, budget)? {
            Ok(st) => st,
            Err(euf_conf) => {
                let mut lemma = Vec::new();
                for &t_idx in &euf_conf.eq_reasons {
                    lemma.push(-trail[t_idx]);
                }
                if let Some(t_idx) = euf_conf.neq_reason {
                    lemma.push(-trail[t_idx]);
                }
                if trail_lim.is_empty() {
                    return Ok(SmtOutcome::Unsat { farkas: None });
                }
                let (learned, back_lvl) = analyze_1uip(&lemma, &trail, &levels, &reasons, &clauses)?;
                backjump(
                    back_lvl,
                    &mut assigns,
                    &mut levels,
                    &mut reasons,
                    &mut trail,
                    &mut trail_lim,
                    &mut qhead,
                );
                let c_idx = clauses.len();
                clauses.push(learned.clone());
                if let Some(unit) = find_unit(&learned, &assigns) {
                    let v = (unit.unsigned_abs() as usize) - 1;
                    assigns[v] = Some(unit > 0);
                    levels[v] = back_lvl;
                    reasons[v] = Some(c_idx);
                    trail.push(unit);
                }
                continue;
            }
        };

        // 3b. Bridge EUF equalities between Real terms into LRA constraints.
        // Group UF-related Real terms by EUF representative and enforce pairwise chain equalities.
        let mut by_rep: BTreeMap<usize, Vec<(usize, &LinExpr)>> = BTreeMap::new();
        // If EUF says `a ~ b`, we only need `eqs` that exist or direct EUF class bridge!
        // Actually, if any EUF equality holds on Real terms, track which `eqs` proved it by checking each `eqs` entry, OR
        // better: for every active EUF equality `(t_idx, a, b)` on Real terms, if both `a` and `b` have LinExprs, add `lin(a) == lin(b)` with source `trail[t_idx]`!
        // And for congruence-implied equalities between `uf_real_terms` in the same EUF class, add interface lemma `(euf_eq(a,b) -> a == b)`!
        for &(eid, ref lin) in &uf_real_terms {
            by_rep.entry(euf_state.find(eid)).or_default().push((eid, lin));
        }
        let mut interface_lemma_added = false;
        for (_, group) in &by_rep {
            if group.len() < 2 {
                continue;
            }
            let (first_eid, first_lin) = group[0];
            for &(other_eid, other_lin) in &group[1..] {
                // Check if this equality is already on trail as a MixedEq or EufEq; if not, assert equivalence lemma!
                let already_on_trail = eqs.iter().any(|&(_, a, b)| {
                    (a == first_eid && b == other_eid) || (a == other_eid && b == first_eid)
                });
                let bpair = if first_eid < other_eid {
                    (first_eid, other_eid)
                } else {
                    (other_eid, first_eid)
                };
                if !already_on_trail && !bridged_pairs.contains(&bpair) {
                    // Explain which `eqs` forced `first ~ other` via check_euf with disequality `(first, other)`.
                    if let Err(conf) = check_euf(&lowerer.euf, &eqs, &[(0, first_eid, other_eid)], budget)? {
                        bridged_pairs.insert(bpair);
                        let mut premise_lits: Vec<Lit> = conf.eq_reasons.iter().map(|&idx| trail[eqs[idx].0]).collect();
                        let d1 = first_lin.sub(other_lin).le_zero_constraint(false);
                        let d2 = other_lin.sub(first_lin).le_zero_constraint(false);
                        let l1 = atoms.len() as Lit + 1;
                        atoms.push(AtomKind::LinIneq(d1));
                        let l2 = atoms.len() as Lit + 1;
                        atoms.push(AtomKind::LinIneq(d2));
                        num_vars = atoms.len();
                        assigns.resize(num_vars, None);
                        levels.resize(num_vars, 0);
                        reasons.resize(num_vars, None);
                        let mut cl1: Vec<Lit> = premise_lits.iter().map(|&l| -l).collect();
                        cl1.push(l1);
                        let mut cl2: Vec<Lit> = premise_lits.drain(..).map(|l| -l).collect();
                        cl2.push(l2);
                        clauses.push(cl1);
                        clauses.push(cl2);
                        interface_lemma_added = true;
                    }
                }
            }
        }
        if interface_lemma_added {
            continue;
        }

        // 3c. Run Exact Rational Simplex on all active `lra_cons`.
        let lra_model = match solve_lra(real_var_names.len(), &lra_cons, budget)? {
            LraResult::Sat(m) => m,
            LraResult::Unsat(cert) => {
                // If at decision level 0, we have a top-level Farkas infeasibility proof!
                if trail_lim.is_empty() {
                    return Ok(SmtOutcome::Unsat {
                        farkas: Some(FarkasWitness {
                            var_names: real_var_names,
                            constraints: lra_cons,
                            cert,
                        }),
                    });
                }
                let mut lemma_set = BTreeSet::new();
                for &(c_idx, _) in &cert.multipliers {
                    lemma_set.insert(-lra_sources[c_idx]);
                }
                let lemma: Vec<Lit> = lemma_set.into_iter().collect();
                let (learned, back_lvl) = analyze_1uip(&lemma, &trail, &levels, &reasons, &clauses)?;
                backjump(
                    back_lvl,
                    &mut assigns,
                    &mut levels,
                    &mut reasons,
                    &mut trail,
                    &mut trail_lim,
                    &mut qhead,
                );
                let c_idx = clauses.len();
                clauses.push(learned.clone());
                if let Some(unit) = find_unit(&learned, &assigns) {
                    let v = (unit.unsigned_abs() as usize) - 1;
                    assigns[v] = Some(unit > 0);
                    levels[v] = back_lvl;
                    reasons[v] = Some(c_idx);
                    trail.push(unit);
                }
                continue;
            }
        };

        // 3d. Nelson-Oppen interface equality splitting: if two Real UF terms have equal LRA values
        // but different EUF classes, split on `(u == v) \/ (u < v) \/ (v < u)`.
        let mut need_split = false;
        'split_loop: for i in 0..uf_real_terms.len() {
            for j in (i + 1)..uf_real_terms.len() {
                let (ea, ref la) = uf_real_terms[i];
                let (eb, ref lb) = uf_real_terms[j];
                if euf_state.find(ea) == euf_state.find(eb) {
                    continue;
                }
                let pair = if ea < eb { (ea, eb) } else { (eb, ea) };
                if split_pairs.contains(&pair) {
                    continue;
                }
                let va = eval_lin(la, &lra_model);
                let vb = eval_lin(lb, &lra_model);
                if va == vb {
                    split_pairs.insert(pair);
                    let diff_ab = la.sub(lb);
                    let diff_ba = lb.sub(la);
                    let eq_lit = atoms.len() as Lit + 1;
                    atoms.push(AtomKind::MixedEq {
                        euf_a: ea,
                        euf_b: eb,
                        le_ab: diff_ab.le_zero_constraint(false),
                        le_ba: diff_ba.le_zero_constraint(false),
                    });
                    let lt_ab = atoms.len() as Lit + 1;
                    atoms.push(AtomKind::LinIneq(diff_ab.le_zero_constraint(true)));
                    let lt_ba = atoms.len() as Lit + 1;
                    atoms.push(AtomKind::LinIneq(diff_ba.le_zero_constraint(true)));
                    num_vars = atoms.len();
                    assigns.resize(num_vars, None);
                    levels.resize(num_vars, 0);
                    reasons.resize(num_vars, None);
                    clauses.push(vec![eq_lit, lt_ab, lt_ba]);
                    need_split = true;
                    break 'split_loop;
                }
            }
        }
        if need_split {
            continue;
        }

        // 4. Pick next unassigned Boolean variable (prefer original / theory atoms over Tseitin).
        let mut next_var: Option<usize> = None;
        for (v, a) in assigns.iter().enumerate() {
            if a.is_none() && !matches!(atoms[v], AtomKind::Tseitin) {
                next_var = Some(v);
                break;
            }
        }
        if next_var.is_none() {
            for (v, a) in assigns.iter().enumerate() {
                if a.is_none() {
                    next_var = Some(v);
                    break;
                }
            }
        }

        let Some(dec_var) = next_var else {
            // All variables assigned and theory checks passed -> SAT!
            let mut bools = BTreeMap::new();
            for (name, &idx) in &lowerer.bool_vars {
                bools.insert(name.clone(), assigns[idx].unwrap_or(false));
            }
            let mut rats = BTreeMap::new();
            for (idx, name) in real_var_names.iter().enumerate() {
                if !name.starts_with("__smt_") && !name.starts_with("__uf_val_") {
                    rats.insert(name.clone(), lra_model[idx].clone());
                }
            }
            let mut labels = BTreeMap::new();
            for name in &lowerer.label_vars {
                let eid = lowerer.euf.intern(EufNode::Var(name.clone(), EufSort::Label), EufSort::Label);
                let rep = euf_state.find(eid);
                let mut val = format!("__lbl_{rep}");
                for (nid, node) in lowerer.euf.nodes.iter().enumerate() {
                    if euf_state.find(nid) == rep {
                        if let EufNode::LabelConst(s) = node {
                            val = s.clone();
                            break;
                        }
                    }
                }
                labels.insert(name.clone(), val);
            }
            return Ok(SmtOutcome::Sat(SmtModel {
                bools,
                rats,
                labels,
            }));
        };

        budget.charge_decision()?;
        trail_lim.push(trail.len());
        let lvl = trail_lim.len() as u32;
        assigns[dec_var] = Some(true);
        levels[dec_var] = lvl;
        reasons[dec_var] = None;
        trail.push((dec_var + 1) as Lit);
    }
}

fn eval_lin(lin: &LinExpr, model: &[Rat]) -> Rat {
    let mut acc = lin.constant.clone();
    for (&v, c) in &lin.coeffs {
        acc = acc.add(&c.mul(&model[v]));
    }
    acc
}

fn analyze_1uip(
    conflict: &[Lit],
    trail: &[Lit],
    levels: &[u32],
    reasons: &[Option<usize>],
    clauses: &[Vec<Lit>],
) -> Result<(Vec<Lit>, u32), SmtError> {
    let mut max_lvl = 0u32;
    for &l in conflict {
        let v = (l.unsigned_abs() as usize) - 1;
        if levels[v] > max_lvl {
            max_lvl = levels[v];
        }
    }
    if max_lvl == 0 {
        return Ok((Vec::new(), 0));
    }

    let mut seen = BTreeSet::new();
    let mut counter = 0usize;
    let mut out_lits = Vec::new();
    let mut cur_clause: Vec<Lit> = conflict.to_vec();
    let mut trail_idx = trail.len();
    let mut first_uip: Option<Lit> = None;

    loop {
        for &l in &cur_clause {
            let v = (l.unsigned_abs() as usize) - 1;
            if let Some(uip) = first_uip {
                if v == (uip.unsigned_abs() as usize) - 1 {
                    continue;
                }
            }
            if seen.insert(v) && levels[v] > 0 {
                if levels[v] == max_lvl {
                    counter += 1;
                } else {
                    out_lits.push(l);
                }
            }
        }

        // Walk backward along trail until we find the next seen literal at `max_lvl`.
        let pivot_lit = loop {
            if trail_idx == 0 {
                return Err(SmtError::CertError("E-SMT:1UIP"));
            }
            trail_idx -= 1;
            let l = trail[trail_idx];
            let v = (l.unsigned_abs() as usize) - 1;
            if seen.contains(&v) && levels[v] == max_lvl {
                break l;
            }
        };

        let pv = (pivot_lit.unsigned_abs() as usize) - 1;
        seen.remove(&pv);
        counter -= 1;
        if counter == 0 {
            first_uip = Some(-pivot_lit);
            break;
        }
        let reason_idx = reasons[pv].ok_or(SmtError::CertError("E-SMT:NO-REASON"))?;
        cur_clause = clauses[reason_idx]
            .iter()
            .copied()
            .filter(|&l| (l.unsigned_abs() as usize) - 1 != pv)
            .collect();
    }

    let uip = first_uip.unwrap();
    let mut learned = vec![uip];
    let mut back_lvl = 0u32;
    for l in out_lits {
        let v = (l.unsigned_abs() as usize) - 1;
        if levels[v] > back_lvl {
            back_lvl = levels[v];
        }
        learned.push(l);
    }
    Ok((learned, back_lvl))
}

fn backjump(
    target_lvl: u32,
    assigns: &mut [Option<bool>],
    levels: &mut [u32],
    reasons: &mut [Option<usize>],
    trail: &mut Vec<Lit>,
    trail_lim: &mut Vec<usize>,
    qhead: &mut usize,
) {
    let keep = if (target_lvl as usize) < trail_lim.len() {
        let k = trail_lim[target_lvl as usize];
        trail_lim.truncate(target_lvl as usize);
        k
    } else {
        trail.len()
    };
    while trail.len() > keep {
        let l = trail.pop().unwrap();
        let v = (l.unsigned_abs() as usize) - 1;
        assigns[v] = None;
        levels[v] = 0;
        reasons[v] = None;
    }
    if *qhead > trail.len() {
        *qhead = trail.len();
    }
}

fn find_unit(clause: &[Lit], assigns: &[Option<bool>]) -> Option<Lit> {
    let mut free = None;
    for &l in clause {
        let v = (l.unsigned_abs() as usize) - 1;
        match assigns[v] {
            Some(b) if b == (l > 0) => return None,
            Some(_) => {}
            None => {
                if free.is_some() {
                    return None;
                }
                free = Some(l);
            }
        }
    }
    free
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::boxed::Box;

    fn var(s: &str) -> SmtExpr {
        SmtExpr::Var(s.into())
    }
    fn rat(n: i64) -> SmtExpr {
        SmtExpr::RatLit(Rat::integer(n))
    }

    #[test]
    fn cdcl_t_disjunction_with_farkas_and_sat() {
        // ((x <= 0 /\ x >= 1) \/ (y >= 2 /\ y <= 3)) /\ x == 5
        let f = SmtExpr::And(vec![
            SmtExpr::Or(vec![
                SmtExpr::And(vec![
                    SmtExpr::Le(Box::new(var("x")), Box::new(rat(0))),
                    SmtExpr::Ge(Box::new(var("x")), Box::new(rat(1))),
                ]),
                SmtExpr::And(vec![
                    SmtExpr::Ge(Box::new(var("y")), Box::new(rat(2))),
                    SmtExpr::Le(Box::new(var("y")), Box::new(rat(3))),
                ]),
            ]),
            SmtExpr::Eq(Box::new(var("x")), Box::new(rat(5))),
        ]);
        let mut b = SolverBudget::default();
        match solve_smt(&f, &BTreeMap::new(), &mut b).unwrap() {
            SmtOutcome::Sat(m) => {
                assert_eq!(m.rats.get("x"), Some(&Rat::integer(5)));
                let y = m.rats.get("y").unwrap();
                assert!(y >= &Rat::integer(2) && y <= &Rat::integer(3));
            }
            other => panic!("expected SAT, got {other:?}"),
        }
    }

    #[test]
    fn cdcl_t_mixed_lra_and_euf_congruence_unsat() {
        // x <= y /\ y <= x /\ f(x) != f(y) => UNSAT!
        let fx = SmtExpr::UfApp {
            func: "f".into(),
            args: vec![var("x")],
        };
        let fy = SmtExpr::UfApp {
            func: "f".into(),
            args: vec![var("y")],
        };
        let f = SmtExpr::And(vec![
            SmtExpr::Le(Box::new(var("x")), Box::new(var("y"))),
            SmtExpr::Le(Box::new(var("y")), Box::new(var("x"))),
            SmtExpr::Ne(Box::new(fx), Box::new(fy)),
        ]);
        let mut b = SolverBudget::default();
        match solve_smt(&f, &BTreeMap::new(), &mut b).unwrap() {
            SmtOutcome::Unsat { .. } => {}
            other => panic!("expected UNSAT, got {other:?}"),
        }
    }

    #[test]
    fn cdcl_t_farkas_unsat_over_unbounded_rationals() {
        // x + 2*y <= 3 /\ x >= 2 /\ y > 1/2 => UNSAT with verified Farkas cert!
        let half = SmtExpr::RatLit(Rat::from_strings_normalized("1", "2").unwrap());
        let f = SmtExpr::And(vec![
            SmtExpr::Le(
                Box::new(SmtExpr::Add(vec![
                    var("x"),
                    SmtExpr::Mul(vec![rat(2), var("y")]),
                ])),
                Box::new(rat(3)),
            ),
            SmtExpr::Ge(Box::new(var("x")), Box::new(rat(2))),
            SmtExpr::Gt(Box::new(var("y")), Box::new(half)),
        ]);
        let mut b = SolverBudget::default();
        match solve_smt(&f, &BTreeMap::new(), &mut b).unwrap() {
            SmtOutcome::Unsat { farkas: Some(fw) } => {
                assert!(fw.cert.verify(&fw.constraints));
            }
            other => panic!("expected UNSAT with Farkas witness, got {other:?}"),
        }
    }

    #[test]
    fn outside_wall_nonlinear_detected() {
        // x * y >= 1
        let f = SmtExpr::Ge(
            Box::new(SmtExpr::Mul(vec![var("x"), var("y")])),
            Box::new(rat(1)),
        );
        let mut b = SolverBudget::default();
        match solve_smt(&f, &BTreeMap::new(), &mut b).unwrap() {
            SmtOutcome::OutsideWall(res) => {
                assert!(res.operators.contains(&"nonlinear_mul".to_string()));
            }
            other => panic!("expected OutsideWall, got {other:?}"),
        }
    }
}
