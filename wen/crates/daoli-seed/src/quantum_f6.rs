//! Wave 2 Exact `ℚ(√2, i)` Quantum `F6` Operator Layer (`对易 / 扰测 / 换位 / 序守 / 溯复`).
//!
//! Pure `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO floating-point arithmetic,
//! ZERO hardcoded story words. Mirrors `Dao.Analysis.Geometry.QuantumExactSlice`.
//!
//! Boundary guardrails:
//! - Non-commuting `扰测` measurement back-action MUST carry `includes_measurement_backaction = true`
//!   and emit `QueSubkind::ContextIncompatible` (`NONCOMMUTING_NO_JOINT_POVM`).
//! - Classical Pinsker–KL bounds are hard-refused on non-commuting CPTP channels via
//!   `E-QUANTUM-NO-CLASSICAL-PINSKER`.
//! - Infinite-dimensional von Neumann Type III₁ factors remain `[开放]`.

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use daoli_core::json::Value as V;

use crate::bigrat::BigRat;
use crate::canon::{EpistemicVerdict, QueSubkind};

/// Exact quadratic-complex element `a + b*√2 + c*i + d*√2*i` over `BigRat` (zero float).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QRoot2I {
    pub a: BigRat,
    pub b: BigRat,
    pub c: BigRat,
    pub d: BigRat,
}

impl QRoot2I {
    pub fn new(a: BigRat, b: BigRat, c: BigRat, d: BigRat) -> Self {
        Self { a, b, c, d }
    }

    pub fn zero() -> Self {
        Self {
            a: BigRat::zero(),
            b: BigRat::zero(),
            c: BigRat::zero(),
            d: BigRat::zero(),
        }
    }

    pub fn one() -> Self {
        Self {
            a: BigRat::one(),
            b: BigRat::zero(),
            c: BigRat::zero(),
            d: BigRat::zero(),
        }
    }

    pub fn of_rat(q: BigRat) -> Self {
        Self {
            a: q,
            b: BigRat::zero(),
            c: BigRat::zero(),
            d: BigRat::zero(),
        }
    }

    pub fn half() -> Self {
        Self::of_rat(BigRat::from_decimal_or_frac("1/2").unwrap())
    }

    pub fn inv_sqrt2() -> Self {
        Self {
            a: BigRat::zero(),
            b: BigRat::from_decimal_or_frac("1/2").unwrap(),
            c: BigRat::zero(),
            d: BigRat::zero(),
        }
    }

    pub fn imag_unit() -> Self {
        Self {
            a: BigRat::zero(),
            b: BigRat::zero(),
            c: BigRat::one(),
            d: BigRat::zero(),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.a.is_zero() && self.b.is_zero() && self.c.is_zero() && self.d.is_zero()
    }

    pub fn neg(&self) -> Self {
        Self {
            a: self.a.neg(),
            b: self.b.neg(),
            c: self.c.neg(),
            d: self.d.neg(),
        }
    }

    pub fn conj(&self) -> Self {
        Self {
            a: self.a.clone(),
            b: self.b.clone(),
            c: self.c.neg(),
            d: self.d.neg(),
        }
    }

    pub fn add(&self, rhs: &Self) -> Result<Self, &'static str> {
        Ok(Self {
            a: self.a.add(&rhs.a)?,
            b: self.b.add(&rhs.b)?,
            c: self.c.add(&rhs.c)?,
            d: self.d.add(&rhs.d)?,
        })
    }

    pub fn sub(&self, rhs: &Self) -> Result<Self, &'static str> {
        self.add(&rhs.neg())
    }

    pub fn mul(&self, rhs: &Self) -> Result<Self, &'static str> {
        let two = BigRat::from_i64(2);
        // real scalar part: a1 a2 + 2 b1 b2 - c1 c2 - 2 d1 d2
        let a = self
            .a
            .mul(&rhs.a)?
            .add(&two.mul(&self.b.mul(&rhs.b)?)?)?
            .sub(&self.c.mul(&rhs.c)?)?
            .sub(&two.mul(&self.d.mul(&rhs.d)?)?)?;
        // sqrt(2) part: a1 b2 + b1 a2 - c1 d2 - d1 c2
        let b = self
            .a
            .mul(&rhs.b)?
            .add(&self.b.mul(&rhs.a)?)?
            .sub(&self.c.mul(&rhs.d)?)?
            .sub(&self.d.mul(&rhs.c)?)?;
        // i part: a1 c2 + c1 a2 + 2 b1 d2 + 2 d1 b2
        let c = self
            .a
            .mul(&rhs.c)?
            .add(&self.c.mul(&rhs.a)?)?
            .add(&two.mul(&self.b.mul(&rhs.d)?)?)?
            .add(&two.mul(&self.d.mul(&rhs.b)?)?)?;
        // sqrt(2)*i part: a1 d2 + d1 a2 + b1 c2 + c1 b2
        let d = self
            .a
            .mul(&rhs.d)?
            .add(&self.d.mul(&rhs.a)?)?
            .add(&self.b.mul(&rhs.c)?)?
            .add(&self.c.mul(&rhs.b)?)?;
        Ok(Self { a, b, c, d })
    }

    /// A component left out is 0. One that is present but unreadable is an error, not 0.
    pub fn from_json(v: &V) -> Result<Self, &'static str> {
        if let Some(s) = v.string() {
            return Ok(Self::of_rat(BigRat::from_decimal_or_frac(s)?));
        }
        let part = |x: Option<&V>| match x {
            None => Ok(BigRat::zero()),
            Some(x) => crate::diff_ring::parse_rat_json(x).map_err(|e| e.code),
        };
        if let Ok(arr) = v.array() {
            if arr.is_empty() || arr.len() > 4 {
                return Err("INVALID_QMAT_CELL");
            }
            return Ok(Self {
                a: part(arr.first())?,
                b: part(arr.get(1))?,
                c: part(arr.get(2))?,
                d: part(arr.get(3))?,
            });
        }
        match v {
            V::Object(map)
                if !map.is_empty()
                    && map.keys().any(|k| k != "display")
                    && map.keys().all(|k| ["a", "b", "c", "d", "display"].contains(&k.as_str())) =>
            {
                Ok(Self {
                    a: part(v.get("a"))?,
                    b: part(v.get("b"))?,
                    c: part(v.get("c"))?,
                    d: part(v.get("d"))?,
                })
            }
            _ => Err("INVALID_QMAT_CELL"),
        }
    }

    pub fn to_json(&self) -> V {
        V::object(&[
            ("a", V::String(self.a.to_display())),
            ("b", V::String(self.b.to_display())),
            ("c", V::String(self.c.to_display())),
            ("d", V::String(self.d.to_display())),
            ("display", V::String(self.to_display())),
        ])
    }

    pub fn to_display(&self) -> String {
        if self.is_zero() {
            return String::from("0");
        }
        let mut parts: Vec<String> = Vec::new();
        if !self.a.is_zero() {
            parts.push(self.a.to_display());
        }
        if !self.b.is_zero() {
            parts.push(format!("{}*√2", self.b.to_display()));
        }
        if !self.c.is_zero() {
            parts.push(format!("{}*i", self.c.to_display()));
        }
        if !self.d.is_zero() {
            parts.push(format!("{}*√2i", self.d.to_display()));
        }
        parts.join(" + ")
    }
}

/// Exact `dim × dim` matrix over `QRoot2I`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QMat {
    pub dim: usize,
    pub entries: Vec<QRoot2I>,
}

impl QMat {
    pub fn zero(dim: usize) -> Self {
        Self {
            dim,
            entries: vec![QRoot2I::zero(); dim * dim],
        }
    }

    pub fn identity(dim: usize) -> Self {
        let mut m = Self::zero(dim);
        for i in 0..dim {
            m.set(i, i, QRoot2I::one());
        }
        m
    }

    pub fn get(&self, r: usize, c: usize) -> &QRoot2I {
        &self.entries[r * self.dim + c]
    }

    pub fn set(&mut self, r: usize, c: usize, val: QRoot2I) {
        self.entries[r * self.dim + c] = val;
    }

    pub fn is_zero(&self) -> bool {
        self.entries.iter().all(QRoot2I::is_zero)
    }

    pub fn add(&self, rhs: &Self) -> Result<Self, &'static str> {
        if self.dim != rhs.dim {
            return Err("QMAT_DIM_MISMATCH");
        }
        let mut out = Vec::with_capacity(self.entries.len());
        for (l, r) in self.entries.iter().zip(rhs.entries.iter()) {
            out.push(l.add(r)?);
        }
        Ok(Self {
            dim: self.dim,
            entries: out,
        })
    }

    pub fn sub(&self, rhs: &Self) -> Result<Self, &'static str> {
        if self.dim != rhs.dim {
            return Err("QMAT_DIM_MISMATCH");
        }
        let mut out = Vec::with_capacity(self.entries.len());
        for (l, r) in self.entries.iter().zip(rhs.entries.iter()) {
            out.push(l.sub(r)?);
        }
        Ok(Self {
            dim: self.dim,
            entries: out,
        })
    }

    pub fn scale(&self, c: &QRoot2I) -> Result<Self, &'static str> {
        let mut out = Vec::with_capacity(self.entries.len());
        for e in &self.entries {
            out.push(c.mul(e)?);
        }
        Ok(Self {
            dim: self.dim,
            entries: out,
        })
    }

    pub fn dagger(&self) -> Self {
        let mut out = Self::zero(self.dim);
        for i in 0..self.dim {
            for j in 0..self.dim {
                out.set(i, j, self.get(j, i).conj());
            }
        }
        out
    }

    pub fn mul(&self, rhs: &Self) -> Result<Self, &'static str> {
        if self.dim != rhs.dim {
            return Err("QMAT_DIM_MISMATCH");
        }
        let n = self.dim;
        let mut out = Self::zero(n);
        for i in 0..n {
            for j in 0..n {
                let mut acc = QRoot2I::zero();
                for k in 0..n {
                    let prod = self.get(i, k).mul(rhs.get(k, j))?;
                    acc = acc.add(&prod)?;
                }
                out.set(i, j, acc);
            }
        }
        Ok(out)
    }

    pub fn trace(&self) -> Result<QRoot2I, &'static str> {
        let mut acc = QRoot2I::zero();
        for i in 0..self.dim {
            acc = acc.add(self.get(i, i))?;
        }
        Ok(acc)
    }

    pub fn commutator(&self, rhs: &Self) -> Result<Self, &'static str> {
        let ab = self.mul(rhs)?;
        let ba = rhs.mul(self)?;
        ab.sub(&ba)
    }

    pub fn from_json(v: &V) -> Result<Self, &'static str> {
        if let Some(name) = v.string() {
            return named_matrix(name).ok_or("UNKNOWN_QMAT_NAME");
        }
        let rows = v.list("rows");
        let mat_rows = if rows.is_empty() {
            v.array().map_err(|_| "INVALID_QMAT_JSON")?
        } else {
            rows
        };
        let dim = mat_rows.len();
        if dim == 0 {
            return Err("EMPTY_QMAT");
        }
        let mut entries = Vec::with_capacity(dim * dim);
        for r in mat_rows {
            let cells = r.array().map_err(|_| "INVALID_QMAT_ROW")?;
            if cells.len() != dim {
                return Err("NON_SQUARE_QMAT");
            }
            for c in cells {
                entries.push(QRoot2I::from_json(c)?);
            }
        }
        Ok(Self { dim, entries })
    }

    pub fn to_json(&self) -> V {
        let mut rows = Vec::with_capacity(self.dim);
        for i in 0..self.dim {
            let mut row = Vec::with_capacity(self.dim);
            for j in 0..self.dim {
                row.push(self.get(i, j).to_json());
            }
            rows.push(V::Array(row));
        }
        V::object(&[
            ("dim", V::number(self.dim)),
            ("rows", V::Array(rows)),
        ])
    }
}

pub fn pauli_x() -> QMat {
    let mut m = QMat::zero(2);
    m.set(0, 1, QRoot2I::one());
    m.set(1, 0, QRoot2I::one());
    m
}

pub fn pauli_y() -> QMat {
    let mut m = QMat::zero(2);
    m.set(0, 1, QRoot2I::imag_unit().neg());
    m.set(1, 0, QRoot2I::imag_unit());
    m
}

pub fn pauli_z() -> QMat {
    let mut m = QMat::zero(2);
    m.set(0, 0, QRoot2I::one());
    m.set(1, 1, QRoot2I::one().neg());
    m
}

pub fn hadamard() -> QMat {
    let s = QRoot2I::inv_sqrt2();
    QMat {
        dim: 2,
        entries: vec![s.clone(), s.clone(), s.clone(), s.neg()],
    }
}

pub fn proj_z0() -> QMat {
    let mut m = QMat::zero(2);
    m.set(0, 0, QRoot2I::one());
    m
}

pub fn proj_z1() -> QMat {
    let mut m = QMat::zero(2);
    m.set(1, 1, QRoot2I::one());
    m
}

pub fn plus_state() -> QMat {
    QMat {
        dim: 2,
        entries: vec![QRoot2I::half(); 4],
    }
}

pub fn diag_state(p: BigRat) -> Result<QMat, &'static str> {
    let q = BigRat::one().sub(&p)?;
    let mut m = QMat::zero(2);
    m.set(0, 0, QRoot2I::of_rat(p));
    m.set(1, 1, QRoot2I::of_rat(q));
    Ok(m)
}

pub fn bell_phi_plus() -> QMat {
    let mut m = QMat::zero(4);
    m.set(0, 0, QRoot2I::half());
    m.set(0, 3, QRoot2I::half());
    m.set(3, 0, QRoot2I::half());
    m.set(3, 3, QRoot2I::half());
    m
}

pub fn tensor2(a: &QMat, b: &QMat) -> Result<QMat, &'static str> {
    if a.dim != 2 || b.dim != 2 {
        return Err("TENSOR2_REQUIRES_2X2");
    }
    let mut out = QMat::zero(4);
    for i in 0..4 {
        for j in 0..4 {
            let val = a.get(i / 2, j / 2).mul(b.get(i % 2, j % 2))?;
            out.set(i, j, val);
        }
    }
    Ok(out)
}

pub fn embed_local_a(a: &QMat) -> Result<QMat, &'static str> {
    tensor2(a, &QMat::identity(2))
}

pub fn embed_commutant_b(b: &QMat) -> Result<QMat, &'static str> {
    tensor2(&QMat::identity(2), b)
}

pub fn partial_trace_env_2x2(rho4: &QMat) -> Result<QMat, &'static str> {
    if rho4.dim != 4 {
        return Err("PARTIAL_TRACE_REQUIRES_4X4");
    }
    let mut out = QMat::zero(2);
    for i in 0..2 {
        for j in 0..2 {
            let s = rho4
                .get(2 * i, 2 * j)
                .add(rho4.get(2 * i + 1, 2 * j + 1))?;
            out.set(i, j, s);
        }
    }
    Ok(out)
}

pub fn apply_kraus(kraus: &[QMat], rho: &QMat) -> Result<QMat, &'static str> {
    let mut acc = QMat::zero(rho.dim);
    for k in kraus {
        let term = k.mul(rho)?.mul(&k.dagger())?;
        acc = acc.add(&term)?;
    }
    Ok(acc)
}

pub fn env_reset_kraus() -> Result<Vec<QMat>, &'static str> {
    let k0 = proj_z0();
    let mut k1 = QMat::zero(2);
    k1.set(0, 1, QRoot2I::one());
    Ok(vec![embed_commutant_b(&k0)?, embed_commutant_b(&k1)?])
}

pub fn mixed_a_with_env1() -> QMat {
    let mut m = QMat::zero(4);
    m.set(1, 1, QRoot2I::half());
    m.set(3, 3, QRoot2I::half());
    m
}

pub fn chsh_operator() -> Result<QMat, &'static str> {
    let z = pauli_z();
    let x = pauli_x();
    let b0 = z.add(&x)?.scale(&QRoot2I::inv_sqrt2())?;
    let b1 = z.sub(&x)?.scale(&QRoot2I::inv_sqrt2())?;
    let t1 = tensor2(&z, &b0)?;
    let t2 = tensor2(&z, &b1)?;
    let t3 = tensor2(&x, &b0)?;
    let t4 = tensor2(&x, &b1)?;
    t1.add(&t2)?.add(&t3.sub(&t4)?)
}

pub fn named_matrix(name: &str) -> Option<QMat> {
    match name {
        "X" | "pauliX" => Some(pauli_x()),
        "Y" | "pauliY" => Some(pauli_y()),
        "Z" | "pauliZ" => Some(pauli_z()),
        "H" | "hadamard" => Some(hadamard()),
        "P0" | "projZ0" => Some(proj_z0()),
        "P1" | "projZ1" => Some(proj_z1()),
        "I2" => Some(QMat::identity(2)),
        "I4" => Some(QMat::identity(4)),
        "plus" | "plusState" => Some(plus_state()),
        "half_diag" => diag_state(BigRat::from_decimal_or_frac("1/2").unwrap()).ok(),
        "bell_phi_plus" => Some(bell_phi_plus()),
        "mixed_a_env1" => Some(mixed_a_with_env1()),
        "chsh" => chsh_operator().ok(),
        _ => None,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CommuteReport {
    pub a: QMat,
    pub b: QMat,
    pub commutator: QMat,
    pub commutes: bool,
    pub verdict: EpistemicVerdict,
    pub que_subkind: Option<QueSubkind>,
    pub code: &'static str,
}

impl CommuteReport {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from("quantum_f6")),
            ("mode", V::from("commute")),
            ("commutes", V::Bool(self.commutes)),
            ("verdict", V::from(self.verdict.glyph())),
            ("code", V::from(self.code)),
            (
                "que_subkind",
                match self.que_subkind {
                    Some(q) => V::from(q.code()),
                    None => V::Null,
                },
            ),
            ("a", self.a.to_json()),
            ("b", self.b.to_json()),
            ("commutator", self.commutator.to_json()),
        ])
    }
}

/// `对易`: exact commutator `[A, B] = AB - BA` over `QMat(ℚ(√2, i))`.
pub fn check_commute(a: &QMat, b: &QMat) -> Result<CommuteReport, &'static str> {
    let comm = a.commutator(b)?;
    let commutes = comm.is_zero();
    Ok(CommuteReport {
        a: a.clone(),
        b: b.clone(),
        commutator: comm,
        commutes,
        verdict: if commutes {
            EpistemicVerdict::Ding
        } else {
            EpistemicVerdict::Que
        },
        que_subkind: if commutes {
            None
        } else {
            Some(QueSubkind::ContextIncompatible)
        },
        code: if commutes {
            "QUANTUM_COMMUTING_JOINT"
        } else {
            "NONCOMMUTING_NO_JOINT_POVM"
        },
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LudersMeasurementReport {
    pub rho_before: QMat,
    pub rho_after: QMat,
    pub disturbance: QMat,
    pub disturbed: bool,
    pub includes_measurement_backaction: bool,
    pub verdict: EpistemicVerdict,
    pub que_subkind: Option<QueSubkind>,
    pub code: &'static str,
}

impl LudersMeasurementReport {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from("quantum_f6")),
            ("mode", V::from("luders_measure")),
            ("disturbed", V::Bool(self.disturbed)),
            (
                "includes_measurement_backaction",
                V::Bool(self.includes_measurement_backaction),
            ),
            ("verdict", V::from(self.verdict.glyph())),
            ("code", V::from(self.code)),
            (
                "que_subkind",
                match self.que_subkind {
                    Some(q) => V::from(q.code()),
                    None => V::Null,
                },
            ),
            ("rho_before", self.rho_before.to_json()),
            ("rho_after", self.rho_after.to_json()),
            ("disturbance", self.disturbance.to_json()),
        ])
    }
}

/// `扰测`: Lüders projective measurement `P₀ ρ P₀ + P₁ ρ P₁`.
/// When disturbed (`disturbance ≠ 0`), forces `includes_measurement_backaction = true`
/// and `QueSubkind::ContextIncompatible` (`WriteFootprint ≠ ∅`).
pub fn apply_luders_measurement(
    rho: &QMat,
    proj0: &QMat,
    proj1: &QMat,
) -> Result<LudersMeasurementReport, &'static str> {
    let term0 = proj0.mul(rho)?.mul(proj0)?;
    let term1 = proj1.mul(rho)?.mul(proj1)?;
    let rho_after = term0.add(&term1)?;
    let disturbance = rho_after.sub(rho)?;
    let disturbed = !disturbance.is_zero();
    Ok(LudersMeasurementReport {
        rho_before: rho.clone(),
        rho_after,
        disturbance,
        disturbed,
        includes_measurement_backaction: disturbed,
        verdict: if disturbed {
            EpistemicVerdict::Que
        } else {
            EpistemicVerdict::Ding
        },
        que_subkind: if disturbed {
            Some(QueSubkind::ContextIncompatible)
        } else {
            None
        },
        code: if disturbed {
            "QUANTUM_MEASUREMENT_BACKACTION"
        } else {
            "QUANTUM_PROJECTIVE_ZERO_BACKACTION"
        },
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CommutantBoundaryReport {
    pub local_op: QMat,
    pub kraus: Vec<QMat>,
    pub rho_before: QMat,
    pub rho_after: QMat,
    pub tr_env_before: QMat,
    pub tr_env_after: QMat,
    pub all_kraus_commute_with_local: bool,
    pub local_reduced_invariant: bool,
    pub global_state_changed: bool,
    pub verdict: EpistemicVerdict,
    pub code: &'static str,
}

impl CommutantBoundaryReport {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from("quantum_f6")),
            ("mode", V::from("commutant_boundary")),
            (
                "all_kraus_commute_with_local",
                V::Bool(self.all_kraus_commute_with_local),
            ),
            (
                "local_reduced_invariant",
                V::Bool(self.local_reduced_invariant),
            ),
            ("global_state_changed", V::Bool(self.global_state_changed)),
            ("verdict", V::from(self.verdict.glyph())),
            ("code", V::from(self.code)),
            ("local_op", self.local_op.to_json()),
            (
                "kraus",
                V::Array(self.kraus.iter().map(QMat::to_json).collect()),
            ),
            ("rho_before", self.rho_before.to_json()),
            ("rho_after", self.rho_after.to_json()),
            ("tr_env_before", self.tr_env_before.to_json()),
            ("tr_env_after", self.tr_env_after.to_json()),
        ])
    }
}

/// `换位`: verifies `[A ⊗ I, K_j] = 0` and checks partial-trace blindness vs global state drain.
pub fn check_commutant_boundary(
    local_op: &QMat,
    kraus: &[QMat],
    rho4: &QMat,
) -> Result<CommutantBoundaryReport, &'static str> {
    let a_embedded = embed_local_a(local_op)?;
    let mut all_commute = true;
    for k in kraus {
        if !a_embedded.commutator(k)?.is_zero() {
            all_commute = false;
            break;
        }
    }
    let tr_env_before = partial_trace_env_2x2(rho4)?;
    let rho_after = apply_kraus(kraus, rho4)?;
    let tr_env_after = partial_trace_env_2x2(&rho_after)?;
    let local_reduced_invariant = tr_env_before == tr_env_after;
    let global_state_changed = *rho4 != rho_after;

    let (verdict, code) = if all_commute && local_reduced_invariant && global_state_changed {
        (EpistemicVerdict::Bi, "COMMUTANT_DRAIN_BLIND_TO_LOCAL")
    } else if all_commute && local_reduced_invariant {
        (EpistemicVerdict::Ding, "COMMUTANT_ISOLATION_PRESERVED")
    } else {
        (EpistemicVerdict::Que, "NON_COMMUTANT_LEAKAGE")
    };

    Ok(CommutantBoundaryReport {
        local_op: local_op.clone(),
        kraus: kraus.to_vec(),
        rho_before: rho4.clone(),
        rho_after,
        tr_env_before,
        tr_env_after,
        all_kraus_commute_with_local: all_commute,
        local_reduced_invariant,
        global_state_changed,
        verdict,
        code,
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BellChshReport {
    pub expectation: QRoot2I,
    pub expectation_squared_rat: BigRat,
    pub classical_bound_squared_rat: BigRat,
    pub exceeds_classical_bound: bool,
    pub verdict: EpistemicVerdict,
    pub que_subkind: QueSubkind,
    pub code: &'static str,
}

impl BellChshReport {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from("quantum_f6")),
            ("mode", V::from("bell_chsh")),
            ("expectation", self.expectation.to_json()),
            (
                "expectation_squared",
                V::String(self.expectation_squared_rat.to_display()),
            ),
            (
                "classical_bound_squared",
                V::String(self.classical_bound_squared_rat.to_display()),
            ),
            ("exceeds_classical_bound", V::Bool(self.exceeds_classical_bound)),
            ("verdict", V::from(self.verdict.glyph())),
            ("que_subkind", V::from(self.que_subkind.code())),
            ("code", V::from(self.code)),
        ])
    }
}

/// Exact Bell CHSH holonomy check (`|Φ⁺⟩`, exact `2√2`, `8 > 4` classical bound violation).
pub fn check_bell_chsh() -> Result<BellChshReport, &'static str> {
    let rho = bell_phi_plus();
    let op = chsh_operator()?;
    let expectation = rho.mul(&op)?.trace()?;
    // If purely √2 multiple `0 + b*√2`, exact square is `2 * b^2`.
    let two = BigRat::from_i64(2);
    let sq = two.mul(&expectation.b.mul(&expectation.b)?)?;
    let cls_sq = BigRat::from_i64(4);
    let exceeds = expectation.a.is_zero()
        && expectation.c.is_zero()
        && expectation.d.is_zero()
        && sq > cls_sq;
    Ok(BellChshReport {
        expectation,
        expectation_squared_rat: sq,
        classical_bound_squared_rat: cls_sq,
        exceeds_classical_bound: exceeds,
        verdict: EpistemicVerdict::Que,
        que_subkind: QueSubkind::ContextIncompatible,
        code: "BELL_CHSH_CONTEXTUAL_OBSTRUCTION",
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SeqProdReport {
    pub sqrt_g: QMat,
    pub trajectory: Vec<QMat>,
    pub fixed_face_holds: bool,
    pub face_expectation: QRoot2I,
    pub verdict: EpistemicVerdict,
    pub code: &'static str,
}

impl SeqProdReport {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from("quantum_f6")),
            ("mode", V::from("seq_prod")),
            ("sqrt_g", self.sqrt_g.to_json()),
            (
                "trajectory",
                V::Array(self.trajectory.iter().map(QMat::to_json).collect()),
            ),
            ("fixed_face_holds", V::Bool(self.fixed_face_holds)),
            ("face_expectation", self.face_expectation.to_json()),
            ("verdict", V::from(self.verdict.glyph())),
            ("code", V::from(self.code)),
        ])
    }
}

/// `序守`: Heisenberg sequential-product persistence `E_{k+1} = √G Φ*(E_k) √G`.
pub fn run_seq_prod_chain(
    sqrt_g: &QMat,
    kraus_dual: &[QMat],
    e0: &QMat,
    steps: usize,
) -> Result<SeqProdReport, &'static str> {
    let n_steps = steps.max(1).min(16);
    let mut traj = Vec::with_capacity(n_steps + 1);
    let mut cur = e0.clone();
    traj.push(cur.clone());
    for _ in 0..n_steps {
        let dual_e = apply_kraus(kraus_dual, &cur)?;
        cur = sqrt_g.mul(&dual_e)?.mul(sqrt_g)?;
        traj.push(cur.clone());
    }
    let last = traj.last().unwrap();
    let prev = &traj[traj.len() - 2];
    let fixed_face_holds = last == prev;
    let face_expectation = sqrt_g.mul(last)?.trace()?;
    Ok(SeqProdReport {
        sqrt_g: sqrt_g.clone(),
        trajectory: traj,
        fixed_face_holds,
        face_expectation,
        verdict: if fixed_face_holds {
            EpistemicVerdict::Ding
        } else {
            EpistemicVerdict::Que
        },
        code: if fixed_face_holds {
            "QUANTUM_SEQ_PROD_FIXED_FACE"
        } else {
            "QUANTUM_SEQ_PROD_NOT_FIXED"
        },
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PetzRecoveryReport {
    pub prior_p: BigRat,
    pub input_state: QMat,
    pub recovered_state: QMat,
    pub residual: QMat,
    pub exact_prior_fixed: bool,
    pub classical_pinsker_refused: bool,
    pub verdict: EpistemicVerdict,
    pub error_code: &'static str,
}

impl PetzRecoveryReport {
    pub fn to_json(&self) -> V {
        V::object(&[
            ("kind", V::from("quantum_f6")),
            ("mode", V::from("petz_recovery")),
            ("prior_p", V::String(self.prior_p.to_display())),
            ("input_state", self.input_state.to_json()),
            ("recovered_state", self.recovered_state.to_json()),
            ("residual", self.residual.to_json()),
            ("exact_prior_fixed", V::Bool(self.exact_prior_fixed)),
            (
                "classical_pinsker_refused",
                V::Bool(self.classical_pinsker_refused),
            ),
            ("verdict", V::from(self.verdict.glyph())),
            ("error_code", V::from(self.error_code)),
        ])
    }
}

/// `溯复`: prior-dependent Petz recovery + hard refusal of classical Pinsker–KL transfer.
pub fn check_petz_recovery(
    prior_p: BigRat,
    state_kind: &str,
    request_classical_pinsker: bool,
) -> Result<PetzRecoveryReport, &'static str> {
    let input_state = match state_kind {
        "plus" | "noncommuting_plus" => plus_state(),
        _ => diag_state(prior_p.clone())?,
    };
    let p0 = proj_z0();
    let p1 = proj_z1();
    let recovered_state = p0.mul(&input_state)?.mul(&p0)?.add(&p1.mul(&input_state)?.mul(&p1)?)?;
    let residual = recovered_state.sub(&input_state)?;
    let exact_prior_fixed = residual.is_zero();

    if request_classical_pinsker {
        return Ok(PetzRecoveryReport {
            prior_p,
            input_state,
            recovered_state,
            residual,
            exact_prior_fixed: false,
            classical_pinsker_refused: true,
            verdict: EpistemicVerdict::Bei,
            error_code: "E-QUANTUM-NO-CLASSICAL-PINSKER",
        });
    }

    Ok(PetzRecoveryReport {
        prior_p,
        input_state,
        recovered_state,
        residual,
        exact_prior_fixed,
        classical_pinsker_refused: false,
        verdict: if exact_prior_fixed {
            EpistemicVerdict::Ding
        } else {
            EpistemicVerdict::Que
        },
        error_code: if exact_prior_fixed {
            "PETZ_DIAGONAL_EXACT_FIXED"
        } else {
            "QUANTUM_DEPHASE_COHERENCE_LOST"
        },
    })
}
