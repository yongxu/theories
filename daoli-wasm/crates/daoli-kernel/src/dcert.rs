//! Binary certificate format `"DCERT\x01"` codec & verifier (DESIGN.md §1.5, K-ATK-10, K-ATK-11).
//!
//! Security properties:
//! - Magic `"DCERT\x01"` + version `1` + SHA-256 integrity trailer over entire header+payload.
//! - Rejects any trailing bytes after the expected payload/checksum (`CertTrailingBytes`).
//! - Strictly iterative decoder charging `KernelBudget` (depth + traversal + alloc) BEFORE allocating.
//! - Verifier independently takes `expected_root_type` and `expected_root_eff` from the caller
//!   and checks exact definitional equality and taint bound on `root_id` (`CertRootGoalMismatch`).

use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::check::is_def_eq_with_ctx;
use crate::env::{CtorInput, DeclInput, Env, InductiveInput, Totality};
use crate::error::KernelError;
use crate::level::Level;
use crate::sha256::Sha256;
use crate::taint::{Stratum, TaintEffect};
use crate::term::{ConstId, RoleSlot, Term};

pub const DCERT_MAGIC: &[u8; 6] = b"DCERT\x01";
pub const DCERT_VERSION: u32 = 1;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertBundle {
    pub root_id: ConstId,
    pub decls: Vec<DeclInput>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedCert {
    pub root_id: ConstId,
    pub root_eff: TaintEffect,
    pub sha256: [u8; 32],
    pub steps_used: u64,
}

// ---------- Encoder (iterative) ----------

pub fn encode_dcert(bundle: &CertBundle, budget: &mut KernelBudget) -> Result<Vec<u8>, KernelError> {
    let mut out = Vec::new();
    out.extend_from_slice(DCERT_MAGIC);
    write_u32(&mut out, DCERT_VERSION);
    write_u32(&mut out, bundle.root_id);
    write_u32(&mut out, bundle.decls.len() as u32);
    for decl in &bundle.decls {
        encode_decl(&mut out, decl, budget)?;
    }
    let digest = Sha256::digest(&out);
    out.extend_from_slice(&digest);
    Ok(out)
}

fn write_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn write_str(out: &mut Vec<u8>, s: &str) {
    write_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

fn encode_taint(out: &mut Vec<u8>, t: &TaintEffect) {
    out.push(t.stratum.to_u8());
    write_u32(out, t.offers.len() as u32);
    for &o in &t.offers {
        write_u32(out, o);
    }
    write_u32(out, t.eff_vars.len() as u32);
    for &e in &t.eff_vars {
        write_u32(out, e);
    }
}

fn encode_level(out: &mut Vec<u8>, root: &Level, budget: &mut KernelBudget) -> Result<(), KernelError> {
    let mut stack: Vec<(&Level, u32)> = vec![(root, 0)];
    while let Some((node, depth)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            Level::Zero => out.push(0),
            Level::Succ(inner) => {
                out.push(1);
                stack.push((inner, depth + 1));
            }
            Level::Max(a, b) => {
                out.push(2);
                stack.push((b, depth + 1));
                stack.push((a, depth + 1));
            }
            Level::IMax(a, b) => {
                out.push(3);
                stack.push((b, depth + 1));
                stack.push((a, depth + 1));
            }
            Level::Param(p) => {
                out.push(4);
                write_u32(out, *p);
            }
        }
    }
    Ok(())
}

fn encode_term(out: &mut Vec<u8>, root: &Term, budget: &mut KernelBudget) -> Result<(), KernelError> {
    let mut stack: Vec<(&Term, u32)> = vec![(root, 0)];
    while let Some((node, depth)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            Term::Sort(l) => {
                out.push(0);
                encode_level(out, l, budget)?;
            }
            Term::Var(i) => {
                out.push(1);
                write_u32(out, *i);
            }
            Term::Const(cid, lvls, effs) => {
                out.push(2);
                write_u32(out, *cid);
                write_u32(out, lvls.len() as u32);
                for l in lvls.iter() {
                    encode_level(out, l, budget)?;
                }
                write_u32(out, effs.len() as u32);
                for e in effs.iter() {
                    encode_taint(out, e);
                }
            }
            Term::Pi {
                role,
                dom_eff,
                latent_eff,
                dom,
                cod,
            } => {
                out.push(3);
                out.push(role.to_u8());
                encode_taint(out, dom_eff);
                encode_taint(out, latent_eff);
                stack.push((cod, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::Lam {
                role,
                dom_eff,
                capture_eff,
                dom,
                body,
            } => {
                out.push(4);
                out.push(role.to_u8());
                encode_taint(out, dom_eff);
                encode_taint(out, capture_eff);
                stack.push((body, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::App(f, a) => {
                out.push(5);
                stack.push((a, depth + 1));
                stack.push((f, depth + 1));
            }
            Term::Let { dom, val, body } => {
                out.push(6);
                stack.push((body, depth + 1));
                stack.push((val, depth + 1));
                stack.push((dom, depth + 1));
            }
        }
    }
    Ok(())
}

fn encode_constraints(
    out: &mut Vec<u8>,
    constraints: &[(u32, Level)],
    budget: &mut KernelBudget,
) -> Result<(), KernelError> {
    write_u32(out, constraints.len() as u32);
    for (p, l) in constraints {
        write_u32(out, *p);
        encode_level(out, l, budget)?;
    }
    Ok(())
}

fn encode_decl(out: &mut Vec<u8>, decl: &DeclInput, budget: &mut KernelBudget) -> Result<(), KernelError> {
    match decl {
        DeclInput::Def {
            id,
            name,
            level_params,
            eff_params,
            declared_eff,
            totality,
            ty,
            val,
            transparent,
            level_constraints,
        } => {
            out.push(1);
            write_u32(out, *id);
            write_str(out, name);
            write_u32(out, *level_params);
            write_u32(out, *eff_params);
            encode_taint(out, declared_eff);
            out.push(match totality {
                Totality::Total => 0,
                Totality::Partial => 1,
            });
            out.push(if *transparent { 1 } else { 0 });
            encode_constraints(out, level_constraints, budget)?;
            encode_term(out, ty, budget)?;
            encode_term(out, val, budget)?;
        }
        DeclInput::Thm {
            id,
            name,
            level_params,
            eff_params,
            declared_eff,
            totality,
            ty,
            proof,
            level_constraints,
        } => {
            out.push(2);
            write_u32(out, *id);
            write_str(out, name);
            write_u32(out, *level_params);
            write_u32(out, *eff_params);
            encode_taint(out, declared_eff);
            out.push(match totality {
                Totality::Total => 0,
                Totality::Partial => 1,
            });
            encode_constraints(out, level_constraints, budget)?;
            encode_term(out, ty, budget)?;
            encode_term(out, proof, budget)?;
        }
        DeclInput::Inductive(ind) => {
            out.push(3);
            write_u32(out, ind.id);
            write_str(out, &ind.name);
            write_u32(out, ind.level_params);
            write_u32(out, ind.eff_params);
            encode_taint(out, &ind.declared_eff);
            write_u32(out, ind.num_params);
            write_u32(out, ind.mutual_count);
            write_u32(out, ind.rec_id);
            write_str(out, &ind.rec_name);
            encode_constraints(out, &ind.level_constraints, budget)?;
            encode_term(out, &ind.ty, budget)?;
            write_u32(out, ind.ctors.len() as u32);
            for c in &ind.ctors {
                write_u32(out, c.id);
                write_str(out, &c.name);
                encode_term(out, &c.ty, budget)?;
            }
        }
        DeclInput::Offer {
            id,
            name,
            summary,
            has_lean_anchors,
        } => {
            out.push(4);
            write_u32(out, *id);
            write_str(out, name);
            write_str(out, summary);
            out.push(if *has_lean_anchors { 1 } else { 0 });
        }
        DeclInput::Reading { id, name, summary } => {
            out.push(5);
            write_u32(out, *id);
            write_str(out, name);
            write_str(out, summary);
        }
    }
    Ok(())
}

// ---------- Decoder (strictly iterative, budget-checked before alloc) ----------

struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn read_u8(&mut self) -> Result<u8, KernelError> {
        if self.pos >= self.data.len() {
            return Err(KernelError::CertTruncated);
        }
        let b = self.data[self.pos];
        self.pos += 1;
        Ok(b)
    }

    fn read_u32(&mut self) -> Result<u32, KernelError> {
        if self.pos + 4 > self.data.len() {
            return Err(KernelError::CertTruncated);
        }
        let v = u32::from_le_bytes([
            self.data[self.pos],
            self.data[self.pos + 1],
            self.data[self.pos + 2],
            self.data[self.pos + 3],
        ]);
        self.pos += 4;
        Ok(v)
    }

    fn read_str(&mut self, budget: &mut KernelBudget) -> Result<String, KernelError> {
        let len = self.read_u32()? as usize;
        if self.pos.checked_add(len).map_or(true, |end| end > self.data.len()) {
            return Err(KernelError::CertTruncated);
        }
        budget.charge_alloc(len as u64 + 24)?;
        let slice = &self.data[self.pos..self.pos + len];
        self.pos += len;
        let s = core::str::from_utf8(slice).map_err(|_| KernelError::CertInvalidUtf8)?;
        Ok(String::from(s))
    }

    fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }
}

fn decode_taint(r: &mut Reader<'_>, budget: &mut KernelBudget) -> Result<TaintEffect, KernelError> {
    budget.charge_traversal()?;
    let s_byte = r.read_u8()?;
    let stratum = Stratum::from_u8(s_byte).ok_or(KernelError::CertInvalidTag { tag: s_byte })?;
    let offer_len = r.read_u32()? as usize;
    budget.charge_alloc(offer_len as u64 * 16)?;
    let mut offers = BTreeSet::new();
    for _ in 0..offer_len {
        budget.charge_traversal()?;
        offers.insert(r.read_u32()?);
    }
    let eff_len = r.read_u32()? as usize;
    budget.charge_alloc(eff_len as u64 * 16)?;
    let mut eff_vars = BTreeSet::new();
    for _ in 0..eff_len {
        budget.charge_traversal()?;
        eff_vars.insert(r.read_u32()?);
    }
    Ok(TaintEffect {
        stratum,
        offers,
        eff_vars,
    })
}

fn decode_level(r: &mut Reader<'_>, budget: &mut KernelBudget) -> Result<Level, KernelError> {
    enum Frame {
        Read(u32),
        BuildSucc,
        BuildMax,
        BuildIMax,
    }
    let mut stack: Vec<Frame> = vec![Frame::Read(0)];
    let mut vals: Vec<Level> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Read(depth) => {
                budget.check_depth(depth)?;
                budget.charge_traversal()?;
                let tag = r.read_u8()?;
                match tag {
                    0 => vals.push(Level::Zero),
                    1 => {
                        stack.push(Frame::BuildSucc);
                        stack.push(Frame::Read(depth + 1));
                    }
                    2 => {
                        stack.push(Frame::BuildMax);
                        stack.push(Frame::Read(depth + 1));
                        stack.push(Frame::Read(depth + 1));
                    }
                    3 => {
                        stack.push(Frame::BuildIMax);
                        stack.push(Frame::Read(depth + 1));
                        stack.push(Frame::Read(depth + 1));
                    }
                    4 => {
                        let p = r.read_u32()?;
                        vals.push(Level::Param(p));
                    }
                    other => return Err(KernelError::CertInvalidTag { tag: other }),
                }
            }
            Frame::BuildSucc => {
                let inner = vals.pop().ok_or(KernelError::CertTruncated)?;
                budget.charge_alloc(24)?;
                vals.push(Level::Succ(Box::new(inner)));
            }
            Frame::BuildMax => {
                let b = vals.pop().ok_or(KernelError::CertTruncated)?;
                let a = vals.pop().ok_or(KernelError::CertTruncated)?;
                budget.charge_alloc(32)?;
                vals.push(Level::Max(Box::new(a), Box::new(b)));
            }
            Frame::BuildIMax => {
                let b = vals.pop().ok_or(KernelError::CertTruncated)?;
                let a = vals.pop().ok_or(KernelError::CertTruncated)?;
                budget.charge_alloc(32)?;
                vals.push(Level::IMax(Box::new(a), Box::new(b)));
            }
        }
    }
    vals.pop().ok_or(KernelError::CertTruncated)
}

fn decode_term(r: &mut Reader<'_>, budget: &mut KernelBudget) -> Result<Term, KernelError> {
    enum Frame {
        Read(u32),
        BuildPi(RoleSlot, TaintEffect, TaintEffect),
        BuildLam(RoleSlot, TaintEffect, TaintEffect),
        BuildApp,
        BuildLet,
    }
    let mut stack: Vec<Frame> = vec![Frame::Read(0)];
    let mut vals: Vec<Term> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Read(depth) => {
                budget.check_depth(depth)?;
                budget.charge_traversal()?;
                let tag = r.read_u8()?;
                match tag {
                    0 => {
                        let l = decode_level(r, budget)?;
                        budget.charge_alloc(24)?;
                        vals.push(Term::Sort(l));
                    }
                    1 => {
                        let i = r.read_u32()?;
                        vals.push(Term::Var(i));
                    }
                    2 => {
                        let cid = r.read_u32()?;
                        let lvl_count = r.read_u32()? as usize;
                        budget.charge_alloc(lvl_count as u64 * 24)?;
                        let mut lvls = Vec::with_capacity(lvl_count.min(256));
                        for _ in 0..lvl_count {
                            lvls.push(decode_level(r, budget)?);
                        }
                        let eff_count = r.read_u32()? as usize;
                        budget.charge_alloc(eff_count as u64 * 32)?;
                        let mut effs = Vec::with_capacity(eff_count.min(256));
                        for _ in 0..eff_count {
                            effs.push(decode_taint(r, budget)?);
                        }
                        vals.push(Term::Const(
                            cid,
                            lvls.into_boxed_slice(),
                            effs.into_boxed_slice(),
                        ));
                    }
                    3 => {
                        let rb = r.read_u8()?;
                        let role =
                            RoleSlot::from_u8(rb).ok_or(KernelError::CertInvalidTag { tag: rb })?;
                        let dom_eff = decode_taint(r, budget)?;
                        let latent_eff = decode_taint(r, budget)?;
                        stack.push(Frame::BuildPi(role, dom_eff, latent_eff));
                        stack.push(Frame::Read(depth + 1)); // cod
                        stack.push(Frame::Read(depth + 1)); // dom
                    }
                    4 => {
                        let rb = r.read_u8()?;
                        let role =
                            RoleSlot::from_u8(rb).ok_or(KernelError::CertInvalidTag { tag: rb })?;
                        let dom_eff = decode_taint(r, budget)?;
                        let capture_eff = decode_taint(r, budget)?;
                        stack.push(Frame::BuildLam(role, dom_eff, capture_eff));
                        stack.push(Frame::Read(depth + 1)); // body
                        stack.push(Frame::Read(depth + 1)); // dom
                    }
                    5 => {
                        stack.push(Frame::BuildApp);
                        stack.push(Frame::Read(depth + 1)); // arg
                        stack.push(Frame::Read(depth + 1)); // fn
                    }
                    6 => {
                        stack.push(Frame::BuildLet);
                        stack.push(Frame::Read(depth + 1)); // body
                        stack.push(Frame::Read(depth + 1)); // val
                        stack.push(Frame::Read(depth + 1)); // dom
                    }
                    other => return Err(KernelError::CertInvalidTag { tag: other }),
                }
            }
            Frame::BuildPi(role, dom_eff, latent_eff) => {
                let cod = vals.pop().ok_or(KernelError::CertTruncated)?;
                let dom = vals.pop().ok_or(KernelError::CertTruncated)?;
                budget.charge_alloc(64)?;
                vals.push(Term::Pi {
                    role,
                    dom_eff,
                    latent_eff,
                    dom: Box::new(dom),
                    cod: Box::new(cod),
                });
            }
            Frame::BuildLam(role, dom_eff, capture_eff) => {
                let body = vals.pop().ok_or(KernelError::CertTruncated)?;
                let dom = vals.pop().ok_or(KernelError::CertTruncated)?;
                budget.charge_alloc(64)?;
                vals.push(Term::Lam {
                    role,
                    dom_eff,
                    capture_eff,
                    dom: Box::new(dom),
                    body: Box::new(body),
                });
            }
            Frame::BuildApp => {
                let a = vals.pop().ok_or(KernelError::CertTruncated)?;
                let f = vals.pop().ok_or(KernelError::CertTruncated)?;
                budget.charge_alloc(32)?;
                vals.push(Term::App(Box::new(f), Box::new(a)));
            }
            Frame::BuildLet => {
                let body = vals.pop().ok_or(KernelError::CertTruncated)?;
                let val = vals.pop().ok_or(KernelError::CertTruncated)?;
                let dom = vals.pop().ok_or(KernelError::CertTruncated)?;
                budget.charge_alloc(48)?;
                vals.push(Term::Let {
                    dom: Box::new(dom),
                    val: Box::new(val),
                    body: Box::new(body),
                });
            }
        }
    }
    vals.pop().ok_or(KernelError::CertTruncated)
}

fn decode_constraints(
    r: &mut Reader<'_>,
    budget: &mut KernelBudget,
) -> Result<Vec<(u32, Level)>, KernelError> {
    let n = r.read_u32()? as usize;
    budget.charge_alloc(n as u64 * 32)?;
    let mut out = Vec::with_capacity(n.min(256));
    for _ in 0..n {
        let p = r.read_u32()?;
        let l = decode_level(r, budget)?;
        out.push((p, l));
    }
    Ok(out)
}

fn decode_decl(r: &mut Reader<'_>, budget: &mut KernelBudget) -> Result<DeclInput, KernelError> {
    let tag = r.read_u8()?;
    match tag {
        1 => {
            let id = r.read_u32()?;
            let name = r.read_str(budget)?;
            let level_params = r.read_u32()?;
            let eff_params = r.read_u32()?;
            let declared_eff = decode_taint(r, budget)?;
            let tot = match r.read_u8()? {
                0 => Totality::Total,
                1 => Totality::Partial,
                other => return Err(KernelError::CertInvalidTag { tag: other }),
            };
            let transparent = match r.read_u8()? {
                0 => false,
                1 => true,
                other => return Err(KernelError::CertInvalidTag { tag: other }),
            };
            let level_constraints = decode_constraints(r, budget)?;
            let ty = decode_term(r, budget)?;
            let val = decode_term(r, budget)?;
            Ok(DeclInput::Def {
                id,
                name,
                level_params,
                eff_params,
                declared_eff,
                totality: tot,
                ty,
                val,
                transparent,
                level_constraints,
            })
        }
        2 => {
            let id = r.read_u32()?;
            let name = r.read_str(budget)?;
            let level_params = r.read_u32()?;
            let eff_params = r.read_u32()?;
            let declared_eff = decode_taint(r, budget)?;
            let tot = match r.read_u8()? {
                0 => Totality::Total,
                1 => Totality::Partial,
                other => return Err(KernelError::CertInvalidTag { tag: other }),
            };
            let level_constraints = decode_constraints(r, budget)?;
            let ty = decode_term(r, budget)?;
            let proof = decode_term(r, budget)?;
            Ok(DeclInput::Thm {
                id,
                name,
                level_params,
                eff_params,
                declared_eff,
                totality: tot,
                ty,
                proof,
                level_constraints,
            })
        }
        3 => {
            let id = r.read_u32()?;
            let name = r.read_str(budget)?;
            let level_params = r.read_u32()?;
            let eff_params = r.read_u32()?;
            let declared_eff = decode_taint(r, budget)?;
            let num_params = r.read_u32()?;
            let mutual_count = r.read_u32()?;
            let rec_id = r.read_u32()?;
            let rec_name = r.read_str(budget)?;
            let level_constraints = decode_constraints(r, budget)?;
            let ty = decode_term(r, budget)?;
            let ctor_count = r.read_u32()? as usize;
            budget.charge_alloc(ctor_count as u64 * 48)?;
            let mut ctors = Vec::with_capacity(ctor_count.min(256));
            for _ in 0..ctor_count {
                let cid = r.read_u32()?;
                let cname = r.read_str(budget)?;
                let cty = decode_term(r, budget)?;
                ctors.push(CtorInput {
                    id: cid,
                    name: cname,
                    ty: cty,
                });
            }
            Ok(DeclInput::Inductive(InductiveInput {
                id,
                name,
                level_params,
                eff_params,
                declared_eff,
                num_params,
                mutual_count,
                ty,
                ctors,
                rec_id,
                rec_name,
                level_constraints,
            }))
        }
        4 => {
            let id = r.read_u32()?;
            let name = r.read_str(budget)?;
            let summary = r.read_str(budget)?;
            let has_lean_anchors = match r.read_u8()? {
                0 => false,
                1 => true,
                other => return Err(KernelError::CertInvalidTag { tag: other }),
            };
            Ok(DeclInput::Offer {
                id,
                name,
                summary,
                has_lean_anchors,
            })
        }
        5 => {
            let id = r.read_u32()?;
            let name = r.read_str(budget)?;
            let summary = r.read_str(budget)?;
            Ok(DeclInput::Reading { id, name, summary })
        }
        other => Err(KernelError::CertInvalidTag { tag: other }),
    }
}

/// Decode a `"DCERT\x01"` byte slice, checking magic, version, SHA-256 checksum,
/// and exact payload consumption (rejecting any trailing bytes).
pub fn decode_dcert(
    bytes: &[u8],
    budget: &mut KernelBudget,
) -> Result<(CertBundle, [u8; 32]), KernelError> {
    if bytes.len() < DCERT_MAGIC.len() + 12 + 32 {
        return Err(KernelError::CertTruncated);
    }
    if &bytes[..6] != DCERT_MAGIC {
        return Err(KernelError::CertBadMagic);
    }
    let payload_end = bytes.len() - 32;
    let payload = &bytes[..payload_end];
    let claimed_hash = &bytes[payload_end..];
    let computed_hash = Sha256::digest(payload);
    if computed_hash.as_slice() != claimed_hash {
        return Err(KernelError::CertBadChecksum);
    }

    let mut r = Reader::new(&payload[6..]);
    let version = r.read_u32()?;
    if version != DCERT_VERSION {
        return Err(KernelError::CertBadVersion { got: version });
    }
    let root_id = r.read_u32()?;
    let decl_count = r.read_u32()? as usize;
    budget.charge_alloc(decl_count as u64 * 64)?;
    let mut decls = Vec::with_capacity(decl_count.min(256));
    for _ in 0..decl_count {
        decls.push(decode_decl(&mut r, budget)?);
    }
    if r.remaining() != 0 {
        return Err(KernelError::CertTrailingBytes {
            extra: r.remaining(),
        });
    }
    Ok((CertBundle { root_id, decls }, computed_hash))
}

/// Full independent certificate verification (K-ATK-11):
/// 1. Decodes & authenticates `"DCERT\x01"` bytes under `budget`.
/// 2. Typechecks & taint-checks every declaration sequentially into a fresh `Env`.
/// 3. Verifies `root_id` exists in `Env`, its type matches `expected_root_type`
///    (definitional equality), and its taint satisfies `root.declared_eff <= expected_root_eff`.
pub fn verify_dcert(
    bytes: &[u8],
    expected_root_type: &Term,
    expected_root_eff: &TaintEffect,
    budget: &mut KernelBudget,
) -> Result<(VerifiedCert, Env), KernelError> {
    let (bundle, sha256) = decode_dcert(bytes, budget)?;
    let mut env = Env::new();
    for decl in bundle.decls {
        env.add_decl(decl, budget)?;
    }
    let root_decl = env
        .get(bundle.root_id)
        .ok_or(KernelError::CertMissingRoot {
            root_id: bundle.root_id,
        })?;
    if !root_decl.declared_eff.le_taint(expected_root_eff) {
        return Err(KernelError::TaintDrop);
    }
    let mut ctx = Vec::new();
    let root_ty = root_decl.ty.clone_budgeted(budget)?;
    if !is_def_eq_with_ctx(&env, &mut ctx, &root_ty, expected_root_type, budget)? {
        return Err(KernelError::CertRootGoalMismatch);
    }
    let verified = VerifiedCert {
        root_id: bundle.root_id,
        root_eff: root_decl.declared_eff.clone(),
        sha256,
        steps_used: budget.steps,
    };
    Ok((verified, env))
}
