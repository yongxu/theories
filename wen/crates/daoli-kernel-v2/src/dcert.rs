//! Lossless binary certificate (`"DCERT\x02"`) and independent goal frame (`"DGOAL\x02"`)
//! codec & root-bound verifier (`verify_dcert_v2`).
//!
//! Security properties:
//! - Magic `"DCERT\x02"` / `"DGOAL\x02"` + version `2` + FIPS 180-4 SHA-256 integrity trailer.
//! - Rejects any trailing bytes (`E-CERT-TRAILING-BYTES`) and checksum mismatches (`E-CERT-BAD-CHECKSUM`).
//! - Losslessly encodes full `WallTaint`, unbounded `PrecondHeader`, `RankProof`, `Quote`,
//!   inductives (`Sum`, etc.), `ExecDecl`, `ChronicleNotice`, and `StanceDecl`.
//! - `verify_dcert_v2` checks:
//!   1. All declarations in the cert bundle verify cleanly in a fresh `Env`;
//!   2. Root ID matches goal frame (`E-CERT-ROOT-MISMATCH`);
//!   3. Root `WallTaint` satisfies `root.taint <= goal.expected_taint`;
//!   4. Root `PrecondHeader` matches goal frame exactly (`E-CERT-PRECOND-MISMATCH`);
//!   5. Root type is definitionally equal to `goal.expected_ty` (`E-CERT-ROOT-MISMATCH`).

use alloc::boxed::Box;
use alloc::string::String;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::check::is_def_eq_with_ctx;
use crate::env::{
    CtorInputV2, DeclInputV2, DeclKindV2, Env, InductiveInputV2, RankProof, StageOpenCert,
};
use crate::inhabit::construct_posit_inhabitant;
use crate::lean_export::collect_cone;
use crate::error::KernelErrorV2;
use crate::level::Level;
use crate::precond::{PrecondExpr, PrecondHeader};
use crate::sha256::Sha256;
use crate::taint::WallTaint;
use crate::term::{ConstId, RoleSlot, Term};

pub const DCERT_V2_MAGIC: &[u8; 6] = b"DCERT\x02";
pub const DGOAL_V2_MAGIC: &[u8; 6] = b"DGOAL\x02";
pub const DCERT_V2_VERSION: u32 = 2;

/// Complete lossless v2 certificate bundle.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertBundleV2 {
    pub root_id: ConstId,
    pub decls: Vec<DeclInputV2>,
}

/// Independent caller-supplied goal frame (`"DGOAL\x02"`) produced by `daoli-wen4-goal`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GoalFrameV2 {
    pub root_id: ConstId,
    pub expected_level_params: u32,
    pub expected_taint: WallTaint,
    pub expected_precond: PrecondHeader,
    pub expected_ty: Term,
}

/// Receipt returned after full kernel verification of a `"DCERT\x02"` certificate.
#[derive(Clone, Debug)]
pub struct VerifiedCertV2 {
    pub root_id: ConstId,
    pub root_taint: WallTaint,
    pub root_precond: PrecondHeader,
    pub uses_host_analysis: bool,
    pub sha256: [u8; 32],
    pub steps_used: u64,
    pub env: Env,
    /// Computed once by the verifier; read through [`VerifiedCertV2::is_pure_badge`].
    pure_badge: bool,
}

impl VerifiedCertV2 {
    /// The one answer to "is this a pure `理 [S1]` result?". True iff the root's taint is pure,
    /// and nothing in the root's transitive cone is impure, uses or is a `HostAnalysisBridge`
    /// (`归图`, an anchor the kernel does not check), or is an `AnalogyBridge` without an
    /// inhabitant (refused at admission already; checked again here). Decide purity with this,
    /// never with `root_taint.is_pure_s1()` alone: a host-bridge cone has pure taint.
    pub fn is_pure_badge(&self) -> bool {
        self.pure_badge
    }
}

/// Fail-closed cone scan behind [`VerifiedCertV2::is_pure_badge`].
fn cone_is_pure_badge(env: &Env, root_id: ConstId, budget: &mut KernelBudget) -> bool {
    let Ok(cone) = collect_cone(env, root_id, budget) else {
        return false;
    };
    for id in cone {
        let Some(decl) = env.get(id) else {
            return false;
        };
        if !decl.taint.is_pure_s1() || decl.uses_host_analysis {
            return false;
        }
        match &decl.kind {
            DeclKindV2::HostAnalysisBridge { .. } => return false,
            DeclKindV2::AnalogyBridge { .. } => {
                if !matches!(construct_posit_inhabitant(env, &decl.ty, budget), Ok(Some(_))) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

/// The pure badge of `root_id` in an environment admitted without a goal frame (the same
/// answer [`VerifiedCertV2::is_pure_badge`] gives after goal-bound verification): pure root
/// taint, no host analysis at the root, and a pure cone. Fail-closed: an unknown root, or a
/// scan that runs out of `budget`, is not pure. Run it on a fresh budget if the caller reports
/// the verification's own step count.
pub fn env_root_pure_badge(env: &Env, root_id: ConstId, budget: &mut KernelBudget) -> bool {
    let Some(root) = env.get(root_id) else {
        return false;
    };
    root.taint.is_pure_s1() && !root.uses_host_analysis && cone_is_pure_badge(env, root_id, budget)
}

// ============================================================================
// Low-level lossless binary writer / reader
// ============================================================================

fn write_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn write_bool(out: &mut Vec<u8>, b: bool) {
    out.push(if b { 1 } else { 0 });
}

fn write_str(out: &mut Vec<u8>, s: &str) {
    write_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

fn write_opt_u32(out: &mut Vec<u8>, v: Option<u32>) {
    match v {
        None => out.push(0),
        Some(n) => {
            out.push(1);
            write_u32(out, n);
        }
    }
}

fn encode_taint(out: &mut Vec<u8>, t: WallTaint) {
    // Explicit 4 lossless boolean bytes — zero bit-packing tricks.
    write_bool(out, t.has_s2);
    write_bool(out, t.has_s3);
    write_bool(out, t.has_u);
    write_bool(out, t.has_eff);
}

fn encode_precond_expr(
    out: &mut Vec<u8>,
    expr: &PrecondExpr,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    budget.check_depth(depth)?;
    budget.charge_traversal()?;
    match expr {
        PrecondExpr::Top => out.push(0),
        PrecondExpr::DomainSub { sub, sup } => {
            out.push(1);
            write_str(out, sub);
            write_str(out, sup);
        }
        PrecondExpr::HorizonClosed { window, claim } => {
            out.push(2);
            write_str(out, window);
            write_str(out, claim);
        }
        PrecondExpr::ScaleLeq { lhs, rhs } => {
            out.push(3);
            write_str(out, lhs);
            write_str(out, rhs);
        }
        PrecondExpr::SurgicalIso { channel, scope } => {
            out.push(4);
            write_str(out, channel);
            write_str(out, scope);
        }
        PrecondExpr::CoverGlued { atlas } => {
            out.push(5);
            write_str(out, atlas);
        }
        PrecondExpr::YuanPermitted { stance } => {
            out.push(6);
            write_str(out, stance);
        }
        PrecondExpr::And(items) => {
            out.push(7);
            write_u32(out, items.len() as u32);
            for item in items {
                encode_precond_expr(out, item, depth + 1, budget)?;
            }
        }
        PrecondExpr::Or(items) => {
            out.push(8);
            write_u32(out, items.len() as u32);
            for item in items {
                encode_precond_expr(out, item, depth + 1, budget)?;
            }
        }
        PrecondExpr::Refines { base, extra } => {
            out.push(9);
            encode_precond_expr(out, base, depth + 1, budget)?;
            encode_precond_expr(out, extra, depth + 1, budget)?;
        }
        PrecondExpr::YuDualLedger {
            yu_name,
            preserved,
            discarded,
        } => {
            out.push(10);
            write_str(out, yu_name);
            write_u32(out, preserved.len() as u32);
            for p in preserved {
                write_str(out, p);
            }
            write_u32(out, discarded.len() as u32);
            for d in discarded {
                write_str(out, d);
            }
        }
    }
    Ok(())
}

fn encode_precond_header(
    out: &mut Vec<u8>,
    h: &PrecondHeader,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    write_opt_u32(out, h.refines_decl);
    encode_precond_expr(out, &h.expr, 0, budget)
}

fn encode_level(
    out: &mut Vec<u8>,
    l: &Level,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    budget.check_depth(depth)?;
    budget.charge_traversal()?;
    match l {
        Level::Zero => out.push(0),
        Level::Succ(inner) => {
            out.push(1);
            encode_level(out, inner, depth + 1, budget)?;
        }
        Level::Max(a, b) => {
            out.push(2);
            encode_level(out, a, depth + 1, budget)?;
            encode_level(out, b, depth + 1, budget)?;
        }
        Level::IMax(a, b) => {
            out.push(3);
            encode_level(out, a, depth + 1, budget)?;
            encode_level(out, b, depth + 1, budget)?;
        }
        Level::Param(p) => {
            out.push(4);
            write_u32(out, *p);
        }
    }
    Ok(())
}

fn encode_level_constraints(
    out: &mut Vec<u8>,
    cs: &[(u32, Level)],
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    write_u32(out, cs.len() as u32);
    for (p, rhs) in cs {
        write_u32(out, *p);
        encode_level(out, rhs, 0, budget)?;
    }
    Ok(())
}

fn encode_term(
    out: &mut Vec<u8>,
    t: &Term,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    budget.check_depth(depth)?;
    budget.charge_traversal()?;
    match t {
        Term::Sort(l) => {
            out.push(0);
            encode_level(out, l, depth + 1, budget)?;
        }
        Term::Var(i) => {
            out.push(1);
            write_u32(out, *i);
        }
        Term::Const(id, ls) => {
            out.push(2);
            write_u32(out, *id);
            write_u32(out, ls.len() as u32);
            for l in ls {
                encode_level(out, l, depth + 1, budget)?;
            }
        }
        Term::Pi { role, dom, cod } => {
            out.push(3);
            out.push(role.to_u8());
            encode_term(out, dom, depth + 1, budget)?;
            encode_term(out, cod, depth + 1, budget)?;
        }
        Term::Lam { role, dom, body } => {
            out.push(4);
            out.push(role.to_u8());
            encode_term(out, dom, depth + 1, budget)?;
            encode_term(out, body, depth + 1, budget)?;
        }
        Term::App(f, a) => {
            out.push(5);
            encode_term(out, f, depth + 1, budget)?;
            encode_term(out, a, depth + 1, budget)?;
        }
        Term::Let { dom, val, body } => {
            out.push(6);
            encode_term(out, dom, depth + 1, budget)?;
            encode_term(out, val, depth + 1, budget)?;
            encode_term(out, body, depth + 1, budget)?;
        }
        Term::Quote {
            meta_stratum,
            target_stratum,
            inner,
        } => {
            out.push(7);
            write_u32(out, *meta_stratum);
            write_u32(out, *target_stratum);
            encode_term(out, inner, depth + 1, budget)?;
        }
    }
    Ok(())
}

fn encode_decl(
    out: &mut Vec<u8>,
    decl: &DeclInputV2,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    match decl {
        DeclInputV2::Def {
            id,
            name,
            level_params,
            level_constraints,
            taint,
            precond,
            stratum,
            ty,
            val,
            transparent,
        } => {
            out.push(0);
            write_u32(out, *id);
            write_str(out, name);
            write_u32(out, *level_params);
            encode_level_constraints(out, level_constraints, budget)?;
            encode_taint(out, *taint);
            encode_precond_header(out, precond, budget)?;
            write_opt_u32(out, *stratum);
            encode_term(out, ty, 0, budget)?;
            encode_term(out, val, 0, budget)?;
            write_bool(out, *transparent);
        }
        DeclInputV2::Theorem {
            id,
            name,
            level_params,
            level_constraints,
            taint,
            precond,
            stratum,
            ty,
            proof,
        } => {
            out.push(1);
            write_u32(out, *id);
            write_str(out, name);
            write_u32(out, *level_params);
            encode_level_constraints(out, level_constraints, budget)?;
            encode_taint(out, *taint);
            encode_precond_header(out, precond, budget)?;
            write_opt_u32(out, *stratum);
            encode_term(out, ty, 0, budget)?;
            encode_term(out, proof, 0, budget)?;
        }
        DeclInputV2::Inductive(ind) => {
            out.push(2);
            write_u32(out, ind.id);
            write_str(out, &ind.name);
            write_u32(out, ind.level_params);
            encode_level_constraints(out, &ind.level_constraints, budget)?;
            encode_taint(out, ind.taint);
            encode_precond_header(out, &ind.precond, budget)?;
            write_opt_u32(out, ind.stratum);
            write_u32(out, ind.num_params);
            encode_term(out, &ind.ty, 0, budget)?;
            write_u32(out, ind.ctors.len() as u32);
            for c in &ind.ctors {
                write_u32(out, c.id);
                write_str(out, &c.name);
                encode_term(out, &c.ty, 0, budget)?;
            }
            write_u32(out, ind.rec_id);
            write_str(out, &ind.rec_name);
        }
        DeclInputV2::ExecDecl {
            id,
            name,
            level_params,
            level_constraints,
            taint,
            precond,
            ty,
            exec_body,
            rank_proof,
        } => {
            out.push(3);
            write_u32(out, *id);
            write_str(out, name);
            write_u32(out, *level_params);
            encode_level_constraints(out, level_constraints, budget)?;
            encode_taint(out, *taint);
            encode_precond_header(out, precond, budget)?;
            encode_term(out, ty, 0, budget)?;
            encode_term(out, exec_body, 0, budget)?;
            match rank_proof {
                None => out.push(0),
                Some(rp) => {
                    out.push(1);
                    encode_term(out, &rp.total_val, 0, budget)?;
                    encode_term(out, &rp.rank_fn, 0, budget)?;
                    encode_term(out, &rp.descent_prop, 0, budget)?;
                    encode_term(out, &rp.descent_proof, 0, budget)?;
                }
            }
        }
        DeclInputV2::ChronicleNotice {
            id,
            name,
            precond,
            summary,
            source_tag,
        } => {
            out.push(4);
            write_u32(out, *id);
            write_str(out, name);
            encode_precond_header(out, precond, budget)?;
            write_str(out, summary);
            write_str(out, source_tag);
        }
        DeclInputV2::StanceDecl {
            id,
            name,
            precond,
            summary,
        } => {
            out.push(5);
            write_u32(out, *id);
            write_str(out, name);
            encode_precond_header(out, precond, budget)?;
            write_str(out, summary);
        }
        DeclInputV2::HostAnalysisBridge {
            id,
            name,
            level_params,
            level_constraints,
            taint,
            precond,
            stratum,
            ty,
            host_module,
            host_theorem,
            axiom_profile,
        } => {
            out.push(6);
            write_u32(out, *id);
            write_str(out, name);
            write_u32(out, *level_params);
            encode_level_constraints(out, level_constraints, budget)?;
            encode_taint(out, *taint);
            encode_precond_header(out, precond, budget)?;
            write_opt_u32(out, *stratum);
            encode_term(out, ty, 0, budget)?;
            write_str(out, host_module);
            write_str(out, host_theorem);
            write_str(out, axiom_profile);
        }
        DeclInputV2::AnalogyBridge {
            id,
            name,
            level_params,
            level_constraints,
            taint,
            precond,
            ty,
            source_domain,
            target_domain,
            preserved_qi,
            discarded_lieyun,
            discarded_consts,
        } => {
            out.push(7);
            write_u32(out, *id);
            write_str(out, name);
            write_u32(out, *level_params);
            encode_level_constraints(out, level_constraints, budget)?;
            encode_taint(out, *taint);
            encode_precond_header(out, precond, budget)?;
            encode_term(out, ty, 0, budget)?;
            write_str(out, source_domain);
            write_str(out, target_domain);
            write_u32(out, preserved_qi.len() as u32);
            for p in preserved_qi {
                write_str(out, p);
            }
            write_u32(out, discarded_lieyun.len() as u32);
            for d in discarded_lieyun {
                write_str(out, d);
            }
            write_u32(out, discarded_consts.len() as u32);
            for &cid in discarded_consts {
                write_u32(out, cid);
            }
        }
        DeclInputV2::StageOpen {
            id,
            name,
            level_params,
            level_constraints,
            taint,
            precond,
            stratum,
            from_stage,
            to_stage_ty,
            cert,
        } => {
            out.push(8);
            write_u32(out, *id);
            write_str(out, name);
            write_u32(out, *level_params);
            encode_level_constraints(out, level_constraints, budget)?;
            encode_taint(out, *taint);
            encode_precond_header(out, precond, budget)?;
            write_opt_u32(out, *stratum);
            encode_term(out, from_stage, 0, budget)?;
            encode_term(out, to_stage_ty, 0, budget)?;
            encode_term(out, &cert.proj_state, 0, budget)?;
            encode_term(out, &cert.embed_state, 0, budget)?;
            encode_term(out, &cert.section_prop, 0, budget)?;
            encode_term(out, &cert.section_proof, 0, budget)?;
            encode_term(out, &cert.gap_prop, 0, budget)?;
            encode_term(out, &cert.gap_proof, 0, budget)?;
            match (&cert.gluing_prop, &cert.gluing_proof) {
                (None, None) => out.push(0),
                (Some(gp), Some(gpf)) => {
                    out.push(1);
                    encode_term(out, gp, 0, budget)?;
                    encode_term(out, gpf, 0, budget)?;
                }
                _ => {
                    return Err(KernelErrorV2::InvalidStageOpen {
                        decl_id: *id,
                        reason: alloc::string::String::from(
                            "gluing_prop and gluing_proof must match",
                        ),
                    });
                }
            }
        }
    }
    Ok(())
}

/// Encode a `CertBundleV2` into lossless `"DCERT\x02"` bytes with SHA-256 integrity trailer.
pub fn encode_dcert_v2(
    bundle: &CertBundleV2,
    budget: &mut KernelBudget,
) -> Result<Vec<u8>, KernelErrorV2> {
    let mut out = Vec::new();
    out.extend_from_slice(DCERT_V2_MAGIC);
    write_u32(&mut out, DCERT_V2_VERSION);
    write_u32(&mut out, bundle.root_id);
    write_u32(&mut out, bundle.decls.len() as u32);
    for decl in &bundle.decls {
        encode_decl(&mut out, decl, budget)?;
    }
    let digest = Sha256::digest(&out);
    out.extend_from_slice(&digest);
    Ok(out)
}

/// Encode a `GoalFrameV2` into lossless `"DGOAL\x02"` bytes with SHA-256 integrity trailer.
pub fn encode_goal_v2(
    goal: &GoalFrameV2,
    budget: &mut KernelBudget,
) -> Result<Vec<u8>, KernelErrorV2> {
    let mut out = Vec::new();
    out.extend_from_slice(DGOAL_V2_MAGIC);
    write_u32(&mut out, DCERT_V2_VERSION);
    write_u32(&mut out, goal.root_id);
    write_u32(&mut out, goal.expected_level_params);
    encode_taint(&mut out, goal.expected_taint);
    encode_precond_header(&mut out, &goal.expected_precond, budget)?;
    encode_term(&mut out, &goal.expected_ty, 0, budget)?;
    let digest = Sha256::digest(&out);
    out.extend_from_slice(&digest);
    Ok(out)
}

// ============================================================================
// Decoder
// ============================================================================

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn read_u8(&mut self) -> Result<u8, KernelErrorV2> {
        if self.pos >= self.bytes.len() {
            return Err(KernelErrorV2::CertUnexpectedEof);
        }
        let b = self.bytes[self.pos];
        self.pos += 1;
        Ok(b)
    }

    fn read_bool(&mut self) -> Result<bool, KernelErrorV2> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            tag => Err(KernelErrorV2::CertInvalidTag { tag }),
        }
    }

    fn read_u32(&mut self) -> Result<u32, KernelErrorV2> {
        if self.pos + 4 > self.bytes.len() {
            return Err(KernelErrorV2::CertUnexpectedEof);
        }
        let v = u32::from_le_bytes([
            self.bytes[self.pos],
            self.bytes[self.pos + 1],
            self.bytes[self.pos + 2],
            self.bytes[self.pos + 3],
        ]);
        self.pos += 4;
        Ok(v)
    }

    fn read_opt_u32(&mut self) -> Result<Option<u32>, KernelErrorV2> {
        match self.read_u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.read_u32()?)),
            tag => Err(KernelErrorV2::CertInvalidTag { tag }),
        }
    }

    fn read_str(&mut self) -> Result<String, KernelErrorV2> {
        let len = self.read_u32()? as usize;
        if self.pos + len > self.bytes.len() {
            return Err(KernelErrorV2::CertUnexpectedEof);
        }
        let slice = &self.bytes[self.pos..self.pos + len];
        self.pos += len;
        let s = core::str::from_utf8(slice).map_err(|_| KernelErrorV2::CertInvalidUtf8)?;
        Ok(String::from(s))
    }

    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }
}

fn decode_taint(r: &mut Reader<'_>) -> Result<WallTaint, KernelErrorV2> {
    Ok(WallTaint {
        has_s2: r.read_bool()?,
        has_s3: r.read_bool()?,
        has_u: r.read_bool()?,
        has_eff: r.read_bool()?,
    })
}

fn decode_precond_expr(
    r: &mut Reader<'_>,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<PrecondExpr, KernelErrorV2> {
    budget.check_depth(depth)?;
    budget.charge_traversal()?;
    let tag = r.read_u8()?;
    match tag {
        0 => Ok(PrecondExpr::Top),
        1 => Ok(PrecondExpr::DomainSub {
            sub: r.read_str()?,
            sup: r.read_str()?,
        }),
        2 => Ok(PrecondExpr::HorizonClosed {
            window: r.read_str()?,
            claim: r.read_str()?,
        }),
        3 => Ok(PrecondExpr::ScaleLeq {
            lhs: r.read_str()?,
            rhs: r.read_str()?,
        }),
        4 => Ok(PrecondExpr::SurgicalIso {
            channel: r.read_str()?,
            scope: r.read_str()?,
        }),
        5 => Ok(PrecondExpr::CoverGlued { atlas: r.read_str()? }),
        6 => Ok(PrecondExpr::YuanPermitted {
            stance: r.read_str()?,
        }),
        7 => {
            let n = r.read_u32()? as usize;
            let mut items = Vec::with_capacity(n.min(256));
            for _ in 0..n {
                items.push(decode_precond_expr(r, depth + 1, budget)?);
            }
            Ok(PrecondExpr::And(items))
        }
        8 => {
            let n = r.read_u32()? as usize;
            let mut items = Vec::with_capacity(n.min(256));
            for _ in 0..n {
                items.push(decode_precond_expr(r, depth + 1, budget)?);
            }
            Ok(PrecondExpr::Or(items))
        }
        9 => {
            let base = decode_precond_expr(r, depth + 1, budget)?;
            let extra = decode_precond_expr(r, depth + 1, budget)?;
            Ok(PrecondExpr::Refines {
                base: Box::new(base),
                extra: Box::new(extra),
            })
        }
        10 => {
            let yu_name = r.read_str()?;
            let np = r.read_u32()? as usize;
            let mut preserved = Vec::with_capacity(np.min(256));
            for _ in 0..np {
                preserved.push(r.read_str()?);
            }
            let nd = r.read_u32()? as usize;
            let mut discarded = Vec::with_capacity(nd.min(256));
            for _ in 0..nd {
                discarded.push(r.read_str()?);
            }
            Ok(PrecondExpr::YuDualLedger {
                yu_name,
                preserved,
                discarded,
            })
        }
        _ => Err(KernelErrorV2::CertInvalidTag { tag }),
    }
}

fn decode_precond_header(
    r: &mut Reader<'_>,
    budget: &mut KernelBudget,
) -> Result<PrecondHeader, KernelErrorV2> {
    let refines_decl = r.read_opt_u32()?;
    let expr = decode_precond_expr(r, 0, budget)?;
    Ok(PrecondHeader { expr, refines_decl })
}

fn decode_level(
    r: &mut Reader<'_>,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<Level, KernelErrorV2> {
    budget.check_depth(depth)?;
    budget.charge_traversal()?;
    let tag = r.read_u8()?;
    match tag {
        0 => Ok(Level::Zero),
        1 => Ok(Level::Succ(Box::new(decode_level(r, depth + 1, budget)?))),
        2 => {
            let a = decode_level(r, depth + 1, budget)?;
            let b = decode_level(r, depth + 1, budget)?;
            Ok(Level::Max(Box::new(a), Box::new(b)))
        }
        3 => {
            let a = decode_level(r, depth + 1, budget)?;
            let b = decode_level(r, depth + 1, budget)?;
            Ok(Level::IMax(Box::new(a), Box::new(b)))
        }
        4 => Ok(Level::Param(r.read_u32()?)),
        _ => Err(KernelErrorV2::CertInvalidTag { tag }),
    }
}

fn decode_level_constraints(
    r: &mut Reader<'_>,
    budget: &mut KernelBudget,
) -> Result<Vec<(u32, Level)>, KernelErrorV2> {
    let n = r.read_u32()? as usize;
    let mut out = Vec::with_capacity(n.min(256));
    for _ in 0..n {
        let p = r.read_u32()?;
        let rhs = decode_level(r, 0, budget)?;
        out.push((p, rhs));
    }
    Ok(out)
}

fn decode_term(
    r: &mut Reader<'_>,
    depth: u32,
    budget: &mut KernelBudget,
) -> Result<Term, KernelErrorV2> {
    budget.check_depth(depth)?;
    budget.charge_traversal()?;
    let tag = r.read_u8()?;
    match tag {
        0 => Ok(Term::Sort(decode_level(r, depth + 1, budget)?)),
        1 => Ok(Term::Var(r.read_u32()?)),
        2 => {
            let id = r.read_u32()?;
            let n = r.read_u32()? as usize;
            let mut ls = Vec::with_capacity(n.min(256));
            for _ in 0..n {
                ls.push(decode_level(r, depth + 1, budget)?);
            }
            Ok(Term::Const(id, ls))
        }
        3 => {
            let role_tag = r.read_u8()?;
            let role =
                RoleSlot::from_u8(role_tag).ok_or(KernelErrorV2::CertInvalidTag { tag: role_tag })?;
            let dom = decode_term(r, depth + 1, budget)?;
            let cod = decode_term(r, depth + 1, budget)?;
            Ok(Term::pi(role, dom, cod))
        }
        4 => {
            let role_tag = r.read_u8()?;
            let role =
                RoleSlot::from_u8(role_tag).ok_or(KernelErrorV2::CertInvalidTag { tag: role_tag })?;
            let dom = decode_term(r, depth + 1, budget)?;
            let body = decode_term(r, depth + 1, budget)?;
            Ok(Term::lam(role, dom, body))
        }
        5 => {
            let f = decode_term(r, depth + 1, budget)?;
            let a = decode_term(r, depth + 1, budget)?;
            Ok(Term::app(f, a))
        }
        6 => {
            let dom = decode_term(r, depth + 1, budget)?;
            let val = decode_term(r, depth + 1, budget)?;
            let body = decode_term(r, depth + 1, budget)?;
            Ok(Term::let_in(dom, val, body))
        }
        7 => {
            let meta_stratum = r.read_u32()?;
            let target_stratum = r.read_u32()?;
            let inner = decode_term(r, depth + 1, budget)?;
            Ok(Term::quote(meta_stratum, target_stratum, inner))
        }
        _ => Err(KernelErrorV2::CertInvalidTag { tag }),
    }
}

fn decode_decl(
    r: &mut Reader<'_>,
    budget: &mut KernelBudget,
) -> Result<DeclInputV2, KernelErrorV2> {
    let tag = r.read_u8()?;
    match tag {
        0 => Ok(DeclInputV2::Def {
            id: r.read_u32()?,
            name: r.read_str()?,
            level_params: r.read_u32()?,
            level_constraints: decode_level_constraints(r, budget)?,
            taint: decode_taint(r)?,
            precond: decode_precond_header(r, budget)?,
            stratum: r.read_opt_u32()?,
            ty: decode_term(r, 0, budget)?,
            val: decode_term(r, 0, budget)?,
            transparent: r.read_bool()?,
        }),
        1 => Ok(DeclInputV2::Theorem {
            id: r.read_u32()?,
            name: r.read_str()?,
            level_params: r.read_u32()?,
            level_constraints: decode_level_constraints(r, budget)?,
            taint: decode_taint(r)?,
            precond: decode_precond_header(r, budget)?,
            stratum: r.read_opt_u32()?,
            ty: decode_term(r, 0, budget)?,
            proof: decode_term(r, 0, budget)?,
        }),
        2 => {
            let id = r.read_u32()?;
            let name = r.read_str()?;
            let level_params = r.read_u32()?;
            let level_constraints = decode_level_constraints(r, budget)?;
            let taint = decode_taint(r)?;
            let precond = decode_precond_header(r, budget)?;
            let stratum = r.read_opt_u32()?;
            let num_params = r.read_u32()?;
            let ty = decode_term(r, 0, budget)?;
            let ctor_count = r.read_u32()? as usize;
            let mut ctors = Vec::with_capacity(ctor_count.min(256));
            for _ in 0..ctor_count {
                ctors.push(CtorInputV2 {
                    id: r.read_u32()?,
                    name: r.read_str()?,
                    ty: decode_term(r, 0, budget)?,
                });
            }
            let rec_id = r.read_u32()?;
            let rec_name = r.read_str()?;
            Ok(DeclInputV2::Inductive(InductiveInputV2 {
                id,
                name,
                level_params,
                level_constraints,
                taint,
                precond,
                stratum,
                num_params,
                ty,
                ctors,
                rec_id,
                rec_name,
            }))
        }
        3 => {
            let id = r.read_u32()?;
            let name = r.read_str()?;
            let level_params = r.read_u32()?;
            let level_constraints = decode_level_constraints(r, budget)?;
            let taint = decode_taint(r)?;
            let precond = decode_precond_header(r, budget)?;
            let ty = decode_term(r, 0, budget)?;
            let exec_body = decode_term(r, 0, budget)?;
            let rank_proof = match r.read_u8()? {
                0 => None,
                1 => Some(RankProof {
                    total_val: decode_term(r, 0, budget)?,
                    rank_fn: decode_term(r, 0, budget)?,
                    descent_prop: decode_term(r, 0, budget)?,
                    descent_proof: decode_term(r, 0, budget)?,
                }),
                other => return Err(KernelErrorV2::CertInvalidTag { tag: other }),
            };
            Ok(DeclInputV2::ExecDecl {
                id,
                name,
                level_params,
                level_constraints,
                taint,
                precond,
                ty,
                exec_body,
                rank_proof,
            })
        }
        4 => Ok(DeclInputV2::ChronicleNotice {
            id: r.read_u32()?,
            name: r.read_str()?,
            precond: decode_precond_header(r, budget)?,
            summary: r.read_str()?,
            source_tag: r.read_str()?,
        }),
        5 => Ok(DeclInputV2::StanceDecl {
            id: r.read_u32()?,
            name: r.read_str()?,
            precond: decode_precond_header(r, budget)?,
            summary: r.read_str()?,
        }),
        6 => {
            let id = r.read_u32()?;
            let name = r.read_str()?;
            let level_params = r.read_u32()?;
            let level_constraints = decode_level_constraints(r, budget)?;
            let taint = decode_taint(r)?;
            let precond = decode_precond_header(r, budget)?;
            let stratum = r.read_opt_u32()?;
            let ty = decode_term(r, 0, budget)?;
            let host_module = r.read_str()?;
            let host_theorem = r.read_str()?;
            let axiom_profile = r.read_str()?;
            Ok(DeclInputV2::HostAnalysisBridge {
                id,
                name,
                level_params,
                level_constraints,
                taint,
                precond,
                stratum,
                ty,
                host_module,
                host_theorem,
                axiom_profile,
            })
        }
        7 => {
            let id = r.read_u32()?;
            let name = r.read_str()?;
            let level_params = r.read_u32()?;
            let level_constraints = decode_level_constraints(r, budget)?;
            let taint = decode_taint(r)?;
            let precond = decode_precond_header(r, budget)?;
            let ty = decode_term(r, 0, budget)?;
            let source_domain = r.read_str()?;
            let target_domain = r.read_str()?;
            let np = r.read_u32()? as usize;
            let mut preserved_qi = Vec::with_capacity(np.min(256));
            for _ in 0..np {
                preserved_qi.push(r.read_str()?);
            }
            let nd = r.read_u32()? as usize;
            let mut discarded_lieyun = Vec::with_capacity(nd.min(256));
            for _ in 0..nd {
                discarded_lieyun.push(r.read_str()?);
            }
            let nc = r.read_u32()? as usize;
            let mut discarded_consts = Vec::with_capacity(nc.min(256));
            for _ in 0..nc {
                discarded_consts.push(r.read_u32()?);
            }
            Ok(DeclInputV2::AnalogyBridge {
                id,
                name,
                level_params,
                level_constraints,
                taint,
                precond,
                ty,
                source_domain,
                target_domain,
                preserved_qi,
                discarded_lieyun,
                discarded_consts,
            })
        }
        8 => {
            let id = r.read_u32()?;
            let name = r.read_str()?;
            let level_params = r.read_u32()?;
            let level_constraints = decode_level_constraints(r, budget)?;
            let taint = decode_taint(r)?;
            let precond = decode_precond_header(r, budget)?;
            let stratum = r.read_opt_u32()?;
            let from_stage = decode_term(r, 0, budget)?;
            let to_stage_ty = decode_term(r, 0, budget)?;
            let proj_state = decode_term(r, 0, budget)?;
            let embed_state = decode_term(r, 0, budget)?;
            let section_prop = decode_term(r, 0, budget)?;
            let section_proof = decode_term(r, 0, budget)?;
            let gap_prop = decode_term(r, 0, budget)?;
            let gap_proof = decode_term(r, 0, budget)?;
            let (gluing_prop, gluing_proof) = match r.read_u8()? {
                0 => (None, None),
                1 => (
                    Some(decode_term(r, 0, budget)?),
                    Some(decode_term(r, 0, budget)?),
                ),
                other => return Err(KernelErrorV2::CertInvalidTag { tag: other }),
            };
            Ok(DeclInputV2::StageOpen {
                id,
                name,
                level_params,
                level_constraints,
                taint,
                precond,
                stratum,
                from_stage,
                to_stage_ty,
                cert: StageOpenCert {
                    proj_state,
                    embed_state,
                    section_prop,
                    section_proof,
                    gap_prop,
                    gap_proof,
                    gluing_prop,
                    gluing_proof,
                },
            })
        }
        _ => Err(KernelErrorV2::CertInvalidTag { tag }),
    }
}

fn verify_envelope<'a>(bytes: &'a [u8], expected_magic: &[u8; 6]) -> Result<(&'a [u8], [u8; 32]), KernelErrorV2> {
    if bytes.len() < 6 + 4 + 32 {
        return Err(KernelErrorV2::CertUnexpectedEof);
    }
    if &bytes[..6] != expected_magic {
        return Err(KernelErrorV2::CertBadMagic);
    }
    let payload = &bytes[..bytes.len() - 32];
    let trailer = &bytes[bytes.len() - 32..];
    let computed = Sha256::digest(payload);
    if computed.as_slice() != trailer {
        return Err(KernelErrorV2::CertBadChecksum);
    }
    Ok((payload, computed))
}

/// Decode and validate checksum + trailing bytes of a `"DCERT\x02"` certificate.
pub fn decode_dcert_v2(
    bytes: &[u8],
    budget: &mut KernelBudget,
) -> Result<(CertBundleV2, [u8; 32]), KernelErrorV2> {
    let (payload, sha256) = verify_envelope(bytes, DCERT_V2_MAGIC)?;
    let mut r = Reader::new(&payload[6..]);
    let version = r.read_u32()?;
    if version != DCERT_V2_VERSION {
        return Err(KernelErrorV2::CertUnsupportedVersion { version });
    }
    let root_id = r.read_u32()?;
    let decl_count = r.read_u32()? as usize;
    let mut decls = Vec::with_capacity(decl_count.min(256));
    for _ in 0..decl_count {
        decls.push(decode_decl(&mut r, budget)?);
    }
    if r.remaining() != 0 {
        return Err(KernelErrorV2::CertTrailingBytes {
            remaining: r.remaining(),
        });
    }
    Ok((CertBundleV2 { root_id, decls }, sha256))
}

/// Decode and validate checksum + trailing bytes of an independent `"DGOAL\x02"` goal frame.
pub fn decode_goal_v2(
    bytes: &[u8],
    budget: &mut KernelBudget,
) -> Result<GoalFrameV2, KernelErrorV2> {
    let (payload, _sha) = verify_envelope(bytes, DGOAL_V2_MAGIC)?;
    let mut r = Reader::new(&payload[6..]);
    let version = r.read_u32()?;
    if version != DCERT_V2_VERSION {
        return Err(KernelErrorV2::CertUnsupportedVersion { version });
    }
    let root_id = r.read_u32()?;
    let expected_level_params = r.read_u32()?;
    let expected_taint = decode_taint(&mut r)?;
    let expected_precond = decode_precond_header(&mut r, budget)?;
    let expected_ty = decode_term(&mut r, 0, budget)?;
    if r.remaining() != 0 {
        return Err(KernelErrorV2::CertTrailingBytes {
            remaining: r.remaining(),
        });
    }
    Ok(GoalFrameV2 {
        root_id,
        expected_level_params,
        expected_taint,
        expected_precond,
        expected_ty,
    })
}

/// Full root-bound certificate verification against an independent `"DGOAL\x02"` goal frame.
pub fn verify_dcert_v2(
    cert_bytes: &[u8],
    goal_bytes: &[u8],
    budget: &mut KernelBudget,
) -> Result<VerifiedCertV2, KernelErrorV2> {
    let goal = decode_goal_v2(goal_bytes, budget)?;
    verify_dcert_v2_against_goal(cert_bytes, &goal, budget)
}

/// Full root-bound certificate verification against a decoded `GoalFrameV2`.
pub fn verify_dcert_v2_against_goal(
    cert_bytes: &[u8],
    goal: &GoalFrameV2,
    budget: &mut KernelBudget,
) -> Result<VerifiedCertV2, KernelErrorV2> {
    verify_dcert_v2_against_goal_with(cert_bytes, goal, budget, |_, _| Ok(()))
}

/// As [`verify_dcert_v2_against_goal`], with an additional check in the admitted
/// environment before the goal is used in conversion. The check can only refuse.
pub fn verify_dcert_v2_against_goal_with<E: From<KernelErrorV2>>(
    cert_bytes: &[u8],
    goal: &GoalFrameV2,
    budget: &mut KernelBudget,
    check_signatures: impl FnOnce(&Env, &mut KernelBudget) -> Result<(), E>,
) -> Result<VerifiedCertV2, E> {
    let (bundle, sha256) = decode_dcert_v2(cert_bytes, budget)?;
    if bundle.root_id != goal.root_id {
        return Err(KernelErrorV2::CertRootMismatch {
            expected_root: goal.root_id,
            got_root: bundle.root_id,
        }
        .into());
    }

    let mut env = Env::new();
    for decl in bundle.decls {
        env.add_decl(decl, budget)?;
    }

    check_signatures(&env, budget)?;
    verify_root_goal(env, bundle.root_id, sha256, goal, budget).map_err(E::from)
}

fn verify_root_goal(
    env: Env,
    root_id: ConstId,
    sha256: [u8; 32],
    goal: &GoalFrameV2,
    budget: &mut KernelBudget,
) -> Result<VerifiedCertV2, KernelErrorV2> {
    let root = env.get(root_id).ok_or(KernelErrorV2::CertMissingRoot { root_id })?;

    if root.level_params != goal.expected_level_params {
        return Err(KernelErrorV2::CertRootMismatch {
            expected_root: goal.root_id,
            got_root: root_id,
        });
    }

    // WallTaint gate: certificate root taint MUST be <= expected goal taint.
    if !root.taint.le(goal.expected_taint) {
        if root.taint.has_eff && !goal.expected_taint.has_eff {
            return Err(KernelErrorV2::TotalityLeak {
                caller: goal.root_id,
                target: root.id,
            });
        }
        if root.taint.has_u && !goal.expected_taint.has_u {
            return Err(KernelErrorV2::ReadImport {
                caller: goal.root_id,
                target: root.id,
            });
        }
        if root.taint.has_s3 && !goal.expected_taint.has_s3 {
            return Err(KernelErrorV2::Fw2Smuggle {
                caller: goal.root_id,
                target: root.id,
            });
        }
        return Err(KernelErrorV2::Fw2TaintDrop {
            declared: goal.expected_taint,
            inferred: root.taint,
        });
    }

    // Open PrecondHeader gate (defeats G-ATK precondition tampering!).
    if !root.precond.matches_goal(&goal.expected_precond) {
        return Err(KernelErrorV2::CertPrecondMismatch { root_id });
    }

    // Exact definitional equality on root type.
    if !is_def_eq_with_ctx(&env, &[], &root.ty, &goal.expected_ty, budget)? {
        return Err(KernelErrorV2::CertRootMismatch {
            expected_root: goal.root_id,
            got_root: root_id,
        });
    }

    let steps_used = budget.steps;
    // The badge scan runs on a fresh budget with the caller's limits, so that `steps_used`
    // reports verification alone.
    let mut badge_budget = KernelBudget {
        steps: 0,
        traversals: 0,
        level_branches: 0,
        ..budget.clone()
    };
    let pure_badge = env_root_pure_badge(&env, root.id, &mut badge_budget);

    Ok(VerifiedCertV2 {
        root_id: root.id,
        root_taint: root.taint,
        root_precond: root.precond.clone(),
        uses_host_analysis: root.uses_host_analysis,
        sha256,
        steps_used,
        env,
        pure_badge,
    })
}
