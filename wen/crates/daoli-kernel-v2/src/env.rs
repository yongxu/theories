//! Native multi-track logical & execution environment (`Env`), inductive / coproduct
//! (`Sum`) strict positivity + recursor synthesis, antitone `PrecondHeader` enforcement,
//! and kernel-checked `RankProof` promotion (`运` -> `用`).

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::check::{
    check_closed_term, check_term_is_sort, infer_type_with_ctx, is_def_eq_with_ctx, is_prop_type,
    scan_term_walls_and_scope, whnf_with_ctx, LocalEntry,
};
use crate::error::KernelErrorV2;
use crate::inhabit::construct_posit_inhabitant;
use crate::level::{
    check_constraints_acyclic, level_can_be_zero, level_is_always_zero, level_leq, Level,
};
use crate::precond::{PrecondExpr, PrecondHeader};
use crate::taint::{Totality, WallTaint};
use crate::term::{ConstId, RoleSlot, Term};

/// Explicit kernel-checked well-founded rank proof promoting a Turing `ExecDecl` (`运`)
/// to a total pure `理 [S1]` definition (`用`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RankProof {
    /// Total μCIC body implementing the promoted definition (`total_val : ty`).
    pub total_val: Term,
    /// Well-founded rank measure term (checked well-typed in pure `理 [S1]`).
    pub rank_fn: Term,
    /// Strict rank descent proposition (must live in `Prop = Sort 0`).
    pub descent_prop: Term,
    /// Explicit kernel-checked proof term witnessing `descent_prop` in pure `理 [S1]`.
    pub descent_proof: Term,
}

/// Three-ticket kernel certificate for cross-stage dimension expansion (`开维`).
/// Mirrors `ExecDecl + RankProof`: open proposals are screened by conservative
/// section embedding, non-vacuous `gapNew` blindspot break, and `P3` covering gluing.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StageOpenCert {
    /// Projection `proj_state : to_stage_ty -> from_stage`.
    pub proj_state: Term,
    /// Conservative embedding `embed_state : from_stage -> to_stage_ty`.
    pub embed_state: Term,
    /// Universally quantified section proposition (`∀ s, proj (embed s) = s` in `Prop`).
    pub section_prop: Term,
    /// Kernel-checked proof term inhabiting `section_prop`.
    pub section_proof: Term,
    /// Non-vacuous `gapNew` blindspot-break proposition (`Prop`).
    pub gap_prop: Term,
    /// Kernel-checked proof term inhabiting `gap_prop`.
    pub gap_proof: Term,
    /// Optional `P3` covering gluing proposition (`Prop`); mandatory for pure `理 [S1]`.
    pub gluing_prop: Option<Term>,
    /// Optional kernel-checked proof term inhabiting `gluing_prop`.
    pub gluing_proof: Option<Term>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CtorInputV2 {
    pub id: ConstId,
    pub name: String,
    pub ty: Term,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductiveInputV2 {
    pub id: ConstId,
    pub name: String,
    pub level_params: u32,
    pub level_constraints: Vec<(u32, Level)>,
    pub taint: WallTaint,
    pub precond: PrecondHeader,
    pub stratum: Option<u32>,
    pub num_params: u32,
    pub ty: Term,
    pub ctors: Vec<CtorInputV2>,
    pub rec_id: ConstId,
    pub rec_name: String,
}

/// Incoming v2 declaration covering all Wen 4.0 tracks natively.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclInputV2 {
    /// Total definition (`立定曰` / `立映曰`).
    Def {
        id: ConstId,
        name: String,
        level_params: u32,
        level_constraints: Vec<(u32, Level)>,
        taint: WallTaint,
        precond: PrecondHeader,
        stratum: Option<u32>,
        ty: Term,
        val: Term,
        transparent: bool,
    },
    /// Verified theorem (`立律曰…证：…毕。`).
    Theorem {
        id: ConstId,
        name: String,
        level_params: u32,
        level_constraints: Vec<(u32, Level)>,
        taint: WallTaint,
        precond: PrecondHeader,
        stratum: Option<u32>,
        ty: Term,
        proof: Term,
    },
    /// Inductive / algebraic type including coproduct `Sum` (`分`), `Nat`, `Eq`, `Acc`, etc.
    Inductive(InductiveInputV2),
    /// Native Turing-complete execution declaration (`立运曰`).
    /// - With `rank_proof = None`: registered as `Totality::PartialExec` with `has_eff = true`;
    ///   any `理 [S1]` declaration referencing it fails with `E-TOTALITY-LEAK`.
    /// - With `rank_proof = Some(rp)`: kernel verifies `rp` in pure `理 [S1]` and lawfully
    ///   promotes the declaration to `Totality::Total` (`用`), discharging `has_eff`.
    ExecDecl {
        id: ConstId,
        name: String,
        level_params: u32,
        level_constraints: Vec<(u32, Level)>,
        taint: WallTaint,
        precond: PrecondHeader,
        ty: Term,
        exec_body: Term,
        rank_proof: Option<RankProof>,
    },
    /// Native Track-C chronicle / rumor / narrative notice (`闻[U]` / `辞曰「…」`).
    /// Strictly isolated with `WallTaint::u()`; any logical reference fails with `E-READ-IMPORT`.
    ChronicleNotice {
        id: ConstId,
        name: String,
        precond: PrecondHeader,
        summary: String,
        source_tag: String,
    },
    /// Native normative stance declaration (`愿[S3]`, guarding `独 ⊭ 义`).
    /// Strictly isolated with `WallTaint::s3()`; any pure `S1` reference fails with `E-FW2-SMUGGLE`.
    StanceDecl {
        id: ConstId,
        name: String,
        precond: PrecondHeader,
        summary: String,
    },
    HostAnalysisBridge {
        id: ConstId,
        name: String,
        level_params: u32,
        level_constraints: Vec<(u32, Level)>,
        taint: WallTaint,
        precond: PrecondHeader,
        stratum: Option<u32>,
        ty: Term,
        host_module: String,
        host_theorem: String,
        axiom_profile: String,
    },
    /// First-class `喻` lax functor bridge carrying explicit fidelity-loss dual ledger
    /// (`preserved_qi` = `契` vs `discarded_lieyun` = `▼ 裂蕴`, plus `discarded_consts`).
    AnalogyBridge {
        id: ConstId,
        name: String,
        level_params: u32,
        level_constraints: Vec<(u32, Level)>,
        taint: WallTaint,
        precond: PrecondHeader,
        ty: Term,
        source_domain: String,
        target_domain: String,
        preserved_qi: Vec<String>,
        discarded_lieyun: Vec<String>,
        discarded_consts: Vec<ConstId>,
    },
    /// Cross-stage dimension expansion declaration (`开维`, tag `8`).
    /// Registers verified conservative embedding `embed_state : from_stage -> to_stage_ty`.
    /// Pure `S1` requires a kernel-checked `P3` gluing proof; `S2` (`验`) may park an
    /// obstructed expansion (`promoted_s1 = false`), which is refused from Lean 4 export.
    StageOpen {
        id: ConstId,
        name: String,
        level_params: u32,
        level_constraints: Vec<(u32, Level)>,
        taint: WallTaint,
        precond: PrecondHeader,
        stratum: Option<u32>,
        from_stage: Term,
        to_stage_ty: Term,
        cert: StageOpenCert,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecFieldInfo {
    pub field_idx: u32,
    pub binder_count: u32,
    pub binders: Vec<(RoleSlot, Term)>,
    pub target_indices: Vec<Term>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CtorInfo {
    pub ind_id: ConstId,
    pub ctor_idx: u32,
    pub num_params: u32,
    pub num_fields: u32,
    pub fields: Vec<(RoleSlot, Term)>,
    pub rec_fields: Vec<RecFieldInfo>,
    pub ret_indices: Vec<Term>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductiveInfo {
    pub num_params: u32,
    pub num_indices: u32,
    pub result_level: Level,
    pub allows_large_elim: bool,
    pub ctor_ids: Vec<ConstId>,
    pub rec_id: ConstId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecInfo {
    pub ind_id: ConstId,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_minors: u32,
    pub allows_large_elim: bool,
    pub major_arg_pos: usize,
    pub ctor_ids: Vec<ConstId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclKindV2 {
    Def {
        val: Term,
        transparent: bool,
    },
    Theorem {
        proof: Term,
    },
    Inductive(InductiveInfo),
    Ctor(CtorInfo),
    Recursor(RecInfo),
    /// Unpromoted Turing execution declaration (`运`, `has_eff = true`).
    ExecDecl {
        exec_body: Term,
    },
    /// Kernel-verified promoted execution declaration (`用`, `Totality::Total`, `has_eff = false`).
    PromotedExec {
        /// Retained for dependency walks. Reduction uses the checked total value.
        exec_body: Term,
        val: Term,
        rank_fn: Term,
        descent_prop: Term,
        descent_proof: Term,
    },
    /// Isolated Track-C chronicle notice (`闻[U]`).
    ChronicleNotice {
        summary: String,
        source_tag: String,
    },
    /// Isolated Track-C normative stance (`愿[S3]`).
    StanceDecl {
        summary: String,
    },
    HostAnalysisBridge {
        host_module: String,
        host_theorem: String,
        axiom_profile: String,
    },
    /// First-class `喻` lax functor bridge (`契` preserved vs `▼ 裂蕴` discarded).
    AnalogyBridge {
        source_domain: String,
        target_domain: String,
        preserved_qi: Vec<String>,
        discarded_lieyun: Vec<String>,
        discarded_consts: Vec<ConstId>,
    },
    /// Verified cross-stage dimension expansion (`开维`).
    StageOpen {
        from_stage: Term,
        to_stage_ty: Term,
        promoted_s1: bool,
        cert: StageOpenCert,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclV2 {
    pub id: ConstId,
    pub name: String,
    pub level_params: u32,
    pub level_constraints: Vec<(u32, Level)>,
    pub taint: WallTaint,
    pub totality: Totality,
    pub precond: PrecondHeader,
    pub stratum: Option<u32>,
    pub ty: Term,
    pub kind: DeclKindV2,
    pub uses_host_analysis: bool,
}

/// Roots a host-analysis anchor may live under: the Lean `Dao.*` tree and the
/// `Wen4TraceSoundness` proof file.
const HOST_ANCHOR_ROOTS: [&str; 2] = ["Dao", "Wen4TraceSoundness"];

/// One dot-free Lean identifier segment: starts with a letter or `_`, then letters, digits,
/// `_`, `'`, `!`, `?` or subscript digits. No whitespace, control, punctuation or `«»` escapes.
fn is_lean_ident_segment(seg: &str) -> bool {
    let mut chars = seg.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_alphabetic() || first == '_') {
        return false;
    }
    chars.all(|c| {
        c.is_alphanumeric()
            || c == '_'
            || c == '\''
            || c == '!'
            || c == '?'
            || ('\u{2080}'..='\u{2089}').contains(&c)
    })
}

/// A dot-separated Lean name of at least `min_segments` valid segments, rooted at a
/// `HOST_ANCHOR_ROOTS` entry.
fn is_rooted_lean_name(name: &str, min_segments: usize) -> bool {
    let mut count = 0usize;
    for seg in name.split('.') {
        if !is_lean_ident_segment(seg) {
            return false;
        }
        count += 1;
    }
    let root = name.split('.').next().unwrap_or("");
    count >= min_segments && HOST_ANCHOR_ROOTS.contains(&root)
}

/// Strict anchor check for `HostAnalysisBridge`: `host_theorem` is a fully qualified Lean
/// name under `Dao.` or `Wen4TraceSoundness.` with at least two segments, `host_module` is a
/// rooted Lean module name, and the theorem lives under that module. This checks form only;
/// whether the name exists in the Lean sources is checked outside the kernel.
pub fn is_valid_host_anchor(host_module: &str, host_theorem: &str) -> bool {
    is_rooted_lean_name(host_module, 1)
        && is_rooted_lean_name(host_theorem, 2)
        && host_theorem.len() > host_module.len()
        && host_theorem.starts_with(host_module)
        && host_theorem.as_bytes()[host_module.len()] == b'.'
}

/// Verified v2 multi-track environment.
#[derive(Clone, Debug, Default)]
pub struct Env {
    decls: Vec<DeclV2>,
    order: Vec<ConstId>,
}

impl Env {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get(&self, id: ConstId) -> Option<&DeclV2> {
        self.decls
            .binary_search_by_key(&id, |d| d.id)
            .ok()
            .map(|idx| &self.decls[idx])
    }

    pub fn decl_order(&self) -> &[ConstId] {
        &self.order
    }

    pub fn len(&self) -> usize {
        self.decls.len()
    }

    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    fn insert_raw(&mut self, decl: DeclV2) -> Result<(), KernelErrorV2> {
        match self.decls.binary_search_by_key(&decl.id, |d| d.id) {
            Ok(_) => Err(KernelErrorV2::DuplicateConst { id: decl.id }),
            Err(pos) => {
                let id = decl.id;
                self.decls.insert(pos, decl);
                self.order.push(id);
                Ok(())
            }
        }
    }

    fn check_level_params(
        level_params: u32,
        constraints: &[(u32, Level)],
        budget: &mut KernelBudget,
    ) -> Result<(), KernelErrorV2> {
        for (p, rhs) in constraints {
            Level::Param(*p).check_scope(level_params, budget)?;
            rhs.check_scope(level_params, budget)?;
        }
        check_constraints_acyclic(constraints, budget)
    }

    fn check_precond_header(
        &self,
        decl_id: ConstId,
        precond: &PrecondHeader,
        budget: &mut KernelBudget,
    ) -> Result<(), KernelErrorV2> {
        precond.validate(budget)?;
        if let Some(parent_id) = precond.refines_decl {
            let parent = self
                .get(parent_id)
                .ok_or(KernelErrorV2::UnknownConst { id: parent_id })?;
            if !precond.expr.strengthens(&parent.precond.expr, budget)? {
                return Err(KernelErrorV2::PrecondRefineWeaken { decl_id, parent_id });
            }
        }
        Ok(())
    }

    /// Transitive `喻逾其界` (`E-YU-BEYOND-BOUND`) gate:
    /// If the transitive dependency cone of `(ty, body, precond)` (including helper `Def`s)
    /// touches any `AnalogyBridge` or `PrecondExpr::YuDualLedger` AND ALSO touches any
    /// `ConstId ∈ discarded_consts` or any declaration/precond leaf matching `d ∈ discarded_lieyun`,
    /// fail closed with `KernelErrorV2::YuBeyondBound`.
    fn check_yu_beyond_bound(
        &self,
        ty: &Term,
        body: &Term,
        precond: &PrecondHeader,
        budget: &mut KernelBudget,
    ) -> Result<(), KernelErrorV2> {
        let mut cone: BTreeSet<ConstId> = BTreeSet::new();
        let mut work: Vec<ConstId> = Vec::new();
        collect_term_const_ids(ty, &mut cone, &mut work, budget)?;
        collect_term_const_ids(body, &mut cone, &mut work, budget)?;
        if let Some(pid) = precond.refines_decl {
            if cone.insert(pid) {
                work.push(pid);
            }
        }

        while let Some(cid) = work.pop() {
            let Some(decl) = self.get(cid) else {
                continue;
            };
            collect_term_const_ids(&decl.ty, &mut cone, &mut work, budget)?;
            if let Some(pid) = decl.precond.refines_decl {
                if cone.insert(pid) {
                    work.push(pid);
                }
            }
            match &decl.kind {
                DeclKindV2::Def { val, .. } => {
                    collect_term_const_ids(val, &mut cone, &mut work, budget)?;
                }
                DeclKindV2::Theorem { proof } => {
                    collect_term_const_ids(proof, &mut cone, &mut work, budget)?;
                }
                DeclKindV2::PromotedExec {
                    exec_body,
                    val,
                    rank_fn,
                    descent_prop,
                    descent_proof,
                } => {
                    collect_term_const_ids(val, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(exec_body, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(rank_fn, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(descent_prop, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(descent_proof, &mut cone, &mut work, budget)?;
                }
                DeclKindV2::ExecDecl { exec_body } => {
                    collect_term_const_ids(exec_body, &mut cone, &mut work, budget)?;
                }
                DeclKindV2::StageOpen {
                    from_stage,
                    to_stage_ty,
                    cert,
                    ..
                } => {
                    collect_term_const_ids(from_stage, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(to_stage_ty, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(&cert.proj_state, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(&cert.embed_state, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(&cert.section_prop, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(&cert.section_proof, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(&cert.gap_prop, &mut cone, &mut work, budget)?;
                    collect_term_const_ids(&cert.gap_proof, &mut cone, &mut work, budget)?;
                    if let (Some(gp), Some(gpf)) = (&cert.gluing_prop, &cert.gluing_proof) {
                        collect_term_const_ids(gp, &mut cone, &mut work, budget)?;
                        collect_term_const_ids(gpf, &mut cone, &mut work, budget)?;
                    }
                }
                DeclKindV2::Inductive(_)
                | DeclKindV2::Ctor(_)
                | DeclKindV2::Recursor(_)
                | DeclKindV2::ChronicleNotice { .. }
                | DeclKindV2::StanceDecl { .. }
                | DeclKindV2::HostAnalysisBridge { .. }
                | DeclKindV2::AnalogyBridge { .. } => {}
            }
        }

        // Gather all active Yu dual ledgers across the transitive cone + this decl's PrecondHeader.
        struct ActiveYuLedger<'a> {
            yu_name: &'a str,
            preserved: &'a [String],
            discarded: &'a [String],
            discarded_consts: &'a [ConstId],
        }
        let mut active_ledgers: Vec<ActiveYuLedger<'_>> = Vec::new();
        let mut owned_precond_ledgers: Vec<(&str, &[String], &[String])> = Vec::new();

        collect_precond_yu_ledgers(&precond.expr, &mut owned_precond_ledgers, budget)?;
        for &cid in &cone {
            if let Some(decl) = self.get(cid) {
                if let DeclKindV2::AnalogyBridge {
                    preserved_qi,
                    discarded_lieyun,
                    discarded_consts,
                    ..
                } = &decl.kind
                {
                    active_ledgers.push(ActiveYuLedger {
                        yu_name: decl.name.as_str(),
                        preserved: preserved_qi.as_slice(),
                        discarded: discarded_lieyun.as_slice(),
                        discarded_consts: discarded_consts.as_slice(),
                    });
                }
                collect_precond_yu_ledgers(&decl.precond.expr, &mut owned_precond_ledgers, budget)?;
            }
        }
        for (yn, pres, disc) in owned_precond_ledgers {
            active_ledgers.push(ActiveYuLedger {
                yu_name: yn,
                preserved: pres,
                discarded: disc,
                discarded_consts: &[],
            });
        }

        if active_ledgers.is_empty() {
            return Ok(());
        }

        // Gather all non-YuDualLedger leaf symbols from this decl's PrecondHeader and cone PrecondHeaders.
        let mut precond_leaves: Vec<(&str, bool)> = Vec::new();
        collect_precond_leaf_symbols(&precond.expr, &mut precond_leaves, budget)?;
        for &cid in &cone {
            if let Some(decl) = self.get(cid) {
                collect_precond_leaf_symbols(&decl.precond.expr, &mut precond_leaves, budget)?;
            }
        }

        for ledger in &active_ledgers {
            // 1. Direct/transitive `ConstId` block (100% α-renaming immune).
            for (idx, &bad_cid) in ledger.discarded_consts.iter().enumerate() {
                if cone.contains(&bad_cid) {
                    let dim = ledger
                        .discarded
                        .get(idx)
                        .cloned()
                        .or_else(|| self.get(bad_cid).map(|d| d.name.clone()))
                        .or_else(|| ledger.discarded.first().cloned())
                        .unwrap_or_else(|| format!("const_{}", bad_cid));
                    return Err(KernelErrorV2::YuBeyondBound {
                        yu_name: String::from(ledger.yu_name),
                        dim,
                    });
                }
            }

            // 2. Declaration name & PrecondExpr leaf symbol block for every `d ∈ discarded`.
            for dim in ledger.discarded {
                if dim.is_empty() {
                    continue;
                }
                for &cid in &cone {
                    if let Some(decl) = self.get(cid) {
                        if matches!(decl.kind, DeclKindV2::AnalogyBridge { .. }) {
                            continue;
                        }
                        if decl_name_matches_dim(&decl.name, dim) {
                            return Err(KernelErrorV2::YuBeyondBound {
                                yu_name: String::from(ledger.yu_name),
                                dim: dim.clone(),
                            });
                        }
                    }
                }
                for &(leaf, is_clause) in &precond_leaves {
                    if precond_leaf_matches_dim(leaf, dim, ledger.preserved, is_clause) {
                        return Err(KernelErrorV2::YuBeyondBound {
                            yu_name: String::from(ledger.yu_name),
                            dim: dim.clone(),
                        });
                    }
                }
            }
        }

        Ok(())
    }

    /// Typecheck and insert any `DeclInputV2` into the verified environment.
    pub fn add_decl(
        &mut self,
        input: DeclInputV2,
        budget: &mut KernelBudget,
    ) -> Result<(), KernelErrorV2> {
        match input {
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
                if self.get(id).is_some() {
                    return Err(KernelErrorV2::DuplicateConst { id });
                }
                if taint.has_eff {
                    return Err(KernelErrorV2::TotalityLeak {
                        caller: id,
                        target: id,
                    });
                }
                if taint.has_u {
                    return Err(KernelErrorV2::ReadImport {
                        caller: id,
                        target: id,
                    });
                }
                Self::check_level_params(level_params, &level_constraints, budget)?;
                self.check_precond_header(id, &precond, budget)?;

                let ty_taint = scan_term_walls_and_scope(
                    self,
                    &ty,
                    id,
                    Totality::Total,
                    taint,
                    stratum,
                    level_params,
                    None,
                    budget,
                )?;
                let val_taint = scan_term_walls_and_scope(
                    self,
                    &val,
                    id,
                    Totality::Total,
                    taint,
                    stratum,
                    level_params,
                    None,
                    budget,
                )?;
                let inferred = ty_taint.join(val_taint);
                if !inferred.le(taint) {
                    return Err(KernelErrorV2::Fw2TaintDrop {
                        declared: taint,
                        inferred,
                    });
                }

                self.check_yu_beyond_bound(&ty, &val, &precond, budget)?;

                let _ = check_term_is_sort(self, &[], &ty, budget)?;
                check_closed_term(self, &val, &ty, budget)?;
                let uses_host_analysis = term_uses_host_analysis(self, &ty, budget)?
                    || term_uses_host_analysis(self, &val, budget)?;

                self.insert_raw(DeclV2 {
                    id,
                    name,
                    level_params,
                    level_constraints,
                    taint,
                    totality: Totality::Total,
                    precond,
                    stratum,
                    ty,
                    kind: DeclKindV2::Def { val, transparent },
                    uses_host_analysis,
                })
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
                if self.get(id).is_some() {
                    return Err(KernelErrorV2::DuplicateConst { id });
                }
                if taint.has_eff {
                    return Err(KernelErrorV2::TotalityLeak {
                        caller: id,
                        target: id,
                    });
                }
                if taint.has_u {
                    return Err(KernelErrorV2::ReadImport {
                        caller: id,
                        target: id,
                    });
                }
                Self::check_level_params(level_params, &level_constraints, budget)?;
                self.check_precond_header(id, &precond, budget)?;

                let ty_taint = scan_term_walls_and_scope(
                    self,
                    &ty,
                    id,
                    Totality::Total,
                    taint,
                    stratum,
                    level_params,
                    None,
                    budget,
                )?;
                let proof_taint = scan_term_walls_and_scope(
                    self,
                    &proof,
                    id,
                    Totality::Total,
                    taint,
                    stratum,
                    level_params,
                    None,
                    budget,
                )?;
                let inferred = ty_taint.join(proof_taint);
                if !inferred.le(taint) {
                    return Err(KernelErrorV2::Fw2TaintDrop {
                        declared: taint,
                        inferred,
                    });
                }

                self.check_yu_beyond_bound(&ty, &proof, &precond, budget)?;

                let _ = check_term_is_sort(self, &[], &ty, budget)?;
                check_closed_term(self, &proof, &ty, budget)?;
                let uses_host_analysis = term_uses_host_analysis(self, &ty, budget)?
                    || term_uses_host_analysis(self, &proof, budget)?;

                self.insert_raw(DeclV2 {
                    id,
                    name,
                    level_params,
                    level_constraints,
                    taint,
                    totality: Totality::Total,
                    precond,
                    stratum,
                    ty,
                    kind: DeclKindV2::Theorem { proof },
                    uses_host_analysis,
                })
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
                if self.get(id).is_some() {
                    return Err(KernelErrorV2::DuplicateConst { id });
                }
                Self::check_level_params(level_params, &level_constraints, budget)?;
                self.check_precond_header(id, &precond, budget)?;

                match rank_proof {
                    None => {
                        // Unpromoted Turing execution declaration (`运`): natively registered with `has_eff = true`.
                        let eff_taint = taint.join(WallTaint::eff());
                        let _ = scan_term_walls_and_scope(
                            self,
                            &ty,
                            id,
                            Totality::PartialExec,
                            eff_taint,
                            None,
                            level_params,
                            None,
                            budget,
                        )?;
                        let _ = scan_term_walls_and_scope(
                            self,
                            &exec_body,
                            id,
                            Totality::PartialExec,
                            eff_taint,
                            None,
                            level_params,
                            Some(id), // general recursion self-reference permitted in `运`!
                            budget,
                        )?;
                        let _ = check_term_is_sort(self, &[], &ty, budget)?;
                        let uses_host_analysis = term_uses_host_analysis(self, &ty, budget)?
                            || term_uses_host_analysis(self, &exec_body, budget)?;

                        self.insert_raw(DeclV2 {
                            id,
                            name,
                            level_params,
                            level_constraints,
                            taint: eff_taint,
                            totality: Totality::PartialExec,
                            precond,
                            stratum: None,
                            ty,
                            kind: DeclKindV2::ExecDecl { exec_body },
                            uses_host_analysis,
                        })
                    }
                    Some(rp) => {
                        // Lawful promotion (`运 -> 用`) via kernel-checked `RankProof` in pure `理 [S1]`.
                        let promoted_taint = taint.discharge_eff();
                        if !promoted_taint.is_pure_s1() {
                            return Err(KernelErrorV2::InvalidRankProof {
                                decl_id: id,
                                reason: format!("promoted exec must be pure S1 after discharging eff"),
                            });
                        }
                        // 0. Scan `exec_body` itself under `PartialExec` + `WallTaint::eff()` (allowing self-recursion `Some(id)`):
                        //    blocks out-of-scope Level params, unknown ConstIds, `闻[U]` / `愿[S3]` / `验[S2]` smuggling,
                        //    and illegal Wall-4 `Quote(v >= n)` inside `exec_body`!
                        let _ = scan_term_walls_and_scope(
                            self,
                            &exec_body,
                            id,
                            Totality::PartialExec,
                            WallTaint::eff(),
                            None,
                            level_params,
                            Some(id),
                            budget,
                        )?;
                        // Scan all rank-proof terms in strict Total pure S1 mode (zero self-ref, zero eff/u/s2/s3).
                        for t in [&ty, &rp.total_val, &rp.rank_fn, &rp.descent_prop, &rp.descent_proof] {
                            let _ = scan_term_walls_and_scope(
                                self,
                                t,
                                id,
                                Totality::Total,
                                WallTaint::pure_s1(),
                                None,
                                level_params,
                                None,
                                budget,
                            )?;
                        }
                        // 1. Type `ty` is a valid Sort.
                        let _ = check_term_is_sort(self, &[], &ty, budget)?;
                        // 2. `rank_fn` is well-typed AND must have a function type (`Term::Pi`).
                        let rank_fn_ty = infer_type_with_ctx(self, &[], &rp.rank_fn, budget).map_err(|_| {
                            KernelErrorV2::InvalidRankProof {
                                decl_id: id,
                                reason: format!("rank_fn failed type inference"),
                            }
                        })?;
                        let rank_fn_ty_whnf = whnf_with_ctx(self, &[], &rank_fn_ty, budget)?;
                        if !matches!(rank_fn_ty_whnf, Term::Pi { .. }) {
                            return Err(KernelErrorV2::InvalidRankProof {
                                decl_id: id,
                                reason: format!("rank_fn must have function type (Pi)"),
                            });
                        }
                        // 3. `descent_prop` is a non-vacuous universally quantified / conditional `Prop` (`Term::Pi`, forbidding bare `True`).
                        if !is_prop_type(self, &[], &rp.descent_prop, budget).unwrap_or(false) {
                            return Err(KernelErrorV2::InvalidRankProof {
                                decl_id: id,
                                reason: format!("descent_prop is not in Prop (Sort 0)"),
                            });
                        }
                        let desc_whnf = whnf_with_ctx(self, &[], &rp.descent_prop, budget)?;
                        if !matches!(desc_whnf, Term::Pi { .. }) {
                            return Err(KernelErrorV2::InvalidRankProof {
                                decl_id: id,
                                reason: format!("descent_prop must be a quantified/conditional relation (Pi), not a bare constant like True"),
                            });
                        }
                        // 4. `descent_proof : descent_prop`.
                        check_closed_term(self, &rp.descent_proof, &rp.descent_prop, budget)
                            .map_err(|_| KernelErrorV2::InvalidRankProof {
                                decl_id: id,
                                reason: format!("descent_proof does not inhabit descent_prop"),
                            })?;
                        // 5. `total_val : ty`.
                        check_closed_term(self, &rp.total_val, &ty, budget).map_err(|_| {
                            KernelErrorV2::InvalidRankProof {
                                decl_id: id,
                                reason: format!("total_val does not match declared type"),
                            }
                        })?;
                        let uses_host_analysis = term_uses_host_analysis(self, &ty, budget)?
                            || term_uses_host_analysis(self, &exec_body, budget)?
                            || term_uses_host_analysis(self, &rp.total_val, budget)?
                            || term_uses_host_analysis(self, &rp.rank_fn, budget)?
                            || term_uses_host_analysis(self, &rp.descent_prop, budget)?
                            || term_uses_host_analysis(self, &rp.descent_proof, budget)?;

                        self.insert_raw(DeclV2 {
                            id,
                            name,
                            level_params,
                            level_constraints,
                            taint: WallTaint::pure_s1(),
                            totality: Totality::Total,
                            precond,
                            stratum: None,
                            ty,
                            kind: DeclKindV2::PromotedExec {
                                exec_body,
                                val: rp.total_val,
                                rank_fn: rp.rank_fn,
                                descent_prop: rp.descent_prop,
                                descent_proof: rp.descent_proof,
                            },
                            uses_host_analysis,
                        })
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
                if self.get(id).is_some() {
                    return Err(KernelErrorV2::DuplicateConst { id });
                }
                self.check_precond_header(id, &precond, budget)?;
                self.insert_raw(DeclV2 {
                    id,
                    name,
                    level_params: 0,
                    level_constraints: Vec::new(),
                    taint: WallTaint::u(),
                    totality: Totality::Total,
                    precond,
                    stratum: None,
                    ty: Term::prop(),
                    kind: DeclKindV2::ChronicleNotice {
                        summary,
                        source_tag,
                    },
                    uses_host_analysis: false,
                })
            }

            DeclInputV2::StanceDecl {
                id,
                name,
                precond,
                summary,
            } => {
                if self.get(id).is_some() {
                    return Err(KernelErrorV2::DuplicateConst { id });
                }
                self.check_precond_header(id, &precond, budget)?;
                self.insert_raw(DeclV2 {
                    id,
                    name,
                    level_params: 0,
                    level_constraints: Vec::new(),
                    taint: WallTaint::s3(),
                    totality: Totality::Total,
                    precond,
                    stratum: None,
                    ty: Term::prop(),
                    kind: DeclKindV2::StanceDecl { summary },
                    uses_host_analysis: false,
                })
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
                if self.get(id).is_some() {
                    return Err(KernelErrorV2::DuplicateConst { id });
                }
                if taint.has_eff {
                    return Err(KernelErrorV2::TotalityLeak {
                        caller: id,
                        target: id,
                    });
                }
                if taint.has_u {
                    return Err(KernelErrorV2::ReadImport {
                        caller: id,
                        target: id,
                    });
                }
                if !is_valid_host_anchor(&host_module, &host_theorem) {
                    return Err(KernelErrorV2::ExportHostAxioms {
                        id,
                        host_anchor: format!("{}.{}", host_module, host_theorem),
                    });
                }
                Self::check_level_params(level_params, &level_constraints, budget)?;
                self.check_precond_header(id, &precond, budget)?;

                let ty_taint = scan_term_walls_and_scope(
                    self,
                    &ty,
                    id,
                    Totality::Total,
                    taint,
                    stratum,
                    level_params,
                    None,
                    budget,
                )?;
                if !ty_taint.le(taint) {
                    return Err(KernelErrorV2::Fw2TaintDrop {
                        declared: taint,
                        inferred: ty_taint,
                    });
                }

                let _ = check_term_is_sort(self, &[], &ty, budget)?;
                self.check_yu_beyond_bound(&ty, &Term::prop(), &precond, budget)?;

                self.insert_raw(DeclV2 {
                    id,
                    name,
                    level_params,
                    level_constraints,
                    taint,
                    totality: Totality::Total,
                    precond,
                    stratum,
                    ty,
                    kind: DeclKindV2::HostAnalysisBridge {
                        host_module,
                        host_theorem,
                        axiom_profile,
                    },
                    uses_host_analysis: true,
                })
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
                if self.get(id).is_some() {
                    return Err(KernelErrorV2::DuplicateConst { id });
                }
                if taint.has_eff {
                    return Err(KernelErrorV2::TotalityLeak {
                        caller: id,
                        target: id,
                    });
                }
                if taint.has_u {
                    return Err(KernelErrorV2::ReadImport {
                        caller: id,
                        target: id,
                    });
                }
                Self::check_level_params(level_params, &level_constraints, budget)?;
                self.check_precond_header(id, &precond, budget)?;
                let ty_taint = scan_term_walls_and_scope(
                    self,
                    &ty,
                    id,
                    Totality::Total,
                    taint,
                    None,
                    level_params,
                    None,
                    budget,
                )?;
                if !ty_taint.le(taint) {
                    return Err(KernelErrorV2::Fw2TaintDrop {
                        declared: taint,
                        inferred: ty_taint,
                    });
                }
                let _ = check_term_is_sort(self, &[], &ty, budget)?;
                self.check_yu_beyond_bound(&ty, &Term::prop(), &precond, budget)?;
                // A posit is refused under pure `理 [S1]`: a bridge declared pure must come with
                // an inhabitant of its type, constructed and type-checked here, by the same
                // construction the Lean exporter emits. A bridge under a non-pure wall stays a
                // posit under that wall, and the wall gates pass its taint to every dependant.
                if taint.is_pure_s1() && construct_posit_inhabitant(self, &ty, budget)?.is_none() {
                    return Err(KernelErrorV2::PositUnderLi { id, name });
                }
                let uses_host_analysis = term_uses_host_analysis(self, &ty, budget)?;

                self.insert_raw(DeclV2 {
                    id,
                    name,
                    level_params,
                    level_constraints,
                    taint,
                    totality: Totality::Total,
                    precond,
                    stratum: None,
                    ty,
                    kind: DeclKindV2::AnalogyBridge {
                        source_domain,
                        target_domain,
                        preserved_qi,
                        discarded_lieyun,
                        discarded_consts,
                    },
                    uses_host_analysis,
                })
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
                if self.get(id).is_some() {
                    return Err(KernelErrorV2::DuplicateConst { id });
                }
                if taint.has_eff {
                    return Err(KernelErrorV2::TotalityLeak {
                        caller: id,
                        target: id,
                    });
                }
                if taint.has_u {
                    return Err(KernelErrorV2::ReadImport {
                        caller: id,
                        target: id,
                    });
                }
                if cert.gluing_prop.is_some() != cert.gluing_proof.is_some() {
                    return Err(KernelErrorV2::InvalidStageOpen {
                        decl_id: id,
                        reason: format!("gluing_prop and gluing_proof must be both Some or both None"),
                    });
                }
                Self::check_level_params(level_params, &level_constraints, budget)?;
                self.check_precond_header(id, &precond, budget)?;

                // Scan all StageOpen carrier, section, gapNew, and gluing terms under Four-Wall & Wall-4 gates.
                let mut inferred_taint = WallTaint::pure_s1();
                for t in [
                    &from_stage,
                    &to_stage_ty,
                    &cert.proj_state,
                    &cert.embed_state,
                    &cert.section_prop,
                    &cert.section_proof,
                    &cert.gap_prop,
                    &cert.gap_proof,
                ] {
                    let wt = scan_term_walls_and_scope(
                        self,
                        t,
                        id,
                        Totality::Total,
                        taint,
                        stratum,
                        level_params,
                        None,
                        budget,
                    )?;
                    inferred_taint = inferred_taint.join(wt);
                }
                if let (Some(gp), Some(gpf)) = (&cert.gluing_prop, &cert.gluing_proof) {
                    for t in [gp, gpf] {
                        let wt = scan_term_walls_and_scope(
                            self,
                            t,
                            id,
                            Totality::Total,
                            taint,
                            stratum,
                            level_params,
                            None,
                            budget,
                        )?;
                        inferred_taint = inferred_taint.join(wt);
                    }
                }
                if !inferred_taint.le(taint) {
                    return Err(KernelErrorV2::Fw2TaintDrop {
                        declared: taint,
                        inferred: inferred_taint,
                    });
                }

                // Check both stage carrier types live in valid Sorts.
                let _ = check_term_is_sort(self, &[], &from_stage, budget)?;
                let _ = check_term_is_sort(self, &[], &to_stage_ty, budget)?;

                // Ticket 1: Conservative embedding & projection + non-vacuous section proposition (`∀ s, proj(embed s) = s`).
                let proj_expected =
                    Term::arrow(to_stage_ty.clone(), from_stage.shift(1, 0, budget)?);
                let embed_expected =
                    Term::arrow(from_stage.clone(), to_stage_ty.shift(1, 0, budget)?);
                check_closed_term(self, &cert.proj_state, &proj_expected, budget).map_err(
                    |_| KernelErrorV2::InvalidStageOpen {
                        decl_id: id,
                        reason: format!("proj_state does not have type to_stage -> from_stage"),
                    },
                )?;
                check_closed_term(self, &cert.embed_state, &embed_expected, budget).map_err(
                    |_| KernelErrorV2::InvalidStageOpen {
                        decl_id: id,
                        reason: format!("embed_state does not have type from_stage -> to_stage"),
                    },
                )?;
                if !is_prop_type(self, &[], &cert.section_prop, budget).unwrap_or(false) {
                    return Err(KernelErrorV2::InvalidStageOpen {
                        decl_id: id,
                        reason: format!("section_prop is not in Prop (Sort 0)"),
                    });
                }
                let sec_whnf = whnf_with_ctx(self, &[], &cert.section_prop, budget)?;
                if !matches!(sec_whnf, Term::Pi { .. }) {
                    return Err(KernelErrorV2::InvalidStageOpen {
                        decl_id: id,
                        reason: format!("section_prop must be a quantified Prop (Pi), not a bare constant"),
                    });
                }
                check_closed_term(self, &cert.section_proof, &cert.section_prop, budget)
                    .map_err(|_| KernelErrorV2::InvalidStageOpen {
                        decl_id: id,
                        reason: format!("section_proof does not inhabit section_prop"),
                    })?;

                // Ticket 2: Non-vacuous `gapNew` blindspot break proposition (`Prop`, forbidding bare constant like True).
                if !is_prop_type(self, &[], &cert.gap_prop, budget).unwrap_or(false) {
                    return Err(KernelErrorV2::StageOpenNoBlindspot {
                        decl_id: id,
                        reason: format!("gap_prop is not in Prop (Sort 0)"),
                    });
                }
                let gap_whnf = whnf_with_ctx(self, &[], &cert.gap_prop, budget)?;
                if !matches!(gap_whnf, Term::Pi { .. } | Term::App(_, _)) {
                    return Err(KernelErrorV2::StageOpenNoBlindspot {
                        decl_id: id,
                        reason: format!("gap_prop must be non-vacuous (Pi or App relation), not a bare constant"),
                    });
                }
                check_closed_term(self, &cert.gap_proof, &cert.gap_prop, budget).map_err(|_| {
                    KernelErrorV2::StageOpenNoBlindspot {
                        decl_id: id,
                        reason: format!("gap_proof does not inhabit gap_prop"),
                    }
                })?;

                // Ticket 3: P3 covering gluing check (`环贯` required for pure S1; obstructed `环戾` may park in S2).
                match (&cert.gluing_prop, &cert.gluing_proof) {
                    (Some(gp), Some(gpf)) => {
                        if !is_prop_type(self, &[], gp, budget).unwrap_or(false) {
                            return Err(KernelErrorV2::StageGluingObstruction {
                                decl_id: id,
                                reason: format!("gluing_prop is not in Prop (Sort 0)"),
                            });
                        }
                        let gp_whnf = whnf_with_ctx(self, &[], gp, budget)?;
                        if !matches!(gp_whnf, Term::Pi { .. } | Term::App(_, _)) {
                            return Err(KernelErrorV2::StageGluingObstruction {
                                decl_id: id,
                                reason: format!("gluing_prop must be non-vacuous (Pi or App), not a bare constant"),
                            });
                        }
                        check_closed_term(self, gpf, gp, budget).map_err(|_| {
                            KernelErrorV2::StageGluingObstruction {
                                decl_id: id,
                                reason: format!("gluing_proof does not inhabit gluing_prop"),
                            }
                        })?;
                    }
                    (None, None) => {
                        if taint.is_pure_s1() {
                            return Err(KernelErrorV2::StageGluingObstruction {
                                decl_id: id,
                                reason: format!("pure S1 StageOpen requires P3 gluing proof (环贯)"),
                            });
                        }
                    }
                    _ => unreachable!(),
                }

                let uses_host_analysis = term_uses_host_analysis(self, &from_stage, budget)?
                    || term_uses_host_analysis(self, &to_stage_ty, budget)?
                    || term_uses_host_analysis(self, &cert.proj_state, budget)?
                    || term_uses_host_analysis(self, &cert.embed_state, budget)?
                    || term_uses_host_analysis(self, &cert.section_prop, budget)?
                    || term_uses_host_analysis(self, &cert.section_proof, budget)?
                    || term_uses_host_analysis(self, &cert.gap_prop, budget)?
                    || term_uses_host_analysis(self, &cert.gap_proof, budget)?
                    || match (&cert.gluing_prop, &cert.gluing_proof) {
                        (Some(gp), Some(gpf)) => {
                            term_uses_host_analysis(self, gp, budget)?
                                || term_uses_host_analysis(self, gpf, budget)?
                        }
                        _ => false,
                    };
                let promoted_s1 = taint.is_pure_s1() && cert.gluing_proof.is_some();
                self.insert_raw(DeclV2 {
                    id,
                    name,
                    level_params,
                    level_constraints,
                    taint,
                    totality: Totality::Total,
                    precond,
                    stratum,
                    ty: embed_expected,
                    kind: DeclKindV2::StageOpen {
                        from_stage,
                        to_stage_ty,
                        promoted_s1,
                        cert,
                    },
                    uses_host_analysis,
                })
            }

            DeclInputV2::Inductive(ind) => self.add_inductive(ind, budget),
        }
    }

    fn add_inductive(
        &mut self,
        ind: InductiveInputV2,
        budget: &mut KernelBudget,
    ) -> Result<(), KernelErrorV2> {
        // Admission is atomic: every id the declaration introduces (the family, its
        // constructors, its recursor) is checked against the environment and against the
        // others before anything is inserted, so the commit below cannot fail half-way and
        // leave a family without its recursor behind.
        {
            let mut ids = BTreeSet::new();
            let all = core::iter::once(ind.id)
                .chain(ind.ctors.iter().map(|c| c.id))
                .chain(core::iter::once(ind.rec_id));
            for id in all {
                if self.get(id).is_some() || !ids.insert(id) {
                    return Err(KernelErrorV2::DuplicateConst { id });
                }
            }
        }
        if ind.taint.has_eff {
            return Err(KernelErrorV2::TotalityLeak {
                caller: ind.id,
                target: ind.id,
            });
        }
        if ind.taint.has_u {
            return Err(KernelErrorV2::ReadImport {
                caller: ind.id,
                target: ind.id,
            });
        }
        Self::check_level_params(ind.level_params, &ind.level_constraints, budget)?;
        self.check_precond_header(ind.id, &ind.precond, budget)?;

        let ty_taint = scan_term_walls_and_scope(
            self,
            &ind.ty,
            ind.id,
            Totality::Total,
            ind.taint,
            ind.stratum,
            ind.level_params,
            None,
            budget,
        )?;
        if !ty_taint.le(ind.taint) {
            return Err(KernelErrorV2::Fw2TaintDrop {
                declared: ind.taint,
                inferred: ty_taint,
            });
        }

        // Check inductive type header is a telescope of `num_params` params + `num_indices` indices ending in `Sort result_level`.
        let _ = check_term_is_sort(self, &[], &ind.ty, budget)?;
        let (ind_binders, result_level) = split_pi_to_sort(self, &ind.ty, budget)?;
        if ind_binders.len() < ind.num_params as usize {
            return Err(KernelErrorV2::InvalidInductive {
                id: ind.id,
                detail: format!("num_params exceeds Pi arity"),
            });
        }
        let num_params = ind.num_params as usize;
        let param_binders = &ind_binders[..num_params];
        let index_binders = &ind_binders[num_params..];
        let num_indices = index_binders.len() as u32;

        // Temporarily register the inductive type in a working copy so constructor types can reference `ind.id`.
        let mut uses_host_analysis = term_uses_host_analysis(self, &ind.ty, budget)?;
        let mut temp_env = self.clone();
        let ctor_ids: Vec<ConstId> = ind.ctors.iter().map(|c| c.id).collect();
        temp_env.insert_raw(DeclV2 {
            id: ind.id,
            name: ind.name.clone(),
            level_params: ind.level_params,
            level_constraints: ind.level_constraints.clone(),
            taint: ind.taint,
            totality: Totality::Total,
            precond: ind.precond.clone(),
            stratum: ind.stratum,
            ty: ind.ty.clone(),
            kind: DeclKindV2::Inductive(InductiveInfo {
                num_params: ind.num_params,
                num_indices,
                result_level: result_level.clone(),
                allows_large_elim: true,
                ctor_ids: ctor_ids.clone(),
                rec_id: ind.rec_id,
            }),
            uses_host_analysis,
        })?;

        let ind_is_always_prop = level_is_always_zero(&result_level, budget)?;
        let ind_can_be_prop = level_can_be_zero(&result_level, budget)?;

        let mut parsed_ctors: Vec<(CtorInputV2, CtorInfo, bool)> = Vec::new();
        for (ctor_idx, ctor) in ind.ctors.iter().enumerate() {
            let ct_taint = scan_term_walls_and_scope(
                &temp_env,
                &ctor.ty,
                ctor.id,
                Totality::Total,
                ind.taint,
                ind.stratum,
                ind.level_params,
                None,
                budget,
            )?;
            if !ct_taint.le(ind.taint) {
                return Err(KernelErrorV2::Fw2TaintDrop {
                    declared: ind.taint,
                    inferred: ct_taint,
                });
            }
            let _ = check_term_is_sort(&temp_env, &[], &ctor.ty, budget)?;

            // SPEC-0 rule 3.2: the constructor type is read as a literal Π-telescope; nothing
            // is reduced while reading it.
            let (ctor_binders, ret_ty) = split_all_pis(&ctor.ty);
            if ctor_binders.len() < num_params {
                return Err(KernelErrorV2::InvalidCtor {
                    id: ctor.id,
                    detail: format!("constructor has fewer Pi binders than num_params"),
                });
            }

            // Verify parameter binders match inductive parameter binders definitionally
            // (rule 3.3). A parameter domain may not mention the family (rule 3.1: the arity
            // has no self-reference; no reduction may erase an occurrence).
            let mut ctx = Vec::new();
            for p_i in 0..num_params {
                if ctor_binders[p_i].1.mentions_const(ind.id, budget)? {
                    return Err(KernelErrorV2::NonPositiveInductive {
                        ind_id: ind.id,
                        ctor_id: ctor.id,
                    });
                }
                if !is_def_eq_with_ctx(
                    &temp_env,
                    &ctx,
                    &ctor_binders[p_i].1,
                    &param_binders[p_i].1,
                    budget,
                )? {
                    return Err(KernelErrorV2::InvalidCtor {
                        id: ctor.id,
                        detail: format!("constructor param binder {} mismatches inductive param", p_i),
                    });
                }
                ctx.push(LocalEntry {
                    ty: param_binders[p_i].1.clone(),
                    val: None,
                });
            }

            // Check non-param fields for universe level bound, strict positivity, and Prop subsingleton eligibility.
            let field_binders = &ctor_binders[num_params..];
            let mut rec_fields = Vec::new();
            let mut non_prop_fields = Vec::new();

            for (f_idx, (_role, f_ty)) in field_binders.iter().enumerate() {
                let f_lvl = check_term_is_sort(&temp_env, &ctx, f_ty, budget)?;
                // Impredicative Prop allows arbitrary field universes; predicative Type u requires f_lvl <= result_level.
                if !ind_is_always_prop && !level_leq(&f_lvl, &result_level, budget)? {
                    return Err(KernelErrorV2::InvalidCtor {
                        id: ctor.id,
                        detail: format!("field {} universe exceeds inductive result universe", f_idx),
                    });
                }
                if !level_is_always_zero(&f_lvl, budget)? {
                    non_prop_fields.push(f_idx);
                }

                // Strict positivity, on the literal field type (rule 3.5).
                if let Some(rf) = check_strict_positivity(
                    ind.id,
                    ctor.id,
                    ind.level_params,
                    num_params,
                    num_indices,
                    f_idx as u32,
                    f_ty,
                    budget,
                )? {
                    rec_fields.push(rf);
                }

                ctx.push(LocalEntry {
                    ty: f_ty.clone(),
                    val: None,
                });
            }

            // The conclusion must literally be `I.{Param(0), ...} param_0 ... param_{p-1}
            // idx_0 ... idx_{m-1}` (rules 3.2, 3.4), read with no reduction.
            let (ret_head, ret_args) = ret_ty.collect_app_spine();
            if !matches!(ret_head, Term::Const(cid, _) if *cid == ind.id) {
                return Err(KernelErrorV2::CtorNotLiteral {
                    id: ctor.id,
                    detail: format!(
                        "constructor type is not a literal Pi-telescope ending in a literal application of inductive {}",
                        ind.id
                    ),
                });
            }
            if ret_args.len() != num_params + num_indices as usize {
                return Err(KernelErrorV2::InvalidCtor {
                    id: ctor.id,
                    detail: format!("constructor return arg count mismatch"),
                });
            }
            let num_fields = field_binders.len();
            check_uniform_self_reference(
                ind.id,
                ctor.id,
                ind.level_params,
                num_params,
                num_fields,
                ret_head,
                &ret_args,
                "conclusion",
            )?;
            // The conclusion's index arguments may not mention the family (rule 3.4).
            for &idx in &ret_args[num_params..] {
                if idx.mentions_const(ind.id, budget)? {
                    return Err(KernelErrorV2::NonPositiveInductive {
                        ind_id: ind.id,
                        ctor_id: ctor.id,
                    });
                }
            }
            let ret_indices: Vec<Term> = ret_args[num_params..].iter().map(|&t| t.clone()).collect();
            // Lean-4-aligned subsingleton criterion: non-Prop fields that appear
            // literally as return index variables (e.g. `x` in `Acc.intro`) are
            // uniquely determined by the index and permit large elimination.
            let has_non_prop_non_param_field = non_prop_fields.iter().any(|&f_idx| {
                let want = (num_fields - 1 - f_idx) as u32;
                !ret_indices
                    .iter()
                    .any(|idx_arg| matches!(idx_arg, Term::Var(v) if *v == want))
            });

            let info = CtorInfo {
                ind_id: ind.id,
                ctor_idx: ctor_idx as u32,
                num_params: ind.num_params,
                num_fields: field_binders.len() as u32,
                fields: field_binders.to_vec(),
                rec_fields,
                ret_indices,
            };
            parsed_ctors.push((ctor.clone(), info, has_non_prop_non_param_field));
        }

        // Lean-4-aligned large elimination criterion:
        // If `result_level` can be `0` (`Prop`), large elimination is allowed ONLY for
        // subsingletons (0 constructors, or 1 constructor whose non-param fields are all Props).
        let allows_large_elim = if !ind_can_be_prop {
            true
        } else if parsed_ctors.is_empty() {
            true
        } else if parsed_ctors.len() == 1 {
            !parsed_ctors[0].2
        } else {
            false
        };

        // Synthesize recursor type `I.rec`.
        let (rec_level_params, rec_ty) = synthesize_recursor_type(
            &ind,
            param_binders,
            index_binders,
            &parsed_ctors,
            allows_large_elim,
            budget,
        )?;

        // SPEC-0 rule 3.10: the synthesised recursor type must itself be a well-formed type
        // in the environment extended with the family and its constructors. Defence in depth:
        // admission above is meant to make this hold; if it does not, refuse. The constructors
        // go into the working copy (no constructor type can name a constructor, so nothing
        // read from `temp_env` below changes).
        {
            for (ctor, cinfo, _) in &parsed_ctors {
                temp_env.insert_raw(DeclV2 {
                    id: ctor.id,
                    name: ctor.name.clone(),
                    level_params: ind.level_params,
                    level_constraints: ind.level_constraints.clone(),
                    taint: ind.taint,
                    totality: Totality::Total,
                    precond: ind.precond.clone(),
                    stratum: ind.stratum,
                    ty: ctor.ty.clone(),
                    kind: DeclKindV2::Ctor(cinfo.clone()),
                    uses_host_analysis: false,
                })?;
            }
            check_synthesized_recursor_type(&temp_env, ind.id, &rec_ty, budget)?;
        }

        // Everything fallible is done before the first insert into `self`: the host-analysis
        // scan of the constructors and the shift of the recursor's level constraints (which
        // charges the budget). What follows builds the declarations and inserts them; the ids
        // were checked at the top, so no insert can fail and admission stays atomic on every
        // error path, budget exhaustion included.
        for (ctor, _, _) in &parsed_ctors {
            if term_uses_host_analysis(&temp_env, &ctor.ty, budget)? {
                uses_host_analysis = true;
            }
        }
        // The recursor's level constraints name the recursor's level parameters: a large
        // eliminator puts the motive level in front, so the family's parameter `i` is the
        // recursor's `i + 1` (as in `synthesize_recursor_type`).
        let rec_level_constraints = if rec_level_params == ind.level_params {
            ind.level_constraints.clone()
        } else {
            let shifted: Vec<Level> = (0..ind.level_params).map(|i| Level::Param(i + 1)).collect();
            let mut cs = Vec::with_capacity(ind.level_constraints.len());
            for (p, rhs) in &ind.level_constraints {
                cs.push((p + 1, rhs.subst(&shifted, budget)?));
            }
            cs
        };

        let major_arg_pos = num_params + 1 + ctor_ids.len() + num_indices as usize;
        let mut decls: Vec<DeclV2> = Vec::with_capacity(parsed_ctors.len() + 2);
        decls.push(DeclV2 {
            id: ind.id,
            name: ind.name.clone(),
            level_params: ind.level_params,
            level_constraints: ind.level_constraints.clone(),
            taint: ind.taint,
            totality: Totality::Total,
            precond: ind.precond.clone(),
            stratum: ind.stratum,
            ty: ind.ty.clone(),
            kind: DeclKindV2::Inductive(InductiveInfo {
                num_params: ind.num_params,
                num_indices,
                result_level,
                allows_large_elim,
                ctor_ids: ctor_ids.clone(),
                rec_id: ind.rec_id,
            }),
            uses_host_analysis,
        });
        for (ctor, cinfo, _) in parsed_ctors {
            decls.push(DeclV2 {
                id: ctor.id,
                name: ctor.name,
                level_params: ind.level_params,
                level_constraints: ind.level_constraints.clone(),
                taint: ind.taint,
                totality: Totality::Total,
                precond: ind.precond.clone(),
                stratum: ind.stratum,
                ty: ctor.ty,
                kind: DeclKindV2::Ctor(cinfo),
                uses_host_analysis,
            });
        }
        decls.push(DeclV2 {
            id: ind.rec_id,
            name: ind.rec_name,
            level_params: rec_level_params,
            level_constraints: rec_level_constraints,
            taint: ind.taint,
            totality: Totality::Total,
            precond: ind.precond,
            stratum: ind.stratum,
            ty: rec_ty,
            kind: DeclKindV2::Recursor(RecInfo {
                ind_id: ind.id,
                num_params: ind.num_params,
                num_indices,
                num_minors: ctor_ids.len() as u32,
                allows_large_elim,
                major_arg_pos,
                ctor_ids,
            }),
            uses_host_analysis,
        });

        // Commit. Cannot fail: every id was checked absent and pairwise distinct above.
        for decl in decls {
            let inserted = self.insert_raw(decl);
            debug_assert!(inserted.is_ok(), "ids were pre-checked; insert cannot collide");
            inserted?;
        }

        Ok(())
    }
}

fn term_uses_host_analysis(
    env: &Env,
    term: &Term,
    budget: &mut KernelBudget,
) -> Result<bool, KernelErrorV2> {
    let mut stack: Vec<(&Term, u32)> = alloc::vec![(term, 0)];
    while let Some((node, depth)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            Term::Sort(_) | Term::Var(_) => {}
            Term::Const(cid, _) => {
                if env.get(*cid).map(|d| d.uses_host_analysis).unwrap_or(false) {
                    return Ok(true);
                }
            }
            Term::Pi { dom, cod, .. } => {
                stack.push((cod, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::Lam { dom, body, .. } => {
                stack.push((body, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::App(f, a) => {
                stack.push((a, depth + 1));
                stack.push((f, depth + 1));
            }
            Term::Let { dom, val, body } => {
                stack.push((body, depth + 1));
                stack.push((val, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::Quote { inner, .. } => stack.push((inner, depth + 1)),
        }
    }
    Ok(false)
}

fn split_pi_to_sort(
    env: &Env,
    ty: &Term,
    budget: &mut KernelBudget,
) -> Result<(Vec<(RoleSlot, Term)>, Level), KernelErrorV2> {
    let mut binders = Vec::new();
    let mut ctx = Vec::new();
    let mut cur = ty.clone();
    loop {
        match whnf_with_ctx(env, &ctx, &cur, budget)? {
            Term::Pi { role, dom, cod } => {
                binders.push((role, (*dom).clone()));
                ctx.push(LocalEntry {
                    ty: (*dom).clone(),
                    val: None,
                });
                cur = *cod;
            }
            Term::Sort(l) => return Ok((binders, l)),
            _ => return Err(KernelErrorV2::NotASort),
        }
    }
}

fn split_all_pis(ty: &Term) -> (Vec<(RoleSlot, Term)>, Term) {
    // SPEC-0 rule 3.2: a node is a binder iff it is itself a `Pi` node. A `Let`, a λ applied
    // to arguments, or a transparent definition that unfolds to a Π does not count.
    let mut binders = Vec::new();
    let mut cur = ty;
    while let Term::Pi { role, dom, cod } = cur {
        binders.push((*role, (**dom).clone()));
        cur = cod;
    }
    (binders, cur.clone())
}

/// SPEC-0 rule 3.10: the synthesised recursor type is a type (`⊢ rec_ty : Sort ℓ`) in an
/// environment holding the family and its constructors. A budget error passes through
/// unchanged; any other failure refuses the declaration as `InvalidInductive`.
fn check_synthesized_recursor_type(
    rec_env: &Env,
    ind_id: ConstId,
    rec_ty: &Term,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    match check_term_is_sort(rec_env, &[], rec_ty, budget) {
        Ok(_) => Ok(()),
        Err(
            e @ (KernelErrorV2::BudgetStepsExceeded
            | KernelErrorV2::BudgetTraversalsExceeded
            | KernelErrorV2::BudgetDepthExceeded
            | KernelErrorV2::BudgetLevelBranchesExceeded),
        ) => Err(e),
        Err(e) => Err(KernelErrorV2::InvalidInductive {
            id: ind_id,
            detail: format!("synthesised recursor type is not well-typed ({})", e.code()),
        }),
    }
}

/// SPEC-0 rule 3.4: a self-reference `I.{ls} args` (in a recursive field or in the
/// conclusion) carries exactly the family's own level parameters `Param(0) .. Param(n-1)`, in
/// order, and its first `num_params` arguments are exactly the constructor's parameter
/// variables, in order, read literally (not up to conversion). `binders_inside` counts the
/// binders between the last parameter and the occurrence (earlier fields, plus a recursive
/// field's inner binders).
#[allow(clippy::too_many_arguments)]
fn check_uniform_self_reference(
    ind_id: ConstId,
    ctor_id: ConstId,
    ind_level_params: u32,
    num_params: usize,
    binders_inside: usize,
    head: &Term,
    args: &[&Term],
    place: &str,
) -> Result<(), KernelErrorV2> {
    let Term::Const(_, lvls) = head else {
        return Err(KernelErrorV2::NonPositiveInductive { ind_id, ctor_id });
    };
    let levels_uniform = lvls.len() == ind_level_params as usize
        && lvls
            .iter()
            .enumerate()
            .all(|(i, l)| *l == Level::Param(i as u32));
    if !levels_uniform {
        return Err(KernelErrorV2::NonUniformInductive {
            ind_id,
            ctor_id,
            detail: format!(
                "{place}: level arguments must be exactly the family's level parameters in order"
            ),
        });
    }
    for p_i in 0..num_params {
        let expected = Term::Var((binders_inside + (num_params - 1 - p_i)) as u32);
        if *args[p_i] != expected {
            return Err(KernelErrorV2::NonUniformInductive {
                ind_id,
                ctor_id,
                detail: format!(
                    "{place}: parameter argument {p_i} must be exactly the constructor's parameter variable"
                ),
            });
        }
    }
    Ok(())
}

/// Strict positivity on the literal field type (SPEC-0 rule 3.5). The field either does not
/// mention the family at all, or is literally `Π (b_1 : B_1) … (b_k : B_k), I params indices`
/// with no `B` and no index mentioning the family, and the self-reference uniform (rule 3.4).
/// Nothing is reduced: an occurrence that a reduction would erase still counts.
#[allow(clippy::too_many_arguments)]
fn check_strict_positivity(
    ind_id: ConstId,
    ctor_id: ConstId,
    ind_level_params: u32,
    num_params: usize,
    num_indices: u32,
    field_idx: u32,
    field_ty: &Term,
    budget: &mut KernelBudget,
) -> Result<Option<RecFieldInfo>, KernelErrorV2> {
    if !field_ty.mentions_const(ind_id, budget)? {
        return Ok(None);
    }
    let (inner_binders, target) = split_all_pis(field_ty);
    for (_, dom) in &inner_binders {
        // `ind_id` MUST NOT appear negatively (in any domain of a field's Pi telescope).
        if dom.mentions_const(ind_id, budget)? {
            return Err(KernelErrorV2::NonPositiveInductive { ind_id, ctor_id });
        }
    }
    let (head, args) = target.collect_app_spine();
    if !matches!(head, Term::Const(cid, _) if *cid == ind_id) {
        // The family occurs, but not as the head of the field's literal final codomain.
        return Err(KernelErrorV2::NonPositiveInductive { ind_id, ctor_id });
    }
    if args.len() != num_params + num_indices as usize {
        return Err(KernelErrorV2::NonPositiveInductive { ind_id, ctor_id });
    }
    for &arg in &args {
        if arg.mentions_const(ind_id, budget)? {
            return Err(KernelErrorV2::NonPositiveInductive { ind_id, ctor_id });
        }
    }
    check_uniform_self_reference(
        ind_id,
        ctor_id,
        ind_level_params,
        num_params,
        field_idx as usize + inner_binders.len(),
        head,
        &args,
        "recursive field",
    )?;
    let target_indices: Vec<Term> = args[num_params..].iter().map(|&t| t.clone()).collect();
    Ok(Some(RecFieldInfo {
        field_idx,
        binder_count: inner_binders.len() as u32,
        binders: inner_binders,
        target_indices,
    }))
}

/// Synthesize the full dependent recursor type `I.rec` (supporting `Sum`, `Nat`, `Eq`, etc.).
fn synthesize_recursor_type(
    ind: &InductiveInputV2,
    param_binders: &[(RoleSlot, Term)],
    index_binders: &[(RoleSlot, Term)],
    parsed_ctors: &[(CtorInputV2, CtorInfo, bool)],
    allows_large_elim: bool,
    budget: &mut KernelBudget,
) -> Result<(u32, Term), KernelErrorV2> {
    let num_params = param_binders.len();
    let num_indices = index_binders.len();
    let num_minors = parsed_ctors.len();

    // If large elimination is allowed, add one extra motive universe parameter at index `0`
    // and shift the inductive's universe parameters by `+1`.
    let (rec_level_params, motive_lvl, ind_lvls): (u32, Level, Vec<Level>) = if allows_large_elim {
        let ls = (0..ind.level_params)
            .map(|i| Level::Param(i + 1))
            .collect();
        (ind.level_params + 1, Level::Param(0), ls)
    } else {
        let ls = (0..ind.level_params).map(Level::Param).collect();
        (ind.level_params, Level::Zero, ls)
    };

    let lift_levels = |t: &Term, b: &mut KernelBudget| -> Result<Term, KernelErrorV2> {
        if allows_large_elim && ind.level_params > 0 {
            t.subst_levels(&ind_lvls, b)
        } else {
            Ok(t.clone())
        }
    };

    // Context layout inside final return type:
    // `[params (P), motive (1), minors (C), indices (M), major (1)]`
    // Target: `motive idx_0 ... idx_{M-1} major`
    let motive_db_in_ret = (num_minors + num_indices + 1) as u32;
    let mut ret_app = Term::Var(motive_db_in_ret);
    for m_i in 0..num_indices {
        ret_app = Term::app(ret_app, Term::Var((num_indices - m_i) as u32));
    }
    ret_app = Term::app(ret_app, Term::Var(0));

    // Major premise type in context `[params (P), motive (1), minors (C), indices (M)]`:
    // `I.{ind_lvls} p_0 ... p_{P-1} idx_0 ... idx_{M-1}`
    let mut major_ty = Term::Const(ind.id, ind_lvls.clone());
    for p_i in 0..num_params {
        let db = (num_indices + num_minors + 1 + (num_params - 1 - p_i)) as u32;
        major_ty = Term::app(major_ty, Term::Var(db));
    }
    for m_i in 0..num_indices {
        let db = (num_indices - 1 - m_i) as u32;
        major_ty = Term::app(major_ty, Term::Var(db));
    }

    let mut body = Term::pi(RoleSlot::Elim, major_ty, ret_app);

    // Wrap index binders `idx_0 ... idx_{M-1}` (shifted past `motive (1) + minors (C)`).
    for m_i in (0..num_indices).rev() {
        let (role, ref idx_dom) = index_binders[m_i];
        let lifted = lift_levels(idx_dom, budget)?;
        let shifted = lifted.shift((1 + num_minors) as u32, m_i as u32, budget)?;
        body = Term::pi(role, shifted, body);
    }

    // Wrap minor premise binders `minor_0 ... minor_{C-1}` in reverse order.
    for c_i in (0..num_minors).rev() {
        let (ref ctor, ref cinfo, _) = parsed_ctors[c_i];
        let num_fields = cinfo.fields.len();
        let num_rec = cinfo.rec_fields.len();
        let prior_minors = c_i; // binders between params and this minor: `motive (1) + prior_minors`
        let shift_past_motive_minors = (1 + prior_minors) as u32;

        // Inside minor_c, context is `[params (P), motive (1), minors (c_i), fields (F), ihs (R)]`.
        // Minor return type: `motive ret_idx_0 ... ret_idx_{M-1} (Ctor params fields)`
        let motive_db = (num_rec + num_fields + prior_minors) as u32;
        let mut minor_ret = Term::Var(motive_db);
        for ret_idx in &cinfo.ret_indices {
            let lifted = lift_levels(ret_idx, budget)?;
            // `ret_idx` lives in `[params, fields]`; shift params past `motive + prior_minors`, then shift all past `ihs`.
            let s1 = lifted.shift(shift_past_motive_minors, num_fields as u32, budget)?;
            let s2 = s1.shift(num_rec as u32, 0, budget)?;
            minor_ret = Term::app(minor_ret, s2);
        }
        let mut ctor_app = Term::Const(ctor.id, ind_lvls.clone());
        for p_i in 0..num_params {
            let db = (num_rec + num_fields + prior_minors + 1 + (num_params - 1 - p_i)) as u32;
            ctor_app = Term::app(ctor_app, Term::Var(db));
        }
        for f_i in 0..num_fields {
            let db = (num_rec + (num_fields - 1 - f_i)) as u32;
            ctor_app = Term::app(ctor_app, Term::Var(db));
        }
        minor_ret = Term::app(minor_ret, ctor_app);

        // Wrap IH binders for each recursive field in reverse order.
        let mut minor_ty = minor_ret;
        for (r_pos, rf) in cinfo.rec_fields.iter().enumerate().rev() {
            let k = rf.binder_count as usize;
            // Inside IH type, context is `[params, motive, prior_minors, fields, prev_ihs (r_pos), inner_binders (k)]`.
            let motive_db_ih = (k + r_pos + num_fields + prior_minors) as u32;
            let mut ih_ret = Term::Var(motive_db_ih);
            for t_idx in &rf.target_indices {
                let lifted = lift_levels(t_idx, budget)?;
                // `t_idx` lives in `[params, fields_0..field_idx, inner_binders]`.
                // Shift `fields_before` past `fields_after + prev_ihs`, shift `params` past `motive + prior_minors`.
                let fields_after = num_fields - (rf.field_idx as usize);
                let s0 = lifted.shift(
                    (fields_after + r_pos) as u32,
                    k as u32,
                    budget,
                )?;
                let s1 = s0.shift(
                    shift_past_motive_minors,
                    (k + r_pos + num_fields) as u32,
                    budget,
                )?;
                ih_ret = Term::app(ih_ret, s1);
            }
            let field_db = (k + r_pos + (num_fields - 1 - rf.field_idx as usize)) as u32;
            let mut field_call = Term::Var(field_db);
            for b in (0..k).rev() {
                field_call = Term::app(field_call, Term::Var(b as u32));
            }
            ih_ret = Term::app(ih_ret, field_call);

            // Wrap inner binders of the recursive field.
            let mut ih_ty = ih_ret;
            for (b_i, (b_role, b_dom)) in rf.binders.iter().enumerate().rev() {
                let lifted = lift_levels(b_dom, budget)?;
                let fields_after = num_fields - (rf.field_idx as usize);
                let s0 = lifted.shift((fields_after + r_pos) as u32, b_i as u32, budget)?;
                let s1 = s0.shift(
                    shift_past_motive_minors,
                    (b_i + r_pos + num_fields) as u32,
                    budget,
                )?;
                ih_ty = Term::pi(*b_role, s1, ih_ty);
            }
            minor_ty = Term::pi(RoleSlot::Premise, ih_ty, minor_ty);
        }

        // Wrap field binders `f_0 ... f_{F-1}` in reverse order.
        for f_i in (0..num_fields).rev() {
            let (f_role, ref f_dom) = cinfo.fields[f_i];
            let lifted = lift_levels(f_dom, budget)?;
            let shifted = lifted.shift(shift_past_motive_minors, f_i as u32, budget)?;
            minor_ty = Term::pi(f_role, shifted, minor_ty);
        }

        body = Term::pi(RoleSlot::Premise, minor_ty, body);
    }

    // Build motive type in context `[params (P)]`:
    // `Pi idx_0 ... idx_{M-1}, (I.{ind_lvls} params indices) -> Sort motive_lvl`.
    let mut ind_app_for_motive = Term::Const(ind.id, ind_lvls.clone());
    for p_i in 0..num_params {
        let db = (num_indices + (num_params - 1 - p_i)) as u32;
        ind_app_for_motive = Term::app(ind_app_for_motive, Term::Var(db));
    }
    for m_i in 0..num_indices {
        let db = (num_indices - 1 - m_i) as u32;
        ind_app_for_motive = Term::app(ind_app_for_motive, Term::Var(db));
    }
    let mut motive_ty = Term::pi(RoleSlot::Elim, ind_app_for_motive, Term::Sort(motive_lvl));
    for m_i in (0..num_indices).rev() {
        let (role, ref idx_dom) = index_binders[m_i];
        let lifted = lift_levels(idx_dom, budget)?;
        motive_ty = Term::pi(role, lifted, motive_ty);
    }

    body = Term::pi(RoleSlot::Motive, motive_ty, body);

    // Wrap parameter binders `p_0 ... p_{P-1}` in reverse order.
    for p_i in (0..num_params).rev() {
        let (role, ref p_dom) = param_binders[p_i];
        let lifted = lift_levels(p_dom, budget)?;
        body = Term::pi(role, lifted, body);
    }

    Ok((rec_level_params, body))
}

fn collect_term_const_ids(
    term: &Term,
    seen: &mut BTreeSet<ConstId>,
    work: &mut Vec<ConstId>,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    let mut stack: Vec<(&Term, u32)> = vec![(term, 0)];
    while let Some((node, depth)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            Term::Sort(_) | Term::Var(_) => {}
            Term::Const(cid, _) => {
                if seen.insert(*cid) {
                    work.push(*cid);
                }
            }
            Term::Pi { dom, cod, .. } => {
                stack.push((cod, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::Lam { dom, body, .. } => {
                stack.push((body, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::App(f, a) => {
                stack.push((a, depth + 1));
                stack.push((f, depth + 1));
            }
            Term::Let { dom, val, body } => {
                stack.push((body, depth + 1));
                stack.push((val, depth + 1));
                stack.push((dom, depth + 1));
            }
            Term::Quote { inner, .. } => stack.push((inner, depth + 1)),
        }
    }
    Ok(())
}

fn collect_precond_yu_ledgers<'a>(
    expr: &'a PrecondExpr,
    out: &mut Vec<(&'a str, &'a [String], &'a [String])>,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    let mut stack: Vec<(&'a PrecondExpr, u32)> = vec![(expr, 0)];
    while let Some((node, depth)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            PrecondExpr::YuDualLedger {
                yu_name,
                preserved,
                discarded,
            } => {
                out.push((yu_name.as_str(), preserved.as_slice(), discarded.as_slice()));
            }
            PrecondExpr::And(items) | PrecondExpr::Or(items) => {
                for item in items.iter().rev() {
                    stack.push((item, depth + 1));
                }
            }
            PrecondExpr::Refines { base, extra } => {
                stack.push((extra, depth + 1));
                stack.push((base, depth + 1));
            }
            PrecondExpr::Top
            | PrecondExpr::DomainSub { .. }
            | PrecondExpr::HorizonClosed { .. }
            | PrecondExpr::ScaleLeq { .. }
            | PrecondExpr::SurgicalIso { .. }
            | PrecondExpr::CoverGlued { .. }
            | PrecondExpr::YuanPermitted { .. } => {}
        }
    }
    Ok(())
}

fn collect_precond_leaf_symbols<'a>(
    expr: &'a PrecondExpr,
    out: &mut Vec<(&'a str, bool)>,
    budget: &mut KernelBudget,
) -> Result<(), KernelErrorV2> {
    let mut stack: Vec<(&'a PrecondExpr, u32)> = vec![(expr, 0)];
    while let Some((node, depth)) = stack.pop() {
        budget.check_depth(depth)?;
        budget.charge_traversal()?;
        match node {
            PrecondExpr::Top | PrecondExpr::YuDualLedger { .. } => {}
            PrecondExpr::DomainSub { sub, sup } => {
                out.push((sub.as_str(), false));
                out.push((sup.as_str(), false));
            }
            PrecondExpr::HorizonClosed { window, claim } => {
                out.push((window.as_str(), false));
                let is_clause = window == "goal_clause";
                out.push((claim.as_str(), is_clause));
            }
            PrecondExpr::ScaleLeq { lhs, rhs } => {
                out.push((lhs.as_str(), false));
                out.push((rhs.as_str(), false));
            }
            PrecondExpr::SurgicalIso { channel, scope } => {
                out.push((channel.as_str(), false));
                out.push((scope.as_str(), false));
            }
            PrecondExpr::CoverGlued { atlas } => {
                out.push((atlas.as_str(), false));
            }
            PrecondExpr::YuanPermitted { stance } => {
                out.push((stance.as_str(), false));
            }
            PrecondExpr::And(items) | PrecondExpr::Or(items) => {
                for item in items.iter().rev() {
                    stack.push((item, depth + 1));
                }
            }
            PrecondExpr::Refines { base, extra } => {
                stack.push((extra, depth + 1));
                stack.push((base, depth + 1));
            }
        }
    }
    Ok(())
}

fn decl_name_matches_dim(decl_name: &str, dim: &str) -> bool {
    decl_name == dim
        || decl_name
            .strip_suffix(dim)
            .map_or(false, |prefix| prefix.ends_with('.') || prefix.ends_with('_'))
}

fn precond_leaf_matches_dim(leaf: &str, dim: &str, preserved: &[String], is_clause: bool) -> bool {
    let mut cleaned = String::from(leaf);
    // Avoid false positives when a strictly longer preserved invariant contains `dim` as a substring.
    for p in preserved {
        if p.len() > dim.len() && p.contains(dim) {
            cleaned = cleaned.replace(p.as_str(), "");
        }
    }
    if cleaned == dim {
        return true;
    }
    let zhi_dim = format!("之{}", dim);
    let dot_dim = format!(".{}", dim);
    if cleaned.contains(&zhi_dim) || cleaned.contains(&dot_dim) {
        return true;
    }
    is_clause && cleaned.contains(dim)
}

#[cfg(test)]
mod host_anchor_tests {
    use super::*;

    fn bridge(module: &str, theorem: &str) -> DeclInputV2 {
        DeclInputV2::HostAnalysisBridge {
            id: 700,
            name: String::from("anchorProbe"),
            level_params: 0,
            level_constraints: vec![],
            taint: WallTaint::pure_s1(),
            precond: PrecondHeader::top(),
            stratum: None,
            ty: Term::prop(),
            host_module: String::from(module),
            host_theorem: String::from(theorem),
            axiom_profile: String::from("mathlib_classical_standard"),
        }
    }

    fn admits(module: &str, theorem: &str) -> bool {
        let mut env = Env::new();
        let mut budget = KernelBudget::default();
        match env.add_decl(bridge(module, theorem), &mut budget) {
            Ok(()) => true,
            Err(KernelErrorV2::ExportHostAxioms { .. }) => false,
            Err(other) => panic!("unexpected error for {module} / {theorem}: {other:?}"),
        }
    }

    #[test]
    fn test_host_analysis_bridge_rejects_malformed_anchors() {
        assert!(admits("Dao.Analysis.Dynamics.DescentAndInvariance", "Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"));
        assert!(admits(
            "Dao.Analysis.Geometry.BaseNorm",
            "Dao.Analysis.Geometry.BaseNorm.BaseNormSpace.baseDistTriangle"
        ));
        assert!(admits("Wen4TraceSoundness", "Wen4TraceSoundness.runGlyphSeqAppend"));
        assert!(admits("Dao.Core.Dissipation.OrderedScale", "Dao.Core.Dissipation.OrderedScale.OrderedScale.le"));

        for (module, theorem) in [
            ("", ""),
            ("   ", "   "),
            ("Dao.Analysis.Dynamics.DescentAndInvariance", ""),
            ("", "Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"),
            ("Mathlib.Analysis", "Mathlib.Analysis.foo"),
            ("Dao", "Dao"),
            ("Dao.Analysis.Dynamics.DescentAndInvariance", "Dao.Analysis.Dynamics."),
            ("Dao.Analysis.Dynamics.DescentAndInvariance", "Dao.Analysis..smoothStepDescent"),
            ("Dao.Analysis.Dynamics.DescentAndInvariance", "Dao.Analysis.Dynamics.smooth StepDescent"),
            ("Dao.Analysis.Dynamics.DescentAndInvariance", "Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent\n"),
            ("Dao.Analysis.Dynamics.DescentAndInvariance", "Dao.Analysis.Dynamics.\u{0}x"),
            ("Dao.Analysis.Dynamics.DescentAndInvariance", " Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"),
            ("Dao.Analysis.Dynamics.DescentAndInvariance", "Dao.Analysis.Dynamics.1bad"),
            ("Dao.Analysis.Dynamics.DescentAndInvariance", "Dao.Analysis.Dynamics.«smooth»"),
            ("Dao.Analysis.Dynamics.DescentAndInvariance", "Dao.Analysis.Probability.Divergences.tvDistPushKernelDobrushin"),
            ("Dao.Analysis.Dyn", "Dao.Analysis.Dynamics.DescentAndInvariance.smoothStepDescent"),
            ("Wen4TraceSoundness", "Wen4TraceSoundness"),
        ] {
            assert!(!admits(module, theorem), "must reject {module:?} / {theorem:?}");
        }
    }
}

#[cfg(test)]
mod recursor_type_check_tests {
    use super::*;

    /// SPEC-0 rule 3.10 (E): the check refuses an ill-formed recursor type with
    /// `InvalidInductive` and accepts a well-formed one. Since A–D landed, admission no
    /// longer produces an ill-typed recursor for any family found, so the check is
    /// exercised directly here. (With only this check in place and A not yet fixed, it
    /// refused the non-uniform families of `tests/inductive_admission.rs` as
    /// `InvalidInductive`, which closed the empty-type proof on its own.)
    #[test]
    fn synthesized_recursor_type_is_type_checked() {
        let env = Env::new();
        let mut b = KernelBudget::default();
        // `Π (x : Sort 0), x x` is not a type: `x` is not a function.
        let bad = Term::pi(RoleSlot::Any, Term::prop(), Term::app(Term::Var(0), Term::Var(0)));
        let r = check_synthesized_recursor_type(&env, 9, &bad, &mut b);
        assert!(
            matches!(&r, Err(KernelErrorV2::InvalidInductive { id: 9, detail }) if detail.contains("recursor")),
            "{r:?}"
        );
        // `Π (x : Sort 0), x` is.
        let good = Term::pi(RoleSlot::Any, Term::prop(), Term::Var(0));
        assert_eq!(check_synthesized_recursor_type(&env, 9, &good, &mut b), Ok(()));
        // A budget error is passed through, not turned into a refusal of the family.
        let mut tiny = KernelBudget {
            max_steps: 0,
            ..KernelBudget::default()
        };
        assert_eq!(
            check_synthesized_recursor_type(&env, 9, &good, &mut tiny),
            Err(KernelErrorV2::BudgetStepsExceeded)
        );
    }
}
