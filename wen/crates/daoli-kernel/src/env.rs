//! Logical environment, inductive definitions, strict normalized positivity,
//! Lean-4-aligned `Prop` subsingleton elimination, and automatic recursor synthesis
//! (DESIGN.md §1.3 & §1.4, K-ATK-2, K-ATK-3, K-ATK-4, K-ATK-8).

use alloc::boxed::Box;

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::budget::KernelBudget;
use crate::check::{
    check_term_is_sort, infer_type_with_ctx, is_def_eq_with_ctx, scan_term_taint_and_scope,
    whnf_with_ctx, LocalEntry,
};
use crate::error::KernelError;
use crate::level::{
    check_constraints_acyclic, level_can_be_zero, level_eq, level_is_always_zero, level_leq, Level,
};
use crate::taint::{MetadataTable, OfferId, ReadingId, TaintEffect};
use crate::term::{ConstId, RoleSlot, Term};

pub(crate) const MAX_ARITY: u32 = 256;

pub(crate) fn check_parameters(levels: u32, effects: u32, constraints: &[(u32, Level)], budget: &mut KernelBudget) -> Result<u64, KernelError> {
    if levels > MAX_ARITY || effects > MAX_ARITY {
        return Err(KernelError::LimitMemoryBudget);
    }
    let start = budget.traversals;
    for (param, rhs) in constraints {
        Level::Param(*param).check_scope(levels, budget)?;
        rhs.check_scope(levels, budget)?;
    }
    // Scope visits the pair's LHS and every owned level node on its RHS.
    let copy_bytes = (budget.traversals - start).saturating_mul(core::mem::size_of::<Level>() as u64);
    check_constraints_acyclic(constraints, budget)?;
    Ok(copy_bytes)
}

/// Totality annotation on incoming declarations.
/// `Partial` is physically exiled from `Daoli-μCIC` logical `Env` (K-ATK-4).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Totality {
    Total,
    Partial,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CtorInput {
    pub id: ConstId,
    pub name: String,
    pub ty: Term,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductiveInput {
    pub id: ConstId,
    pub name: String,
    pub level_params: u32,
    pub eff_params: u32,
    pub declared_eff: TaintEffect,
    pub num_params: u32,
    pub mutual_count: u32,
    pub ty: Term,
    pub ctors: Vec<CtorInput>,
    pub rec_id: ConstId,
    pub rec_name: String,
    pub level_constraints: Vec<(u32, Level)>,
}

/// Incoming declaration to check and insert into `Env`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclInput {
    Def {
        id: ConstId,
        name: String,
        level_params: u32,
        eff_params: u32,
        declared_eff: TaintEffect,
        totality: Totality,
        ty: Term,
        val: Term,
        transparent: bool,
        level_constraints: Vec<(u32, Level)>,
    },
    Thm {
        id: ConstId,
        name: String,
        level_params: u32,
        eff_params: u32,
        declared_eff: TaintEffect,
        totality: Totality,
        ty: Term,
        proof: Term,
        level_constraints: Vec<(u32, Level)>,
    },
    Inductive(InductiveInput),
    /// Explicitly rejected if submitted to logical `Env` (K-ATK-8).
    Offer {
        id: OfferId,
        name: String,
        summary: String,
        has_lean_anchors: bool,
    },
    /// Explicitly rejected if submitted to logical `Env` (K-ATK-7).
    Reading {
        id: ReadingId,
        name: String,
        summary: String,
    },
}

/// Metadata for a recursive field in a constructor (for recursor synthesis & iota reduction).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecFieldInfo {
    /// Index among the constructor's non-param fields (`0..num_fields`).
    pub field_idx: u32,
    /// Number of extra `Pi` binders inside the recursive field's type (e.g., `2` for `Acc.intro`).
    pub binder_count: u32,
    /// Binder domains `(role, dom_eff, latent_eff, dom)` of the recursive field,
    /// in de Bruijn context of `[params..., fields_before_this..., inner_binders...]`.
    pub binders: Vec<(RoleSlot, TaintEffect, TaintEffect, Term)>,
    /// Index arguments passed to `I` at the head of this recursive field's return type,
    /// in de Bruijn context of `[params..., fields_before_this..., inner_binders...]`.
    pub target_indices: Vec<Term>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CtorInfo {
    pub ind_id: ConstId,
    pub ctor_idx: u32,
    pub num_params: u32,
    pub num_fields: u32,
    /// Non-param field types `(role, dom_eff, latent_eff, dom)` in context of `[params..., prev_fields...]`.
    pub fields: Vec<(RoleSlot, TaintEffect, TaintEffect, Term)>,
    /// Recursive fields among `0..num_fields`.
    pub rec_fields: Vec<RecFieldInfo>,
    /// Return index terms in context of `[params..., all_fields...]`.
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
    /// 0-based position of the major premise among all arguments to `I.rec`:
    /// `params (num_params) + motive (1) + minors (num_minors) + indices (num_indices)`
    pub major_arg_pos: usize,
    pub ctor_ids: Vec<ConstId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclKind {
    Def {
        val: Term,
        transparent: bool,
    },
    Thm {
        proof: Term,
    },
    Inductive(InductiveInfo),
    Ctor(CtorInfo),
    Recursor(RecInfo),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Decl {
    pub id: ConstId,
    pub name: String,
    pub level_params: u32,
    pub level_constraints: Vec<(u32, Level)>,
    pub eff_params: u32,
    pub declared_eff: TaintEffect,
    pub ty: Term,
    pub kind: DeclKind,
}

/// Verified logical environment. Only kernel-checked `Total` declarations enter `decls`.
/// Bodyless `[S3]` offers and `[U]` readings stay strictly isolated in `metadata`.
#[derive(Clone, Debug, Default)]
pub struct Env {
    decls: Vec<Decl>,
    order: Vec<ConstId>,
    pub metadata: MetadataTable,
}

impl Env {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get(&self, id: ConstId) -> Option<&Decl> {
        self.decls.binary_search_by_key(&id, |d| d.id).ok().map(|i| &self.decls[i])
    }

    fn insert(&mut self, decl: Decl) {
        let slot = self.decls.partition_point(|d| d.id < decl.id);
        self.decls.insert(slot, decl);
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

    /// Check and insert a declaration into the logical environment.
    pub fn add_decl(
        &mut self,
        input: DeclInput,
        budget: &mut KernelBudget,
    ) -> Result<(), KernelError> {
        match input {
            DeclInput::Offer {
                has_lean_anchors, ..
            } => {
                if has_lean_anchors {
                    Err(KernelError::OfferLeanAnchor)
                } else {
                    Err(KernelError::OfferInLogicalEnv)
                }
            }
            DeclInput::Reading { .. } => Err(KernelError::ReadImport),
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
            } => self.add_value(
                id,
                name,
                level_params,
                eff_params,
                declared_eff,
                totality,
                ty,
                val,
                Some(transparent),
                level_constraints,
                budget,
            ),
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
            } => self.add_value(
                id,
                name,
                level_params,
                eff_params,
                declared_eff,
                totality,
                ty,
                proof,
                None,
                level_constraints,
                budget,
            ),
            DeclInput::Inductive(ind) => self.add_inductive(ind, budget),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn add_value(
        &mut self,
        id: ConstId,
        name: String,
        level_params: u32,
        eff_params: u32,
        declared_eff: TaintEffect,
        totality: Totality,
        ty: Term,
        val: Term,
        transparency: Option<bool>,
        level_constraints: Vec<(u32, Level)>,
        budget: &mut KernelBudget,
    ) -> Result<(), KernelError> {
        if totality == Totality::Partial {
            return Err(KernelError::PartialInLogicalEnv);
        }
        if self.get(id).is_some() {
            return Err(KernelError::DuplicateConstId { id });
        }
        check_parameters(level_params, eff_params, &level_constraints, budget)?;
        declared_eff.validate(eff_params)?;
        declared_eff.forbid_reading_u()?;

        // Pre-reduction full scan of BOTH signature and body (K-ATK-5, K-ATK-7).
        let ty_scan_eff =
            scan_term_taint_and_scope(self, &ty, id, level_params, eff_params, None, budget)?;
        let val_scan_eff =
            scan_term_taint_and_scope(self, &val, id, level_params, eff_params, None, budget)?;
        if !ty_scan_eff.le_taint(&declared_eff) || !val_scan_eff.le_taint(&declared_eff) {
            return Err(KernelError::TaintDrop);
        }

        // Verify `ty : Sort(_)`
        let mut ctx = Vec::new();
        let ty_lvl = check_term_is_sort(self, &mut ctx, &ty, budget)?;

        if transparency.is_none() && !level_is_always_zero(&ty_lvl, budget)? {
            return Err(KernelError::NotASort);
        }

        // Verify `val : val_ty` and `val_ty == ty` and `val_eff <= declared_eff`
        let (val_ty, val_eff) = infer_type_with_ctx(self, &mut ctx, &val, budget)?;
        if !val_eff.le_taint(&declared_eff) {
            return Err(KernelError::TaintDrop);
        }
        if !is_def_eq_with_ctx(self, &mut ctx, &val_ty, &ty, budget)? {
            return Err(KernelError::TypeMismatch);
        }

        self.insert(
            Decl {
                id,
                name,
                level_params,
                eff_params,
                declared_eff,
                ty,
                level_constraints,
                kind: match transparency {
                    Some(transparent) => DeclKind::Def { val, transparent },
                    None => DeclKind::Thm { proof: val },
                },
            },
        );
        self.order.push(id);
        Ok(())
    }

    fn add_inductive(
        &mut self,
        ind: InductiveInput,
        budget: &mut KernelBudget,
    ) -> Result<(), KernelError> {
        if ind.mutual_count > 1 {
            return Err(KernelError::UnsupportedMutualOrNested);
        }
        if ind.num_params > MAX_ARITY || ind.ctors.len() > MAX_ARITY as usize {
            return Err(KernelError::LimitMemoryBudget);
        }
        let constraint_bytes = check_parameters(ind.level_params, ind.eff_params, &ind.level_constraints, budget)?;
        // One copy per constructor and family. The recursor takes the original vector.
        budget.charge_alloc(constraint_bytes.saturating_mul(ind.ctors.len() as u64 + 1))?;
        ind.declared_eff.validate(ind.eff_params)?;
        ind.declared_eff.forbid_reading_u()?;

        // Check all IDs are fresh and mutually distinct.
        if self.get(ind.id).is_some() {
            return Err(KernelError::DuplicateConstId { id: ind.id });
        }
        let mut new_ids: Vec<ConstId> = vec![ind.id];
        for c in &ind.ctors {
            if self.get(c.id).is_some() || new_ids.contains(&c.id) {
                return Err(KernelError::DuplicateConstId { id: c.id });
            }
            new_ids.push(c.id);
        }
        if self.get(ind.rec_id).is_some() || new_ids.contains(&ind.rec_id) {
            return Err(KernelError::DuplicateConstId { id: ind.rec_id });
        }

        // Pre-reduction scan on type former signature (I cannot mention itself).
        let ty_scan_eff = scan_term_taint_and_scope(
            self,
            &ind.ty,
            ind.id,
            ind.level_params,
            ind.eff_params,
            None,
            budget,
        )?;
        if !ty_scan_eff.le_taint(&ind.declared_eff) {
            return Err(KernelError::TaintDrop);
        }

        // Unpack I's telescope into params, indices, and result Sort(res_level).
        let mut ctx: Vec<LocalEntry> = Vec::new();
        check_term_is_sort(self, &mut ctx, &ind.ty, budget)?;
        let mut param_binders: Vec<(RoleSlot, TaintEffect, TaintEffect, Term)> = Vec::new();
        let mut index_binders: Vec<(RoleSlot, TaintEffect, TaintEffect, Term)> = Vec::new();
        let mut cur = ind.ty.clone_budgeted(budget)?;
        let mut total_binders = 0u32;
        let res_level = loop {
            let norm = whnf_with_ctx(self, &mut ctx, &cur, budget)?;
            match norm {
                Term::Pi {
                    role,
                    dom_eff,
                    latent_eff,
                    dom,
                    cod,
                } => {
                    let _ = check_term_is_sort(self, &mut ctx, &dom, budget)?;
                    if total_binders < ind.num_params {
                        param_binders.push((role, dom_eff.clone(), latent_eff.clone(), dom.clone_budgeted(budget)?));
                    } else {
                        index_binders.push((role, dom_eff.clone(), latent_eff.clone(), dom.clone_budgeted(budget)?));
                    }
                    ctx.push(LocalEntry {
                        ty: *dom,
                        eff: dom_eff,
                        val: None,
                    });
                    total_binders += 1;
                    cur = *cod;
                }
                Term::Sort(l) => break l,
                _ => return Err(KernelError::InductiveNotSort),
            }
        };
        if (param_binders.len() as u32) != ind.num_params {
            return Err(KernelError::InvalidUniformParam);
        }
        let num_indices = index_binders.len() as u32;
        let res_is_prop = level_is_always_zero(&res_level, budget)?;
        let res_can_be_prop = level_can_be_zero(&res_level, budget)?;

        // Make the family available while checking constructor types.

        let placeholder_info = InductiveInfo {
            num_params: ind.num_params,
            num_indices,
            result_level: res_level.clone(),
            allows_large_elim: false,
            ctor_ids: ind.ctors.iter().map(|c| c.id).collect(),
            rec_id: ind.rec_id,
        };
        self.insert(
            Decl {
                id: ind.id,
                name: ind.name.clone(),
                level_params: ind.level_params,
                eff_params: ind.eff_params,
                declared_eff: ind.declared_eff.clone(),
                ty: ind.ty.clone_budgeted(budget)?,
                level_constraints: ind.level_constraints.clone(),
                kind: DeclKind::Inductive(placeholder_info),
            },
        );

        // Remove the provisional family on both success and error.
        let checked = (|| {
            let mut parsed_ctors: Vec<(ConstId, String, Term, CtorInfo, Vec<bool>)> = Vec::new();
            for (ctor_idx, ctor) in ind.ctors.iter().enumerate() {
                // Scan constructor type (allowing self-reference to `ind.id`, rejecting other forward refs).
                let c_scan_eff = scan_term_taint_and_scope(
                    self,
                    &ctor.ty,
                    ctor.id,
                    ind.level_params,
                    ind.eff_params,
                    Some(ind.id),
                    budget,
                )?;
                if !c_scan_eff.le_taint(&ind.declared_eff) {
                    return Err(KernelError::TaintDrop);
                }

                // Check constructor type is a well-formed telescope matching params, strictly positive fields, and I head.
                let mut cctx: Vec<LocalEntry> = Vec::new();
                check_term_is_sort(self, &mut cctx, &ctor.ty, budget)?;
                let mut ccur = ctor.ty.clone_budgeted(budget)?;

                // 1. Check uniform parameter prefix matches I's parameters.
                for p_idx in 0..(ind.num_params as usize) {
                    let norm = whnf_with_ctx(self, &mut cctx, &ccur, budget)?;
                    let Term::Pi {
                        role,
                        dom_eff,
                        latent_eff,
                        dom,
                        cod,
                    } = norm
                    else {
                        return Err(KernelError::InvalidUniformParam);
                    };
                    let (p_role, p_deff, p_leff, p_dom) = &param_binders[p_idx];
                    if role != *p_role || dom_eff != *p_deff || latent_eff != *p_leff {
                        return Err(KernelError::InvalidUniformParam);
                    }
                    let _ = check_term_is_sort(self, &mut cctx, &dom, budget)?;
                    if !is_def_eq_with_ctx(self, &mut cctx, &dom, p_dom, budget)? {
                        return Err(KernelError::InvalidUniformParam);
                    }
                    cctx.push(LocalEntry {
                        ty: *dom,
                        eff: dom_eff,
                        val: None,
                    });
                    ccur = *cod;
                }

                // 2. Unpack non-param fields, enforcing universe constraint & normalized strict positivity.
                let mut fields: Vec<(RoleSlot, TaintEffect, TaintEffect, Term)> = Vec::new();
                let mut field_is_prop: Vec<bool> = Vec::new();
                let mut rec_fields: Vec<RecFieldInfo> = Vec::new();
                let ret_term = loop {
                    let norm = whnf_with_ctx(self, &mut cctx, &ccur, budget)?;
                    match norm {
                        Term::Pi {
                            role,
                            dom_eff,
                            latent_eff,
                            dom,
                            cod,
                        } => {
                            let f_lvl = check_term_is_sort(self, &mut cctx, &dom, budget)?;
                            if !res_is_prop && !level_leq(&f_lvl, &res_level, budget)? {
                                return Err(KernelError::InvalidConstructorType);
                            }
                            let is_prop_field = level_is_always_zero(&f_lvl, budget)?;

                            // Normalized strict positivity check on `dom` (K-ATK-2).
                            let field_idx = fields.len() as u32;
                            if let Some(rec_info) = check_strict_positivity(
                                self,
                                &mut cctx,
                                &dom,
                                ind.id,
                                ind.num_params,
                                num_indices,
                                ind.level_params,
                                ind.eff_params,
                                field_idx,
                                budget,
                            )? {
                                rec_fields.push(rec_info);
                            }

                            fields.push((role, dom_eff.clone(), latent_eff.clone(), dom.clone_budgeted(budget)?));
                            field_is_prop.push(is_prop_field);
                            cctx.push(LocalEntry {
                                ty: *dom,
                                eff: dom_eff,
                                val: None,
                            });
                            ccur = *cod;
                        }
                        other => break other,
                    }
                };

                // 3. Verify constructor return type is `I params ret_indices` with uniform params & no `I` in indices.
                let ret_lvl = check_term_is_sort(self, &mut cctx, &ccur, budget)?;
                if !level_eq(&ret_lvl, &res_level, budget)? {
                    return Err(KernelError::InvalidConstructorType);
                }
                let ret_indices = check_inductive_app(
                    self,
                    &mut cctx,
                    &ret_term,
                    ind.id,
                    ind.num_params,
                    num_indices,
                    ind.level_params,
                    ind.eff_params,
                    fields.len() as u32,
                    budget,
                )?;

                let ctor_info = CtorInfo {
                    ind_id: ind.id,
                    ctor_idx: ctor_idx as u32,
                    num_params: ind.num_params,
                    num_fields: fields.len() as u32,
                    fields,
                    rec_fields,
                    ret_indices,
                };
                parsed_ctors.push((
                    ctor.id,
                    ctor.name.clone(),
                    ctor.ty.clone_budgeted(budget)?,
                    ctor_info,
                    field_is_prop,
                ));
            }
            Ok(parsed_ctors)
        })();
        let slot = self.decls.partition_point(|d| d.id < ind.id);
        let family_constraints = self.decls.remove(slot).level_constraints;
        let parsed_ctors = checked?;

        // 4. Lean 4 `inductive.cpp:440-495` subsingleton elimination check (K-ATK-3).
        let allows_large_elim = if !res_can_be_prop {
            true
        } else if parsed_ctors.is_empty() {
            true
        } else if parsed_ctors.len() > 1 {
            false
        } else {
            let (_, _, _, ref cinfo, ref f_is_prop) = parsed_ctors[0];
            let nf = cinfo.num_fields;
            let mut ok = true;
            for r in 0..nf {
                if f_is_prop[r as usize] {
                    continue;
                }
                // Non-Prop field must appear directly as a bare whole index variable `Var(nf - 1 - r)`.
                let expected_var = nf - 1 - r;
                let direct_index = cinfo
                    .ret_indices
                    .iter()
                    .any(|idx| matches!(idx, Term::Var(v) if *v == expected_var));
                if !direct_index {
                    ok = false;
                    break;
                }
            }
            ok
        };

        // 5. Synthesize `I.rec` type and register atomically.
        let rec_level_params = if allows_large_elim {
            if ind.level_params == MAX_ARITY { return Err(KernelError::LimitMemoryBudget); }
            ind.level_params + 1
        } else {
            ind.level_params
        };
        let motive_level = if allows_large_elim {
            Level::Param(ind.level_params)
        } else {
            Level::Zero
        };
        let rec_ty = synthesize_recursor_type(
            &ind,
            &param_binders,
            &index_binders,
            &parsed_ctors,
            motive_level,
            budget,
        )?;

        let ind_info = InductiveInfo {
            num_params: ind.num_params,
            num_indices,
            result_level: res_level,
            allows_large_elim,
            ctor_ids: parsed_ctors.iter().map(|(cid, _, _, _, _)| *cid).collect(),
            rec_id: ind.rec_id,
        };
        let rec_info = RecInfo {
            ind_id: ind.id,
            num_params: ind.num_params,
            num_indices,
            num_minors: parsed_ctors.len() as u32,
            allows_large_elim,
            major_arg_pos: (ind.num_params as usize)
                + 1
                + parsed_ctors.len()
                + (num_indices as usize),
            ctor_ids: parsed_ctors.iter().map(|(cid, _, _, _, _)| *cid).collect(),
        };

        // Commit all declarations atomically to `self`.
        self.insert(
            Decl {
                id: ind.id,
                name: ind.name,
                level_params: ind.level_params,
                eff_params: ind.eff_params,
                declared_eff: ind.declared_eff.clone(),
                ty: ind.ty,
                level_constraints: family_constraints,
                kind: DeclKind::Inductive(ind_info),
            },
        );
        self.order.push(ind.id);

        for (cid, cname, cty, cinfo, _) in parsed_ctors {
            self.insert(
                Decl {
                    id: cid,
                    name: cname,
                    level_params: ind.level_params,
                    eff_params: ind.eff_params,
                    declared_eff: ind.declared_eff.clone(),
                    ty: cty,
                    level_constraints: ind.level_constraints.clone(),
                    kind: DeclKind::Ctor(cinfo),
                },
            );
            self.order.push(cid);
        }

        self.insert(
            Decl {
                id: ind.rec_id,
                name: ind.rec_name,
                level_params: rec_level_params,
                eff_params: ind.eff_params,
                declared_eff: ind.declared_eff,
                ty: rec_ty,
                level_constraints: ind.level_constraints,
                kind: DeclKind::Recursor(rec_info),
            },
        );
        self.order.push(ind.rec_id);

        Ok(())
    }
}

/// Normalize every sub-binder via WHNF and verify strict positivity of `ind_id` in `field_ty`.
/// Rejects negative occurrences (even hidden behind transparent aliases) and nested inductives.
#[allow(clippy::too_many_arguments)]
fn check_strict_positivity(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    field_ty: &Term,
    ind_id: ConstId,
    num_params: u32,
    num_indices: u32,
    level_params: u32,
    eff_params: u32,
    field_idx: u32,
    budget: &mut KernelBudget,
) -> Result<Option<RecFieldInfo>, KernelError> {
    // Fully WHNF-normalize `field_ty` before inspecting occurrences so transparent aliases
    // like `def Neg (X : Type) := X -> Prop` cannot hide negative occurrences!
    let mut cur = whnf_with_ctx(env, ctx, field_ty, budget)?;
    let mut binders: Vec<(RoleSlot, TaintEffect, TaintEffect, Term)> = Vec::new();
    let saved_ctx_len = ctx.len();

    let head_term = loop {
        match cur {
            Term::Pi {
                role,
                dom_eff,
                latent_eff,
                dom,
                cod,
            } => {
                // Check `ind_id` does NOT occur anywhere in `dom` (after deep WHNF / alias unfolding)!
                if mentions_const_normalized(env, ctx, &dom, ind_id, budget)? {
                    ctx.truncate(saved_ctx_len);
                    return Err(KernelError::NonStrictlyPositive);
                }
                binders.push((role, dom_eff.clone(), latent_eff.clone(), dom.clone_budgeted(budget)?));
                ctx.push(LocalEntry {
                    ty: *dom,
                    eff: dom_eff,
                    val: None,
                });
                cur = whnf_with_ctx(env, ctx, &cod, budget)?;
            }
            other => break other,
        }
    };

    // Inspect head of `head_term`.
    let (head, args) = head_term.unfold_apps(budget)?;
    let res = match head {
        Term::Const(cid, _, _) if *cid == ind_id => {
            // Recursive occurrence: verify uniform params & no `ind_id` in index args.
            let extra_depth = field_idx + (binders.len() as u32);
            let target_indices = check_inductive_app(
                env,
                ctx,
                &head_term,
                ind_id,
                num_params,
                num_indices,
                level_params,
                eff_params,
                extra_depth,
                budget,
            )?;
            Ok(Some(RecFieldInfo {
                field_idx,
                binder_count: binders.len() as u32,
                binders,
                target_indices,
            }))
        }
        Term::Const(other_id, _, _) => {
            // Check if `ind_id` occurs inside any argument of `other_id` -> nested inductive or negative!
            let mut mentions_in_args = false;
            for a in &args {
                if mentions_const_normalized(env, ctx, a, ind_id, budget)? {
                    mentions_in_args = true;
                    break;
                }
            }
            if mentions_in_args {
                if let Some(d) = env.get(*other_id) {
                    if matches!(d.kind, DeclKind::Inductive(_)) {
                        Err(KernelError::UnsupportedMutualOrNested)
                    } else {
                        Err(KernelError::NonStrictlyPositive)
                    }
                } else {
                    Err(KernelError::NonStrictlyPositive)
                }
            } else {
                Ok(None)
            }
        }
        _ => {
            if mentions_const_normalized(env, ctx, &head_term, ind_id, budget)? {
                Err(KernelError::NonStrictlyPositive)
            } else {
                Ok(None)
            }
        }
    };

    ctx.truncate(saved_ctx_len);
    res
}

/// Checks whether `target` occurs anywhere inside `term` AFTER unfolding transparent aliases.
fn mentions_const_normalized(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    term: &Term,
    target: ConstId,
    budget: &mut KernelBudget,
) -> Result<bool, KernelError> {
    enum Frame {
        Visit(Term, u32),
        PushCtx(LocalEntry),
        PopCtx,
    }

    let saved_ctx_len = ctx.len();
    let result = (|| {
        let mut stack = vec![Frame::Visit(term.clone_budgeted(budget)?, 0)];
        while let Some(frame) = stack.pop() {
            let (node, depth) = match frame {
                Frame::PushCtx(entry) => {
                    ctx.push(entry);
                    continue;
                }
                Frame::PopCtx => {
                    ctx.pop();
                    continue;
                }
                Frame::Visit(node, depth) => (node, depth),
            };
            budget.check_depth(depth)?;
            budget.charge_traversal()?;
            let norm = whnf_with_ctx(env, ctx, &node, budget)?;
            match norm {
                Term::Sort(_) | Term::Var(_) => {}
                Term::Const(cid, _, _) => {
                    if cid == target {
                        return Ok(true);
                    }
                }
                Term::Pi { dom_eff, dom, cod, .. }
                | Term::Lam {
                    dom_eff, dom, body: cod, ..
                } => {
                    // The domain is outside the new binder; its body is inside.
                    // Keep the exact local telescope when WHNF resolves de Bruijn indices.
                    let entry = LocalEntry {
                        ty: dom.clone_budgeted(budget)?,
                        eff: dom_eff,
                        val: None,
                    };
                    stack.push(Frame::PopCtx);
                    stack.push(Frame::Visit(*cod, depth + 1));
                    stack.push(Frame::PushCtx(entry));
                    stack.push(Frame::Visit(*dom, depth + 1));
                }
                Term::App(f, a) => {
                    stack.push(Frame::Visit(*a, depth + 1));
                    stack.push(Frame::Visit(*f, depth + 1));
                }
                Term::Let { dom, val, body } => {
                    let value = val.clone_budgeted(budget)?;
                    let entry = LocalEntry {
                        ty: dom.clone_budgeted(budget)?,
                        eff: TaintEffect::clean_s1(),
                        val: Some(*val),
                    };
                    stack.push(Frame::PopCtx);
                    stack.push(Frame::Visit(*body, depth + 1));
                    stack.push(Frame::PushCtx(entry));
                    stack.push(Frame::Visit(value, depth + 1));
                    stack.push(Frame::Visit(*dom, depth + 1));
                }
            }
        }
        Ok(false)
    })();
    // Early matches and all budget/normalization errors must restore the caller's context.
    ctx.truncate(saved_ctx_len);
    result
}

/// Verify `term` is `Const(ind_id, [Param(0)..], [eff_var(0)..])` applied to `num_params`
/// exact uniform parameter variables plus `num_indices` index terms (none mentioning `ind_id`).
#[allow(clippy::too_many_arguments)]
fn check_inductive_app(
    env: &Env,
    ctx: &mut Vec<LocalEntry>,
    term: &Term,
    ind_id: ConstId,
    num_params: u32,
    num_indices: u32,
    level_params: u32,
    eff_params: u32,
    binders_above_params: u32,
    budget: &mut KernelBudget,
) -> Result<Vec<Term>, KernelError> {
    let (head, args) = term.unfold_apps(budget)?;
    let Term::Const(cid, lvls, effs) = head else {
        return Err(KernelError::InvalidInductiveHead);
    };
    if *cid != ind_id {
        return Err(KernelError::InvalidInductiveHead);
    }
    if lvls.len() != level_params as usize || effs.len() != eff_params as usize {
        return Err(KernelError::InvalidInductiveHead);
    }
    for i in 0..level_params {
        if lvls[i as usize] != Level::Param(i) {
            return Err(KernelError::InvalidInductiveHead);
        }
    }
    for i in 0..eff_params {
        if effs[i as usize] != TaintEffect::eff_var(crate::taint::Stratum::S1, i) {
            return Err(KernelError::InvalidInductiveHead);
        }
    }
    if args.len() != (num_params + num_indices) as usize {
        return Err(KernelError::InvalidInductiveHead);
    }
    // Check uniform parameters: parameter `p` (0-based from left) is at de Bruijn index
    // `binders_above_params + (num_params - 1 - p)`.
    for p in 0..num_params {
        let expected_idx = binders_above_params + (num_params - 1 - p);
        let norm_arg = whnf_with_ctx(env, ctx, args[p as usize], budget)?;
        if norm_arg != Term::Var(expected_idx) {
            return Err(KernelError::InvalidUniformParam);
        }
    }
    let mut indices = Vec::with_capacity(num_indices as usize);
    for a in &args[(num_params as usize)..] {
        if mentions_const_normalized(env, ctx, a, ind_id, budget)? {
            return Err(KernelError::NonStrictlyPositive);
        }
        indices.push(whnf_with_ctx(env, ctx, a, budget)?);
    }
    Ok(indices)
}

/// Build the full dependent recursor type `I.rec` for a verified inductive type.
fn synthesize_recursor_type(
    ind: &InductiveInput,
    param_binders: &[(RoleSlot, TaintEffect, TaintEffect, Term)],
    index_binders: &[(RoleSlot, TaintEffect, TaintEffect, Term)],
    parsed_ctors: &[(ConstId, String, Term, CtorInfo, Vec<bool>)],
    motive_level: Level,
    budget: &mut KernelBudget,
) -> Result<Term, KernelError> {
    let p_count = param_binders.len() as u32;
    let i_count = index_binders.len() as u32;
    let m_count = parsed_ctors.len() as u32;
    let id_levels: Vec<Level> = (0..ind.level_params).map(Level::Param).collect();
    let id_effs: Vec<TaintEffect> = (0..ind.eff_params)
        .map(|e| TaintEffect::eff_var(crate::taint::Stratum::S1, e))
        .collect();

    // Every recursor/constructor occurrence carries these effects at instantiation.
    let mut family_eff = ind.declared_eff.clone();
    for eff in &id_effs { family_eff = family_eff.join(eff)?; }
    let generated_pi = |role, dom, cod| Term::Pi {
        role, dom_eff: family_eff.clone(), latent_eff: family_eff.clone(),
        dom: Box::new(dom), cod: Box::new(cod),
    };

    // Helper: build `I params[depth_above_params] indices`
    let mk_ind_app = |depth_above_params: u32,
                      idx_args: Vec<Term>,
                      budget: &mut KernelBudget|
     -> Result<Term, KernelError> {
        let mut args = Vec::with_capacity((p_count as usize) + idx_args.len());
        for p in 0..p_count {
            args.push(Term::Var(depth_above_params + (p_count - 1 - p)));
        }
        args.extend(idx_args);
        Term::mk_apps(
            Term::const_with(ind.id, id_levels.clone(), id_effs.clone()),
            args,
            budget,
        )
    };

    // 1. Motive type (in context `[params]`):
    // `Pi (i_0 : A_0) ... (i_{n-1} : A_{n-1}) (major : I params i_0 ... i_{n-1}), Sort motive_level`
    let mut motive_idx_vars = Vec::with_capacity(i_count as usize);
    for j in 0..i_count {
        motive_idx_vars.push(Term::Var(i_count - 1 - j));
    }
    let major_dom_in_motive = mk_ind_app(i_count, motive_idx_vars, budget)?;
    let mut motive_ty = generated_pi(RoleSlot::Elim, major_dom_in_motive, Term::Sort(motive_level));
    for (role, dom_eff, latent_eff, dom) in index_binders.iter().rev() {
        motive_ty = Term::Pi {
            role: *role,
            dom_eff: dom_eff.clone(),
            latent_eff: latent_eff.clone(),
            dom: Box::new(dom.clone_budgeted(budget)?),
            cod: Box::new(motive_ty),
        };
    }

    // 2. Final conclusion (in context `[params, motive, minors[0..m], indices[0..i], major]`):
    // `motive i_0 ... i_{n-1} major`
    // Depth of `motive` here is `m_count + i_count + 1`!
    let motive_var_at_end = Term::Var(m_count + i_count + 1);
    let mut end_args = Vec::with_capacity((i_count as usize) + 1);
    for j in 0..i_count {
        end_args.push(Term::Var(i_count - j));
    }
    end_args.push(Term::Var(0)); // major
    let mut body = Term::mk_apps(motive_var_at_end, end_args, budget)?;

    // Wrap `(major : I params i_0 ... i_{n-1})` (context `[params, motive, minors, indices]`)
    let mut tail_idx_vars = Vec::with_capacity(i_count as usize);
    for j in 0..i_count {
        tail_idx_vars.push(Term::Var(i_count - 1 - j));
    }
    let major_dom = mk_ind_app(1 + m_count + i_count, tail_idx_vars, budget)?;
    body = generated_pi(RoleSlot::Elim, major_dom, body);

    // Wrap `indices` (each `index_binders[j].dom` was written in context `[params, idx_0..idx_{j-1}]`;
    // here context is `[params, motive, minors, idx_0..idx_{j-1}]`, so shift vars `>= j` by `1 + m_count`!)
    for (j, (role, dom_eff, latent_eff, dom)) in index_binders.iter().enumerate().rev() {
        let shifted_dom = dom.shift(1 + m_count, j as u32, budget)?;
        body = Term::Pi {
            role: *role,
            dom_eff: dom_eff.clone(),
            latent_eff: latent_eff.clone(),
            dom: Box::new(shifted_dom),
            cod: Box::new(body),
        };
    }

    // 3. Wrap `minors[0..m]` from right to left.
    // At minor `k`, context is `[params, motive, minor_0 .. minor_{k-1}]`, so `motive` is at `Var(k)`.
    for (k, (cid, _, _, cinfo, _)) in parsed_ctors.iter().enumerate().rev() {
        let k_u32 = k as u32;
        let nf = cinfo.num_fields;
        let nrec = cinfo.rec_fields.len() as u32;
        let shift_above_params = 1 + k_u32; // motive + preceding minors

        // Return term of minor_k in context `[params, motive, minor_0..k-1, fields[0..nf], ih[0..nrec]]`:
        // `motive ret_indices (C_k params fields[0..nf])`
        let motive_var = Term::Var(k_u32 + nf + nrec);
        let mut ret_args = Vec::with_capacity(cinfo.ret_indices.len() + 1);
        for ridx in &cinfo.ret_indices {
            // `ridx` was in `[params, fields]`; insert `shift_above_params` above `nf`, and shift by `nrec` for ihs!
            let s1 = ridx.shift(shift_above_params, nf, budget)?;
            let s2 = s1.shift(nrec, 0, budget)?;
            ret_args.push(s2);
        }
        // Build `C_k params fields`
        let mut ctor_args = Vec::with_capacity((p_count + nf) as usize);
        for p in 0..p_count {
            ctor_args.push(Term::Var(nrec + nf + shift_above_params + (p_count - 1 - p)));
        }
        for f in 0..nf {
            ctor_args.push(Term::Var(nrec + (nf - 1 - f)));
        }
        let ctor_app = Term::mk_apps(
            Term::const_with(*cid, id_levels.clone(), id_effs.clone()),
            ctor_args,
            budget,
        )?;
        ret_args.push(ctor_app);
        let mut minor_ty = Term::mk_apps(motive_var, ret_args, budget)?;

        // Wrap inductive hypotheses `ih_0 .. ih_{nrec-1}` in reverse.
        for (ih_pos, rf) in cinfo.rec_fields.iter().enumerate().rev() {
            let ih_pos_u32 = ih_pos as u32;
            let bc = rf.binder_count;
            // Inside `ih_pos`, context is `[params, motive, minors[0..k], fields[0..nf], ih[0..ih_pos], inner_binders[0..bc]]`.
            let ih_motive_var = Term::Var(k_u32 + nf + ih_pos_u32 + bc);
            let mut ih_ret_args = Vec::with_capacity(rf.target_indices.len() + 1);
            // `rf.target_indices` were in `[params, fields[0..rf.field_idx], inner_binders[0..bc]]`.
            // Wait: we need to shift:
            // - vars `< bc` (inner_binders): unchanged
            // - vars `>= bc` and `< bc + rf.field_idx` (earlier fields): shift by `(nf - rf.field_idx) + ih_pos`
            // - vars `>= bc + rf.field_idx` (params): shift by `(nf - rf.field_idx) + ih_pos + shift_above_params`
            let fields_after = nf - rf.field_idx;
            for tidx in &rf.target_indices {
                let s1 = tidx.shift(shift_above_params, bc + rf.field_idx, budget)?;
                let s2 = s1.shift(fields_after + ih_pos_u32, bc, budget)?;
                ih_ret_args.push(s2);
            }
            // Apply `f_{rf.field_idx}` to `inner_binders[0..bc]`:
            let f_var = Term::Var(bc + ih_pos_u32 + (nf - 1 - rf.field_idx));
            let mut f_args = Vec::with_capacity(bc as usize);
            for b in 0..bc {
                f_args.push(Term::Var(bc - 1 - b));
            }
            let f_app = Term::mk_apps(f_var, f_args, budget)?;
            ih_ret_args.push(f_app);
            let mut ih_ty = Term::mk_apps(ih_motive_var, ih_ret_args, budget)?;

            // Wrap `rf.binders` in reverse.
            let mut capture = family_eff.clone();
            for (b_idx, (b_role, b_deff, b_leff, b_dom)) in rf.binders.iter().enumerate().rev() {
                let b_u32 = b_idx as u32;
                let s1 = b_dom.shift(shift_above_params, b_u32 + rf.field_idx, budget)?;
                let s2 = s1.shift(fields_after + ih_pos_u32, b_u32, budget)?;
                capture = capture.join(b_deff)?.join(b_leff)?;
                ih_ty = Term::Pi {
                    role: *b_role,
                    dom_eff: b_deff.clone(),
                    latent_eff: capture.clone(),
                    dom: Box::new(s2),
                    cod: Box::new(ih_ty),
                };
            }

            minor_ty = Term::Pi {
                role: RoleSlot::Premise, dom_eff: capture.clone(), latent_eff: capture,
                dom: Box::new(ih_ty), cod: Box::new(minor_ty),
            };
        }

        // Wrap constructor fields `0..nf` in reverse.
        for (f_idx, (f_role, f_deff, f_leff, f_dom)) in cinfo.fields.iter().enumerate().rev() {
            let shifted_f_dom = f_dom.shift(shift_above_params, f_idx as u32, budget)?;
            minor_ty = Term::Pi {
                role: *f_role,
                dom_eff: f_deff.clone(),
                latent_eff: f_leff.join(&family_eff)?,
                dom: Box::new(shifted_f_dom),
                cod: Box::new(minor_ty),
            };
        }

        body = generated_pi(RoleSlot::Premise, minor_ty, body);
    }

    // 4. Wrap `motive`
    body = generated_pi(RoleSlot::Motive, motive_ty, body);

    // 5. Wrap `params`
    for (role, dom_eff, latent_eff, dom) in param_binders.iter().rev() {
        body = Term::Pi {
            role: *role,
            dom_eff: dom_eff.clone(),
            latent_eff: latent_eff.clone(),
            dom: Box::new(dom.clone_budgeted(budget)?),
            cod: Box::new(body),
        };
    }

    Ok(body)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Directly mutation-tests `mentions_const_normalized`'s binder `PushCtx`/`PopCtx` discipline:
    /// - Under an outer local `let` bound to `target` (`ctx[0].val = Some(Const(target))`):
    ///   - `Pi(_, Var(0))` shadows `Var(0)` with a binder (`val: None`), so it MUST return `false`
    ///     (without `PushCtx`, `Var(0)` mistakenly unfolds outer `ctx[0]` and returns `true`).
    ///   - `Pi(_, Var(1))` references outer `ctx[0]` across the binder, so it MUST return `true`
    ///     (without `PushCtx`, `Var(1)` is out-of-range in `ctx` and returns `false`).
    #[test]
    fn test_a1_mentions_const_normalized_push_pop_ctx_mutation_sensitive() {
        let env = Env::new();
        let target: ConstId = 20;
        let mut ctx = vec![LocalEntry {
            ty: Term::type0(),
            eff: TaintEffect::clean_s1(),
            val: Some(Term::const_simple(target)),
        }];
        let mut budget = KernelBudget::default();

        let shadowed = Term::pi_clean(RoleSlot::Value, Term::type0(), Term::var(0));
        assert!(
            !mentions_const_normalized(&env, &mut ctx, &shadowed, target, &mut budget).unwrap(),
            "inner binder Var(0) must shadow outer let-bound target"
        );
        assert_eq!(ctx.len(), 1);

        let outer_ref = Term::pi_clean(RoleSlot::Value, Term::type0(), Term::var(1));
        assert!(
            mentions_const_normalized(&env, &mut ctx, &outer_ref, target, &mut budget).unwrap(),
            "Var(1) under one binder must unfold outer let-bound target"
        );
        assert_eq!(ctx.len(), 1);
    }
}
