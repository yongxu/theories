use alloc::collections::{BTreeMap, VecDeque};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{
    export_env_to_lean4, verify_dcert_against_goal_bundle, CtorInput,
    DeclInput, InductiveInput, KernelBudget, Level, RoleSlot as KRole, Sha256, Term,
};

use crate::ir::{Diagnostic, Stratum};
use crate::json::Value;
use crate::lower_ucic::{
    CONST_CLOSED, CONST_EQ, CONST_EQ_REC, CONST_EQ_REFL,
};

use super::*;

// ---------------------------------------------------------------------------
// Theorem 1: `thm_unfolding_step`
// Proves the `preCheck` gate (`PreHold` & `StepWitness` transport), AND when
// `support_flows` is non-empty, proves genuine `UNat` support-flow arithmetic
// `∀ f : FlowIdx, UNatLe (drawFlow f + floorFlow f) (reserveFlow f + supplyFlow f)`
// (or constructively refutes `FlowBudgetHolds -> Empty` when depleted).
// ---------------------------------------------------------------------------

pub(super) enum StepOutcome {
    Verified(VerifiedTheorem),
    RejectedPrecondition(VerifiedTheorem),
    RejectedSupportFlow(VerifiedTheorem),
}

pub(super) fn build_unfolding_step_cert(bundle: &ParsedBundle) -> Result<(&'static str, Vec<u8>), Diagnostic> {
    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();
    let loci_ids: Vec<String> = bundle.loci.iter().map(|l| l.id.clone()).collect();
    let depleted_idx = bundle.support_flows.first_depleted_index();
    let all_flows_ok = depleted_idx.is_none();

    let v = add_step_shared_vocab(
        &mut kb,
        &h,
        &loci_ids,
        bundle.step.preconditions_hold,
        &bundle.support_flows,
    )?;
    let thm_ty = step_theorem_ty(&h, &v, bundle.step.preconditions_hold, all_flows_ok);

    let build_transport_proof = || -> Term {
        let transport_motive = lam(
            KRole::Value,
            c(h.ubool_id),
            lam(
                KRole::Proof,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.btrue_id), Term::Var(0)],
                ),
                apps(c(v.step_witness_id), &[Term::Var(1), c(v.s_pre), c(v.s_post)]),
            ),
        );
        lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.btrue_id), Term::Var(0)],
                ),
                apps(
                    c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                    &[
                        c(h.ubool_id),
                        c(h.btrue_id),
                        transport_motive,
                        c(v.step_witness_mk_id),
                        Term::Var(1),
                        Term::Var(0),
                    ],
                ),
            ),
        )
    };

    let build_precondition_refute = || -> Term {
        let refute_motive = lam(
            KRole::Value,
            c(h.ubool_id),
            lam(
                KRole::Proof,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.btrue_id), Term::Var(0)],
                ),
                app(c(v.step_guard_id), Term::Var(1)),
            ),
        );
        lam(
            KRole::Premise,
            c(v.pre_hold_id),
            apps(
                c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                &[
                    c(h.ubool_id),
                    c(h.btrue_id),
                    refute_motive,
                    c(h.unit_prop_intro_id),
                    c(v.pre_check_id),
                    Term::Var(0),
                ],
            ),
        )
    };

    if let Some(fv) = &v.flows {
        if let Some(bad_idx) = depleted_idx {
            // Proof-only helpers (placed AFTER shared goal vocabulary).
            let (drop_id, is_nonzero_id) = kb.add_unat_refutation_helpers(&h, &fv.unat);
            let bad_flow = &bundle.support_flows.flows[bad_idx];
            let r_sum = bad_flow.reserve_before + bad_flow.supply;
            let r_lit = fv.unat.lit(r_sum);
            let f_bad = c(fv.flow_ctors[bad_idx]);

            let lhs_bad = apps(
                c(fv.unat.add_id),
                &[
                    app(c(fv.draw_flow_id), f_bad.clone()),
                    app(c(fv.floor_flow_id), f_bad.clone()),
                ],
            );
            let rhs_bad = apps(
                c(fv.unat.add_id),
                &[
                    app(c(fv.reserve_flow_id), f_bad.clone()),
                    app(c(fv.supply_flow_id), f_bad.clone()),
                ],
            );
            let pred_bad = lam(
                KRole::Domain,
                c(fv.unat.unat_id),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(fv.unat.unat_id),
                        apps(c(fv.unat.add_id), &[lhs_bad.clone(), Term::Var(0)]),
                        rhs_bad.clone(),
                    ],
                ),
            );
            let ex_ty = apps(c(h.exists_id), &[c(fv.unat.unat_id), pred_bad.clone()]);
            let eq_motive = lam(
                KRole::Value,
                c(fv.unat.unat_id),
                lam(
                    KRole::Proof,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(fv.unat.unat_id),
                            apps(c(fv.unat.add_id), &[lhs_bad.clone(), Term::Var(2)]),
                            Term::Var(0),
                        ],
                    ),
                    app(c(is_nonzero_id), apps(c(drop_id), &[r_lit, Term::Var(1)])),
                ),
            );
            let minor = lam(
                KRole::Domain,
                c(fv.unat.unat_id),
                lam(
                    KRole::Premise,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(fv.unat.unat_id),
                            apps(c(fv.unat.add_id), &[lhs_bad.clone(), Term::Var(0)]),
                            rhs_bad.clone(),
                        ],
                    ),
                    apps(
                        c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                        &[
                            c(fv.unat.unat_id),
                            apps(c(fv.unat.add_id), &[lhs_bad, Term::Var(1)]),
                            eq_motive,
                            c(h.unit_prop_intro_id),
                            rhs_bad,
                            Term::Var(0),
                        ],
                    ),
                ),
            );
            let thm_proof = lam(
                KRole::Premise,
                c(fv.flow_budget_holds_id),
                apps(
                    c(h.exists_rec_id),
                    &[
                        c(fv.unat.unat_id),
                        pred_bad,
                        lam(KRole::Domain, ex_ty, c(h.empty_id)),
                        minor,
                        app(Term::Var(0), f_bad),
                    ],
                ),
            );
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_unfolding_step",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            return Ok(("support_flow_depleted", cert_bytes));
        } else if bundle.step.preconditions_hold {
            let flow_motive = lam(
                KRole::Domain,
                c(fv.flow_id),
                apps(
                    c(fv.unat.le_id),
                    &[
                        apps(
                            c(fv.unat.add_id),
                            &[
                                app(c(fv.draw_flow_id), Term::Var(0)),
                                app(c(fv.floor_flow_id), Term::Var(0)),
                            ],
                        ),
                        apps(
                            c(fv.unat.add_id),
                            &[
                                app(c(fv.reserve_flow_id), Term::Var(0)),
                                app(c(fv.supply_flow_id), Term::Var(0)),
                            ],
                        ),
                    ],
                ),
            );
            let mut rec_args = Vec::with_capacity(bundle.support_flows.flows.len() + 2);
            rec_args.push(flow_motive);
            for (i, f) in bundle.support_flows.flows.iter().enumerate() {
                let fi = c(fv.flow_ctors[i]);
                let lhs_i = apps(
                    c(fv.unat.add_id),
                    &[
                        app(c(fv.draw_flow_id), fi.clone()),
                        app(c(fv.floor_flow_id), fi.clone()),
                    ],
                );
                let rhs_i = apps(
                    c(fv.unat.add_id),
                    &[
                        app(c(fv.reserve_flow_id), fi.clone()),
                        app(c(fv.supply_flow_id), fi),
                    ],
                );
                let pred_i = lam(
                    KRole::Domain,
                    c(fv.unat.unat_id),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(fv.unat.unat_id),
                            apps(c(fv.unat.add_id), &[lhs_i, Term::Var(0)]),
                            rhs_i,
                        ],
                    ),
                );
                let avail = f.reserve_before + f.supply;
                let need = f.draw + f.floor;
                let slack = avail - need;
                let witness = apps(
                    c(h.exists_intro_id),
                    &[
                        c(fv.unat.unat_id),
                        pred_i,
                        fv.unat.lit(slack),
                        apps(
                            c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                            &[c(fv.unat.unat_id), fv.unat.lit(avail)],
                        ),
                    ],
                );
                rec_args.push(witness);
            }
            rec_args.push(Term::Var(0));
            let flow_proof = lam(
                KRole::Domain,
                c(fv.flow_id),
                apps(c_lvls(fv.flow_rec_id, vec![Level::Zero]), &rec_args),
            );

            let transport_ty = step_transport_ty(&h, &v);
            let transport_proof = build_transport_proof();
            let rhs_ty = apps(
                c(h.and_id),
                &[c(fv.flow_budget_holds_id), transport_ty.clone()],
            );
            let rhs_proof = apps(
                c(h.and_intro_id),
                &[
                    c(fv.flow_budget_holds_id),
                    transport_ty,
                    flow_proof,
                    transport_proof,
                ],
            );
            let thm_proof = apps(
                c(h.and_intro_id),
                &[
                    c(v.pre_hold_id),
                    rhs_ty,
                    apps(
                        c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                        &[c(h.ubool_id), c(h.btrue_id)],
                    ),
                    rhs_proof,
                ],
            );
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_unfolding_step",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            return Ok(("admissible", cert_bytes));
        } else {
            let thm_proof = build_precondition_refute();
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_unfolding_step",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            return Ok(("precondition_blocked", cert_bytes));
        }
    }

    if bundle.step.preconditions_hold {
        let rhs_ty = step_transport_ty(&h, &v);
        let rhs_proof = build_transport_proof();
        let thm_proof = apps(
            c(h.and_intro_id),
            &[
                c(v.pre_hold_id),
                rhs_ty,
                apps(
                    c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.btrue_id)],
                ),
                rhs_proof,
            ],
        );
        let (_, cert_bytes) =
            kb.encode_proof_cert("thm_unfolding_step", bundle.stratum, thm_ty, thm_proof)?;
        Ok(("admissible", cert_bytes))
    } else {
        let thm_proof = build_precondition_refute();
        let (_, cert_bytes) =
            kb.encode_proof_cert("thm_unfolding_step", bundle.stratum, thm_ty, thm_proof)?;
        Ok(("precondition_blocked", cert_bytes))
    }
}

pub(super) fn prove_unfolding_step(bundle: &ParsedBundle, raw_val: &Value) -> Result<StepOutcome, VerifyErr> {
    let (branch, cert_bytes) = build_unfolding_step_cert(bundle)?;
    let goal_plan = resolve_goal_bytes(bundle, raw_val, Op14TheoremKind::UnfoldingStep)?;
    let vt = verify_cert_against_goal_bytes(
        "thm_unfolding_step",
        branch,
        "Becoming.Kernel.Modal",
        bundle.stratum,
        cert_bytes,
        &goal_plan,
        bundle.emit_goal_dcert,
        bundle.export_lean,
    )?;
    if bundle.support_flows.first_depleted_index().is_some()
        && bundle.step.expected_step_admissible
    {
        Ok(StepOutcome::RejectedSupportFlow(vt))
    } else if !bundle.step.preconditions_hold && bundle.step.expected_step_admissible {
        Ok(StepOutcome::RejectedPrecondition(vt))
    } else {
        Ok(StepOutcome::Verified(vt))
    }
}

pub(super) fn verify_cert_against_goal_bytes(
    name: &str,
    branch: &str,
    becoming_anchor: &str,
    stratum: Stratum,
    cert_bytes: Vec<u8>,
    goal_plan: &GoalCheckPlan,
    emit_goal_dcert: bool,
    export_lean: bool,
) -> Result<VerifiedTheorem, VerifyErr> {
    // Always verify against the independently lowered goal (`GOAL_ROOT_ID = 10_000`)
    // so caller-supplied goals can never weaken vocabulary or statement checks.
    let mut indep_budget = KernelBudget::default();
    let (verified, env) = verify_dcert_against_goal_bundle(
        &cert_bytes,
        &goal_plan.independent_bytes,
        &mut indep_budget,
    )
    .map_err(|e| {
        VerifyErr::KernelRejected(Diagnostic::err(
            e.code(),
            format!("kernel verification failed for `{name}` (independent goal): {e:?}"),
        ))
    })?;

    let indep_sha256 = hex_bytes(&Sha256::digest(&goal_plan.independent_bytes));

    let mut caller_goal_sha256: Option<String> = None;
    let mut caller_goal_verified: Option<bool> = None;

    if let Some(ref caller_bytes) = goal_plan.caller_bytes {
        let mut caller_budget = KernelBudget::default();
        verify_dcert_against_goal_bundle(&cert_bytes, caller_bytes, &mut caller_budget).map_err(
            |e| {
                VerifyErr::KernelRejected(Diagnostic::err(
                    e.code(),
                    format!("kernel verification failed for `{name}` (caller goal): {e:?}"),
                ))
            },
        )?;
        caller_goal_sha256 = Some(hex_bytes(&Sha256::digest(caller_bytes)));
        caller_goal_verified = Some(true);
    }

    if let Some(ref expected_sha) = goal_plan.caller_sha256 {
        let matches_indep = expected_sha == &indep_sha256;
        let matches_caller = caller_goal_sha256
            .as_ref()
            .is_some_and(|csha| expected_sha == csha);
        if goal_plan.caller_bytes.is_none() {
            if !matches_indep {
                return Err(VerifyErr::KernelRejected(Diagnostic::err(
                    "E-CERT-ROOT-MISMATCH",
                    format!(
                        "caller goal_sha256 `{expected_sha}` mismatches independent goal `{indep_sha256}` for `{name}`"
                    ),
                )));
            }
            caller_goal_sha256 = Some(expected_sha.clone());
            caller_goal_verified = Some(true);
        } else if !matches_indep && !matches_caller {
            let csha = caller_goal_sha256.as_deref().unwrap_or("");
            return Err(VerifyErr::KernelRejected(Diagnostic::err(
                "E-CERT-ROOT-MISMATCH",
                format!(
                    "caller goal_sha256 `{expected_sha}` mismatches caller goal `{csha}` and independent goal `{indep_sha256}` for `{name}`"
                ),
            )));
        }
    }

    let effective_export = stratum == Stratum::S1 && export_lean;
    let lean4 = if effective_export {
        Some(export_env_to_lean4(&env, verified.root_id).map_err(|e| format!("{e:?}")))
    } else {
        None
    };
    let effective_anchor = if stratum == Stratum::S1 {
        Some(String::from(becoming_anchor))
    } else {
        None
    };

    Ok(VerifiedTheorem {
        name: String::from(name),
        branch: String::from(branch),
        kernel_stratum: Stratum::from_kernel(verified.root_eff.stratum).as_str(),
        root_id: verified.root_id,
        dcert_len: cert_bytes.len(),
        sha256: hex_bytes(&verified.sha256),
        independent_goal_sha256: indep_sha256.clone(),
        goal_sha256: indep_sha256,
        caller_goal_sha256,
        caller_goal_verified,
        goal_origin: goal_plan.goal_origin,
        goal_dcert: if emit_goal_dcert {
            Some(goal_plan.independent_bytes.clone())
        } else {
            None
        },
        steps_used: verified.steps_used,
        becoming_anchor: effective_anchor,
        lean4,
    })
}

// ---------------------------------------------------------------------------
// Theorem 2: `thm_uncoupled_invariance`
// ---------------------------------------------------------------------------

pub(super) fn build_locus_universe(bundle: &ParsedBundle) -> Result<(Vec<String>, BTreeMap<String, usize>), Diagnostic> {
    let mut names: Vec<String> = Vec::new();
    let mut index: BTreeMap<String, usize> = BTreeMap::new();
    let mut add = |name: &str| {
        if !name.is_empty() && !index.contains_key(name) {
            let idx = names.len();
            names.push(String::from(name));
            index.insert(String::from(name), idx);
        }
    };
    if bundle.steps.is_empty() {
        for l in &bundle.loci {
            add(&l.id);
        }
        for m in &bundle.step.mutated_loci {
            add(m);
        }
        add(&bundle.step.observed_locus);
        for c in &bundle.couplings {
            add(&c.observer);
            add(&c.observed);
        }
        for cl in &bundle.step.coupled_loci {
            add(cl);
        }
        for (u, v) in &bundle.step.causal_edges {
            add(u);
            add(v);
        }
    } else {
        for l in &bundle.loci {
            add(&l.id);
        }
        for c in &bundle.couplings {
            add(&c.observer);
            add(&c.observed);
        }
        for ps in &bundle.steps {
            for m in &ps.mutated_loci {
                add(m);
            }
            add(&ps.observed_locus);
            for c in &ps.couplings {
                add(&c.observer);
                add(&c.observed);
            }
            for cl in &ps.coupled_loci {
                add(cl);
            }
            for (u, v) in &ps.causal_edges {
                add(u);
                add(v);
            }
        }
    }
    drop(add);
    if names.is_empty() {
        names.push(String::from("_locus_0"));
        index.insert(String::from("_locus_0"), 0);
    }
    if names.len() > MAX_CGG_UNFOLDING_NODES {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("combined loci exceed {MAX_CGG_UNFOLDING_NODES}"),
        ));
    }
    Ok((names, index))
}

pub(super) enum InvarianceOutcome {
    Verified(VerifiedTheorem),
    RejectedCoupled(String),
}

pub(super) enum InvarianceBuild {
    Cert(Vec<u8>),
    RejectedCoupled(String),
}

pub(super) fn build_uncoupled_invariance_cert(bundle: &ParsedBundle) -> Result<InvarianceBuild, Diagnostic> {
    let (locus_names, locus_idx) = build_locus_universe(bundle)?;
    let n = locus_names.len();
    let obs_idx = locus_idx[&bundle.step.observed_locus];

    let mut mut_set = vec![false; n];
    for m in &bundle.step.mutated_loci {
        if let Some(&idx) = locus_idx.get(m) {
            mut_set[idx] = true;
        }
    }

    let mut direct_edges: Vec<(usize, usize)> = Vec::new();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, v) in &bundle.step.causal_edges {
        if let (Some(&ui), Some(&vi)) = (locus_idx.get(u), locus_idx.get(v)) {
            direct_edges.push((ui, vi));
            adj[ui].push(vi);
        }
    }
    for c in &bundle.couplings {
        if c.has_disturbance {
            if let (Some(&oi), Some(&di)) = (locus_idx.get(&c.observer), locus_idx.get(&c.observed)) {
                direct_edges.push((oi, di));
                direct_edges.push((di, oi));
                adj[oi].push(di);
                adj[di].push(oi);
            }
        }
    }
    let mut seed_indices = Vec::new();
    let mut coupled_set = vec![false; n];
    let mut queue = VecDeque::new();
    for cl in &bundle.step.coupled_loci {
        if let Some(&idx) = locus_idx.get(cl) {
            seed_indices.push(idx);
            coupled_set[idx] = true;
            queue.push_back(idx);
        }
    }
    for (i, &is_mut) in mut_set.iter().enumerate() {
        if is_mut {
            for &nxt in &adj[i] {
                if !coupled_set[nxt] {
                    coupled_set[nxt] = true;
                    queue.push_back(nxt);
                }
            }
        }
    }
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if !coupled_set[v] {
                coupled_set[v] = true;
                queue.push_back(v);
            }
        }
    }

    if mut_set[obs_idx] {
        return Ok(InvarianceBuild::RejectedCoupled(format!(
            "observed_locus `{}` is in mutated_loci; cannot certify uncoupled invariance",
            bundle.step.observed_locus
        )));
    }
    if coupled_set[obs_idx] {
        return Ok(InvarianceBuild::RejectedCoupled(format!(
            "observed_locus `{}` is causally coupled to mutated_loci; cannot certify uncoupled invariance",
            bundle.step.observed_locus
        )));
    }

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    let ctor_labels: Vec<String> = (0..n).map(|i| format!("L_{i}")).collect();
    let ctor_refs: Vec<&str> = ctor_labels.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, ulocus_rec_id) = kb.add_enum("ULocus", &ctor_refs);

    let (state_id, state_ctors, state_rec_id) = kb.add_enum("StateInd", &["s0", "s1"]);
    let s0_id = state_ctors[0];

    let (obs_val_id, obs_val_ctors, _) = kb.add_enum("ObsVal", &["val_pre", "val_mut"]);
    let val_pre = obs_val_ctors[0];
    let val_mut = obs_val_ctors[1];

    // Spec 1: `overlaps : ULocus -> UBool`
    let mut overlaps_args = vec![lam(KRole::Domain, c(ulocus_id), c(h.ubool_id))];
    for &is_mut in &mut_set {
        overlaps_args.push(c(if is_mut { h.btrue_id } else { h.bfalse_id }));
    }
    overlaps_args.push(Term::Var(0));
    let overlaps_id = kb.add_def(
        "overlaps",
        arrow(c(ulocus_id), c(h.ubool_id)),
        lam(
            KRole::Domain,
            c(ulocus_id),
            apps(c_lvls(ulocus_rec_id, vec![Level::one()]), &overlaps_args),
        ),
    );

    // Spec 2: `DirectCoupled`, `SeedCoupled`, `HasCausalPath`
    let direct_coupled_id = kb.alloc_id();
    let direct_coupled_rec_id = kb.alloc_id();
    let mut direct_ctors = Vec::with_capacity(direct_edges.len());
    for (k, &(u, v)) in direct_edges.iter().enumerate() {
        let cid = kb.alloc_id();
        direct_ctors.push(CtorInput {
            id: cid,
            name: format!("DirectCoupled.e_{k}"),
            ty: apps(c(direct_coupled_id), &[c(ulocus_ctors[u]), c(ulocus_ctors[v])]),
        });
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: direct_coupled_id,
        name: String::from("DirectCoupled"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(ulocus_id), arrow(c(ulocus_id), prop())),
        ctors: direct_ctors,
        rec_id: direct_coupled_rec_id,
        rec_name: String::from("DirectCoupled.rec"),
        level_constraints: Vec::new(),
    }));

    let seed_coupled_id = kb.alloc_id();
    let seed_coupled_rec_id = kb.alloc_id();
    let mut seed_ctors = Vec::with_capacity(seed_indices.len());
    for (k, &idx) in seed_indices.iter().enumerate() {
        let cid = kb.alloc_id();
        seed_ctors.push(CtorInput {
            id: cid,
            name: format!("SeedCoupled.s_{k}"),
            ty: app(c(seed_coupled_id), c(ulocus_ctors[idx])),
        });
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: seed_coupled_id,
        name: String::from("SeedCoupled"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(ulocus_id), prop()),
        ctors: seed_ctors,
        rec_id: seed_coupled_rec_id,
        rec_name: String::from("SeedCoupled.rec"),
        level_constraints: Vec::new(),
    }));

    let has_path_id = kb.alloc_id();
    let has_path_seed_id = kb.alloc_id();
    let has_path_mut_id = kb.alloc_id();
    let has_path_trans_id = kb.alloc_id();
    let has_path_rec_id = kb.alloc_id();
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: has_path_id,
        name: String::from("HasCausalPath"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(ulocus_id), prop()),
        ctors: vec![
            CtorInput {
                id: has_path_seed_id,
                name: String::from("HasCausalPath.seed"),
                ty: pi(
                    KRole::Domain,
                    c(ulocus_id),
                    pi(
                        KRole::Premise,
                        app(c(seed_coupled_id), Term::Var(0)),
                        app(c(has_path_id), Term::Var(1)),
                    ),
                ),
            },
            CtorInput {
                id: has_path_mut_id,
                name: String::from("HasCausalPath.stepMut"),
                ty: pi(
                    KRole::Domain,
                    c(ulocus_id),
                    pi(
                        KRole::Domain,
                        c(ulocus_id),
                        pi(
                            KRole::Premise,
                            apps(
                                c_lvls(CONST_EQ, vec![Level::one()]),
                                &[
                                    c(h.ubool_id),
                                    app(c(overlaps_id), Term::Var(1)),
                                    c(h.btrue_id),
                                ],
                            ),
                            pi(
                                KRole::Premise,
                                apps(c(direct_coupled_id), &[Term::Var(2), Term::Var(1)]),
                                app(c(has_path_id), Term::Var(2)),
                            ),
                        ),
                    ),
                ),
            },
            CtorInput {
                id: has_path_trans_id,
                name: String::from("HasCausalPath.stepTrans"),
                ty: pi(
                    KRole::Domain,
                    c(ulocus_id),
                    pi(
                        KRole::Domain,
                        c(ulocus_id),
                        pi(
                            KRole::Premise,
                            app(c(has_path_id), Term::Var(1)),
                            pi(
                                KRole::Premise,
                                apps(c(direct_coupled_id), &[Term::Var(2), Term::Var(1)]),
                                app(c(has_path_id), Term::Var(2)),
                            ),
                        ),
                    ),
                ),
            },
        ],
        rec_id: has_path_rec_id,
        rec_name: String::from("HasCausalPath.rec"),
        level_constraints: Vec::new(),
    }));

    // Spec 3: `applyByFlag`, `stateAt`, `projObserved`
    let apply_by_flag_id = kb.add_def(
        "applyByFlag",
        arrow(c(h.ubool_id), arrow(c(h.ubool_id), arrow(c(obs_val_id), c(obs_val_id)))),
        lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
                KRole::Domain,
                c(h.ubool_id),
                lam(
                    KRole::Domain,
                    c(obs_val_id),
                    apps(
                        c_lvls(h.ubool_rec_id, vec![Level::one()]),
                        &[
                            lam(KRole::Domain, c(h.ubool_id), c(obs_val_id)),
                            c(val_mut),
                            apps(
                                c_lvls(h.ubool_rec_id, vec![Level::one()]),
                                &[
                                    lam(KRole::Domain, c(h.ubool_id), c(obs_val_id)),
                                    c(val_mut),
                                    Term::Var(0),
                                    Term::Var(1),
                                ],
                            ),
                            Term::Var(2),
                        ],
                    ),
                ),
            ),
        ),
    );

    let locus_to_obs = arrow(c(ulocus_id), c(obs_val_id));
    let s0_fn = lam(KRole::Domain, c(ulocus_id), c(val_pre));
    let s1_fn = lam(
        KRole::Domain,
        c(ulocus_id),
        apps(
            c(apply_by_flag_id),
            &[app(c(overlaps_id), Term::Var(0)), c(h.bfalse_id), c(val_pre)],
        ),
    );
    let state_at_id = kb.add_def(
        "stateAt",
        arrow(c(state_id), locus_to_obs.clone()),
        lam(
            KRole::Domain,
            c(state_id),
            lam(
                KRole::Domain,
                c(ulocus_id),
                app(
                    apps(
                        c_lvls(state_rec_id, vec![Level::one()]),
                        &[
                            lam(KRole::Domain, c(state_id), locus_to_obs),
                            s0_fn,
                            s1_fn,
                            Term::Var(1),
                        ],
                    ),
                    Term::Var(0),
                ),
            ),
        ),
    );

    let obs_locus = c(ulocus_ctors[obs_idx]);
    let proj_observed_id = kb.add_def(
        "projObserved",
        arrow(c(state_id), c(obs_val_id)),
        lam(
            KRole::Domain,
            c(state_id),
            apps(c(state_at_id), &[Term::Var(0), obs_locus.clone()]),
        ),
    );

    // Proof-only helpers (outside goal vocabulary!)
    let mut in_coupled_args = vec![lam(KRole::Domain, c(ulocus_id), prop())];
    for &is_coupled in &coupled_set {
        in_coupled_args.push(c(if is_coupled { h.unit_prop_id } else { h.empty_id }));
    }
    in_coupled_args.push(Term::Var(0));
    let in_coupled_id = kb.add_def(
        "InCoupledSet",
        arrow(c(ulocus_id), prop()),
        lam(
            KRole::Domain,
            c(ulocus_id),
            apps(c_lvls(ulocus_rec_id, vec![Level::one()]), &in_coupled_args),
        ),
    );

    let seed_in_ty = pi(
        KRole::Domain,
        c(ulocus_id),
        arrow(
            app(c(seed_coupled_id), Term::Var(0)),
            app(c(in_coupled_id), Term::Var(1)),
        ),
    );
    let seed_motive = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Premise,
            app(c(seed_coupled_id), Term::Var(0)),
            app(c(in_coupled_id), Term::Var(1)),
        ),
    );
    let mut seed_rec_args = vec![seed_motive];
    for _ in &seed_indices {
        seed_rec_args.push(c(h.unit_prop_intro_id));
    }
    seed_rec_args.extend([Term::Var(1), Term::Var(0)]);
    let seed_in_id = kb.add_def(
        "seedInCoupled",
        seed_in_ty,
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                app(c(seed_coupled_id), Term::Var(0)),
                apps(
                    c_lvls(seed_coupled_rec_id, prop_rec_levels(seed_indices.len())),
                    &seed_rec_args,
                ),
            ),
        ),
    );

    let direct_pres_ty = pi(
        KRole::Domain,
        c(ulocus_id),
        pi(
            KRole::Domain,
            c(ulocus_id),
            arrow_shifted(
                apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                arrow_shifted(
                    app(c(in_coupled_id), Term::Var(1)),
                    app(c(in_coupled_id), Term::Var(0)),
                ),
            ),
        ),
    );
    let direct_motive = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                arrow_shifted(
                    app(c(in_coupled_id), Term::Var(2)),
                    app(c(in_coupled_id), Term::Var(1)),
                ),
            ),
        ),
    );
    let mut direct_rec_args = vec![direct_motive];
    for &(u, v) in &direct_edges {
        let dom_u = app(c(in_coupled_id), c(ulocus_ctors[u]));
        let minor = if coupled_set[u] {
            lam(KRole::Premise, dom_u, c(h.unit_prop_intro_id))
        } else {
            let empty_motive = lam(
                KRole::Domain,
                c(h.empty_id),
                app(c(in_coupled_id), c(ulocus_ctors[v])),
            );
            lam(
                KRole::Premise,
                dom_u,
                apps(
                    c_lvls(h.empty_rec_id, vec![Level::Zero]),
                    &[empty_motive, Term::Var(0)],
                ),
            )
        };
        direct_rec_args.push(minor);
    }
    direct_rec_args.extend([Term::Var(2), Term::Var(1), Term::Var(0)]);
    let direct_pres_id = kb.add_def(
        "directPreservesCoupled",
        direct_pres_ty,
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Domain,
                c(ulocus_id),
                lam(
                    KRole::Premise,
                    apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                    apps(
                        c_lvls(direct_coupled_rec_id, prop_rec_levels(direct_edges.len())),
                        &direct_rec_args,
                    ),
                ),
            ),
        ),
    );

    let mut_direct_ty = pi(
        KRole::Domain,
        c(ulocus_id),
        pi(
            KRole::Domain,
            c(ulocus_id),
            arrow_shifted(
                apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                arrow_shifted(
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(h.ubool_id),
                            app(c(overlaps_id), Term::Var(1)),
                            c(h.btrue_id),
                        ],
                    ),
                    app(c(in_coupled_id), Term::Var(0)),
                ),
            ),
        ),
    );
    let mut_direct_motive = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                arrow_shifted(
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(h.ubool_id),
                            app(c(overlaps_id), Term::Var(2)),
                            c(h.btrue_id),
                        ],
                    ),
                    app(c(in_coupled_id), Term::Var(1)),
                ),
            ),
        ),
    );
    let mut mut_direct_rec_args = vec![mut_direct_motive];
    for &(u, v) in &direct_edges {
        let hyp_u = apps(
            c_lvls(CONST_EQ, vec![Level::one()]),
            &[
                c(h.ubool_id),
                app(c(overlaps_id), c(ulocus_ctors[u])),
                c(h.btrue_id),
            ],
        );
        let minor = if mut_set[u] {
            lam(KRole::Premise, hyp_u, c(h.unit_prop_intro_id))
        } else {
            let empty_proof = kb.refute_two_ctor_eq(
                &h,
                h.ubool_id,
                h.bfalse_id,
                h.btrue_id,
                h.ubool_rec_id,
                false,
                Term::Var(0),
            );
            let empty_motive = lam(
                KRole::Domain,
                c(h.empty_id),
                app(c(in_coupled_id), c(ulocus_ctors[v])),
            );
            lam(
                KRole::Premise,
                hyp_u,
                apps(
                    c_lvls(h.empty_rec_id, vec![Level::Zero]),
                    &[empty_motive, empty_proof],
                ),
            )
        };
        mut_direct_rec_args.push(minor);
    }
    mut_direct_rec_args.extend([Term::Var(2), Term::Var(1), Term::Var(0)]);
    let mut_direct_id = kb.add_def(
        "mutDirectInCoupled",
        mut_direct_ty,
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Domain,
                c(ulocus_id),
                lam(
                    KRole::Premise,
                    apps(c(direct_coupled_id), &[Term::Var(1), Term::Var(0)]),
                    apps(
                        c_lvls(direct_coupled_rec_id, prop_rec_levels(direct_edges.len())),
                        &mut_direct_rec_args,
                    ),
                ),
            ),
        ),
    );

    let has_path_motive = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Premise,
            app(c(has_path_id), Term::Var(0)),
            app(c(in_coupled_id), Term::Var(1)),
        ),
    );
    let minor_seed = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Premise,
            app(c(seed_coupled_id), Term::Var(0)),
            apps(c(seed_in_id), &[Term::Var(1), Term::Var(0)]),
        ),
    );
    let minor_step_mut = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(h.ubool_id),
                        app(c(overlaps_id), Term::Var(1)),
                        c(h.btrue_id),
                    ],
                ),
                lam(
                    KRole::Premise,
                    apps(c(direct_coupled_id), &[Term::Var(2), Term::Var(1)]),
                    apps(
                        c(mut_direct_id),
                        &[Term::Var(3), Term::Var(2), Term::Var(0), Term::Var(1)],
                    ),
                ),
            ),
        ),
    );
    let minor_step_trans = lam(
        KRole::Domain,
        c(ulocus_id),
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                app(c(has_path_id), Term::Var(1)),
                lam(
                    KRole::Premise,
                    apps(c(direct_coupled_id), &[Term::Var(2), Term::Var(1)]),
                    lam(
                        KRole::Premise,
                        app(c(in_coupled_id), Term::Var(3)),
                        apps(
                            c(direct_pres_id),
                            &[Term::Var(4), Term::Var(3), Term::Var(1), Term::Var(0)],
                        ),
                    ),
                ),
            ),
        ),
    );
    let has_path_implies_id = kb.add_def(
        "hasPathImpliesInCoupled",
        pi(
            KRole::Domain,
            c(ulocus_id),
            arrow(
                app(c(has_path_id), Term::Var(0)),
                app(c(in_coupled_id), Term::Var(1)),
            ),
        ),
        lam(
            KRole::Domain,
            c(ulocus_id),
            lam(
                KRole::Premise,
                app(c(has_path_id), Term::Var(0)),
                apps(
                    c(has_path_rec_id),
                    &[
                        has_path_motive,
                        minor_seed,
                        minor_step_mut,
                        minor_step_trans,
                        Term::Var(1),
                        Term::Var(0),
                    ],
                ),
            ),
        ),
    );

    // Theorem statement & non-vacuous proof:
    let hyp_disj = apps(
        c_lvls(CONST_EQ, vec![Level::one()]),
        &[c(h.ubool_id), app(c(overlaps_id), obs_locus.clone()), c(h.bfalse_id)],
    );
    let hyp_uncoupled = arrow(app(c(has_path_id), obs_locus.clone()), c(h.empty_id));
    let pre_obs = app(c(proj_observed_id), c(s0_id));
    let transport_ty = pi(
        KRole::Domain,
        c(h.ubool_id),
        pi(
            KRole::Domain,
            c(h.ubool_id),
            pi(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(1)],
                ),
                pi(
                    KRole::Premise,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[c(h.ubool_id), c(h.bfalse_id), Term::Var(1)],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(obs_val_id),
                            apps(c(apply_by_flag_id), &[Term::Var(3), Term::Var(2), pre_obs.clone()]),
                            pre_obs.clone(),
                        ],
                    ),
                ),
            ),
        ),
    );

    let step1_motive = lam(
        KRole::Value,
        c(h.ubool_id),
        lam(
            KRole::Proof,
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
            ),
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[
                    c(obs_val_id),
                    apps(c(apply_by_flag_id), &[Term::Var(1), c(h.bfalse_id), pre_obs.clone()]),
                    pre_obs.clone(),
                ],
            ),
        ),
    );
    let step1_proof = apps(
        c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
        &[
            c(h.ubool_id),
            c(h.bfalse_id),
            step1_motive,
            apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(obs_val_id), pre_obs.clone()],
            ),
            Term::Var(3),
            Term::Var(1),
        ],
    );
    let step2_motive = lam(
        KRole::Value,
        c(h.ubool_id),
        lam(
            KRole::Proof,
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
            ),
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[
                    c(obs_val_id),
                    apps(c(apply_by_flag_id), &[Term::Var(5), Term::Var(1), pre_obs.clone()]),
                    pre_obs,
                ],
            ),
        ),
    );
    let transport_proof = lam(
        KRole::Domain,
        c(h.ubool_id),
        lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(1)],
                ),
                lam(
                    KRole::Premise,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[c(h.ubool_id), c(h.bfalse_id), Term::Var(1)],
                    ),
                    apps(
                        c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                        &[
                            c(h.ubool_id),
                            c(h.bfalse_id),
                            step2_motive,
                            step1_proof,
                            Term::Var(2),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
    );

    let uncoupled_proof = lam(
        KRole::Premise,
        app(c(has_path_id), obs_locus.clone()),
        apps(c(has_path_implies_id), &[obs_locus, Term::Var(0)]),
    );
    let right_ty = apps(c(h.and_id), &[hyp_uncoupled.clone(), transport_ty.clone()]);
    let right_proof = apps(
        c(h.and_intro_id),
        &[hyp_uncoupled, transport_ty, uncoupled_proof, transport_proof],
    );
    let thm_ty = apps(c(h.and_id), &[hyp_disj.clone(), right_ty.clone()]);
    let thm_proof = apps(
        c(h.and_intro_id),
        &[
            hyp_disj,
            right_ty,
            apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(h.ubool_id), c(h.bfalse_id)],
            ),
            right_proof,
        ],
    );

    let (_, cert_bytes) =
        kb.encode_proof_cert("thm_uncoupled_invariance", bundle.stratum, thm_ty, thm_proof)?;
    Ok(InvarianceBuild::Cert(cert_bytes))
}

pub(super) fn prove_uncoupled_invariance(
    bundle: &ParsedBundle,
    raw_val: &Value,
) -> Result<InvarianceOutcome, VerifyErr> {
    match build_uncoupled_invariance_cert(bundle)? {
        InvarianceBuild::RejectedCoupled(msg) => Ok(InvarianceOutcome::RejectedCoupled(msg)),
        InvarianceBuild::Cert(cert_bytes) => {
            let goal_plan =
                resolve_goal_bytes(bundle, raw_val, Op14TheoremKind::UncoupledInvariance)?;
            let vt = verify_cert_against_goal_bytes(
                "thm_uncoupled_invariance",
                "uncoupled_invariant",
                "OperationalSpace",
                bundle.stratum,
                cert_bytes,
                &goal_plan,
                bundle.emit_goal_dcert,
                bundle.export_lean,
            )?;
            Ok(InvarianceOutcome::Verified(vt))
        }
    }
}

// ---------------------------------------------------------------------------
// Theorem 3: `thm_conditional_non_disturbance`
// ---------------------------------------------------------------------------

pub(super) enum DisturbanceOutcome {
    Verified(VerifiedTheorem),
    RejectedBackaction(VerifiedTheorem),
}

pub(super) fn build_fiber_table_cert(
    bundle: &ParsedBundle,
    locus_count: usize,
    tgt_idx: usize,
    ft: &FiberTableSpec,
    outcome: FiberTableOutcome,
) -> Result<(&'static str, Vec<u8>), Diagnostic> {
    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();
    let v = add_fiber_table_vocab(&mut kb, &h, locus_count, tgt_idx, ft);
    let thm_ty = fiber_table_theorem_ty(&h, &v, outcome);

    let k = ft.states.len();
    let m = ft.obs_vals.len();

    match outcome {
        FiberTableOutcome::Clean => {
            // Proof-only left-inverse `invFiber : ObsVal -> State` + `leftInv : ∀ s, invFiber (fiberMap s) = s`
            // gives an O(k) constructive proof of `FiberNonCollision`!
            let mut inv_table = vec![0usize; m];
            for (s_i, &o_i) in ft.fiber_map.iter().enumerate() {
                inv_table[o_i] = s_i;
            }
            let mut inv_args = vec![lam(KRole::Domain, c(v.obs_id), c(v.state_id))];
            for &s_i in &inv_table {
                inv_args.push(c(v.state_ctors[s_i]));
            }
            inv_args.push(Term::Var(0));
            let inv_fiber_id = kb.add_def(
                "invFiber",
                arrow(c(v.obs_id), c(v.state_id)),
                lam(
                    KRole::Domain,
                    c(v.obs_id),
                    apps(c_lvls(v.obs_rec_id, vec![Level::one()]), &inv_args),
                ),
            );

            let left_inv_motive = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(v.state_id),
                        app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(0))),
                        Term::Var(0),
                    ],
                ),
            );
            let mut left_inv_args = vec![left_inv_motive];
            for &sc in &v.state_ctors {
                left_inv_args.push(apps(
                    c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                    &[c(v.state_id), c(sc)],
                ));
            }
            left_inv_args.push(Term::Var(0));
            let left_inv_id = kb.add_def(
                "leftInv",
                pi(
                    KRole::Domain,
                    c(v.state_id),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(0))),
                            Term::Var(0),
                        ],
                    ),
                ),
                lam(
                    KRole::Domain,
                    c(v.state_id),
                    apps(c_lvls(v.state_rec_id, vec![Level::Zero]), &left_inv_args),
                ),
            );

            // Inside `lam s1, lam s2, lam h`: h=Var(0), s2=Var(1), s1=Var(2)
            let p1_motive = lam(
                KRole::Value,
                c(v.obs_id),
                lam(
                    KRole::Proof,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.obs_id),
                            app(c(v.fiber_map_id), Term::Var(3)),
                            Term::Var(0),
                        ],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(4))),
                            app(c(inv_fiber_id), Term::Var(1)),
                        ],
                    ),
                ),
            );
            let p1 = apps(
                c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                &[
                    c(v.obs_id),
                    app(c(v.fiber_map_id), Term::Var(2)),
                    p1_motive,
                    apps(
                        c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(2))),
                        ],
                    ),
                    app(c(v.fiber_map_id), Term::Var(1)),
                    Term::Var(0),
                ],
            );
            let p2_motive = lam(
                KRole::Value,
                c(v.state_id),
                lam(
                    KRole::Proof,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(3))),
                            Term::Var(0),
                        ],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            Term::Var(1),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(3))),
                        ],
                    ),
                ),
            );
            let p2 = apps(
                c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                &[
                    c(v.state_id),
                    app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(2))),
                    p2_motive,
                    p1,
                    Term::Var(2),
                    app(c(left_inv_id), Term::Var(2)),
                ],
            );
            let p3_motive = lam(
                KRole::Value,
                c(v.state_id),
                lam(
                    KRole::Proof,
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(v.state_id),
                            app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(2))),
                            Term::Var(0),
                        ],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[c(v.state_id), Term::Var(4), Term::Var(1)],
                    ),
                ),
            );
            let p3 = apps(
                c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                &[
                    c(v.state_id),
                    app(c(inv_fiber_id), app(c(v.fiber_map_id), Term::Var(1))),
                    p3_motive,
                    p2,
                    Term::Var(1),
                    app(c(left_inv_id), Term::Var(1)),
                ],
            );
            let non_collision_proof = lam(
                KRole::Domain,
                c(v.state_id),
                lam(
                    KRole::Domain,
                    c(v.state_id),
                    lam(
                        KRole::Premise,
                        apps(
                            c_lvls(CONST_EQ, vec![Level::one()]),
                            &[
                                c(v.obs_id),
                                app(c(v.fiber_map_id), Term::Var(1)),
                                app(c(v.fiber_map_id), Term::Var(0)),
                            ],
                        ),
                        p3,
                    ),
                ),
            );

            let ps_motive = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(v.state_id), app(c(v.post_step_id), Term::Var(0)), Term::Var(0)],
                ),
            );
            let mut ps_rec_args = vec![ps_motive];
            for &sc in &v.state_ctors {
                ps_rec_args.push(apps(
                    c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                    &[c(v.state_id), c(sc)],
                ));
            }
            ps_rec_args.push(Term::Var(0));
            let step_non_disturb_proof = lam(
                KRole::Domain,
                c(v.state_id),
                apps(c_lvls(v.state_rec_id, vec![Level::Zero]), &ps_rec_args),
            );

            let thm_proof = apps(
                c(h.and_intro_id),
                &[
                    c(v.non_collision_id),
                    c(v.step_non_disturb_id),
                    non_collision_proof,
                    step_non_disturb_proof,
                ],
            );
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_conditional_non_disturbance",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            Ok(("zero_disturbance", cert_bytes))
        }
        FiberTableOutcome::DynamicFiberSplit { s1, s2 } => {
            let s1_t = c(v.state_ctors[s1]);
            let s2_t = c(v.state_ctors[s2]);
            let o_shared = v.obs_ctors[ft.fiber_map[s1]];
            let post_o1_idx = ft.fiber_map[ft.post_step[s1]];
            let post_o2_idx = ft.fiber_map[ft.post_step[s2]];

            let obs_eq_ty = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[
                    c(v.obs_id),
                    app(c(v.fiber_map_id), s1_t.clone()),
                    app(c(v.fiber_map_id), s2_t.clone()),
                ],
            );
            let obs_eq_pf = apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(v.obs_id), c(o_shared)],
            );

            let s_eq = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(v.state_id), s1_t.clone(), s2_t.clone()],
            );
            let state_neq_ty = arrow(s_eq.clone(), c(h.empty_id));
            let state_neq_pf = lam(
                KRole::Premise,
                s_eq,
                kb.refute_enum_eq(
                    &h,
                    v.state_id,
                    k,
                    s1,
                    v.state_ctors[s1],
                    v.state_ctors[s2],
                    v.state_rec_id,
                    Term::Var(0),
                ),
            );

            let post_eq = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[
                    c(v.obs_id),
                    app(c(v.fiber_map_id), app(c(v.post_step_id), s1_t.clone())),
                    app(c(v.fiber_map_id), app(c(v.post_step_id), s2_t.clone())),
                ],
            );
            let post_neq_ty = arrow(post_eq.clone(), c(h.empty_id));
            let post_neq_pf = lam(
                KRole::Premise,
                post_eq,
                kb.refute_enum_eq(
                    &h,
                    v.obs_id,
                    m,
                    post_o1_idx,
                    v.obs_ctors[post_o1_idx],
                    v.obs_ctors[post_o2_idx],
                    v.obs_rec_id,
                    Term::Var(0),
                ),
            );

            let right_ty = apps(c(h.and_id), &[state_neq_ty.clone(), post_neq_ty.clone()]);
            let right_pf = apps(
                c(h.and_intro_id),
                &[state_neq_ty, post_neq_ty, state_neq_pf, post_neq_pf],
            );
            let body_pf = apps(
                c(h.and_intro_id),
                &[obs_eq_ty, right_ty, obs_eq_pf, right_pf],
            );

            let inner_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.and_id),
                    &[
                        apps(
                            c_lvls(CONST_EQ, vec![Level::one()]),
                            &[
                                c(v.obs_id),
                                app(c(v.fiber_map_id), s1_t.clone()),
                                app(c(v.fiber_map_id), Term::Var(0)),
                            ],
                        ),
                        apps(
                            c(h.and_id),
                            &[
                                arrow(
                                    apps(
                                        c_lvls(CONST_EQ, vec![Level::one()]),
                                        &[c(v.state_id), s1_t.clone(), Term::Var(0)],
                                    ),
                                    c(h.empty_id),
                                ),
                                arrow(
                                    apps(
                                        c_lvls(CONST_EQ, vec![Level::one()]),
                                        &[
                                            c(v.obs_id),
                                            app(c(v.fiber_map_id), app(c(v.post_step_id), s1_t.clone())),
                                            app(c(v.fiber_map_id), app(c(v.post_step_id), Term::Var(0))),
                                        ],
                                    ),
                                    c(h.empty_id),
                                ),
                            ],
                        ),
                    ],
                ),
            );
            let inner_ex = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), inner_pred, s2_t, body_pf],
            );

            let outer_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.exists_id),
                    &[
                        c(v.state_id),
                        lam(
                            KRole::Domain,
                            c(v.state_id),
                            apps(
                                c(h.and_id),
                                &[
                                    apps(
                                        c_lvls(CONST_EQ, vec![Level::one()]),
                                        &[
                                            c(v.obs_id),
                                            app(c(v.fiber_map_id), Term::Var(1)),
                                            app(c(v.fiber_map_id), Term::Var(0)),
                                        ],
                                    ),
                                    apps(
                                        c(h.and_id),
                                        &[
                                            arrow(
                                                apps(
                                                    c_lvls(CONST_EQ, vec![Level::one()]),
                                                    &[c(v.state_id), Term::Var(1), Term::Var(0)],
                                                ),
                                                c(h.empty_id),
                                            ),
                                            arrow(
                                                apps(
                                                    c_lvls(CONST_EQ, vec![Level::one()]),
                                                    &[
                                                        c(v.obs_id),
                                                        app(
                                                            c(v.fiber_map_id),
                                                            app(c(v.post_step_id), Term::Var(1)),
                                                        ),
                                                        app(
                                                            c(v.fiber_map_id),
                                                            app(c(v.post_step_id), Term::Var(0)),
                                                        ),
                                                    ],
                                                ),
                                                c(h.empty_id),
                                            ),
                                        ],
                                    ),
                                ],
                            ),
                        ),
                    ],
                ),
            );
            let thm_proof = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), outer_pred, s1_t, inner_ex],
            );
            let branch = if bundle.claim_non_disturbance {
                "backaction_refuted"
            } else {
                "fiber_split_witness"
            };
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_conditional_non_disturbance",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            Ok((branch, cert_bytes))
        }
        FiberTableOutcome::StaticCollision { s1, s2 } => {
            let s1_t = c(v.state_ctors[s1]);
            let s2_t = c(v.state_ctors[s2]);
            let o_shared = v.obs_ctors[ft.fiber_map[s1]];

            let obs_eq_ty = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[
                    c(v.obs_id),
                    app(c(v.fiber_map_id), s1_t.clone()),
                    app(c(v.fiber_map_id), s2_t.clone()),
                ],
            );
            let obs_eq_pf = apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(v.obs_id), c(o_shared)],
            );

            let s_eq = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(v.state_id), s1_t.clone(), s2_t.clone()],
            );
            let state_neq_ty = arrow(s_eq.clone(), c(h.empty_id));
            let state_neq_pf = lam(
                KRole::Premise,
                s_eq,
                kb.refute_enum_eq(
                    &h,
                    v.state_id,
                    k,
                    s1,
                    v.state_ctors[s1],
                    v.state_ctors[s2],
                    v.state_rec_id,
                    Term::Var(0),
                ),
            );
            let body_pf = apps(
                c(h.and_intro_id),
                &[obs_eq_ty, state_neq_ty, obs_eq_pf, state_neq_pf],
            );
            let inner_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.and_id),
                    &[
                        apps(
                            c_lvls(CONST_EQ, vec![Level::one()]),
                            &[
                                c(v.obs_id),
                                app(c(v.fiber_map_id), s1_t.clone()),
                                app(c(v.fiber_map_id), Term::Var(0)),
                            ],
                        ),
                        arrow(
                            apps(
                                c_lvls(CONST_EQ, vec![Level::one()]),
                                &[c(v.state_id), s1_t.clone(), Term::Var(0)],
                            ),
                            c(h.empty_id),
                        ),
                    ],
                ),
            );
            let inner_ex = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), inner_pred, s2_t, body_pf],
            );
            let outer_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.exists_id),
                    &[
                        c(v.state_id),
                        lam(
                            KRole::Domain,
                            c(v.state_id),
                            apps(
                                c(h.and_id),
                                &[
                                    apps(
                                        c_lvls(CONST_EQ, vec![Level::one()]),
                                        &[
                                            c(v.obs_id),
                                            app(c(v.fiber_map_id), Term::Var(1)),
                                            app(c(v.fiber_map_id), Term::Var(0)),
                                        ],
                                    ),
                                    arrow(
                                        apps(
                                            c_lvls(CONST_EQ, vec![Level::one()]),
                                            &[c(v.state_id), Term::Var(1), Term::Var(0)],
                                        ),
                                        c(h.empty_id),
                                    ),
                                ],
                            ),
                        ),
                    ],
                ),
            );
            let thm_proof = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), outer_pred, s1_t, inner_ex],
            );
            let branch = if bundle.claim_non_disturbance {
                "backaction_refuted"
            } else {
                "fiber_split_witness"
            };
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_conditional_non_disturbance",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            Ok((branch, cert_bytes))
        }
        FiberTableOutcome::StepDisturbed { s1, s2 } => {
            let s1_t = c(v.state_ctors[s1]);
            let s2_t = c(v.state_ctors[s2]);

            let step_eq_ty = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(v.state_id), app(c(v.post_step_id), s1_t.clone()), s2_t.clone()],
            );
            let step_eq_pf = apps(
                c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                &[c(v.state_id), s2_t.clone()],
            );

            let s_eq = apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(v.state_id), s1_t.clone(), s2_t.clone()],
            );
            let state_neq_ty = arrow(s_eq.clone(), c(h.empty_id));
            let state_neq_pf = lam(
                KRole::Premise,
                s_eq,
                kb.refute_enum_eq(
                    &h,
                    v.state_id,
                    k,
                    s1,
                    v.state_ctors[s1],
                    v.state_ctors[s2],
                    v.state_rec_id,
                    Term::Var(0),
                ),
            );
            let body_pf = apps(
                c(h.and_intro_id),
                &[step_eq_ty, state_neq_ty, step_eq_pf, state_neq_pf],
            );
            let inner_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.and_id),
                    &[
                        apps(
                            c_lvls(CONST_EQ, vec![Level::one()]),
                            &[c(v.state_id), app(c(v.post_step_id), s1_t.clone()), Term::Var(0)],
                        ),
                        arrow(
                            apps(
                                c_lvls(CONST_EQ, vec![Level::one()]),
                                &[c(v.state_id), s1_t.clone(), Term::Var(0)],
                            ),
                            c(h.empty_id),
                        ),
                    ],
                ),
            );
            let inner_ex = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), inner_pred, s2_t, body_pf],
            );
            let outer_pred = lam(
                KRole::Domain,
                c(v.state_id),
                apps(
                    c(h.exists_id),
                    &[
                        c(v.state_id),
                        lam(
                            KRole::Domain,
                            c(v.state_id),
                            apps(
                                c(h.and_id),
                                &[
                                    apps(
                                        c_lvls(CONST_EQ, vec![Level::one()]),
                                        &[
                                            c(v.state_id),
                                            app(c(v.post_step_id), Term::Var(1)),
                                            Term::Var(0),
                                        ],
                                    ),
                                    arrow(
                                        apps(
                                            c_lvls(CONST_EQ, vec![Level::one()]),
                                            &[c(v.state_id), Term::Var(1), Term::Var(0)],
                                        ),
                                        c(h.empty_id),
                                    ),
                                ],
                            ),
                        ),
                    ],
                ),
            );
            let thm_proof = apps(
                c(h.exists_intro_id),
                &[c(v.state_id), outer_pred, s1_t, inner_ex],
            );
            let branch = if bundle.claim_non_disturbance {
                "backaction_refuted"
            } else {
                "performative_backaction"
            };
            let (_, cert_bytes) = kb.encode_proof_cert(
                "thm_conditional_non_disturbance",
                bundle.stratum,
                thm_ty,
                thm_proof,
            )?;
            Ok((branch, cert_bytes))
        }
    }
}

pub(super) fn build_conditional_non_disturbance_cert(
    bundle: &ParsedBundle,
) -> Result<(&'static str, Vec<u8>), Diagnostic> {
    let (locus_names, locus_idx) = build_locus_universe(bundle)?;
    let n = locus_names.len();

    let has_any_disturbance = bundle.couplings.iter().any(|c| c.has_disturbance);
    if let Some((ft, outcome, tgt_idx)) = select_fiber_table(
        &bundle.couplings,
        |c| c.fiber_table.as_ref(),
        |c| locus_idx.get(&c.observed).copied().unwrap_or(0),
        |c| c.has_disturbance,
    ) {
        if outcome != FiberTableOutcome::Clean || !has_any_disturbance {
            return build_fiber_table_cert(bundle, n, tgt_idx, ft, outcome);
        }
    }

    let disturbed_coupling = bundle.couplings.iter().find(|c| c.has_disturbance);
    let has_disturbance = disturbed_coupling.is_some();

    let tgt_idx = disturbed_coupling
        .and_then(|c| locus_idx.get(&c.observed).copied())
        .or_else(|| {
            bundle
                .couplings
                .first()
                .and_then(|c| locus_idx.get(&c.observed).copied())
        })
        .unwrap_or(0);

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    let ctor_labels: Vec<String> = (0..n).map(|i| format!("L_{i}")).collect();
    let ctor_refs: Vec<&str> = ctor_labels.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, ulocus_rec_id) = kb.add_enum("ULocus", &ctor_refs);

    let (state_id, state_ctors, state_rec_id) = kb.add_enum("ObsState", &["s0", "s_obs"]);
    let s0_id = state_ctors[0];
    let s_obs_id = state_ctors[1];

    let (val_id, val_ctors, val_rec_id) =
        kb.add_enum("IntrinsicVal", &["val_clean", "val_perturbed"]);
    let val_clean = val_ctors[0];
    let val_perturbed = val_ctors[1];

    let has_dist_id = kb.add_def(
        "hasDisturbance",
        c(h.ubool_id),
        c(if has_disturbance {
            h.btrue_id
        } else {
            h.bfalse_id
        }),
    );
    let zero_dist_id = kb.add_def(
        "ZeroDisturbance",
        prop(),
        apps(
            c_lvls(CONST_EQ, vec![Level::one()]),
            &[c(h.ubool_id), c(h.bfalse_id), c(has_dist_id)],
        ),
    );
    let observe_step_id = kb.add_def(
        "observeStep",
        arrow(c(state_id), c(state_id)),
        lam(KRole::Domain, c(state_id), c(s_obs_id)),
    );

    let dist_branch = apps(
        c_lvls(h.ubool_rec_id, vec![Level::one()]),
        &[
            lam(KRole::Domain, c(h.ubool_id), c(val_id)),
            c(val_perturbed),
            c(val_clean),
            Term::Var(2),
        ],
    );
    let mut obs_locus_args = vec![lam(KRole::Domain, c(ulocus_id), c(val_id))];
    for i in 0..n {
        if i == tgt_idx {
            obs_locus_args.push(dist_branch.clone());
        } else {
            obs_locus_args.push(c(val_clean));
        }
    }
    obs_locus_args.push(Term::Var(1));
    let obs_locus_case = apps(c_lvls(ulocus_rec_id, vec![Level::one()]), &obs_locus_args);

    let intrinsic_at_id = kb.add_def(
        "intrinsicAt",
        arrow(c(h.ubool_id), arrow(c(ulocus_id), arrow(c(state_id), c(val_id)))),
        lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
                KRole::Domain,
                c(ulocus_id),
                lam(
                    KRole::Domain,
                    c(state_id),
                    apps(
                        c_lvls(state_rec_id, vec![Level::one()]),
                        &[
                            lam(KRole::Domain, c(state_id), c(val_id)),
                            c(val_clean),
                            obs_locus_case,
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        ),
    );
    let intrinsic_id = kb.add_def(
        "intrinsic",
        arrow(c(ulocus_id), arrow(c(state_id), c(val_id))),
        app(c(intrinsic_at_id), c(has_dist_id)),
    );

    let tgt = c(ulocus_ctors[tgt_idx]);

    if !has_disturbance {
        let transport_ty = pi(
            KRole::Domain,
            c(h.ubool_id),
            pi(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
                ),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(val_id),
                        apps(
                            c(intrinsic_at_id),
                            &[Term::Var(1), tgt.clone(), app(c(observe_step_id), c(s0_id))],
                        ),
                        apps(c(intrinsic_at_id), &[Term::Var(1), tgt.clone(), c(s0_id)]),
                    ],
                ),
            ),
        );
        let thm_ty = apps(c(h.and_id), &[c(zero_dist_id), transport_ty.clone()]);
        let transport_motive = lam(
            KRole::Value,
            c(h.ubool_id),
            lam(
                KRole::Proof,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
                ),
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[
                        c(val_id),
                        apps(
                            c(intrinsic_at_id),
                            &[Term::Var(1), tgt.clone(), app(c(observe_step_id), c(s0_id))],
                        ),
                        apps(c(intrinsic_at_id), &[Term::Var(1), tgt, c(s0_id)]),
                    ],
                ),
            ),
        );
        let transport_proof = lam(
            KRole::Domain,
            c(h.ubool_id),
            lam(
                KRole::Premise,
                apps(
                    c_lvls(CONST_EQ, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id), Term::Var(0)],
                ),
                apps(
                    c_lvls(CONST_EQ_REC, vec![Level::one(), Level::Zero]),
                    &[
                        c(h.ubool_id),
                        c(h.bfalse_id),
                        transport_motive,
                        apps(
                            c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                            &[c(val_id), c(val_clean)],
                        ),
                        Term::Var(1),
                        Term::Var(0),
                    ],
                ),
            ),
        );
        let thm_proof = apps(
            c(h.and_intro_id),
            &[
                c(zero_dist_id),
                transport_ty,
                apps(
                    c_lvls(CONST_EQ_REFL, vec![Level::one()]),
                    &[c(h.ubool_id), c(h.bfalse_id)],
                ),
                transport_proof,
            ],
        );
        let (_, cert_bytes) = kb.encode_proof_cert(
            "thm_conditional_non_disturbance",
            bundle.stratum,
            thm_ty,
            thm_proof,
        )?;
        Ok(("zero_disturbance", cert_bytes))
    } else {
        let post_val = apps(
            c(intrinsic_id),
            &[tgt.clone(), app(c(observe_step_id), c(s0_id))],
        );
        let pre_val = apps(c(intrinsic_id), &[tgt, c(s0_id)]);
        let eq_prop = apps(
            c_lvls(CONST_EQ, vec![Level::one()]),
            &[c(val_id), post_val, pre_val],
        );
        let thm_ty = arrow(eq_prop.clone(), c(h.empty_id));
        let refute = kb.refute_two_ctor_eq(
            &h,
            val_id,
            val_perturbed,
            val_clean,
            val_rec_id,
            false,
            Term::Var(0),
        );
        let thm_proof = lam(KRole::Premise, eq_prop, refute);
        let branch = if bundle.claim_non_disturbance {
            "backaction_refuted"
        } else {
            "performative_backaction"
        };
        let (_, cert_bytes) = kb.encode_proof_cert(
            "thm_conditional_non_disturbance",
            bundle.stratum,
            thm_ty,
            thm_proof,
        )?;
        Ok((branch, cert_bytes))
    }
}

pub(super) fn prove_conditional_non_disturbance(
    bundle: &ParsedBundle,
    raw_val: &Value,
) -> Result<DisturbanceOutcome, VerifyErr> {
    let fiber_violated = bundle.couplings.iter().any(|c| {
        c.fiber_table
            .as_ref()
            .is_some_and(|ft| ft.classify() != FiberTableOutcome::Clean)
    });
    let has_disturbance = fiber_violated || bundle.couplings.iter().any(|c| c.has_disturbance);
    let (branch, cert_bytes) = build_conditional_non_disturbance_cert(bundle)?;
    let goal_plan =
        resolve_goal_bytes(bundle, raw_val, Op14TheoremKind::ConditionalNonDisturbance)?;
    let vt = verify_cert_against_goal_bytes(
        "thm_conditional_non_disturbance",
        branch,
        "OperationalSpace",
        bundle.stratum,
        cert_bytes,
        &goal_plan,
        bundle.emit_goal_dcert,
        bundle.export_lean,
    )?;
    if has_disturbance && bundle.claim_non_disturbance {
        Ok(DisturbanceOutcome::RejectedBackaction(vt))
    } else {
        Ok(DisturbanceOutcome::Verified(vt))
    }
}

// ---------------------------------------------------------------------------
// Theorem 4: `thm_open_future_or_capture` (`QNode.rec` finite graph disjunction)
// Rule 1 calibration: the kernel goal type is `Or OpenFuture Capture` over
// the finite `QNode`/`Trans`/`Viable` graph; `open_future_branch` in the JSON
// response records which disjunct (`Or.inl` vs `Or.inr`) was constructed.
// ---------------------------------------------------------------------------

pub(super) enum TrajectoryOutcome {
    Verified(VerifiedTheorem),
    Rejected(String),
}

pub(super) enum TrajectoryBuild {
    Cert { branch: &'static str, becoming_anchor: &'static str, cert_bytes: Vec<u8> },
    Rejected(String),
}

pub(super) fn build_open_future_or_capture_cert(bundle: &ParsedBundle) -> Result<TrajectoryBuild, Diagnostic> {
    let traj = &bundle.trajectory;
    let n = traj.nodes.len();
    if n == 0 {
        return Err(syntax("`trajectory.nodes` must be non-empty"));
    }
    let mut node_idx = BTreeMap::new();
    for (i, name) in traj.nodes.iter().enumerate() {
        node_idx.insert(name.as_str(), i);
    }
    let q0_idx = traj
        .initial
        .as_deref()
        .and_then(|s| node_idx.get(s).copied())
        .unwrap_or(0);

    let mut edges: Vec<(usize, usize)> = Vec::with_capacity(traj.transitions.len());
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut radj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, v) in &traj.transitions {
        let ui = node_idx[u.as_str()];
        let vi = node_idx[v.as_str()];
        edges.push((ui, vi));
        adj[ui].push(vi);
        radj[vi].push(ui);
    }

    let mut viable = vec![false; n];
    let mut viable_list = Vec::new();
    for vn in &traj.viable_nodes {
        let vi = node_idx[vn.as_str()];
        if !viable[vi] {
            viable[vi] = true;
            viable_list.push(vi);
        }
    }

    // BFS forward from q0.
    let mut reachable_q0 = vec![false; n];
    let mut q = VecDeque::new();
    reachable_q0[q0_idx] = true;
    q.push_back(q0_idx);
    while let Some(u) = q.pop_front() {
        for &v in &adj[u] {
            if !reachable_q0[v] {
                reachable_q0[v] = true;
                q.push_back(v);
            }
        }
    }

    // Reverse BFS from viable nodes to compute shortest paths `(next_edge_idx, target_viable)`.
    let mut can_reach_viable = vec![false; n];
    let mut next_hop: Vec<Option<(usize, usize)>> = vec![None; n];
    let mut target_viable: Vec<Option<usize>> = vec![None; n];
    let mut rq = VecDeque::new();
    for &vi in &viable_list {
        can_reach_viable[vi] = true;
        target_viable[vi] = Some(vi);
        rq.push_back(vi);
    }
    let mut edge_lookup: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    for (eidx, &(u, v)) in edges.iter().enumerate() {
        edge_lookup.entry((u, v)).or_insert(eidx);
    }
    while let Some(v) = rq.pop_front() {
        for &u in &radj[v] {
            if !can_reach_viable[u] {
                can_reach_viable[u] = true;
                let eidx = edge_lookup[&(u, v)];
                next_hop[u] = Some((eidx, v));
                target_viable[u] = target_viable[v];
                rq.push_back(u);
            }
        }
    }

    let open_future_holds =
        !viable_list.is_empty() && (0..n).all(|i| !reachable_q0[i] || can_reach_viable[i]);

    let explicit_basin = !traj.captured_basin.is_empty();
    let mut basin = vec![false; n];
    if explicit_basin {
        for cn in &traj.captured_basin {
            basin[node_idx[cn.as_str()]] = true;
        }
    } else if !open_future_holds && !can_reach_viable[q0_idx] {
        basin = reachable_q0.clone();
    }

    let basin_has_q0 = basin[q0_idx];
    let basin_closed = edges.iter().all(|&(u, v)| !basin[u] || basin[v]);
    let basin_disjoint = (0..n).all(|i| !(basin[i] && viable[i]));
    let capture_holds = (explicit_basin || (!open_future_holds && !can_reach_viable[q0_idx]))
        && basin_has_q0
        && basin_closed
        && basin_disjoint;

    if explicit_basin && !capture_holds {
        return Ok(TrajectoryBuild::Rejected(String::from(
            "explicit `captured_basin` violates InBasin(q0), closure under Trans, or disjointness from Viable",
        )));
    }
    match bundle.target_branch {
        Some(TargetBranch::OpenFuture) => {
            if !open_future_holds || explicit_basin {
                return Ok(TrajectoryBuild::Rejected(String::from(
                    "target_branch is `open_future` but trajectory does not satisfy AG EF open_future",
                )));
            }
        }
        Some(TargetBranch::Capture) => {
            if !capture_holds {
                return Ok(TrajectoryBuild::Rejected(String::from(
                    "target_branch is `capture` but trajectory does not satisfy post-fixed capture",
                )));
            }
        }
        None => {
            if !open_future_holds && !capture_holds {
                return Ok(TrajectoryBuild::Rejected(String::from(
                    "trajectory satisfies neither AG EF open_future (a dead-end trap is reachable) nor q0 post-fixed capture",
                )));
            }
        }
    }

    // Shared specification declarations (matching `build_goal_open_future_or_capture` ConstIds).
    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    let q_labels: Vec<String> = (0..n).map(|i| format!("Q_{i}")).collect();
    let q_refs: Vec<&str> = q_labels.iter().map(|s| s.as_str()).collect();
    let (qnode_id, qnode_ctors, qnode_rec_id) = kb.add_enum("QNode", &q_refs);
    let q0_term = c(qnode_ctors[q0_idx]);

    // `Trans : QNode -> QNode -> Prop`
    let trans_id = kb.alloc_id();
    let trans_rec_id = kb.alloc_id();
    let mut trans_ctors = Vec::with_capacity(edges.len());
    let mut trans_ctor_ids = Vec::with_capacity(edges.len());
    for (k, &(u, v)) in edges.iter().enumerate() {
        let cid = kb.alloc_id();
        trans_ctor_ids.push(cid);
        trans_ctors.push(CtorInput {
            id: cid,
            name: format!("Trans.e_{k}"),
            ty: apps(c(trans_id), &[c(qnode_ctors[u]), c(qnode_ctors[v])]),
        });
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: trans_id,
        name: String::from("Trans"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(qnode_id), arrow(c(qnode_id), prop())),
        ctors: trans_ctors,
        rec_id: trans_rec_id,
        rec_name: String::from("Trans.rec"),
        level_constraints: Vec::new(),
    }));

    // `Viable : QNode -> Prop`
    let viable_id = kb.alloc_id();
    let viable_rec_id = kb.alloc_id();
    let mut viable_ctors = Vec::with_capacity(viable_list.len());
    let mut viable_ctor_map: BTreeMap<usize, u32> = BTreeMap::new();
    for (j, &vi) in viable_list.iter().enumerate() {
        let cid = kb.alloc_id();
        viable_ctor_map.insert(vi, cid);
        viable_ctors.push(CtorInput {
            id: cid,
            name: format!("Viable.v_{j}"),
            ty: app(c(viable_id), c(qnode_ctors[vi])),
        });
    }
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: viable_id,
        name: String::from("Viable"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(qnode_id), prop()),
        ctors: viable_ctors,
        rec_id: viable_rec_id,
        rec_name: String::from("Viable.rec"),
        level_constraints: Vec::new(),
    }));

    // `Reach : QNode -> QNode -> Prop`
    let reach_id = kb.alloc_id();
    let reach_refl_id = kb.alloc_id();
    let reach_step_id = kb.alloc_id();
    let reach_rec_id = kb.alloc_id();
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: reach_id,
        name: String::from("Reach"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(qnode_id), arrow(c(qnode_id), prop())),
        ctors: vec![
            CtorInput {
                id: reach_refl_id,
                name: String::from("Reach.refl"),
                ty: pi(
                    KRole::Domain,
                    c(qnode_id),
                    apps(c(reach_id), &[Term::Var(0), Term::Var(0)]),
                ),
            },
            CtorInput {
                id: reach_step_id,
                name: String::from("Reach.step"),
                ty: pi(
                    KRole::Domain,
                    c(qnode_id),
                    pi(
                        KRole::Domain,
                        c(qnode_id),
                        pi(
                            KRole::Domain,
                            c(qnode_id),
                            pi(
                                KRole::Premise,
                                apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                                pi(
                                    KRole::Premise,
                                    apps(c(reach_id), &[Term::Var(2), Term::Var(1)]),
                                    apps(c(reach_id), &[Term::Var(4), Term::Var(2)]),
                                ),
                            ),
                        ),
                    ),
                ),
            },
        ],
        rec_id: reach_rec_id,
        rec_name: String::from("Reach.rec"),
        level_constraints: Vec::new(),
    }));

    // `InBasin : QNode -> Prop` (from `captured_basin` when explicit, else `fun q => Reach q0 q`).
    let in_basin_id = if explicit_basin {
        let mut in_basin_args = vec![lam(KRole::Domain, c(qnode_id), prop())];
        for &in_k in &basin {
            in_basin_args.push(c(if in_k { h.unit_prop_id } else { h.empty_id }));
        }
        in_basin_args.push(Term::Var(0));
        kb.add_def(
            "InBasin",
            arrow(c(qnode_id), prop()),
            lam(
                KRole::Domain,
                c(qnode_id),
                apps(c_lvls(qnode_rec_id, vec![Level::one()]), &in_basin_args),
            ),
        )
    } else {
        kb.add_def(
            "InBasin",
            arrow(c(qnode_id), prop()),
            lam(
                KRole::Domain,
                c(qnode_id),
                apps(c(reach_id), &[q0_term.clone(), Term::Var(0)]),
            ),
        )
    };

    let open_goal_at = |q_term: Term| -> Term {
        let q_shifted = q_term
            .shift(1, 0, &mut KernelBudget::default())
            .unwrap_or_else(|_| q_term.clone());
        let pred = lam(
            KRole::Domain,
            c(qnode_id),
            apps(
                c(h.and_id),
                &[
                    apps(c(reach_id), &[q_shifted, Term::Var(0)]),
                    app(c(viable_id), Term::Var(0)),
                ],
            ),
        );
        arrow_shifted(
            apps(c(reach_id), &[q0_term.clone(), q_term]),
            apps(c(h.exists_id), &[c(qnode_id), pred]),
        )
    };
    let open_future_prop = pi(KRole::Domain, c(qnode_id), open_goal_at(Term::Var(0)));

    let init_prop = app(c(in_basin_id), q0_term.clone());
    let closed_prop = apps(c(CONST_CLOSED), &[c(qnode_id), c(trans_id), c(in_basin_id)]);
    let disjoint_prop = pi(
        KRole::Domain,
        c(qnode_id),
        arrow(
            app(c(in_basin_id), Term::Var(0)),
            arrow(app(c(viable_id), Term::Var(1)), c(h.empty_id)),
        ),
    );
    let capture_prop = apps(
        c(h.and_id),
        &[
            init_prop.clone(),
            apps(c(h.and_id), &[closed_prop.clone(), disjoint_prop.clone()]),
        ],
    );
    let thm_ty = match bundle.target_branch {
        None => apps(
            c(h.or_id),
            &[open_future_prop.clone(), capture_prop.clone()],
        ),
        Some(TargetBranch::OpenFuture) => {
            let witness_id = kb.add_def("OpenFutureWitness", prop(), open_future_prop.clone());
            c(witness_id)
        }
        Some(TargetBranch::Capture) => {
            let witness_id = kb.add_def("CaptureWitness", prop(), capture_prop.clone());
            c(witness_id)
        }
    };

    // Proof-only helper defs (`IsReachable`, `transPreservesReach`, `reachPreservesReach`)
    let add_reach_helpers = |kb: &mut KernelBuilder| -> u32 {
        let mut is_reach_args = vec![lam(KRole::Domain, c(qnode_id), prop())];
        for &r in &reachable_q0 {
            is_reach_args.push(c(if r { h.unit_prop_id } else { h.empty_id }));
        }
        is_reach_args.push(Term::Var(0));
        let is_reach_id = kb.add_def(
            "IsReachable",
            arrow(c(qnode_id), prop()),
            lam(
                KRole::Domain,
                c(qnode_id),
                apps(c_lvls(qnode_rec_id, vec![Level::one()]), &is_reach_args),
            ),
        );

        let trans_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(trans_id), &[Term::Var(1), Term::Var(0)]),
                    arrow_shifted(
                        app(c(is_reach_id), Term::Var(2)),
                        app(c(is_reach_id), Term::Var(1)),
                    ),
                ),
            ),
        );
        let mut trans_rec_args = vec![trans_motive];
        for &(u, v) in &edges {
            let dom_u = app(c(is_reach_id), c(qnode_ctors[u]));
            let minor = if reachable_q0[u] {
                lam(KRole::Premise, dom_u, c(h.unit_prop_intro_id))
            } else {
                let empty_motive = lam(
                    KRole::Domain,
                    c(h.empty_id),
                    app(c(is_reach_id), c(qnode_ctors[v])),
                );
                lam(
                    KRole::Premise,
                    dom_u,
                    apps(
                        c_lvls(h.empty_rec_id, vec![Level::Zero]),
                        &[empty_motive, Term::Var(0)],
                    ),
                )
            };
            trans_rec_args.push(minor);
        }
        trans_rec_args.extend([Term::Var(2), Term::Var(1), Term::Var(0)]);
        let trans_pres_ty = pi(
            KRole::Domain,
            c(qnode_id),
            pi(
                KRole::Domain,
                c(qnode_id),
                arrow_shifted(
                    apps(c(trans_id), &[Term::Var(1), Term::Var(0)]),
                    arrow_shifted(
                        app(c(is_reach_id), Term::Var(1)),
                        app(c(is_reach_id), Term::Var(0)),
                    ),
                ),
            ),
        );
        let trans_pres_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(trans_id), &[Term::Var(1), Term::Var(0)]),
                    apps(
                        c_lvls(trans_rec_id, prop_rec_levels(edges.len())),
                        &trans_rec_args,
                    ),
                ),
            ),
        );
        let trans_pres_id = kb.add_def("transPreservesReach", trans_pres_ty, trans_pres_proof);

        let reach_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(reach_id), &[Term::Var(1), Term::Var(0)]),
                    arrow_shifted(
                        app(c(is_reach_id), Term::Var(2)),
                        app(c(is_reach_id), Term::Var(1)),
                    ),
                ),
            ),
        );
        let minor_refl = lam(
            KRole::Domain,
            c(qnode_id),
            lam(KRole::Premise, app(c(is_reach_id), Term::Var(0)), Term::Var(0)),
        );
        let minor_step = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Domain,
                    c(qnode_id),
                    lam(
                        KRole::Premise,
                        apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                        lam(
                            KRole::Premise,
                            apps(c(reach_id), &[Term::Var(2), Term::Var(1)]),
                            lam(
                                KRole::Premise,
                                arrow_shifted(
                                    app(c(is_reach_id), Term::Var(3)),
                                    app(c(is_reach_id), Term::Var(2)),
                                ),
                                lam(
                                    KRole::Premise,
                                    app(c(is_reach_id), Term::Var(5)),
                                    app(
                                        Term::Var(1),
                                        apps(
                                            c(trans_pres_id),
                                            &[Term::Var(6), Term::Var(5), Term::Var(3), Term::Var(0)],
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let reach_pres_ty = pi(
            KRole::Domain,
            c(qnode_id),
            pi(
                KRole::Domain,
                c(qnode_id),
                arrow_shifted(
                    apps(c(reach_id), &[Term::Var(1), Term::Var(0)]),
                    arrow_shifted(
                        app(c(is_reach_id), Term::Var(1)),
                        app(c(is_reach_id), Term::Var(0)),
                    ),
                ),
            ),
        );
        let reach_pres_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(reach_id), &[Term::Var(1), Term::Var(0)]),
                    apps(
                        c(reach_rec_id),
                        &[
                            reach_motive,
                            minor_refl,
                            minor_step,
                            Term::Var(2),
                            Term::Var(1),
                            Term::Var(0),
                        ],
                    ),
                ),
            ),
        );
        kb.add_def("reachPreservesReach", reach_pres_ty, reach_pres_proof)
    };

    if open_future_holds && !explicit_basin {
        let reach_pres_id = add_reach_helpers(&mut kb);
        let q_motive = lam(KRole::Domain, c(qnode_id), open_goal_at(Term::Var(0)));
        let mut q_rec_args = vec![q_motive];
        for i in 0..n {
            let qi = c(qnode_ctors[i]);
            let hyp_reach = apps(c(reach_id), &[q0_term.clone(), qi.clone()]);
            if can_reach_viable[i] {
                let w_idx = target_viable[i].expect("target viable node");
                let mut hops: Vec<(usize, usize, usize)> = Vec::new();
                let mut cur = i;
                while cur != w_idx {
                    let (eidx, nxt) = next_hop[cur].expect("next hop");
                    hops.push((cur, nxt, eidx));
                    cur = nxt;
                }
                let mut reach_term = app(c(reach_refl_id), c(qnode_ctors[w_idx]));
                for &(u, v, eidx) in hops.iter().rev() {
                    reach_term = apps(
                        c(reach_step_id),
                        &[
                            c(qnode_ctors[u]),
                            c(qnode_ctors[v]),
                            c(qnode_ctors[w_idx]),
                            c(trans_ctor_ids[eidx]),
                            reach_term,
                        ],
                    );
                }
                let w_term = c(qnode_ctors[w_idx]);
                let viable_term = c(viable_ctor_map[&w_idx]);
                let pred = lam(
                    KRole::Domain,
                    c(qnode_id),
                    apps(
                        c(h.and_id),
                        &[
                            apps(c(reach_id), &[qi.clone(), Term::Var(0)]),
                            app(c(viable_id), Term::Var(0)),
                        ],
                    ),
                );
                let pair = apps(
                    c(h.and_intro_id),
                    &[
                        apps(c(reach_id), &[qi.clone(), w_term.clone()]),
                        app(c(viable_id), w_term.clone()),
                        reach_term,
                        viable_term,
                    ],
                );
                let witness = apps(c(h.exists_intro_id), &[c(qnode_id), pred, w_term, pair]);
                q_rec_args.push(lam(KRole::Premise, hyp_reach, witness));
            } else {
                let pred = lam(
                    KRole::Domain,
                    c(qnode_id),
                    apps(
                        c(h.and_id),
                        &[
                            apps(c(reach_id), &[qi.clone(), Term::Var(0)]),
                            app(c(viable_id), Term::Var(0)),
                        ],
                    ),
                );
                let target_exists = apps(c(h.exists_id), &[c(qnode_id), pred]);
                let empty_proof = apps(
                    c(reach_pres_id),
                    &[
                        q0_term.clone(),
                        qi.clone(),
                        Term::Var(0),
                        c(h.unit_prop_intro_id),
                    ],
                );
                let exfalso = apps(
                    c_lvls(h.empty_rec_id, vec![Level::Zero]),
                    &[
                        lam(KRole::Domain, c(h.empty_id), target_exists),
                        empty_proof,
                    ],
                );
                q_rec_args.push(lam(KRole::Premise, hyp_reach, exfalso));
            }
        }
        q_rec_args.push(Term::Var(0));

        let open_proof = lam(
            KRole::Domain,
            c(qnode_id),
            apps(c_lvls(qnode_rec_id, vec![Level::Zero]), &q_rec_args),
        );
        let thm_proof = match bundle.target_branch {
            Some(TargetBranch::OpenFuture) => open_proof,
            _ => apps(
                c(h.or_inl_id),
                &[open_future_prop, capture_prop, open_proof],
            ),
        };
        let (_, cert_bytes) = kb.encode_proof_cert(
            "thm_open_future_or_capture",
            bundle.stratum,
            thm_ty,
            thm_proof,
        )?;
        Ok(TrajectoryBuild::Cert {
            branch: "open_future",
            becoming_anchor: "ConstructiveSynthesis",
            cert_bytes,
        })
    } else if explicit_basin {
        let init_proof = c(h.unit_prop_intro_id);
        let closed_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(trans_id), &[Term::Var(1), Term::Var(0)]),
                    arrow_shifted(
                        app(c(in_basin_id), Term::Var(2)),
                        app(c(in_basin_id), Term::Var(1)),
                    ),
                ),
            ),
        );
        let mut trans_rec_args = vec![closed_motive];
        for &(u, v) in &edges {
            let dom_u = app(c(in_basin_id), c(qnode_ctors[u]));
            let minor = if basin[u] {
                lam(KRole::Premise, dom_u, c(h.unit_prop_intro_id))
            } else {
                let empty_motive = lam(
                    KRole::Domain,
                    c(h.empty_id),
                    app(c(in_basin_id), c(qnode_ctors[v])),
                );
                lam(
                    KRole::Premise,
                    dom_u,
                    apps(
                        c_lvls(h.empty_rec_id, vec![Level::Zero]),
                        &[empty_motive, Term::Var(0)],
                    ),
                )
            };
            trans_rec_args.push(minor);
        }
        trans_rec_args.extend([Term::Var(3), Term::Var(2), Term::Var(0)]);
        let closed_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    app(c(in_basin_id), Term::Var(1)),
                    lam(
                        KRole::Premise,
                        apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                        app(
                            apps(
                                c_lvls(trans_rec_id, prop_rec_levels(edges.len())),
                                &trans_rec_args,
                            ),
                            Term::Var(1),
                        ),
                    ),
                ),
            ),
        );

        let disjoint_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Premise,
                app(c(viable_id), Term::Var(0)),
                arrow(app(c(in_basin_id), Term::Var(1)), c(h.empty_id)),
            ),
        );
        let mut viable_rec_args = vec![disjoint_motive];
        for &vi in &viable_list {
            let dom_v = app(c(in_basin_id), c(qnode_ctors[vi]));
            viable_rec_args.push(lam(KRole::Premise, dom_v, Term::Var(0)));
        }
        viable_rec_args.extend([Term::Var(2), Term::Var(0)]);
        let disjoint_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Premise,
                app(c(in_basin_id), Term::Var(0)),
                lam(
                    KRole::Premise,
                    app(c(viable_id), Term::Var(1)),
                    app(
                        apps(
                            c_lvls(viable_rec_id, prop_rec_levels(viable_list.len())),
                            &viable_rec_args,
                        ),
                        Term::Var(1),
                    ),
                ),
            ),
        );

        let right_conj = apps(c(h.and_id), &[closed_prop.clone(), disjoint_prop.clone()]);
        let right_proof = apps(
            c(h.and_intro_id),
            &[closed_prop, disjoint_prop, closed_proof, disjoint_proof],
        );
        let capture_proof = apps(
            c(h.and_intro_id),
            &[init_prop, right_conj, init_proof, right_proof],
        );
        let thm_proof = match bundle.target_branch {
            Some(TargetBranch::Capture) => capture_proof,
            _ => apps(
                c(h.or_inr_id),
                &[open_future_prop, capture_prop, capture_proof],
            ),
        };
        let (_, cert_bytes) = kb.encode_proof_cert(
            "thm_open_future_or_capture",
            bundle.stratum,
            thm_ty,
            thm_proof,
        )?;
        Ok(TrajectoryBuild::Cert {
            branch: "post_fixed_capture",
            becoming_anchor: "Becoming.Kernel.Modal",
            cert_bytes,
        })
    } else {
        // Implicit capture (`InBasin := fun q => Reach q0 q`).
        let reach_pres_id = add_reach_helpers(&mut kb);
        let append_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(reach_id), &[Term::Var(1), Term::Var(0)]),
                    pi(
                        KRole::Domain,
                        c(qnode_id),
                        arrow(
                            apps(c(trans_id), &[Term::Var(2), Term::Var(0)]),
                            apps(c(reach_id), &[Term::Var(4), Term::Var(1)]),
                        ),
                    ),
                ),
            ),
        );
        let append_minor_refl = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    apps(c(trans_id), &[Term::Var(1), Term::Var(0)]),
                    apps(
                        c(reach_step_id),
                        &[
                            Term::Var(2),
                            Term::Var(1),
                            Term::Var(1),
                            Term::Var(0),
                            app(c(reach_refl_id), Term::Var(1)),
                        ],
                    ),
                ),
            ),
        );
        let append_minor_step = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Domain,
                    c(qnode_id),
                    lam(
                        KRole::Premise,
                        apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                        lam(
                            KRole::Premise,
                            apps(c(reach_id), &[Term::Var(2), Term::Var(1)]),
                            lam(
                                KRole::Premise,
                                pi(
                                    KRole::Domain,
                                    c(qnode_id),
                                    arrow(
                                        apps(c(trans_id), &[Term::Var(3), Term::Var(0)]),
                                        apps(c(reach_id), &[Term::Var(5), Term::Var(1)]),
                                    ),
                                ),
                                lam(
                                    KRole::Domain,
                                    c(qnode_id),
                                    lam(
                                        KRole::Premise,
                                        apps(c(trans_id), &[Term::Var(4), Term::Var(0)]),
                                        apps(
                                            c(reach_step_id),
                                            &[
                                                Term::Var(7),
                                                Term::Var(6),
                                                Term::Var(1),
                                                Term::Var(4),
                                                apps(Term::Var(2), &[Term::Var(1), Term::Var(0)]),
                                            ],
                                        ),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let reach_append_ty = pi(
            KRole::Domain,
            c(qnode_id),
            pi(
                KRole::Domain,
                c(qnode_id),
                pi(
                    KRole::Domain,
                    c(qnode_id),
                    arrow(
                        apps(c(reach_id), &[Term::Var(2), Term::Var(1)]),
                        arrow(
                            apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                            apps(c(reach_id), &[Term::Var(4), Term::Var(2)]),
                        ),
                    ),
                ),
            ),
        );
        let reach_append_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Domain,
                    c(qnode_id),
                    lam(
                        KRole::Premise,
                        apps(c(reach_id), &[Term::Var(2), Term::Var(1)]),
                        lam(
                            KRole::Premise,
                            apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                            apps(
                                apps(
                                    c(reach_rec_id),
                                    &[
                                        append_motive,
                                        append_minor_refl,
                                        append_minor_step,
                                        Term::Var(4),
                                        Term::Var(3),
                                        Term::Var(1),
                                    ],
                                ),
                                &[Term::Var(2), Term::Var(0)],
                            ),
                        ),
                    ),
                ),
            ),
        );
        let reach_append_id = kb.add_def("reachAppend", reach_append_ty, reach_append_proof);

        let init_proof = app(c(reach_refl_id), q0_term.clone());
        let closed_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Domain,
                c(qnode_id),
                lam(
                    KRole::Premise,
                    app(c(in_basin_id), Term::Var(1)),
                    lam(
                        KRole::Premise,
                        apps(c(trans_id), &[Term::Var(2), Term::Var(1)]),
                        apps(
                            c(reach_append_id),
                            &[q0_term.clone(), Term::Var(3), Term::Var(2), Term::Var(1), Term::Var(0)],
                        ),
                    ),
                ),
            ),
        );

        let disjoint_motive = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Premise,
                app(c(viable_id), Term::Var(0)),
                arrow(app(c(in_basin_id), Term::Var(1)), c(h.empty_id)),
            ),
        );
        let mut viable_rec_args = vec![disjoint_motive];
        for &vi in &viable_list {
            let dom_v = app(c(in_basin_id), c(qnode_ctors[vi]));
            viable_rec_args.push(lam(
                KRole::Premise,
                dom_v,
                apps(
                    c(reach_pres_id),
                    &[
                        q0_term.clone(),
                        c(qnode_ctors[vi]),
                        Term::Var(0),
                        c(h.unit_prop_intro_id),
                    ],
                ),
            ));
        }
        viable_rec_args.extend([Term::Var(2), Term::Var(0)]);
        let disjoint_proof = lam(
            KRole::Domain,
            c(qnode_id),
            lam(
                KRole::Premise,
                app(c(in_basin_id), Term::Var(0)),
                lam(
                    KRole::Premise,
                    app(c(viable_id), Term::Var(1)),
                    app(
                        apps(
                            c_lvls(viable_rec_id, prop_rec_levels(viable_list.len())),
                            &viable_rec_args,
                        ),
                        Term::Var(1),
                    ),
                ),
            ),
        );

        let right_conj = apps(c(h.and_id), &[closed_prop.clone(), disjoint_prop.clone()]);
        let right_proof = apps(
            c(h.and_intro_id),
            &[closed_prop, disjoint_prop, closed_proof, disjoint_proof],
        );
        let capture_proof = apps(
            c(h.and_intro_id),
            &[init_prop, right_conj, init_proof, right_proof],
        );
        let thm_proof = match bundle.target_branch {
            Some(TargetBranch::Capture) => capture_proof,
            _ => apps(
                c(h.or_inr_id),
                &[open_future_prop, capture_prop, capture_proof],
            ),
        };
        let (_, cert_bytes) = kb.encode_proof_cert(
            "thm_open_future_or_capture",
            bundle.stratum,
            thm_ty,
            thm_proof,
        )?;
        Ok(TrajectoryBuild::Cert {
            branch: "post_fixed_capture",
            becoming_anchor: "Becoming.Kernel.Modal",
            cert_bytes,
        })
    }
}

pub(super) fn prove_open_future_or_capture(
    bundle: &ParsedBundle,
    raw_val: &Value,
) -> Result<TrajectoryOutcome, VerifyErr> {
    match build_open_future_or_capture_cert(bundle)? {
        TrajectoryBuild::Rejected(msg) => Ok(TrajectoryOutcome::Rejected(msg)),
        TrajectoryBuild::Cert {
            branch,
            becoming_anchor,
            cert_bytes,
        } => {
            let goal_plan =
                resolve_goal_bytes(bundle, raw_val, Op14TheoremKind::OpenFutureOrCapture)?;
            let vt = verify_cert_against_goal_bytes(
                "thm_open_future_or_capture",
                branch,
                becoming_anchor,
                bundle.stratum,
                cert_bytes,
                &goal_plan,
                bundle.emit_goal_dcert,
                bundle.export_lean,
            )?;
            Ok(TrajectoryOutcome::Verified(vt))
        }
    }
}

