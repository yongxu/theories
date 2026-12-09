use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{
    encode_dcert, CertBundle, CtorInput,
    DeclInput, InductiveInput, KernelBudget, Level, RoleSlot as KRole, Sha256, Term,
    Totality,
};

use crate::ir::{Diagnostic, Stratum};
use crate::json::Value;
use crate::lower_ucic::{
    CONST_CLOSED, CONST_EQ,
};

use super::*;

// ---------------------------------------------------------------------------
// Independent Proof-Agnostic Goal Lowering (`Situation JSON` -> `"DCERT\x01"`)
// ---------------------------------------------------------------------------

pub(super) fn extract_goal_bundle_root(situation: &Value) -> Result<(&Value, Stratum), Diagnostic> {
    if situation.as_object().is_none() {
        return Err(syntax("Op 14 situation must be a JSON object"));
    }
    let bundle = match situation.get("bundle") {
        None => situation,
        Some(b @ Value::Object(_)) => b,
        Some(_) => return Err(syntax("`bundle` must be a JSON object")),
    };
    check_schema_version(bundle)?;
    let top_stratum = bundle
        .str("stratum")
        .and_then(parse_stratum)
        .ok_or_else(|| syntax("`stratum` must be one of S1/S2/S3/U"))?;
    let mut effective_stratum = top_stratum;
    if let Some(steps_val) = bundle.get("steps") {
        if !matches!(steps_val, Value::Null) {
            let arr = steps_val
                .as_array()
                .ok_or_else(|| syntax("`steps` must be an array"))?;
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`steps[{i}]` must be an object")));
                }
                let s_stratum = match item.get("stratum") {
                    None | Some(Value::Null) => top_stratum,
                    Some(Value::String(s)) => parse_stratum(s).ok_or_else(|| {
                        syntax(format!("`steps[{i}].stratum` must be S1/S2/S3/U"))
                    })?,
                    Some(_) => {
                        return Err(syntax(format!("`steps[{i}].stratum` must be a string")))
                    }
                };
                effective_stratum = join_strata(effective_stratum, s_stratum);
            }
        }
    }
    if matches!(effective_stratum, Stratum::S3 | Stratum::U) {
        return Err(Diagnostic::err(
            "E-CGG-FW2-TAINT",
            format!(
                "Stratum {} situation cannot enter independent logical goal bundle",
                effective_stratum.as_str()
            ),
        ));
    }
    Ok((bundle, effective_stratum))
}

pub(super) fn raw_goal_loci_ids(bundle: &Value) -> Result<Vec<String>, Diagnostic> {
    let mut ids = Vec::new();
    match bundle.get("loci") {
        None | Some(Value::Null) => Ok(ids),
        Some(Value::Array(arr)) => {
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`loci[{i}]` must be an object")));
                }
                let id = item
                    .str("id")
                    .or_else(|| item.str("locus_id"))
                    .ok_or_else(|| syntax(format!("`loci[{i}].id` must be a string")))?;
                if id.is_empty() {
                    return Err(syntax(format!("`loci[{i}].id` must be non-empty")));
                }
                ids.push(String::from(id));
            }
            Ok(ids)
        }
        Some(_) => Err(syntax("`loci` must be an array")),
    }
}

pub(super) fn raw_goal_preconditions_hold(bundle: &Value) -> Result<bool, Diagnostic> {
    if let Some(steps_val) = bundle.get("steps") {
        if !matches!(steps_val, Value::Null) {
            let arr = steps_val
                .as_array()
                .ok_or_else(|| syntax("`steps` must be an array"))?;
            if arr.is_empty() {
                return Err(syntax(
                    "`steps` must be non-empty when present (1 <= steps.len() <= 64)",
                ));
            }
            let mut all_hold = true;
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`steps[{i}]` must be an object")));
                }
                match item.get("preconditions_hold") {
                    None | Some(Value::Null) => {}
                    Some(Value::Bool(b)) => {
                        if !*b {
                            all_hold = false;
                        }
                    }
                    Some(_) => {
                        return Err(syntax(format!(
                            "`steps[{i}].preconditions_hold` must be a boolean"
                        )))
                    }
                }
            }
            return Ok(all_hold);
        }
    }
    match bundle.get("unfolding_step") {
        None | Some(Value::Null) => Ok(true),
        Some(s @ Value::Object(_)) => match s.get("preconditions_hold") {
            None | Some(Value::Null) => Ok(true),
            Some(Value::Bool(b)) => Ok(*b),
            Some(_) => Err(syntax("`unfolding_step.preconditions_hold` must be a boolean")),
        },
        Some(_) => Err(syntax("`unfolding_step` must be an object")),
    }
}

pub(super) fn collect_step_locus_universe(
    loci_ids: &[String],
    support_flows: &SupportFlowTable,
) -> Result<(usize, BTreeMap<String, usize>), Diagnostic> {
    if support_flows.is_empty() {
        return Ok((loci_ids.len().max(1), BTreeMap::new()));
    }
    let mut names: Vec<String> = Vec::new();
    let mut idx: BTreeMap<String, usize> = BTreeMap::new();
    let mut add = |name: &str| {
        if !name.is_empty() && !idx.contains_key(name) {
            let k = names.len();
            names.push(String::from(name));
            idx.insert(String::from(name), k);
        }
    };
    for id in loci_ids {
        add(id);
    }
    for f in &support_flows.flows {
        add(&f.locus);
    }
    drop(add);
    if names.is_empty() {
        names.push(String::from("_locus_0"));
        idx.insert(String::from("_locus_0"), 0);
    }
    if names.len() > MAX_CGG_UNFOLDING_NODES {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("step loci + support_flows exceed {MAX_CGG_UNFOLDING_NODES}"),
        ));
    }
    Ok((names.len(), idx))
}

pub(super) struct StepFlowVocab {
    pub(super) unat: UNatHelpers,
    pub(super) flow_id: u32,
    pub(super) flow_ctors: Vec<u32>,
    pub(super) flow_rec_id: u32,
    pub(super) reserve_flow_id: u32,
    pub(super) supply_flow_id: u32,
    pub(super) draw_flow_id: u32,
    pub(super) floor_flow_id: u32,
    pub(super) flow_budget_holds_id: u32,
}

pub(super) struct StepSharedVocab {
    pub(super) s_pre: u32,
    pub(super) s_post: u32,
    pub(super) pre_check_id: u32,
    pub(super) pre_hold_id: u32,
    pub(super) step_guard_id: u32,
    pub(super) step_witness_id: u32,
    pub(super) step_witness_mk_id: u32,
    pub(super) flows: Option<StepFlowVocab>,
}

pub(super) fn add_step_shared_vocab(
    kb: &mut KernelBuilder,
    h: &CoreHelpers,
    loci_ids: &[String],
    preconditions_hold: bool,
    support_flows: &SupportFlowTable,
) -> Result<StepSharedVocab, Diagnostic> {
    let (locus_count, locus_idx) = collect_step_locus_universe(loci_ids, support_flows)?;
    let locus_ctors: Vec<String> = (0..locus_count).map(|i| format!("L_{i}")).collect();
    let locus_refs: Vec<&str> = locus_ctors.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, _) = kb.add_enum("ULocus", &locus_refs);

    let (state_tag_id, state_ctors, _) = kb.add_enum("StateTag", &["s_pre", "s_post"]);
    let s_pre = state_ctors[0];
    let s_post = state_ctors[1];

    let pre_check_id = kb.add_def(
        "preCheck",
        c(h.ubool_id),
        c(if preconditions_hold {
            h.btrue_id
        } else {
            h.bfalse_id
        }),
    );
    let pre_hold_id = kb.add_def(
        "PreHold",
        prop(),
        apps(
            c_lvls(CONST_EQ, vec![Level::one()]),
            &[c(h.ubool_id), c(h.btrue_id), c(pre_check_id)],
        ),
    );
    let step_guard_id = kb.add_def(
        "stepGuard",
        arrow(c(h.ubool_id), prop()),
        lam(
            KRole::Domain,
            c(h.ubool_id),
            apps(
                c_lvls(h.ubool_rec_id, vec![Level::one()]),
                &[
                    lam(KRole::Domain, c(h.ubool_id), prop()),
                    c(h.unit_prop_id),
                    c(h.empty_id),
                    Term::Var(0),
                ],
            ),
        ),
    );

    let step_witness_id = kb.alloc_id();
    let step_witness_mk_id = kb.alloc_id();
    let step_witness_rec_id = kb.alloc_id();
    kb.decls.push(DeclInput::Inductive(InductiveInput {
        id: step_witness_id,
        name: String::from("StepWitness"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 0,
        mutual_count: 1,
        ty: arrow(c(h.ubool_id), arrow(c(state_tag_id), arrow(c(state_tag_id), prop()))),
        ctors: vec![CtorInput {
            id: step_witness_mk_id,
            name: String::from("StepWitness.mk"),
            ty: apps(c(step_witness_id), &[c(h.btrue_id), c(s_pre), c(s_post)]),
        }],
        rec_id: step_witness_rec_id,
        rec_name: String::from("StepWitness.rec"),
        level_constraints: Vec::new(),
    }));

    let flows = if support_flows.is_empty() {
        None
    } else {
        let unat = kb.add_unat_helpers(h);
        let m = support_flows.flows.len();
        let flow_labels: Vec<String> = (0..m).map(|i| format!("F_{i}")).collect();
        let flow_refs: Vec<&str> = flow_labels.iter().map(|s| s.as_str()).collect();
        let (flow_id, flow_ctors, flow_rec_id) = kb.add_enum("FlowIdx", &flow_refs);

        let _common_den_id = kb.add_def(
            "commonDenom",
            c(unat.unat_id),
            unat.lit(support_flows.common_den),
        );

        let mut fl_args = vec![lam(KRole::Domain, c(flow_id), c(ulocus_id))];
        for f in &support_flows.flows {
            let lidx = locus_idx[&f.locus];
            fl_args.push(c(ulocus_ctors[lidx]));
        }
        fl_args.push(Term::Var(0));
        let _flow_locus_id = kb.add_def(
            "flowLocus",
            arrow(c(flow_id), c(ulocus_id)),
            lam(
                KRole::Domain,
                c(flow_id),
                apps(c_lvls(flow_rec_id, vec![Level::one()]), &fl_args),
            ),
        );

        let add_nat_table = |kb: &mut KernelBuilder, name: &str, vals: Vec<u64>| -> u32 {
            let mut args = vec![lam(KRole::Domain, c(flow_id), c(unat.unat_id))];
            for v in vals {
                args.push(unat.lit(v));
            }
            args.push(Term::Var(0));
            kb.add_def(
                name,
                arrow(c(flow_id), c(unat.unat_id)),
                lam(
                    KRole::Domain,
                    c(flow_id),
                    apps(c_lvls(flow_rec_id, vec![Level::one()]), &args),
                ),
            )
        };

        let reserve_flow_id = add_nat_table(
            kb,
            "reserveFlow",
            support_flows.flows.iter().map(|f| f.reserve_before).collect(),
        );
        let supply_flow_id = add_nat_table(
            kb,
            "supplyFlow",
            support_flows.flows.iter().map(|f| f.supply).collect(),
        );
        let draw_flow_id = add_nat_table(
            kb,
            "drawFlow",
            support_flows.flows.iter().map(|f| f.draw).collect(),
        );
        let floor_flow_id = add_nat_table(
            kb,
            "floorFlow",
            support_flows.flows.iter().map(|f| f.floor).collect(),
        );

        let flow_budget_holds_id = kb.add_def(
            "FlowBudgetHolds",
            prop(),
            pi(
                KRole::Domain,
                c(flow_id),
                apps(
                    c(unat.le_id),
                    &[
                        apps(
                            c(unat.add_id),
                            &[
                                app(c(draw_flow_id), Term::Var(0)),
                                app(c(floor_flow_id), Term::Var(0)),
                            ],
                        ),
                        apps(
                            c(unat.add_id),
                            &[
                                app(c(reserve_flow_id), Term::Var(0)),
                                app(c(supply_flow_id), Term::Var(0)),
                            ],
                        ),
                    ],
                ),
            ),
        );

        Some(StepFlowVocab {
            unat,
            flow_id,
            flow_ctors,
            flow_rec_id,
            reserve_flow_id,
            supply_flow_id,
            draw_flow_id,
            floor_flow_id,
            flow_budget_holds_id,
        })
    };

    Ok(StepSharedVocab {
        s_pre,
        s_post,
        pre_check_id,
        pre_hold_id,
        step_guard_id,
        step_witness_id,
        step_witness_mk_id,
        flows,
    })
}

pub(super) fn step_transport_ty(h: &CoreHelpers, v: &StepSharedVocab) -> Term {
    pi(
        KRole::Domain,
        c(h.ubool_id),
        pi(
            KRole::Premise,
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(h.ubool_id), c(h.btrue_id), Term::Var(0)],
            ),
            apps(c(v.step_witness_id), &[Term::Var(1), c(v.s_pre), c(v.s_post)]),
        ),
    )
}

pub(super) fn step_theorem_ty(
    h: &CoreHelpers,
    v: &StepSharedVocab,
    preconditions_hold: bool,
    all_flows_ok: bool,
) -> Term {
    match &v.flows {
        None => {
            if preconditions_hold {
                apps(c(h.and_id), &[c(v.pre_hold_id), step_transport_ty(h, v)])
            } else {
                arrow(c(v.pre_hold_id), c(h.empty_id))
            }
        }
        Some(fv) => {
            if !all_flows_ok {
                arrow(c(fv.flow_budget_holds_id), c(h.empty_id))
            } else if preconditions_hold {
                let rhs = apps(
                    c(h.and_id),
                    &[c(fv.flow_budget_holds_id), step_transport_ty(h, v)],
                );
                apps(c(h.and_id), &[c(v.pre_hold_id), rhs])
            } else {
                arrow(c(v.pre_hold_id), c(h.empty_id))
            }
        }
    }
}

pub(super) struct RawGoalLocusSpec {
    pub(super) names: Vec<String>,
    pub(super) mut_set: Vec<bool>,
    pub(super) obs_idx: usize,
    pub(super) seed_indices: Vec<usize>,
    pub(super) direct_edges: Vec<(usize, usize)>,
    pub(super) has_disturbance: bool,
    pub(super) dist_tgt_idx: usize,
    pub(super) fiber_table: Option<(FiberTableSpec, FiberTableOutcome, usize)>,
}

pub(super) fn select_fiber_table<'a, T>(
    couplings: &'a [T],
    get_table: impl Fn(&'a T) -> Option<&'a FiberTableSpec>,
    get_tgt_idx: impl Fn(&'a T) -> usize,
    get_has_disturbance: impl Fn(&'a T) -> bool,
) -> Option<(&'a FiberTableSpec, FiberTableOutcome, usize)> {
    let any_disturbed = couplings.iter().any(|c| get_has_disturbance(c));
    let mut best: Option<(&'a FiberTableSpec, FiberTableOutcome, usize, u8)> = None;
    for c in couplings {
        if let Some(ft) = get_table(c) {
            let outcome = ft.classify();
            let prio = match outcome {
                FiberTableOutcome::DynamicFiberSplit { .. } => 3,
                FiberTableOutcome::StaticCollision { .. } => 2,
                FiberTableOutcome::StepDisturbed { .. } => 1,
                FiberTableOutcome::Clean => 0,
            };
            if best.as_ref().map_or(true, |b| prio > b.3) {
                best = Some((ft, outcome, get_tgt_idx(c), prio));
            }
        }
    }
    match best {
        Some((ft, outcome, tgt, _)) => {
            if outcome == FiberTableOutcome::Clean && any_disturbed {
                None
            } else {
                Some((ft, outcome, tgt))
            }
        }
        None => None,
    }
}

pub(super) fn raw_goal_locus_spec(bundle: &Value) -> Result<RawGoalLocusSpec, Diagnostic> {
    let mut names: Vec<String> = Vec::new();
    let mut index: BTreeMap<String, usize> = BTreeMap::new();
    let mut push_name = |name: &str| {
        if !name.is_empty() && !index.contains_key(name) {
            let idx = names.len();
            names.push(String::from(name));
            index.insert(String::from(name), idx);
        }
    };

    let mut locus_ids: Vec<String> = Vec::new();
    if let Some(v) = bundle.get("loci") {
        if !matches!(v, Value::Null) {
            let arr = v
                .as_array()
                .ok_or_else(|| syntax("`loci` must be an array"))?;
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`loci[{i}]` must be an object")));
                }
                let id = item
                    .str("id")
                    .or_else(|| item.str("locus_id"))
                    .ok_or_else(|| syntax(format!("`loci[{i}].id` must be a string")))?;
                if id.is_empty() {
                    return Err(syntax(format!("`loci[{i}].id` must be non-empty")));
                }
                locus_ids.push(String::from(id));
            }
        }
    }

    let step_obj = match bundle.get("unfolding_step") {
        None | Some(Value::Null) => None,
        Some(s @ Value::Object(_)) => Some(s),
        Some(_) => return Err(syntax("`unfolding_step` must be an object")),
    };

    let mut couplings_raw: Vec<(String, String, bool, Option<FiberTableSpec>)> = Vec::new();
    if let Some(v) = bundle.get("couplings") {
        if !matches!(v, Value::Null) {
            let arr = v
                .as_array()
                .ok_or_else(|| syntax("`couplings` must be an array"))?;
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`couplings[{i}]` must be an object")));
                }
                let obs = item
                    .str("observer")
                    .or_else(|| item.str("observer_locus"))
                    .ok_or_else(|| syntax(format!("`couplings[{i}].observer` must be a string")))?;
                let tgt = item
                    .str("observed")
                    .or_else(|| item.str("observed_locus"))
                    .ok_or_else(|| syntax(format!("`couplings[{i}].observed` must be a string")))?;
                if obs.is_empty() || tgt.is_empty() {
                    return Err(syntax(format!(
                        "`couplings[{i}]` observer and observed must be non-empty"
                    )));
                }
                let mut dummy_unmapped = Vec::new();
                let dist_len = parse_kv_pairs_or_object(
                    item.get("disturbance"),
                    &format!("couplings[{i}].disturbance"),
                    &mut dummy_unmapped,
                )?;
                let fiber_table = parse_coupling_fiber_table(
                    item,
                    &format!("couplings[{i}]"),
                    step_obj,
                    bundle,
                    dist_len > 0,
                    &mut dummy_unmapped,
                )?;
                let step_moved = fiber_table
                    .as_ref()
                    .is_some_and(|ft| ft.post_step.iter().enumerate().any(|(s, &nxt)| nxt != s));
                couplings_raw.push((
                    String::from(obs),
                    String::from(tgt),
                    dist_len > 0 || step_moved,
                    fiber_table,
                ));
            }
        }
    }

    if let Some(steps_val) = bundle.get("steps") {
        if !matches!(steps_val, Value::Null) {
            let arr = steps_val
                .as_array()
                .ok_or_else(|| syntax("`steps` must be an array"))?;
            if arr.is_empty() {
                return Err(syntax(
                    "`steps` must be non-empty when present (1 <= steps.len() <= 64)",
                ));
            }
            let top_default_obs = match step_obj {
                None => couplings_raw
                    .first()
                    .map(|c| c.1.clone())
                    .unwrap_or_else(|| String::from("_obs_locus")),
                Some(s) => match s.get("observed_locus") {
                    None | Some(Value::Null) => couplings_raw
                        .first()
                        .map(|c| c.1.clone())
                        .unwrap_or_else(|| String::from("_obs_locus")),
                    Some(Value::String(ol)) if !ol.is_empty() => ol.clone(),
                    Some(Value::String(_)) => {
                        return Err(syntax("`unfolding_step.observed_locus` must be non-empty"))
                    }
                    Some(_) => {
                        return Err(syntax("`unfolding_step.observed_locus` must be a string"))
                    }
                },
            };

            struct RawStepSpec {
                mutated_loci: Vec<String>,
                observed_locus: String,
                coupled_loci: Vec<String>,
                causal_edges: Vec<(String, String)>,
                couplings: Vec<(String, String, bool, Option<FiberTableSpec>)>,
            }

            let mut parsed_steps = Vec::with_capacity(arr.len());
            for (i, item) in arr.iter().enumerate() {
                if item.as_object().is_none() {
                    return Err(syntax(format!("`steps[{i}]` must be an object")));
                }
                let mut dummy_unmapped = Vec::new();
                let s_couplings = match item.get("couplings") {
                    None | Some(Value::Null) => couplings_raw.clone(),
                    Some(cv) => parse_couplings_array(
                        Some(cv),
                        &format!("steps[{i}].couplings"),
                        Some(item),
                        bundle,
                        &mut dummy_unmapped,
                    )?
                    .into_iter()
                    .map(|c| (c.observer, c.observed, c.has_disturbance, c.fiber_table))
                    .collect(),
                };
                let s_mutated = parse_string_list(item, "mutated_loci")?;
                let s_observed = match item.get("observed_locus") {
                    None | Some(Value::Null) => {
                        if let Some(c0) = s_couplings.first() {
                            c0.1.clone()
                        } else {
                            top_default_obs.clone()
                        }
                    }
                    Some(Value::String(ol)) if !ol.is_empty() => ol.clone(),
                    Some(Value::String(_)) => {
                        return Err(syntax(format!("`steps[{i}].observed_locus` must be non-empty")))
                    }
                    Some(_) => {
                        return Err(syntax(format!("`steps[{i}].observed_locus` must be a string")))
                    }
                };
                let s_coupled = parse_string_list(item, "coupled_loci")?;
                let s_edges = parse_causal_edges_array(
                    item.get("causal_edges"),
                    &format!("steps[{i}].causal_edges"),
                    &mut dummy_unmapped,
                )?;
                parsed_steps.push(RawStepSpec {
                    mutated_loci: s_mutated,
                    observed_locus: s_observed,
                    coupled_loci: s_coupled,
                    causal_edges: s_edges,
                    couplings: s_couplings,
                });
            }

            for id in &locus_ids {
                push_name(id);
            }
            for (o, t, _, _) in &couplings_raw {
                push_name(o);
                push_name(t);
            }
            for ps in &parsed_steps {
                for m in &ps.mutated_loci {
                    push_name(m);
                }
                push_name(&ps.observed_locus);
                for (o, t, _, _) in &ps.couplings {
                    push_name(o);
                    push_name(t);
                }
                for cl in &ps.coupled_loci {
                    push_name(cl);
                }
                for (u, v) in &ps.causal_edges {
                    push_name(u);
                    push_name(v);
                }
            }
            drop(push_name);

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

            let last = parsed_steps.last().expect("non-empty steps");
            let n = names.len();
            let mut mut_set = vec![false; n];
            for m in &last.mutated_loci {
                if let Some(&idx) = index.get(m) {
                    mut_set[idx] = true;
                }
            }
            let obs_idx = index[&last.observed_locus];
            let mut seed_indices = Vec::with_capacity(last.coupled_loci.len());
            for cl in &last.coupled_loci {
                if let Some(&idx) = index.get(cl) {
                    seed_indices.push(idx);
                }
            }
            let mut direct_edges = Vec::new();
            for (u, v) in &last.causal_edges {
                if let (Some(&ui), Some(&vi)) = (index.get(u), index.get(v)) {
                    direct_edges.push((ui, vi));
                }
            }
            for (o, t, has_dist, _) in &last.couplings {
                if *has_dist {
                    if let (Some(&oi), Some(&di)) = (index.get(o), index.get(t)) {
                        direct_edges.push((oi, di));
                        direct_edges.push((di, oi));
                    }
                }
            }

            let dist_step = parsed_steps
                .iter()
                .rev()
                .find(|ps| ps.couplings.iter().any(|c| c.2))
                .unwrap_or(last);
            let disturbed = dist_step.couplings.iter().find(|c| c.2);
            let has_disturbance = disturbed.is_some();
            let dist_tgt_idx = disturbed
                .and_then(|c| index.get(&c.1).copied())
                .or_else(|| dist_step.couplings.first().and_then(|c| index.get(&c.1).copied()))
                .unwrap_or(0);
            let fiber_table = select_fiber_table(
                &dist_step.couplings,
                |c| c.3.as_ref(),
                |c| index.get(&c.1).copied().unwrap_or(0),
                |c| c.2,
            )
            .map(|(ft, outcome, tgt)| (ft.clone(), outcome, tgt));

            return Ok(RawGoalLocusSpec {
                names,
                mut_set,
                obs_idx,
                seed_indices,
                direct_edges,
                has_disturbance,
                dist_tgt_idx,
                fiber_table,
            });
        }
    }
    let mutated_loci = match step_obj {
        Some(s) => parse_string_list(s, "mutated_loci")?,
        None => Vec::new(),
    };
    let observed_locus = match step_obj.and_then(|s| s.get("observed_locus")) {
        None | Some(Value::Null) => couplings_raw
            .first()
            .map(|c| c.1.clone())
            .unwrap_or_else(|| String::from("_obs_locus")),
        Some(Value::String(ol)) => {
            if ol.is_empty() {
                return Err(syntax("`unfolding_step.observed_locus` must be non-empty"));
            }
            ol.clone()
        }
        Some(_) => return Err(syntax("`unfolding_step.observed_locus` must be a string")),
    };
    let coupled_loci = match step_obj {
        Some(s) => parse_string_list(s, "coupled_loci")?,
        None => Vec::new(),
    };
    let mut causal_edges: Vec<(String, String)> = Vec::new();
    if let Some(ce) = step_obj.and_then(|s| s.get("causal_edges")) {
        if !matches!(ce, Value::Null) {
            let arr = ce
                .as_array()
                .ok_or_else(|| syntax("`unfolding_step.causal_edges` must be an array"))?;
            for (i, edge) in arr.iter().enumerate() {
                let pair = edge.as_array().ok_or_else(|| {
                    syntax(format!("`unfolding_step.causal_edges[{i}]` must be [src, dst]"))
                })?;
                if pair.len() != 2 {
                    return Err(syntax(format!(
                        "`unfolding_step.causal_edges[{i}]` must have length 2"
                    )));
                }
                let u = pair[0].as_str().ok_or_else(|| {
                    syntax(format!("`unfolding_step.causal_edges[{i}][0]` must be string"))
                })?;
                let v = pair[1].as_str().ok_or_else(|| {
                    syntax(format!("`unfolding_step.causal_edges[{i}][1]` must be string"))
                })?;
                causal_edges.push((String::from(u), String::from(v)));
            }
        }
    }

    for id in &locus_ids {
        push_name(id);
    }
    for m in &mutated_loci {
        push_name(m);
    }
    push_name(&observed_locus);
    for (o, t, _, _) in &couplings_raw {
        push_name(o);
        push_name(t);
    }
    for cl in &coupled_loci {
        push_name(cl);
    }
    for (u, v) in &causal_edges {
        push_name(u);
        push_name(v);
    }
    drop(push_name);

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

    let n = names.len();
    let mut mut_set = vec![false; n];
    for m in &mutated_loci {
        if let Some(&idx) = index.get(m) {
            mut_set[idx] = true;
        }
    }
    let obs_idx = index[&observed_locus];

    let mut seed_indices = Vec::with_capacity(coupled_loci.len());
    for cl in &coupled_loci {
        if let Some(&idx) = index.get(cl) {
            seed_indices.push(idx);
        }
    }
    let mut direct_edges = Vec::new();
    for (u, v) in &causal_edges {
        if let (Some(&ui), Some(&vi)) = (index.get(u), index.get(v)) {
            direct_edges.push((ui, vi));
        }
    }
    for (o, t, has_dist, _) in &couplings_raw {
        if *has_dist {
            if let (Some(&oi), Some(&di)) = (index.get(o), index.get(t)) {
                direct_edges.push((oi, di));
                direct_edges.push((di, oi));
            }
        }
    }

    let disturbed = couplings_raw.iter().find(|c| c.2);
    let has_disturbance = disturbed.is_some();
    let dist_tgt_idx = disturbed
        .and_then(|c| index.get(&c.1).copied())
        .or_else(|| couplings_raw.first().and_then(|c| index.get(&c.1).copied()))
        .unwrap_or(0);

    let fiber_table = select_fiber_table(
        &couplings_raw,
        |c| c.3.as_ref(),
        |c| index.get(&c.1).copied().unwrap_or(0),
        |c| c.2,
    )
    .map(|(ft, outcome, tgt)| (ft.clone(), outcome, tgt));

    Ok(RawGoalLocusSpec {
        names,
        mut_set,
        obs_idx,
        seed_indices,
        direct_edges,
        has_disturbance,
        dist_tgt_idx,
        fiber_table,
    })
}

pub(super) fn encode_goal_bundle(
    mut kb: KernelBuilder,
    name: &str,
    stratum: Stratum,
    ty: Term,
) -> Result<Vec<u8>, Diagnostic> {
    if kb.next_id >= GOAL_ROOT_ID {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("goal declaration count exceeded GOAL_ROOT_ID ({GOAL_ROOT_ID})"),
        ));
    }
    let eff = target_taint_effect(stratum);
    kb.decls.push(DeclInput::Thm {
        id: GOAL_ROOT_ID,
        name: String::from(name),
        level_params: 0,
        eff_params: 0,
        declared_eff: eff,
        totality: Totality::Total,
        ty,
        proof: Term::prop(),
        level_constraints: Vec::new(),
    });
    let mut budget = KernelBudget::default();
    encode_dcert(
        &CertBundle {
            root_id: GOAL_ROOT_ID,
            decls: kb.decls,
        },
        &mut budget,
    )
    .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode goal failed: {e:?}")))
}

pub(super) fn build_goal_unfolding_step(bundle: &Value, stratum: Stratum) -> Result<Vec<u8>, Diagnostic> {
    let loci_ids = raw_goal_loci_ids(bundle)?;
    let preconditions_hold = raw_goal_preconditions_hold(bundle)?;
    let step_obj = match bundle.get("unfolding_step") {
        None | Some(Value::Null) => None,
        Some(s @ Value::Object(_)) => Some(s),
        Some(_) => return Err(syntax("`unfolding_step` must be an object")),
    };
    let mut dummy_unmapped = Vec::new();
    let support_flows = parse_support_flows(bundle, step_obj, &mut dummy_unmapped)?;
    let all_flows_ok = support_flows.first_depleted_index().is_none();

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();
    let vocab = add_step_shared_vocab(&mut kb, &h, &loci_ids, preconditions_hold, &support_flows)?;
    let thm_ty = step_theorem_ty(&h, &vocab, preconditions_hold, all_flows_ok);

    encode_goal_bundle(kb, "thm_unfolding_step", stratum, thm_ty)
}

pub(super) fn build_goal_uncoupled_invariance(bundle: &Value, stratum: Stratum) -> Result<Vec<u8>, Diagnostic> {
    let spec = raw_goal_locus_spec(bundle)?;
    let n = spec.names.len();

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

    let mut overlaps_args = vec![lam(KRole::Domain, c(ulocus_id), c(h.ubool_id))];
    for &is_mut in &spec.mut_set {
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

    let direct_coupled_id = kb.alloc_id();
    let direct_coupled_rec_id = kb.alloc_id();
    let mut direct_ctors = Vec::with_capacity(spec.direct_edges.len());
    for (k, &(u, v)) in spec.direct_edges.iter().enumerate() {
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
    let mut seed_ctors = Vec::with_capacity(spec.seed_indices.len());
    for (k, &idx) in spec.seed_indices.iter().enumerate() {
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

    let obs_locus = c(ulocus_ctors[spec.obs_idx]);
    let proj_observed_id = kb.add_def(
        "projObserved",
        arrow(c(state_id), c(obs_val_id)),
        lam(
            KRole::Domain,
            c(state_id),
            apps(c(state_at_id), &[Term::Var(0), obs_locus.clone()]),
        ),
    );

    let hyp_disj = apps(
        c_lvls(CONST_EQ, vec![Level::one()]),
        &[c(h.ubool_id), app(c(overlaps_id), obs_locus.clone()), c(h.bfalse_id)],
    );
    let hyp_uncoupled = arrow(app(c(has_path_id), obs_locus), c(h.empty_id));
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
                            pre_obs,
                        ],
                    ),
                ),
            ),
        ),
    );

    let thm_ty = apps(
        c(h.and_id),
        &[
            hyp_disj,
            apps(c(h.and_id), &[hyp_uncoupled, transport_ty]),
        ],
    );

    encode_goal_bundle(kb, "thm_uncoupled_invariance", stratum, thm_ty)
}

pub(super) struct FiberTableVocab {
    pub(super) state_id: u32,
    pub(super) state_ctors: Vec<u32>,
    pub(super) state_rec_id: u32,
    pub(super) obs_id: u32,
    pub(super) obs_ctors: Vec<u32>,
    pub(super) obs_rec_id: u32,
    pub(super) fiber_map_id: u32,
    pub(super) post_step_id: u32,
    pub(super) non_collision_id: u32,
    pub(super) step_non_disturb_id: u32,
}

pub(super) fn add_fiber_table_vocab(
    kb: &mut KernelBuilder,
    h: &CoreHelpers,
    locus_count: usize,
    tgt_idx: usize,
    ft: &FiberTableSpec,
) -> FiberTableVocab {
    let locus_labels: Vec<String> = (0..locus_count).map(|i| format!("L_{i}")).collect();
    let locus_refs: Vec<&str> = locus_labels.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, _) = kb.add_enum("ULocus", &locus_refs);
    let _target_locus_id = kb.add_def("targetLocus", c(ulocus_id), c(ulocus_ctors[tgt_idx]));

    let label_tag = |s: &str| -> String {
        let d = Sha256::digest(s.as_bytes());
        hex_bytes(&d[..4])
    };
    let state_labels: Vec<String> = ft
        .states
        .iter()
        .enumerate()
        .map(|(i, s)| format!("S_{i}_{}", label_tag(s)))
        .collect();
    let state_refs: Vec<&str> = state_labels.iter().map(|s| s.as_str()).collect();
    let (state_id, state_ctors, state_rec_id) = kb.add_enum("State", &state_refs);

    let obs_labels: Vec<String> = ft
        .obs_vals
        .iter()
        .enumerate()
        .map(|(i, o)| format!("O_{i}_{}", label_tag(o)))
        .collect();
    let obs_refs: Vec<&str> = obs_labels.iter().map(|s| s.as_str()).collect();
    let (obs_id, obs_ctors, obs_rec_id) = kb.add_enum("ObsVal", &obs_refs);

    let mut fm_args = vec![lam(KRole::Domain, c(state_id), c(obs_id))];
    for &oid in &ft.fiber_map {
        fm_args.push(c(obs_ctors[oid]));
    }
    fm_args.push(Term::Var(0));
    let fiber_map_id = kb.add_def(
        "fiberMap",
        arrow(c(state_id), c(obs_id)),
        lam(
            KRole::Domain,
            c(state_id),
            apps(c_lvls(state_rec_id, vec![Level::one()]), &fm_args),
        ),
    );

    let mut ps_args = vec![lam(KRole::Domain, c(state_id), c(state_id))];
    for &nxt in &ft.post_step {
        ps_args.push(c(state_ctors[nxt]));
    }
    ps_args.push(Term::Var(0));
    let post_step_id = kb.add_def(
        "postStep",
        arrow(c(state_id), c(state_id)),
        lam(
            KRole::Domain,
            c(state_id),
            apps(c_lvls(state_rec_id, vec![Level::one()]), &ps_args),
        ),
    );

    let non_collision_id = kb.add_def(
        "FiberNonCollision",
        prop(),
        pi(
            KRole::Domain,
            c(state_id),
            pi(
                KRole::Domain,
                c(state_id),
                arrow(
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[
                            c(obs_id),
                            app(c(fiber_map_id), Term::Var(1)),
                            app(c(fiber_map_id), Term::Var(0)),
                        ],
                    ),
                    apps(
                        c_lvls(CONST_EQ, vec![Level::one()]),
                        &[c(state_id), Term::Var(2), Term::Var(1)],
                    ),
                ),
            ),
        ),
    );

    let step_non_disturb_id = kb.add_def(
        "StepNonDisturb",
        prop(),
        pi(
            KRole::Domain,
            c(state_id),
            apps(
                c_lvls(CONST_EQ, vec![Level::one()]),
                &[c(state_id), app(c(post_step_id), Term::Var(0)), Term::Var(0)],
            ),
        ),
    );

    let _ = h;
    FiberTableVocab {
        state_id,
        state_ctors,
        state_rec_id,
        obs_id,
        obs_ctors,
        obs_rec_id,
        fiber_map_id,
        post_step_id,
        non_collision_id,
        step_non_disturb_id,
    }
}

pub(super) fn fiber_table_theorem_ty(
    h: &CoreHelpers,
    v: &FiberTableVocab,
    outcome: FiberTableOutcome,
) -> Term {
    match outcome {
        FiberTableOutcome::Clean => apps(
            c(h.and_id),
            &[c(v.non_collision_id), c(v.step_non_disturb_id)],
        ),
        FiberTableOutcome::DynamicFiberSplit { .. } => {
            let body = apps(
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
                                        app(c(v.fiber_map_id), app(c(v.post_step_id), Term::Var(1))),
                                        app(c(v.fiber_map_id), app(c(v.post_step_id), Term::Var(0))),
                                    ],
                                ),
                                c(h.empty_id),
                            ),
                        ],
                    ),
                ],
            );
            apps(
                c(h.exists_id),
                &[
                    c(v.state_id),
                    lam(
                        KRole::Domain,
                        c(v.state_id),
                        apps(
                            c(h.exists_id),
                            &[c(v.state_id), lam(KRole::Domain, c(v.state_id), body)],
                        ),
                    ),
                ],
            )
        }
        FiberTableOutcome::StaticCollision { .. } => {
            let body = apps(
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
            );
            apps(
                c(h.exists_id),
                &[
                    c(v.state_id),
                    lam(
                        KRole::Domain,
                        c(v.state_id),
                        apps(
                            c(h.exists_id),
                            &[c(v.state_id), lam(KRole::Domain, c(v.state_id), body)],
                        ),
                    ),
                ],
            )
        }
        FiberTableOutcome::StepDisturbed { .. } => {
            let body = apps(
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
            );
            apps(
                c(h.exists_id),
                &[
                    c(v.state_id),
                    lam(
                        KRole::Domain,
                        c(v.state_id),
                        apps(
                            c(h.exists_id),
                            &[c(v.state_id), lam(KRole::Domain, c(v.state_id), body)],
                        ),
                    ),
                ],
            )
        }
    }
}

pub(super) fn build_goal_conditional_non_disturbance(
    bundle: &Value,
    stratum: Stratum,
) -> Result<Vec<u8>, Diagnostic> {
    let spec = raw_goal_locus_spec(bundle)?;
    let n = spec.names.len();

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    if let Some((ft, outcome, tgt_idx)) = spec.fiber_table {
        if outcome != FiberTableOutcome::Clean || !spec.has_disturbance {
            let v = add_fiber_table_vocab(&mut kb, &h, n, tgt_idx, &ft);
            let thm_ty = fiber_table_theorem_ty(&h, &v, outcome);
            return encode_goal_bundle(kb, "thm_conditional_non_disturbance", stratum, thm_ty);
        }
    }

    let ctor_labels: Vec<String> = (0..n).map(|i| format!("L_{i}")).collect();
    let ctor_refs: Vec<&str> = ctor_labels.iter().map(|s| s.as_str()).collect();
    let (ulocus_id, ulocus_ctors, ulocus_rec_id) = kb.add_enum("ULocus", &ctor_refs);

    let (state_id, state_ctors, state_rec_id) = kb.add_enum("ObsState", &["s0", "s_obs"]);
    let s0_id = state_ctors[0];
    let s_obs_id = state_ctors[1];

    let (val_id, val_ctors, _) = kb.add_enum("IntrinsicVal", &["val_clean", "val_perturbed"]);
    let val_clean = val_ctors[0];
    let val_perturbed = val_ctors[1];

    let has_dist_id = kb.add_def(
        "hasDisturbance",
        c(h.ubool_id),
        c(if spec.has_disturbance {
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
        if i == spec.dist_tgt_idx {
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

    let tgt = c(ulocus_ctors[spec.dist_tgt_idx]);
    let thm_ty = if !spec.has_disturbance {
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
                        apps(c(intrinsic_at_id), &[Term::Var(1), tgt, c(s0_id)]),
                    ],
                ),
            ),
        );
        apps(c(h.and_id), &[c(zero_dist_id), transport_ty])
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
        arrow(eq_prop, c(h.empty_id))
    };

    encode_goal_bundle(kb, "thm_conditional_non_disturbance", stratum, thm_ty)
}

pub(super) fn build_goal_open_future_or_capture(
    root: &Value,
    bundle: &Value,
    stratum: Stratum,
) -> Result<Vec<u8>, Diagnostic> {
    let synth_traj: Option<Value> = match bundle.get("trajectory") {
        None | Some(Value::Null) => match bundle.get("steps") {
            Some(Value::Array(arr)) if !arr.is_empty() && arr.len() <= MAX_CGG_UNFOLDING_NODES => {
                let k = arr.len();
                let nodes: Vec<Value> = (0..k).map(|i| Value::from(format!("q{i}"))).collect();
                let transitions: Vec<Value> = (0..k)
                    .map(|i| {
                        let next = if i + 1 < k { i + 1 } else { i };
                        Value::Array(vec![
                            Value::from(format!("q{i}")),
                            Value::from(format!("q{next}")),
                        ])
                    })
                    .collect();
                let last = Value::from(format!("q{}", k - 1));
                Some(Value::object(&[
                    ("nodes", Value::Array(nodes)),
                    ("initial", Value::from("q0")),
                    ("transitions", Value::Array(transitions)),
                    ("viable_nodes", Value::Array(vec![last])),
                    ("captured_basin", Value::Array(Vec::new())),
                ]))
            }
            _ => None,
        },
        _ => None,
    };
    let traj_obj = match (bundle.get("trajectory"), synth_traj.as_ref()) {
        (Some(t @ Value::Object(_)), _) => t,
        (None | Some(Value::Null), Some(st)) => st,
        _ => return Err(syntax("`trajectory.nodes` must be non-empty")),
    };
    let target_branch = parse_target_branch(root, bundle, Some(traj_obj))?;
    let nodes = parse_string_list(traj_obj, "nodes")?;
    let n = nodes.len();
    if n == 0 {
        return Err(syntax("`trajectory.nodes` must be non-empty"));
    }
    if n > MAX_CGG_UNFOLDING_NODES {
        return Err(Diagnostic::err(
            "E-CGG-LIMIT",
            format!("trajectory nodes exceed {MAX_CGG_UNFOLDING_NODES}"),
        ));
    }
    let mut node_idx = BTreeMap::new();
    for (i, name) in nodes.iter().enumerate() {
        if name.is_empty() {
            return Err(syntax(format!("`trajectory.nodes[{i}]` must be non-empty")));
        }
        if node_idx.insert(name.as_str(), i).is_some() {
            return Err(syntax(format!("duplicate trajectory node `{name}`")));
        }
    }
    let q0_idx = match traj_obj.get("initial") {
        None | Some(Value::Null) => 0,
        Some(Value::String(s)) => *node_idx
            .get(s.as_str())
            .ok_or_else(|| syntax(format!("`trajectory.initial` `{s}` is not in `trajectory.nodes`")))?,
        Some(_) => return Err(syntax("`trajectory.initial` must be a string")),
    };

    let mut edges: Vec<(usize, usize)> = Vec::new();
    if let Some(tr) = traj_obj.get("transitions") {
        if !matches!(tr, Value::Null) {
            let arr = tr
                .as_array()
                .ok_or_else(|| syntax("`trajectory.transitions` must be an array"))?;
            for (i, edge) in arr.iter().enumerate() {
                let pair = edge.as_array().ok_or_else(|| {
                    syntax(format!("`trajectory.transitions[{i}]` must be [src, dst]"))
                })?;
                if pair.len() != 2 {
                    return Err(syntax(format!(
                        "`trajectory.transitions[{i}]` must have length 2"
                    )));
                }
                let u = pair[0].as_str().ok_or_else(|| {
                    syntax(format!("`trajectory.transitions[{i}][0]` must be string"))
                })?;
                let v = pair[1].as_str().ok_or_else(|| {
                    syntax(format!("`trajectory.transitions[{i}][1]` must be string"))
                })?;
                let ui = *node_idx.get(u).ok_or_else(|| {
                    syntax(format!("`trajectory.transitions[{i}]` ({u} -> {v}) references unknown node"))
                })?;
                let vi = *node_idx.get(v).ok_or_else(|| {
                    syntax(format!("`trajectory.transitions[{i}]` ({u} -> {v}) references unknown node"))
                })?;
                edges.push((ui, vi));
            }
        }
    }

    let viable_nodes = parse_string_list(traj_obj, "viable_nodes")?;
    let mut viable = vec![false; n];
    let mut viable_list = Vec::new();
    for (i, vn) in viable_nodes.iter().enumerate() {
        let vi = *node_idx.get(vn.as_str()).ok_or_else(|| {
            syntax(format!(
                "`trajectory.viable_nodes[{i}]` `{vn}` is not in `trajectory.nodes`"
            ))
        })?;
        if !viable[vi] {
            viable[vi] = true;
            viable_list.push(vi);
        }
    }

    let captured_basin = parse_string_list(traj_obj, "captured_basin")?;
    let explicit_basin = !captured_basin.is_empty();
    let mut basin = vec![false; n];
    for (i, cn) in captured_basin.iter().enumerate() {
        let ci = *node_idx.get(cn.as_str()).ok_or_else(|| {
            syntax(format!(
                "`trajectory.captured_basin[{i}]` `{cn}` is not in `trajectory.nodes`"
            ))
        })?;
        basin[ci] = true;
    }

    let mut kb = KernelBuilder::new();
    let h = kb.add_core_helpers();

    let q_labels: Vec<String> = (0..n).map(|i| format!("Q_{i}")).collect();
    let q_refs: Vec<&str> = q_labels.iter().map(|s| s.as_str()).collect();
    let (qnode_id, qnode_ctors, qnode_rec_id) = kb.add_enum("QNode", &q_refs);
    let q0_term = c(qnode_ctors[q0_idx]);

    let trans_id = kb.alloc_id();
    let trans_rec_id = kb.alloc_id();
    let mut trans_ctors = Vec::with_capacity(edges.len());
    for (k, &(u, v)) in edges.iter().enumerate() {
        let cid = kb.alloc_id();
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

    let viable_id = kb.alloc_id();
    let viable_rec_id = kb.alloc_id();
    let mut viable_ctors = Vec::with_capacity(viable_list.len());
    for (j, &vi) in viable_list.iter().enumerate() {
        let cid = kb.alloc_id();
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
            init_prop,
            apps(c(h.and_id), &[closed_prop, disjoint_prop]),
        ],
    );

    let thm_ty = match target_branch {
        None => apps(c(h.or_id), &[open_future_prop, capture_prop]),
        Some(TargetBranch::OpenFuture) => {
            let witness_id = kb.add_def("OpenFutureWitness", prop(), open_future_prop);
            c(witness_id)
        }
        Some(TargetBranch::Capture) => {
            let witness_id = kb.add_def("CaptureWitness", prop(), capture_prop);
            c(witness_id)
        }
    };
    encode_goal_bundle(kb, "thm_open_future_or_capture", stratum, thm_ty)
}

/// Independently lower raw `UnfoldingSituation` JSON into a proof-agnostic
/// `"DCERT\x01"` goal bundle (`proof = Term::prop()`) without running proof search.
pub fn build_independent_goal_bundle(
    situation: &Value,
    thm_kind: Op14TheoremKind,
) -> Result<Vec<u8>, Diagnostic> {
    let (bundle, stratum) = extract_goal_bundle_root(situation)?;
    match thm_kind {
        Op14TheoremKind::UnfoldingStep => build_goal_unfolding_step(bundle, stratum),
        Op14TheoremKind::UncoupledInvariance => build_goal_uncoupled_invariance(bundle, stratum),
        Op14TheoremKind::ConditionalNonDisturbance => {
            build_goal_conditional_non_disturbance(bundle, stratum)
        }
        Op14TheoremKind::OpenFutureOrCapture => {
            build_goal_open_future_or_capture(situation, bundle, stratum)
        }
    }
}

pub(super) struct GoalCheckPlan {
    pub(super) independent_bytes: Vec<u8>,
    pub(super) caller_bytes: Option<Vec<u8>>,
    pub(super) caller_sha256: Option<String>,
    pub(super) goal_origin: &'static str,
}

pub(super) fn resolve_goal_bytes(
    bundle: &ParsedBundle,
    raw_val: &Value,
    thm_kind: Op14TheoremKind,
) -> Result<GoalCheckPlan, Diagnostic> {
    let independent_bytes = build_independent_goal_bundle(raw_val, thm_kind)?;
    let caller_bytes = bundle
        .caller_goal_dcerts
        .get(thm_kind.as_str())
        .cloned()
        .or_else(|| bundle.caller_goal_dcert.clone());
    let caller_sha256 = bundle
        .caller_goal_sha256s
        .get(thm_kind.as_str())
        .cloned()
        .or_else(|| bundle.caller_goal_sha256.clone());
    let goal_origin = if caller_bytes.is_some() {
        "caller"
    } else {
        "independent_situation_json"
    };
    Ok(GoalCheckPlan {
        independent_bytes,
        caller_bytes,
        caller_sha256,
        goal_origin,
    })
}

