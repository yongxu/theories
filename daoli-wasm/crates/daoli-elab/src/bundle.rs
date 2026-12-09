//! `DCERT\x01` bundle compiler, independent `daoli-kernel` verification, and Lean 4 export.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_kernel::lean_export::export_env_to_lean4_with_budget;
use daoli_kernel::{
    decode_dcert, encode_dcert, verify_dcert_against_goal_bundle, CertBundle, DeclInput, Env,
    KernelBudget, KernelError, TaintEffect, Totality, VerifiedCert,
};

use crate::ast::{SDecl, SExpr, SModule, STactic};
use crate::elab::{
    elaborate_module_ext_detailed_with_budget, ElabContext, OmissionReport,
};
use crate::error::ElabError;
use crate::fiber_ir::FiberReport;
use crate::surface::{parse_expr, parse_module};
use crate::unify::{term_to_eterm, ElabState};

pub const CEILING_MAX_STEPS: u64 = 200_000_000;
pub const CEILING_MAX_LEVEL_BRANCHES: u64 = 16_777_216;
pub const CEILING_MAX_TRAVERSALS: u64 = 2_000_000_000;
pub const CEILING_MAX_ALLOC_BYTES: u64 = 128 * 1024 * 1024;
pub const CEILING_MAX_DEPTH: u32 = 2_048;

pub fn clamp_kernel_budget(opt: Option<&KernelBudget>) -> KernelBudget {
    let mut b = KernelBudget::default();
    if let Some(req) = opt {
        if req.max_steps > 0 {
            b.max_steps = req.max_steps.min(CEILING_MAX_STEPS);
        }
        if req.max_level_branches > 0 {
            b.max_level_branches = req.max_level_branches.min(CEILING_MAX_LEVEL_BRANCHES);
        }
        if req.max_traversals > 0 {
            b.max_traversals = req.max_traversals.min(CEILING_MAX_TRAVERSALS);
        }
        if req.max_alloc_bytes > 0 {
            b.max_alloc_bytes = req.max_alloc_bytes.min(CEILING_MAX_ALLOC_BYTES);
        }
        if req.max_depth > 0 {
            b.max_depth = req.max_depth.min(CEILING_MAX_DEPTH);
        }
    }
    b
}

#[derive(Clone, Debug)]
pub struct CompiledProof {
    pub root_id: u32,
    pub root_name: String,
    pub root_eff: TaintEffect,
    pub dcert_bytes: Vec<u8>,
    pub goal_bytes: Vec<u8>,
    pub verified: VerifiedCert,
    pub alloc_bytes: u64,
    pub max_alloc_bytes: u64,
    pub lean4: Option<String>,
    /// Where the goal bundle came from: `"daoli-goal"` (independent statement decoder),
    /// `"caller"` (caller-supplied goal), or `"elaborated-statement"` (M5.3 syntax the
    /// independent decoder does not read: the elaborated statement with its proof erased).
    pub goal_origin: &'static str,
    pub omission_report: OmissionReport,
    pub fiber_report: FiberReport,
}

/// Compile a Tri-Surface module (or standalone proof against `caller_goal_bytes`),
/// encode as `"DCERT\x01"`, and verify through independent `daoli_kernel::verify_dcert_against_goal_bundle`.
pub fn compile_and_verify(
    source: &str,
    caller_goal_bytes: Option<&[u8]>,
    export_lean: bool,
) -> Result<CompiledProof, ElabError> {
    compile_and_verify_detailed(source, caller_goal_bytes, export_lean).map_err(|(e, _)| e)
}

/// Detailed compiler entrypoint returning the structured `OmissionReport` even on `E-OPEN-LOCUS`.
pub fn compile_and_verify_detailed(
    source: &str,
    caller_goal_bytes: Option<&[u8]>,
    export_lean: bool,
) -> Result<CompiledProof, (ElabError, Option<OmissionReport>)> {
    compile_and_verify_detailed_with_budget(source, caller_goal_bytes, export_lean, None)
}

/// Budget-configurable variant of [`compile_and_verify_detailed`] (clamped safely to frozen kernel ceilings).
pub fn compile_and_verify_detailed_with_budget(
    source: &str,
    caller_goal_bytes: Option<&[u8]>,
    export_lean: bool,
    budget_opt: Option<&KernelBudget>,
) -> Result<CompiledProof, (ElabError, Option<OmissionReport>)> {
    let base_budget = clamp_kernel_budget(budget_opt);
    let mut budget = base_budget.clone();

    let (dcert_bytes, goal_bytes, root_name, goal_origin, omission_report) =
        if let Some(goal_bytes) = caller_goal_bytes {
            let (c, g, n, rep) = compile_against_goal(source, goal_bytes, &mut budget)?;
            (c, g, n, "caller", rep)
        } else {
            let module = parse_module(source).map_err(|e| (e, None))?;
            let m = elaborate_module_ext_detailed_with_budget(
                &module,
                None,
                None,
                None,
                Some(&base_budget),
            )
            .map_err(|(e, rep)| (e, Some(rep)))?;
            let root_id = m.root_id.ok_or_else(|| {
                (
                    ElabError::MissingGoalRoot(String::from(
                        "module contains no theorem or definition root",
                    )),
                    Some(m.omission_report.clone()),
                )
            })?;
            let decls = m.decls;
            let omission_report = m.omission_report;
            let elab_root_name = decl_name(&decls, root_id).unwrap_or_else(|| String::from("root"));
            let cert_bundle = CertBundle { root_id, decls };
            let cert_bytes =
                encode_dcert(&cert_bundle, &mut budget).map_err(|e| (ElabError::from(e), Some(omission_report.clone())))?;
            let goal_res = match daoli_goal::encode_goal_bundle(source) {
                Ok(gb) => Ok(gb),
                Err(_) if source.contains('体') => {
                    let norm = normalize_standalone_ti_for_goal(source);
                    daoli_goal::encode_goal_bundle(&norm)
                }
                Err(e) => Err(e),
            };
            match goal_res {
                Ok(goal_bytes) => {
                    let (goal_bundle, _) = decode_dcert(&goal_bytes, &mut budget)
                        .map_err(|e| (ElabError::from(e), Some(omission_report.clone())))?;
                    let goal_root_name = decl_name(&goal_bundle.decls, goal_bundle.root_id);
                    if goal_root_name.as_deref() != Some(elab_root_name.as_str()) {
                        return Err((
                            ElabError::Kernel(daoli_kernel::KernelError::CertRootGoalMismatch),
                            Some(omission_report),
                        ));
                    }
                    (
                        cert_bytes,
                        goal_bytes,
                        goal_root_name.unwrap_or(elab_root_name),
                        "daoli-goal",
                        omission_report,
                    )
                }
                Err(e) if module_uses_m53(&module) => {
                    let _ = e;
                    let goal_bytes = derive_goal_bytes(&cert_bytes)
                        .map_err(|er| (er, Some(omission_report.clone())))?;
                    (
                        cert_bytes,
                        goal_bytes,
                        elab_root_name,
                        "elaborated-statement",
                        omission_report,
                    )
                }
                Err(e) => return Err((goal_err_to_elab(e), Some(omission_report))),
            }
        };

    finish_proof_with_budget(
        dcert_bytes,
        goal_bytes,
        root_name,
        export_lean,
        goal_origin,
        omission_report,
        Some(&base_budget),
    )
    .map_err(|e| (e, None))
}

/// Independent kernel replay (ZERO TCB expansion) + optional Lean 4 export.
pub(crate) fn finish_proof_with_budget(
    dcert_bytes: Vec<u8>,
    goal_bytes: Vec<u8>,
    root_name: String,
    export_lean: bool,
    goal_origin: &'static str,
    omission_report: OmissionReport,
    budget_opt: Option<&KernelBudget>,
) -> Result<CompiledProof, ElabError> {
    let base_budget = clamp_kernel_budget(budget_opt);
    let mut v_budget = base_budget.clone();
    let (verified, env) =
        verify_dcert_against_goal_bundle(&dcert_bytes, &goal_bytes, &mut v_budget)?;
    let alloc_bytes = v_budget.alloc_bytes;
    let max_alloc_bytes = v_budget.max_alloc_bytes;

    let lean4 = if export_lean && verified.root_eff.is_clean_s1() {
        let mut e_budget = base_budget;
        match export_env_to_lean4_with_budget(&env, verified.root_id, &mut e_budget) {
            Ok(code) => Some(code),
            Err(KernelError::OfferLeanAnchor | KernelError::TaintDrop) => None,
            Err(err) => return Err(err.into()),
        }
    } else {
        None
    };

    let fiber_report = FiberReport::from_omission_report(&verified.root_eff, &omission_report);

    Ok(CompiledProof {
        root_id: verified.root_id,
        root_name,
        root_eff: verified.root_eff.clone(),
        dcert_bytes,
        goal_bytes,
        verified,
        alloc_bytes,
        max_alloc_bytes,
        lean4,
        goal_origin,
        omission_report,
        fiber_report,
    })
}

/// Goal bundle = the certificate with the root theorem's proof erased (`Term::prop()`
/// placeholder, as `daoli-smt` does); definitions keep their bodies.
fn derive_goal_bytes_inner(dcert_bytes: &[u8], prune_to_root: bool) -> Result<Vec<u8>, ElabError> {
    let mut budget = KernelBudget::default();
    let (mut bundle, _) = decode_dcert(dcert_bytes, &mut budget)?;
    let root_id = bundle.root_id;
    for d in bundle.decls.iter_mut() {
        if let DeclInput::Thm { id, proof, .. } = d {
            if *id == root_id {
                *proof = daoli_kernel::Term::prop();
            }
        }
    }
    if prune_to_root {
        bundle.decls = crate::module_graph::prune_bundle_to_root(root_id, &bundle.decls);
    }
    Ok(encode_dcert(&bundle, &mut budget)?)
}

pub(crate) fn derive_goal_bytes(dcert_bytes: &[u8]) -> Result<Vec<u8>, ElabError> {
    derive_goal_bytes_inner(dcert_bytes, false)
}

/// Pruned goal bundle for `module_graph` library replay and `elaborated-statement` fallback,
/// preserving exact 3-surface `goal_dcert` parity in single-file `compile_and_verify`.
pub(crate) fn derive_pruned_goal_bytes(dcert_bytes: &[u8]) -> Result<Vec<u8>, ElabError> {
    derive_goal_bytes_inner(dcert_bytes, true)
}

fn tactics_use_m53(tacs: &[STactic]) -> bool {
    tacs.iter().any(|t| {
        matches!(
            t,
            STactic::Smt | STactic::Simp(_) | STactic::Have { .. } | STactic::Calc(_)
        ) || match t {
            STactic::Apply(e)
            | STactic::Exact(e)
            | STactic::Rcases { scrut: e, .. }
            | STactic::Contradict(Some(e)) => expr_uses_m53(e),
            STactic::Constructor(es) | STactic::Forward { lemmas: es, .. } => {
                es.iter().any(expr_uses_m53)
            }
            _ => false,
        }
    })
}

pub(crate) fn expr_uses_m53(e: &SExpr) -> bool {
    match e {
        SExpr::By(t) => tactics_use_m53(t),
        SExpr::Pi { cod: b, .. }
        | SExpr::Lam { body: b, .. }
        | SExpr::Not(b)
        | SExpr::Proj(b, _) => expr_uses_m53(b),
        SExpr::App(a, b)
        | SExpr::Eq(a, b)
        | SExpr::And(a, b)
        | SExpr::Or(a, b)
        | SExpr::Iff(a, b)
        | SExpr::Asc(a, b) => expr_uses_m53(a) || expr_uses_m53(b),
        SExpr::Let { val, body, .. } => expr_uses_m53(val) || expr_uses_m53(body),
        SExpr::AnonCtor(items) => items.iter().any(expr_uses_m53),
        SExpr::UnifyCheck { body, .. } => expr_uses_m53(body),
        _ => false,
    }
}

/// Does the module use `M5.3` syntax (`引`/`构`/`类`/`例` or `算`/`化`/`得`/`链`)?
pub fn module_uses_m53(m: &SModule) -> bool {
    m.decls.iter().any(|d| match d {
        SDecl::Import { .. } | SDecl::Struct { .. } | SDecl::Instance { .. } => true,
        SDecl::Def { val, .. } => expr_uses_m53(val),
        _ => false,
    })
}

fn compile_against_goal(
    source: &str,
    goal_bytes: &[u8],
    budget: &mut KernelBudget,
) -> Result<(Vec<u8>, Vec<u8>, String, OmissionReport), (ElabError, Option<OmissionReport>)> {
    let (goal_bundle, _) = decode_dcert(goal_bytes, budget).map_err(|e| (ElabError::from(e), None))?;
    let mut vocab_env = Env::new();
    let mut goal_root: Option<DeclInput> = None;
    for d in &goal_bundle.decls {
        let id = match d {
            DeclInput::Def { id, .. } | DeclInput::Thm { id, .. } => *id,
            DeclInput::Inductive(ind) => ind.id,
            DeclInput::Offer { .. } | DeclInput::Reading { .. } => {
                vocab_env
                    .add_decl(d.clone(), budget)
                    .map_err(|e| (ElabError::from(e), None))?;
                continue;
            }
        };
        if id == goal_bundle.root_id {
            goal_root = Some(d.clone());
        } else {
            vocab_env
                .add_decl(d.clone(), budget)
                .map_err(|e| (ElabError::from(e), None))?;
        }
    }
    let root_sig = goal_root.ok_or_else(|| {
        (
            ElabError::MissingGoalRoot(String::from("goal bundle missing root declaration")),
            None,
        )
    })?;

    // Try parsing as a module first; if source is a single expr/tactic script, elaborate against `root_sig`.
    if let Ok(module) = parse_module(source) {
        if module
            .decls
            .iter()
            .any(|d| matches!(d, SDecl::Def { .. }))
        {
            let m = elaborate_module_ext_detailed_with_budget(
                &module,
                Some(&vocab_env),
                Some(goal_bundle.root_id),
                None,
                Some(budget),
            )
            .map_err(|(e, rep)| (e, Some(rep)))?;
            let root_id = m.root_id.ok_or_else(|| {
                (
                    ElabError::MissingGoalRoot(String::from(
                        "module contains no theorem or definition root",
                    )),
                    Some(m.omission_report.clone()),
                )
            })?;
            let root_name = decl_name(&m.decls, root_id).unwrap_or_else(|| String::from("root"));
            let cert_bytes = encode_dcert(
                &CertBundle {
                    root_id,
                    decls: m.decls,
                },
                budget,
            )
            .map_err(|e| (ElabError::from(e), Some(m.omission_report.clone())))?;
            return Ok((cert_bytes, goal_bytes.to_vec(), root_name, m.omission_report));
        }
    }

    // Standalone expression or `by { ... }` tactic script against `root_sig`:
    let expr = parse_expr(source).map_err(|e| (e, None))?;
    let mut state = ElabState::new();
    let mut decl_inputs = Vec::new();
    // Seed directly via helper
    seed_vocab_into_state(&mut state, &vocab_env, &mut decl_inputs, budget)
        .map_err(|e| (e, None))?;

    let (id, name, lp, ep, eff, ty, is_thm, transparent, lc) = match root_sig {
        DeclInput::Thm {
            id,
            name,
            level_params,
            eff_params,
            declared_eff,
            ty,
            level_constraints,
            ..
        } => (
            id,
            name,
            level_params,
            eff_params,
            declared_eff,
            ty,
            true,
            false,
            level_constraints,
        ),
        DeclInput::Def {
            id,
            name,
            level_params,
            eff_params,
            declared_eff,
            ty,
            transparent,
            level_constraints,
            ..
        } => (
            id,
            name,
            level_params,
            eff_params,
            declared_eff,
            ty,
            false,
            transparent,
            level_constraints,
        ),
        _ => {
            return Err((
                ElabError::MissingGoalRoot(String::from("goal root must be Def or Thm")),
                None,
            ))
        }
    };

    let lp_names: Vec<String> = (0..lp).map(|i| format!("u{}", i)).collect();
    let ep_names: Vec<String> = (0..ep).map(|i| format!("e{}", i)).collect();
    let mut ectx = ElabContext::new(&mut state, lp_names, ep_names);
    let expected_et = term_to_eterm(&ty);
    let mut ctx = Vec::new();
    let (proof_et, proof_eff) = match ectx.check(&mut ctx, &expr, &expected_et, &eff, 0) {
        Ok(v) => v,
        Err(e) => {
            let loci = if !ectx.open_loci.is_empty() {
                core::mem::take(&mut ectx.open_loci)
            } else {
                ectx.collect_all_unsolved_holes()
            };
            if !loci.is_empty() {
                let mut rep = OmissionReport::default();
                rep.needs_guidance = loci;
                return Err((e, Some(rep)));
            }
            return Err((e, None));
        }
    };
    ectx.resolve_pending_instances().map_err(|e| (e, None))?;
    if !proof_eff.le_taint(&eff) {
        return Err((
            ElabError::TaintDrop(String::from("proof taint exceeds goal declared_eff")),
            None,
        ));
    }
    let loci = ectx.collect_open_loci(&proof_et);
    if !loci.is_empty() {
        let mut rep = OmissionReport::default();
        let msg = format!(
            "E-OPEN-LOCUS: unresolved hole `{}` expects `{}`",
            loci[0].locus, loci[0].expected_type
        );
        rep.needs_guidance = loci;
        return Err((ElabError::TacticFailed(msg), Some(rep)));
    }
    let proof_term = ectx.finalize_eterm(&proof_et).map_err(|e| (e, None))?;
    let mut rep = OmissionReport {
        preserved_count: 1,
        safely_omitted_count: 0,
        omitted_universe_params: ectx.omitted_universe_uses,
        omitted_implicit_binders: ectx.omitted_implicit_uses,
        scope_binders: 0,
        needs_guidance: Vec::new(),
        guitu_stubs: Vec::new(),
    };
    rep.recompute_total();

    let root_decl = if is_thm {
        DeclInput::Thm {
            id,
            name: name.clone(),
            level_params: lp,
            eff_params: ep,
            declared_eff: eff,
            totality: Totality::Total,
            ty,
            proof: proof_term,
            level_constraints: lc,
        }
    } else {
        DeclInput::Def {
            id,
            name: name.clone(),
            level_params: lp,
            eff_params: ep,
            declared_eff: eff,
            totality: Totality::Total,
            ty,
            val: proof_term,
            transparent,
            level_constraints: lc,
        }
    };
    decl_inputs.push(root_decl);
    let cert_bytes = encode_dcert(
        &CertBundle {
            root_id: id,
            decls: decl_inputs,
        },
        budget,
    )
    .map_err(|e| (ElabError::from(e), Some(rep.clone())))?;
    Ok((cert_bytes, goal_bytes.to_vec(), name, rep))
}

fn seed_vocab_into_state(
    state: &mut ElabState,
    vocab: &Env,
    decl_inputs: &mut Vec<DeclInput>,
    budget: &mut KernelBudget,
) -> Result<(), ElabError> {
    use crate::ast::{BinderKind, DeclElabMeta};
    use daoli_kernel::{CtorInput, DeclKind, InductiveInput};
    for &id in vocab.decl_order() {
        let d = vocab.get(id).unwrap().clone();
        let di = match &d.kind {
            DeclKind::Def { val, transparent } => DeclInput::Def {
                id: d.id,
                name: d.name.clone(),
                level_params: d.level_params,
                eff_params: d.eff_params,
                declared_eff: d.declared_eff.clone(),
                totality: Totality::Total,
                ty: d.ty.clone(),
                val: val.clone(),
                transparent: *transparent,
                level_constraints: d.level_constraints.clone(),
            },
            DeclKind::Thm { proof } => DeclInput::Thm {
                id: d.id,
                name: d.name.clone(),
                level_params: d.level_params,
                eff_params: d.eff_params,
                declared_eff: d.declared_eff.clone(),
                totality: Totality::Total,
                ty: d.ty.clone(),
                proof: proof.clone(),
                level_constraints: d.level_constraints.clone(),
            },
            DeclKind::Inductive(info) => {
                let mut ctors = Vec::new();
                for &cid in &info.ctor_ids {
                    let cd = vocab.get(cid).unwrap();
                    ctors.push(CtorInput {
                        id: cd.id,
                        name: cd.name.clone(),
                        ty: cd.ty.clone(),
                    });
                }
                let rec = vocab.get(info.rec_id).unwrap();
                DeclInput::Inductive(InductiveInput {
                    id: d.id,
                    name: d.name.clone(),
                    level_params: d.level_params,
                    eff_params: d.eff_params,
                    declared_eff: d.declared_eff.clone(),
                    num_params: info.num_params,
                    mutual_count: 1,
                    ty: d.ty.clone(),
                    ctors,
                    rec_id: info.rec_id,
                    rec_name: rec.name.clone(),
                    level_constraints: d.level_constraints.clone(),
                })
            }
            DeclKind::Ctor(_) | DeclKind::Recursor(_) => {
                state.name_to_id.insert(d.name.clone(), d.id);
                if let Some(leaf) = d.name.rsplit('.').next() {
                    state.name_to_id.entry(String::from(leaf)).or_insert(d.id);
                }
                let bk = match d.name.as_str() {
                    "DEq.refl" => alloc::vec![BinderKind::Implicit],
                    "DAnd.conj" | "DOr.inl" | "DOr.inr" => {
                        alloc::vec![BinderKind::Implicit, BinderKind::Implicit]
                    }
                    _ => Vec::new(),
                };
                state.decl_metas.insert(
                    d.id,
                    DeclElabMeta {
                        id: d.id,
                        name: d.name.clone(),
                        binder_kinds: bk,
                    },
                );
                continue;
            }
        };
        state.env.add_decl(di.clone(), budget)?;
        decl_inputs.push(di);
        state.name_to_id.insert(d.name.clone(), d.id);
        let bk = if d.name == "DEq" {
            alloc::vec![BinderKind::Implicit]
        } else {
            Vec::new()
        };
        state.decl_metas.insert(
            d.id,
            DeclElabMeta {
                id: d.id,
                name: d.name.clone(),
                binder_kinds: bk,
            },
        );
    }
    Ok(())
}

pub(crate) fn normalize_standalone_ti_for_goal(source: &str) -> String {
    fn is_han(c: char) -> bool {
        matches!(c as u32, 0x3400..=0x4DBF | 0x4E00..=0x9FFF | 0x20000..=0x2A6DF)
    }

    let mut out = String::with_capacity(source.len());
    let mut i = 0;
    let mut prev_char: Option<char> = None;

    while i < source.len() {
        let rest = &source[i..];
        let ch = rest.chars().next().unwrap();

        // Preserve line comments verbatim
        if rest.starts_with("--") || rest.starts_with("//") || ch == '#' {
            let end = rest.find(['\n', '\r']).map_or(source.len(), |off| i + off);
            out.push_str(&source[i..end]);
            prev_char = source[i..end].chars().last();
            i = end;
            continue;
        }
        // Preserve block comments verbatim
        if rest.starts_with("/*") {
            let end = rest.find("*/").map_or(source.len(), |off| i + off + 2);
            out.push_str(&source[i..end]);
            prev_char = source[i..end].chars().last();
            i = end;
            continue;
        }
        // Preserve string literals verbatim
        if ch == '"' {
            let start = i;
            i += 1;
            while i < source.len() {
                let c = source[i..].chars().next().unwrap();
                i += c.len_utf8();
                if c == '\\' && i < source.len() {
                    let esc = source[i..].chars().next().unwrap();
                    i += esc.len_utf8();
                } else if c == '"' {
                    break;
                }
            }
            out.push_str(&source[start..i]);
            prev_char = Some('"');
            continue;
        }
        // Preserve «...», 「...」, 『...』 spans verbatim
        if ch == '«' {
            let end = rest.find('»').map_or(source.len(), |off| i + off + '»'.len_utf8());
            out.push_str(&source[i..end]);
            prev_char = Some('»');
            i = end;
            continue;
        }
        if ch == '「' || ch == '『' {
            let start = i;
            let mut depth: usize = 1;
            i += ch.len_utf8();
            while i < source.len() && depth > 0 {
                let c = source[i..].chars().next().unwrap();
                i += c.len_utf8();
                match c {
                    '「' | '『' => depth += 1,
                    '」' | '』' => depth = depth.saturating_sub(1),
                    _ => {}
                }
            }
            out.push_str(&source[start..i]);
            prev_char = source[start..i].chars().last();
            continue;
        }

        if ch == '体' {
            let next_i = i + ch.len_utf8();
            let next_char = source[next_i..].chars().next();
            let prev_is_han = prev_char.is_some_and(is_han);
            let next_is_han = next_char.is_some_and(is_han);
            if !prev_is_han && !next_is_han {
                if prev_char.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_') {
                    out.push(' ');
                }
                out.push_str("Type");
                if next_char.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_') {
                    out.push(' ');
                    prev_char = Some(' ');
                } else {
                    prev_char = Some('e');
                }
                i = next_i;
                continue;
            }
        }

        out.push(ch);
        prev_char = Some(ch);
        i += ch.len_utf8();
    }
    out
}

pub(crate) fn decl_name(decls: &[DeclInput], target_id: u32) -> Option<String> {
    for d in decls {
        match d {
            DeclInput::Def { id, name, .. } | DeclInput::Thm { id, name, .. } if *id == target_id => {
                return Some(name.clone());
            }
            _ => {}
        }
    }
    None
}

pub(crate) fn goal_err_to_elab(e: daoli_goal::GoalError) -> ElabError {
    match e.code {
        "E-CERT-ROOT-MISMATCH" => ElabError::MissingGoalRoot(e.detail),
        "E-FW2-TAINT-DROP" => ElabError::TaintDrop(e.detail),
        "E-READ-IMPORT" => ElabError::ReadImport(e.detail),
        "E-FW2-OFFER-LEAN-ANCHOR" => ElabError::OfferLeanAnchor(e.detail),
        "E-KERNEL-PARTIAL-LOGICAL" => ElabError::PartialInLogical(e.detail),
        "E-MODULE-CYCLE" => ElabError::ModuleCycle(e.detail),
        "E-MODULE-UNKNOWN" => ElabError::UnknownModule(e.detail),
        "E-LIMIT:MODULES" => ElabError::LimitExceeded("E-LIMIT:MODULES"),
        _ => ElabError::Syntax {
            pos: 0,
            msg: format!("{}: {}", e.code, e.detail),
        },
    }
}
