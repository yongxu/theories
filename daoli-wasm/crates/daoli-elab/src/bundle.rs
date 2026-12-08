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
use crate::elab::{elaborate_module, ElabContext};
use crate::error::ElabError;
use crate::surface::{parse_expr, parse_module};
use crate::unify::{term_to_eterm, ElabState};

#[derive(Clone, Debug)]
pub struct CompiledProof {
    pub root_id: u32,
    pub root_name: String,
    pub root_eff: TaintEffect,
    pub dcert_bytes: Vec<u8>,
    pub goal_bytes: Vec<u8>,
    pub verified: VerifiedCert,
    pub lean4: Option<String>,
    /// Where the goal bundle came from: `"daoli-goal"` (independent statement decoder),
    /// `"caller"` (caller-supplied goal), or `"elaborated-statement"` (M5.3 syntax the
    /// independent decoder does not read: the elaborated statement with its proof erased).
    pub goal_origin: &'static str,
}

/// Compile a Tri-Surface module (or standalone proof against `caller_goal_bytes`),
/// encode as `"DCERT\x01"`, and verify through independent `daoli_kernel::verify_dcert_against_goal_bundle`.
pub fn compile_and_verify(
    source: &str,
    caller_goal_bytes: Option<&[u8]>,
    export_lean: bool,
) -> Result<CompiledProof, ElabError> {
    let mut budget = KernelBudget::default();

    let (dcert_bytes, goal_bytes, root_name, goal_origin) = if let Some(goal_bytes) =
        caller_goal_bytes
    {
        let (c, g, n) = compile_against_goal(source, goal_bytes, &mut budget)?;
        (c, g, n, "caller")
    } else {
        let module = parse_module(source)?;
        let (_state, root_id, decls) = elaborate_module(&module, None, None)?;
        let elab_root_name = decl_name(&decls, root_id).unwrap_or_else(|| String::from("root"));
        let cert_bundle = CertBundle {
            root_id,
            decls,
        };
        let cert_bytes = encode_dcert(&cert_bundle, &mut budget)?;
        match daoli_goal::encode_goal_bundle(source) {
            Ok(goal_bytes) => {
                let (goal_bundle, _) = decode_dcert(&goal_bytes, &mut budget)?;
                let goal_root_name = decl_name(&goal_bundle.decls, goal_bundle.root_id);
                if goal_root_name.as_deref() != Some(elab_root_name.as_str()) {
                    return Err(ElabError::Kernel(
                        daoli_kernel::KernelError::CertRootGoalMismatch,
                    ));
                }
                (
                    cert_bytes,
                    goal_bytes,
                    goal_root_name.unwrap_or(elab_root_name),
                    "daoli-goal",
                )
            }
            Err(e) if module_uses_m53(&module) => {
                let _ = e;
                let goal_bytes = derive_goal_bytes(&cert_bytes)?;
                (cert_bytes, goal_bytes, elab_root_name, "elaborated-statement")
            }
            Err(e) => return Err(goal_err_to_elab(e)),
        }
    };

    finish_proof(dcert_bytes, goal_bytes, root_name, export_lean, goal_origin)
}

/// Independent kernel replay (ZERO TCB expansion) + optional Lean 4 export.
pub(crate) fn finish_proof(
    dcert_bytes: Vec<u8>,
    goal_bytes: Vec<u8>,
    root_name: String,
    export_lean: bool,
    goal_origin: &'static str,
) -> Result<CompiledProof, ElabError> {
    let mut v_budget = KernelBudget::default();
    let (verified, env) =
        verify_dcert_against_goal_bundle(&dcert_bytes, &goal_bytes, &mut v_budget)?;

    let lean4 = if export_lean && verified.root_eff.is_clean_s1() {
        match export_env_to_lean4_with_budget(&env, verified.root_id, &mut v_budget) {
            Ok(code) => Some(code),
            Err(KernelError::OfferLeanAnchor | KernelError::TaintDrop) => None,
            Err(err) => return Err(err.into()),
        }
    } else {
        None
    };

    Ok(CompiledProof {
        root_id: verified.root_id,
        root_name,
        root_eff: verified.root_eff.clone(),
        dcert_bytes,
        goal_bytes,
        verified,
        lean4,
        goal_origin,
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
        SExpr::Pi { cod: b, .. } | SExpr::Lam { body: b, .. } | SExpr::Not(b) => expr_uses_m53(b),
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
) -> Result<(Vec<u8>, Vec<u8>, String), ElabError> {
    let (goal_bundle, _) = decode_dcert(goal_bytes, budget)?;
    let mut vocab_env = Env::new();
    let mut goal_root: Option<DeclInput> = None;
    for d in &goal_bundle.decls {
        let id = match d {
            DeclInput::Def { id, .. } | DeclInput::Thm { id, .. } => *id,
            DeclInput::Inductive(ind) => ind.id,
            DeclInput::Offer { .. } | DeclInput::Reading { .. } => {
                vocab_env.add_decl(d.clone(), budget)?;
                continue;
            }
        };
        if id == goal_bundle.root_id {
            goal_root = Some(d.clone());
        } else {
            vocab_env.add_decl(d.clone(), budget)?;
        }
    }
    let root_sig = goal_root.ok_or_else(|| {
        ElabError::MissingGoalRoot(String::from("goal bundle missing root declaration"))
    })?;

    // Try parsing as a module first; if source is a single expr/tactic script, elaborate against `root_sig`.
    if let Ok(module) = parse_module(source) {
        if module
            .decls
            .iter()
            .any(|d| matches!(d, SDecl::Def { .. }))
        {
            let (_state, root_id, decls) =
                elaborate_module(&module, Some(&vocab_env), Some(goal_bundle.root_id))?;
            let root_name = decl_name(&decls, root_id).unwrap_or_else(|| String::from("root"));
            let cert_bytes = encode_dcert(&CertBundle { root_id, decls }, budget)?;
            return Ok((cert_bytes, goal_bytes.to_vec(), root_name));
        }
    }

    // Standalone expression or `by { ... }` tactic script against `root_sig`:
    let expr = parse_expr(source)?;
    let mut state = ElabState::new();
    let mut decl_inputs = Vec::new();
    // Seed vocab_env into state by wrapping an empty module
    let (_, _, seeded_decls) = elaborate_module(
        &crate::ast::SModule {
            decls: Vec::new(),
        },
        Some(&vocab_env),
        None,
    )
    .or_else(|e| {
        if matches!(e, ElabError::MissingGoalRoot(_)) {
            Ok((ElabState::new(), 0, Vec::new()))
        } else {
            Err(e)
        }
    })?;
    let _ = seeded_decls;

    // Seed directly via helper
    seed_vocab_into_state(&mut state, &vocab_env, &mut decl_inputs, budget)?;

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
            return Err(ElabError::MissingGoalRoot(String::from(
                "goal root must be Def or Thm",
            )))
        }
    };

    let lp_names: Vec<String> = (0..lp).map(|i| format!("u{}", i)).collect();
    let ep_names: Vec<String> = (0..ep).map(|i| format!("e{}", i)).collect();
    let mut ectx = ElabContext::new(&mut state, lp_names, ep_names);
    let expected_et = term_to_eterm(&ty);
    let mut ctx = Vec::new();
    let (proof_et, proof_eff) = ectx.check(&mut ctx, &expr, &expected_et, &eff, 0)?;
    ectx.resolve_pending_instances()?;
    if !proof_eff.le_taint(&eff) {
        return Err(ElabError::TaintDrop(String::from(
            "proof taint exceeds goal declared_eff",
        )));
    }
    let proof_term = ectx.finalize_eterm(&proof_et)?;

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
    )?;
    Ok((cert_bytes, goal_bytes.to_vec(), name))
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
