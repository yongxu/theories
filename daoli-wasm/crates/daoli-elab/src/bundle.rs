//! `DCERT\x01` bundle compiler, independent `daoli-kernel` verification, and Lean 4 export.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use daoli_kernel::lean_export::export_env_to_lean4_with_budget;
use daoli_kernel::{
    decode_dcert, encode_dcert, verify_dcert_against_goal_bundle, CertBundle, DeclInput, Env,
    KernelBudget, TaintEffect, Term, Totality, VerifiedCert,
};

use crate::ast::SDecl;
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
}

/// Compile a Tri-Surface module (or standalone proof against `caller_goal_bytes`),
/// encode as `"DCERT\x01"`, and verify through independent `daoli_kernel::verify_dcert_against_goal_bundle`.
pub fn compile_and_verify(
    source: &str,
    caller_goal_bytes: Option<&[u8]>,
    export_lean: bool,
) -> Result<CompiledProof, ElabError> {
    let mut budget = KernelBudget::default();

    let (dcert_bytes, goal_bytes, root_name) = if let Some(goal_bytes) = caller_goal_bytes {
        compile_against_goal(source, goal_bytes, &mut budget)?
    } else {
        let module = parse_module(source)?;
        let (_state, root_id, decls) = elaborate_module(&module, None, None)?;
        let root_name = decl_name(&decls, root_id).unwrap_or_else(|| String::from("root"));
        let cert_bundle = CertBundle {
            root_id,
            decls: decls.clone(),
        };
        let goal_bundle = make_goal_bundle(root_id, &decls)?;
        let cert_bytes = encode_dcert(&cert_bundle, &mut budget)?;
        let goal_bytes = encode_dcert(&goal_bundle, &mut budget)?;
        (cert_bytes, goal_bytes, root_name)
    };

    // Independent kernel verification (ZERO TCB expansion!).
    let mut v_budget = KernelBudget::default();
    let (verified, env) =
        verify_dcert_against_goal_bundle(&dcert_bytes, &goal_bytes, &mut v_budget)?;

    let lean4 = if export_lean {
        Some(export_env_to_lean4_with_budget(
            &env,
            verified.root_id,
            &mut v_budget,
        )?)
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

fn decl_name(decls: &[DeclInput], target_id: u32) -> Option<String> {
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

fn make_goal_bundle(root_id: u32, decls: &[DeclInput]) -> Result<CertBundle, ElabError> {
    let mut goal_decls = Vec::with_capacity(decls.len());
    for d in decls {
        match d {
            DeclInput::Thm {
                id,
                name,
                level_params,
                eff_params,
                declared_eff,
                totality,
                ty,
                level_constraints,
                ..
            } if *id == root_id => {
                goal_decls.push(DeclInput::Thm {
                    id: *id,
                    name: name.clone(),
                    level_params: *level_params,
                    eff_params: *eff_params,
                    declared_eff: declared_eff.clone(),
                    totality: *totality,
                    ty: ty.clone(),
                    proof: Term::prop(), // placeholder ignored by verify_dcert_against_goal_bundle
                    level_constraints: level_constraints.clone(),
                });
            }
            DeclInput::Def {
                id,
                name,
                level_params,
                eff_params,
                declared_eff,
                totality,
                ty,
                transparent,
                level_constraints,
                ..
            } if *id == root_id => {
                goal_decls.push(DeclInput::Def {
                    id: *id,
                    name: name.clone(),
                    level_params: *level_params,
                    eff_params: *eff_params,
                    declared_eff: declared_eff.clone(),
                    totality: *totality,
                    ty: ty.clone(),
                    val: Term::prop(), // placeholder ignored by verify_dcert_against_goal_bundle
                    transparent: *transparent,
                    level_constraints: level_constraints.clone(),
                });
            }
            other => goal_decls.push(other.clone()),
        }
    }
    Ok(CertBundle {
        root_id,
        decls: goal_decls,
    })
}
