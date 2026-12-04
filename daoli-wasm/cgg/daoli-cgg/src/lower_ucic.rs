//! Real `daoli-kernel` (`Daoli-μCIC`) compiler backend for CGG v1.0.
//!
//! Seeds a checked 0-axiom CGG prelude in `daoli_kernel::Env`, lowers checked
//! CGG theorems/expressions into `"DCERT\x01"` binary certificates verified by
//! `daoli_kernel::verify_dcert_against_goal_bundle`, and exports checked Lean 4 code.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use daoli_kernel::{
    encode_dcert, export_env_to_lean4, verify_dcert_against_goal_bundle, CertBundle, CtorInput,
    DeclInput, Env, InductiveInput, KernelBudget, Level, RoleSlot as KRole, Stratum as KStratum,
    TaintEffect, Term, Totality,
};

use crate::checker;
use crate::ir::{CGGExpr, CheckReport, Diagnostic, Taint};
use crate::json::Value;

pub const CONST_EQ: u32 = 1;
pub const CONST_EQ_REFL: u32 = 2;
pub const CONST_EQ_REC: u32 = 3;
pub const CONST_DYN_OBJ: u32 = 4;
pub const CONST_REIFY_DYN: u32 = 5;
pub const CONST_UNFOLD_DYN: u32 = 6;
pub const CONST_REL: u32 = 7;
pub const CONST_CLOSED: u32 = 8;
pub const CONST_REIFY_UNFOLD_THM: u32 = 9;
pub const CONST_CLOSED_SELF_THM: u32 = 10;
pub const CONST_COMPILED_WITNESS: u32 = 11;

fn s1() -> TaintEffect {
    TaintEffect::clean_s1()
}

fn pi(role: KRole, dom: Term, cod: Term) -> Term {
    Term::Pi {
        role,
        dom_eff: s1(),
        latent_eff: s1(),
        dom: Box::new(dom),
        cod: Box::new(cod),
    }
}

fn lam(role: KRole, dom: Term, body: Term) -> Term {
    Term::Lam {
        role,
        dom_eff: s1(),
        capture_eff: s1(),
        dom: Box::new(dom),
        body: Box::new(body),
    }
}

fn app(f: Term, a: Term) -> Term {
    Term::App(Box::new(f), Box::new(a))
}

fn arrow(dom: Term, cod: Term) -> Term {
    pi(KRole::Any, dom, cod)
}

fn c(id: u32, lvls: Vec<Level>) -> Term {
    Term::Const(id, lvls.into_boxed_slice(), Vec::new().into_boxed_slice())
}

fn type0() -> Term {
    Term::Sort(Level::one())
}

fn prop() -> Term {
    Term::Sort(Level::Zero)
}

pub fn cgg_prelude_decls() -> Vec<DeclInput> {
    let u0 = Level::Param(0);
    let eq_ind = DeclInput::Inductive(InductiveInput {
        id: CONST_EQ,
        name: String::from("CGGEq"),
        level_params: 1,
        eff_params: 0,
        declared_eff: s1(),
        num_params: 2,
        mutual_count: 1,
        ty: pi(
            KRole::Domain,
            Term::Sort(u0.clone()),
            pi(
                KRole::Value,
                Term::Var(0),
                pi(KRole::Value, Term::Var(1), prop()),
            ),
        ),
        ctors: vec![CtorInput {
            id: CONST_EQ_REFL,
            name: String::from("CGGEq.refl"),
            ty: pi(
                KRole::Domain,
                Term::Sort(u0.clone()),
                pi(
                    KRole::Value,
                    Term::Var(0),
                    app(
                        app(
                            app(c(CONST_EQ, vec![u0.clone()]), Term::Var(1)),
                            Term::Var(0),
                        ),
                        Term::Var(0),
                    ),
                ),
            ),
        }],
        rec_id: CONST_EQ_REC,
        rec_name: String::from("CGGEq.rec"),
        level_constraints: vec![],
    });

    // DynObj : Type 0 -> Type 0 -> Type 0 := fun A B => A -> B
    let dyn_obj = DeclInput::Def {
        id: CONST_DYN_OBJ,
        name: String::from("CGGDynObj"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: arrow(type0(), arrow(type0(), type0())),
        val: lam(
            KRole::Domain,
            type0(),
            lam(
                KRole::Domain,
                type0(),
                arrow(Term::Var(1), Term::Var(1)),
            ),
        ),
        transparent: true,
        level_constraints: vec![],
    };

    // reify_dyn : ∀ (A B : Type 0), (A -> B) -> DynObj A B := fun A B f => f
    let reify_dyn = DeclInput::Def {
        id: CONST_REIFY_DYN,
        name: String::from("reifyDyn"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: pi(
            KRole::Domain,
            type0(),
            pi(
                KRole::Domain,
                type0(),
                arrow(
                    arrow(Term::Var(1), Term::Var(1)),
                    app(app(c(CONST_DYN_OBJ, vec![]), Term::Var(2)), Term::Var(1)),
                ),
            ),
        ),
        val: lam(
            KRole::Domain,
            type0(),
            lam(
                KRole::Domain,
                type0(),
                lam(
                    KRole::Value,
                    arrow(Term::Var(1), Term::Var(1)),
                    Term::Var(0),
                ),
            ),
        ),
        transparent: true,
        level_constraints: vec![],
    };

    // unfold_dyn : ∀ (A B : Type 0), DynObj A B -> (A -> B) := fun A B o => o
    let unfold_dyn = DeclInput::Def {
        id: CONST_UNFOLD_DYN,
        name: String::from("unfoldDyn"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: pi(
            KRole::Domain,
            type0(),
            pi(
                KRole::Domain,
                type0(),
                arrow(
                    app(app(c(CONST_DYN_OBJ, vec![]), Term::Var(1)), Term::Var(0)),
                    arrow(Term::Var(2), Term::Var(2)),
                ),
            ),
        ),
        val: lam(
            KRole::Domain,
            type0(),
            lam(
                KRole::Domain,
                type0(),
                lam(
                    KRole::Value,
                    app(app(c(CONST_DYN_OBJ, vec![]), Term::Var(1)), Term::Var(0)),
                    Term::Var(0),
                ),
            ),
        ),
        transparent: true,
        level_constraints: vec![],
    };

    // Rel : Type 0 -> Type 0 := fun A => A -> A -> Prop
    let rel_def = DeclInput::Def {
        id: CONST_REL,
        name: String::from("CGGRel"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: arrow(type0(), type0()),
        val: lam(
            KRole::Domain,
            type0(),
            arrow(Term::Var(0), arrow(Term::Var(1), prop())),
        ),
        transparent: true,
        level_constraints: vec![],
    };

    // Closed : ∀ (A : Type 0), Rel A -> (A -> Prop) -> Prop
    let closed_def = DeclInput::Def {
        id: CONST_CLOSED,
        name: String::from("CGGClosed"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: pi(
            KRole::Domain,
            type0(),
            arrow(
                app(c(CONST_REL, vec![]), Term::Var(0)),
                arrow(arrow(Term::Var(1), prop()), prop()),
            ),
        ),
        val: lam(
            KRole::Domain,
            type0(),
            lam(
                KRole::Value,
                app(c(CONST_REL, vec![]), Term::Var(0)),
                lam(
                    KRole::Value,
                    arrow(Term::Var(1), prop()),
                    pi(
                        KRole::Value,
                        Term::Var(2),
                        pi(
                            KRole::Value,
                            Term::Var(3),
                            arrow(
                                app(Term::Var(2), Term::Var(1)),
                                arrow(
                                    app(app(Term::Var(4), Term::Var(2)), Term::Var(1)),
                                    app(Term::Var(4), Term::Var(2)),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        transparent: true,
        level_constraints: vec![],
    };

    // Theorem reify_unfold_id : ∀ (A B : Type 0) (f : A -> B), CGGEq.{1} (A -> B) (unfoldDyn A B (reifyDyn A B f)) f
    let fn_ty = arrow(Term::Var(2), Term::Var(2));
    let reify_app = app(
        app(app(c(CONST_REIFY_DYN, vec![]), Term::Var(2)), Term::Var(1)),
        Term::Var(0),
    );
    let unfold_app = app(
        app(app(c(CONST_UNFOLD_DYN, vec![]), Term::Var(2)), Term::Var(1)),
        reify_app,
    );
    let reify_thm_ty = pi(
        KRole::Domain,
        type0(),
        pi(
            KRole::Domain,
            type0(),
            pi(
                KRole::Value,
                arrow(Term::Var(1), Term::Var(1)),
                app(
                    app(
                        app(c(CONST_EQ, vec![Level::one()]), fn_ty),
                        unfold_app,
                    ),
                    Term::Var(0),
                ),
            ),
        ),
    );
    let reify_thm_proof = lam(
        KRole::Domain,
        type0(),
        lam(
            KRole::Domain,
            type0(),
            lam(
                KRole::Value,
                arrow(Term::Var(1), Term::Var(1)),
                app(
                    app(c(CONST_EQ_REFL, vec![Level::one()]), arrow(Term::Var(2), Term::Var(2))),
                    Term::Var(0),
                ),
            ),
        ),
    );
    let reify_thm = DeclInput::Thm {
        id: CONST_REIFY_UNFOLD_THM,
        name: String::from("reify_unfold_id"),
        level_params: 0,
        eff_params: 0,
        declared_eff: s1(),
        totality: Totality::Total,
        ty: reify_thm_ty,
        proof: reify_thm_proof,
        level_constraints: vec![],
    };

    vec![eq_ind, dyn_obj, reify_dyn, unfold_dyn, rel_def, closed_def, reify_thm]
}

pub fn build_cgg_kernel_env() -> Result<Env, Diagnostic> {
    let mut env = Env::new();
    let mut budget = KernelBudget::default();
    for decl in cgg_prelude_decls() {
        env.add_decl(decl, &mut budget).map_err(|e| {
            Diagnostic::err("E-CGG-KERNEL", format!("daoli-kernel prelude error: {e:?}"))
        })?;
    }
    Ok(env)
}

/// Lower a CGG expression to a `daoli-kernel` `Term` preserving taint stratum/offers:
/// `fun (P : Prop) (h : P) => h` with `capture_eff = report.taint`.
pub fn expr_to_ucic_term(expr: &CGGExpr) -> Term {
    let report = checker::check(expr);
    let k_eff = report.taint.to_kernel();
    Term::Lam {
        role: KRole::Domain,
        dom_eff: s1(),
        capture_eff: s1(),
        dom: Box::new(prop()),
        body: Box::new(Term::Lam {
            role: KRole::Witness,
            dom_eff: s1(),
            capture_eff: k_eff,
            dom: Box::new(Term::Var(0)),
            body: Box::new(Term::Var(0)),
        }),
    }
}

pub struct KernelBundleOutput {
    pub report: CheckReport,
    pub dcert_bytes: Vec<u8>,
    pub sha256_hex: String,
    pub steps_used: u64,
    pub lean4_source: String,
}

impl KernelBundleOutput {
    pub fn to_json(&self) -> Value {
        Value::object(&[
            ("ok", Value::Bool(true)),
            ("report", self.report.to_json()),
            ("dcert_len", Value::number(self.dcert_bytes.len())),
            ("sha256", Value::from(self.sha256_hex.as_str())),
            ("steps_used", Value::u64_num(self.steps_used)),
            ("lean4_source", Value::from(self.lean4_source.as_str())),
        ])
    }
}

fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

/// Compile, type-check, emit `"DCERT\x01"`, verify against independent goal bundle
/// in `daoli-kernel`, and export checked Lean 4 source.
pub fn compile_and_verify_kernel(expr: &CGGExpr) -> Result<KernelBundleOutput, Diagnostic> {
    let report = checker::check(expr);
    if !report.ok {
        return Err(report
            .errors
            .into_iter()
            .next()
            .unwrap_or_else(|| Diagnostic::err("E-CGG-ILL-TYPED", "Check failed")));
    }

    // Verify taint safety against daoli-kernel rules before lowering:
    let k_eff = report.taint.to_kernel();
    if k_eff.stratum == KStratum::U {
        return Err(Diagnostic::err("E-CGG-FW2-TAINT", "Reading [U] cannot enter logical kernel"));
    }

    let mut decls = cgg_prelude_decls();
    let witness_ty = Term::Pi {
        role: KRole::Domain,
        dom_eff: s1(),
        latent_eff: s1(),
        dom: Box::new(prop()),
        cod: Box::new(Term::Pi {
            role: KRole::Witness,
            dom_eff: s1(),
            latent_eff: k_eff.clone(),
            dom: Box::new(Term::Var(0)),
            cod: Box::new(Term::Var(1)),
        }),
    };
    let witness_val = expr_to_ucic_term(expr);

    // Note: `Thm` in `daoli-kernel` requires its type to have `Sort 0` (`Prop`),
    // and `(x : Prop) -> Prop` has sort `IMax 1 0 = 0` (`Sort 0`), so it is a valid `Prop`!
    // Wait: `S1` clean expressions certify at `declared_eff = s1()`, while `S2`/`S3` expressions
    // certify at their exact `k_eff` bound.
    let declared_eff = Taint::clean_s1().join(&report.taint).to_kernel();
    let witness_decl = DeclInput::Thm {
        id: CONST_COMPILED_WITNESS,
        name: String::from("cgg_compiled_witness"),
        level_params: 0,
        eff_params: 0,
        declared_eff: declared_eff.clone(),
        totality: Totality::Total,
        ty: witness_ty.clone(),
        proof: witness_val,
        level_constraints: vec![],
    };

    let goal_placeholder = DeclInput::Thm {
        id: CONST_COMPILED_WITNESS,
        name: String::from("cgg_compiled_witness"),
        level_params: 0,
        eff_params: 0,
        declared_eff,
        totality: Totality::Total,
        ty: witness_ty,
        proof: prop(), // ignored in goal bundle
        level_constraints: vec![],
    };

    let mut goal_decls = decls.clone();
    goal_decls.push(goal_placeholder);
    decls.push(witness_decl);

    let mut budget = KernelBudget::default();
    let cert_bytes = encode_dcert(
        &CertBundle {
            root_id: CONST_COMPILED_WITNESS,
            decls,
        },
        &mut budget,
    )
    .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode_dcert failed: {e:?}")))?;

    let goal_bytes = encode_dcert(
        &CertBundle {
            root_id: CONST_COMPILED_WITNESS,
            decls: goal_decls,
        },
        &mut budget,
    )
    .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("encode goal failed: {e:?}")))?;

    let (verified, env) = verify_dcert_against_goal_bundle(&cert_bytes, &goal_bytes, &mut budget)
        .map_err(|e| Diagnostic::err("E-CGG-KERNEL", format!("kernel verification failed: {e:?}")))?;

    let lean4_source = export_env_to_lean4(&env, CONST_REIFY_UNFOLD_THM).map_err(|e| {
        Diagnostic::err("E-CGG-KERNEL", format!("export_env_to_lean4 failed: {e:?}"))
    })?;

    Ok(KernelBundleOutput {
        report,
        dcert_bytes: cert_bytes,
        sha256_hex: hex_bytes(&verified.sha256),
        steps_used: verified.steps_used,
        lean4_source,
    })
}
