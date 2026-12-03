//! PRC5 audit regressions: soundness, effect preservation, bounded export and certificates.
use daoli_kernel::check::LocalEntry;
use daoli_kernel::lean_export::export_env_to_lean4_with_budget;
use daoli_kernel::*;

fn clean() -> TaintEffect { TaintEffect::clean_s1() }
fn marked() -> TaintEffect { TaintEffect::s2([7].into()) }
fn c(id: u32) -> Term { Term::const_simple(id) }
fn v(i: u32) -> Term { Term::var(i) }
fn pi(dom: Term, cod: Term) -> Term { Term::pi_clean(RoleSlot::Value, dom, cod) }
fn lam(dom: Term, body: Term) -> Term { Term::lam_clean(RoleSlot::Value, dom, body) }
fn epi(dom: Term, cod: Term, eff: &TaintEffect) -> Term {
    Term::Pi { role: RoleSlot::Value, dom_eff: eff.clone(), latent_eff: eff.clone(), dom: Box::new(dom), cod: Box::new(cod) }
}
fn elam(dom: Term, body: Term, eff: &TaintEffect) -> Term {
    Term::Lam { role: RoleSlot::Value, dom_eff: eff.clone(), capture_eff: eff.clone(), dom: Box::new(dom), body: Box::new(body) }
}
fn apps(head: Term, args: impl IntoIterator<Item=Term>) -> Term { args.into_iter().fold(head, Term::app) }
fn definition(id: u32, ty: Term, val: Term) -> DeclInput {
    DeclInput::Def { id, name: format!("d{id}"), level_params: 0, eff_params: 0, declared_eff: clean(), totality: Totality::Total, ty, val, transparent: false, level_constraints: vec![] }
}
fn family(id: u32, ty: Term, ctors: Vec<Term>) -> DeclInput {
    DeclInput::Inductive(InductiveInput { id, name: format!("I{id}"), level_params: 0, eff_params: 0, declared_eff: clean(), num_params: 0, mutual_count: 1, ty, ctors: ctors.into_iter().enumerate().map(|(i, ty)| CtorInput { id: id + 1 + i as u32, name: format!("mk{i}"), ty }).collect(), rec_id: id + 9, rec_name: format!("I{id}.rec"), level_constraints: vec![] })
}
fn bool_env() -> Env {
    let mut env = Env::new();
    env.add_decl(family(1, Term::type0(), vec![c(1), c(1)]), &mut KernelBudget::default()).unwrap();
    env
}
fn check(env: &Env, term: &Term, ty: &Term, eff: &TaintEffect) -> Result<(), KernelError> {
    check_closed_term(env, term, ty, eff, &mut KernelBudget::default()).map(|_| ())
}

#[test]
fn test_a1_mentions_const_normalized_binder_let_positivity() {
    for negative in [false, true] {
        let mut env = bool_env();
        // Put the local alias inside the field's domain so `check_strict_positivity`
        // hands the full `Pi`/`Let` domain directly to `mentions_const_normalized`.
        let inner = Term::let_in(Term::type0(), if negative { c(20) } else { c(1) }, pi(v(0), c(1)));
        let dom_with_binder_let = pi(c(1), inner);
        let field = pi(dom_with_binder_let, c(1));
        let result = env.add_decl(family(20, Term::type0(), vec![pi(field, c(20))]), &mut KernelBudget::default());
        if negative { assert_eq!(result, Err(KernelError::NonStrictlyPositive)); }
        else { result.expect("a local let beneath a binder must not cause a false positivity rejection"); }
    }
}

#[test]
fn test_a2_inductive_app_rejects_non_identity_eff_vars() {
    for effect in [TaintEffect::eff_var(Stratum::S1, 0), marked(), clean()] {
        let mut env = Env::new();
        let mut input = family(20, Term::type0(), vec![Term::const_with(20, vec![], vec![effect.clone()])]);
        let DeclInput::Inductive(ind) = &mut input else { unreachable!() };
        ind.eff_params = 1;
        ind.declared_eff = marked().join(&TaintEffect::eff_var(Stratum::S1, 0)).unwrap();
        let result = env.add_decl(input, &mut KernelBudget::default());
        if effect == TaintEffect::eff_var(Stratum::S1, 0) { result.expect("identity effect parameter must remain valid"); }
        else { assert_eq!(result, Err(KernelError::InvalidInductiveHead)); }
    }
}

#[test]
fn test_a3_eta_rejects_mismatched_effect_and_non_pi() {
    let env = bool_env();
    for (other_ty, dom_eff, capture_eff, expected) in [
        (epi(c(1), c(1), &marked()), marked(), clean(), false),
        (epi(c(1), c(1), &marked()), clean(), marked(), false),
        (c(1), clean(), clean(), false),
        (pi(c(1), c(1)), clean(), clean(), true),
    ] {
        let eta = Term::Lam { role: RoleSlot::Value, dom_eff, capture_eff, dom: Box::new(c(1)), body: Box::new(Term::app(v(1), v(0))) };
        let mut ctx = vec![LocalEntry { ty: other_ty, eff: clean(), val: None }];
        for (left, right) in [(&eta, v(0)), (&v(0), eta.clone())] {
            assert_eq!(is_def_eq_with_ctx(&env, &mut ctx, left, &right, &mut KernelBudget::default()).unwrap(), expected);
            assert_eq!(ctx.len(), 1, "conversion must restore the caller context");
        }
    }
    let mut ctx = vec![LocalEntry { ty: pi(c(1), c(1)), eff: clean(), val: None }];
    let wrong_dom = lam(Term::prop(), Term::app(v(1), v(0)));
    assert!(!is_def_eq_with_ctx(&env, &mut ctx, &wrong_dom, &v(0), &mut KernelBudget::default()).unwrap());
}

#[test]
fn test_a3_conversion_restores_context_on_budget_errors() {
    let env = bool_env();
    let term = lam(c(1), lam(c(1), v(0)));
    let mut errors = 0;
    for traversals in 0..100 {
        let mut ctx = vec![LocalEntry { ty: c(1), eff: marked(), val: Some(c(2)) }];
        let mut budget = KernelBudget::tight(200_000, 4096, traversals, 1024);
        if is_def_eq_with_ctx(&env, &mut ctx, &term, &term, &mut budget).is_err() { errors += 1; }
        assert_eq!(ctx.len(), 1, "conversion leaked a binder at traversal budget {traversals}");
        assert_eq!(ctx[0].ty, c(1));
        assert_eq!(ctx[0].val, Some(c(2)));
        assert_eq!(ctx[0].eff, marked());
    }
    assert!(errors > 0);
}

#[test]
fn test_a4_finish_lam_dom_eff_and_check_closed_term_scan() {
    let env = bool_env();
    let term = Term::Lam { role: RoleSlot::Value, dom_eff: marked(), capture_eff: clean(), dom: Box::new(c(1)), body: Box::new(c(2)) };
    let (ty, eff) = infer_type_with_ctx(&env, &mut vec![], &term, &mut KernelBudget::default()).unwrap();
    assert_eq!(eff, marked(), "domain annotations contribute to the lambda effect");
    assert_eq!(check(&env, &term, &ty, &clean()), Err(KernelError::TaintDrop));
    check(&env, &term, &ty, &marked()).unwrap();
    let invalid = TaintEffect { stratum: Stratum::S1, offers: [7].into(), eff_vars: Default::default() };
    assert_eq!(check(&env, &c(2), &c(1), &invalid), Err(KernelError::TaintDrop));
    assert_eq!(check(&env, &c(2), &c(1), &TaintEffect::reading_u()), Err(KernelError::ReadImport));
    assert_eq!(check(&env, &Term::sort(Level::param(0)), &Term::sort(Level::succ(Level::param(0))), &clean()), Err(KernelError::LevelParamOutOfScope { param: 0, scope: 0 }));
    let mut hidden = lam(c(1), c(2));
    let Term::Lam { dom_eff, .. } = &mut hidden else { unreachable!() };
    *dom_eff = TaintEffect::reading_u();
    assert_eq!(check(&env, &Term::let_in(pi(c(1), c(1)), hidden, c(2)), &c(1), &clean()), Err(KernelError::ReadImport));
    let scoped = Term::Lam { role: RoleSlot::Value, dom_eff: TaintEffect::eff_var(Stratum::S1, 0), capture_eff: clean(), dom: Box::new(c(1)), body: Box::new(c(2)) };
    assert_eq!(check(&env, &scoped, &pi(c(1), c(1)), &clean()), Err(KernelError::EffVarOutOfScope { var: 0, scope: 0 }));
    // The independently supplied expected type is scanned before conversion.
    let hidden_goal = Term::let_in(Term::sort(Level::succ(Level::param(0))), Term::sort(Level::param(0)), c(1));
    assert_eq!(check(&env, &c(2), &hidden_goal, &clean()), Err(KernelError::LevelParamOutOfScope { param: 0, scope: 0 }));
}

#[test]
fn test_a4_let_capture_includes_domain_type_effect() {
    let mut env = bool_env();
    let mut alias = definition(20, Term::type0(), c(1));
    let DeclInput::Def { declared_eff, transparent, .. } = &mut alias else { unreachable!() };
    *declared_eff = marked(); *transparent = true;
    env.add_decl(alias, &mut KernelBudget::default()).unwrap();
    let term = Term::let_in(c(20), c(2), lam(c(1), v(1)));
    assert_eq!(infer_type_with_ctx(&env, &mut vec![], &term, &mut KernelBudget::default()), Err(KernelError::CaptureEffMismatch));
}

#[test]
fn test_a5_iota_ih_callback_preserves_tainted_capture_eff() {
    // Check both declared concrete taint and substitution of an effect parameter.
    for polymorphic in [false, true] {
        let mut env = bool_env();
        let eff = marked();
        let declaration_eff = if polymorphic { TaintEffect::eff_var(Stratum::S1, 0) } else { eff.clone() };
        let declaration_args = if polymorphic { vec![declaration_eff.clone()] } else { vec![] };
        let actual_args = if polymorphic { vec![eff.clone()] } else { vec![] };
        let declaration_levels = if polymorphic { vec![Level::param(0)] } else { vec![] };
        let actual_levels = if polymorphic { vec![Level::one()] } else { vec![] };
        let dc = |id| Term::const_with(id, declaration_levels.clone(), declaration_args.clone());
        let ac = |id| Term::const_with(id, actual_levels.clone(), actual_args.clone());
        let domain = if polymorphic { Term::type0() } else { c(1) };
        let declaration_domain = if polymorphic { Term::sort(Level::param(0)) } else { c(1) };
        let family_type = if polymorphic { Term::sort(Level::succ(Level::param(0))) } else { Term::type0() };
        let field_ty = epi(domain.clone(), ac(20), &eff);
        let declaration_field = epi(declaration_domain, dc(20), &declaration_eff);
        let mut tree = family(20, family_type, vec![dc(20), epi(declaration_field, dc(20), &declaration_eff)]);
        let DeclInput::Inductive(ind) = &mut tree else { unreachable!() };
        ind.declared_eff = declaration_eff;
        ind.eff_params = u32::from(polymorphic);
        ind.level_params = u32::from(polymorphic);
        env.add_decl(tree, &mut KernelBudget::default()).expect("effectful recursive family");
        let ih_ty = epi(domain.clone(), c(1), &eff);
        let mut selector = definition(40, epi(ih_ty.clone(), c(1), &eff), elam(ih_ty.clone(), c(2), &eff));
        let DeclInput::Def { declared_eff, .. } = &mut selector else { unreachable!() };
        *declared_eff = eff.clone();
        env.add_decl(selector, &mut KernelBudget::default()).unwrap();
        let motive = elam(ac(20), c(1), &eff);
        let minor = elam(field_ty, elam(ih_ty, Term::app(c(40), v(0)), &eff), &eff);
        let major = Term::app(ac(22), elam(domain, ac(21), &eff));
        let mut rec_levels = actual_levels;
        rec_levels.push(Level::one());
        let term = apps(Term::const_with(29, rec_levels, actual_args), [motive, c(2), minor, major]);
        let (before_ty, before_eff) = infer_type_with_ctx(&env, &mut vec![], &term, &mut KernelBudget::default()).expect("recursor application before iota");
        let reduced = whnf_with_ctx(&env, &[], &term, &mut KernelBudget::default()).unwrap();
        let Term::App(_, callback) = &reduced else { panic!("expected opaque selector applied to synthesized IH"); };
        let Term::Lam { capture_eff, .. } = &**callback else { panic!("expected synthesized callback lambda"); };
        assert_eq!(capture_eff, &eff);
        let (after_ty, after_eff) = infer_type_with_ctx(&env, &mut vec![], &reduced, &mut KernelBudget::default()).expect("iota must preserve typing");
        assert!(is_def_eq_with_ctx(&env, &mut vec![], &before_ty, &after_ty, &mut KernelBudget::default()).unwrap());
        assert!(after_eff.le_taint(&before_eff));
    }
}

#[test]
fn test_a6_lean_export_deep_skewed_term_budgeted_no_overflow() {
    let mut env = bool_env();
    env.add_decl(definition(20, pi(c(1), c(1)), lam(c(1), v(0))), &mut KernelBudget::default()).unwrap();
    let mut deep = c(2);
    for _ in 0..5_000 { deep = Term::app(c(20), deep); }
    let mut large = KernelBudget::default();
    large.max_depth = 6_000;
    large.max_traversals = 100_000_000;
    large.max_alloc_bytes = 512 * 1024 * 1024;
    env.add_decl(definition(21, c(1), deep), &mut large).unwrap();
    for mut budget in [KernelBudget::tight(200_000, 4096, 1_000_000, 512), KernelBudget::tight(200_000, 4096, 100, 6_000)] {
        assert!(matches!(export_env_to_lean4_with_budget(&env, 21, &mut budget), Err(KernelError::LimitDepth | KernelError::LimitTraversal)));
    }
    let mut large = KernelBudget::default(); large.max_depth = 6_000;
    let exported = export_env_to_lean4_with_budget(&env, 21, &mut large).expect("iterative exporter handles deep terms when allowed");
    assert_eq!(exported.matches("@d20").count(), 5_000);
}

#[test]
fn test_a6_export_parameter_telescope_let_and_alias_expand() {
    // Verifies `inductive_type` expands both a telescope `let` and a transparent alias
    // referencing preceding parameters cleanly (while `test_a6_export_iterative_deep_term_budgeted`
    // directly exercises iterative heap-frame defunctionalization on 5,000-deep terms).
    let mut env = Env::new();
    let alias_ty = pi(Term::type0(), Term::sort(Level::succ(Level::one())));
    let alias_val = lam(Term::type0(), pi(v(0), Term::type0()));
    env.add_decl(
        DeclInput::Def {
            id: 19,
            name: "ParamTail".into(),
            level_params: 0,
            eff_params: 0,
            declared_eff: clean(),
            totality: Totality::Total,
            ty: alias_ty,
            val: alias_val,
            transparent: true,
            level_constraints: vec![],
        },
        &mut KernelBudget::default(),
    )
    .unwrap();
    let tail = Term::let_in(Term::type0(), v(0), Term::app(c(19), v(0)));
    let mut input = family(20, pi(Term::type0(), tail), vec![]);
    let DeclInput::Inductive(ind) = &mut input else { unreachable!() };
    ind.num_params = 2;
    env.add_decl(input, &mut KernelBudget::default()).unwrap();
    let export = export_env_to_lean4(&env, 20).expect("let + alias telescope references the preceding parameter");
    assert!(export.contains("(_x0 : Type) (_x1 : _x0) : Type"), "{export}");
}

fn cert_bytes(input: DeclInput) -> Vec<u8> {
    encode_dcert(&CertBundle { root_id: 20, decls: vec![input] }, &mut KernelBudget::default()).unwrap()
}
fn rehash(bytes: &mut [u8]) {
    let end = bytes.len() - 32;
    let hash = Sha256::digest(&bytes[..end]);
    bytes[end..].copy_from_slice(&hash);
}

// A closed caller goal uses a separate bundle with zero parameter arities.
fn verify_closed_goal(bytes: &[u8], ty: &Term, eff: &TaintEffect, budget: &mut KernelBudget)
    -> Result<(VerifiedCert, Env), KernelError>
{
    let mut goal = definition(20, ty.clone(), Term::prop());
    let DeclInput::Def { declared_eff, .. } = &mut goal else { unreachable!() };
    *declared_eff = eff.clone();
    verify_dcert_against_goal_bundle(bytes, &cert_bytes(goal), budget)
}

#[test]
fn test_a7_dcert_rejects_unsorted_duplicate_taint_and_polymorphic_root() {
    let mut input = definition(20, Term::type0(), Term::prop());
    let DeclInput::Def { declared_eff, eff_params, name, .. } = &mut input else { unreachable!() };
    *name = "root".into(); *eff_params = 2;
    *declared_eff = TaintEffect { stratum: Stratum::S2, offers: [7, 11].into(), eff_vars: [0, 1].into() };
    let bytes = cert_bytes(input);
    decode_dcert(&bytes, &mut KernelBudget::default()).unwrap();
    // Header 18 bytes; Def tag/id/string/parameter counts precede declared effect.
    let taint_offset = 18 + 1 + 4 + 4 + 4 + 4 + 4;
    assert_eq!(bytes[taint_offset], Stratum::S2.to_u8());
    for offset in [taint_offset + 5, taint_offset + 5 + 8 + 4] {
        for duplicate in [false, true] {
            let mut bad = bytes.clone();
            let first = bad[offset..offset+4].to_vec();
            let second = bad[offset+4..offset+8].to_vec();
            bad[offset..offset+4].copy_from_slice(&second);
            bad[offset+4..offset+8].copy_from_slice(if duplicate { &second } else { &first });
            rehash(&mut bad);
            assert!(matches!(decode_dcert(&bad, &mut KernelBudget::default()), Err(KernelError::CertInvalidTag { .. })));
        }
    }
    for (levels, effects) in [(0, 0), (1, 0), (0, 1)] {
        let mut root = definition(20, Term::type0(), Term::prop());
        let DeclInput::Def { level_params, eff_params, .. } = &mut root else { unreachable!() };
        *level_params = levels; *eff_params = effects;
        let bytes = cert_bytes(root);
        let result = verify_closed_goal(&bytes, &Term::type0(), &clean(), &mut KernelBudget::default());
        if levels == 0 && effects == 0 {
            result.unwrap();
            let open_goal = Term::let_in(Term::type0(), Term::sort(Level::param(0)), Term::type0());
            assert_eq!(verify_closed_goal(&bytes, &open_goal, &clean(), &mut KernelBudget::default()).unwrap_err(), KernelError::LevelParamOutOfScope { param: 0, scope: 0 });
            let mut reading = pi(Term::prop(), Term::prop());
            let Term::Pi { dom_eff, .. } = &mut reading else { unreachable!() };
            *dom_eff = TaintEffect::reading_u();
            let reading_goal = Term::let_in(Term::type0(), reading, Term::type0());
            assert_eq!(verify_closed_goal(&bytes, &reading_goal, &clean(), &mut KernelBudget::default()).unwrap_err(), KernelError::ReadImport);
            assert_eq!(verify_closed_goal(&bytes, &Term::type0(), &TaintEffect::reading_u(), &mut KernelBudget::default()).unwrap_err(), KernelError::ReadImport);
            assert_eq!(verify_closed_goal(&bytes, &Term::type0(), &TaintEffect::eff_var(Stratum::S1, 0), &mut KernelBudget::default()).unwrap_err(), KernelError::EffVarOutOfScope { var: 0, scope: 0 });
        } else { assert_eq!(result.unwrap_err(), KernelError::CertRootGoalMismatch); }
    }
    // Even a parameterized goal must give the verifier a closed effect bound.
    let mut root = definition(20, Term::type0(), Term::prop());
    let DeclInput::Def { declared_eff, eff_params, .. } = &mut root else { unreachable!() };
    *eff_params = 1;
    *declared_eff = TaintEffect::eff_var(Stratum::S1, 0);
    let bytes = cert_bytes(root);
    assert_eq!(
        verify_dcert_against_goal_bundle(&bytes, &bytes, &mut KernelBudget::default()).unwrap_err(),
        KernelError::EffVarOutOfScope { var: 0, scope: 0 }
    );
    let bytes = cert_bytes(family(20, Term::type0(), vec![c(20)]));
    assert_eq!(verify_closed_goal(&bytes, &Term::type0(), &clean(), &mut KernelBudget::default()).unwrap_err(), KernelError::CertRootGoalMismatch);
}

#[test]
fn test_p1_constructor_universe_predicativity_box_rejected() {
    let result = Env::new().add_decl(family(20, Term::type0(), vec![pi(Term::type0(), c(20))]), &mut KernelBudget::default());
    assert_eq!(result, Err(KernelError::InvalidConstructorType));
    Env::new().add_decl(family(20, Term::sort(Level::succ(Level::one())), vec![pi(Term::type0(), c(20))]), &mut KernelBudget::default()).expect("Box at Type 1 is predicatively valid");
}

#[test]
fn test_p1_proof_irrelevance_distinct_props_rejected() {
    let mut env = Env::new();
    for id in [20, 40] { env.add_decl(family(id, Term::prop(), vec![c(id), c(id)]), &mut KernelBudget::default()).unwrap(); }
    assert!(!is_def_eq_with_ctx(&env, &mut vec![], &c(21), &c(41), &mut KernelBudget::default()).unwrap());
    assert!(is_def_eq_with_ctx(&env, &mut vec![], &c(21), &c(22), &mut KernelBudget::default()).unwrap());
}
