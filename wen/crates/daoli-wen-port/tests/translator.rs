//! The translator on small hand-made declarations: a definition, a theorem, an indexed
//! inductive with a recursive constructor and uses of recursors, through both checkers and
//! back; and one refused construct of each kind.

use std::collections::BTreeMap;

use daoli_kernel_v2::{
    ConstId, CtorInputV2, DeclInputV2, DeclKindV2, DeclV2, Env, InductiveInputV2, KernelBudget, Level,
    PrecondExpr, PrecondHeader, RoleSlot, StageOpenCert, Term, Totality, WallTaint,
};
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_port::measure::{referee_unit, Faith, Timings};
use daoli_wen_port::port::{PortState, Refusal, Status};
use daoli_wen_port::translate::{Construct, DeclSource, Miss, UnitBuilder};
use daoli_wen_ti::{Body, Role, Store, Wall};

const N: ConstId = 1;
const Z: ConstId = 2;
const S: ConstId = 3;
const N_REC: ConstId = 4;
const EV: ConstId = 5;
const EV0: ConstId = 6;
const EVSS: ConstId = 7;
const EV_REC: ConstId = 8;
const DBL: ConstId = 9;
const DBL_EV: ConstId = 10;
const EV_ADD2: ConstId = 11;

fn c(id: ConstId) -> Term {
    Term::const_simple(id)
}
fn app(f: Term, a: Term) -> Term {
    Term::app(f, a)
}
fn apps(f: Term, args: Vec<Term>) -> Term {
    args.into_iter().fold(f, Term::app)
}
fn pi(d: Term, b: Term) -> Term {
    Term::pi(RoleSlot::Value, d, b)
}
fn lam(d: Term, b: Term) -> Term {
    Term::lam(RoleSlot::Value, d, b)
}
fn s(t: Term) -> Term {
    app(c(S), t)
}
fn ev(t: Term) -> Term {
    app(c(EV), t)
}
fn v(i: u32) -> Term {
    Term::Var(i)
}

fn ind(id: ConstId, name: &str, ty: Term, ctors: Vec<(ConstId, &str, Term)>, rec: ConstId) -> DeclInputV2 {
    DeclInputV2::Inductive(InductiveInputV2 {
        id,
        name: String::from(name),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        num_params: 0,
        ty,
        ctors: ctors.into_iter().map(|(id, n, ty)| CtorInputV2 { id, name: String::from(n), ty }).collect(),
        rec_id: rec,
        rec_name: format!("{name}.rec"),
    })
}

fn def(id: ConstId, name: &str, ty: Term, val: Term) -> DeclInputV2 {
    DeclInputV2::Def {
        id,
        name: String::from(name),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty,
        val,
        transparent: true,
    }
}

fn thm(id: ConstId, name: &str, ty: Term, proof: Term) -> DeclInputV2 {
    DeclInputV2::Theorem {
        id,
        name: String::from(name),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty,
        proof,
    }
}

/// `N` (zero, succ), the indexed family `Ev : N → Prop` with the recursive constructor
/// `evss : ∀ n, Ev n → Ev (s (s n))`, `dbl` by `N.rec`, `∀ n, Ev (dbl n)` by `N.rec`, and
/// `∀ a, Ev a → Ev (s (s a))` by `Ev.rec`; each one checked by kernel-v2 on entry.
fn hand_made() -> Env {
    let n = c(N);
    let mut env = Env::new();
    let mut b = KernelBudget::default();
    let decls = vec![
        ind(N, "N", Term::type0(), vec![(Z, "N.z", n.clone()), (S, "N.s", pi(n.clone(), n.clone()))], N_REC),
        ind(
            EV,
            "Ev",
            pi(n.clone(), Term::prop()),
            vec![(EV0, "Ev.ev0", ev(c(Z))), (EVSS, "Ev.evss", pi(n.clone(), pi(ev(v(0)), ev(s(s(v(1)))))))],
            EV_REC,
        ),
        def(
            DBL,
            "dbl",
            pi(n.clone(), n.clone()),
            lam(
                n.clone(),
                apps(
                    Term::const_with(N_REC, vec![Level::one()]),
                    vec![lam(n.clone(), n.clone()), c(Z), lam(n.clone(), lam(n.clone(), s(s(v(0))))), v(0)],
                ),
            ),
        ),
        thm(
            DBL_EV,
            "dbl_ev",
            pi(n.clone(), ev(app(c(DBL), v(0)))),
            lam(
                n.clone(),
                apps(
                    Term::const_with(N_REC, vec![Level::Zero]),
                    vec![
                        lam(n.clone(), ev(app(c(DBL), v(0)))),
                        c(EV0),
                        lam(n.clone(), lam(ev(app(c(DBL), v(0))), apps(c(EVSS), vec![app(c(DBL), v(1)), v(0)]))),
                        v(0),
                    ],
                ),
            ),
        ),
        thm(
            EV_ADD2,
            "ev_add2",
            pi(n.clone(), pi(ev(v(0)), ev(s(s(v(1)))))),
            lam(
                n.clone(),
                lam(
                    ev(v(0)),
                    apps(
                        c(EV_REC),
                        vec![
                            lam(n.clone(), lam(ev(v(0)), ev(s(s(v(1)))))),
                            apps(c(EVSS), vec![c(Z), c(EV0)]),
                            lam(
                                n.clone(),
                                lam(ev(v(0)), lam(ev(s(s(v(1)))), apps(c(EVSS), vec![s(s(v(2))), v(0)]))),
                            ),
                            v(1),
                            v(0),
                        ],
                    ),
                ),
            ),
        ),
    ];
    for d in decls {
        env.add_decl(d, &mut b).expect("kernel-v2 accepts the hand-made declaration");
    }
    env
}

#[test]
fn hand_made_declarations_cross_both_checkers_and_come_back_the_same() {
    let env = hand_made();
    let mut store = Store::new(WenLiLaw);
    let mut st = PortState::new();
    let ids = [N, EV, DBL, DBL_EV, EV_ADD2];
    st.port_group(&mut store, &env, "hand", &ids);
    for id in ids {
        assert!(matches!(st.status.get(&id), Some(Status::Admitted(_))), "{id}: {:?}", st.status.get(&id));
        assert!(st.translated.contains(&id));
    }
    assert_eq!(st.units.len(), 1);
    let unit = st.units[0].clone();
    assert!(unit.pure);
    let zi = store.get(unit.face).unwrap();
    // Items: N, Ev (inductives), dbl (shown definition), two hidden laws.
    let roles: Vec<Role> = zi.items().iter().map(|m| m.role).collect();
    assert_eq!(roles, vec![Role::Ti, Role::Ti, Role::Yong, Role::Lv, Role::Lv]);
    assert!(matches!(zi.items()[2].body, Body::Shown(_)));
    assert!(matches!(zi.items()[3].body, Body::Hidden(_)));
    // A use of a recursor became the native recursor reference.
    assert!(zi.nodes().iter().any(|n| matches!(n, Xing::ItemRec { .. })));
    assert!(zi.nodes().iter().any(|n| matches!(n, Xing::ItemCtor { .. })));
    assert!(zi.nodes().iter().any(|n| matches!(n, Xing::SelfInd)));
    // Second key, and the statements come back identical up to binder role tags.
    let verdicts = referee_unit(&store, &st, &env, &unit, &mut Timings::default());
    for id in ids {
        let (r, a) = &verdicts[&id];
        assert!(r.is_ok(), "{id}: {r:?}");
        assert!(a.iter().all(|(_, f)| f.is_identical()), "{id}: {a:?}");
        let names: Vec<&str> = a.iter().map(|(n, _)| *n).collect();
        for want in ["type", "level-params", "kind", "stratum"] {
            assert!(names.contains(&want), "{id}: {want} not compared");
        }
        if id == N || id == EV {
            for want in ["ctor-types", "recursor-type", "inductive-shape"] {
                assert!(names.contains(&want), "{id}: {want} not compared");
            }
        }
        if id == DBL {
            for want in ["transparency", "def-value"] {
                assert!(names.contains(&want), "{id}: {want} not compared");
            }
        }
    }

    // The comparison sees a definition's value, its opacity, a recursor's type and a stratum:
    // set the store's items against a source that differs in exactly one of them.
    struct Swap<'a>(&'a Env, DeclV2);
    impl DeclSource for Swap<'_> {
        fn decl(&self, id: ConstId) -> Option<&DeclV2> {
            if id == self.1.id {
                Some(&self.1)
            } else {
                self.0.decl(id)
            }
        }
    }
    let n = c(N);
    let dbl = env.get(DBL).unwrap().clone();
    let aspect_of = |src: &Swap<'_>, id: ConstId, which: &str| -> Faith {
        let back = referee_unit(&store, &st, src, &unit, &mut Timings::default());
        back[&id].1.iter().find(|(a, _)| *a == which).map(|(_, f)| *f).expect("aspect compared")
    };
    let mut other = dbl.clone();
    other.kind = DeclKindV2::Def { val: lam(n.clone(), v(0)), transparent: true };
    assert_eq!(aspect_of(&Swap(&env, other), DBL, "def-value"), Faith::Different);
    let mut opaque = dbl.clone();
    if let DeclKindV2::Def { transparent, .. } = &mut opaque.kind {
        *transparent = false;
    }
    assert_eq!(aspect_of(&Swap(&env, opaque), DBL, "transparency"), Faith::Different);
    let mut high = dbl.clone();
    high.stratum = Some(2);
    assert_eq!(aspect_of(&Swap(&env, high), DBL, "stratum"), Faith::Different);
    let mut rec = env.get(N_REC).unwrap().clone();
    rec.ty = Term::prop();
    assert_eq!(aspect_of(&Swap(&env, rec), N, "recursor-type"), Faith::Different);
}

fn raw(id: ConstId, kind: DeclKindV2, ty: Term) -> DeclV2 {
    DeclV2 {
        id,
        name: format!("d{id}"),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        totality: Totality::Total,
        precond: PrecondHeader::top(),
        stratum: None,
        ty,
        kind,
        uses_host_analysis: false,
    }
}

#[test]
fn every_construct_without_a_native_form_is_refused_by_name() {
    let p = Term::prop();
    let stage_cert = StageOpenCert {
        proj_state: p.clone(),
        embed_state: p.clone(),
        section_prop: p.clone(),
        section_proof: p.clone(),
        gap_prop: p.clone(),
        gap_proof: p.clone(),
        gluing_prop: None,
        gluing_proof: None,
    };
    let def_k = |val: Term| DeclKindV2::Def { val, transparent: true };
    let mut cases: Vec<(DeclV2, Construct)> = vec![
        (raw(100, DeclKindV2::ExecDecl { exec_body: p.clone() }, p.clone()), Construct::ExecDecl),
        (
            raw(
                101,
                DeclKindV2::PromotedExec {
                    exec_body: p.clone(),
                    val: p.clone(),
                    rank_fn: p.clone(),
                    descent_prop: p.clone(),
                    descent_proof: p.clone(),
                },
                p.clone(),
            ),
            Construct::PromotedExec,
        ),
        (
            raw(
                102,
                DeclKindV2::HostAnalysisBridge {
                    host_module: String::from("Dao.X"),
                    host_theorem: String::from("t"),
                    axiom_profile: String::new(),
                },
                p.clone(),
            ),
            Construct::HostAnalysisBridge,
        ),
        (
            raw(
                103,
                DeclKindV2::AnalogyBridge {
                    source_domain: String::new(),
                    target_domain: String::new(),
                    preserved_qi: vec![],
                    discarded_lieyun: vec![],
                    discarded_consts: vec![],
                },
                p.clone(),
            ),
            Construct::AnalogyBridge,
        ),
        (
            raw(
                104,
                DeclKindV2::StageOpen {
                    from_stage: p.clone(),
                    to_stage_ty: p.clone(),
                    promoted_s1: false,
                    cert: stage_cert,
                },
                p.clone(),
            ),
            Construct::StageOpen,
        ),
        (
            raw(
                105,
                def_k(p.clone()),
                Term::Quote { meta_stratum: 1, target_stratum: 0, inner: Box::new(p.clone()) },
            ),
            Construct::Quote,
        ),
    ];
    let mut pre = raw(106, def_k(p.clone()), Term::type0());
    pre.precond = PrecondHeader::with_expr(PrecondExpr::CoverGlued { atlas: String::from("a") });
    cases.push((pre, Construct::Precondition));
    let mut lc = raw(107, def_k(p.clone()), Term::type0());
    lc.level_params = 1;
    lc.level_constraints = vec![(0, Level::one())];
    cases.push((lc, Construct::LevelConstraints));
    let mut host = raw(108, def_k(p.clone()), Term::type0());
    host.uses_host_analysis = true;
    cases.push((host, Construct::HostAnalysisCone));

    let src: BTreeMap<ConstId, DeclV2> = cases.iter().map(|(d, _)| (d.id, d.clone())).collect();
    let empty = BTreeMap::new();
    for (d, want) in &cases {
        let mut b = UnitBuilder::new(&empty, 0);
        assert_eq!(b.add(&src, d.id), Err(Miss::Construct(*want)), "{}", d.name);
        assert!(b.is_empty(), "a refusal adds nothing");
    }

    // A precondition header set aside is not refused (the measurement's second run).
    let mut b = UnitBuilder::new(&empty, 0);
    b.set_aside_precond = true;
    assert!(b.add(&src, 106).is_ok());

    // A header with a 愿 clause or a 喻 ledger is refused even when headers are set aside.
    let mut src = src;
    let mut yuan = raw(109, def_k(p.clone()), Term::type0());
    yuan.precond = PrecondHeader::with_expr(PrecondExpr::And(vec![
        PrecondExpr::CoverGlued { atlas: String::from("a") },
        PrecondExpr::YuanPermitted { stance: String::from("s") },
    ]));
    src.insert(109, yuan);
    let mut yu = raw(110, def_k(p.clone()), Term::type0());
    yu.precond = PrecondHeader::with_expr(PrecondExpr::YuDualLedger {
        yu_name: String::from("y"),
        preserved: vec![],
        discarded: vec![],
    });
    src.insert(110, yu);
    for (id, want) in [(109, Construct::PreconditionYuan), (110, Construct::PreconditionYuLedger)] {
        let mut b = UnitBuilder::new(&empty, 0);
        b.set_aside_precond = true;
        assert_eq!(b.add(&src, id), Err(Miss::Construct(want)));
    }

    // An own Quote wins over a refused dependency, whatever the term order: the type names
    // the refused 100, the value quotes.
    let quote = Term::Quote { meta_stratum: 1, target_stratum: 0, inner: Box::new(p.clone()) };
    src.insert(111, raw(111, def_k(quote), Term::const_simple(100)));
    let mut store = Store::<Xing, WenLiLaw>::new(WenLiLaw);
    let mut st = PortState::new();
    st.port_group(&mut store, &src, "quote-first", &[100, 111]);
    assert_eq!(st.status[&111], Status::Refused(Refusal::Construct(Construct::Quote)));

    // What names a refused declaration is refused as depending on it, and counted apart.
    src.insert(200, raw(200, def_k(Term::const_simple(100)), Term::prop()));
    let mut store = Store::<Xing, WenLiLaw>::new(WenLiLaw);
    let mut st = PortState::new();
    st.port_group(&mut store, &src, "refused", &[100, 200]);
    assert_eq!(st.status[&100], Status::Refused(Refusal::Construct(Construct::ExecDecl)));
    assert_eq!(st.status[&200], Status::Refused(Refusal::DependsOnRefused { dep: 100 }));
}

#[test]
fn a_chronicle_notice_is_a_posit_behind_the_wen_wall() {
    let mut d = raw(300, DeclKindV2::ChronicleNotice { summary: String::new(), source_tag: String::new() }, Term::prop());
    d.taint.has_u = true;
    let src: BTreeMap<ConstId, DeclV2> = [(300, d)].into_iter().collect();
    let mut store = Store::<Xing, WenLiLaw>::new(WenLiLaw);
    let mut st = PortState::new();
    st.port_group(&mut store, &src, "heard", &[300]);
    assert!(matches!(st.status[&300], Status::Admitted(_)), "{:?}", st.status[&300]);
    let zi = store.get(st.units[0].face).unwrap();
    assert_eq!(zi.items()[0].wall, Wall::WEN);
    assert_eq!(zi.items()[0].body, Body::Posited);
    assert!(!st.units[0].pure);
}
