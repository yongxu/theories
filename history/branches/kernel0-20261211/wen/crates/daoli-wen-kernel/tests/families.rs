//! Families admitted from their descriptions (SPEC-0 §3): the family's type,
//! each constructor's type and the recursor's type, derived by the checker,
//! compared with types written out by hand here; one ι step per constructor
//! compared with the hand-written reduct, at the family's own levels and at a
//! concrete universe; small and large elimination.

mod common;
mod kit;

use daoli_wen_kernel::law::Digest;
use daoli_wen_kernel::{same_term, Environment, Level, Reason, Terms, Visibility};
use kit::*;

/// The derived type `got` equals the hand-written `want`, node for node.
fn assert_same(what: &str, got: (&Terms, daoli_wen_kernel::TermId), want: &Ex) {
    let (t, id) = closed(want);
    assert!(
        same_term(got.0, got.1, &t, id),
        "{what}: derived type differs from the hand-written one\n derived: {}\n written: {}",
        daoli_wen_kernel::show_term(got.0, got.1),
        daoli_wen_kernel::show_term(&t, id)
    );
}

/// One ι step of `redex` (in the context `ctx`) is `reduct`.
fn assert_iota(env: &Environment, ctx: &[&'static str], redex: &Ex, reduct: &Ex) {
    let mut t = Terms::new();
    let r = build(&mut t, ctx, redex);
    let (got_t, got) = env
        .iota_once(&t, r, ctx.len() as u32, &mut fuel())
        .expect("no failure")
        .expect("an ι step");
    let mut w = Terms::new();
    let want = build(&mut w, ctx, reduct);
    assert!(
        same_term(&got_t, got, &w, want),
        "ι reduct differs\n got:  {}\n want: {}",
        daoli_wen_kernel::show_term(&got_t, got),
        daoli_wen_kernel::show_term(&w, want)
    );
}

fn derived(env: &Environment, f: &Digest) -> daoli_wen_kernel::Derived {
    env.derived(f).expect("a family")
}

#[test]
fn natural_numbers() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let d = derived(&env, &b.nat);
    let nat = || b.nat();
    assert_same("Nat", (&d.terms, d.family_type), &ty1());
    assert_same("zero", (&d.terms, d.ctor_types[0]), &nat());
    assert_same("succ", (&d.terms, d.ctor_types[1]), &pi("n", nat(), nat()));
    assert!(d.large);
    assert_eq!(d.rec_universes, 1);
    let rec_ty = pi(
        "M",
        pi("x", nat(), sort(p(0))),
        pi(
            "mz",
            app(v("M"), vec![b.zero()]),
            pi(
                "ms",
                pi("n", nat(), pi("ih", app(v("M"), vec![v("n")]), app(v("M"), vec![b.succ(v("n"))]))),
                pi("x", nat(), app(v("M"), vec![v("x")])),
            ),
        ),
    );
    assert_same("Nat.rec", (&d.terms, d.rec_type.unwrap()), &rec_ty);

    for ls in [vec![p(0)], vec![Level::one()]] {
        let r = || rec(b.nat, ls.clone());
        let ctx = ["M", "mz", "ms", "n"];
        assert_iota(&env, &ctx, &app(r(), vec![v("M"), v("mz"), v("ms"), b.zero()]), &v("mz"));
        assert_iota(
            &env,
            &ctx,
            &app(r(), vec![v("M"), v("mz"), v("ms"), b.succ(v("n"))]),
            &app(v("ms"), vec![v("n"), app(r(), vec![v("M"), v("mz"), v("ms"), v("n")])]),
        );
    }
    // Extra arguments after the major premise are kept.
    let r = || rec(b.nat, vec![p(0)]);
    assert_iota(
        &env,
        &["M", "mz", "ms", "e"],
        &app(r(), vec![v("M"), v("mz"), v("ms"), b.zero(), v("e")]),
        &app(v("mz"), vec![v("e")]),
    );
    // A stuck major premise: no step.
    let mut t = Terms::new();
    let stuck = build(&mut t, &["M", "mz", "ms", "n"], &app(r(), vec![v("M"), v("mz"), v("ms"), v("n")]));
    assert_eq!(env.iota_once(&t, stuck, 4, &mut fuel()).unwrap(), None);
    // A constructor without all its arguments is not a ι redex (rule 3.9).
    let partial = build(&mut t, &["M", "mz", "ms", "n"], &app(r(), vec![v("M"), v("mz"), v("ms"), ctor(b.nat, 1, vec![])]));
    assert_eq!(env.iota_once(&t, partial, 4, &mut fuel()).unwrap(), None);
    // Nor is a constructor of another family, even one whose constructor 0
    // has Nat.zero's shape (no parameters, no fields): only the face differs.
    let two = accept(
        &mut env,
        &Fam {
            universes: 0,
            visibility: Visibility::Shown,
            discriminator: disc("test/Two"),
            posits: vec![],
            params: vec![],
            indices: vec![],
            sort: Level::one(),
            ctors: vec![Ct { fields: vec![], indices: vec![] }, Ct { fields: vec![], indices: vec![] }],
        }
        .item(),
    );
    let foreign = build(&mut t, &["M", "mz", "ms", "n"], &app(r(), vec![v("M"), v("mz"), v("ms"), ctor(two, 0, vec![])]));
    assert_eq!(env.iota_once(&t, foreign, 4, &mut fuel()).unwrap(), None);
}

#[test]
fn equality() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let d = derived(&env, &b.eq);
    let u = p(0);
    assert_same(
        "Eq",
        (&d.terms, d.family_type),
        &pi("A", sort(u.clone()), pi("a", v("A"), pi("b", v("A"), prop()))),
    );
    assert_same(
        "refl",
        (&d.terms, d.ctor_types[0]),
        &pi("A", sort(u.clone()), pi("a", v("A"), b.eq(u, v("A"), v("a"), v("a")))),
    );
    // Large elimination: the recursor has the motive's level first, the
    // family's level renumbered to param 1.
    assert!(d.large);
    assert_eq!(d.rec_universes, 2);
    let u = p(1);
    let rec_ty = pi(
        "A",
        sort(u.clone()),
        pi(
            "a",
            v("A"),
            pi(
                "M",
                pi("b", v("A"), pi("h", b.eq(u.clone(), v("A"), v("a"), v("b")), sort(p(0)))),
                pi(
                    "mr",
                    app(v("M"), vec![v("a"), b.refl(u.clone(), v("A"), v("a"))]),
                    pi(
                        "b",
                        v("A"),
                        pi("h", b.eq(u.clone(), v("A"), v("a"), v("b")), app(v("M"), vec![v("b"), v("h")])),
                    ),
                ),
            ),
        ),
    );
    assert_same("Eq.rec", (&d.terms, d.rec_type.unwrap()), &rec_ty);
    for (ls, fam) in [(vec![p(0), p(1)], p(1)), (vec![Level::Zero, Level::one()], Level::one())] {
        let ctx = ["A", "a", "M", "mr"];
        let redex = app(
            rec(b.eq, ls),
            vec![v("A"), v("a"), v("M"), v("mr"), v("a"), b.refl(fam, v("A"), v("a"))],
        );
        assert_iota(&env, &ctx, &redex, &v("mr"));
    }
}

#[test]
fn a_function_valued_recursive_field() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let inf = accept(
        &mut env,
        &Fam {
            universes: 0,
            visibility: Visibility::Shown,
            discriminator: disc("test/Inf"),
            posits: vec![],
            params: vec![],
            indices: vec![],
            sort: Level::one(),
            ctors: vec![
                Ct { fields: vec![], indices: vec![] },
                Ct { fields: vec![Fd::Rec("f", vec![("b", b.nat())], vec![])], indices: vec![] },
            ],
        }
        .item(),
    );
    let d = derived(&env, &inf);
    let i = || item(inf, vec![]);
    let leaf = || ctor(inf, 0, vec![]);
    let node = |f: Ex| app(ctor(inf, 1, vec![]), vec![f]);
    assert_same("leaf", (&d.terms, d.ctor_types[0]), &i());
    assert_same("node", (&d.terms, d.ctor_types[1]), &pi("f", pi("b", b.nat(), i()), i()));
    let rec_ty = pi(
        "M",
        pi("x", i(), sort(p(0))),
        pi(
            "ml",
            app(v("M"), vec![leaf()]),
            pi(
                "mn",
                pi(
                    "f",
                    pi("b", b.nat(), i()),
                    pi(
                        "ih",
                        pi("b", b.nat(), app(v("M"), vec![app(v("f"), vec![v("b")])])),
                        app(v("M"), vec![node(v("f"))]),
                    ),
                ),
                pi("x", i(), app(v("M"), vec![v("x")])),
            ),
        ),
    );
    assert_same("Inf.rec", (&d.terms, d.rec_type.unwrap()), &rec_ty);
    for ls in [vec![p(0)], vec![Level::succ(Level::one())]] {
        let r = || rec(inf, ls.clone());
        let ctx = ["M", "ml", "mn", "f"];
        assert_iota(&env, &ctx, &app(r(), vec![v("M"), v("ml"), v("mn"), leaf()]), &v("ml"));
        assert_iota(
            &env,
            &ctx,
            &app(r(), vec![v("M"), v("ml"), v("mn"), node(v("f"))]),
            &app(
                v("mn"),
                vec![
                    v("f"),
                    lam("b", b.nat(), app(r(), vec![v("M"), v("ml"), v("mn"), app(v("f"), vec![v("b")])])),
                ],
            ),
        );
    }
}

#[test]
fn an_indexed_family_with_a_dependent_index_and_two_recursive_fields() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let one = Level::one();
    let refl = |x: Ex| b.refl(Level::one(), b.nat(), x);
    let fam = Fam {
        universes: 0,
        visibility: Visibility::Shown,
        discriminator: disc("test/D"),
        posits: vec![],
        params: vec![],
        // The second index's domain depends on the first index.
        indices: vec![("n", b.nat()), ("h", b.eq(one.clone(), b.nat(), v("n"), v("n")))],
        sort: Level::one(),
        ctors: vec![
            Ct { fields: vec![], indices: vec![b.zero(), refl(b.zero())] },
            Ct {
                fields: vec![
                    Fd::Ord("n", b.nat()),
                    Fd::Rec("x", vec![], vec![v("n"), refl(v("n"))]),
                    Fd::Rec("y", vec![], vec![b.succ(v("n")), refl(b.succ(v("n")))]),
                ],
                indices: vec![b.succ(b.succ(v("n"))), refl(b.succ(b.succ(v("n"))))],
            },
        ],
    };
    let df = accept(&mut env, &fam.item());
    let d = derived(&env, &df);
    let dd = |n: Ex, h: Ex| app(item(df, vec![]), vec![n, h]);
    let z = || ctor(df, 0, vec![]);
    let two = |n: Ex, x: Ex, y: Ex| app(ctor(df, 1, vec![]), vec![n, x, y]);
    let ss = |n: Ex| b.succ(b.succ(n));
    assert_same(
        "D",
        (&d.terms, d.family_type),
        &pi("n", b.nat(), pi("h", b.eq(one.clone(), b.nat(), v("n"), v("n")), ty1())),
    );
    assert_same("z", (&d.terms, d.ctor_types[0]), &dd(b.zero(), refl(b.zero())));
    assert_same(
        "two",
        (&d.terms, d.ctor_types[1]),
        &pi(
            "n",
            b.nat(),
            pi(
                "x",
                dd(v("n"), refl(v("n"))),
                pi("y", dd(b.succ(v("n")), refl(b.succ(v("n")))), dd(ss(v("n")), refl(ss(v("n"))))),
            ),
        ),
    );
    let m = |n: Ex, h: Ex, x: Ex| app(v("M"), vec![n, h, x]);
    let rec_ty = pi(
        "M",
        pi("n", b.nat(), pi("h", b.eq(one.clone(), b.nat(), v("n"), v("n")), pi("x", dd(v("n"), v("h")), sort(p(0))))),
        pi(
            "mz",
            m(b.zero(), refl(b.zero()), z()),
            pi(
                "mt",
                pi(
                    "n",
                    b.nat(),
                    pi(
                        "x",
                        dd(v("n"), refl(v("n"))),
                        pi(
                            "y",
                            dd(b.succ(v("n")), refl(b.succ(v("n")))),
                            pi(
                                "ihx",
                                m(v("n"), refl(v("n")), v("x")),
                                pi(
                                    "ihy",
                                    m(b.succ(v("n")), refl(b.succ(v("n"))), v("y")),
                                    m(ss(v("n")), refl(ss(v("n"))), two(v("n"), v("x"), v("y"))),
                                ),
                            ),
                        ),
                    ),
                ),
                pi(
                    "n",
                    b.nat(),
                    pi("h", b.eq(one.clone(), b.nat(), v("n"), v("n")), pi("x", dd(v("n"), v("h")), m(v("n"), v("h"), v("x")))),
                ),
            ),
        ),
    );
    assert_same("D.rec", (&d.terms, d.rec_type.unwrap()), &rec_ty);
    for ls in [vec![p(0)], vec![Level::Zero]] {
        let r = |args: Vec<Ex>| app(rec(df, ls.clone()), args);
        let pre = || vec![v("M"), v("mz"), v("mt")];
        let with = |mut a: Vec<Ex>, rest: Vec<Ex>| {
            a.extend(rest);
            a
        };
        let ctx = ["M", "mz", "mt", "n", "x", "y"];
        assert_iota(&env, &ctx, &r(with(pre(), vec![b.zero(), refl(b.zero()), z()])), &v("mz"));
        assert_iota(
            &env,
            &ctx,
            &r(with(pre(), vec![ss(v("n")), refl(ss(v("n"))), two(v("n"), v("x"), v("y"))])),
            &app(
                v("mt"),
                vec![
                    v("n"),
                    v("x"),
                    v("y"),
                    r(with(pre(), vec![v("n"), refl(v("n")), v("x")])),
                    r(with(pre(), vec![b.succ(v("n")), refl(b.succ(v("n"))), v("y")])),
                ],
            ),
        );
    }
}

/// `Q.{u} : Prop` with `q0 : Q` and `q1 (f : Π (X : Sort u), Q) : Q`.
fn q_family() -> daoli_wen_kernel::Item {
    Fam {
        universes: 1,
        visibility: Visibility::Shown,
        discriminator: disc("test/Q"),
        posits: vec![],
        params: vec![],
        indices: vec![],
        sort: Level::Zero,
        ctors: vec![
            Ct { fields: vec![], indices: vec![] },
            Ct { fields: vec![Fd::Rec("f", vec![("X", sort(p(0)))], vec![])], indices: vec![] },
        ],
    }
    .item()
}

#[test]
fn two_constructors_in_the_lowest_sort_with_a_recursive_field_over_a_universe() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let qf = accept(&mut env, &q_family());
    let d = derived(&env, &qf);
    let u = p(0);
    let q = |l: Level| item(qf, vec![l]);
    let q0 = |l: Level| ctor(qf, 0, vec![l]);
    let q1 = |l: Level, f: Ex| app(ctor(qf, 1, vec![l]), vec![f]);
    assert_same("Q", (&d.terms, d.family_type), &prop());
    assert_same("q0", (&d.terms, d.ctor_types[0]), &q(u.clone()));
    assert_same("q1", (&d.terms, d.ctor_types[1]), &pi("f", pi("X", sort(u.clone()), q(u.clone())), q(u.clone())));
    // Small elimination: the recursor keeps the family's u as param 0, and
    // its motive lands in Sort 0.
    assert!(!d.large);
    assert_eq!(d.rec_universes, 1);
    let rec_ty = pi(
        "M",
        pi("x", q(u.clone()), prop()),
        pi(
            "m0",
            app(v("M"), vec![q0(u.clone())]),
            pi(
                "m1",
                pi(
                    "f",
                    pi("X", sort(u.clone()), q(u.clone())),
                    pi(
                        "ih",
                        pi("X", sort(u.clone()), app(v("M"), vec![app(v("f"), vec![v("X")])])),
                        app(v("M"), vec![q1(u.clone(), v("f"))]),
                    ),
                ),
                pi("x", q(u.clone()), app(v("M"), vec![v("x")])),
            ),
        ),
    );
    assert_same("Q.rec", (&d.terms, d.rec_type.unwrap()), &rec_ty);
    for l in [p(0), Level::one()] {
        let r = |args: Vec<Ex>| app(rec(qf, vec![l.clone()]), args);
        let ctx = ["M", "m0", "m1", "f"];
        assert_iota(&env, &ctx, &r(vec![v("M"), v("m0"), v("m1"), q0(l.clone())]), &v("m0"));
        assert_iota(
            &env,
            &ctx,
            &r(vec![v("M"), v("m0"), v("m1"), q1(l.clone(), v("f"))]),
            &app(
                v("m1"),
                vec![
                    v("f"),
                    lam("X", sort(l.clone()), r(vec![v("M"), v("m0"), v("m1"), app(v("f"), vec![v("X")])])),
                ],
            ),
        );
    }

    // A motive into Prop is accepted.
    let z = Level::Zero;
    let ok = shown(
        0,
        pi("x", q(z.clone()), q(z.clone())),
        lam(
            "x",
            q(z.clone()),
            app(
                rec(qf, vec![z.clone()]),
                vec![
                    lam("_", q(z.clone()), q(z.clone())),
                    q0(z.clone()),
                    lam("f", pi("X", prop(), q(z.clone())), lam("ih", pi("X", prop(), q(z.clone())), q0(z.clone()))),
                    v("x"),
                ],
            ),
        ),
    );
    accept(&mut env, &ok);
    // A data-valued motive (into Sort 1) is refused.
    let bad = shown(
        0,
        pi("x", q(z.clone()), b.nat()),
        lam(
            "x",
            q(z.clone()),
            app(
                rec(qf, vec![z.clone()]),
                vec![
                    lam("_", q(z.clone()), b.nat()),
                    b.zero(),
                    lam("f", pi("X", prop(), q(z.clone())), lam("ih", pi("X", prop(), b.nat()), b.zero())),
                    v("x"),
                ],
            ),
        ),
    );
    refuse(&mut env, &bad, Reason::Type);
    // The recursor of a small-eliminating family takes exactly n levels.
    let two_levels = shown(
        0,
        prop(),
        app(rec(qf, vec![Level::Zero, Level::Zero]), vec![]),
    );
    refuse(&mut env, &two_levels, Reason::LevelCount);
}

#[test]
fn iota_through_admission_at_a_concrete_universe() {
    // pred (succ (succ zero)) = succ zero, by reflexivity: the checker must run
    // Nat.rec.{1} one ι step per constructor.
    let mut env = Environment::new();
    let b = base(&mut env);
    let pred = |n: Ex| {
        app(
            rec(b.nat, vec![Level::one()]),
            vec![lam("_", b.nat(), b.nat()), b.zero(), lam("k", b.nat(), lam("_", b.nat(), v("k"))), n],
        )
    };
    let one = Level::one();
    let law = law_item(
        0,
        vec![],
        b.eq(one.clone(), b.nat(), pred(b.succ(b.succ(b.zero()))), b.succ(b.zero())),
        b.refl(one.clone(), b.nat(), b.succ(b.zero())),
    );
    accept(&mut env, &law);
    let wrong = law_item(
        0,
        vec![],
        b.eq(one.clone(), b.nat(), pred(b.succ(b.succ(b.zero()))), b.zero()),
        b.refl(one.clone(), b.nat(), b.zero()),
    );
    refuse(&mut env, &wrong, Reason::Type);
}

// ---------------------------------------------------------------- review of 79293ab9c9

/// `W.{u} : Sort (succ u)` with `leaf : W` and `node (f : Π (X : Sort u), W) : W`:
/// large elimination (its sort is never zero) and a recursive field whose
/// binder lives in the family's universe.
fn w_family() -> daoli_wen_kernel::Item {
    Fam {
        universes: 1,
        visibility: Visibility::Shown,
        discriminator: disc("test/W"),
        posits: vec![],
        params: vec![],
        indices: vec![],
        sort: lsucc(p(0)),
        ctors: vec![
            Ct { fields: vec![], indices: vec![] },
            Ct { fields: vec![Fd::Rec("f", vec![("X", sort(p(0)))], vec![])], indices: vec![] },
        ],
    }
    .item()
}

#[test]
fn large_elimination_renumbers_the_binder_of_a_recursive_field() {
    let mut env = Environment::new();
    let b = base(&mut env);
    let wf = accept(&mut env, &w_family());
    let d = derived(&env, &wf);
    assert!(d.large);
    assert_eq!(d.rec_universes, 2);
    // W.rec.{ℓ, u}: the motive's level is param 0, the family's u is param 1.
    let (l, u) = (p(0), p(1));
    let w = |u: Level| item(wf, vec![u]);
    let leaf = |u: Level| ctor(wf, 0, vec![u]);
    let node = |u: Level, f: Ex| app(ctor(wf, 1, vec![u]), vec![f]);
    let rec_ty = pi(
        "M",
        pi("x", w(u.clone()), sort(l.clone())),
        pi(
            "ml",
            app(v("M"), vec![leaf(u.clone())]),
            pi(
                "mn",
                pi(
                    "f",
                    pi("X", sort(u.clone()), w(u.clone())),
                    pi(
                        "ih",
                        pi("X", sort(u.clone()), app(v("M"), vec![app(v("f"), vec![v("X")])])),
                        app(v("M"), vec![node(u.clone(), v("f"))]),
                    ),
                ),
                pi("x", w(u.clone()), app(v("M"), vec![v("x")])),
            ),
        ),
    );
    assert_same("W.rec", (&d.terms, d.rec_type.unwrap()), &rec_ty);

    // The node reduct at W.rec.{0, 1}: the induction hypothesis binds
    // X : Sort 1 (the family's u = 1), not Sort 0 (the motive's level).
    let (l0, u1) = (Level::Zero, Level::one());
    let r = |args: Vec<Ex>| app(rec(wf, vec![l0.clone(), u1.clone()]), args);
    let ctx = ["M", "ml", "mn", "f"];
    assert_iota(
        &env,
        &ctx,
        &r(vec![v("M"), v("ml"), v("mn"), node(u1.clone(), v("f"))]),
        &app(
            v("mn"),
            vec![
                v("f"),
                lam("X", sort(u1.clone()), r(vec![v("M"), v("ml"), v("mn"), app(v("f"), vec![v("X")])])),
            ],
        ),
    );

    // The same through admission, at W.rec.{1, 0}: a motive into Prop-valued
    // data (M _ := Prop) whose node case returns `Eq (Π X : Sort 0, Prop) ih
    // ih`, so the reduct's λ (and its domain) is compared with a written one.
    let z = Level::Zero;
    let one = Level::one();
    let wz = || w(z.clone());
    let motive = || lam("_", wz(), prop());
    let fam_x = || pi("X", prop(), prop());
    let ml = || b.eq(one.clone(), b.nat(), b.zero(), b.zero());
    let mn = || {
        lam(
            "f",
            pi("X", prop(), wz()),
            lam("ih", pi("X", prop(), app(motive(), vec![app(v("f"), vec![v("X")])])), b.eq(one.clone(), fam_x(), v("ih"), v("ih"))),
        )
    };
    let rec10 = |x: Ex| app(rec(wf, vec![one.clone(), z.clone()]), vec![motive(), ml(), mn(), x]);
    let f0 = || lam("X", prop(), leaf(z.clone()));
    let ih = |dom: Level| lam("X", sort(dom), rec10(app(f0(), vec![v("X")])));
    let stmt = |dom: Level| {
        b.eq(
            one.clone(),
            prop(),
            rec10(node(z.clone(), f0())),
            b.eq(one.clone(), fam_x(), ih(dom.clone()), ih(dom)),
        )
    };
    let proof = |dom: Level| b.refl(one.clone(), prop(), b.eq(one.clone(), fam_x(), ih(dom.clone()), ih(dom)));
    accept(&mut env, &law_item(0, vec![], stmt(z.clone()), proof(z.clone())));
    // With the binder at Sort 1 (what an unrenumbered copy would give) the
    // written side is not even well typed as `Π X : Sort 0, Prop`; with the
    // reduct alone compared, it does not convert.
    let mut t = Terms::new();
    let redex = build(&mut t, &[], &rec10(node(z.clone(), f0())));
    let wrong = build(&mut t, &[], &b.eq(one.clone(), fam_x(), ih(one.clone()), ih(one.clone())));
    let right = build(&mut t, &[], &b.eq(one.clone(), fam_x(), ih(z.clone()), ih(z.clone())));
    assert_eq!(env.convertible(&t, redex, right, 0, &mut fuel()), Ok(true));
    assert_eq!(env.convertible(&t, redex, wrong, 0, &mut fuel()), Ok(false));
}

/// A family with `p` parameters (each `Type`) and `c` constructors, each with
/// one recursive field: its input is linear in `p + c`, while the constructor
/// types alone are `c · p` binders.
fn wide_family(p_count: usize, c_count: usize, name: &str) -> daoli_wen_kernel::Item {
    let names: Vec<&'static str> = (0..p_count).map(|i| &*Box::leak(format!("a{i}").into_boxed_str())).collect();
    Fam {
        universes: 0,
        visibility: Visibility::Shown,
        discriminator: disc(name),
        posits: vec![],
        params: names.iter().map(|n| (*n, ty1())).collect(),
        indices: vec![],
        sort: Level::one(),
        ctors: (0..c_count).map(|_| Ct { fields: vec![Fd::Rec("r", vec![], vec![])], indices: vec![] }).collect(),
    }
    .item()
}

#[test]
fn every_derived_node_of_a_wide_family_is_charged() {
    for (pc, cc) in [(0, 600), (200, 200)] {
        let item = wide_family(pc, cc, &format!("test/wide/{pc}/{cc}"));
        let mut env = Environment::new();
        let v = admit(&mut env, &item);
        assert_eq!(v.result, Ok(()), "{pc} × {cc}: {v:?}");
        let d = derived(&env, &v.face);
        println!("{pc} params × {cc} constructors: {} derived nodes, {} steps", d.terms.len(), v.used);
        assert!(
            d.terms.len() as u64 <= v.used,
            "{pc} × {cc}: {} derived nodes but only {} steps charged",
            d.terms.len(),
            v.used
        );
        // A budget that is not enough is exhausted, and nothing changes.
        let mut env = Environment::new();
        let (public, hidden) = item.encode().unwrap();
        let mut small = daoli_wen_kernel::Fuel::new(v.used / 2);
        let w = admit_bytes(&mut env, &public, &hidden, &mut small);
        assert_eq!(w.result, Err(Reason::Fuel));
        assert_eq!(w.used, v.used / 2);
        assert!(env.is_empty());
    }
}

/// `H (A : Type) : Type`, hidden, with the given constructors.
fn hidden_h(ctors: Vec<Ct>) -> daoli_wen_kernel::Item {
    Fam {
        universes: 0,
        visibility: Visibility::Hidden,
        discriminator: disc("test/H"),
        posits: vec![],
        params: vec![("A", ty1())],
        indices: vec![],
        sort: Level::one(),
        ctors,
    }
    .item()
}

#[test]
fn a_hidden_family_publishes_the_same_thing_whatever_its_description() {
    let one = hidden_h(vec![Ct { fields: vec![Fd::Ord("a", v("A"))], indices: vec![] }]);
    let other = hidden_h(vec![
        Ct { fields: vec![], indices: vec![] },
        Ct { fields: vec![Fd::Rec("r", vec![("x", v("A"))], vec![]), Fd::Ord("a", v("A"))], indices: vec![] },
    ]);
    let (mut e1, mut e2) = (Environment::new(), Environment::new());
    let (f1, f2) = (accept(&mut e1, &one), accept(&mut e2, &other));
    assert_eq!(f1, f2, "one face");
    assert_ne!(e1.roots(&f1), e2.roots(&f2), "two roots");
    let (d1, d2) = (derived(&e1, &f1), derived(&e2, &f2));
    assert_eq!(d1.terms, d2.terms, "the published arena");
    assert_eq!(d1.family_type, d2.family_type);
    assert!(d1.ctor_types.is_empty() && d1.rec_type.is_none() && !d1.large && d1.rec_universes == 0);
    assert!(d2.ctor_types.is_empty() && d2.rec_type.is_none() && !d2.large && d2.rec_universes == 0);
    assert_same("H", (&d1.terms, d1.family_type), &pi("A", ty1(), ty1()));
    assert_eq!(d1.terms.len(), 3, "Type, Type, Π: {:?}", d1.terms.nodes());
}
