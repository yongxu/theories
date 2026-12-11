//! Inductive admission and ι under SPEC-0 §3 (docs/design/wen-unification/SPEC-0.zh.md).
//!
//! * **A — uniform self-reference (rule 3.4).** Every occurrence of the family, in a
//!   recursive field and in the conclusion, carries exactly the constructor's own
//!   parameter variables, in order, and exactly the family's own level parameters.
//!   Before this was checked, `nest : (A : Type) → P Nat → P A` was admitted and a
//!   closed term of an empty type followed (`a_nonuniform_param_proves_empty`).
//! * **B — ι at a concrete universe (rule 3.9).** The stored IH index terms and inner
//!   binder domains are instantiated with the recursor's level arguments too.
//! * **C — the literal reading (rule 3.2, 3.5, 3.12).** A constructor type is read as a
//!   literal Π-telescope; nothing is reduced while reading it.
//! * **D — the conclusion's index arguments do not mention the family (rule 3.4).**
//! * **E — the synthesised recursor type is type-checked (rule 3.10).**
//! * **F — admission is atomic.** Every id (family, constructors, recursor) is checked
//!   against the environment and the others before anything is inserted; a refused
//!   family leaves the environment unchanged.
//! * **G — the recursor's level constraints** name the recursor's level parameters (shifted
//!   past the motive level of a large eliminator).
//! * **H — weak-head reduction through a head that unfolds (δ or ζ) to an application**
//!   rejoins the spine and goes on, so ι is tried on it.

use daoli_kernel_v2::*;

// ---------------------------------------------------------------------------
// Named term DSL (as in iota_indexed_ih.rs, plus `let`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum N {
    V(&'static str),
    K(u32, Vec<Level>),
    App(Box<N>, Box<N>),
    Lam(&'static str, Box<N>, Box<N>),
    Pi(&'static str, Box<N>, Box<N>),
    Let(&'static str, Box<N>, Box<N>, Box<N>),
    S(Level),
}

fn v(x: &'static str) -> N {
    N::V(x)
}
fn k(id: u32) -> N {
    N::K(id, vec![])
}
fn kl(id: u32, ls: Vec<Level>) -> N {
    N::K(id, ls)
}
fn ap(f: N, args: Vec<N>) -> N {
    args.into_iter()
        .fold(f, |acc, a| N::App(Box::new(acc), Box::new(a)))
}
fn lam(x: &'static str, dom: N, body: N) -> N {
    N::Lam(x, Box::new(dom), Box::new(body))
}
fn pi(x: &'static str, dom: N, cod: N) -> N {
    N::Pi(x, Box::new(dom), Box::new(cod))
}
fn let_(x: &'static str, dom: N, val: N, body: N) -> N {
    N::Let(x, Box::new(dom), Box::new(val), Box::new(body))
}
fn arr(dom: N, cod: N) -> N {
    pi("_", dom, cod)
}
fn ty() -> N {
    N::S(Level::one())
}
fn sort(l: Level) -> N {
    N::S(l)
}

impl N {
    fn tm(&self, names: &mut Vec<&'static str>) -> Term {
        match self {
            N::V(x) => {
                let pos = names
                    .iter()
                    .rposition(|n| n == x)
                    .unwrap_or_else(|| panic!("unbound name {x}"));
                Term::Var((names.len() - 1 - pos) as u32)
            }
            N::K(id, ls) => Term::Const(*id, ls.clone()),
            N::App(f, a) => Term::app(f.tm(names), a.tm(names)),
            N::Lam(x, d, b) => {
                let dt = d.tm(names);
                names.push(x);
                let bt = b.tm(names);
                names.pop();
                Term::lam(RoleSlot::Any, dt, bt)
            }
            N::Pi(x, d, c) => {
                let dt = d.tm(names);
                names.push(x);
                let ct = c.tm(names);
                names.pop();
                Term::pi(RoleSlot::Any, dt, ct)
            }
            N::Let(x, d, val, b) => {
                let dt = d.tm(names);
                let vt = val.tm(names);
                names.push(x);
                let bt = b.tm(names);
                names.pop();
                Term::let_in(dt, vt, bt)
            }
            N::S(l) => Term::Sort(l.clone()),
        }
    }
}

fn closed(n: &N) -> Term {
    n.tm(&mut vec![])
}

fn budget() -> KernelBudget {
    KernelBudget::default()
}

// ---------------------------------------------------------------------------
// Declarations
// ---------------------------------------------------------------------------

const NAT: u32 = 1;
const ZERO: u32 = 2;
const SUCC: u32 = 3;
const NAT_REC: u32 = 4;
const EQ: u32 = 5;
const REFL: u32 = 6;
const EQ_REC: u32 = 7;
const E: u32 = 8;
const E_REC: u32 = 9;
/// An empty proposition (declared where a test needs it).
const F: u32 = 10;
const F_REC: u32 = 11;

/// The family under test and its constructors / recursor.
const I: u32 = 50;
const C0: u32 = 51;
const C1: u32 = 52;
const I_REC: u32 = 53;
const D0: u32 = 60;
const D1: u32 = 61;

fn nat() -> N {
    k(NAT)
}
fn zero() -> N {
    k(ZERO)
}

fn ind(
    id: u32,
    level_params: u32,
    num_params: u32,
    t: N,
    ctors: Vec<(u32, N)>,
    rec_id: u32,
) -> DeclInputV2 {
    DeclInputV2::Inductive(InductiveInputV2 {
        id,
        name: format!("I{id}"),
        level_params,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        num_params,
        ty: closed(&t),
        ctors: ctors
            .into_iter()
            .map(|(cid, cty)| CtorInputV2 {
                id: cid,
                name: format!("I{id}.c{cid}"),
                ty: closed(&cty),
            })
            .collect(),
        rec_id,
        rec_name: format!("I{id}.rec"),
    })
}

fn def_u(id: u32, level_params: u32, t: N, val: N) -> DeclInputV2 {
    DeclInputV2::Def {
        id,
        name: format!("d{id}"),
        level_params,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty: closed(&t),
        val: closed(&val),
        transparent: true,
    }
}

fn thm_u(id: u32, level_params: u32, t: N, proof: N) -> DeclInputV2 {
    DeclInputV2::Theorem {
        id,
        name: format!("t{id}"),
        level_params,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty: closed(&t),
        proof: closed(&proof),
    }
}

/// `Nat`, `Eq.{u}` and the empty `E : Type`.
fn base() -> Env {
    let mut e = Env::new();
    let mut add = |d| e.add_decl(d, &mut budget()).expect("base declaration accepted");
    add(ind(
        NAT,
        0,
        0,
        ty(),
        vec![(ZERO, nat()), (SUCC, arr(nat(), nat()))],
        NAT_REC,
    ));
    let u = || sort(Level::Param(0));
    add(ind(
        EQ,
        1,
        2,
        pi("A", u(), pi("a", v("A"), arr(v("A"), sort(Level::Zero)))),
        vec![(
            REFL,
            pi(
                "A",
                u(),
                pi("a", v("A"), ap(kl(EQ, vec![Level::Param(0)]), vec![v("A"), v("a"), v("a")])),
            ),
        )],
        EQ_REC,
    ));
    add(ind(E, 0, 0, ty(), vec![], E_REC));
    e
}

fn admit(e: &mut Env, d: DeclInputV2) -> Result<(), KernelErrorV2> {
    e.add_decl(d, &mut budget())
}

/// `I : Type` with one constructor of type `ctor` (written with `k(I)` as the family).
fn mono(ctor: N) -> Result<(), KernelErrorV2> {
    admit(&mut base(), ind(I, 0, 0, ty(), vec![(C0, ctor)], I_REC))
}

/// `I (A : Type) : Type` with the given constructors.
fn one_param(ctors: Vec<(u32, N)>) -> Result<(), KernelErrorV2> {
    admit(&mut base(), ind(I, 0, 1, arr(ty(), ty()), ctors, I_REC))
}

fn p(a: N) -> N {
    ap(k(I), vec![a])
}

fn is_not_literal(r: &Result<(), KernelErrorV2>) -> bool {
    matches!(r, Err(KernelErrorV2::CtorNotLiteral { id: C0, .. }))
}
fn is_nonpositive(r: &Result<(), KernelErrorV2>, ctor: u32) -> bool {
    matches!(r, Err(KernelErrorV2::NonPositiveInductive { ind_id: I, ctor_id }) if *ctor_id == ctor)
}
fn is_nonuniform(r: &Result<(), KernelErrorV2>, ctor: u32) -> bool {
    matches!(r, Err(KernelErrorV2::NonUniformInductive { ind_id: I, ctor_id, .. }) if *ctor_id == ctor)
}

// ---------------------------------------------------------------------------
// Controls: the literal, uniform shapes are admitted
// ---------------------------------------------------------------------------

#[test]
fn controls_literal_uniform_families_admitted() {
    // I (A : Type) : Type, mk : (A : Type) → A → I A, wrap : (A : Type) → (Nat → I A) → I A.
    assert_eq!(
        one_param(vec![
            (C0, pi("A", ty(), arr(v("A"), p(v("A"))))),
            (C1, pi("A", ty(), arr(arr(nat(), p(v("A"))), p(v("A"))))),
        ]),
        Ok(())
    );
    // A field whose type is a transparent definition is read as it stands (not
    // unfolded) and is admitted because it does not mention the family.
    let mut e = base();
    admit(&mut e, def_u(D0, 0, ty(), arr(nat(), nat()))).unwrap();
    assert_eq!(admit(&mut e, ind(I, 0, 0, ty(), vec![(C0, arr(k(D0), k(I)))], I_REC)), Ok(()));
    // A universe-polymorphic family whose self-references carry its own level parameter.
    let l = || vec![Level::Param(0)];
    assert_eq!(
        admit(
            &mut base(),
            ind(
                I,
                1,
                0,
                sort(Level::succ(Level::succ(Level::Param(0)))),
                vec![(C0, arr(arr(sort(Level::Param(0)), kl(I, l())), kl(I, l())))],
                I_REC
            )
        ),
        Ok(())
    );
}

// ---------------------------------------------------------------------------
// A. Uniform parameters and levels at every self-reference
// ---------------------------------------------------------------------------

/// `nest : (A : Type) → I Nat → I A`: the recursive occurrence's parameter is `Nat`,
/// not the constructor's `A`.
#[test]
fn a_nonuniform_param_in_recursive_field_refused() {
    let r = one_param(vec![
        (C0, pi("A", ty(), arr(v("A"), p(v("A"))))),
        (C1, pi("A", ty(), arr(p(nat()), p(v("A"))))),
    ]);
    assert!(is_nonuniform(&r, C1), "{r:?}");
}

/// A parameter permuted at a recursive occurrence: `I (A B : Type)`,
/// `sw : (A B : Type) → I B A → I A B`.
#[test]
fn a_permuted_params_in_recursive_field_refused() {
    let i2 = |a: N, b: N| ap(k(I), vec![a, b]);
    let r = admit(
        &mut base(),
        ind(
            I,
            0,
            2,
            arr(ty(), arr(ty(), ty())),
            vec![
                (C0, pi("A", ty(), pi("B", ty(), arr(v("A"), i2(v("A"), v("B")))))),
                (C1, pi("A", ty(), pi("B", ty(), arr(i2(v("B"), v("A")), i2(v("A"), v("B")))))),
            ],
            I_REC,
        ),
    );
    assert!(is_nonuniform(&r, C1), "{r:?}");
}

/// A recursive occurrence at another universe: `I.{u} : Type (u+1)`,
/// `down : I.{0} → I.{u}`.
#[test]
fn a_nonuniform_level_in_recursive_field_refused() {
    let r = admit(
        &mut base(),
        ind(
            I,
            1,
            0,
            sort(Level::succ(Level::succ(Level::Param(0)))),
            vec![(C0, arr(kl(I, vec![Level::Zero]), kl(I, vec![Level::Param(0)])))],
            I_REC,
        ),
    );
    assert!(is_nonuniform(&r, C0), "{r:?}");
}

/// The conclusion's parameter must be the parameter variable itself, not a term
/// convertible with it: `mk : (A : Type) → I ((fun X => X) A)`.
#[test]
fn a_conclusion_param_redex_refused() {
    let r = one_param(vec![(C0, pi("A", ty(), p(ap(lam("X", ty(), v("X")), vec![v("A")]))))]);
    assert!(is_nonuniform(&r, C0), "{r:?}");
}

/// The soundness consequence of a non-uniform family (what kernel-v2 admitted before):
/// with `I` as in `a_nonuniform_param_in_recursive_field_refused` and `F : Prop` empty,
/// `I.rec.{0} F (fun _ => F) (fun a => a) (fun x ih => ih) (nest F (mk Nat zero)) : F`,
/// a closed proof of an empty proposition. The family is refused now, so the proof cannot
/// even name its recursor: it is refused as naming an unknown constant.
#[test]
fn a_nonuniform_param_proves_empty() {
    let mut e = base();
    admit(&mut e, ind(F, 0, 0, sort(Level::Zero), vec![], F_REC)).expect("F : Prop admitted");
    let r = admit(
        &mut e,
        ind(
            I,
            0,
            1,
            arr(ty(), ty()),
            vec![
                (C0, pi("A", ty(), arr(v("A"), p(v("A"))))),
                (C1, pi("A", ty(), arr(p(nat()), p(v("A"))))),
            ],
            I_REC,
        ),
    );
    assert!(is_nonuniform(&r, C1), "{r:?}");
    let major = ap(k(C1), vec![k(F), ap(k(C0), vec![nat(), zero()])]);
    let val = ap(
        kl(I_REC, vec![Level::Zero]),
        vec![
            k(F),
            lam("t", p(k(F)), k(F)),
            lam("a", k(F), v("a")),
            lam("x", p(nat()), lam("ih", k(F), v("ih"))),
            major,
        ],
    );
    let r = admit(&mut e, thm_u(D0, 0, k(F), val));
    assert_eq!(r, Err(KernelErrorV2::UnknownConst { id: I_REC }));
}

// ---------------------------------------------------------------------------
// B. ι at a concrete universe
// ---------------------------------------------------------------------------

/// `H.{u} : Sort (u+2)` with `mk : (f : Sort u → H.{u}) → H.{u}` (the recursive
/// field's inner binder domain is `Sort u`), and
/// `sz G (mk.{0} f) = G (fun b : Sort 0 => sz G (f b))` by reflexivity at `H.{0}`.
fn b_env() -> Env {
    let mut e = base();
    let hl = |l: Level| kl(I, vec![l]);
    admit(
        &mut e,
        ind(
            I,
            1,
            0,
            sort(Level::succ(Level::succ(Level::Param(0)))),
            vec![(C0, arr(arr(sort(Level::Param(0)), hl(Level::Param(0))), hl(Level::Param(0))))],
            I_REC,
        ),
    )
    .expect("H admitted");
    let g_ty = || arr(arr(sort(Level::Zero), nat()), nat());
    // sz : ((Prop → Nat) → Nat) → H.{0} → Nat
    let sz = lam(
        "G",
        g_ty(),
        lam(
            "t",
            hl(Level::Zero),
            ap(
                kl(I_REC, vec![Level::one(), Level::Zero]),
                vec![
                    lam("t", hl(Level::Zero), nat()),
                    lam(
                        "f",
                        arr(sort(Level::Zero), hl(Level::Zero)),
                        lam("ih", arr(sort(Level::Zero), nat()), ap(v("G"), vec![v("ih")])),
                    ),
                    v("t"),
                ],
            ),
        ),
    );
    admit(&mut e, def_u(D0, 0, pi("G", g_ty(), arr(hl(Level::Zero), nat())), sz)).expect("sz admitted");
    e
}

fn b_stmt(rhs: N) -> N {
    let hl0 = kl(I, vec![Level::Zero]);
    let lhs = ap(k(D0), vec![v("G"), ap(kl(C0, vec![Level::Zero]), vec![v("f")])]);
    pi(
        "G",
        arr(arr(sort(Level::Zero), nat()), nat()),
        pi("f", arr(sort(Level::Zero), hl0), ap(kl(EQ, vec![Level::one()]), vec![nat(), lhs, rhs])),
    )
}

fn b_proof() -> N {
    let hl0 = kl(I, vec![Level::Zero]);
    let lhs = ap(k(D0), vec![v("G"), ap(kl(C0, vec![Level::Zero]), vec![v("f")])]);
    lam(
        "G",
        arr(arr(sort(Level::Zero), nat()), nat()),
        lam("f", arr(sort(Level::Zero), hl0), ap(kl(REFL, vec![Level::one()]), vec![nat(), lhs])),
    )
}

#[test]
fn b_iota_at_concrete_universe_by_refl() {
    let mut e = b_env();
    let rhs = ap(
        v("G"),
        vec![lam("b", sort(Level::Zero), ap(k(D0), vec![v("G"), ap(v("f"), vec![v("b")])]))],
    );
    assert_eq!(admit(&mut e, thm_u(D1, 0, b_stmt(rhs), b_proof())), Ok(()));
}

/// The false statement is well formed (it is a type), and the refusal is the proof's
/// type mismatch, not a malformed statement.
#[test]
fn b_iota_at_concrete_universe_false_refused() {
    let mut e = b_env();
    let rhs = ap(v("G"), vec![lam("b", sort(Level::Zero), zero())]);
    let stmt = b_stmt(rhs);
    assert!(check_term_is_sort(&e, &[], &closed(&stmt), &mut budget()).is_ok());
    let r = admit(&mut e, thm_u(D1, 0, stmt, b_proof()));
    assert!(
        matches!(&r, Err(KernelErrorV2::TypeMismatch { detail }) if detail == "closed term type mismatch"),
        "{r:?}"
    );
}

/// The reduct itself: the IH's binder domain is `Sort 0`, not the family's `Sort u`.
#[test]
fn b_iota_reduct_binder_domain_instantiated() {
    let e = b_env();
    let names = &mut vec!["G", "f"];
    let ctx = vec![
        LocalEntry { ty: closed(&arr(arr(sort(Level::Zero), nat()), nat())), val: None },
        LocalEntry {
            ty: arr(sort(Level::Zero), kl(I, vec![Level::Zero])).tm(&mut vec!["G"]),
            val: None,
        },
    ];
    let redex = ap(k(D0), vec![v("G"), ap(kl(C0, vec![Level::Zero]), vec![v("f")])]).tm(names);
    let w = whnf_with_ctx(&e, &ctx, &redex, &mut budget()).unwrap();
    // `G (fun b : Sort 0 => I.rec.{1,0} M m (f b))`
    let Term::App(_, arg) = &w else { panic!("{w:?}") };
    let Term::Lam { dom, .. } = &**arg else { panic!("{arg:?}") };
    assert_eq!(**dom, Term::Sort(Level::Zero));
}

// ---------------------------------------------------------------------------
// C. The literal reading of a constructor type
// ---------------------------------------------------------------------------

/// `mk : ((fun T : Type => Nat) I) → I`
#[test]
fn c_field_redex_erasing_family_refused() {
    let r = mono(arr(ap(lam("T", ty(), nat()), vec![k(I)]), k(I)));
    assert!(is_nonpositive(&r, C0), "{r:?}");
}

/// `mk : (let X : Type := I in Nat) → I`
#[test]
fn c_field_let_erasing_family_refused() {
    let r = mono(arr(let_("X", ty(), k(I), nat()), k(I)));
    assert!(is_nonpositive(&r, C0), "{r:?}");
}

/// `mk : ((fun T : Type => T) I) → I`
#[test]
fn c_field_redex_reducing_to_family_refused() {
    let r = mono(arr(ap(lam("T", ty(), v("T")), vec![k(I)]), k(I)));
    assert!(is_nonpositive(&r, C0), "{r:?}");
}

/// `I (A : Type) : Type`, `mk : (A : (fun T : Type → Type => Type) I) → I A`
#[test]
fn c_param_domain_redex_refused() {
    let dom = ap(lam("T", arr(ty(), ty()), ty()), vec![k(I)]);
    let r = one_param(vec![(C0, pi("A", dom, p(v("A"))))]);
    assert!(is_nonpositive(&r, C0), "{r:?}");
}

/// `mk : let A : Type := Nat in (A → I)`
#[test]
fn c_ctor_type_under_let_refused() {
    let r = mono(let_("A", ty(), nat(), arr(v("A"), k(I))));
    assert!(is_not_literal(&r), "{r:?}");
}

/// `mk : Nat → (fun T : Type => T) I`
#[test]
fn c_return_redex_refused() {
    let r = mono(arr(nat(), ap(lam("T", ty(), v("T")), vec![k(I)])));
    assert!(is_not_literal(&r), "{r:?}");
}

/// A field type that is a definition unfolding to a Π ending in the family is not a
/// literal recursive field: `Endo T := Nat → T`, `mk : Endo I → I`.
#[test]
fn c_field_through_definition_refused() {
    let mut e = base();
    admit(&mut e, def_u(D0, 0, arr(ty(), ty()), lam("T", ty(), arr(nat(), v("T"))))).unwrap();
    let r = admit(&mut e, ind(I, 0, 0, ty(), vec![(C0, arr(ap(k(D0), vec![k(I)]), k(I)))], I_REC));
    assert!(is_nonpositive(&r, C0), "{r:?}");
}

// ---------------------------------------------------------------------------
// D. The conclusion's indices do not mention the family
// ---------------------------------------------------------------------------

/// `I : Type → Type`, `mk : I (I Nat)`.
#[test]
fn d_family_in_conclusion_index_refused() {
    let r = admit(&mut base(), ind(I, 0, 0, arr(ty(), ty()), vec![(C0, p(p(nat())))], I_REC));
    assert!(is_nonpositive(&r, C0), "{r:?}");
}

/// Under a field: `I : Type → Type`, `mk : Nat → I (Nat → I Nat)`.
#[test]
fn d_family_in_conclusion_index_under_field_refused() {
    let r = admit(
        &mut base(),
        ind(I, 0, 0, arr(ty(), ty()), vec![(C0, arr(nat(), p(arr(nat(), p(nat())))))], I_REC),
    );
    assert!(is_nonpositive(&r, C0), "{r:?}");
}

// ---------------------------------------------------------------------------
// A (continued). Literal comparison: de Bruijn indices, conclusion levels
// ---------------------------------------------------------------------------

/// `I (A B : Type) : Type 1` with `mk : (A B : Type) → ((T : Type) → occurrence) → I A B`.
fn two_params_under_binder(occurrence: N) -> Result<(), KernelErrorV2> {
    let i2 = |a: N, b: N| ap(k(I), vec![a, b]);
    admit(
        &mut base(),
        ind(
            I,
            0,
            2,
            arr(ty(), arr(ty(), sort(Level::succ(Level::one())))),
            vec![(C0, pi("A", ty(), pi("B", ty(), arr(pi("T", ty(), occurrence), i2(v("A"), v("B"))))))],
            I_REC,
        ),
    )
}

/// Under the inner binder `T` the parameters are `#2 #1`; the unshifted `#1 #0` (written
/// `I B T`) is a wrong de Bruijn index and is refused. The shifted control is admitted.
#[test]
fn a_wrong_index_under_inner_binder_refused() {
    let r = two_params_under_binder(ap(k(I), vec![v("B"), v("T")]));
    assert!(is_nonuniform(&r, C0), "{r:?}");
    assert_eq!(two_params_under_binder(ap(k(I), vec![v("A"), v("B")])), Ok(()));
}

/// `I.{u} : Sort (u+2)` with `mk : I.{l}` (`I.{u}` itself is the admitted control).
fn level_conclusion(l: Level) -> Result<(), KernelErrorV2> {
    admit(
        &mut base(),
        ind(I, 1, 0, sort(Level::succ(Level::succ(Level::Param(0)))), vec![(C0, kl(I, vec![l]))], I_REC),
    )
}

/// A non-uniform level in the conclusion: `mk : I.{u+1}` in `I.{u}`.
#[test]
fn a_nonuniform_level_in_conclusion_refused() {
    let r = level_conclusion(Level::succ(Level::Param(0)));
    assert!(is_nonuniform(&r, C0), "{r:?}");
    assert_eq!(level_conclusion(Level::Param(0)), Ok(()));
}

/// `mk : I.{max u u}`: the level equals `u`, but levels are compared as written.
#[test]
fn a_equal_but_not_literal_level_in_conclusion_refused() {
    let r = level_conclusion(Level::max(Level::Param(0), Level::Param(0)));
    assert!(is_nonuniform(&r, C0), "{r:?}");
}

// ---------------------------------------------------------------------------
// B (continued). ι on the small-elimination branch
// ---------------------------------------------------------------------------

/// `J.{u} : Prop` with `c0 : J.{u}` and `c1 : (Sort u → J.{u}) → J.{u}`: two constructors,
/// so it eliminates only into `Prop` and its recursor has the family's levels alone.
fn small_env() -> Env {
    let mut e = base();
    let jl = || kl(I, vec![Level::Param(0)]);
    admit(
        &mut e,
        ind(
            I,
            1,
            0,
            sort(Level::Zero),
            vec![(C0, jl()), (C1, arr(arr(sort(Level::Param(0)), jl()), jl()))],
            I_REC,
        ),
    )
    .expect("J admitted");
    e
}

fn j0() -> N {
    kl(I, vec![Level::Zero])
}
fn c1_0(f: N) -> N {
    ap(kl(C1, vec![Level::Zero]), vec![f])
}
fn rec_j0(major: N) -> N {
    ap(kl(I_REC, vec![Level::Zero]), vec![v("M"), v("m0"), v("m1"), major])
}
/// The binders `(M : J.{0} → Prop) (m0 : M c0) (m1 : minor for c1) (f : Sort 0 → J.{0})`.
fn small_binders() -> [(&'static str, N); 4] {
    let m1_ty = pi(
        "f",
        arr(sort(Level::Zero), j0()),
        arr(
            pi("b", sort(Level::Zero), ap(v("M"), vec![ap(v("f"), vec![v("b")])])),
            ap(v("M"), vec![c1_0(v("f"))]),
        ),
    );
    [
        ("M", arr(j0(), sort(Level::Zero))),
        ("m0", ap(v("M"), vec![kl(C0, vec![Level::Zero])])),
        ("m1", m1_ty),
        ("f", arr(sort(Level::Zero), j0())),
    ]
}
/// `J.rec.{0} M m0 m1 (c1 f)` reduces to `m1 f (fun b : Sort 0 => J.rec.{0} M m0 m1 (f b))`.
fn small_rhs() -> N {
    ap(v("m1"), vec![v("f"), lam("b", sort(Level::Zero), rec_j0(ap(v("f"), vec![v("b")])))])
}

#[test]
fn b_iota_small_elimination_at_concrete_universe_by_refl() {
    let mut e = small_env();
    assert_eq!(e.get(I_REC).unwrap().level_params, 1, "small eliminator: no motive level");
    let lhs = rec_j0(c1_0(v("f")));
    let ty_ = ap(v("M"), vec![c1_0(v("f"))]);
    let mut stmt = ap(kl(EQ, vec![Level::Zero]), vec![ty_.clone(), lhs.clone(), small_rhs()]);
    let mut proof = ap(kl(REFL, vec![Level::Zero]), vec![ty_, lhs.clone()]);
    for (x, d) in small_binders().into_iter().rev() {
        stmt = pi(x, d.clone(), stmt);
        proof = lam(x, d, proof);
    }
    assert_eq!(admit(&mut e, thm_u(D1, 0, stmt, proof)), Ok(()));

    // The reduct itself: the IH's binder domain is `Sort 0`, not the family's `Sort u`.
    let mut names = Vec::new();
    let mut ctx = Vec::new();
    for (x, d) in small_binders() {
        ctx.push(LocalEntry { ty: d.tm(&mut names), val: None });
        names.push(x);
    }
    let w = whnf_with_ctx(&e, &ctx, &lhs.tm(&mut names), &mut budget()).unwrap();
    let Term::App(_, arg) = &w else { panic!("{w:?}") };
    let Term::Lam { dom, .. } = &**arg else { panic!("{arg:?}") };
    assert_eq!(**dom, Term::Sort(Level::Zero));
}

// ---------------------------------------------------------------------------
// F. Admission of an inductive is atomic
// ---------------------------------------------------------------------------

/// A refused family leaves the environment exactly as it was: no family without a
/// recursor, no orphan constructor.
fn refused_unchanged(d: DeclInputV2, dup: u32) {
    let mut e = base();
    let before = e.clone();
    let r = admit(&mut e, d);
    assert_eq!(r, Err(KernelErrorV2::DuplicateConst { id: dup }));
    assert!(e.get(I).is_none() && e.get(C0).is_none(), "a refused family left declarations behind");
    assert_eq!(e.decl_order(), before.decl_order());
}

#[test]
fn f_id_collisions_refused_atomically() {
    // The recursor's id is already in the environment.
    refused_unchanged(ind(I, 0, 0, ty(), vec![(C0, k(I))], NAT_REC), NAT_REC);
    // The recursor's id is the family's, or a constructor's.
    refused_unchanged(ind(I, 0, 0, ty(), vec![(C0, k(I))], I), I);
    refused_unchanged(ind(I, 0, 0, ty(), vec![(C0, k(I))], C0), C0);
    // A constructor's id is already in the environment, is the family's, or repeats.
    refused_unchanged(ind(I, 0, 0, ty(), vec![(ZERO, k(I))], I_REC), ZERO);
    refused_unchanged(ind(I, 0, 0, ty(), vec![(I, k(I))], I_REC), I);
    refused_unchanged(ind(I, 0, 0, ty(), vec![(C0, k(I)), (C0, k(I))], I_REC), C0);
}

#[test]
fn f_budget_exhaustion_late_in_admission_is_atomic() {
    // A large eliminator with a deep constraint rhs: the shift of the recursor's level
    // constraints is the last work that charges the budget, and it charges many traversals.
    // For every traversal cap short of what admission needs, refusal must leave the
    // environment exactly as it was (in particular for the caps that run out inside the shift).
    let mut rhs = Level::Param(1);
    for _ in 0..64 {
        rhs = Level::succ(rhs);
    }
    let lv = || vec![Level::Param(0), Level::Param(1)];
    let decl = || with_constraints(ind(I, 2, 0, ty(), vec![(C0, kl(I, lv()))], I_REC), vec![(0, rhs.clone())]);
    let mut full = budget();
    base().add_decl(decl(), &mut full).expect("admitted with the default budget");
    let needed = full.traversals;
    assert!(needed > 64);
    for cap in (needed - 64)..needed {
        let mut e = base();
        let before = e.clone();
        let mut b = budget();
        b.max_traversals = cap;
        let r = e.add_decl(decl(), &mut b);
        assert_eq!(r, Err(KernelErrorV2::BudgetTraversalsExceeded), "cap {cap}");
        assert!(e.get(I).is_none() && e.get(C0).is_none(), "cap {cap}: a refused family left declarations behind");
        assert_eq!(e.decl_order(), before.decl_order(), "cap {cap}");
    }
}

// ---------------------------------------------------------------------------
// G. The recursor's level constraints name the recursor's level parameters
// ---------------------------------------------------------------------------

fn with_constraints(mut d: DeclInputV2, cs: Vec<(u32, Level)>) -> DeclInputV2 {
    if let DeclInputV2::Inductive(ref mut x) = d {
        x.level_constraints = cs;
    }
    d
}

#[test]
fn g_recursor_level_constraints_shifted() {
    let cs = vec![(0, Level::Param(1))];
    let lv = || vec![Level::Param(0), Level::Param(1)];
    // Large eliminator: levels `[motive, u, v]`; the family's `(u, v)` become `(1, 2)`.
    let mut e = base();
    admit(&mut e, with_constraints(ind(I, 2, 0, ty(), vec![(C0, kl(I, lv()))], I_REC), cs.clone())).unwrap();
    assert_eq!(e.get(I).unwrap().level_constraints, cs);
    assert_eq!(e.get(C0).unwrap().level_constraints, cs);
    let rec = e.get(I_REC).unwrap();
    assert_eq!(rec.level_params, 3);
    assert_eq!(rec.level_constraints, vec![(1, Level::Param(2))]);
    // Small eliminator (two constructors in `Prop`): the levels are the family's.
    let mut e = base();
    let fam = ind(I, 2, 0, sort(Level::Zero), vec![(C0, kl(I, lv())), (C1, kl(I, lv()))], I_REC);
    admit(&mut e, with_constraints(fam, cs.clone())).unwrap();
    let rec = e.get(I_REC).unwrap();
    assert_eq!(rec.level_params, 2);
    assert_eq!(rec.level_constraints, cs);
}

// ---------------------------------------------------------------------------
// H. Weak-head reduction through a head that unfolds to an application
// ---------------------------------------------------------------------------

/// `Nat.rec.{1} (fun _ : Nat => Nat) zero : ((n : Nat) → Nat → Nat) → Nat → Nat`.
fn partial_rec() -> N {
    ap(kl(NAT_REC, vec![Level::one()]), vec![lam("_", nat(), nat()), zero()])
}
fn step_ty() -> N {
    arr(nat(), arr(nat(), nat()))
}
fn succ_(x: N) -> N {
    ap(k(SUCC), vec![x])
}
/// `∀ s n, r s (succ n) = rhs`.
fn h_stmt(r: N, rhs: N) -> N {
    pi(
        "s",
        step_ty(),
        pi("n", nat(), ap(kl(EQ, vec![Level::one()]), vec![nat(), ap(r, vec![v("s"), succ_(v("n"))]), rhs])),
    )
}
fn h_proof(r: N) -> N {
    lam(
        "s",
        step_ty(),
        lam("n", nat(), ap(kl(REFL, vec![Level::one()]), vec![nat(), ap(r, vec![v("s"), succ_(v("n"))])])),
    )
}
/// `r := Nat.rec.{1} (fun _ => Nat) zero` (δ: a definition whose value is an application).
fn h_env() -> Env {
    let mut e = base();
    admit(&mut e, def_u(D0, 0, arr(step_ty(), arr(nat(), nat())), partial_rec())).expect("r admitted");
    e
}

/// `r s (succ n) ≡ s n (r s n)`: the head `r` unfolds to `Nat.rec M z`, and ι must still
/// fire on the rejoined spine.
#[test]
fn h_iota_after_delta_to_application_by_refl() {
    let mut e = h_env();
    let rhs = ap(v("s"), vec![v("n"), ap(k(D0), vec![v("s"), v("n")])]);
    assert_eq!(admit(&mut e, thm_u(D1, 0, h_stmt(k(D0), rhs), h_proof(k(D0)))), Ok(()));
}

/// Control: a false right-hand side is still refused, as a proof mismatch.
#[test]
fn h_iota_after_delta_false_refused() {
    let mut e = h_env();
    let stmt = h_stmt(k(D0), ap(v("s"), vec![v("n"), v("n")]));
    assert!(check_term_is_sort(&e, &[], &closed(&stmt), &mut budget()).is_ok());
    let r = admit(&mut e, thm_u(D1, 0, stmt, h_proof(k(D0))));
    assert!(
        matches!(&r, Err(KernelErrorV2::TypeMismatch { detail }) if detail == "closed term type mismatch"),
        "{r:?}"
    );
}

/// ζ through a let-bound local: inside `let r := Nat.rec M z in …`, the conversion
/// `r s (succ n) ≡ s n (r s n)` is decided with `r` a context entry with a value.
#[test]
fn h_iota_after_zeta_to_application_by_refl() {
    let mut e = h_env();
    let rr = arr(step_ty(), arr(nat(), nat()));
    let want = ap(
        kl(EQ, vec![Level::one()]),
        vec![
            nat(),
            ap(v("r"), vec![v("s"), succ_(v("n"))]),
            ap(v("s"), vec![v("n"), ap(v("r"), vec![v("s"), v("n")])]),
        ],
    );
    let refl = ap(kl(REFL, vec![Level::one()]), vec![nat(), ap(v("r"), vec![v("s"), succ_(v("n"))])]);
    let body = let_("r", rr, partial_rec(), ap(lam("h", want, v("h")), vec![refl]));
    let proof = lam("s", step_ty(), lam("n", nat(), body));
    let rhs = ap(v("s"), vec![v("n"), ap(k(D0), vec![v("s"), v("n")])]);
    assert_eq!(admit(&mut e, thm_u(D1, 0, h_stmt(k(D0), rhs), proof)), Ok(()));
}
