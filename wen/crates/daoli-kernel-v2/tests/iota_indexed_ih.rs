//! Iota reduction through a recursive field of an indexed inductive family.
//!
//! `try_iota_reduce` (src/check.rs) builds the induction hypothesis
//! `fun b_0 .. b_{k-1} => I.rec params motive minors idx' (field b_0 .. b_{k-1})`
//! for each recursive field. The index terms `idx'` and the binder domains of the
//! `fun` are the field's stored `target_indices` / binder domains, which live in the
//! context `[params, fields_before, inner_binders]`, instantiated with the actual
//! params and fields of the constructor application.
//!
//! These tests declare three small families through the public API and look at the
//! reduct the kernel produces:
//! (a) `Vec A : Nat -> Type` (one parameter, three earlier fields before `v`);
//! (b) `Path : Nat -> Nat -> Type` (two indices, four earlier fields);
//! (c) `Tr : Nat -> Type` with a higher-order recursive field
//!     `f : (b : Vec Nat m) -> Tr n` (inner binder, domain depending on an earlier field).
//!
//! Named terms are written with a tiny locally-nameless DSL (`N`) and converted to
//! de Bruijn `Term`s, so that every expected reduct is readable.

use daoli_kernel_v2::*;

// ---------------------------------------------------------------------------
// Named term DSL
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum N {
    V(&'static str),
    K(u32, Vec<Level>),
    App(Box<N>, Box<N>),
    Lam(&'static str, Box<N>, Box<N>),
    Pi(&'static str, Box<N>, Box<N>),
    S(Level),
}

fn v(x: &'static str) -> N {
    N::V(x)
}
fn k(id: u32) -> N {
    N::K(id, vec![])
}
fn kl(id: u32, l: Level) -> N {
    N::K(id, vec![l])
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
fn arr(dom: N, cod: N) -> N {
    pi("_", dom, cod)
}
fn ty() -> N {
    N::S(Level::one())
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
            N::S(l) => Term::Sort(l.clone()),
        }
    }
}

fn closed(n: &N) -> Term {
    n.tm(&mut vec![])
}

/// A typed local context built from named binders (`val` set for let-bound entries).
struct Ctx {
    names: Vec<&'static str>,
    entries: Vec<LocalEntry>,
}

impl Ctx {
    fn new(binds: &[(&'static str, N)]) -> Self {
        let mut c = Ctx {
            names: vec![],
            entries: vec![],
        };
        for (x, t) in binds {
            c.push(x, t.clone(), None);
        }
        c
    }
    fn push(&mut self, x: &'static str, t: N, val: Option<N>) {
        let ty = t.tm(&mut self.names);
        let val = val.map(|v| v.tm(&mut self.names));
        self.entries.push(LocalEntry { ty, val });
        self.names.push(x);
    }
    fn tm(&self, n: &N) -> Term {
        n.tm(&mut self.names.clone())
    }
}

fn budget() -> KernelBudget {
    KernelBudget::default()
}

// ---------------------------------------------------------------------------
// Environment
// ---------------------------------------------------------------------------

const NAT: u32 = 1;
const ZERO: u32 = 2;
const SUCC: u32 = 3;
const NAT_REC: u32 = 4;
const EQ: u32 = 5;
const REFL: u32 = 6;
const EQ_REC: u32 = 7;
const VEC: u32 = 10;
const NIL: u32 = 11;
const CONS: u32 = 12;
const VEC_REC: u32 = 13;
const PATH: u32 = 20;
const PREFL: u32 = 21;
const PSTEP: u32 = 22;
const PATH_REC: u32 = 23;
const TR: u32 = 30;
const LEAF: u32 = 31;
const NODE: u32 = 32;
const TR_REC: u32 = 33;
const Q: u32 = 34;
const QZ: u32 = 35;
const QN: u32 = 36;
const Q_REC: u32 = 37;
const LEN: u32 = 40;
const MAP: u32 = 41;
const PLEN: u32 = 42;
const TSZ: u32 = 43;
const PT: u32 = 44;

fn nat() -> N {
    k(NAT)
}
fn zero() -> N {
    k(ZERO)
}
fn succ(x: N) -> N {
    ap(k(SUCC), vec![x])
}
/// `Eq.{1} T a b` (for `T : Type`).
fn eq1(t: N, a: N, b: N) -> N {
    ap(kl(EQ, Level::one()), vec![t, a, b])
}
fn refl1(t: N, a: N) -> N {
    ap(kl(REFL, Level::one()), vec![t, a])
}
fn vec_(a: N, n: N) -> N {
    ap(k(VEC), vec![a, n])
}
fn nil(a: N) -> N {
    ap(k(NIL), vec![a])
}
fn cons(a: N, n: N, x: N, xs: N) -> N {
    ap(k(CONS), vec![a, n, x, xs])
}
fn path(x: N, y: N) -> N {
    ap(k(PATH), vec![x, y])
}
fn prefl(a: N) -> N {
    ap(k(PREFL), vec![a])
}
fn pstep(a: N, b: N, c: N, h: N, p: N) -> N {
    ap(k(PSTEP), vec![a, b, c, h, p])
}
fn tr(x: N) -> N {
    ap(k(TR), vec![x])
}
fn node(m: N, n: N, f: N) -> N {
    ap(k(NODE), vec![m, n, f])
}
/// Recursors at motive universe `Type` (`Sort 1`).
fn vec_rec(args: Vec<N>) -> N {
    ap(kl(VEC_REC, Level::one()), args)
}
fn path_rec(args: Vec<N>) -> N {
    ap(kl(PATH_REC, Level::one()), args)
}
fn tr_rec(args: Vec<N>) -> N {
    ap(kl(TR_REC, Level::one()), args)
}

fn ind(
    id: u32,
    name: &str,
    level_params: u32,
    num_params: u32,
    t: N,
    ctors: Vec<(u32, &str, N)>,
    rec_id: u32,
) -> DeclInputV2 {
    DeclInputV2::Inductive(InductiveInputV2 {
        id,
        name: name.into(),
        level_params,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        num_params,
        ty: closed(&t),
        ctors: ctors
            .into_iter()
            .map(|(cid, cname, cty)| CtorInputV2 {
                id: cid,
                name: cname.into(),
                ty: closed(&cty),
            })
            .collect(),
        rec_id,
        rec_name: format!("{name}.rec"),
    })
}

fn def(id: u32, name: &str, t: N, val: N) -> DeclInputV2 {
    DeclInputV2::Def {
        id,
        name: name.into(),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty: closed(&t),
        val: closed(&val),
        transparent: true,
    }
}

fn thm(id: u32, name: &str, t: N, proof: N) -> DeclInputV2 {
    DeclInputV2::Theorem {
        id,
        name: name.into(),
        level_params: 0,
        level_constraints: vec![],
        taint: WallTaint::pure_s1(),
        precond: PrecondHeader::top(),
        stratum: None,
        ty: closed(&t),
        proof: closed(&proof),
    }
}

fn add(env: &mut Env, d: DeclInputV2) {
    env.add_decl(d, &mut budget()).expect("declaration accepted");
}

/// `Nat`, `Eq`, `Vec`, `Path`, `Tr` and the recursor-defined functions
/// `len`, `map`, `plen`, `tsz`, `PT` used below.
fn env() -> Env {
    let mut e = Env::new();
    add(
        &mut e,
        ind(
            NAT,
            "Nat",
            0,
            0,
            ty(),
            vec![(ZERO, "Nat.zero", nat()), (SUCC, "Nat.succ", arr(nat(), nat()))],
            NAT_REC,
        ),
    );
    // Eq.{u} (A : Sort u) (a : A) : A -> Prop
    let u = || N::S(Level::Param(0));
    add(
        &mut e,
        ind(
            EQ,
            "Eq",
            1,
            2,
            pi("A", u(), pi("a", v("A"), arr(v("A"), N::S(Level::Zero)))),
            vec![(
                REFL,
                "Eq.refl",
                pi(
                    "A",
                    u(),
                    pi(
                        "a",
                        v("A"),
                        ap(N::K(EQ, vec![Level::Param(0)]), vec![v("A"), v("a"), v("a")]),
                    ),
                ),
            )],
            EQ_REC,
        ),
    );
    // Vec (A : Type) : Nat -> Type
    add(
        &mut e,
        ind(
            VEC,
            "Vec",
            0,
            1,
            pi("A", ty(), arr(nat(), ty())),
            vec![
                (NIL, "Vec.nil", pi("A", ty(), vec_(v("A"), zero()))),
                (
                    CONS,
                    "Vec.cons",
                    pi(
                        "A",
                        ty(),
                        pi(
                            "n",
                            nat(),
                            pi(
                                "a",
                                v("A"),
                                pi(
                                    "v",
                                    vec_(v("A"), v("n")),
                                    vec_(v("A"), succ(v("n"))),
                                ),
                            ),
                        ),
                    ),
                ),
            ],
            VEC_REC,
        ),
    );
    // Path : Nat -> Nat -> Type
    add(
        &mut e,
        ind(
            PATH,
            "Path",
            0,
            0,
            arr(nat(), arr(nat(), ty())),
            vec![
                (PREFL, "Path.refl", pi("a", nat(), path(v("a"), v("a")))),
                (
                    PSTEP,
                    "Path.step",
                    pi(
                        "a",
                        nat(),
                        pi(
                            "b",
                            nat(),
                            pi(
                                "c",
                                nat(),
                                pi(
                                    "h",
                                    nat(),
                                    pi("p", path(v("b"), v("c")), path(v("a"), v("c"))),
                                ),
                            ),
                        ),
                    ),
                ),
            ],
            PATH_REC,
        ),
    );
    // Tr : Nat -> Type, node : (m n : Nat) -> (f : (b : Vec Nat m) -> Tr n) -> Tr (succ n)
    add(
        &mut e,
        ind(
            TR,
            "Tr",
            0,
            0,
            arr(nat(), ty()),
            vec![
                (LEAF, "Tr.leaf", tr(zero())),
                (
                    NODE,
                    "Tr.node",
                    pi(
                        "m",
                        nat(),
                        pi(
                            "n",
                            nat(),
                            pi(
                                "f",
                                pi("b", vec_(nat(), v("m")), tr(v("n"))),
                                tr(succ(v("n"))),
                            ),
                        ),
                    ),
                ),
            ],
            TR_REC,
        ),
    );

    // Q : Nat -> Nat -> Type,
    // Q.n : (m n : Nat) -> (f : (b1 : Nat) -> (b2 : Vec Nat m) -> Q b1 n) -> Q zero (succ n)
    add(
        &mut e,
        ind(
            Q,
            "Q",
            0,
            0,
            arr(nat(), arr(nat(), ty())),
            vec![
                (QZ, "Q.z", ap(k(Q), vec![zero(), zero()])),
                (
                    QN,
                    "Q.n",
                    pi(
                        "m",
                        nat(),
                        pi(
                            "n",
                            nat(),
                            pi("f", q_field_ty(), ap(k(Q), vec![zero(), succ(v("n"))])),
                        ),
                    ),
                ),
            ],
            Q_REC,
        ),
    );
    // len : (A : Type) -> (n : Nat) -> Vec A n -> Nat
    add(
        &mut e,
        def(
            LEN,
            "len",
            pi("A", ty(), pi("n", nat(), arr(vec_(v("A"), v("n")), nat()))),
            lam(
                "A",
                ty(),
                lam(
                    "n",
                    nat(),
                    lam(
                        "v",
                        vec_(v("A"), v("n")),
                        vec_rec(vec![
                            v("A"),
                            lam("n", nat(), lam("v", vec_(v("A"), v("n")), nat())),
                            zero(),
                            lam(
                                "n",
                                nat(),
                                lam(
                                    "a",
                                    v("A"),
                                    lam(
                                        "v",
                                        vec_(v("A"), v("n")),
                                        lam("ih", nat(), succ(v("ih"))),
                                    ),
                                ),
                            ),
                            v("n"),
                            v("v"),
                        ]),
                    ),
                ),
            ),
        ),
    );
    // map : (A B : Type) -> (A -> B) -> (n : Nat) -> Vec A n -> Vec B n
    add(
        &mut e,
        def(
            MAP,
            "map",
            pi(
                "A",
                ty(),
                pi(
                    "B",
                    ty(),
                    pi(
                        "f",
                        arr(v("A"), v("B")),
                        pi("n", nat(), arr(vec_(v("A"), v("n")), vec_(v("B"), v("n")))),
                    ),
                ),
            ),
            lam(
                "A",
                ty(),
                lam(
                    "B",
                    ty(),
                    lam(
                        "f",
                        arr(v("A"), v("B")),
                        lam(
                            "n",
                            nat(),
                            lam(
                                "v",
                                vec_(v("A"), v("n")),
                                vec_rec(vec![
                                    v("A"),
                                    lam(
                                        "n",
                                        nat(),
                                        lam("v", vec_(v("A"), v("n")), vec_(v("B"), v("n"))),
                                    ),
                                    nil(v("B")),
                                    lam(
                                        "n",
                                        nat(),
                                        lam(
                                            "a",
                                            v("A"),
                                            lam(
                                                "v",
                                                vec_(v("A"), v("n")),
                                                lam(
                                                    "ih",
                                                    vec_(v("B"), v("n")),
                                                    cons(
                                                        v("B"),
                                                        v("n"),
                                                        ap(v("f"), vec![v("a")]),
                                                        v("ih"),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                    v("n"),
                                    v("v"),
                                ]),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    // plen : (x y : Nat) -> Path x y -> Nat
    add(
        &mut e,
        def(
            PLEN,
            "plen",
            pi("x", nat(), pi("y", nat(), arr(path(v("x"), v("y")), nat()))),
            lam(
                "x",
                nat(),
                lam(
                    "y",
                    nat(),
                    lam(
                        "t",
                        path(v("x"), v("y")),
                        path_rec(vec![
                            lam(
                                "x",
                                nat(),
                                lam("y", nat(), lam("t", path(v("x"), v("y")), nat())),
                            ),
                            lam("a", nat(), zero()),
                            lam(
                                "a",
                                nat(),
                                lam(
                                    "b",
                                    nat(),
                                    lam(
                                        "c",
                                        nat(),
                                        lam(
                                            "h",
                                            nat(),
                                            lam(
                                                "p",
                                                path(v("b"), v("c")),
                                                lam("ih", nat(), succ(v("ih"))),
                                            ),
                                        ),
                                    ),
                                ),
                            ),
                            v("x"),
                            v("y"),
                            v("t"),
                        ]),
                    ),
                ),
            ),
        ),
    );
    // tsz : (G : (m : Nat) -> ((b : Vec Nat m) -> Nat) -> Nat) -> (x : Nat) -> Tr x -> Nat
    add(
        &mut e,
        def(
            TSZ,
            "tsz",
            pi("G", g_ty(), pi("x", nat(), arr(tr(v("x")), nat()))),
            lam(
                "G",
                g_ty(),
                lam(
                    "x",
                    nat(),
                    lam(
                        "t",
                        tr(v("x")),
                        tr_rec(vec![
                            lam("x", nat(), lam("t", tr(v("x")), nat())),
                            zero(),
                            lam(
                                "m",
                                nat(),
                                lam(
                                    "n",
                                    nat(),
                                    lam(
                                        "f",
                                        pi("b", vec_(nat(), v("m")), tr(v("n"))),
                                        lam(
                                            "ih",
                                            pi("b", vec_(nat(), v("m")), nat()),
                                            ap(v("G"), vec![v("m"), v("ih")]),
                                        ),
                                    ),
                                ),
                            ),
                            v("x"),
                            v("t"),
                        ]),
                    ),
                ),
            ),
        ),
    );
    // PT : (x y : Nat) -> Path x y -> Type  (large elimination; PT a c (step a b c h p) = PT b c p)
    add(
        &mut e,
        def(
            PT,
            "PT",
            pi("x", nat(), pi("y", nat(), arr(path(v("x"), v("y")), ty()))),
            lam(
                "x",
                nat(),
                lam(
                    "y",
                    nat(),
                    lam(
                        "t",
                        path(v("x"), v("y")),
                        ap(
                            kl(PATH_REC, Level::succ(Level::one())),
                            vec![
                                lam(
                                    "x",
                                    nat(),
                                    lam("y", nat(), lam("t", path(v("x"), v("y")), ty())),
                                ),
                                lam("a", nat(), nat()),
                                lam(
                                    "a",
                                    nat(),
                                    lam(
                                        "b",
                                        nat(),
                                        lam(
                                            "c",
                                            nat(),
                                            lam(
                                                "h",
                                                nat(),
                                                lam(
                                                    "p",
                                                    path(v("b"), v("c")),
                                                    lam("ih", ty(), v("ih")),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                v("x"),
                                v("y"),
                                v("t"),
                            ],
                        ),
                    ),
                ),
            ),
        ),
    );
    e
}

/// `(b1 : Nat) -> (b2 : Vec Nat m) -> Q b1 n`
fn q_field_ty() -> N {
    pi(
        "b1",
        nat(),
        pi("b2", vec_(nat(), v("m")), ap(k(Q), vec![v("b1"), v("n")])),
    )
}

fn g_ty() -> N {
    pi("m", nat(), arr(pi("b", vec_(nat(), v("m")), nat()), nat()))
}

fn whnf(e: &Env, c: &Ctx, n: &N) -> Term {
    whnf_with_ctx(e, &c.entries, &c.tm(n), &mut budget()).expect("whnf")
}

fn defeq(e: &Env, c: &Ctx, a: &N, b: &N) -> bool {
    is_def_eq_with_ctx(e, &c.entries, &c.tm(a), &c.tm(b), &mut budget()).expect("defeq")
}

fn try_thm(e: &Env, id: u32, t: N, proof: N) -> Result<(), KernelErrorV2> {
    let mut e2 = e.clone();
    e2.add_decl(thm(id, "t", t, proof), &mut budget())
}

// ---------------------------------------------------------------------------
// (a) Vec: one parameter, recursive field `v` after fields `n`, `a`
// ---------------------------------------------------------------------------

fn ctx_a() -> Ctx {
    Ctx::new(&[
        ("A", ty()),
        ("M", pi("n", nat(), arr(vec_(v("A"), v("n")), ty()))),
        ("z", ap(v("M"), vec![zero(), nil(v("A"))])),
        (
            "s",
            pi(
                "n",
                nat(),
                pi(
                    "a",
                    v("A"),
                    pi(
                        "v",
                        vec_(v("A"), v("n")),
                        arr(
                            ap(v("M"), vec![v("n"), v("v")]),
                            ap(v("M"), vec![succ(v("n")), cons(v("A"), v("n"), v("a"), v("v"))]),
                        ),
                    ),
                ),
            ),
        ),
        ("n", nat()),
        ("a", v("A")),
        ("v", vec_(v("A"), v("n"))),
    ])
}

fn redex_a() -> N {
    vec_rec(vec![
        v("A"),
        v("M"),
        v("z"),
        v("s"),
        succ(v("n")),
        cons(v("A"), v("n"), v("a"), v("v")),
    ])
}

/// The reduct `s n a v (Vec.rec A M z s IDX v)` with the given IH index.
fn reduct_a(idx: N) -> N {
    ap(
        v("s"),
        vec![
            v("n"),
            v("a"),
            v("v"),
            vec_rec(vec![v("A"), v("M"), v("z"), v("s"), idx, v("v")]),
        ],
    )
}

#[test]
fn a_vec_reduct_ih_index() {
    let e = env();
    let c = ctx_a();
    let got = whnf(&e, &c, &redex_a());
    // Before the fix the IH index `n` was left as the de Bruijn variable 0 of the
    // outer context, which here is `v` itself: `Vec.rec A M z s v v`.
    assert_eq!(got, c.tm(&reduct_a(v("n"))), "kernel reduct: {got:?}");
    assert!(defeq(&e, &c, &redex_a(), &reduct_a(v("n"))));
    assert!(!defeq(&e, &c, &redex_a(), &reduct_a(v("v"))));
}

fn len_cons_stmt(rhs_inner: N) -> N {
    pi(
        "A",
        ty(),
        pi(
            "n",
            nat(),
            pi(
                "a",
                v("A"),
                pi(
                    "v",
                    vec_(v("A"), v("n")),
                    eq1(
                        nat(),
                        ap(k(LEN), vec![v("A"), succ(v("n")), cons(v("A"), v("n"), v("a"), v("v"))]),
                        rhs_inner,
                    ),
                ),
            ),
        ),
    )
}

fn len_cons_proof() -> N {
    lam(
        "A",
        ty(),
        lam(
            "n",
            nat(),
            lam(
                "a",
                v("A"),
                lam(
                    "v",
                    vec_(v("A"), v("n")),
                    refl1(
                        nat(),
                        ap(k(LEN), vec![v("A"), succ(v("n")), cons(v("A"), v("n"), v("a"), v("v"))]),
                    ),
                ),
            ),
        ),
    )
}

#[test]
fn a_len_cons_by_refl() {
    let e = env();
    // True: len (cons a v) = succ (len v). Rejected before the fix.
    let r = try_thm(
        &e,
        60,
        len_cons_stmt(succ(ap(k(LEN), vec![v("A"), v("n"), v("v")]))),
        len_cons_proof(),
    );
    assert!(r.is_ok(), "{r:?}");
    // Closed instances compute (the IH is unstuck there, its index is never looked at).
    let c = Ctx::new(&[]);
    let one_vec = cons(nat(), zero(), zero(), nil(nat()));
    assert!(defeq(
        &e,
        &c,
        &ap(k(LEN), vec![nat(), succ(zero()), one_vec]),
        &succ(zero())
    ));
}

#[test]
fn a_map_cons_by_refl() {
    let e = env();
    let lhs = ap(
        k(MAP),
        vec![v("A"), v("B"), v("f"), succ(v("n")), cons(v("A"), v("n"), v("a"), v("v"))],
    );
    let rhs = cons(
        v("B"),
        v("n"),
        ap(v("f"), vec![v("a")]),
        ap(k(MAP), vec![v("A"), v("B"), v("f"), v("n"), v("v")]),
    );
    let binders = |body: N| -> N {
        pi(
            "A",
            ty(),
            pi(
                "B",
                ty(),
                pi(
                    "f",
                    arr(v("A"), v("B")),
                    pi("n", nat(), pi("a", v("A"), pi("v", vec_(v("A"), v("n")), body))),
                ),
            ),
        )
    };
    let lams = |body: N| -> N {
        lam(
            "A",
            ty(),
            lam(
                "B",
                ty(),
                lam(
                    "f",
                    arr(v("A"), v("B")),
                    lam("n", nat(), lam("a", v("A"), lam("v", vec_(v("A"), v("n")), body))),
                ),
            ),
        )
    };
    let stmt = binders(ap(
        kl(EQ, Level::one()),
        vec![vec_(v("B"), succ(v("n"))), lhs.clone(), rhs],
    ));
    let proof = lams(ap(
        kl(REFL, Level::one()),
        vec![vec_(v("B"), succ(v("n"))), lhs],
    ));
    // True; rejected before the fix.
    let r = try_thm(&e, 61, stmt, proof);
    assert!(r.is_ok(), "{r:?}");
}

// ---------------------------------------------------------------------------
// (b) Path: two indices, recursive field `p` after fields `a b c h`
// ---------------------------------------------------------------------------

fn path_motive_ctx(extra: &[(&'static str, N)]) -> Ctx {
    let mut binds: Vec<(&'static str, N)> = vec![
        ("M", pi("x", nat(), pi("y", nat(), arr(path(v("x"), v("y")), ty())))),
        ("mr", pi("a", nat(), ap(v("M"), vec![v("a"), v("a"), prefl(v("a"))]))),
        (
            "ms",
            pi(
                "a",
                nat(),
                pi(
                    "b",
                    nat(),
                    pi(
                        "c",
                        nat(),
                        pi(
                            "h",
                            nat(),
                            pi(
                                "p",
                                path(v("b"), v("c")),
                                arr(
                                    ap(v("M"), vec![v("b"), v("c"), v("p")]),
                                    ap(
                                        v("M"),
                                        vec![
                                            v("a"),
                                            v("c"),
                                            pstep(v("a"), v("b"), v("c"), v("h"), v("p")),
                                        ],
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    ];
    binds.extend_from_slice(extra);
    Ctx::new(&binds)
}

fn ctx_b() -> Ctx {
    path_motive_ctx(&[
        ("a", nat()),
        ("b", nat()),
        ("c", nat()),
        ("h", nat()),
        ("p", path(v("b"), v("c"))),
    ])
}

fn redex_b() -> N {
    path_rec(vec![
        v("M"),
        v("mr"),
        v("ms"),
        v("a"),
        v("c"),
        pstep(v("a"), v("b"), v("c"), v("h"), v("p")),
    ])
}

fn reduct_b(i: N, j: N) -> N {
    ap(
        v("ms"),
        vec![
            v("a"),
            v("b"),
            v("c"),
            v("h"),
            v("p"),
            path_rec(vec![v("M"), v("mr"), v("ms"), i, j, v("p")]),
        ],
    )
}

#[test]
fn b_path_reduct_ih_indices() {
    let e = env();
    let c = ctx_b();
    let got = whnf(&e, &c, &redex_b());
    // Before the fix the indices `(b, c)` came out as `(a, p)`. First index: round `h`
    // lowered it onto the slot meant for `c`, round `c` put `c` (outer var 2) there,
    // round `b` then hit that inserted var and put `b` (outer var 3), and round `a` hit
    // that and put `a`. Second index: lowered to 0 by round `h`, then never touched, so
    // it was the outer variable 0, `p`.
    assert_eq!(got, c.tm(&reduct_b(v("b"), v("c"))), "kernel reduct: {got:?}");
    assert!(defeq(&e, &c, &redex_b(), &reduct_b(v("b"), v("c"))));
    assert!(!defeq(&e, &c, &redex_b(), &reduct_b(v("a"), v("p"))));
    assert!(!defeq(&e, &c, &redex_b(), &reduct_b(v("c"), v("b"))));
}

fn plen_step_stmt(rhs: N) -> N {
    pi(
        "a",
        nat(),
        pi(
            "b",
            nat(),
            pi(
                "c",
                nat(),
                pi(
                    "h",
                    nat(),
                    pi(
                        "p",
                        path(v("b"), v("c")),
                        eq1(
                            nat(),
                            ap(
                                k(PLEN),
                                vec![v("a"), v("c"), pstep(v("a"), v("b"), v("c"), v("h"), v("p"))],
                            ),
                            rhs,
                        ),
                    ),
                ),
            ),
        ),
    )
}

fn plen_step_proof() -> N {
    lam(
        "a",
        nat(),
        lam(
            "b",
            nat(),
            lam(
                "c",
                nat(),
                lam(
                    "h",
                    nat(),
                    lam(
                        "p",
                        path(v("b"), v("c")),
                        refl1(
                            nat(),
                            ap(
                                k(PLEN),
                                vec![v("a"), v("c"), pstep(v("a"), v("b"), v("c"), v("h"), v("p"))],
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )
}

#[test]
fn b_plen_step_by_refl() {
    let e = env();
    let r = try_thm(
        &e,
        62,
        plen_step_stmt(succ(ap(k(PLEN), vec![v("b"), v("c"), v("p")]))),
        plen_step_proof(),
    );
    // True; rejected before the fix.
    assert!(r.is_ok(), "{r:?}");
}

/// Large elimination: `PT a c (step a b c h p)` computes to `PT b c p`, so the
/// identity is a function between them. Rejected before the fix.
#[test]
fn b_large_elim_coercion() {
    let e = env();
    let stmt = pi(
        "a",
        nat(),
        pi(
            "b",
            nat(),
            pi(
                "c",
                nat(),
                pi(
                    "h",
                    nat(),
                    pi(
                        "p",
                        path(v("b"), v("c")),
                        arr(
                            ap(k(PT), vec![v("b"), v("c"), v("p")]),
                            ap(
                                k(PT),
                                vec![v("a"), v("c"), pstep(v("a"), v("b"), v("c"), v("h"), v("p"))],
                            ),
                        ),
                    ),
                ),
            ),
        ),
    );
    let proof = lam(
        "a",
        nat(),
        lam(
            "b",
            nat(),
            lam(
                "c",
                nat(),
                lam(
                    "h",
                    nat(),
                    lam(
                        "p",
                        path(v("b"), v("c")),
                        lam("x", ap(k(PT), vec![v("b"), v("c"), v("p")]), v("x")),
                    ),
                ),
            ),
        ),
    );
    let mut e2 = e.clone();
    let r = e2.add_decl(def(63, "coe", stmt, proof), &mut budget());
    assert!(r.is_ok(), "{r:?}");
}

// ---------------------------------------------------------------------------
// (c) Tr: higher-order recursive field `f : (b : Vec Nat m) -> Tr n`
// ---------------------------------------------------------------------------

fn ctx_c() -> Ctx {
    Ctx::new(&[
        ("M", pi("x", nat(), arr(tr(v("x")), ty()))),
        ("ml", ap(v("M"), vec![zero(), k(LEAF)])),
        (
            "mn",
            pi(
                "m",
                nat(),
                pi(
                    "n",
                    nat(),
                    pi(
                        "f",
                        pi("b", vec_(nat(), v("m")), tr(v("n"))),
                        arr(
                            pi(
                                "b",
                                vec_(nat(), v("m")),
                                ap(v("M"), vec![v("n"), ap(v("f"), vec![v("b")])]),
                            ),
                            ap(v("M"), vec![succ(v("n")), node(v("m"), v("n"), v("f"))]),
                        ),
                    ),
                ),
            ),
        ),
        ("m", nat()),
        ("n", nat()),
        ("f", pi("b", vec_(nat(), v("m")), tr(v("n")))),
    ])
}

fn redex_c() -> N {
    tr_rec(vec![
        v("M"),
        v("ml"),
        v("mn"),
        succ(v("n")),
        node(v("m"), v("n"), v("f")),
    ])
}

/// `mn m n f (fun (b : Vec Nat DOM) => Tr.rec M ml mn IDX (f b))`; `IDX` is read under `b`.
fn reduct_c(dom: N, idx: N) -> N {
    ap(
        v("mn"),
        vec![
            v("m"),
            v("n"),
            v("f"),
            lam(
                "b",
                vec_(nat(), dom),
                tr_rec(vec![v("M"), v("ml"), v("mn"), idx, ap(v("f"), vec![v("b")])]),
            ),
        ],
    )
}

#[test]
fn c_tree_reduct_ih_binder_and_index() {
    let e = env();
    let c = ctx_c();
    let got = whnf(&e, &c, &redex_c());
    // Before the fix, two parts went wrong:
    // - the IH lambda's domain `Vec Nat m` came out as `Vec Nat f` (outer var 0 left in place);
    // - the IH index `n` was substituted without the shift past the inner binder `b`, so it
    //   was captured one level off and read as `f`.
    assert_eq!(got, c.tm(&reduct_c(v("m"), v("n"))), "kernel reduct: {got:?}");
    assert!(defeq(&e, &c, &redex_c(), &reduct_c(v("m"), v("n"))));
    assert!(!defeq(&e, &c, &redex_c(), &reduct_c(v("f"), v("f"))));
    assert!(!defeq(&e, &c, &redex_c(), &reduct_c(v("n"), v("n"))));
    assert!(!defeq(&e, &c, &redex_c(), &reduct_c(v("m"), v("m"))));
}

fn tsz_node_stmt(rhs: N) -> N {
    pi(
        "G",
        g_ty(),
        pi(
            "m",
            nat(),
            pi(
                "n",
                nat(),
                pi(
                    "f",
                    pi("b", vec_(nat(), v("m")), tr(v("n"))),
                    eq1(
                        nat(),
                        ap(k(TSZ), vec![v("G"), succ(v("n")), node(v("m"), v("n"), v("f"))]),
                        rhs,
                    ),
                ),
            ),
        ),
    )
}

fn tsz_node_proof() -> N {
    lam(
        "G",
        g_ty(),
        lam(
            "m",
            nat(),
            lam(
                "n",
                nat(),
                lam(
                    "f",
                    pi("b", vec_(nat(), v("m")), tr(v("n"))),
                    refl1(
                        nat(),
                        ap(k(TSZ), vec![v("G"), succ(v("n")), node(v("m"), v("n"), v("f"))]),
                    ),
                ),
            ),
        ),
    )
}

fn tsz_node_rhs(g_first: N) -> N {
    ap(
        v("G"),
        vec![
            g_first,
            lam(
                "b",
                vec_(nat(), v("m")),
                ap(k(TSZ), vec![v("G"), v("n"), ap(v("f"), vec![v("b")])]),
            ),
        ],
    )
}

#[test]
fn c_tsz_node_by_refl() {
    let e = env();
    // True; rejected before the fix.
    let r = try_thm(&e, 64, tsz_node_stmt(tsz_node_rhs(v("m"))), tsz_node_proof());
    assert!(r.is_ok(), "{r:?}");
}

// ---------------------------------------------------------------------------
// Step 2: attempts to make the defect accept something false
// ---------------------------------------------------------------------------

/// False equations over the same families are rejected: each statement is well-typed
/// and only its refl proof fails (a type mismatch at the closed-term check).
#[test]
fn x_false_equations_rejected() {
    let e = env();
    let mismatch = |r: Result<(), KernelErrorV2>| {
        assert!(
            matches!(&r, Err(KernelErrorV2::TypeMismatch { detail }) if detail == "closed term type mismatch"),
            "{r:?}"
        )
    };
    // len (cons a v) = len v
    mismatch(try_thm(
        &e,
        70,
        len_cons_stmt(ap(k(LEN), vec![v("A"), v("n"), v("v")])),
        len_cons_proof(),
    ));
    // plen (step a b c h p) = plen p
    mismatch(try_thm(
        &e,
        71,
        plen_step_stmt(ap(k(PLEN), vec![v("b"), v("c"), v("p")])),
        plen_step_proof(),
    ));
    // plen (step ..) = zero
    mismatch(try_thm(&e, 72, plen_step_stmt(zero()), plen_step_proof()));
    // tsz G (node m n f) = G m (fun b => zero)
    mismatch(try_thm(
        &e,
        73,
        tsz_node_stmt(ap(v("G"), vec![v("m"), lam("b", vec_(nat(), v("m")), zero())])),
        tsz_node_proof(),
    ));
    // tsz G (node m n f) = G m (fun b => tsz G n (f b)) with a different index on the IH
    // is not even expressible: `tsz G zero (f b)` is ill-typed (statement rejected).
    assert!(try_thm(
        &e,
        74,
        tsz_node_stmt(ap(
            v("G"),
            vec![
                v("m"),
                lam(
                    "b",
                    vec_(nat(), v("m")),
                    ap(k(TSZ), vec![v("G"), zero(), ap(v("f"), vec![v("b")])]),
                ),
            ],
        )),
        tsz_node_proof(),
    )
    .is_err());
}

/// "Same type" capture: put a `Nat` variable `z` innermost so the leftover outer
/// variable 0 in the Path IH has the right type. The wrong reduct is then
/// `Path.rec M mr ms b z q` where `q : Path b b`. A user term naming that index is
/// ill-typed unless `z` is definitionally `b`, and when `z` is let-bound to `b` the
/// wrong reduct agrees with the right one.
#[test]
fn x_same_type_capture() {
    let e = env();
    let mut c = path_motive_ctx(&[("a", nat()), ("b", nat()), ("q", path(v("b"), v("b")))]);
    c.push("z", nat(), None);
    let redex = path_rec(vec![
        v("M"),
        v("mr"),
        v("ms"),
        v("a"),
        v("b"),
        pstep(v("a"), v("b"), v("b"), zero(), v("q")),
    ]);
    let red = |i: N, j: N| {
        ap(
            v("ms"),
            vec![
                v("a"),
                v("b"),
                v("b"),
                zero(),
                v("q"),
                path_rec(vec![v("M"), v("mr"), v("ms"), i, j, v("q")]),
            ],
        )
    };
    let got = whnf(&e, &c, &redex);
    // Before the fix: `red(b, z)`, the captured `z` in the second index.
    assert_eq!(got, c.tm(&red(v("b"), v("b"))), "kernel reduct: {got:?}");
    assert!(!defeq(&e, &c, &redex, &red(v("b"), v("z"))));
    // The wrong IH, written as a user term, does not type-check.
    let user_ih = path_rec(vec![v("M"), v("mr"), v("ms"), v("b"), v("z"), v("q")]);
    assert!(infer_type_with_ctx(&e, &c.entries, &c.tm(&user_ih), &mut budget()).is_err());
    // With `z := b` let-bound, the leftover variable unfolds to the right index.
    let mut c2 = path_motive_ctx(&[("a", nat()), ("b", nat()), ("q", path(v("b"), v("b")))]);
    c2.push("z", nat(), Some(v("b")));
    assert!(defeq(&e, &c2, &redex, &red(v("b"), v("b"))));
}

/// Positivity reads the weak-head normal form of each field type. Here the field type
/// `PT a c (step a B c h p)` computes to the stuck IH `Path.rec .. B c p`, where
/// `B = (fun T => zero) J` mentions the inductive `J` being declared (and is
/// convertible to `zero`, so the constructor type checks). With the correct reduct
/// `J` appears in the field type and positivity rejects the declaration; the
/// defective reduct turns the IH indices `(B, c)` into `(a, p)` (the fields are bound in
/// the order `c a h p` so that the chain of re-substitutions skips `B`), dropping `B`,
/// so the declaration is accepted.
fn j_decl() -> DeclInputV2 {
    const J: u32 = 80;
    let b = ap(lam("T", ty(), zero()), vec![k(J)]);
    ind(
        J,
        "J",
        0,
        0,
        ty(),
        vec![(
            81,
            "J.mk",
            pi(
                "c",
                nat(),
                pi(
                    "a",
                    nat(),
                    pi(
                        "h",
                        nat(),
                        pi(
                            "p",
                            path(zero(), v("c")),
                            pi(
                                "x",
                                ap(
                                    k(PT),
                                    vec![v("a"), v("c"), pstep(v("a"), b, v("c"), v("h"), v("p"))],
                                ),
                                k(J),
                            ),
                        ),
                    ),
                ),
            ),
        )],
        82,
    )
}

#[test]
fn x_positivity_reads_defective_reduct() {
    let mut e = env();
    let r = e.add_decl(j_decl(), &mut budget());
    // Accepted before the fix (the occurrence of `J` was dropped with the wrong index).
    assert!(
        matches!(r, Err(KernelErrorV2::NonPositiveInductive { ind_id: 80, ctor_id: 81 })),
        "{r:?}"
    );
}

/// Two inner binders: the second binder's domain depends on an earlier field, and the
/// IH indices mix an inner binder (`b1`) with an earlier field (`n`).
#[test]
fn c2_two_inner_binders() {
    let e = env();
    let c = Ctx::new(&[
        ("M", pi("x", nat(), pi("y", nat(), arr(ap(k(Q), vec![v("x"), v("y")]), ty())))),
        ("mz", ap(v("M"), vec![zero(), zero(), k(QZ)])),
        (
            "mq",
            pi(
                "m",
                nat(),
                pi(
                    "n",
                    nat(),
                    pi(
                        "f",
                        q_field_ty(),
                        arr(
                            pi(
                                "b1",
                                nat(),
                                pi(
                                    "b2",
                                    vec_(nat(), v("m")),
                                    ap(
                                        v("M"),
                                        vec![v("b1"), v("n"), ap(v("f"), vec![v("b1"), v("b2")])],
                                    ),
                                ),
                            ),
                            ap(
                                v("M"),
                                vec![zero(), succ(v("n")), ap(k(QN), vec![v("m"), v("n"), v("f")])],
                            ),
                        ),
                    ),
                ),
            ),
        ),
        ("m", nat()),
        ("n", nat()),
        ("f", q_field_ty()),
    ]);
    let qrec = |args: Vec<N>| ap(kl(Q_REC, Level::one()), args);
    let redex = qrec(vec![
        v("M"),
        v("mz"),
        v("mq"),
        zero(),
        succ(v("n")),
        ap(k(QN), vec![v("m"), v("n"), v("f")]),
    ]);
    let expected = ap(
        v("mq"),
        vec![
            v("m"),
            v("n"),
            v("f"),
            lam(
                "b1",
                nat(),
                lam(
                    "b2",
                    vec_(nat(), v("m")),
                    qrec(vec![
                        v("M"),
                        v("mz"),
                        v("mq"),
                        v("b1"),
                        v("n"),
                        ap(v("f"), vec![v("b1"), v("b2")]),
                    ]),
                ),
            ),
        ],
    );
    let got = whnf(&e, &c, &redex);
    assert_eq!(got, c.tm(&expected), "kernel reduct: {got:?}");
}
