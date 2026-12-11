//! Differential test of the two independently written checkers on the cases of
//! `daoli-kernel-v2/tests/iota_indexed_ih.rs` (commit 5c66dc3d92 fixed kernel-v2's
//! ι-reduction through a recursive field of an indexed family).
//!
//! Each case is one native unit (`字`) built node by node: a shared prefix of
//! families and recursor-defined functions (items 0 ..= 11), then the case's own
//! item(s). The same sealed candidate is handed to
//!
//! * **daoli-wen-li** — committed into `Store::new(WenLiLaw)`; its verdict is the
//!   commit result (`CommitError::Law(Rejection { item, error })` on refusal);
//! * **kernel-v2** — committed into a store whose law admits everything under
//!   `WenLiLaw`'s law id ([`NoLaw`]), so the kernel's verdict never depends on
//!   wen-li having accepted the unit; then linearised by the referee and checked
//!   by `referee_verify_zi` against the case item's face goal.
//!
//! Every case asserts both verdicts, with the error kind on refusal. Where they
//! disagree today the test asserts today's behaviour and says which verdict is
//! wrong: kernel-v2 still reads constructor types up to weak-head reduction where
//! the ruling asks for a literal reading (section "The literal reading of a
//! constructor type"), and kernel-v2's ι leaves a family's universe parameters
//! uninstantiated (section "ι at a concrete universe"; a known defect).
//!
//! **One of the disagreements is a kernel-v2 soundness defect.** kernel-v2 does
//! not check that a recursive occurrence of the family carries the constructor's
//! own parameters (`check_strict_positivity`, daoli-kernel-v2/src/env.rs); with
//! the non-uniform `nest : (A : Type) → P Nat → P A` it accepts a closed term of
//! an empty type (`lit_nonuniform_param_kernel_proves_empty_today`). wen-li
//! refuses the family, so the two-key path is protected; a kernel-v2-only path
//! is not. The assertion pins today's behaviour and must flip with the fix.
//!
//! Sensitivity (measured when the file was written, before the cases added for
//! the literal reading): with kernel-v2's `src/check.rs` reverted to 5c66dc3d92^
//! the seven valid-reduct cases (len, map, plen, PT coercion, tsz, qsz, and the
//! `J` refusal) fail on the kernel-v2 side only; daoli-wen-li's verdicts do not move.
//!
//! The families (as in the kernel test):
//! * `Vec (A : Type) : Nat → Type` — `cons A n a (v : Vec A n) : Vec A (succ n)`;
//! * `Path : Nat → Nat → Type` — `step a b c h (p : Path b c) : Path a c`;
//! * `Tr : Nat → Type` — `node m n (f : Vec Nat m → Tr n) : Tr (succ n)`
//!   (higher-order recursive field, binder domain depending on an earlier field);
//! * `Q : Nat → Nat → Type` — `Q.n m n (f : (b1 : Nat) → Vec Nat m → Q b1 n) : Q zero (succ n)`
//!   (two inner binders, an IH index that is an inner binder).

use daoli_kernel_v2::KernelErrorV2;
use daoli_wen_li::{LiError, Level, Rejection, WenLiLaw, Xing};
use daoli_wen_referee::{linearize, referee_verify_zi, RefereeError};
use daoli_wen_ti::*;

const FUEL: u64 = 500_000_000;

// ---------------------------------------------------------------------------
// A permissive law under WenLiLaw's id, so kernel-v2 sees content wen-li refused
// ---------------------------------------------------------------------------

struct NoLaw;

impl Law<Xing> for NoLaw {
    const LAW_ID: LawId = <WenLiLaw as Law<Xing>>::LAW_ID;
    type Reject = ();
    fn admit(&self, _: &StoreView<'_, Xing>, _: &CandidateZi<Xing>, _: &mut Fuel) -> Result<(), ()> {
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Named term DSL, compiled to Xing nodes (de Bruijn indices)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum N {
    V(&'static str),
    /// An earlier item of the unit (`ItemRef`).
    I(u16, Vec<Level>),
    /// Constructor `c` of item `i`.
    C(u16, u16, Vec<Level>),
    /// Recursor of item `i`.
    R(u16, Vec<Level>),
    App(Box<N>, Box<N>),
    Lam(&'static str, Box<N>, Box<N>),
    Pi(&'static str, Box<N>, Box<N>),
    /// `let x : ty := val in body`.
    Let(&'static str, Box<N>, Box<N>, Box<N>),
    S(Level),
    /// The inductive being declared (only inside constructor types).
    SelfI,
}

fn v(x: &'static str) -> N {
    N::V(x)
}
fn ap(f: N, args: Vec<N>) -> N {
    args.into_iter().fold(f, |acc, a| N::App(Box::new(acc), Box::new(a)))
}
fn lam(x: &'static str, dom: N, body: N) -> N {
    N::Lam(x, Box::new(dom), Box::new(body))
}
fn pi(x: &'static str, dom: N, cod: N) -> N {
    N::Pi(x, Box::new(dom), Box::new(cod))
}
fn let_(x: &'static str, t: N, val: N, body: N) -> N {
    N::Let(x, Box::new(t), Box::new(val), Box::new(body))
}
fn arr(dom: N, cod: N) -> N {
    pi("_", dom, cod)
}
fn ty() -> N {
    N::S(Level::one())
}
fn prop() -> N {
    N::S(Level::Zero)
}
fn s() -> N {
    N::SelfI
}
fn l2() -> Level {
    Level::succ(Level::one())
}

impl N {
    fn compile(&self, y: &mut Yun<Xing>, names: &mut Vec<&'static str>) -> Local {
        let x = match self {
            N::V(x) => {
                let pos = names.iter().rposition(|n| n == x).unwrap_or_else(|| panic!("unbound {x}"));
                Xing::Var((names.len() - 1 - pos) as u16)
            }
            N::I(i, ls) => Xing::ItemRef { item: ItemIdx(*i), levels: ls.clone().into() },
            N::C(i, c, ls) => Xing::ItemCtor { item: ItemIdx(*i), ctor_idx: *c, levels: ls.clone().into() },
            N::R(i, ls) => Xing::ItemRec { item: ItemIdx(*i), levels: ls.clone().into() },
            N::App(f, a) => {
                let fun = f.compile(y, names);
                let arg = a.compile(y, names);
                Xing::App { fun, arg }
            }
            N::Lam(x, d, b) | N::Pi(x, d, b) => {
                let dom = d.compile(y, names);
                names.push(x);
                let body = b.compile(y, names);
                names.pop();
                if matches!(self, N::Lam(..)) {
                    Xing::Lam { dom, body }
                } else {
                    Xing::Pi { dom, cod: body }
                }
            }
            N::Let(x, t, val, b) => {
                let ty = t.compile(y, names);
                let val = val.compile(y, names);
                names.push(x);
                let body = b.compile(y, names);
                names.pop();
                Xing::Let { ty, val, body }
            }
            N::S(l) => Xing::Sort(l.clone()),
            N::SelfI => Xing::SelfInd,
        };
        y.push_node(x)
    }
}

// ---------------------------------------------------------------------------
// Unit builder
// ---------------------------------------------------------------------------

struct U {
    y: Yun<Xing>,
    tag: u16,
}

impl U {
    fn new() -> Self {
        U { y: Yun::new(), tag: 0 }
    }
    fn c(&mut self, n: &N) -> Local {
        n.compile(&mut self.y, &mut Vec::new())
    }
    fn item(&mut self, role: Role, univ: u8, sig: Local, body: Body) -> u16 {
        let meta =
            ItemMeta { sig, body, role, reach: Reach::Out, wall: Wall::LI, stratum: 0, univ_params: univ };
        self.y.add_item(meta).0
    }
    fn ind(&mut self, univ: u8, num_params: u16, arity: N, ctors: Vec<N>) -> u16 {
        let a = self.c(&arity);
        let cs: Vec<Local> = ctors.iter().map(|t| self.c(t)).collect();
        self.tag += 1;
        let b = self.y.push_node(Xing::Ind { tag: self.tag, num_params, arity: a, ctor_tys: cs.into() });
        self.item(Role::Ti, univ, a, Body::Shown(b))
    }
    fn def(&mut self, sig: N, val: N) -> u16 {
        self.def_u(0, sig, val)
    }
    /// A definition with `univ` universe parameters.
    fn def_u(&mut self, univ: u8, sig: N, val: N) -> u16 {
        let (t, b) = (self.c(&sig), self.c(&val));
        self.item(Role::Yong, univ, t, Body::Shown(b))
    }
    fn thm(&mut self, sig: N, proof: N) -> u16 {
        self.thm_u(0, sig, proof)
    }
    /// A theorem with `univ` universe parameters.
    fn thm_u(&mut self, univ: u8, sig: N, proof: N) -> u16 {
        let (t, b) = (self.c(&sig), self.c(&proof));
        self.item(Role::Lv, univ, t, Body::Hidden(b))
    }
    fn close(self) -> CandidateZi<Xing> {
        self.y.close(1, WenLiLaw::LAW_ID).expect("close")
    }
}

// ---------------------------------------------------------------------------
// The shared prefix: items 0 ..= 11
// ---------------------------------------------------------------------------

const NAT: u16 = 0;
const EQ: u16 = 1;
const VEC: u16 = 2;
const PATH: u16 = 3;
const TR: u16 = 4;
const Q: u16 = 5;
const LEN: u16 = 6;
const MAP: u16 = 7;
const PLEN: u16 = 8;
const TSZ: u16 = 9;
const QSZ: u16 = 10;
const PT: u16 = 11;
/// The first item of a case.
const CASE: u16 = 12;

fn nat() -> N {
    N::I(NAT, vec![])
}
fn zero() -> N {
    N::C(NAT, 0, vec![])
}
fn succ(x: N) -> N {
    ap(N::C(NAT, 1, vec![]), vec![x])
}
/// `Eq.{1} T a b` (for `T : Type`).
fn eq1(t: N, a: N, b: N) -> N {
    ap(N::I(EQ, vec![Level::one()]), vec![t, a, b])
}
fn refl1(t: N, a: N) -> N {
    ap(N::C(EQ, 0, vec![Level::one()]), vec![t, a])
}
fn vec_(a: N, n: N) -> N {
    ap(N::I(VEC, vec![]), vec![a, n])
}
fn nil(a: N) -> N {
    ap(N::C(VEC, 0, vec![]), vec![a])
}
fn cons(a: N, n: N, x: N, xs: N) -> N {
    ap(N::C(VEC, 1, vec![]), vec![a, n, x, xs])
}
fn path(x: N, y: N) -> N {
    ap(N::I(PATH, vec![]), vec![x, y])
}
fn pstep(a: N, b: N, c: N, h: N, p: N) -> N {
    ap(N::C(PATH, 1, vec![]), vec![a, b, c, h, p])
}
fn tr(x: N) -> N {
    ap(N::I(TR, vec![]), vec![x])
}
fn node(m: N, n: N, f: N) -> N {
    ap(N::C(TR, 1, vec![]), vec![m, n, f])
}
fn qq(x: N, y: N) -> N {
    ap(N::I(Q, vec![]), vec![x, y])
}
fn qn(m: N, n: N, f: N) -> N {
    ap(N::C(Q, 1, vec![]), vec![m, n, f])
}
/// Recursors at motive universe `Type` (`Sort 1`).
fn rec1(i: u16, args: Vec<N>) -> N {
    ap(N::R(i, vec![Level::one()]), args)
}

/// `(m : Nat) → ((b : Vec Nat m) → Nat) → Nat`
fn g_ty() -> N {
    pi("m", nat(), arr(pi("b", vec_(nat(), v("m")), nat()), nat()))
}
/// `(b1 : Nat) → (b2 : Vec Nat m) → Q b1 n`
fn q_field_ty() -> N {
    pi("b1", nat(), pi("b2", vec_(nat(), v("m")), qq(v("b1"), v("n"))))
}
/// `(m : Nat) → ((b1 : Nat) → (b2 : Vec Nat m) → Nat) → Nat`
fn h_ty() -> N {
    pi("m", nat(), arr(pi("b1", nat(), pi("b2", vec_(nat(), v("m")), nat())), nat()))
}

fn prefix() -> U {
    let mut u = U::new();
    // 0 Nat : Type
    assert_eq!(u.ind(0, 0, ty(), vec![s(), arr(s(), s())]), NAT);
    // 1 Eq.{u} (A : Sort u) (a : A) : A → Prop
    let su = || N::S(Level::Param(0));
    assert_eq!(
        u.ind(
            1,
            2,
            pi("A", su(), pi("a", v("A"), arr(v("A"), prop()))),
            vec![pi("A", su(), pi("a", v("A"), ap(s(), vec![v("A"), v("a"), v("a")])))],
        ),
        EQ
    );
    // 2 Vec (A : Type) : Nat → Type
    assert_eq!(
        u.ind(
            0,
            1,
            pi("A", ty(), arr(nat(), ty())),
            vec![
                pi("A", ty(), ap(s(), vec![v("A"), zero()])),
                pi(
                    "A",
                    ty(),
                    pi(
                        "n",
                        nat(),
                        pi(
                            "a",
                            v("A"),
                            pi("v", ap(s(), vec![v("A"), v("n")]), ap(s(), vec![v("A"), succ(v("n"))])),
                        ),
                    ),
                ),
            ],
        ),
        VEC
    );
    // 3 Path : Nat → Nat → Type
    assert_eq!(
        u.ind(
            0,
            0,
            arr(nat(), arr(nat(), ty())),
            vec![
                pi("a", nat(), ap(s(), vec![v("a"), v("a")])),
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
                                pi("p", ap(s(), vec![v("b"), v("c")]), ap(s(), vec![v("a"), v("c")])),
                            ),
                        ),
                    ),
                ),
            ],
        ),
        PATH
    );
    // 4 Tr : Nat → Type
    assert_eq!(
        u.ind(
            0,
            0,
            arr(nat(), ty()),
            vec![
                ap(s(), vec![zero()]),
                pi(
                    "m",
                    nat(),
                    pi(
                        "n",
                        nat(),
                        pi(
                            "f",
                            pi("b", vec_(nat(), v("m")), ap(s(), vec![v("n")])),
                            ap(s(), vec![succ(v("n"))]),
                        ),
                    ),
                ),
            ],
        ),
        TR
    );
    // 5 Q : Nat → Nat → Type
    assert_eq!(
        u.ind(
            0,
            0,
            arr(nat(), arr(nat(), ty())),
            vec![
                ap(s(), vec![zero(), zero()]),
                pi(
                    "m",
                    nat(),
                    pi(
                        "n",
                        nat(),
                        pi(
                            "f",
                            pi("b1", nat(), pi("b2", vec_(nat(), v("m")), ap(s(), vec![v("b1"), v("n")]))),
                            ap(s(), vec![zero(), succ(v("n"))]),
                        ),
                    ),
                ),
            ],
        ),
        Q
    );
    // 6 len : (A : Type) → (n : Nat) → Vec A n → Nat
    assert_eq!(
        u.def(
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
                        rec1(
                            VEC,
                            vec![
                                v("A"),
                                lam("n", nat(), lam("v", vec_(v("A"), v("n")), nat())),
                                zero(),
                                lam(
                                    "n",
                                    nat(),
                                    lam("a", v("A"), lam("v", vec_(v("A"), v("n")), lam("ih", nat(), succ(v("ih"))))),
                                ),
                                v("n"),
                                v("v"),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        LEN
    );
    // 7 map : (A B : Type) → (A → B) → (n : Nat) → Vec A n → Vec B n
    assert_eq!(
        u.def(
            pi(
                "A",
                ty(),
                pi(
                    "B",
                    ty(),
                    arr(arr(v("A"), v("B")), pi("n", nat(), arr(vec_(v("A"), v("n")), vec_(v("B"), v("n"))))),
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
                                rec1(
                                    VEC,
                                    vec![
                                        v("A"),
                                        lam("n", nat(), lam("v", vec_(v("A"), v("n")), vec_(v("B"), v("n")))),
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
                                                        cons(v("B"), v("n"), ap(v("f"), vec![v("a")]), v("ih")),
                                                    ),
                                                ),
                                            ),
                                        ),
                                        v("n"),
                                        v("v"),
                                    ],
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
        MAP
    );
    // Path.rec minors of plen / PT: `fun a b c h p ih => body`.
    let step_minor = |ih_ty: N, body: N| {
        lam(
            "a",
            nat(),
            lam(
                "b",
                nat(),
                lam("c", nat(), lam("h", nat(), lam("p", path(v("b"), v("c")), lam("ih", ih_ty, body)))),
            ),
        )
    };
    // 8 plen : (x y : Nat) → Path x y → Nat
    assert_eq!(
        u.def(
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
                        rec1(
                            PATH,
                            vec![
                                lam("x", nat(), lam("y", nat(), lam("t", path(v("x"), v("y")), nat()))),
                                lam("a", nat(), zero()),
                                step_minor(nat(), succ(v("ih"))),
                                v("x"),
                                v("y"),
                                v("t"),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        PLEN
    );
    // 9 tsz : (G : g_ty) → (x : Nat) → Tr x → Nat
    assert_eq!(
        u.def(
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
                        rec1(
                            TR,
                            vec![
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
                            ],
                        ),
                    ),
                ),
            ),
        ),
        TSZ
    );
    // 10 qsz : (H : h_ty) → (x y : Nat) → Q x y → Nat
    assert_eq!(
        u.def(
            pi("H", h_ty(), pi("x", nat(), pi("y", nat(), arr(qq(v("x"), v("y")), nat())))),
            lam(
                "H",
                h_ty(),
                lam(
                    "x",
                    nat(),
                    lam(
                        "y",
                        nat(),
                        lam(
                            "t",
                            qq(v("x"), v("y")),
                            rec1(
                                Q,
                                vec![
                                    lam("x", nat(), lam("y", nat(), lam("t", qq(v("x"), v("y")), nat()))),
                                    zero(),
                                    lam(
                                        "m",
                                        nat(),
                                        lam(
                                            "n",
                                            nat(),
                                            lam(
                                                "f",
                                                q_field_ty(),
                                                lam(
                                                    "ih",
                                                    pi("b1", nat(), pi("b2", vec_(nat(), v("m")), nat())),
                                                    ap(v("H"), vec![v("m"), v("ih")]),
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
        ),
        QSZ
    );
    // 11 PT : (x y : Nat) → Path x y → Type   (large elimination into Type)
    assert_eq!(
        u.def(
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
                            N::R(PATH, vec![l2()]),
                            vec![
                                lam("x", nat(), lam("y", nat(), lam("t", path(v("x"), v("y")), ty()))),
                                lam("a", nat(), nat()),
                                step_minor(ty(), v("ih")),
                                v("x"),
                                v("y"),
                                v("t"),
                            ],
                        ),
                    ),
                ),
            ),
        ),
        PT
    );
    u
}

// ---------------------------------------------------------------------------
// The two verdicts
// ---------------------------------------------------------------------------

/// daoli-wen-li's verdict on a unit.
fn wen_li(c: &CandidateZi<Xing>) -> Result<(), Rejection> {
    let mut st = Store::new(WenLiLaw);
    match st.commit(Delta::Ning(c.clone()), &mut Fuel::new(FUEL)) {
        Ok(_) => Ok(()),
        Err(CommitError::Law(r)) => Err(r),
        Err(e) => panic!("membrane refused the unit before the law ran: {e:?}"),
    }
}

/// kernel-v2's verdict on the same unit, through the referee's linearisation,
/// with `item` as the certificate root. Also returns the kernel ids of `item`
/// (its own id and, for an inductive, its constructor ids).
fn kernel(c: &CandidateZi<Xing>, item: u16) -> (Result<(), RefereeError>, u32, Vec<u32>) {
    let mut st = Store::new(NoLaw);
    let face = st.commit(Delta::Ning(c.clone()), &mut Fuel::new(FUEL)).expect("commit (no law)").face;
    let lin = linearize(&st, &[face], None).expect("linearize");
    let ic = lin.consts(face, ItemIdx(item)).expect("item consts");
    let (id, ctors) = (ic.id, ic.ctors.clone());
    (referee_verify_zi(&st, face, ItemIdx(item), None).map(|_| ()), id, ctors)
}

fn both_accept(c: &CandidateZi<Xing>, item: u16) {
    let li = wen_li(c);
    assert_eq!(li, Ok(()), "daoli-wen-li");
    let (k, _, _) = kernel(c, item);
    assert_eq!(k, Ok(()), "kernel-v2");
}

/// Both refuse with a type mismatch at the case item (wen-li `TypeMismatch` at
/// that item; kernel-v2 `TypeMismatch { "closed term type mismatch" }`).
fn both_mismatch(c: &CandidateZi<Xing>, item: u16) {
    let li = wen_li(c);
    assert_eq!(li, Err(Rejection { item: Some(ItemIdx(item)), error: LiError::TypeMismatch }), "daoli-wen-li");
    let (k, _, _) = kernel(c, item);
    assert!(
        matches!(&k, Err(RefereeError::Kernel(KernelErrorV2::TypeMismatch { detail })) if detail == "closed term type mismatch"),
        "kernel-v2: {k:?}"
    );
}

fn case(f: impl FnOnce(&mut U) -> u16) -> (CandidateZi<Xing>, u16) {
    let mut u = prefix();
    let i = f(&mut u);
    (u.close(), i)
}

// ---------------------------------------------------------------------------
// The prefix itself
// ---------------------------------------------------------------------------

#[test]
fn prefix_accepted_by_both() {
    let c = prefix().close();
    both_accept(&c, PT);
}

// ---------------------------------------------------------------------------
// (a) Vec
// ---------------------------------------------------------------------------

fn len_cons_stmt(rhs: N) -> N {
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
                        ap(N::I(LEN, vec![]), vec![v("A"), succ(v("n")), cons(v("A"), v("n"), v("a"), v("v"))]),
                        rhs,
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
                        ap(N::I(LEN, vec![]), vec![v("A"), succ(v("n")), cons(v("A"), v("n"), v("a"), v("v"))]),
                    ),
                ),
            ),
        ),
    )
}

/// `len (cons a v) = succ (len v)` by reflexivity.
#[test]
fn a_len_cons_by_refl() {
    let (c, i) = case(|u| {
        u.thm(len_cons_stmt(succ(ap(N::I(LEN, vec![]), vec![v("A"), v("n"), v("v")]))), len_cons_proof())
    });
    both_accept(&c, i);
}

/// `map f (cons a v) = cons (f a) (map f v)` by reflexivity.
#[test]
fn a_map_cons_by_refl() {
    let (c, i) = case(|u| {
        let lhs = ap(
            N::I(MAP, vec![]),
            vec![v("A"), v("B"), v("f"), succ(v("n")), cons(v("A"), v("n"), v("a"), v("v"))],
        );
        let rhs = cons(
            v("B"),
            v("n"),
            ap(v("f"), vec![v("a")]),
            ap(N::I(MAP, vec![]), vec![v("A"), v("B"), v("f"), v("n"), v("v")]),
        );
        let doms = || {
            [
                ("A", ty()),
                ("B", ty()),
                ("f", arr(v("A"), v("B"))),
                ("n", nat()),
                ("a", v("A")),
                ("v", vec_(v("A"), v("n"))),
            ]
        };
        let stmt =
            doms().into_iter().rev().fold(eq1(vec_(v("B"), succ(v("n"))), lhs.clone(), rhs), |b, (x, d)| pi(x, d, b));
        let proof =
            doms().into_iter().rev().fold(refl1(vec_(v("B"), succ(v("n"))), lhs), |b, (x, d)| lam(x, d, b));
        u.thm(stmt, proof)
    });
    both_accept(&c, i);
}

/// False: `len (cons a v) = len v`.
#[test]
fn a_false_len_cons_refused() {
    let (c, i) =
        case(|u| u.thm(len_cons_stmt(ap(N::I(LEN, vec![]), vec![v("A"), v("n"), v("v")])), len_cons_proof()));
    both_mismatch(&c, i);
}

// ---------------------------------------------------------------------------
// (b) Path
// ---------------------------------------------------------------------------

fn path_doms() -> [(&'static str, N); 5] {
    [("a", nat()), ("b", nat()), ("c", nat()), ("h", nat()), ("p", path(v("b"), v("c")))]
}

fn plen_lhs() -> N {
    ap(N::I(PLEN, vec![]), vec![v("a"), v("c"), pstep(v("a"), v("b"), v("c"), v("h"), v("p"))])
}

fn plen_step_stmt(rhs: N) -> N {
    path_doms().into_iter().rev().fold(eq1(nat(), plen_lhs(), rhs), |b, (x, d)| pi(x, d, b))
}

fn plen_step_proof() -> N {
    path_doms().into_iter().rev().fold(refl1(nat(), plen_lhs()), |b, (x, d)| lam(x, d, b))
}

/// `plen (step a b c h p) = succ (plen p)` by reflexivity (IH indices `(b, c)`).
#[test]
fn b_plen_step_by_refl() {
    let (c, i) = case(|u| {
        u.thm(plen_step_stmt(succ(ap(N::I(PLEN, vec![]), vec![v("b"), v("c"), v("p")]))), plen_step_proof())
    });
    both_accept(&c, i);
}

/// Large elimination: `PT a c (step a b c h p)` computes to `PT b c p`, so the
/// identity is a coercion between them.
#[test]
fn b_large_elim_coercion() {
    let (c, i) = case(|u| {
        let from = ap(N::I(PT, vec![]), vec![v("a"), v("c"), pstep(v("a"), v("b"), v("c"), v("h"), v("p"))]);
        let to = ap(N::I(PT, vec![]), vec![v("b"), v("c"), v("p")]);
        let sig = path_doms().into_iter().rev().fold(arr(from.clone(), to), |b, (x, d)| pi(x, d, b));
        let val = path_doms().into_iter().rev().fold(lam("x", from, v("x")), |b, (x, d)| lam(x, d, b));
        u.def(sig, val)
    });
    both_accept(&c, i);
}

/// False: `plen (step a b c h p) = plen p` and `= zero`.
#[test]
fn b_false_plen_step_refused() {
    let (c, i) =
        case(|u| u.thm(plen_step_stmt(ap(N::I(PLEN, vec![]), vec![v("b"), v("c"), v("p")])), plen_step_proof()));
    both_mismatch(&c, i);
    let (c, i) = case(|u| u.thm(plen_step_stmt(zero()), plen_step_proof()));
    both_mismatch(&c, i);
}

// ---------------------------------------------------------------------------
// (c) Tr: higher-order recursive field; (c2) Q: two inner binders
// ---------------------------------------------------------------------------

fn tsz_doms() -> [(&'static str, N); 4] {
    [("G", g_ty()), ("m", nat()), ("n", nat()), ("f", pi("b", vec_(nat(), v("m")), tr(v("n"))))]
}

fn tsz_lhs() -> N {
    ap(N::I(TSZ, vec![]), vec![v("G"), succ(v("n")), node(v("m"), v("n"), v("f"))])
}

fn tsz_node_stmt(rhs: N) -> N {
    tsz_doms().into_iter().rev().fold(eq1(nat(), tsz_lhs(), rhs), |b, (x, d)| pi(x, d, b))
}

fn tsz_node_proof() -> N {
    tsz_doms().into_iter().rev().fold(refl1(nat(), tsz_lhs()), |b, (x, d)| lam(x, d, b))
}

/// `tsz G (node m n f) = G m (fun b => tsz G n (f b))` by reflexivity
/// (IH `fun (b : Vec Nat m) => Tr.rec .. n (f b)`).
#[test]
fn c_tsz_node_by_refl() {
    let (c, i) = case(|u| {
        let rhs = ap(
            v("G"),
            vec![
                v("m"),
                lam("b", vec_(nat(), v("m")), ap(N::I(TSZ, vec![]), vec![v("G"), v("n"), ap(v("f"), vec![v("b")])])),
            ],
        );
        u.thm(tsz_node_stmt(rhs), tsz_node_proof())
    });
    both_accept(&c, i);
}

/// False: `tsz G (node m n f) = G m (fun b => zero)`.
#[test]
fn c_false_tsz_node_refused() {
    let (c, i) = case(|u| {
        u.thm(tsz_node_stmt(ap(v("G"), vec![v("m"), lam("b", vec_(nat(), v("m")), zero())])), tsz_node_proof())
    });
    both_mismatch(&c, i);
}

/// `qsz H (Q.n m n f) = H m (fun b1 b2 => qsz H b1 n (f b1 b2))` by reflexivity:
/// the IH indices mix an inner binder (`b1`) and an earlier field (`n`), and the
/// second inner binder's domain depends on an earlier field (`m`).
#[test]
fn c2_qsz_two_inner_binders_by_refl() {
    let (c, i) = case(|u| {
        let doms = || [("H", h_ty()), ("m", nat()), ("n", nat()), ("f", q_field_ty())];
        let lhs = ap(N::I(QSZ, vec![]), vec![v("H"), zero(), succ(v("n")), qn(v("m"), v("n"), v("f"))]);
        let rhs = ap(
            v("H"),
            vec![
                v("m"),
                lam(
                    "b1",
                    nat(),
                    lam(
                        "b2",
                        vec_(nat(), v("m")),
                        ap(N::I(QSZ, vec![]), vec![v("H"), v("b1"), v("n"), ap(v("f"), vec![v("b1"), v("b2")])]),
                    ),
                ),
            ],
        );
        let stmt = doms().into_iter().rev().fold(eq1(nat(), lhs.clone(), rhs), |b, (x, d)| pi(x, d, b));
        let proof = doms().into_iter().rev().fold(refl1(nat(), lhs), |b, (x, d)| lam(x, d, b));
        u.thm(stmt, proof)
    });
    both_accept(&c, i);
}

// ---------------------------------------------------------------------------
// Positivity
// ---------------------------------------------------------------------------

/// Plainly non-positive: `Bad : Type`, `mk : (Bad → Nat) → Bad`.
#[test]
fn p_bad_negative_occurrence_refused() {
    let (c, i) = case(|u| u.ind(0, 0, ty(), vec![arr(arr(s(), nat()), s())]));
    assert_eq!(
        wen_li(&c),
        Err(Rejection { item: Some(ItemIdx(i)), error: LiError::NonPositive { ctor: 0, field: 0 } })
    );
    let (k, id, ctors) = kernel(&c, i);
    assert_eq!(k, Err(RefereeError::Kernel(KernelErrorV2::NonPositiveInductive { ind_id: id, ctor_id: ctors[0] })));
}

/// Non-positive in an indexed family: `BadV : Nat → Type`,
/// `mk : (n : Nat) → (BadV n → Nat) → BadV (succ n)`.
#[test]
fn p_badv_indexed_negative_occurrence_refused() {
    let (c, i) = case(|u| {
        u.ind(
            0,
            0,
            arr(nat(), ty()),
            vec![pi("n", nat(), arr(arr(ap(s(), vec![v("n")]), nat()), ap(s(), vec![succ(v("n"))])))],
        )
    });
    assert_eq!(
        wen_li(&c),
        Err(Rejection { item: Some(ItemIdx(i)), error: LiError::NonPositive { ctor: 0, field: 1 } })
    );
    let (k, id, ctors) = kernel(&c, i);
    assert_eq!(k, Err(RefereeError::Kernel(KernelErrorV2::NonPositiveInductive { ind_id: id, ctor_id: ctors[0] })));
}

/// Positive and recursive through an indexed family's IH: `Ok : Nat → Type`,
/// `mk : (n : Nat) → (Vec Nat n → Ok n) → Ok (succ n)` is accepted by both.
#[test]
fn p_indexed_strictly_positive_accepted() {
    let (c, i) = case(|u| {
        u.ind(
            0,
            0,
            arr(nat(), ty()),
            vec![
                ap(s(), vec![zero()]),
                pi("n", nat(), arr(pi("b", vec_(nat(), v("n")), ap(s(), vec![v("n")])), ap(s(), vec![succ(v("n"))]))),
            ],
        )
    });
    both_accept(&c, i);
}

/// The `J` declaration of `iota_indexed_ih.rs::j_decl`.
///
/// `J : Type`, `J.mk : (c a h : Nat) → (p : Path zero c) → PT a c (step a B c h p) → J`
/// with `B = (fun T : Type => zero) J`. The field type computes (δ PT, ι on `step`) to
/// the stuck IH `Path.rec .. B c p`, and is convertible to `PT a c (step a zero c h p)`,
/// in which `J` does not occur.
///
/// Both refuse it, for the same reason: `J` occurs in the field's type other than as
/// the head of its final codomain (inside the β-redex `B`).
///
/// * kernel-v2 (after 5c66dc3d92) weak-head normalises the field type; the stuck
///   recursor's unreduced argument `B` still mentions `J` syntactically.
/// * daoli-wen-li reads the field type literally, with no reduction
///   (src/inductive.rs, `positivity` → `mentions_self`).
///
/// Before the literal reading, daoli-wen-li evaluated the field type to a value
/// first (NbE evaluates arguments eagerly, so `B` was already `zero`) and accepted:
/// it was the more permissive of the two, deciding positivity up to conversion
/// where kernel-v2, like Lean 4, decides it on syntax. The ruling is that the
/// stricter, literal reading wins; see the section on the literal reading below
/// for the places where kernel-v2 is still the more permissive one.
#[test]
fn p_j_spurious_occurrence_refused_by_both() {
    let (c, i) = j_case(ap(lam("T", ty(), zero()), vec![s()]));
    assert_eq!(
        wen_li(&c),
        Err(Rejection { item: Some(ItemIdx(i)), error: LiError::NonPositive { ctor: 0, field: 4 } }),
        "daoli-wen-li"
    );
    let (k, id, ctors) = kernel(&c, i);
    assert_eq!(k, Err(RefereeError::Kernel(KernelErrorV2::NonPositiveInductive { ind_id: id, ctor_id: ctors[0] })));
}

/// Control for the `J` case: with `B = zero` written out (no β-redex mentioning
/// `J`), both accept. So the only difference kernel-v2 reacts to is the
/// syntactic occurrence inside the redex.
#[test]
fn p_j_control_without_redex_accepted() {
    let (c, i) = j_case(zero());
    both_accept(&c, i);
}

fn j_case(b: N) -> (CandidateZi<Xing>, u16) {
    case(|u| {
        u.ind(
            0,
            0,
            ty(),
            vec![pi(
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
                                ap(N::I(PT, vec![]), vec![v("a"), v("c"), pstep(v("a"), b, v("c"), v("h"), v("p"))]),
                                s(),
                            ),
                        ),
                    ),
                ),
            )],
        )
    })
}

/// A negative occurrence nested under an indexed family:
/// `J3 : Type`, `mk : (Vec J3 zero → Nat) → J3`, refused by both.
#[test]
fn p_negative_under_indexed_family_refused() {
    let (c, i) = case(|u| u.ind(0, 0, ty(), vec![arr(arr(vec_(s(), zero()), nat()), s())]));
    assert_eq!(
        wen_li(&c),
        Err(Rejection { item: Some(ItemIdx(i)), error: LiError::NonPositive { ctor: 0, field: 0 } })
    );
    let (k, id, ctors) = kernel(&c, i);
    assert_eq!(k, Err(RefereeError::Kernel(KernelErrorV2::NonPositiveInductive { ind_id: id, ctor_id: ctors[0] })));
}

// ---------------------------------------------------------------------------
// Large elimination out of Prop: only for subsingletons
// ---------------------------------------------------------------------------

/// Accepted: `Eq` (one constructor, no fields) eliminates into `Type`:
/// `cast : (A B : Type) → Eq.{2} Type A B → A → B`.
#[test]
fn l_eq_large_elim_accepted() {
    let (c, i) = case(|u| {
        let eqt = |x: N| ap(N::I(EQ, vec![l2()]), vec![ty(), v("A"), x]);
        u.def(
            pi("A", ty(), pi("B", ty(), arr(eqt(v("B")), arr(v("A"), v("B"))))),
            lam(
                "A",
                ty(),
                lam(
                    "B",
                    ty(),
                    lam(
                        "h",
                        eqt(v("B")),
                        lam(
                            "a",
                            v("A"),
                            ap(
                                N::R(EQ, vec![Level::one(), l2()]),
                                vec![
                                    ty(),
                                    v("A"),
                                    lam("X", ty(), lam("_", eqt(v("X")), v("X"))),
                                    v("a"),
                                    v("B"),
                                    v("h"),
                                ],
                            ),
                        ),
                    ),
                ),
            ),
        )
    });
    both_accept(&c, i);
}

/// `Or (A B : Prop) : Prop` (two constructors) has no large eliminator: its
/// recursor takes no motive-universe parameter, so `Or.rec.{1}` is refused for its
/// level arity by both (wen-li `LevelArity { 0, 1 }`, kernel-v2
/// `LevelArityMismatch { 0, 1 }`), and `Or.rec` with a `Type`-valued motive is a
/// type mismatch in both. The same with `Prop` motive is accepted (control).
#[test]
fn l_or_large_elim_refused() {
    let or_ind = |u: &mut U| {
        u.ind(
            0,
            2,
            pi("A", prop(), pi("B", prop(), prop())),
            vec![
                pi("A", prop(), pi("B", prop(), arr(v("A"), ap(s(), vec![v("A"), v("B")])))),
                pi("A", prop(), pi("B", prop(), arr(v("B"), ap(s(), vec![v("A"), v("B")])))),
            ],
        )
    };
    // to_nat : (A B : Prop) → Or A B → Nat := fun A B h => Or.rec.{ls} A B (fun _ => Nat) (fun _ => zero) (fun _ => zero) h
    let to_nat = |u: &mut U, or: u16, ls: Vec<Level>, motive_ty: N, val: N| {
        let orab = ap(N::I(or, vec![]), vec![v("A"), v("B")]);
        u.def(
            pi("A", prop(), pi("B", prop(), arr(orab.clone(), motive_ty.clone()))),
            lam(
                "A",
                prop(),
                lam(
                    "B",
                    prop(),
                    lam(
                        "h",
                        orab.clone(),
                        ap(
                            N::R(or, ls),
                            vec![
                                v("A"),
                                v("B"),
                                lam("_", orab, motive_ty),
                                lam("_", v("A"), val.clone()),
                                lam("_", v("B"), val),
                                v("h"),
                            ],
                        ),
                    ),
                ),
            ),
        )
    };
    // Level arity.
    let (c, i) = case(|u| {
        let or = or_ind(u);
        to_nat(u, or, vec![Level::one()], nat(), zero())
    });
    assert_eq!(
        wen_li(&c),
        Err(Rejection { item: Some(ItemIdx(i)), error: LiError::LevelArity { expected: 0, found: 1 } })
    );
    let (k, _, _) = kernel(&c, i);
    assert_eq!(k, Err(RefereeError::Kernel(KernelErrorV2::LevelArityMismatch { expected: 0, got: 1 })));
    // Type-valued motive at the only level the recursor has.
    let (c, i) = case(|u| {
        let or = or_ind(u);
        to_nat(u, or, vec![], nat(), zero())
    });
    assert_eq!(wen_li(&c), Err(Rejection { item: Some(ItemIdx(i)), error: LiError::TypeMismatch }));
    let (k, _, _) = kernel(&c, i);
    assert!(matches!(&k, Err(RefereeError::Kernel(KernelErrorV2::TypeMismatch { .. }))), "kernel-v2: {k:?}");
    // Control: elimination into Prop (motive `fun _ => A → A`) is accepted by both.
    let (c, i) = case(|u| {
        let or = or_ind(u);
        to_nat(u, or, vec![], pi("y", v("A"), v("A")), lam("y", v("A"), v("y")))
    });
    both_accept(&c, i);
}

/// `Ex (A : Type) (P : A → Prop) : Prop` (one constructor with a non-`Prop` field)
/// has no large eliminator either: `Ex.rec.{1}` is refused for its level arity by
/// both.
#[test]
fn l_ex_large_elim_refused() {
    let (c, i) = case(|u| {
        let ex = u.ind(
            0,
            2,
            pi("A", ty(), pi("P", arr(v("A"), prop()), prop())),
            vec![pi(
                "A",
                ty(),
                pi(
                    "P",
                    arr(v("A"), prop()),
                    pi("w", v("A"), arr(ap(v("P"), vec![v("w")]), ap(s(), vec![v("A"), v("P")]))),
                ),
            )],
        );
        let exap = ap(N::I(ex, vec![]), vec![v("A"), v("P")]);
        // witness : (A : Type) → (P : A → Prop) → Ex A P → A
        u.def(
            pi("A", ty(), pi("P", arr(v("A"), prop()), arr(exap.clone(), v("A")))),
            lam(
                "A",
                ty(),
                lam(
                    "P",
                    arr(v("A"), prop()),
                    lam(
                        "h",
                        exap.clone(),
                        ap(
                            N::R(ex, vec![Level::one()]),
                            vec![
                                v("A"),
                                v("P"),
                                lam("_", exap, v("A")),
                                lam("w", v("A"), lam("_", ap(v("P"), vec![v("w")]), v("w"))),
                                v("h"),
                            ],
                        ),
                    ),
                ),
            ),
        )
    });
    assert_eq!(
        wen_li(&c),
        Err(Rejection { item: Some(ItemIdx(i)), error: LiError::LevelArity { expected: 0, found: 1 } })
    );
    let (k, _, _) = kernel(&c, i);
    assert_eq!(k, Err(RefereeError::Kernel(KernelErrorV2::LevelArityMismatch { expected: 0, got: 1 })));
}

#[test]
fn case_item_index_is_after_prefix() {
    let (_, i) = case(|u| u.def(nat(), zero()));
    assert_eq!(i, CASE);
}

// ---------------------------------------------------------------------------
// The literal reading of a constructor type
// ---------------------------------------------------------------------------
//
// The ruling: a constructor type is read as a literal Π-telescope, with no
// reduction while reading it, and positivity is decided on that syntax: the
// family may occur in a field's type only as the head of the final codomain of
// that field's own literal telescope (parameters uniform). The stricter reading
// wins; a checker that could read more must refuse the rest.
//
// daoli-wen-li reads this way (src/inductive.rs, `admit_ctor` / `positivity` /
// `self_app` / `mentions_self`). kernel-v2 does not yet: `split_all_pis` and
// `check_strict_positivity` (daoli-kernel-v2/src/env.rs) weak-head normalise the
// constructor type and each field type before looking, and the parameter
// binders are compared up to conversion. So every case below where reduction
// would erase, produce or hide the family is refused by wen-li and accepted by
// kernel-v2. Each is asserted as today's behaviour; under the ruling the
// kernel-v2 verdict is wrong (it should refuse) and the assertion on the kernel
// side is meant to flip when kernel-v2 is brought to the literal reading.
//
// The last two cases are of another kind: kernel-v2 does not compare the
// parameter arguments of a recursive occurrence with the constructor's
// parameters at all, and that admits a closed proof of an empty type (a
// soundness defect, not only a reading that differs).

/// `K : Type` with the single constructor type `ctor`.
fn kk_case(ctor: N) -> (CandidateZi<Xing>, u16) {
    case(|u| u.ind(0, 0, ty(), vec![ctor]))
}

/// Today's disagreement: wen-li refuses with `error` at the case item, kernel-v2
/// accepts. Under the ruling kernel-v2 should refuse too.
fn li_refuses_kernel_accepts(c: &CandidateZi<Xing>, item: u16, error: LiError) {
    assert_eq!(wen_li(c), Err(Rejection { item: Some(ItemIdx(item)), error }), "daoli-wen-li");
    let (k, _, _) = kernel(c, item);
    assert_eq!(k, Ok(()), "kernel-v2 (today; the ruling says it should refuse)");
}

/// A β-redex that erases the family: `mk : ((fun T : Type => Nat) K) → K`.
#[test]
fn lit_field_redex_erasing_family() {
    let (c, i) = kk_case(arr(ap(lam("T", ty(), nat()), vec![s()]), s()));
    li_refuses_kernel_accepts(&c, i, LiError::NonPositive { ctor: 0, field: 0 });
}

/// A `let` that erases the family: `mk : (let X : Type := K in Nat) → K`.
#[test]
fn lit_field_let_erasing_family() {
    let (c, i) = kk_case(arr(let_("X", ty(), s(), nat()), s()));
    li_refuses_kernel_accepts(&c, i, LiError::NonPositive { ctor: 0, field: 0 });
}

/// A β-redex that reduces *to* the family: `mk : ((fun T : Type => T) K) → K`
/// (kernel-v2 reads the field as recursive).
#[test]
fn lit_field_redex_reducing_to_family() {
    let (c, i) = kk_case(arr(ap(lam("T", ty(), v("T")), vec![s()]), s()));
    li_refuses_kernel_accepts(&c, i, LiError::NonPositive { ctor: 0, field: 0 });
}

/// A parameter binder whose domain names the family inside a redex:
/// `P (A : Type) : Type`, `mk : (A : (fun T : Type → Type => Type) P) → P A`.
#[test]
fn lit_param_domain_redex() {
    let (c, i) = case(|u| {
        let dom = ap(lam("T", arr(ty(), ty()), ty()), vec![s()]);
        u.ind(0, 1, arr(ty(), ty()), vec![pi("A", dom, ap(s(), vec![v("A")]))])
    });
    li_refuses_kernel_accepts(&c, i, LiError::CtorParamMismatch { ctor: 0, param: 0 });
}

/// The constructor type is not a literal telescope:
/// `mk : let A : Type := Nat in (A → K)`. wen-li walks the literal Π-telescope,
/// finds none and refuses the return (`BadCtorReturn`; it did so before this
/// change as well); kernel-v2 ζ-reduces and accepts a one-field constructor.
#[test]
fn lit_ctor_type_under_let() {
    let (c, i) = kk_case(let_("A", ty(), nat(), arr(v("A"), s())));
    li_refuses_kernel_accepts(&c, i, LiError::BadCtorReturn);
}

/// The final codomain is a redex that reduces to the family:
/// `mk : Nat → (fun T : Type => T) K`.
#[test]
fn lit_return_redex() {
    let (c, i) = kk_case(arr(nat(), ap(lam("T", ty(), v("T")), vec![s()])));
    li_refuses_kernel_accepts(&c, i, LiError::BadCtorReturn);
}

/// `P (A : Type) : Type` with `mk : (A : Type) → A → P A` and the non-uniform
/// `nest : (A : Type) → P Nat → P A`: a recursive occurrence whose parameter
/// argument is not the constructor's parameter.
fn nonuniform_p(u: &mut U) -> u16 {
    u.ind(
        0,
        1,
        arr(ty(), ty()),
        vec![
            pi("A", ty(), arr(v("A"), ap(s(), vec![v("A")]))),
            pi("A", ty(), arr(ap(s(), vec![nat()]), ap(s(), vec![v("A")]))),
        ],
    )
}

/// The non-uniform family alone. wen-li refuses `nest`'s field (parameters are
/// compared at every recursive occurrence). kernel-v2 accepts it today:
/// `check_strict_positivity` (daoli-kernel-v2/src/env.rs) checks the argument
/// count and that no argument names the family, keeps `args[num_params..]` as
/// the indices, and never compares `args[..num_params]` with the constructor's
/// parameters. Under the law kernel-v2 must refuse (see the next case for why
/// this is a soundness defect, not only a disagreement).
#[test]
fn lit_nonuniform_param_at_recursive_occurrence() {
    let (c, i) = case(nonuniform_p);
    li_refuses_kernel_accepts(&c, i, LiError::NonPositive { ctor: 1, field: 0 });
}

/// The soundness consequence of the previous case. With `E : Type` empty,
/// `e : E := P.rec.{1} E (fun _ => E) (fun a => a) (fun x ih => ih) (nest E (mk Nat zero))`.
/// Every expected minor type β-reduces to `E` (the IH for `x : P Nat` gets the
/// motive of `P E`, because the recursor was synthesised from the uniform
/// telescope), so kernel-v2 accepts a closed inhabitant of an empty type.
/// wen-li refuses the unit at `P`.
///
/// SOUNDNESS DEFECT in kernel-v2 (asserted as today's behaviour; it must flip):
/// a kernel-v2-only path proves `E`. The two-key path is protected only because
/// wen-li refuses `P`. The fix belongs to kernel-v2: compare the parameter
/// arguments of a recursive occurrence with the constructor's parameter
/// variables (and require the family's own level parameters there).
#[test]
fn lit_nonuniform_param_kernel_proves_empty_today() {
    let (c, p, d) = nonuniform_empty_case(false);
    assert_eq!(
        wen_li(&c),
        Err(Rejection { item: Some(ItemIdx(p)), error: LiError::NonPositive { ctor: 1, field: 0 } }),
        "daoli-wen-li"
    );
    let (k, _, _) = kernel(&c, d);
    assert_eq!(k, Ok(()), "kernel-v2 (today: a closed proof of an empty type; a soundness defect)");
    // Control: the same term at the signature `Nat` is refused by kernel-v2, so
    // the acceptance above is a real type check of `: E`, not a skipped item.
    let (c, _, d) = nonuniform_empty_case(true);
    let (k, _, _) = kernel(&c, d);
    assert!(
        matches!(&k, Err(RefereeError::Kernel(KernelErrorV2::TypeMismatch { .. }))),
        "kernel-v2 control: {k:?}"
    );
}

/// The unit of the case above: `E`, `P`, then the definition (at signature `E`,
/// or at `Nat` for the control). Returns the unit, `P`'s item and the definition's.
fn nonuniform_empty_case(sig_nat: bool) -> (CandidateZi<Xing>, u16, u16) {
    let mut u = prefix();
    let e = u.ind(0, 0, ty(), vec![]);
    let p = nonuniform_p(&mut u);
    let ee = || N::I(e, vec![]);
    let pp = |a: N| ap(N::I(p, vec![]), vec![a]);
    let major = ap(N::C(p, 1, vec![]), vec![ee(), ap(N::C(p, 0, vec![]), vec![nat(), zero()])]);
    let val = ap(
        N::R(p, vec![Level::one()]),
        vec![
            ee(),
            lam("t", pp(ee()), ee()),
            lam("a", ee(), v("a")),
            lam("x", pp(nat()), lam("ih", ee(), v("ih"))),
            major,
        ],
    );
    let d = u.def(if sig_nat { nat() } else { ee() }, val);
    (u.close(), p, d)
}

// ---------------------------------------------------------------------------
// ι at a concrete universe: kernel-v2 leaves the family's level parameters in
// ---------------------------------------------------------------------------

/// The universe-polymorphic family of the iota-levels cases. With `dom` the
/// recursive field's inner binder domain is `Sort u` (else `Nat`); with `idx` the
/// family is indexed by `Sort (u+1)` and the field's target index is `Sort u`:
///
/// `H.{u} : [Sort (u+1) →] Type (u+1)`, `mk : (f : D → H [Sort u]) → H [Sort u]`.
#[derive(Clone, Copy)]
struct Hu {
    dom: bool,
    idx: bool,
}

impl Hu {
    fn d(self, l: &Level) -> N {
        if self.dom {
            N::S(l.clone())
        } else {
            nat()
        }
    }
    /// `H [x]` with `h` the head (`SelfInd` or `H.{l}`).
    fn app(self, h: N, x: N) -> N {
        if self.idx {
            ap(h, vec![x])
        } else {
            h
        }
    }
    fn ind(self, u: &mut U) -> u16 {
        let p0 = Level::Param(0);
        let top = N::S(Level::succ(Level::succ(p0.clone())));
        let arity = if self.idx { arr(N::S(Level::succ(p0.clone())), top) } else { top };
        let ret = || self.app(s(), N::S(p0.clone()));
        u.ind(1, 0, arity, vec![arr(arr(self.d(&p0), ret()), ret())])
    }
}

/// `sz G [x] (mk f) = G (fun b => sz G [Sort w] (f b))` at `H.{w}`, with `w = 0` in a
/// monomorphic theorem (`poly = false`) or `w` the theorem's own level parameter
/// (`poly = true`, which is the level the kernel's stored terms happen to name).
/// `false_rhs` puts `G (fun b => zero)` on the right instead.
fn u_case(hu: Hu, poly: bool, false_rhs: bool) -> (CandidateZi<Xing>, u16) {
    case(|u| {
        let h = hu.ind(u);
        let w = if poly { Level::Param(0) } else { Level::Zero };
        let lv = || if poly { vec![Level::Param(0)] } else { vec![] };
        let sw = || N::S(w.clone());
        let sw1 = || N::S(Level::succ(w.clone()));
        let hw = |x: N| hu.app(N::I(h, vec![w.clone()]), x);
        let g_ty = || arr(arr(hu.d(&w), nat()), nat());
        // sz : (G : (D → Nat) → Nat) → [(x : Sort (w+1)) →] H.{w} [x] → Nat
        let (sig_t, motive, val_t) = if hu.idx {
            (
                pi("x", sw1(), arr(hw(v("x")), nat())),
                lam("x", sw1(), lam("t", hw(v("x")), nat())),
                ("x", sw1()),
            )
        } else {
            (arr(hw(sw()), nat()), lam("t", hw(sw()), nat()), ("x", nat()))
        };
        let minor = lam("f", arr(hu.d(&w), hw(sw())), lam("ih", arr(hu.d(&w), nat()), ap(v("G"), vec![v("ih")])));
        let mut rec_args = vec![motive, minor];
        if hu.idx {
            rec_args.push(v("x"));
        }
        rec_args.push(v("t"));
        let rec = ap(N::R(h, vec![Level::one(), w.clone()]), rec_args);
        let body = if hu.idx {
            lam(val_t.0, val_t.1, lam("t", hw(v("x")), rec))
        } else {
            lam("t", hw(sw()), rec)
        };
        let sz = u.def_u(poly as u8, pi("G", g_ty(), sig_t), lam("G", g_ty(), body));
        let szr = |t: N| {
            let mut a = vec![v("G")];
            if hu.idx {
                a.push(sw());
            }
            a.push(t);
            ap(N::I(sz, lv()), a)
        };
        let lhs = szr(ap(N::C(h, 0, vec![w.clone()]), vec![v("f")]));
        let rhs = if false_rhs {
            ap(v("G"), vec![lam("b", hu.d(&w), zero())])
        } else {
            ap(v("G"), vec![lam("b", hu.d(&w), szr(ap(v("f"), vec![v("b")])))])
        };
        let doms = || [("G", g_ty()), ("f", arr(hu.d(&w), hw(sw())))];
        let stmt = doms().into_iter().rev().fold(eq1(nat(), lhs.clone(), rhs), |b, (x, d)| pi(x, d, b));
        let proof = doms().into_iter().rev().fold(refl1(nat(), lhs), |b, (x, d)| lam(x, d, b));
        u.thm_u(poly as u8, stmt, proof)
    })
}

/// `T2 : Nat → Type`, `leaf : T2 zero`,
/// `two : (n : Nat) → T2 (succ n) → (m : Nat) → (v : Vec Nat m) → T2 (len Nat m v) → T2 n`.
fn t2_case(which: u8) -> (CandidateZi<Xing>, u16) {
    case(|u| {
        let t2 = u.ind(
            0,
            0,
            arr(nat(), ty()),
            vec![
                ap(s(), vec![zero()]),
                pi(
                    "n",
                    nat(),
                    arr(
                        ap(s(), vec![succ(v("n"))]),
                        pi(
                            "m",
                            nat(),
                            pi(
                                "v",
                                vec_(nat(), v("m")),
                                arr(
                                    ap(s(), vec![ap(N::I(LEN, vec![]), vec![nat(), v("m"), v("v")])]),
                                    ap(s(), vec![v("n")]),
                                ),
                            ),
                        ),
                    ),
                ),
            ],
        );
        let t2_ = |x: N| ap(N::I(t2, vec![]), vec![x]);
        let lenv = || ap(N::I(LEN, vec![]), vec![nat(), v("m"), v("v")]);
        let g_ty = || arr(nat(), arr(nat(), nat()));
        let tw = u.def(
            pi("G", g_ty(), pi("x", nat(), arr(t2_(v("x")), nat()))),
            lam(
                "G",
                g_ty(),
                lam(
                    "x",
                    nat(),
                    lam(
                        "t",
                        t2_(v("x")),
                        rec1(
                            t2,
                            vec![
                                lam("x", nat(), lam("t", t2_(v("x")), nat())),
                                zero(),
                                lam(
                                    "n",
                                    nat(),
                                    lam(
                                        "x",
                                        t2_(succ(v("n"))),
                                        lam(
                                            "m",
                                            nat(),
                                            lam(
                                                "v",
                                                vec_(nat(), v("m")),
                                                lam(
                                                    "y",
                                                    t2_(lenv()),
                                                    lam(
                                                        "ihx",
                                                        nat(),
                                                        lam("ihy", nat(), ap(v("G"), vec![v("ihx"), v("ihy")])),
                                                    ),
                                                ),
                                            ),
                                        ),
                                    ),
                                ),
                                v("x"),
                                v("t"),
                            ],
                        ),
                    ),
                ),
            ),
        );
        let twr = |x: N, t: N| ap(N::I(tw, vec![]), vec![v("G"), x, t]);
        let doms = || {
            [
                ("G", g_ty()),
                ("n", nat()),
                ("x", t2_(succ(v("n")))),
                ("m", nat()),
                ("v", vec_(nat(), v("m"))),
                ("y", t2_(lenv())),
            ]
        };
        let lhs = twr(v("n"), ap(N::C(t2, 1, vec![]), vec![v("n"), v("x"), v("m"), v("v"), v("y")]));
        let ihx = twr(succ(v("n")), v("x"));
        let ihy = twr(lenv(), v("y"));
        let rhs = match which {
            0 => ap(v("G"), vec![ihx, ihy]),
            1 => ap(v("G"), vec![ihy, ihx]),
            2 => ap(v("G"), vec![ihx, zero()]),
            _ => ap(v("G"), vec![twr(v("n"), v("x")), ihy]),
        };
        let stmt = doms().into_iter().rev().fold(eq1(nat(), lhs.clone(), rhs), |b, (x, d)| pi(x, d, b));
        let proof = doms().into_iter().rev().fold(refl1(nat(), lhs), |b, (x, d)| lam(x, d, b));
        u.thm(stmt, proof)
    })
}

/// Same-typed capture: `plen a b (step a b b zero q) = succ (plen b b q)` with an extra
/// `z : Nat` innermost (0), the IH index written as `z` (1, ill-typed), and `z := b`
/// let-bound with the IH index written as `z` (2).
fn cap_case(which: u8) -> (CandidateZi<Xing>, u16) {
    case(|u| {
        let lhs = ap(N::I(PLEN, vec![]), vec![v("a"), v("b"), pstep(v("a"), v("b"), v("b"), zero(), v("q"))]);
        let ih = |j: N| succ(ap(N::I(PLEN, vec![]), vec![v("b"), j, v("q")]));
        let outer = || [("a", nat()), ("b", nat()), ("q", path(v("b"), v("b")))];
        let (body_t, body_p) = match which {
            0 => (pi("z", nat(), eq1(nat(), lhs.clone(), ih(v("b")))), lam("z", nat(), refl1(nat(), lhs.clone()))),
            1 => (pi("z", nat(), eq1(nat(), lhs.clone(), ih(v("z")))), lam("z", nat(), refl1(nat(), lhs.clone()))),
            _ => (
                let_("z", nat(), v("b"), eq1(nat(), lhs.clone(), ih(v("z")))),
                let_("z", nat(), v("b"), refl1(nat(), lhs.clone())),
            ),
        };
        let stmt = outer().into_iter().rev().fold(body_t, |b, (x, d)| pi(x, d, b));
        let proof = outer().into_iter().rev().fold(body_p, |b, (x, d)| lam(x, d, b));
        u.thm(stmt, proof)
    })
}

/// `tsz G (node m n f) = G m (fun b => tsz G zero (f b))`: the wrong IH index makes the
/// statement itself ill-typed.
fn tsz_wrong_ih_case() -> (CandidateZi<Xing>, u16) {
    case(|u| {
        let rhs = ap(
            v("G"),
            vec![
                v("m"),
                lam("b", vec_(nat(), v("m")), ap(N::I(TSZ, vec![]), vec![v("G"), zero(), ap(v("f"), vec![v("b")])])),
            ],
        );
        u.thm(tsz_node_stmt(rhs), tsz_node_proof())
    })
}

const HU_BOTH: Hu = Hu { dom: true, idx: true };
const HU_DOM: Hu = Hu { dom: true, idx: false };
const HU_IDX: Hu = Hu { dom: false, idx: true };
const HU_NONE: Hu = Hu { dom: false, idx: false };

/// The valid reflexivity proof at `H.{0}` in a monomorphic theorem. This is what
/// both checkers should do; kernel-v2 does not (see the next test).
#[test]
#[ignore = "known defect: kernel-v2 ι (daoli-kernel-v2/src/check.rs:330 and :342) instantiates the stored \
            target indices and inner binder domains of a recursive field with `instantiate_prefix`, \
            which substitutes term variables only; the family's universe parameters are never \
            replaced by the recursor's levels, so the reduct of `H.rec.{1,0}` still says `Sort u`"]
fn u_iota_at_concrete_universe_both_accept() {
    for hu in [HU_BOTH, HU_DOM, HU_IDX] {
        let (c, i) = u_case(hu, false, false);
        both_accept(&c, i);
    }
}

/// Today's verdicts on the same valid proofs: wen-li accepts; kernel-v2 refuses it
/// as a type mismatch, whether `Sort u` sits only in the inner binder domain
/// (`HU_DOM`), only in the target index (`HU_IDX`) or in both. The kernel's
/// reduct carries `Sort (Param 0)`, a level parameter of `H`, into a context
/// where it means nothing (or something else), and `Sort (Param 0)` is not
/// `Sort 0`. This is a completeness defect (a valid proof without a second
/// receipt); no false statement was found that it makes kernel-v2 accept: every
/// false variant below is refused by both, and a user term that names the
/// wrong level does not type-check.
#[test]
fn u_iota_at_concrete_universe_kernel_defect_today() {
    for hu in [HU_BOTH, HU_DOM, HU_IDX] {
        let (c, i) = u_case(hu, false, false);
        assert_eq!(wen_li(&c), Ok(()), "daoli-wen-li");
        let (k, _, _) = kernel(&c, i);
        assert!(
            matches!(&k, Err(RefereeError::Kernel(KernelErrorV2::TypeMismatch { detail }))
                if detail == "closed term type mismatch"),
            "kernel-v2 (known defect): {k:?}"
        );
    }
}

/// Controls for the defect: with no `Sort u` in the stored terms (`HU_NONE`) both
/// accept at the concrete universe; and at `H.{u}` inside a theorem whose own level
/// parameter 0 is that `u`, the leftover `Param 0` happens to name the right level,
/// so both accept every variant (this is why a polymorphic test does not see it).
#[test]
fn u_iota_controls_accepted_by_both() {
    let (c, i) = u_case(HU_NONE, false, false);
    both_accept(&c, i);
    for hu in [HU_BOTH, HU_DOM, HU_IDX, HU_NONE] {
        let (c, i) = u_case(hu, true, false);
        both_accept(&c, i);
    }
}

/// False: `sz G (mk f) = G (fun b => zero)`, refused by both at either level.
#[test]
fn u_iota_false_refused_by_both() {
    for hu in [HU_BOTH, HU_DOM, HU_IDX, HU_NONE] {
        for poly in [false, true] {
            let (c, i) = u_case(hu, poly, true);
            both_mismatch(&c, i);
        }
    }
}

// ---------------------------------------------------------------------------
// More recursive-field shapes (cases the first review named as uncovered)
// ---------------------------------------------------------------------------

/// Both refuse a statement that is itself ill-typed (wen-li `TypeMismatch` at the
/// item; kernel-v2 `TypeMismatch { "argument type mismatch in App" }`).
fn both_ill_typed(c: &CandidateZi<Xing>, item: u16) {
    assert_eq!(wen_li(c), Err(Rejection { item: Some(ItemIdx(item)), error: LiError::TypeMismatch }), "daoli-wen-li");
    let (k, _, _) = kernel(c, item);
    assert!(
        matches!(&k, Err(RefereeError::Kernel(KernelErrorV2::TypeMismatch { detail }))
            if detail == "argument type mismatch in App"),
        "kernel-v2: {k:?}"
    );
}

/// Two recursive fields; the second one's index `len Nat m v` is a function
/// application over fields `m`, `v` bound between the two; the first one's index
/// is `succ n`, not a bare variable:
/// `tw G n (two n x m v y) = G (tw G (succ n) x) (tw G (len Nat m v) y)` by reflexivity.
#[test]
fn c3_two_recursive_fields_nonvariable_indices_by_refl() {
    let (c, i) = t2_case(0);
    both_accept(&c, i);
}

/// False (and well-typed): the two IHs swapped, and the second replaced by `zero`.
#[test]
fn c3_false_two_recursive_fields_refused() {
    for which in [1, 2] {
        let (c, i) = t2_case(which);
        both_mismatch(&c, i);
    }
}

/// A wrong IH index (`tw G n x` with `x : T2 (succ n)`) makes the statement
/// ill-typed; both refuse it.
#[test]
fn c3_wrong_ih_index_ill_typed() {
    let (c, i) = t2_case(3);
    both_ill_typed(&c, i);
}

/// `iota_indexed_ih.rs::x_same_type_capture` as theorems: with `q : Path b b` and an
/// innermost `z : Nat` of the same type as the index, the true reduct is accepted
/// by both; naming `z` as the IH index is ill-typed and refused by both; with
/// `z := b` let-bound, naming `z` is the right index and accepted by both.
#[test]
fn x_same_type_capture_as_theorems() {
    let (c, i) = cap_case(0);
    both_accept(&c, i);
    let (c, i) = cap_case(1);
    both_ill_typed(&c, i);
    let (c, i) = cap_case(2);
    both_accept(&c, i);
}

/// The last assertion of `iota_indexed_ih.rs::x_false_equations_rejected`:
/// `tsz G (node m n f) = G m (fun b => tsz G zero (f b))` is ill-typed; both refuse.
#[test]
fn x_wrong_ih_index_statement_ill_typed() {
    let (c, i) = tsz_wrong_ih_case();
    both_ill_typed(&c, i);
}
