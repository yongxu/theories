//! Parser-free gates of `daoli-wen-li`: every unit is built node by node with
//! `Yun::<Xing>` and admitted through `Store::new(WenLiLaw)`.

use daoli_wen_li::{Level, LiError, Rejection, WenLiLaw, Xing, LAW_TAG};
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::*;

const FUEL: u64 = 500_000_000;

type St = Store<Xing, WenLiLaw>;
type Res = Result<FaceId, CommitError<Rejection>>;

fn u() -> Level {
    Level::Param(0)
}
fn l0() -> Level {
    Level::Zero
}
fn l1() -> Level {
    Level::one()
}

// ---------------------------------------------------------------- builder

struct B {
    y: Yun<Xing>,
    vars: Vec<Local>,
}

impl B {
    fn new() -> Self {
        let mut y = Yun::new();
        let vars = (0..16).map(|i| y.push_node(Xing::Var(i))).collect();
        B { y, vars }
    }
    fn v(&self, i: usize) -> Local {
        self.vars[i]
    }
    fn n(&mut self, x: Xing) -> Local {
        self.y.push_node(x)
    }
    fn sort(&mut self, l: Level) -> Local {
        self.n(Xing::Sort(l))
    }
    fn prop(&mut self) -> Local {
        self.sort(Level::Zero)
    }
    fn ty(&mut self) -> Local {
        self.sort(Level::one())
    }
    fn pi(&mut self, dom: Local, cod: Local) -> Local {
        self.n(Xing::Pi { dom, cod })
    }
    /// `Π d₀, Π d₁, …, cod`; each domain is written at its own depth.
    fn pis(&mut self, doms: &[Local], cod: Local) -> Local {
        let mut t = cod;
        for &d in doms.iter().rev() {
            t = self.pi(d, t);
        }
        t
    }
    fn lam(&mut self, dom: Local, body: Local) -> Local {
        self.n(Xing::Lam { dom, body })
    }
    fn lams(&mut self, doms: &[Local], body: Local) -> Local {
        let mut t = body;
        for &d in doms.iter().rev() {
            t = self.lam(d, t);
        }
        t
    }
    fn app(&mut self, fun: Local, arg: Local) -> Local {
        self.n(Xing::App { fun, arg })
    }
    fn apps(&mut self, f: Local, args: &[Local]) -> Local {
        let mut t = f;
        for &a in args {
            t = self.app(t, a);
        }
        t
    }
    fn let_(&mut self, ty: Local, val: Local, body: Local) -> Local {
        self.n(Xing::Let { ty, val, body })
    }
    fn iref(&mut self, item: u16, ls: &[Level]) -> Local {
        self.n(Xing::ItemRef { item: ItemIdx(item), levels: ls.into() })
    }
    fn ext(&mut self, import: ImportIdx, ls: &[Level]) -> Local {
        self.n(Xing::Ext { import, levels: ls.into() })
    }
    fn ictor(&mut self, item: u16, c: u16, ls: &[Level]) -> Local {
        self.n(Xing::ItemCtor { item: ItemIdx(item), ctor_idx: c, levels: ls.into() })
    }
    fn ector(&mut self, import: ImportIdx, c: u16, ls: &[Level]) -> Local {
        self.n(Xing::ExtCtor { import, ctor_idx: c, levels: ls.into() })
    }
    fn irec(&mut self, item: u16, ls: &[Level]) -> Local {
        self.n(Xing::ItemRec { item: ItemIdx(item), levels: ls.into() })
    }
    fn ind(&mut self, tag: u64, num_params: u16, arity: Local, ctors: &[Local]) -> Local {
        self.n(Xing::Ind { tag, num_params, arity, ctor_tys: ctors.into() })
    }
    fn selfi(&mut self) -> Local {
        self.n(Xing::SelfInd)
    }
    fn import(&mut self, face: FaceId, item: u16) -> ImportIdx {
        self.y.add_import(face, ItemIdx(item))
    }
    #[allow(clippy::too_many_arguments)]
    fn item(&mut self, role: Role, reach: Reach, wall: Wall, univ: u8, sig: Local, body: Body) -> ItemIdx {
        self.y.add_item(ItemMeta { sig, body, role, reach, wall, stratum: 0, univ_params: univ })
    }
    fn out(&mut self, role: Role, univ: u8, sig: Local, body: Body) -> ItemIdx {
        self.item(role, Reach::Out, Wall::LI, univ, sig, body)
    }
    fn inner(&mut self, role: Role, univ: u8, sig: Local, body: Body) -> ItemIdx {
        self.item(role, Reach::In, Wall::LI, univ, sig, body)
    }
    fn close(self) -> CandidateZi<Xing> {
        self.y.close(1, WenLiLaw::LAW_ID).expect("close")
    }
}

fn commit(st: &mut St, c: CandidateZi<Xing>) -> Res {
    st.commit(Delta::Ning(c), &mut Fuel::new(FUEL)).map(|r| r.face)
}

fn law_err(r: Res) -> LiError {
    match r {
        Err(CommitError::Law(Rejection { error, .. })) => error,
        other => panic!("expected a law rejection, got {other:?}"),
    }
}

// ---------------------------------------------------------------- 逻辑 (Logic)

const FALSE: u16 = 0;
const TRUE: u16 = 1;
const EQ: u16 = 2;
const EQ_SYMM: u16 = 3;
const AND: u16 = 4;
const SIGMA: u16 = 5;
const FST: u16 = 6;
const FST_MK: u16 = 7;

fn logic() -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1, v2, v3, v4, v5] = [0, 1, 2, 3, 4, 5].map(|i| b.v(i));
    let prop = b.prop();
    let s = b.selfi();

    // 0 False : Prop (no constructors).
    let f = b.ind(0, 0, prop, &[]);
    b.out(Role::Ti, 0, prop, Body::Shown(f));
    // 1 True : Prop, intro : True.
    let t = b.ind(1, 0, prop, &[s]);
    b.out(Role::Ti, 0, prop, Body::Shown(t));
    // 2 Eq.{u} (A : Sort u) (a : A) : A → Prop, refl : Π A a, Eq A a a.
    let su = b.sort(u());
    let eq_ar = b.pis(&[su, v0, v1], prop);
    let rr = b.apps(s, &[v1, v0, v0]);
    let refl = b.pis(&[su, v0], rr);
    let eq = b.ind(2, 2, eq_ar, &[refl]);
    b.out(Role::Ti, 1, eq_ar, Body::Shown(eq));
    // 3 eq_symm.{u} : Π A (a b : A), Eq A a b → Eq A b a.
    let eqr = b.iref(EQ, &[u()]);
    let eq_ab = b.apps(eqr, &[v2, v1, v0]);
    let eq_ba = b.apps(eqr, &[v3, v1, v2]);
    let sig = b.pis(&[su, v0, v1, eq_ab], eq_ba);
    let md = b.apps(eqr, &[v4, v3, v0]);
    let mb = b.apps(eqr, &[v5, v1, v4]);
    let motive = b.lams(&[v3, md], mb);
    let reflc = b.ictor(EQ, 0, &[u()]);
    let minor = b.apps(reflc, &[v3, v2]);
    let rec = b.irec(EQ, &[l0(), u()]);
    let body = b.apps(rec, &[v3, v2, motive, minor, v1, v0]);
    let pf = b.lams(&[su, v0, v1, eq_ab], body);
    b.out(Role::Lv, 1, sig, Body::Hidden(pf));
    // 4 And (a b : Prop) : Prop, intro : Π a b, a → b → And a b.
    let and_ar = b.pis(&[prop, prop], prop);
    let ar = b.apps(s, &[v3, v2]);
    let intro = b.pis(&[prop, prop, v1, v1], ar);
    let and = b.ind(3, 2, and_ar, &[intro]);
    b.out(Role::Ti, 0, and_ar, Body::Shown(and));
    // 5 Sigma.{u} (A : Type u) (B : A → Type u) : Type u, mk : Π A B (a : A), B a → Sigma A B.
    let tu = b.sort(Level::succ(u()));
    let fam = b.pi(v0, tu);
    let sg_ar = b.pis(&[tu, fam], tu);
    let ba = b.app(v1, v0);
    let sr = b.apps(s, &[v3, v2]);
    let mk = b.pis(&[tu, fam, v1, ba], sr);
    let sg = b.ind(4, 2, sg_ar, &[mk]);
    b.out(Role::Ti, 1, sg_ar, Body::Shown(sg));
    // 6 fst.{u} : Π A B, Sigma A B → A := λ A B p. Sigma.rec.{u+1,u} A B (λ _. A) (λ a b. a) p.
    let sgr = b.iref(SIGMA, &[u()]);
    let sab = b.apps(sgr, &[v1, v0]);
    let sig = b.pis(&[tu, fam, sab], v2);
    let sab3 = b.apps(sgr, &[v2, v1]);
    let motive = b.lam(sab3, v3);
    let bav = b.app(v2, v0);
    let minor = b.lams(&[v2, bav], v1);
    let rec = b.irec(SIGMA, &[Level::succ(u()), u()]);
    let body = b.apps(rec, &[v2, v1, motive, minor, v0]);
    let fst = b.lams(&[tu, fam, sab], body);
    b.out(Role::Yong, 1, sig, Body::Shown(fst));
    // 7 fst_mk : Π (A : Type) (B : A → Type) a (b : B a), Eq.{1} A (fst A B (mk A B a b)) a.
    let ty = b.ty();
    let fam0 = b.pi(v0, ty);
    let eq1 = b.iref(EQ, &[l1()]);
    let fst0 = b.iref(FST, &[l0()]);
    let mk0 = b.ictor(SIGMA, 0, &[l0()]);
    let pair = b.apps(mk0, &[v3, v2, v1, v0]);
    let proj = b.apps(fst0, &[v3, v2, pair]);
    let st = b.apps(eq1, &[v3, proj, v1]);
    let doms = [ty, fam0, v1, ba];
    let sig = b.pis(&doms, st);
    let refl1 = b.ictor(EQ, 0, &[l1()]);
    let r = b.apps(refl1, &[v3, v1]);
    let pf = b.lams(&doms, r);
    b.out(Role::Lv, 0, sig, Body::Hidden(pf));
    b.close()
}

// ---------------------------------------------------------------- 数 (Nat)

const NAT: u16 = 0;
const ADD: u16 = 1;
const DLE: u16 = 2;
const LE_REFL: u16 = 4;
const LE_TRANS: u16 = 5;
const ADD_LE_ADD: u16 = 9;

fn nat(logic: FaceId) -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1, v2, v3, v4, v5, v6, v7] = [0, 1, 2, 3, 4, 5, 6, 7].map(|i| b.v(i));
    let (ty, prop, s) = (b.ty(), b.prop(), b.selfi());
    let eqi = b.import(logic, EQ);

    // 0 Nat : Type, zero : Nat, succ : Nat → Nat.
    let succ_t = b.pi(s, s);
    let natn = b.ind(0, 0, ty, &[s, succ_t]);
    b.out(Role::Ti, 0, ty, Body::Shown(natn));
    let n = b.iref(NAT, &[]);
    let zero = b.ictor(NAT, 0, &[]);
    let succ = b.ictor(NAT, 1, &[]);
    let sc = |b: &mut B, x| b.app(succ, x);

    // 1 add n m := Nat.rec.{1} (λ _. Nat) n (λ k ih. succ ih) m   (recursion on m).
    let nnn = b.pis(&[n, n], n);
    let motive = b.lam(n, n);
    let sv0 = sc(&mut b, v0);
    let ms = b.lams(&[n, n], sv0);
    let rec1 = b.irec(NAT, &[l1()]);
    let ab = b.apps(rec1, &[motive, v1, ms, v0]);
    let add_b = b.lams(&[n, n], ab);
    b.out(Role::Yong, 0, nnn, Body::Shown(add_b));
    let add = b.iref(ADD, &[]);
    let ad = |b: &mut B, x, y| b.apps(add, &[x, y]);

    // 2 DLe (n : Nat) : Nat → Prop, refl : Π n, DLe n n, step : Π n m, DLe n m → DLe n (succ m).
    let dle_ar = b.pis(&[n, n], prop);
    let rr = b.apps(s, &[v0, v0]);
    let refl_t = b.pi(n, rr);
    let h = b.apps(s, &[v1, v0]);
    let sm = sc(&mut b, v1);
    let st = b.apps(s, &[v2, sm]);
    let step_t = b.pis(&[n, n, h], st);
    let dle = b.ind(1, 1, dle_ar, &[refl_t, step_t]);
    b.out(Role::Ti, 0, dle_ar, Body::Shown(dle));
    let le = b.iref(DLE, &[]);
    let lt = |b: &mut B, x, y| b.apps(le, &[x, y]);
    let le_refl_c = b.ictor(DLE, 0, &[]);
    let le_step = b.ictor(DLE, 1, &[]);
    let le_rec = b.irec(DLE, &[]);

    // 3 add_zero_right : Π n, Eq.{1} Nat (add n zero) n := λ n. Eq.refl Nat n   (ι).
    let eq1 = b.ext(eqi, &[l1()]);
    let refl1 = b.ector(eqi, 0, &[l1()]);
    let an0 = ad(&mut b, v0, zero);
    let st = b.apps(eq1, &[n, an0, v0]);
    let sig = b.pi(n, st);
    let r = b.apps(refl1, &[n, v0]);
    let pf = b.lam(n, r);
    b.out(Role::Lv, 0, sig, Body::Hidden(pf));

    // 4 le_refl : Π n, DLe n n.
    let d00 = lt(&mut b, v0, v0);
    let sig = b.pi(n, d00);
    let r = b.app(le_refl_c, v0);
    let pf = b.lam(n, r);
    b.out(Role::Lv, 0, sig, Body::Hidden(pf));

    // 5 le_trans : Π a b c, DLe a b → DLe b c → DLe a c   (DLe.rec on the second).
    let d21 = lt(&mut b, v2, v1);
    let d42 = lt(&mut b, v4, v2);
    let sig = b.pis(&[n, n, n, d21, d21], d42);
    let d40 = lt(&mut b, v4, v0);
    let d61 = lt(&mut b, v6, v1);
    let motive = b.lams(&[n, d40], d61);
    let stp = b.apps(le_step, &[v7, v2, v0]);
    let m_step = b.lams(&[n, d40, d61], stp);
    let body = b.apps(le_rec, &[v3, motive, v1, m_step, v2, v0]);
    let pf = b.lams(&[n, n, n, d21, d21], body);
    b.out(Role::Lv, 0, sig, Body::Hidden(pf));

    // 6 (In) le_succ_succ : Π a b, DLe a b → DLe (succ a) (succ b).
    let d10 = lt(&mut b, v1, v0);
    let (s2, s1) = (sc(&mut b, v2), sc(&mut b, v1));
    let dss = lt(&mut b, s2, s1);
    let sig = b.pis(&[n, n, d10], dss);
    let d30 = lt(&mut b, v3, v0);
    let s4 = sc(&mut b, v4);
    let ds41 = lt(&mut b, s4, s1);
    let motive = b.lams(&[n, d30], ds41);
    let m_refl = b.app(le_refl_c, s2);
    let s5 = sc(&mut b, v5);
    let stp = b.apps(le_step, &[s5, s2, v0]);
    let m_step = b.lams(&[n, d30, ds41], stp);
    let body = b.apps(le_rec, &[v2, motive, m_refl, m_step, v1, v0]);
    let pf = b.lams(&[n, n, d10], body);
    let lss = b.inner(Role::Lv, 0, sig, Body::Hidden(pf));
    let lss = b.iref(lss.0, &[]);

    // 7 (In) add_le_add_right : Π c a b, DLe a b → DLe (add a c) (add b c)   (Nat.rec.{0} on c).
    let (a23, a13) = (ad(&mut b, v2, v3), ad(&mut b, v1, v3));
    let st = lt(&mut b, a23, a13);
    let sig = b.pis(&[n, n, n, d10], st);
    let (a30, a20) = (ad(&mut b, v3, v0), ad(&mut b, v2, v0));
    let mbody = lt(&mut b, a30, a20);
    let motive = b.lam(n, mbody);
    let (a41, a31) = (ad(&mut b, v4, v1), ad(&mut b, v3, v1));
    let call = b.apps(lss, &[a41, a31, v0]);
    let m_succ = b.lams(&[n, mbody], call);
    let rec0 = b.irec(NAT, &[l0()]);
    let body = b.apps(rec0, &[motive, v0, m_succ, v3]);
    let pf = b.lams(&[n, n, n, d10], body);
    let alr = b.inner(Role::Lv, 0, sig, Body::Hidden(pf));
    let alr = b.iref(alr.0, &[]);

    // 8 (In) add_le_add_left : Π n a b, DLe a b → DLe (add n a) (add n b)   (DLe.rec).
    let (a32, a31b) = (ad(&mut b, v3, v2), ad(&mut b, v3, v1));
    let st = lt(&mut b, a32, a31b);
    let sig = b.pis(&[n, n, n, d10], st);
    let (a54, a51) = (ad(&mut b, v5, v4), ad(&mut b, v5, v1));
    let mb = lt(&mut b, a54, a51);
    let motive = b.lams(&[n, d30], mb);
    let m_refl = b.app(le_refl_c, a32);
    let (a65, a62) = (ad(&mut b, v6, v5), ad(&mut b, v6, v2));
    let stp = b.apps(le_step, &[a65, a62, v0]);
    let m_step = b.lams(&[n, d30, mb], stp);
    let body = b.apps(le_rec, &[v2, motive, m_refl, m_step, v1, v0]);
    let pf = b.lams(&[n, n, n, d10], body);
    let all = b.inner(Role::Lv, 0, sig, Body::Hidden(pf));
    let all = b.iref(all.0, &[]);

    // 9 add_le_add : Π a b c d, DLe a b → DLe c d → DLe (add a c) (add b d).
    let d32 = lt(&mut b, v3, v2);
    let (a53, a42) = (ad(&mut b, v5, v3), ad(&mut b, v4, v2));
    let st = lt(&mut b, a53, a42);
    let doms = [n, n, n, n, d32, d21];
    let sig = b.pis(&doms, st);
    let a43 = ad(&mut b, v4, v3);
    let trans = b.iref(LE_TRANS, &[]);
    let p1 = b.apps(alr, &[v3, v5, v4, v1]);
    let p2 = b.apps(all, &[v4, v3, v2, v0]);
    let body = b.apps(trans, &[a53, a43, a42, p1, p2]);
    let pf = b.lams(&doms, body);
    let i = b.out(Role::Lv, 0, sig, Body::Hidden(pf));
    assert_eq!(i, ItemIdx(ADD_LE_ADD));
    b.close()
}

// ---------------------------------------------------------------- 量 (OrderedScale)

const OS: u16 = 0;
const REFL_OF: u16 = 1;

/// `S → S → Prop`, with `S` at index `si`.
fn le_t(b: &mut B, si: usize) -> Local {
    let (s0, s1, p) = (b.v(si), b.v(si + 1), b.prop());
    let inner = b.pi(s1, p);
    b.pi(s0, inner)
}
/// `S → S → S`.
fn add_t(b: &mut B, si: usize) -> Local {
    let (s0, s1, s2) = (b.v(si), b.v(si + 1), b.v(si + 2));
    let inner = b.pi(s1, s2);
    b.pi(s0, inner)
}
/// `Π x : S, le x x`.
fn refl_t(b: &mut B, si: usize, le: usize) -> Local {
    let (s, l, v0) = (b.v(si), b.v(le + 1), b.v(0));
    let r = b.apps(l, &[v0, v0]);
    b.pi(s, r)
}
/// `Π x y z : S, le x y → le y z → le x z`.
fn trans_t(b: &mut B, si: usize, le: usize) -> Local {
    let [v1, v2, v4] = [1, 2, 4].map(|i| b.v(i));
    let ss = [b.v(si), b.v(si + 1), b.v(si + 2)];
    let (l3, l4, l5) = (b.v(le + 3), b.v(le + 4), b.v(le + 5));
    let h1 = b.apps(l3, &[v2, v1]);
    let h2 = b.apps(l4, &[v2, v1]);
    let r = b.apps(l5, &[v4, v2]);
    b.pis(&[ss[0], ss[1], ss[2], h1, h2], r)
}
/// `Π a b c d : S, le a b → le c d → le (add a c) (add b d)`.
fn mono_t(b: &mut B, si: usize, le: usize, add: usize) -> Local {
    let [v1, v2, v3, v4, v5] = [1, 2, 3, 4, 5].map(|i| b.v(i));
    let ss = [b.v(si), b.v(si + 1), b.v(si + 2), b.v(si + 3)];
    let (l4, l5, l6, a6) = (b.v(le + 4), b.v(le + 5), b.v(le + 6), b.v(add + 6));
    let h1 = b.apps(l4, &[v3, v2]);
    let h2 = b.apps(l5, &[v2, v1]);
    let ac = b.apps(a6, &[v5, v3]);
    let bd = b.apps(a6, &[v4, v2]);
    let r = b.apps(l6, &[ac, bd]);
    b.pis(&[ss[0], ss[1], ss[2], ss[3], h1, h2], r)
}

fn scale() -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1, v2, v3, v4, v5] = [0, 1, 2, 3, 4, 5].map(|i| b.v(i));
    let (prop, s) = (b.prop(), b.selfi());
    let tu = b.sort(Level::succ(u()));
    let (le0, add1) = (le_t(&mut b, 0), add_t(&mut b, 1));

    // 0 OrderedScale.{u} (S : Type u) (le : S → S → Prop) (add : S → S → S) : Prop,
    //   mk : Π S le add, refl → trans → mono → OrderedScale S le add.
    let arity = b.pis(&[tu, le0, add1], prop);
    let (rf, tr, mo) = (refl_t(&mut b, 2, 1), trans_t(&mut b, 3, 2), mono_t(&mut b, 4, 3, 2));
    let ret = b.apps(s, &[v5, v4, v3]);
    let mk = b.pis(&[tu, le0, add1, rf, tr, mo], ret);
    let os = b.ind(0, 3, arity, &[mk]);
    b.out(Role::Ti, 1, arity, Body::Shown(os));

    // 1 refl_of.{u} : Π S le add, OrderedScale S le add → Π x, le x x
    //   := λ S le add s. OrderedScale.rec.{0,u} S le add (λ _. Π x, le x x) (λ r t m. r) s.
    let osr = b.iref(OS, &[u()]);
    let os3 = b.apps(osr, &[v2, v1, v0]);
    let lxx = b.apps(v3, &[v0, v0]);
    let sig = b.pis(&[tu, le0, add1, os3, v3], lxx);
    let os4 = b.apps(osr, &[v3, v2, v1]);
    let lxx4 = b.apps(v4, &[v0, v0]);
    let all_x = b.pi(v4, lxx4);
    let motive = b.lam(os4, all_x);
    let (rf3, tr4, mo5) = (refl_t(&mut b, 3, 2), trans_t(&mut b, 4, 3), mono_t(&mut b, 5, 4, 3));
    let minor = b.lams(&[rf3, tr4, mo5], v2);
    let rec = b.irec(OS, &[l0(), u()]);
    let body = b.apps(rec, &[v3, v2, v1, motive, minor, v0]);
    let pf = b.lams(&[tu, le0, add1, os3], body);
    b.out(Role::Lv, 1, sig, Body::Shown(pf));
    b.close()
}

// ---------------------------------------------------------------- 数入量

fn nat_is_scale(logic: FaceId, natf: FaceId, scalef: FaceId) -> CandidateZi<Xing> {
    let mut b = B::new();
    let v0 = b.v(0);
    let [i_nat, i_add, i_dle, i_refl, i_trans, i_mono] =
        [NAT, ADD, DLE, LE_REFL, LE_TRANS, ADD_LE_ADD].map(|i| b.import(natf, i));
    let (i_os, i_rof, i_eq) = (b.import(scalef, OS), b.import(scalef, REFL_OF), b.import(logic, EQ));
    let [n, add, dle, refl, trans, mono] =
        [i_nat, i_add, i_dle, i_refl, i_trans, i_mono].map(|k| b.ext(k, &[]));

    // 0 nat_is_ordered_scale : OrderedScale.{0} Nat DLe add := mk Nat DLe add le_refl le_trans add_le_add.
    let os0 = b.ext(i_os, &[l0()]);
    let sig = b.apps(os0, &[n, dle, add]);
    let mk0 = b.ector(i_os, 0, &[l0()]);
    let pf = b.apps(mk0, &[n, dle, add, refl, trans, mono]);
    b.out(Role::Lv, 0, sig, Body::Shown(pf));

    // 1 refl_via_scale : Π x, Eq.{0} (DLe x x) (refl_of Nat DLe add nis x) (le_refl x)   (δ + ι).
    let nis = b.iref(0, &[]);
    let eq0 = b.ext(i_eq, &[l0()]);
    let rof = b.ext(i_rof, &[l0()]);
    let dxx = b.apps(dle, &[v0, v0]);
    let lhs = b.apps(rof, &[n, dle, add, nis, v0]);
    let rhs = b.app(refl, v0);
    let st = b.apps(eq0, &[dxx, lhs, rhs]);
    let sig = b.pi(n, st);
    let refl0 = b.ector(i_eq, 0, &[l0()]);
    let r = b.apps(refl0, &[dxx, rhs]);
    let pf = b.lam(n, r);
    b.out(Role::Lv, 0, sig, Body::Hidden(pf));
    b.close()
}

// ---------------------------------------------------------------- 0. law id

#[test]
fn law_id_is_sha256_of_tag() {
    assert_eq!(WenLiLaw::LAW_ID.0, Sha256::digest(LAW_TAG), "{:02x?}", Sha256::digest(LAW_TAG));
}

// ---------------------------------------------------------------- 1. bootstrap

#[test]
fn bootstrap_logic_nat_scale_nat_is_scale() {
    let mut st = St::new(WenLiLaw);
    let logic_f = commit(&mut st, logic()).expect("Logic");
    let nat_f = commit(&mut st, nat(logic_f)).expect("Nat");
    let scale_f = commit(&mut st, scale()).expect("OrderedScale");
    let nis = nat_is_scale(logic_f, nat_f, scale_f);
    let nis_f = commit(&mut st, nis).expect("nat_is_ordered_scale");
    assert_eq!(st.len(), 4);

    // Logic's face: types and the polymorphic projection shown, theorems' proofs hidden.
    let view = st.view();
    let ltan = view.tan(logic_f).expect("logic tan");
    for t in [FALSE, TRUE, EQ, AND, SIGMA, FST] {
        assert!(ltan.shown_body(ItemIdx(t)).is_some(), "item {t} shown");
    }
    for t in [EQ_SYMM, FST_MK] {
        assert!(ltan.sig(ItemIdx(t)).is_some() && ltan.shown_body(ItemIdx(t)).is_none());
    }

    // The bridge's face names 数 and 量 through face imports only.
    let view = st.view();
    let tan = view.tan(nis_f).expect("tan");
    let faces: Vec<FaceId> = (0..st.get(nis_f).unwrap().face_import_count())
        .filter_map(|k| tan.import(ImportIdx(k as u16)).map(|i| i.face))
        .collect();
    assert!(faces.contains(&nat_f) && faces.contains(&scale_f), "{faces:?}");
    let sig0 = tan.sig(ItemIdx(0)).expect("Out item 0");
    assert!(tan.node(sig0).is_some());
    assert!(tan.shown_body(ItemIdx(0)).is_some(), "the witness is shown");
    assert!(tan.shown_body(ItemIdx(1)).is_none(), "the theorem's proof is hidden");
    assert!(tan.addrs().count() >= 1 && tan.face_len() == tan.addrs().count());

    // Both sides are used as verified units.
    let nat_mdl = st.get(nat_f).unwrap().mdl_stats();
    let scale_mdl = st.get(scale_f).unwrap().mdl_stats();
    let logic_mdl = st.get(logic_f).unwrap().mdl_stats();
    assert_eq!(nat_mdl.direct_face_uses, 1);
    assert_eq!(scale_mdl.direct_face_uses, 1);
    assert_eq!(logic_mdl.direct_face_uses, 2);
    assert!(nat_mdl.face_nodes < nat_mdl.total_nodes, "Nat's proofs stay interior");

    // Replay rebuilds the same chain.
    let again = St::replay(&WenLiLaw, st.log(), &mut Fuel::new(4 * FUEL)).expect("replay");
    assert_eq!(again.chain(), st.chain());
}

// ---------------------------------------------------------------- 2. capture

fn twice_konst() -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1, v2, v3] = [0, 1, 2, 3].map(|i| b.v(i));
    let su = b.sort(u());
    // twice.{u} : Π (A : Sort u), (A → A) → A → A := λ A f x. let g : A → A := f in g (g x).
    let aa = b.pi(v0, v1);
    let sig = b.pis(&[su, aa, v1], v2);
    let gty = b.pi(v2, v3);
    let gx = b.app(v0, v1);
    let ggx = b.app(v0, gx);
    let lt = b.let_(gty, v1, ggx);
    let body = b.lams(&[su, aa, v1], lt);
    b.out(Role::Yong, 1, sig, Body::Shown(body));
    // konst.{u} : Π (A : Sort u) (a b : A), A := λ A a b. a.
    let sig = b.pis(&[su, v0, v1], v2);
    let body = b.lams(&[su, v0, v1], v1);
    b.out(Role::Yong, 1, sig, Body::Shown(body));
    b.close()
}

/// `Π (A : Type) (z w y x : A), Eq A (twice A (konst A y) x) <rhs>` proved by `refl A <rhs>`.
fn capture_user(logic: FaceId, tk: FaceId, rhs: usize) -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1, v2, v3, v4] = [0, 1, 2, 3, 4].map(|i| b.v(i));
    let ty = b.ty();
    let (it, ik, ie) = (b.import(tk, 0), b.import(tk, 1), b.import(logic, EQ));
    let (tw, kn, eq1) = (b.ext(it, &[l1()]), b.ext(ik, &[l1()]), b.ext(ie, &[l1()]));
    let ky = b.apps(kn, &[v4, v1]);
    let lhs = b.apps(tw, &[v4, ky, v0]);
    let r = b.v(rhs);
    let st = b.apps(eq1, &[v4, lhs, r]);
    let doms = [ty, v0, v1, v2, v3];
    let sig = b.pis(&doms, st);
    let refl1 = b.ector(ie, 0, &[l1()]);
    let pf_b = b.apps(refl1, &[v4, r]);
    let pf = b.lams(&doms, pf_b);
    b.out(Role::Lv, 0, sig, Body::Hidden(pf));
    b.close()
}

#[test]
fn cross_unit_unfolding_has_no_capture() {
    let mut st = St::new(WenLiLaw);
    let lf = commit(&mut st, logic()).unwrap();
    let tk = commit(&mut st, twice_konst()).unwrap();
    // twice A (konst A y) x ≡ y under five binders of the user's own.
    commit(&mut st, capture_user(lf, tk, 1)).expect("≡ y");
    // … and not ≡ x (a capturing substitution would confuse the two).
    assert_eq!(law_err(commit(&mut st, capture_user(lf, tk, 0))), LiError::TypeMismatch);
}

/// `Ord : Type`, `oz : Ord`, `lim : (Nat → Ord) → Ord` (a recursive field under a
/// binder), `size := Ord.rec (λ _. Nat) zero (λ g ih. succ (ih zero))`, and
/// `Π g, Eq Nat (size (lim g)) <rhs>` proved by `refl Nat <rhs>`.
fn ord_unit(logic: FaceId, natf: FaceId, rhs_is_right: bool) -> CandidateZi<Xing> {
    let mut b = B::new();
    let v0 = b.v(0);
    let (ty, s) = (b.ty(), b.selfi());
    let (inat, ieq) = (b.import(natf, NAT), b.import(logic, EQ));
    let n = b.ext(inat, &[]);
    let (zero, succ) = (b.ector(inat, 0, &[]), b.ector(inat, 1, &[]));
    let ns = b.pi(n, s);
    let lim_t = b.pi(ns, s);
    let ord = b.ind(0, 0, ty, &[s, lim_t]);
    b.out(Role::Ti, 0, ty, Body::Shown(ord));
    let o = b.iref(0, &[]);
    // size : Ord → Nat.
    let on = b.pi(o, n);
    let motive = b.lam(o, n);
    let ih0 = b.app(v0, zero);
    let sih = b.app(succ, ih0);
    let no = b.pi(n, o);
    let nn = b.pi(n, n);
    let m_lim = b.lams(&[no, nn], sih);
    let rec = b.irec(0, &[l1()]);
    let body = b.apps(rec, &[motive, zero, m_lim, v0]);
    let size_b = b.lam(o, body);
    b.out(Role::Yong, 0, on, Body::Shown(size_b));
    let size = b.iref(1, &[]);
    // size_lim : Π g, Eq Nat (size (lim g)) (succ (size (g zero))).
    let lim = b.ictor(0, 1, &[]);
    let lg = b.app(lim, v0);
    let lhs = b.app(size, lg);
    let g0 = b.app(v0, zero);
    let sg0 = b.app(size, g0);
    let right = b.app(succ, sg0);
    let rhs = if rhs_is_right { right } else { sg0 };
    let eq1 = b.ext(ieq, &[l1()]);
    let st = b.apps(eq1, &[n, lhs, rhs]);
    let sig = b.pi(no, st);
    let refl1 = b.ector(ieq, 0, &[l1()]);
    let r = b.apps(refl1, &[n, rhs]);
    let pf = b.lam(no, r);
    b.out(Role::Lv, 0, sig, Body::Hidden(pf));
    b.close()
}

#[test]
fn iota_through_a_higher_order_recursive_field() {
    let mut st = St::new(WenLiLaw);
    let lf = commit(&mut st, logic()).unwrap();
    let nf = commit(&mut st, nat(lf)).unwrap();
    commit(&mut st, ord_unit(lf, nf, true)).expect("size (lim g) ≡ succ (size (g zero))");
    assert_eq!(law_err(commit(&mut st, ord_unit(lf, nf, false))), LiError::TypeMismatch);
}

#[test]
fn mutated_bridge_is_refused() {
    let mut st = St::new(WenLiLaw);
    let lf = commit(&mut st, logic()).unwrap();
    let nf = commit(&mut st, nat(lf)).unwrap();
    let sf = commit(&mut st, scale()).unwrap();
    // mk Nat DLe add le_trans le_refl add_le_add: two fields swapped.
    let mut b = B::new();
    let [i_nat, i_add, i_dle, i_refl, i_trans, i_mono] =
        [NAT, ADD, DLE, LE_REFL, LE_TRANS, ADD_LE_ADD].map(|i| b.import(nf, i));
    let i_os = b.import(sf, OS);
    let [n, add, dle, refl, trans, mono] =
        [i_nat, i_add, i_dle, i_refl, i_trans, i_mono].map(|k| b.ext(k, &[]));
    let os0 = b.ext(i_os, &[l0()]);
    let sig = b.apps(os0, &[n, dle, add]);
    let mk0 = b.ector(i_os, 0, &[l0()]);
    let pf = b.apps(mk0, &[n, dle, add, trans, refl, mono]);
    b.out(Role::Lv, 0, sig, Body::Shown(pf));
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::TypeMismatch);
    // The intact bridge still goes in.
    commit(&mut st, nat_is_scale(lf, nf, sf)).expect("bridge");
}

// ---------------------------------------------------------------- 3. negatives

#[test]
fn bad_proof_is_type_mismatch() {
    let mut st = St::new(WenLiLaw);
    let lf = commit(&mut st, logic()).unwrap();
    let nf = commit(&mut st, nat(lf)).unwrap();
    // add_zero_left : Π n, Eq Nat (add zero n) n by refl — add recurses on its
    // second argument, so `add zero n` is stuck and this is not definitional.
    let mut b = B::new();
    let v0 = b.v(0);
    let (inat, iadd, ieq) = (b.import(nf, NAT), b.import(nf, ADD), b.import(lf, EQ));
    let (n, add, eq1) = (b.ext(inat, &[]), b.ext(iadd, &[]), b.ext(ieq, &[l1()]));
    let zero = b.ector(inat, 0, &[]);
    let a0n = b.apps(add, &[zero, v0]);
    let st_ = b.apps(eq1, &[n, a0n, v0]);
    let sig = b.pi(n, st_);
    let refl1 = b.ector(ieq, 0, &[l1()]);
    let r = b.apps(refl1, &[n, v0]);
    let pf = b.lam(n, r);
    b.out(Role::Lv, 0, sig, Body::Hidden(pf));
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::TypeMismatch);
}

#[test]
fn non_positive_inductive_rejected() {
    let mut b = B::new();
    let (prop, ty, s) = (b.prop(), b.ty(), b.selfi());
    let f = b.ind(0, 0, prop, &[]);
    b.out(Role::Ti, 0, prop, Body::Shown(f));
    // Bad : Type, mk : (Bad → False) → Bad.
    let fr = b.iref(FALSE, &[]);
    let neg = b.pi(s, fr);
    let mk = b.pi(neg, s);
    let bad = b.ind(1, 0, ty, &[mk]);
    b.out(Role::Ti, 0, ty, Body::Shown(bad));
    let mut st = St::new(WenLiLaw);
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::NonPositive { ctor: 0, field: 0 });
}

// ------------------------------------------- the literal reading of a constructor

/// Item 0 `Emp : Type` (no constructors), item 1 the family built by `fam`
/// (`fam(b, emp, ty, selfi)` returns its node and its arity). wen-li's verdict
/// on the unit. The same shapes are checked against kernel-v2 in
/// `daoli-wen-referee/tests/differential_indexed.rs` (section "The literal
/// reading of a constructor type"); these assert wen-li's own refusal.
fn lit_unit(fam: impl FnOnce(&mut B, Local, Local, Local) -> (Local, Local)) -> Res {
    let mut b = B::new();
    let ty = b.ty();
    let e = b.ind(0, 0, ty, &[]);
    b.out(Role::Ti, 0, ty, Body::Shown(e));
    let (emp, s) = (b.iref(0, &[]), b.selfi());
    let (ind, ar) = fam(&mut b, emp, ty, s);
    b.out(Role::Ti, 0, ar, Body::Shown(ind));
    commit(&mut St::new(WenLiLaw), b.close())
}

/// `K : Type` with the single constructor built by `ctor(b, emp, ty, selfi)`.
fn lit_k(ctor: impl FnOnce(&mut B, Local, Local, Local) -> Local) -> Res {
    lit_unit(|b, emp, ty, s| {
        let c = ctor(b, emp, ty, s);
        (b.ind(1, 0, ty, &[c]), ty)
    })
}

#[test]
fn lit_controls_accepted() {
    // mk : Emp → K
    assert!(lit_k(|b, emp, _, s| b.pi(emp, s)).is_ok());
    // mk : K → K (plainly recursive)
    assert!(lit_k(|b, _, _, s| b.pi(s, s)).is_ok());
    // P (A : Type) : Type, mk : (A : Type) → A → P A, nest : (A : Type) → P A → P A
    let r = lit_unit(|b, _, ty, s| {
        let (v0, v1) = (b.v(0), b.v(1));
        let ar = b.pi(ty, ty);
        let pa1 = b.app(s, v1);
        let mk = b.pis(&[ty, v0], pa1);
        let pa0 = b.app(s, v0);
        let nest = b.pis(&[ty, pa0], pa1);
        (b.ind(1, 1, ar, &[mk, nest]), ar)
    });
    assert!(r.is_ok(), "{r:?}");
}

/// `mk : ((fun T : Type => Emp) K) → K` — a redex that would erase the family.
#[test]
fn lit_field_redex_erasing_family() {
    let r = lit_k(|b, emp, ty, s| {
        let f = b.lam(ty, emp);
        let d = b.app(f, s);
        b.pi(d, s)
    });
    assert_eq!(law_err(r), LiError::NonPositive { ctor: 0, field: 0 });
}

/// `mk : (let X : Type := K in Emp) → K` — a `let` that would erase the family.
#[test]
fn lit_field_let_erasing_family() {
    let r = lit_k(|b, emp, ty, s| {
        let d = b.let_(ty, s, emp);
        b.pi(d, s)
    });
    assert_eq!(law_err(r), LiError::NonPositive { ctor: 0, field: 0 });
}

/// `mk : ((fun T : Type => T) K) → K` — a redex that would reduce to the family.
#[test]
fn lit_field_redex_reducing_to_family() {
    let r = lit_k(|b, _, ty, s| {
        let v0 = b.v(0);
        let f = b.lam(ty, v0);
        let d = b.app(f, s);
        b.pi(d, s)
    });
    assert_eq!(law_err(r), LiError::NonPositive { ctor: 0, field: 0 });
}

/// `P (A : Type) : Type`, `mk : (A : (fun T : Type → Type => Type) P) → P A` —
/// a parameter domain naming the family inside a redex.
#[test]
fn lit_param_domain_redex() {
    let r = lit_unit(|b, _, ty, s| {
        let v0 = b.v(0);
        let ar = b.pi(ty, ty);
        let f = b.lam(ar, ty);
        let d = b.app(f, s);
        let pa = b.app(s, v0);
        let mk = b.pi(d, pa);
        (b.ind(1, 1, ar, &[mk]), ar)
    });
    assert_eq!(law_err(r), LiError::CtorParamMismatch { ctor: 0, param: 0 });
}

/// `mk : let A : Type := Emp in (A → K)` — not a literal telescope.
#[test]
fn lit_ctor_type_under_let() {
    let r = lit_k(|b, emp, ty, s| {
        let v0 = b.v(0);
        let body = b.pi(v0, s);
        b.let_(ty, emp, body)
    });
    assert_eq!(law_err(r), LiError::BadCtorReturn);
}

/// `mk : Emp → (fun T : Type => T) K` — the return is a redex.
#[test]
fn lit_return_redex() {
    let r = lit_k(|b, emp, ty, s| {
        let v0 = b.v(0);
        let f = b.lam(ty, v0);
        let ret = b.app(f, s);
        b.pi(emp, ret)
    });
    assert_eq!(law_err(r), LiError::BadCtorReturn);
}

/// `P (A : Type) : Type`, `mk : (A : Type) → A → P A`,
/// `nest : (A : Type) → P Emp → P A` — a recursive occurrence at a parameter
/// other than the constructor's own. kernel-v2 accepts this family today (and
/// with it a closed proof of an empty type; see the referee's differential
/// test `lit_nonuniform_param_kernel_proves_empty_today`).
#[test]
fn lit_nonuniform_param_at_recursive_occurrence() {
    let r = lit_unit(|b, emp, ty, s| {
        let (v0, v1) = (b.v(0), b.v(1));
        let ar = b.pi(ty, ty);
        let pa1 = b.app(s, v1);
        let mk = b.pis(&[ty, v0], pa1);
        let pe = b.app(s, emp);
        let nest = b.pis(&[ty, pe], pa1);
        (b.ind(1, 1, ar, &[mk, nest]), ar)
    });
    assert_eq!(law_err(r), LiError::NonPositive { ctor: 1, field: 0 });
}

/// `P (A : Type) : Type`, `mk : (A : Type) → P Emp` — the return at a
/// non-uniform parameter.
#[test]
fn lit_nonuniform_param_at_return() {
    let r = lit_unit(|b, emp, ty, s| {
        let ar = b.pi(ty, ty);
        let pe = b.app(s, emp);
        let mk = b.pi(ty, pe);
        (b.ind(1, 1, ar, &[mk]), ar)
    });
    assert_eq!(law_err(r), LiError::BadCtorReturn);
}

/// `Or (a b : Prop) : Prop` with `inl`, `inr`, then item 1 built by `second`.
fn or_unit(second: impl FnOnce(&mut B, Local, Local, Local)) -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1, v2] = [0, 1, 2].map(|i| b.v(i));
    let (prop, s) = (b.prop(), b.selfi());
    let ar = b.pis(&[prop, prop], prop);
    let ret = b.apps(s, &[v2, v1]);
    let inl = b.pis(&[prop, prop, v1], ret);
    let inr = b.pis(&[prop, prop, v0], ret);
    let or = b.ind(0, 2, ar, &[inl, inr]);
    b.out(Role::Ti, 0, ar, Body::Shown(or));
    let orr = b.iref(0, &[]);
    let or10 = b.apps(orr, &[v1, v0]);
    second(&mut b, prop, orr, or10);
    b.close()
}

#[test]
fn or_eliminates_into_prop_only() {
    // or_comm : Π a b, Or a b → Or b a (small elimination, two minors): accepted.
    let ok = or_unit(|b, prop, orr, or10| {
        let [v0, v1, v2, v3] = [0, 1, 2, 3].map(|i| b.v(i));
        let or12 = b.apps(orr, &[v1, v2]);
        let sig = b.pis(&[prop, prop, or10], or12);
        let or21 = b.apps(orr, &[v2, v1]);
        let or23 = b.apps(orr, &[v2, v3]);
        let motive = b.lam(or21, or23);
        let (inl, inr) = (b.ictor(0, 0, &[]), b.ictor(0, 1, &[]));
        let r1 = b.apps(inr, &[v2, v3, v0]);
        let m_inl = b.lam(v2, r1);
        let r2 = b.apps(inl, &[v2, v3, v0]);
        let m_inr = b.lam(v1, r2);
        let rec = b.irec(0, &[]);
        let body = b.apps(rec, &[v2, v1, motive, m_inl, m_inr, v0]);
        let pf = b.lams(&[prop, prop, or10], body);
        b.out(Role::Lv, 0, sig, Body::Hidden(pf));
    });
    let mut st = St::new(WenLiLaw);
    commit(&mut st, ok).expect("or_comm");

    // Or.rec.{1}: a 2-constructor Prop has no motive universe to pass.
    let large = or_unit(|b, prop, _orr, or10| {
        let ty = b.ty();
        let sig = b.pis(&[prop, prop, or10], ty);
        let rec = b.irec(0, &[l1()]);
        let body = b.lams(&[prop, prop, or10], rec);
        b.out(Role::Yong, 0, sig, Body::Shown(body));
    });
    assert_eq!(law_err(commit(&mut st, large)), LiError::LevelArity { expected: 0, found: 1 });

    // Or.rec with a motive into `Type 0`: the motive must land in `Prop`.
    let into_type = or_unit(|b, prop, orr, or10| {
        let [v1, v2] = [1, 2].map(|i| b.v(i));
        let ty = b.ty();
        let sig = b.pis(&[prop, prop, or10], ty);
        let or21 = b.apps(orr, &[v2, v1]);
        let motive = b.lam(or21, ty);
        let rec = b.irec(0, &[]);
        let body = b.apps(rec, &[v2, v1, motive]);
        let pf = b.lams(&[prop, prop, or10], body);
        b.out(Role::Yong, 0, sig, Body::Shown(pf));
    });
    assert_eq!(law_err(commit(&mut st, into_type)), LiError::TypeMismatch);
}

#[test]
fn self_ind_and_ind_stay_in_place() {
    let mut st = St::new(WenLiLaw);
    // SelfInd as an ordinary body.
    let mut b = B::new();
    let (ty, s) = (b.ty(), b.selfi());
    b.out(Role::Ti, 0, ty, Body::Shown(s));
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::SelfIndEscape);
    // SelfInd in an arity.
    let mut b = B::new();
    let (ty, s) = (b.ty(), b.selfi());
    let ar = b.pi(s, ty);
    let i = b.ind(0, 0, ar, &[]);
    b.out(Role::Ti, 0, ar, Body::Shown(i));
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::SelfIndEscape);
    // An inductive below the item root.
    let mut b = B::new();
    let (ty, s) = (b.ty(), b.selfi());
    let i = b.ind(0, 0, ty, &[s]);
    let tt = b.pi(ty, ty);
    let l = b.lam(ty, i);
    b.out(Role::Ti, 0, tt, Body::Shown(l));
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::IndNotAtRoot);
    // An item naming itself or a later item.
    let mut b = B::new();
    let ty = b.ty();
    let me = b.iref(0, &[]);
    b.out(Role::Ti, 0, ty, Body::Shown(me));
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::ForwardItemRef { target: ItemIdx(0) });
    // A face naming an interior item (posited under 验, which the membrane allows).
    let mut b = B::new();
    let (ty, prop) = (b.ty(), b.prop());
    b.inner(Role::Ti, 0, ty, Body::Shown(prop));
    let r = b.iref(0, &[]);
    b.item(Role::Ti, Reach::Out, Wall::YAN, 0, r, Body::Posited);
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::FaceRefersInterior { target: ItemIdx(0) });
}

#[test]
fn hidden_inductive_exposes_no_constructor() {
    let mut st = St::new(WenLiLaw);
    let mut b = B::new();
    let (ty, s) = (b.ty(), b.selfi());
    let secret = b.ind(0, 0, ty, &[s]);
    b.out(Role::Ti, 0, ty, Body::Hidden(secret));
    let hf = commit(&mut st, b.close()).expect("a hidden inductive is an opaque type");
    let mut b = B::new();
    let k = b.import(hf, 0);
    let t = b.ext(k, &[]);
    let c = b.ector(k, 0, &[]);
    b.out(Role::Yong, 0, t, Body::Shown(c));
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::HiddenInductive);
}

fn two_ctor(b: &mut B, tag: u64) -> Local {
    let (ty, s) = (b.ty(), b.selfi());
    b.ind(tag, 0, ty, &[s, s])
}

#[test]
fn bool_and_polarity_are_distinct() {
    let mut st = St::new(WenLiLaw);
    // Same unit: `Bool.true : Polarity` is refused.
    let mut b = B::new();
    let ty = b.ty();
    let (bo, po) = (two_ctor(&mut b, 0), two_ctor(&mut b, 1));
    b.out(Role::Ti, 0, ty, Body::Shown(bo));
    b.out(Role::Ti, 0, ty, Body::Shown(po));
    let pol = b.iref(1, &[]);
    let tr = b.ictor(0, 0, &[]);
    b.out(Role::Yong, 0, pol, Body::Shown(tr));
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::TypeMismatch);

    // Separate units: only the tag tells them apart, and it does.
    let unit = |tag| {
        let mut b = B::new();
        let ty = b.ty();
        let i = two_ctor(&mut b, tag);
        b.out(Role::Ti, 0, ty, Body::Shown(i));
        b.close()
    };
    let bf = commit(&mut st, unit(0)).unwrap();
    let pf = commit(&mut st, unit(1)).unwrap();
    assert_ne!(bf, pf);
    assert!(matches!(commit(&mut st, unit(0)), Err(CommitError::DuplicateFace(_))));

    // Not definitionally equal across units: Eq.{2} Type Bool Polarity by refl fails.
    let lf = commit(&mut st, logic()).unwrap();
    let mut b = B::new();
    let ty = b.ty();
    let (ib, ip, ie) = (b.import(bf, 0), b.import(pf, 0), b.import(lf, EQ));
    let (bt, pt) = (b.ext(ib, &[]), b.ext(ip, &[]));
    let eq2 = b.ext(ie, &[Level::succ(l1())]);
    let sig = b.apps(eq2, &[ty, bt, pt]);
    let refl2 = b.ector(ie, 0, &[Level::succ(l1())]);
    let pf_ = b.apps(refl2, &[ty, bt]);
    b.out(Role::Lv, 0, sig, Body::Hidden(pf_));
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::TypeMismatch);
}

/// `loop : Nat → Nat := fix self. λ n. self n` (or a `False` by `fix self. self`).
fn fix_unit(nat: FaceId, wall: Wall, role: Role, body: fn(Local) -> Body) -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1] = [0, 1].map(|i| b.v(i));
    let k = b.import(nat, NAT);
    let n = b.ext(k, &[]);
    let nn = b.pi(n, n);
    let call = b.app(v1, v0);
    let l = b.lam(n, call);
    let fx = b.n(Xing::Fix { ty: nn, body: l });
    b.item(role, Reach::Out, wall, 0, nn, body(fx));
    b.close()
}

#[test]
fn walls_gate_posited_and_fix() {
    let mut st = St::new(WenLiLaw);
    let lf = commit(&mut st, logic()).unwrap();
    let nf = commit(&mut st, nat(lf)).unwrap();

    // 理 refuses a posit (the membrane gate) …
    let mut b = B::new();
    let prop = b.prop();
    b.out(Role::Lv, 0, prop, Body::Posited);
    assert!(matches!(commit(&mut st, b.close()), Err(CommitError::PositedUnderLi { .. })));
    // … and a fixpoint (the law).
    let c = fix_unit(nf, Wall::LI, Role::Yong, Body::Shown);
    assert_eq!(law_err(commit(&mut st, c)), LiError::FixOutsideYun);

    // 运 admits a shown fixpoint as a 用.
    commit(&mut st, fix_unit(nf, Wall::YUN, Role::Yong, Body::Shown)).expect("运 fix");

    // A hidden 律 under 运: the membrane refuses it, and so does the law on its own.
    let mut b = B::new();
    let v0 = b.v(0);
    let k = b.import(lf, FALSE);
    let f = b.ext(k, &[]);
    let fx = b.n(Xing::Fix { ty: f, body: v0 });
    b.item(Role::Lv, Reach::Out, Wall::YUN, 0, f, Body::Hidden(fx));
    let cand = b.close();
    let law_only = WenLiLaw.admit(&st.view(), &cand, &mut Fuel::new(FUEL));
    assert_eq!(law_only.unwrap_err().error, LiError::FixInHiddenLv);
    assert!(matches!(commit(&mut st, cand), Err(CommitError::YunHiddenLv { .. })));
}

#[test]
fn same_unit_wen_axiom_cannot_prove_a_li_theorem() {
    // (ax : (P : Prop) → P) posited under 闻, then (thm : (P : Prop) → P := ax) under `wall`.
    let unit = |wall: Wall, body: fn(Local) -> Body| {
        let mut b = B::new();
        let (prop, v0) = (b.prop(), b.v(0));
        let all = b.pi(prop, v0);
        b.item(Role::Lv, Reach::Out, Wall::WEN, 0, all, Body::Posited);
        let ax = b.iref(0, &[]);
        b.item(Role::Lv, Reach::Out, wall, 0, all, body(ax));
        b.close()
    };
    let mut st = St::new(WenLiLaw);
    let item = ItemIdx(1);
    for body in [Body::Shown as fn(Local) -> Body, Body::Hidden] {
        assert_eq!(
            commit(&mut st, unit(Wall::LI, body)),
            Err(CommitError::TaintDropped { item, inferred: Wall::WEN, declared: Wall::LI })
        );
    }
    assert_eq!(
        commit(&mut st, unit(Wall::YAN, Body::Hidden)),
        Err(CommitError::TaintDropped { item, inferred: Wall::WEN, declared: Wall::YAN })
    );
    // Declaring the 闻 it cites, the citer may still only be posited.
    assert_eq!(commit(&mut st, unit(Wall::WEN, Body::Shown)), Err(CommitError::WenNotPosited { item }));
    assert!(st.is_empty());
}

/// `Π (A : Type) (P : A → Prop) (p : A → A → A) (a : A), let t : A := x_k in P t → P t`,
/// proved by `λ A P p a. let t : A := x_k in λ (h : P t). h`, where `x_0 = a` and
/// `x_{j+1} = p x_j x_j`, written as `k` nested `let`s: `t` is a DAG of `k`
/// nodes whose tree has `2^k` leaves.
fn dag_unit(k: u16) -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1, v2, v3, v4] = [0, 1, 2, 3, 4].map(|i| b.v(i));
    let (ty, prop) = (b.ty(), b.prop());
    let pa = b.pi(v0, prop);
    let aa = b.pi(v2, v3);
    let paa = b.pi(v1, aa);
    let doms = [ty, pa, paa, v2];
    // Under the four binders and j lets: A = Var(3 + j), p = Var(1 + j), x_j = Var 0.
    let mut chain = v0;
    for j in (0..k).rev() {
        let a_ty = b.n(Xing::Var(3 + j));
        let p = b.n(Xing::Var(1 + j));
        let px = b.app(p, v0);
        let pxx = b.app(px, v0);
        chain = b.let_(a_ty, pxx, chain);
    }
    // Under `t`: P = Var 3, t = Var 0; under `h` as well: P = Var 4, t = Var 1.
    let pt = b.app(v3, v0);
    let pt_h = b.app(v4, v1);
    let imp = b.pi(pt, pt_h);
    let sig_t = b.let_(v3, chain, imp);
    let sig = b.pis(&doms, sig_t);
    let id = b.lam(pt, v0);
    let body_t = b.let_(v3, chain, id);
    let pf = b.lams(&doms, body_t);
    b.out(Role::Yong, 0, sig, Body::Hidden(pf));
    b.close()
}

#[test]
fn shared_values_are_never_copied() {
    let mut st = St::new(WenLiLaw);
    commit(&mut st, dag_unit(3)).expect("a small DAG is admitted");
    // 30 lets build a 30-node DAG in O(30) time and memory; only comparing its
    // 2^30-leaf unfolding costs, and that is charged step by step.
    let r = st.commit(Delta::Ning(dag_unit(30)), &mut Fuel::new(2_000_000));
    assert!(
        matches!(r, Err(CommitError::Law(Rejection { error: LiError::Budget(_), .. }))),
        "{r:?}"
    );
    assert_eq!(st.len(), 1);
}

/// `Π (A : Type) (s : A → A) (z : A) (P : A → Prop), let t : A := F_k z in P t → P t`,
/// proved by `λ A s z P. let t : A := F_k z in λ (h : P t). h`, where
/// `F_0 = λ x. s x` and `F_{j+1} = λ x. F_j (F_j x)`: `t` evaluates to `s`
/// applied `2^k` times, a neutral nested `2^k` deep.
fn tower_unit(k: u16) -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1, v2, v3] = [0, 1, 2, 3].map(|i| b.v(i));
    let (ty, prop) = (b.ty(), b.prop());
    let ss = b.pi(v0, v1);
    let pa = b.pi(v2, prop);
    let doms = [ty, ss, v1, pa];
    // After the lets F_0 … F_k: F_k = Var 0, z = Var(k + 2).
    let z = b.n(Xing::Var(k + 2));
    let mut chain = b.app(v0, z);
    // Under the four binders and j lets: A = Var(3 + j); under λ x, s = Var 3
    // (when j = 0) and F_{j-1} = Var 1.
    for j in (0..=k).rev() {
        let a_ty = b.n(Xing::Var(3 + j));
        let a_ty1 = b.n(Xing::Var(4 + j));
        let fty = b.pi(a_ty, a_ty1);
        let body = if j == 0 {
            b.app(v3, v0)
        } else {
            let inner = b.app(v1, v0);
            b.app(v1, inner)
        };
        let f = b.lam(a_ty, body);
        chain = b.let_(fty, f, chain);
    }
    // Under `t`: P = Var 1, t = Var 0; under `h` as well: P = Var 2, t = Var 1.
    let pt = b.app(v1, v0);
    let pt_h = b.app(v2, v1);
    let imp = b.pi(pt, pt_h);
    let sig_t = b.let_(v3, chain, imp);
    let sig = b.pis(&doms, sig_t);
    let id = b.lam(pt, v0);
    let body_t = b.let_(v3, chain, id);
    let pf = b.lams(&doms, body_t);
    b.out(Role::Yong, 0, sig, Body::Hidden(pf));
    b.close()
}

#[test]
fn deep_values_drop_without_recursion() {
    let mut st = St::new(WenLiLaw);
    commit(&mut st, tower_unit(3)).expect("s⁸ z ≡ s⁸ z");
    // s^(2^17) z: comparing it stops at the depth bound, and every copy of it
    // (131 072 nested neutrals) is then freed in a loop, not on the stack.
    let r = commit(&mut st, tower_unit(17));
    assert!(
        matches!(
            r,
            Err(CommitError::Law(Rejection { error: LiError::DepthExceeded | LiError::Budget(_), .. }))
        ),
        "{r:?}"
    );
    assert_eq!(st.len(), 1);
}

#[test]
fn lv_must_be_a_proposition() {
    let mut st = St::new(WenLiLaw);
    let lf = commit(&mut st, logic()).unwrap();
    let nf = commit(&mut st, nat(lf)).unwrap();
    let mut b = B::new();
    let k = b.import(nf, NAT);
    let n = b.ext(k, &[]);
    let zero = b.ector(k, 0, &[]);
    b.out(Role::Lv, 0, n, Body::Shown(zero));
    assert_eq!(law_err(commit(&mut st, b.close())), LiError::LvNotProp);
}

#[test]
fn fuel_and_encoding() {
    // Too little fuel fails closed with the store untouched.
    let mut st = St::new(WenLiLaw);
    let r = st.commit(Delta::Ning(logic()), &mut Fuel::new(500));
    assert!(matches!(r, Err(CommitError::Budget(_)) | Err(CommitError::Law(Rejection { error: LiError::Budget(_), .. }))));
    assert!(st.is_empty());

    // Distinct nodes, distinct bytes.
    let nodes = [
        Xing::Sort(Level::Zero),
        Xing::Sort(Level::Param(0)),
        Xing::Var(0),
        Xing::SelfInd,
        Xing::ItemRef { item: ItemIdx(0), levels: Box::new([]) },
        Xing::ItemCtor { item: ItemIdx(0), ctor_idx: 0, levels: Box::new([]) },
        Xing::ItemRec { item: ItemIdx(0), levels: Box::new([]) },
        Xing::Ind { tag: 0, num_params: 0, arity: Local(0), ctor_tys: Box::new([]) },
        Xing::Ind { tag: 1, num_params: 0, arity: Local(0), ctor_tys: Box::new([]) },
    ];
    let bytes: Vec<Vec<u8>> = nodes
        .iter()
        .map(|n| {
            let mut v = Vec::new();
            n.encode_canonical(&mut v);
            v
        })
        .collect();
    for i in 0..bytes.len() {
        for j in i + 1..bytes.len() {
            assert_ne!(bytes[i], bytes[j], "{:?} vs {:?}", nodes[i], nodes[j]);
        }
    }
}

/// `A_0.{u} : Sort (u+2) := Sort (u+1)` and `A_i.{u} := A_{i-1}.{max u (u+1)}`, then the identity
/// on `A_k.{0}` with its binder written as the sort that `A_k.{0}` unfolds to.
fn level_chain(k: u16) -> CandidateZi<Xing> {
    let plus = |l: Level, n: u16| (0..n).fold(l, |acc, _| Level::succ(acc));
    let mut b = B::new();
    let v0 = b.v(0);
    for i in 0..=k {
        let sig = b.sort(plus(u(), i + 2));
        let body = match i {
            0 => b.sort(Level::succ(u())),
            _ => b.iref(i - 1, &[Level::max(u(), Level::succ(u()))]),
        };
        b.out(Role::Yong, 1, sig, Body::Shown(body));
    }
    let top = b.iref(k, &[Level::Zero]);
    let sig = b.pi(top, top);
    let dom = b.sort(plus(Level::Zero, k + 1));
    let id = b.lam(dom, v0);
    b.out(Role::Yong, 0, sig, Body::Shown(id));
    b.close()
}

#[test]
fn copied_universe_arguments_are_paid_for() {
    // Each round turns `l` into `max l (l+1)`: twice the size, two deeper.
    let step = Level::max(u(), Level::succ(u()));
    let mut fuel = Fuel::new(10_000);
    let mut l = Level::Zero;
    let mut stopped = None;
    for round in 0..20 {
        match step.instantiate(&[l.clone()], &mut fuel) {
            Ok(next) => l = next,
            Err(e) => {
                stopped = Some((round, e));
                break;
            }
        }
    }
    assert!(matches!(stopped, Some((_, LiError::Budget(_)))), "2^20 nodes for 10 000 fuel");

    // An argument of one node costs what it always did.
    let mut fuel = Fuel::new(4);
    assert_eq!(step.instantiate(&[Level::Zero], &mut fuel), Ok(Level::max(Level::Zero, l1())));
    assert_eq!(fuel.remaining(), 0);

    // The same chain written as definitions: short ones are admitted, a long one runs out of fuel.
    let mut st = St::new(WenLiLaw);
    commit(&mut st, level_chain(6)).expect("a short chain is admitted");
    let r = st.commit(Delta::Ning(level_chain(60)), &mut Fuel::new(2_000_000));
    assert!(
        matches!(r, Err(CommitError::Law(Rejection { error: LiError::Budget(_), .. }))),
        "{r:?}"
    );
    assert_eq!(st.len(), 1);
}

#[test]
fn acc_indexed_subsingleton_allows_large_elim_and_blocks_unindexed_non_prop() {
    // Acc.{u} (A : Sort (u+1)) (r : A → A → Prop) : A → Prop
    // intro (x : A) (h : ∀ (y : A), r y x → Acc r y) : Acc r x
    let mut b = B::new();
    let su = b.sort(Level::succ(u()));
    let prop = b.prop();
    let (v0, v1, v2, v3, v4, v5) = (b.v(0), b.v(1), b.v(2), b.v(3), b.v(4), b.v(5));
    let t1 = b.pi(v1, prop);
    let r_ty_a = b.pi(v0, t1);
    let t2 = b.pi(v1, prop);
    let t3 = b.pi(r_ty_a, t2);
    let arity = b.pi(su, t3);
    let self_i = b.selfi();
    let t4 = b.app(v2, v0);
    let r_y_x = b.app(t4, v1);
    let t5 = b.app(self_i, v4);
    let t6 = b.app(t5, v3);
    let acc_r_y = b.app(t6, v1);
    let t7 = b.pi(r_y_x, acc_r_y);
    let h_ty = b.pi(v2, t7);
    let t8 = b.app(self_i, v3);
    let t9 = b.app(t8, v2);
    let acc_r_x = b.app(t9, v1);
    let t10 = b.pi(h_ty, acc_r_x);
    let t11 = b.pi(v1, t10);
    let t12 = b.pi(r_ty_a, t11);
    let intro_ty = b.pi(su, t12);
    let acc_ind = b.ind(100, 2, arity, &[intro_ty]);
    b.out(Role::Ti, 1, arity, Body::Shown(acc_ind));

    // Large elimination into Type 0 (motive level = 1, u = 0):
    //   extract : (A : Type 0) → (r : A → A → Prop) → (x : A) → Acc.{0} A r x → A
    // Body: `λ A r. Acc.rec.{1,0} A r motive minor`
    let rec_t = b.irec(0, &[l1(), Level::Zero]);
    let type0 = b.sort(l1());
    let acc_app = |b: &mut B, a: Local, r: Local, x: Local| {
        let ai = b.iref(0, &[Level::Zero]);
        let f1 = b.app(ai, a);
        let f2 = b.app(f1, r);
        b.app(f2, x)
    };
    let acc_rx_m = acc_app(&mut b, v2, v1, v0);
    let m_inner = b.lam(acc_rx_m, v3);
    let motive = b.lam(v1, m_inner);
    let ryx_a = b.app(v2, v0);
    let r_y_x_m = b.app(ryx_a, v1);
    let acc_ry_m = acc_app(&mut b, v4, v3, v1);
    let h_inner = b.pi(r_y_x_m, acc_ry_m);
    let h_ty_m = b.pi(v2, h_inner);
    let ih_a = b.app(v3, v0);
    let ih_b = b.app(ih_a, v2);
    let ih_inner = b.pi(ih_b, v5);
    let ih_ty_m = b.pi(v3, ih_inner);
    let min_1 = b.lam(ih_ty_m, v2);
    let min_2 = b.lam(h_ty_m, min_1);
    let minor = b.lam(v1, min_2);
    let rp_inner = b.pi(v1, prop);
    let r_ty_param = b.pi(v0, rp_inner);
    let acc_rx_sig = acc_app(&mut b, v2, v1, v0);
    let sig_1 = b.pi(acc_rx_sig, v3);
    let sig_2 = b.pi(v1, sig_1);
    let sig_3 = b.pi(r_ty_param, sig_2);
    let extract_sig = b.pi(type0, sig_3);
    let rc_1 = b.app(rec_t, v1);
    let rc_2 = b.app(rc_1, v0);
    let rc_3 = b.app(rc_2, motive);
    let rec_app = b.app(rc_3, minor);
    let eb_1 = b.lam(r_ty_param, rec_app);
    let extract_body = b.lam(type0, eb_1);
    b.out(Role::Yong, 0, extract_sig, Body::Shown(extract_body));
    let mut st = St::new(WenLiLaw);
    let _ = commit(&mut st, b.close()).expect("Acc large elimination into Type 0 must be admitted");

    // Bad indexed Prop with an EXTRA un-indexed non-Prop field:
    // Bad (A : Type 0) : A → Prop | mk (x : A) (y : A) : Bad A x
    // Must STILL reject large elimination (LevelArity expected 0, found 1)!
    let mut b2 = B::new();
    let type0 = b2.sort(l1());
    let prop = b2.prop();
    let (v0, v1, v2) = (b2.v(0), b2.v(1), b2.v(2));
    let ba_inner = b2.pi(v0, prop);
    let arity = b2.pi(type0, ba_inner);
    let self_i = b2.selfi();
    let ret_1 = b2.app(self_i, v2);
    let ret = b2.app(ret_1, v1);
    let mk_1 = b2.pi(v1, ret);
    let mk_2 = b2.pi(v0, mk_1);
    let mk_ty = b2.pi(type0, mk_2);
    let bad_ind = b2.ind(101, 1, arity, &[mk_ty]);
    b2.out(Role::Ti, 0, arity, Body::Shown(bad_ind));
    let bad_rec = b2.irec(0, &[l1()]);
    let bad_sig = b2.sort(l1());
    b2.out(Role::Yong, 0, bad_sig, Body::Shown(bad_rec));
    let mut st2 = St::new(WenLiLaw);
    let err = st2.commit(Delta::Ning(b2.close()), &mut Fuel::new(200_000));
    assert!(
        matches!(err, Err(CommitError::Law(Rejection { error: LiError::LevelArity { expected: 0, found: 1 }, .. }))),
        "expected unindexed non-Prop field to block large elim, got {err:?}"
    );
}

#[test]
fn lam_check_still_rejects_mismatched_domain_under_symmetric_eta_conv() {
    let mut b = B::new();
    let prop = b.prop();
    let type0 = b.sort(l1());
    let v0 = b.v(0);
    // Checked against `Prop → Prop`, `λ (x : Type 0). x` must still fail TypeMismatch.
    let sig = b.pi(prop, prop);
    let bad_lam = b.lam(type0, v0);
    b.out(Role::Yong, 0, sig, Body::Shown(bad_lam));
    let mut st = St::new(WenLiLaw);
    let err = st.commit(Delta::Ning(b.close()), &mut Fuel::new(200_000));
    assert!(
        matches!(err, Err(CommitError::Law(Rejection { error: LiError::TypeMismatch, .. }))),
        "check_ must reject mismatched lambda domain, got {err:?}"
    );
}
