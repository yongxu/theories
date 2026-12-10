//! Gates of the independent referee (证): a hand-built tower admitted by
//! `WenLiLaw` is re-checked by the frozen `daoli-kernel-v2` and exported to
//! Lean 4; every non-理 or malformed cone is refused.
//!
//! The tower builders follow `daoli-wen-li/tests/li_gates.rs` (units built node
//! by node with `Yun::<Xing>` and admitted through `Store::new(WenLiLaw)`).

use std::collections::{BTreeMap, BTreeSet};

use daoli_kernel_v2::{
    encode_dcert_v2, encode_goal_v2, verify_dcert_v2, verify_dcert_v2_against_goal, CertBundleV2,
    ConstId, DeclInputV2, GoalFrameV2, KernelBudget, Term,
};
use daoli_wen_li::{Level, WenLiLaw, Xing};
use daoli_wen_referee::*;
use daoli_wen_ti::*;

const FUEL: u64 = 500_000_000;

type St = Store<Xing, WenLiLaw>;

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
    fn ind(&mut self, tag: u16, num_params: u16, arity: Local, ctors: &[Local]) -> Local {
        self.n(Xing::Ind { tag, num_params, arity, ctor_tys: ctors.into() })
    }
    fn selfi(&mut self) -> Local {
        self.n(Xing::SelfInd)
    }
    fn import(&mut self, face: FaceId, item: u16) -> ImportIdx {
        self.y.add_import(face, ItemIdx(item))
    }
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

fn commit(st: &mut St, c: CandidateZi<Xing>) -> FaceId {
    st.commit(Delta::Ning(c), &mut Fuel::new(FUEL)).expect("commit").face
}

// ---------------------------------------------------------------- Unit 1: 逻辑 (Logic)

const TRUE: u16 = 1;
const EQ: u16 = 2;
const AND: u16 = 4;
const SIGMA: u16 = 5;
const FST: u16 = 6;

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
    // 3 eq_symm.{u} : Π A (a b : A), Eq A a b → Eq A b a   (hidden proof by Eq.rec).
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

// ---------------------------------------------------------------- Unit 2: 数 (Nat)

const NAT: u16 = 0;
const ADD: u16 = 1;
const DLE: u16 = 2;
const LE_REFL: u16 = 4;
const LE_TRANS: u16 = 5;
const LE_SUCC_SUCC: u16 = 6;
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

    // 1 add n m := Nat.rec.{1} (λ _. Nat) n (λ k ih. succ ih) m.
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

// ---------------------------------------------------------------- Unit 3: 量 (OrderedScale)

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

    // 1 refl_of.{u} : Π S le add, OrderedScale S le add → Π x, le x x   (a *shown* law).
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

// ---------------------------------------------------------------- Unit 4: 数入量 (NatIsOrderedScale)

const NIS: u16 = 0;
const DIAG: u16 = 1;
const REFL_VIA_SCALE: u16 = 2;

/// 0 (Out, shown 律) `nat_is_ordered_scale`, 1 (In, shown 用) `diag`,
/// 2 (Out, hidden 律) `refl_via_scale`, whose hidden proof cites the `In` helper.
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

    // 1 (In) diag : Nat → Prop := λ x. DLe x x.
    let prop = b.prop();
    let nprop = b.pi(n, prop);
    let dxx = b.apps(dle, &[v0, v0]);
    let diag_b = b.lam(n, dxx);
    let diag = b.inner(Role::Yong, 0, nprop, Body::Shown(diag_b));
    assert_eq!(diag, ItemIdx(DIAG));
    let diag = b.iref(diag.0, &[]);

    // 2 refl_via_scale : Π x, Eq.{0} (DLe x x) (refl_of Nat DLe add nis x) (le_refl x)
    //   := λ x. Eq.refl.{0} (diag x) (le_refl x)   (δ through diag, refl_of and nis; ι).
    let nis = b.iref(NIS, &[]);
    let eq0 = b.ext(i_eq, &[l0()]);
    let rof = b.ext(i_rof, &[l0()]);
    let lhs = b.apps(rof, &[n, dle, add, nis, v0]);
    let rhs = b.app(refl, v0);
    let st = b.apps(eq0, &[dxx, lhs, rhs]);
    let sig = b.pi(n, st);
    let refl0 = b.ector(i_eq, 0, &[l0()]);
    let dgx = b.app(diag, v0);
    let r = b.apps(refl0, &[dgx, rhs]);
    let pf = b.lam(n, r);
    let i = b.out(Role::Lv, 0, sig, Body::Hidden(pf));
    assert_eq!(i, ItemIdx(REFL_VIA_SCALE));
    b.close()
}

struct Tower {
    st: St,
    logic: FaceId,
    nat: FaceId,
    scale: FaceId,
    nis: FaceId,
}

fn tower() -> Tower {
    let mut st = St::new(WenLiLaw);
    let logic = commit(&mut st, logic());
    let nat = commit(&mut st, nat(logic));
    let scale = commit(&mut st, scale());
    let nis = commit(&mut st, nat_is_scale(logic, nat, scale));
    Tower { st, logic, nat, scale, nis }
}

fn tower_names(t: &Tower) -> SymbolNames {
    let mut n = SymbolNames::new();
    let units: [(FaceId, &[&str]); 4] = [
        (t.logic, &["WFalse", "WTrue", "WEq", "eq_symm", "WAnd", "WSigma", "fst", "fst_mk"]),
        (
            t.nat,
            &[
                "WNat", "add", "DLe", "add_zero_right", "le_refl", "le_trans", "le_succ_succ",
                "add_le_add_right", "add_le_add_left", "add_le_add",
            ],
        ),
        (t.scale, &["OrderedScale", "refl_of"]),
        (t.nis, &["nat_is_ordered_scale", "diag", "refl_via_scale"]),
    ];
    for (face, names) in units {
        for (i, s) in names.iter().enumerate() {
            n.set_item(face, ItemIdx(i as u16), s);
        }
    }
    n.set_ctor(t.logic, ItemIdx(TRUE), 0, "intro")
        .set_ctor(t.logic, ItemIdx(EQ), 0, "refl")
        .set_ctor(t.logic, ItemIdx(AND), 0, "intro")
        .set_ctor(t.logic, ItemIdx(SIGMA), 0, "mk")
        .set_ctor(t.nat, ItemIdx(NAT), 0, "zero")
        .set_ctor(t.nat, ItemIdx(NAT), 1, "succ")
        .set_ctor(t.nat, ItemIdx(DLE), 0, "refl")
        .set_ctor(t.nat, ItemIdx(DLE), 1, "step")
        .set_ctor(t.scale, ItemIdx(OS), 0, "mk");
    n
}

// ---------------------------------------------------------------- helpers

fn decl_id(d: &DeclInputV2) -> ConstId {
    match d {
        DeclInputV2::Def { id, .. } | DeclInputV2::Theorem { id, .. } => *id,
        DeclInputV2::Inductive(i) => i.id,
        other => panic!("the referee emitted a forbidden declaration: {other:?}"),
    }
}

fn decl_of(lin: &Linearization, id: ConstId) -> &DeclInputV2 {
    lin.decls.iter().find(|d| decl_id(d) == id).expect("decl")
}

/// Tree size and number of `Let` nodes of a term (iterative).
fn term_stats(t: &Term) -> (u64, u64) {
    let (mut size, mut lets) = (0u64, 0u64);
    let mut st = vec![t];
    while let Some(x) = st.pop() {
        size += 1;
        match x {
            Term::Pi { dom, cod, .. } => st.extend([dom.as_ref(), cod.as_ref()]),
            Term::Lam { dom, body, .. } => st.extend([dom.as_ref(), body.as_ref()]),
            Term::App(f, a) => st.extend([f.as_ref(), a.as_ref()]),
            Term::Let { dom, val, body } => {
                lets += 1;
                st.extend([dom.as_ref(), val.as_ref(), body.as_ref()]);
            }
            Term::Quote { inner, .. } => st.push(inner.as_ref()),
            Term::Sort(_) | Term::Var(_) | Term::Const(..) => {}
        }
    }
    (size, lets)
}

fn first_code_line(lean: &str) -> &str {
    lean.lines().map(str::trim).find(|l| !l.is_empty() && !l.starts_with("--")).expect("code line")
}

/// Every `def` / `theorem` / `inductive` name, checked valid and unique.
fn declared_names(lean: &str) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    for line in lean.lines() {
        for kw in ["def ", "theorem ", "inductive "] {
            if let Some(rest) = line.strip_prefix(kw) {
                let name: String = rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
                assert!(is_lean_ident(&name), "invalid Lean name {name:?}");
                assert!(seen.insert(name.clone()), "duplicate Lean name {name:?}");
            }
        }
    }
    seen
}

// ---------------------------------------------------------------- 1. linearization

#[test]
fn tower_linearizes_dependencies_first_with_every_item() {
    let t = tower();
    let names = tower_names(&t);
    let lin = linearize(&t.st.view(), &[t.nis], Some(&names)).expect("linearize");

    // Strict topological order of units.
    assert_eq!(lin.units.len(), 4);
    let pos = |f: FaceId| lin.units.iter().position(|x| *x == f).expect("unit");
    assert!(pos(t.logic) < pos(t.nat));
    assert!(pos(t.nat) < pos(t.nis) && pos(t.scale) < pos(t.nis));
    assert_eq!(pos(t.nis), 3);

    // Every item 0 .. n of every unit, Out and In, in order, with increasing ids.
    assert_eq!(lin.items.len(), 8 + 10 + 2 + 3);
    let mut last = 0;
    for &f in &lin.units {
        let n = t.st.get(f).expect("zi").items().len();
        for i in 0..n {
            let c = lin.consts(f, ItemIdx(i as u16)).expect("consts");
            assert!(c.id > last, "ids increase");
            last = c.id;
            for &k in c.ctors.iter().chain(c.rec.iter()) {
                assert!(k == last + 1, "constructors then recursor follow their inductive");
                last = k;
            }
        }
    }
    let ids: Vec<ConstId> = lin.decls.iter().map(decl_id).collect();
    assert!(ids.windows(2).all(|w| w[0] < w[1]), "declarations in id order");

    // Kinds: shown ↦ transparent Def, hidden 律 ↦ Theorem, Ind ↦ Inductive.
    let kind = |f, i: u16| lin.consts(f, ItemIdx(i)).expect("consts").kind;
    assert_eq!(kind(t.nat, NAT), ItemKind::Inductive { shown: true });
    assert_eq!(kind(t.nat, ADD), ItemKind::Def { transparent: true });
    assert_eq!(kind(t.nat, LE_SUCC_SUCC), ItemKind::Theorem);
    assert_eq!(kind(t.scale, REFL_OF), ItemKind::Def { transparent: true });
    assert_eq!(kind(t.nis, NIS), ItemKind::Def { transparent: true });
    assert_eq!(kind(t.nis, DIAG), ItemKind::Def { transparent: true });
    assert_eq!(kind(t.nis, REFL_VIA_SCALE), ItemKind::Theorem);
    assert_eq!(lin.consts(t.nat, ItemIdx(LE_SUCC_SUCC)).unwrap().reach, Reach::In);
    assert_eq!(lin.consts(t.nis, ItemIdx(DIAG)).unwrap().reach, Reach::In);

    // The hidden proof resolves the In helper to its exact ConstId.
    let diag = lin.const_id(t.nis, ItemIdx(DIAG)).unwrap();
    let rvs = lin.const_id(t.nis, ItemIdx(REFL_VIA_SCALE)).unwrap();
    match decl_of(&lin, rvs) {
        DeclInputV2::Theorem { proof, .. } => {
            assert!(proof.mentions_const(diag, &mut KernelBudget::default()).unwrap());
        }
        other => panic!("refl_via_scale is a theorem, got {other:?}"),
    }

    // Constructors and recursors are named under their inductive.
    let eq = lin.const_id(t.logic, ItemIdx(EQ)).unwrap();
    match decl_of(&lin, eq) {
        DeclInputV2::Inductive(i) => {
            assert_eq!(i.name, "WEq");
            assert_eq!(i.ctors[0].name, "WEq.refl");
            assert_eq!(i.rec_name, "WEq.rec");
            assert_eq!(i.level_params, 1);
            assert_eq!(i.num_params, 2);
            // SelfInd ↦ Const(WEq, [u0]) in the constructor's return type.
            assert!(i.ctors[0].ty.mentions_const(eq, &mut KernelBudget::default()).unwrap());
        }
        other => panic!("Eq is an inductive, got {other:?}"),
    }
}

// ---------------------------------------------------------------- 2. kernel parity

#[test]
fn referee_verifies_tower_target_with_frozen_kernel() {
    let t = tower();
    let names = tower_names(&t);
    let v = referee_verify_zi(&t.st.view(), t.nis, ItemIdx(REFL_VIA_SCALE), Some(&names)).expect("referee");

    assert_eq!(v.face, t.nis);
    assert_eq!(v.item, ItemIdx(REFL_VIA_SCALE));
    assert_eq!(Some(v.root_id), v.linear.const_id(t.nis, ItemIdx(REFL_VIA_SCALE)));
    assert_eq!(v.verified.root_id, v.root_id);
    assert_eq!(v.root_name, "refl_via_scale");
    assert!(v.verified.root_taint.is_pure_s1());
    assert!(!v.verified.uses_host_analysis);
    assert_eq!(v.verified.env.get(v.root_id).unwrap().name, "refl_via_scale");
    let consts: usize = v.linear.items.values().map(|c| 1 + c.ctors.len() + c.rec.iter().count()).sum();
    assert_eq!(v.verified.env.len(), consts, "every item, constructor and recursor admitted");

    // The same check through the kernel's public API, independently of the referee.
    let mut budget = generous_budget();
    let bundle = CertBundleV2 { root_id: v.root_id, decls: v.linear.decls.clone() };
    let bytes = encode_dcert_v2(&bundle, &mut budget).expect("encode");
    assert_eq!(bytes, v.cert_bytes);
    let again = verify_dcert_v2_against_goal(&bytes, &v.goal, &mut budget).expect("verify");
    assert_eq!(again.root_id, v.root_id);
    assert_eq!(again.sha256, v.verified.sha256);
    let goal_bytes = encode_goal_v2(&v.goal, &mut budget).expect("goal");
    assert_eq!(verify_dcert_v2(&bytes, &goal_bytes, &mut budget).expect("verify bytes").root_id, v.root_id);

    // A goal stating something else is refused.
    let other = face_goal(&t.st.view(), &v.linear, t.nis, ItemIdx(NIS)).expect("goal");
    let wrong = GoalFrameV2 { expected_ty: other.expected_ty, ..v.goal.clone() };
    assert!(verify_dcert_v2_against_goal(&bytes, &wrong, &mut budget).is_err());
}

#[test]
fn shown_laws_must_stay_transparent_for_parity() {
    // kernel-v2 never unfolds a Theorem; WenLiLaw unfolds every shown item. Turning the
    // shown law `refl_of` into a Theorem (the literal "Lv ↦ Theorem" mapping) breaks the
    // δι computation `refl_via_scale` rests on, so the kernel refuses the certificate.
    let t = tower();
    let v = referee_verify_zi(&t.st, t.nis, ItemIdx(REFL_VIA_SCALE), None).expect("referee");
    let rof = v.linear.const_id(t.scale, ItemIdx(REFL_OF)).unwrap();
    let decls = v
        .linear
        .decls
        .iter()
        .cloned()
        .map(|d| match d {
            DeclInputV2::Def { id, name, level_params, level_constraints, taint, precond, stratum, ty, val, .. }
                if id == rof =>
            {
                DeclInputV2::Theorem { id, name, level_params, level_constraints, taint, precond, stratum, ty, proof: val }
            }
            d => d,
        })
        .collect();
    let mut budget = generous_budget();
    let bytes = encode_dcert_v2(&CertBundleV2 { root_id: v.root_id, decls }, &mut budget).expect("encode");
    assert!(verify_dcert_v2_against_goal(&bytes, &v.goal, &mut budget).is_err());
}

#[test]
fn cone_verifies_every_out_item_of_every_target() {
    let t = tower();
    let names = tower_names(&t);
    let cone = verify_unit_cone(&t.st.view(), &[t.logic, t.nat, t.scale, t.nis], Some(&names)).expect("cone");
    // Out items: Logic 8, Nat 7 (three In), Scale 2, NatIsOrderedScale 2 (one In).
    assert_eq!(cone.goals.len(), 8 + 7 + 2 + 2);
    assert_eq!(Some(cone.root_id), cone.linear.const_id(t.nis, ItemIdx(REFL_VIA_SCALE)));
    assert_eq!(cone.verified.root_id, cone.root_id);
    let got: BTreeSet<&str> = cone.goals.iter().map(|g| g.name.as_str()).collect();
    for want in ["WEq", "eq_symm", "fst_mk", "WNat", "add_le_add", "refl_of", "nat_is_ordered_scale"] {
        assert!(got.contains(want), "{want} verified");
    }
    for g in &cone.goals {
        assert_eq!(Some(g.id), cone.linear.const_id(g.face, g.item));
        assert_eq!(cone.linear.consts(g.face, g.item).unwrap().reach, Reach::Out);
    }
    let lean = cone.export_lean4(t.nat, ItemIdx(ADD_LE_ADD)).expect("export");
    assert!(lean.contains("theorem add_le_add "));
    assert!(lean.contains("theorem add_le_add_right "), "In helpers travel with the proof");
}

// ---------------------------------------------------------------- 3. Lean 4 export

#[test]
fn lean_export_is_import_init_and_axiom_free() {
    let t = tower();
    let names = tower_names(&t);
    let v = referee_verify_zi(&t.st.view(), t.nis, ItemIdx(REFL_VIA_SCALE), Some(&names)).expect("referee");
    let lean = v.export_lean4().expect("export");

    assert!(lean.starts_with("import Init\n"), "header: {}", &lean[..lean.len().min(80)]);
    assert_eq!(first_code_line(&lean), "import Init");
    assert_eq!(lean.matches("import ").count(), 1);
    assert!(!lean.contains("sorry"));
    assert!(!lean.contains("axiom "));
    for want in [
        "inductive WNat",
        "inductive WEq.{u0}",
        "inductive OrderedScale.{u0}",
        "def add ",
        "def diag ",
        "def refl_of.{u0} ",
        "def nat_is_ordered_scale ",
        "theorem le_succ_succ ",
        "theorem refl_via_scale ",
        "@WNat.succ",
        "@OrderedScale.rec",
    ] {
        assert!(lean.contains(want), "missing {want:?}");
    }
    let declared = declared_names(&lean);
    assert!(declared.contains("refl_via_scale") && declared.contains("diag"));
}

#[test]
fn synthetic_names_without_a_symbol_map() {
    let t = tower();
    let v = referee_verify_zi(&t.st, t.nat, ItemIdx(ADD_LE_ADD), None).expect("referee");
    let want = synthetic_item_name(t.nat, ItemIdx(ADD_LE_ADD));
    assert_eq!(v.root_name, want);
    assert!(want.starts_with("w_f") && want.ends_with("_i9") && want.len() == 3 + 16 + 3);
    assert!(is_lean_ident(&want));
    let nat_ind = v.linear.consts(t.nat, ItemIdx(NAT)).unwrap();
    match decl_of(&v.linear, nat_ind.id) {
        DeclInputV2::Inductive(i) => {
            assert_eq!(i.ctors[1].name, format!("{}.c1", nat_ind.name));
            assert_eq!(i.rec_name, format!("{}.rec", nat_ind.name));
        }
        other => panic!("Nat is an inductive, got {other:?}"),
    }
    let lean = v.export_lean4().expect("export");
    assert!(lean.starts_with("import Init\n"));
    assert!(lean.contains(&format!("theorem {want} ")));
    let declared = declared_names(&lean);
    assert!(declared.iter().all(|n| n.starts_with("w_f")), "{declared:?}");
}

// ---------------------------------------------------------------- 4. Let sharing

/// `chain : Prop → Prop := λ P. let a₁ : Prop := P → P in let a₂ : Prop := a₁ → a₁ in … aₙ`.
/// Every `Let` shares the one `Pi { Var 0, Var 1 }` node; substituted, aₙ has 2ⁿ⁺¹ − 1 nodes.
fn let_chain(n: usize) -> CandidateZi<Xing> {
    let mut b = B::new();
    let (v0, v1) = (b.v(0), b.v(1));
    let prop = b.prop();
    let arrow = b.pi(v0, v1);
    let mut body = v0;
    for _ in 0..n {
        body = b.let_(prop, arrow, body);
    }
    let lam = b.lam(prop, body);
    let sig = b.pi(prop, prop);
    b.out(Role::Yong, 0, sig, Body::Shown(lam));
    b.close()
}

#[test]
fn let_diamond_keeps_sharing() {
    const N: u64 = 64;
    let mut st = St::new(WenLiLaw);
    let f = commit(&mut st, let_chain(N as usize));
    let mut names = SymbolNames::new();
    names.set_item(f, ItemIdx(0), "chain");
    let v = referee_verify_zi(&st, f, ItemIdx(0), Some(&names)).expect("referee");

    let val = match &v.linear.decls[..] {
        [DeclInputV2::Def { val, transparent: true, .. }] => val,
        other => panic!("one transparent Def, got {other:?}"),
    };
    let (size, lets) = term_stats(val);
    assert_eq!(lets, N, "every Xing::Let is a Term::Let");
    // Lam + its domain + N × (Let + Sort + Pi + Var + Var) + the innermost Var.
    assert_eq!(size, 2 + 5 * N + 1, "O(depth), not 2^N");
    assert_eq!(v.linear.total_size, size + 3, "plus the 3-node signature");

    let lean = v.export_lean4().expect("export");
    assert_eq!(lean.matches("(let x").count() as u64, N);
}

/// `big : Type := Tₙ` with `Tₖ₊₁ = Tₖ → Tₖ` sharing one node per level (no `Let`):
/// the DAG has n + 1 nodes, the tree 2ⁿ⁺¹ − 1. The size bound sees it before building.
fn pi_tower(n: usize) -> CandidateZi<Xing> {
    let mut b = B::new();
    let mut t = b.prop();
    for _ in 0..n {
        t = b.pi(t, t);
    }
    let ty = b.ty();
    b.out(Role::Ti, 0, ty, Body::Shown(t));
    b.close()
}

#[test]
fn unshared_dag_blowup_is_bounded() {
    let mut st = St::new(WenLiLaw);
    let f = commit(&mut st, pi_tower(12));
    let lin = linearize(&st, &[f], None).expect("within the default bound");
    assert_eq!(lin.total_size, (1 << 13) - 1 + 1);
    let tight = Limits { max_term_size: 4_000, ..Limits::default() };
    assert_eq!(
        linearize_with(&st, &[f], None, &tight).unwrap_err(),
        RefereeError::TermTooLarge { face: f, item: ItemIdx(0), size: (1 << 13) - 1 }
    );
}

// ---------------------------------------------------------------- 5. fail closed

/// 0 (理) `idp : Π P : Prop, P → P := λ P h. h`; 1 the same law under `wall`.
fn walled_unit(wall: Wall) -> CandidateZi<Xing> {
    let mut b = B::new();
    let (v0, v1) = (b.v(0), b.v(1));
    let prop = b.prop();
    let pp = b.pi(v0, v1);
    let sig = b.pi(prop, pp);
    let id = b.lam(v0, v0);
    let pf = b.lam(prop, id);
    b.out(Role::Lv, 0, sig, Body::Shown(pf));
    b.item(Role::Lv, Reach::Out, wall, 0, sig, Body::Shown(pf));
    b.close()
}

/// A pure 理 unit importing only the pure item 0 of `dep`.
fn user_unit(dep: FaceId) -> CandidateZi<Xing> {
    let mut b = B::new();
    let (v0, v1) = (b.v(0), b.v(1));
    let prop = b.prop();
    let pp = b.pi(v0, v1);
    let sig = b.pi(prop, pp);
    let k = b.import(dep, 0);
    let e = b.ext(k, &[]);
    b.out(Role::Lv, 0, sig, Body::Shown(e));
    b.close()
}

#[test]
fn non_li_walls_are_refused_directly_and_transitively() {
    let mut st = St::new(WenLiLaw);
    for wall in [Wall::YAN, Wall::YUAN, Wall::GUI, Wall::YUN] {
        let u = commit(&mut st, walled_unit(wall));
        let want = RefereeError::NotPureLi { face: u, item: ItemIdx(1), wall };
        assert_eq!(referee_verify_zi(&st, u, ItemIdx(0), None).unwrap_err(), want);
        // The importer is pure 理 and imports only a pure item, yet its cone is not.
        let x = commit(&mut st, user_unit(u));
        assert_eq!(referee_verify_zi(&st, x, ItemIdx(0), None).unwrap_err(), want);
    }
}

/// `loop : Nat → Nat := fix self. λ n. self n`, under `wall`.
fn fix_unit(nat: FaceId, wall: Wall) -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1] = [0, 1].map(|i| b.v(i));
    let k = b.import(nat, NAT);
    let n = b.ext(k, &[]);
    let nn = b.pi(n, n);
    let call = b.app(v1, v0);
    let l = b.lam(n, call);
    let fx = b.n(Xing::Fix { ty: nn, body: l });
    b.item(Role::Yong, Reach::Out, wall, 0, nn, Body::Shown(fx));
    b.close()
}

#[test]
fn yun_fix_is_refused() {
    let mut st = St::new(WenLiLaw);
    let lf = commit(&mut st, logic());
    let nf = commit(&mut st, nat(lf));
    let f = commit(&mut st, fix_unit(nf, Wall::YUN));
    match referee_verify_zi(&st, f, ItemIdx(0), None) {
        Err(RefereeError::FixForbidden { face, .. }) => assert_eq!(face, f),
        other => panic!("expected FixForbidden, got {other:?}"),
    }
    assert!(matches!(linearize(&st, &[f], None), Err(RefereeError::FixForbidden { .. })));
}

#[test]
fn posited_body_is_refused() {
    let mut st = St::new(WenLiLaw);
    let mut b = B::new();
    let (v0, v1) = (b.v(0), b.v(1));
    let prop = b.prop();
    let pp = b.pi(v0, v1);
    let sig = b.pi(prop, pp);
    b.item(Role::Lv, Reach::Out, Wall::YAN, 0, sig, Body::Posited);
    let f = commit(&mut st, b.close());
    assert_eq!(
        referee_verify_zi(&st, f, ItemIdx(0), None).unwrap_err(),
        RefereeError::PositedBody { face: f, item: ItemIdx(0) }
    );
}

#[test]
fn missing_transitive_dependency_is_refused() {
    let t = tower();
    let mirror = |skip: Option<FaceId>| -> BTreeMap<FaceId, Zi<Xing>> {
        [t.logic, t.nat, t.scale, t.nis]
            .into_iter()
            .filter(|f| Some(*f) != skip)
            .map(|f| (f, t.st.get(f).expect("zi").clone()))
            .collect()
    };
    // A complete mirror verifies like the store itself.
    let full = mirror(None);
    referee_verify_zi(&full, t.nis, ItemIdx(REFL_VIA_SCALE), None).expect("complete mirror");
    // Logic is only reached through imports.
    let partial = mirror(Some(t.logic));
    assert_eq!(
        referee_verify_zi(&partial, t.nis, ItemIdx(REFL_VIA_SCALE), None).unwrap_err(),
        RefereeError::MissingFace(t.logic)
    );
    assert_eq!(linearize(&partial, &[t.logic], None).unwrap_err(), RefereeError::MissingFace(t.logic));
}

#[test]
fn limits_targets_and_names_fail_closed() {
    let t = tower();
    let view = t.st.view();
    let lim = |l: Limits| linearize_with(&view, &[t.nis], None, &l).unwrap_err();
    let d = Limits::default();
    assert_eq!(lim(Limits { max_units: 2, ..d }), RefereeError::TooManyUnits { limit: 2 });
    assert_eq!(lim(Limits { max_consts: 4, ..d }), RefereeError::TooManyConsts { limit: 4 });
    assert!(matches!(lim(Limits { max_term_depth: 3, ..d }), RefereeError::TermTooDeep { .. }));
    assert!(matches!(lim(Limits { max_term_size: 3, ..d }), RefereeError::TermTooLarge { .. }));
    assert!(matches!(lim(Limits { max_total_size: 10, ..d }), RefereeError::CertTooLarge { .. }));

    assert_eq!(linearize(&view, &[], None).unwrap_err(), RefereeError::EmptyTargets);
    assert_eq!(
        referee_verify_zi(&view, t.nat, ItemIdx(LE_SUCC_SUCC), None).unwrap_err(),
        RefereeError::TargetNotOut { face: t.nat, item: ItemIdx(LE_SUCC_SUCC) }
    );
    assert_eq!(
        referee_verify_zi(&view, t.nat, ItemIdx(99), None).unwrap_err(),
        RefereeError::TargetItemMissing { face: t.nat, item: ItemIdx(99) }
    );

    let named = |f: &dyn Fn(&mut SymbolNames)| {
        let mut n = SymbolNames::new();
        f(&mut n);
        linearize(&view, &[t.logic], Some(&n)).unwrap_err()
    };
    for bad in ["theorem", "x0", "u3", "9lives", "_hidden", "Nat.add", "émoji"] {
        assert_eq!(
            named(&|n: &mut SymbolNames| {
                n.set_item(t.logic, ItemIdx(0), bad);
            }),
            RefereeError::InvalidName(bad.into())
        );
    }
    assert_eq!(
        named(&|n: &mut SymbolNames| {
            n.set_item(t.logic, ItemIdx(0), "dup").set_item(t.logic, ItemIdx(1), "dup");
        }),
        RefereeError::DuplicateName("dup".into())
    );
    assert_eq!(
        named(&|n: &mut SymbolNames| {
            n.set_ctor(t.logic, ItemIdx(TRUE), 0, "rec");
        }),
        RefereeError::InvalidName("rec".into())
    );
}
