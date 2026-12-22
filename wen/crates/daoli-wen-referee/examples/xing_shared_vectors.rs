//! Shared neutral-AST cross-kernel parity vector generator & Rust checker.
//!
//! Emits 36 deterministic JSON vectors covering:
//! - `Sort` levels & `imax` impredicativity
//! - `Pi`, `Lam`, `App`, `Var`, universe-polymorphic `Const`, and β/δ reduction
//! - Transparent local `Let` (`Ctx::define`) inside dependent types & ζ-reduction
//! - `Ind`, `Ctor`, `Rec` & ι-reduction (non-recursive `Bool`, recursive `Nat`, `Or0 : Prop`)
//! - 4-bit `WallMask` & `Fix` strictly gated on `运` (`Wall::YUN`)
//! - Negative ill-typed, unbound, wall-violation, non-positive, and Prop large-elim cases
//!
//! Runs every vector through `daoli-wen-li::WenLiLaw` AND (for every accepted
//! pure-`理` vector and every accepted non-`理` vector) through the independent
//! referee `daoli-wen-referee` / frozen `daoli-kernel-v2`.
//!
//! Run with:
//! `cargo run --quiet --manifest-path wen/Cargo.toml -p daoli-wen-referee --example xing_shared_vectors`

use daoli_wen_li::{Level, Rejection, WenLiLaw, Xing};
use daoli_wen_referee::verify_unit_cone;
use daoli_wen_ti::{
    Body, CandidateZi, CommitError, Delta, FaceId, Fuel, ImportIdx, ItemIdx, ItemMeta, Law, Local,
    Reach, Role, Store, Wall, Yun,
};

const FUEL: u64 = 500_000_000;
const LEAN_FUEL: u32 = 64;

const TAG_BOOL: u32 = 1;
const TAG_NAT: u32 = 2;
const TAG_OR0: u32 = 3;
const TAG_EQ: u32 = 99;

const CID_POLY_ID: u32 = 0;
const CID_FLIP: u32 = 1;
const CID_ADD: u32 = 2;
const CID_YAN_NAT: u32 = 3;

type St = Store<Xing, WenLiLaw>;

// ------------------------------------------------------------------ neutral AST

#[derive(Clone, Debug)]
enum NLvl {
    Zero,
    Param(u32),
    Succ(Box<NLvl>),
    Max(Box<NLvl>, Box<NLvl>),
    Imax(Box<NLvl>, Box<NLvl>),
}

impl NLvl {
    fn z() -> Self {
        NLvl::Zero
    }
    fn p(i: u32) -> Self {
        NLvl::Param(i)
    }
    fn s(self) -> Self {
        NLvl::Succ(Box::new(self))
    }
    fn one() -> Self {
        Self::z().s()
    }
    fn two() -> Self {
        Self::one().s()
    }
    fn max(a: Self, b: Self) -> Self {
        NLvl::Max(Box::new(a), Box::new(b))
    }
    fn imax(a: Self, b: Self) -> Self {
        NLvl::Imax(Box::new(a), Box::new(b))
    }
    fn to_li(&self) -> Level {
        match self {
            NLvl::Zero => Level::Zero,
            NLvl::Param(i) => Level::Param(*i as u16),
            NLvl::Succ(a) => Level::succ(a.to_li()),
            NLvl::Max(a, b) => Level::max(a.to_li(), b.to_li()),
            NLvl::Imax(a, b) => Level::imax(a.to_li(), b.to_li()),
        }
    }
    fn to_json(&self) -> String {
        match self {
            NLvl::Zero => "{\"k\":\"zero\"}".to_string(),
            NLvl::Param(i) => format!("{{\"k\":\"param\",\"i\":{i}}}"),
            NLvl::Succ(a) => format!("{{\"k\":\"succ\",\"a\":{}}}", a.to_json()),
            NLvl::Max(a, b) => {
                format!("{{\"k\":\"max\",\"a\":{},\"b\":{}}}", a.to_json(), b.to_json())
            }
            NLvl::Imax(a, b) => {
                format!("{{\"k\":\"imax\",\"a\":{},\"b\":{}}}", a.to_json(), b.to_json())
            }
        }
    }
}

#[derive(Clone, Debug)]
enum NTm {
    Var(u32),
    Sort(NLvl),
    Const { id: u32, lvls: Vec<NLvl> },
    Ind { tag: u32, lvls: Vec<NLvl> },
    Pi { dom: Box<NTm>, cod: Box<NTm> },
    Lam { dom: Box<NTm>, body: Box<NTm> },
    App { fun: Box<NTm>, arg: Box<NTm> },
    Let { ty: Box<NTm>, val: Box<NTm>, body: Box<NTm> },
    Fix { ty: Box<NTm>, body: Box<NTm> },
    Ctor { tag: u32, ci: u32, lvls: Vec<NLvl>, args: Vec<NTm> },
    Rec { tag: u32, ml: NLvl, lvls: Vec<NLvl>, motive: Box<NTm>, minors: Vec<NTm>, major: Box<NTm> },
}

impl NTm {
    fn var(i: u32) -> Self {
        NTm::Var(i)
    }
    fn sort(l: NLvl) -> Self {
        NTm::Sort(l)
    }
    fn prop() -> Self {
        NTm::Sort(NLvl::z())
    }
    fn ty0() -> Self {
        NTm::Sort(NLvl::one())
    }
    fn c(id: u32, lvls: Vec<NLvl>) -> Self {
        NTm::Const { id, lvls }
    }
    fn ind(tag: u32) -> Self {
        NTm::Ind { tag, lvls: vec![] }
    }
    fn pi(dom: NTm, cod: NTm) -> Self {
        NTm::Pi { dom: Box::new(dom), cod: Box::new(cod) }
    }
    fn lam(dom: NTm, body: NTm) -> Self {
        NTm::Lam { dom: Box::new(dom), body: Box::new(body) }
    }
    fn app(fun: NTm, arg: NTm) -> Self {
        NTm::App { fun: Box::new(fun), arg: Box::new(arg) }
    }
    fn apps(mut f: NTm, args: Vec<NTm>) -> Self {
        for a in args {
            f = NTm::app(f, a);
        }
        f
    }
    fn let_(ty: NTm, val: NTm, body: NTm) -> Self {
        NTm::Let { ty: Box::new(ty), val: Box::new(val), body: Box::new(body) }
    }
    fn fix(ty: NTm, body: NTm) -> Self {
        NTm::Fix { ty: Box::new(ty), body: Box::new(body) }
    }
    fn ctor(tag: u32, ci: u32, args: Vec<NTm>) -> Self {
        NTm::Ctor { tag, ci, lvls: vec![], args }
    }
    fn rec(tag: u32, ml: NLvl, motive: NTm, minors: Vec<NTm>, major: NTm) -> Self {
        NTm::Rec { tag, ml, lvls: vec![], motive: Box::new(motive), minors, major: Box::new(major) }
    }
    fn to_json(&self) -> String {
        match self {
            NTm::Var(i) => format!("{{\"k\":\"var\",\"i\":{i}}}"),
            NTm::Sort(l) => format!("{{\"k\":\"sort\",\"l\":{}}}", l.to_json()),
            NTm::Const { id, lvls } => {
                format!("{{\"k\":\"const\",\"id\":{id},\"lvls\":[{}]}}", join_lvls(lvls))
            }
            NTm::Ind { tag, lvls } => {
                format!("{{\"k\":\"ind\",\"tag\":{tag},\"lvls\":[{}]}}", join_lvls(lvls))
            }
            NTm::Pi { dom, cod } => {
                format!("{{\"k\":\"pi\",\"dom\":{},\"cod\":{}}}", dom.to_json(), cod.to_json())
            }
            NTm::Lam { dom, body } => {
                format!("{{\"k\":\"lam\",\"dom\":{},\"body\":{}}}", dom.to_json(), body.to_json())
            }
            NTm::App { fun, arg } => {
                format!("{{\"k\":\"app\",\"fun\":{},\"arg\":{}}}", fun.to_json(), arg.to_json())
            }
            NTm::Let { ty, val, body } => format!(
                "{{\"k\":\"let\",\"ty\":{},\"val\":{},\"body\":{}}}",
                ty.to_json(),
                val.to_json(),
                body.to_json()
            ),
            NTm::Fix { ty, body } => {
                format!("{{\"k\":\"fix\",\"ty\":{},\"body\":{}}}", ty.to_json(), body.to_json())
            }
            NTm::Ctor { tag, ci, lvls, args } => format!(
                "{{\"k\":\"ctor\",\"tag\":{tag},\"ci\":{ci},\"lvls\":[{}],\"args\":[{}]}}",
                join_lvls(lvls),
                join_tms(args)
            ),
            NTm::Rec { tag, ml, lvls, motive, minors, major } => format!(
                "{{\"k\":\"rec\",\"tag\":{tag},\"ml\":{},\"lvls\":[{}],\"motive\":{},\"minors\":[{}],\"major\":{}}}",
                ml.to_json(),
                join_lvls(lvls),
                motive.to_json(),
                join_tms(minors),
                major.to_json()
            ),
        }
    }
}

#[derive(Clone, Debug)]
enum NCtxEntry {
    Bind(NTm),
    Defn(NTm, NTm),
}

impl NCtxEntry {
    fn to_json(&self) -> String {
        match self {
            NCtxEntry::Bind(ty) => format!("{{\"k\":\"bind\",\"ty\":{}}}", ty.to_json()),
            NCtxEntry::Defn(ty, val) => {
                format!("{{\"k\":\"defn\",\"ty\":{},\"val\":{}}}", ty.to_json(), val.to_json())
            }
        }
    }
}

#[derive(Clone, Debug)]
enum NField {
    NonRec(NTm, NLvl),
    DirectRec,
}

impl NField {
    fn to_json(&self) -> String {
        match self {
            NField::NonRec(ty, lvl) => {
                format!("{{\"k\":\"non_rec\",\"ty\":{},\"lvl\":{}}}", ty.to_json(), lvl.to_json())
            }
            NField::DirectRec => "{\"k\":\"direct_rec\"}".to_string(),
        }
    }
}

#[derive(Clone, Debug)]
struct NIndEntry {
    tag: u32,
    arity_lvl: NLvl,
    ctors: Vec<Vec<NField>>,
    large_elim: bool,
}

impl NIndEntry {
    fn to_json(&self) -> String {
        let cs = self
            .ctors
            .iter()
            .map(|fs| {
                let inner = fs.iter().map(NField::to_json).collect::<Vec<_>>().join(",");
                format!("[{inner}]")
            })
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "{{\"tag\":{},\"arity_lvl\":{},\"ctors\":[{cs}],\"large_elim\":{}}}",
            self.tag,
            self.arity_lvl.to_json(),
            self.large_elim
        )
    }
}

#[derive(Clone, Debug)]
struct NConstEntry {
    id: u32,
    arity: u32,
    ty: NTm,
    def: Option<NTm>,
    wall: u8,
}

impl NConstEntry {
    fn to_json(&self) -> String {
        let def_j = match &self.def {
            Some(d) => d.to_json(),
            None => "null".to_string(),
        };
        format!(
            "{{\"id\":{},\"arity\":{},\"ty\":{},\"def\":{def_j},\"wall\":{}}}",
            self.id,
            self.arity,
            self.ty.to_json(),
            self.wall
        )
    }
}

#[derive(Clone, Debug)]
enum NIndTy {
    Sort(NLvl),
    SelfInd,
    Base(u32),
    Pi(Box<NIndTy>, Box<NIndTy>),
}

impl NIndTy {
    fn to_json(&self) -> String {
        match self {
            NIndTy::Sort(l) => format!("{{\"k\":\"sort\",\"l\":{}}}", l.to_json()),
            NIndTy::SelfInd => "{\"k\":\"self_ind\"}".to_string(),
            NIndTy::Base(id) => format!("{{\"k\":\"base\",\"id\":{id}}}"),
            NIndTy::Pi(d, c) => {
                format!("{{\"k\":\"pi\",\"dom\":{},\"cod\":{}}}", d.to_json(), c.to_json())
            }
        }
    }
    fn lower_li(&self, b: &mut B, nat_imp: ImportIdx) -> Local {
        match self {
            NIndTy::Sort(l) => b.sort(l.to_li()),
            NIndTy::SelfInd => b.selfi(),
            NIndTy::Base(_) => b.ext(nat_imp, &[]),
            NIndTy::Pi(d, c) => {
                let dl = d.lower_li(b, nat_imp);
                let cl = c.lower_li(b, nat_imp);
                b.pi(dl, cl)
            }
        }
    }
}

fn join_lvls(ls: &[NLvl]) -> String {
    ls.iter().map(NLvl::to_json).collect::<Vec<_>>().join(",")
}

fn join_tms(ts: &[NTm]) -> String {
    ts.iter().map(NTm::to_json).collect::<Vec<_>>().join(",")
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

// ------------------------------------------------------------------ Rust store builder

struct B {
    y: Yun<Xing>,
}

impl B {
    fn new() -> Self {
        B { y: Yun::new() }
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
    fn v(&mut self, i: u32) -> Local {
        self.n(Xing::Var(i as u16))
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
    fn fix(&mut self, ty: Local, body: Local) -> Local {
        self.n(Xing::Fix { ty, body })
    }
    fn ind(&mut self, tag: u16, num_params: u16, arity: Local, ctors: &[Local]) -> Local {
        self.n(Xing::Ind { tag, num_params, arity, ctor_tys: ctors.into() })
    }
    fn selfi(&mut self) -> Local {
        self.n(Xing::SelfInd)
    }
    fn ext(&mut self, import: ImportIdx, ls: &[Level]) -> Local {
        self.n(Xing::Ext { import, levels: ls.into() })
    }
    fn ector(&mut self, import: ImportIdx, c: u16, ls: &[Level]) -> Local {
        self.n(Xing::ExtCtor { import, ctor_idx: c, levels: ls.into() })
    }
    fn erec(&mut self, import: ImportIdx, ls: &[Level]) -> Local {
        self.n(Xing::ExtRec { import, levels: ls.into() })
    }
    fn import(&mut self, face: FaceId, item: u16) -> ImportIdx {
        self.y.add_import(face, ItemIdx(item))
    }
    fn item(
        &mut self,
        role: Role,
        reach: Reach,
        wall: Wall,
        univ: u8,
        sig: Local,
        body: Body,
    ) -> ItemIdx {
        self.y.add_item(ItemMeta { sig, body, role, reach, wall, stratum: 0, univ_params: univ })
    }
    fn close(self) -> CandidateZi<Xing> {
        self.y.close(1, WenLiLaw::LAW_ID).expect("close")
    }
}

fn commit(st: &mut St, c: CandidateZi<Xing>) -> Result<FaceId, CommitError<Rejection>> {
    st.commit(Delta::Ning(c), &mut Fuel::new(FUEL)).map(|r| r.face)
}

#[derive(Clone, Copy)]
struct Fixture {
    bool_f: FaceId,
    nat_f: FaceId,
    or0_f: FaceId,
    eq_f: FaceId,
    poly_id_f: FaceId,
    flip_f: FaceId,
    add_f: FaceId,
    yan_nat_f: FaceId,
}

fn build_fixture() -> (St, Fixture) {
    let mut st = St::new(WenLiLaw);

    // Bool : Type 0 | false (0) | true (1)
    let bool_f = {
        let mut b = B::new();
        let ty = b.ty();
        let s = b.selfi();
        let bi = b.ind(TAG_BOOL as u16, 0, ty, &[s, s]);
        b.item(Role::Ti, Reach::Out, Wall::LI, 0, ty, Body::Shown(bi));
        commit(&mut st, b.close()).expect("Bool")
    };

    // Nat : Type 0 | zero (0) | succ (1) : Nat → Nat
    let nat_f = {
        let mut b = B::new();
        let ty = b.ty();
        let s = b.selfi();
        let succ_t = b.pi(s, s);
        let ni = b.ind(TAG_NAT as u16, 0, ty, &[s, succ_t]);
        b.item(Role::Ti, Reach::Out, Wall::LI, 0, ty, Body::Shown(ni));
        commit(&mut st, b.close()).expect("Nat")
    };

    // Or0 : Prop | inl (0) : Or0 | inr (1) : Or0   (2 ctors in Prop => largeElim = false)
    let or0_f = {
        let mut b = B::new();
        let prop = b.prop();
        let s = b.selfi();
        let oi = b.ind(TAG_OR0 as u16, 0, prop, &[s, s]);
        b.item(Role::Ti, Reach::Out, Wall::LI, 0, prop, Body::Shown(oi));
        commit(&mut st, b.close()).expect("Or0")
    };

    // Eq.{u} (A : Sort u) (a b : A) : Prop | refl : Eq.{u} A a a
    let eq_f = {
        let mut b = B::new();
        let su = b.sort(Level::Param(0));
        let prop = b.prop();
        let v0 = b.v(0);
        let v1 = b.v(1);
        let eq_ar = b.pis(&[su, v0, v1], prop);
        let s = b.selfi();
        let rr = b.apps(s, &[v1, v0, v0]);
        let refl = b.pis(&[su, v0], rr);
        let eqi = b.ind(TAG_EQ as u16, 2, eq_ar, &[refl]);
        b.item(Role::Ti, Reach::Out, Wall::LI, 1, eq_ar, Body::Shown(eqi));
        commit(&mut st, b.close()).expect("Eq")
    };

    // poly_id.{u} : Π (A : Sort u), A → A := λ A x, x
    let poly_id_f = {
        let mut b = B::new();
        let su = b.sort(Level::Param(0));
        let v0 = b.v(0);
        let v1 = b.v(1);
        let sig_inner = b.pi(v0, v1);
        let sig = b.pi(su, sig_inner);
        let body_inner = b.lam(v0, v0);
        let body = b.lam(su, body_inner);
        b.item(Role::Yong, Reach::Out, Wall::LI, 1, sig, Body::Shown(body));
        commit(&mut st, b.close()).expect("poly_id")
    };

    // flip : Bool → Bool := λ b, Bool.rec.{1} (λ _, Bool) true false b
    let flip_f = {
        let mut b = B::new();
        let kb = b.import(bool_f, 0);
        let bool_t = b.ext(kb, &[]);
        let bf = b.ector(kb, 0, &[]);
        let bt = b.ector(kb, 1, &[]);
        let brec = b.erec(kb, &[Level::one()]);
        let motive = b.lam(bool_t, bool_t);
        let v0 = b.v(0);
        let r = b.apps(brec, &[motive, bt, bf, v0]);
        let body = b.lam(bool_t, r);
        let sig = b.pi(bool_t, bool_t);
        b.item(Role::Yong, Reach::Out, Wall::LI, 0, sig, Body::Shown(body));
        commit(&mut st, b.close()).expect("flip")
    };

    // add : Nat → Nat → Nat := λ m n, Nat.rec.{1} (λ _, Nat) n (λ _ ih, succ ih) m
    let add_f = {
        let mut b = B::new();
        let kn = b.import(nat_f, 0);
        let nat_t = b.ext(kn, &[]);
        let succ = b.ector(kn, 1, &[]);
        let nrec = b.erec(kn, &[Level::one()]);
        let v0 = b.v(0);
        let v1 = b.v(1);
        let motive = b.lam(nat_t, nat_t);
        let s_ih = b.app(succ, v0);
        let step_in = b.lam(nat_t, s_ih);
        let step = b.lam(nat_t, step_in);
        let r = b.apps(nrec, &[motive, v0, step, v1]);
        let b1 = b.lam(nat_t, r);
        let body = b.lam(nat_t, b1);
        let s1 = b.pi(nat_t, nat_t);
        let sig = b.pi(nat_t, s1);
        b.item(Role::Yong, Reach::Out, Wall::LI, 0, sig, Body::Shown(body));
        commit(&mut st, b.close()).expect("add")
    };

    // yan_nat : Nat (Wall::YAN, Body::Posited)
    let yan_nat_f = {
        let mut b = B::new();
        let kn = b.import(nat_f, 0);
        let nat_t = b.ext(kn, &[]);
        b.item(Role::Ti, Reach::Out, Wall::YAN, 0, nat_t, Body::Posited);
        commit(&mut st, b.close()).expect("yan_nat")
    };

    (
        st,
        Fixture { bool_f, nat_f, or0_f, eq_f, poly_id_f, flip_f, add_f, yan_nat_f },
    )
}

#[derive(Clone, Copy)]
struct Imports {
    bool_i: ImportIdx,
    nat_i: ImportIdx,
    or0_i: ImportIdx,
    eq_i: ImportIdx,
    poly_id_i: ImportIdx,
    flip_i: ImportIdx,
    add_i: ImportIdx,
    yan_nat_i: ImportIdx,
}

impl Imports {
    fn from(b: &mut B, fx: &Fixture) -> Self {
        Imports {
            bool_i: b.import(fx.bool_f, 0),
            nat_i: b.import(fx.nat_f, 0),
            or0_i: b.import(fx.or0_f, 0),
            eq_i: b.import(fx.eq_f, 0),
            poly_id_i: b.import(fx.poly_id_f, 0),
            flip_i: b.import(fx.flip_f, 0),
            add_i: b.import(fx.add_f, 0),
            yan_nat_i: b.import(fx.yan_nat_f, 0),
        }
    }
}

fn lower_tm(tm: &NTm, b: &mut B, imp: &Imports) -> Local {
    match tm {
        NTm::Var(i) => b.v(*i),
        NTm::Sort(l) => b.sort(l.to_li()),
        NTm::Const { id, lvls } => {
            let ls: Vec<Level> = lvls.iter().map(NLvl::to_li).collect();
            let idx = match *id {
                CID_POLY_ID => imp.poly_id_i,
                CID_FLIP => imp.flip_i,
                CID_ADD => imp.add_i,
                CID_YAN_NAT => imp.yan_nat_i,
                other => panic!("unknown const id {other}"),
            };
            b.ext(idx, &ls)
        }
        NTm::Ind { tag, lvls } => {
            let ls: Vec<Level> = lvls.iter().map(NLvl::to_li).collect();
            let idx = match *tag {
                TAG_BOOL => imp.bool_i,
                TAG_NAT => imp.nat_i,
                TAG_OR0 => imp.or0_i,
                other => panic!("unknown ind tag {other}"),
            };
            b.ext(idx, &ls)
        }
        NTm::Pi { dom, cod } => {
            let d = lower_tm(dom, b, imp);
            let c = lower_tm(cod, b, imp);
            b.pi(d, c)
        }
        NTm::Lam { dom, body } => {
            let d = lower_tm(dom, b, imp);
            let bd = lower_tm(body, b, imp);
            b.lam(d, bd)
        }
        NTm::App { fun, arg } => {
            let f = lower_tm(fun, b, imp);
            let a = lower_tm(arg, b, imp);
            b.app(f, a)
        }
        NTm::Let { ty, val, body } => {
            let t = lower_tm(ty, b, imp);
            let v = lower_tm(val, b, imp);
            let bd = lower_tm(body, b, imp);
            b.let_(t, v, bd)
        }
        NTm::Fix { ty, body } => {
            let t = lower_tm(ty, b, imp);
            let bd = lower_tm(body, b, imp);
            b.fix(t, bd)
        }
        NTm::Ctor { tag, ci, lvls, args } => {
            let ls: Vec<Level> = lvls.iter().map(NLvl::to_li).collect();
            let idx = match *tag {
                TAG_BOOL => imp.bool_i,
                TAG_NAT => imp.nat_i,
                TAG_OR0 => imp.or0_i,
                other => panic!("unknown ind tag {other}"),
            };
            let mut head = b.ector(idx, *ci as u16, &ls);
            for a in args {
                let al = lower_tm(a, b, imp);
                head = b.app(head, al);
            }
            head
        }
        NTm::Rec { tag, ml, lvls, motive, minors, major } => {
            // In daoli-wen-li, small-elim inductives (large == false, e.g. Or0) omit
            // the motive level parameter when fixed at Prop (Zero). Passing a non-zero
            // `ml` tests large-elimination refusal on both kernels.
            let mut ls = if *tag == TAG_OR0 && matches!(ml, NLvl::Zero) {
                Vec::with_capacity(lvls.len())
            } else {
                vec![ml.to_li()]
            };
            for l in lvls {
                ls.push(l.to_li());
            }
            let idx = match *tag {
                TAG_BOOL => imp.bool_i,
                TAG_NAT => imp.nat_i,
                TAG_OR0 => imp.or0_i,
                other => panic!("unknown ind tag {other}"),
            };
            let mut head = b.erec(idx, &ls);
            let ml_node = lower_tm(motive, b, imp);
            head = b.app(head, ml_node);
            for m in minors {
                let m_node = lower_tm(m, b, imp);
                head = b.app(head, m_node);
            }
            let mj_node = lower_tm(major, b, imp);
            b.app(head, mj_node)
        }
    }
}

fn shift_ntm(tm: &NTm, d: i32, c: u32) -> NTm {
    match tm {
        NTm::Var(i) => {
            if *i >= c {
                NTm::Var((*i as i32 + d) as u32)
            } else {
                NTm::Var(*i)
            }
        }
        NTm::Sort(l) => NTm::Sort(l.clone()),
        NTm::Const { id, lvls } => NTm::Const { id: *id, lvls: lvls.clone() },
        NTm::Ind { tag, lvls } => NTm::Ind { tag: *tag, lvls: lvls.clone() },
        NTm::Pi { dom, cod } => {
            NTm::pi(shift_ntm(dom, d, c), shift_ntm(cod, d, c + 1))
        }
        NTm::Lam { dom, body } => {
            NTm::lam(shift_ntm(dom, d, c), shift_ntm(body, d, c + 1))
        }
        NTm::App { fun, arg } => NTm::app(shift_ntm(fun, d, c), shift_ntm(arg, d, c)),
        NTm::Let { ty, val, body } => {
            NTm::let_(shift_ntm(ty, d, c), shift_ntm(val, d, c), shift_ntm(body, d, c + 1))
        }
        NTm::Fix { ty, body } => {
            NTm::fix(shift_ntm(ty, d, c), shift_ntm(body, d, c + 1))
        }
        NTm::Ctor { tag, ci, lvls, args } => NTm::Ctor {
            tag: *tag,
            ci: *ci,
            lvls: lvls.clone(),
            args: args.iter().map(|a| shift_ntm(a, d, c)).collect(),
        },
        NTm::Rec { tag, ml, lvls, motive, minors, major } => NTm::Rec {
            tag: *tag,
            ml: ml.clone(),
            lvls: lvls.clone(),
            motive: Box::new(shift_ntm(motive, d, c)),
            minors: minors.iter().map(|m| shift_ntm(m, d, c)).collect(),
            major: Box::new(shift_ntm(major, d, c)),
        },
    }
}

/// Wrap `term` and `expected_ty` in `ctx` binders so Rust `WenLiLaw` checks
/// the exact same judgment `ctx ⊢ term : expected_ty` starting from empty `Ctx`.
fn wrap_ctx_pair(ctx: &[NCtxEntry], term: &NTm, ty: &NTm) -> (NTm, NTm) {
    let mut t = term.clone();
    let mut e = ty.clone();
    // ctx is innermost-first (matching Lean `List CtxEntry`), so fold from index 0 to end.
    for entry in ctx {
        match entry {
            NCtxEntry::Bind(dom) => {
                t = NTm::lam(dom.clone(), t);
                e = NTm::pi(dom.clone(), e);
            }
            NCtxEntry::Defn(dty, dval) => {
                t = NTm::let_(dty.clone(), dval.clone(), t);
                e = NTm::let_(dty.clone(), dval.clone(), e);
            }
        }
    }
    let _ = shift_ntm;
    (t, e)
}

#[derive(Clone)]
struct Verdict {
    accepted: bool,
    error: Option<String>,
}

struct RefereeVerdict {
    checked: bool,
    accepted: Option<bool>,
    error: Option<String>,
}

fn eval_rust_term(
    wall: u8,
    ctx: &[NCtxEntry],
    term: &NTm,
    expected_ty: &NTm,
) -> (Verdict, RefereeVerdict) {
    let (mut st, fx) = build_fixture();
    let mut b = B::new();
    let imp = Imports::from(&mut b, &fx);
    let (wt, we) = wrap_ctx_pair(ctx, term, expected_ty);
    let sig_l = lower_tm(&we, &mut b, &imp);
    let body_l = lower_tm(&wt, &mut b, &imp);
    let w = Wall::from_raw(wall).expect("valid wall mask");
    b.item(Role::Yong, Reach::Out, w, 0, sig_l, Body::Shown(body_l));
    match commit(&mut st, b.close()) {
        Ok(face) => {
            let v = Verdict { accepted: true, error: None };
            match verify_unit_cone(&st, &[face], None) {
                Ok(_) => (
                    v,
                    RefereeVerdict { checked: true, accepted: Some(true), error: None },
                ),
                Err(e) => (
                    v,
                    RefereeVerdict {
                        checked: true,
                        accepted: Some(false),
                        error: Some(format!("{e}")),
                    },
                ),
            }
        }
        Err(e) => (
            Verdict { accepted: false, error: Some(format!("{e:?}")) },
            RefereeVerdict { checked: false, accepted: None, error: None },
        ),
    }
}

fn eval_rust_conv(
    wall: u8,
    ctx: &[NCtxEntry],
    lhs: &NTm,
    rhs: &NTm,
    conv_ty: &NTm,
    conv_lvl: &NLvl,
) -> (Verdict, RefereeVerdict) {
    let (mut st, fx) = build_fixture();
    let mut b = B::new();
    let imp = Imports::from(&mut b, &fx);
    let cl = conv_lvl.to_li();
    let eq_c = b.ext(imp.eq_i, &[cl.clone()]);
    let refl_c = b.ector(imp.eq_i, 0, &[cl]);
    let mut sig_body_ty = {
        let ctl = lower_tm(conv_ty, &mut b, &imp);
        let ll = lower_tm(lhs, &mut b, &imp);
        let rl = lower_tm(rhs, &mut b, &imp);
        b.apps(eq_c, &[ctl, ll, rl])
    };
    let mut pf = {
        let ctl = lower_tm(conv_ty, &mut b, &imp);
        let ll = lower_tm(lhs, &mut b, &imp);
        b.apps(refl_c, &[ctl, ll])
    };
    for entry in ctx {
        match entry {
            NCtxEntry::Bind(dom) => {
                let dl = lower_tm(dom, &mut b, &imp);
                sig_body_ty = b.pi(dl, sig_body_ty);
                pf = b.lam(dl, pf);
            }
            NCtxEntry::Defn(dty, dval) => {
                let tl = lower_tm(dty, &mut b, &imp);
                let vl = lower_tm(dval, &mut b, &imp);
                sig_body_ty = b.let_(tl, vl, sig_body_ty);
                pf = b.let_(tl, vl, pf);
            }
        }
    }
    let w = Wall::from_raw(wall).expect("valid wall mask");
    b.item(Role::Yong, Reach::Out, w, 0, sig_body_ty, Body::Shown(pf));
    match commit(&mut st, b.close()) {
        Ok(face) => {
            let v = Verdict { accepted: true, error: None };
            match verify_unit_cone(&st, &[face], None) {
                Ok(_) => (
                    v,
                    RefereeVerdict { checked: true, accepted: Some(true), error: None },
                ),
                Err(e) => (
                    v,
                    RefereeVerdict {
                        checked: true,
                        accepted: Some(false),
                        error: Some(format!("{e}")),
                    },
                ),
            }
        }
        Err(e) => (
            Verdict { accepted: false, error: Some(format!("{e:?}")) },
            RefereeVerdict { checked: false, accepted: None, error: None },
        ),
    }
}

fn eval_rust_ind_decl(
    arity_lvl: &NLvl,
    ctors: &[NIndTy],
) -> (Verdict, RefereeVerdict) {
    let (mut st, fx) = build_fixture();
    let mut b = B::new();
    let nat_imp = b.import(fx.nat_f, 0);
    let ar = b.sort(arity_lvl.to_li());
    let ctor_locals: Vec<Local> = ctors.iter().map(|c| c.lower_li(&mut b, nat_imp)).collect();
    let ind_l = b.ind(777, 0, ar, &ctor_locals);
    b.item(Role::Ti, Reach::Out, Wall::LI, 0, ar, Body::Shown(ind_l));
    match commit(&mut st, b.close()) {
        Ok(face) => {
            let v = Verdict { accepted: true, error: None };
            match verify_unit_cone(&st, &[face], None) {
                Ok(_) => (
                    v,
                    RefereeVerdict { checked: true, accepted: Some(true), error: None },
                ),
                Err(e) => (
                    v,
                    RefereeVerdict {
                        checked: true,
                        accepted: Some(false),
                        error: Some(format!("{e}")),
                    },
                ),
            }
        }
        Err(e) => (
            Verdict { accepted: false, error: Some(format!("{e:?}")) },
            RefereeVerdict { checked: false, accepted: None, error: None },
        ),
    }
}

// ------------------------------------------------------------------ shared env & sig

fn shared_env() -> Vec<NIndEntry> {
    vec![
        NIndEntry {
            tag: TAG_BOOL,
            arity_lvl: NLvl::one(),
            ctors: vec![vec![], vec![]],
            large_elim: true,
        },
        NIndEntry {
            tag: TAG_NAT,
            arity_lvl: NLvl::one(),
            ctors: vec![vec![], vec![NField::DirectRec]],
            large_elim: true,
        },
        NIndEntry {
            tag: TAG_OR0,
            arity_lvl: NLvl::z(),
            ctors: vec![vec![], vec![]],
            large_elim: false,
        },
    ]
}

fn shared_sig() -> Vec<NConstEntry> {
    let bool_t = NTm::ind(TAG_BOOL);
    let nat_t = NTm::ind(TAG_NAT);
    let bf = NTm::ctor(TAG_BOOL, 0, vec![]);
    let bt = NTm::ctor(TAG_BOOL, 1, vec![]);
    let succ = |x: NTm| NTm::ctor(TAG_NAT, 1, vec![x]);

    let flip_def = NTm::lam(
        bool_t.clone(),
        NTm::rec(
            TAG_BOOL,
            NLvl::one(),
            NTm::lam(bool_t.clone(), bool_t.clone()),
            vec![bt, bf],
            NTm::var(0),
        ),
    );
    let add_def = NTm::lam(
        nat_t.clone(),
        NTm::lam(
            nat_t.clone(),
            NTm::rec(
                TAG_NAT,
                NLvl::one(),
                NTm::lam(nat_t.clone(), nat_t.clone()),
                vec![
                    NTm::var(0),
                    NTm::lam(nat_t.clone(), NTm::lam(nat_t.clone(), succ(NTm::var(0)))),
                ],
                NTm::var(1),
            ),
        ),
    );

    vec![
        NConstEntry {
            id: CID_POLY_ID,
            arity: 1,
            ty: NTm::pi(NTm::sort(NLvl::p(0)), NTm::pi(NTm::var(0), NTm::var(1))),
            def: Some(NTm::lam(NTm::sort(NLvl::p(0)), NTm::lam(NTm::var(0), NTm::var(0)))),
            wall: 0,
        },
        NConstEntry {
            id: CID_FLIP,
            arity: 0,
            ty: NTm::pi(bool_t.clone(), bool_t),
            def: Some(flip_def),
            wall: 0,
        },
        NConstEntry {
            id: CID_ADD,
            arity: 0,
            ty: NTm::pi(nat_t.clone(), NTm::pi(nat_t.clone(), nat_t)),
            def: Some(add_def),
            wall: 0,
        },
        NConstEntry {
            id: CID_YAN_NAT,
            arity: 0,
            ty: NTm::ind(TAG_NAT),
            def: None,
            wall: Wall::YAN.bits(),
        },
    ]
}

// ------------------------------------------------------------------ vector record

struct VectorRow {
    id: &'static str,
    category: &'static str,
    kind: &'static str,
    wall: u8,
    ctx: Vec<NCtxEntry>,
    term: Option<NTm>,
    expected_ty: Option<NTm>,
    lhs: Option<NTm>,
    rhs: Option<NTm>,
    arity_lvl: Option<NLvl>,
    ctors: Option<Vec<NIndTy>>,
    singleton_all_prop: bool,
    rust_wen_li: Verdict,
    rust_referee: RefereeVerdict,
}

impl VectorRow {
    fn to_json(&self) -> String {
        let ctx_j = self.ctx.iter().map(NCtxEntry::to_json).collect::<Vec<_>>().join(",");
        let opt_tm = |o: &Option<NTm>| match o {
            Some(t) => t.to_json(),
            None => "null".to_string(),
        };
        let arity_j = match &self.arity_lvl {
            Some(l) => l.to_json(),
            None => "null".to_string(),
        };
        let ctors_j = match &self.ctors {
            Some(cs) => format!(
                "[{}]",
                cs.iter().map(NIndTy::to_json).collect::<Vec<_>>().join(",")
            ),
            None => "null".to_string(),
        };
        let err_j = |o: &Option<String>| match o {
            Some(s) => format!("\"{}\"", json_escape(s)),
            None => "null".to_string(),
        };
        let ref_acc_j = match self.rust_referee.accepted {
            Some(b) => b.to_string(),
            None => "null".to_string(),
        };
        format!(
            "    {{\n      \"id\": \"{}\",\n      \"category\": \"{}\",\n      \"kind\": \"{}\",\n      \"wall\": {},\n      \"ctx\": [{ctx_j}],\n      \"term\": {},\n      \"expected_ty\": {},\n      \"lhs\": {},\n      \"rhs\": {},\n      \"arity_lvl\": {arity_j},\n      \"ctors\": {ctors_j},\n      \"singleton_all_prop\": {},\n      \"rust_wen_li\": {{\"accepted\": {}, \"error\": {}}},\n      \"rust_referee\": {{\"checked\": {}, \"accepted\": {ref_acc_j}, \"error\": {}}}\n    }}",
            json_escape(self.id),
            json_escape(self.category),
            json_escape(self.kind),
            self.wall,
            opt_tm(&self.term),
            opt_tm(&self.expected_ty),
            opt_tm(&self.lhs),
            opt_tm(&self.rhs),
            self.singleton_all_prop,
            self.rust_wen_li.accepted,
            err_j(&self.rust_wen_li.error),
            self.rust_referee.checked,
            err_j(&self.rust_referee.error),
        )
    }
}

fn push_term(
    rows: &mut Vec<VectorRow>,
    id: &'static str,
    category: &'static str,
    wall: u8,
    ctx: Vec<NCtxEntry>,
    term: NTm,
    expected_ty: NTm,
) {
    let (wl, rf) = eval_rust_term(wall, &ctx, &term, &expected_ty);
    rows.push(VectorRow {
        id,
        category,
        kind: "term",
        wall,
        ctx,
        term: Some(term),
        expected_ty: Some(expected_ty),
        lhs: None,
        rhs: None,
        arity_lvl: None,
        ctors: None,
        singleton_all_prop: false,
        rust_wen_li: wl,
        rust_referee: rf,
    });
}

fn push_conv(
    rows: &mut Vec<VectorRow>,
    id: &'static str,
    category: &'static str,
    wall: u8,
    ctx: Vec<NCtxEntry>,
    lhs: NTm,
    rhs: NTm,
    conv_ty: NTm,
    conv_lvl: NLvl,
) {
    let (wl, rf) = eval_rust_conv(wall, &ctx, &lhs, &rhs, &conv_ty, &conv_lvl);
    rows.push(VectorRow {
        id,
        category,
        kind: "conv",
        wall,
        ctx,
        term: None,
        expected_ty: None,
        lhs: Some(lhs),
        rhs: Some(rhs),
        arity_lvl: None,
        ctors: None,
        singleton_all_prop: false,
        rust_wen_li: wl,
        rust_referee: rf,
    });
}

fn push_ind_decl(
    rows: &mut Vec<VectorRow>,
    id: &'static str,
    category: &'static str,
    arity_lvl: NLvl,
    ctors: Vec<NIndTy>,
    singleton_all_prop: bool,
) {
    let (wl, rf) = eval_rust_ind_decl(&arity_lvl, &ctors);
    rows.push(VectorRow {
        id,
        category,
        kind: "ind_decl",
        wall: 0,
        ctx: vec![],
        term: None,
        expected_ty: None,
        lhs: None,
        rhs: None,
        arity_lvl: Some(arity_lvl),
        ctors: Some(ctors),
        singleton_all_prop,
        rust_wen_li: wl,
        rust_referee: rf,
    });
}

fn main() {
    let env = shared_env();
    let sig = shared_sig();
    let mut rows: Vec<VectorRow> = Vec::with_capacity(36);

    let bool_t = NTm::ind(TAG_BOOL);
    let nat_t = NTm::ind(TAG_NAT);
    let or0_t = NTm::ind(TAG_OR0);
    let bf = NTm::ctor(TAG_BOOL, 0, vec![]);
    let bt = NTm::ctor(TAG_BOOL, 1, vec![]);
    let nz = NTm::ctor(TAG_NAT, 0, vec![]);
    let nsucc = |x: NTm| NTm::ctor(TAG_NAT, 1, vec![x]);
    let n1 = nsucc(nz.clone());
    let n2 = nsucc(n1.clone());

    // =========================================================================
    // 1. Sort levels & imax impredicativity (6 vectors)
    // =========================================================================
    push_term(
        &mut rows,
        "sort_0_has_type_sort_1", "sort_imax", 0, vec![],
        NTm::prop(), NTm::ty0(),
    );
    push_term(
        &mut rows,
        "sort_1_has_type_sort_2", "sort_imax", 0, vec![],
        NTm::ty0(), NTm::sort(NLvl::two()),
    );
    push_term(
        &mut rows,
        "pi_prop_impredicative_imax_zero", "sort_imax", 0, vec![],
        NTm::pi(NTm::prop(), NTm::pi(NTm::var(0), NTm::var(1))),
        NTm::prop(),
    );
    push_term(
        &mut rows,
        "pi_prop_pred_imax_1_0", "sort_imax", 0, vec![],
        NTm::pi(NTm::prop(), NTm::var(0)),
        NTm::sort(NLvl::imax(NLvl::one(), NLvl::z())),
    );
    push_term(
        &mut rows,
        "pi_type0_predicative_imax_succ", "sort_imax", 0, vec![],
        NTm::pi(NTm::ty0(), NTm::pi(NTm::var(0), NTm::var(1))),
        NTm::sort(NLvl::max(NLvl::two(), NLvl::one())),
    );
    push_conv(
        &mut rows,
        "conv_sort_imax_succ_eq_max", "sort_imax", 0, vec![],
        NTm::sort(NLvl::imax(NLvl::one(), NLvl::two())),
        NTm::sort(NLvl::max(NLvl::one(), NLvl::two())),
        NTm::sort(NLvl::two().s()), NLvl::two().s().s(),
    );

    // =========================================================================
    // 2. Pi, Lam, App, Var & β/δ reduction (6 vectors)
    // =========================================================================
    push_term(
        &mut rows,
        "id_prop_lam", "pi_lam_app_beta", 0, vec![],
        NTm::lam(NTm::prop(), NTm::lam(NTm::var(0), NTm::var(0))),
        NTm::pi(NTm::prop(), NTm::pi(NTm::var(0), NTm::var(1))),
    );
    push_term(
        &mut rows,
        "id_nat_lam", "pi_lam_app_beta", 0, vec![],
        NTm::lam(nat_t.clone(), NTm::var(0)),
        NTm::pi(nat_t.clone(), nat_t.clone()),
    );
    push_term(
        &mut rows,
        "beta_app_lam_nat", "pi_lam_app_beta", 0, vec![],
        NTm::app(NTm::lam(nat_t.clone(), NTm::var(0)), nz.clone()),
        nat_t.clone(),
    );
    push_conv(
        &mut rows,
        "beta_conv_id_zero", "pi_lam_app_beta", 0, vec![],
        NTm::app(NTm::lam(nat_t.clone(), NTm::var(0)), nz.clone()),
        nz.clone(),
        nat_t.clone(), NLvl::one(),
    );
    push_conv(
        &mut rows,
        "beta_conv_const_bool", "pi_lam_app_beta", 0, vec![],
        NTm::apps(
            NTm::lam(bool_t.clone(), NTm::lam(bool_t.clone(), NTm::var(1))),
            vec![bt.clone(), bf.clone()],
        ),
        bt.clone(),
        bool_t.clone(), NLvl::one(),
    );
    push_term(
        &mut rows,
        "const_poly_id_inst", "pi_lam_app_beta", 0, vec![],
        NTm::apps(NTm::c(CID_POLY_ID, vec![NLvl::one()]), vec![nat_t.clone(), nz.clone()]),
        nat_t.clone(),
    );

    // =========================================================================
    // 3. Transparent local Let (Ctx::define) & ζ-reduction (5 vectors)
    // =========================================================================
    push_term(
        &mut rows,
        "let_transparent_type_alias", "let_zeta", 0, vec![],
        NTm::let_(NTm::ty0(), nat_t.clone(), NTm::lam(NTm::var(0), NTm::var(0))),
        NTm::pi(nat_t.clone(), nat_t.clone()),
    );
    // Exact positive half of XingUnifiedMeta.uLocalLetTransparencyWitness
    push_term(
        &mut rows,
        "let_transparent_dependent_witness", "let_zeta", 0, vec![],
        NTm::let_(
            NTm::ty0(),
            NTm::prop(),
            NTm::app(
                NTm::lam(NTm::pi(NTm::var(0), NTm::var(1)), NTm::var(0)),
                NTm::lam(NTm::prop(), NTm::var(0)),
            ),
        ),
        NTm::pi(NTm::prop(), NTm::prop()),
    );
    push_conv(
        &mut rows,
        "let_zeta_conv_nat", "let_zeta", 0, vec![],
        NTm::let_(nat_t.clone(), nz.clone(), nsucc(NTm::var(0))),
        n1.clone(),
        nat_t.clone(), NLvl::one(),
    );
    push_conv(
        &mut rows,
        "let_nested_zeta_bool", "let_zeta", 0, vec![],
        NTm::let_(
            bool_t.clone(),
            bt.clone(),
            NTm::let_(bool_t.clone(), NTm::var(0), NTm::var(0)),
        ),
        bt.clone(),
        bool_t.clone(), NLvl::one(),
    );
    // Negative separation matching uLocalLetTransparencyWitness under syntactic `bind`
    push_term(
        &mut rows,
        "let_bind_opaque_neg", "let_zeta", 0,
        vec![NCtxEntry::Bind(NTm::ty0())],
        NTm::app(
            NTm::lam(NTm::pi(NTm::var(0), NTm::var(1)), NTm::var(0)),
            NTm::lam(NTm::prop(), NTm::var(0)),
        ),
        NTm::pi(NTm::prop(), NTm::prop()),
    );

    // =========================================================================
    // 4. Ind, Ctor, Rec & ι-reduction (6 vectors)
    // =========================================================================
    push_term(
        &mut rows,
        "ind_bool_id_rec_term", "ind_iota", 0, vec![],
        NTm::lam(
            bool_t.clone(),
            NTm::rec(
                TAG_BOOL,
                NLvl::one(),
                NTm::lam(bool_t.clone(), bool_t.clone()),
                vec![bf.clone(), bt.clone()],
                NTm::var(0),
            ),
        ),
        NTm::pi(bool_t.clone(), bool_t.clone()),
    );
    push_conv(
        &mut rows,
        "ind_bool_iota_conv_false", "ind_iota", 0, vec![],
        NTm::app(NTm::c(CID_FLIP, vec![]), bf.clone()),
        bt.clone(),
        bool_t.clone(), NLvl::one(),
    );
    push_conv(
        &mut rows,
        "ind_bool_iota_conv_true", "ind_iota", 0, vec![],
        NTm::app(NTm::c(CID_FLIP, vec![]), bt.clone()),
        bf.clone(),
        bool_t.clone(), NLvl::one(),
    );
    push_conv(
        &mut rows,
        "ind_nat_add_iota_conv_step", "ind_iota", 0, vec![],
        NTm::apps(NTm::c(CID_ADD, vec![]), vec![n1.clone(), n1.clone()]),
        n2.clone(),
        nat_t.clone(), NLvl::one(),
    );
    push_term(
        &mut rows,
        "ind_nat_pred_term", "ind_iota", 0, vec![],
        NTm::lam(
            nat_t.clone(),
            NTm::rec(
                TAG_NAT,
                NLvl::one(),
                NTm::lam(nat_t.clone(), nat_t.clone()),
                vec![
                    nz.clone(),
                    NTm::lam(nat_t.clone(), NTm::lam(nat_t.clone(), NTm::var(1))),
                ],
                NTm::var(0),
            ),
        ),
        NTm::pi(nat_t.clone(), nat_t.clone()),
    );
    push_term(
        &mut rows,
        "ind_prop_or_small_elim", "ind_iota", 0, vec![],
        NTm::lam(
            NTm::prop(),
            NTm::lam(
                NTm::var(0),
                NTm::lam(
                    NTm::var(1),
                    NTm::lam(
                        or0_t.clone(),
                        NTm::rec(
                            TAG_OR0,
                            NLvl::z(),
                            NTm::lam(or0_t.clone(), NTm::var(4)),
                            vec![NTm::var(2), NTm::var(1)],
                            NTm::var(0),
                        ),
                    ),
                ),
            ),
        ),
        NTm::pi(
            NTm::prop(),
            NTm::pi(
                NTm::var(0),
                NTm::pi(NTm::var(1), NTm::pi(or0_t.clone(), NTm::var(3))),
            ),
        ),
    );

    // =========================================================================
    // 5. 4-bit WallMask & Fix gating (7 vectors)
    // =========================================================================
    let nat_to_nat = NTm::pi(nat_t.clone(), nat_t.clone());
    let fix_loop = NTm::fix(
        nat_to_nat.clone(),
        NTm::lam(nat_t.clone(), NTm::app(NTm::var(1), NTm::var(0))),
    );
    push_term(
        &mut rows,
        "wall_fix_under_yun_accepted", "wall_fix", Wall::YUN.bits(), vec![],
        fix_loop.clone(), nat_to_nat.clone(),
    );
    push_term(
        &mut rows,
        "wall_fix_under_li_refused", "wall_fix", Wall::LI.bits(), vec![],
        fix_loop.clone(), nat_to_nat.clone(),
    );
    push_term(
        &mut rows,
        "wall_fix_under_yan_refused", "wall_fix", Wall::YAN.bits(), vec![],
        fix_loop, nat_to_nat.clone(),
    );
    push_term(
        &mut rows,
        "wall_yan_const_under_yan_accepted", "wall_fix", Wall::YAN.bits(), vec![],
        NTm::c(CID_YAN_NAT, vec![]), nat_t.clone(),
    );
    push_term(
        &mut rows,
        "wall_yan_const_under_li_refused", "wall_fix", Wall::LI.bits(), vec![],
        NTm::c(CID_YAN_NAT, vec![]), nat_t.clone(),
    );
    let fix_yan = NTm::fix(
        nat_to_nat.clone(),
        NTm::lam(nat_t.clone(), NTm::app(NTm::var(1), NTm::c(CID_YAN_NAT, vec![]))),
    );
    push_term(
        &mut rows,
        "wall_fix_with_yan_under_yun_only_refused", "wall_fix", Wall::YUN.bits(), vec![],
        fix_yan.clone(), nat_to_nat.clone(),
    );
    push_term(
        &mut rows,
        "wall_fix_with_yan_under_yan_yun_accepted", "wall_fix",
        Wall::YAN.join(Wall::YUN).bits(), vec![],
        fix_yan, nat_to_nat.clone(),
    );

    // =========================================================================
    // 6. Negative ill-typed / unbound / non-positive / Prop large-elim (6 vectors)
    // =========================================================================
    push_term(
        &mut rows,
        "neg_sort_0_not_sort_0", "negative", 0, vec![],
        NTm::prop(), NTm::prop(),
    );
    push_term(
        &mut rows,
        "neg_unbound_var", "negative", 0, vec![],
        NTm::var(0), nat_t.clone(),
    );
    push_term(
        &mut rows,
        "neg_app_type_mismatch", "negative", 0, vec![],
        NTm::app(NTm::lam(nat_t.clone(), NTm::var(0)), bt),
        nat_t.clone(),
    );
    push_term(
        &mut rows,
        "neg_let_val_type_mismatch", "negative", 0, vec![],
        NTm::let_(nat_t.clone(), NTm::ctor(TAG_BOOL, 1, vec![]), NTm::var(0)),
        nat_t.clone(),
    );
    push_ind_decl(
        &mut rows,
        "neg_ind_non_positive_neg_arrow", "negative",
        NLvl::one(),
        vec![NIndTy::Pi(
            Box::new(NIndTy::Pi(Box::new(NIndTy::SelfInd), Box::new(NIndTy::Base(TAG_NAT)))),
            Box::new(NIndTy::SelfInd),
        )],
        false,
    );
    push_term(
        &mut rows,
        "neg_prop_or_large_elim", "negative", 0, vec![],
        NTm::lam(
            NTm::ty0(),
            NTm::lam(
                NTm::var(0),
                NTm::lam(
                    NTm::var(1),
                    NTm::lam(
                        or0_t.clone(),
                        NTm::rec(
                            TAG_OR0,
                            NLvl::one(),
                            NTm::lam(or0_t.clone(), NTm::var(4)),
                            vec![NTm::var(2), NTm::var(1)],
                            NTm::var(0),
                        ),
                    ),
                ),
            ),
        ),
        NTm::pi(
            NTm::ty0(),
            NTm::pi(
                NTm::var(0),
                NTm::pi(NTm::var(1), NTm::pi(or0_t, NTm::var(3))),
            ),
        ),
    );

    let env_j = env.iter().map(NIndEntry::to_json).collect::<Vec<_>>().join(",\n    ");
    let sig_j = sig.iter().map(NConstEntry::to_json).collect::<Vec<_>>().join(",\n    ");
    let vecs_j = rows.iter().map(VectorRow::to_json).collect::<Vec<_>>().join(",\n");
    println!(
        "{{\n  \"schema\": \"xing-shared-vectors/v1\",\n  \"fuel\": {LEAN_FUEL},\n  \"total\": {},\n  \"env\": [\n    {env_j}\n  ],\n  \"sig\": [\n    {sig_j}\n  ],\n  \"vectors\": [\n{vecs_j}\n  ]\n}}",
        rows.len()
    );
}
