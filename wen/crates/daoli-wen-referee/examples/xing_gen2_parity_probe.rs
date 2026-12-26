//! Gen-2 shared-vector parity probe: Rust `daoli-wen-li` ↔ `daoli-kernel-v2` ↔ Lean `XingDescCheck`.
//!
//! Emits a deterministic `xing-gen2-vectors/v1` JSON document containing:
//! - The shared Gen-2 descriptive inductive environment (`IndDesc` format matching
//!   `Dao.Core.WenSemantics.XingDesc`) and global signature (`DSig` with checked `Hidden` bodies
//!   and 4-bit epistemic walls).
//! - 35 non-trivial shared vectors spanning parameterized/indexed inductives (`List`, `Eq`,
//!   `Sigma`, `Vec`) + DE-29 non-uniform parameter rejection, checked `Hidden` definitions &
//!   `Body::Hidden(Ind)` boundary, universe-polymorphic `cast.{u}` & semantic level algebra
//!   (including the 13-parameter `imax`-RHS split-budget boundary), type-directed vs untyped NbE
//!   `η` conversion, `WallMask.li` vs `WallMask.yun` (`fix` gating & mixed-wall taint), and
//!   negative adversarial rejections.
//! - Live verdicts from `daoli-wen-li` (`WenLiLaw` + `probe::conv_closed`) and `daoli-kernel-v2`
//!   (via `daoli-wen-referee::verify_unit_cone` and direct `daoli_kernel_v2::is_def_eq_with_ctx`).
//!
//! Run with:
//! `cargo run --quiet --manifest-path wen/Cargo.toml -p daoli-wen-referee --example xing_gen2_parity_probe`

use daoli_kernel_v2::{
    is_def_eq_with_ctx, Env as KEnv, KernelBudget, LocalEntry, RoleSlot, Term as KTerm,
};
use daoli_wen_li::{probe::conv_closed, Level, Rejection, WenLiLaw, Xing};
use daoli_wen_referee::{generous_budget, linearize, verify_unit_cone};
use daoli_wen_ti::{
    Body, CandidateZi, CommitError, Delta, FaceId, Fuel, ImportIdx, ItemIdx, ItemMeta, Law, Local,
    Reach, Role, Store, Wall, Yun,
};

const FUEL: u64 = 500_000_000;
const LEAN_FUEL: u32 = 48;

// Stratified nominal inductive tags (matching `XingDesc` conventions + indexed `Vec`).
const TAG_FALSE: u32 = 0;
const TAG_TRUE: u32 = 1;
const TAG_EQ: u32 = 2;
const TAG_BOOL: u32 = 3;
const TAG_NAT: u32 = 4;
const TAG_AND: u32 = 5;
const TAG_OR: u32 = 6;
const TAG_SIGMA: u32 = 7;
const TAG_LIST: u32 = 8;
const TAG_VEC: u32 = 9;

// Shared global signature constant IDs.
const CID_POLY_CAST: u32 = 0;
const CID_HIDDEN_NAT_ID: u32 = 1;
const CID_HIDDEN_TRUE_PF: u32 = 2;
const CID_LIST_LEN: u32 = 3;
const CID_YAN_NAT: u32 = 4;
const CID_YUN_LOOP: u32 = 5;

type St = Store<Xing, WenLiLaw>;

// ------------------------------------------------------------------ neutral Gen-2 AST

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
    fn three() -> Self {
        Self::two().s()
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

/// Curried Gen-2 term AST matching `Dao.Core.WenSemantics.XingDesc.DTm` 1-to-1.
#[derive(Clone, Debug)]
enum DTm {
    Var(u32),
    Sort(NLvl),
    Const { id: u32, lvls: Vec<NLvl> },
    Ind { tag: u32, lvls: Vec<NLvl> },
    Pi { dom: Box<DTm>, cod: Box<DTm> },
    Lam { dom: Box<DTm>, body: Box<DTm> },
    App { fun: Box<DTm>, arg: Box<DTm> },
    Let { ty: Box<DTm>, val: Box<DTm>, body: Box<DTm> },
    Fix { ty: Box<DTm>, body: Box<DTm> },
    Ctor { tag: u32, ci: u32, lvls: Vec<NLvl> },
    Rec { tag: u32, lvls: Vec<NLvl> },
}

impl DTm {
    fn var(i: u32) -> Self {
        DTm::Var(i)
    }
    fn sort(l: NLvl) -> Self {
        DTm::Sort(l)
    }
    fn prop() -> Self {
        DTm::Sort(NLvl::z())
    }
    fn ty0() -> Self {
        DTm::Sort(NLvl::one())
    }
    fn c(id: u32, lvls: Vec<NLvl>) -> Self {
        DTm::Const { id, lvls }
    }
    fn ind(tag: u32, lvls: Vec<NLvl>) -> Self {
        DTm::Ind { tag, lvls }
    }
    fn pi(dom: DTm, cod: DTm) -> Self {
        DTm::Pi { dom: Box::new(dom), cod: Box::new(cod) }
    }
    fn pis(doms: &[DTm], cod: DTm) -> Self {
        let mut t = cod;
        for d in doms.iter().rev() {
            t = DTm::pi(d.clone(), t);
        }
        t
    }
    fn lam(dom: DTm, body: DTm) -> Self {
        DTm::Lam { dom: Box::new(dom), body: Box::new(body) }
    }
    fn lams(doms: &[DTm], body: DTm) -> Self {
        let mut t = body;
        for d in doms.iter().rev() {
            t = DTm::lam(d.clone(), t);
        }
        t
    }
    fn app(fun: DTm, arg: DTm) -> Self {
        DTm::App { fun: Box::new(fun), arg: Box::new(arg) }
    }
    fn apps(mut f: DTm, args: Vec<DTm>) -> Self {
        for a in args {
            f = DTm::app(f, a);
        }
        f
    }
    fn let_(ty: DTm, val: DTm, body: DTm) -> Self {
        DTm::Let { ty: Box::new(ty), val: Box::new(val), body: Box::new(body) }
    }
    fn fix(ty: DTm, body: DTm) -> Self {
        DTm::Fix { ty: Box::new(ty), body: Box::new(body) }
    }
    fn ctor(tag: u32, ci: u32, lvls: Vec<NLvl>) -> Self {
        DTm::Ctor { tag, ci, lvls }
    }
    fn rec(tag: u32, lvls: Vec<NLvl>) -> Self {
        DTm::Rec { tag, lvls }
    }
    fn to_json(&self) -> String {
        match self {
            DTm::Var(i) => format!("{{\"k\":\"var\",\"i\":{i}}}"),
            DTm::Sort(l) => format!("{{\"k\":\"sort\",\"l\":{}}}", l.to_json()),
            DTm::Const { id, lvls } => {
                format!("{{\"k\":\"const\",\"id\":{id},\"lvls\":[{}]}}", join_lvls(lvls))
            }
            DTm::Ind { tag, lvls } => {
                format!("{{\"k\":\"ind\",\"tag\":{tag},\"lvls\":[{}]}}", join_lvls(lvls))
            }
            DTm::Pi { dom, cod } => {
                format!("{{\"k\":\"pi\",\"dom\":{},\"cod\":{}}}", dom.to_json(), cod.to_json())
            }
            DTm::Lam { dom, body } => {
                format!("{{\"k\":\"lam\",\"dom\":{},\"body\":{}}}", dom.to_json(), body.to_json())
            }
            DTm::App { fun, arg } => {
                format!("{{\"k\":\"app\",\"fun\":{},\"arg\":{}}}", fun.to_json(), arg.to_json())
            }
            DTm::Let { ty, val, body } => format!(
                "{{\"k\":\"let\",\"ty\":{},\"val\":{},\"body\":{}}}",
                ty.to_json(),
                val.to_json(),
                body.to_json()
            ),
            DTm::Fix { ty, body } => {
                format!("{{\"k\":\"fix\",\"ty\":{},\"body\":{}}}", ty.to_json(), body.to_json())
            }
            DTm::Ctor { tag, ci, lvls } => format!(
                "{{\"k\":\"ctor\",\"tag\":{tag},\"ci\":{ci},\"lvls\":[{}]}}",
                join_lvls(lvls)
            ),
            DTm::Rec { tag, lvls } => {
                format!("{{\"k\":\"rec\",\"tag\":{tag},\"lvls\":[{}]}}", join_lvls(lvls))
            }
        }
    }
}

/// Raw `SelfInd`-bearing syntax matching `Dao.Core.WenSemantics.XingDesc.RawTm`.
#[derive(Clone, Debug)]
enum RawTm {
    SelfInd,
    Var(u32),
    Sort(NLvl),
    Pi(Box<RawTm>, Box<RawTm>),
    App(Box<RawTm>, Box<RawTm>),
}

impl RawTm {
    fn pi(d: RawTm, c: RawTm) -> Self {
        RawTm::Pi(Box::new(d), Box::new(c))
    }
    fn app(f: RawTm, a: RawTm) -> Self {
        RawTm::App(Box::new(f), Box::new(a))
    }
    fn to_json(&self) -> String {
        match self {
            RawTm::SelfInd => "{\"k\":\"self_ind\"}".to_string(),
            RawTm::Var(i) => format!("{{\"k\":\"var\",\"i\":{i}}}"),
            RawTm::Sort(l) => format!("{{\"k\":\"sort\",\"l\":{}}}", l.to_json()),
            RawTm::Pi(d, c) => {
                format!("{{\"k\":\"pi\",\"dom\":{},\"cod\":{}}}", d.to_json(), c.to_json())
            }
            RawTm::App(f, a) => {
                format!("{{\"k\":\"app\",\"fun\":{},\"arg\":{}}}", f.to_json(), a.to_json())
            }
        }
    }
    fn lower_li(&self, b: &mut B) -> Local {
        match self {
            RawTm::SelfInd => b.selfi(),
            RawTm::Var(i) => b.v(*i),
            RawTm::Sort(l) => b.sort(l.to_li()),
            RawTm::Pi(d, c) => {
                let dl = d.lower_li(b);
                let cl = c.lower_li(b);
                b.pi(dl, cl)
            }
            RawTm::App(f, a) => {
                let fl = f.lower_li(b);
                let al = a.lower_li(b);
                b.app(fl, al)
            }
        }
    }
}

#[derive(Clone, Debug)]
enum DCtxEntry {
    Bind(DTm),
    Defn(DTm, DTm),
}

impl DCtxEntry {
    fn to_json(&self) -> String {
        match self {
            DCtxEntry::Bind(ty) => format!("{{\"k\":\"bind\",\"ty\":{}}}", ty.to_json()),
            DCtxEntry::Defn(ty, val) => {
                format!("{{\"k\":\"defn\",\"ty\":{},\"val\":{}}}", ty.to_json(), val.to_json())
            }
        }
    }
}

#[derive(Clone, Debug)]
enum NDescField {
    Plain { ty: DTm, lvl: NLvl },
    RecField { binders: Vec<(DTm, NLvl)>, ret_indices: Vec<DTm> },
}

impl NDescField {
    fn to_json(&self) -> String {
        match self {
            NDescField::Plain { ty, lvl } => {
                format!("{{\"k\":\"plain\",\"ty\":{},\"lvl\":{}}}", ty.to_json(), lvl.to_json())
            }
            NDescField::RecField { binders, ret_indices } => format!(
                "{{\"k\":\"rec\",\"binders\":[{}],\"ret_indices\":[{}]}}",
                join_tel(binders),
                join_tms(ret_indices)
            ),
        }
    }
}

#[derive(Clone, Debug)]
struct NCtorDesc {
    fields: Vec<NDescField>,
    ret_indices: Vec<DTm>,
}

impl NCtorDesc {
    fn to_json(&self) -> String {
        let fs = self.fields.iter().map(NDescField::to_json).collect::<Vec<_>>().join(",");
        format!("{{\"fields\":[{fs}],\"ret_indices\":[{}]}}", join_tms(&self.ret_indices))
    }
}

#[derive(Clone, Debug)]
struct NIndDesc {
    tag: u32,
    name: &'static str,
    univ_params: u32,
    params: Vec<(DTm, NLvl)>,
    indices: Vec<(DTm, NLvl)>,
    result_lvl: NLvl,
    ctors: Vec<NCtorDesc>,
    large_elim: bool,
}

impl NIndDesc {
    fn to_json(&self) -> String {
        let cs = self.ctors.iter().map(NCtorDesc::to_json).collect::<Vec<_>>().join(",");
        format!(
            "{{\"tag\":{},\"name\":\"{}\",\"univ_params\":{},\"params\":[{}],\"indices\":[{}],\"result_lvl\":{},\"ctors\":[{}],\"large_elim\":{}}}",
            self.tag,
            json_escape(self.name),
            self.univ_params,
            join_tel(&self.params),
            join_tel(&self.indices),
            self.result_lvl.to_json(),
            cs,
            self.large_elim
        )
    }
}

#[derive(Clone, Debug)]
struct NConstDesc {
    id: u32,
    name: &'static str,
    arity: u32,
    ty: DTm,
    def: Option<DTm>,
    is_hidden: bool,
    wall: u8,
}

impl NConstDesc {
    fn to_json(&self) -> String {
        let def_j = match &self.def {
            Some(d) => d.to_json(),
            None => "null".to_string(),
        };
        format!(
            "{{\"id\":{},\"name\":\"{}\",\"arity\":{},\"ty\":{},\"def\":{def_j},\"is_hidden\":{},\"wall\":{}}}",
            self.id,
            json_escape(self.name),
            self.arity,
            self.ty.to_json(),
            self.is_hidden,
            self.wall
        )
    }
}

fn join_lvls(ls: &[NLvl]) -> String {
    ls.iter().map(NLvl::to_json).collect::<Vec<_>>().join(",")
}

fn join_tms(ts: &[DTm]) -> String {
    ts.iter().map(DTm::to_json).collect::<Vec<_>>().join(",")
}

fn join_tel(tel: &[(DTm, NLvl)]) -> String {
    tel.iter()
        .map(|(ty, lvl)| format!("{{\"ty\":{},\"lvl\":{}}}", ty.to_json(), lvl.to_json()))
        .collect::<Vec<_>>()
        .join(",")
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

fn short_commit_err(e: &CommitError<Rejection>) -> String {
    match e {
        CommitError::Law(Rejection { error, .. }) => format!("LiError::{error:?}"),
        other => format!("CommitError::{other:?}"),
    }
}

// ------------------------------------------------------------------ shared Gen-2 env & sig

fn shared_env() -> Vec<NIndDesc> {
    let u = NLvl::p(0);
    let v = NLvl::p(1);
    let u1 = u.clone().s();
    let u2 = u1.clone().s();
    let v1 = v.clone().s();
    let v2 = v1.clone().s();

    vec![
        // 0: False : Prop
        NIndDesc {
            tag: TAG_FALSE,
            name: "False",
            univ_params: 0,
            params: vec![],
            indices: vec![],
            result_lvl: NLvl::z(),
            ctors: vec![],
            large_elim: true,
        },
        // 1: True : Prop | intro
        NIndDesc {
            tag: TAG_TRUE,
            name: "True",
            univ_params: 0,
            params: vec![],
            indices: vec![],
            result_lvl: NLvl::z(),
            ctors: vec![NCtorDesc { fields: vec![], ret_indices: vec![] }],
            large_elim: true,
        },
        // 2: Eq.{u} (A : Sort u) (a : A) : A -> Prop | refl : Eq A a a
        NIndDesc {
            tag: TAG_EQ,
            name: "Eq",
            univ_params: 1,
            params: vec![(DTm::sort(u.clone()), u1.clone()), (DTm::var(0), u.clone())],
            indices: vec![(DTm::var(1), u.clone())],
            result_lvl: NLvl::z(),
            ctors: vec![NCtorDesc { fields: vec![], ret_indices: vec![DTm::var(0)] }],
            large_elim: true,
        },
        // 3: Bool : Type 0 | false | true
        NIndDesc {
            tag: TAG_BOOL,
            name: "Bool",
            univ_params: 0,
            params: vec![],
            indices: vec![],
            result_lvl: NLvl::one(),
            ctors: vec![
                NCtorDesc { fields: vec![], ret_indices: vec![] },
                NCtorDesc { fields: vec![], ret_indices: vec![] },
            ],
            large_elim: true,
        },
        // 4: Nat : Type 0 | zero | succ (n : Nat)
        NIndDesc {
            tag: TAG_NAT,
            name: "Nat",
            univ_params: 0,
            params: vec![],
            indices: vec![],
            result_lvl: NLvl::one(),
            ctors: vec![
                NCtorDesc { fields: vec![], ret_indices: vec![] },
                NCtorDesc {
                    fields: vec![NDescField::RecField { binders: vec![], ret_indices: vec![] }],
                    ret_indices: vec![],
                },
            ],
            large_elim: true,
        },
        // 5: And (A B : Prop) : Prop | intro (a : A) (b : B)
        NIndDesc {
            tag: TAG_AND,
            name: "And",
            univ_params: 0,
            params: vec![(DTm::prop(), NLvl::one()), (DTm::prop(), NLvl::one())],
            indices: vec![],
            result_lvl: NLvl::z(),
            ctors: vec![NCtorDesc {
                fields: vec![
                    NDescField::Plain { ty: DTm::var(1), lvl: NLvl::z() },
                    NDescField::Plain { ty: DTm::var(1), lvl: NLvl::z() },
                ],
                ret_indices: vec![],
            }],
            large_elim: true,
        },
        // 6: Or (A B : Prop) : Prop | inl (a : A) | inr (b : B)   [largeElim = false]
        NIndDesc {
            tag: TAG_OR,
            name: "Or",
            univ_params: 0,
            params: vec![(DTm::prop(), NLvl::one()), (DTm::prop(), NLvl::one())],
            indices: vec![],
            result_lvl: NLvl::z(),
            ctors: vec![
                NCtorDesc {
                    fields: vec![NDescField::Plain { ty: DTm::var(1), lvl: NLvl::z() }],
                    ret_indices: vec![],
                },
                NCtorDesc {
                    fields: vec![NDescField::Plain { ty: DTm::var(0), lvl: NLvl::z() }],
                    ret_indices: vec![],
                },
            ],
            large_elim: false,
        },
        // 7: Sigma.{u, v} (A : Type u) (B : A -> Type v) : Type (max u v) | mk (a : A) (b : B a)
        NIndDesc {
            tag: TAG_SIGMA,
            name: "Sigma",
            univ_params: 2,
            params: vec![
                (DTm::sort(u1.clone()), u2.clone()),
                (
                    DTm::pi(DTm::var(0), DTm::sort(v1.clone())),
                    NLvl::imax(u1.clone(), v2.clone()),
                ),
            ],
            indices: vec![],
            result_lvl: NLvl::max(u.clone(), v.clone()).s(),
            ctors: vec![NCtorDesc {
                fields: vec![
                    NDescField::Plain { ty: DTm::var(1), lvl: u1.clone() },
                    NDescField::Plain {
                        ty: DTm::app(DTm::var(1), DTm::var(0)),
                        lvl: v1.clone(),
                    },
                ],
                ret_indices: vec![],
            }],
            large_elim: true,
        },
        // 8: List.{u} (A : Type u) : Type u | nil | cons (hd : A) (tl : List A)
        NIndDesc {
            tag: TAG_LIST,
            name: "List",
            univ_params: 1,
            params: vec![(DTm::sort(u1.clone()), u2.clone())],
            indices: vec![],
            result_lvl: u1.clone(),
            ctors: vec![
                NCtorDesc { fields: vec![], ret_indices: vec![] },
                NCtorDesc {
                    fields: vec![
                        NDescField::Plain { ty: DTm::var(0), lvl: u1.clone() },
                        NDescField::RecField { binders: vec![], ret_indices: vec![] },
                    ],
                    ret_indices: vec![],
                },
            ],
            large_elim: true,
        },
        // 9: Vec.{u} (A : Type u) : Nat -> Type u
        //    | vnil : Vec A zero
        //    | vcons (n : Nat) (hd : A) (tl : Vec A n) : Vec A (succ n)
        NIndDesc {
            tag: TAG_VEC,
            name: "Vec",
            univ_params: 1,
            params: vec![(DTm::sort(u1.clone()), u2)],
            indices: vec![(DTm::ind(TAG_NAT, vec![]), NLvl::one())],
            result_lvl: u1.clone(),
            ctors: vec![
                NCtorDesc {
                    fields: vec![],
                    ret_indices: vec![DTm::ctor(TAG_NAT, 0, vec![])],
                },
                NCtorDesc {
                    fields: vec![
                        NDescField::Plain { ty: DTm::ind(TAG_NAT, vec![]), lvl: NLvl::one() },
                        NDescField::Plain { ty: DTm::var(1), lvl: u1 },
                        NDescField::RecField { binders: vec![], ret_indices: vec![DTm::var(1)] },
                    ],
                    ret_indices: vec![DTm::app(DTm::ctor(TAG_NAT, 1, vec![]), DTm::var(2))],
                },
            ],
            large_elim: true,
        },
    ]
}

fn shared_sig() -> Vec<NConstDesc> {
    let u = NLvl::p(0);
    let su = u.clone().s();
    let nat_t = DTm::ind(TAG_NAT, vec![]);
    let true_t = DTm::ind(TAG_TRUE, vec![]);
    let zero = DTm::ctor(TAG_NAT, 0, vec![]);
    let succ_h = DTm::ctor(TAG_NAT, 1, vec![]);

    // poly_cast.{u} : (A B : Sort u) -> Eq.{succ u} (Sort u) A B -> A -> B
    let cast_ty = DTm::pis(
        &[
            DTm::sort(u.clone()),
            DTm::sort(u.clone()),
            DTm::apps(
                DTm::ind(TAG_EQ, vec![su.clone()]),
                vec![DTm::sort(u.clone()), DTm::var(1), DTm::var(0)],
            ),
            DTm::var(2),
        ],
        DTm::var(2),
    );
    let cast_motive = DTm::lam(
        DTm::sort(u.clone()),
        DTm::lam(
            DTm::apps(
                DTm::ind(TAG_EQ, vec![su.clone()]),
                vec![DTm::sort(u.clone()), DTm::var(4), DTm::var(0)],
            ),
            DTm::var(1),
        ),
    );
    let cast_def = DTm::lams(
        &[
            DTm::sort(u.clone()),
            DTm::sort(u.clone()),
            DTm::apps(
                DTm::ind(TAG_EQ, vec![su.clone()]),
                vec![DTm::sort(u.clone()), DTm::var(1), DTm::var(0)],
            ),
            DTm::var(2),
        ],
        DTm::apps(
            DTm::rec(TAG_EQ, vec![u.clone(), su.clone()]),
            vec![DTm::sort(u.clone()), DTm::var(3), cast_motive, DTm::var(0), DTm::var(2), DTm::var(1)],
        ),
    );

    // list_len.{u} : (A : Type u) -> List.{u} A -> Nat
    let list_len_ty = DTm::pis(
        &[DTm::sort(su.clone()), DTm::app(DTm::ind(TAG_LIST, vec![u.clone()]), DTm::var(0))],
        nat_t.clone(),
    );
    let list_len_def = DTm::lams(
        &[DTm::sort(su.clone()), DTm::app(DTm::ind(TAG_LIST, vec![u.clone()]), DTm::var(0))],
        DTm::apps(
            DTm::rec(TAG_LIST, vec![NLvl::one(), u.clone()]),
            vec![
                DTm::var(1),
                DTm::lam(DTm::app(DTm::ind(TAG_LIST, vec![u.clone()]), DTm::var(1)), nat_t.clone()),
                zero,
                DTm::lams(
                    &[
                        DTm::var(1),
                        DTm::app(DTm::ind(TAG_LIST, vec![u.clone()]), DTm::var(2)),
                        nat_t.clone(),
                    ],
                    DTm::app(succ_h, DTm::var(0)),
                ),
                DTm::var(0),
            ],
        ),
    );

    let nn = DTm::pi(nat_t.clone(), nat_t.clone());
    let yun_loop_def = DTm::fix(
        nn.clone(),
        DTm::lam(nat_t.clone(), DTm::app(DTm::var(1), DTm::var(0))),
    );

    vec![
        NConstDesc {
            id: CID_POLY_CAST,
            name: "poly_cast",
            arity: 1,
            ty: cast_ty,
            def: Some(cast_def),
            is_hidden: false,
            wall: 0,
        },
        NConstDesc {
            id: CID_HIDDEN_NAT_ID,
            name: "hidden_nat_id",
            arity: 0,
            ty: nn.clone(),
            def: Some(DTm::lam(nat_t.clone(), DTm::var(0))),
            is_hidden: true,
            wall: 0,
        },
        NConstDesc {
            id: CID_HIDDEN_TRUE_PF,
            name: "hidden_true_pf",
            arity: 0,
            ty: true_t,
            def: Some(DTm::ctor(TAG_TRUE, 0, vec![])),
            is_hidden: true,
            wall: 0,
        },
        NConstDesc {
            id: CID_LIST_LEN,
            name: "list_len",
            arity: 1,
            ty: list_len_ty,
            def: Some(list_len_def),
            is_hidden: false,
            wall: 0,
        },
        NConstDesc {
            id: CID_YAN_NAT,
            name: "yan_nat",
            arity: 0,
            ty: nat_t,
            def: None,
            is_hidden: false,
            wall: 1,
        },
        NConstDesc {
            id: CID_YUN_LOOP,
            name: "yun_loop",
            arity: 0,
            ty: nn,
            def: Some(yun_loop_def),
            is_hidden: false,
            wall: 8,
        },
    ]
}

// ------------------------------------------------------------------ lowering DTm & IndDesc -> Xing

struct Fixture {
    ind_faces: Vec<(u32, FaceId)>,
    const_faces: Vec<(u32, FaceId)>,
}

struct Imports {
    ind_imps: Vec<(u32, ImportIdx)>,
    const_imps: Vec<(u32, ImportIdx)>,
}

impl Imports {
    fn from(b: &mut B, fx: &Fixture) -> Self {
        let ind_imps = fx.ind_faces.iter().map(|&(t, f)| (t, b.import(f, 0))).collect();
        let const_imps = fx.const_faces.iter().map(|&(c, f)| (c, b.import(f, 0))).collect();
        Imports { ind_imps, const_imps }
    }
    fn ind_imp(&self, tag: u32) -> ImportIdx {
        self.ind_imps
            .iter()
            .find(|&&(t, _)| t == tag)
            .map(|&(_, i)| i)
            .unwrap_or_else(|| panic!("unknown ind tag {tag}"))
    }
    fn const_imp(&self, id: u32) -> ImportIdx {
        self.const_imps
            .iter()
            .find(|&&(c, _)| c == id)
            .map(|&(_, i)| i)
            .unwrap_or_else(|| panic!("unknown const id {id}"))
    }
}

fn lower_dtm(tm: &DTm, b: &mut B, imp: &Imports) -> Local {
    match tm {
        DTm::Var(i) => b.v(*i),
        DTm::Sort(l) => b.sort(l.to_li()),
        DTm::Const { id, lvls } => {
            let ls: Vec<Level> = lvls.iter().map(NLvl::to_li).collect();
            b.ext(imp.const_imp(*id), &ls)
        }
        DTm::Ind { tag, lvls } => {
            let ls: Vec<Level> = lvls.iter().map(NLvl::to_li).collect();
            b.ext(imp.ind_imp(*tag), &ls)
        }
        DTm::Pi { dom, cod } => {
            let d = lower_dtm(dom, b, imp);
            let c = lower_dtm(cod, b, imp);
            b.pi(d, c)
        }
        DTm::Lam { dom, body } => {
            let d = lower_dtm(dom, b, imp);
            let bd = lower_dtm(body, b, imp);
            b.lam(d, bd)
        }
        DTm::App { fun, arg } => {
            let f = lower_dtm(fun, b, imp);
            let a = lower_dtm(arg, b, imp);
            b.app(f, a)
        }
        DTm::Let { ty, val, body } => {
            let t = lower_dtm(ty, b, imp);
            let v = lower_dtm(val, b, imp);
            let bd = lower_dtm(body, b, imp);
            b.let_(t, v, bd)
        }
        DTm::Fix { ty, body } => {
            let t = lower_dtm(ty, b, imp);
            let bd = lower_dtm(body, b, imp);
            b.fix(t, bd)
        }
        DTm::Ctor { tag, ci, lvls } => {
            let ls: Vec<Level> = lvls.iter().map(NLvl::to_li).collect();
            b.ector(imp.ind_imp(*tag), *ci as u16, &ls)
        }
        DTm::Rec { tag, lvls } => {
            let ls: Vec<Level> = lvls.iter().map(NLvl::to_li).collect();
            b.erec(imp.ind_imp(*tag), &ls)
        }
    }
}

/// Expand a `NIndDesc` into `Xing::Ind` (exact mirror of `XingDesc.expandCtorDesc`).
fn lower_ind_desc(d: &NIndDesc, b: &mut B, imp: &Imports) -> (Local, Local) {
    let p_len = d.params.len() as u32;
    let mut arity_doms = Vec::with_capacity(d.params.len() + d.indices.len());
    for (pt, _) in &d.params {
        arity_doms.push(lower_dtm(pt, b, imp));
    }
    for (it, _) in &d.indices {
        arity_doms.push(lower_dtm(it, b, imp));
    }
    let res = b.sort(d.result_lvl.to_li());
    let arity = b.pis(&arity_doms, res);

    let mut ctor_locals = Vec::with_capacity(d.ctors.len());
    for c in &d.ctors {
        let mut p_doms = Vec::with_capacity(d.params.len());
        for (pt, _) in &d.params {
            p_doms.push(lower_dtm(pt, b, imp));
        }
        let mut f_doms = Vec::with_capacity(c.fields.len());
        for (fi, f) in c.fields.iter().enumerate() {
            let fi = fi as u32;
            match f {
                NDescField::Plain { ty, .. } => f_doms.push(lower_dtm(ty, b, imp)),
                NDescField::RecField { binders, ret_indices } => {
                    let k = binders.len() as u32;
                    let b_doms: Vec<Local> =
                        binders.iter().map(|(bt, _)| lower_dtm(bt, b, imp)).collect();
                    let mut args = Vec::with_capacity(d.params.len() + ret_indices.len());
                    for pi in 0..p_len {
                        args.push(b.v(fi + k + (p_len - 1 - pi)));
                    }
                    for ri in ret_indices {
                        args.push(lower_dtm(ri, b, imp));
                    }
                    let s = b.selfi();
                    let head = b.apps(s, &args);
                    f_doms.push(b.pis(&b_doms, head));
                }
            }
        }
        let f_len = c.fields.len() as u32;
        let mut ret_args = Vec::with_capacity(d.params.len() + c.ret_indices.len());
        for pi in 0..p_len {
            ret_args.push(b.v(f_len + (p_len - 1 - pi)));
        }
        for ri in &c.ret_indices {
            ret_args.push(lower_dtm(ri, b, imp));
        }
        let s = b.selfi();
        let ret = b.apps(s, &ret_args);
        let fields_ty = b.pis(&f_doms, ret);
        ctor_locals.push(b.pis(&p_doms, fields_ty));
    }
    let ind_node = b.ind(d.tag as u16, d.params.len() as u16, arity, &ctor_locals);
    (arity, ind_node)
}

fn build_fixture(env: &[NIndDesc], sig: &[NConstDesc]) -> (St, Fixture) {
    let mut st = St::new(WenLiLaw);
    let mut fx = Fixture { ind_faces: Vec::new(), const_faces: Vec::new() };

    for d in env {
        let mut b = B::new();
        let imp = Imports::from(&mut b, &fx);
        let (arity, ind_node) = lower_ind_desc(d, &mut b, &imp);
        b.item(Role::Ti, Reach::Out, Wall::LI, d.univ_params as u8, arity, Body::Shown(ind_node));
        let face = commit(&mut st, b.close())
            .unwrap_or_else(|e| panic!("fixture inductive {} failed: {e:?}", d.name));
        fx.ind_faces.push((d.tag, face));
    }

    for c in sig {
        let mut b = B::new();
        let imp = Imports::from(&mut b, &fx);
        let sig_l = lower_dtm(&c.ty, &mut b, &imp);
        let body = match (&c.def, c.is_hidden) {
            (Some(def_tm), false) => Body::Shown(lower_dtm(def_tm, &mut b, &imp)),
            (Some(def_tm), true) => Body::Hidden(lower_dtm(def_tm, &mut b, &imp)),
            (None, _) => Body::Posited,
        };
        let wall = Wall::from_raw(c.wall).expect("valid wall");
        let role = if c.id == CID_HIDDEN_TRUE_PF { Role::Lv } else { Role::Yong };
        b.item(role, Reach::Out, wall, c.arity as u8, sig_l, body);
        let face = commit(&mut st, b.close())
            .unwrap_or_else(|e| panic!("fixture const {} failed: {e:?}", c.name));
        fx.const_faces.push((c.id, face));
    }

    (st, fx)
}

// ------------------------------------------------------------------ live evaluators

#[derive(Clone, Debug)]
struct Verdict {
    accepted: bool,
    detail: String,
}

#[derive(Clone, Debug)]
struct KernelV2Verdict {
    checked: bool,
    accepted: Option<bool>,
    detail: String,
}

fn wrap_ctx_pair(ctx: &[DCtxEntry], term: &DTm, ty: &DTm) -> (DTm, DTm) {
    let mut t = term.clone();
    let mut e = ty.clone();
    for entry in ctx {
        match entry {
            DCtxEntry::Bind(dom) => {
                t = DTm::lam(dom.clone(), t);
                e = DTm::pi(dom.clone(), e);
            }
            DCtxEntry::Defn(dty, val) => {
                t = DTm::let_(dty.clone(), val.clone(), t);
                e = DTm::let_(dty.clone(), val.clone(), e);
            }
        }
    }
    (t, e)
}

fn check_referee(st: &St, face: FaceId) -> KernelV2Verdict {
    match verify_unit_cone(st, &[face], None) {
        Ok(v) => KernelV2Verdict {
            checked: true,
            accepted: Some(true),
            detail: format!("verified_goals={}", v.goals.len()),
        },
        Err(e) => KernelV2Verdict {
            checked: true,
            accepted: Some(false),
            detail: format!("refused:{e}"),
        },
    }
}

fn eval_term(
    env: &[NIndDesc],
    sig: &[NConstDesc],
    wall: u8,
    univ_params: u8,
    ctx: &[DCtxEntry],
    term: &DTm,
    expected_ty: &DTm,
) -> (Verdict, KernelV2Verdict) {
    let (mut st, fx) = build_fixture(env, sig);
    let mut b = B::new();
    let imp = Imports::from(&mut b, &fx);
    let (wt, we) = wrap_ctx_pair(ctx, term, expected_ty);
    let sig_l = lower_dtm(&we, &mut b, &imp);
    let body_l = lower_dtm(&wt, &mut b, &imp);
    let w = Wall::from_raw(wall).expect("valid wall");
    b.item(Role::Yong, Reach::Out, w, univ_params, sig_l, Body::Shown(body_l));
    match commit(&mut st, b.close()) {
        Ok(face) => (
            Verdict { accepted: true, detail: "admitted".to_string() },
            check_referee(&st, face),
        ),
        Err(e) => (
            Verdict { accepted: false, detail: short_commit_err(&e) },
            KernelV2Verdict {
                checked: false,
                accepted: None,
                detail: "skipped_li_rejected".to_string(),
            },
        ),
    }
}

fn eval_conv(
    env: &[NIndDesc],
    sig: &[NConstDesc],
    wall: u8,
    univ_params: u8,
    ctx: &[DCtxEntry],
    lhs: &DTm,
    rhs: &DTm,
    conv_ty: &DTm,
    conv_lvl: &NLvl,
) -> (Verdict, KernelV2Verdict) {
    let eq_ty = DTm::apps(
        DTm::ind(TAG_EQ, vec![conv_lvl.clone()]),
        vec![conv_ty.clone(), lhs.clone(), rhs.clone()],
    );
    let refl_pf = DTm::apps(
        DTm::ctor(TAG_EQ, 0, vec![conv_lvl.clone()]),
        vec![conv_ty.clone(), lhs.clone()],
    );
    eval_term(env, sig, wall, univ_params, ctx, &refl_pf, &eq_ty)
}

/// Direct raw-conversion probe testing `daoli-wen-li::probe::conv_closed` AND
/// `daoli_kernel_v2::is_def_eq_with_ctx` on the sharp untyped-`η` boundary.
fn eval_raw_conv_eta_probe(
    env: &[NIndDesc],
    sig: &[NConstDesc],
    ctx: &[DCtxEntry],
    lhs: &DTm,
    rhs: &DTm,
) -> (Verdict, KernelV2Verdict) {
    let (st, fx) = build_fixture(env, sig);

    // 1. Live `daoli-wen-li::probe::conv_closed` on `λ Γ. lhs` vs `λ Γ. rhs`.
    let li_verdict = {
        let mut b = B::new();
        let imp = Imports::from(&mut b, &fx);
        let mut l_wrap = lhs.clone();
        let mut r_wrap = rhs.clone();
        for entry in ctx {
            match entry {
                DCtxEntry::Bind(dom) => {
                    l_wrap = DTm::lam(dom.clone(), l_wrap);
                    r_wrap = DTm::lam(dom.clone(), r_wrap);
                }
                DCtxEntry::Defn(dty, val) => {
                    l_wrap = DTm::let_(dty.clone(), val.clone(), l_wrap);
                    r_wrap = DTm::let_(dty.clone(), val.clone(), r_wrap);
                }
            }
        }
        let ll_raw = lower_dtm(&l_wrap, &mut b, &imp);
        let rl_raw = lower_dtm(&r_wrap, &mut b, &imp);
        // Anchor both nodes in an item so `Yun::close` retains them (items are not type-checked by `conv_closed`).
        b.item(Role::Yong, Reach::Out, Wall::LI, 0, ll_raw, Body::Shown(rl_raw));
        let cand = b.close();
        let meta = cand.items()[0];
        let ll = meta.sig;
        let Body::Shown(rl) = meta.body else {
            unreachable!("anchored Body::Shown");
        };
        let mut fuel = Fuel::new(FUEL);
        match conv_closed(&st.view(), &cand, ll, rl, &mut fuel) {
            Ok(true) => Verdict { accepted: true, detail: "probe_conv_closed_true".to_string() },
            Ok(false) => Verdict { accepted: false, detail: "probe_conv_closed_false".to_string() },
            Err(e) => Verdict { accepted: false, detail: format!("probe_conv_err:{e:?}") },
        }
    };

    // 2. Live `daoli_kernel_v2::is_def_eq_with_ctx` on the exact same `Nat`/`Bool` env!
    let kv2_verdict = {
        let nat_face = fx.ind_faces.iter().find(|&&(t, _)| t == TAG_NAT).unwrap().1;
        let bool_face = fx.ind_faces.iter().find(|&&(t, _)| t == TAG_BOOL).unwrap().1;
        let lin = linearize(&st, &[nat_face, bool_face], None).expect("linearize Nat+Bool");
        let nat_id = lin.const_id(nat_face, ItemIdx(0)).unwrap();
        let bool_id = lin.const_id(bool_face, ItemIdx(0)).unwrap();
        let mut budget: KernelBudget = generous_budget();
        let mut kenv = KEnv::new();
        for decl in lin.decls {
            kenv.add_decl(decl, &mut budget).expect("add Nat/Bool decl to kernel-v2 env");
        }
        let nat_k = KTerm::const_with(nat_id, vec![]);
        let bool_k = KTerm::const_with(bool_id, vec![]);
        let nn_k = KTerm::pi(RoleSlot::Value, nat_k.clone(), nat_k);
        // Γ = [f : Nat -> Nat]; lhs = λ (x : Bool). f x; rhs = f
        let kctx = vec![LocalEntry { ty: nn_k, val: None }];
        let klhs = KTerm::lam(RoleSlot::Value, bool_k, KTerm::app(KTerm::Var(1), KTerm::Var(0)));
        let krhs = KTerm::Var(0);
        match is_def_eq_with_ctx(&kenv, &kctx, &klhs, &krhs, &mut budget) {
            Ok(true) => KernelV2Verdict {
                checked: true,
                accepted: Some(true),
                detail: "is_def_eq_with_ctx_true".to_string(),
            },
            Ok(false) => KernelV2Verdict {
                checked: true,
                accepted: Some(false),
                detail: "is_def_eq_with_ctx_false".to_string(),
            },
            Err(e) => KernelV2Verdict {
                checked: true,
                accepted: Some(false),
                detail: format!("is_def_eq_err:{e:?}"),
            },
        }
    };

    (li_verdict, kv2_verdict)
}

fn eval_raw_ind_decl(
    env: &[NIndDesc],
    sig: &[NConstDesc],
    num_params: u16,
    arity: &RawTm,
    ctors: &[RawTm],
) -> (Verdict, KernelV2Verdict) {
    let (mut st, _fx) = build_fixture(env, sig);
    let mut b = B::new();
    let ar_l = arity.lower_li(&mut b);
    let ctor_ls: Vec<Local> = ctors.iter().map(|c| c.lower_li(&mut b)).collect();
    let ind_l = b.ind(700, num_params, ar_l, &ctor_ls);
    b.item(Role::Ti, Reach::Out, Wall::LI, 0, ar_l, Body::Shown(ind_l));
    match commit(&mut st, b.close()) {
        Ok(face) => (
            Verdict { accepted: true, detail: "admitted".to_string() },
            check_referee(&st, face),
        ),
        Err(e) => (
            Verdict { accepted: false, detail: short_commit_err(&e) },
            KernelV2Verdict {
                checked: false,
                accepted: None,
                detail: "skipped_li_rejected".to_string(),
            },
        ),
    }
}

fn eval_ind_desc_wf(
    env: &[NIndDesc],
    sig: &[NConstDesc],
    cand_ind: &NIndDesc,
) -> (Verdict, KernelV2Verdict) {
    let (mut st, fx) = build_fixture(env, sig);
    let mut b = B::new();
    let imp = Imports::from(&mut b, &fx);
    let (arity, ind_node) = lower_ind_desc(cand_ind, &mut b, &imp);
    b.item(Role::Ti, Reach::Out, Wall::LI, cand_ind.univ_params as u8, arity, Body::Shown(ind_node));
    match commit(&mut st, b.close()) {
        Ok(face) => (
            Verdict { accepted: true, detail: "admitted".to_string() },
            check_referee(&st, face),
        ),
        Err(e) => (
            Verdict { accepted: false, detail: short_commit_err(&e) },
            KernelV2Verdict {
                checked: false,
                accepted: None,
                detail: "skipped_li_rejected".to_string(),
            },
        ),
    }
}

/// Probe `Body::Hidden(Xing::Ind)` admission in `daoli-wen-li` and `daoli-wen-referee`.
fn eval_hidden_ind_decl(env: &[NIndDesc], sig: &[NConstDesc]) -> (Verdict, KernelV2Verdict) {
    let (mut st, _fx) = build_fixture(env, sig);
    let mut b = B::new();
    let ty0 = b.sort(Level::one());
    let s = b.selfi();
    let ind_l = b.ind(701, 0, ty0, &[s, s]);
    b.item(Role::Ti, Reach::Out, Wall::LI, 0, ty0, Body::Hidden(ind_l));
    match commit(&mut st, b.close()) {
        Ok(face) => {
            // Confirm constructor access on the hidden inductive fails with HiddenInductive.
            let mut b2 = B::new();
            let k = b2.import(face, 0);
            let h_ty = b2.ext(k, &[]);
            let h_c0 = b2.ector(k, 0, &[]);
            b2.item(Role::Yong, Reach::Out, Wall::LI, 0, h_ty, Body::Shown(h_c0));
            let ctor_blocked = matches!(
                commit(&mut st, b2.close()),
                Err(CommitError::Law(Rejection { error: daoli_wen_li::LiError::HiddenInductive, .. }))
            );
            let detail = if ctor_blocked {
                "admitted_hidden_ind_ctor_blocked_HiddenInductive".to_string()
            } else {
                "admitted_hidden_ind_ctor_NOT_blocked".to_string()
            };
            (Verdict { accepted: true, detail }, check_referee(&st, face))
        }
        Err(e) => (
            Verdict { accepted: false, detail: short_commit_err(&e) },
            KernelV2Verdict {
                checked: false,
                accepted: None,
                detail: "skipped_li_rejected".to_string(),
            },
        ),
    }
}

// ------------------------------------------------------------------ vector record

struct VectorOut {
    id: &'static str,
    category: &'static str,
    kind: &'static str,
    wall: u8,
    univ_params: u8,
    ctx: Vec<DCtxEntry>,
    payload_json: String,
    rust_wen_li: Verdict,
    rust_kernel_v2: KernelV2Verdict,
}

impl VectorOut {
    fn to_json(&self) -> String {
        let ctx_j = self.ctx.iter().map(DCtxEntry::to_json).collect::<Vec<_>>().join(",");
        let kv2_acc = match self.rust_kernel_v2.accepted {
            Some(true) => "true",
            Some(false) => "false",
            None => "null",
        };
        format!(
            concat!(
                "    {{\n",
                "      \"id\": \"{}\",\n",
                "      \"category\": \"{}\",\n",
                "      \"kind\": \"{}\",\n",
                "      \"wall\": {},\n",
                "      \"univ_params\": {},\n",
                "      \"ctx\": [{}],\n",
                "      \"payload\": {},\n",
                "      \"rust_wen_li\": {{\"accepted\": {}, \"detail\": \"{}\"}},\n",
                "      \"rust_kernel_v2\": {{\"checked\": {}, \"accepted\": {}, \"detail\": \"{}\"}}\n",
                "    }}"
            ),
            json_escape(self.id),
            json_escape(self.category),
            json_escape(self.kind),
            self.wall,
            self.univ_params,
            ctx_j,
            self.payload_json,
            self.rust_wen_li.accepted,
            json_escape(&self.rust_wen_li.detail),
            self.rust_kernel_v2.checked,
            kv2_acc,
            json_escape(&self.rust_kernel_v2.detail),
        )
    }
}

fn push_term(
    out: &mut Vec<VectorOut>,
    env: &[NIndDesc],
    sig: &[NConstDesc],
    id: &'static str,
    category: &'static str,
    wall: u8,
    univ_params: u8,
    ctx: Vec<DCtxEntry>,
    term: DTm,
    expected_ty: DTm,
) {
    let (li, kv2) = eval_term(env, sig, wall, univ_params, &ctx, &term, &expected_ty);
    let payload_json = format!(
        "{{\"term\":{},\"expected_ty\":{}}}",
        term.to_json(),
        expected_ty.to_json()
    );
    out.push(VectorOut {
        id,
        category,
        kind: "term",
        wall,
        univ_params,
        ctx,
        payload_json,
        rust_wen_li: li,
        rust_kernel_v2: kv2,
    });
}

fn push_conv(
    out: &mut Vec<VectorOut>,
    env: &[NIndDesc],
    sig: &[NConstDesc],
    id: &'static str,
    category: &'static str,
    wall: u8,
    univ_params: u8,
    ctx: Vec<DCtxEntry>,
    lhs: DTm,
    rhs: DTm,
    conv_ty: DTm,
    conv_lvl: NLvl,
) {
    let (li, kv2) =
        eval_conv(env, sig, wall, univ_params, &ctx, &lhs, &rhs, &conv_ty, &conv_lvl);
    let payload_json = format!(
        "{{\"lhs\":{},\"rhs\":{},\"conv_ty\":{},\"conv_lvl\":{}}}",
        lhs.to_json(),
        rhs.to_json(),
        conv_ty.to_json(),
        conv_lvl.to_json()
    );
    out.push(VectorOut {
        id,
        category,
        kind: "conv",
        wall,
        univ_params,
        ctx,
        payload_json,
        rust_wen_li: li,
        rust_kernel_v2: kv2,
    });
}

fn main() {
    let env = shared_env();
    let sig = shared_sig();
    let mut vecs: Vec<VectorOut> = Vec::with_capacity(36);

    let bool_t = DTm::ind(TAG_BOOL, vec![]);
    let nat_t = DTm::ind(TAG_NAT, vec![]);
    let true_t = DTm::ind(TAG_TRUE, vec![]);
    let false_t = DTm::ind(TAG_FALSE, vec![]);
    let b_false = DTm::ctor(TAG_BOOL, 0, vec![]);
    let b_true = DTm::ctor(TAG_BOOL, 1, vec![]);
    let n_zero = DTm::ctor(TAG_NAT, 0, vec![]);
    let n_succ = |x: DTm| DTm::app(DTm::ctor(TAG_NAT, 1, vec![]), x);
    let n_one = n_succ(n_zero.clone());
    let true_intro = DTm::ctor(TAG_TRUE, 0, vec![]);
    let u0 = NLvl::p(0);
    let u1 = NLvl::p(1);
    let u2 = NLvl::p(2);

    // =========================================================================
    // Category 1: Parameterized & Indexed Inductives (9 vectors)
    // =========================================================================

    // 1. Parameterized recursive List: len (cons zero nil) = succ zero via δ+ι
    {
        let nil_nat = DTm::app(DTm::ctor(TAG_LIST, 0, vec![NLvl::z()]), nat_t.clone());
        let cons_0 = DTm::apps(
            DTm::ctor(TAG_LIST, 1, vec![NLvl::z()]),
            vec![nat_t.clone(), n_zero.clone(), nil_nat],
        );
        let len_cons = DTm::apps(DTm::c(CID_LIST_LEN, vec![NLvl::z()]), vec![nat_t.clone(), cons_0]);
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "ind_list_cons_len_iota",
            "inductives",
            0,
            0,
            vec![],
            len_cons,
            n_one.clone(),
            nat_t.clone(),
            NLvl::one(),
        );
    }

    // 2. Indexed Eq.symm (universe-polymorphic u)
    {
        let eq_u = |a: DTm, x: DTm, y: DTm| {
            DTm::apps(DTm::ind(TAG_EQ, vec![u0.clone()]), vec![a, x, y])
        };
        let ty = DTm::pis(
            &[
                DTm::sort(u0.clone()),
                DTm::var(0),
                DTm::var(1),
                eq_u(DTm::var(2), DTm::var(1), DTm::var(0)),
            ],
            eq_u(DTm::var(3), DTm::var(1), DTm::var(2)),
        );
        let motive = DTm::lams(
            &[DTm::var(3), eq_u(DTm::var(4), DTm::var(3), DTm::var(0))],
            eq_u(DTm::var(5), DTm::var(1), DTm::var(4)),
        );
        let refl_a = DTm::apps(DTm::ctor(TAG_EQ, 0, vec![u0.clone()]), vec![DTm::var(3), DTm::var(2)]);
        let tm = DTm::lams(
            &[
                DTm::sort(u0.clone()),
                DTm::var(0),
                DTm::var(1),
                eq_u(DTm::var(2), DTm::var(1), DTm::var(0)),
            ],
            DTm::apps(
                DTm::rec(TAG_EQ, vec![NLvl::z(), u0.clone()]),
                vec![DTm::var(3), DTm::var(2), motive, refl_a, DTm::var(1), DTm::var(0)],
            ),
        );
        push_term(&mut vecs, &env, &sig, "ind_eq_symm_poly", "inductives", 0, 1, vec![], tm, ty);
    }

    // 3. Indexed Eq ι-reduction: Eq.rec ... refl ≡ refl
    {
        let eq0 = |a: DTm, x: DTm, y: DTm| {
            DTm::apps(DTm::ind(TAG_EQ, vec![NLvl::z()]), vec![a, x, y])
        };
        // Γ = [a : A, A : Prop] -> var 0 = a, var 1 = A
        let ctx = vec![DCtxEntry::Bind(DTm::var(0)), DCtxEntry::Bind(DTm::prop())];
        let motive = DTm::lams(
            &[DTm::var(1), eq0(DTm::var(2), DTm::var(1), DTm::var(0))],
            eq0(DTm::var(3), DTm::var(1), DTm::var(2)),
        );
        let refl_a = DTm::apps(DTm::ctor(TAG_EQ, 0, vec![NLvl::z()]), vec![DTm::var(1), DTm::var(0)]);
        let lhs = DTm::apps(
            DTm::rec(TAG_EQ, vec![NLvl::z(), NLvl::z()]),
            vec![DTm::var(1), DTm::var(0), motive, refl_a.clone(), DTm::var(0), refl_a.clone()],
        );
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "ind_eq_iota_refl_conv",
            "inductives",
            0,
            0,
            ctx,
            lhs,
            refl_a,
            eq0(DTm::var(1), DTm::var(0), DTm::var(0)),
            NLvl::z(),
        );
    }

    // 4. Dependent Sigma.{u, v} first projection (polymorphic u, v)
    {
        let su = u0.clone().s();
        let sv = u1.clone().s();
        let sigma_ab = |a: DTm, b: DTm| {
            DTm::apps(DTm::ind(TAG_SIGMA, vec![u0.clone(), u1.clone()]), vec![a, b])
        };
        let doms = vec![
            DTm::sort(su.clone()),
            DTm::pi(DTm::var(0), DTm::sort(sv)),
            sigma_ab(DTm::var(1), DTm::var(0)),
        ];
        let ty = DTm::pis(&doms, DTm::var(2));
        let motive = DTm::lam(sigma_ab(DTm::var(2), DTm::var(1)), DTm::var(3));
        let minor = DTm::lams(&[DTm::var(2), DTm::app(DTm::var(2), DTm::var(0))], DTm::var(1));
        let tm = DTm::lams(
            &doms,
            DTm::apps(
                DTm::rec(TAG_SIGMA, vec![su, u0.clone(), u1.clone()]),
                vec![DTm::var(2), DTm::var(1), motive, minor, DTm::var(0)],
            ),
        );
        push_term(
            &mut vecs,
            &env,
            &sig,
            "ind_sigma_fst_poly",
            "inductives",
            0,
            2,
            vec![],
            tm,
            ty,
        );
    }

    // 5. Dependent Sigma ι-reduction: fst (Sigma.mk zero true) ≡ zero
    {
        let const_bool = DTm::lam(nat_t.clone(), bool_t.clone());
        let sigma_nb = DTm::apps(
            DTm::ind(TAG_SIGMA, vec![NLvl::z(), NLvl::z()]),
            vec![nat_t.clone(), const_bool.clone()],
        );
        let mk_val = DTm::apps(
            DTm::ctor(TAG_SIGMA, 0, vec![NLvl::z(), NLvl::z()]),
            vec![nat_t.clone(), const_bool.clone(), n_zero.clone(), b_true.clone()],
        );
        let fst_app = DTm::apps(
            DTm::rec(TAG_SIGMA, vec![NLvl::one(), NLvl::z(), NLvl::z()]),
            vec![
                nat_t.clone(),
                const_bool,
                DTm::lam(sigma_nb, nat_t.clone()),
                DTm::lams(&[nat_t.clone(), bool_t.clone()], DTm::var(1)),
                mk_val,
            ],
        );
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "ind_sigma_fst_mk_iota",
            "inductives",
            0,
            0,
            vec![],
            fst_app,
            n_zero.clone(),
            nat_t.clone(),
            NLvl::one(),
        );
    }

    // 6. Indexed Vec: vec_is_nil (vcons zero false vnil) ≡ false
    {
        let vec_b = |k: DTm| DTm::apps(DTm::ind(TAG_VEC, vec![NLvl::z()]), vec![bool_t.clone(), k]);
        let vnil_b = DTm::app(DTm::ctor(TAG_VEC, 0, vec![NLvl::z()]), bool_t.clone());
        let vcons_f = DTm::apps(
            DTm::ctor(TAG_VEC, 1, vec![NLvl::z()]),
            vec![bool_t.clone(), n_zero.clone(), b_false.clone(), vnil_b],
        );
        let motive = DTm::lams(&[nat_t.clone(), vec_b(DTm::var(0))], bool_t.clone());
        let step = DTm::lams(
            &[nat_t.clone(), bool_t.clone(), vec_b(DTm::var(1)), bool_t.clone()],
            b_false.clone(),
        );
        let lhs = DTm::apps(
            DTm::rec(TAG_VEC, vec![NLvl::one(), NLvl::z()]),
            vec![bool_t.clone(), motive, b_true.clone(), step, n_one.clone(), vcons_f],
        );
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "ind_vec_indexed_is_nil_iota",
            "inductives",
            0,
            0,
            vec![],
            lhs,
            b_false.clone(),
            bool_t.clone(),
            NLvl::one(),
        );
    }

    // 7. Indexed Vec dependent head: motive branches on index `k` via `Nat.rec`
    {
        let vec_b = |k: DTm| DTm::apps(DTm::ind(TAG_VEC, vec![NLvl::z()]), vec![bool_t.clone(), k]);
        let vnil_b = DTm::app(DTm::ctor(TAG_VEC, 0, vec![NLvl::z()]), bool_t.clone());
        let vcons_t = DTm::apps(
            DTm::ctor(TAG_VEC, 1, vec![NLvl::z()]),
            vec![bool_t.clone(), n_zero.clone(), b_true.clone(), vnil_b],
        );
        // ty_of_k(k) := Nat.rec.{2} (λ _. Type 0) Nat (λ _ _. Bool) k
        let ty_of_k = |k: DTm| {
            DTm::apps(
                DTm::rec(TAG_NAT, vec![NLvl::two()]),
                vec![
                    DTm::lam(nat_t.clone(), DTm::ty0()),
                    nat_t.clone(),
                    DTm::lams(&[nat_t.clone(), DTm::ty0()], bool_t.clone()),
                    k,
                ],
            )
        };
        let motive = DTm::lams(&[nat_t.clone(), vec_b(DTm::var(0))], ty_of_k(DTm::var(1)));
        let step = DTm::lams(
            &[nat_t.clone(), bool_t.clone(), vec_b(DTm::var(1)), ty_of_k(DTm::var(2))],
            DTm::var(2),
        );
        let lhs = DTm::apps(
            DTm::rec(TAG_VEC, vec![NLvl::one(), NLvl::z()]),
            vec![bool_t.clone(), motive, n_zero.clone(), step, n_one.clone(), vcons_t],
        );
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "ind_vec_dependent_head_iota",
            "inductives",
            0,
            0,
            vec![],
            lhs,
            b_true.clone(),
            bool_t.clone(),
            NLvl::one(),
        );
    }

    // 8a. Positive `raw_ind_decl` calibration: uniform strictly-positive 1-param `RawList`
    {
        let arity = RawTm::pi(RawTm::Sort(NLvl::one()), RawTm::Sort(NLvl::one()));
        // nil : Π (A : Type 0), SelfInd A
        let nil_ctor = RawTm::pi(
            RawTm::Sort(NLvl::one()),
            RawTm::app(RawTm::SelfInd, RawTm::Var(0)),
        );
        // cons : Π (A : Type 0), A → SelfInd A → SelfInd A
        let cons_ctor = RawTm::pi(
            RawTm::Sort(NLvl::one()),
            RawTm::pi(
                RawTm::Var(0),
                RawTm::pi(
                    RawTm::app(RawTm::SelfInd, RawTm::Var(1)),
                    RawTm::app(RawTm::SelfInd, RawTm::Var(2)),
                ),
            ),
        );
        let (li, kv2) =
            eval_raw_ind_decl(&env, &sig, 1, &arity, &[nil_ctor.clone(), cons_ctor.clone()]);
        let payload_json = format!(
            "{{\"num_params\":1,\"arity\":{},\"ctors\":[{},{}]}}",
            arity.to_json(),
            nil_ctor.to_json(),
            cons_ctor.to_json()
        );
        vecs.push(VectorOut {
            id: "ind_raw_uniform_param_list_accept",
            category: "inductives",
            kind: "raw_ind_decl",
            wall: 0,
            univ_params: 0,
            ctx: vec![],
            payload_json,
            rust_wen_li: li,
            rust_kernel_v2: kv2,
        });
    }

    // 8b. Positive `ind_desc_wf` calibration: valid `GoodBox : Type 0` with `Nat : Type 0` field
    {
        let good_box = NIndDesc {
            tag: 20,
            name: "GoodBox",
            univ_params: 0,
            params: vec![],
            indices: vec![],
            result_lvl: NLvl::one(),
            ctors: vec![NCtorDesc {
                fields: vec![NDescField::Plain { ty: nat_t.clone(), lvl: NLvl::one() }],
                ret_indices: vec![],
            }],
            large_elim: true,
        };
        let (li, kv2) = eval_ind_desc_wf(&env, &sig, &good_box);
        vecs.push(VectorOut {
            id: "ind_desc_wf_valid_box_accept",
            category: "inductives",
            kind: "ind_desc_wf",
            wall: 0,
            univ_params: 0,
            ctx: vec![],
            payload_json: good_box.to_json(),
            rust_wen_li: li,
            rust_kernel_v2: kv2,
        });
    }

    // 8. DE-29: Non-uniform parameter in recursive field: Π (A : Type 0), SelfInd Prop → SelfInd A
    {
        let arity = RawTm::pi(RawTm::Sort(NLvl::one()), RawTm::Sort(NLvl::one()));
        let bad_ctor = RawTm::pi(
            RawTm::Sort(NLvl::one()),
            RawTm::pi(
                RawTm::app(RawTm::SelfInd, RawTm::Sort(NLvl::z())),
                RawTm::app(RawTm::SelfInd, RawTm::Var(1)),
            ),
        );
        let (li, kv2) = eval_raw_ind_decl(&env, &sig, 1, &arity, &[bad_ctor.clone()]);
        let payload_json = format!(
            "{{\"num_params\":1,\"arity\":{},\"ctors\":[{}]}}",
            arity.to_json(),
            bad_ctor.to_json()
        );
        vecs.push(VectorOut {
            id: "ind_de29_non_uniform_field_param_reject",
            category: "inductives",
            kind: "raw_ind_decl",
            wall: 0,
            univ_params: 0,
            ctx: vec![],
            payload_json,
            rust_wen_li: li,
            rust_kernel_v2: kv2,
        });
    }

    // 9. DE-29: Non-uniform parameter in return head: Π (A : Type 0), SelfInd Prop
    {
        let arity = RawTm::pi(RawTm::Sort(NLvl::one()), RawTm::Sort(NLvl::one()));
        let bad_ctor = RawTm::pi(
            RawTm::Sort(NLvl::one()),
            RawTm::app(RawTm::SelfInd, RawTm::Sort(NLvl::z())),
        );
        let (li, kv2) = eval_raw_ind_decl(&env, &sig, 1, &arity, &[bad_ctor.clone()]);
        let payload_json = format!(
            "{{\"num_params\":1,\"arity\":{},\"ctors\":[{}]}}",
            arity.to_json(),
            bad_ctor.to_json()
        );
        vecs.push(VectorOut {
            id: "ind_de29_non_uniform_return_param_reject",
            category: "inductives",
            kind: "raw_ind_decl",
            wall: 0,
            univ_params: 0,
            ctx: vec![],
            payload_json,
            rust_wen_li: li,
            rust_kernel_v2: kv2,
        });
    }

    // =========================================================================
    // Category 2: Checked `Hidden` Definitions (5 vectors)
    // =========================================================================

    // 10. Public signature of checked Hidden pure-理 definition is usable
    push_term(
        &mut vecs,
        &env,
        &sig,
        "hidden_li_public_sig_accept",
        "hidden",
        0,
        0,
        vec![],
        DTm::app(DTm::c(CID_HIDDEN_NAT_ID, vec![]), n_zero.clone()),
        nat_t.clone(),
    );

    // 11. Public signature of checked Hidden theorem (Role::Lv) is usable
    push_term(
        &mut vecs,
        &env,
        &sig,
        "hidden_li_theorem_sig_accept",
        "hidden",
        0,
        0,
        vec![],
        DTm::c(CID_HIDDEN_TRUE_PF, vec![]),
        true_t.clone(),
    );

    // 12. Hidden definition must NEVER unfold to its body in conversion
    push_conv(
        &mut vecs,
        &env,
        &sig,
        "hidden_li_unfold_refused_conv",
        "hidden",
        0,
        0,
        vec![],
        DTm::app(DTm::c(CID_HIDDEN_NAT_ID, vec![]), n_zero.clone()),
        n_zero.clone(),
        nat_t.clone(),
        NLvl::one(),
    );

    // 13. Hidden head still supports neutral congruence (reduces argument without unfolding head)
    push_conv(
        &mut vecs,
        &env,
        &sig,
        "hidden_li_neutral_arg_congruence",
        "hidden",
        0,
        0,
        vec![],
        DTm::app(
            DTm::c(CID_HIDDEN_NAT_ID, vec![]),
            DTm::app(DTm::lam(nat_t.clone(), DTm::var(0)), n_zero.clone()),
        ),
        DTm::app(DTm::c(CID_HIDDEN_NAT_ID, vec![]), n_zero.clone()),
        nat_t.clone(),
        NLvl::one(),
    );

    // 14. DOCUMENTED DIVERGENCE: `Body::Hidden(Ind)` in `daoli-wen-li` vs `DescIndEnv` in `XingDesc`
    {
        let (li, kv2) = eval_hidden_ind_decl(&env, &sig);
        vecs.push(VectorOut {
            id: "hidden_inductive_body_boundary",
            category: "hidden",
            kind: "hidden_ind_decl",
            wall: 0,
            univ_params: 0,
            ctx: vec![],
            payload_json: "{\"note\":\"Body::Hidden(Ind(Bool))\"}".to_string(),
            rust_wen_li: li,
            rust_kernel_v2: kv2,
        });
    }

    // =========================================================================
    // Category 3: Universe Polymorphism & Level Algebra (7 vectors)
    // =========================================================================

    // 15. `poly_cast.{0}` at Prop (u=0) reduces by ι to `True.intro`
    {
        let refl_prop = DTm::apps(
            DTm::ctor(TAG_EQ, 0, vec![NLvl::one()]),
            vec![DTm::prop(), true_t.clone()],
        );
        let cast_prop = DTm::apps(
            DTm::c(CID_POLY_CAST, vec![NLvl::z()]),
            vec![true_t.clone(), true_t.clone(), refl_prop, true_intro.clone()],
        );
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "univ_poly_cast_level0_prop_iota",
            "universe_levels",
            0,
            0,
            vec![],
            cast_prop,
            true_intro.clone(),
            true_t.clone(),
            NLvl::z(),
        );
    }

    // 16. `poly_cast.{1}` at Type 0 (u=1) reduces by ι to `zero`
    {
        let refl_t0 = DTm::apps(
            DTm::ctor(TAG_EQ, 0, vec![NLvl::two()]),
            vec![DTm::ty0(), nat_t.clone()],
        );
        let cast_nat = DTm::apps(
            DTm::c(CID_POLY_CAST, vec![NLvl::one()]),
            vec![nat_t.clone(), nat_t.clone(), refl_t0, n_zero.clone()],
        );
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "univ_poly_cast_level1_type0_iota",
            "universe_levels",
            0,
            0,
            vec![],
            cast_nat,
            n_zero.clone(),
            nat_t.clone(),
            NLvl::one(),
        );
    }

    // 17. `poly_cast.{2}` at Type 1 (u=2) casting `Bool : Type 0`
    {
        let refl_t1 = DTm::apps(
            DTm::ctor(TAG_EQ, 0, vec![NLvl::three()]),
            vec![DTm::sort(NLvl::two()), DTm::ty0()],
        );
        let cast_ty = DTm::apps(
            DTm::c(CID_POLY_CAST, vec![NLvl::two()]),
            vec![DTm::ty0(), DTm::ty0(), refl_t1, bool_t.clone()],
        );
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "univ_poly_cast_level2_type1_iota",
            "universe_levels",
            0,
            0,
            vec![],
            cast_ty,
            bool_t.clone(),
            DTm::ty0(),
            NLvl::two(),
        );
    }

    // 18. Semantic level commutativity: `Sort (max u v) : Sort (succ (max v u))`
    push_term(
        &mut vecs,
        &env,
        &sig,
        "univ_level_max_comm_accept",
        "universe_levels",
        0,
        2,
        vec![],
        DTm::sort(NLvl::max(u0.clone(), u1.clone())),
        DTm::sort(NLvl::max(u1.clone(), u0.clone()).s()),
    );

    // 19. Semantic `imax` associativity: `Sort (imax u (imax v w)) : Sort (succ (imax (max u v) w))`
    push_term(
        &mut vecs,
        &env,
        &sig,
        "univ_level_imax_assoc_accept",
        "universe_levels",
        0,
        3,
        vec![],
        DTm::sort(NLvl::imax(u0.clone(), NLvl::imax(u1.clone(), u2.clone()))),
        DTm::sort(NLvl::imax(NLvl::max(u0.clone(), u1.clone()), u2).s()),
    );

    // 20. Negative semantic level check: `imax u v != imax v u`
    push_term(
        &mut vecs,
        &env,
        &sig,
        "univ_level_imax_comm_reject",
        "universe_levels",
        0,
        2,
        vec![],
        DTm::sort(NLvl::imax(u0.clone(), u1.clone())),
        DTm::sort(NLvl::imax(u1.clone(), u0.clone()).s()),
    );

    // 21. DOCUMENTED DIVERGENCE: 13 distinct `imax`-RHS params (> Lean `maxSplitParams = 12`, <= Rust 32)
    {
        let mut rhs_asc = NLvl::p(1);
        for i in 2..=13u32 {
            rhs_asc = NLvl::max(rhs_asc, NLvl::p(i));
        }
        let mut rhs_desc = NLvl::p(13);
        for i in (1..=12u32).rev() {
            rhs_desc = NLvl::max(rhs_desc, NLvl::p(i));
        }
        let l_lhs = NLvl::imax(NLvl::p(0), rhs_asc);
        let l_rhs = NLvl::imax(NLvl::p(0), rhs_desc).s();
        push_term(
            &mut vecs,
            &env,
            &sig,
            "univ_level_split_13_params_divergence",
            "universe_levels",
            0,
            14,
            vec![],
            DTm::sort(l_lhs),
            DTm::sort(l_rhs),
        );
    }

    // =========================================================================
    // Category 4: Type-Directed vs Untyped `η` Conversion (5 vectors)
    // =========================================================================

    // 22. Agreed typed `η`: `λ (x : Nat). f x ≡ f : Nat → Nat`
    {
        let nn = DTm::pi(nat_t.clone(), nat_t.clone());
        let ctx = vec![DCtxEntry::Bind(nn.clone())];
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "eta_typed_lam_vs_var_accept",
            "eta_conversion",
            0,
            0,
            ctx,
            DTm::lam(nat_t.clone(), DTm::app(DTm::var(1), DTm::var(0))),
            DTm::var(0),
            nn,
            NLvl::one(),
        );
    }

    // 23. Agreed curried double `η`: `λ x y. g x y ≡ g : Nat → Bool → Nat`
    {
        let nbn = DTm::pi(nat_t.clone(), DTm::pi(bool_t.clone(), nat_t.clone()));
        let ctx = vec![DCtxEntry::Bind(nbn.clone())];
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "eta_typed_nested_curried_accept",
            "eta_conversion",
            0,
            0,
            ctx,
            DTm::lams(
                &[nat_t.clone(), bool_t.clone()],
                DTm::apps(DTm::var(2), vec![DTm::var(1), DTm::var(0)]),
            ),
            DTm::var(0),
            nbn,
            NLvl::one(),
        );
    }

    // 24. Agreed `η` against an opaque `Hidden` constant: `λ x. hidden_nat_id x ≡ hidden_nat_id`
    {
        let nn = DTm::pi(nat_t.clone(), nat_t.clone());
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "eta_typed_hidden_const_accept",
            "eta_conversion",
            0,
            0,
            vec![],
            DTm::lam(nat_t.clone(), DTm::app(DTm::c(CID_HIDDEN_NAT_ID, vec![]), DTm::var(0))),
            DTm::c(CID_HIDDEN_NAT_ID, vec![]),
            nn,
            NLvl::one(),
        );
    }

    // 25. Full typechecker safety check: ill-typed wrong-domain `λ (x : Bool). f x` rejected by ALL
    {
        let nn = DTm::pi(nat_t.clone(), nat_t.clone());
        let ctx = vec![DCtxEntry::Bind(nn.clone())];
        push_term(
            &mut vecs,
            &env,
            &sig,
            "eta_wrong_dom_rejected_by_full_typechecker",
            "eta_conversion",
            0,
            0,
            ctx,
            DTm::lam(bool_t.clone(), DTm::app(DTm::var(1), DTm::var(0))),
            nn,
        );
    }

    // 26. DOCUMENTED DIVERGENCE: raw conversion oracle `η` with wrong lambda domain `Bool` vs `Nat`
    //     Lean `dConvFuel` (type-directed) rejects; Rust `nbe::conv_` & `daoli-kernel-v2::is_def_eq` accept.
    {
        let nn = DTm::pi(nat_t.clone(), nat_t.clone());
        let ctx = vec![DCtxEntry::Bind(nn.clone())];
        let lhs = DTm::lam(bool_t.clone(), DTm::app(DTm::var(1), DTm::var(0)));
        let rhs = DTm::var(0);
        let (li, kv2) = eval_raw_conv_eta_probe(&env, &sig, &ctx, &lhs, &rhs);
        let payload_json = format!(
            "{{\"lhs\":{},\"rhs\":{},\"conv_ty\":{}}}",
            lhs.to_json(),
            rhs.to_json(),
            nn.to_json()
        );
        vecs.push(VectorOut {
            id: "eta_untyped_nbe_wrong_dom_divergence",
            category: "eta_conversion",
            kind: "raw_conv",
            wall: 0,
            univ_params: 0,
            ctx,
            payload_json,
            rust_wen_li: li,
            rust_kernel_v2: kv2,
        });
    }

    // =========================================================================
    // Category 5: `WallMask.li` vs `WallMask.yun` & Wall Taint (5 vectors)
    // =========================================================================

    // 27. `fix` rejected under `WallMask.li` (wall = 0)
    {
        let nn = DTm::pi(nat_t.clone(), nat_t.clone());
        let fx_tm = DTm::fix(nn.clone(), DTm::lam(nat_t.clone(), DTm::app(DTm::var(1), DTm::var(0))));
        push_term(
            &mut vecs,
            &env,
            &sig,
            "wall_fix_rejected_in_li",
            "walls",
            0,
            0,
            vec![],
            fx_tm,
            nn,
        );
    }

    // 28. `fix` accepted under `WallMask.yun` (wall = 8), refused by pure-理 referee
    {
        let bb = DTm::pi(bool_t.clone(), bool_t.clone());
        let fx_tm =
            DTm::fix(bb.clone(), DTm::lam(bool_t.clone(), DTm::app(DTm::var(1), DTm::var(0))));
        push_term(
            &mut vecs,
            &env,
            &sig,
            "wall_fix_accepted_in_yun_refused_by_referee",
            "walls",
            8,
            0,
            vec![],
            fx_tm,
            bb,
        );
    }

    // 29. `fix` stays opaque (does NOT unfold) even under `WallMask.yun`
    {
        let loop_n = DTm::fix(nat_t.clone(), n_succ(DTm::var(0)));
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "wall_fix_opaque_no_unfold_in_yun",
            "walls",
            8,
            0,
            vec![],
            loop_n.clone(),
            n_succ(loop_n),
            nat_t.clone(),
            NLvl::one(),
        );
    }

    // 30. Mixed-wall zero-pollution: referencing `yan_nat` (wall=1) rejected under `WallMask.li`
    push_term(
        &mut vecs,
        &env,
        &sig,
        "wall_mixed_yan_ref_rejected_in_li",
        "walls",
        0,
        0,
        vec![],
        DTm::c(CID_YAN_NAT, vec![]),
        nat_t.clone(),
    );

    // 31. Mixed-wall `YAN | YUN` (wall=9): `yun_loop yan_nat : Nat` accepted, refused by referee
    push_term(
        &mut vecs,
        &env,
        &sig,
        "wall_mixed_yan_yun_accepted_refused_by_referee",
        "walls",
        9,
        0,
        vec![],
        DTm::app(DTm::c(CID_YUN_LOOP, vec![]), DTm::c(CID_YAN_NAT, vec![])),
        nat_t.clone(),
    );

    // =========================================================================
    // Category 6: Negative Rejections (6 vectors)
    // =========================================================================

    // 32. Bad constructor field universe: `BadBox : Type 0` containing field `A : Type 0` (Sort 2 > Sort 1)
    {
        let bad_box = NIndDesc {
            tag: 20,
            name: "BadBox",
            univ_params: 0,
            params: vec![],
            indices: vec![],
            result_lvl: NLvl::one(),
            ctors: vec![NCtorDesc {
                fields: vec![NDescField::Plain { ty: DTm::ty0(), lvl: NLvl::two() }],
                ret_indices: vec![],
            }],
            large_elim: true,
        };
        let (li, kv2) = eval_ind_desc_wf(&env, &sig, &bad_box);
        vecs.push(VectorOut {
            id: "neg_bad_ctor_field_universe",
            category: "negative",
            kind: "ind_desc_wf",
            wall: 0,
            univ_params: 0,
            ctx: vec![],
            payload_json: bad_box.to_json(),
            rust_wen_li: li,
            rust_kernel_v2: kv2,
        });
    }

    // 33. Illegal `Prop` large elimination on 2-ctor `Or`: supplying motive level `Type 0` (arity 1 != 0)
    {
        let or_tt = DTm::apps(DTm::ind(TAG_OR, vec![]), vec![true_t.clone(), true_t.clone()]);
        let inl_t = DTm::apps(
            DTm::ctor(TAG_OR, 0, vec![]),
            vec![true_t.clone(), true_t.clone(), true_intro.clone()],
        );
        let bad_elim = DTm::apps(
            DTm::rec(TAG_OR, vec![NLvl::one()]),
            vec![
                true_t.clone(),
                true_t.clone(),
                DTm::lam(or_tt, bool_t.clone()),
                DTm::lam(true_t.clone(), b_false.clone()),
                DTm::lam(true_t.clone(), b_true.clone()),
                inl_t,
            ],
        );
        push_term(
            &mut vecs,
            &env,
            &sig,
            "neg_prop_large_elim_or_bad_level_arity",
            "negative",
            0,
            0,
            vec![],
            bad_elim,
            bool_t.clone(),
        );
    }

    // 34. Illegal `Prop` large elimination on `Or`: 0 level args, motive returns `Bool : Type 0` instead of `Prop`
    {
        let or_tt = DTm::apps(DTm::ind(TAG_OR, vec![]), vec![true_t.clone(), true_t.clone()]);
        let inl_t = DTm::apps(
            DTm::ctor(TAG_OR, 0, vec![]),
            vec![true_t.clone(), true_t.clone(), true_intro.clone()],
        );
        let bad_elim = DTm::apps(
            DTm::rec(TAG_OR, vec![]),
            vec![
                true_t.clone(),
                true_t.clone(),
                DTm::lam(or_tt, bool_t.clone()),
                DTm::lam(true_t.clone(), b_false.clone()),
                DTm::lam(true_t.clone(), b_true.clone()),
                inl_t,
            ],
        );
        push_term(
            &mut vecs,
            &env,
            &sig,
            "neg_prop_large_elim_or_motive_type_mismatch",
            "negative",
            0,
            0,
            vec![],
            bad_elim,
            bool_t.clone(),
        );
    }

    // 35. Type mismatch: `Bool.true` checked against `Nat`
    push_term(
        &mut vecs,
        &env,
        &sig,
        "neg_type_mismatch_bool_as_nat",
        "negative",
        0,
        0,
        vec![],
        b_true,
        nat_t.clone(),
    );

    // 36. Unbound variable: `var 0` in empty context checked against `Nat`
    push_term(
        &mut vecs,
        &env,
        &sig,
        "neg_unbound_var",
        "negative",
        0,
        0,
        vec![],
        DTm::var(0),
        nat_t,
    );

    // 37. Non-positive inductive declaration: `(SelfInd → Prop) → SelfInd`
    {
        let arity = RawTm::Sort(NLvl::one());
        let bad_ctor = RawTm::pi(
            RawTm::pi(RawTm::SelfInd, RawTm::Sort(NLvl::z())),
            RawTm::SelfInd,
        );
        let (li, kv2) = eval_raw_ind_decl(&env, &sig, 0, &arity, &[bad_ctor.clone()]);
        let payload_json = format!(
            "{{\"num_params\":0,\"arity\":{},\"ctors\":[{}]}}",
            arity.to_json(),
            bad_ctor.to_json()
        );
        vecs.push(VectorOut {
            id: "neg_non_positive_ind_decl",
            category: "negative",
            kind: "raw_ind_decl",
            wall: 0,
            univ_params: 0,
            ctx: vec![],
            payload_json,
            rust_wen_li: li,
            rust_kernel_v2: kv2,
        });
    }

    // 38. Local transparent `let` in dependent type + `False` large-elim into `Type 0` (positive sanity!)
    {
        let let_ty = DTm::let_(DTm::ty0(), bool_t.clone(), DTm::pi(DTm::var(0), DTm::var(1)));
        let false_elim = DTm::lams(
            &[false_t.clone()],
            DTm::apps(
                DTm::rec(TAG_FALSE, vec![NLvl::one()]),
                vec![DTm::lam(false_t, let_ty.clone()), DTm::var(0)],
            ),
        );
        push_term(
            &mut vecs,
            &env,
            &sig,
            "ind_false_large_elim_into_let_type",
            "inductives",
            0,
            0,
            vec![],
            false_elim,
            DTm::pi(DTm::ind(TAG_FALSE, vec![]), let_ty),
        );
    }

    // 39. Local transparent `DCtxEntry::Defn` ζ-reduction in context (`let x : Nat := zero in x ≡ zero`)
    {
        let nat_t2 = DTm::ind(TAG_NAT, vec![]);
        let ctx = vec![DCtxEntry::Defn(nat_t2.clone(), n_zero.clone())];
        push_conv(
            &mut vecs,
            &env,
            &sig,
            "ind_local_let_defn_ctx_zeta",
            "inductives",
            0,
            0,
            ctx,
            DTm::var(0),
            n_zero,
            nat_t2,
            NLvl::one(),
        );
    }

    // Emit deterministic JSON
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str("  \"schema\": \"xing-gen2-vectors/v1\",\n");
    out.push_str(&format!("  \"fuel\": {LEAN_FUEL},\n"));
    out.push_str("  \"env\": [\n");
    for (i, e) in env.iter().enumerate() {
        let comma = if i + 1 < env.len() { "," } else { "" };
        out.push_str(&format!("    {}{comma}\n", e.to_json()));
    }
    out.push_str("  ],\n");
    out.push_str("  \"sig\": [\n");
    for (i, s) in sig.iter().enumerate() {
        let comma = if i + 1 < sig.len() { "," } else { "" };
        out.push_str(&format!("    {}{comma}\n", s.to_json()));
    }
    out.push_str("  ],\n");
    out.push_str("  \"vectors\": [\n");
    for (i, v) in vecs.iter().enumerate() {
        let comma = if i + 1 < vecs.len() { "," } else { "" };
        out.push_str(&format!("{}{comma}\n", v.to_json()));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");
    print!("{out}");
}
