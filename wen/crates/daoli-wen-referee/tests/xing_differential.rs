//! Comprehensive differential & adversarial harness comparing `daoli-wen-skin` +
//! `daoli-wen-li::WenLiLaw` (NbE) against the independent referee
//! `daoli-wen-referee` (frozen `daoli-kernel-v2`).
//!
//! Coverage (52 cases):
//! - 26 positive pure-`理` cases (compiled via `GeneralSession::with_bootstrap()`
//!   or direct `CandidateZi<Xing>` units, admitted by `WenLiLaw`, independently
//!   verified by `verify_unit_cone` / `referee_verify_zi`, with zero-axiom
//!   `import Init` Lean 4 export checks on key cases).
//! - 8 wall-gated cases (4-bit `Wall` taint propagation, `Fix` gated strictly
//!   on `Wall::YUN`, `FixOutsideYun` across `LI`/`YAN`/`YUAN`/`WEN`,
//!   `FixInHiddenLv`, and referee fail-closed refusal of `运`/`验`/`愿`/`闻`).
//! - 18 negative adversarial cases checking exact `LiError` / `CommitError` /
//!   `GeneralError` rejection codes (`NonPositive`, `CtorUniverse`,
//!   `TypeMismatch`, `BadCtorReturn`, `FixOutsideYun`, `PositedUnderLi`,
//!   Prop large-elimination on `Or`, `UnboundVar`, `ForwardItemRef`,
//!   `HiddenInductive`, `LvNotProp`, `SelfIndEscape`, `IndNotAtRoot`,
//!   `FaceRefersInterior`).

use daoli_wen_li::{Level, LiError, Rejection, WenLiLaw, Xing};
use daoli_wen_referee::{referee_verify_zi, verify_unit_cone, RefereeError};
use daoli_wen_skin::classical::general::GeneralSession;
use daoli_wen_ti::{
    Body, CandidateZi, CommitError, Delta, FaceId, Fuel, ImportIdx, ItemIdx, ItemMeta, Law, Local,
    Reach, Role, Store, Wall, Yun,
};

const FUEL: u64 = 500_000_000;

type St = Store<Xing, WenLiLaw>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Category {
    PureLi,
    WallGated,
    Negative,
}

impl Category {
    pub fn as_str(self) -> &'static str {
        match self {
            Category::PureLi => "pure_li",
            Category::WallGated => "wall_gated",
            Category::Negative => "negative",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseResult {
    pub id: &'static str,
    pub category: Category,
    pub agreed: bool,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuiteReport {
    pub total: usize,
    pub pure_li_referee_agreed: usize,
    pub wall_gated_checked: usize,
    pub negative_rejected_as_expected: usize,
    pub mismatches: usize,
    pub cases: Vec<CaseResult>,
}

// ------------------------------------------------------------------ raw builder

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
    #[allow(dead_code)]
    fn ictor(&mut self, item: u16, c: u16, ls: &[Level]) -> Local {
        self.n(Xing::ItemCtor { item: ItemIdx(item), ctor_idx: c, levels: ls.into() })
    }
    fn ector(&mut self, import: ImportIdx, c: u16, ls: &[Level]) -> Local {
        self.n(Xing::ExtCtor { import, ctor_idx: c, levels: ls.into() })
    }
    fn irec(&mut self, item: u16, ls: &[Level]) -> Local {
        self.n(Xing::ItemRec { item: ItemIdx(item), levels: ls.into() })
    }
    fn erec(&mut self, import: ImportIdx, ls: &[Level]) -> Local {
        self.n(Xing::ExtRec { import, levels: ls.into() })
    }
    fn ind(&mut self, tag: u16, num_params: u16, arity: Local, ctors: &[Local]) -> Local {
        self.n(Xing::Ind { tag, num_params, arity, ctor_tys: ctors.into() })
    }
    fn selfi(&mut self) -> Local {
        self.n(Xing::SelfInd)
    }
    fn fix(&mut self, ty: Local, body: Local) -> Local {
        self.n(Xing::Fix { ty, body })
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

fn l0() -> Level {
    Level::Zero
}
fn l1() -> Level {
    Level::one()
}
fn l2() -> Level {
    Level::succ(Level::one())
}
fn lu() -> Level {
    Level::Param(0)
}
fn lv() -> Level {
    Level::Param(1)
}

fn commit(st: &mut St, c: CandidateZi<Xing>) -> Result<FaceId, CommitError<Rejection>> {
    st.commit(Delta::Ning(c), &mut Fuel::new(FUEL)).map(|r| r.face)
}

fn commit_ok(st: &mut St, c: CandidateZi<Xing>) -> FaceId {
    commit(st, c).expect("expected commit ok")
}

fn check_law_only(st: &St, c: &CandidateZi<Xing>) -> Result<(), Rejection> {
    WenLiLaw.admit(&st.view(), c, &mut Fuel::new(FUEL))
}

fn is_law_err(r: Result<FaceId, CommitError<Rejection>>, expected: LiError) -> Result<(), String> {
    match r {
        Err(CommitError::Law(Rejection { error, .. })) if error == expected => Ok(()),
        other => Err(format!("expected LiError::{expected:?}, got {other:?}")),
    }
}

// ------------------------------------------------------------------ skin helper

fn run_skin_pure_li(src: &str, check_lean_export: bool) -> Result<String, String> {
    let mut sess = GeneralSession::with_bootstrap().map_err(|e| format!("bootstrap: {e}"))?;
    let bundle = sess.compile(src).map_err(|e| format!("skin compile failed: {e}"))?;
    if bundle.chapters.is_empty() {
        return Err("no chapters compiled".into());
    }
    let ch = bundle.chapters.last().unwrap();
    let verdict = verify_unit_cone(sess.store(), &[ch.face], None)
        .map_err(|e| format!("referee rejected pure-li chapter {}: {e}", ch.id))?;
    if verdict.goals.is_empty() {
        return Err(format!("chapter {} produced zero Out goals", ch.id));
    }
    if check_lean_export {
        let last = verdict.goals.last().unwrap();
        let lean = verdict
            .export_lean4(last.face, last.item)
            .map_err(|e| format!("lean4 export failed: {e}"))?;
        if !lean.starts_with("import Init\n") {
            return Err("lean4 export missing `import Init` header".into());
        }
    }
    Ok(format!("goals={} decls={}", verdict.goals.len(), verdict.linear.decls.len()))
}

fn run_raw_pure_li(
    build: impl FnOnce(&mut St) -> Result<FaceId, CommitError<Rejection>>,
    check_lean_export: bool,
) -> Result<String, String> {
    let mut st = St::new(WenLiLaw);
    let face = build(&mut st).map_err(|e| format!("commit failed: {e:?}"))?;
    let verdict =
        verify_unit_cone(&st, &[face], None).map_err(|e| format!("referee rejected: {e}"))?;
    if check_lean_export {
        let last = verdict.goals.last().unwrap();
        let lean = verdict
            .export_lean4(last.face, last.item)
            .map_err(|e| format!("lean4 export failed: {e}"))?;
        if !lean.starts_with("import Init\n") {
            return Err("lean4 export missing `import Init` header".into());
        }
    }
    Ok(format!("goals={} decls={}", verdict.goals.len(), verdict.linear.decls.len()))
}

fn record(
    cases: &mut Vec<CaseResult>,
    id: &'static str,
    category: Category,
    outcome: Result<String, String>,
) {
    match outcome {
        Ok(detail) => cases.push(CaseResult { id, category, agreed: true, detail }),
        Err(detail) => cases.push(CaseResult { id, category, agreed: false, detail }),
    }
}

// ------------------------------------------------------------------ reusable raw fixtures

fn make_nat_unit(st: &mut St) -> FaceId {
    let mut b = B::new();
    let (ty, s) = (b.ty(), b.selfi());
    let succ_t = b.pi(s, s);
    let nat = b.ind(100, 0, ty, &[s, succ_t]);
    b.out(Role::Ti, 0, ty, Body::Shown(nat));
    commit_ok(st, b.close())
}

fn make_or_unit(st: &mut St) -> FaceId {
    let mut b = B::new();
    let [v0, v1, v2] = [0, 1, 2].map(|i| b.v(i));
    let (prop, s) = (b.prop(), b.selfi());
    let ar = b.pis(&[prop, prop], prop);
    let ret = b.apps(s, &[v2, v1]);
    let inl = b.pis(&[prop, prop, v1], ret);
    let inr = b.pis(&[prop, prop, v0], ret);
    let or_ind = b.ind(200, 2, ar, &[inl, inr]);
    b.out(Role::Ti, 0, ar, Body::Shown(or_ind));
    commit_ok(st, b.close())
}

fn make_eq_unit(st: &mut St) -> FaceId {
    let mut b = B::new();
    let [v0, v1] = [0, 1].map(|i| b.v(i));
    let (prop, s, su) = (b.prop(), b.selfi(), b.sort(lu()));
    let eq_ar = b.pis(&[su, v0, v1], prop);
    let rr = b.apps(s, &[v1, v0, v0]);
    let refl = b.pis(&[su, v0], rr);
    let eq = b.ind(201, 2, eq_ar, &[refl]);
    b.out(Role::Ti, 1, eq_ar, Body::Shown(eq));
    commit_ok(st, b.close())
}

fn make_fix_candidate(nat_face: FaceId, wall: Wall, role: Role, hidden: bool) -> CandidateZi<Xing> {
    let mut b = B::new();
    let [v0, v1] = [0, 1].map(|i| b.v(i));
    let k = b.import(nat_face, 0);
    let n = b.ext(k, &[]);
    let nn = b.pi(n, n);
    let call = b.app(v1, v0);
    let lam = b.lam(n, call);
    let fx = b.fix(nn, lam);
    let body = if hidden { Body::Hidden(fx) } else { Body::Shown(fx) };
    b.item(role, Reach::Out, wall, 0, nn, body);
    b.close()
}

// ------------------------------------------------------------------ suite runner

pub fn run_all() -> SuiteReport {
    let mut cases = Vec::with_capacity(52);

    // =========================================================================
    // Group A: 26 positive pure-理 cases
    // =========================================================================

    // A1. Universe: Sort 0 impredicative Prop
    record(
        &mut cases,
        "pos_univ_sort0_prop_impredicative",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P01 「命题非预测」 「PropImpredicative」。
定义 全称恒|prop_id : (P : Prop) → P → P := (P : Prop) (h : P) ↦ h。
律曰 全称恒证|prop_id_ok : ∀ (P : Prop), P → P 证 := 全称恒。
"#,
            true,
        ),
    );

    // A2. Universe: max u v polymorphic product
    record(
        &mut cases,
        "pos_univ_max_poly",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P02 「并阶积」 「MaxPolyProd」。
立型 双元|PairMax 归 双元归|PairMax.rec 设阶 u v (A : Type u) (B : Type v) : Type (max u v)
  | 构 成双|PairMax.mk (a : A) (b : B) : (@ 双元 u v) A B。
定义 构对|mk_pair 设阶 u v (A : Type u) (B : Type v) (a : A) (b : B) : (@ 双元 u v) A B :=
  (@ 成双 u v) A B a b。
"#,
            true,
        ),
    );

    // A3. Universe: imax (succ u) 0 = 0 (impredicative collapse into Prop!)
    record(
        &mut cases,
        "pos_univ_imax_zero_collapses",
        Category::PureLi,
        run_raw_pure_li(
            |st| {
                let mut b = B::new();
                let [v0, v1, v2] = [0, 1, 2].map(|i| b.v(i));
                let prop = b.prop();
                let su = b.sort(lu());
                let pa = b.pi(v0, prop);
                // Π (A : Sort u) (P : A → Prop) (x : A), P x → P x : Sort (imax (succ u) 0) ≡ Sort 0 (Prop)
                let p_v1 = b.app(v1, v0);
                let lv_ret = b.app(v2, v1);
                let lv_sig = b.pis(&[su, pa, v1, p_v1], lv_ret);
                let lv_pf = b.lams(&[su, pa, v1, p_v1], v0);
                b.out(Role::Lv, 1, lv_sig, Body::Hidden(lv_pf));
                // Also a Role::Ti item typed with explicit Sort (imax (succ u) 0) ≡ Prop
                let s_imax = b.sort(Level::imax(Level::succ(lu()), l0()));
                let trivial_prop = b.pi(prop, v0);
                b.out(Role::Ti, 1, s_imax, Body::Shown(trivial_prop));
                // Also Π (P : Prop), P → P : Sort 0 (since imax 1 0 = 0)
                b.out(Role::Ti, 0, prop, Body::Shown(trivial_prop));
                commit(st, b.close())
            },
            true,
        ),
    );

    // A4. Universe: imax u (succ v) = max u (succ v)
    record(
        &mut cases,
        "pos_univ_imax_succ_expands",
        Category::PureLi,
        run_raw_pure_li(
            |st| {
                let mut b = B::new();
                let [v0, v1] = [0, 1].map(|i| b.v(i));
                let su = b.sort(lu());
                let s_sv = b.sort(Level::succ(lv()));
                let inner_pi = b.pi(v0, s_sv);
                let pi_ty = b.pi(su, inner_pi);
                // Type of `Π (A : Sort u), A → Sort (succ v)` is `Sort (imax (succ u) (succ (succ v)))`
                // which equals `Sort (max (succ u) (succ (succ v)))`!
                let rhs = b.sort(Level::max(Level::succ(lu()), Level::succ(Level::succ(lv()))));
                b.out(Role::Ti, 2, rhs, Body::Shown(pi_ty));
                // Also verify `imax u (succ v) = max u (succ v)` directly as a sort annotation
                let s_imax = b.sort(Level::imax(lu(), Level::succ(lv())));
                let s_max = b.sort(Level::max(lu(), Level::succ(lv())));
                let id_sig_inner = b.pi(v0, v1);
                let id_sig = b.pi(s_imax, id_sig_inner);
                let id_body_inner = b.lam(v0, v0);
                let id_body = b.lam(s_max, id_body_inner);
                b.out(Role::Yong, 2, id_sig, Body::Shown(id_body));
                commit(st, b.close())
            },
            false,
        ),
    );

    // A5. Universe: symbolic imax u v parameter polymorphism
    record(
        &mut cases,
        "pos_univ_imax_param_poly",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P05 「极大阶多态」 「IMaxParamPoly」。
定义 依函型|DepPi 设阶 u v (A : Sort u) (B : A → Sort v) : Sort (imax u v) :=
  (x : A) → B x。
定义 依函恒|dep_pi_id 设阶 u v (A : Sort u) (B : A → Sort v) (f : (@ 依函型 u v) A B) : (@ 依函型 u v) A B :=
  (x : A) ↦ f x。
"#,
            false,
        ),
    );

    // A6. Universe: polymorphic id instantiated at 0 (Prop), 1 (Type 0), 2 (Type 1)
    record(
        &mut cases,
        "pos_univ_poly_id_inst_levels",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P06 「三阶恒等」 「PolyIdThreeLevels」。
定义 恒|poly_id 设阶 u (A : Sort u) (x : A) : A := x。
定义 命恒|id_prop (P : Prop) (h : P) : P := (@ 恒 0) P h。
定义 型零恒|id_t0 (A : Type 0) (x : A) : A := (@ 恒 1) A x。
定义 型一恒|id_t1 (A : Type 1) (x : A) : A := (@ 恒 2) A x。
律曰 恒数零|id_zero_ok : (@ 同 1) 数 ((@ 型零恒) 数 数零) 数零 证 := (@ 同反 1) 数 数零。
"#,
            true,
        ),
    );

    // A7. Transparent local let inside dependent type (requires ζ-unfolding!)
    record(
        &mut cases,
        "pos_let_in_type_conversion",
        Category::PureLi,
        run_raw_pure_li(
            |st| {
                let nat_f = make_nat_unit(st);
                let mut b = B::new();
                let [v0, v1] = [0, 1].map(|i| b.v(i));
                let k = b.import(nat_f, 0);
                let nat = b.ext(k, &[]);
                let ty = b.ty();
                // sig: Nat → Nat
                let sig = b.pi(nat, nat);
                // body: let T : Type 0 := Nat in λ (x : T) => x
                let lam = b.lam(v0, v0);
                let body = b.let_(ty, nat, lam);
                let _ = v1;
                b.out(Role::Yong, 0, sig, Body::Shown(body));
                commit(st, b.close())
            },
            true,
        ),
    );

    // A8. Transparent local let inside a dependent recursor motive
    record(
        &mut cases,
        "pos_let_in_motive",
        Category::PureLi,
        run_raw_pure_li(
            |st| {
                let nat_f = make_nat_unit(st);
                let eq_f = make_eq_unit(st);
                let mut b = B::new();
                let [v0, v1] = [0, 1].map(|i| b.v(i));
                let kn = b.import(nat_f, 0);
                let ke = b.import(eq_f, 0);
                let nat = b.ext(kn, &[]);
                let zero = b.ector(kn, 0, &[]);
                let succ = b.ector(kn, 1, &[]);
                let nrec = b.erec(kn, &[l1()]);
                let ty = b.ty();
                // define f := λ n. Nat.rec.{1} (λ _. let T : Type 0 := Nat in T) zero (λ _ ih. succ ih) n
                let m_let = b.let_(ty, nat, v0);
                let motive = b.lam(nat, m_let);
                let sv0 = b.app(succ, v0);
                let step = b.lams(&[nat, nat], sv0);
                let nn = b.pi(nat, nat);
                let nrec_app = b.apps(nrec, &[motive, zero, step, v0]);
                let fbody = b.lam(nat, nrec_app);
                b.out(Role::Yong, 0, nn, Body::Shown(fbody));
                // prove Eq.{1} Nat (f (succ zero)) (succ zero) by refl
                let fref = b.iref(0, &[]);
                let one = b.app(succ, zero);
                let fone = b.app(fref, one);
                let eq1 = b.ext(ke, &[l1()]);
                let refl1 = b.ector(ke, 0, &[l1()]);
                let sig = b.apps(eq1, &[nat, fone, one]);
                let pf = b.apps(refl1, &[nat, one]);
                let _ = v1;
                b.out(Role::Lv, 0, sig, Body::Hidden(pf));
                commit(st, b.close())
            },
            true,
        ),
    );

    // A9. Nested dependent let chain (ζ + β + ι)
    record(
        &mut cases,
        "pos_let_dependent_nested_chain",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P09 「嵌套局定」 「NestedLetChain」。
定义 局加|let_add (n : 数) : 数 :=
  let a : 数 := 数加 n (数继 数零) in
  let b : 数 := 数加 a a in
  b。
律曰 局加零|let_add_zero : (@ 同 1) 数 (局加 数零) (数继 (数继 数零)) 证 :=
  (@ 同反 1) 数 (数继 (数继 数零))。
"#,
            true,
        ),
    );

    // A10. Local let inside an Out item's face signature
    record(
        &mut cases,
        "pos_let_in_face_signature",
        Category::PureLi,
        run_raw_pure_li(
            |st| {
                let nat_f = make_nat_unit(st);
                let mut b = B::new();
                let [v0, v1] = [0, 1].map(|i| b.v(i));
                let kn = b.import(nat_f, 0);
                let nat = b.ext(kn, &[]);
                let ty = b.ty();
                // sig: let T : Type 0 := Nat in T → T
                let tt = b.pi(v0, v1);
                let sig = b.let_(ty, nat, tt);
                let body = b.lam(nat, v0);
                b.out(Role::Yong, 0, sig, Body::Shown(body));
                commit(st, b.close())
            },
            true,
        ),
    );

    // A11. Non-recursive Bool-like inductive + involution
    record(
        &mut cases,
        "pos_ind_bool_nonrec",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P11 「自建二元」 「CustomBit」。
立型 位|Bit 归 位归|Bit.rec : Type 0
  | 构 位甲|Bit.on : 位
  | 构 位乙|Bit.off : 位。
定义 翻位|flip (b : 位) : 位 := 析 b 归 ((_ : 位) ↦ 位) { | 位甲 => 位乙 | 位乙 => 位甲 }。
律曰 翻位对合|flip_flip : (b : 位) → (@ 同 1) 位 (翻位 (翻位 b)) b 证 :=
  (b : 位) ↦ 析 b 归 ((x : 位) ↦ (@ 同 1) 位 (翻位 (翻位 x)) x) {
    | 位甲 => (@ 同反 1) 位 位甲
    | 位乙 => (@ 同反 1) 位 位乙
  }。
"#,
            true,
        ),
    );

    // A12. Non-recursive Pair.{u,v} inductive + fst/snd + refl
    record(
        &mut cases,
        "pos_ind_pair_nonrec",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P12 「自建对偶」 「CustomPair」。
立型 偶|Duo 归 偶归|Duo.rec 设阶 u v (A : Type u) (B : Type v) : Type (max u v)
  | 构 结偶|Duo.mk (a : A) (b : B) : (@ 偶 u v) A B。
定义 偶甲|duo_fst 设阶 u v (A : Type u) (B : Type v) (p : (@ 偶 u v) A B) : A :=
  (@ 偶归 (succ u) u v) A B ((_ : (@ 偶 u v) A B) ↦ A) ((a : A) (b : B) ↦ a) p。
律曰 偶甲消|duo_fst_mk 设阶 u (A : Type u) (B : Type u) (a : A) (b : B) :
  (@ 同 (succ u)) A ((@ 偶甲 u u) A B ((@ 结偶 u u) A B a b)) a 证 :=
  (@ 同反 (succ u)) A a。
"#,
            true,
        ),
    );

    // A13. Non-recursive Sum.{u,v} inductive + swap involution
    record(
        &mut cases,
        "pos_ind_sum_nonrec",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P13 「自建和型」 「CustomEither」。
立型 择|Either 归 择归|Either.rec 设阶 u v (A : Type u) (B : Type v) : Type (max u v)
  | 构 择左|Either.inl (a : A) : (@ 择 u v) A B
  | 构 择右|Either.inr (b : B) : (@ 择 u v) A B。
定义 换择|swap 设阶 u v (A : Type u) (B : Type v) (x : (@ 择 u v) A B) : (@ 择 v u) B A :=
  (@ 择归 (succ (max v u)) u v) A B ((_ : (@ 择 u v) A B) ↦ (@ 择 v u) B A)
    ((a : A) ↦ (@ 择右 v u) B A a)
    ((b : B) ↦ (@ 择左 v u) B A b)
    x。
律曰 换择对合|swap_swap (A : Type 0) (B : Type 0) (x : (@ 择 0 0) A B) :
  (@ 同 1) ((@ 择 0 0) A B) ((@ 换择 0 0) B A ((@ 换择 0 0) A B x)) x 证 :=
  (@ 择归 0 0 0) A B ((z : (@ 择 0 0) A B) ↦ (@ 同 1) ((@ 择 0 0) A B) ((@ 换择 0 0) B A ((@ 换择 0 0) A B z)) z)
    ((a : A) ↦ (@ 同反 1) ((@ 择 0 0) A B) ((@ 择左 0 0) A B a))
    ((b : B) ↦ (@ 同反 1) ((@ 择 0 0) A B) ((@ 择右 0 0) A B b))
    x。
"#,
            false,
        ),
    );

    // A14. Empty 0-ctor Prop inductive + ex-falso elimination into Sort u
    record(
        &mut cases,
        "pos_ind_empty_elim",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P14 「自建虚空」 「CustomVoid」。
立型 虚|Void 归 虚归|Void.rec : Prop。
定义 虚消|void_elim 设阶 u (A : Sort u) (h : 虚) : A :=
  (@ 虚归 u) ((_ : 虚) ↦ A) h。
"#,
            true,
        ),
    );

    // A15. Unit 1-ctor inductive + uniqueness theorem
    record(
        &mut cases,
        "pos_ind_unit_eta_rec",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P15 「自建独元」 「CustomSolo」。
立型 独|Solo 归 独归|Solo.rec : Type 0
  | 构 独一|Solo.one : 独。
律曰 独唯|solo_uniq : (x : 独) → (@ 同 1) 独 x 独一 证 :=
  (x : 独) ↦ 析 x 归 ((z : 独) ↦ (@ 同 1) 独 z 独一) { | 独一 => (@ 同反 1) 独 独一 }。
"#,
            true,
        ),
    );

    // A16. Recursive Nat inductive + plus + right identity
    record(
        &mut cases,
        "pos_ind_nat_recursive",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P16 「自建自然数」 「CustomPeano」。
立型 算|Peano 归 算归|Peano.rec : Type 0
  | 构 零算|Peano.z : 算
  | 构 继算|Peano.s (n : 算) : 算。
定义 算加|plus (m : 算) (n : 算) : 算 :=
  (@ 算归 1) ((_ : 算) ↦ 算) n ((_k : 算) (ih : 算) ↦ 继算 ih) m。
律曰 加零|plus_z_right (m : 算) : (@ 同 1) 算 (算加 m 零算) m 证 :=
  (@ 算归 0) ((x : 算) ↦ (@ 同 1) 算 (算加 x 零算) x)
    ((@ 同反 1) 算 零算)
    ((k : 算) (ih : (@ 同 1) 算 (算加 k 零算) k) ↦ (@ 同映 1 1) 算 算 继算 (算加 k 零算) k ih)
    m。
"#,
            true,
        ),
    );

    // A17. Recursive polymorphic List inductive + len + append
    record(
        &mut cases,
        "pos_ind_list_recursive",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P17 「自建序列」 「CustomSeq」。
立型 串|Seq 归 串归|Seq.rec 设阶 u (A : Type u) : Type u
  | 构 空串|Seq.nil : (@ 串 u) A
  | 构 接串|Seq.cons (hd : A) (tl : (@ 串 u) A) : (@ 串 u) A。
定义 串长|seq_len 设阶 u (A : Type u) (xs : (@ 串 u) A) : 数 :=
  (@ 串归 1 u) A ((_ : (@ 串 u) A) ↦ 数) 数零 ((_h : A) (_t : (@ 串 u) A) (ih : 数) ↦ 数继 ih) xs。
律曰 接串长|seq_len_cons (A : Type 0) (x : A) (xs : (@ 串 0) A) :
  (@ 同 1) 数 ((@ 串长 0) A ((@ 接串 0) A x xs)) (数继 ((@ 串长 0) A xs)) 证 :=
  (@ 同反 1) 数 (数继 ((@ 串长 0) A xs))。
"#,
            true,
        ),
    );

    // A18. Indexed Eq family + symm & trans
    record(
        &mut cases,
        "pos_ind_eq_indexed",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P18 「索引等同」 「IndexedId」。
立型 等|Id 归 等归|Id.rec 设阶 u (A : Sort u) (a : A) : A → Prop
  | 构 等反|Id.refl : (@ 等 u) A a a。
律曰 等对|id_symm 设阶 u (A : Sort u) (a : A) (b : A) (h : (@ 等 u) A a b) : (@ 等 u) A b a 证 :=
  (@ 等归 0 u) A a ((x : A) (_p : (@ 等 u) A a x) ↦ (@ 等 u) A x a) ((@ 等反 u) A a) b h。
律曰 等传|id_trans 设阶 u (A : Sort u) (a : A) (b : A) (c : A)
  (h1 : (@ 等 u) A a b) (h2 : (@ 等 u) A b c) : (@ 等 u) A a c 证 :=
  (@ 等归 0 u) A b ((x : A) (_p : (@ 等 u) A b x) ↦ (@ 等 u) A a x) h1 c h2。
"#,
            true,
        ),
    );

    // A19. Indexed Vec.{u} (A : Type u) : Nat → Type u + head
    record(
        &mut cases,
        "pos_ind_vec_indexed",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P19 「定长向量」 「IndexedVec」。
立型 矢|Vec 归 矢归|Vec.rec 设阶 u (A : Type u) : 数 → Type u
  | 构 空矢|Vec.nil : (@ 矢 u) A 数零
  | 构 接矢|Vec.cons (n : 数) (hd : A) (tl : (@ 矢 u) A n) : (@ 矢 u) A (数继 n)。
定义 矢首|vec_head (A : Type 0) (n : 数) (v : (@ 矢 0) A (数继 n)) : A :=
  (@ 矢归 1 0) A
    ((k : 数) (_w : (@ 矢 0) A k) ↦ 析 k 归 ((_ : 数) ↦ Type 0) { | 数零 => 然否 | 数继 (_p, _ih) => A })
    真然
    ((_k : 数) (hd : A) (_tl : (@ 矢 0) A _k) (_ih : 析 _k 归 ((_ : 数) ↦ Type 0) { | 数零 => 然否 | 数继 (_p, _ih2) => A }) ↦ hd)
    (数继 n) v。
律曰 矢首消|vec_head_cons (A : Type 0) (n : 数) (x : A) (xs : (@ 矢 0) A n) :
  (@ 同 1) A ((@ 矢首) A n ((@ 接矢 0) A n x xs)) x 证 :=
  (@ 同反 1) A x。
"#,
            false,
        ),
    );

    // A20. Subsingleton Prop large elim: Eq transporting across Type u
    record(
        &mut cases,
        "pos_ind_subsingleton_eq_large_elim",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P20 「等同大消」 「EqLargeElim」。
定义 型迁|type_cast 设阶 u (A : Type u) (B : Type u) (h : (@ 同 (succ (succ u))) (Type u) A B) (a : A) : B :=
  (@ 同归 (succ u) (succ (succ u))) (Type u) A
    ((X : Type u) (_p : (@ 同 (succ (succ u))) (Type u) A X) ↦ X)
    a B h。
律曰 型迁反|type_cast_refl 设阶 u (A : Type u) (a : A) :
  (@ 同 (succ u)) A ((@ 型迁 u) A A ((@ 同反 (succ (succ u))) (Type u) A) a) a 证 :=
  (@ 同反 (succ u)) A a。
"#,
            true,
        ),
    );

    // A21. Subsingleton Prop large elim: False into Type u
    record(
        &mut cases,
        "pos_ind_subsingleton_false_large_elim",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P21 「空命题大消」 「FalseLargeElim」。
定义 空取|absurd_ty 设阶 u (A : Type u) (h : 空) : A :=
  (@ 空归 (succ u)) ((_ : 空) ↦ A) h。
"#,
            true,
        ),
    );

    // A22. Subsingleton Prop: And (1 ctor, all fields Prop) — verify parity on large elim into Type 0
    record(
        &mut cases,
        "pos_ind_subsingleton_and_large_elim",
        Category::PureLi,
        run_raw_pure_li(
            |st| {
                let mut b = B::new();
                let [v0, v1, v2, v3, v4] = [0, 1, 2, 3, 4].map(|i| b.v(i));
                let (prop, ty, s) = (b.prop(), b.ty(), b.selfi());
                // And (A B : Prop) : Prop, intro (A B : Prop) (a : A) (b : B) : And A B
                let and_ar = b.pis(&[prop, prop], prop);
                let ret = b.apps(s, &[v3, v2]);
                let intro = b.pis(&[prop, prop, v1, v1], ret);
                let and_ind = b.ind(220, 2, and_ar, &[intro]);
                b.out(Role::Ti, 0, and_ar, Body::Shown(and_ind));
                // Large elimination of And into Type 0:
                // choose : (A B : Prop) (C : Type 0) → (A → B → C) → And A B → C
                let and_r = b.iref(0, &[]);
                let and_ab = b.apps(and_r, &[v3, v2]);
                let abc = b.pis(&[v2, v2], v2);
                let sig = b.pis(&[prop, prop, ty, abc, and_ab], v2);
                let and_ab_m = b.apps(and_r, &[v4, v3]);
                let motive = b.lam(and_ab_m, v3);
                let minor_body = b.apps(v3, &[v1, v0]);
                let minor = b.lams(&[v4, v4], minor_body);
                let rec = b.irec(0, &[l1()]);
                let rec_app = b.apps(rec, &[v4, v3, motive, minor, v0]);
                let body = b.lams(&[prop, prop, ty, abc, and_ab], rec_app);
                b.out(Role::Yong, 0, sig, Body::Shown(body));
                commit(st, b.close())
            },
            true,
        ),
    );

    // A23. Combined β + ζ + δ + ι conversion parity
    record(
        &mut cases,
        "pos_conv_beta_zeta_delta_iota",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P23 「四归合验」 「BetaZetaDeltaIota」。
定义 增|bump (n : 数) : 数 := ((k : 数) ↦ 数继 k) n。
定义 计|compute (b : 然否) : 数 :=
  let base : 数 := 增 数零 in
  析 b 归 ((_ : 然否) ↦ 数) { | 真然 => 数加 base base | 假然 => base }。
律曰 计真得二|compute_true : (@ 同 1) 数 (计 真然) (数继 (数继 数零)) 证 :=
  (@ 同反 1) 数 (数继 (数继 数零))。
律曰 计假得一|compute_false : (@ 同 1) 数 (计 假然) (数继 数零) 证 :=
  (@ 同反 1) 数 (数继 数零)。
"#,
            true,
        ),
    );

    // A24. Π-η definitional conversion parity: (λ x. f x) ≡ f
    record(
        &mut cases,
        "pos_conv_pi_eta",
        Category::PureLi,
        run_raw_pure_li(
            |st| {
                let eq_f = make_eq_unit(st);
                let mut b = B::new();
                let [v0, v1, v2, v3] = [0, 1, 2, 3].map(|i| b.v(i));
                let su = b.sort(lu());
                let ab_sig = b.pi(v1, v1); // under [A=v1, B=v0] -> inside dom=A, cod=B=v1
                let ab_body = b.pi(v2, v2); // under [A=v2, B=v1, f=v0] -> inside dom=A, cod=B=v2
                let ke = b.import(eq_f, 0);
                let eqr = b.ext(ke, &[lu()]);
                let refl = b.ector(ke, 0, &[lu()]);
                // Under [A : Sort u, B : Sort u, f : A → B]:
                let f_v0 = b.app(v1, v0);
                let eta_f = b.lam(v2, f_v0);
                let sig_body = b.apps(eqr, &[ab_body, eta_f, v0]);
                let sig = b.pis(&[su, su, ab_sig], sig_body);
                let pf_body = b.apps(refl, &[ab_body, v0]);
                let pf = b.lams(&[su, su, ab_sig], pf_body);
                let _ = v3;
                b.out(Role::Lv, 1, sig, Body::Hidden(pf));
                commit(st, b.close())
            },
            true,
        ),
    );

    // A25. Higher-order dependent combinator (dependent S)
    record(
        &mut cases,
        "pos_higher_order_dep_pi_lam",
        Category::PureLi,
        run_skin_pure_li(
            r#"
篇 P25 「高阶依函」 「DependentSCombinator」。
定义 依S|dep_s 设阶 u v w
  (A : Type u)
  (B : A → Type v)
  (C : (x : A) → B x → Type w)
  (f : (x : A) → (y : B x) → C x y)
  (g : (x : A) → B x)
  (x : A) : C x (g x) :=
  f x (g x)。
律曰 依S恒|dep_s_beta
  (A : Type 0) (B : A → Type 0) (C : (x : A) → B x → Type 0)
  (f : (x : A) → (y : B x) → C x y) (g : (x : A) → B x) (x : A) :
  (@ 同 1) (C x (g x)) ((@ 依S 0 0 0) A B C f g x) (f x (g x)) 证 :=
  (@ 同反 1) (C x (g x)) (f x (g x))。
"#,
            false,
        ),
    );

    // A26. Shown δ-unfolding + Hidden theorem opacity parity
    record(
        &mut cases,
        "pos_conv_delta_opaque_hidden",
        Category::PureLi,
        run_raw_pure_li(
            |st| {
                let nat_f = make_nat_unit(st);
                let eq_f = make_eq_unit(st);
                let mut b = B::new();
                let kn = b.import(nat_f, 0);
                let ke = b.import(eq_f, 0);
                let nat = b.ext(kn, &[]);
                let zero = b.ector(kn, 0, &[]);
                let succ = b.ector(kn, 1, &[]);
                let eq1 = b.ext(ke, &[l1()]);
                let refl1 = b.ector(ke, 0, &[l1()]);
                // Shown def `one := succ zero` (unfolded by both WenLiLaw and kernel-v2)
                let sz = b.app(succ, zero);
                b.out(Role::Yong, 0, nat, Body::Shown(sz));
                // Hidden theorem `one_eq_succ_zero : Eq Nat one (succ zero) := refl`
                let one_r = b.iref(0, &[]);
                let sig1 = b.apps(eq1, &[nat, one_r, sz]);
                let pf1 = b.apps(refl1, &[nat, sz]);
                b.out(Role::Lv, 0, sig1, Body::Hidden(pf1));
                // Shown consumer using both the unfolded def and the hidden lemma
                let two = b.app(succ, sz);
                let s_one = b.app(succ, one_r);
                let sig2 = b.apps(eq1, &[nat, s_one, two]);
                let pf2 = b.apps(refl1, &[nat, two]);
                b.out(Role::Lv, 0, sig2, Body::Hidden(pf2));
                commit(st, b.close())
            },
            true,
        ),
    );

    // =========================================================================
    // Group B: 8 wall-gated cases
    // =========================================================================

    // B1. `fix` under `壁 运` via `GeneralSession` -> admitted by WenLiLaw, refused by referee
    record(&mut cases, "wall_fix_yun_via_skin_refused_by_referee", Category::WallGated, {
        let src = r#"
篇 W01 「运壁不动点」 「YunFixSkin」。
定义 永旋|spin 壁 运 : 数 → 数 := 驻 (self : 数 → 数) ↦ (n : 数) ↦ self n。
"#;
        match GeneralSession::with_bootstrap().and_then(|mut s| {
            let b = s.compile(src)?;
            Ok((b, s))
        }) {
            Ok((bundle, sess)) => {
                let face = bundle.chapters[0].face;
                match referee_verify_zi(sess.store(), face, ItemIdx(0), None) {
                    Err(RefereeError::NotPureLi { wall, .. }) if wall == Wall::YUN => {
                        Ok("skin+WenLiLaw admitted; referee refused NotPureLi(YUN)".into())
                    }
                    Err(RefereeError::FixForbidden { .. }) => {
                        Ok("skin+WenLiLaw admitted; referee refused FixForbidden".into())
                    }
                    other => Err(format!("expected NotPureLi(YUN) or FixForbidden, got {other:?}")),
                }
            }
            Err(e) => Err(format!("expected skin+WenLiLaw to admit fix under 壁 运, got {e}")),
        }
    });

    // B2. Raw `Xing::Fix` under `Wall::YUN` -> admitted by WenLiLaw, refused by referee
    record(&mut cases, "wall_fix_yun_raw_admitted_li_refused_referee", Category::WallGated, {
        let mut st = St::new(WenLiLaw);
        let nf = make_nat_unit(&mut st);
        let cand = make_fix_candidate(nf, Wall::YUN, Role::Yong, false);
        match commit(&mut st, cand) {
            Ok(face) => match referee_verify_zi(&st, face, ItemIdx(0), None) {
                Err(RefereeError::FixForbidden { face: f, .. }) if f == face => {
                    Ok("WenLiLaw admitted Wall::YUN fix; referee refused FixForbidden".into())
                }
                Err(RefereeError::NotPureLi { wall, .. }) if wall == Wall::YUN => {
                    Ok("WenLiLaw admitted Wall::YUN fix; referee refused NotPureLi(YUN)".into())
                }
                other => Err(format!("unexpected referee verdict: {other:?}")),
            },
            Err(e) => Err(format!("expected Wall::YUN fix to commit, got {e:?}")),
        }
    });

    // B3-B6. `Xing::Fix` outside `Wall::YUN` (`LI`, `YAN`, `YUAN`, `WEN`) -> LiError::FixOutsideYun
    for (id, wall) in [
        ("wall_fix_outside_yun_li", Wall::LI),
        ("wall_fix_outside_yun_yan", Wall::YAN),
        ("wall_fix_outside_yun_yuan", Wall::YUAN),
        ("wall_fix_outside_yun_wen", Wall::WEN),
    ] {
        record(&mut cases, id, Category::WallGated, {
            let mut st = St::new(WenLiLaw);
            let nf = make_nat_unit(&mut st);
            let cand = make_fix_candidate(nf, wall, Role::Yong, false);
            if wall == Wall::WEN {
                // Membrane also refuses non-posited WEN; verify WenLiLaw itself emits FixOutsideYun.
                let law_res = check_law_only(&st, &cand);
                let mem_res = commit(&mut st, cand);
                if matches!(law_res, Err(Rejection { error: LiError::FixOutsideYun, .. }))
                    && matches!(mem_res, Err(CommitError::WenNotPosited { .. }))
                {
                    Ok("law=FixOutsideYun, membrane=WenNotPosited".into())
                } else {
                    Err(format!("law={law_res:?}, membrane={mem_res:?}"))
                }
            } else {
                is_law_err(commit(&mut st, cand), LiError::FixOutsideYun)
                    .map(|_| format!("Fix under {wall:?} refused with LiError::FixOutsideYun"))
            }
        });
    }

    // B7. `Xing::Fix` in hidden `Role::Lv` under `Wall::YUN` -> FixInHiddenLv (law) & YunHiddenLv (membrane)
    record(&mut cases, "wall_fix_in_hidden_lv_yun", Category::WallGated, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let v0 = b.v(0);
        let prop = b.prop();
        let f = b.pi(prop, v0); // False-like uninhabited prop `Π P : Prop, P`
        let fx = b.fix(f, v0);
        b.item(Role::Lv, Reach::Out, Wall::YUN, 0, f, Body::Hidden(fx));
        let cand = b.close();
        let law_res = check_law_only(&st, &cand);
        let mem_res = commit(&mut st, cand);
        if matches!(law_res, Err(Rejection { error: LiError::FixInHiddenLv, .. }))
            && matches!(mem_res, Err(CommitError::YunHiddenLv { .. }))
        {
            Ok("law=FixInHiddenLv, membrane=YunHiddenLv".into())
        } else {
            Err(format!("law={law_res:?}, membrane={mem_res:?}"))
        }
    });

    // B8. 4-bit `Wall` taint propagation (direct + transitive + TaintDropped)
    record(&mut cases, "wall_taint_join_propagation_and_referee_refusal", Category::WallGated, (|| {
        let mut st = St::new(WenLiLaw);
        let walls = [
            Wall::YAN,
            Wall::YUAN,
            Wall::YAN.join(Wall::YUAN),
            Wall::YAN.join(Wall::YUN),
        ];
        for w in walls {
            // Posited specimen under wall `w`
            let mut b = B::new();
            let prop = b.prop();
            let sig = b.pi(prop, b.v(0));
            b.item(Role::Lv, Reach::Out, w, 0, sig, Body::Posited);
            let f_src = commit_ok(&mut st, b.close());
            // Pure-LI importer MUST fail TaintDropped
            let mut b_drop = B::new();
            let k = b_drop.import(f_src, 0);
            let prop2 = b_drop.prop();
            let sig2 = b_drop.pi(prop2, b_drop.v(0));
            let ext_k = b_drop.ext(k, &[]);
            b_drop.out(Role::Lv, 0, sig2, Body::Hidden(ext_k));
            match commit(&mut st, b_drop.close()) {
                Err(CommitError::TaintDropped { inferred, declared, .. })
                    if inferred == w && declared == Wall::LI => {}
                other => return Err(format!("wall {w:?}: expected TaintDropped, got {other:?}")),
            }
            // Properly walled importer succeeds in WenLiLaw, fails in referee (PositedBody/NotPureLi)
            let mut b_ok = B::new();
            let k2 = b_ok.import(f_src, 0);
            let prop3 = b_ok.prop();
            let sig3 = b_ok.pi(prop3, b_ok.v(0));
            let ext_k2 = b_ok.ext(k2, &[]);
            b_ok.item(Role::Lv, Reach::Out, w, 0, sig3, Body::Shown(ext_k2));
            let f_imp = commit_ok(&mut st, b_ok.close());
            match referee_verify_zi(&st, f_imp, ItemIdx(0), None) {
                Err(RefereeError::PositedBody { face, .. }) if face == f_src => {}
                Err(RefereeError::NotPureLi { wall, .. }) if wall == w => {}
                other => return Err(format!("wall {w:?}: expected PositedBody/NotPureLi, got {other:?}")),
            }
            // Also verify direct NotPureLi on a non-posited unit under wall `w`
            let mut b_np = B::new();
            let prop4 = b_np.prop();
            let v0_4 = b_np.v(0);
            let v1_4 = b_np.v(1);
            let p_to_p = b_np.pi(v0_4, v1_4);
            let sig4 = b_np.pi(prop4, p_to_p);
            let id4 = b_np.lams(&[prop4, v0_4], v0_4);
            b_np.item(Role::Lv, Reach::Out, w, 0, sig4, Body::Shown(id4));
            let f_np = commit(&mut st, b_np.close()).map_err(|e| format!("wall {w:?} b_np: {e:?}"))?;
            match referee_verify_zi(&st, f_np, ItemIdx(0), None) {
                Err(RefereeError::NotPureLi { wall, .. }) if wall == w => {}
                other => return Err(format!("wall {w:?}: expected direct NotPureLi, got {other:?}")),
            }
        }
        Ok("checked 4 non-LI wall combinations for TaintDropped + NotPureLi".into())
    })());

    // =========================================================================
    // Group C: 18 negative adversarial cases
    // =========================================================================

    // C1. NonPositive (direct negative occurrence: (Bad → Bad) → Bad)
    record(&mut cases, "neg_non_positive_self_domain", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let (ty, s) = (b.ty(), b.selfi());
        let ss = b.pi(s, s);
        let mk = b.pi(ss, s);
        let bad = b.ind(300, 0, ty, &[mk]);
        b.out(Role::Ti, 0, ty, Body::Shown(bad));
        is_law_err(commit(&mut st, b.close()), LiError::NonPositive { ctor: 0, field: 0 })
            .map(|_| "LiError::NonPositive { ctor: 0, field: 0 }".into())
    });

    // C2. NonPositive (nested negative: ((Bad → Nat) → Nat) → Bad)
    record(&mut cases, "neg_non_positive_deep_arrow", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let nf = make_nat_unit(&mut st);
        let mut b = B::new();
        let (ty, s) = (b.ty(), b.selfi());
        let kn = b.import(nf, 0);
        let nat = b.ext(kn, &[]);
        let bad_to_nat = b.pi(s, nat);
        let dbl = b.pi(bad_to_nat, nat);
        let mk = b.pi(dbl, s);
        let bad = b.ind(301, 0, ty, &[mk]);
        b.out(Role::Ti, 0, ty, Body::Shown(bad));
        is_law_err(commit(&mut st, b.close()), LiError::NonPositive { ctor: 0, field: 0 })
            .map(|_| "LiError::NonPositive { ctor: 0, field: 0 }".into())
    });

    // C3. CtorUniverse (Type 0 field inside Type 0 inductive)
    record(&mut cases, "neg_ctor_universe_too_large", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let (ty, s) = (b.ty(), b.selfi());
        // Type 0 : Type 1, which is NOT ≤ 1? Wait: arity is Type 0 = Sort 1, so field Type 0 : Sort 2 > Sort 1!
        let mk = b.pi(ty, s);
        let bad = b.ind(302, 0, ty, &[mk]);
        b.out(Role::Ti, 0, ty, Body::Shown(bad));
        is_law_err(commit(&mut st, b.close()), LiError::CtorUniverse { ctor: 0, field: 0 })
            .map(|_| "LiError::CtorUniverse { ctor: 0, field: 0 }".into())
    });

    // C4. CtorUniverse (universe-polymorphic Type (succ u) inside Type u)
    record(&mut cases, "neg_ctor_universe_poly_violation", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let s = b.selfi();
        let tu = b.sort(Level::succ(lu()));
        let tsu = b.sort(Level::succ(Level::succ(lu())));
        let mk = b.pi(tsu, s);
        let bad = b.ind(303, 0, tu, &[mk]);
        b.out(Role::Ti, 1, tu, Body::Shown(bad));
        is_law_err(commit(&mut st, b.close()), LiError::CtorUniverse { ctor: 0, field: 0 })
            .map(|_| "LiError::CtorUniverse { ctor: 0, field: 0 }".into())
    });

    // C5. TypeMismatch via skin (`Bool` returned for `Nat`)
    record(&mut cases, "neg_type_mismatch_via_skin", Category::Negative, {
        let src = r#"
篇 N05 「类型不符」 「TypeMismatchNeg」。
定义 错型|bad_ty : 数 := 真然。
"#;
        match GeneralSession::with_bootstrap().and_then(|mut s| s.compile(src)) {
            Err(e) if e.code == "E-GEN-KERNEL" && e.msg.contains("TypeMismatch") => {
                Ok("GeneralError E-GEN-KERNEL(TypeMismatch)".into())
            }
            other => Err(format!("expected E-GEN-KERNEL(TypeMismatch), got {other:?}")),
        }
    });

    // C6. BadCtorReturn (wrong return head: Nat instead of SelfInd)
    record(&mut cases, "neg_bad_ctor_return_wrong_head", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let nf = make_nat_unit(&mut st);
        let mut b = B::new();
        let ty = b.ty();
        let kn = b.import(nf, 0);
        let nat = b.ext(kn, &[]);
        let bad = b.ind(304, 0, ty, &[nat]);
        b.out(Role::Ti, 0, ty, Body::Shown(bad));
        is_law_err(commit(&mut st, b.close()), LiError::BadCtorReturn)
            .map(|_| "LiError::BadCtorReturn".into())
    });

    // C7. BadCtorReturn (swapped parameter arguments: Bad B A instead of Bad A B)
    record(&mut cases, "neg_bad_ctor_return_swapped_param", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let [v0, v1] = [0, 1].map(|i| b.v(i));
        let (ty, s) = (b.ty(), b.selfi());
        let ar = b.pis(&[ty, ty], ty);
        let swapped = b.apps(s, &[v0, v1]);
        let mk = b.pis(&[ty, ty], swapped);
        let bad = b.ind(305, 2, ar, &[mk]);
        b.out(Role::Ti, 0, ar, Body::Shown(bad));
        is_law_err(commit(&mut st, b.close()), LiError::BadCtorReturn)
            .map(|_| "LiError::BadCtorReturn".into())
    });

    // C8. FixOutsideYun via skin
    record(&mut cases, "neg_fix_outside_yun_via_skin", Category::Negative, {
        let src = r#"
篇 N08 「理壁不动点必拒」 「FixOutsideYunSkin」。
定义 非法旋|bad_spin : 数 → 数 := 驻 (self : 数 → 数) ↦ (n : 数) ↦ self n。
"#;
        match GeneralSession::with_bootstrap().and_then(|mut s| s.compile(src)) {
            Err(e) if e.code == "E-GEN-KERNEL" && e.msg.contains("FixOutsideYun") => {
                Ok("GeneralError E-GEN-KERNEL(FixOutsideYun)".into())
            }
            other => Err(format!("expected E-GEN-KERNEL(FixOutsideYun), got {other:?}")),
        }
    });

    // C9. PositedUnderLi (both WenLiLaw and membrane)
    record(&mut cases, "neg_posited_under_li", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let prop = b.prop();
        b.out(Role::Lv, 0, prop, Body::Posited);
        let cand = b.close();
        let law_res = check_law_only(&st, &cand);
        let mem_res = commit(&mut st, cand);
        if matches!(law_res, Err(Rejection { error: LiError::PositedUnderLi, .. }))
            && matches!(mem_res, Err(CommitError::PositedUnderLi { .. }))
        {
            Ok("law=PositedUnderLi, membrane=PositedUnderLi".into())
        } else {
            Err(format!("law={law_res:?}, membrane={mem_res:?}"))
        }
    });

    // C10. Prop large elim rejection on Or (level arity: Or.rec.{1})
    record(&mut cases, "neg_prop_large_elim_or_level_arity", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let or_f = make_or_unit(&mut st);
        let mut b = B::new();
        let [v0, v1] = [0, 1].map(|i| b.v(i));
        let (prop, ty) = (b.prop(), b.ty());
        let ko = b.import(or_f, 0);
        let or_r = b.ext(ko, &[]);
        let or_ab = b.apps(or_r, &[v1, v0]);
        let sig = b.pis(&[prop, prop, or_ab], ty);
        let rec = b.erec(ko, &[l1()]);
        let body = b.lams(&[prop, prop, or_ab], rec);
        b.out(Role::Yong, 0, sig, Body::Shown(body));
        is_law_err(commit(&mut st, b.close()), LiError::LevelArity { expected: 0, found: 1 })
            .map(|_| "LiError::LevelArity { expected: 0, found: 1 }".into())
    });

    // C11. Prop large elim rejection on Or (motive into Type 0)
    record(&mut cases, "neg_prop_large_elim_or_into_type", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let or_f = make_or_unit(&mut st);
        let mut b = B::new();
        let [v0, v1, v2] = [0, 1, 2].map(|i| b.v(i));
        let (prop, ty) = (b.prop(), b.ty());
        let ko = b.import(or_f, 0);
        let or_r = b.ext(ko, &[]);
        let or_ab = b.apps(or_r, &[v1, v0]);
        let sig = b.pis(&[prop, prop, or_ab], ty);
        let or_21 = b.apps(or_r, &[v2, v1]);
        let motive = b.lam(or_21, ty);
        let rec = b.erec(ko, &[]);
        let rec_app = b.apps(rec, &[v2, v1, motive]);
        let body = b.lams(&[prop, prop, or_ab], rec_app);
        b.out(Role::Yong, 0, sig, Body::Shown(body));
        is_law_err(commit(&mut st, b.close()), LiError::TypeMismatch)
            .map(|_| "LiError::TypeMismatch (Or motive into Type 0)".into())
    });

    // C12. UnboundVar(0)
    record(&mut cases, "neg_unbound_var", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let (ty, v0) = (b.ty(), b.v(0));
        b.out(Role::Ti, 0, ty, Body::Shown(v0));
        is_law_err(commit(&mut st, b.close()), LiError::UnboundVar(0))
            .map(|_| "LiError::UnboundVar(0)".into())
    });

    // C13. ForwardItemRef (self-reference ItemIdx(0))
    record(&mut cases, "neg_forward_item_ref_self", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let ty = b.ty();
        let me = b.iref(0, &[]);
        b.out(Role::Ti, 0, ty, Body::Shown(me));
        is_law_err(commit(&mut st, b.close()), LiError::ForwardItemRef { target: ItemIdx(0) })
            .map(|_| "LiError::ForwardItemRef { target: ItemIdx(0) }".into())
    });

    // C14. ForwardItemRef (reference to later item ItemIdx(1))
    record(&mut cases, "neg_forward_item_ref_later", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let (ty, prop) = (b.ty(), b.prop());
        let later = b.iref(1, &[]);
        b.out(Role::Ti, 0, ty, Body::Shown(later));
        b.out(Role::Ti, 0, ty, Body::Shown(prop));
        is_law_err(commit(&mut st, b.close()), LiError::ForwardItemRef { target: ItemIdx(1) })
            .map(|_| "LiError::ForwardItemRef { target: ItemIdx(1) }".into())
    });

    // C15. HiddenInductive constructor access
    record(&mut cases, "neg_hidden_inductive_ctor_access", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let (ty, s) = (b.ty(), b.selfi());
        let secret = b.ind(310, 0, ty, &[s]);
        b.out(Role::Ti, 0, ty, Body::Hidden(secret));
        let hf = commit_ok(&mut st, b.close());
        let mut b2 = B::new();
        let k = b2.import(hf, 0);
        let t = b2.ext(k, &[]);
        let c = b2.ector(k, 0, &[]);
        b2.out(Role::Yong, 0, t, Body::Shown(c));
        is_law_err(commit(&mut st, b2.close()), LiError::HiddenInductive)
            .map(|_| "LiError::HiddenInductive".into())
    });

    // C16. HiddenInductive recursor access
    record(&mut cases, "neg_hidden_inductive_rec_access", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let (ty, s) = (b.ty(), b.selfi());
        let secret = b.ind(311, 0, ty, &[s]);
        b.out(Role::Ti, 0, ty, Body::Hidden(secret));
        let hf = commit_ok(&mut st, b.close());
        let mut b2 = B::new();
        let k = b2.import(hf, 0);
        let t = b2.ext(k, &[]);
        let r = b2.erec(k, &[l1()]);
        b2.out(Role::Yong, 0, t, Body::Shown(r));
        is_law_err(commit(&mut st, b2.close()), LiError::HiddenInductive)
            .map(|_| "LiError::HiddenInductive (recursor)".into())
    });

    // C17. LvNotProp (Role::Lv with Type 0 signature)
    record(&mut cases, "neg_lv_not_prop", Category::Negative, {
        let mut st = St::new(WenLiLaw);
        let mut b = B::new();
        let (ty, prop) = (b.ty(), b.prop());
        b.out(Role::Lv, 0, ty, Body::Hidden(prop));
        is_law_err(commit(&mut st, b.close()), LiError::LvNotProp)
            .map(|_| "LiError::LvNotProp".into())
    });

    // C18. SelfIndEscape, IndNotAtRoot, FaceRefersInterior combined structural check
    record(&mut cases, "neg_self_ind_ind_root_face_interior", Category::Negative, (|| {
        let mut st = St::new(WenLiLaw);
        // SelfIndEscape
        let mut b1 = B::new();
        let (ty1, s1) = (b1.ty(), b1.selfi());
        b1.out(Role::Ti, 0, ty1, Body::Shown(s1));
        is_law_err(commit(&mut st, b1.close()), LiError::SelfIndEscape)?;
        // IndNotAtRoot
        let mut b2 = B::new();
        let (ty2, s2) = (b2.ty(), b2.selfi());
        let i2 = b2.ind(312, 0, ty2, &[s2]);
        let l2n = b2.lam(ty2, i2);
        let tt2 = b2.pi(ty2, ty2);
        b2.out(Role::Ti, 0, tt2, Body::Shown(l2n));
        is_law_err(commit(&mut st, b2.close()), LiError::IndNotAtRoot)?;
        // FaceRefersInterior
        let mut b3 = B::new();
        let (ty3, prop3) = (b3.ty(), b3.prop());
        b3.inner(Role::Ti, 0, ty3, Body::Shown(prop3));
        let r3 = b3.iref(0, &[]);
        b3.item(Role::Ti, Reach::Out, Wall::YAN, 0, r3, Body::Posited);
        is_law_err(commit(&mut st, b3.close()), LiError::FaceRefersInterior { target: ItemIdx(0) })?;
        Ok("SelfIndEscape + IndNotAtRoot + FaceRefersInterior".into())
    })());

    let _ = l2;

    let mut pure_li_referee_agreed = 0usize;
    let mut wall_gated_checked = 0usize;
    let mut negative_rejected_as_expected = 0usize;
    let mut mismatches = 0usize;
    for c in &cases {
        if c.agreed {
            match c.category {
                Category::PureLi => pure_li_referee_agreed += 1,
                Category::WallGated => wall_gated_checked += 1,
                Category::Negative => negative_rejected_as_expected += 1,
            }
        } else {
            mismatches += 1;
        }
    }

    SuiteReport {
        total: cases.len(),
        pure_li_referee_agreed,
        wall_gated_checked,
        negative_rejected_as_expected,
        mismatches,
        cases,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn xing_differential_full_suite_has_zero_mismatches() {
        let report = run_all();
        assert!(report.total >= 40, "expected >= 40 cases, got {}", report.total);
        if report.mismatches > 0 {
            let failures: Vec<String> = report
                .cases
                .iter()
                .filter(|c| !c.agreed)
                .map(|c| format!("[{}] {}: {}", c.category.as_str(), c.id, c.detail))
                .collect();
            panic!(
                "{} mismatch(es) out of {}:\n{}",
                report.mismatches,
                report.total,
                failures.join("\n")
            );
        }
        assert_eq!(
            report.pure_li_referee_agreed
                + report.wall_gated_checked
                + report.negative_rejected_as_expected,
            report.total
        );
    }
}
