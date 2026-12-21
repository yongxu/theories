//! One `daoli-kernel-v2` declaration → one native item (`daoli-wen-li` [`Xing`] nodes in a
//! `daoli-wen-ti` [`Yun`]), structurally, on the fragment both sides share.
//!
//! This is the inverse of `daoli-wen-referee`'s `linearize` on that fragment:
//!
//! | kernel-v2 declaration | native item |
//! |---|---|
//! | `Def { transparent: true }` | `Body::Shown`, `Role::Yong` |
//! | `Def { transparent: false }` | `Body::Hidden`, `Role::Yong` |
//! | `Theorem` | `Body::Hidden`, `Role::Lv` |
//! | `Inductive` (+ its constructors and recursor) | `Body::Shown(Ind)`, `Role::Ti` |
//! | `ChronicleNotice` (`闻`, type `Prop`, no body) | `Body::Posited`, wall `闻` |
//! | `StanceDecl` (`愿`, type `Prop`, no body) | `Body::Posited`, wall `愿` |
//!
//! A use of a constructor or recursor becomes `ItemCtor`/`ExtCtor` or `ItemRec`/`ExtRec` of the
//! inductive's item; inside an inductive's own constructor types the inductive becomes
//! `SelfInd`. Binder role tags (`RoleSlot`) have no native form and are dropped (they carry no
//! logical content: kernel-v2 conversion ignores them, and the referee re-emits `RoleSlot::Any`).
//! Walls: `S2 → 验`, `S3 → 愿`, `U → 闻`, `Eff`/partial execution `→ 运`.
//!
//! A non-top precondition header is refused unless the caller sets it aside explicitly
//! ([`UnitBuilder::set_aside_precond`]); the measurement counts both runs apart. Even when set
//! aside, a header that carries a wall of its own (a `愿` permission clause, or a `喻`
//! fidelity-loss ledger) is refused: setting it aside would turn a guarded item into a pure
//! `理` one.
//!
//! Every construct of the declaration itself is found before any dependency is looked up: the
//! declaration-level checks, then a scan of all its terms for `Quote`. So a declaration that
//! both quotes and names a refused declaration is counted as `quote`.
//!
//! Anything else is **not approximated**: the translator returns a typed refusal
//! ([`Construct`]) naming what has no native form, or [`Miss::Dep`] naming a constant that has
//! no native item (because it was refused itself, or was never offered).

use std::collections::{BTreeMap, HashMap};

use daoli_kernel_v2::{
    ConstId, DeclKindV2, DeclV2, Env, Level as KLevel, PrecondExpr, PrecondHeader, Term, Totality,
};
use daoli_wen_li::{Level as WLevel, WenLiLaw, Xing};
use daoli_wen_ti::{
    Body, CandidateZi, FaceId, ImportIdx, ItemIdx, ItemMeta, Law, Local, Node, Reach, Role,
    TiError, Wall, Yun,
};

/// Where the declarations come from (an [`Env`], or a hand-made map in tests).
pub trait DeclSource {
    fn decl(&self, id: ConstId) -> Option<&DeclV2>;
}

impl DeclSource for Env {
    fn decl(&self, id: ConstId) -> Option<&DeclV2> {
        self.get(id)
    }
}

impl DeclSource for BTreeMap<ConstId, DeclV2> {
    fn decl(&self, id: ConstId) -> Option<&DeclV2> {
        self.get(&id)
    }
}

/// A construct of kernel-v2 that the native stack has no form for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Construct {
    /// `Term::Quote` (Wall-4 stratified quotation, `述`): no quotation node in [`Xing`].
    Quote,
    /// Unpromoted execution declaration (`运`): its body is an execution term, not a native `Fix`.
    ExecDecl,
    /// Promoted execution (`用`): a total value carried with a rank certificate.
    PromotedExec,
    /// `归图` host-analysis bridge: a posit anchored to a Lean theorem; no native wall says that.
    HostAnalysisBridge,
    /// `喻` analogy bridge with its fidelity-loss ledger.
    AnalogyBridge,
    /// `开维` stage opening with its three-ticket certificate.
    StageOpen,
    /// A non-top precondition header: native items carry no precondition.
    Precondition,
    /// A precondition header with a `愿` permission clause (`YuanPermitted`): refused even when
    /// headers are set aside, because dropping it would drop a normative wall.
    PreconditionYuan,
    /// A precondition header with a `喻` fidelity-loss ledger (`YuDualLedger`): refused even
    /// when headers are set aside, as `喻` bridges are.
    PreconditionYuLedger,
    /// Universe level constraints: native items carry none.
    LevelConstraints,
    /// `uses_host_analysis`: the cone reaches a host-analysis step.
    HostAnalysisCone,
    /// More universe parameters than a native item holds (`u8`).
    TooManyLevelParams,
    /// A universe parameter index beyond `u16`.
    LevelParamOutOfRange,
    /// A de Bruijn index beyond `u16`.
    VarOutOfRange,
    /// A stratum beyond `u16`.
    StratumOutOfRange,
    /// The inductive occurs in its own constructor types at levels other than its parameters.
    SelfAtOtherLevels,
    /// A constructor or recursor offered on its own (they come with their inductive).
    DetachedCtorOrRec,
    /// A constant that the source does not have.
    UnknownConstant,
    /// More items than one unit holds (`u16`).
    UnitCapacity,
}

impl Construct {
    pub fn as_str(self) -> &'static str {
        match self {
            Construct::Quote => "quote",
            Construct::ExecDecl => "exec-decl",
            Construct::PromotedExec => "promoted-exec",
            Construct::HostAnalysisBridge => "host-analysis-bridge",
            Construct::AnalogyBridge => "analogy-bridge",
            Construct::StageOpen => "stage-open",
            Construct::Precondition => "precondition-header",
            Construct::PreconditionYuan => "precondition-yuan-clause",
            Construct::PreconditionYuLedger => "precondition-yu-ledger",
            Construct::LevelConstraints => "level-constraints",
            Construct::HostAnalysisCone => "host-analysis-cone",
            Construct::TooManyLevelParams => "too-many-level-params",
            Construct::LevelParamOutOfRange => "level-param-out-of-range",
            Construct::VarOutOfRange => "var-out-of-range",
            Construct::StratumOutOfRange => "stratum-out-of-range",
            Construct::SelfAtOtherLevels => "self-at-other-levels",
            Construct::DetachedCtorOrRec => "detached-ctor-or-rec",
            Construct::UnknownConstant => "unknown-constant",
            Construct::UnitCapacity => "unit-capacity",
        }
    }
}

/// Why one declaration could not be translated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Miss {
    /// The declaration itself uses a construct with no native form.
    Construct(Construct),
    /// It names a constant that has no native item.
    Dep(ConstId),
}

impl From<Construct> for Miss {
    fn from(c: Construct) -> Self {
        Miss::Construct(c)
    }
}

/// Where a kernel constant lives in the native store.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum NativeRef {
    Item { face: FaceId, item: ItemIdx },
    Ctor { face: FaceId, item: ItemIdx, ctor: u16 },
    Rec { face: FaceId, item: ItemIdx },
}

impl NativeRef {
    pub fn face(self) -> FaceId {
        match self {
            NativeRef::Item { face, .. } | NativeRef::Ctor { face, .. } | NativeRef::Rec { face, .. } => face,
        }
    }

    pub fn item(self) -> ItemIdx {
        match self {
            NativeRef::Item { item, .. } | NativeRef::Ctor { item, .. } | NativeRef::Rec { item, .. } => item,
        }
    }
}

/// Where a kernel constant lives in the unit being built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalRef {
    Item(ItemIdx),
    Ctor(ItemIdx, u16),
    Rec(ItemIdx),
}

impl LocalRef {
    pub fn at(self, face: FaceId) -> NativeRef {
        match self {
            LocalRef::Item(item) => NativeRef::Item { face, item },
            LocalRef::Ctor(item, ctor) => NativeRef::Ctor { face, item, ctor },
            LocalRef::Rec(item) => NativeRef::Rec { face, item },
        }
    }
}

/// The native wall of a kernel declaration.
pub fn wall_of(d: &DeclV2) -> Wall {
    let t = d.taint;
    let mut w = Wall::LI;
    if t.has_s2 {
        w = w.join(Wall::YAN);
    }
    if t.has_s3 {
        w = w.join(Wall::YUAN);
    }
    if t.has_u {
        w = w.join(Wall::WEN);
    }
    if t.has_eff || d.totality == Totality::PartialExec {
        w = w.join(Wall::YUN);
    }
    w
}

/// Declaration-level refusal, before any term is looked at. With `set_aside_precond`, a
/// non-top precondition header is not refused but left behind (the measurement's second run:
/// what would pass if the header had a native home).
pub fn decl_construct(d: &DeclV2, set_aside_precond: bool) -> Option<Construct> {
    let kind = match &d.kind {
        DeclKindV2::ExecDecl { .. } => Some(Construct::ExecDecl),
        DeclKindV2::PromotedExec { .. } => Some(Construct::PromotedExec),
        DeclKindV2::HostAnalysisBridge { .. } => Some(Construct::HostAnalysisBridge),
        DeclKindV2::AnalogyBridge { .. } => Some(Construct::AnalogyBridge),
        DeclKindV2::StageOpen { .. } => Some(Construct::StageOpen),
        DeclKindV2::Ctor(_) | DeclKindV2::Recursor(_) => Some(Construct::DetachedCtorOrRec),
        DeclKindV2::Def { .. }
        | DeclKindV2::Theorem { .. }
        | DeclKindV2::Inductive(_)
        | DeclKindV2::ChronicleNotice { .. }
        | DeclKindV2::StanceDecl { .. } => None,
    };
    let header = d.precond != PrecondHeader::top();
    kind.or(if header && !set_aside_precond {
        Some(Construct::Precondition)
    } else if header && precond_has(&d.precond.expr, &|e| matches!(e, PrecondExpr::YuanPermitted { .. })) {
        Some(Construct::PreconditionYuan)
    } else if header && precond_has(&d.precond.expr, &|e| matches!(e, PrecondExpr::YuDualLedger { .. })) {
        Some(Construct::PreconditionYuLedger)
    } else if !d.level_constraints.is_empty() {
        Some(Construct::LevelConstraints)
    } else if d.uses_host_analysis {
        Some(Construct::HostAnalysisCone)
    } else if d.level_params > u32::from(u8::MAX) {
        Some(Construct::TooManyLevelParams)
    } else if d.stratum.map_or(false, |s| s > u32::from(u16::MAX)) {
        Some(Construct::StratumOutOfRange)
    } else {
        None
    })
}

/// Does some clause of a precondition expression satisfy `p`?
pub fn precond_has(e: &PrecondExpr, p: &dyn Fn(&PrecondExpr) -> bool) -> bool {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if p(e) {
            return true;
        }
        match e {
            PrecondExpr::And(v) | PrecondExpr::Or(v) => stack.extend(v.iter()),
            PrecondExpr::Refines { base, extra } => stack.extend([&**base, &**extra]),
            _ => {}
        }
    }
    false
}

/// Does a term contain `Term::Quote` (explicit stack: kernel terms can be deep)?
pub fn has_quote(t: &Term) -> bool {
    let mut stack = vec![t];
    while let Some(t) = stack.pop() {
        match t {
            Term::Sort(_) | Term::Var(_) | Term::Const(..) => {}
            Term::Pi { dom, cod: b, .. } | Term::Lam { dom, body: b, .. } => stack.extend([&**dom, &**b]),
            Term::App(f, a) => stack.extend([&**f, &**a]),
            Term::Let { dom, val, body } => stack.extend([&**dom, &**val, &**body]),
            Term::Quote { .. } => return true,
        }
    }
    false
}

/// Every term of a declaration: its type, its value or proof, its constructor types.
pub fn decl_terms<'a, S: DeclSource + ?Sized>(src: &'a S, d: &'a DeclV2) -> Vec<&'a Term> {
    let mut v = vec![&d.ty];
    match &d.kind {
        DeclKindV2::Def { val, .. } => v.push(val),
        DeclKindV2::Theorem { proof } => v.push(proof),
        DeclKindV2::Inductive(info) => v.extend(info.ctor_ids.iter().filter_map(|c| src.decl(*c)).map(|c| &c.ty)),
        _ => {}
    }
    v
}

/// The kernel declaration kind, as a short word.
pub fn kind_name(d: &DeclV2) -> &'static str {
    match &d.kind {
        DeclKindV2::Def { transparent: true, .. } => "def",
        DeclKindV2::Def { transparent: false, .. } => "opaque-def",
        DeclKindV2::Theorem { .. } => "theorem",
        DeclKindV2::Inductive(_) => "inductive",
        DeclKindV2::Ctor(_) => "ctor",
        DeclKindV2::Recursor(_) => "recursor",
        DeclKindV2::ExecDecl { .. } => "exec-decl",
        DeclKindV2::PromotedExec { .. } => "promoted-exec",
        DeclKindV2::ChronicleNotice { .. } => "chronicle-notice",
        DeclKindV2::StanceDecl { .. } => "stance",
        DeclKindV2::HostAnalysisBridge { .. } => "host-analysis-bridge",
        DeclKindV2::AnalogyBridge { .. } => "analogy-bridge",
        DeclKindV2::StageOpen { .. } => "stage-open",
    }
}

pub(crate) fn level(l: &KLevel) -> Result<WLevel, Construct> {
    // Levels are small; their depth is bounded by the kernel's own checks.
    Ok(match l {
        KLevel::Zero => WLevel::Zero,
        KLevel::Succ(a) => WLevel::succ(level(a)?),
        KLevel::Max(a, b) => WLevel::max(level(a)?, level(b)?),
        KLevel::IMax(a, b) => WLevel::imax(level(a)?, level(b)?),
        KLevel::Param(p) => WLevel::Param(u16::try_from(*p).map_err(|_| Construct::LevelParamOutOfRange)?),
    })
}

fn levels(ls: &[KLevel]) -> Result<Box<[WLevel]>, Construct> {
    ls.iter().map(level).collect::<Result<Vec<_>, _>>().map(Vec::into_boxed_slice)
}

/// One native unit under construction: items added one kernel declaration at a time.
pub struct UnitBuilder<'g> {
    global: &'g BTreeMap<ConstId, NativeRef>,
    yun: Yun<Xing>,
    intern: HashMap<Vec<u8>, Local>,
    imports: BTreeMap<(FaceId, ItemIdx), ImportIdx>,
    local: BTreeMap<ConstId, LocalRef>,
    items: Vec<ConstId>,
    next_tag: u16,
    /// See [`decl_construct`].
    pub set_aside_precond: bool,
}

impl<'g> UnitBuilder<'g> {
    /// `global` maps constants of committed units; `first_tag` is the `Ind` tag of the unit's
    /// first inductive (tags count inductives in admission order, as the skin does).
    pub fn new(global: &'g BTreeMap<ConstId, NativeRef>, first_tag: u16) -> Self {
        Self {
            global,
            yun: Yun::new(),
            intern: HashMap::new(),
            imports: BTreeMap::new(),
            local: BTreeMap::new(),
            items: Vec::new(),
            next_tag: first_tag,
            set_aside_precond: false,
        }
    }

    /// The primary kernel constant of every item, in item order.
    pub fn items(&self) -> &[ConstId] {
        &self.items
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// Kernel constants of this unit (items, constructors, recursors).
    pub fn local_refs(&self) -> &BTreeMap<ConstId, LocalRef> {
        &self.local
    }

    /// The tag the next unit's first inductive gets.
    pub fn next_tag(&self) -> u16 {
        self.next_tag
    }

    fn node(&mut self, n: Xing) -> Local {
        let mut key = Vec::new();
        n.encode_canonical(&mut key);
        if let Some(l) = self.intern.get(&key) {
            return *l;
        }
        let l = self.yun.push_node(n);
        self.intern.insert(key, l);
        l
    }

    fn import(&mut self, face: FaceId, item: ItemIdx) -> ImportIdx {
        if let Some(k) = self.imports.get(&(face, item)) {
            return *k;
        }
        let k = self.yun.add_import(face, item);
        self.imports.insert((face, item), k);
        k
    }

    fn const_node(&mut self, id: ConstId, ls: &[KLevel], self_ind: Option<(ConstId, u32)>) -> Result<Xing, Miss> {
        if let Some((sid, n)) = self_ind {
            if id == sid {
                let uniform = ls.len() == n as usize && ls.iter().enumerate().all(|(i, l)| *l == KLevel::Param(i as u32));
                return if uniform { Ok(Xing::SelfInd) } else { Err(Construct::SelfAtOtherLevels.into()) };
            }
        }
        let levels = levels(ls)?;
        if let Some(r) = self.local.get(&id) {
            return Ok(match *r {
                LocalRef::Item(item) => Xing::ItemRef { item, levels },
                LocalRef::Ctor(item, ctor_idx) => Xing::ItemCtor { item, ctor_idx, levels },
                LocalRef::Rec(item) => Xing::ItemRec { item, levels },
            });
        }
        match self.global.get(&id).copied() {
            Some(NativeRef::Item { face, item }) => Ok(Xing::Ext { import: self.import(face, item), levels }),
            Some(NativeRef::Ctor { face, item, ctor }) => {
                Ok(Xing::ExtCtor { import: self.import(face, item), ctor_idx: ctor, levels })
            }
            Some(NativeRef::Rec { face, item }) => Ok(Xing::ExtRec { import: self.import(face, item), levels }),
            None => Err(Miss::Dep(id)),
        }
    }

    /// Translate one term (explicit stack: kernel terms can be deep).
    pub fn term(&mut self, t: &Term, self_ind: Option<(ConstId, u32)>) -> Result<Local, Miss> {
        enum F<'a> {
            Visit(&'a Term),
            Pi,
            Lam,
            App,
            Let,
        }
        let mut stack = vec![F::Visit(t)];
        let mut vals: Vec<Local> = Vec::new();
        let pop = |vals: &mut Vec<Local>| vals.pop().expect("translator value stack");
        while let Some(f) = stack.pop() {
            match f {
                F::Visit(t) => match t {
                    Term::Sort(l) => {
                        let n = Xing::Sort(level(l)?);
                        vals.push(self.node(n));
                    }
                    Term::Var(i) => {
                        let i = u16::try_from(*i).map_err(|_| Construct::VarOutOfRange)?;
                        vals.push(self.node(Xing::Var(i)));
                    }
                    Term::Const(id, ls) => {
                        let n = self.const_node(*id, ls, self_ind)?;
                        vals.push(self.node(n));
                    }
                    Term::Pi { dom, cod, .. } => stack.extend([F::Pi, F::Visit(cod), F::Visit(dom)]),
                    Term::Lam { dom, body, .. } => stack.extend([F::Lam, F::Visit(body), F::Visit(dom)]),
                    Term::App(fun, arg) => stack.extend([F::App, F::Visit(arg), F::Visit(fun)]),
                    Term::Let { dom, val, body } => {
                        stack.extend([F::Let, F::Visit(body), F::Visit(val), F::Visit(dom)])
                    }
                    Term::Quote { .. } => return Err(Construct::Quote.into()),
                },
                F::Pi => {
                    let (cod, dom) = (pop(&mut vals), pop(&mut vals));
                    vals.push(self.node(Xing::Pi { dom, cod }));
                }
                F::Lam => {
                    let (body, dom) = (pop(&mut vals), pop(&mut vals));
                    vals.push(self.node(Xing::Lam { dom, body }));
                }
                F::App => {
                    let (arg, fun) = (pop(&mut vals), pop(&mut vals));
                    vals.push(self.node(Xing::App { fun, arg }));
                }
                F::Let => {
                    let (body, val, ty) = (pop(&mut vals), pop(&mut vals), pop(&mut vals));
                    vals.push(self.node(Xing::Let { ty, val, body }));
                }
            }
        }
        Ok(pop(&mut vals))
    }

    /// Translate declaration `id` into the next item. On a refusal nothing is added (nodes
    /// already pushed are unreachable and dropped by `Yun::close`).
    pub fn add<S: DeclSource + ?Sized>(&mut self, src: &S, id: ConstId) -> Result<ItemIdx, Miss> {
        let d = src.decl(id).ok_or(Miss::Construct(Construct::UnknownConstant))?;
        if let Some(c) = decl_construct(d, self.set_aside_precond) {
            return Err(c.into());
        }
        if decl_terms(src, d).into_iter().any(has_quote) {
            return Err(Construct::Quote.into());
        }
        if self.items.len() >= u16::MAX as usize {
            return Err(Miss::Construct(Construct::UnitCapacity));
        }
        let item = ItemIdx(self.items.len() as u16);
        let stratum = d.stratum.unwrap_or(0) as u16;
        let univ_params = d.level_params as u8;
        let wall = wall_of(d);
        let sig = self.term(&d.ty, None)?;
        let (body, role, ctor_refs) = match &d.kind {
            DeclKindV2::Def { val, transparent } => {
                let b = self.term(val, None)?;
                (if *transparent { Body::Shown(b) } else { Body::Hidden(b) }, Role::Yong, Vec::new())
            }
            DeclKindV2::Theorem { proof } => (Body::Hidden(self.term(proof, None)?), Role::Lv, Vec::new()),
            DeclKindV2::Inductive(info) => {
                let mut ctor_tys = Vec::with_capacity(info.ctor_ids.len());
                let mut refs = Vec::with_capacity(info.ctor_ids.len() + 1);
                for (k, cid) in info.ctor_ids.iter().enumerate() {
                    let cd = src.decl(*cid).ok_or(Miss::Construct(Construct::UnknownConstant))?;
                    ctor_tys.push(self.term(&cd.ty, Some((id, d.level_params)))?);
                    refs.push((*cid, LocalRef::Ctor(item, k as u16)));
                }
                refs.push((info.rec_id, LocalRef::Rec(item)));
                let num_params = u16::try_from(info.num_params).map_err(|_| Construct::VarOutOfRange)?;
                let ind = self.node(Xing::Ind {
                    tag: self.next_tag,
                    num_params,
                    arity: sig,
                    ctor_tys: ctor_tys.into_boxed_slice(),
                });
                self.next_tag = self.next_tag.wrapping_add(1);
                (Body::Shown(ind), Role::Ti, refs)
            }
            DeclKindV2::ChronicleNotice { .. } | DeclKindV2::StanceDecl { .. } => {
                (Body::Posited, Role::Yong, Vec::new())
            }
            _ => return Err(Construct::UnknownConstant.into()),
        };
        let got = self.yun.add_item(ItemMeta { sig, body, role, reach: Reach::Out, wall, stratum, univ_params });
        debug_assert_eq!(got, item);
        self.items.push(id);
        self.local.insert(id, LocalRef::Item(item));
        for (cid, r) in ctor_refs {
            self.local.insert(cid, r);
        }
        Ok(item)
    }

    /// Seal the unit for `WenLiLaw` at the skin's format version.
    pub fn close(self) -> Result<CandidateZi<Xing>, TiError> {
        self.yun.close(daoli_wen_skin::FORMAT_VERSION, <WenLiLaw as Law<Xing>>::LAW_ID)
    }
}
