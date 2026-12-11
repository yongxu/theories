//! The measurement: the prelude and the elaborated theorems, translated, admitted by
//! `WenLiLaw`, refereed by kernel-v2, compared with their sources, and said in the classical
//! skin.

use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

use daoli_kernel_v2::{
    encode_dcert_v2, is_def_eq_with_ctx, verify_dcert_v2_against_goal, CertBundleV2, ConstId, DeclKindV2, DeclV2,
    Env, PrecondHeader, RoleSlot, Term,
};
use daoli_wen4_elab::ElabReport;
use daoli_wen_li::{WenLiLaw, Xing};
use daoli_wen_referee::{
    face_goal, generous_budget, linearize_with, verify_unit_cone, ConeVerdict, ItemConsts, ItemGoal, Limits,
    RefereeError,
};
use daoli_wen_skin::classical::unit_signatures_to_classical;
use daoli_wen_skin::{CtorNames, DualName, ItemNames, SkinSideTable, UnitNames};
use daoli_wen_ti::{FaceId, ItemIdx, Reach, Store, Wall};

use crate::corpus::{is_prelude, primary_id, theorem_keys, Corpus, Prelude};
use crate::port::{PortState, Refusal, Status, UnitRecord};
use crate::translate::{kind_name, DeclSource, NativeRef};
use crate::util::scrub_faces;

/// How the statement kernel-v2 gets back compares with the declaration it came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Faith {
    /// Identical after renumbering constants, binder role tags included.
    Identical,
    /// Identical after renumbering constants and erasing binder role tags (the native stack
    /// has no role tags; the referee emits `RoleSlot::Any`).
    IdenticalUpToRoles,
    /// Not identical, but definitionally equal in the referee's environment.
    ConvertibleOnly,
    /// A different statement: a blocker.
    Different,
}

impl Faith {
    pub fn as_str(self) -> &'static str {
        match self {
            Faith::Identical => "identical",
            Faith::IdenticalUpToRoles => "identical-up-to-role-tags",
            Faith::ConvertibleOnly => "convertible-only",
            Faith::Different => "different",
        }
    }

    /// Identical statement (role tags carry no logical content).
    pub fn is_identical(self) -> bool {
        matches!(self, Faith::Identical | Faith::IdenticalUpToRoles)
    }
}

/// The fate of one kernel declaration.
#[derive(Clone, Debug)]
pub struct DeclRec {
    pub id: ConstId,
    pub name: String,
    pub kind: &'static str,
    pub translated: bool,
    /// `None`: admitted.
    pub refusal: Option<Refusal>,
    pub wall: Option<Wall>,
    /// `None`: not sent (refused earlier, or walled).
    pub referee: Option<Result<Limit, String>>,
    /// The worst of [`DeclRec::aspects`].
    pub faith: Option<Faith>,
    /// Every aspect compared on the way back, with its verdict (see [`ASPECTS`]).
    pub aspects: Vec<(&'static str, Faith)>,
    /// The source declaration's stratum, as kernel-v2 has it (`None` and `Some(0)` apart).
    pub stratum_src: Option<u32>,
    /// The source declaration carries a non-top precondition header.
    pub precond: bool,
    /// The header names a declaration it refines (`refines_decl`).
    pub refines: bool,
    /// The classical signature with the elaborator's names, or why there is none (admitted
    /// items only).
    pub classical: Option<Result<String, String>>,
    /// The same with placeholders for the names the classical skin cannot say.
    pub classical_ph: Option<Result<String, String>>,
}

impl DeclRec {
    pub fn admitted(&self) -> bool {
        self.refusal.is_none()
    }
    pub fn refereed(&self) -> bool {
        matches!(self.referee, Some(Ok(_)))
    }
    pub fn faithful(&self) -> bool {
        self.faith.map_or(false, Faith::is_identical)
    }
}

/// One theorem of the fidelity ledger.
#[derive(Clone, Debug)]
pub struct ThmRec {
    pub key: String,
    pub root: ConstId,
    pub class: &'static str,
    pub route: &'static str,
    /// The theorem's kernel declaration carries a non-top precondition header.
    pub precond_header: bool,
    /// The strict run.
    pub strict: DeclRec,
    /// The run with precondition headers set aside.
    pub set_aside: DeclRec,
}

#[derive(Clone, Debug)]
pub struct FileRec {
    pub rel: String,
    /// `Err(code)`: the file does not elaborate.
    pub body: Result<FileBody, String>,
}

#[derive(Clone, Debug)]
pub struct FileBody {
    /// The file's own declarations (and those of the modules it imports), strict run.
    pub strict: Vec<DeclRec>,
    /// The same, precondition headers set aside.
    pub set_aside: Vec<DeclRec>,
    pub theorems: Vec<ThmRec>,
}

#[derive(Clone, Debug, Default)]
pub struct Timings {
    pub elaborate: Duration,
    pub translate: Duration,
    pub admit: Duration,
    pub referee: Duration,
    pub faith: Duration,
    pub classical: Duration,
    /// `(label, items, time)` per commit attempt.
    pub admit_curve: Vec<(String, usize, Duration)>,
}

/// Name-registration counts for the classical skin.
#[derive(Clone, Debug, Default)]
pub struct NameCounts {
    /// Names offered (items, constructors, recursors).
    pub offered: usize,
    /// Taken by the table (Han or not).
    pub registered: usize,
    /// Refused by the side table (not an atom, a keyword, or already taken): a placeholder
    /// stood in.
    pub refused_by_table: usize,
    /// Registered but not sayable in the classical skin (not all Han, or a keyword).
    pub unsayable: usize,
}

pub struct Measurement {
    pub store: Store<Xing, WenLiLaw>,
    pub prelude: Prelude,
    /// The port state after the prelude.
    pub base: PortState,
    /// The side tables after the prelude.
    pub tables: Tables,
    pub sections: Vec<(String, Vec<DeclRec>)>,
    pub files: Vec<FileRec>,
    pub timings: Timings,
    /// Name registration with the elaborator's names (prelude and strict file runs).
    pub names: NameCounts,
    /// `(scope, placeholder, kernel name)`.
    pub legend: Vec<(String, String, String)>,
}

// ------------------------------------------------------------------------------- terms

fn erase_roles(t: &Term) -> Term {
    match t {
        Term::Sort(_) | Term::Var(_) | Term::Const(..) => t.clone(),
        Term::Pi { dom, cod, .. } => {
            Term::Pi { role: RoleSlot::Any, dom: Box::new(erase_roles(dom)), cod: Box::new(erase_roles(cod)) }
        }
        Term::Lam { dom, body, .. } => {
            Term::Lam { role: RoleSlot::Any, dom: Box::new(erase_roles(dom)), body: Box::new(erase_roles(body)) }
        }
        Term::App(f, a) => Term::App(Box::new(erase_roles(f)), Box::new(erase_roles(a))),
        Term::Let { dom, val, body } => Term::Let {
            dom: Box::new(erase_roles(dom)),
            val: Box::new(erase_roles(val)),
            body: Box::new(erase_roles(body)),
        },
        Term::Quote { meta_stratum, target_stratum, inner } => Term::Quote {
            meta_stratum: *meta_stratum,
            target_stratum: *target_stratum,
            inner: Box::new(erase_roles(inner)),
        },
    }
}

/// `t` with every constant renumbered by `map`; `None` if one is missing.
fn renumber(t: &Term, map: &BTreeMap<ConstId, ConstId>) -> Option<Term> {
    Some(match t {
        Term::Sort(_) | Term::Var(_) => t.clone(),
        Term::Const(id, ls) => Term::Const(*map.get(id)?, ls.clone()),
        Term::Pi { role, dom, cod } => {
            Term::Pi { role: *role, dom: Box::new(renumber(dom, map)?), cod: Box::new(renumber(cod, map)?) }
        }
        Term::Lam { role, dom, body } => {
            Term::Lam { role: *role, dom: Box::new(renumber(dom, map)?), body: Box::new(renumber(body, map)?) }
        }
        Term::App(f, a) => Term::App(Box::new(renumber(f, map)?), Box::new(renumber(a, map)?)),
        Term::Let { dom, val, body } => Term::Let {
            dom: Box::new(renumber(dom, map)?),
            val: Box::new(renumber(val, map)?),
            body: Box::new(renumber(body, map)?),
        },
        Term::Quote { meta_stratum, target_stratum, inner } => Term::Quote {
            meta_stratum: *meta_stratum,
            target_stratum: *target_stratum,
            inner: Box::new(renumber(inner, map)?),
        },
    })
}

/// Compare one source statement with what kernel-v2 got back.
fn compare(orig: &Term, back: &Term, map: &BTreeMap<ConstId, ConstId>, env: &Env) -> Faith {
    let Some(moved) = renumber(orig, map) else { return Faith::Different };
    if moved == *back {
        return Faith::Identical;
    }
    let moved = erase_roles(&moved);
    if moved == erase_roles(back) {
        return Faith::IdenticalUpToRoles;
    }
    match is_def_eq_with_ctx(env, &[], &moved, back, &mut generous_budget()) {
        Ok(true) => Faith::ConvertibleOnly,
        _ => Faith::Different,
    }
}

/// The source → referee renumbering for every constant of the cone.
fn renumbering(table: &BTreeMap<ConstId, NativeRef>, cv: &ConeVerdict) -> BTreeMap<ConstId, ConstId> {
    let mut m = BTreeMap::new();
    for (kid, r) in table {
        let Some(ic) = cv.linear.consts(r.face(), r.item()) else { continue };
        let to = match r {
            NativeRef::Item { .. } => Some(ic.id),
            NativeRef::Ctor { ctor, .. } => ic.ctors.get(*ctor as usize).copied(),
            NativeRef::Rec { .. } => ic.rec,
        };
        if let Some(to) = to {
            m.insert(*kid, to);
        }
    }
    m
}

/// The aspects of a declaration compared with what kernel-v2 got back, in this order:
///
/// - `type`: the declaration's type;
/// - `ctor-types`: every constructor's type (inductives);
/// - `recursor-type`: the recursor's type (inductives);
/// - `inductive-shape`: parameters, indices, large elimination, result level and the number
///   of constructors (inductives);
/// - `level-params`: the number of universe parameters;
/// - `kind`: definition, theorem or inductive;
/// - `transparency`: a definition's `transparent` flag (kernel-v2 unfolds only transparent
///   definitions, so a flipped flag changes conversion);
/// - `def-value`: a definition's value (statements that mention a transparent definition
///   mean what its value says, through delta unfolding);
/// - `stratum`: the source stratum (`None` read as `0`) against the native item's stratum and
///   the stratum kernel-v2 got back (`None` read as `0`).
///
/// A theorem's proof is not compared: its statement is what it says, the referee rechecks the
/// proof, and kernel-v2 never unfolds a theorem.
pub const ASPECTS: [&str; 9] = [
    "type",
    "ctor-types",
    "recursor-type",
    "inductive-shape",
    "level-params",
    "kind",
    "transparency",
    "def-value",
    "stratum",
];

fn same(b: bool) -> Faith {
    if b {
        Faith::Identical
    } else {
        Faith::Different
    }
}

/// Compare one source declaration with the declaration kernel-v2 got back for its item.
fn aspects<S: DeclSource + ?Sized>(
    src: &S,
    d: &DeclV2,
    ic: &ItemConsts,
    native_stratum: Option<u16>,
    map: &BTreeMap<ConstId, ConstId>,
    env: &Env,
) -> Vec<(&'static str, Faith)> {
    let mut out = Vec::new();
    let Some(b) = env.get(ic.id) else {
        return vec![("type", Faith::Different)];
    };
    out.push(("type", compare(&d.ty, &b.ty, map, env)));
    match (&d.kind, &b.kind) {
        (DeclKindV2::Inductive(si), DeclKindV2::Inductive(bi)) => {
            let mut w = Faith::Identical;
            for (k, c) in si.ctor_ids.iter().enumerate() {
                let f = match (src.decl(*c), ic.ctors.get(k).and_then(|x| env.get(*x))) {
                    (Some(sc), Some(bc)) => compare(&sc.ty, &bc.ty, map, env),
                    _ => Faith::Different,
                };
                w = w.max(f);
            }
            out.push(("ctor-types", w));
            let r = match (src.decl(si.rec_id), ic.rec.and_then(|x| env.get(x))) {
                (Some(sr), Some(br)) => compare(&sr.ty, &br.ty, map, env),
                _ => Faith::Different,
            };
            out.push(("recursor-type", r));
            out.push((
                "inductive-shape",
                same(
                    si.num_params == bi.num_params
                        && si.num_indices == bi.num_indices
                        && si.allows_large_elim == bi.allows_large_elim
                        && si.result_level == bi.result_level
                        && si.ctor_ids.len() == bi.ctor_ids.len()
                        && si.ctor_ids.len() == ic.ctors.len(),
                ),
            ));
        }
        _ => {}
    }
    out.push(("level-params", same(d.level_params == b.level_params)));
    let kind_ok = matches!(
        (&d.kind, &b.kind),
        (DeclKindV2::Def { .. }, DeclKindV2::Def { .. })
            | (DeclKindV2::Theorem { .. }, DeclKindV2::Theorem { .. })
            | (DeclKindV2::Inductive(_), DeclKindV2::Inductive(_))
    );
    out.push(("kind", same(kind_ok)));
    if let (DeclKindV2::Def { val: sv, transparent: st }, DeclKindV2::Def { val: bv, transparent: bt }) =
        (&d.kind, &b.kind)
    {
        out.push(("transparency", same(st == bt)));
        out.push(("def-value", compare(sv, bv, map, env)));
    }
    let s = d.stratum.unwrap_or(0);
    out.push((
        "stratum",
        same(native_stratum.map(u32::from) == Some(s) && b.stratum.unwrap_or(0) == s),
    ));
    out
}

// ------------------------------------------------------------------------------- referee

/// Per primary constant: the referee's verdict and how each aspect came back (empty when the
/// referee refused).
pub type UnitVerdicts = BTreeMap<ConstId, (Result<Limit, String>, Vec<(&'static str, Faith)>)>;

/// Under which [`Limits`] the referee took a unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Limit {
    /// `verify_unit_cone`, the referee's default limits.
    Default,
    /// Refused at the default limits for size only, then taken at [`raised_limits`].
    Raised,
}

/// Size limits sixteen times the referee's defaults (term and total tree size).
pub fn raised_limits() -> Limits {
    let d = Limits::default();
    Limits { max_term_size: d.max_term_size * 16, max_total_size: d.max_total_size * 16, ..d }
}

/// `verify_unit_cone` under other limits. The referee exposes no such entry point; this is its
/// `verify_unit_cone` and `certify` (`daoli-wen-referee/src/verify.rs`) rebuilt from public
/// pieces: `linearize_with`, `face_goal`, and kernel-v2's certificate encoder and verifier.
pub fn verify_unit_cone_with(
    store: &Store<Xing, WenLiLaw>,
    face: FaceId,
    limits: &Limits,
) -> Result<ConeVerdict, String> {
    let e = |x: &dyn core::fmt::Debug| scrub_faces(&format!("{:?}", x));
    let linear = linearize_with(store, &[face], None, limits).map_err(|x| e(&x))?;
    let zi = store.get(face).ok_or("unit not in store")?;
    let mut goals = Vec::new();
    for (i, m) in zi.items().iter().enumerate() {
        if m.reach == Reach::Out {
            let item = ItemIdx(i as u16);
            goals.push((item, face_goal(store, &linear, face, item).map_err(|x| e(&x))?));
        }
    }
    let (_, root_goal) = goals.last().ok_or("no Out item")?;
    let mut budget = generous_budget();
    let bundle = CertBundleV2 { root_id: root_goal.root_id, decls: linear.decls.clone() };
    let bytes = encode_dcert_v2(&bundle, &mut budget).map_err(|x| e(&x))?;
    let verified = verify_dcert_v2_against_goal(&bytes, root_goal, &mut budget).map_err(|x| e(&x))?;
    if verified.root_id != root_goal.root_id || !verified.root_taint.is_pure_s1() || verified.uses_host_analysis {
        return Err(String::from("impure or wrong root"));
    }
    for (id, sig) in &linear.sig_checks {
        let d = verified.env.get(*id).ok_or("signature missing")?;
        if !is_def_eq_with_ctx(&verified.env, &[], &d.ty, sig, &mut budget).map_err(|x| e(&x))? {
            return Err(format!("SignatureMismatch {{ id: {id} }}"));
        }
    }
    let mut out = Vec::new();
    for (item, g) in &goals {
        let d = verified.env.get(g.root_id).ok_or("goal missing")?;
        if d.level_params != g.expected_level_params
            || !d.taint.is_pure_s1()
            || d.uses_host_analysis
            || !is_def_eq_with_ctx(&verified.env, &[], &d.ty, &g.expected_ty, &mut budget).map_err(|x| e(&x))?
        {
            return Err(format!("SignatureMismatch {{ id: {} }}", g.root_id));
        }
        out.push(ItemGoal { face, item: *item, id: g.root_id, name: d.name.clone() });
    }
    Ok(ConeVerdict { linear, root_id: root_goal.root_id, cert_bytes: bytes, verified, goals: out })
}

/// Second key and faithfulness for one pure unit.
pub fn referee_unit<S: DeclSource + ?Sized>(
    store: &Store<Xing, WenLiLaw>,
    state: &PortState,
    src: &S,
    unit: &UnitRecord,
    t: &mut Timings,
) -> UnitVerdicts {
    let mut out = BTreeMap::new();
    let t0 = Instant::now();
    let r = match verify_unit_cone(store, &[unit.face], None) {
        Ok(cv) => Ok((cv, Limit::Default)),
        Err(RefereeError::CertTooLarge { .. } | RefereeError::TermTooLarge { .. }) => {
            verify_unit_cone_with(store, unit.face, &raised_limits()).map(|cv| (cv, Limit::Raised))
        }
        Err(e) => Err(scrub_faces(&format!("{:?}", e))),
    };
    t.referee += t0.elapsed();
    match r {
        Err(msg) => {
            for id in &unit.items {
                out.insert(*id, (Err(msg.clone()), Vec::new()));
            }
        }
        Ok((cv, limit)) => {
            let t1 = Instant::now();
            let map = renumbering(&state.table, &cv);
            let zi = store.get(unit.face);
            for (i, id) in unit.items.iter().enumerate() {
                let Some(ic) = cv.linear.consts(unit.face, ItemIdx(i as u16)) else {
                    out.insert(*id, (Err(String::from("item missing from the linearization")), Vec::new()));
                    continue;
                };
                let native_stratum = zi.and_then(|z| z.items().get(i)).map(|m| m.stratum);
                let a = match src.decl(*id) {
                    Some(d) => aspects(src, d, ic, native_stratum, &map, &cv.verified.env),
                    None => vec![("type", Faith::Different)],
                };
                out.insert(*id, (Ok(limit), a));
            }
            t.faith += t1.elapsed();
        }
    }
    out
}

// ------------------------------------------------------------------------------- names

/// Which names the classical skin is given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Naming {
    /// The elaborator's names, as they are (most prelude names are ASCII kernel names).
    Elaborator,
    /// The elaborator's name where the classical skin can say it; otherwise a placeholder
    /// `名` + the constant id in Han digits (listed in the placeholder legend).
    Placeholders,
}

struct Namer<'a> {
    taken: BTreeSet<String>,
    naming: Naming,
    counts: Option<&'a mut NameCounts>,
    legend: &'a mut Vec<(String, String)>,
}

fn sayable(s: &str) -> bool {
    daoli_wen_skin::classical::Lexicon::sayable(s)
}

/// Copied from `daoli-wen-skin/src/table.rs` (`is_atom`, crate-private there).
fn is_atom(s: &str) -> bool {
    !s.is_empty()
        && s != "=>"
        && !s.chars().any(|c| {
            c.is_whitespace() || c.is_control() || matches!(c, '(' | ')' | '[' | ']' | ':' | '|' | '"' | ';' | '@')
        })
}

/// `名` and the decimal digits of `id` as `零一二三四五六七八九`.
pub fn placeholder(id: ConstId) -> String {
    const D: [char; 10] = ['零', '一', '二', '三', '四', '五', '六', '七', '八', '九'];
    let mut s = String::from("名");
    for c in id.to_string().chars() {
        s.push(D[c.to_digit(10).unwrap_or(0) as usize]);
    }
    s
}

impl<'a> Namer<'a> {
    fn name(&mut self, zh: Option<&str>, kernel: &str, id: ConstId) -> DualName {
        let en = format!("k{id}");
        let fits = |z: &str, taken: &BTreeSet<String>| is_atom(z) && !taken.contains(z) && z != en;
        let mut zh = match zh {
            Some(z) if fits(z, &self.taken) => {
                if let Some(c) = self.counts.as_deref_mut() {
                    c.offered += 1;
                    c.registered += 1;
                    if !sayable(z) {
                        c.unsayable += 1;
                    }
                }
                Some(String::from(z))
            }
            _ => {
                if let Some(c) = self.counts.as_deref_mut() {
                    c.offered += 1;
                    c.refused_by_table += 1;
                }
                None
            }
        };
        if self.naming == Naming::Placeholders && !zh.as_deref().map_or(false, sayable) {
            let p = placeholder(id);
            if fits(&p, &self.taken) {
                self.legend.push((p.clone(), String::from(kernel)));
                zh = Some(p);
            }
        }
        let zh = zh.unwrap_or_else(|| format!("z{id}"));
        self.taken.insert(zh.clone());
        self.taken.insert(en.clone());
        DualName::new(zh, en)
    }
}

/// Register one committed unit's names.
#[allow(clippy::too_many_arguments)]
fn register_unit<S: DeclSource + ?Sized>(
    table: &mut SkinSideTable,
    store: &Store<Xing, WenLiLaw>,
    unit: &UnitRecord,
    uid: &str,
    src: &S,
    zh: &dyn Fn(ConstId) -> Option<String>,
    naming: Naming,
    counts: Option<&mut NameCounts>,
    legend: &mut Vec<(String, String)>,
) -> Result<(), String> {
    let zi = store.get(unit.face).ok_or("unit not in store")?;
    let mut namer = Namer { taken: table.all_names().map(String::from).collect(), naming, counts, legend };
    let kname = |id: ConstId| src.decl(id).map_or_else(String::new, |d| d.name.clone());
    let mut items = Vec::new();
    for id in &unit.items {
        let d = src.decl(*id).ok_or("declaration missing")?;
        let name = namer.name(zh(*id).as_deref(), &kname(*id), *id);
        let (rec, ctors) = match &d.kind {
            DeclKindV2::Inductive(info) => {
                let ctors = info
                    .ctor_ids
                    .iter()
                    .map(|c| CtorNames { name: namer.name(zh(*c).as_deref(), &kname(*c), *c), fields: Vec::new() })
                    .collect();
                (Some(namer.name(zh(info.rec_id).as_deref(), &kname(info.rec_id), info.rec_id)), ctors)
            }
            _ => (None, Vec::new()),
        };
        items.push(ItemNames { name, rec, ctors, univs: Vec::new(), params: Vec::new() });
    }
    let stratum = if zi.stratum() == 0 { None } else { Some(zi.stratum()) };
    let names = UnitNames {
        id: String::from(uid),
        zh_label: String::from(uid),
        en_label: String::from(uid),
        stratum,
        face: unit.face,
        root: zi.root(),
        items,
    };
    table.register(names).map_err(|e| format!("{:?}", e))
}

/// Classical signatures of a registered unit, by primary constant.
fn classical_unit(
    table: &SkinSideTable,
    store: &Store<Xing, WenLiLaw>,
    unit: &UnitRecord,
) -> BTreeMap<ConstId, Result<String, String>> {
    let mut out = BTreeMap::new();
    match unit_signatures_to_classical(store.view(), table, unit.face) {
        Err(e) => {
            for id in &unit.items {
                out.insert(*id, Err(format!("{}: {}", e.code, e.msg)));
            }
        }
        Ok(v) => {
            for (id, r) in unit.items.iter().zip(v) {
                out.insert(*id, r.map(|s| s.text).map_err(|e| format!("{}: {}", e.code, e.msg)));
            }
        }
    }
    out
}

// ------------------------------------------------------------------------------- groups

/// The two side tables a group's units are named in.
#[derive(Clone, Debug, Default)]
pub struct Tables {
    pub elaborator: SkinSideTable,
    pub placeholders: SkinSideTable,
}

type Classical = BTreeMap<ConstId, Result<String, String>>;

fn decl_recs<S: DeclSource + ?Sized>(
    state: &PortState,
    src: &S,
    ids: &[ConstId],
    verdicts: &UnitVerdicts,
    classical: &Classical,
    classical_ph: &Classical,
) -> Vec<DeclRec> {
    ids.iter()
        .map(|id| {
            let d = src.decl(*id);
            let (refusal, wall) = match state.status.get(id) {
                Some(Status::Admitted(_)) => (None, d.map(crate::translate::wall_of)),
                Some(Status::Refused(r)) => (Some(r.clone()), None),
                None => (Some(Refusal::DependsOnUnoffered { dep: *id }), None),
            };
            let (referee, aspects) = match verdicts.get(id) {
                Some((r, a)) => (Some(r.clone()), a.clone()),
                None => (None, Vec::new()),
            };
            let faith = aspects.iter().map(|(_, f)| *f).max();
            DeclRec {
                id: *id,
                name: d.map_or_else(String::new, |d| d.name.clone()),
                kind: d.map_or("missing", kind_name),
                translated: state.translated.contains(id),
                refusal,
                wall,
                referee,
                faith,
                aspects,
                stratum_src: d.and_then(|d| d.stratum),
                precond: d.map_or(false, |d| d.precond != PrecondHeader::top()),
                refines: d.map_or(false, |d| d.precond.refines_decl.is_some()),
                classical: classical.get(id).cloned(),
                classical_ph: classical_ph.get(id).cloned(),
            }
        })
        .collect()
}

/// Everything a group run needs besides the declarations.
struct Ctx<'a> {
    store: &'a mut Store<Xing, WenLiLaw>,
    timings: &'a mut Timings,
    names: Option<&'a mut NameCounts>,
    legend: &'a mut Vec<(String, String)>,
}

/// Port, referee and name one group of declarations; returns the records.
fn run_group<S: DeclSource + ?Sized>(
    cx: &mut Ctx<'_>,
    state: &mut PortState,
    tables: &mut Tables,
    src: &S,
    label: &str,
    ids: &[ConstId],
    zh: &dyn Fn(ConstId) -> Option<String>,
) -> Vec<DeclRec> {
    let before = state.units.len();
    let (tt, ta) = (state.translate_time, state.admit_time);
    let curve_before = state.admit_curve.len();
    state.port_group(cx.store, src, label, ids);
    cx.timings.translate += state.translate_time - tt;
    cx.timings.admit += state.admit_time - ta;
    cx.timings.admit_curve.extend(state.admit_curve[curve_before..].iter().cloned());
    let units: Vec<UnitRecord> = state.units[before..].to_vec();
    let mut verdicts = BTreeMap::new();
    let mut classical = BTreeMap::new();
    let mut classical_ph = BTreeMap::new();
    for (k, u) in units.iter().enumerate() {
        if u.pure {
            verdicts.extend(referee_unit(cx.store, state, src, u, cx.timings));
        }
        let t0 = Instant::now();
        let uid = format!("{label}#{k}");
        for (naming, table, out) in [
            (Naming::Elaborator, &mut tables.elaborator, &mut classical),
            (Naming::Placeholders, &mut tables.placeholders, &mut classical_ph),
        ] {
            let counts = if naming == Naming::Elaborator { cx.names.as_deref_mut() } else { None };
            let mut legend = Vec::new();
            match register_unit(table, cx.store, u, &uid, src, zh, naming, counts, &mut legend) {
                Ok(()) => out.extend(classical_unit(table, cx.store, u)),
                Err(e) => {
                    for id in &u.items {
                        out.insert(*id, Err(format!("names not registered: {e}")));
                    }
                }
            }
            cx.legend.extend(legend);
        }
        cx.timings.classical += t0.elapsed();
    }
    decl_recs(state, src, ids, &verdicts, &classical, &classical_ph)
}

impl Measurement {
    /// Port the prelude, section by section.
    pub fn prelude() -> Self {
        let prelude = Prelude::install();
        let mut store = Store::new(WenLiLaw);
        let mut base = PortState::new();
        let mut tables = Tables::default();
        let mut timings = Timings::default();
        let mut names = NameCounts::default();
        let mut legend = Vec::new();
        let rev: BTreeMap<ConstId, String> = prelude.names.iter().map(|(k, v)| (*v, k.clone())).collect();
        let zh = |id: ConstId| -> Option<String> {
            rev.get(&id).cloned().or_else(|| prelude.env.get(id).map(|d| d.name.clone()))
        };
        let mut sections = Vec::new();
        {
            let mut cx = Ctx { store: &mut store, timings: &mut timings, names: Some(&mut names), legend: &mut legend };
            for s in prelude.sections() {
                let recs = run_group(&mut cx, &mut base, &mut tables, &prelude.env, s.label, &s.ids, &zh);
                sections.push((String::from(s.label), recs));
            }
        }
        let legend = legend.into_iter().map(|(p, k)| (String::from("prelude"), p, k)).collect();
        Self { store, prelude, base, tables, sections, files: Vec::new(), timings, names, legend }
    }

    /// Port one elaborated file as its own group on top of the prelude, twice: strictly, and
    /// with precondition headers set aside.
    pub fn add_report(&mut self, rel: &str, report: &ElabReport) {
        let ids: Vec<ConstId> = report.all_decls.iter().map(primary_id).filter(|i| !is_prelude(*i)).collect();
        let mut zh_map: BTreeMap<ConstId, String> =
            self.prelude.names.iter().map(|(k, v)| (*v, k.clone())).collect();
        for t in &report.theorems {
            zh_map.entry(t.root_id).or_insert_with(|| t.name.clone());
        }
        for (id, s) in report.hearsay_notices.iter().chain(&report.stance_decls) {
            zh_map.entry(*id).or_insert_with(|| s.clone());
        }
        let env = &report.env;
        let zh = |id: ConstId| -> Option<String> {
            zh_map.get(&id).cloned().or_else(|| env.get(id).map(|d| d.name.clone()))
        };
        let mut runs = Vec::new();
        for set_aside in [false, true] {
            let mut state = self.base.clone();
            state.units.clear();
            state.admit_curve.clear();
            state.set_aside_precond = set_aside;
            let mut tables = self.tables.clone();
            let mut legend = Vec::new();
            let mut cx = Ctx {
                store: &mut self.store,
                timings: &mut self.timings,
                names: if set_aside { None } else { Some(&mut self.names) },
                legend: &mut legend,
            };
            runs.push(run_group(&mut cx, &mut state, &mut tables, env, rel, &ids, &zh));
            if set_aside {
                self.legend.extend(legend.into_iter().map(|(p, k)| (String::from(rel), p, k)));
            }
        }
        let set_aside = runs.pop().unwrap_or_default();
        let strict = runs.pop().unwrap_or_default();
        let keys = theorem_keys(report);
        let find = |v: &[DeclRec], t: &daoli_wen4_elab::VerifiedTheoremArtifact| -> DeclRec {
            v.iter().find(|d| d.id == t.root_id).cloned().unwrap_or_else(|| DeclRec {
                id: t.root_id,
                name: t.name.clone(),
                kind: "missing",
                translated: false,
                refusal: Some(Refusal::DependsOnUnoffered { dep: t.root_id }),
                wall: None,
                referee: None,
                faith: None,
                aspects: Vec::new(),
                stratum_src: None,
                precond: t.precond != daoli_kernel_v2::PrecondHeader::top(),
                refines: t.precond.refines_decl.is_some(),
                classical: None,
                classical_ph: None,
            })
        };
        let theorems = report
            .theorems
            .iter()
            .zip(keys)
            .map(|(t, key)| ThmRec {
                key,
                root: t.root_id,
                class: t.route.class().as_str(),
                route: t.route.as_str(),
                precond_header: t.precond != daoli_kernel_v2::PrecondHeader::top(),
                strict: find(&strict, t),
                set_aside: find(&set_aside, t),
            })
            .collect();
        self.files.push(FileRec { rel: String::from(rel), body: Ok(FileBody { strict, set_aside, theorems }) });
    }

    /// Elaborate and port the ledger's files; `only` restricts to those paths.
    pub fn add_corpus(&mut self, corpus: &Corpus, only: Option<&[&str]>) {
        for rel in corpus.sources.keys() {
            if let Some(o) = only {
                if !o.contains(&rel.as_str()) {
                    continue;
                }
            }
            let t0 = Instant::now();
            let r = corpus.elaborate(rel);
            self.timings.elaborate += t0.elapsed();
            match r {
                None => {}
                Some(Err(code)) => self.files.push(FileRec { rel: rel.clone(), body: Err(code) }),
                Some(Ok(report)) => self.add_report(rel, &report),
            }
        }
    }

    /// Every prelude record, in installation order.
    pub fn prelude_recs(&self) -> impl Iterator<Item = &DeclRec> {
        self.sections.iter().flat_map(|(_, v)| v.iter())
    }
}
