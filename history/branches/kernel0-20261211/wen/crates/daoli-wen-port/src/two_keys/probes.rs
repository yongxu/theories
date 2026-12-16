//! Part 3: read-only probes (§12.3) over the whole migrated library, after part 2 committed it
//! in both keys, and admissions with symbolic levels.
//!
//! A probe record may not contain a level parameter (§12.3), so every reference is made with
//! concrete levels. An item with `n ≥ 1` universe parameters is probed at several assignments:
//! ascending `0, 1, …, n−1`; all zero (when `n ≥ 2`); and descending `n, n−1, …, 1` (positive,
//! permuted). A recursor with a motive universe gets `1`, `0` and `n + 1` for it in the same
//! three. The records are written with the first key's public encoder of canonical probe
//! records (`daoli_wen_kernel::probe::encode_record`); the terms are built here.
//!
//! Kinds (each with the answer it must have, checked when both keys agree): `infer-item`
//! (every admitted face: a type); `infer-ctor` and `infer-rec` (every constructor and the
//! recursor of a shown family: a type); `infer-hidden-ctor` and `infer-hidden-rec` (the same
//! selectors on a hidden family: refused.selector); `conv-self` (the item's reference with
//! itself: convertible); `conv-shown-body` (convertible) and `conv-hidden-body` (same type, not
//! convertible): a definition's reference with its body, levels instantiated alike;
//! `conv-iota` and `conv-iota-rule` (for every constructor of a shown family, the recursor
//! applied to its parameters, a motive, the minor premises, the constructor's result indices
//! and the constructor applied to its parameters and fields, against its one-step ι reduct,
//! both closed by the same λ telescope over parameters, motive, minors and fields, §12.3 "境里
//! 的项": convertible). The reduct of `conv-iota` is the first key's `Environment::iota_once`;
//! the reduct of `conv-iota-rule` is built here from the family's description by rule 3.9 (the
//! constructor's minor, its fields in order, then one hypothesis per recursive field, each
//! `λ b̄. rec ā M m̄ j̄′ (f b̄)` with the description's binders and indices read under the right
//! binders), so neither key's reducer supplies it. A probe that cannot be built is a
//! disagreement (`not built`), not a silent gap.
//!
//! `admit-symbolic`: for every library definition with level parameters and no posits, a new
//! shown definition with the same parameters whose signature is the definition's signature with
//! its parameters reversed and whose body is the definition at the reversed parameters; both
//! keys must commit it. `admit-symbolic-unreversed`: the same with the body at the parameters
//! unreversed (two or more parameters); compared, no answer required.
//!
//! Two more probes test the revision-4 queue's probe precedence: a face no store holds, named
//! with a zero budget, and named under an ill-typed application.

use super::keys::{probe_frame, Exchange, Keys};
use super::library::Library;
use super::reply::{outcome_word, Reply};
use super::request::Request;
use super::{judge, law_id, run_case, Bucket, Judged, Tally};
use crate::util::J;
use daoli_wen_kernel::{self as ka, Level, Node, Selector, TermId, Terms};
use std::collections::{BTreeMap, HashMap};

pub const PART: &str = "3_probes";

pub fn numeral(i: u32) -> Level {
    (0..i).fold(Level::Zero, |l, _| Level::succ(l))
}

/// The levels a reference to an item with `n` universe parameters is made at, first
/// assignment.
pub fn levels(n: u32) -> Vec<Level> {
    (0..n).map(numeral).collect()
}

/// The level assignments an item with `n` universe parameters is probed at, each with the
/// motive level a large recursor gets, and a short name.
pub fn assignments(n: u32) -> Vec<(String, Vec<Level>, Level)> {
    let mut out = vec![("asc".to_string(), levels(n), numeral(1))];
    if n >= 2 {
        out.push(("zero".into(), vec![Level::Zero; n as usize], Level::Zero));
    }
    if n >= 1 {
        out.push(("desc".into(), (0..n).map(|i| numeral(n - i)).collect(), numeral(n + 1)));
    }
    out
}

/// Rebuild `root` of `src` (at binder depth `cutoff`) into `dst`, children first, mapping the
/// leaves (`Sort`, `Var`, `Ref`) by `leaf(node, depth)`. Iterative: library terms can be deep.
fn rebuild(src: &Terms, root: TermId, cutoff: u32, dst: &mut Terms, leaf: &dyn Fn(&Node, u32) -> Node) -> TermId {
    let mut memo: HashMap<(u32, u32), TermId> = HashMap::new();
    let mut stack = vec![(root, cutoff, false)];
    while let Some((id, k, ready)) = stack.pop() {
        if memo.contains_key(&(id.0, k)) {
            continue;
        }
        let node = src.get(id);
        let kids: Vec<(TermId, u32)> = match node {
            Node::Pi(d, c) | Node::Lam(d, c) => vec![(*d, k), (*c, k + 1)],
            Node::App(f, a) => vec![(*f, k), (*a, k)],
            Node::Let(t, v, b) => vec![(*t, k), (*v, k), (*b, k + 1)],
            _ => vec![],
        };
        if !ready && !kids.is_empty() {
            stack.push((id, k, true));
            stack.extend(kids.into_iter().filter(|(c, j)| !memo.contains_key(&(c.0, *j))).map(|(c, j)| (c, j, false)));
            continue;
        }
        let m = |c: &TermId, j: u32| memo[&(c.0, j)];
        let new = match node {
            Node::Pi(d, c) => Node::Pi(m(d, k), m(c, k + 1)),
            Node::Lam(d, c) => Node::Lam(m(d, k), m(c, k + 1)),
            Node::App(f, a) => Node::App(m(f, k), m(a, k)),
            Node::Let(t, v, b) => Node::Let(m(t, k), m(v, k), m(b, k + 1)),
            other => leaf(other, k),
        };
        let id2 = dst.push(new);
        memo.insert((id.0, k), id2);
    }
    memo[&(root.0, cutoff)]
}

/// One level with its parameters replaced by `args`.
fn inst_level(l: &Level, args: &[Level]) -> Result<Level, String> {
    l.instantiate(args, &mut ka::Fuel::new(u64::MAX)).map_err(|r| format!("level instantiation: {}", r.code()))
}

/// `root` of `src` copied into `dst` with its level parameters replaced by `args` and each free
/// variable `Var x` (x counted past the term's own binders) replaced by `Var (var(x))`.
fn transport(src: &Terms, root: TermId, args: &[Level], var: &dyn Fn(u32) -> u32, dst: &mut Terms) -> Result<TermId, String> {
    let bad = std::cell::RefCell::new(None);
    let inst = |l: &Level| {
        inst_level(l, args).unwrap_or_else(|e| {
            *bad.borrow_mut() = Some(e);
            Level::Zero
        })
    };
    let id = rebuild(src, root, 0, dst, &|n, k| match n {
        Node::Sort(l) => Node::Sort(inst(l)),
        Node::Ref { face, selector, levels } => Node::Ref {
            face: *face,
            selector: *selector,
            levels: levels.iter().map(inst).collect(),
        },
        Node::Var(i) if *i >= k => Node::Var(var(i - k) + k),
        other => other.clone(),
    });
    match bad.into_inner() {
        Some(e) => Err(e),
        None => Ok(id),
    }
}

pub fn instantiate(src: &Terms, root: TermId, args: &[Level], dst: &mut Terms) -> Result<TermId, String> {
    transport(src, root, args, &|x| x, dst)
}

fn shift(t: &mut Terms, root: TermId, cutoff: u32, by: u32) -> TermId {
    let src = t.clone();
    rebuild(&src, root, cutoff, t, &|n, k| match n {
        Node::Var(i) if *i >= k => Node::Var(i + by),
        other => other.clone(),
    })
}

fn copy(src: &Terms, root: TermId, dst: &mut Terms) -> TermId {
    rebuild(src, root, 0, dst, &|n, _| n.clone())
}

fn peel(t: &Terms, mut id: TermId, n: usize) -> Result<(Vec<TermId>, TermId), String> {
    let mut doms = Vec::new();
    for _ in 0..n {
        match t.get(id) {
            Node::Pi(d, c) => {
                doms.push(*d);
                id = *c;
            }
            _ => return Err("fewer Π binders than expected".into()),
        }
    }
    Ok((doms, id))
}

fn spine(t: &Terms, mut id: TermId) -> (TermId, Vec<TermId>) {
    let mut args = Vec::new();
    while let Node::App(f, a) = t.get(id) {
        args.push(*a);
        id = *f;
    }
    args.reverse();
    (id, args)
}

/// The closed ι redex of constructor `k` of the shown family `face` at family levels `lv` (and
/// motive level `motive` for a large recursor), with two closed reducts in one arena: the first
/// key's `iota_once`, and the one rule 3.9 gives, built here from the description.
pub struct Iota {
    pub terms: Terms,
    pub redex: TermId,
    pub first_key: TermId,
    pub rule: TermId,
}

fn iota_pair(env: &ka::Environment, face: ka::Digest, item: &ka::Item, fam: &ka::Family, lv: &[Level], motive: &Level, k: usize) -> Result<Iota, String> {
    let derived = env.derived(&face).ok_or("no derived constants")?;
    let rec_type = derived.rec_type.ok_or("no recursor type")?;
    let universes = item.universes;
    let rec_levels: Vec<Level> = if derived.rec_universes == universes + 1 {
        std::iter::once(motive.clone()).chain(lv.iter().cloned()).collect()
    } else {
        lv.to_vec()
    };
    let (p, n) = (fam.params.len(), fam.constructors.len());
    let f = fam.constructors[k].fields.len();
    let mut t = Terms::new();
    let rec_ty = instantiate(&derived.terms, rec_type, &rec_levels, &mut t)?;
    let ctor_ty = instantiate(&derived.terms, derived.ctor_types[k], lv, &mut t)?;
    let (mut doms, _) = peel(&t, rec_ty, p + 1 + n)?;
    let (_, fields_ty) = peel(&t, ctor_ty, p)?;
    let (field_doms, result) = peel(&t, fields_ty, f)?;
    let (_, args) = spine(&t, result);
    let idx: Vec<TermId> = args.get(p..).ok_or("constructor result has fewer arguments than parameters")?.to_vec();
    let lift = (1 + n) as u32;
    for (j, e) in field_doms.into_iter().enumerate() {
        doms.push(shift(&mut t, e, j as u32, lift));
    }
    let idx: Vec<TermId> = idx.into_iter().map(|e| shift(&mut t, e, f as u32, lift)).collect();
    let d = (p + 1 + n + f) as u32;
    // Binder positions, outermost first: parameters 0..p, motive p, minors p+1..p+1+n, fields
    // p+1+n.. ; at depth `depth`, position `b` is `Var (depth − 1 − b)`.
    let var_at = |t: &mut Terms, depth: u32, b: usize| t.var(depth - 1 - b as u32);
    let rec_prefix = |t: &mut Terms, depth: u32| {
        let mut r = t.reference(face, Selector::Rec, rec_levels.clone());
        for b in 0..p + 1 + n {
            let v = var_at(t, depth, b);
            r = t.app(r, v);
        }
        r
    };
    let mut redex = rec_prefix(&mut t, d);
    for e in idx {
        redex = t.app(redex, e);
    }
    let mut major = t.reference(face, Selector::Ctor(k as u32), lv.to_vec());
    for b in (0..p).chain(p + 1 + n..p + 1 + n + f) {
        let v = var_at(&mut t, d, b);
        major = t.app(major, v);
    }
    let redex = t.app(redex, major);
    // Rule 3.9: m_k t₁ … t_f g₁ … g_s.
    let mut rule = var_at(&mut t, d, p + 1 + k);
    for s in 0..f {
        let v = var_at(&mut t, d, p + 1 + n + s);
        rule = t.app(rule, v);
    }
    for (r, field) in fam.constructors[k].fields.iter().enumerate() {
        let ka::Field::Recursive { binders, indices } = field else { continue };
        let kk = binders.len();
        // A description term in the scope a₁…a_p, f₁…f_r, b₁…b_l (rule 3.2), read here at
        // depth d + l: a_i at position i, f_s at p+1+n+s, b_q at d+q.
        let read = |t: &mut Terms, term: TermId, l: usize| {
            let scope = (p + r + l) as u32;
            let depth = d + l as u32;
            let map = move |x: u32| -> u32 {
                let pos = (scope - 1 - x) as usize;
                let ours = if pos < p {
                    pos
                } else if pos < p + r {
                    p + 1 + n + (pos - p)
                } else {
                    d as usize + (pos - p - r)
                };
                depth - 1 - ours as u32
            };
            transport(&item.terms, term, lv, &map, t)
        };
        let mut b_doms = Vec::new();
        for (l, bt) in binders.iter().enumerate() {
            b_doms.push(read(&mut t, *bt, l)?);
        }
        let depth = d + kk as u32;
        let mut ih = rec_prefix(&mut t, depth);
        for jt in indices {
            let j = read(&mut t, *jt, kk)?;
            ih = t.app(ih, j);
        }
        let mut arg = var_at(&mut t, depth, p + 1 + n + r);
        for q in 0..kk {
            let v = var_at(&mut t, depth, d as usize + q);
            arg = t.app(arg, v);
        }
        ih = t.app(ih, arg);
        for dom in b_doms.into_iter().rev() {
            ih = t.lam(dom, ih);
        }
        rule = t.app(rule, ih);
    }
    let (red_terms, red_id) = env
        .iota_once(&t, redex, d, &mut ka::Fuel::new(u64::MAX))
        .map_err(|r| format!("iota_once: {}", r.code()))?
        .ok_or("iota_once took no step")?;
    let mut out = Terms::new();
    let mut closed_redex = copy(&t, redex, &mut out);
    let mut closed_first = copy(&red_terms, red_id, &mut out);
    let mut closed_rule = copy(&t, rule, &mut out);
    let doms: Vec<TermId> = doms.iter().map(|x| copy(&t, *x, &mut out)).collect();
    for dom in doms.iter().rev() {
        closed_redex = out.lam(*dom, closed_redex);
        closed_first = out.lam(*dom, closed_first);
        closed_rule = out.lam(*dom, closed_rule);
    }
    Ok(Iota { terms: out, redex: closed_redex, first_key: closed_first, rule: closed_rule })
}

/// The answer a reply carries, as a word.
fn answer_word(op: u8, r: Option<&Reply>) -> String {
    let Some(r) = r else { return "unreadable".into() };
    let Some(p) = r.probe() else { return format!("status-{}", r.status) };
    if p.outcome != 0 {
        return format!("{}:{}", outcome_word(p.outcome), String::from_utf8_lossy(&p.reason));
    }
    match (op, p.payload.first()) {
        (1, Some(0)) => "type".into(),
        (1, Some(1)) => "unrepresentable".into(),
        (2, Some(0)) => "not-convertible".into(),
        (2, Some(1)) => "convertible".into(),
        (2, Some(2)) => "types-differ".into(),
        _ => "invalid".into(),
    }
}

/// The answer a probe kind must have, as [`answer_word`] writes it.
fn expected(kind: &str) -> Option<&'static str> {
    Some(match kind {
        "infer-item" | "infer-ctor" | "infer-rec" => "type",
        "infer-hidden-ctor" | "infer-hidden-rec" => "rejected:refused.selector",
        "conv-self" | "conv-shown-body" | "conv-iota" | "conv-iota-rule" => "convertible",
        "conv-hidden-body" => "not-convertible",
        _ => return None,
    })
}

const SETUP: &str = "the whole migrated library committed in both keys as in part 2";

pub fn run(tally: &mut Tally, lib: &Library) -> Result<(), String> {
    let law = law_id();
    let mut keys = lib.keys.clone();
    let env = lib.keys.a.environment().clone();
    let mut answers: BTreeMap<String, BTreeMap<String, u64>> = BTreeMap::new();
    let mut probes = 0u64;
    let mut same_reduct = [0u64; 2];
    let mut submit = |tally: &mut Tally, kind: &str, case: &str, op: u8, record: &[u8], budget: u64, keys: &mut Keys, answers: &mut BTreeMap<String, BTreeMap<String, u64>>| {
        let frame = probe_frame(op, &law, budget, record);
        let declared = frame.len() as u32;
        let req = Request::new(keys, declared, &frame);
        let ex: Exchange = keys.submit(declared, &frame);
        probes += 1;
        let replies = super::read_both(&ex).ok();
        let word = answer_word(op, replies.as_ref().map(|x| &x.0));
        *answers.entry(kind.to_string()).or_default().entry(word.clone()).or_default() += 1;
        let (ha, hb) = keys.heads();
        let mut extra = Vec::new();
        if ha != hb || ha != req.head {
            extra.push("store: a head moved on a probe".to_string());
        }
        let mut judged: Judged = judge(&req, keys, &ex, extra);
        if judged.bucket == Bucket::Agree {
            if let Some(want) = expected(kind) {
                if word != want {
                    judged = Judged::new(Bucket::Disagree, vec![format!("both keys answer {word}; this probe's answer is {want}")]);
                }
            }
        }
        tally.record(PART, kind, case, judged, ex, || SETUP.to_string(), declared, &frame);
    };
    for e in &lib.entries {
        let face = ka::law::face(&ka::Digest(law), &e.public);
        let item = ka::decode(&e.public, &e.hidden, &ka::Limits::NONE).map_err(|r| r.code().to_string())?;
        let at = format!("{}[{}]", e.unit, e.index);
        let enc = |t: &Terms, roots: &[TermId]| ka::probe::encode_record(t, roots).map_err(|r| format!("encode: {}", r.code()));
        for (name, lv, motive) in assignments(item.universes) {
            let mut todo: Vec<(String, u8, Result<Vec<u8>, String>)> = Vec::new();
            let single = |sel: Selector, lv: Vec<Level>| {
                let mut t = Terms::new();
                let r = t.reference(face, sel, lv);
                (t, r)
            };
            let (t, r) = single(Selector::Item, lv.clone());
            todo.push(("infer-item".into(), 1, enc(&t, &[r])));
            todo.push(("conv-self".into(), 2, enc(&t, &[r, r])));
            match &item.kind {
                ka::ItemKind::Definition { visibility, body, .. } => {
                    let mut t2 = t.clone();
                    let built = instantiate(&item.terms, *body, &lv, &mut t2).and_then(|b| enc(&t2, &[r, b]));
                    let kind = if *visibility == ka::Visibility::Shown { "conv-shown-body" } else { "conv-hidden-body" };
                    todo.push((kind.into(), 2, built));
                }
                ka::ItemKind::Family(fam) => {
                    let shown = fam.visibility == ka::Visibility::Shown;
                    let large = env.derived(&face).is_some_and(|d| d.rec_universes == item.universes + 1);
                    for k in 0..fam.constructors.len() {
                        let (t, r) = single(Selector::Ctor(k as u32), lv.clone());
                        let kind = if shown { "infer-ctor" } else { "infer-hidden-ctor" };
                        todo.push((format!("{kind}#{k}"), 1, enc(&t, &[r])));
                    }
                    let rl: Vec<Level> = if shown && large { std::iter::once(motive.clone()).chain(lv.iter().cloned()).collect() } else { lv.clone() };
                    let (t, r) = single(Selector::Rec, rl);
                    todo.push((if shown { "infer-rec" } else { "infer-hidden-rec" }.into(), 1, enc(&t, &[r])));
                    if shown {
                        for k in 0..fam.constructors.len() {
                            match iota_pair(&env, face, &item, fam, &lv, &motive, k) {
                                Ok(io) => {
                                    let same = enc(&io.terms, &[io.first_key]).ok() == enc(&io.terms, &[io.rule]).ok();
                                    same_reduct[same as usize] += 1;
                                    todo.push((format!("conv-iota#{k}"), 2, enc(&io.terms, &[io.redex, io.first_key])));
                                    todo.push((format!("conv-iota-rule#{k}"), 2, enc(&io.terms, &[io.redex, io.rule])));
                                }
                                Err(why) => {
                                    todo.push((format!("conv-iota#{k}"), 2, Err(why.clone())));
                                    todo.push((format!("conv-iota-rule#{k}"), 2, Err(why)));
                                }
                            }
                        }
                    }
                }
                ka::ItemKind::Posit { .. } => {}
            }
            for (label, op, record) in todo {
                let kind = label.split('#').next().unwrap().to_string();
                let case = if name == "asc" { format!("{at}:{label}") } else { format!("{at}:{label}@{name}") };
                match record {
                    Ok(r) => submit(tally, &kind, &case, op, &r, u64::MAX, &mut keys, &mut answers),
                    Err(why) => tally.unbuilt(PART, &kind, &case, &why),
                }
            }
        }
    }
    // Probe precedence (the revision-4 queue): a face no store holds, named by a probe with a
    // zero budget, and by an ill-typed probe (a sort applied to it) with a full budget.
    let absent = ka::Digest::of(b"two keys: a face no store holds");
    let mut t = Terms::new();
    let r = t.reference(absent, Selector::Item, Vec::new());
    let s = t.sort(Level::Zero);
    let app = t.app(s, r);
    for (kind, root, budget) in [("precedence-absent-zero-budget", r, 0), ("precedence-absent-ill-typed", app, u64::MAX)] {
        let record = ka::probe::encode_record(&t, &[root]).map_err(|r| r.code().to_string())?;
        submit(tally, kind, kind, 1, &record, budget, &mut keys, &mut answers);
    }
    assert!(keys.heads() == lib.keys.heads(), "probes change no store");
    // Admissions with symbolic levels.
    let mut symbolic = 0u64;
    for e in &lib.entries {
        let item = ka::decode(&e.public, &e.hidden, &ka::Limits::NONE).map_err(|r| r.code().to_string())?;
        let ka::ItemKind::Definition { signature, .. } = &item.kind else { continue };
        let n = item.universes;
        if n == 0 || !item.posits.is_empty() {
            continue;
        }
        let face = ka::law::face(&ka::Digest(law), &e.public);
        let reversed: Vec<Level> = (0..n).map(|i| Level::Param(n - 1 - i)).collect();
        let straight: Vec<Level> = (0..n).map(Level::Param).collect();
        let mut variants = vec![("admit-symbolic", reversed.clone())];
        if n >= 2 {
            variants.push(("admit-symbolic-unreversed", straight));
        }
        for (kind, body_levels) in variants {
            let case = format!("{}[{}]", e.unit, e.index);
            let built = (|| -> Result<(Vec<u8>, Vec<u8>), String> {
                let mut t = Terms::new();
                let sig = instantiate(&item.terms, *signature, &reversed, &mut t)?;
                let body = t.reference(face, Selector::Item, body_levels.clone());
                let y = ka::Item {
                    universes: n,
                    posits: Vec::new(),
                    terms: t,
                    kind: ka::ItemKind::Definition {
                        visibility: ka::Visibility::Shown,
                        discriminator: None,
                        signature: sig,
                        body,
                    },
                };
                y.encode().map_err(|r| format!("encode: {}", r.code()))
            })();
            let parts = match built {
                Ok(p) => p,
                Err(why) => {
                    tally.unbuilt(PART, kind, &case, &why);
                    continue;
                }
            };
            let frame = super::keys::admit_frame(&law, u64::MAX, &[parts], &[]);
            let setup = || format!("{SETUP}; then an admission of one shown definition over the definition {case} at symbolic levels ({kind})");
            symbolic += 1;
            run_case(tally, PART, kind, &case, &lib.keys, frame.len() as u32, &frame, &setup, kind == "admit-symbolic");
        }
    }
    let p = tally.part(PART);
    p.notes.insert("probes".into(), J::N(probes));
    p.notes.insert("symbolic_admissions".into(), J::N(symbolic));
    p.notes.insert(
        "iota_reducts_identical".into(),
        J::S(format!(
            "{} of {} first-key ι reducts are the rule-3.9 reduct written here, node for node",
            same_reduct[1],
            same_reduct[0] + same_reduct[1]
        )),
    );
    p.notes.insert(
        "first_key_answers".into(),
        J::Obj(
            answers
                .into_iter()
                .map(|(k, m)| (k, J::Obj(m.into_iter().map(|(w, n)| (w, J::N(n))).collect())))
                .collect(),
        ),
    );
    Ok(())
}
