//! 移境 on the real corpus and on a fixture: deleting an idle premise is 定;
//! deleting a cited one leaves typed holes and a residual law the law checks;
//! a corrupted witness is refused.
//!
//! Run with `-- --nocapture` to see the holes.

mod common;

use common::*;
use daoli_wen_dong::shift::{drop_entry, dropped_claim, DropClass};
use daoli_wen_dong::usage::usage;
use daoli_wen_dong::{
    Draft, DraftBody, ItemAt, Pool, Refusal, Shape, Source, Split, Tm, Verdict, WenStore, Witness,
};
use daoli_wen_skin::{Skin, SkinSideTable};
use daoli_wen_ti::{Body, Delta, ItemIdx, Wall};

/// A law with a deliberately redundant premise: `hq : Q` is cited nowhere.
const REDUNDANT: &str = r#"
(子 DONG-S1|"懂移一"|"DONG-S1"
(出 律 藏 冗设|redundant_premise (理)
  ([P : 理境] [Q : 理境] [hp : P] [hq : Q]) : P := hp)
) ; end 子 DONG-S1
"#;

/// Commit a checked witness into the test's own store, to analyse it in turn.
fn keep(store: &mut WenStore, w: &Witness) -> ItemAt {
    let face = store.commit(Delta::Ning(w.unit.clone()), &mut fuel()).expect("commit").face;
    ItemAt { face, item: w.item }
}

/// A plain printer for desk terms: `#i` for de Bruijn indices, globals by name.
fn show(pool: &Pool, table: &SkinSideTable, t: Tm) -> String {
    let name = |at: ItemAt| table.name_of(at.face, at.item, Skin::Zh).unwrap_or("?").to_string();
    match pool.shape(t) {
        Shape::Sort(l) => format!("Sort({l:?})"),
        Shape::Var(i) => format!("#{i}"),
        Shape::Const { at, .. } => name(at),
        Shape::Ctor { at, ctor, .. } => format!("{}.{ctor}", name(at)),
        Shape::Rec { at, .. } => format!("{}.rec", name(at)),
        Shape::Pi { dom, cod } => format!("(Π {} . {})", show(pool, table, dom), show(pool, table, cod)),
        Shape::Lam { dom, body } => format!("(λ {} . {})", show(pool, table, dom), show(pool, table, body)),
        Shape::App { .. } => {
            let (h, args) = pool.spine(t);
            let mut s = format!("({}", show(pool, table, h));
            for a in args {
                s.push(' ');
                s.push_str(&show(pool, table, a));
            }
            s.push(')');
            s
        }
        Shape::Let { ty, val, body } => {
            format!("(let {} := {} in {})", show(pool, table, ty), show(pool, table, val), show(pool, table, body))
        }
        Shape::Fix { ty, body } => format!("(fix {} . {})", show(pool, table, ty), show(pool, table, body)),
    }
}

/// The witness's statement and proof on the desk, and its standing.
fn open(pool: &mut Pool, w: &Witness) -> (Tm, Tm, daoli_wen_ti::ItemMeta) {
    let meta = w.unit.items()[w.item.0 as usize];
    let sig = pool.graft_candidate(&w.unit, meta.sig).unwrap();
    let (Body::Hidden(b) | Body::Shown(b)) = meta.body else { panic!("posited witness") };
    let body = pool.graft_candidate(&w.unit, b).unwrap();
    (sig, body, meta)
}

/// Re-seal a witness with another statement (and the same proof and standing).
fn reseal(pool: &mut Pool, meta: daoli_wen_ti::ItemMeta, sig: Tm, body: Tm) -> Witness {
    let body = match meta.body {
        Body::Shown(_) => DraftBody::Shown(body),
        _ => DraftBody::Hidden(body),
    };
    let unit = pool
        .seal(&[Draft {
            sig,
            body,
            role: meta.role,
            reach: meta.reach,
            wall: meta.wall,
            stratum: meta.stratum,
            univ_params: meta.univ_params,
        }])
        .unwrap();
    Witness { unit, item: ItemIdx(0) }
}

/// (iii a) An idle premise is deleted outright: 定, and the law re-checks the
/// weakened item. Then the datum it alone used goes idle and is deleted too.
#[test]
fn an_idle_premise_is_deleted_and_the_law_rechecks() {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, REDUNDANT);
    let mut pool = Pool::new();
    let at = item(&table, "冗设");
    let u = usage(store.view(), &mut pool, at, Split::At(4), &mut fuel()).unwrap();
    assert_eq!(u.unused(), [3], "hq is idle");
    let sites: Vec<usize> = u.uses.iter().map(|x| x.sites.len()).collect();
    assert_eq!(sites, [0, 0, 1, 0]);

    let before = (store.chain(), store.len());
    let tel = daoli_wen_dong::telescope(store.view(), &mut pool, at, Split::At(4), &mut fuel()).unwrap();
    let claim = dropped_claim(&mut pool, &tel, 3, &mut fuel()).unwrap();
    let s = drop_entry(&mut store, &mut pool, at, Split::At(4), 3, &mut fuel()).unwrap();
    assert_eq!((s.class, s.holes.len()), (DropClass::Unused, 0));
    assert_eq!((store.chain(), store.len()), before, "the store is unchanged");
    let Verdict::Ding(w) = &s.verdict else { panic!("not 定: {:?}", s.verdict) };
    assert!(w.states(&mut pool, claim.statement).unwrap());
    // Against the independent re-indexing too (`[P Q hp] ⊢ P`), not only `dropped_claim`.
    let (doms, concl) = statement_without(&mut pool, &tel, 3);
    assert_eq!(doms.len(), 3);
    let independent = pool.pis(&doms, concl);
    assert_eq!(claim.statement, independent);
    assert!(w.states(&mut pool, independent).unwrap());
    let checked = s.verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((checked.len(), checked[0].wall, checked[0].held), (1, Wall::LI, false));
    println!("冗设 without hq: {}", show(&pool, &table, claim.statement));

    // [P Q hp] ⊢ P: Q is now idle as well.
    let weaker = keep(&mut store, w);
    let u = usage(store.view(), &mut pool, weaker, Split::Maximal, &mut fuel()).unwrap();
    assert_eq!(u.unused(), [1]);
    let s = drop_entry(&mut store, &mut pool, weaker, Split::Maximal, 1, &mut fuel()).unwrap();
    assert_eq!(s.class, DropClass::Unused);
    assert!(s.verdict.is_ding());
    assert_eq!(s.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    // P is in the statement: not droppable.
    let s = drop_entry(&mut store, &mut pool, weaker, Split::Maximal, 0, &mut fuel()).unwrap();
    assert_eq!(s.class, DropClass::InStatement);
}

/// (iii b) Drop hClosed from 闭蕴破证: its sites, the typed holes, and the
/// residual law "if those steps are given, the conclusion holds", checked.
#[test]
fn dropping_hclosed_leaves_typed_holes_and_a_checked_residual_law() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let at = item(&table, "闭蕴破证");
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let k = tel.position("hClosed").unwrap();
    assert_eq!(k, 9);
    let u = usage(store.view(), &mut pool, at, Split::At(10), &mut fuel()).unwrap();
    println!("hClosed sites (below the λ-prefix, depth):");
    for s in &u.uses[k].sites {
        println!("  {:?} @{}", &s.path[10..], s.depth);
    }
    assert_eq!(u.uses[k].sites.len(), 3);

    let before = (store.chain(), store.len());
    let s = drop_entry(&mut store, &mut pool, at, Split::At(10), k, &mut fuel()).unwrap();
    assert_eq!((store.chain(), store.len()), before);
    assert_eq!(s.class, DropClass::ProofOnly);
    // One step cites both hClosed and hAgree: the holes are the three steps `hClosed u1 _ u2 hAgree`.
    let tops: Vec<Vec<u8>> = s.holes.iter().map(|h| h.site.path[10..].to_vec()).collect();
    assert_eq!(tops, [vec![0, 1, 1, 1, 1, 1], vec![1, 0, 1, 1], vec![1, 1, 1, 1, 1]]);
    println!("holes:");
    for (i, h) in s.holes.iter().enumerate() {
        let used: Vec<bool> = h.locals.iter().map(|b| b.used).collect();
        println!("  [{i}] at {:?}, {} locals (used {:?}), slot {:?}", &h.site.path[10..], h.locals.len(), used, h.obligation);
        println!("      step : {}", show(&pool, &table, h.term));
        println!("      type : {}", show(&pool, &table, h.ty.unwrap()));
        println!("      hyp  : {}", show(&pool, &table, h.hypothesis.unwrap()));
    }
    // Every hole is statable without hClosed and becomes its own obligation.
    assert!(s.holes.iter().all(|h| h.hypothesis.is_some()));
    let slots: Vec<Option<usize>> = s.holes.iter().map(|h| h.obligation).collect();
    assert_eq!(slots, [Some(0), Some(1), Some(2)]);

    let Verdict::Wei(residue) = &s.verdict else { panic!("not 未: {:?}", s.verdict) };
    assert_eq!(residue.obligations.len(), 3);
    for (i, ob) in residue.obligations.iter().enumerate() {
        assert_eq!(ob.source, Source::Hole { path: s.holes[i].site.path.clone() });
        assert_eq!(ob.kind, daoli_wen_dong::EntryKind::Hypothesis);
    }
    let law = residue.law.as_ref().expect("the residual law is reached");
    let checked = s.verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((checked.len(), checked[0].wall, checked[0].held), (1, Wall::LI, false));
    // Its statement: the telescope without hClosed, the three holes, the same conclusion.
    let (mut doms, concl) = statement_without(&mut pool, &tel, k);
    doms.extend(residue.obligations.iter().map(|o| o.ty));
    let concl = pool.lift(concl, 3, &mut fuel()).unwrap();
    let statement = pool.pis(&doms, concl);
    assert!(law.states(&mut pool, statement).unwrap());
    println!("residual law checked: wall {:?}, {} entries", checked[0].wall, doms.len());
}

/// (iv) Corrupted witnesses are refused by the law: a 定 witness whose
/// statement overclaims, and a residual law whose two hole hypotheses are
/// swapped. Re-sealing either one unchanged still passes, so it is the
/// corruption that is refused.
#[test]
fn corrupted_witnesses_are_refused() {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, REDUNDANT);
    let mut pool = Pool::new();
    let before = (store.chain(), store.len());

    // 定 of 冗设 without hq: [P Q hp] ⊢ P. Overclaim: [P Q hp] ⊢ Q.
    let s = drop_entry(&mut store, &mut pool, item(&table, "冗设"), Split::At(4), 3, &mut fuel()).unwrap();
    let Verdict::Ding(w) = &s.verdict else { panic!("not 定") };
    let (sig, body, meta) = open(&mut pool, w);
    let same = reseal(&mut pool, meta, sig, body);
    assert!(same.recheck(&mut store, &mut fuel()).is_ok());
    let (doms, _) = pool.strip_pis(sig, 3).unwrap();
    let q = pool.var(1); // under P Q hp: Q = #1
    let over = pool.pis(&doms, q);
    let bad = reseal(&mut pool, meta, over, body);
    match Verdict::Ding(bad).recheck(&mut store, &mut fuel()) {
        Err(Refusal::Commit(_)) => {}
        other => panic!("an overclaimed 定 was not refused: {other:?}"),
    }

    // 未 of 闭蕴破证 without hClosed: swap hypotheses H0 and H1 in the residual statement.
    let s = drop_entry(&mut store, &mut pool, item(&table, "闭蕴破证"), Split::At(10), 9, &mut fuel()).unwrap();
    let Verdict::Wei(residue) = &s.verdict else { panic!("not 未") };
    let w = residue.law.as_ref().unwrap();
    let (sig, body, meta) = open(&mut pool, w);
    let same = reseal(&mut pool, meta, sig, body);
    assert!(same.recheck(&mut store, &mut fuel()).is_ok());
    let (mut doms, concl) = pool.strip_pis(sig, 12).unwrap();
    let (h0, h1) = (s.holes[0].hypothesis.unwrap(), s.holes[1].hypothesis.unwrap());
    assert_ne!(h0, h1);
    doms[9] = h1;
    doms[10] = pool.lift(h0, 1, &mut fuel()).unwrap();
    let swapped = pool.pis(&doms, concl);
    let bad = reseal(&mut pool, meta, swapped, body);
    let mut forged = residue.clone();
    forged.law = Some(bad);
    match Verdict::Wei(forged).recheck(&mut store, &mut fuel()) {
        Err(Refusal::Commit(_)) => {}
        other => panic!("a residual law with swapped holes was not refused: {other:?}"),
    }
    assert_eq!((store.chain(), store.len()), before, "rechecking commits nothing");
}
