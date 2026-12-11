//! 辨认 on the real corpus: 闭蕴破证 recognised in the situation its citing
//! law builds, in whole (定) and in part (未 with exactly the missing entry);
//! a context that matches nothing (未 by silence, never a negative); and
//! corrupted witnesses refused by the law.
//!
//! The context of (i) is the telescope of 验不推常 (C1-FIREWALL-S2), whose
//! proof cites 闭蕴破证, extended with the two things that proof constructs
//! for itself: a certificate predicate `cert : Tr → Prop` and its closure
//! under prefix agreement `hClosed : 闭 Tr agree cert`. It then holds an
//! agreement relation (`agree`, read off `hAgree`'s type), a property
//! (`TailProp`), two points (`tGood`, `tBad`) and the three facts (`hAgree`,
//! `hYes`, `hNo`).

mod common;

use common::*;
use daoli_wen_dong::recognize::{apply, recognize, recognize_report, Context, Limits, MatchRule, Recognition};
use daoli_wen_dong::{
    Draft, DraftBody, EntryKind, Pool, Refusal, Source, Telescope, Tm, Verdict, WenStore, Witness,
};
use daoli_wen_li::Level;
use daoli_wen_skin::SkinSideTable;
use daoli_wen_ti::{Body, ItemIdx, Wall};

/// `验不推常`'s 境 ⧺ [cert : Tr → Prop, hClosed : 闭 Tr agree cert] (13 entries).
pub fn situation(store: &WenStore, table: &SkinSideTable, pool: &mut Pool) -> Context {
    let tel = named_telescope(store, table, pool, "验不推常");
    let mut ctx = Context::of_telescope(&tel);
    assert_eq!(ctx.len(), 11);
    let (tr, prop) = (pool.var(10), pool.prop());
    let cert = pool.pi(tr, prop);
    ctx.push(store.view(), pool, cert, Some("cert".into()), &mut fuel()).unwrap();
    // In 12 entries: Tr = #11, cert = #0; `agree` is written in 11 entries.
    let closed = global(pool, table, "闭", &[Level::Param(0)]);
    let agree = prefix_agreement(pool, table);
    let agree = pool.lift(agree, 1, &mut fuel()).unwrap();
    let (tr, cert) = (pool.var(11), pool.var(0));
    let h_closed = pool.apps(closed, &[tr, agree, cert]);
    ctx.push(store.view(), pool, h_closed, Some("hClosed".into()), &mut fuel()).unwrap();
    ctx
}

fn law(store: &WenStore, table: &SkinSideTable, pool: &mut Pool) -> Telescope {
    named_telescope(store, table, pool, "闭蕴破证")
}

fn show(pool: &Pool, tel: &Telescope, r: &Recognition) -> String {
    let names = names_of(tel);
    let missing: Vec<&str> = r.missing.iter().map(|e| names[*e].as_str()).collect();
    let sigma: Vec<String> = r
        .sigma
        .terms
        .iter()
        .enumerate()
        .map(|(e, t)| match t {
            Some(t) => format!("{}:=#{}", names[e], t.index()),
            None => format!("{}:=?", names[e]),
        })
        .collect();
    let _ = pool;
    format!("{} matched {:?} missing {:?} σ [{}]", r.verdict.name(), r.matched, missing, sigma.join(" "))
}

/// (i) σ is total: the instance of 闭蕴破证 in the situation is checked by the law.
#[test]
fn i_total_recognition_is_a_checked_instance() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = law(&store, &table, &mut pool);
    let ctx = situation(&store, &table, &mut pool);
    let before = (store.chain(), store.len());
    let found = recognize(&mut store, &mut pool, &tel, &ctx, &Limits::default(), &mut fuel()).unwrap();
    for r in &found {
        println!("(i) {}", show(&pool, &tel, r));
    }
    assert_eq!(found.len(), 1);
    let r = &found[0];
    assert!(r.missing.is_empty());
    // hNo fixes PropU, u2 and U; hYes fixes u1; hClosed fixes Agree and cert;
    // hAgree is then rigid and meets the context's own hAgree.
    assert_eq!(r.matched, [(7, 9), (6, 8), (9, 12), (5, 7)]);
    assert_eq!(r.sigma.levels, [Some(Level::Param(0))]);
    let agree = prefix_agreement(&mut pool, &table);
    let agree = pool.lift(agree, 2, &mut fuel()).unwrap();
    let v = |pool: &mut Pool, i: u16| Some(pool.var(i));
    let expected = [
        v(&mut pool, 12),
        Some(agree),
        v(&mut pool, 8),
        v(&mut pool, 7),
        v(&mut pool, 6),
        v(&mut pool, 5),
        v(&mut pool, 4),
        v(&mut pool, 3),
        v(&mut pool, 1),
        v(&mut pool, 0),
    ];
    assert_eq!(r.sigma.terms, expected);

    let Verdict::Ding(w) = &r.verdict else { panic!("not 定: {:?}", r.verdict.name()) };
    let checked = r.verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!(checked.len(), 1);
    assert_eq!(checked[0].wall, Wall::LI, "the context is a 境, not 验不推常 itself: its 验 wall is not inherited");
    // The instance states: the situation ⊢ the conclusion of 闭蕴破证 under σ.
    let statement = w.statement(&mut pool).unwrap();
    let (doms, _) = pool.strip_pis(statement, ctx.len()).unwrap();
    assert_eq!(doms, ctx.types());
    // And `apply` with that σ gives the very same verdict, without search.
    let again = apply(&mut store, &mut pool, &tel, &ctx, &r.sigma, &mut fuel()).unwrap();
    assert_eq!(again, r.verdict);
    assert_eq!((store.chain(), store.len()), before, "nothing was committed");
}

/// (ii) Without `hYes` the recognition is partial: the residual law is checked
/// by the law, and its obligations are exactly that one entry.
#[test]
fn ii_one_fact_removed_leaves_exactly_that_obligation() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = law(&store, &table, &mut pool);
    let mut ctx = situation(&store, &table, &mut pool);
    assert_eq!(ctx.entries[8].name.as_deref(), Some("hYes"));
    ctx.remove(&mut pool, 8, &mut fuel()).unwrap();
    assert_eq!(ctx.len(), 12);
    let found = recognize(&mut store, &mut pool, &tel, &ctx, &Limits::default(), &mut fuel()).unwrap();
    for r in &found {
        println!("(ii) {}", show(&pool, &tel, r));
    }
    assert_eq!(found.len(), 1);
    let r = &found[0];
    assert_eq!(r.missing, [6]);
    let Verdict::Wei(residue) = &r.verdict else { panic!("not 未: {}", r.verdict.name()) };
    assert_eq!(residue.obligations.len(), 1);
    let ob = &residue.obligations[0];
    assert_eq!(ob.kind, EntryKind::Hypothesis);
    assert_eq!(ob.source, Source::MissingEntry { law: tel.at, entry: 6 });
    assert_eq!(ob.name.as_deref(), Some("hYes"));
    // hYes : TailProp tGood, in the 12 entries left (TailProp = #7, tGood = #6).
    let (tail_prop, t_good) = (pool.var(7), pool.var(6));
    assert_eq!(ob.ty, pool.app(tail_prop, t_good));
    // The residual law: the context ⧺ [hYes] ⊢ the conclusion, checked.
    let w = residue.law.as_ref().expect("the residual law is built");
    let checked = r.verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((checked.len(), checked[0].held), (1, false));
    let statement = w.statement(&mut pool).unwrap();
    let (doms, _) = pool.strip_pis(statement, 13).unwrap();
    assert_eq!(doms[..12], ctx.types()[..]);
    assert_eq!(doms[12], ob.ty);
}

/// (ii, other side) Without `hNo` the search finds the property by
/// abstraction. Every recognition it returns misses exactly `hNo`; how many
/// there are shows how much the abstraction rule admits.
#[test]
fn ii_b_without_the_negative_fact() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = law(&store, &table, &mut pool);
    let mut ctx = situation(&store, &table, &mut pool);
    assert_eq!(ctx.entries[9].name.as_deref(), Some("hNo"));
    ctx.remove(&mut pool, 9, &mut fuel()).unwrap();
    let report = recognize_report(&mut store, &mut pool, &tel, &ctx, &Limits::default(), &mut fuel()).unwrap();
    for r in &report.recognitions {
        println!("(ii-b) {}", show(&pool, &tel, r));
    }
    println!("(ii-b) refused by the law: {}", report.refused);
    // Three. hYes is met, by abstraction over u1 = tGood, by hAgree itself
    // (PropU := λ y. 同 Q (prefixOf T y) (prefixOf T tBad)) and by the
    // context's hYes (PropU := TailProp after η). Because those matches were
    // met by abstraction, the reading where hYes is still owed is listed too
    // (then PropU, which only hYes constrains, is owed with it).
    let matched: Vec<Vec<(usize, usize)>> = report.recognitions.iter().map(|r| r.matched.clone()).collect();
    assert_eq!(matched, [vec![(9, 11), (5, 7), (6, 7)], vec![(9, 11), (5, 7), (6, 8)], vec![(9, 11), (5, 7)]]);
    let rules: Vec<Vec<MatchRule>> = report.recognitions.iter().map(|r| r.rules.clone()).collect();
    let (fo, ab) = (MatchRule::FirstOrder, MatchRule::Abstraction);
    assert_eq!(rules, [vec![fo, fo, ab], vec![fo, fo, ab], vec![fo, fo]]);
    let missing: Vec<Vec<usize>> = report.recognitions.iter().map(|r| r.missing.clone()).collect();
    assert_eq!(missing, [vec![7], vec![7], vec![2, 6, 7]]);
    for r in &report.recognitions {
        assert_eq!(r.verdict.obligations().len(), r.missing.len());
        assert_eq!(r.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    }
    assert!(!report.truncated);
    // The intended reading is among them: PropU := TailProp (entry 4 of the 12 left, #7).
    let tail_prop = pool.var(7);
    assert!(report.recognitions.iter().any(|r| r.sigma.terms[2] == Some(tail_prop)));
}

/// (iii) A context that matches nothing gives no recognition. That outcome is
/// 未 (nothing was found by this search), not a negative: no verdict says the
/// law fails here, and none could be produced from an empty search.
#[test]
fn iii_nothing_matched_is_silence() {
    let (mut store, mut table) = load_corpus();
    // One opaque proposition no law mentions (its body is hidden: neither the
    // search nor the law can unfold it).
    admit(&mut store, &mut table, MUTE_UNIT);
    let mut pool = Pool::new();
    let tel = law(&store, &table, &mut pool);
    let mute = global(&mut pool, &table, "默", &[]);
    let mut ctx = Context::new(0);
    ctx.push(store.view(), &mut pool, mute, Some("h".into()), &mut fuel()).unwrap();
    assert_eq!(ctx.entries[0].kind, EntryKind::Hypothesis);
    let report = recognize_report(&mut store, &mut pool, &tel, &ctx, &Limits::default(), &mut fuel()).unwrap();
    assert!(report.recognitions.is_empty());
    assert_eq!(report.refused, 0);
    // The empty context: nothing to match either.
    let empty = Context::new(0);
    let found = recognize(&mut store, &mut pool, &tel, &empty, &Limits::default(), &mut fuel()).unwrap();
    assert!(found.is_empty());
    // There is no negative to return: an empty list carries no witness, and
    // the only verdicts a search builds are 定 and 未.
}

/// How weakly a flexible premise binds. In 逾传's 境 (`a ≤ b`, `b ≤ c`) the
/// premise `hAgree : Agree u1 u2` of 闭蕴破证 is met first-order by either
/// order fact (`Agree := 不逾`), and `hYes : PropU u1` then by abstraction:
/// partial recognitions, 未 with `hNo`, `cert`, `hClosed` owed, each checked
/// by the law. A reader may find them beside the point; the search reports
/// them, and a preorder or a stance may set them aside.
#[test]
fn iii_b_a_flexible_premise_meets_an_unrelated_fact() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = law(&store, &table, &mut pool);
    let ctx = Context::of_telescope(&named_telescope(&store, &table, &mut pool, "逾传"));
    let report = recognize_report(&mut store, &mut pool, &tel, &ctx, &Limits::default(), &mut fuel()).unwrap();
    for r in &report.recognitions {
        println!("(iii-b) {}", show(&pool, &tel, r));
    }
    // hAgree first-order (Agree := 不逾, u1 u2 := the fact's two numbers), then
    // hYes by abstraction over u1 (PropU := λ y. y ≤ b, or λ y. a ≤ y, …);
    // after each, the reading where hYes (and PropU) is still owed.
    let matched: Vec<Vec<(usize, usize)>> = report.recognitions.iter().map(|r| r.matched.clone()).collect();
    assert_eq!(
        matched,
        [vec![(5, 3), (6, 3)], vec![(5, 3)], vec![(5, 4), (6, 3)], vec![(5, 4), (6, 4)], vec![(5, 4)]]
    );
    for r in &report.recognitions {
        let abstracted = r.rules.last() == Some(&MatchRule::Abstraction);
        assert_eq!(abstracted, r.matched.len() == 2);
        if abstracted {
            assert_eq!(r.missing, [7, 8, 9]); // hNo cert hClosed
        } else {
            assert_eq!(r.missing, [2, 6, 7, 8, 9]); // PropU hYes hNo cert hClosed
        }
        assert_eq!(r.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    }
}

/// A test unit: one proposition with a hidden body.
const MUTE_UNIT: &str = "(子 SHUO-TEST|\"说试\"|\"SHUO-TEST\"\n(出 用 藏 默|Mute (理) () : 理境 := 空)\n)\n";

/// Rebuild a witness's single item with a different body or statement.
fn reseal(pool: &mut Pool, w: &Witness, sig: Tm, body: Tm) -> Witness {
    let m = w.unit.items()[w.item.0 as usize];
    let unit = pool
        .seal(&[Draft {
            sig,
            body: DraftBody::Hidden(body),
            role: m.role,
            reach: m.reach,
            wall: m.wall,
            stratum: m.stratum,
            univ_params: m.univ_params,
        }])
        .unwrap();
    Witness { unit, item: ItemIdx(0) }
}

fn parts(pool: &mut Pool, w: &Witness) -> (Tm, Tm) {
    let m = w.unit.items()[w.item.0 as usize];
    let Body::Hidden(b) = m.body else { panic!("a derived proof is hidden") };
    (w.statement(pool).unwrap(), pool.graft_candidate(&w.unit, b).unwrap())
}

/// Swap arguments `i` and `j` of the application under the first `binders` λ.
fn swap_args(pool: &mut Pool, body: Tm, binders: usize, i: usize, j: usize) -> Tm {
    let (doms, inner) = pool.strip_lams(body, binders).unwrap();
    let (head, mut args) = pool.spine(inner);
    args.swap(i, j);
    let inner = pool.apps(head, &args);
    pool.lams(&doms, inner)
}

/// (v) A deliberately corrupted witness is rejected by the law: the instance
/// of (i) and the residual law of (ii), each with `u1` and `u2` swapped in the
/// proof, and the instance's proof offered for a statement with one
/// assumption fewer.
#[test]
fn v_corrupted_witnesses_are_refused() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = law(&store, &table, &mut pool);
    let ctx = situation(&store, &table, &mut pool);
    let found = recognize(&mut store, &mut pool, &tel, &ctx, &Limits::default(), &mut fuel()).unwrap();
    let Verdict::Ding(w) = &found[0].verdict else { panic!("not 定") };
    let (sig, body) = parts(&mut pool, w);
    // The untouched witness stands.
    assert!(reseal(&mut pool, w, sig, body).recheck(&mut store, &mut fuel()).is_ok());
    // u1 and u2 swapped in the proof.
    let bad = swap_args(&mut pool, body, ctx.len(), 3, 4);
    assert_ne!(bad, body);
    let r = reseal(&mut pool, w, sig, bad).recheck(&mut store, &mut fuel());
    assert!(matches!(r, Err(Refusal::Commit(_))), "{r:?}");
    // An overclaim: the same proof offered for the statement without the
    // assumption `hClosed` (the last entry; the conclusion does not mention it).
    let (doms, concl) = pool.strip_pis(sig, ctx.len()).unwrap();
    let mut fewer = doms.clone();
    fewer.pop();
    let concl_down = pool.rebind(concl, &mut |v| v.checked_sub(1).map(daoli_wen_dong::Sub::Var), &mut fuel()).unwrap();
    let over = pool.pis(&fewer, concl_down);
    let r = reseal(&mut pool, w, over, body).recheck(&mut store, &mut fuel());
    assert!(matches!(r, Err(Refusal::Commit(_))), "{r:?}");

    // The residual law of (ii), corrupted the same way.
    let mut ctx2 = ctx.clone();
    ctx2.remove(&mut pool, 8, &mut fuel()).unwrap();
    let found = recognize(&mut store, &mut pool, &tel, &ctx2, &Limits::default(), &mut fuel()).unwrap();
    let Verdict::Wei(residue) = &found[0].verdict else { panic!("not 未") };
    let w = residue.law.as_ref().unwrap();
    let (sig, body) = parts(&mut pool, w);
    let bad = swap_args(&mut pool, body, ctx2.len() + 1, 3, 4);
    let r = reseal(&mut pool, w, sig, bad).recheck(&mut store, &mut fuel());
    assert!(matches!(r, Err(Refusal::Commit(_))), "{r:?}");
    // A residue whose witness was swapped for the corrupted one is refused as a verdict too.
    let forged = Verdict::Wei(daoli_wen_dong::Residue {
        obligations: residue.obligations.clone(),
        law: Some(reseal(&mut pool, w, sig, bad)),
    });
    assert!(forged.recheck(&mut store, &mut fuel()).is_err());
}
