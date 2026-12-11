//! 说 on the real corpus: every law of the store tried in the situation of
//! `tests/shuo_recognize.rs` (i), every candidate printed with its residue,
//! and frontiers under the two example preorders. No winner is chosen.

mod common;

use common::*;
use daoli_wen_dong::recognize::{recognize_report, Context, Limits};
use daoli_wen_dong::speak::{fewer_missing, frontier, laws, more_general, speak, speak_report};
use daoli_wen_dong::{telescope, Candidate, Pool, Split, Verdict, WenStore};
use daoli_wen_li::Level;
use daoli_wen_skin::SkinSideTable;

/// 验不推常's 境 ⧺ [cert : Tr → Prop, hClosed : 闭 Tr agree cert] (as in shuo_recognize).
fn situation(store: &WenStore, table: &SkinSideTable, pool: &mut Pool) -> Context {
    let tel = named_telescope(store, table, pool, "验不推常");
    let mut ctx = Context::of_telescope(&tel);
    let (tr, prop) = (pool.var(10), pool.prop());
    let cert = pool.pi(tr, prop);
    ctx.push(store.view(), pool, cert, Some("cert".into()), &mut fuel()).unwrap();
    let closed = global(pool, table, "闭", &[Level::Param(0)]);
    let agree = prefix_agreement(pool, table);
    let agree = pool.lift(agree, 1, &mut fuel()).unwrap();
    let (tr, cert) = (pool.var(11), pool.var(0));
    let h_closed = pool.apps(closed, &[tr, agree, cert]);
    ctx.push(store.view(), pool, h_closed, Some("hClosed".into()), &mut fuel()).unwrap();
    ctx
}

fn name(table: &SkinSideTable, c: &Candidate) -> String {
    let n = table.item_names(c.law.face, c.law.item).expect("names");
    format!("{}|{}", n.name.zh, n.name.en)
}

fn print_candidates(table: &SkinSideTable, said: &[Candidate]) {
    for (i, c) in said.iter().enumerate() {
        let n = table.item_names(c.law.face, c.law.item).expect("names");
        let missing: Vec<String> =
            c.recognition.missing.iter().map(|e| n.params.get(*e).cloned().unwrap_or_else(|| format!("#{e}"))).collect();
        let matched: Vec<String> = c
            .recognition
            .matched
            .iter()
            .map(|(e, j)| format!("{}←Δ{}", n.params.get(*e).cloned().unwrap_or_else(|| format!("#{e}")), j))
            .collect();
        println!(
            "  [{i:2}] {} {}  matched [{}]  residue {} [{}]",
            c.recognition.verdict.name(),
            name(table, c),
            matched.join(", "),
            missing.len(),
            missing.join(", ")
        );
    }
}

/// (iv) speak over the whole store for the situation of (i).
#[test]
fn iv_speak_lists_every_candidate_with_its_residue() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let ctx = situation(&store, &table, &mut pool);
    let before = (store.chain(), store.len());
    let spoken = speak_report(&mut store, &mut pool, &ctx, &Limits::default(), &mut fuel()).unwrap();
    assert_eq!((store.chain(), store.len()), before, "nothing was committed");
    assert_eq!(spoken.scanned, laws(&store).len());
    let said = &spoken.candidates;
    println!(
        "speak: {} laws scanned, {} candidates, {} assignments refused by the law, {} unbuilt, {} lists cut at the cap",
        spoken.scanned,
        said.len(),
        spoken.refused,
        spoken.unbuilt,
        spoken.truncated
    );
    print_candidates(&table, said);

    // 闭蕴破证 is a candidate with an empty residue: 定.
    let own = item(&table, "闭蕴破证");
    let hit: Vec<&Candidate> = said.iter().filter(|c| c.law == own).collect();
    assert!(hit.iter().any(|c| c.recognition.missing.is_empty() && c.recognition.verdict.is_ding()));
    // Every candidate met at least one hypothesis, is 定 or 未, and stands before the law.
    for c in said {
        assert!(!c.recognition.matched.is_empty());
        match &c.recognition.verdict {
            Verdict::Ding(_) => assert!(c.recognition.missing.is_empty()),
            Verdict::Wei(r) => assert_eq!(r.obligations.len(), c.recognition.missing.len()),
            other => panic!("a search produces only 定 and 未, got {}", other.name()),
        }
        assert_eq!(c.recognition.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    }
    // `speak` is `speak_report` without the counts, and deterministic.
    let again = speak(&mut store, &mut pool, &ctx, &Limits::default(), &mut fuel()).unwrap();
    assert_eq!(&again, said);
}

/// (iv) Frontiers under each example preorder are sets of positions; the
/// caller chooses the preorder, and nothing picks one candidate.
#[test]
fn iv_frontiers_under_the_two_example_preorders() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let ctx = situation(&store, &table, &mut pool);
    let said = speak(&mut store, &mut pool, &ctx, &Limits::default(), &mut fuel()).unwrap();
    let own = item(&table, "闭蕴破证");

    // Fewer missing entries.
    let by_missing = frontier(&said, &mut |a: &Candidate, b: &Candidate| Ok(fewer_missing(a, b))).unwrap();
    println!("frontier(fewer_missing): {} of {}", by_missing.len(), said.len());
    print_candidates(&table, &by_missing.iter().map(|i| said[*i].clone()).collect::<Vec<_>>());
    let least = said.iter().map(|c| c.recognition.missing.len()).min().unwrap();
    assert_eq!(least, 0);
    let expected: Vec<usize> = (0..said.len()).filter(|i| said[*i].recognition.missing.len() == least).collect();
    assert_eq!(by_missing, expected);
    assert!(by_missing.iter().any(|i| said[*i].law == own));

    // More general (a's 境 recognised in full in b's 境).
    let l = Limits::default();
    // `None` from `more_general` is silence; the frontier is relative to its search.
    let mut general =
        |a: &Candidate, b: &Candidate| more_general(&mut store, &mut pool, &l, &mut fuel(), a, b).map(|r| r.is_some());
    let by_generality = frontier(&said, &mut general).unwrap();
    println!("frontier(more_general): {} of {}", by_generality.len(), said.len());
    print_candidates(&table, &by_generality.iter().map(|i| said[*i].clone()).collect::<Vec<_>>());
    assert!(!by_generality.is_empty());
    assert!(by_generality.windows(2).all(|w| w[0] < w[1]), "positions, in order");

    // The two preorders are different readings: neither frontier is "the answer".
    println!("frontiers differ: {}", by_missing != by_generality);
}

/// (iii, for speech) A context whose only fact is about an opaque
/// proposition no law mentions. The outcome is 未 by silence: it says this
/// search recognised nothing, not that no law applies.
///
/// Asserted per law over a fixed list, plus "no candidate is 定": a law with a
/// hypothesis of bare variable type (`[P][h : P]`) matches any hypothesis, so
/// "no candidate at all" would only say what the corpus happens to lack.
#[test]
fn iii_speak_in_a_context_nothing_matches() {
    let (mut store, mut table) = load_corpus();
    admit(
        &mut store,
        &mut table,
        "(子 SHUO-TEST|\"说试\"|\"SHUO-TEST\"\n(出 用 藏 默|Mute (理) () : 理境 := 空)\n)\n",
    );
    let mut pool = Pool::new();
    let mute = global(&mut pool, &table, "默", &[]);
    let mut ctx = Context::new(0);
    ctx.push(store.view(), &mut pool, mute, Some("h".into()), &mut fuel()).unwrap();
    let spoken = speak_report(&mut store, &mut pool, &ctx, &Limits::default(), &mut fuel()).unwrap();
    println!(
        "speak in [h : 默]: {} laws scanned, {} candidates, {} refused",
        spoken.scanned,
        spoken.candidates.len(),
        spoken.refused
    );
    print_candidates(&table, &spoken.candidates);
    assert!(spoken.candidates.iter().all(|c| !c.recognition.verdict.is_ding()));
    for law in ["闭蕴破证", "验不推常", "逾传", "加保逾", "焦蕴收窄"] {
        let tel = telescope(store.view(), &mut pool, item(&table, law), Split::Maximal, &mut fuel()).unwrap();
        let report = recognize_report(&mut store, &mut pool, &tel, &ctx, &Limits::default(), &mut fuel()).unwrap();
        assert!(report.recognitions.is_empty(), "{law} recognised in [h : 默]");
        assert!(!report.truncated);
    }
}
