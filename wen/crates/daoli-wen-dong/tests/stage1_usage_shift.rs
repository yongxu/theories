//! Stage 1 gates for `usage` and `shift` (DESIGN.md §11, U1–U5 and S1–S6).
//!
//! The modules were built at stage 1 against these assertions unchanged (the
//! `#[ignore]` lines of stage 0 are gone); the assertions are the contract.
//! Unless a comment says otherwise, every expected value was observed at
//! stage 0 with a throwaway prototype whose derived units the law checked.

mod common;

use common::*;
use daoli_wen_dong::shift::{drop_entry, dropped_claim, DropClass};
use daoli_wen_dong::usage::{frames, usage, Frame};
use daoli_wen_dong::{
    speak, DongError, EntryKind::Data as D, EntryKind::Hypothesis as H, ItemAt, Pool, Source, Split, Tm, Verdict,
    WenStore, Witness,
};
use daoli_wen_skin::SkinSideTable;
use daoli_wen_ti::{Delta, Wall};

/// A path below the `n` leading λ of a body.
fn in_body(n: usize, rel: &[u8]) -> Vec<u8> {
    let mut p = vec![1u8; n];
    p.extend_from_slice(rel);
    p
}

/// Commit a checked witness into the test's own store, to analyse it in turn.
fn keep(store: &mut WenStore, w: &Witness) -> ItemAt {
    let face = store.commit(Delta::Ning(w.unit.clone()), &mut fuel()).expect("commit").face;
    ItemAt { face, item: w.item }
}

/// The three steps of 闭蕴破证's proof that cite `hAgree`, as hypotheses in the
/// context of the telescope without it
/// (`U Agree PropU u1 u2 hYes hNo cert hClosed`: U = #8, PropU = #6, u1 = #5, u2 = #4, cert = #1).
/// Each abstracts every local binder in scope at its step.
fn agree_holes(pool: &mut Pool, table: &SkinSideTable) -> [Tm; 3] {
    let [x0, x1, v2, v3, v5, v6, v7, v8] = [0, 1, 2, 3, 5, 6, 7, 8].map(|i| pool.var(i));
    // A = Π x:U. PropU x → cert x     (under x: PropU = #7; under x and the arrow: cert = #3)
    let (prop_x, cert_x) = (pool.app(v7, x0), pool.app(v3, x1));
    let a_body = pool.pi(prop_x, cert_x);
    let a = pool.pi(v8, a_body);
    // B = Π x:U. cert x → PropU x     (under x: cert = #2; under x and the arrow: PropU = #8)
    let (cert_x, prop_x) = (pool.app(v2, x0), pool.app(v8, x1));
    let b_body = pool.pi(cert_x, prop_x);
    let b = pool.pi(v8, b_body);
    // First conjunct, in scope: hSound : B, hc1 : cert u1.   B → cert u1 → cert u2
    // (under hSound: cert = #2, u1 = #6; under both: cert = #3, u2 = #6)
    let (cert_u1, cert_u2) = (pool.app(v2, v6), pool.app(v3, v6));
    let inner = pool.pi(cert_u1, cert_u2);
    let h0 = pool.pi(b, inner);
    // Second conjunct, in scope: hComp : A.   A → cert u2   (under hComp: cert = #2, u2 = #5)
    let cert_u2 = pool.app(v2, v5);
    let h1 = pool.pi(a, cert_u2);
    // Third conjunct, in scope: hPair : 合 A B.   合 A B → cert u2
    let and = global(pool, table, "合", &[]);
    let both = pool.apps(and, &[a, b]);
    let h2 = pool.pi(both, cert_u2);
    [h0, h1, h2]
}

// ---------------------------------------------------------------- usage

/// U1. 闭蕴破证: which entries its proof cites, where, and which are only in the statement.
#[test]
fn u1_usage_of_agree_refutes_closed_cert() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let u = usage(store.view(), &mut pool, item(&table, "闭蕴破证"), Split::At(10), &mut fuel()).unwrap();
    assert_eq!(u.bound, 10);
    let body = u.body.expect("a hidden body is read");
    assert_eq!(u.proper, pool.at_path(body, &[1; 10]).map(|(t, _)| t));

    let sites: Vec<usize> = u.uses.iter().map(|x| x.sites.len()).collect();
    assert_eq!(sites, [15, 0, 15, 7, 7, 3, 2, 2, 19, 3]);
    let in_types: Vec<Vec<usize>> = u.uses.iter().map(|x| x.in_types.clone()).collect();
    let expected: [&[usize]; 10] = [&[1, 2, 3, 4, 8, 9], &[5, 9], &[6, 7], &[5, 6], &[5, 7], &[], &[], &[], &[9], &[]];
    assert_eq!(in_types, expected);
    let in_conclusion: Vec<bool> = u.uses.iter().map(|x| x.in_conclusion).collect();
    assert_eq!(in_conclusion, [true, false, true, true, true, false, false, false, true, false]);
    // Agree is never cited by the proof: it lives only in the types of hAgree and hClosed.
    assert!(u.uses[1].sites.is_empty() && u.uses[1].in_statement());
    // No entry is idle.
    assert!(u.unused().is_empty());

    // hAgree (entry 5) is cited three times, once per conjunct, always as the
    // last argument of `hClosed u1 _ u2 hAgree`.
    let expected: [(&[u8], u16); 3] = [(&[0, 1, 1, 1, 1, 1, 1], 2), (&[1, 0, 1, 1, 1], 1), (&[1, 1, 1, 1, 1, 1], 1)];
    assert_eq!(u.uses[5].sites.len(), 3);
    for (site, (rel, depth)) in u.uses[5].sites.iter().zip(expected) {
        assert_eq!((&site.path, site.depth), (&in_body(10, rel), depth));
        let var = pool.var(depth + 4); // entry 5 of 10, under `depth` local binders
        assert_eq!(pool.at_path(body, &site.path), Some((var, 10 + depth)));
    }
    // hYes: [1,0,1,1,0,0,1,1] and [1,1,1,1,1,0,0,1,1]; hNo: [0,1,1,1,0] and [1,1,1,0].
    let rel = |e: usize| -> Vec<Vec<u8>> { u.uses[e].sites.iter().map(|s| s.path[10..].to_vec()).collect() };
    assert_eq!(rel(6), [vec![1, 0, 1, 1, 0, 0, 1, 1], vec![1, 1, 1, 1, 1, 0, 0, 1, 1]]);
    assert_eq!(rel(7), [vec![0, 1, 1, 1, 0], vec![1, 1, 1, 0]]);
    assert_eq!(store.len(), corpus::UNITS, "reading commits nothing");
}

/// U2. Citations: the laws a proof applies, with the assignment it applied
/// them at. 验不推常 applies 闭蕴破证 once, with all ten arguments.
#[test]
fn u2_citations_carry_the_assignment() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let name = |at: ItemAt| table.name_of(at.face, at.item, daoli_wen_skin::Skin::Zh).unwrap().to_string();

    let u = usage(store.view(), &mut pool, item(&table, "验不推常"), Split::At(11), &mut fuel()).unwrap();
    let cites: Vec<(String, Vec<u8>, u16, usize)> =
        u.cites.iter().map(|c| (name(c.of), c.site.path[11..].to_vec(), c.site.depth, c.args.len())).collect();
    let expected = [
        ("合右", vec![0, 1], 0, 3),
        ("合右", vec![0, 1, 1], 0, 3),
        ("闭蕴破证", vec![0, 1, 1, 1], 0, 10),
        ("同延", vec![0, 1, 1, 1, 1, 1, 1, 1, 1], 4, 6),
        ("真异假", vec![1, 1, 1], 1, 1),
        ("同对", vec![1, 1, 1, 1], 1, 4),
    ]
    .map(|(n, p, d, a)| (n.to_string(), p, d, a));
    assert_eq!(cites, expected);

    // The citation of 闭蕴破证 is an assignment for its ten entries, over 验不推常's context.
    let c = &u.cites[2];
    assert_eq!(c.of, item(&table, "闭蕴破证"));
    assert_eq!(c.levels, [daoli_wen_li::Level::Param(0)]);
    let v = |pool: &mut Pool, i: u16| pool.var(i);
    assert_eq!(c.args[0], v(&mut pool, 10)); // U := Tr
    assert_eq!(c.args[1], prefix_agreement(&mut pool, &table)); // Agree := λ a b. …
    assert_eq!(c.args[2], v(&mut pool, 6)); // PropU := TailProp
    assert_eq!([c.args[3], c.args[4]], [v(&mut pool, 5), v(&mut pool, 4)]); // u1 := tGood, u2 := tBad
    assert_eq!([c.args[5], c.args[6], c.args[7]], [v(&mut pool, 3), v(&mut pool, 2), v(&mut pool, 1)]);

    // 闭蕴破证 itself applies two laws, both in its third conjunct.
    let u = usage(store.view(), &mut pool, item(&table, "闭蕴破证"), Split::At(10), &mut fuel()).unwrap();
    let cites: Vec<(String, Vec<u8>, usize)> =
        u.cites.iter().map(|c| (name(c.of), c.site.path[10..].to_vec(), c.args.len())).collect();
    assert_eq!(
        cites,
        [("合右".to_string(), vec![1, 1, 1, 1], 5), ("合左".to_string(), vec![1, 1, 1, 1, 1, 0, 0, 1], 5)]
    );
}

/// U3. Frames: which branch of which recursor a citation stands in.
#[test]
fn u3_frames_name_the_branch() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let view = store.view();
    let nat = item(&table, "数");
    let exists = item(&table, "有");

    // 加换 (add_comm) is `数归 motive base step m`: m is only the scrutinee;
    // n is used in the motive, in the base case and in the step case.
    let u = usage(view, &mut pool, item(&table, "加换"), Split::At(2), &mut fuel()).unwrap();
    assert_eq!(u.uses[0].sites.len(), 1);
    assert_eq!(u.uses[0].sites[0].path, in_body(2, &[1]));
    assert_eq!(frames(view, &pool, &u, &u.uses[0].sites[0]).unwrap(), [Frame::Major { ind: nat }]);
    let mut outer = Vec::new();
    for site in &u.uses[1].sites {
        outer.push(frames(view, &pool, &u, site).unwrap()[0]);
    }
    let count = |f: Frame| outer.iter().filter(|x| **x == f).count();
    assert_eq!(outer.len(), 15);
    assert_eq!(count(Frame::Motive { ind: nat }), 2);
    assert_eq!(count(Frame::Branch { ind: nat, ctor: 0 }), 3);
    assert_eq!(count(Frame::Branch { ind: nat, ctor: 1 }), 10);

    // 逾传 (le_trans) destructs h1, and inside that branch destructs h2.
    let u = usage(view, &mut pool, item(&table, "逾传"), Split::At(5), &mut fuel()).unwrap();
    assert_eq!(u.uses[3].sites.len(), 1);
    assert_eq!(frames(view, &pool, &u, &u.uses[3].sites[0]).unwrap(), [Frame::Major { ind: exists }]);
    assert_eq!(u.uses[4].sites.len(), 1);
    assert_eq!(u.uses[4].sites[0].path, in_body(5, &[0, 1, 1, 1, 1]));
    assert_eq!(
        frames(view, &pool, &u, &u.uses[4].sites[0]).unwrap(),
        [Frame::Branch { ind: exists, ctor: 0 }, Frame::Major { ind: exists }]
    );
}

/// U3b. Frames of a recursor with an index: 同延 (eq_subst) is
/// `同归 A a motive pa b h`. The law orders a recursor's arguments as
/// parameters (A a), motive, one minor per constructor (pa), indices (b),
/// major (h): the major is at P + C + m + 1 = 2 + 1 + 1 + 1 = 5.
#[test]
fn u3b_frames_of_an_indexed_recursor() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let view = store.view();
    let eq = item(&table, "同");
    // Entries: A P a b h pa.
    let u = usage(view, &mut pool, item(&table, "同延"), Split::At(6), &mut fuel()).unwrap();
    let only = |e: usize| {
        assert_eq!(u.uses[e].sites.len(), 1, "entry {e}");
        frames(view, &pool, &u, &u.uses[e].sites[0]).unwrap()
    };
    assert_eq!(only(4), [Frame::Major { ind: eq }]); // h
    assert_eq!(only(3), [Frame::RecArg { ind: eq, arg: 4 }]); // b, the index
    assert_eq!(only(5), [Frame::Branch { ind: eq, ctor: 0 }]); // pa, the minor of 同反
    // a: once as a parameter, once inside the motive (`同 A a x`).
    let outer: Vec<Frame> = u.uses[2].sites.iter().map(|s| frames(view, &pool, &u, s).unwrap()[0]).collect();
    assert_eq!(outer, [Frame::RecArg { ind: eq, arg: 1 }, Frame::Motive { ind: eq }]);
    assert_eq!(only(1), [Frame::Motive { ind: eq }]); // P, inside the motive
}

/// U4. What can and cannot be read: a proof that names an `内` item is read
/// like any other; a posited item has no proof to read.
#[test]
fn u4_interior_citations_and_posits() {
    let (mut store, mut table) = load_corpus();
    let mut pool = Pool::new();
    // 继单 (succ_inj) : [m n h] ⊢ m = n, proved as `同映 数 数 数前 (数继 m) (数继 n) h`; 数前 is 内.
    let u = usage(store.view(), &mut pool, item(&table, "继单"), Split::At(3), &mut fuel()).unwrap();
    let sites: Vec<usize> = u.uses.iter().map(|x| x.sites.len()).collect();
    assert_eq!(sites, [1, 1, 1]);
    assert_eq!(u.cites.len(), 1);
    assert_eq!((u.cites[0].of, u.cites[0].args.len()), (item(&table, "同映"), 6));

    admit(
        &mut store,
        &mut table,
        r#"(子 DONG-T3|"懂试三"|"DONG-T3" (出 律 立 某愿|some_wish (愿) ([P : 理境] [h : P]) : P))"#,
    );
    let u = usage(store.view(), &mut pool, item(&table, "某愿"), Split::At(2), &mut fuel()).unwrap();
    assert_eq!((u.body, u.proper, u.bound), (None, None, 0));
    assert!(u.uses.iter().all(|x| x.sites.is_empty()) && u.cites.is_empty());
    // Still read from the statement: P types h and is the conclusion.
    assert_eq!((u.uses[0].in_types.clone(), u.uses[0].in_conclusion), (vec![1], true));
}

/// U5. The whole corpus: every law's proof is read, every proof binds all its
/// declared entries, and exactly one law has an idle entry: 敞位不默升
/// (wen-core 03, C5-COALIGN) states hOpen, entry 8, and neither its proof nor
/// its conclusion mentions it. A finding about the library, pinned by name
/// (see also tests/data/uncited_entries.txt).
#[test]
fn u5_corpus_sweep() {
    let (store, table) = load_corpus();
    let mut pool = Pool::new();
    let laws = speak::laws(&store);
    assert_eq!(laws.len(), corpus::LAWS, "{}", corpus::REFREEZE);
    let mut idle = Vec::new();
    for at in laws {
        let declared = param_names(&table, at).len();
        let u = usage(store.view(), &mut pool, at, Split::At(declared), &mut fuel()).unwrap();
        assert_eq!(u.bound, declared);
        assert!(u.body.is_some());
        let name = table.name_of(at.face, at.item, daoli_wen_skin::Skin::Zh).unwrap_or("?").to_string();
        for e in u.unused() {
            idle.push((name.clone(), e));
        }
    }
    assert_eq!(idle, [("敞位不默升".to_string(), 8)], "idle entries");
}

// ---------------------------------------------------------------- shift

/// S1. Drop `hAgree` from 闭蕴破证: three typed holes, and the residual law
/// "if those three steps are given, the conclusion holds" checked by the law.
#[test]
fn s1_dropping_a_cited_premise_leaves_typed_holes_and_a_checked_residual_law() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let at = item(&table, "闭蕴破证");
    let before = (store.chain(), store.len());
    let s = drop_entry(&mut store, &mut pool, at, Split::At(10), 5, &mut fuel()).unwrap();
    assert_eq!((s.of, s.dropped, s.class), (at, 5, DropClass::ProofOnly));
    assert_eq!((store.chain(), store.len()), before);

    // The holes are the three steps `hClosed u1 _ u2 hAgree`.
    let tops: Vec<Vec<u8>> = s.holes.iter().map(|h| h.site.path[10..].to_vec()).collect();
    assert_eq!(tops, [vec![0, 1, 1, 1, 1, 1], vec![1, 0, 1, 1], vec![1, 1, 1, 1, 1]]);
    // Of the binders in scope, the first step uses only `hc1` (not `hSound`).
    let used: Vec<Vec<bool>> = s.holes.iter().map(|h| h.locals.iter().map(|b| b.used).collect()).collect();
    assert_eq!(used, [vec![false, true], vec![true], vec![true]]);
    let expected = agree_holes(&mut pool, &table);
    let hyps: Vec<Option<Tm>> = s.holes.iter().map(|h| h.hypothesis).collect();
    assert_eq!(hyps, expected.map(Some));
    let slots: Vec<Option<usize>> = s.holes.iter().map(|h| h.obligation).collect();
    assert_eq!(slots, [Some(0), Some(1), Some(2)]);

    // 未, with exactly those obligations and the residual law as a checked statement.
    let Verdict::Wei(residue) = &s.verdict else { panic!("not 未: {:?}", s.verdict) };
    assert_eq!(residue.obligations.len(), 3);
    for (i, ob) in residue.obligations.iter().enumerate() {
        assert_eq!(ob.kind, H);
        assert_eq!(ob.source, Source::Hole { path: s.holes[i].site.path.clone() });
        // Obligation i is typed after obligations 0..i, as an entry of the residual law is.
        assert_eq!(ob.ty, pool.lift(expected[i], i as u16, &mut fuel()).unwrap());
    }
    let law = residue.law.as_ref().expect("the residual law is built");
    let checked = s.verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((checked.len(), checked[0].wall, checked[0].held), (1, Wall::LI, false));
    // Its statement: the telescope without hAgree, the three holes, the same conclusion.
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let (mut doms, concl) = statement_without(&mut pool, &tel, 5);
    doms.extend(residue.obligations.iter().map(|o| o.ty));
    let concl = pool.lift(concl, 3, &mut fuel()).unwrap();
    let statement = pool.pis(&doms, concl);
    assert!(law.states(&mut pool, statement).unwrap());
}

/// S2–S3. The residual law is a law like any other: read its usage, and the
/// premises its proof no longer cites can be deleted outright (定), down to
/// the smallest 境 this proof needs.
#[test]
fn s2_the_residual_law_shrinks_to_its_smallest_context() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let s = drop_entry(&mut store, &mut pool, item(&table, "闭蕴破证"), Split::At(10), 5, &mut fuel()).unwrap();
    let Verdict::Wei(residue) = &s.verdict else { panic!("not 未") };
    let r1 = keep(&mut store, residue.law.as_ref().unwrap());

    // R1 = [U Agree PropU u1 u2 hYes hNo cert hClosed H0 H1 H2] ⊢ C.
    // The holes swallowed every use of hYes and hClosed.
    let u = usage(store.view(), &mut pool, r1, Split::Maximal, &mut fuel()).unwrap();
    let sites: Vec<usize> = u.uses.iter().map(|x| x.sites.len()).collect();
    assert_eq!(sites, [13, 0, 13, 2, 4, 0, 2, 17, 0, 1, 1, 1]);
    assert_eq!(u.unused(), [5, 8]); // hYes, hClosed (Agree still types hClosed)

    // Delete hClosed, then hYes, then Agree (idle once hClosed is gone): each is 定.
    let mut cur = r1;
    for (k, len_after) in [(8usize, 11usize), (5, 10), (1, 9)] {
        let tel = daoli_wen_dong::telescope(store.view(), &mut pool, cur, Split::Maximal, &mut fuel()).unwrap();
        let claim = dropped_claim(&mut pool, &tel, k, &mut fuel()).unwrap();
        let s = drop_entry(&mut store, &mut pool, cur, Split::Maximal, k, &mut fuel()).unwrap();
        assert_eq!(s.class, DropClass::Unused);
        assert!(s.holes.is_empty());
        let Verdict::Ding(w) = &s.verdict else { panic!("not 定: {:?}", s.verdict) };
        assert!(w.states(&mut pool, claim.statement).unwrap());
        // Against the independent re-indexing too, not only `dropped_claim`.
        let (doms, concl) = statement_without(&mut pool, &tel, k);
        let independent = pool.pis(&doms, concl);
        assert_eq!(claim.statement, independent);
        assert!(w.states(&mut pool, independent).unwrap());
        assert_eq!(s.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
        cur = keep(&mut store, w);
        let tel = daoli_wen_dong::telescope(store.view(), &mut pool, cur, Split::Maximal, &mut fuel()).unwrap();
        assert_eq!(tel.len(), len_after);
    }
    // What is left: [U PropU u1 u2 hNo cert H0 H1 H2] ⊢ C, with nothing idle.
    let tel = daoli_wen_dong::telescope(store.view(), &mut pool, cur, Split::Maximal, &mut fuel()).unwrap();
    assert_eq!(tel.kinds(), [D, D, D, D, H, D, H, H, H]);
    let u = usage(store.view(), &mut pool, cur, Split::Maximal, &mut fuel()).unwrap();
    let sites: Vec<usize> = u.uses.iter().map(|x| x.sites.len()).collect();
    assert_eq!(sites, [13, 13, 2, 4, 2, 17, 1, 1, 1]);
    assert!(u.unused().is_empty());
}

/// S4. An entry the statement itself speaks of cannot be deleted: 未, naming
/// what depends on it; there is no statement without it.
#[test]
fn s4_an_entry_of_the_statement_is_not_droppable() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let at = item(&table, "闭蕴破证");
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    for (k, entries, conclusion) in [(1usize, vec![5, 9], false), (0, vec![1, 2, 3, 4, 8, 9], true), (8, vec![9], true)] {
        let s = drop_entry(&mut store, &mut pool, at, Split::At(10), k, &mut fuel()).unwrap();
        assert_eq!(s.class, DropClass::InStatement);
        assert!(s.holes.is_empty());
        let Verdict::Wei(residue) = &s.verdict else { panic!("not 未") };
        assert!(residue.law.is_none());
        assert_eq!(residue.obligations.len(), 1);
        assert_eq!(residue.obligations[0].source, Source::InStatement { entries, conclusion });
        assert!(matches!(dropped_claim(&mut pool, &tel, k, &mut fuel()), Err(DongError::Escapes { .. })));
    }
    assert_eq!(
        drop_entry(&mut store, &mut pool, at, Split::At(10), 10, &mut fuel()).unwrap_err(),
        DongError::NoSuchEntry { entry: 10, len: 10 }
    );
}

/// S5. The other premises of 闭蕴破证: how many steps cite each, and what the
/// residual law no longer needs.
#[test]
fn s5_every_premise_of_agree_refutes_closed_cert() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let at = item(&table, "闭蕴破证");
    // (dropped entry, holes, sites of the residual law's entries)
    let cases: [(usize, usize, &[usize]); 3] = [
        (6, 2, &[13, 0, 13, 5, 7, 3, 2, 17, 3, 1, 1]),       // hYes
        (7, 2, &[11, 0, 11, 4, 3, 1, 1, 15, 1, 1, 1]),       // hNo
        (9, 3, &[13, 0, 13, 2, 4, 0, 0, 2, 17, 1, 1, 1]),    // hClosed: hAgree and hYes go idle
    ];
    for (k, holes, residual_sites) in cases {
        let s = drop_entry(&mut store, &mut pool, at, Split::At(10), k, &mut fuel()).unwrap();
        assert_eq!((s.class, s.holes.len()), (DropClass::ProofOnly, holes));
        let Verdict::Wei(residue) = &s.verdict else { panic!("not 未") };
        assert_eq!(residue.obligations.len(), holes);
        assert_eq!(s.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
        let r = keep(&mut store, residue.law.as_ref().unwrap());
        let u = usage(store.view(), &mut pool, r, Split::Maximal, &mut fuel()).unwrap();
        let sites: Vec<usize> = u.uses.iter().map(|x| x.sites.len()).collect();
        assert_eq!(sites, residual_sites);
    }
    // Dropping hNo leaves holes that end in 空: the proof has nothing left but
    // to assume what it was asked to show.
    let s = drop_entry(&mut store, &mut pool, at, Split::At(10), 7, &mut fuel()).unwrap();
    let falsum = global(&mut pool, &table, "空", &[]);
    for h in &s.holes {
        let mut t = h.hypothesis.expect("statable");
        while let daoli_wen_dong::Shape::Pi { cod, .. } = pool.shape(t) {
            t = cod;
        }
        assert_eq!(t, falsum);
    }
}

/// S6. Where the residual law cannot be built, the answer says so and gives
/// what it has: 内继单's proof names an `内` item, which no derived unit can import
/// (the test unit `INTERIOR_UNIT`; the generated corpus has no `内` item).
#[test]
fn s6_the_floor_is_stated_plainly() {
    let (mut store, table) = load_corpus_with_interior();
    let mut pool = Pool::new();
    let s = drop_entry(&mut store, &mut pool, item(&table, "内继单"), Split::At(3), 2, &mut fuel()).unwrap();
    assert_eq!(s.class, DropClass::ProofOnly);
    let Verdict::Wei(residue) = &s.verdict else { panic!("not 未") };
    assert!(residue.law.is_none());
    assert!(residue.obligations.iter().any(|o| matches!(o.source, Source::Unread(_))));
    assert_eq!(s.verdict.recheck(&mut store, &mut fuel()), Ok(vec![]));
    // The citing step is still reported where it is, with its type absent.
    let u = usage(store.view(), &mut pool, item(&table, "内继单"), Split::At(3), &mut fuel()).unwrap();
    assert!(!u.uses[2].sites.is_empty());
    assert!(!s.holes.is_empty());
    assert!(s.holes.iter().all(|h| h.ty.is_none() && h.hypothesis.is_none() && h.obligation.is_none()));
    for site in &u.uses[2].sites {
        assert!(s.holes.iter().any(|h| site.path.starts_with(&h.site.path)));
    }
}
