//! Stage 1 gates for `recognize` and `speak` (DESIGN.md §11, R1–R8 and P1–P4).
//!
//! The modules are built (stage 1b) and every test here runs; the values
//! pinned at stage 0 were met by the built search without re-pinning.
//!
//! Standing of the expected values. The residual law of R2 (闭蕴破证 in the
//! context of 验不推常, missing `cert` and `hClosed`) was built by hand at
//! stage 0 from the assignment below and the law checked it. Everything else
//! in R1–R8 was derived by hand from the search rules of DESIGN.md §8 and has
//! since been run (stage 1b, and on the joined tree). Do not re-pin a number
//! quietly: the one re-pin so far (R2 and R4 list a second recognition, the
//! reading where a premise met by abstraction is still owed) is stated at
//! each test and in DESIGN.md §14.

mod common;

use common::*;
use daoli_wen_dong::recognize::{apply, recognize, Context, Limits, MatchRule, Recognition, Sigma};
use daoli_wen_dong::speak::{fewer_missing, frontier, laws, more_general, speak};
use daoli_wen_dong::{
    Candidate, DongError, EntryKind, ItemAt, Pool, Shape, Source, Telescope, Tm, Verdict, WenStore,
};
use daoli_wen_li::Level;
use daoli_wen_skin::SkinSideTable;
use daoli_wen_ti::{Body, Wall};

fn limits() -> Limits {
    Limits::default()
}

/// Recognise the law named `law` in the telescope of the item named `ctx`.
fn recognise(
    store: &mut WenStore,
    table: &SkinSideTable,
    pool: &mut Pool,
    law: &str,
    ctx: &str,
    limits: &Limits,
) -> (Telescope, Context, Vec<Recognition>) {
    let l = named_telescope(store, table, pool, law);
    let c = Context::of_telescope(&named_telescope(store, table, pool, ctx));
    let found = recognize(store, pool, &l, &c, limits, &mut fuel()).unwrap();
    (l, c, found)
}

fn vars(pool: &mut Pool, idx: &[u16]) -> Vec<Option<Tm>> {
    idx.iter().map(|i| Some(pool.var(*i))).collect()
}

// ---------------------------------------------------------------- recognize

/// R1. A law is recognised in full in its own context: the identity
/// assignment, the instance checked by the law, 定.
#[test]
fn r1_a_law_is_recognised_in_its_own_context() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let before = (store.chain(), store.len());
    let (law, _, found) = recognise(&mut store, &table, &mut pool, "闭蕴破证", "闭蕴破证", &limits());
    assert_eq!(found.len(), 1);
    let r = &found[0];
    assert_eq!(r.law, law.at);
    assert!(r.missing.is_empty());
    assert_eq!(r.sigma.levels, [Some(Level::Param(0))]);
    assert_eq!(r.sigma.terms, vars(&mut pool, &[9, 8, 7, 6, 5, 4, 3, 2, 1, 0]));
    // Readiness order: hNo and hClosed have rigid heads (非, 闭); hNo comes first
    // and fixes PropU, which makes hYes rigid; hAgree is flexible until hClosed fixes Agree.
    assert_eq!(r.matched, [(7, 7), (6, 6), (9, 9), (5, 5)]);
    let Verdict::Ding(w) = &r.verdict else { panic!("not 定: {:?}", r.verdict) };
    assert!(w.states(&mut pool, law.signature).unwrap());
    assert_eq!(r.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    assert_eq!((store.chain(), store.len()), before);
}

/// R2. 闭蕴破证 in the context of 验不推常: three premises are found, the
/// relation `Agree` is found by abstraction, and what is missing (`cert`,
/// `hClosed`) is a residual law the law checks. It is the assignment the
/// proof of 验不推常 really uses.
///
/// Re-pinned at the join (review finding on abstraction): because hAgree was
/// met by abstraction, the search also lists the reading where hAgree is
/// still owed. That second recognition is exactly R6's first-order floor.
/// The first recognition and every value pinned for it are unchanged.
#[test]
fn r2_a_partial_recognition_states_what_is_missing() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let (law, ctx, found) = recognise(&mut store, &table, &mut pool, "闭蕴破证", "验不推常", &limits());
    assert_eq!(found.len(), 2);
    let owed = &found[1];
    assert_eq!((&owed.matched[..], &owed.missing[..]), (&[(7, 9), (6, 8)][..], &[1, 5, 8, 9][..]));
    assert_eq!(owed.rules, [MatchRule::FirstOrder, MatchRule::FirstOrder]);
    assert_eq!(owed.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    let r = &found[0];
    assert_eq!(r.matched, [(7, 9), (6, 8), (5, 7)]); // hNo, hYes, then hAgree by abstraction
    assert_eq!(r.rules, [MatchRule::FirstOrder, MatchRule::FirstOrder, MatchRule::Abstraction]);
    assert_eq!(r.missing, [8, 9]);
    assert_eq!(r.sigma.levels, [Some(Level::Param(0))]);
    let agree = prefix_agreement(&mut pool, &table);
    let mut expected = vars(&mut pool, &[10, 0, 6, 5, 4, 3, 2, 1]); // Tr _ TailProp tGood tBad hAgree hYes hNo
    expected[1] = Some(agree);
    expected.extend([None, None]);
    assert_eq!(r.sigma.terms, expected);

    // 未: the obligations are exactly the missing entries, typed under the assignment.
    let Verdict::Wei(residue) = &r.verdict else { panic!("not 未: {:?}", r.verdict) };
    assert_eq!(residue.obligations.len(), 2);
    let (cert, closed) = (&residue.obligations[0], &residue.obligations[1]);
    assert_eq!((cert.kind, &cert.source), (EntryKind::Data, &Source::MissingEntry { law: law.at, entry: 8 }));
    assert_eq!((closed.kind, &closed.source), (EntryKind::Hypothesis, &Source::MissingEntry { law: law.at, entry: 9 }));
    // cert : Tr → Prop, in the context of 验不推常.
    let (tr, prop) = (pool.var(10), pool.prop());
    assert_eq!(cert.ty, pool.pi(tr, prop));
    // hClosed : 闭 Tr agree cert, one binder further in.
    let closed_item = global(&mut pool, &table, "闭", &[Level::Param(0)]);
    let (tr1, cert0) = (pool.var(11), pool.var(0));
    let agree1 = pool.lift(agree, 1, &mut fuel()).unwrap();
    assert_eq!(closed.ty, pool.apps(closed_item, &[tr1, agree1, cert0]));

    // The residual law: 验不推常's context ⧺ [cert, hClosed] ⊢ the conclusion, proved by applying 闭蕴破证.
    let w = residue.law.as_ref().expect("the residual law is built");
    let checked = r.verdict.recheck(&mut store, &mut fuel()).unwrap();
    // Pure 理: the context is 验不推常's 境, not 验不推常 itself, so its wall is not inherited.
    assert_eq!((checked.len(), checked[0].wall), (1, Wall::LI));
    let statement = w.statement(&mut pool).unwrap();
    let (doms, _) = pool.strip_pis(statement, 13).expect("eleven entries and two obligations");
    assert_eq!(doms[..11], ctx.types()[..]);
    assert_eq!([doms[11], doms[12]], [cert.ty, closed.ty]);
}

/// R3. Reading and searching agree. The assignment read off 验不推常's proof
/// (its application of 闭蕴破证, at path `[0, 1, 1, 1]` under the eleven leading
/// λ; `usage` reports it as a `Citation`) gives, through `apply` alone: with
/// all ten arguments the checked instance; with the last two withheld, the
/// very residual law of R2.
#[test]
fn r3_the_assignment_read_from_a_proof_is_accepted_as_given() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let (law, ctx, found) = recognise(&mut store, &table, &mut pool, "闭蕴破证", "验不推常", &limits());
    let fw = item(&table, "验不推常");
    let zi = store.get(fw.face).unwrap();
    let Body::Hidden(b) = zi.items()[fw.item.0 as usize].body else { panic!("验不推常 is hidden") };
    let body = pool.graft_zi(zi, b).unwrap();
    let (cite, depth) = pool.at_path(body, &[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1]).unwrap();
    assert_eq!(depth, 11, "cited in the context of the telescope itself");
    let (head, args) = pool.spine(cite);
    let Shape::Const { at, levels } = pool.shape(head) else { panic!("not a citation") };
    assert_eq!((at, args.len()), (law.at, 10));
    let levels: Vec<Option<Level>> = levels.iter().cloned().map(Some).collect();

    let total = Sigma { levels: levels.clone(), terms: args.iter().copied().map(Some).collect() };
    let verdict = apply(&mut store, &mut pool, &law, &ctx, &total, &mut fuel()).unwrap();
    assert!(verdict.is_ding());
    assert_eq!(verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);

    let mut terms: Vec<Option<Tm>> = args[..8].iter().copied().map(Some).collect();
    terms.extend([None, None]);
    let partial = Sigma { levels, terms };
    assert_eq!(found[0].sigma, partial, "the search found what the proof used");
    let verdict = apply(&mut store, &mut pool, &law, &ctx, &partial, &mut fuel()).unwrap();
    assert_eq!(verdict, found[0].verdict);

    // An assignment the law refuses is an error of `apply`, never a verdict.
    let mut wrong = partial.clone();
    wrong.terms.swap(3, 4); // u1 and u2
    let r = apply(&mut store, &mut pool, &law, &ctx, &wrong, &mut fuel());
    assert!(matches!(r, Err(DongError::Refused(_))), "{r:?}");
}

/// R4. 闭蕴破证 in the context of 扩窗分异 (which also uses it): `Agree` is the
/// coarse relation, found as a plain variable after η-contraction.
#[test]
fn r4_recognition_in_a_sibling_context() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    // 扩窗分异: U AgreeCoarse AgreeWide PropU hRefines u1 u2 hCoarse hYes hNo hWide
    let (_, _, found) = recognise(&mut store, &table, &mut pool, "闭蕴破证", "扩窗分异", &limits());
    // Re-pinned at the join: the second recognition is the reading where
    // hAgree (met by abstraction) is still owed.
    assert_eq!(found.len(), 2);
    assert_eq!((&found[1].matched[..], &found[1].missing[..]), (&[(7, 9), (6, 8)][..], &[1, 5, 8, 9][..]));
    let r = &found[0];
    assert_eq!(r.matched, [(7, 9), (6, 8), (5, 7)]);
    assert_eq!(r.missing, [8, 9]);
    let mut expected = vars(&mut pool, &[10, 9, 7, 5, 4, 3, 2, 1]);
    expected.extend([None, None]);
    assert_eq!(r.sigma.terms, expected);
    assert_eq!(r.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
}

/// R5. Several recognitions, none preferred. 加保逾 (`a ≤ b → c ≤ d → a+c ≤ b+d`)
/// in the context of 逾传 (`a ≤ b`, `b ≤ c`): each premise can be met by
/// either hypothesis, so there are four instances. The other way round only
/// one premise of 逾传 is ever met.
#[test]
fn r5_every_way_is_returned() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    // 逾传: a b c h1 h2 (a = #4, b = #3, c = #2, h1 = #1, h2 = #0); 加保逾: a b c d h1 h2.
    let (_, _, found) = recognise(&mut store, &table, &mut pool, "加保逾", "逾传", &limits());
    let matched: Vec<Vec<(usize, usize)>> = found.iter().map(|r| r.matched.clone()).collect();
    assert_eq!(matched, [[(4, 3), (5, 3)], [(4, 3), (5, 4)], [(4, 4), (5, 3)], [(4, 4), (5, 4)]]);
    let terms: Vec<Vec<Option<Tm>>> = found.iter().map(|r| r.sigma.terms.clone()).collect();
    let expected = [
        vars(&mut pool, &[4, 3, 4, 3, 1, 1]), // a+a ≤ b+b
        vars(&mut pool, &[4, 3, 3, 2, 1, 0]), // a+b ≤ b+c
        vars(&mut pool, &[3, 2, 4, 3, 0, 1]), // b+a ≤ c+b
        vars(&mut pool, &[3, 2, 3, 2, 0, 0]), // b+b ≤ c+c
    ];
    assert_eq!(terms, expected);
    for r in &found {
        assert!(r.missing.is_empty() && r.verdict.is_ding());
        assert_eq!(r.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    }
    // A bound on the number of answers cuts the list and changes nothing else.
    let one = Limits { max_recognitions: 1, ..limits() };
    let (_, _, first) = recognise(&mut store, &table, &mut pool, "加保逾", "逾传", &one);
    assert_eq!(first[..], found[..1]);

    // 逾传 in the context of 加保逾 (a b c d h1 h2): h1 is met by either hypothesis,
    // and then nothing is left to meet h2. Missing: c and h2.
    let (_, _, back) = recognise(&mut store, &table, &mut pool, "逾传", "加保逾", &limits());
    let matched: Vec<Vec<(usize, usize)>> = back.iter().map(|r| r.matched.clone()).collect();
    assert_eq!(matched, [[(3, 4)], [(3, 5)]]);
    for r in &back {
        assert_eq!(r.missing, [2, 4]);
        assert_eq!(r.verdict.obligations().len(), 2);
        assert_eq!(r.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    }
}

/// R6. The abstraction rule is what finds `Agree` in R2: without it the
/// first-order floor is reached, and says so through a larger residue.
#[test]
fn r6_the_first_order_floor() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let first_order = Limits { abstraction: false, ..limits() };
    let (_, _, found) = recognise(&mut store, &table, &mut pool, "闭蕴破证", "验不推常", &first_order);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].matched, [(7, 9), (6, 8)]);
    assert_eq!(found[0].missing, [1, 5, 8, 9]); // Agree, hAgree, cert, hClosed
    assert_eq!(found[0].verdict.obligations().len(), 4);
    assert_eq!(found[0].verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
}

/// R7. Not recognised is an empty list, not a judgement: no premise of 逾传
/// is met in the context of 闭蕴破证.
#[test]
fn r7_nothing_found_is_silence() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let (_, _, found) = recognise(&mut store, &table, &mut pool, "逾传", "闭蕴破证", &limits());
    assert!(found.is_empty());
    // A law with no premise at all is never a candidate of this search.
    let (_, _, found) = recognise(&mut store, &table, &mut pool, "加换", "逾传", &limits());
    assert!(found.is_empty());
}

/// R8. Universe levels and compound terms are found too: 同对 (`a = b → b = a`,
/// over `Sort u`) in the context of 验不推常 meets `hAgree`, at `u := v + 1`,
/// with `a` and `b` the two prefixes, whose type the law is asked for.
#[test]
fn r8_levels_and_compound_terms() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let (_, _, found) = recognise(&mut store, &table, &mut pool, "同对", "验不推常", &limits());
    assert_eq!(found.len(), 1);
    let r = &found[0];
    assert_eq!(r.matched, [(3, 7)]);
    assert!(r.missing.is_empty());
    assert_eq!(r.sigma.levels, [Some(Level::succ(Level::Param(1)))]);
    // Q = #9, prefixOf = #8, T = #7, tGood = #5, tBad = #4, hAgree = #3.
    let (q, prefix_of, t, good, bad, h) =
        (pool.var(9), pool.var(8), pool.var(7), pool.var(5), pool.var(4), pool.var(3));
    let a = pool.apps(prefix_of, &[t, good]);
    let b = pool.apps(prefix_of, &[t, bad]);
    assert_eq!(r.sigma.terms, [Some(q), Some(a), Some(b), Some(h)]);
    assert!(r.verdict.is_ding());
    assert_eq!(r.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
}

// ---------------------------------------------------------------- speak

fn context_of(store: &WenStore, table: &SkinSideTable, pool: &mut Pool, name: &str) -> Context {
    Context::of_telescope(&named_telescope(store, table, pool, name))
}

/// P1. Speaking in the context of 闭蕴破证: the law itself is among the
/// candidates, settled; every candidate met at least one premise; every
/// verdict is checked; nothing was committed; and the answer is a list.
#[test]
fn p1_speaking_returns_candidates_with_their_residues() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let ctx = context_of(&store, &table, &mut pool, "闭蕴破证");
    let before = (store.chain(), store.len());
    let said = speak(&mut store, &mut pool, &ctx, &limits(), &mut fuel()).unwrap();
    assert_eq!((store.chain(), store.len()), before);

    let own = item(&table, "闭蕴破证");
    assert!(said.iter().any(|c| c.law == own && c.recognition.verdict.is_ding()));
    let order: Vec<ItemAt> = laws(&store);
    let rank = |at: ItemAt| order.iter().position(|x| *x == at).expect("a law of the store");
    assert!(said.windows(2).all(|w| rank(w[0].law) <= rank(w[1].law)), "in the order of `laws`");
    for c in &said {
        assert_eq!(c.law, c.recognition.law);
        assert!(!c.recognition.matched.is_empty());
        match &c.recognition.verdict {
            Verdict::Ding(_) => assert!(c.recognition.missing.is_empty()),
            Verdict::Wei(residue) => {
                assert!(residue.law.is_some());
                assert_eq!(residue.obligations.len(), c.recognition.missing.len());
            }
            other => panic!("a search produces only 定 and 未, got {}", other.name()),
        }
        assert_eq!(c.recognition.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    }
    // Deterministic.
    let again = speak(&mut store, &mut pool, &ctx, &limits(), &mut fuel()).unwrap();
    assert_eq!(said, again);
    // Not pinned at stage 0: the number of candidates. Record it in the stage 1 report.
    println!("candidates in the context of 闭蕴破证: {}", said.len());
}

/// P2. A frontier under a named preorder; never a winner by default.
#[test]
fn p2_frontier_under_fewer_missing() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let ctx = context_of(&store, &table, &mut pool, "闭蕴破证");
    let said = speak(&mut store, &mut pool, &ctx, &limits(), &mut fuel()).unwrap();
    let front = frontier(&said, &mut |a: &Candidate, b: &Candidate| Ok(fewer_missing(a, b))).unwrap();
    assert!(!front.is_empty());
    let least = said.iter().map(|c| c.recognition.missing.len()).min().unwrap();
    assert_eq!(least, 0);
    // Exactly the candidates with the fewest missing entries, all of them, in order.
    let expected: Vec<usize> = (0..said.len()).filter(|i| said[*i].recognition.missing.len() == least).collect();
    assert_eq!(front, expected);
    let own = item(&table, "闭蕴破证");
    assert!(front.iter().any(|i| said[*i].law == own));
}

/// P3. `frontier` on its own: maximal elements of a preorder, ties kept,
/// order kept, errors passed on.
#[test]
fn p3_frontier_is_the_set_nothing_strictly_beats() {
    // "a is at least as good as b" when a divides b.
    let mut divides = |a: &u32, b: &u32| Ok(b % a == 0);
    assert_eq!(frontier(&[4, 2, 3, 6, 12, 2], &mut divides).unwrap(), [1, 2, 5]);
    assert_eq!(frontier(&[] as &[u32], &mut divides).unwrap(), [] as [usize; 0]);
    assert_eq!(frontier(&[7], &mut divides).unwrap(), [0]);
    // Incomparable elements all stay.
    assert_eq!(frontier(&[2, 3, 5], &mut divides).unwrap(), [0, 1, 2]);
    let mut failing = |_: &u32, _: &u32| Err(DongError::TooDeep);
    assert_eq!(frontier(&[1, 2], &mut failing), Err(DongError::TooDeep));
}

/// P4. "More general" is recognition between the laws' own contexts:
/// whenever 逾传 can be used, 加保逾 can (R5), witnessed by a checked 定
/// instance. This search does not find the other way round; that is silence,
/// not a proof (a total assignment for 逾传 in 加保逾's context exists:
/// a, b, b, h1, 逾反 b), so the frontier below is relative to this search
/// and its limits.
#[test]
fn p4_more_general_is_recognition_between_contexts() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let ctx = context_of(&store, &table, &mut pool, "逾传");
    let said = speak(&mut store, &mut pool, &ctx, &limits(), &mut fuel()).unwrap();
    let pick = |name: &str| {
        let at = item(&table, name);
        said.iter().find(|c| c.law == at).unwrap_or_else(|| panic!("{name} is a candidate")).clone()
    };
    let (trans, add) = (pick("逾传"), pick("加保逾"));
    assert!(trans.recognition.verdict.is_ding() && add.recognition.verdict.is_ding());
    let l = limits();
    let mut general_by = |a: &Candidate, b: &Candidate| more_general(&mut store, &mut pool, &l, &mut fuel(), a, b);
    let witness = general_by(&add, &trans).unwrap().expect("加保逾 recognised in full in 逾传's 境");
    assert!(witness.missing.is_empty() && witness.verdict.is_ding());
    assert_eq!(general_by(&trans, &add), Ok(None), "this search does not find the other way round");
    assert!(general_by(&trans, &trans).unwrap().is_some());
    assert_eq!(witness.verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    // Under this preorder, as this search reads it, 逾传 is strictly beaten
    // by 加保逾 and leaves the frontier.
    let mut general =
        |a: &Candidate, b: &Candidate| more_general(&mut store, &mut pool, &l, &mut fuel(), a, b).map(|r| r.is_some());
    let pair = [trans, add];
    assert_eq!(frontier(&pair, &mut general).unwrap(), [1]);
}
