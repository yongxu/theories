//! Stage 0 gates of `verdict`: every answer other than 未 carries a witness
//! the law re-checks, a corrupted witness is refused, and re-checking never
//! changes the store.

mod common;

use common::*;
use daoli_wen_dong::pool::{Draft, DraftBody};
use daoli_wen_dong::{
    attest_bei, attest_ding, attest_que, attest_yu, is_falsum, Claim, DongError, EntryKind, ItemAt, Obligation,
    Pool, Refusal, Residue, ShapeError, Source, Telescope, Tm, Verdict, WenStore, Witness,
};
use daoli_wen_li::{Level, LiError, Rejection};
use daoli_wen_skin::SkinSideTable;
use daoli_wen_ti::{CommitError, Delta, FaceId, ItemIdx, Reach, Role, Wall};

/// A fingerprint of everything a commit would change.
fn state(store: &WenStore) -> ([u8; 32], usize, usize) {
    (store.chain(), store.len(), store.log().len())
}

/// Seal one hidden `出 律` item and wrap it as a witness (not yet checked).
fn law_witness(pool: &Pool, sig: Tm, body: Tm, wall: Wall, univ_params: u8) -> Witness {
    let draft = Draft {
        sig,
        body: DraftBody::Hidden(body),
        role: Role::Lv,
        reach: Reach::Out,
        wall,
        stratum: 0,
        univ_params,
    };
    Witness { unit: pool.seal(&[draft]).expect("seal"), item: ItemIdx(0) }
}

/// `λ Δ. L x₀ … xₙ₋₁` for a law `L` in its own context, with the arguments
/// permuted by `arg` (identity: the instance of `L` at itself).
fn self_instance(pool: &mut Pool, tel: &Telescope, arg: impl Fn(usize) -> usize) -> Tm {
    let n = tel.len();
    let levels: Vec<Level> = (0..u16::from(tel.meta.univ_params)).map(Level::Param).collect();
    let head = pool.cst(tel.at, &levels);
    let args: Vec<Tm> = (0..n).map(|e| pool.var((n - 1 - arg(e)) as u16)).collect();
    let call = pool.apps(head, &args);
    pool.lams(&tel.types(), call)
}

fn law_error(r: Result<daoli_wen_dong::Checked, Refusal>) -> LiError {
    match r {
        Err(Refusal::Commit(CommitError::Law(Rejection { error, .. }))) => error,
        other => panic!("expected the law to refuse, got {other:?}"),
    }
}

/// Two counter-witnesses for "in the context `[b : 然否]`, `b = 真然`": it does
/// not hold for every `b`, and it does not fail for every `b`.
const COUNTER_UNIT: &str = r#"
(子 DONG-T1|"懂试一"|"DONG-T1"
(出 律 藏 非皆真|not_all_true (理)
  ([h : (全 ([b : 然否]) ((@ 同 1) 然否 b 真然))]) : 空 :=
  (真异假 ((@ 同对 1) 然否 假然 真然 (h 假然))))
(出 律 藏 非皆不真|not_all_untrue (理)
  ([h : (全 ([b : 然否]) (箭 ((@ 同 1) 然否 b 真然) 空))]) : 空 :=
  (h 真然 ((@ 同反 1) 然否 真然)))
) ; end 子 DONG-T1
"#;

fn corpus_with_counters() -> (WenStore, SkinSideTable) {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, COUNTER_UNIT);
    (store, table)
}

/// V1. A derived unit on the real corpus: the instance of 闭蕴破证 at its own
/// context is admitted through the store's gates in a rehearsal, and the store
/// is bit-for-bit what it was.
#[test]
fn a_witness_is_rechecked_without_touching_the_store() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let before = state(&store);

    let body = self_instance(&mut pool, &tel, |e| e);
    let witness = law_witness(&pool, tel.signature, body, Wall::LI, 1);
    let checked = witness.recheck(&mut store, &mut fuel()).expect("the law admits the instance");
    assert_eq!((checked.face, checked.root), (witness.unit.face_hash(), witness.unit.root()));
    assert_eq!((checked.item, checked.wall, checked.stratum, checked.held), (ItemIdx(0), Wall::LI, 0, false));
    assert_eq!(state(&store), before);
    assert!(store.get(checked.face).is_none(), "the derived unit did not stay");
    // The derived unit rests on the corpus unit: it imports the law it applies.
    assert!(witness.unit.imports().iter().any(|i| (i.face, i.item) == (tel.at.face, tel.at.item)));
    // What the law vouched for is the witness's own statement: here, 闭蕴破证's signature.
    assert!(witness.states(&mut pool, tel.signature).unwrap());
    assert!(!witness.states(&mut pool, tel.conclusion).unwrap());

    let verdict = Verdict::Ding(witness.clone());
    assert_eq!((verdict.name(), verdict.is_ding()), ("定", true));
    assert_eq!(verdict.recheck(&mut store, &mut fuel()), Ok(vec![checked]));
    assert_eq!(state(&store), before);

    // Re-checking is repeatable, and bounded by the caller's budget.
    assert_eq!(witness.recheck(&mut store, &mut fuel()), Ok(checked));
    let starved = witness.recheck(&mut store, &mut daoli_wen_ti::Fuel::new(10));
    assert!(
        matches!(starved, Err(Refusal::Commit(CommitError::Budget(_)))
            | Err(Refusal::Commit(CommitError::Law(Rejection { error: LiError::Budget(_), .. })))),
        "{starved:?}"
    );
    assert_eq!(state(&store), before);
}

/// V2. Deliberately corrupted witnesses are refused: a wrong proof by the law,
/// a narrowed wall by the membrane, a missing item by the witness itself.
#[test]
fn corrupted_witnesses_are_refused() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let before = state(&store);

    // u1 and u2 swapped: `hAgree : Agree u1 u2` no longer fits `Agree u2 u1`.
    let swapped = self_instance(&mut pool, &tel, |e| match e {
        3 => 4,
        4 => 3,
        other => other,
    });
    let bad = law_witness(&pool, tel.signature, swapped, Wall::LI, 1);
    assert_eq!(law_error(bad.recheck(&mut store, &mut fuel())), LiError::TypeMismatch);
    assert_eq!(law_error(Verdict::Ding(bad).recheck(&mut store, &mut fuel()).map(|v| v[0])), LiError::TypeMismatch);

    // A proof of something else: the statement claims the conclusion outright.
    let good_body = self_instance(&mut pool, &tel, |e| e);
    let overclaim = pool.pis(&tel.types()[..9], tel.entries[9].ty);
    let bad = law_witness(&pool, overclaim, good_body, Wall::LI, 1);
    assert_eq!(law_error(bad.recheck(&mut store, &mut fuel())), LiError::TypeMismatch);

    // A statement that rests on a 验-walled law (the specimen's 验录二值样, unit
    // C2-FIREWALL-WALLED), declared as pure 理: the membrane's taint gate refuses
    // it before the law is asked. (The statement is 验录二值样's own with one
    // premise more, so that the unit has a face of its own.)
    let fw = named_telescope(&store, &table, &mut pool, "验录二值样");
    let n = fw.len();
    assert_eq!((n, fw.meta.univ_params), (0, 0));
    let mut wider = fw.types();
    wider.push(pool.prop());
    let concl = pool.lift(fw.conclusion, 1, &mut fuel()).unwrap();
    let sig = pool.pis(&wider, concl);
    let call = pool.cst(fw.at, &[]);
    let body = pool.lams(&wider, call);
    let laundered = law_witness(&pool, sig, body, Wall::LI, 0);
    assert!(matches!(
        laundered.recheck(&mut store, &mut fuel()),
        Err(Refusal::Commit(CommitError::TaintDropped { inferred, declared, .. }))
            if inferred == Wall::YAN && declared == Wall::LI
    ));
    // Declared under 验, the same unit stands, and the answer carries the wall.
    assert_eq!(pool.standing(store.view(), &[sig, body]), Ok((Wall::YAN, 0)));
    let honest = law_witness(&pool, sig, body, Wall::YAN, 0);
    let checked = honest.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((checked.wall, checked.held), (Wall::YAN, false));

    // A witness that points at no item.
    let mut nowhere = honest.clone();
    nowhere.item = ItemIdx(5);
    assert_eq!(nowhere.recheck(&mut store, &mut fuel()), Err(Refusal::NoSuchItem(ItemIdx(5))));
    assert_eq!(state(&store), before);
}

/// One 验-walled law, alone in its unit, citing the specimen 验录二值样. No unit of
/// the generated corpus has a single item, so V3 commits this one first.
const ONE_LAW_UNIT: &str = r#"
(子 DONG-YAN|"懂验"|"DONG-YAN"
(出 律 藏 引验录|cites_observed_specimen (验) () :
  (分命 ((@ 同 1) 然否 验录样 真然) ((@ 同 1) 然否 验录样 假然)) :=
  验录二值样)
) ; end 子 DONG-YAN
"#;

/// V3. A face is a unit's public statements, and the store holds one unit per
/// face. A derived unit that restates a held unit cannot be rehearsed; its
/// proofs go before the law directly and the answer says `held`, with the
/// witness's own root.
#[test]
fn a_face_the_store_holds_stands_by_the_store() {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, ONE_LAW_UNIT);
    let mut pool = Pool::new();

    // 引验录 is the only item of its unit, so its instance at its own context,
    // sealed alone, has that unit's face (and another root: another proof).
    let fw = named_telescope(&store, &table, &mut pool, "引验录");
    let body = self_instance(&mut pool, &fw, |e| e);
    let restated = law_witness(&pool, fw.signature, body, Wall::YAN, 0);
    assert_eq!(restated.unit.face_hash(), fw.at.face);
    let corpus_root = store.get(fw.at.face).unwrap().root();
    assert_ne!(restated.unit.root(), corpus_root);
    let before = state(&store);
    let checked = restated.recheck(&mut store, &mut fuel()).unwrap();
    // The receipt names the root that was checked (the witness's), not the
    // stored twin's (KERNEL-0-PLAN step 1.3; `tests/two_roots_one_face.rs`).
    assert_eq!((checked.held, checked.root, checked.wall), (true, restated.unit.root(), Wall::YAN));
    assert_eq!(state(&store), before);

    // A held face lends its standing to no other proof: the witness's own
    // proof is still put before the law.
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let body = self_instance(&mut pool, &tel, |e| e);
    let first = law_witness(&pool, tel.signature, body, Wall::LI, 1);
    assert!(!first.recheck(&mut store, &mut fuel()).unwrap().held);
    store.commit(Delta::Ning(first.unit.clone()), &mut fuel()).expect("commit for real");
    let again = first.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((again.held, again.root), (true, first.unit.root()));
    let swapped = self_instance(&mut pool, &tel, |e| match e {
        3 => 4,
        4 => 3,
        other => other,
    });
    let second = law_witness(&pool, tel.signature, swapped, Wall::LI, 1);
    assert_eq!(second.unit.face_hash(), first.unit.face_hash());
    assert_ne!(second.unit.root(), first.unit.root());
    assert_eq!(law_error(second.recheck(&mut store, &mut fuel())), LiError::TypeMismatch);
}

/// V4. 定 from a supplied item, across the law's conversion: 真异假 is stated
/// with `非`; the claim is written with the arrow unfolded.
#[test]
fn ding_is_attested_through_the_laws_conversion() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let before = state(&store);
    let falsum = global(&mut pool, &table, "空", &[]);
    let eq = true_eq_false(&mut pool, &table);
    let unfolded = pool.pi(eq, falsum); // (真然 = 假然) → 空
    let claim = Claim { statement: unfolded, univ_params: 0 };

    let verdict = attest_ding(&mut store, &mut pool, claim, item(&table, "真异假"), &mut fuel()).unwrap();
    let Verdict::Ding(witness) = &verdict else { panic!("not 定: {verdict:?}") };
    assert!(witness.states(&mut pool, unfolded).unwrap());
    assert_eq!(verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    assert!(verdict.obligations().is_empty());

    // An item that proves something else attests nothing: an error, never a verdict.
    let wrong = attest_ding(&mut store, &mut pool, claim, item(&table, "加零右"), &mut fuel());
    assert!(
        matches!(&wrong, Err(DongError::Refused(Refusal::Commit(CommitError::Law(Rejection { error, .. }))))
            if *error == LiError::TypeMismatch),
        "{wrong:?}"
    );
    // A claim that is not even a type.
    let not_a_type = Claim { statement: global(&mut pool, &table, "真立", &[]), univ_params: 0 };
    let r = attest_ding(&mut store, &mut pool, not_a_type, item(&table, "真异假"), &mut fuel());
    assert_eq!(r, Err(DongError::Law(LiError::NotASort)));
    assert_eq!(state(&store), before);
}

/// V5. 悖 and 逾 are attested from a counter-witness item; the refutation must
/// end in an empty proposition, recognised by its shape and by no name.
#[test]
fn bei_is_attested_from_a_counter_witness() {
    let (mut store, table) = load_corpus_with_interior();
    let mut pool = Pool::new();
    let before = state(&store);
    let (falsum, truth) = (item(&table, "空"), item(&table, "真"));
    assert!(is_falsum(store.view(), falsum));
    assert!(!is_falsum(store.view(), truth), "真 has a constructor");
    assert!(!is_falsum(store.view(), item(&table, "非")), "非 is a definition");
    assert!(!is_falsum(store.view(), ItemAt { face: FaceId([1; 32]), item: ItemIdx(0) }));

    let eq = true_eq_false(&mut pool, &table);
    let claim = Claim { statement: eq, univ_params: 0 };
    let refuter = item(&table, "真异假"); // : 非 (真然 = 假然)
    let verdict = attest_bei(&mut store, &mut pool, claim, falsum, refuter, &mut fuel()).unwrap();
    assert_eq!(verdict.name(), "悖");
    let Verdict::Bei { witness, yu: None } = &verdict else { panic!("not 悖: {verdict:?}") };
    let (refuted, f) = witness.refutes(store.view(), &mut pool).unwrap();
    assert_eq!((refuted, f), (eq, pool.cst(falsum, &[])));
    assert_eq!(verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 1);

    // 逾 names an excess, which must be an `出` item of the store.
    let excess = item(&table, "数加");
    let yu = attest_yu(&mut store, &mut pool, claim, falsum, refuter, excess, &mut fuel()).unwrap();
    assert_eq!(yu.name(), "逾");
    assert!(matches!(&yu, Verdict::Bei { yu: Some(e), .. } if *e == excess));
    assert!(yu.recheck(&mut store, &mut fuel()).is_ok());
    // An `内` item (the test unit `INTERIOR_UNIT`; the corpus has none) is no excess.
    let inner = item(&table, "内然真");
    assert_eq!(
        attest_yu(&mut store, &mut pool, claim, falsum, refuter, inner, &mut fuel()),
        Err(DongError::UnknownItem(inner))
    );
    let Verdict::Bei { witness, .. } = yu else { unreachable!() };
    let forged = Verdict::Bei { witness, yu: Some(inner) };
    assert_eq!(forged.recheck(&mut store, &mut fuel()), Err(Refusal::Shape(ShapeError::NoExcess)));

    // "Refuting" into 真 refutes nothing.
    assert_eq!(
        attest_bei(&mut store, &mut pool, claim, truth, refuter, &mut fuel()),
        Err(DongError::NotFalsum(truth))
    );
    // A refuter that does not refute this claim.
    let other = Claim { statement: global(&mut pool, &table, "真", &[]), univ_params: 0 };
    assert!(matches!(
        attest_bei(&mut store, &mut pool, other, falsum, refuter, &mut fuel()),
        Err(DongError::Refused(Refusal::Commit(CommitError::Law(_))))
    ));
    // Forged 悖: law-checked witnesses whose statements are not refutations.
    // (a) `Π (m : 数), m + 0 = m` ends in an equation, not in an empty proposition.
    let add_zero = named_telescope(&store, &table, &mut pool, "加零右");
    let settled = |store: &mut WenStore, pool: &mut Pool, statement: Tm, by: ItemAt| {
        match attest_ding(store, pool, Claim { statement, univ_params: 0 }, by, &mut fuel()).unwrap() {
            Verdict::Ding(w) => w,
            other => panic!("not 定: {other:?}"),
        }
    };
    let witness = settled(&mut store, &mut pool, add_zero.signature, add_zero.at);
    let forged = Verdict::Bei { witness, yu: None };
    assert_eq!(forged.recheck(&mut store, &mut fuel()), Err(Refusal::Shape(ShapeError::NotFalsum)));
    // (b) `非 (真然 = 假然)` is convertible to a refutation but is not stated as one:
    // the form is read from the statement as written, not up to conversion.
    let tnf = named_telescope(&store, &table, &mut pool, "真异假");
    let witness = settled(&mut store, &mut pool, tnf.signature, refuter);
    let forged = Verdict::Bei { witness, yu: None };
    assert_eq!(forged.recheck(&mut store, &mut fuel()), Err(Refusal::Shape(ShapeError::NotARefutation)));
    assert_eq!(state(&store), before);
}

/// V6. 缺 is attested from two counter-witnesses: in `[b : 然否]`, `b = 真然`
/// neither holds everywhere nor fails everywhere. The two halves must oppose
/// each other over the stated context.
#[test]
fn que_is_attested_from_two_counter_witnesses() {
    let (mut store, table) = corpus_with_counters();
    let mut pool = Pool::new();
    let before = state(&store);
    let falsum = item(&table, "空");
    let boolean = global(&mut pool, &table, "然否", &[]);
    let ctx = [boolean];
    let (b, yes) = (pool.var(0), global(&mut pool, &table, "真然", &[]));
    let eq = global(&mut pool, &table, "同", &[Level::one()]);
    let claim = pool.apps(eq, &[boolean, b, yes]); // b = 真然, in [b : 然否]
    let (fails, holds) = (item(&table, "非皆真"), item(&table, "非皆不真"));

    let verdict = attest_que(&mut store, &mut pool, &ctx, claim, 0, falsum, fails, holds, &mut fuel()).unwrap();
    assert_eq!(verdict.name(), "缺");
    assert_eq!(verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 2);
    let Verdict::Que { ctx_len: 1, fails: w_fails, holds: w_holds } = verdict.clone() else {
        panic!("not 缺: {verdict:?}")
    };
    // The first half refutes "for every b, b = 真然".
    let (all, _) = w_fails.refutes(store.view(), &mut pool).unwrap();
    assert_eq!(all, pool.pis(&ctx, claim));

    // The halves swapped: each is still a checked refutation, but of the wrong things.
    let swapped = Verdict::Que { ctx_len: 1, fails: w_holds.clone(), holds: w_fails.clone() };
    assert_eq!(swapped.recheck(&mut store, &mut fuel()), Err(Refusal::Shape(ShapeError::NotOpposite)));
    // One half used twice: no opposition.
    let twice = Verdict::Que { ctx_len: 1, fails: w_fails.clone(), holds: w_fails.clone() };
    assert_eq!(twice.recheck(&mut store, &mut fuel()), Err(Refusal::Shape(ShapeError::NotOpposite)));
    // A context longer than the claim has binders.
    let long = Verdict::Que { ctx_len: 2, fails: w_fails, holds: w_holds };
    assert_eq!(long.recheck(&mut store, &mut fuel()), Err(Refusal::Shape(ShapeError::ContextTooLong)));

    // The counter-witnesses the other way round are refused by the law at attestation.
    let wrong = attest_que(&mut store, &mut pool, &ctx, claim, 0, falsum, holds, fails, &mut fuel());
    assert!(matches!(wrong, Err(DongError::Refused(Refusal::Commit(CommitError::Law(_))))), "{wrong:?}");
    assert_eq!(state(&store), before);
}

/// V7. 未 is the only answer without a witness: it lists what is owed, and
/// says so by name.
#[test]
fn wei_carries_obligations_and_no_claim() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let owed = Obligation {
        ty: tel.entries[9].ty,
        kind: EntryKind::Hypothesis,
        source: Source::MissingEntry { law: tel.at, entry: 9 },
        name: Some("hClosed".into()),
    };
    let open = Verdict::Wei(Residue { obligations: vec![owed.clone()], law: None });
    assert_eq!((open.name(), open.is_ding()), ("未", false));
    assert_eq!(open.obligations(), [owed.clone()]);
    assert_eq!(open.recheck(&mut store, &mut fuel()), Ok(vec![]), "nothing is claimed, nothing is checked");

    // With a residual law attached, that law is checked like any witness…
    let body = self_instance(&mut pool, &tel, |e| e);
    let law = law_witness(&pool, tel.signature, body, Wall::LI, 1);
    let with_law = Verdict::Wei(Residue { obligations: vec![owed.clone()], law: Some(law) });
    assert_eq!(with_law.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
    // …and a corrupted one is refused.
    let swapped = self_instance(&mut pool, &tel, |e| if e == 3 { 4 } else if e == 4 { 3 } else { e });
    let bad = law_witness(&pool, tel.signature, swapped, Wall::LI, 1);
    let with_bad = Verdict::Wei(Residue { obligations: vec![owed], law: Some(bad) });
    assert!(matches!(with_bad.recheck(&mut store, &mut fuel()), Err(Refusal::Commit(CommitError::Law(_)))));
}

/// A counterexample to 闭蕴破证 without its premise `hNo`, at universe 0:
/// over 然否 with everything trivially true, the first conjunct of the
/// conclusion would give `真 → 空`.
const NEEDS_HNO_UNIT: &str = r#"
(子 DONG-T2|"懂试二"|"DONG-T2"
(出 律 藏 缺否设则破|closed_cert_needs_hNo (理)
  ([h : (全 ([U : (型 零)] [Agree : (箭 U U 理境)] [PropU : (箭 U 理境)]
             [u1 : U] [u2 : U]
             [hAgree : (Agree u1 u2)] [hYes : (PropU u1)]
             [cert : (箭 U 理境)] [hClosed : ((@ 闭 零) U Agree cert)])
        (合 (箭 (全 ([w : U]) (箭 (cert w) (PropU w))) (非 (cert u1)))
            (合 (箭 (全 ([w : U]) (箭 (PropU w) (cert w))) (cert u2))
                (非 (合 (全 ([w : U]) (箭 (PropU w) (cert w)))
                        (全 ([w : U]) (箭 (cert w) (PropU w))))))))]) : 空 :=
  ((合左
      (箭 (全 ([w : 然否]) (箭 真 真)) (非 真))
      (合 (箭 (全 ([w : 然否]) (箭 真 真)) 真)
          (非 (合 (全 ([w : 然否]) (箭 真 真)) (全 ([w : 然否]) (箭 真 真)))))
      (h 然否 (函 ([_ : 然否] [_ : 然否]) 真) (函 ([_ : 然否]) 真) 真然 真然 真立 真立
         (函 ([_ : 然否]) 真)
         (函 ([x : 然否] [hx : 真] [y : 然否] [hxy : 真]) 真立)))
    (函 ([w : 然否] [hw : 真]) hw)
    真立))
) ; end 子 DONG-T2
"#;

/// V8. "This premise cannot be dropped" is 悖 for the law without it, and it
/// takes a counterexample that meets every other premise. Here: 闭蕴破证
/// without `hNo`, refuted at universe 0 by an item the law checks.
#[test]
fn a_counterexample_shows_a_premise_cannot_simply_be_deleted() {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, NEEDS_HNO_UNIT);
    let mut pool = Pool::new();
    let tel = named_telescope(&store, &table, &mut pool, "闭蕴破证");
    let mut f = fuel();
    // The statement without hNo (entry 7): nothing after it mentions it.
    let (doms, concl) = statement_without(&mut pool, &tel, 7);
    let without = pool.pis(&doms, concl);
    assert_eq!(pool.free_bound(without), 0);
    let at_zero = pool.inst_levels(without, &[Level::Zero], &mut f).unwrap();
    let claim = Claim { statement: at_zero, univ_params: 0 };

    let before = state(&store);
    let refuter = item(&table, "缺否设则破");
    let verdict = attest_bei(&mut store, &mut pool, claim, item(&table, "空"), refuter, &mut fuel()).unwrap();
    assert_eq!(verdict.name(), "悖");
    let Verdict::Bei { witness, .. } = &verdict else { unreachable!() };
    assert_eq!(witness.refutes(store.view(), &mut pool).unwrap().0, at_zero);
    // The bridge restates the counterexample's own signature, so its face is
    // the counterexample unit's: checked by the law, standing by the store.
    let checked = verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert!(checked[0].held);
    assert_eq!(checked[0].face, refuter.face);
    assert_eq!(state(&store), before);

    // The law itself, with hNo, is of course not refuted by this item.
    let whole = pool.inst_levels(tel.signature, &[Level::Zero], &mut f).unwrap();
    let r = attest_bei(&mut store, &mut pool, Claim { statement: whole, univ_params: 0 }, item(&table, "空"), refuter, &mut fuel());
    assert!(matches!(r, Err(DongError::Refused(Refusal::Commit(CommitError::Law(_))))), "{r:?}");
}
