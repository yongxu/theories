//! Tests for `shift` (`Reach::In` same-unit inlining, η-expansion of non-η-long
//! bodies) and `ablate` (premise ablation planning, `悖` certification via
//! `Store::lin`, adversarial lying counter-units, full per-entry breakdown).

mod common;

use common::*;
use daoli_wen_dong::ablate::{
    ablate_all_entries, certify_ablation_bei, plan_ablation, AblationStatus,
};
use daoli_wen_dong::shift::{
    drop_entry, drop_entry_inlining, dropped_claim, inline_same_unit_in, DropClass,
};
use daoli_wen_dong::{
    Draft, DraftBody, DongError, Pool, Refusal, ShapeError, Split, Verdict,
};
use daoli_wen_li::Level;
use daoli_wen_ti::{Body, ItemIdx, Reach, Role, Wall};

/// Fixture unit with an idle premise `hq` on a law that cites a same-unit
/// `Reach::In` `Body::Shown` helper, plus a `Body::Hidden` `Reach::In` helper
/// and a `Reach::In` inductive declaration.
const IN_HELPERS_FIXTURE: &str = r#"
(子 DONG-IN-EXTRA|"懂内扩"|"DONG-IN-EXTRA"
(内 用 透 内恒|inner_id (理) ([P : 理境] [hp : P]) : P := hp)
(出 律 藏 内冗设|inner_redundant (理)
  ([P : 理境] [Q : 理境] [hp : P] [hq : Q]) : P :=
  (内恒 P hp))
(内 用 藏 内藏恒|inner_hidden_id (理) ([P : 理境] [hp : P]) : P := hp)
(出 律 藏 用藏内|uses_hidden_in (理) ([P : 理境] [hp : P]) : P :=
  (内藏恒 P hp))
(内 体 透 内单|inner_unit 内单归|inner_unit.rec (理) () : 理境)
) ; end 子 DONG-IN-EXTRA
"#;

/// Unrelated unit used to verify cross-unit privacy for `Reach::In` items.
const OTHER_UNIT: &str = r#"
(子 DONG-OTHER|"懂他"|"DONG-OTHER"
(出 律 藏 他恒|other_id (理) ([P : 理境] [hp : P]) : P := hp)
) ; end 子 DONG-OTHER
"#;

/// Fixture law with a redundant premise `hq`.
const REDUNDANT: &str = r#"
(子 DONG-AB-R|"懂删冗"|"DONG-AB-R"
(出 律 藏 冗设|redundant_premise (理)
  ([P : 理境] [Q : 理境] [hp : P] [hq : Q]) : P := hp)
) ; end 子 DONG-AB-R
"#;

/// Fixture law whose body is NOT η-long: `Split::Maximal` sees 4 entries
/// `[P, Q, hp, hq]`, while the body binds only 2 λs (returning a function).
const NON_ETA_LONG: &str = r#"
(子 DONG-AB-ETA|"懂非η"|"DONG-AB-ETA"
(出 律 藏 常返|const_ret (理) ([P : 理境] [Q : 理境] [hp : P] [hq : Q]) : P := hp)
(出 律 藏 非η律|non_eta_law (理) ([P : 理境] [Q : 理境]) : (箭 P (箭 Q P)) :=
  (常返 P Q))
) ; end 子 DONG-AB-ETA
"#;

/// Real counterexample unit for `闭蕴破证` without `hNo` at universe 0
/// (same proof shape as `tests/verdict.rs::NEEDS_HNO_UNIT`).
const NEEDS_HNO_UNIT: &str = r#"
(子 DONG-AB-HNO|"懂缺否"|"DONG-AB-HNO"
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
) ; end 子 DONG-AB-HNO
"#;

/// Build a fresh, *uncommitted* candidate counter-unit proving `sig := body`
/// (with `role`, `reach`, `wall`, `stratum`, `univ_params`).
fn seal_candidate(
    pool: &mut Pool,
    sig: daoli_wen_dong::Tm,
    body: DraftBody,
    role: Role,
    reach: Reach,
    wall: Wall,
    stratum: u16,
    univ_params: u8,
) -> daoli_wen_ti::CandidateZi<daoli_wen_li::Xing> {
    pool.seal(&[Draft { sig, body, role, reach, wall, stratum, univ_params }]).expect("seal candidate")
}

// ------------------------------------------------------------ Reach::In inlining

#[test]
fn in_helper_same_unit_inlining_builds_checked_residual_law_and_ding() {
    let (mut store, mut table) = load_corpus_with_interior();
    admit(&mut store, &mut table, IN_HELPERS_FIXTURE);
    let mut pool = Pool::new();
    let before = (store.chain(), store.len());

    // Default `drop_entry` on 内继单 stays on the honest floor (preserving S6).
    let succ_inj = item(&table, "内继单");
    let floor = drop_entry(&mut store, &mut pool, succ_inj, Split::At(3), 2, &mut fuel()).unwrap();
    let Verdict::Wei(r_floor) = &floor.verdict else { panic!("expected floor 未") };
    assert!(r_floor.law.is_none());

    // With same-unit `Reach::In` inlining enabled, 内前 is inlined and the
    // residual law passes `WenLiLaw` through `Store::lin`.
    let inlined = drop_entry_inlining(&mut store, &mut pool, succ_inj, Split::At(3), 2, &mut fuel()).unwrap();
    assert_eq!(inlined.class, DropClass::ProofOnly);
    assert_eq!(inlined.holes.len(), 1);
    assert!(inlined.holes[0].ty.is_some());
    assert!(inlined.holes[0].hypothesis.is_some());
    let Verdict::Wei(residue) = &inlined.verdict else { panic!("expected 未 with residual law") };
    assert!(residue.law.is_some(), "inlining 内前 must allow sealing the residual law");
    let checked = inlined.verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((checked.len(), checked[0].wall, checked[0].held), (1, Wall::LI, false));

    // Unused entry on 内冗设 (which calls same-unit `内恒`) becomes `Verdict::Ding`.
    let inner_red = item(&table, "内冗设");
    let ding = drop_entry_inlining(&mut store, &mut pool, inner_red, Split::At(4), 3, &mut fuel()).unwrap();
    assert_eq!(ding.class, DropClass::Unused);
    assert!(ding.verdict.is_ding(), "expected 定 after inlining 内恒: {:?}", ding.verdict);
    let checked = ding.verdict.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((checked.len(), checked[0].wall), (1, Wall::LI));

    assert_eq!((store.chain(), store.len()), before, "inlining never mutates the store");
}

#[test]
fn in_helper_cross_unit_hidden_and_inductive_interiors_are_never_leaked() {
    let (mut store, mut table) = load_corpus_with_interior();
    admit(&mut store, &mut table, IN_HELPERS_FIXTURE);
    admit(&mut store, &mut table, OTHER_UNIT);
    let mut pool = Pool::new();
    let view = store.view();

    let inner_pred = item(&table, "内前");
    let other_face = item(&table, "他恒").face;
    let pred_tm = pool.cst(inner_pred, &[]);

    // Cross-unit call: `home` is `DONG-OTHER`, NOT `DONG-IN`. Must NOT inline!
    let untouched = inline_same_unit_in(view, &mut pool, other_face, pred_tm, &mut fuel()).unwrap();
    assert_eq!(untouched, pred_tm, "cross-unit Reach::In item must never be inlined");
    assert_eq!(
        pool.standing(view, &[untouched]),
        Err(DongError::InteriorItem(inner_pred)),
        "standing must still refuse cross-unit Reach::In citation"
    );

    // Same-unit `Body::Hidden` `Reach::In` item: must NOT be unfolded/inlined!
    let hidden_id = item(&table, "内藏恒");
    let hidden_tm = pool.cst(hidden_id, &[]);
    let untouched_hidden = inline_same_unit_in(view, &mut pool, hidden_id.face, hidden_tm, &mut fuel()).unwrap();
    assert_eq!(untouched_hidden, hidden_tm, "Body::Hidden Reach::In item must never be inlined");
    assert_eq!(
        pool.standing(view, &[untouched_hidden]),
        Err(DongError::InteriorItem(hidden_id))
    );

    // Same-unit `Reach::In` inductive declaration: must NOT be inlined!
    let inner_unit = item(&table, "内单");
    let unit_tm = pool.cst(inner_unit, &[]);
    let untouched_ind = inline_same_unit_in(view, &mut pool, inner_unit.face, unit_tm, &mut fuel()).unwrap();
    assert_eq!(untouched_ind, unit_tm, "Reach::In inductive item must never be inlined");
    assert_eq!(
        pool.standing(view, &[untouched_ind]),
        Err(DongError::InteriorItem(inner_unit))
    );
}

// ------------------------------------------------------------ non-η-long shift

#[test]
fn non_eta_long_body_eliminates_not_yet_and_checks_residual_law() {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, NON_ETA_LONG);
    let mut pool = Pool::new();
    let law = item(&table, "非η律");
    let before = (store.chain(), store.len());

    // Previously `entry 3` (`hq`) returned `NotYet("entry not bound by the body")`
    // and `entry 2` (`hp`) returned `NotYet("residual law of a body that is not η-long")`.
    for entry_idx in [2usize, 3] {
        let s = drop_entry(&mut store, &mut pool, law, Split::Maximal, entry_idx, &mut fuel()).unwrap();
        assert_eq!(s.class, DropClass::ProofOnly);
        let Verdict::Wei(residue) = &s.verdict else { panic!("expected 未 for entry {entry_idx}") };
        assert!(residue.law.is_some(), "expected checked residual law for entry {entry_idx}");
        assert!(
            !residue.obligations.iter().any(|o| matches!(o.source, daoli_wen_dong::Source::Unread(DongError::NotYet(_)))),
            "should no longer report NotYet for entry {entry_idx}"
        );
        let checked = s.verdict.recheck(&mut store, &mut fuel()).unwrap();
        assert_eq!(checked.len(), 1);
    }

    assert_eq!((store.chain(), store.len()), before);
}

// ------------------------------------------------------------ plan_ablation

#[test]
fn plan_ablation_classifies_unused_proof_only_in_statement_and_unread() {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, REDUNDANT);
    admit(
        &mut store,
        &mut table,
        r#"(子 DONG-AB-POS|"懂愿"|"DONG-AB-POS" (出 律 立 某愿|some_wish (愿) ([P : 理境] [h : P]) : P))"#,
    );
    let mut pool = Pool::new();
    let before = (store.chain(), store.len());

    // Unused entry -> Eliminable(Ding) + dropped_claim.
    let p_unused = plan_ablation(&mut store, &mut pool, item(&table, "冗设"), 3, &mut fuel()).unwrap();
    assert!(p_unused.dropped_claim.is_some());
    match p_unused.status {
        AblationStatus::Eliminable(v) => {
            assert!(v.is_ding());
            assert_eq!(v.recheck(&mut store, &mut fuel()).unwrap().len(), 1);
        }
        other => panic!("expected Eliminable, got {other:?}"),
    }

    // Proof-only entry -> HoleLeft + checked residual law + dropped_claim.
    let p_hole = plan_ablation(&mut store, &mut pool, item(&table, "闭蕴破证"), 5, &mut fuel()).unwrap();
    assert!(p_hole.dropped_claim.is_some());
    match p_hole.status {
        AblationStatus::HoleLeft { drop_class, holes, residual_law, obligations } => {
            assert_eq!(drop_class, DropClass::ProofOnly);
            assert_eq!(holes.len(), 3);
            assert!(!obligations.is_empty());
            let w = residual_law.expect("residual law should be built");
            assert!(!w.recheck(&mut store, &mut fuel()).unwrap().held);
        }
        other => panic!("expected HoleLeft, got {other:?}"),
    }

    // In-statement entry -> InStatement + no dropped_claim.
    let p_stmt = plan_ablation(&mut store, &mut pool, item(&table, "闭蕴破证"), 1, &mut fuel()).unwrap();
    assert!(p_stmt.dropped_claim.is_none());
    match p_stmt.status {
        AblationStatus::InStatement { obligations } => {
            assert_eq!(obligations.len(), 1);
        }
        other => panic!("expected InStatement, got {other:?}"),
    }

    // Posited law -> Unread + dropped_claim (since `h` is not in the statement).
    let p_unread = plan_ablation(&mut store, &mut pool, item(&table, "某愿"), 1, &mut fuel()).unwrap();
    assert!(p_unread.dropped_claim.is_some());
    assert!(matches!(p_unread.status, AblationStatus::Unread));

    assert_eq!((store.chain(), store.len()), before);
}

// ------------------------------------------------------------ certify_ablation_bei

#[test]
fn certify_ablation_bei_certifies_real_committed_and_uncommitted_counter_units() {
    let (mut store, mut table) = load_corpus();
    let mut pool = Pool::new();
    let law = item(&table, "闭蕴破证");
    let before = (store.chain(), store.len());

    // Admit a separate copy of the counterexample unit so we can test BOTH the
    // committed-unit path (via `verdict::attest_bei`) AND a fresh uncommitted
    // untrusted candidate path (via `Store::lin`).
    let (mut scratch_store, mut scratch_table) = load_corpus();
    admit(&mut scratch_store, &mut scratch_table, NEEDS_HNO_UNIT);
    let refuter_at = item(&scratch_table, "缺否设则破");
    let refuter_zi = scratch_store.view().get(refuter_at.face).unwrap();
    let refuter_meta = refuter_zi.items()[refuter_at.item.0 as usize];
    let refuter_sig = pool.graft_zi(refuter_zi, refuter_meta.sig).unwrap();
    let Body::Hidden(refuter_b) = refuter_meta.body else { panic!("expected hidden body") };
    let refuter_body = pool.graft_zi(refuter_zi, refuter_b).unwrap();
    let uncommitted_unit = seal_candidate(
        &mut pool,
        refuter_sig,
        DraftBody::Hidden(refuter_body),
        Role::Lv,
        Reach::Out,
        Wall::LI,
        0,
        0,
    );

    // 1. Fresh uncommitted candidate verified strictly against `store` (unmodified!).
    let v_uncommitted = certify_ablation_bei(
        &mut store,
        &mut pool,
        law,
        7,
        &uncommitted_unit,
        ItemIdx(0),
        &mut fuel(),
    )
    .expect("valid uncommitted counter-unit must certify 悖");
    assert_eq!(v_uncommitted.name(), "悖");
    let checked = v_uncommitted.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((checked.len(), checked[0].held, checked[0].wall), (1, false, Wall::LI));
    assert_eq!((store.chain(), store.len()), before, "store must remain untouched");

    // 2. Committed counter-unit path (routed directly through `verdict::attest_bei`).
    admit(&mut store, &mut table, NEEDS_HNO_UNIT);
    let committed_before = (store.chain(), store.len());
    let committed_at = item(&table, "缺否设则破");
    let v_committed = certify_ablation_bei(
        &mut store,
        &mut pool,
        law,
        7,
        &uncommitted_unit,
        committed_at.item,
        &mut fuel(),
    )
    .expect("valid committed counter-unit must certify 悖");
    assert_eq!(v_committed.name(), "悖");
    let checked = v_committed.recheck(&mut store, &mut fuel()).unwrap();
    assert_eq!((checked.len(), checked[0].held, checked[0].face), (1, true, committed_at.face));
    // 3. Corrupted twin (same face as committed valid counter-unit, mangled
    //    proof body) must be rejected by `Store::recheck_twin`.
    let truth_intro = global(&mut pool, &table, "真立", &[]);
    let corrupted_body = pool.lam(
        {
            let (dom, _) = pool.strip_pis(refuter_sig, 1).unwrap();
            dom[0]
        },
        truth_intro,
    );
    let corrupted_twin = seal_candidate(
        &mut pool,
        refuter_sig,
        DraftBody::Hidden(corrupted_body),
        Role::Lv,
        Reach::Out,
        Wall::LI,
        0,
        0,
    );
    assert_eq!(corrupted_twin.face_hash(), committed_at.face, "same face, different proof");
    let r = certify_ablation_bei(
        &mut store,
        &mut pool,
        law,
        7,
        &corrupted_twin,
        committed_at.item,
        &mut fuel(),
    );
    assert!(
        matches!(r, Err(DongError::Refused(Refusal::Commit(_)))),
        "corrupted twin must be rejected by recheck_twin: {r:?}"
    );
    assert_eq!((store.chain(), store.len()), committed_before);
}

#[test]
fn certify_ablation_bei_strictly_rejects_lying_and_invalid_counter_units() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let law = item(&table, "闭蕴破证");
    let tel = daoli_wen_dong::telescope(store.view(), &mut pool, law, Split::Maximal, &mut fuel()).unwrap();
    let dropped = dropped_claim(&mut pool, &tel, 7, &mut fuel()).unwrap();
    let dropped_zero = pool.inst_levels(dropped.statement, &[Level::Zero], &mut fuel()).unwrap();
    let falsum = global(&mut pool, &table, "空", &[]);
    let truth = global(&mut pool, &table, "真", &[]);
    let truth_intro = global(&mut pool, &table, "真立", &[]);
    let before = (store.chain(), store.len());

    // (a) Valid proof of `空 → 空`: true refutation, but of the WRONG claim!
    let false_to_false_sig = pool.pi(falsum, falsum);
    let false_to_false_body = {
        let h = pool.var(0);
        pool.lam(falsum, h)
    };
    let liar_wrong_claim = seal_candidate(
        &mut pool,
        false_to_false_sig,
        DraftBody::Hidden(false_to_false_body),
        Role::Lv,
        Reach::Out,
        Wall::LI,
        0,
        0,
    );
    let r = certify_ablation_bei(&mut store, &mut pool, law, 7, &liar_wrong_claim, ItemIdx(0), &mut fuel());
    assert!(
        matches!(r, Err(DongError::Refused(Refusal::Shape(ShapeError::NotOpposite)))),
        "wrong claim must be rejected: {r:?}"
    );

    // (b) Non-refutation statement: `真 : 理境`.
    let liar_not_ref = seal_candidate(
        &mut pool,
        truth,
        DraftBody::Hidden(truth_intro),
        Role::Lv,
        Reach::Out,
        Wall::LI,
        0,
        0,
    );
    let r = certify_ablation_bei(&mut store, &mut pool, law, 7, &liar_not_ref, ItemIdx(0), &mut fuel());
    assert!(
        matches!(r, Err(DongError::Refused(Refusal::Shape(ShapeError::NotARefutation)))),
        "non-refutation must be rejected: {r:?}"
    );

    // (c) Codomain is `真`, not falsum: `dropped_zero → 真`.
    let not_falsum_sig = pool.pi(dropped_zero, truth);
    let not_falsum_body = pool.lam(dropped_zero, truth_intro);
    let liar_not_falsum = seal_candidate(
        &mut pool,
        not_falsum_sig,
        DraftBody::Hidden(not_falsum_body),
        Role::Lv,
        Reach::Out,
        Wall::LI,
        0,
        0,
    );
    let r = certify_ablation_bei(&mut store, &mut pool, law, 7, &liar_not_falsum, ItemIdx(0), &mut fuel());
    assert!(
        matches!(r, Err(DongError::Refused(Refusal::Shape(ShapeError::NotFalsum)))),
        "non-falsum codomain must be rejected: {r:?}"
    );

    // (d) Ill-typed proof claiming `dropped_zero → 空 := λ h. 真立`.
    let ill_sig = pool.pi(dropped_zero, falsum);
    let ill_body = pool.lam(dropped_zero, truth_intro);
    let liar_ill_typed = seal_candidate(
        &mut pool,
        ill_sig,
        DraftBody::Hidden(ill_body),
        Role::Lv,
        Reach::Out,
        Wall::LI,
        0,
        0,
    );
    let r = certify_ablation_bei(&mut store, &mut pool, law, 7, &liar_ill_typed, ItemIdx(0), &mut fuel());
    assert!(
        matches!(r, Err(DongError::Refused(Refusal::Commit(_)))),
        "ill-typed counter-proof must be rejected: {r:?}"
    );

    // (e) Posited counter-item (`Body::Posited` under `Wall::YUAN`): no proof!
    let liar_posited = seal_candidate(
        &mut pool,
        ill_sig,
        DraftBody::Posited,
        Role::Lv,
        Reach::Out,
        Wall::YUAN,
        0,
        0,
    );
    let r = certify_ablation_bei(&mut store, &mut pool, law, 7, &liar_posited, ItemIdx(0), &mut fuel());
    assert!(
        matches!(r, Err(DongError::Refused(Refusal::NoProof(ItemIdx(0))))),
        "posited counter-item must be rejected: {r:?}"
    );

    // (f) Dropping an `InStatement` entry (`Agree`, entry 1) fails with `Escapes`.
    let r = certify_ablation_bei(&mut store, &mut pool, law, 1, &liar_wrong_claim, ItemIdx(0), &mut fuel());
    assert!(matches!(r, Err(DongError::Escapes { .. })), "InStatement entry must escape: {r:?}");

    // (g) Missing `counter_item` index fails with `NoSuchItem`.
    let r = certify_ablation_bei(&mut store, &mut pool, law, 7, &liar_wrong_claim, ItemIdx(9), &mut fuel());
    assert!(
        matches!(r, Err(DongError::Refused(Refusal::NoSuchItem(ItemIdx(9))))),
        "missing counter_item must be rejected: {r:?}"
    );

    // (h) Well-typed `Wall::YUN` `Fix` self-loop counterproof (`λ _. Fix f : 空. f`)
    //     passes `Store::lin` as an execution-only item, yet MUST be rejected as a
    //     logical `悖` verdict!
    let fix_loop = {
        let f_var = pool.var(0);
        pool.fix(falsum, f_var)
    };
    let yun_body = pool.lam(dropped_zero, fix_loop);
    let yun_counter = seal_candidate(
        &mut pool,
        ill_sig,
        DraftBody::Shown(yun_body),
        Role::Lv,
        Reach::Out,
        Wall::YUN,
        0,
        0,
    );
    assert!(
        store.lin().commit(daoli_wen_ti::Delta::Ning(yun_counter.clone()), &mut fuel()).is_ok(),
        "sanity: YUN Fix counter-unit must actually be accepted by Store::lin"
    );
    let r = certify_ablation_bei(&mut store, &mut pool, law, 7, &yun_counter, ItemIdx(0), &mut fuel());
    assert!(
        matches!(r, Err(DongError::Refused(Refusal::NoProof(ItemIdx(0))))),
        "Wall::YUN Fix counterproof must be rejected: {r:?}"
    );

    assert_eq!((store.chain(), store.len()), before, "rejections never mutate the store");
}

#[test]
fn certify_ablation_bei_rejects_wall_laundering_on_fresh_candidate() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let truth = global(&mut pool, &table, "真", &[]);
    let truth_intro = global(&mut pool, &table, "真立", &[]);
    let falsum = global(&mut pool, &table, "空", &[]);
    let sort0 = pool.sort(Level::Zero);

    // YAN-walled alias `yan_true : 理境 := 真`.
    let yan_true_unit = pool
        .seal(&[Draft {
            sig: sort0,
            body: DraftBody::Shown(truth),
            role: Role::Ti,
            reach: Reach::Out,
            wall: Wall::YAN,
            stratum: 0,
            univ_params: 0,
        }])
        .unwrap();
    store
        .commit(daoli_wen_ti::Delta::Ning(yan_true_unit.clone()), &mut fuel())
        .expect("commit yan_true");
    let yan_true = pool.cst(daoli_wen_dong::ItemAt::new(yan_true_unit.face_hash(), ItemIdx(0)), &[]);

    // Law: `(q : 真) -> (h : 空) -> yan_true -> 空`.
    // Dropping entry 1 (`h : 空`) yields `dropped_claim = Π (_ : 真), (yan_true -> 空)` (carries `Wall::YAN`!).
    let yan_true_to_f = pool.pi(yan_true, falsum);
    let l2_sig = pool.pis(&[truth, falsum], yan_true_to_f);
    let v1 = pool.var(1);
    let b1 = pool.lam(yan_true, v1);
    let b2 = pool.lam(falsum, b1);
    let l2_body = pool.lam(truth, b2);
    let l2_unit = seal_candidate(
        &mut pool,
        l2_sig,
        DraftBody::Hidden(l2_body),
        Role::Lv,
        Reach::Out,
        Wall::YAN,
        0,
        0,
    );
    store
        .commit(daoli_wen_ti::Delta::Ning(l2_unit.clone()), &mut fuel())
        .expect("commit yan law");
    let l2_at = daoli_wen_dong::ItemAt::new(l2_unit.face_hash(), ItemIdx(0));

    // Uncommitted pure `Wall::LI` proof of `(真 -> 真 -> 空) -> 空` (convertible to `dropped_claim -> 空`!).
    // Must NOT launder away `Wall::YAN`!
    let pure_dropped = pool.pis(&[truth, truth], falsum);
    let pure_refuter_sig = pool.pi(pure_dropped, falsum);
    let v0 = pool.var(0);
    let app_body = pool.apps(v0, &[truth_intro, truth_intro]);
    let pure_refuter_body = pool.lam(pure_dropped, app_body);
    let pure_launder = seal_candidate(
        &mut pool,
        pure_refuter_sig,
        DraftBody::Hidden(pure_refuter_body),
        Role::Lv,
        Reach::Out,
        Wall::LI,
        0,
        0,
    );
    let r = certify_ablation_bei(&mut store, &mut pool, l2_at, 1, &pure_launder, ItemIdx(0), &mut fuel());
    assert!(
        matches!(
            r,
            Err(DongError::Refused(Refusal::Commit(
                daoli_wen_ti::CommitError::TaintDropped {
                    inferred,
                    declared: Wall::LI,
                    ..
                }
            ))) if inferred.contains(Wall::YAN)
        ),
        "pure LI uncommitted proof must NOT launder YAN dropped_claim: {r:?}"
    );
}

// ------------------------------------------------------------ ablate_all_entries

#[test]
fn ablate_all_entries_returns_accurate_per_entry_breakdown() {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, REDUNDANT);
    let mut pool = Pool::new();

    // 闭蕴破证 (10 entries):
    // [0..=4, 8] are InStatement (data/statement entries);
    // [5, 6, 7, 9] are HoleLeft with checked residual laws.
    let closed_cert = item(&table, "闭蕴破证");
    let plans = ablate_all_entries(&mut store, &mut pool, closed_cert, &mut fuel()).unwrap();
    assert_eq!(plans.len(), 10);
    for (i, p) in plans.iter().enumerate() {
        assert_eq!((p.law, p.entry_idx), (closed_cert, i));
        match i {
            5 | 6 | 7 | 9 => {
                assert!(p.dropped_claim.is_some());
                assert!(matches!(
                    &p.status,
                    AblationStatus::HoleLeft { drop_class: DropClass::ProofOnly, residual_law: Some(_), .. }
                ));
            }
            _ => {
                assert!(p.dropped_claim.is_none());
                assert!(matches!(&p.status, AblationStatus::InStatement { .. }));
            }
        }
    }

    // 冗设 (4 entries): [P, Q] InStatement, [hp] HoleLeft, [hq] Eliminable(Ding).
    let red = item(&table, "冗设");
    let plans = ablate_all_entries(&mut store, &mut pool, red, &mut fuel()).unwrap();
    assert_eq!(plans.len(), 4);
    assert!(matches!(&plans[0].status, AblationStatus::InStatement { .. }));
    assert!(matches!(&plans[1].status, AblationStatus::InStatement { .. }));
    assert!(matches!(
        &plans[2].status,
        AblationStatus::HoleLeft { drop_class: DropClass::ProofOnly, residual_law: Some(_), .. }
    ));
    assert!(matches!(&plans[3].status, AblationStatus::Eliminable(v) if v.is_ding()));
}
