//! Tests for `daoli_wen_dong::probe_split` (the missing half of 说):
//! 1. Kernel-checked fiber split (`缺`) from two untrusted opposing witness units.
//! 2. Coarsest separating probe (`验路`), always tagged `Wall::YAN`.
//! 3. Exact finite-set belief filtering (`明示零 / 明示一 → 现在选`) & deadline alerts.
//! 4. Three-layer Pareto frontier & explicit `愿` stance selector.

mod common;

use std::collections::{BTreeMap, BTreeSet};

use common::*;
use daoli_wen_dong::pool::{Draft, DraftBody};
use daoli_wen_dong::{
    certify_fiber_split_que, compare_history_vs_memoryless, evaluate_deadline,
    extract_coarsest_probe, extract_probe_frontier, obs_fiber, select_with_yuan_stance,
    step_belief, three_layer_frontier, wall_purity_rank, BeliefState, BeliefTransition,
    DeadlineAlert, DeadlineSpec, DongError, FrontierEntry, Pool, ProbeFrontier, Refusal,
    ShapeError, StanceError, StancePreference, Tm, Verdict, WenStore, WorldTrace, YuanStance,
};
use daoli_wen_li::{Level, LiError, Rejection, Xing};
use daoli_wen_ti::{CandidateZi, CommitError, Delta, ItemIdx, Reach, Role, Wall};

fn store_fingerprint(store: &WenStore) -> ([u8; 32], usize, usize) {
    (store.chain(), store.len(), store.log().len())
}

fn seal_law(pool: &Pool, sig: Tm, body: Tm, wall: Wall, univ_params: u8) -> CandidateZi<Xing> {
    pool.seal(&[Draft {
        sig,
        body: DraftBody::Hidden(body),
        role: Role::Lv,
        reach: Reach::Out,
        wall,
        stratum: 0,
        univ_params,
    }])
    .expect("seal draft")
}

/// Two committed opposing witnesses for `[b : 然否] ⊢ b = 真然` (used as bodies
/// inside fresh untrusted `CandidateZi` units).
const SPLIT_COUNTERS: &str = r#"
(子 SHUO-SPLIT-T|"说裂试"|"SHUO-SPLIT-T"
(出 律 藏 非皆真二|not_all_true_2 (理)
  ([h : (全 ([b : 然否]) ((@ 同 1) 然否 b 真然))]) : 空 :=
  (真异假 ((@ 同对 1) 然否 假然 真然 (h 假然))))
(出 律 藏 非皆不真二|not_all_untrue_2 (理)
  ([h : (全 ([b : 然否]) (箭 ((@ 同 1) 然否 b 真然) 空))]) : 空 :=
  (h 真然 ((@ 同反 1) 然否 真然)))
(出 律 藏 证真一|prove_true_1 (理)
  ([_ : (全 ([b : 然否]) ((@ 同 1) 然否 b 真然))]) : 真 :=
  真立)
(出 律 藏 证真二|prove_true_2 (理)
  ([_ : (全 ([b : 然否]) (箭 ((@ 同 1) 然否 b 真然) 真))]) : 真 :=
  真立)
) ; end 子 SHUO-SPLIT-T
"#;

// ------------------------------------------------------------------ 1. 缺

#[test]
fn certify_fiber_split_que_accepts_genuine_opposing_untrusted_units() {
    let (mut store, mut table) = load_corpus();
    admit(&mut store, &mut table, SPLIT_COUNTERS);
    let mut pool = Pool::new();
    let before = store_fingerprint(&store);

    let falsum_at = item(&table, "空");
    let falsum = pool.cst(falsum_at, &[]);
    let boolean = global(&mut pool, &table, "然否", &[]);
    let eq = global(&mut pool, &table, "同", &[Level::one()]);
    let yes = global(&mut pool, &table, "真然", &[]);
    let no = global(&mut pool, &table, "假然", &[]);
    let b = pool.var(0);
    let inner = pool.apps(eq, &[boolean, b, yes]); // b = 真然
    let claim = pool.pis(&[boolean], inner); // Π b : 然否, b = 真然
    let not_inner = pool.pi(inner, falsum);
    let all_not = pool.pis(&[boolean], not_inner); // Π b : 然否, (b = 真然 → 空)

    let sig_fails = pool.pi(claim, falsum);
    let sig_holds = pool.pi(all_not, falsum);

    // Build fresh untrusted CandidateZi units (NOT committed to store!).
    let body_fails = pool.cst(item(&table, "非皆真二"), &[]);
    let body_holds = pool.cst(item(&table, "非皆不真二"), &[]);
    let neg_unit = seal_law(&pool, sig_fails, body_fails, Wall::LI, 0);
    let pos_unit = seal_law(&pool, sig_holds, body_holds, Wall::LI, 0);
    assert!(store.get(neg_unit.face_hash()).is_none());
    assert!(store.get(pos_unit.face_hash()).is_none());

    let verdict = certify_fiber_split_que(
        &mut store,
        &mut pool,
        claim,
        1,
        &pos_unit,
        ItemIdx(0),
        &neg_unit,
        ItemIdx(0),
        &mut fuel(),
    )
    .expect("genuine fiber split must pass");
    assert_eq!(verdict.name(), "缺");
    assert!(matches!(verdict, Verdict::Que { ctx_len: 1, .. }));
    assert_eq!(verdict.recheck(&mut store, &mut fuel()).unwrap().len(), 2);
    assert_eq!(store_fingerprint(&store), before, "rehearsal must not mutate store");

    // Swapped halves are strictly rejected.
    let swapped = certify_fiber_split_que(
        &mut store,
        &mut pool,
        claim,
        1,
        &neg_unit,
        ItemIdx(0),
        &pos_unit,
        ItemIdx(0),
        &mut fuel(),
    );
    assert_eq!(swapped, Err(DongError::Refused(Refusal::Shape(ShapeError::NotOpposite))));

    // Duplicate half is strictly rejected.
    let dup = certify_fiber_split_que(
        &mut store,
        &mut pool,
        claim,
        1,
        &pos_unit,
        ItemIdx(0),
        &pos_unit,
        ItemIdx(0),
        &mut fuel(),
    );
    assert_eq!(dup, Err(DongError::Refused(Refusal::Shape(ShapeError::NotOpposite))));

    // Wrong claim (valid pair for `b = 真然`, asked about `b = 假然`) is rejected.
    let other_inner = pool.apps(eq, &[boolean, b, no]);
    let other_claim = pool.pis(&[boolean], other_inner);
    let off_claim = certify_fiber_split_que(
        &mut store,
        &mut pool,
        other_claim,
        1,
        &pos_unit,
        ItemIdx(0),
        &neg_unit,
        ItemIdx(0),
        &mut fuel(),
    );
    assert_eq!(off_claim, Err(DongError::Refused(Refusal::Shape(ShapeError::NotOpposite))));

    // context_len longer than leading Π binders is rejected.
    let too_long = certify_fiber_split_que(
        &mut store,
        &mut pool,
        claim,
        2,
        &pos_unit,
        ItemIdx(0),
        &neg_unit,
        ItemIdx(0),
        &mut fuel(),
    );
    assert_eq!(too_long, Err(DongError::Refused(Refusal::Shape(ShapeError::ContextTooLong))));

    // Missing item index is rejected.
    let no_item = certify_fiber_split_que(
        &mut store,
        &mut pool,
        claim,
        1,
        &pos_unit,
        ItemIdx(3),
        &neg_unit,
        ItemIdx(0),
        &mut fuel(),
    );
    assert_eq!(no_item, Err(DongError::Refused(Refusal::NoSuchItem(ItemIdx(3)))));

    // Proof ending in 真 (not empty inductive falsum) is rejected.
    let truth = global(&mut pool, &table, "真", &[]);
    let sig_t_fails = pool.pi(claim, truth);
    let inner_to_truth = pool.pi(inner, truth);
    let all_to_truth = pool.pis(&[boolean], inner_to_truth);
    let sig_t_holds = pool.pi(all_to_truth, truth);
    let body_t_fails = pool.cst(item(&table, "证真一"), &[]);
    let body_t_holds = pool.cst(item(&table, "证真二"), &[]);
    let t_neg = seal_law(&pool, sig_t_fails, body_t_fails, Wall::LI, 0);
    let t_pos = seal_law(&pool, sig_t_holds, body_t_holds, Wall::LI, 0);
    let not_falsum = certify_fiber_split_que(
        &mut store,
        &mut pool,
        claim,
        1,
        &t_pos,
        ItemIdx(0),
        &t_neg,
        ItemIdx(0),
        &mut fuel(),
    );
    assert_eq!(not_falsum, Err(DongError::Refused(Refusal::Shape(ShapeError::NotFalsum))));

    // Corrupted proof body (swapped prover bodies) is rejected by WenLiLaw.
    let bogus_neg = seal_law(&pool, sig_fails, body_holds, Wall::LI, 0);
    let bogus = certify_fiber_split_que(
        &mut store,
        &mut pool,
        claim,
        1,
        &pos_unit,
        ItemIdx(0),
        &bogus_neg,
        ItemIdx(0),
        &mut fuel(),
    );
    assert!(matches!(
        bogus,
        Err(DongError::Refused(Refusal::Commit(CommitError::Law(Rejection {
            error: LiError::TypeMismatch,
            ..
        }))))
    ));

    // Wall laundering (citing a 验 specimen while declaring Wall::LI) is refused.
    let fw = named_telescope(&store, &table, &mut pool, "验录二值样");
    let prop = pool.prop();
    let fw_cst = pool.cst(fw.at, &[]);
    let yan_sig = pool.pi(prop, fw.conclusion);
    let yan_body = pool.lam(prop, fw_cst);
    let laundered = seal_law(&pool, yan_sig, yan_body, Wall::LI, 0);
    let taint_err = certify_fiber_split_que(
        &mut store,
        &mut pool,
        claim,
        1,
        &pos_unit,
        ItemIdx(0),
        &laundered,
        ItemIdx(0),
        &mut fuel(),
    );
    assert!(matches!(
        taint_err,
        Err(DongError::Refused(Refusal::Commit(CommitError::TaintDropped {
            inferred,
            declared,
            ..
        }))) if inferred == Wall::YAN && declared == Wall::LI
    ));

    // Even when a valid face IS committed to store, a twin with a corrupted
    // proof body is still rejected (recheck_twin checks the candidate's nodes).
    let neg_face = neg_unit.face_hash();
    store.commit(Delta::Ning(neg_unit.clone()), &mut fuel()).expect("commit valid neg");
    assert!(store.get(neg_face).is_some());
    let bad_twin = seal_law(&pool, sig_fails, body_holds, Wall::LI, 0);
    assert_eq!(bad_twin.face_hash(), neg_face);
    assert_ne!(bad_twin.root(), neg_unit.root());
    let twin_err = certify_fiber_split_que(
        &mut store,
        &mut pool,
        claim,
        1,
        &pos_unit,
        ItemIdx(0),
        &bad_twin,
        ItemIdx(0),
        &mut fuel(),
    );
    assert!(matches!(
        twin_err,
        Err(DongError::Refused(Refusal::Commit(CommitError::Law(Rejection {
            error: LiError::TypeMismatch,
            ..
        }))))
    ));
}

// ------------------------------------------------------------------ 2. 验路

fn world(id: &str, window: &[&str], features: &[(&str, &str)], safe: bool) -> WorldTrace {
    WorldTrace {
        id: id.into(),
        window_obs: window.iter().map(|s| (*s).into()).collect(),
        features: features.iter().map(|(k, v)| ((*k).into(), (*v).into())).collect(),
        safe,
    }
}

#[test]
fn extract_coarsest_probe_respects_window_outcome_and_yan_wall() {
    let w1 = world("safe", &["obs=now"], &[("same", "x"), ("floor_le_init", "true")], true);
    let w2 = world("unsafe", &["obs=now"], &[("same", "x"), ("floor_le_init", "false")], false);
    let w3 = world("also_safe", &["obs=now"], &[("same", "x"), ("floor_le_init", "false")], true);
    let w4 = world("other_win", &["obs=later"], &[("floor_le_init", "false")], false);
    let w5 = world("identical", &["obs=now"], &[("same", "x"), ("floor_le_init", "true")], false);

    let probe = extract_coarsest_probe(&w1, &w2).expect("must find distinguishing feature");
    assert_eq!(probe.feature_name, "floor_le_init");
    assert_eq!((probe.value_a.as_str(), probe.value_b.as_str()), ("true", "false"));
    assert_eq!(probe.wall, Wall::YAN);
    assert!(probe.distinguishes_all_opposite_pairs);

    assert!(extract_coarsest_probe(&w1, &w3).is_none(), "same safe outcome -> None");
    assert!(extract_coarsest_probe(&w1, &w4).is_none(), "different window_obs -> None");
    assert!(extract_coarsest_probe(&w1, &w5).is_none(), "no differing feature -> None");
}

#[test]
fn extract_probe_frontier_picks_coarsest_and_reports_xor_honestly() {
    // Vessel (器) example: binary `floor_le_init` (2 values) is strictly coarser
    // than numeric `init_reserve` (4 values).
    let vessel = vec![
        world("r0", &["floor=1"], &[("init_reserve", "0"), ("floor_le_init", "false")], false),
        world("r1", &["floor=1"], &[("init_reserve", "1"), ("floor_le_init", "true")], true),
        world("r2", &["floor=1"], &[("init_reserve", "2"), ("floor_le_init", "true")], true),
        world("r3", &["floor=1"], &[("init_reserve", "3"), ("floor_le_init", "true")], true),
    ];
    match extract_probe_frontier(&vessel) {
        ProbeFrontier::SingleFeature(probes) => {
            assert_eq!(probes.len(), 1);
            assert_eq!(probes[0].feature_name, "floor_le_init");
            assert_eq!(probes[0].wall, Wall::YAN);
            assert!(probes[0].distinguishes_all_opposite_pairs);
        }
        other => panic!("expected SingleFeature, got {other:?}"),
    }

    // Two equally coarse separating features both stay on the frontier (no default winner).
    let tied = vec![
        world("a", &["w"], &[("p", "0"), ("q", "yes")], false),
        world("b", &["w"], &[("p", "1"), ("q", "no")], true),
    ];
    match extract_probe_frontier(&tied) {
        ProbeFrontier::SingleFeature(probes) => {
            let names: Vec<&str> = probes.iter().map(|p| p.feature_name.as_str()).collect();
            assert_eq!(names, vec!["p", "q"]);
            assert!(probes.iter().all(|p| p.wall == Wall::YAN && p.distinguishes_all_opposite_pairs));
        }
        other => panic!("expected tied SingleFeature, got {other:?}"),
    }

    // XOR: neither `a` nor `b` alone separates all opposite pairs.
    let xor = vec![
        world("00", &["w"], &[("a", "0"), ("b", "0")], false),
        world("01", &["w"], &[("a", "0"), ("b", "1")], true),
        world("10", &["w"], &[("a", "1"), ("b", "0")], true),
        world("11", &["w"], &[("a", "1"), ("b", "1")], false),
    ];
    match extract_probe_frontier(&xor) {
        ProbeFrontier::NoSingleFeatureSuffices { unseparated_pairs, partial_probes } => {
            assert_eq!(unseparated_pairs, 2);
            assert_eq!(partial_probes.len(), 2);
            assert!(partial_probes
                .iter()
                .all(|p| p.wall == Wall::YAN && !p.distinguishes_all_opposite_pairs));
        }
        other => panic!("expected NoSingleFeatureSuffices, got {other:?}"),
    }

    // Degenerate / mismatched fibers.
    assert_eq!(extract_probe_frontier(&vessel[..1]), ProbeFrontier::NoSplit);
    assert_eq!(extract_probe_frontier(&vessel[1..]), ProbeFrontier::NoSplit);
    let mismatched = vec![
        world("x", &["w1"], &[("a", "0")], false),
        world("y", &["w2"], &[("a", "1")], true),
    ];
    assert_eq!(extract_probe_frontier(&mismatched), ProbeFrontier::WindowMismatch);
}

// ------------------------------------------------------------------ 3. 信念与期限

/// The 4-state (+ start) "明示零 / 明示一 → 现在选" scenario from `ONE-WEN.zh.md:203`:
/// - State 0 (obs 0): start
/// - State 1 (obs 1): 明示零 -> State 3 (obs 3): 现在选 (action 0 safe)
/// - State 2 (obs 2): 明示一 -> State 4 (obs 3): 现在选 (action 1 safe)
fn signal_choice_system() -> BeliefTransition {
    BeliefTransition {
        transitions: vec![(0, 0, 1), (0, 0, 2), (1, 0, 3), (2, 0, 4)],
        obs_of: BTreeMap::from([(0, 0), (1, 1), (2, 2), (3, 3), (4, 3)]),
    }
}

#[test]
fn belief_filtering_and_history_vs_memoryless_four_state_scenario() {
    let sys = signal_choice_system();
    let init = BeliefState { possible: BTreeSet::from([0]) };

    let b1 = step_belief(&sys, &init, 0, 1);
    assert_eq!(b1.possible, BTreeSet::from([1]));
    let b2 = step_belief(&sys, &b1, 0, 3);
    assert_eq!(b2.possible, BTreeSet::from([3]));
    assert_eq!(obs_fiber(&sys, 3).possible, BTreeSet::from([3, 4]));

    // Branch 0: choosing action 0 is safe only in state 3.
    let cmp0 = compare_history_vs_memoryless(&sys, &init, &[0, 0], &[1, 3], &BTreeSet::from([3]));
    assert_eq!(cmp0.belief_trace.len(), 3);
    assert_eq!(cmp0.belief_trace[0].possible, BTreeSet::from([0]));
    assert_eq!(cmp0.belief_trace[1].possible, BTreeSet::from([1]));
    assert_eq!(cmp0.belief_trace[2].possible, BTreeSet::from([3]));
    assert_eq!(cmp0.memoryless_fiber.possible, BTreeSet::from([3, 4]));
    assert!(!cmp0.belief_empty);
    assert!(cmp0.history_safe);
    assert!(!cmp0.memoryless_safe);
    assert!(cmp0.history_strictly_better);

    // Branch 1: choosing action 1 is safe only in state 4.
    let cmp1 = compare_history_vs_memoryless(&sys, &init, &[0, 0], &[2, 3], &BTreeSet::from([4]));
    assert_eq!(cmp1.belief_final.possible, BTreeSet::from([4]));
    assert!(cmp1.history_safe);
    assert!(!cmp1.memoryless_safe);
    assert!(cmp1.history_strictly_better);

    // Impossible trace yields empty belief (never vacuously safe).
    let impossible = compare_history_vs_memoryless(&sys, &init, &[0, 0], &[1, 99], &BTreeSet::from([3]));
    assert!(impossible.belief_empty);
    assert!(!impossible.history_safe);
    assert!(!impossible.history_strictly_better);

    // Empty observation sequence does not falsely claim history_strictly_better.
    let empty_seq = compare_history_vs_memoryless(&sys, &init, &[], &[], &BTreeSet::from([0]));
    assert!(empty_seq.history_safe);
    assert!(!empty_seq.history_strictly_better);
}

#[test]
fn deadline_alerts_never_guess_undeclared_deadline() {
    let vessel_deadline = DeadlineSpec::Declared { last_safe_step: 0, irreversible_action: 1 };
    assert_eq!(evaluate_deadline(&vessel_deadline, 0), DeadlineAlert::MustAskBefore(0));
    assert_eq!(evaluate_deadline(&vessel_deadline, 1), DeadlineAlert::Missed(0));

    let later = DeadlineSpec::Declared { last_safe_step: 3, irreversible_action: 9 };
    assert_eq!(evaluate_deadline(&later, 2), DeadlineAlert::MustAskBefore(3));
    assert_eq!(evaluate_deadline(&later, 3), DeadlineAlert::MustAskBefore(3));
    assert_eq!(evaluate_deadline(&later, 4), DeadlineAlert::Missed(3));

    for step in [0, 1, 5, 100] {
        assert_eq!(evaluate_deadline(&DeadlineSpec::Undeclared, step), DeadlineAlert::Undeclared);
    }
}

// ------------------------------------------------------------------ 4. 前沿与愿

#[test]
fn certify_fiber_split_que_rejects_posited_and_yun_fix_witnesses() {
    let (mut store, table) = load_corpus();
    let mut pool = Pool::new();
    let falsum = global(&mut pool, &table, "空", &[]);
    let truth = global(&mut pool, &table, "真", &[]);
    let sig_fails = pool.pi(truth, falsum);
    let sig_holds = pool.pi(sig_fails, falsum);

    // 1) Two well-typed `Body::Posited` witnesses under `Wall::YUAN` MUST be rejected!
    let pos_posited = pool
        .seal(&[Draft {
            sig: sig_holds,
            body: DraftBody::Posited,
            role: Role::Lv,
            reach: Reach::Out,
            wall: Wall::YUAN,
            stratum: 0,
            univ_params: 0,
        }])
        .unwrap();
    let neg_posited = pool
        .seal(&[Draft {
            sig: sig_fails,
            body: DraftBody::Posited,
            role: Role::Lv,
            reach: Reach::Out,
            wall: Wall::YUAN,
            stratum: 0,
            univ_params: 0,
        }])
        .unwrap();
    assert!(
        store.lin().commit(Delta::Ning(pos_posited.clone()), &mut fuel()).is_ok()
            && store.lin().commit(Delta::Ning(neg_posited.clone()), &mut fuel()).is_ok(),
        "sanity: posited YUAN units are well-typed under Store::lin"
    );
    let r_posited = certify_fiber_split_que(
        &mut store,
        &mut pool,
        truth,
        0,
        &pos_posited,
        ItemIdx(0),
        &neg_posited,
        ItemIdx(0),
        &mut fuel(),
    );
    assert!(
        matches!(r_posited, Err(DongError::Refused(Refusal::NoProof(ItemIdx(0))))),
        "posited witnesses must never certify 缺: {r_posited:?}"
    );

    // 2) Two well-typed `Wall::YUN` `Fix` self-loop witnesses MUST be rejected!
    let v0 = pool.var(0);
    let fix_loop = pool.fix(falsum, v0);
    let pos_yun_body = pool.lam(sig_fails, fix_loop);
    let pos_yun = pool
        .seal(&[Draft {
            sig: sig_holds,
            body: DraftBody::Shown(pos_yun_body),
            role: Role::Lv,
            reach: Reach::Out,
            wall: Wall::YUN,
            stratum: 0,
            univ_params: 0,
        }])
        .unwrap();
    let neg_yun_body = pool.lam(truth, fix_loop);
    let neg_yun = pool
        .seal(&[Draft {
            sig: sig_fails,
            body: DraftBody::Shown(neg_yun_body),
            role: Role::Lv,
            reach: Reach::Out,
            wall: Wall::YUN,
            stratum: 0,
            univ_params: 0,
        }])
        .unwrap();
    assert!(
        store.lin().commit(Delta::Ning(pos_yun.clone()), &mut fuel()).is_ok()
            && store.lin().commit(Delta::Ning(neg_yun.clone()), &mut fuel()).is_ok(),
        "sanity: YUN Fix units are accepted by Store::lin"
    );
    let r_yun = certify_fiber_split_que(
        &mut store,
        &mut pool,
        truth,
        0,
        &pos_yun,
        ItemIdx(0),
        &neg_yun,
        ItemIdx(0),
        &mut fuel(),
    );
    assert!(
        matches!(r_yun, Err(DongError::Refused(Refusal::NoProof(ItemIdx(0))))),
        "Wall::YUN Fix witnesses must never certify 缺: {r_yun:?}"
    );
}

#[test]
fn three_layer_frontier_and_explicit_yuan_stance_selector() {
    assert!(wall_purity_rank(Wall::LI) < wall_purity_rank(Wall::YAN));
    assert!(wall_purity_rank(Wall::YAN) < wall_purity_rank(Wall::YUAN));
    assert!(wall_purity_rank(Wall::YUAN) < wall_purity_rank(Wall::WEN));
    assert!(wall_purity_rank(Wall::WEN) < wall_purity_rank(Wall::YUN));
    assert!(wall_purity_rank(Wall::WEN) < wall_purity_rank(Wall::YAN.join(Wall::YUAN)));

    let candidates = vec![
        // Pure wall, but more missing and narrow.
        FrontierEntry { candidate_idx: 0, wall: Wall::LI, missing_count: 2, generality_rank: 1 },
        // Fewest missing, but 验 wall and narrow.
        FrontierEntry { candidate_idx: 1, wall: Wall::YAN, missing_count: 0, generality_rank: 1 },
        // Most general, but 闻 wall and 1 missing.
        FrontierEntry { candidate_idx: 2, wall: Wall::WEN, missing_count: 1, generality_rank: 5 },
        // Strictly dominated by candidate 1 (worse wall, worse missing, same generality).
        FrontierEntry { candidate_idx: 3, wall: Wall::YUN, missing_count: 1, generality_rank: 1 },
    ];
    let f = three_layer_frontier(&candidates);
    let ids: Vec<usize> = f.iter().map(|e| e.candidate_idx).collect();
    assert_eq!(ids, vec![0, 1, 2], "incomparable trade-offs stay; dominated dropped");

    // Stance without Wall::YUAN is strictly rejected.
    for bad_wall in [Wall::LI, Wall::YAN, Wall::WEN, Wall::YUN] {
        let bad_stance = YuanStance {
            name: "disguised".into(),
            wall: bad_wall,
            preference: StancePreference::PreferPureWall,
        };
        assert_eq!(select_with_yuan_stance(&f, &bad_stance), Err(StanceError::MissingYuanWall(bad_wall)));
    }

    let ok_stance = YuanStance {
        name: "purity".into(),
        wall: Wall::YUAN,
        preference: StancePreference::PreferPureWall,
    };
    assert_eq!(select_with_yuan_stance(&[], &ok_stance), Err(StanceError::EmptyFrontier));

    let dup_ids = vec![
        FrontierEntry { candidate_idx: 7, wall: Wall::LI, missing_count: 0, generality_rank: 1 },
        FrontierEntry { candidate_idx: 7, wall: Wall::YAN, missing_count: 0, generality_rank: 1 },
    ];
    assert_eq!(select_with_yuan_stance(&dup_ids, &ok_stance), Err(StanceError::DuplicateCandidateIdx(7)));

    // PreferPureWall selects candidate 0 and sacrifices [1, 2], carrying Wall::YUAN.
    let s_pure = select_with_yuan_stance(&f, &ok_stance).unwrap();
    assert_eq!(s_pure.chosen_idx, 0);
    assert!(s_pure.wall.contains(Wall::YUAN));
    assert_eq!(s_pure.sacrificed_alternatives, vec![1, 2]);

    // PreferFewestMissing selects candidate 1 and keeps BOTH YAN and YUAN bits.
    let s_miss = select_with_yuan_stance(
        &f,
        &YuanStance {
            name: "completeness".into(),
            wall: Wall::YUAN,
            preference: StancePreference::PreferFewestMissing,
        },
    )
    .unwrap();
    assert_eq!(s_miss.chosen_idx, 1);
    assert_eq!(s_miss.wall, Wall::YAN.join(Wall::YUAN));
    assert_eq!(s_miss.sacrificed_alternatives, vec![0, 2]);

    // PreferMostGeneral selects candidate 2 and keeps BOTH WEN and YUAN bits.
    let s_gen = select_with_yuan_stance(
        &f,
        &YuanStance {
            name: "generality".into(),
            wall: Wall::YUAN,
            preference: StancePreference::PreferMostGeneral,
        },
    )
    .unwrap();
    assert_eq!(s_gen.chosen_idx, 2);
    assert_eq!(s_gen.wall, Wall::WEN.join(Wall::YUAN));
    assert_eq!(s_gen.sacrificed_alternatives, vec![0, 1]);
}
