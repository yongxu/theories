//! Adversarial M1 evolution gate tests for `daoli-wen-m0`.

use std::fs;
use std::path::Path;

use daoli_wen_m0::{
    evolve_on_collision, parse_quad_draft_json, parse_receipt_json, DraftIntakeError,
    EmpiricalReceipt, EvolutionOutcome, EvolutionProposal, GroundedStore, GroundedVerdict,
    ReceiptFailure, ReceiptParseError, ScopedCharts, StreamVerdict,
};
use daoli_wen_referee::verify_unit_cone;
use daoli_wen_skin::{elaborate_unit, parse_wenz, Skin};
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::{CommitError, Delta, EpochState, Fuel};

const BOOTSTRAP_LOGIC: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");

const CLOSED_BAY_WENZ: &str = r#"
(子 CLOSED-BAY-BALANCE|"闭湾稳态"|"ClosedBayBalance"
(出 体 透 湾态|BayState 湾态归|BayState.rec (理) () : (型 零)
  (构 湾录|BayState.mk ([closed_ok : 然否] [non_harvest_drop : 然否]) : 湾态))
(出 用 透 闭湾守恒|closed_bay_ok (理) ([s : 湾态]) : 理境 :=
  (然真 (析 s : (函 ([_ : 湾态]) 然否) [湾录 (c d) => c])))
(出 律 藏 闭湾稳态律|closed_bay_balance_law (理) ([s : 湾态] [hc : (闭湾守恒 s)]) : (闭湾守恒 s) := hc)
)

(子 CLOSED-BAY-SAMPLES|"闭湾取证"|"ClosedBaySamples"
(出 用 立 蟹湾实|crab_bay_obs (验) () : 湾态)
(出 用 立 蟹湾闭假|crab_closed_premise (验) () : (闭湾守恒 蟹湾实))
)
"#;

const OPEN_BAY_EVOLVED_WENZ: &str = r#"
(子 OPEN-BAY-BALANCE|"开湾平衡"|"OpenBayBalance"
(出 体 透 开湾态|OpenBayState 开湾归|OpenBayState.rec (理) () : (型 零)
  (构 开湾录|OpenBayState.mk ([harvest_ok : 然否] [ext_loss : 然否]) : 开湾态))
(出 用 透 捕捞核|harvest_checked (理) ([x : 开湾态]) : 理境 :=
  (然真 (析 x : (函 ([_ : 开湾态]) 然否) [开湾录 (h e) => h])))
(出 用 透 外损核|non_harvest_checked (理) ([x : 开湾态]) : 理境 :=
  (然真 (析 x : (函 ([_ : 开湾态]) 然否) [开湾录 (h e) => e])))
(出 用 透 开湾平衡|open_bay_balanced (理) ([x : 开湾态]) : 理境 :=
  (合 (捕捞核 x) (外损核 x)))
(出 律 藏 开湾平衡律|open_bay_balance_law (理)
  ([x : 开湾态] [hh : (捕捞核 x)] [he : (外损核 x)]) : (开湾平衡 x) :=
  (合立 (捕捞核 x) (外损核 x) hh he))
)

(子 OPEN-BAY-SAMPLES|"开湾取证"|"OpenBaySamples"
(出 用 立 蟹开湾实|crab_open_obs (验) () : 开湾态)
(出 用 立 蟹捕捞证|crab_harvest_ev (验) () : (捕捞核 蟹开湾实))
(出 用 立 蟹外损证|crab_non_harvest_ev (验) () : (外损核 蟹开湾实))
)
"#;

fn load_real_snow_crab_report() -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json");
    fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {}", path.display(), e))
}

fn setup_closed_bay_collision() -> (GroundedStore, ScopedCharts, GroundedVerdict, [u8; 32], Fuel) {
    let raw = load_real_snow_crab_report();
    let parsed = parse_receipt_json(&raw).expect("real snow crab report must parse");
    assert_eq!(parsed.schema, "EBS-SNOW-CRAB-V1-BALANCE-REJECTION");
    assert_eq!(parsed.ratio_exact, Some((28000, 2477)));
    assert_eq!(parsed.observed_drop_million_lbs, Some(1400));
    assert_eq!(
        parsed.phase1_status.as_deref(),
        Some("PREMISE_REJECTED_VERIFIED")
    );
    assert_eq!(parsed.raw_digest, Sha256::digest(raw.as_bytes()));
    match &parsed.receipt {
        EmpiricalReceipt::Refuted {
            residual_num,
            residual_den,
            threshold_num,
            threshold_den,
            note,
        } => {
            assert_eq!((*residual_num, *residual_den), (28000, 2477));
            assert_eq!((*threshold_num, *threshold_den), (1, 1));
            assert!(note.contains("PREMISE_REJECTED_VERIFIED"));
        }
        other => panic!("expected Refuted receipt, got {:?}", other),
    }

    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(100_000_000);
    gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(CLOSED_BAY_WENZ, Skin::Zh, &mut fuel).unwrap();

    gs.attach_receipt(
        "蟹湾实",
        EmpiricalReceipt::Verified {
            digest: parsed.raw_digest,
        },
    )
    .unwrap();
    gs.attach_receipt("蟹湾闭假", parsed.receipt.clone()).unwrap();

    let verdict = gs
        .ask_grounded("闭湾稳态律", 2, &["蟹湾实", "蟹湾闭假"], &mut fuel)
        .unwrap();
    match &verdict {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            assert_eq!(failed_items.len(), 1);
            assert!(matches!(
                failed_items[0].1,
                ReceiptFailure::RefutedReceipt {
                    residual_num: 28000,
                    residual_den: 2477,
                    ..
                }
            ));
        }
        other => panic!("expected ReopenedQue on snow crab collision, got {:?}", other),
    }

    let mut charts = ScopedCharts::new();
    charts.push_chart("snow_crab_closed_bay_lens");
    charts.set_assumption("closed_bay_ok", "true");
    charts.set_assumption("non_harvest_mortality", "omitted");
    charts
        .pop_lossy_seal(&["closed_bay_ok"], &["non_harvest_mortality"])
        .unwrap();
    assert!(matches!(
        charts.query("non_harvest_mortality"),
        StreamVerdict::Que { .. }
    ));

    (gs, charts, verdict, parsed.raw_digest, fuel)
}

#[test]
fn m1_full_snow_crab_collision_evolve_retire_skin_and_referee_passes() {
    let (mut gs, charts, prior_verdict, raw_digest, mut fuel) = setup_closed_bay_collision();

    let proposal = EvolutionProposal {
        superseded_law_name: "闭湾稳态律".to_string(),
        new_law_name: "开湾平衡律".to_string(),
        new_split_at: 3,
        new_posit_names: vec![
            "蟹开湾实".to_string(),
            "蟹捕捞证".to_string(),
            "蟹外损证".to_string(),
        ],
        evolved_wenz_source: OPEN_BAY_EVOLVED_WENZ.to_string(),
        skin: Skin::Zh,
        verified_receipts: vec![
            (
                "蟹开湾实".to_string(),
                EmpiricalReceipt::Verified { digest: raw_digest },
            ),
            (
                "蟹捕捞证".to_string(),
                EmpiricalReceipt::Verified { digest: raw_digest },
            ),
            (
                "蟹外损证".to_string(),
                EmpiricalReceipt::Verified { digest: raw_digest },
            ),
        ],
        recovered_keys: vec!["non_harvest_mortality".to_string()],
        explicit_collision_reason: None,
        mdl_before: 6,
        mdl_after: 1,
        reuse_count: 4,
    };

    let outcome =
        evolve_on_collision(&mut gs, &charts, &prior_verdict, &proposal, &mut fuel).unwrap();
    let EvolutionOutcome::EvolvedAndVerified(rec) = outcome else {
        panic!("expected EvolvedAndVerified, got {:?}", outcome);
    };

    assert_ne!(rec.old_face, rec.new_face);
    assert_eq!(rec.recovered_keys, vec!["non_harvest_mortality".to_string()]);
    assert_eq!(rec.used_posits.len(), 3);
    assert!(rec.referee_goals_count >= 1);
    assert!(rec.referee_cert_len > 0);

    // Confirm monotonic Delta::Tui retirement on old_face.
    assert_eq!(
        gs.store.get(rec.old_face).unwrap().epoch(),
        EpochState::Retired {
            heir: Some(rec.new_face)
        }
    );

    // Negative check: attempting to commit a new unit importing retired old_face MUST fail with DepRetired.
    let stale_importer = r#"
(子 STALE-IMPORTER|"过期引用"|"StaleImporter"
(出 律 藏 借旧律|borrow_old (理) ([s : 湾态] [hc : (闭湾守恒 s)]) : (闭湾守恒 s) := (闭湾稳态律 s hc))
)
"#;
    let units = parse_wenz(stale_importer, Skin::Zh).unwrap();
    let elab = elaborate_unit(gs.store.view(), &gs.names, &units[0]).unwrap();
    let commit_err = gs
        .store
        .commit(Delta::Ning(elab.candidate), &mut fuel)
        .unwrap_err();
    assert!(matches!(
        commit_err,
        CommitError::DepRetired { face, .. } if face == rec.old_face
    ));

    // Verify Zh and En printed .wenz both re-parse cleanly and re-elaborate to the exact same `new_face`.
    let parsed_zh = parse_wenz(&rec.printed_wenz_zh, Skin::Zh).unwrap();
    let parsed_en = parse_wenz(&rec.printed_wenz_en, Skin::En).unwrap();
    assert_eq!(parsed_zh.len(), 1);
    assert_eq!(parsed_en.len(), 1);

    let mut fresh_zh = GroundedStore::new();
    let mut fresh_fuel = Fuel::new(100_000_000);
    fresh_zh
        .admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fresh_fuel)
        .unwrap();
    fresh_zh
        .admit_wenz(CLOSED_BAY_WENZ, Skin::Zh, &mut fresh_fuel)
        .unwrap();
    fresh_zh
        .admit_wenz(&rec.printed_wenz_zh, Skin::Zh, &mut fresh_fuel)
        .unwrap();
    assert_eq!(fresh_zh.resolve("开湾平衡律").unwrap().face, rec.new_face);

    let mut fresh_en = GroundedStore::new();
    let mut fresh_fuel_en = Fuel::new(100_000_000);
    fresh_en
        .admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fresh_fuel_en)
        .unwrap();
    fresh_en
        .admit_wenz(CLOSED_BAY_WENZ, Skin::Zh, &mut fresh_fuel_en)
        .unwrap();
    fresh_en
        .admit_wenz(&rec.printed_wenz_en, Skin::En, &mut fresh_fuel_en)
        .unwrap();
    assert_eq!(
        fresh_en.resolve("open_bay_balance_law").unwrap().face,
        rec.new_face
    );

    // Pure-理 abstracted law verified by daoli-wen-referee (daoli-kernel-v2 2nd checker).
    assert!(gs.store.get(rec.pure_face).unwrap().wall().is_pure_li());
    let referee_check = verify_unit_cone(&gs.store, &[rec.pure_face], None).unwrap();
    assert_eq!(referee_check.root_id, rec.referee_root_id);
    assert_eq!(referee_check.goals.len(), rec.referee_goals_count);
}

#[test]
fn m1_evolve_rejects_no_collision_on_grounded_ding() {
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(100_000_000);
    gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(CLOSED_BAY_WENZ, Skin::Zh, &mut fuel).unwrap();
    let digest = Sha256::digest(b"verified-closed-bay");
    gs.attach_receipt("蟹湾实", EmpiricalReceipt::Verified { digest })
        .unwrap();
    gs.attach_receipt("蟹湾闭假", EmpiricalReceipt::Verified { digest })
        .unwrap();

    let grounded_ding = gs
        .ask_grounded("闭湾稳态律", 2, &["蟹湾实", "蟹湾闭假"], &mut fuel)
        .unwrap();
    assert!(matches!(grounded_ding, GroundedVerdict::GroundedDing { .. }));

    let mut charts = ScopedCharts::new();
    charts.push_chart("c");
    charts.set_assumption("k", "v");
    charts.pop_lossy_seal(&[], &["k"]).unwrap();

    let proposal = EvolutionProposal {
        superseded_law_name: "闭湾稳态律".to_string(),
        new_law_name: "开湾平衡律".to_string(),
        new_split_at: 3,
        new_posit_names: vec![
            "蟹开湾实".to_string(),
            "蟹捕捞证".to_string(),
            "蟹外损证".to_string(),
        ],
        evolved_wenz_source: OPEN_BAY_EVOLVED_WENZ.to_string(),
        skin: Skin::Zh,
        verified_receipts: vec![],
        recovered_keys: vec!["k".to_string()],
        explicit_collision_reason: None,
        mdl_before: 6,
        mdl_after: 1,
        reuse_count: 4,
    };

    let out = evolve_on_collision(&mut gs, &charts, &grounded_ding, &proposal, &mut fuel).unwrap();
    assert_eq!(out, EvolutionOutcome::RejectedNoCollision);
}

#[test]
fn m1_evolve_rejects_low_mdl_and_unrecovered_dropped_keys() {
    let (mut gs, charts, prior_verdict, raw_digest, mut fuel) = setup_closed_bay_collision();

    // Low MDL (single reuse: reuse_count = 1 fails earns_coalescence).
    let low_mdl = EvolutionProposal {
        superseded_law_name: "闭湾稳态律".to_string(),
        new_law_name: "开湾平衡律".to_string(),
        new_split_at: 3,
        new_posit_names: vec![
            "蟹开湾实".to_string(),
            "蟹捕捞证".to_string(),
            "蟹外损证".to_string(),
        ],
        evolved_wenz_source: OPEN_BAY_EVOLVED_WENZ.to_string(),
        skin: Skin::Zh,
        verified_receipts: vec![
            (
                "蟹开湾实".to_string(),
                EmpiricalReceipt::Verified { digest: raw_digest },
            ),
            (
                "蟹捕捞证".to_string(),
                EmpiricalReceipt::Verified { digest: raw_digest },
            ),
            (
                "蟹外损证".to_string(),
                EmpiricalReceipt::Verified { digest: raw_digest },
            ),
        ],
        recovered_keys: vec!["non_harvest_mortality".to_string()],
        explicit_collision_reason: None,
        mdl_before: 6,
        mdl_after: 1,
        reuse_count: 1,
    };
    let out_mdl =
        evolve_on_collision(&mut gs, &charts, &prior_verdict, &low_mdl, &mut fuel).unwrap();
    assert!(matches!(
        out_mdl,
        EvolutionOutcome::RejectedUnsealedOrMdl { .. }
    ));

    // Missing dropped key recovery (解字 did not recover `non_harvest_mortality`).
    let missing_recovery = EvolutionProposal {
        recovered_keys: vec!["unrelated_key".to_string()],
        reuse_count: 4,
        ..low_mdl
    };
    let out_unsealed =
        evolve_on_collision(&mut gs, &charts, &prior_verdict, &missing_recovery, &mut fuel)
            .unwrap();
    assert!(matches!(
        out_unsealed,
        EvolutionOutcome::RejectedUnsealedOrMdl { .. }
    ));
}

#[test]
fn m1_receipt_json_rejects_malformed_floats_zero_den_and_inconsistent() {
    // Malformed JSON
    assert!(matches!(
        parse_receipt_json("{bad"),
        Err(ReceiptParseError::MalformedJson(_))
    ));
    assert!(matches!(
        parse_receipt_json(r#"{"schema":"m0-receipt/v1",}"#),
        Err(ReceiptParseError::MalformedJson(_))
    ));
    assert!(matches!(
        parse_receipt_json(r#"{"schema":"m0-receipt/v1","status":"verified"} trailing"#),
        Err(ReceiptParseError::MalformedJson(_))
    ));
    // Duplicate key
    assert!(matches!(
        parse_receipt_json(r#"{"schema":"m0-receipt/v1","schema":"m0-receipt/v1"}"#),
        Err(ReceiptParseError::DuplicateKey(_))
    ));
    // Float / scientific notation
    let float_json = r#"{
        "schema": "EBS-SNOW-CRAB-V1-BALANCE-REJECTION",
        "closed_bay_balance_rejected": true,
        "phase1_status": "PREMISE_REJECTED_VERIFIED",
        "loss_to_harvest_ratio_exact": "28000/2477",
        "observed_drop_million_lbs": 1400.5
    }"#;
    assert!(matches!(
        parse_receipt_json(float_json),
        Err(ReceiptParseError::FloatNotAllowed(_))
    ));
    let sci_json = r#"{
        "schema": "EBS-SNOW-CRAB-V1-BALANCE-REJECTION",
        "closed_bay_balance_rejected": true,
        "phase1_status": "PREMISE_REJECTED_VERIFIED",
        "loss_to_harvest_ratio_exact": "28000/2477",
        "observed_drop_million_lbs": 1e3
    }"#;
    assert!(matches!(
        parse_receipt_json(sci_json),
        Err(ReceiptParseError::FloatNotAllowed(_))
    ));
    // Zero denominator
    let zero_den = r#"{
        "schema": "EBS-SNOW-CRAB-V1-BALANCE-REJECTION",
        "closed_bay_balance_rejected": true,
        "phase1_status": "PREMISE_REJECTED_VERIFIED",
        "loss_to_harvest_ratio_exact": "28000/0",
        "observed_drop_million_lbs": 1400
    }"#;
    assert!(matches!(
        parse_receipt_json(zero_den),
        Err(ReceiptParseError::ZeroDenominator(_))
    ));
    // Inconsistent snow crab status
    let inconsistent_crab = r#"{
        "schema": "EBS-SNOW-CRAB-V1-BALANCE-REJECTION",
        "closed_bay_balance_rejected": true,
        "phase1_status": "VERIFIED",
        "loss_to_harvest_ratio_exact": "28000/2477",
        "observed_drop_million_lbs": 1400
    }"#;
    assert!(matches!(
        parse_receipt_json(inconsistent_crab),
        Err(ReceiptParseError::InconsistentStatus(_))
    ));
    // Unknown schema
    assert!(matches!(
        parse_receipt_json(r#"{"schema":"unknown/v9"}"#),
        Err(ReceiptParseError::UnknownSchema(_))
    ));
    // Valid m0-receipt/v1 variants: verified, stale, refuted + negative stale/verified checks
    let m0_verified = r#"{
        "schema": "m0-receipt/v1",
        "status": "verified",
        "item_name": "蟹开湾实",
        "digest_hex": "0101010101010101010101010101010101010101010101010101010101010101"
    }"#;
    let parsed_ver = parse_receipt_json(m0_verified).unwrap();
    assert_eq!(
        parsed_ver.receipt,
        EmpiricalReceipt::Verified { digest: [0x01; 32] }
    );

    let m0_stale = r#"{
        "schema": "m0-receipt/v1",
        "status": "stale",
        "digest_hex": "0202020202020202020202020202020202020202020202020202020202020202",
        "expected_digest_hex": "0101010101010101010101010101010101010101010101010101010101010101"
    }"#;
    let parsed_stale = parse_receipt_json(m0_stale).unwrap();
    assert_eq!(
        parsed_stale.receipt,
        EmpiricalReceipt::Stale {
            expected_digest: [0x01; 32],
            actual_digest: [0x02; 32],
        }
    );

    // Stale with equal expected and actual digest fails closed.
    let bad_stale = r#"{
        "schema": "m0-receipt/v1",
        "status": "stale",
        "digest_hex": "0101010101010101010101010101010101010101010101010101010101010101",
        "expected_digest_hex": "0101010101010101010101010101010101010101010101010101010101010101"
    }"#;
    assert!(matches!(
        parse_receipt_json(bad_stale),
        Err(ReceiptParseError::InconsistentStatus(_))
    ));

    let m0_refuted = r#"{
        "schema": "m0-receipt/v1",
        "status": "refuted",
        "item_name": "蟹湾闭假",
        "residual_exact": "28000/2477",
        "threshold_exact": "2/1",
        "note": "ratio exceeded"
    }"#;
    let parsed_m0 = parse_receipt_json(m0_refuted).unwrap();
    assert_eq!(parsed_m0.item_name.as_deref(), Some("蟹湾闭假"));
    assert_eq!(
        parsed_m0.receipt,
        EmpiricalReceipt::Refuted {
            residual_num: 28000,
            residual_den: 2477,
            threshold_num: 2,
            threshold_den: 1,
            note: "ratio exceeded".to_string(),
        }
    );
}

#[test]
fn m1_quad_draft_rejects_incomplete_and_admits_complete() {
    let incomplete_raw = r#"{
        "schema": "m0-quad-draft/v1",
        "untrusted_source": true,
        "cover": null,
        "token": "snow crab collapsed",
        "prior0": null,
        "alt": null,
        "missing_keys": ["cover", "prior0", "alt"],
        "ready_for_s1": false
    }"#;
    let incomplete = parse_quad_draft_json(incomplete_raw).unwrap();
    assert!(!incomplete.ready_for_s1);
    assert!(matches!(
        incomplete.into_serial_turn(0, 1),
        Err(DraftIntakeError::NonEmptyMissingKeys(_))
    ));

    // Even if ready_for_s1 were lied about as true with missing cover, must fail closed!
    let lying_draft = r#"{
        "schema": "m0-quad-draft/v1",
        "untrusted_source": true,
        "cover": null,
        "token": "claim",
        "prior0": "prior-digest",
        "alt": "open_bay",
        "missing_keys": [],
        "ready_for_s1": true
    }"#;
    let parsed_lying = parse_quad_draft_json(lying_draft).unwrap();
    assert_eq!(
        parsed_lying.into_serial_turn(0, 1),
        Err(DraftIntakeError::MissingOrEmptyField("cover"))
    );

    // untrusted_source: false must fail closed.
    let trusted_claim = r#"{
        "schema": "m0-quad-draft/v1",
        "untrusted_source": false,
        "cover": "C1",
        "token": "claim",
        "prior0": "p0",
        "alt": "a1",
        "missing_keys": [],
        "ready_for_s1": true
    }"#;
    assert!(matches!(
        parse_quad_draft_json(trusted_claim),
        Err(ReceiptParseError::InconsistentStatus(_))
    ));

    // Complete 4-key draft converts cleanly to SerialTurn and admits as Ding.
    let complete_raw = r#"{
        "schema": "m0-quad-draft/v1",
        "untrusted_source": true,
        "cover": "EBS-SNOW-CRAB-2018-2021",
        "token": "open_bay_balance_law",
        "prior0": "closed_bay_balance_rejected",
        "alt": "open_bay | exogenous_mortality",
        "missing_keys": [],
        "ready_for_s1": true
    }"#;
    let complete = parse_quad_draft_json(complete_raw).unwrap();
    let turn = complete.into_serial_turn(0, 4).unwrap();
    assert_eq!(turn.admit(), StreamVerdict::Ding);
    assert_eq!(
        turn.alt.as_deref(),
        Some(&["open_bay".to_string(), "exogenous_mortality".to_string()][..])
    );
}

fn open_bay_proposal(raw_digest: [u8; 32], receipts_for: &[&str]) -> EvolutionProposal {
    EvolutionProposal {
        superseded_law_name: "闭湾稳态律".to_string(),
        new_law_name: "开湾平衡律".to_string(),
        new_split_at: 3,
        new_posit_names: ["蟹开湾实", "蟹捕捞证", "蟹外损证"].map(str::to_string).to_vec(),
        evolved_wenz_source: OPEN_BAY_EVOLVED_WENZ.to_string(),
        skin: Skin::Zh,
        verified_receipts: receipts_for
            .iter()
            .map(|n| (n.to_string(), EmpiricalReceipt::Verified { digest: raw_digest }))
            .collect(),
        recovered_keys: vec!["non_harvest_mortality".to_string()],
        explicit_collision_reason: None,
        mdl_before: 6,
        mdl_after: 1,
        reuse_count: 4,
    }
}

/// Everything a later question could notice in the store.
fn snapshot(gs: &GroundedStore) -> impl PartialEq + std::fmt::Debug {
    let old = gs.resolve("闭湾稳态律").unwrap();
    (
        gs.store.chain(),
        gs.store.len(),
        gs.store.get(old.face).unwrap().epoch(),
        gs.empirical_anchors.clone(),
        format!("{:?}", gs.names),
        format!("{:?}", gs.pool),
    )
}

#[test]
fn m1_a_refused_evolution_leaves_the_store_as_it_was() {
    let (mut gs, charts, prior, digest, mut fuel) = setup_closed_bay_collision();
    let before = snapshot(&gs);

    // Refused by the receipt audit, after the new law and two receipts were already in.
    let partial = open_bay_proposal(digest, &["蟹开湾实", "蟹捕捞证"]);
    let out = evolve_on_collision(&mut gs, &charts, &prior, &partial, &mut fuel).unwrap();
    assert!(matches!(out, EvolutionOutcome::RejectedEvolvedNotGrounded { .. }), "{out:?}");
    assert_eq!(snapshot(&gs), before);

    // An error half way: the source is admitted, then the named law is not in it.
    let all = ["蟹开湾实", "蟹捕捞证", "蟹外损证"];
    let misnamed =
        EvolutionProposal { new_law_name: "无此律".to_string(), ..open_bay_proposal(digest, &all) };
    assert!(evolve_on_collision(&mut gs, &charts, &prior, &misnamed, &mut fuel).is_err());
    assert_eq!(snapshot(&gs), before);

    // Stop a good proposal at many points by running out of fuel, retirement and the later
    // commit included.
    let good = open_bay_proposal(digest, &all);
    let cost = |unrelated: Option<&str>| {
        let (mut other, charts, prior, _, _) = setup_closed_bay_collision();
        let mut full = Fuel::new(100_000_000);
        if let Some(source) = unrelated {
            other.admit_wenz(source, Skin::Zh, &mut Fuel::new(100_000_000)).unwrap();
        }
        let out = evolve_on_collision(&mut other, &charts, &prior, &good, &mut full).unwrap();
        assert!(matches!(out, EvolutionOutcome::EvolvedAndVerified(_)));
        assert_ne!(snapshot(&other), before);
        100_000_000 - full.remaining()
    };
    let needed = cost(None);
    let unrelated = "(子 UNRELATED|\"无关\"|\"Unrelated\"\n  (出 用 透 无关|unrelated (理) () : (界 2) := (界 1)))\n";
    assert_eq!(cost(Some(unrelated)), needed, "what was already admitted is not charged again");
    for short_by in (0..12).map(|i| 1u64 << i).chain((1..12).map(|i| needed * i / 12)) {
        let mut little = Fuel::new(needed.saturating_sub(short_by));
        let out = evolve_on_collision(&mut gs, &charts, &prior, &good, &mut little);
        assert!(!matches!(out, Ok(EvolutionOutcome::EvolvedAndVerified(_))), "short by {short_by}");
        assert_eq!(snapshot(&gs), before, "short by {short_by}");
    }

    // The refusals did not use up the names: the good proposal still goes through.
    let out = evolve_on_collision(&mut gs, &charts, &prior, &good, &mut fuel).unwrap();
    assert!(matches!(out, EvolutionOutcome::EvolvedAndVerified(_)), "{out:?}");
}
