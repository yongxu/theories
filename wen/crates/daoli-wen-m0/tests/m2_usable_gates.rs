//! End-to-end M2 usability, wire-contract, workspace staleness, and CLI gates for `daoli-wen-m0`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use daoli_wen_dong::{EntryKind, Split};
use daoli_wen_m0::{
    hex32_lower, parse_domain_bundle_json, parse_evolution_proposal_json, parse_receipt_json,
    ActualState, DomainOp, DomainRule, DomainSpec, DomainVal, EmpiricalReceipt, GroundedStore,
    GroundedVerdict, ReceiptParseError, WorkspaceEvolution, WorkspaceManifest, WorkspaceReceipt,
    WorkspaceRetirement, WorkspaceSource,
};
use daoli_wen_skin::{parse_wenz, Skin};
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::{CommitError, Delta, EpochState, FaceId, Fuel};

const BOOTSTRAP_LOGIC: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");
const TIMING_FIXTURE: &str = include_str!("../../daoli-wen-dong/examples/fixtures/timing.wenz");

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

fn wen_m0_bin() -> &'static str {
    env!("CARGO_BIN_EXE_wen_m0")
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

fn unique_temp_dir(label: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system time")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "wen_m2_gate_{}_{}_{}",
        std::process::id(),
        nanos,
        label
    ));
    fs::create_dir_all(&dir).expect("create temp gate dir");
    dir
}

#[test]
fn signed_i64_json_parsing_and_req_u64_strict_rejection() {
    // Valid signed i64 extremes and negative values in DomainBundle.
    let bundle_json = format!(
        r#"{{
  "schema": "m0-domain-bundle/v1",
  "domain_id": "SIGNED-DOMAIN-V1",
  "rules": [
    {{"field": "floor", "op": "ge", "value": -100}},
    {{"field": "ceiling", "op": "le", "value": {}}},
    {{"field": "min_extreme", "op": "eq", "value": {}}},
    {{"field": "active", "op": "eq", "value": true}},
    {{"field": "stock", "op": "ge_field", "rhs_field": "floor"}},
    {{"field": "stock", "op": "le_field", "rhs_field": "ceiling"}}
  ],
  "non_empty_witness": {{"floor": -50, "ceiling": 100, "min_extreme": {}, "active": true, "stock": -10}},
  "actual_state": {{"floor": -50, "ceiling": 100, "min_extreme": {}, "active": true, "stock": -25}},
  "domain_digest_hex": null,
  "actual_state_digest_hex": null
}}"#,
        i64::MAX,
        i64::MIN,
        i64::MIN,
        i64::MIN
    );

    let parsed = parse_domain_bundle_json(&bundle_json).expect("signed i64 bundle must parse");
    assert_eq!(parsed.domain.domain_id, "SIGNED-DOMAIN-V1");
    assert_eq!(
        parsed.actual_state.0.get("min_extreme"),
        Some(&DomainVal::Int(i64::MIN))
    );
    assert_eq!(
        parsed.actual_state.0.get("stock"),
        Some(&DomainVal::Int(-25))
    );
    assert_eq!(parsed.witness.domain_digest, parsed.domain.digest());
    assert_eq!(
        parsed.witness.actual_state_digest,
        parsed.actual_state.digest()
    );
    assert!(parsed.domain.check_witness_non_empty().is_ok());
    assert!(parsed.domain.eval_state(&parsed.actual_state).is_ok());

    // req_u64 must continue strictly rejecting negative numbers, -0, leading zeros, floats, overflow.
    for bad_num in ["-1", "-0", "01", "-01", "1.5", "-1.5", "1e3", "18446744073709551616"] {
        let receipt_json = format!(
            r#"{{
  "schema": "EBS-SNOW-CRAB-V1-BALANCE-REJECTION",
  "closed_bay_balance_rejected": true,
  "phase1_status": "PREMISE_REJECTED_VERIFIED",
  "loss_to_harvest_ratio_exact": "28000/2477",
  "observed_drop_million_lbs": {bad_num}
}}"#
        );
        assert!(
            parse_receipt_json(&receipt_json).is_err(),
            "req_u64 must reject `{bad_num}`"
        );
    }
}

#[test]
fn domain_bundle_digest_mismatch_and_invalid_rules_fail_closed() {
    let mut witness_map = BTreeMap::new();
    witness_map.insert("floor".to_string(), DomainVal::Int(0));
    witness_map.insert("stock".to_string(), DomainVal::Int(10));
    witness_map.insert("open".to_string(), DomainVal::Bool(true));
    let witness_state = ActualState(witness_map);

    let mut actual_map = BTreeMap::new();
    actual_map.insert("floor".to_string(), DomainVal::Int(0));
    actual_map.insert("stock".to_string(), DomainVal::Int(5));
    actual_map.insert("open".to_string(), DomainVal::Bool(true));
    let actual_state = ActualState(actual_map);

    let spec = DomainSpec {
        domain_id: "DIGEST-CHECK-V1".to_string(),
        rules: vec![
            DomainRule {
                field: "floor".to_string(),
                op: DomainOp::Ge,
                value: Some(DomainVal::Int(0)),
            },
            DomainRule {
                field: "open".to_string(),
                op: DomainOp::Eq,
                value: Some(DomainVal::Bool(true)),
            },
            DomainRule {
                field: "stock".to_string(),
                op: DomainOp::GeField("floor".to_string()),
                value: None,
            },
        ],
        non_empty_witness: witness_state,
    };

    let good_dom_hex = hex32_lower(&spec.digest());
    let good_act_hex = hex32_lower(&actual_state.digest());
    let bad_hex = "ff".repeat(32);

    // Exact matching digests succeed.
    let ok_json = format!(
        r#"{{
  "schema": "m0-domain-bundle/v1",
  "domain_id": "DIGEST-CHECK-V1",
  "rules": [
    {{"field": "floor", "op": "ge", "value": 0}},
    {{"field": "open", "op": "eq", "value": true}},
    {{"field": "stock", "op": "ge_field", "rhs_field": "floor"}}
  ],
  "non_empty_witness": {{"floor": 0, "stock": 10, "open": true}},
  "actual_state": {{"floor": 0, "stock": 5, "open": true}},
  "domain_digest_hex": "{good_dom_hex}",
  "actual_state_digest_hex": "{good_act_hex}"
}}"#
    );
    let parsed_ok = parse_domain_bundle_json(&ok_json).expect("matching digests must succeed");
    assert_eq!(parsed_ok.witness.domain_digest, spec.digest());
    assert_eq!(parsed_ok.witness.actual_state_digest, actual_state.digest());

    // Tampered domain_digest_hex fails closed.
    let bad_dom_json = ok_json.replace(&good_dom_hex, &bad_hex);
    assert!(matches!(
        parse_domain_bundle_json(&bad_dom_json),
        Err(ReceiptParseError::InconsistentStatus(_))
    ));

    // Tampered actual_state_digest_hex fails closed.
    let bad_act_json = ok_json.replace(&good_act_hex, &bad_hex);
    assert!(matches!(
        parse_domain_bundle_json(&bad_act_json),
        Err(ReceiptParseError::InconsistentStatus(_))
    ));

    // Invalid hex fails closed.
    let non_hex_json = ok_json.replace(&good_act_hex, &"zz".repeat(32));
    assert!(matches!(
        parse_domain_bundle_json(&non_hex_json),
        Err(ReceiptParseError::InvalidFieldValue { .. })
    ));

    // Float in actual_state fails closed.
    let float_json = r#"{
  "schema": "m0-domain-bundle/v1",
  "domain_id": "D",
  "rules": [{"field": "x", "op": "eq", "value": 1}],
  "non_empty_witness": {"x": 1},
  "actual_state": {"x": 1.25}
}"#;
    assert!(matches!(
        parse_domain_bundle_json(float_json),
        Err(ReceiptParseError::FloatNotAllowed(_))
    ));

    // Bool with numeric op `gt` fails closed.
    let bool_gt_json = r#"{
  "schema": "m0-domain-bundle/v1",
  "domain_id": "D",
  "rules": [{"field": "x", "op": "gt", "value": true}],
  "non_empty_witness": {"x": true},
  "actual_state": {"x": true}
}"#;
    assert!(matches!(
        parse_domain_bundle_json(bool_gt_json),
        Err(ReceiptParseError::InvalidFieldType { .. })
    ));
}

#[test]
fn inspect_law_candidates_and_explain_item_full_visibility() {
    let extra_wenz = r#"
(子 UNUSED-BINDER-M2|"闲置束缚检查"|"UnusedBinderM2"
(出 用 透 闲真|m2_u_prop (理) ([x : 然否]) : 理境 := (然真 x))
(出 律 藏 含闲律M2|m2_with_unused (理) ([x : 然否] [idle : 然否] [u : (闲真 x)]) : (闲真 x) := u)
)

(子 EXTRA-SAMPLES-M2|"丙组取证"|"CaseCSamples"
(出 用 立 丙|case_c (验) () : 双访)
(出 用 立 丙起|c_start (验) () : (旧暗 丙))
(出 用 立 丙规|c_rule (验) () : (即交 丙))
(出 用 立 丙末|c_end (验) () : (末暗 丙))
)
"#;

    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(100_000_000);
    gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(TIMING_FIXTURE, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(extra_wenz, Skin::Zh, &mut fuel).unwrap();

    let digest = Sha256::digest(b"verified-m2");
    for p in ["甲", "甲起", "甲规", "甲末"] {
        gs.attach_receipt(p, EmpiricalReceipt::Verified { digest })
            .unwrap();
    }
    for p in ["丙", "丙起", "丙规"] {
        gs.attach_receipt(p, EmpiricalReceipt::Verified { digest })
            .unwrap();
    }
    gs.attach_receipt(
        "丙末",
        EmpiricalReceipt::Refuted {
            residual_num: 5,
            residual_den: 2,
            threshold_num: 1,
            threshold_den: 1,
            note: "丙末 refuted".to_string(),
        },
    )
    .unwrap();

    // Ambiguous situation returns ALL candidates without dropping answers[1..].
    let posits = ["甲", "甲起", "甲规", "甲末", "丙", "丙起", "丙规", "丙末"];
    assert!(matches!(
        gs.ask_grounded("判同", 4, &posits, &mut fuel).unwrap(),
        GroundedVerdict::AmbiguousAnswers { count, .. } if count >= 2
    ));

    let summaries = gs
        .inspect_law_candidates("判同", 4, &posits, &mut fuel)
        .unwrap();
    assert!(summaries.len() >= 2);
    assert!(summaries
        .iter()
        .any(|c| matches!(c.grounded_verdict, GroundedVerdict::GroundedDing { .. })));
    assert!(summaries
        .iter()
        .any(|c| matches!(c.grounded_verdict, GroundedVerdict::ReopenedQue { .. })));

    // Also verify Wei candidate visibility when mixing 甲 and 乙 (which lacks 即交 乙).
    let mixed_posits = ["甲", "甲起", "甲规", "甲末", "乙", "乙起", "乙规", "乙末"];
    let mixed_summaries = gs
        .inspect_law_candidates("判同", 4, &mixed_posits, &mut fuel)
        .unwrap();
    assert!(mixed_summaries
        .iter()
        .any(|c| matches!(c.grounded_verdict, GroundedVerdict::Wei { .. })));

    // explain_item exposes ItemAt, wall_bits, pure_li, unused_binders, and Zh/En unit_to_wenz.
    let exp_unused = gs.explain_item("含闲律M2", Some(3), &mut fuel).unwrap();
    assert!(exp_unused.pure_li);
    assert_eq!(exp_unused.wall_bits, 0);
    assert_eq!(exp_unused.unused_binders, vec![1]);
    assert_eq!(exp_unused.name_zh.as_deref(), Some("含闲律M2"));
    assert_eq!(exp_unused.name_en.as_deref(), Some("m2_with_unused"));
    assert_eq!(parse_wenz(&exp_unused.wenz_zh, Skin::Zh).unwrap().len(), 1);
    assert_eq!(parse_wenz(&exp_unused.wenz_en, Skin::En).unwrap().len(), 1);

    let exp_yan = gs.explain_item("甲", None, &mut fuel).unwrap();
    assert!(!exp_yan.pure_li);
    assert_ne!(exp_yan.wall_bits, 0);
}

const TWO_PROOFS: &str = r#"(子 同题|"两条路"|"Two proofs"
  (出 律 藏 取证|choose (理) ([命题 : 理境] [甲证 : 命题] [乙证 : 命题]) : 命题 := 甲证))"#;

#[test]
fn explain_distinguishes_same_face_roots_and_prefixes() {
    let read = |src: &str, split| {
        let mut gs = GroundedStore::new();
        let mut fuel = Fuel::new(1_000_000);
        gs.admit_wenz(src, Skin::Zh, &mut fuel).unwrap();
        let exp = gs.explain_item("choose", split, &mut fuel).unwrap();
        assert_eq!(exp.root, gs.store.get(exp.item_at.face).unwrap().root());
        exp
    };
    let a = read(TWO_PROOFS, Some(3));
    let b = read(&TWO_PROOFS.replace(":= 甲证", ":= 乙证"), Some(3));
    assert_eq!(a.item_at, b.item_at);
    assert_ne!(a.root, b.root);
    assert_eq!(a.unused_binders, [2]);
    assert_eq!(b.unused_binders, [1]);
    assert_eq!(a.uncited_binders(), [2]);
    assert_eq!(b.uncited_binders(), [1]);
    assert_eq!(a.binders[0].in_types, [1, 2]);
    assert!(a.binders[0].in_conclusion);
    assert_eq!(a.binders[0].body_occurrences, Some(0));
    assert_eq!(a.binders[1].name.as_deref(), Some("甲证"));
    assert_eq!(a.binders[1].kind, EntryKind::Hypothesis);
    assert_eq!(a.binders[1].body_occurrences, Some(1));
    assert_eq!(b.binders[1].body_occurrences, Some(0));
    assert_eq!(b.binders[2].body_occurrences, Some(1));

    let short = read(TWO_PROOFS, Some(2));
    assert_eq!(short.root, a.root);
    assert_eq!(short.split, Some(Split::At(2)));
    assert!(short.unused_binders.is_empty());
    assert_eq!(short.binders.len(), 2);
    assert_eq!(short.binders[0].in_types, [1]);
    let renamed = read(&TWO_PROOFS.replace("甲证", "另一名"), None);
    assert_eq!(renamed.root, a.root);
    assert_eq!(renamed.split, Some(Split::Maximal));
    assert_eq!(renamed.binders[1].name.as_deref(), Some("另一名"));
}

#[test]
fn explain_missing_body_and_eta_short_are_not_zero_occurrences() {
    let src = r#"(子 边界
        (出 用 立 假设 (验) ([P : 理境] [h : P]) : P)
        (出 律 藏 原样 (理) ([P : 理境] [f : (箭 P P)]) : (箭 P P) := f))"#;
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(1_000_000);
    gs.admit_wenz(src, Skin::Zh, &mut fuel).unwrap();
    let posit = gs.explain_item("假设", None, &mut fuel).unwrap();
    assert!(posit.binders.iter().all(|b| b.body_occurrences.is_none()));
    assert_eq!(posit.unknown_body_binders(), [0, 1]);
    assert!(posit.uncited_binders().is_empty());
    let short = gs.explain_item("原样", None, &mut fuel).unwrap();
    assert_eq!(short.binders[1].body_occurrences, Some(1));
    assert_eq!(short.binders[2].name, None);
    assert_eq!(short.binders[2].body_occurrences, None);
    assert_eq!(short.unused_binders, [2]); // v1 compatibility only
    assert_eq!(short.unknown_body_binders(), [2]);
    assert!(short.uncited_binders().is_empty());

    let dir = unique_temp_dir("eta_short");
    fs::write(dir.join("short.wenz"), src).unwrap();
    for flag in ["--json", "--render"] {
        let mut cmd = Command::new(wen_m0_bin());
        cmd.current_dir(&dir).args([
            "explain", "--no-bootstrap", "--wenz", "short.wenz", "--item", "原样", flag,
        ]);
        if flag == "--render" {
            cmd.arg("en");
        }
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let text = String::from_utf8(out.stdout).unwrap();
        if flag == "--json" {
            assert!(text.contains(r#""unused_binders_legacy":true"#));
            assert!(text.contains(r#""uncited_binders":[],"unknown_body_binders":[2]"#));
            assert!(text.contains(r#""body_occurrences":null"#));
        } else {
            assert!(text.contains("body_occurrences=unknown"));
            assert!(text.contains("Legacy unused_binders"));
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn cli_explain_anchors_spans_to_admitted_bytes_and_replays_workspace() {
    let dir = unique_temp_dir("explain");
    let src = format!("; 取证 甲证 乙证\r\n{TWO_PROOFS}\r\n");
    fs::write(dir.join("a.wenz"), &src).unwrap();
    let hash = hex32_lower(&Sha256::digest(src.as_bytes()));
    let mut ws = WorkspaceManifest::new(false);
    ws.sources.push(WorkspaceSource {
        path: "a.wenz".into(),
        sha256_hex: hash.clone(),
        skin: Skin::Zh,
    });
    fs::write(dir.join("ws.json"), ws.to_json()).unwrap();
    let explain = |args: &[&str]| {
        let out = Command::new(wen_m0_bin())
            .current_dir(&dir)
            .args(["explain", "--item", "choose", "--no-bootstrap"])
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    let direct = explain(&["--wenz", "a.wenz", "--split", "3", "--json"]);
    let replay = explain(&["--workspace", "ws.json", "--split", "3", "--json"]);
    assert!(direct.contains(r#""origin":"--wenz[0]""#));
    assert_eq!(direct.replace("--wenz[0]", "workspace.sources[0]"), replay);
    assert!(direct.contains(&format!(r#""sha256_hex":"{hash}""#)));
    let pos = src.rfind("甲证").unwrap();
    assert!(direct.contains(&format!(r#""value":[{pos},{}]"#, pos + "甲证".len())));
    assert!(direct.contains(r#""split_mode":"explicit","split":3"#));
    assert!(direct.contains(r#""unused_binders":[2]"#));
    let text = explain(&["--wenz", "a.wenz", "--render", "zh"]);
    assert!(text.contains("乙证") && text.contains("本次未见引用"));
    assert!(text.contains("不能据此断定"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn cli_type_mismatch_points_only_to_an_unambiguous_declaration() {
    let pickup = include_str!("../../../examples/in-use/pickup.wenz");
    let wrong = pickup.replace("到站证甲 验码证 可用证", "到站证甲 验码证 验码证");
    let dir = unique_temp_dir("wrong_proof");
    let reject = |src: &str| {
        fs::write(dir.join("bad.wenz"), src).unwrap();
        let out = Command::new(wen_m0_bin())
            .current_dir(&dir)
            .args(["explain", "--wenz", "bad.wenz", "--item", "现在可领之证"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1));
        let text = String::from_utf8(out.stderr).unwrap();
        assert!(text.contains("TypeMismatch"));
        text
    };
    let text = reject(&wrong);
    assert!(text.contains("第 3 行的声明「现在可领之证|pickup_now」"));
    assert!(text.contains("正文从第 8 行开始"));
    assert!(text.contains("实参") && text.contains("前提"));
    let ambiguous = reject(&format!("{wrong}\n{wrong}"));
    assert!(!ambiguous.contains("原文第"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn workspace_manifest_roundtrip_escaping_and_replay_with_retirements() {
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(100_000_000);
    gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(CLOSED_BAY_WENZ, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(OPEN_BAY_EVOLVED_WENZ, Skin::Zh, &mut fuel)
        .unwrap();

    let old_face = gs.resolve("闭湾稳态律").unwrap().face;
    let new_face = gs.resolve("开湾平衡律").unwrap().face;

    let mut manifest = WorkspaceManifest::new(true);
    manifest.sources.push(WorkspaceSource {
        path: "dir/\"quoted\"\\law\n.wenz".to_string(),
        sha256_hex: hex32_lower(&Sha256::digest(CLOSED_BAY_WENZ.as_bytes())),
        skin: Skin::Zh,
    });
    manifest.sources.push(WorkspaceSource {
        path: "open_bay.wenz".to_string(),
        sha256_hex: hex32_lower(&Sha256::digest(OPEN_BAY_EVOLVED_WENZ.as_bytes())),
        skin: Skin::Zh,
    });
    manifest.receipts.push(WorkspaceReceipt {
        item_name: "蟹湾实".to_string(),
        path: "receipts/ok.json".to_string(),
        sha256_hex: "11".repeat(32),
        status: "verified".to_string(),
    });
    manifest.retirements.push(WorkspaceRetirement {
        old_face_hex: hex32_lower(&old_face.0),
        new_face_hex: hex32_lower(&new_face.0),
        superseded_law: "闭湾稳态律".to_string(),
        heir_law: "开湾平衡律".to_string(),
    });
    manifest.evolutions.push(WorkspaceEvolution {
        proposal_sha256_hex: "22".repeat(32),
        old_face_hex: hex32_lower(&old_face.0),
        new_face_hex: hex32_lower(&new_face.0),
        pure_face_hex: "33".repeat(32),
        referee_root_id: 7,
    });

    let serialized = manifest.to_json();
    let reparsed = WorkspaceManifest::from_json(&serialized).expect("workspace JSON roundtrip");
    assert_eq!(reparsed, manifest);

    // Replay into a fresh store and confirm Delta::Tui retirement was restored.
    let mut replayed = reparsed
        .replay(
            Some(BOOTSTRAP_LOGIC),
            &[CLOSED_BAY_WENZ, OPEN_BAY_EVOLVED_WENZ],
            &mut fuel,
        )
        .expect("workspace replay succeeds");
    assert_eq!(
        replayed.store.get(old_face).unwrap().epoch(),
        EpochState::Retired {
            heir: Some(new_face)
        }
    );

    let stale_importer = r#"
(子 STALE-REPLAY-CHECK|"过期回放"|"StaleReplayCheck"
(出 律 藏 借旧|borrow_old_ws (理) ([s : 湾态] [hc : (闭湾守恒 s)]) : (闭湾守恒 s) := hc)
)
"#;
    let units = parse_wenz(stale_importer, Skin::Zh).unwrap();
    // Confirm actual import of retired face fails closed with DepRetired.
    let direct_importer = r#"
(子 DIRECT-STALE|"直接引旧"|"DirectStale"
(出 律 藏 直借旧|direct_borrow_old (理) ([s : 湾态] [hc : (闭湾守恒 s)]) : (闭湾守恒 s) := (闭湾稳态律 s hc))
)
"#;
    let _ = units;
    let direct_units = parse_wenz(direct_importer, Skin::Zh).unwrap();
    let elab = daoli_wen_skin::elaborate_unit(replayed.store.view(), &replayed.names, &direct_units[0]).unwrap();
    let err = replayed
        .store
        .commit(Delta::Ning(elab.candidate), &mut fuel)
        .unwrap_err();
    assert!(matches!(err, CommitError::DepRetired { face, .. } if face == FaceId(old_face.0)));
}

#[test]
fn cli_ask_and_explain_generic_wenz_with_domain_and_ambiguous_exit_codes() {
    let dir = unique_temp_dir("ask_explain");
    let timing_path = dir.join("timing.wenz");
    fs::write(&timing_path, TIMING_FIXTURE).unwrap();

    let ok_receipt_path = dir.join("ok_receipt.json");
    fs::write(
        &ok_receipt_path,
        format!(
            r#"{{"schema":"m0-receipt/v1","status":"verified","digest_hex":"{}"}}"#,
            "aa".repeat(32)
        ),
    )
    .unwrap();

    let domain_ok_path = dir.join("domain_ok.json");
    fs::write(
        &domain_ok_path,
        r#"{
  "schema": "m0-domain-bundle/v1",
  "domain_id": "GENERIC-BAY-V1",
  "rules": [
    {"field": "floor", "op": "ge", "value": -10},
    {"field": "open_bay", "op": "eq", "value": true},
    {"field": "init_stock", "op": "ge_field", "rhs_field": "floor"}
  ],
  "non_empty_witness": {"floor": -10, "open_bay": true, "init_stock": 0},
  "actual_state": {"floor": -10, "open_bay": true, "init_stock": -2}
}"#,
    )
    .unwrap();

    let domain_bad_path = dir.join("domain_bad.json");
    fs::write(
        &domain_bad_path,
        r#"{
  "schema": "m0-domain-bundle/v1",
  "domain_id": "GENERIC-BAY-V1",
  "rules": [
    {"field": "floor", "op": "ge", "value": 0},
    {"field": "open_bay", "op": "eq", "value": true},
    {"field": "init_stock", "op": "ge_field", "rhs_field": "floor"}
  ],
  "non_empty_witness": {"floor": 0, "open_bay": true, "init_stock": 5},
  "actual_state": {"floor": 0, "open_bay": true, "init_stock": -3}
}"#,
    )
    .unwrap();

    // 1. Valid ask with domain -> exit 0, GroundedDing
    let ok_out = Command::new(wen_m0_bin())
        .args(["ask", "--wenz"])
        .arg(&timing_path)
        .args(["--law", "判同", "--split", "4"])
        .args(["--posit", "甲", "--posit", "甲起", "--posit", "甲规", "--posit", "甲末"])
        .args(["--receipt", &format!("甲={}", ok_receipt_path.display())])
        .args(["--receipt", &format!("甲起={}", ok_receipt_path.display())])
        .args(["--receipt", &format!("甲规={}", ok_receipt_path.display())])
        .args(["--receipt", &format!("甲末={}", ok_receipt_path.display())])
        .arg("--domain")
        .arg(&domain_ok_path)
        .arg("--json")
        .current_dir(repo_root())
        .output()
        .expect("run wen_m0 ask valid");
    assert_eq!(
        ok_out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&ok_out.stderr)
    );
    let ok_stdout = String::from_utf8_lossy(&ok_out.stdout);
    assert!(ok_stdout.contains("\"verdict\":\"GroundedDing\""));
    assert!(ok_stdout.contains("\"domain_id\":\"GENERIC-BAY-V1\""));

    // 2. Domain violation (init_stock = -3 < floor = 0) -> exit 2, ReopenedQue
    let dom_fail = Command::new(wen_m0_bin())
        .args(["ask", "--wenz"])
        .arg(&timing_path)
        .args(["--law", "判同", "--split", "4"])
        .args(["--posit", "甲", "--posit", "甲起", "--posit", "甲规", "--posit", "甲末"])
        .args(["--receipt", &format!("甲={}", ok_receipt_path.display())])
        .args(["--receipt", &format!("甲起={}", ok_receipt_path.display())])
        .args(["--receipt", &format!("甲规={}", ok_receipt_path.display())])
        .args(["--receipt", &format!("甲末={}", ok_receipt_path.display())])
        .arg("--domain")
        .arg(&domain_bad_path)
        .arg("--json")
        .current_dir(repo_root())
        .output()
        .expect("run wen_m0 ask domain violation");
    assert_eq!(dom_fail.status.code(), Some(2));
    let dom_stdout = String::from_utf8_lossy(&dom_fail.stdout);
    assert!(dom_stdout.contains("\"verdict\":\"ReopenedQue\""));
    assert!(dom_stdout.contains("\"kind\":\"DomainViolation\""));

    // 3. Ambiguous multi-answer situation -> exit 2, AmbiguousAnswers + full candidates array
    let ambig = Command::new(wen_m0_bin())
        .args(["ask", "--wenz"])
        .arg(&timing_path)
        .args(["--law", "判同", "--split", "4"])
        .args([
            "--posit", "甲", "--posit", "甲起", "--posit", "甲规", "--posit", "甲末",
            "--posit", "乙", "--posit", "乙起", "--posit", "乙规", "--posit", "乙末",
        ])
        .arg("--json")
        .current_dir(repo_root())
        .output()
        .expect("run wen_m0 ask ambiguous");
    assert_eq!(ambig.status.code(), Some(2));
    let ambig_stdout = String::from_utf8_lossy(&ambig.stdout);
    assert!(ambig_stdout.contains("\"verdict\":\"AmbiguousAnswers\""));
    assert!(ambig_stdout.contains("\"index\":1"));

    // 4. Unknown law -> exit 1
    let bad_law = Command::new(wen_m0_bin())
        .args(["ask", "--wenz"])
        .arg(&timing_path)
        .args(["--law", "不存在之律", "--split", "1"])
        .current_dir(repo_root())
        .output()
        .expect("run wen_m0 ask unknown law");
    assert_eq!(bad_law.status.code(), Some(1));

    // 5. Explain item -> exit 0
    let exp = Command::new(wen_m0_bin())
        .args(["explain", "--wenz"])
        .arg(&timing_path)
        .args(["--item", "判同", "--split", "4", "--render", "both", "--json"])
        .current_dir(repo_root())
        .output()
        .expect("run wen_m0 explain");
    assert_eq!(exp.status.code(), Some(0));
    let exp_stdout = String::from_utf8_lossy(&exp.stdout);
    assert!(exp_stdout.contains("\"pure_li\":true"));
    assert!(exp_stdout.contains("\"wenz_zh\":"));
    assert!(exp_stdout.contains("\"wenz_en\":"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_evolve_with_relative_wenz_path_and_workspace_staleness_lifecycle() {
    let dir = unique_temp_dir("ws_evolve_stale");
    let ws_path = dir.join("ws.json");
    let closed_path = dir.join("closed_bay.wenz");
    let open_path = dir.join("open_bay.wenz");
    let obs_receipt_path = dir.join("obs_ok.json");
    let refuted_receipt_path = dir.join("premise_refuted.json");
    let open_obs_ok_path = dir.join("open_obs_ok.json");
    let open_harvest_ok_path = dir.join("open_harvest_ok.json");
    let open_ext_ok_path = dir.join("open_ext_ok.json");
    let proposal_dir = dir.join("proposals");
    fs::create_dir_all(&proposal_dir).unwrap();
    let proposal_path = proposal_dir.join("evolve.json");

    fs::write(&closed_path, CLOSED_BAY_WENZ).unwrap();
    fs::write(&open_path, OPEN_BAY_EVOLVED_WENZ).unwrap();
    fs::write(
        &obs_receipt_path,
        format!(
            r#"{{"schema":"m0-receipt/v1","status":"verified","item_name":"蟹湾实","digest_hex":"{}"}}"#,
            "11".repeat(32)
        ),
    )
    .unwrap();
    fs::write(
        &refuted_receipt_path,
        r#"{"schema":"m0-receipt/v1","status":"refuted","item_name":"蟹湾闭假","residual_exact":"28000/2477","threshold_exact":"1/1","note":"closed bay refuted"}"#,
    )
    .unwrap();

    let verified_hex = "22".repeat(32);
    for (p, item) in [
        (&open_obs_ok_path, "蟹开湾实"),
        (&open_harvest_ok_path, "蟹捕捞证"),
        (&open_ext_ok_path, "蟹外损证"),
    ] {
        fs::write(
            p,
            format!(
                r#"{{"schema":"m0-receipt/v1","status":"verified","item_name":"{item}","digest_hex":"{verified_hex}"}}"#
            ),
        )
        .unwrap();
    }

    // Proposal uses relative `../open_bay.wenz` resolved against proposal.json's parent dir.
    let proposal_json = format!(
        r#"{{
  "schema": "m0-evolution-proposal/v1",
  "untrusted_source": true,
  "superseded_law_name": "闭湾稳态律",
  "new_law_name": "开湾平衡律",
  "new_split_at": 3,
  "new_posit_names": ["蟹开湾实", "蟹捕捞证", "蟹外损证"],
  "evolved_wenz_path": "../open_bay.wenz",
  "evolved_wenz_source": null,
  "skin": "zh",
  "verified_receipts": [
    {{"item_name": "蟹开湾实", "receipt": {{"schema": "m0-receipt/v1", "status": "verified", "digest_hex": "{verified_hex}"}}}},
    {{"item_name": "蟹捕捞证", "receipt": {{"schema": "m0-receipt/v1", "status": "verified", "digest_hex": "{verified_hex}"}}}},
    {{"item_name": "蟹外损证", "receipt": {{"schema": "m0-receipt/v1", "status": "verified", "digest_hex": "{verified_hex}"}}}}
  ],
  "dropped_keys": ["non_harvest_mortality"],
  "recovered_keys": ["non_harvest_mortality"],
  "explicit_collision_reason": null,
  "mdl_before": 6,
  "mdl_after": 1,
  "reuse_count": 4
}}"#
    );
    fs::write(&proposal_path, &proposal_json).unwrap();
    assert!(parse_evolution_proposal_json(&proposal_json).is_ok());

    // Negative test: untrusted_source: false rejected.
    let bad_prop = proposal_json.replace("\"untrusted_source\": true", "\"untrusted_source\": false");
    assert!(matches!(
        parse_evolution_proposal_json(&bad_prop),
        Err(ReceiptParseError::InconsistentStatus(_))
    ));

    // 1. workspace init + add-wenz + attach-receipt + status
    let init_out = Command::new(wen_m0_bin())
        .arg("workspace")
        .arg("init")
        .arg(&ws_path)
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert_eq!(init_out.status.code(), Some(0));

    let add_out = Command::new(wen_m0_bin())
        .arg("workspace")
        .arg("add-wenz")
        .arg(&ws_path)
        .arg(&closed_path)
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert_eq!(add_out.status.code(), Some(0));

    for (item, rpath) in [("蟹湾实", &obs_receipt_path), ("蟹湾闭假", &refuted_receipt_path)] {
        let att = Command::new(wen_m0_bin())
            .arg("workspace")
            .arg("attach-receipt")
            .arg(&ws_path)
            .arg(item)
            .arg(rpath)
            .current_dir(repo_root())
            .output()
            .unwrap();
        assert_eq!(att.status.code(), Some(0));
    }

    let st1 = Command::new(wen_m0_bin())
        .arg("workspace")
        .arg("status")
        .arg(&ws_path)
        .arg("--json")
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert_eq!(st1.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&st1.stdout).contains("\"overall_status\":\"OK\""));

    // 2. evolve --workspace -> exit 0 and persists retirement + evolution into ws.json
    let ev_out = Command::new(wen_m0_bin())
        .arg("evolve")
        .arg("--workspace")
        .arg(&ws_path)
        .args(["--law", "闭湾稳态律", "--split", "2", "--posit", "蟹湾实", "--posit", "蟹湾闭假"])
        .arg("--proposal")
        .arg(&proposal_path)
        .arg("--json")
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert_eq!(
        ev_out.status.code(),
        Some(0),
        "evolve stderr: {}",
        String::from_utf8_lossy(&ev_out.stderr)
    );
    let ev_stdout = String::from_utf8_lossy(&ev_out.stdout);
    assert!(ev_stdout.contains("\"status\":\"EvolvedAndVerified\""));

    // Confirm retired law shows retired=true when explained from persisted workspace!
    let exp_old = Command::new(wen_m0_bin())
        .arg("explain")
        .arg("--workspace")
        .arg(&ws_path)
        .args(["--item", "闭湾稳态律", "--json"])
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert_eq!(exp_old.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&exp_old.stdout).contains("\"retired\":true"));

    // Attach verified receipts for the evolved open-bay items and verify ask --workspace succeeds (exit 0).
    for (item, rpath) in [
        ("蟹开湾实", &open_obs_ok_path),
        ("蟹捕捞证", &open_harvest_ok_path),
        ("蟹外损证", &open_ext_ok_path),
    ] {
        let att = Command::new(wen_m0_bin())
            .arg("workspace")
            .arg("attach-receipt")
            .arg(&ws_path)
            .arg(item)
            .arg(rpath)
            .current_dir(repo_root())
            .output()
            .unwrap();
        assert_eq!(att.status.code(), Some(0));
    }

    let ask_open = Command::new(wen_m0_bin())
        .arg("ask")
        .arg("--workspace")
        .arg(&ws_path)
        .args([
            "--law",
            "开湾平衡律",
            "--split",
            "3",
            "--posit",
            "蟹开湾实",
            "--posit",
            "蟹捕捞证",
            "--posit",
            "蟹外损证",
            "--json",
        ])
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert_eq!(
        ask_open.status.code(),
        Some(0),
        "ask open stderr: {}",
        String::from_utf8_lossy(&ask_open.stderr)
    );
    assert!(String::from_utf8_lossy(&ask_open.stdout).contains("\"verdict\":\"GroundedDing\""));

    // 3. Mutate open_obs_ok.json on disk -> workspace status detects STALE, and ask --workspace
    //    automatically converts drifted receipt into EmpiricalReceipt::Stale -> ReopenedQue (exit 2)!
    fs::write(
        &open_obs_ok_path,
        format!(
            r#"{{"schema":"m0-receipt/v1","status":"verified","item_name":"蟹开湾实","digest_hex":"{}"}}"#,
            "33".repeat(32)
        ),
    )
    .unwrap();

    let st_stale = Command::new(wen_m0_bin())
        .arg("workspace")
        .arg("status")
        .arg(&ws_path)
        .arg("--json")
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert_eq!(st_stale.status.code(), Some(0));
    let st_stale_out = String::from_utf8_lossy(&st_stale.stdout);
    assert!(st_stale_out.contains("\"overall_status\":\"STALE\""));
    assert!(st_stale_out.contains("\"status\":\"STALE\""));

    let ask_drifted = Command::new(wen_m0_bin())
        .arg("ask")
        .arg("--workspace")
        .arg(&ws_path)
        .args([
            "--law",
            "开湾平衡律",
            "--split",
            "3",
            "--posit",
            "蟹开湾实",
            "--posit",
            "蟹捕捞证",
            "--posit",
            "蟹外损证",
            "--json",
        ])
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert_eq!(ask_drifted.status.code(), Some(2));
    let ask_drifted_out = String::from_utf8_lossy(&ask_drifted.stdout);
    assert!(ask_drifted_out.contains("\"verdict\":\"ReopenedQue\""));
    assert!(ask_drifted_out.contains("\"kind\":\"StaleReceipt\""));

    // 4. Mutate a .wenz source on disk -> workspace status detects STALE, ask --workspace fails closed (exit 1).
    fs::write(&open_path, format!("{OPEN_BAY_EVOLVED_WENZ}\n")).unwrap();
    let st_wenz_stale = Command::new(wen_m0_bin())
        .arg("workspace")
        .arg("status")
        .arg(&ws_path)
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert!(String::from_utf8_lossy(&st_wenz_stale.stdout).contains("STALE"));

    let ask_wenz_stale = Command::new(wen_m0_bin())
        .arg("ask")
        .arg("--workspace")
        .arg(&ws_path)
        .args(["--law", "开湾平衡律", "--split", "3"])
        .current_dir(repo_root())
        .output()
        .unwrap();
    assert_eq!(ask_wenz_stale.status.code(), Some(1));

    let _ = fs::remove_dir_all(&dir);
}
