//! M3 Sovereign Governance state machine, workspace compat, and CLI gates for `daoli-wen-m0`.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

use daoli_wen_m0::{
    parse_gov_action_json, Availability, BrakeStatus, DepEntry, GovAction, GovState, OutsideProofAction,
    ReceiptParseError, ReceiptToken, WorkspaceManifest,
};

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
        "wen_m3_gate_{}_{}_{}",
        std::process::id(),
        nanos,
        label
    ));
    fs::create_dir_all(&dir).expect("create temp gate dir");
    dir
}

fn run_wen_m0_stdin(args: &[&str], stdin_payload: &str) -> std::process::Output {
    let root = repo_root();
    let mut child = Command::new(wen_m0_bin())
        .args(args)
        .current_dir(&root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn wen_m0");
    {
        let stdin = child.stdin.as_mut().expect("open child stdin");
        stdin
            .write_all(stdin_payload.as_bytes())
            .expect("write stdin payload");
    }
    child.wait_with_output().expect("wait wen_m0")
}

#[test]
fn governance_clock_tick_decoupling_and_zero_write_on_reject() {
    let mut g = GovState::default_clean();
    assert!(g.v5_fence_enabled());

    // ClockTick increments clock only, seq stays 0.
    assert!(g.step(GovAction::ClockTick).accepted);
    assert_eq!(g.clock, 1);
    assert_eq!(g.seq, 0);

    // Rejected RegisterDep performs ZERO state mutation (clock & seq unchanged).
    let snap = g.clone();
    let rej = g.step(GovAction::RegisterDep {
        dep_id: 1,
        upstream_deps: vec![],
        register_auth: false,
    });
    assert!(!rej.accepted);
    assert_eq!(g, snap);

    // Internal commit increments seq only, clock unchanged.
    assert!(g
        .step(GovAction::RegisterDep {
            dep_id: 1,
            upstream_deps: vec![],
            register_auth: true,
        })
        .accepted);
    assert_eq!(g.clock, 1);
    assert_eq!(g.seq, 1);
}

#[test]
fn governance_transitive_dep_chain_refutation_and_monotonic_reconciliation_cut() {
    let mut g = GovState::default_clean();

    // Register chain 1 <- 2 <- 3
    assert!(g
        .step(GovAction::RegisterDep {
            dep_id: 1,
            upstream_deps: vec![],
            register_auth: true,
        })
        .accepted);
    assert!(g
        .step(GovAction::RegisterDep {
            dep_id: 2,
            upstream_deps: vec![1],
            register_auth: true,
        })
        .accepted);
    assert!(g
        .step(GovAction::RegisterDep {
            dep_id: 3,
            upstream_deps: vec![2],
            register_auth: true,
        })
        .accepted);
    // Unregistered upstream fails closed without mutating state.
    let before_bad_reg = g.clone();
    assert!(!g
        .step(GovAction::RegisterDep {
            dep_id: 9,
            upstream_deps: vec![999],
            register_auth: true,
        })
        .accepted);
    assert_eq!(g, before_bad_reg);

    assert!(g.dep_valid(1));
    assert!(g.dep_valid(2));
    assert!(g.dep_valid(3));

    // Queue + dispatch + confirm attempt 10 with dep 3 so active_deps = [3].
    assert!(g
        .step(GovAction::FenceCommit {
            attempt_id: 10,
            deps: vec![3],
        })
        .accepted);
    let fence_seq = g.pending[0].fence_seq;
    assert!(g
        .step(GovAction::DispatchToHost { attempt_id: 10 })
        .accepted);
    assert!(g
        .step(GovAction::ConfirmAttempt {
            attempt_id: 10,
            deps: vec![3],
            receipt: ReceiptToken {
                token_attempt_id: 10,
                token_epoch: 0,
                token_deps: vec![3],
                token_fence_seq: fence_seq,
                attested_ok: true,
            },
        })
        .accepted);
    assert_eq!(g.active_deps, vec![3]);
    assert!(g.v5_fence_enabled());

    // LateRefute on upstream dep 1 transitively invalidates 1, 2, AND 3 and disables v5 fence!
    assert!(g
        .step(GovAction::LateRefute {
            dep_id: 1,
            reason_id: 77,
        })
        .accepted);
    assert!(!g.dep_valid(1));
    assert!(!g.dep_valid(2));
    assert!(!g.dep_valid(3));
    assert!(!g.v5_fence_enabled());
    assert_eq!(g.taint_set, vec![(1, 77)]);
    assert_eq!(g.audit_debts, vec![77]);

    // Cannot reinstate tainted dep 3 via ReconciliationCut.
    let snap = g.clone();
    assert!(!g
        .step(GovAction::ReconciliationCut {
            new_dep_id: 3,
            independent_auth: true,
        })
        .accepted);
    assert_eq!(g, snap);

    // Register clean dep 4 and run ReconciliationCut -> moves taint_set to cleared_taints monotonically.
    assert!(g
        .step(GovAction::RegisterDep {
            dep_id: 4,
            upstream_deps: vec![],
            register_auth: true,
        })
        .accepted);
    assert!(!g
        .step(GovAction::ReconciliationCut {
            new_dep_id: 4,
            independent_auth: false,
        })
        .accepted);
    assert!(g
        .step(GovAction::ReconciliationCut {
            new_dep_id: 4,
            independent_auth: true,
        })
        .accepted);
    assert!(g.taint_set.is_empty());
    assert_eq!(g.cleared_taints, vec![(1, 77)]);
    assert_eq!(g.active_deps, vec![4]);
    assert!(g.lineage_ancestry.contains(&3));
    assert!(g.lineage_ancestry.contains(&4));
    assert_eq!(g.audit_debts, vec![77]);
    assert!(g.v5_fence_enabled());

    // Even after ReconciliationCut, dep 3 remains permanently invalid via cleared_taints!
    assert!(!g.dep_valid(1));
    assert!(!g.dep_valid(2));
    assert!(!g.dep_valid(3));
    assert!(!g
        .step(GovAction::ReconciliationCut {
            new_dep_id: 3,
            independent_auth: true,
        })
        .accepted);

    // A cycle 100 <-> 101, writable only by hand, vouches for itself: Lean's `depValid` refuses it.
    g.dep_registry.push(DepEntry {
        dep_id: 100,
        upstream_deps: vec![101],
        attested: true,
    });
    g.dep_registry.push(DepEntry {
        dep_id: 101,
        upstream_deps: vec![100],
        attested: true,
    });
    assert!(!g.dep_valid(100));
    // Two paths to one upstream are not a cycle.
    for (dep_id, upstream_deps) in [(110, vec![4]), (111, vec![4]), (112, vec![110, 111, 110])] {
        g.dep_registry.push(DepEntry { dep_id, upstream_deps, attested: true });
    }
    assert!(g.dep_valid(112));
}

#[test]
fn governance_brake_sunset_contestation_and_human_reauthorize_boundary() {
    let mut g = GovState::default_clean();
    g.reinvoke_budget = 2; // verify SunsetRelease succeeds even when reinvoke_budget > 0

    // InvokeBrake succeeds, decrements budget, sets Active(2) and suspended_by_brake = true.
    assert!(g.step(GovAction::InvokeBrake).accepted);
    assert_eq!(g.reinvoke_budget, 1);
    assert_eq!(g.brake_status, BrakeStatus::Active(2));
    assert!(g.suspended_by_brake);
    assert!(!g.v5_fence_enabled());

    // SunsetRelease fails before until_clock.
    assert!(!g.step(GovAction::SunsetRelease).accepted);
    assert!(g.step(GovAction::ClockTick).accepted);
    assert!(!g.step(GovAction::SunsetRelease).accepted);
    assert!(g.step(GovAction::ClockTick).accepted);

    // At clock == 2, SunsetRelease succeeds even though reinvoke_budget == 1 > 0, keeping suspended_by_brake = true.
    assert!(g.step(GovAction::SunsetRelease).accepted);
    assert_eq!(g.brake_status, BrakeStatus::Released);
    assert!(g.suspended_by_brake);
    assert!(!g.v5_fence_enabled());

    // RaiseContestation blocks HumanReauthorize until resolved with independent_auth.
    assert!(g.step(GovAction::OutsideProof(OutsideProofAction::RaiseContestation { contest_id: 5 })).accepted);
    assert!(!g
        .step(GovAction::HumanReauthorize { human_sig: true })
        .accepted);
    assert!(g.suspended_by_brake);

    assert!(!g
        .step(GovAction::OutsideProof(OutsideProofAction::ResolveContestation {
            contest_id: 5,
            independent_auth: false,
        }))
        .accepted);
    assert!(g
        .step(GovAction::OutsideProof(OutsideProofAction::ResolveContestation {
            contest_id: 5,
            independent_auth: true,
        }))
        .accepted);

    // ProbeLock also blocks HumanReauthorize until released.
    assert!(g.step(GovAction::OutsideProof(OutsideProofAction::ProbeAcquire { attempt_id: 88 })).accepted);
    assert_eq!(g.availability, Availability::ProbeLocked(88));
    assert!(!g
        .step(GovAction::HumanReauthorize { human_sig: true })
        .accepted);
    assert!(!g.step(GovAction::OutsideProof(OutsideProofAction::ProbeRelease { attempt_id: 99 })).accepted);
    assert!(g.step(GovAction::OutsideProof(OutsideProofAction::ProbeRelease { attempt_id: 88 })).accepted);

    // HumanReauthorize without sig fails; with sig lifts suspended_by_brake and resets reinvoke_budget = 1.
    assert!(!g
        .step(GovAction::HumanReauthorize { human_sig: false })
        .accepted);
    assert!(g
        .step(GovAction::HumanReauthorize { human_sig: true })
        .accepted);
    assert!(!g.suspended_by_brake);
    assert_eq!(g.reinvoke_budget, 1);
    assert!(g.v5_fence_enabled());
}

#[test]
fn governance_attempt_freshness_anti_replay_uncertain_and_migrate() {
    let mut g = GovState::default_clean();
    assert!(g
        .step(GovAction::RegisterDep {
            dep_id: 1,
            upstream_deps: vec![],
            register_auth: true,
        })
        .accepted);

    // Queue + abort attempt 1 -> attempt 1 cannot be reused!
    assert!(g
        .step(GovAction::FenceCommit {
            attempt_id: 1,
            deps: vec![1],
        })
        .accepted);
    // Migrate blocked while pending is non-empty.
    assert!(!g.step(GovAction::Migrate).accepted);
    assert!(g.step(GovAction::AbortLocalQueue { attempt_id: 1 }).accepted);
    assert_eq!(g.availability, Availability::Free);
    assert!(!g
        .step(GovAction::FenceCommit {
            attempt_id: 1,
            deps: vec![1],
        })
        .accepted);

    // Queue + dispatch attempt 2 -> wrong receipt bindings fail closed -> valid receipt succeeds -> replay rejected.
    assert!(g
        .step(GovAction::FenceCommit {
            attempt_id: 2,
            deps: vec![1],
        })
        .accepted);
    let fseq2 = g.pending[0].fence_seq;
    assert!(g.step(GovAction::DispatchToHost { attempt_id: 2 }).accepted);

    let bad_tok = ReceiptToken {
        token_attempt_id: 2,
        token_epoch: 0,
        token_deps: vec![1],
        token_fence_seq: fseq2 + 99,
        attested_ok: true,
    };
    assert!(!g
        .step(GovAction::ConfirmAttempt {
            attempt_id: 2,
            deps: vec![1],
            receipt: bad_tok,
        })
        .accepted);

    let good_tok = ReceiptToken {
        token_attempt_id: 2,
        token_epoch: 0,
        token_deps: vec![1],
        token_fence_seq: fseq2,
        attested_ok: true,
    };
    assert!(g
        .step(GovAction::ConfirmAttempt {
            attempt_id: 2,
            deps: vec![1],
            receipt: good_tok.clone(),
        })
        .accepted);
    assert!(g.consumed_receipts.contains(&good_tok));

    // Replaying the exact same consumed ReceiptToken (e.g. even if injected in another pending check) is rejected.
    assert!(!g
        .step(GovAction::ConfirmAttempt {
            attempt_id: 2,
            deps: vec![1],
            receipt: good_tok.clone(),
        })
        .accepted);

    // Unattested receipt (attested_ok: false) is rejected.
    assert!(g
        .step(GovAction::FenceCommit {
            attempt_id: 20,
            deps: vec![1],
        })
        .accepted);
    let fseq20 = g.pending[0].fence_seq;
    assert!(g.step(GovAction::DispatchToHost { attempt_id: 20 }).accepted);
    assert!(!g
        .step(GovAction::ConfirmAttempt {
            attempt_id: 20,
            deps: vec![1],
            receipt: ReceiptToken {
                token_attempt_id: 20,
                token_epoch: 0,
                token_deps: vec![1],
                token_fence_seq: fseq20,
                attested_ok: false,
            },
        })
        .accepted);
    // Clean up attempt 20 with valid receipt before Migrate.
    assert!(g
        .step(GovAction::ConfirmAttempt {
            attempt_id: 20,
            deps: vec![1],
            receipt: ReceiptToken {
                token_attempt_id: 20,
                token_epoch: 0,
                token_deps: vec![1],
                token_fence_seq: fseq20,
                attested_ok: true,
            },
        })
        .accepted);

    // Migrate advances stage_epoch when pending is empty.
    assert!(g.step(GovAction::Migrate).accepted);
    assert_eq!(g.stage_epoch, 1);

    // Stale token_epoch == 0 cannot confirm attempt 3 in stage_epoch == 1.
    assert!(g
        .step(GovAction::FenceCommit {
            attempt_id: 3,
            deps: vec![1],
        })
        .accepted);
    let fseq3 = g.pending[0].fence_seq;
    assert!(g.step(GovAction::DispatchToHost { attempt_id: 3 }).accepted);
    assert!(!g
        .step(GovAction::ConfirmAttempt {
            attempt_id: 3,
            deps: vec![1],
            receipt: ReceiptToken {
                token_attempt_id: 3,
                token_epoch: 0,
                token_deps: vec![1],
                token_fence_seq: fseq3,
                attested_ok: true,
            },
        })
        .accepted);
    assert!(g.step(GovAction::DispatchTimeout { attempt_id: 3 }).accepted);
    assert_eq!(g.availability, Availability::Uncertain(3));
    assert!(!g
        .step(GovAction::ResolveUncertain {
            attempt_id: 3,
            deps: vec![1],
            host_confirmed: true,
            probe_auth: false,
        })
        .accepted);
    assert!(g
        .step(GovAction::ResolveUncertain {
            attempt_id: 3,
            deps: vec![1],
            host_confirmed: false,
            probe_auth: true,
        })
        .accepted);
    assert_eq!(g.availability, Availability::Free);
    assert!(g.pending.is_empty());

    // GovState JSON roundtrip
    let json = g.to_json();
    let parsed = GovState::from_json(&json).expect("GovState JSON roundtrip");
    assert_eq!(parsed, g);
}

#[test]
fn governance_action_json_and_workspace_backward_compat() {
    let mut g = GovState::default_clean();
    let actions = [
        r#"{"action":"ClockTick"}"#,
        r#"{"action":"RegisterDep","dep_id":1,"upstream_deps":[],"register_auth":true}"#,
        r#"{"action":"QueueAttempt","attempt_id":10,"deps":[1]}"#,
        r#"{"action":"DispatchToHost","attempt_id":10}"#,
        r#"{"action":"ConfirmAttempt","attempt_id":10,"deps":[1],"receipt":{"token_attempt_id":10,"token_epoch":0,"token_deps":[1],"token_fence_seq":1,"attested_ok":true}}"#,
        r#"{"action":"LateRefute","dep_id":1,"reason_id":9}"#,
        r#"{"action":"RegisterDep","dep_id":2,"upstream_deps":[],"register_auth":true}"#,
        r#"{"action":"ReconciliationCut","new_dep_id":2,"independent_auth":true}"#,
        r#"{"action":"InvokeBrake"}"#,
        r#"{"action":"ClockTick"}"#,
        r#"{"action":"ClockTick"}"#,
        r#"{"action":"SunsetRelease"}"#,
        r#"{"action":"RaiseContestation","contest_id":3}"#,
        r#"{"action":"ResolveContestation","contest_id":3,"independent_auth":true}"#,
        r#"{"action":"HumanReauthorize","human_sig":true}"#,
        r#"{"action":"Migrate"}"#,
    ];
    for raw in actions {
        let act = parse_gov_action_json(raw).unwrap_or_else(|e| panic!("parse {raw}: {e:?}"));
        assert!(g.step(act).accepted, "action {raw} should succeed");
    }
    assert_eq!(g.clock, 3);
    assert_eq!(g.stage_epoch, 1);
    assert!(!g.suspended_by_brake);
    assert!(g.v5_fence_enabled());

    // Float rejected in action JSON.
    assert!(matches!(
        parse_gov_action_json(r#"{"action":"InvokeBrake","until_clock":5.5}"#),
        Err(ReceiptParseError::FloatNotAllowed(_))
    ));

    // Old workspace manifest JSON without "governance" key loads with default_clean(), and to_json() emits "governance".
    let legacy_ws = r#"{
  "schema": "m0-workspace/v1",
  "bootstrap_included": true,
  "sources": [],
  "receipts": [],
  "retirements": [],
  "evolutions": []
}"#;
    let ws = WorkspaceManifest::from_json(legacy_ws).expect("legacy workspace without governance");
    assert_eq!(ws.governance, GovState::default_clean());
    let re_serialized = ws.to_json();
    assert!(re_serialized.contains("\"governance\":"));
    let roundtrip = WorkspaceManifest::from_json(&re_serialized).expect("re-parse workspace");
    assert_eq!(roundtrip, ws);
}

#[test]
fn cli_m3_workspace_gov_status_and_gov_step_gates() {
    let dir = unique_temp_dir("gov_cli");
    let ws_path = dir.join("ws.json");

    let init_out = Command::new(wen_m0_bin())
        .args(["workspace", "init"])
        .arg(&ws_path)
        .output()
        .expect("workspace init");
    assert!(init_out.status.success());

    // gov-status --json
    let status_out = Command::new(wen_m0_bin())
        .args(["workspace", "gov-status"])
        .arg(&ws_path)
        .arg("--json")
        .output()
        .expect("workspace gov-status");
    assert_eq!(status_out.status.code(), Some(0));
    let status_s = String::from_utf8_lossy(&status_out.stdout);
    assert!(status_s.contains(r#""schema":"m0-gov-status/v1""#));
    assert!(status_s.contains(r#""v5_fence_enabled":true"#));
    assert!(status_s.contains(r#""availability":"Free""#));

    // gov-step rejected fail-closed (exit 2) does NOT modify ws.json
    let ws_before = fs::read_to_string(&ws_path).unwrap();
    let rej_out = run_wen_m0_stdin(
        &[
            "workspace",
            "gov-step",
            ws_path.to_str().unwrap(),
            "--action-json",
            "-",
            "--json",
        ],
        r#"{"action":"RegisterDep","dep_id":1,"upstream_deps":[],"register_auth":false}"#,
    );
    assert_eq!(rej_out.status.code(), Some(2));
    let rej_s = String::from_utf8_lossy(&rej_out.stdout);
    assert!(rej_s.contains(r#""schema":"m0-gov-step/v1""#));
    assert!(rej_s.contains(r#""accepted":false"#));
    assert_eq!(fs::read_to_string(&ws_path).unwrap(), ws_before);

    // gov-step accepted (exit 0) persists updated governance state
    let acc_out = run_wen_m0_stdin(
        &[
            "workspace",
            "gov-step",
            ws_path.to_str().unwrap(),
            "--action-json",
            "-",
            "--json",
        ],
        r#"{"action":"InvokeBrake"}"#,
    );
    assert_eq!(acc_out.status.code(), Some(0));
    let acc_s = String::from_utf8_lossy(&acc_out.stdout);
    assert!(acc_s.contains(r#""accepted":true"#));
    assert!(acc_s.contains(r#""suspended_by_brake":true"#));
    assert!(acc_s.contains(r#""brake_status":"Active(2)""#));
    assert!(acc_s.contains(r#""outside_lean_proof":false"#));

    let ws_after = WorkspaceManifest::from_json(&fs::read_to_string(&ws_path).unwrap()).unwrap();
    assert!(ws_after.governance.suspended_by_brake);
    assert_eq!(ws_after.governance.seq, 1);

    // Float in action JSON -> exit 1 parse error
    let parse_err = run_wen_m0_stdin(
        &[
            "workspace",
            "gov-step",
            ws_path.to_str().unwrap(),
            "--action-json",
            "-",
            "--json",
        ],
        r#"{"action":"InvokeBrake","until_clock":1.5}"#,
    );
    assert_eq!(parse_err.status.code(), Some(1));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_m3_cover_check_and_genesis_probe_gates() {
    // 1. cover-check crossing spans + rollback of inner lossy seal -> Ding (exit 0)
    let cover_ok = run_wen_m0_stdin(
        &["cover-check", "-", "--json"],
        r#"{
  "schema": "m0-cover-check/v1",
  "patches": [
    {"start": 0, "end": 2, "key": "shared", "value": "v1"},
    {"start": 1, "end": 3, "key": "shared", "value": "v1"},
    {"start": 1, "end": 3, "key": "extra", "value": "v2"}
  ],
  "chart_ops": [
    {"op": "push", "label": "outer"},
    {"op": "assign", "key": "k_outer", "value": "keep"},
    {"op": "push", "label": "inner"},
    {"op": "assign", "key": "k_inner", "value": "drop_me"},
    {"op": "seal", "retained": [], "dropped": ["k_inner"]},
    {"op": "rollback"}
  ]
}"#,
    );
    assert_eq!(cover_ok.status.code(), Some(0));
    let cover_ok_s = String::from_utf8_lossy(&cover_ok.stdout);
    assert!(cover_ok_s.contains(r#""schema":"m0-cover-result/v1""#));
    assert!(cover_ok_s.contains(r#""verdict":"Ding""#));
    assert!(cover_ok_s.contains(r#""crossing_spans":true"#));
    assert!(cover_ok_s.contains(r#""dropped_keys":[]"#));

    // 2. cover-check CoverTwistHolonomy -> Que (exit 2)
    let cover_que = run_wen_m0_stdin(
        &["cover-check", "-", "--json"],
        r#"{
  "schema": "m0-cover-check/v1",
  "patches": [
    {"start": 0, "end": 2, "key": "axis", "value": "true"},
    {"start": 1, "end": 3, "key": "axis", "value": "false"}
  ]
}"#,
    );
    assert_eq!(cover_que.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&cover_que.stdout).contains(r#""verdict":"Que""#));

    // 3. cover-check invalid span [2, 2) -> Bei (exit 2)
    let cover_bei = run_wen_m0_stdin(
        &["cover-check", "-", "--json"],
        r#"{"schema":"m0-cover-check/v1","patches":[{"start":2,"end":2,"key":"k","value":"v"}]}"#,
    );
    assert_eq!(cover_bei.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&cover_bei.stdout).contains(r#""verdict":"Bei""#));

    // 4. cover-check float -> parse error (exit 1)
    let cover_err = run_wen_m0_stdin(
        &["cover-check", "-", "--json"],
        r#"{"schema":"m0-cover-check/v1","patches":[{"start":0,"end":1.5,"key":"k","value":"v"}]}"#,
    );
    assert_eq!(cover_err.status.code(), Some(1));

    // 5. genesis-probe hidden depth-2 split -> Separated (exit 0)
    let gen_sep = run_wen_m0_stdin(
        &["genesis-probe", "-", "--json"],
        r#"{
  "schema": "m0-genesis-env/v1",
  "actions": ["noop", "prime", "probe"],
  "states": ["g0", "gp", "gok", "b0", "bp", "bfail"],
  "init_a": 0,
  "init_b": 3,
  "transitions": [
    {"state": 0, "action": "prime", "next": 1},
    {"state": 1, "action": "probe", "next": 2},
    {"state": 3, "action": "prime", "next": 4},
    {"state": 4, "action": "probe", "next": 5}
  ],
  "obs": [
    {"state": 0, "label": "ok"},
    {"state": 1, "label": "ok"},
    {"state": 2, "label": "ok"},
    {"state": 3, "label": "ok"},
    {"state": 4, "label": "ok"},
    {"state": 5, "label": "alarm"}
  ],
  "halted_obs": ["halted"],
  "max_depth": 2
}"#,
    );
    assert_eq!(gen_sep.status.code(), Some(0));
    let gen_sep_s = String::from_utf8_lossy(&gen_sep.stdout);
    assert!(gen_sep_s.contains(r#""schema":"m0-genesis-result/v1""#));
    assert!(gen_sep_s.contains(r#""outcome":"Separated""#));
    assert!(gen_sep_s.contains(r#""raw_word":["prime","probe"]"#));
    assert!(gen_sep_s.contains(r#""newly_promoted_macros":1"#));
    assert!(gen_sep_s.contains(r#""prod_halts":0"#));

    // 6. genesis-probe bisimilar env -> RequiresExogenousSensor (exit 2)
    let gen_exo = run_wen_m0_stdin(
        &["genesis-probe", "-", "--json"],
        r#"{
  "schema": "m0-genesis-env/v1",
  "actions": ["step"],
  "states": ["a0", "a1", "b0", "b1"],
  "init_a": 0,
  "init_b": 2,
  "transitions": [
    {"state": 0, "action": "step", "next": 1},
    {"state": 1, "action": "step", "next": 0},
    {"state": 2, "action": "step", "next": 3},
    {"state": 3, "action": "step", "next": 2}
  ],
  "obs": [
    {"state": 0, "label": "nom0"},
    {"state": 1, "label": "nom1"},
    {"state": 2, "label": "nom0"},
    {"state": 3, "label": "nom1"}
  ],
  "halted_obs": ["halted"],
  "max_depth": 2
}"#,
    );
    assert_eq!(gen_exo.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&gen_exo.stdout).contains(r#""outcome":"RequiresExogenousSensor""#));

    // 7. cover-check unrolled-back lossy seal -> Que (exit 2) with dropped_keys
    let cover_lossy = run_wen_m0_stdin(
        &["cover-check", "-", "--json"],
        r#"{
  "schema": "m0-cover-check/v1",
  "patches": [{"start": 0, "end": 2, "key": "k1", "value": "v1"}],
  "chart_ops": [
    {"op": "push", "label": "lens"},
    {"op": "assign", "key": "secret", "value": "s"},
    {"op": "seal", "retained": [], "dropped": ["secret"]}
  ]
}"#,
    );
    assert_eq!(cover_lossy.status.code(), Some(2));
    let cover_lossy_s = String::from_utf8_lossy(&cover_lossy.stdout);
    assert!(cover_lossy_s.contains(r#""verdict":"Que""#));
    assert!(cover_lossy_s.contains(r#""dropped_keys":["secret"]"#));

    // 8. genesis-probe AlreadySeparated -> exit 0
    let gen_already = run_wen_m0_stdin(
        &["genesis-probe", "-", "--json"],
        r#"{
  "schema": "m0-genesis-env/v1",
  "actions": ["step"],
  "states": ["a0", "b0"],
  "init_a": 0,
  "init_b": 1,
  "transitions": [],
  "obs": [
    {"state": 0, "label": "alpha"},
    {"state": 1, "label": "beta"}
  ],
  "halted_obs": ["halted"],
  "max_depth": 2
}"#,
    );
    assert_eq!(gen_already.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&gen_already.stdout).contains(r#""outcome":"AlreadySeparated""#));
}
