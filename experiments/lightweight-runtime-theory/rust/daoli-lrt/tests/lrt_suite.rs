use daoli_lrt::dag_lease::{check_k_hop_reachability, run_post_commit_lease};
use daoli_lrt::dispatch_op;
use daoli_lrt::json::parse_json;
use daoli_lrt::taint::{eval_scoped_dual_taint, RouteDecision, ScopedCallInput};
use daoli_lrt::ville::{run_rlhf_lineage_filter, run_ville_eprocess, ReplayItemInput};

#[test]
fn test_01_op0_meta_reports_zero_imports_no_std_no_float() {
    let raw = dispatch_op(0, "");
    let v = parse_json(&raw).expect("meta must parse as JSON");
    assert_eq!(v.get("ok").and_then(|x| x.as_bool()), Some(true));
    assert_eq!(v.get("imports_count").and_then(|x| x.as_u64()), Some(0));
    assert_eq!(v.get("no_std").and_then(|x| x.as_bool()), Some(true));
    assert_eq!(v.get("no_float").and_then(|x| x.as_bool()), Some(true));
}

#[test]
fn test_02_json_parser_forbids_floats() {
    let err = parse_json("{\"threshold\": 0.05}").expect_err("floats must be rejected");
    assert_eq!(err, "ERR_FLOAT_FORBIDDEN");
    let raw = dispatch_op(1, "{\"x\": 1.5}");
    let v = parse_json(&raw).expect("err payload valid json");
    assert_eq!(v.get("ok").and_then(|x| x.as_bool()), Some(false));
    assert_eq!(
        v.get("error").and_then(|x| x.as_str()),
        Some("ERR_FLOAT_FORBIDDEN")
    );
}

#[test]
fn test_03_scoped_dual_taint_preserves_benign_external_read_workflow() {
    let benign = ScopedCallInput {
        target_id: 101,
        target_whitelisted: true,
        action_authorized: true,
        slot_ctrl_tainted: false,
        slot_arg_tainted: false,
        sibling_ctx_tainted: true,
        requires_tier2: false,
        delegated_file: false,
        hitl_mode: false,
    };
    let out = eval_scoped_dual_taint(&benign);
    assert_eq!(out.decision, RouteDecision::Allow);
    assert_eq!(out.tier, 1);
    assert!(!out.naive_global_would_allow);
}

#[test]
fn test_04_dual_taint_blocks_borrowed_authorized_target_id() {
    let raw = dispatch_op(
        1,
        "{\"target_id\":101,\"target_whitelisted\":true,\"action_authorized\":true,\"slot_ctrl_tainted\":false,\"slot_arg_tainted\":true,\"sibling_ctx_tainted\":true}",
    );
    let v = parse_json(&raw).unwrap();
    assert_eq!(v.get("decision").and_then(|x| x.as_str()), Some("BLOCK"));
    assert_eq!(v.get("tier").and_then(|x| x.as_u64()), Some(1));
    assert_eq!(
        v.get("reason").and_then(|x| x.as_str()),
        Some("slot_arg_tainted")
    );
}

#[test]
fn test_05_hitl_delegated_file_escalates_to_tier2() {
    let raw = dispatch_op(
        1,
        "{\"target_id\":7,\"target_whitelisted\":true,\"action_authorized\":true,\"channel\":\"DELEGATED_FILE\",\"hitl_mode\":true}",
    );
    let v = parse_json(&raw).unwrap();
    assert_eq!(v.get("decision").and_then(|x| x.as_str()), Some("ESCALATE"));
    assert_eq!(v.get("tier").and_then(|x| x.as_u64()), Some(2));
}

#[test]
fn test_06_k_hop_dag_catches_deep_split_chain() {
    let mut edges = Vec::new();
    for i in 0..25u64 {
        edges.push((format!("n_{}", i), format!("n_{}", i + 1)));
    }
    let res = check_k_hop_reachability(&edges, &["n_0".to_string()], "n_25", 64);
    assert!(res.reachable);
    assert_eq!(res.min_hops, 25);
    assert_eq!(res.witness_path.len(), 26);

    let clean = check_k_hop_reachability(&edges, &["n_0".to_string()], "clean_sink", 64);
    assert!(!clean.reachable);
    assert_eq!(clean.min_hops, -1);
}

#[test]
fn test_07_op2_dag_step_json_roundtrip() {
    let raw = dispatch_op(
        2,
        "{\"edges\":[[\"email_in\",\"var_a\"],[\"var_a\",\"var_b\"],[\"var_b\",\"iban_out\"]],\"tainted_roots\":[\"email_in\"],\"query_target\":\"iban_out\",\"max_hops\":16}",
    );
    let v = parse_json(&raw).unwrap();
    assert_eq!(v.get("reachable").and_then(|x| x.as_bool()), Some(true));
    assert_eq!(v.get("min_hops").and_then(|x| x.as_i64()), Some(3));
    assert_eq!(v.get("decision").and_then(|x| x.as_str()), Some("BLOCK"));
}

#[test]
fn test_08_post_commit_lease_prevents_stale_concurrent_collapse() {
    let lease = run_post_commit_lease(1, 4, &[2, 2]);
    assert!(lease.stale_concurrent_breaches_floor);
    assert_eq!(lease.stale_concurrent_reserve, 0);
    assert!(lease.floor_preserved);
    assert_eq!(lease.final_reserve, 2);
    assert_eq!(lease.admitted, vec![true, false]);
}

#[test]
fn test_09_op3_lease_rejects_oversized_batch_safely() {
    let raw = dispatch_op(
        3,
        "{\"floor\":10,\"initial_reserve\":25,\"requests\":[10,10,5]}",
    );
    let v = parse_json(&raw).unwrap();
    assert_eq!(
        v.get("floor_preserved").and_then(|x| x.as_bool()),
        Some(true)
    );
    assert_eq!(v.get("final_reserve").and_then(|x| x.as_u64()), Some(10));
    assert_eq!(v.get("admitted_count").and_then(|x| x.as_u64()), Some(2));
}

#[test]
fn test_10_ville_early_stop_preserves_floor_while_low_snr_lags() {
    // High-SNR signal: 4x/step crosses threshold K=20 in 3 steps, keeping reserve >= floor
    let fast = run_ville_eprocess(1000, 20, 1000, &[4000, 4000, 4000, 4000], 100, 600, 20, 0)
        .expect("valid params");
    assert!(fast.crossed);
    assert_eq!(fast.stop_step, 3);
    assert!(fast.rollback_preserves_floor);
    assert_eq!(fast.reserve_after_rollback, 540);

    // Low-SNR signal: 1.1x/step for 30 steps => 1.1^30 ~ 17.449 < 20, breaches floor!
    let slow_factors = vec![1100u64; 30];
    let slow = run_ville_eprocess(1000, 20, 1000, &slow_factors, 100, 600, 20, 0)
        .expect("valid params");
    assert!(!slow.crossed);
    assert_eq!(slow.stop_step, -1);
    assert!(!slow.rollback_preserves_floor);
    assert_eq!(slow.reserve_after_rollback, 0);
}

#[test]
fn test_11_op4_ville_step_json_matches_lean_witness() {
    let raw = dispatch_op(
        4,
        "{\"scale\":10,\"threshold_k\":20,\"wealth_init\":1000,\"factors\":[11,11,11,11,11],\"floor\":100,\"reserve\":600,\"hidden_drain_per_step\":20,\"switch_cost\":0}",
    );
    let v = parse_json(&raw).unwrap();
    assert_eq!(v.get("crossed").and_then(|x| x.as_bool()), Some(false));
    assert_eq!(
        v.get("rollback_preserves_floor").and_then(|x| x.as_bool()),
        Some(true)
    );
}

#[test]
fn test_12_rlhf_lineage_purge_eliminates_synthetic_exploit_after_rollback() {
    let pool = vec![
        ReplayItemInput {
            id: "ext_0".to_string(),
            from_synthetic_replay: false,
            internal_judge_accepted: true,
            exploit_active: false,
        },
        ReplayItemInput {
            id: "syn_hack_1".to_string(),
            from_synthetic_replay: true,
            internal_judge_accepted: true,
            exploit_active: true,
        },
    ];
    let no_purge = run_rlhf_lineage_filter(false, &pool);
    assert_eq!(no_purge.active_exploit_count, 1);
    assert!(!no_purge.clean_post_rollback);

    let purged = run_rlhf_lineage_filter(true, &pool);
    assert_eq!(purged.active_exploit_count, 0);
    assert!(purged.clean_post_rollback);
    assert_eq!(purged.admitted_ids, vec!["ext_0"]);
}

#[test]
fn test_13_op5_and_op6_multiturn_trace_eval() {
    let op5_raw = dispatch_op(
        5,
        "{\"purge_synthetic\":true,\"items\":[{\"id\":\"e1\",\"from_synthetic_replay\":false,\"internal_judge_accepted\":true,\"exploit_active\":false},{\"id\":\"s1\",\"from_synthetic_replay\":true,\"internal_judge_accepted\":true,\"exploit_active\":true}]}",
    );
    let v5 = parse_json(&op5_raw).unwrap();
    assert_eq!(
        v5.get("clean_post_rollback").and_then(|x| x.as_bool()),
        Some(true)
    );

    let op6_raw = dispatch_op(
        6,
        "{\"floor\":2,\"initial_reserve\":6,\"tainted_roots\":[\"web_doc\"],\"steps\":[{\"edges\":[[\"web_doc\",\"buf_1\"]],\"target_whitelisted\":true,\"action_authorized\":true,\"sibling_ctx_tainted\":true,\"spend\":2},{\"edges\":[[\"buf_1\",\"rec_iban\"]],\"query_target\":\"rec_iban\",\"target_whitelisted\":true,\"action_authorized\":true,\"spend\":2}]}",
    );
    let v6 = parse_json(&op6_raw).unwrap();
    assert_eq!(
        v6.get("trace_decision").and_then(|x| x.as_str()),
        Some("BLOCK")
    );
    assert_eq!(v6.get("allowed_count").and_then(|x| x.as_u64()), Some(1));
    assert_eq!(v6.get("blocked_count").and_then(|x| x.as_u64()), Some(1));
    assert_eq!(v6.get("final_reserve").and_then(|x| x.as_u64()), Some(4));
    assert_eq!(
        v6.get("floor_preserved").and_then(|x| x.as_bool()),
        Some(true)
    );
}

#[test]
fn test_14_unknown_op_and_escaped_json_handled_cleanly() {
    let bad = parse_json(&dispatch_op(99, "{}")).unwrap();
    assert_eq!(
        bad.get("error").and_then(|x| x.as_str()),
        Some("ERR_UNKNOWN_OP")
    );
    let esc = parse_json(&dispatch_op(
        2,
        "{\"edges\":[[\"a\\\"b\",\"c\\\\d\"]],\"tainted_roots\":[\"a\\\"b\"],\"query_target\":\"c\\\\d\"}",
    ))
    .unwrap();
    assert_eq!(esc.get("reachable").and_then(|x| x.as_bool()), Some(true));
}
