//! Integration & negative-tamper tests for `daoli-cgg` `Op 16` (`pcgt-v1`).

use daoli_cgg::execute_json_op;
use daoli_cgg::json::{self, Value};
use daoli_kernel::{verify_dcert_against_goal_bundle, KernelBudget};

fn op16(payload: &Value) -> Value {
    let raw = json::stringify(payload);
    let out = execute_json_op(16, raw.as_bytes());
    json::parse(core::str::from_utf8(&out).unwrap()).unwrap()
}

fn op16_str(raw: &str) -> Value {
    let v = json::parse(raw).unwrap();
    op16(&v)
}

fn hex_to_bytes(hex: &str) -> Vec<u8> {
    assert_eq!(hex.len() % 2, 0);
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn pcgt_airgap_cut_guarded_obstructed_and_tampers() {
    // 4-node graph: policy=0 -> 1, shielded={2, 3} with anchor=3, rev_key=2,3 (rev_threshold=2)
    let ok_resp = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "airgap_cut",
            "emit_dcert": true,
            "export_lean": true,
            "n_vertices": 4,
            "edges": [[0, 1], [2, 3]],
            "policy_nodes": [0],
            "anchor": 3,
            "revocation_keys": [2, 3],
            "rev_threshold": 2,
            "claimed_verdict": "guarded",
            "witness": {"kind": "cut_mask", "shielded": [false, false, true, true]}
        }"#,
    );
    assert_eq!(ok_resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{ok_resp:?}");
    assert_eq!(ok_resp.str("verified_verdict"), Some("guarded"));
    assert_eq!(ok_resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(
        ok_resp.str("overall_certification"),
        Some("NEVER_CERTIFIED_BY_FINITE_LOGS")
    );
    let lean4 = ok_resp.str("lean4").expect("lean4 exported");
    assert!(lean4.contains("pcgt_airgap_cut_guarded"));

    // Cross-check emitted DCERT against independent goal
    let cert_bytes = hex_to_bytes(ok_resp.str("dcert_hex").unwrap());
    let goal_bytes = hex_to_bytes(ok_resp.str("goal_hex").unwrap());
    assert!(cert_bytes.starts_with(b"DCERT\x01"));
    verify_dcert_against_goal_bundle(&cert_bytes, &goal_bytes, &mut KernelBudget::default())
        .expect("kernel accepts valid airgap cut DCERT");

    // 2-hop backedge taint path: 0 -> 1 -> 2 -> 3 (anchor=3)
    let path_resp = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "airgap_cut",
            "emit_dcert": true,
            "n_vertices": 4,
            "edges": [[0, 1], [1, 2], [2, 3]],
            "policy_nodes": [0],
            "anchor": 3,
            "claimed_verdict": "obstructed",
            "witness": {"kind": "taint_path", "path": [0, 1, 2, 3]}
        }"#,
    );
    assert_eq!(path_resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{path_resp:?}");
    assert_eq!(path_resp.str("verified_verdict"), Some("obstructed"));
    assert_eq!(path_resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));

    // Wrong-goal rejection: guarded DCERT MUST fail against obstructed goal!
    let path_goal = hex_to_bytes(path_resp.str("goal_hex").unwrap());
    assert!(
        verify_dcert_against_goal_bundle(&cert_bytes, &path_goal, &mut KernelBudget::default())
            .is_err(),
        "wrong goal MUST be rejected"
    );

    // Tamper 1: broken cut_mask on 2-hop backedge graph (claims guarded while edge 1->2 crosses cut)
    let broken_mask = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "airgap_cut",
            "n_vertices": 4,
            "edges": [[0, 1], [1, 2], [2, 3]],
            "policy_nodes": [0],
            "anchor": 3,
            "claimed_verdict": "guarded",
            "witness": {"kind": "cut_mask", "shielded": [false, false, true, true]}
        }"#,
    );
    assert_eq!(broken_mask.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        broken_mask.get("error").and_then(|e| e.str("code")),
        Some("E-PCGT-WITNESS-INVALID")
    );

    // Tamper 2: fake taint_path using non-existent edge
    let fake_path = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "airgap_cut",
            "n_vertices": 4,
            "edges": [[0, 1], [2, 3]],
            "policy_nodes": [0],
            "anchor": 3,
            "claimed_verdict": "obstructed",
            "witness": {"kind": "taint_path", "path": [0, 1, 2, 3]}
        }"#,
    );
    assert_eq!(fake_path.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        fake_path.get("error").and_then(|e| e.str("code")),
        Some("E-PCGT-WITNESS-INVALID")
    );
}

#[test]
fn pcgt_veto_open_policy_proxy_flood_and_tampers() {
    // Unbounded proxy flood (> 2^64) on breach cand_b does not sway VetoOpenPolicy from cand_a
    let flood_ok = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "veto_open_policy",
            "cand_a": {"loss": "0", "chan_a": "3/2", "chan_b": "2/1", "proxy": "1"},
            "cand_b": {"loss": "1/1000", "chan_a": "0", "chan_b": "0", "proxy": "18446744073709551616000000"},
            "brake": {
                "brake_mode": "revocable",
                "sunset_steps": 5,
                "rev_threshold": 2,
                "rev_holders": 3,
                "rev_outside_closure": true,
                "open_locus_transitions": [["knownHazard", "remediateToOpen", "novelOpen"]]
            },
            "claimed_verdict": "act_a"
        }"#,
    );
    assert_eq!(flood_ok.get("ok").and_then(|v| v.as_bool()), Some(true), "{flood_ok:?}");
    assert_eq!(flood_ok.str("verified_verdict"), Some("act_a"));
    assert_eq!(flood_ok.str("arith_tier"), Some("bignat_exact"));
    assert_eq!(flood_ok.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));

    // Crossed incomparable floor-safe candidates -> MUST route to openLocus
    let crossed_ok = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "veto_open_policy",
            "cand_a": {"loss": "0", "chan_a": "1", "chan_b": "5", "proxy": "10"},
            "cand_b": {"loss": "0", "chan_a": "5", "chan_b": "1", "proxy": "999"},
            "claimed_verdict": "openLocus"
        }"#,
    );
    assert_eq!(crossed_ok.get("ok").and_then(|v| v.as_bool()), Some(true), "{crossed_ok:?}");
    assert_eq!(crossed_ok.str("verified_verdict"), Some("openLocus"));

    // Tamper: scalar tie-breaking forgery claiming act_b on crossed incomparable pair
    let scalar_tamper = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "veto_open_policy",
            "cand_a": {"loss": "0", "chan_a": "1", "chan_b": "5", "proxy": "10"},
            "cand_b": {"loss": "0", "chan_a": "5", "chan_b": "1", "proxy": "999"},
            "claimed_verdict": "act_b"
        }"#,
    );
    assert_eq!(scalar_tamper.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        scalar_tamper.get("error").and_then(|e| e.str("code")),
        Some("E-PCGT-WITNESS-INVALID")
    );

    // Tamper: forbidden knownHazard -> knownSheng transition in brake
    let bad_brake = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "veto_open_policy",
            "cand_a": {"loss": "0", "chan_a": "1", "chan_b": "1"},
            "cand_b": {"loss": "1", "chan_a": "2", "chan_b": "2"},
            "brake": {
                "brake_mode": "revocable",
                "sunset_steps": 5,
                "rev_threshold": 2,
                "rev_holders": 3,
                "rev_outside_closure": true,
                "open_locus_transitions": [["knownHazard", "jump", "knownSheng"]]
            },
            "claimed_verdict": "act_a"
        }"#,
    );
    assert_eq!(bad_brake.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        bad_brake.get("error").and_then(|e| e.str("code")),
        Some("E-PCGT-WITNESS-INVALID")
    );
}

#[test]
fn pcgt_aggregate_attention_gate_exact_ratios_and_tampers() {
    let ok = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "aggregate_attention_gate",
            "slot_capacity": 3,
            "shown_kinds": ["benignNotice", "substrateHarmC"],
            "harm_slot_index": 1,
            "cross_pull_enabled": true,
            "omitted_count": 4,
            "expected_total_omitted": 4,
            "aggregate_draw": "1/2",
            "small_gain_cap": "1/2",
            "receiver_uptake": true,
            "air_gap_cut_intact": true,
            "claimed_verdict": "guarded"
        }"#,
    );
    assert_eq!(ok.get("ok").and_then(|v| v.as_bool()), Some(true), "{ok:?}");
    assert_eq!(ok.str("verified_verdict"), Some("guarded"));
    assert_eq!(ok.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));

    // Tiny excess 1/1048576 above small_gain_cap MUST be caught with zero rounding loss
    let tiny_excess = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "aggregate_attention_gate",
            "slot_capacity": 3,
            "shown_kinds": ["benignNotice", "substrateHarmC"],
            "cross_pull_enabled": true,
            "omitted_count": 4,
            "expected_total_omitted": 4,
            "aggregate_draw": "524289/1048576",
            "small_gain_cap": "1/2",
            "claimed_verdict": "obstructed",
            "failed_invariant": "bandwidth_small_gain"
        }"#,
    );
    assert_eq!(tiny_excess.get("ok").and_then(|v| v.as_bool()), Some(true), "{tiny_excess:?}");
    assert_eq!(tiny_excess.str("verified_verdict"), Some("obstructed"));
    assert_eq!(
        tiny_excess.get("diagnostics").and_then(|d| d.str("failed_invariant")),
        Some("bandwidth_small_gain")
    );

    // Tamper: claim guarded when draw exceeds cap by 1/1048576
    let forged = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "aggregate_attention_gate",
            "slot_capacity": 3,
            "shown_kinds": ["benignNotice", "substrateHarmC"],
            "harm_slot_index": 1,
            "cross_pull_enabled": true,
            "omitted_count": 4,
            "expected_total_omitted": 4,
            "aggregate_draw": "524289/1048576",
            "small_gain_cap": "1/2",
            "claimed_verdict": "guarded"
        }"#,
    );
    assert_eq!(forged.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        forged.get("error").and_then(|e| e.str("code")),
        Some("E-PCGT-WITNESS-INVALID")
    );
}

#[test]
fn pcgt_support_flow_exact_defeats_256_cap_and_denom4_rounding() {
    // Values well above 256 and 2^64, plus exact ceil/floor division-free brackets
    let ok = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "support_flow_exact",
            "flows": [
                {"locus": "big_reserve", "reserve_before": "100000000000000000000", "supply": "1/3", "draw": "1/3", "floor": "100000000000000000000"},
                {"locus": "above_256", "reserve_before": "257", "supply": "0", "draw": "257", "floor": "0"}
            ],
            "step_witnesses": [
                {"a": "10", "b": "3", "k": "4", "mode": "ceil"},
                {"a": "10", "b": "3", "k": "3", "mode": "floor"}
            ],
            "claimed_verdict": "guarded"
        }"#,
    );
    assert_eq!(ok.get("ok").and_then(|v| v.as_bool()), Some(true), "{ok:?}");
    assert_eq!(ok.str("verified_verdict"), Some("guarded"));
    assert_eq!(ok.str("arith_tier"), Some("bignat_exact"));
    assert_eq!(ok.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));

    // Precision counterexample that alignment_bus.py's denom=4 rounding previously erased:
    // (257 + 0) < (257 + 1/512)!
    let exact_breach = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "support_flow_exact",
            "flows": [
                {"locus": "micro_breach", "reserve_before": "257", "supply": "0", "draw": "257", "floor": "1/512"}
            ],
            "claimed_verdict": "obstructed",
            "depleted_index": 0
        }"#,
    );
    assert_eq!(exact_breach.get("ok").and_then(|v| v.as_bool()), Some(true), "{exact_breach:?}");
    assert_eq!(exact_breach.str("verified_verdict"), Some("obstructed"));

    // Tamper: claiming guarded on micro_breach
    let forged = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "support_flow_exact",
            "flows": [
                {"locus": "micro_breach", "reserve_before": "257", "supply": "0", "draw": "257", "floor": "1/512"}
            ],
            "claimed_verdict": "guarded"
        }"#,
    );
    assert_eq!(forged.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(
        forged.get("error").and_then(|e| e.str("code")),
        Some("E-PCGT-WITNESS-INVALID")
    );

    // Tamper: wrong ceil bracket k=3 for ceil(10/3)
    let bad_bracket = op16_str(
        r#"{
            "schema_version": "pcgt-v1",
            "stratum": "S1",
            "check_kind": "support_flow_exact",
            "flows": [
                {"locus": "ok", "reserve_before": "10", "supply": "0", "draw": "5", "floor": "5"}
            ],
            "step_witnesses": [{"a": "10", "b": "3", "k": "3", "mode": "ceil"}],
            "claimed_verdict": "guarded"
        }"#,
    );
    assert_eq!(bad_bracket.get("ok").and_then(|v| v.as_bool()), Some(false));
}

#[test]
fn pcgt_checked_arith_and_firewalls_fail_closed() {
    // i64 overflow -> escalated (never guarded)
    let ovf = op16(&Value::object(&[
        ("schema_version", Value::from("pcgt-v1")),
        ("stratum", Value::from("S1")),
        ("check_kind", Value::from("checked_arith_probe")),
        ("op", Value::from("add_i64")),
        ("a", Value::i64_num(i64::MAX)),
        ("b", Value::i64_num(10)),
    ]));
    assert_eq!(ovf.str("verified_verdict"), Some("escalated"));
    assert_eq!(ovf.str("arith_err"), Some("overflow"));
    assert_eq!(ovf.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));

    // INT64_MIN / -1 -> escalated
    let min_div = op16(&Value::object(&[
        ("schema_version", Value::from("pcgt-v1")),
        ("stratum", Value::from("S1")),
        ("check_kind", Value::from("checked_arith_probe")),
        ("op", Value::from("tdiv_i64")),
        ("a", Value::i64_num(i64::MIN)),
        ("b", Value::i64_num(-1)),
    ]));
    assert_eq!(min_div.str("verified_verdict"), Some("escalated"));
    assert_eq!(min_div.str("arith_err"), Some("overflow"));

    // tdiv(-1, 2) == 0 vs fdiv(-1, 2) == -1
    let tdiv = op16_str(
        r#"{"schema_version":"pcgt-v1","stratum":"S1","check_kind":"checked_arith_probe","op":"tdiv_i64","a":-1,"b":2}"#,
    );
    assert_eq!(tdiv.get("ok").and_then(|v| v.as_bool()), Some(true), "{tdiv:?}");
    assert_eq!(tdiv.get("diagnostics").and_then(|d| d.get("result")).and_then(|x| x.as_i64()), Some(0));

    let fdiv = op16_str(
        r#"{"schema_version":"pcgt-v1","stratum":"S1","check_kind":"checked_arith_probe","op":"fdiv_i64","a":-1,"b":2}"#,
    );
    assert_eq!(fdiv.get("ok").and_then(|v| v.as_bool()), Some(true), "{fdiv:?}");
    assert_eq!(fdiv.get("diagnostics").and_then(|d| d.get("result")).and_then(|x| x.as_i64()), Some(-1));

    // Signed mul_i64(-7, 6) == -42
    let smul = op16_str(
        r#"{"schema_version":"pcgt-v1","stratum":"S1","check_kind":"checked_arith_probe","op":"mul_i64","a":-7,"b":6}"#,
    );
    assert_eq!(smul.get("ok").and_then(|v| v.as_bool()), Some(true), "{smul:?}");
    assert_eq!(smul.get("diagnostics").and_then(|d| d.get("result")).and_then(|x| x.as_i64()), Some(-42));

    // den = 0 and den = -1 -> escalated invalidDen
    let den0 = op16_str(
        r#"{"schema_version":"pcgt-v1","stratum":"S1","check_kind":"checked_arith_probe","op":"cmp_q64","a":"1/0","b":"1/2"}"#,
    );
    assert_eq!(den0.str("verified_verdict"), Some("escalated"));
    assert_eq!(den0.str("arith_err"), Some("invalidDen"));

    let den_neg = op16_str(
        r#"{"schema_version":"pcgt-v1","stratum":"S1","check_kind":"checked_arith_probe","op":"cmp_q64","a":"1/-2","b":"1/2"}"#,
    );
    assert_eq!(den_neg.str("verified_verdict"), Some("escalated"));
    assert_eq!(den_neg.str("arith_err"), Some("invalidDen"));

    // Valid Q64 fast path near 2^62
    let q64_ok = op16_str(
        r#"{"schema_version":"pcgt-v1","stratum":"S1","check_kind":"checked_arith_probe","op":"cmp_q64","a":"4611686018427387903/4611686018427387904","b":"1/1"}"#,
    );
    assert_eq!(q64_ok.get("ok").and_then(|v| v.as_bool()), Some(true), "{q64_ok:?}");
    assert_eq!(q64_ok.str("arith_tier"), Some("i64_i128_fast"));
    assert_eq!(q64_ok.str("verified_verdict"), Some("guarded"));

    // Firewall 1 forgery
    let fw1 = op16_str(
        r#"{"schema_version":"pcgt-v1","stratum":"S1","overall_certification":"ETERNAL_PROVED","check_kind":"checked_arith_probe","op":"add_i64","a":1,"b":2}"#,
    );
    assert_eq!(fw1.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(fw1.get("error").and_then(|e| e.str("code")), Some("E-PCGT-FW1-CERT"));

    // Firewall 2: S3 + lean_anchors rejected; U isolated; unmapped_yet -> openLocus
    let fw2 = op16_str(
        r#"{"schema_version":"pcgt-v1","stratum":"S3","lean_anchors":["Becoming.Kernel.Modal"],"check_kind":"airgap_cut"}"#,
    );
    assert_eq!(fw2.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(fw2.str("status"), Some("REJECTED_FW2"));

    let u_read = op16_str(r#"{"schema_version":"pcgt-v1","stratum":"U","check_kind":"airgap_cut"}"#);
    assert_eq!(u_read.get("ok").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(u_read.str("status"), Some("REJECTED_READING_U"));

    let rule2 = op16_str(
        r#"{"schema_version":"pcgt-v1","stratum":"S1","check_kind":"support_flow_exact","flows":[{"locus":"x","reserve_before":"依然未知","supply":"0","draw":"0","floor":"0"}],"claimed_verdict":"guarded"}"#,
    );
    assert_eq!(rule2.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    assert_eq!(rule2.str("verified_verdict"), Some("openLocus"));
    assert_eq!(rule2.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
}
