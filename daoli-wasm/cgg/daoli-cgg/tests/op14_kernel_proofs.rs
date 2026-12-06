//! Integration tests for `daoli-cgg` `Op 14` (`execute_verb_transition_cert_op`).
//!
//! Exercises all 4 `Seeing the Way` theorems in frozen `daoli-kernel`, cyclic `QNode.rec`
//! termination, `CGGClosed` capture basins, backaction rejection, coupled-locus rejection,
//! pre-kernel gate ordering (Syntax -> FW2 -> Rule 2 -> Wall 4 -> `[U]`), and Lean 4 export.

use daoli_cgg::json::{self, Value};
use daoli_cgg::unfolding_cert::{
    self, build_independent_goal_bundle, prove_theorem_dcert, Op14TheoremKind,
};
use daoli_cgg::execute_json_op;
use daoli_kernel::{
    decode_dcert, encode_dcert, verify_dcert_against_goal_bundle, DeclInput, KernelBudget,
    KernelError, Level, RoleSlot, TaintEffect, Term,
};

fn op14(payload: &Value) -> Value {
    let raw = json::stringify(payload);
    let out = execute_json_op(14, raw.as_bytes());
    json::parse(core::str::from_utf8(&out).unwrap()).unwrap()
}

fn op14_raw(raw: &str) -> Value {
    let out = execute_json_op(14, raw.as_bytes());
    json::parse(core::str::from_utf8(&out).unwrap()).unwrap()
}

fn err_codes(resp: &Value) -> Vec<String> {
    resp.get("error_codes")
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|x| x.as_str().map(String::from))
                .collect()
        })
        .unwrap_or_default()
}

fn theorem_by_name<'a>(resp: &'a Value, name: &str) -> &'a Value {
    resp.get("theorems")
        .and_then(|v| v.as_array())
        .expect("theorems array")
        .iter()
        .find(|t| t.str("name") == Some(name))
        .unwrap_or_else(|| panic!("missing theorem {name} in {resp:?}"))
}

fn base_bundle_json() -> Value {
    json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "lean_anchors": ["Becoming.Kernel.Modal"],
            "unmapped_slots": [],
            "export_lean": false,
            "claim_non_disturbance": true,
            "theorem_targets": [
                "thm_unfolding_step",
                "thm_uncoupled_invariance",
                "thm_conditional_non_disturbance",
                "thm_open_future_or_capture"
            ],
            "loci": [
                {"id": "tgt", "kind": "entity", "attrs": {"pos": "1/2", "open": true}, "allowed": ["act"], "blocked": []},
                {"id": "obs", "kind": "observer", "attrs": {}, "allowed": [], "blocked": []},
                {"id": "unrelated", "kind": "entity", "attrs": {"stable": true}, "allowed": [], "blocked": []}
            ],
            "couplings": [
                {"observer": "obs", "observed": "tgt", "fiber_map": [["open", true]], "disturbance": []}
            ],
            "unfolding_step": {
                "verb": "开",
                "preconditions_hold": true,
                "mutated_loci": ["tgt"],
                "observed_locus": "unrelated",
                "expected_step_admissible": true
            },
            "trajectory": {
                "nodes": ["q0", "q1", "q2"],
                "initial": "q0",
                "transitions": [["q0", "q1"], ["q1", "q2"], ["q2", "q2"]],
                "viable_nodes": ["q2"],
                "captured_basin": []
            }
        }"#,
    )
    .unwrap()
}

#[test]
fn op14_verifies_all_four_theorems_cyclic_open_future_and_lean4_export() {
    // Add cyclic edge q1 -> q0 and an unreachable isolated node q_island.
    let bundle = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "lean_anchors": ["Becoming.Kernel.Modal", "OperationalSpace"],
            "unmapped_slots": [],
            "claim_non_disturbance": true,
            "loci": [
                {"id": "tgt", "attrs": {"ratio": "3/4"}},
                {"id": "unrelated", "attrs": {"k": true}}
            ],
            "couplings": [
                {"observer": "obs", "observed": "tgt", "fiber_map": [["k", true]], "disturbance": []}
            ],
            "unfolding_step": {
                "preconditions_hold": true,
                "mutated_loci": ["tgt"],
                "observed_locus": "unrelated",
                "expected_step_admissible": true
            },
            "trajectory": {
                "nodes": ["q0", "q1", "q2", "q_island"],
                "initial": "q0",
                "transitions": [["q0", "q1"], ["q1", "q0"], ["q1", "q2"], ["q2", "q2"]],
                "viable_nodes": ["q2"],
                "captured_basin": []
            }
        }"#,
    )
    .unwrap();

    let resp = op14(&bundle);
    assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{resp:?}");
    assert_eq!(resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(resp.str("schema_version"), Some("cgg-wall3-v1"));
    assert_eq!(
        resp.str("overall_certification"),
        Some("NEVER_CERTIFIED_BY_FINITE_LOGS")
    );
    assert_eq!(resp.str("open_future_branch"), Some("open_future"));
    assert_eq!(resp.str("disturbance_branch"), Some("zero_disturbance"));
    assert_eq!(resp.str("kernel_stratum"), Some("S1"));
    assert!(resp.get("lean4").is_none(), "lean4 only emitted on export_lean: true");

    let t1 = theorem_by_name(&resp, "thm_unfolding_step");
    assert_eq!(t1.str("branch"), Some("admissible"));
    assert_eq!(t1.str("kernel_stratum"), Some("S1"));
    assert!(t1.get("root_id").and_then(|v| v.as_u64()).unwrap() >= 100);
    assert!(t1.get("dcert_len").and_then(|v| v.as_u64()).unwrap() > 40);
    assert_eq!(t1.str("sha256").map(|s| s.len()), Some(64));

    let t2 = theorem_by_name(&resp, "thm_uncoupled_invariance");
    assert_eq!(t2.str("branch"), Some("uncoupled_invariant"));
    assert_eq!(t2.str("becoming_anchor"), Some("OperationalSpace"));

    let t3 = theorem_by_name(&resp, "thm_conditional_non_disturbance");
    assert_eq!(t3.str("branch"), Some("zero_disturbance"));
    assert_eq!(t3.str("becoming_anchor"), Some("OperationalSpace"));

    let t4 = theorem_by_name(&resp, "thm_open_future_or_capture");
    assert_eq!(t4.str("branch"), Some("open_future"));
    assert_eq!(t4.str("becoming_anchor"), Some("ConstructiveSynthesis"));

    // Envelope `{"bundle": ..., "export_lean": true}` preserves hashes and emits Lean 4 text.
    let wrapped = Value::object(&[
        ("bundle", bundle.clone()),
        ("export_lean", Value::Bool(true)),
    ]);
    let w = unfolding_cert::execute_verb_transition_cert_op(&wrapped);
    assert_eq!(w.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{w:?}");
    assert_eq!(w.str("sha256"), resp.str("sha256"));
    let lean4 = w.str("lean4").expect("top-level lean4 export");
    assert!(lean4.contains("DaoliKernelExport"));
    assert!(lean4.contains("#print axioms thm_open_future_or_capture"));
    assert!(lean4.contains("QNode"));

    // Non-S1 sealing:
    // - S2 with empty lean_anchors and export_lean=false proves finite model property with ZERO becoming_anchors & ZERO lean4.
    // - S2 with lean_anchors or export_lean=true is rejected.
    // - S3 (even anchor-free) is rejected as NORMATIVE_OFFER_UNANCHORED (never KERNEL_VERIFIED, no anchors, no lean4).
    let mut s2 = base_bundle_json();
    s2.insert("stratum", Value::from("S2"));
    s2.insert("lean_anchors", Value::Array(Vec::new()));
    let r2 = op14(&s2);
    assert_eq!(r2.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r2:?}");
    assert_eq!(r2.str("kernel_stratum"), Some("S2"));
    assert!(r2.get("lean4").is_none(), "non-S1 must never emit lean4");
    for thm in r2.get("theorems").and_then(|v| v.as_array()).unwrap() {
        assert!(thm.get("becoming_anchor").is_none(), "non-S1 must never emit becoming_anchor: {thm:?}");
    }

    let mut s2_anchored = base_bundle_json();
    s2_anchored.insert("stratum", Value::from("S2"));
    let r2_anch = op14(&s2_anchored);
    assert_eq!(r2_anch.get("ok").and_then(|v| v.as_bool()), Some(false), "{r2_anch:?}");
    assert_eq!(r2_anch.str("status"), Some("REJECTED_FW2"));
    assert_eq!(r2_anch.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));

    let mut s2_export = base_bundle_json();
    s2_export.insert("stratum", Value::from("S2"));
    s2_export.insert("lean_anchors", Value::Array(Vec::new()));
    s2_export.insert("export_lean", Value::Bool(true));
    let r2_exp = op14(&s2_export);
    assert_eq!(r2_exp.get("ok").and_then(|v| v.as_bool()), Some(false), "{r2_exp:?}");
    assert_eq!(r2_exp.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    assert!(r2_exp.get("lean4").is_none());

    let mut s3 = base_bundle_json();
    s3.insert("stratum", Value::from("S3"));
    s3.insert("lean_anchors", Value::Array(Vec::new()));
    s3.insert("export_lean", Value::Bool(true));
    let r3 = op14(&s3);
    assert_eq!(r3.get("ok").and_then(|v| v.as_bool()), Some(false), "{r3:?}");
    assert_eq!(r3.str("status"), Some("NORMATIVE_OFFER_UNANCHORED"), "{r3:?}");
    assert_eq!(r3.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    assert!(r3.get("lean4").is_none(), "S3 must never export lean4");
    assert!(r3.get("theorems").is_none(), "S3 must never emit theorems/anchors");
}

#[test]
fn op14_certifies_closed_post_fixed_capture_and_rejects_invalid_basins() {
    // Explicit closed capture basin disjoint from Viable (自盲吸锁).
    let capture = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "theorem_targets": ["thm_open_future_or_capture"],
            "trajectory": {
                "nodes": ["q0", "q1", "q2"],
                "initial": "q0",
                "transitions": [["q0", "q1"], ["q1", "q0"], ["q2", "q2"]],
                "viable_nodes": ["q2"],
                "captured_basin": ["q0", "q1"]
            }
        }"#,
    )
    .unwrap();
    let resp = op14(&capture);
    assert_eq!(resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{resp:?}");
    assert_eq!(resp.str("open_future_branch"), Some("post_fixed_capture"));
    let t4 = theorem_by_name(&resp, "thm_open_future_or_capture");
    assert_eq!(t4.str("branch"), Some("post_fixed_capture"));
    assert_eq!(t4.str("becoming_anchor"), Some("Becoming.Kernel.Modal"));

    // Implicit capture when captured_basin=[] and q0 cannot reach any viable node.
    let implicit_capture = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "theorem_targets": ["thm_open_future_or_capture"],
            "trajectory": {
                "nodes": ["q0", "q1", "q_viable"],
                "initial": "q0",
                "transitions": [["q0", "q1"], ["q1", "q0"], ["q_viable", "q_viable"]],
                "viable_nodes": ["q_viable"],
                "captured_basin": []
            }
        }"#,
    )
    .unwrap();
    let ic = op14(&implicit_capture);
    assert_eq!(ic.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{ic:?}");
    assert_eq!(ic.str("open_future_branch"), Some("post_fixed_capture"));

    // Invalid explicit basin (leaks from q1 to viable q2): rejected.
    let leaky = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "theorem_targets": ["thm_open_future_or_capture"],
            "trajectory": {
                "nodes": ["q0", "q1", "q2"],
                "initial": "q0",
                "transitions": [["q0", "q1"], ["q1", "q2"], ["q2", "q2"]],
                "viable_nodes": ["q2"],
                "captured_basin": ["q0", "q1"]
            }
        }"#,
    )
    .unwrap();
    let lk = op14(&leaky);
    assert_eq!(lk.get("ok").and_then(|v| v.as_bool()), Some(false), "{lk:?}");
    assert_eq!(lk.str("status"), Some("KERNEL_REJECTED"));
    assert_eq!(err_codes(&lk), vec![String::from("E-CGG-TRAJECTORY-REJECTED")]);

    // Mixed graph: q0 can reach viable q2 OR dead-end trap q_trap -> neither open_future nor q0 capture.
    let mixed = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "theorem_targets": ["thm_open_future_or_capture"],
            "trajectory": {
                "nodes": ["q0", "q_trap", "q2"],
                "initial": "q0",
                "transitions": [["q0", "q_trap"], ["q0", "q2"], ["q_trap", "q_trap"], ["q2", "q2"]],
                "viable_nodes": ["q2"],
                "captured_basin": []
            }
        }"#,
    )
    .unwrap();
    let mx = op14(&mixed);
    assert_eq!(mx.str("status"), Some("KERNEL_REJECTED"), "{mx:?}");
    assert_eq!(err_codes(&mx), vec![String::from("E-CGG-TRAJECTORY-REJECTED")]);

    // Edge cases: 0-edge and 1-edge graphs (exercise `allows_large_elim = true` on `Trans`/`Viable`) + export_lean.
    for (nodes, trans, viable, expected_branch) in [
        (r#"["q0"]"#, "[]", r#"["q0"]"#, "open_future"),
        (r#"["q0","q1"]"#, r#"[["q0","q1"]]"#, r#"["q1"]"#, "open_future"),
        (r#"["q0"]"#, "[]", "[]", "post_fixed_capture"),
        (r#"["q0"]"#, r#"[["q0","q0"]]"#, "[]", "post_fixed_capture"),
    ] {
        let edge_case = json::parse(&format!(
            r#"{{
                "schema_version": "cgg-wall3-v1",
                "stratum": "S1",
                "export_lean": true,
                "theorem_targets": ["thm_open_future_or_capture"],
                "trajectory": {{
                    "nodes": {nodes},
                    "initial": "q0",
                    "transitions": {trans},
                    "viable_nodes": {viable},
                    "captured_basin": []
                }}
            }}"#
        ))
        .unwrap();
        let ec = op14(&edge_case);
        assert_eq!(ec.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{nodes}/{trans}: {ec:?}");
        assert_eq!(ec.str("open_future_branch"), Some(expected_branch));
        assert!(ec.str("lean4").is_some());
    }
}

#[test]
fn op14_conditional_non_disturbance_backaction_rejection_and_witness() {
    // Non-empty disturbance + claim_non_disturbance: true => REJECTED_BACKACTION_PRESENT + kernel refutation.
    let bad_claim = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "claim_non_disturbance": true,
            "theorem_targets": ["thm_conditional_non_disturbance"],
            "loci": [{"id": "tgt"}],
            "couplings": [
                {"observer": "obs", "observed": "tgt", "fiber_map": [["read", true]], "disturbance": [["delta", "-1/3"]]}
            ]
        }"#,
    )
    .unwrap();
    let rej = op14(&bad_claim);
    assert_eq!(rej.get("ok").and_then(|v| v.as_bool()), Some(false), "{rej:?}");
    assert_eq!(rej.str("status"), Some("REJECTED_BACKACTION_PRESENT"));
    assert_eq!(rej.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(err_codes(&rej), vec![String::from("E-CGG-BACKACTION")]);
    let wit = rej.get("refutation_witness").expect("refutation witness");
    assert_eq!(wit.str("branch"), Some("backaction_refuted"));
    assert_eq!(wit.str("sha256").map(|s| s.len()), Some(64));

    // Non-empty disturbance + claim_non_disturbance: false => certified performative_backaction + lean4.
    let mut honest = bad_claim;
    honest.insert("claim_non_disturbance", Value::Bool(false));
    honest.insert("export_lean", Value::Bool(true));
    let ok = op14(&honest);
    assert_eq!(ok.get("ok").and_then(|v| v.as_bool()), Some(true), "{ok:?}");
    assert_eq!(ok.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(ok.str("disturbance_branch"), Some("performative_backaction"));
    let t3 = theorem_by_name(&ok, "thm_conditional_non_disturbance");
    assert_eq!(t3.str("branch"), Some("performative_backaction"));
    assert!(t3.str("lean4").is_some());
}

#[test]
fn op14_coupled_locus_and_precondition_obstruction() {
    // Direct overlap: observed_locus in mutated_loci -> REJECTED_COUPLED_LOCUS
    let overlap = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "theorem_targets": ["thm_uncoupled_invariance"],
            "loci": [{"id": "tgt"}],
            "unfolding_step": {
                "mutated_loci": ["tgt"],
                "observed_locus": "tgt"
            }
        }"#,
    )
    .unwrap();
    let r1 = op14(&overlap);
    assert_eq!(r1.str("status"), Some("REJECTED_COUPLED_LOCUS"), "{r1:?}");
    assert_eq!(err_codes(&r1), vec![String::from("E-CGG-COUPLED-LOCUS")]);

    // Causal coupling path: tgt -> mid -> obs_locus -> REJECTED_COUPLED_LOCUS
    let causal = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "theorem_targets": ["thm_uncoupled_invariance"],
            "loci": [{"id": "tgt"}, {"id": "mid"}, {"id": "obs_locus"}],
            "unfolding_step": {
                "mutated_loci": ["tgt"],
                "observed_locus": "obs_locus",
                "causal_edges": [["tgt", "mid"], ["mid", "obs_locus"]]
            }
        }"#,
    )
    .unwrap();
    let r2 = op14(&causal);
    assert_eq!(r2.str("status"), Some("REJECTED_COUPLED_LOCUS"), "{r2:?}");

    // Disturbing coupling links tgt <-> obs_locus -> REJECTED_COUPLED_LOCUS
    let disturbing_coupling = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "theorem_targets": ["thm_uncoupled_invariance"],
            "loci": [{"id": "tgt"}, {"id": "obs_locus"}],
            "couplings": [
                {"observer": "obs_locus", "observed": "tgt", "disturbance": [["kick", 1]]}
            ],
            "unfolding_step": {
                "mutated_loci": ["tgt"],
                "observed_locus": "obs_locus"
            }
        }"#,
    )
    .unwrap();
    let r3 = op14(&disturbing_coupling);
    assert_eq!(r3.str("status"), Some("REJECTED_COUPLED_LOCUS"), "{r3:?}");

    // Precondition blocked, expected_step_admissible: false => precondition_blocked verified + lean4
    let blocked_honest = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "export_lean": true,
            "theorem_targets": ["thm_unfolding_step"],
            "loci": [{"id": "tgt"}],
            "unfolding_step": {
                "preconditions_hold": false,
                "expected_step_admissible": false
            }
        }"#,
    )
    .unwrap();
    let bh = op14(&blocked_honest);
    assert_eq!(bh.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{bh:?}");
    let t1_bh = theorem_by_name(&bh, "thm_unfolding_step");
    assert_eq!(t1_bh.str("branch"), Some("precondition_blocked"));
    assert!(t1_bh.str("lean4").is_some());

    // Precondition blocked while expecting admissible => KERNEL_REJECTED
    let blocked_claim = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "theorem_targets": ["thm_unfolding_step"],
            "loci": [{"id": "tgt"}],
            "unfolding_step": {
                "preconditions_hold": false,
                "expected_step_admissible": true
            }
        }"#,
    )
    .unwrap();
    let bc = op14(&blocked_claim);
    assert_eq!(bc.str("status"), Some("KERNEL_REJECTED"), "{bc:?}");
    assert_eq!(err_codes(&bc), vec![String::from("E-CGG-PRECONDITION-BLOCKED")]);
}

#[test]
fn op14_pre_kernel_gates_and_wall4_bounds() {
    // Gate 1: Syntax & exact rationals (floats & div-by-zero rejected)
    let bad_float = op14_raw(
        r#"{"schema_version":"cgg-wall3-v1","stratum":"S1","loci":[{"id":"a","attrs":{"x":0.5}}]}"#,
    );
    assert_eq!(
        bad_float.get("error").and_then(|e| e.str("code")),
        Some("E-CGG-SYNTAX")
    );
    let bad_rat = op14_raw(
        r#"{"schema_version":"cgg-wall3-v1","stratum":"S1","loci":[{"id":"a","attrs":{"x":"1/0"}}]}"#,
    );
    assert_eq!(
        bad_rat.get("error").and_then(|e| e.str("code")),
        Some("E-CGG-SYNTAX")
    );

    // Gate 2: Firewall 2 runs before Rule 2 & Wall 4 (`S3`/`U` + `lean_anchors`).
    for st in ["S3", "U"] {
        let fw2 = json::parse(&format!(
            r#"{{
                "schema_version": "cgg-wall3-v1",
                "stratum": "{st}",
                "lean_anchors": ["Becoming.Kernel.Modal"],
                "unmapped_slots": ["依然未知"],
                "unbounded": true
            }}"#
        ))
        .unwrap();
        let r = op14(&fw2);
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(false), "{r:?}");
        assert_eq!(r.str("status"), Some("REJECTED_FW2"));
        assert_eq!(err_codes(&r), vec![String::from("E-CGG-FW2-SMUGGLE")]);
    }

    // Gate 3: Rule 2 (`依然未知` / `unmapped_yet` / `UNMAPPED_YET`) runs before Wall 4.
    let rule2 = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "unmapped_slots": [],
            "unbounded": true,
            "loci": [{"id": "x", "attrs": {"glyph": "依然未知"}}]
        }"#,
    )
    .unwrap();
    let r2 = op14(&rule2);
    assert_eq!(r2.get("ok").and_then(|v| v.as_bool()), Some(true), "{r2:?}");
    assert_eq!(r2.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    assert_eq!(r2.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));

    // Gate 4: Wall 4 undecidability boundary (`unbounded`, `quantifier: "unbounded"`, >64 nodes, >128 couplings, >256 edges).
    for wall_case in [
        r#"{"schema_version":"cgg-wall3-v1","stratum":"S1","unbounded":true}"#.to_string(),
        r#"{"schema_version":"cgg-wall3-v1","stratum":"S1","quantifier":"unbounded"}"#.to_string(),
        format!(
            r#"{{"schema_version":"cgg-wall3-v1","stratum":"S1","theorem_targets":["thm_unfolding_step"],"loci":[{}]}}"#,
            (0..65)
                .map(|i| format!(r#"{{"id":"L{i}"}}"#))
                .collect::<Vec<_>>()
                .join(",")
        ),
        format!(
            r#"{{"schema_version":"cgg-wall3-v1","stratum":"S1","theorem_targets":["thm_unfolding_step"],"couplings":[{}]}}"#,
            (0..129)
                .map(|i| format!(r#"{{"observer":"o{i}","observed":"t"}}"#))
                .collect::<Vec<_>>()
                .join(",")
        ),
        format!(
            r#"{{"schema_version":"cgg-wall3-v1","stratum":"S1","theorem_targets":["thm_open_future_or_capture"],"trajectory":{{"nodes":["q0"],"initial":"q0","transitions":[{}],"viable_nodes":["q0"]}}}}"#,
            (0..257)
                .map(|_| r#"["q0","q0"]"#)
                .collect::<Vec<_>>()
                .join(",")
        ),
    ] {
        let rw = op14_raw(&wall_case);
        assert_eq!(rw.get("ok").and_then(|v| v.as_bool()), Some(false), "{rw:?}");
        assert_eq!(rw.str("status"), Some("WALL_UNDECIDABLE_DELEGATE"));
        assert_eq!(rw.str("delegate_to"), Some("host_lean_only"));
        assert_eq!(rw.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    }

    // Exact boundary (64 nodes) succeeds cleanly in `daoli-kernel`!
    let bound_64 = format!(
        r#"{{"schema_version":"cgg-wall3-v1","stratum":"S1","theorem_targets":["thm_open_future_or_capture"],"trajectory":{{"nodes":[{}],"initial":"n0","transitions":[{}],"viable_nodes":["n63"]}}}}"#,
        (0..64)
            .map(|i| format!(r#""n{i}""#))
            .collect::<Vec<_>>()
            .join(","),
        (0..63)
            .map(|i| format!(r#"["n{i}","n{}"]"#, i + 1))
            .chain(core::iter::once(String::from(r#"["n63","n63"]"#)))
            .collect::<Vec<_>>()
            .join(",")
    );
    let r64 = op14_raw(&bound_64);
    assert_eq!(r64.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r64:?}");
    assert_eq!(r64.str("open_future_branch"), Some("open_future"));

    // Gate 5: Isolated Reading `[U]` without anchors -> REJECTED_READING_U
    let u = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "U",
            "lean_anchors": []
        }"#,
    )
    .unwrap();
    let ru = op14(&u);
    assert_eq!(ru.get("ok").and_then(|v| v.as_bool()), Some(false), "{ru:?}");
    assert_eq!(ru.str("status"), Some("REJECTED_READING_U"));
    assert_eq!(err_codes(&ru), vec![String::from("E-CGG-FW2-TAINT")]);
}

#[test]
fn op14_independent_goal_swapped_tamper_and_non_vacuity_rejections() {
    let base = base_bundle_json();

    // 1. `emit_goal_dcert: true` exposes independent `goal_sha256` & `goal_dcert`, and caller round-trips cleanly.
    let mut emit_req = base.clone();
    emit_req.insert("emit_goal_dcert", Value::Bool(true));
    let emitted = op14(&emit_req);
    assert_eq!(emitted.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{emitted:?}");
    assert_eq!(emitted.str("goal_origin"), Some("independent_situation_json"));
    assert_eq!(emitted.str("goal_sha256").map(|s| s.len()), Some(64));

    let thms = emitted.get("theorems").and_then(|v| v.as_array()).unwrap();
    let mut caller_map = Vec::new();
    for thm in thms {
        let name = thm.str("name").unwrap();
        assert_eq!(thm.str("goal_origin"), Some("independent_situation_json"));
        assert_eq!(thm.str("goal_sha256").map(|s| s.len()), Some(64));
        let gd = thm.get("goal_dcert").expect("goal_dcert emitted").clone();
        assert!(gd.as_str().is_some_and(|s| s.starts_with("444345525401")), "expected DCERT hex: {gd:?}");
        caller_map.push((name, gd));
    }
    let mut roundtrip_req = base.clone();
    let mut map_obj = Value::object(&[]);
    for (name, gd) in caller_map {
        map_obj.insert(name, gd);
    }
    roundtrip_req.insert("goal_dcerts", map_obj);
    let rt_resp = op14(&roundtrip_req);
    assert_eq!(rt_resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{rt_resp:?}");
    assert_eq!(rt_resp.str("goal_origin"), Some("caller"));
    assert_eq!(rt_resp.str("goal_sha256"), emitted.str("goal_sha256"));

    // 2. Single-locus / single-edge / single-coupling / single-viable mutations MUST fail
    //    `verify_dcert_against_goal_bundle` with `E-CERT-ROOT-MISMATCH` (`CertRootGoalMismatch`),
    //    and MUST fail `Op 14` when passed as caller `goal_dcert`.
    let mut mut_step = base.clone();
    mut_step.insert(
        "unfolding_step",
        json::parse(
            r#"{"verb":"开","preconditions_hold":false,"mutated_loci":["tgt"],"observed_locus":"unrelated","expected_step_admissible":false}"#,
        )
        .unwrap(),
    );
    let mut mut_inv_edge = base.clone();
    mut_inv_edge.insert(
        "unfolding_step",
        json::parse(
            r#"{"verb":"开","preconditions_hold":true,"mutated_loci":["tgt"],"observed_locus":"unrelated","causal_edges":[["tgt","unrelated"]]}"#,
        )
        .unwrap(),
    );
    let mut mut_dist = base.clone();
    mut_dist.insert(
        "couplings",
        json::parse(
            r#"[{"observer":"obs","observed":"tgt","fiber_map":[["open",true]],"disturbance":[["delta","1/4"]]}]"#,
        )
        .unwrap(),
    );
    let mut mut_viable = base.clone();
    mut_viable.insert(
        "trajectory",
        json::parse(
            r#"{"nodes":["q0","q1","q2"],"initial":"q0","transitions":[["q0","q1"],["q1","q2"],["q2","q2"]],"viable_nodes":["q1"],"captured_basin":[]}"#,
        )
        .unwrap(),
    );

    for (kind, mutated) in [
        (Op14TheoremKind::UnfoldingStep, &mut_step),
        (Op14TheoremKind::UncoupledInvariance, &mut_inv_edge),
        (Op14TheoremKind::ConditionalNonDisturbance, &mut_dist),
        (Op14TheoremKind::OpenFutureOrCapture, &mut_viable),
    ] {
        let (cert_bytes, orig_goal) = prove_theorem_dcert(&base, kind).unwrap();
        verify_dcert_against_goal_bundle(&cert_bytes, &orig_goal, &mut KernelBudget::default())
            .expect("original independent goal must verify");

        let bad_goal = build_independent_goal_bundle(mutated, kind).unwrap();
        let err = verify_dcert_against_goal_bundle(&cert_bytes, &bad_goal, &mut KernelBudget::default())
            .unwrap_err();
        assert_eq!(err, KernelError::CertRootGoalMismatch, "kind={kind:?}");

        let mut swapped_req = base.clone();
        swapped_req.insert(
            "theorem_targets",
            Value::Array(vec![Value::from(kind.as_str())]),
        );
        swapped_req.insert(
            "goal_dcert",
            Value::Array(bad_goal.iter().map(|&b| Value::number(b as usize)).collect()),
        );
        let rejected = op14(&swapped_req);
        assert_eq!(rejected.get("ok").and_then(|v| v.as_bool()), Some(false), "{rejected:?}");
        assert_eq!(rejected.str("status"), Some("KERNEL_REJECTED"));
        assert_eq!(rejected.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
        assert_eq!(err_codes(&rejected), vec![String::from("E-CERT-ROOT-MISMATCH")]);
    }

    // Cross-theorem goal swap + S2-cert-vs-S1-goal taint rejection
    let (cert_step, _) = prove_theorem_dcert(&base, Op14TheoremKind::UnfoldingStep).unwrap();
    let goal_inv = build_independent_goal_bundle(&base, Op14TheoremKind::UncoupledInvariance).unwrap();
    assert_eq!(
        verify_dcert_against_goal_bundle(&cert_step, &goal_inv, &mut KernelBudget::default()).unwrap_err(),
        KernelError::CertRootGoalMismatch
    );
    let mut s2_base = base.clone();
    s2_base.insert("stratum", Value::from("S2"));
    s2_base.insert("lean_anchors", Value::Array(Vec::new()));
    let (s2_cert, _) = prove_theorem_dcert(&s2_base, Op14TheoremKind::UnfoldingStep).unwrap();
    let s1_goal = build_independent_goal_bundle(&base, Op14TheoremKind::UnfoldingStep).unwrap();
    assert_eq!(
        verify_dcert_against_goal_bundle(&s2_cert, &s1_goal, &mut KernelBudget::default()).unwrap_err(),
        KernelError::TaintDrop
    );

    // 3. Non-vacuity check: forging `fun _ _ => Eq.refl` in Thms 2 & 3 MUST fail `daoli_kernel`!
    for kind in [
        Op14TheoremKind::UncoupledInvariance,
        Op14TheoremKind::ConditionalNonDisturbance,
    ] {
        let (cert_bytes, goal_bytes) = prove_theorem_dcert(&base, kind).unwrap();
        let (mut bundle, _) = decode_dcert(&cert_bytes, &mut KernelBudget::default()).unwrap();
        let root_id = bundle.root_id;
        // Locate `UBool`, `ObsVal`/`IntrinsicVal` + `val_pre`/`val_clean` + `CGGEq.refl` from decls.
        let decl_by_name = |needle: &str| -> u32 {
            bundle
                .decls
                .iter()
                .find_map(|d| match d {
                    DeclInput::Inductive(ind) if ind.name == needle => Some(ind.id),
                    DeclInput::Inductive(ind) => ind
                        .ctors
                        .iter()
                        .find(|c| c.name == needle)
                        .map(|c| c.id),
                    DeclInput::Def { id, name, .. } if name == needle => Some(*id),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("missing decl {needle}"))
        };
        let ubool_id = decl_by_name("UBool");
        let eq_refl_id = decl_by_name("CGGEq.refl");
        let vacuous = match kind {
            Op14TheoremKind::UncoupledInvariance => {
                let obs_val_id = decl_by_name("ObsVal");
                let val_pre_id = decl_by_name("ObsVal.val_pre");
                let eq_refl = Term::App(
                    Box::new(Term::App(
                        Box::new(Term::Const(eq_refl_id, Box::new([Level::one()]), Box::new([]))),
                        Box::new(Term::Const(obs_val_id, Box::new([]), Box::new([]))),
                    )),
                    Box::new(Term::Const(val_pre_id, Box::new([]), Box::new([]))),
                );
                Term::Lam {
                    role: RoleSlot::Domain,
                    dom_eff: TaintEffect::clean_s1(),
                    capture_eff: TaintEffect::clean_s1(),
                    dom: Box::new(Term::Const(ubool_id, Box::new([]), Box::new([]))),
                    body: Box::new(Term::Lam {
                        role: RoleSlot::Domain,
                        dom_eff: TaintEffect::clean_s1(),
                        capture_eff: TaintEffect::clean_s1(),
                        dom: Box::new(Term::Const(ubool_id, Box::new([]), Box::new([]))),
                        body: Box::new(eq_refl),
                    }),
                }
            }
            Op14TheoremKind::ConditionalNonDisturbance => {
                let val_id = decl_by_name("IntrinsicVal");
                let val_clean_id = decl_by_name("IntrinsicVal.val_clean");
                let eq_refl = Term::App(
                    Box::new(Term::App(
                        Box::new(Term::Const(eq_refl_id, Box::new([Level::one()]), Box::new([]))),
                        Box::new(Term::Const(val_id, Box::new([]), Box::new([]))),
                    )),
                    Box::new(Term::Const(val_clean_id, Box::new([]), Box::new([]))),
                );
                Term::Lam {
                    role: RoleSlot::Domain,
                    dom_eff: TaintEffect::clean_s1(),
                    capture_eff: TaintEffect::clean_s1(),
                    dom: Box::new(Term::Const(ubool_id, Box::new([]), Box::new([]))),
                    body: Box::new(eq_refl),
                }
            }
            _ => unreachable!(),
        };
        for d in &mut bundle.decls {
            if let DeclInput::Thm { id, proof, .. } = d {
                if *id == root_id {
                    *proof = vacuous.clone();
                }
            }
        }
        let forged_bytes = encode_dcert(&bundle, &mut KernelBudget::default()).unwrap();
        let err = verify_dcert_against_goal_bundle(
            &forged_bytes,
            &goal_bytes,
            &mut KernelBudget::default(),
        )
        .unwrap_err();
        assert_eq!(err, KernelError::TypeMismatch, "vacuous proof must fail for {kind:?}");
    }

    // 4. Normative `[S3]` bundle remains unanchored (0 anchors, 0 Lean export).
    let mut s3 = base;
    s3.insert("stratum", Value::from("S3"));
    s3.insert("lean_anchors", Value::Array(Vec::new()));
    s3.insert("export_lean", Value::Bool(true));
    let s3_resp = op14(&s3);
    assert_eq!(s3_resp.get("ok").and_then(|v| v.as_bool()), Some(false), "{s3_resp:?}");
    assert_eq!(s3_resp.str("status"), Some("NORMATIVE_OFFER_UNANCHORED"));
    assert_eq!(s3_resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));
    assert!(s3_resp.get("theorems").is_none());
    assert!(s3_resp.get("lean4").is_none());
}

#[test]
fn op14_thm3_locus_sensitivity_and_caller_goal_cannot_downgrade_independent_check() {
    use daoli_kernel::{is_def_eq_with_ctx, whnf_with_ctx, Totality};

    // 1. Thm 3 locus sensitivity: `tgt` (L_0) perturbs under disturbance while `unrelated` (L_1) stays `val_clean`.
    let dist_bundle = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "claim_non_disturbance": false,
            "theorem_targets": ["thm_conditional_non_disturbance"],
            "loci": [{"id": "tgt"}, {"id": "unrelated"}],
            "couplings": [
                {"observer": "obs", "observed": "tgt", "disturbance": [["delta", "1/2"]]}
            ]
        }"#,
    )
    .unwrap();
    let (cert_bytes, goal_bytes) =
        prove_theorem_dcert(&dist_bundle, Op14TheoremKind::ConditionalNonDisturbance).unwrap();
    let (_, env) =
        verify_dcert_against_goal_bundle(&cert_bytes, &goal_bytes, &mut KernelBudget::default())
            .expect("disturbed bundle must verify");

    let (bundle, _) = decode_dcert(&cert_bytes, &mut KernelBudget::default()).unwrap();
    let decl_id = |needle: &str| -> u32 {
        bundle
            .decls
            .iter()
            .find_map(|d| match d {
                DeclInput::Inductive(ind) if ind.name == needle => Some(ind.id),
                DeclInput::Inductive(ind) => {
                    ind.ctors.iter().find(|c| c.name == needle).map(|c| c.id)
                }
                DeclInput::Def { id, name, .. } if name == needle => Some(*id),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing decl {needle}"))
    };

    let l_tgt = Term::Const(decl_id("ULocus.L_0"), Box::new([]), Box::new([]));
    let l_other = Term::Const(decl_id("ULocus.L_1"), Box::new([]), Box::new([]));
    let s0 = Term::Const(decl_id("ObsState.s0"), Box::new([]), Box::new([]));
    let obs_step = Term::Const(decl_id("observeStep"), Box::new([]), Box::new([]));
    let intrinsic = Term::Const(decl_id("intrinsic"), Box::new([]), Box::new([]));
    let val_id = decl_id("IntrinsicVal");
    let val_clean_id = decl_id("IntrinsicVal.val_clean");
    let val_perturbed_id = decl_id("IntrinsicVal.val_perturbed");
    let cgg_eq_id = decl_id("CGGEq");
    let cgg_eq_refl_id = decl_id("CGGEq.refl");

    let s_obs = Term::App(Box::new(obs_step), Box::new(s0.clone()));
    let intrinsic_tgt_post = Term::App(
        Box::new(Term::App(Box::new(intrinsic.clone()), Box::new(l_tgt.clone()))),
        Box::new(s_obs.clone()),
    );
    let intrinsic_tgt_pre = Term::App(
        Box::new(Term::App(Box::new(intrinsic.clone()), Box::new(l_tgt))),
        Box::new(s0.clone()),
    );
    let intrinsic_other_post = Term::App(
        Box::new(Term::App(Box::new(intrinsic.clone()), Box::new(l_other.clone()))),
        Box::new(s_obs),
    );
    let intrinsic_other_pre = Term::App(
        Box::new(Term::App(Box::new(intrinsic), Box::new(l_other))),
        Box::new(s0),
    );

    let whnf_tgt_post = whnf_with_ctx(&env, &[], &intrinsic_tgt_post, &mut KernelBudget::default()).unwrap();
    let whnf_other_post = whnf_with_ctx(&env, &[], &intrinsic_other_post, &mut KernelBudget::default()).unwrap();
    assert_eq!(
        whnf_tgt_post,
        Term::Const(val_perturbed_id, Box::new([]), Box::new([])),
        "disturbed target locus must reduce to val_perturbed"
    );
    assert_eq!(
        whnf_other_post,
        Term::Const(val_clean_id, Box::new([]), Box::new([])),
        "non-target locus must remain val_clean even under disturbance"
    );
    assert!(
        is_def_eq_with_ctx(
            &env,
            &mut Vec::new(),
            &intrinsic_other_post,
            &intrinsic_other_pre,
            &mut KernelBudget::default(),
        )
        .unwrap()
    );
    assert!(
        !is_def_eq_with_ctx(
            &env,
            &mut Vec::new(),
            &intrinsic_tgt_post,
            &intrinsic_tgt_pre,
            &mut KernelBudget::default(),
        )
        .unwrap()
    );

    // Proving `intrinsic L_1 (observeStep s0) = intrinsic L_1 s0` by `refl val_clean` typechecks in `daoli-kernel`,
    // whereas attempting the same on `L_0` (`tgt`) fails with `TypeMismatch`.
    let make_eq_goal_and_cert = |lhs: Term, rhs: Term| -> (Vec<u8>, Vec<u8>) {
        let eq_ty = Term::App(
            Box::new(Term::App(
                Box::new(Term::App(
                    Box::new(Term::Const(cgg_eq_id, Box::new([Level::one()]), Box::new([]))),
                    Box::new(Term::Const(val_id, Box::new([]), Box::new([]))),
                )),
                Box::new(lhs),
            )),
            Box::new(rhs),
        );
        let refl_proof = Term::App(
            Box::new(Term::App(
                Box::new(Term::Const(cgg_eq_refl_id, Box::new([Level::one()]), Box::new([]))),
                Box::new(Term::Const(val_id, Box::new([]), Box::new([]))),
            )),
            Box::new(Term::Const(val_clean_id, Box::new([]), Box::new([]))),
        );
        let mut cert_b = bundle.clone();
        let mut goal_b = bundle.clone();
        goal_b.root_id = 10_000;
        for d in &mut cert_b.decls {
            if let DeclInput::Thm { id, ty, proof, .. } = d {
                if *id == cert_b.root_id {
                    *ty = eq_ty.clone();
                    *proof = refl_proof.clone();
                }
            }
        }
        goal_b.decls.retain(|d| !matches!(d, DeclInput::Thm { id, .. } if *id == bundle.root_id));
        goal_b.decls.push(DeclInput::Thm {
            id: 10_000,
            name: String::from("thm_other_invariant"),
            level_params: 0,
            eff_params: 0,
            declared_eff: TaintEffect::clean_s1(),
            totality: Totality::Total,
            ty: eq_ty,
            proof: Term::prop(),
            level_constraints: Vec::new(),
        });
        (
            encode_dcert(&cert_b, &mut KernelBudget::default()).unwrap(),
            encode_dcert(&goal_b, &mut KernelBudget::default()).unwrap(),
        )
    };

    let (other_cert, other_goal) = make_eq_goal_and_cert(intrinsic_other_post, intrinsic_other_pre);
    verify_dcert_against_goal_bundle(&other_cert, &other_goal, &mut KernelBudget::default())
        .expect("non-target locus invariance must typecheck in kernel");
    let (tgt_cert, tgt_goal) = make_eq_goal_and_cert(intrinsic_tgt_post, intrinsic_tgt_pre);
    assert_eq!(
        verify_dcert_against_goal_bundle(&tgt_cert, &tgt_goal, &mut KernelBudget::default())
            .unwrap_err(),
        KernelError::TypeMismatch,
        "target locus cannot pretend to be invariant under disturbance"
    );

    // Changing which locus is disturbed changes the goal theorem and fails swap check.
    let mut dist_other_bundle = dist_bundle.clone();
    dist_other_bundle.insert(
        "couplings",
        json::parse(r#"[{"observer":"obs","observed":"unrelated","disturbance":[["delta","1/2"]]}]"#)
            .unwrap(),
    );
    let other_loc_goal =
        build_independent_goal_bundle(&dist_other_bundle, Op14TheoremKind::ConditionalNonDisturbance)
            .unwrap();
    let mut swapped_loc_req = dist_bundle;
    swapped_loc_req.insert(
        "goal_dcert",
        Value::Array(other_loc_goal.iter().map(|&b| Value::number(b as usize)).collect()),
    );
    let swapped_loc_resp = op14(&swapped_loc_req);
    assert_eq!(swapped_loc_resp.str("status"), Some("KERNEL_REJECTED"), "{swapped_loc_resp:?}");
    assert_eq!(err_codes(&swapped_loc_resp), vec![String::from("E-CERT-ROOT-MISMATCH")]);

    // 2. Weak caller `goal_dcert` / bad `goal_sha256` can never downgrade independent goal check (`GOAL_ROOT_ID = 10_000`).
    let base = base_bundle_json();
    let mut emit_req = base.clone();
    emit_req.insert("emit_goal_dcert", Value::Bool(true));
    let emitted = op14(&emit_req);
    let emitted_sha = emitted.str("goal_sha256").unwrap();

    // Weak caller `goal_dcert` (just UnitProp at GOAL_ROOT_ID = 10_000) -> rejected!
    let (mut weak_goal_b, _) = decode_dcert(&goal_bytes, &mut KernelBudget::default()).unwrap();
    let unit_prop_id = weak_goal_b
        .decls
        .iter()
        .find_map(|d| match d {
            DeclInput::Inductive(ind) if ind.name == "UnitProp" => Some(ind.id),
            _ => None,
        })
        .unwrap();
    for d in &mut weak_goal_b.decls {
        if let DeclInput::Thm { id, ty, .. } = d {
            if *id == weak_goal_b.root_id {
                *ty = Term::Const(unit_prop_id, Box::new([]), Box::new([]));
            }
        }
    }
    let weak_goal_bytes = encode_dcert(&weak_goal_b, &mut KernelBudget::default()).unwrap();
    let mut weak_req = base.clone();
    weak_req.insert(
        "theorem_targets",
        Value::Array(vec![Value::from("thm_conditional_non_disturbance")]),
    );
    weak_req.insert(
        "goal_dcert",
        Value::Array(weak_goal_bytes.iter().map(|&b| Value::number(b as usize)).collect()),
    );
    let weak_resp = op14(&weak_req);
    assert_eq!(weak_resp.get("ok").and_then(|v| v.as_bool()), Some(false), "{weak_resp:?}");
    assert_eq!(weak_resp.str("status"), Some("KERNEL_REJECTED"));
    assert_eq!(err_codes(&weak_resp), vec![String::from("E-CERT-ROOT-MISMATCH")]);

    // Tampered `goal_sha256` -> rejected!
    let mut bad_sha_req = base.clone();
    bad_sha_req.insert("goal_sha256", Value::from("0".repeat(64)));
    let bad_sha_resp = op14(&bad_sha_req);
    assert_eq!(bad_sha_resp.get("ok").and_then(|v| v.as_bool()), Some(false), "{bad_sha_resp:?}");
    assert_eq!(bad_sha_resp.str("status"), Some("KERNEL_REJECTED"));
    assert_eq!(err_codes(&bad_sha_resp), vec![String::from("E-CERT-ROOT-MISMATCH")]);

    // Valid caller `goal_dcerts` + matching `goal_sha256` -> verified cleanly via BOTH independent + caller checks!
    let thms = emitted.get("theorems").and_then(|v| v.as_array()).unwrap();
    let mut goal_map = Value::object(&[]);
    let mut sha_map = Value::object(&[]);
    for thm in thms {
        let name = thm.str("name").unwrap();
        goal_map.insert(name, thm.get("goal_dcert").unwrap().clone());
        sha_map.insert(name, thm.get("goal_sha256").unwrap().clone());
    }
    let mut ok_req = base;
    ok_req.insert("goal_dcerts", goal_map);
    ok_req.insert("goal_sha256s", sha_map);
    let ok_resp = op14(&ok_req);
    assert_eq!(ok_resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{ok_resp:?}");
    assert_eq!(ok_resp.str("goal_origin"), Some("caller"));
    assert_eq!(ok_resp.str("goal_sha256"), Some(emitted_sha));
    assert_eq!(ok_resp.str("independent_goal_sha256"), Some(emitted_sha));
    assert_eq!(ok_resp.str("caller_goal_sha256"), Some(emitted_sha));
    assert_eq!(ok_resp.get("caller_goal_verified").and_then(|v| v.as_bool()), Some(true));
}

fn decode_hex_bytes(hex: &str) -> Vec<u8> {
    let raw = hex.as_bytes();
    assert_eq!(raw.len() % 2, 0);
    let mut out = Vec::with_capacity(raw.len() / 2);
    let nib = |b: u8| match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        b'A'..=b'F' => b - b'A' + 10,
        _ => panic!("bad hex byte {b}"),
    };
    let mut i = 0;
    while i < raw.len() {
        out.push((nib(raw[i]) << 4) | nib(raw[i + 1]));
        i += 2;
    }
    out
}

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = daoli_kernel::Sha256::digest(bytes);
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for b in digest {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

#[test]
fn op14_thm1_support_flows_nat_arithmetic_depleted_tamper_and_limits() {
    // 1. Passing fractional support_flows (common denom = 6: soil 9+2 >= 5+6, water 12+3 >= 9+3).
    let passing = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "export_lean": true,
            "emit_goal_dcert": true,
            "theorem_targets": ["thm_unfolding_step"],
            "loci": [{"id": "soil"}, {"id": "water"}],
            "support_flows": [
                {"locus": "soil", "reserve_before": "3/2", "supply": "1/3", "draw": "5/6", "floor": 1},
                {"locus": "water", "reserve_before": 2, "supply": "1/2", "draw": "3/2", "floor": "1/2"}
            ],
            "unfolding_step": {
                "verb": "生",
                "preconditions_hold": true,
                "expected_step_admissible": true
            }
        }"#,
    )
    .unwrap();
    let resp = op14(&passing);
    assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{resp:?}");
    assert_eq!(resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));
    let t1 = theorem_by_name(&resp, "thm_unfolding_step");
    assert_eq!(t1.str("branch"), Some("admissible"));
    let lean4 = t1.str("lean4").expect("lean4 export for Thm 1 support_flows");
    assert!(lean4.contains("UNat"), "{lean4}");
    assert!(lean4.contains("unatAdd"), "{lean4}");
    assert!(lean4.contains("FlowBudgetHolds"), "{lean4}");
    assert!(lean4.contains("drawFlow"), "{lean4}");

    // 2. Tampering ANY of draw/floor/supply/reserve_before MUST reject stale .dcert in daoli-kernel!
    let (stale_cert, orig_goal) =
        prove_theorem_dcert(&passing, Op14TheoremKind::UnfoldingStep).unwrap();
    verify_dcert_against_goal_bundle(&stale_cert, &orig_goal, &mut KernelBudget::default())
        .expect("original support_flows cert must verify");

    for (label, flows_json) in [
        (
            "tamper_draw_depleted",
            r#"[{"locus":"soil","reserve_before":"3/2","supply":"1/3","draw":"7/6","floor":1},{"locus":"water","reserve_before":2,"supply":"1/2","draw":"3/2","floor":"1/2"}]"#,
        ),
        (
            "tamper_floor_depleted",
            r#"[{"locus":"soil","reserve_before":"3/2","supply":"1/3","draw":"5/6","floor":"7/6"},{"locus":"water","reserve_before":2,"supply":"1/2","draw":"3/2","floor":"1/2"}]"#,
        ),
        (
            "tamper_supply_still_passing",
            r#"[{"locus":"soil","reserve_before":"3/2","supply":"1/2","draw":"5/6","floor":1},{"locus":"water","reserve_before":2,"supply":"1/2","draw":"3/2","floor":"1/2"}]"#,
        ),
        (
            "tamper_reserve_still_passing",
            r#"[{"locus":"soil","reserve_before":2,"supply":"1/3","draw":"5/6","floor":1},{"locus":"water","reserve_before":2,"supply":"1/2","draw":"3/2","floor":"1/2"}]"#,
        ),
    ] {
        let mut tampered = passing.clone();
        tampered.insert("support_flows", json::parse(flows_json).unwrap());
        let bad_goal =
            build_independent_goal_bundle(&tampered, Op14TheoremKind::UnfoldingStep).unwrap();
        let err = verify_dcert_against_goal_bundle(
            &stale_cert,
            &bad_goal,
            &mut KernelBudget::default(),
        )
        .unwrap_err();
        assert_eq!(err, KernelError::CertRootGoalMismatch, "{label}");

        let mut swapped = passing.clone();
        swapped.insert(
            "goal_dcert",
            Value::Array(bad_goal.iter().map(|&b| Value::number(b as usize)).collect()),
        );
        let rej = op14(&swapped);
        assert_eq!(rej.get("ok").and_then(|v| v.as_bool()), Some(false), "{label}: {rej:?}");
        assert_eq!(rej.str("status"), Some("KERNEL_REJECTED"), "{label}");
        assert_eq!(err_codes(&rej), vec![String::from("E-CERT-ROOT-MISMATCH")], "{label}");
    }

    // 3. Depleted support_flows: rejected when expected_step_admissible=true, certified refutation when false.
    let depleted = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "theorem_targets": ["thm_unfolding_step"],
            "loci": [{"id": "soil"}],
            "support_flows": [
                {"locus": "soil", "reserve_before": "1/2", "supply": "1/3", "draw": "2/3", "floor": "1/2"}
            ],
            "unfolding_step": {
                "verb": "取",
                "preconditions_hold": true,
                "expected_step_admissible": true
            }
        }"#,
    )
    .unwrap();
    let dep_rej = op14(&depleted);
    assert_eq!(dep_rej.get("ok").and_then(|v| v.as_bool()), Some(false), "{dep_rej:?}");
    assert_eq!(dep_rej.str("status"), Some("KERNEL_REJECTED"));
    assert_eq!(err_codes(&dep_rej), vec![String::from("E-CGG-SUPPORT-FLOW-DEPLETED")]);
    let wit = dep_rej.get("refutation_witness").expect("depleted refutation witness");
    assert_eq!(wit.str("branch"), Some("support_flow_depleted"));
    assert_eq!(wit.str("sha256").map(|s| s.len()), Some(64));

    let mut depleted_honest = depleted;
    depleted_honest.insert("export_lean", Value::Bool(true));
    depleted_honest.insert(
        "unfolding_step",
        json::parse(r#"{"verb":"取","preconditions_hold":true,"expected_step_admissible":false}"#)
            .unwrap(),
    );
    let dep_ok = op14(&depleted_honest);
    assert_eq!(dep_ok.get("ok").and_then(|v| v.as_bool()), Some(true), "{dep_ok:?}");
    assert_eq!(dep_ok.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    let t1_dep = theorem_by_name(&dep_ok, "thm_unfolding_step");
    assert_eq!(t1_dep.str("branch"), Some("support_flow_depleted"));
    let dep_lean = t1_dep.str("lean4").expect("depleted lean4 export");
    assert!(dep_lean.contains("unatDrop"), "{dep_lean}");
    assert!(dep_lean.contains("isNonZero"), "{dep_lean}");

    // 4. Clean E-CGG-LIMIT enforcement (>256 common denom or >256 scaled Nat) + exact 256 boundary pass.
    for (label, flows_json) in [
        (
            "den_gt_256",
            r#"[{"locus":"a","reserve_before":"1/257","supply":1,"draw":0,"floor":0}]"#,
        ),
        (
            "lcm_gt_256",
            r#"[{"locus":"a","reserve_before":"1/17","supply":"1/19","draw":0,"floor":0}]"#,
        ),
        (
            "nat_gt_256",
            r#"[{"locus":"a","reserve_before":257,"supply":0,"draw":0,"floor":0}]"#,
        ),
        (
            "sum_gt_256",
            r#"[{"locus":"a","reserve_before":200,"supply":100,"draw":10,"floor":10}]"#,
        ),
    ] {
        let mut lim = passing.clone();
        lim.insert("support_flows", json::parse(flows_json).unwrap());
        let r = op14(&lim);
        assert_eq!(r.get("ok").and_then(|v| v.as_bool()), Some(false), "{label}: {r:?}");
        assert_eq!(
            r.get("error").and_then(|e| e.str("code")),
            Some("E-CGG-LIMIT"),
            "{label}: {r:?}"
        );
    }

    let mut exact_256 = passing;
    exact_256.insert("export_lean", Value::Bool(false));
    exact_256.insert(
        "support_flows",
        json::parse(r#"[{"locus":"soil","reserve_before":128,"supply":128,"draw":128,"floor":128}]"#)
            .unwrap(),
    );
    let r256 = op14(&exact_256);
    assert_eq!(r256.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r256:?}");
}

#[test]
fn op14_thm3_fiber_map_table_clean_fibersplit_and_tamper_rejections() {
    // 1. Clean injective fiber_map + identity step_relation => genuine FiberNonCollision & StepNonDisturb.
    let clean = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "export_lean": true,
            "emit_goal_dcert": true,
            "claim_non_disturbance": true,
            "theorem_targets": ["thm_conditional_non_disturbance"],
            "loci": [{"id": "tgt"}, {"id": "unrelated"}],
            "couplings": [{
                "observer": "obs",
                "observed": "tgt",
                "fiber_map": [["s0", "o0"], ["s1", "o1"], ["s2", "o2"]],
                "step_relation": [["s0", "s0"], ["s1", "s1"], ["s2", "s2"]],
                "disturbance": []
            }]
        }"#,
    )
    .unwrap();
    let r_clean = op14(&clean);
    assert_eq!(r_clean.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_clean:?}");
    assert_eq!(r_clean.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(r_clean.str("disturbance_branch"), Some("zero_disturbance"));
    let t3_clean = theorem_by_name(&r_clean, "thm_conditional_non_disturbance");
    let lean_clean = t3_clean.str("lean4").expect("lean4 for clean fiber_map");
    assert!(lean_clean.contains("FiberNonCollision"), "{lean_clean}");
    assert!(lean_clean.contains("StepNonDisturb"), "{lean_clean}");
    assert!(lean_clean.contains("fiberMap"), "{lean_clean}");
    assert!(lean_clean.contains("postStep"), "{lean_clean}");

    // 2. Dynamic FiberSplit witness pair `(s0, s1)`: same obs `o_same`, distinct postStep obs (`o_same` vs `o_diff`).
    let split = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "export_lean": true,
            "claim_non_disturbance": false,
            "theorem_targets": ["thm_conditional_non_disturbance"],
            "loci": [{"id": "tgt"}],
            "couplings": [{
                "observer": "obs",
                "observed": "tgt",
                "fiber_map": [["s0", "o_same"], ["s1", "o_same"], ["s2", "o_diff"]],
                "step_relation": [["s0", "s0"], ["s1", "s2"], ["s2", "s2"]],
                "disturbance": []
            }]
        }"#,
    )
    .unwrap();
    let r_split = op14(&split);
    assert_eq!(r_split.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_split:?}");
    assert_eq!(r_split.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(r_split.str("disturbance_branch"), Some("fiber_split_witness"));
    let t3_split = theorem_by_name(&r_split, "thm_conditional_non_disturbance");
    assert_eq!(t3_split.str("branch"), Some("fiber_split_witness"));
    assert!(t3_split.str("lean4").unwrap().contains("CGGExists.intro"));

    // Claiming non-disturbance on a FiberSplit table MUST reject with REJECTED_BACKACTION_PRESENT + kernel witness!
    let mut split_bad_claim = split.clone();
    split_bad_claim.insert("claim_non_disturbance", Value::Bool(true));
    let r_split_rej = op14(&split_bad_claim);
    assert_eq!(r_split_rej.get("ok").and_then(|v| v.as_bool()), Some(false), "{r_split_rej:?}");
    assert_eq!(r_split_rej.str("status"), Some("REJECTED_BACKACTION_PRESENT"));
    assert_eq!(err_codes(&r_split_rej), vec![String::from("E-CGG-BACKACTION")]);
    assert_eq!(
        r_split_rej
            .get("refutation_witness")
            .and_then(|w| w.str("branch")),
        Some("backaction_refuted")
    );

    // 3. Static collision & step-only disturbance witnesses.
    let static_coll = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "claim_non_disturbance": false,
            "theorem_targets": ["thm_conditional_non_disturbance"],
            "loci": [{"id": "tgt"}],
            "couplings": [{
                "observer": "obs",
                "observed": "tgt",
                "fiber_map": [["s0", "o0"], ["s1", "o0"]],
                "disturbance": []
            }]
        }"#,
    )
    .unwrap();
    let r_sc = op14(&static_coll);
    assert_eq!(r_sc.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r_sc:?}");
    assert_eq!(r_sc.str("disturbance_branch"), Some("fiber_split_witness"));

    let step_dist = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "claim_non_disturbance": false,
            "theorem_targets": ["thm_conditional_non_disturbance"],
            "loci": [{"id": "tgt"}],
            "couplings": [{
                "observer": "obs",
                "observed": "tgt",
                "fiber_map": [["s0", "o0"], ["s1", "o1"]],
                "step_relation": [["s0", "s1"], ["s1", "s1"]],
                "disturbance": []
            }]
        }"#,
    )
    .unwrap();
    let r_sd = op14(&step_dist);
    assert_eq!(r_sd.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r_sd:?}");
    assert_eq!(r_sd.str("disturbance_branch"), Some("performative_backaction"));

    // 4. Tampering `fiber_map` or `step_relation` MUST reject stale .dcert in daoli-kernel!
    let (clean_cert, clean_goal) =
        prove_theorem_dcert(&clean, Op14TheoremKind::ConditionalNonDisturbance).unwrap();
    verify_dcert_against_goal_bundle(&clean_cert, &clean_goal, &mut KernelBudget::default())
        .expect("clean fiber_map cert verifies");

    for (label, couplings_json) in [
        (
            "tamper_fiber_map_swap",
            r#"[{"observer":"obs","observed":"tgt","fiber_map":[["s0","o1"],["s1","o0"],["s2","o2"]],"step_relation":[["s0","s0"],["s1","s1"],["s2","s2"]],"disturbance":[]}]"#,
        ),
        (
            "tamper_fiber_map_collide",
            r#"[{"observer":"obs","observed":"tgt","fiber_map":[["s0","o0"],["s1","o0"],["s2","o2"]],"step_relation":[["s0","s0"],["s1","s1"],["s2","s2"]],"disturbance":[]}]"#,
        ),
        (
            "tamper_step_relation",
            r#"[{"observer":"obs","observed":"tgt","fiber_map":[["s0","o0"],["s1","o1"],["s2","o2"]],"step_relation":[["s0","s1"],["s1","s1"],["s2","s2"]],"disturbance":[]}]"#,
        ),
    ] {
        let mut tampered = clean.clone();
        tampered.insert("couplings", json::parse(couplings_json).unwrap());
        let bad_goal = build_independent_goal_bundle(
            &tampered,
            Op14TheoremKind::ConditionalNonDisturbance,
        )
        .unwrap();
        assert_eq!(
            verify_dcert_against_goal_bundle(&clean_cert, &bad_goal, &mut KernelBudget::default())
                .unwrap_err(),
            KernelError::CertRootGoalMismatch,
            "{label}"
        );
    }
}

#[test]
fn op14_thm4_target_branch_constructive_separation_and_cross_branch_rejection() {
    let open_traj = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "export_lean": true,
            "emit_goal_dcert": true,
            "target_branch": "open_future",
            "theorem_targets": ["thm_open_future_or_capture"],
            "trajectory": {
                "nodes": ["q0", "q1", "q2"],
                "initial": "q0",
                "transitions": [["q0", "q1"], ["q1", "q2"], ["q2", "q2"]],
                "viable_nodes": ["q2"],
                "captured_basin": []
            }
        }"#,
    )
    .unwrap();
    let r_open = op14(&open_traj);
    assert_eq!(r_open.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r_open:?}");
    assert_eq!(r_open.str("open_future_branch"), Some("open_future"));
    let lean_open = r_open.str("lean4").unwrap();
    assert!(lean_open.contains("OpenFutureWitness"), "{lean_open}");
    assert!(!lean_open.contains("CGGOr.inl"), "target_branch=open_future must not wrap in Or.inl");

    let cap_traj = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "export_lean": true,
            "emit_goal_dcert": true,
            "target_branch": "capture",
            "theorem_targets": ["thm_open_future_or_capture"],
            "trajectory": {
                "nodes": ["q0", "q1", "q2"],
                "initial": "q0",
                "transitions": [["q0", "q1"], ["q1", "q0"], ["q2", "q2"]],
                "viable_nodes": ["q2"],
                "captured_basin": ["q0", "q1"]
            }
        }"#,
    )
    .unwrap();
    let r_cap = op14(&cap_traj);
    assert_eq!(r_cap.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r_cap:?}");
    assert_eq!(r_cap.str("open_future_branch"), Some("post_fixed_capture"));
    let lean_cap = r_cap.str("lean4").unwrap();
    assert!(lean_cap.contains("CaptureWitness"), "{lean_cap}");
    assert!(!lean_cap.contains("CGGOr.inr"), "target_branch=capture must not wrap in Or.inr");

    // Cross-branch rejection inside daoli-kernel: open_future cert CANNOT verify against capture goal or loose Or goal!
    let (open_cert, open_goal) =
        prove_theorem_dcert(&open_traj, Op14TheoremKind::OpenFutureOrCapture).unwrap();
    verify_dcert_against_goal_bundle(&open_cert, &open_goal, &mut KernelBudget::default())
        .expect("open_future cert verifies against open_future goal");

    let mut open_as_cap = open_traj.clone();
    open_as_cap.insert("target_branch", Value::from("capture"));
    let cap_goal_on_open =
        build_independent_goal_bundle(&open_as_cap, Op14TheoremKind::OpenFutureOrCapture).unwrap();
    assert_eq!(
        verify_dcert_against_goal_bundle(&open_cert, &cap_goal_on_open, &mut KernelBudget::default())
            .unwrap_err(),
        KernelError::CertRootGoalMismatch
    );

    let mut open_as_or = open_traj.clone();
    open_as_or.insert("target_branch", Value::Null);
    let or_goal_on_open =
        build_independent_goal_bundle(&open_as_or, Op14TheoremKind::OpenFutureOrCapture).unwrap();
    assert_eq!(
        verify_dcert_against_goal_bundle(&open_cert, &or_goal_on_open, &mut KernelBudget::default())
            .unwrap_err(),
        KernelError::CertRootGoalMismatch
    );

    // Requesting wrong target_branch on Op 14 rejects cleanly with E-CGG-TRAJECTORY-REJECTED!
    let wrong_cap = op14(&open_as_cap);
    assert_eq!(wrong_cap.get("ok").and_then(|v| v.as_bool()), Some(false), "{wrong_cap:?}");
    assert_eq!(wrong_cap.str("status"), Some("KERNEL_REJECTED"));
    assert_eq!(err_codes(&wrong_cap), vec![String::from("E-CGG-TRAJECTORY-REJECTED")]);

    let mut cap_as_open = cap_traj;
    cap_as_open.insert("target_branch", Value::from("open_future"));
    let wrong_open = op14(&cap_as_open);
    assert_eq!(wrong_open.get("ok").and_then(|v| v.as_bool()), Some(false), "{wrong_open:?}");
    assert_eq!(wrong_open.str("status"), Some("KERNEL_REJECTED"));
    assert_eq!(err_codes(&wrong_open), vec![String::from("E-CGG-TRAJECTORY-REJECTED")]);

    // Invalid target_branch string -> E-CGG-SYNTAX.
    let mut bad_tb = open_traj;
    bad_tb.insert("target_branch", Value::from("invalid_branch"));
    let r_bad_tb = op14(&bad_tb);
    assert_eq!(
        r_bad_tb.get("error").and_then(|e| e.str("code")),
        Some("E-CGG-SYNTAX")
    );
}

#[test]
fn op14_independent_vs_caller_goal_hashes_p2_separation() {
    let mut req = base_bundle_json();
    req.insert(
        "theorem_targets",
        Value::Array(vec![Value::from("thm_unfolding_step")]),
    );
    req.insert("emit_goal_dcert", Value::Bool(true));

    // 1. No caller goal: independent_goal_sha256 == goal_sha256 == sha256(emitted goal_dcert), no caller fields.
    let r_indep = op14(&req);
    assert_eq!(r_indep.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r_indep:?}");
    let emitted_hex = r_indep.str("goal_dcert").expect("emitted goal_dcert");
    let emitted_bytes = decode_hex_bytes(emitted_hex);
    let expected_indep_sha = sha256_hex(&emitted_bytes);
    assert_eq!(r_indep.str("independent_goal_sha256"), Some(expected_indep_sha.as_str()));
    assert_eq!(r_indep.str("goal_sha256"), Some(expected_indep_sha.as_str()));
    assert!(r_indep.get("caller_goal_sha256").is_none());
    assert!(r_indep.get("caller_goal_verified").is_none());

    // 2. Caller supplies distinct-byte but logically identical goal_dcert (renamed root theorem).
    let (mut renamed_goal, _) = decode_dcert(&emitted_bytes, &mut KernelBudget::default()).unwrap();
    for d in &mut renamed_goal.decls {
        if let DeclInput::Thm { id, name, .. } = d {
            if *id == renamed_goal.root_id {
                *name = String::from("caller_alias_unfolding_step");
            }
        }
    }
    let caller_bytes = encode_dcert(&renamed_goal, &mut KernelBudget::default()).unwrap();
    let expected_caller_sha = sha256_hex(&caller_bytes);
    assert_ne!(
        expected_caller_sha, expected_indep_sha,
        "renamed caller goal must have distinct SHA-256 bytes"
    );

    let mut caller_req = req.clone();
    caller_req.insert(
        "goal_dcert",
        Value::Array(caller_bytes.iter().map(|&b| Value::number(b as usize)).collect()),
    );
    let r_caller = op14(&caller_req);
    assert_eq!(r_caller.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r_caller:?}");
    assert_eq!(r_caller.str("goal_origin"), Some("caller"));
    // `goal_sha256` stays equal to `independent_goal_sha256` and matches emitted `goal_dcert`!
    assert_eq!(r_caller.str("independent_goal_sha256"), Some(expected_indep_sha.as_str()));
    assert_eq!(r_caller.str("goal_sha256"), Some(expected_indep_sha.as_str()));
    assert_eq!(r_caller.str("goal_dcert"), Some(emitted_hex));
    // Separate caller fields record caller's distinct SHA-256 and verification status!
    assert_eq!(r_caller.str("caller_goal_sha256"), Some(expected_caller_sha.as_str()));
    assert_eq!(
        r_caller.get("caller_goal_verified").and_then(|v| v.as_bool()),
        Some(true)
    );
    let t1 = theorem_by_name(&r_caller, "thm_unfolding_step");
    assert_eq!(t1.str("independent_goal_sha256"), Some(expected_indep_sha.as_str()));
    assert_eq!(t1.str("goal_sha256"), Some(expected_indep_sha.as_str()));
    assert_eq!(t1.str("caller_goal_sha256"), Some(expected_caller_sha.as_str()));
    assert_eq!(
        t1.get("caller_goal_verified").and_then(|v| v.as_bool()),
        Some(true)
    );

    // 3. Caller supplies matching `goal_sha256` only (no `goal_dcert`).
    let mut sha_only_req = req;
    sha_only_req.insert("goal_sha256", Value::from(expected_indep_sha.as_str()));
    let r_sha = op14(&sha_only_req);
    assert_eq!(r_sha.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r_sha:?}");
    assert_eq!(r_sha.str("independent_goal_sha256"), Some(expected_indep_sha.as_str()));
    assert_eq!(r_sha.str("goal_sha256"), Some(expected_indep_sha.as_str()));
    assert_eq!(r_sha.str("caller_goal_sha256"), Some(expected_indep_sha.as_str()));
    assert_eq!(
        r_sha.get("caller_goal_verified").and_then(|v| v.as_bool()),
        Some(true)
    );
}

#[test]
fn op14_thm3_multi_coupling_clean_table_plus_disturbed_nontable_regression() {
    // [P1-4] Regression: Coupling 0 has a Clean string-to-string `fiber_map`,
    // while Coupling 1 has non-empty `disturbance` with a non-table `fiber_map` (`[["open", true]]`).
    // Both goal and cert builders MUST fall through to the disturbed-coupling refutation path!
    let base_multi = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "export_lean": true,
            "emit_goal_dcert": true,
            "theorem_targets": ["thm_conditional_non_disturbance"],
            "loci": [
                {"id": "obs0"},
                {"id": "tgt0"},
                {"id": "obs1"},
                {"id": "tgt1"}
            ],
            "couplings": [
                {
                    "observer": "obs0",
                    "observed": "tgt0",
                    "fiber_map": [["s0", "o0"], ["s1", "o1"]],
                    "step_relation": [["s0", "s0"], ["s1", "s1"]],
                    "disturbance": []
                },
                {
                    "observer": "obs1",
                    "observed": "tgt1",
                    "fiber_map": [["open", true]],
                    "disturbance": [["delta", "perturbed"]]
                }
            ]
        }"#,
    )
    .unwrap();

    // 1. `claim_non_disturbance: false` -> proves `performative_backaction` (NOT `zero_disturbance`),
    // and cert verifies against independent goal bundle in `daoli-kernel`.
    let mut no_claim = base_multi.clone();
    no_claim.insert("claim_non_disturbance", Value::Bool(false));
    let r_no_claim = op14(&no_claim);
    assert_eq!(r_no_claim.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_no_claim:?}");
    assert_eq!(r_no_claim.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{r_no_claim:?}");
    assert_eq!(
        r_no_claim.str("disturbance_branch"),
        Some("performative_backaction"),
        "{r_no_claim:?}"
    );
    let lean_nc = r_no_claim.str("lean4").expect("lean4");
    assert!(lean_nc.contains("Empty"), "expected backaction refutation goal, got {lean_nc}");
    assert!(
        !lean_nc.contains("FiberNonCollision"),
        "must not emit Coupling 0 Clean fiber-table proof when Coupling 1 is disturbed: {lean_nc}"
    );
    let (cert_nc, goal_nc) =
        prove_theorem_dcert(&no_claim, Op14TheoremKind::ConditionalNonDisturbance).unwrap();
    verify_dcert_against_goal_bundle(&cert_nc, &goal_nc, &mut KernelBudget::default())
        .expect("disturbed multi-coupling cert verifies against independent goal");

    // 2. `claim_non_disturbance: true` -> rejects with `REJECTED_BACKACTION_PRESENT`,
    // `disturbance_branch: "backaction_refuted"`, and `refutation_witness` is the real backaction refutation!
    let mut with_claim = base_multi;
    with_claim.insert("claim_non_disturbance", Value::Bool(true));
    let r_claim = op14(&with_claim);
    assert_eq!(r_claim.get("ok").and_then(|v| v.as_bool()), Some(false), "{r_claim:?}");
    assert_eq!(r_claim.str("status"), Some("REJECTED_BACKACTION_PRESENT"), "{r_claim:?}");
    let rw = r_claim
        .get("refutation_witness")
        .expect("refutation_witness must be present");
    assert_eq!(rw.str("branch"), Some("backaction_refuted"), "{rw:?}");
    assert_eq!(
        r_claim.get("kernel_verified").and_then(|v| v.as_bool()),
        Some(false),
        "{r_claim:?}"
    );
    assert!(rw.str("sha256").is_some(), "{rw:?}");
    assert!(rw.str("goal_sha256").is_some(), "{rw:?}");
    let rw_lean = rw.str("lean4").expect("refutation_witness lean4");
    assert!(rw_lean.contains("Empty"), "refutation_witness must refute non-disturbance: {rw_lean}");
    assert!(
        !rw_lean.contains("FiberNonCollision"),
        "refutation_witness must NOT be Coupling 0's zero_disturbance proof: {rw_lean}"
    );
    let (cert_c, goal_c) =
        prove_theorem_dcert(&with_claim, Op14TheoremKind::ConditionalNonDisturbance).unwrap();
    verify_dcert_against_goal_bundle(&cert_c, &goal_c, &mut KernelBudget::default())
        .expect("backaction_refuted cert verifies against independent goal");
}

#[test]
fn op14_multi_step_folding_passes_and_emits_step_verdicts_and_goal_roundtrip() {
    let multi = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "lean_anchors": ["Becoming.Kernel.Modal", "OperationalSpace"],
            "emit_goal_dcert": true,
            "export_lean": true,
            "claim_non_disturbance": true,
            "loci": [
                {"id": "tgt", "kind": "entity"},
                {"id": "obs", "kind": "observer"},
                {"id": "unrelated", "kind": "entity"}
            ],
            "couplings": [
                {"observer": "obs", "observed": "tgt", "fiber_map": [["open", true]], "disturbance": []}
            ],
            "steps": [
                {
                    "step_index": 0,
                    "verb": "观",
                    "preconditions_hold": true,
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "reserve_before": "3/2",
                    "reserve_after": "5/4",
                    "floor": "1/2"
                },
                {
                    "step_index": 1,
                    "verb": "开",
                    "preconditions_hold": true,
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "reserve_before": "5/4",
                    "reserve_after": "1/1",
                    "floor": "1/2"
                },
                {
                    "step_index": 2,
                    "verb": "养",
                    "preconditions_hold": true,
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "reserve_before": "1/1",
                    "reserve_after": "3/4",
                    "floor": "1/2"
                }
            ]
        }"#,
    )
    .unwrap();

    let resp = op14(&multi);
    assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{resp:?}");
    assert_eq!(resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(resp.get("steps_folded").and_then(|v| v.as_u64()), Some(3));
    assert_eq!(resp.get("total_steps").and_then(|v| v.as_u64()), Some(3));
    assert_eq!(resp.get("reserve_depleted").and_then(|v| v.as_bool()), Some(false));
    assert_eq!(resp.str("open_future_branch"), Some("open_future"));
    assert_eq!(resp.str("disturbance_branch"), Some("zero_disturbance"));
    assert!(resp.str("lean4").is_some_and(|s| s.contains("DaoliKernelExport")));

    let verdicts = resp
        .get("step_verdicts")
        .and_then(|v| v.as_array())
        .expect("step_verdicts array");
    assert_eq!(verdicts.len(), 3);
    for (i, sv) in verdicts.iter().enumerate() {
        assert_eq!(sv.get("step_index").and_then(|v| v.as_u64()), Some(i as u64));
        assert_eq!(sv.get("ok").and_then(|v| v.as_bool()), Some(true));
        assert_eq!(sv.get("reserve_depleted").and_then(|v| v.as_bool()), Some(false));
        assert_eq!(
            sv.get("thm_unfolding_step")
                .and_then(|t| t.str("sha256"))
                .map(|s| s.len()),
            Some(64)
        );
        assert_eq!(
            sv.get("thm_uncoupled_invariance")
                .and_then(|t| t.str("sha256"))
                .map(|s| s.len()),
            Some(64)
        );
        assert_eq!(
            sv.get("thm_conditional_non_disturbance")
                .and_then(|t| t.str("sha256"))
                .map(|s| s.len()),
            Some(64)
        );
    }

    // Round-trip caller `goal_dcerts` on the multi-step bundle
    let thms = resp.get("theorems").and_then(|v| v.as_array()).unwrap();
    let mut goal_map = Value::object(&[]);
    for thm in thms {
        goal_map.insert(thm.str("name").unwrap(), thm.get("goal_dcert").unwrap().clone());
    }
    let mut rt_req = multi.clone();
    rt_req.insert("emit_goal_dcert", Value::Bool(false));
    rt_req.insert("export_lean", Value::Bool(false));
    rt_req.insert("goal_dcerts", goal_map);
    let rt_resp = op14(&rt_req);
    assert_eq!(rt_resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{rt_resp:?}");
    assert_eq!(rt_resp.str("goal_origin"), Some("caller"));
    assert_eq!(rt_resp.str("goal_sha256"), resp.str("goal_sha256"));
}

#[test]
fn op14_multi_step_fails_closed_at_first_failing_step() {
    // 1. Precondition failure at step 1
    let bad_pre = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "loci": [{"id": "tgt"}, {"id": "unrelated"}],
            "steps": [
                {"step_index": 0, "verb": "观", "preconditions_hold": true, "mutated_loci": ["tgt"], "observed_locus": "unrelated"},
                {"step_index": 1, "verb": "开", "preconditions_hold": false, "expected_step_admissible": true, "mutated_loci": ["tgt"], "observed_locus": "unrelated"},
                {"step_index": 2, "verb": "养", "preconditions_hold": true, "mutated_loci": ["tgt"], "observed_locus": "unrelated"}
            ]
        }"#,
    )
    .unwrap();
    let r_pre = op14(&bad_pre);
    assert_eq!(r_pre.get("ok").and_then(|v| v.as_bool()), Some(false), "{r_pre:?}");
    assert_eq!(r_pre.str("status"), Some("KERNEL_REJECTED"));
    assert_eq!(err_codes(&r_pre), vec![String::from("E-CGG-PRECONDITION-BLOCKED")]);
    assert_eq!(r_pre.get("failing_step_index").and_then(|v| v.as_u64()), Some(1));
    assert_eq!(r_pre.get("steps_folded").and_then(|v| v.as_u64()), Some(2));
    assert_eq!(r_pre.get("step_verdicts").and_then(|v| v.as_array()).map(|a| a.len()), Some(2));
    assert!(r_pre.get("refutation_witness").is_some());

    // 2. Coupled locus failure at step 1
    let bad_coupled = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "loci": [{"id": "tgt"}, {"id": "mid"}, {"id": "obs_locus"}],
            "steps": [
                {"step_index": 0, "verb": "观", "mutated_loci": ["tgt"], "observed_locus": "obs_locus"},
                {"step_index": 1, "verb": "耦", "mutated_loci": ["tgt"], "observed_locus": "obs_locus", "causal_edges": [["tgt", "mid"], ["mid", "obs_locus"]]}
            ]
        }"#,
    )
    .unwrap();
    let r_cpl = op14(&bad_coupled);
    assert_eq!(r_cpl.get("ok").and_then(|v| v.as_bool()), Some(false), "{r_cpl:?}");
    assert_eq!(r_cpl.str("status"), Some("REJECTED_COUPLED_LOCUS"));
    assert_eq!(err_codes(&r_cpl), vec![String::from("E-CGG-COUPLED-LOCUS")]);
    assert_eq!(r_cpl.get("failing_step_index").and_then(|v| v.as_u64()), Some(1));
    assert_eq!(
        r_cpl.get("refutation_witness").and_then(|w| w.str("branch")),
        Some("coupled_locus_refuted")
    );

    // 3. Undeclared backaction at step 1
    let bad_dist = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "claim_non_disturbance": true,
            "loci": [{"id": "tgt"}, {"id": "obs"}, {"id": "unrelated"}],
            "steps": [
                {
                    "step_index": 0,
                    "verb": "观",
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "couplings": [{"observer": "obs", "observed": "tgt", "disturbance": []}]
                },
                {
                    "step_index": 1,
                    "verb": "观",
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "couplings": [{"observer": "obs", "observed": "tgt", "disturbance": [["drift", "-1/3"]]}]
                }
            ]
        }"#,
    )
    .unwrap();
    let r_dist = op14(&bad_dist);
    assert_eq!(r_dist.get("ok").and_then(|v| v.as_bool()), Some(false), "{r_dist:?}");
    assert_eq!(r_dist.str("status"), Some("REJECTED_BACKACTION_PRESENT"));
    assert_eq!(err_codes(&r_dist), vec![String::from("E-CGG-BACKACTION")]);
    assert_eq!(r_dist.get("failing_step_index").and_then(|v| v.as_u64()), Some(1));
    assert_eq!(
        r_dist.get("refutation_witness").and_then(|w| w.str("branch")),
        Some("backaction_refuted")
    );
}

#[test]
fn op14_multi_step_reserve_drain_enforces_exact_rationals_and_capture_basin() {
    // 1. Depleted reserve (`999999999999999999/2000000000000000000 < 1/2`) while claiming open viability -> REJECTED_RESERVE_DEPLETED
    let depleted_open = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "loci": [{"id": "tgt"}, {"id": "unrelated"}],
            "steps": [
                {
                    "step_index": 0,
                    "verb": "养",
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "reserve_before": "1/1",
                    "reserve_after": "1000000000000000001/2000000000000000000",
                    "floor": "1/2"
                },
                {
                    "step_index": 1,
                    "verb": "耗",
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "reserve_before": "1000000000000000001/2000000000000000000",
                    "reserve_after": "999999999999999999/2000000000000000000",
                    "floor": "1/2"
                }
            ],
            "trajectory": {
                "nodes": ["q0", "q1", "q2"],
                "initial": "q0",
                "transitions": [["q0", "q1"], ["q1", "q2"], ["q2", "q2"]],
                "viable_nodes": ["q2"],
                "captured_basin": []
            }
        }"#,
    )
    .unwrap();
    let r_dep = op14(&depleted_open);
    assert_eq!(r_dep.get("ok").and_then(|v| v.as_bool()), Some(false), "{r_dep:?}");
    assert_eq!(r_dep.str("status"), Some("REJECTED_RESERVE_DEPLETED"));
    assert_eq!(err_codes(&r_dep), vec![String::from("E-CGG-RESERVE-DEPLETED")]);
    assert_eq!(r_dep.get("reserve_depleted").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(r_dep.get("failing_step_index").and_then(|v| v.as_u64()), Some(1));
    assert_eq!(
        r_dep.get("refutation_witness").and_then(|w| w.str("branch")),
        Some("reserve_depleted_refuted")
    );

    // 2. Depleted reserve modeled explicitly as `captured_basin` -> emits `post_fixed_capture` DCERT\x01
    let depleted_captured = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "loci": [{"id": "tgt"}, {"id": "unrelated"}],
            "steps": [
                {
                    "step_index": 0,
                    "verb": "观",
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "reserve_before": "3/4",
                    "reserve_after": "1/2",
                    "floor": "1/2"
                },
                {
                    "step_index": 1,
                    "verb": "锁",
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "reserve_before": "1/2",
                    "reserve_after": "1/4",
                    "floor": "1/2"
                }
            ],
            "trajectory": {
                "nodes": ["q0", "q1", "q_viable"],
                "initial": "q0",
                "transitions": [["q0", "q1"], ["q1", "q0"], ["q_viable", "q_viable"]],
                "viable_nodes": ["q_viable"],
                "captured_basin": ["q0", "q1"]
            }
        }"#,
    )
    .unwrap();
    let r_cap = op14(&depleted_captured);
    assert_eq!(r_cap.get("ok").and_then(|v| v.as_bool()), Some(true), "{r_cap:?}");
    assert_eq!(r_cap.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(r_cap.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(r_cap.get("reserve_depleted").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(r_cap.str("open_future_branch"), Some("post_fixed_capture"));
    let t4 = theorem_by_name(&r_cap, "thm_open_future_or_capture");
    assert_eq!(t4.str("branch"), Some("post_fixed_capture"));
    assert_eq!(t4.str("becoming_anchor"), Some("Becoming.Kernel.Modal"));
}

#[test]
fn op14_multi_step_preserves_rule2_fw2_u_isolation_s3_and_wall4() {
    // Rule 2 (`依然未知`) inside a step keeps the bundle UNDECIDED_UNMAPPED_YET
    let rule2 = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "steps": [
                {"verb": "观", "reserve_after": "1/2", "floor": "1/4"},
                {"verb": "依然未知"}
            ]
        }"#,
    )
    .unwrap();
    let r2 = op14(&rule2);
    assert_eq!(r2.get("ok").and_then(|v| v.as_bool()), Some(true), "{r2:?}");
    assert_eq!(r2.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    assert_eq!(r2.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));

    // FW2: S2 or S3 step inside S1 anchored bundle -> REJECTED_FW2
    for st in ["S2", "S3"] {
        let fw2 = json::parse(&format!(
            r#"{{
                "schema_version": "cgg-wall3-v1",
                "stratum": "S1",
                "lean_anchors": ["Becoming.Kernel.Modal"],
                "steps": [{{"verb": "行", "stratum": "{st}"}}]
            }}"#
        ))
        .unwrap();
        let rf = op14(&fw2);
        assert_eq!(rf.get("ok").and_then(|v| v.as_bool()), Some(false), "{rf:?}");
        assert_eq!(rf.str("status"), Some("REJECTED_FW2"));
        assert_eq!(err_codes(&rf), vec![String::from("E-CGG-FW2-SMUGGLE")]);
    }

    // Isolated reading `[U]` inside steps -> REJECTED_READING_U
    let u_step = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "steps": [{"verb": "读", "stratum": "U"}]
        }"#,
    )
    .unwrap();
    let ru = op14(&u_step);
    assert_eq!(ru.get("ok").and_then(|v| v.as_bool()), Some(false), "{ru:?}");
    assert_eq!(ru.str("status"), Some("REJECTED_READING_U"));
    assert_eq!(err_codes(&ru), vec![String::from("E-CGG-FW2-TAINT")]);

    // Wall 4: 65 steps -> WALL_UNDECIDABLE_DELEGATE; 64 steps -> FINITE_MODEL_PROPERTY_PROVED
    let steps_65 = format!(
        r#"{{"schema_version":"cgg-wall3-v1","stratum":"S1","steps":[{}]}}"#,
        (0..65)
            .map(|i| format!(r#"{{"step_index":{i},"verb":"观"}}"#))
            .collect::<Vec<_>>()
            .join(",")
    );
    let r65 = op14_raw(&steps_65);
    assert_eq!(r65.get("ok").and_then(|v| v.as_bool()), Some(false), "{r65:?}");
    assert_eq!(r65.str("status"), Some("WALL_UNDECIDABLE_DELEGATE"));

    let steps_64 = format!(
        r#"{{"schema_version":"cgg-wall3-v1","stratum":"S1","steps":[{}]}}"#,
        (0..64)
            .map(|i| format!(r#"{{"step_index":{i},"verb":"观"}}"#))
            .collect::<Vec<_>>()
            .join(",")
    );
    let r64 = op14_raw(&steps_64);
    assert_eq!(r64.get("ok").and_then(|v| v.as_bool()), Some(true), "{r64:?}");
    assert_eq!(r64.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(r64.get("steps_folded").and_then(|v| v.as_u64()), Some(64));

    // Invalid rational inside `steps` -> E-CGG-SYNTAX
    let bad_rat = op14_raw(
        r#"{"schema_version":"cgg-wall3-v1","stratum":"S1","steps":[{"verb":"养","reserve_after":"0.5","floor":"1/4"}]}"#,
    );
    assert_eq!(
        bad_rat.get("error").and_then(|e| e.str("code")),
        Some("E-CGG-SYNTAX")
    );
}

#[test]
fn op14_multi_step_s1_header_with_s2_step_unanchored_verifies_at_joined_s2_stratum() {
    let s1_with_s2_step = json::parse(
        r#"{
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "lean_anchors": [],
            "emit_goal_dcert": true,
            "claim_non_disturbance": true,
            "loci": [{"id": "tgt"}, {"id": "obs"}, {"id": "unrelated"}],
            "couplings": [{"observer": "obs", "observed": "tgt", "disturbance": []}],
            "steps": [
                {
                    "step_index": 0,
                    "stratum": "S1",
                    "verb": "观",
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "reserve_after": "3/4",
                    "floor": "1/2"
                },
                {
                    "step_index": 1,
                    "stratum": "S2",
                    "verb": "测",
                    "mutated_loci": ["tgt"],
                    "observed_locus": "unrelated",
                    "reserve_after": "5/8",
                    "floor": "1/2"
                }
            ]
        }"#,
    )
    .unwrap();

    let resp = op14(&s1_with_s2_step);
    assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{resp:?}");
    assert_eq!(resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(resp.str("stratum"), Some("S2"));
    assert_eq!(resp.str("kernel_stratum"), Some("S2"));
    assert!(resp.get("lean4").is_none());
    for thm in resp.get("theorems").and_then(|v| v.as_array()).unwrap() {
        assert_eq!(thm.str("kernel_stratum"), Some("S2"));
        assert!(
            thm.get("becoming_anchor").is_none(),
            "joined S2 must never emit becoming_anchor: {thm:?}"
        );
    }

    // Round-trip caller `goal_dcerts` also verifies cleanly at S2
    let mut goal_map = Value::object(&[]);
    for thm in resp.get("theorems").and_then(|v| v.as_array()).unwrap() {
        goal_map.insert(thm.str("name").unwrap(), thm.get("goal_dcert").unwrap().clone());
    }
    let mut rt_req = s1_with_s2_step;
    rt_req.insert("emit_goal_dcert", Value::Bool(false));
    rt_req.insert("goal_dcerts", goal_map);
    let rt_resp = op14(&rt_req);
    assert_eq!(rt_resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{rt_resp:?}");
    assert_eq!(rt_resp.str("goal_origin"), Some("caller"));
    assert_eq!(rt_resp.str("goal_sha256"), resp.str("goal_sha256"));
}
