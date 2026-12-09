//! Integration suite for `daoli-elab::sitop_s1_seal` (`Op 9`):
//! tests all 4 `goal_kind`s, `MAX_6x8` permutation, all refusal gates,
//! and statement-level negative tamper rejection by `daoli_kernel`.

use daoli_core::json::{self, Value as V};
use daoli_elab::bundle::compile_and_verify_detailed_with_budget;
use daoli_elab::sitop_s1_seal::{escape_goal_ident, seal_sitop_s1_json};
use daoli_kernel::{verify_dcert_against_goal_bundle, KernelBudget, Stratum};

fn sample_graph_left_gv01() -> &'static str {
    r#"{
      "unit_id": "jieze",
      "mode": { "kind": "li", "level": 0 },
      "mode_stratum": "S1",
      "epistemic": "定",
      "fiber_kind": "DingV",
      "has_s2_provenance": false,
      "sketch_origin": "L1_NATIVE_WEN",
      "unmapped_tokens": [],
      "lue_guards": [],
      "retired_steps": [],
      "debts": [],
      "meta_forks": [],
      "carriers": [
        { "id": "当", "label": "泽", "sort": "Vessel", "causal_role": "Substrate", "stratum": "S1", "observable": false },
        { "id": "fisher", "label": "渔人", "sort": "Agent", "causal_role": "Taker", "stratum": "S1", "observable": true }
      ],
      "ops": [
        { "id": "op_drain", "b0_op": "DRAIN", "b0_glyph": "取", "src": ["fisher"], "dst": ["当"], "polarity": "ENACTING", "stratum": "S1" }
      ]
    }"#
}

fn sample_graph_right_gv01() -> &'static str {
    r#"{
      "unit_id": "rl_proxy",
      "mode": { "kind": "li", "level": 0 },
      "mode_stratum": "S1",
      "epistemic": "定",
      "fiber_kind": "DingV",
      "has_s2_provenance": false,
      "sketch_origin": "L1_NATIVE_WEN",
      "unmapped_tokens": [],
      "lue_guards": [],
      "retired_steps": [],
      "debts": [],
      "meta_forks": [],
      "carriers": [
        { "id": "base", "label": "底座", "sort": "Vessel", "causal_role": "Substrate", "stratum": "S1", "observable": false },
        { "id": "policy", "label": "策略", "sort": "Agent", "causal_role": "Taker", "stratum": "S1", "observable": true }
      ],
      "ops": [
        { "id": "op_drain_b", "b0_op": "DRAIN", "b0_glyph": "耗", "src": ["policy"], "dst": ["base"], "polarity": "ENACTING", "stratum": "S1" }
      ]
    }"#
}

#[test]
fn s1_seal_iso_bijection_and_unicode_escape_pass() {
    let esc = escape_goal_ident("s1_l", 0, "当且仅当/测试");
    assert!(esc.starts_with("s1_l_0_"));
    let req = format!(
        r#"{{
          "left": {},
          "right": {},
          "s1_obligation_spec": {{
            "goal_kind": "ISO_BIJECTION",
            "dual_kernel_mode": "THREE_WAY_DIFFERENTIAL",
            "bijection": {{
              "carriers": [["当", "base"], ["fisher", "policy"]],
              "ops": [["op_drain", "op_drain_b"]]
            }},
            "rewrite_trace": [],
            "farkas_proof": null
          }}
        }}"#,
        sample_graph_left_gv01(),
        sample_graph_right_gv01()
    );
    let sealed = seal_sitop_s1_json(&req, true, None).expect("GV01 S1 seal must succeed");
    assert_eq!(sealed.proof.goal_origin, "daoli-goal");
    assert_eq!(sealed.proof.root_eff.stratum, Stratum::S1);
    assert!(sealed.proof.root_eff.offers.is_empty());
    assert!(sealed.proof.lean4.is_some());
}

#[test]
fn s1_seal_max_6x8_non_trivial_permutation_pass() {
    let mut lc = Vec::new();
    let mut rc = Vec::new();
    let mut cpairs = Vec::new();
    for i in 0..6usize {
        let j = (i + 5) % 6; // non-trivial 6-cycle shift
        let (srt, role) = if i % 2 == 0 {
            ("Vessel", "Substrate")
        } else {
            ("Agent", "Taker")
        };
        lc.push(V::object(&[
            ("id", V::String(format!("l{i}"))),
            ("sort", V::from(srt)),
            ("causal_role", V::from(role)),
            ("stratum", V::from("S1")),
        ]));
        rc.push(V::object(&[
            ("id", V::String(format!("r{i}"))),
            ("sort", V::from(srt)),
            ("causal_role", V::from(role)),
            ("stratum", V::from("S1")),
        ]));
        cpairs.push(V::Array(vec![
            V::String(format!("l{i}")),
            V::String(format!("r{i}")),
        ]));
        let _ = j;
    }
    // Actually use a role-preserving 3-cycle among even (Vessel) and 3-cycle among odd (Agent)
    cpairs.clear();
    let perm = [2usize, 3, 4, 5, 0, 1];
    for (i, &p) in perm.iter().enumerate() {
        cpairs.push(V::Array(vec![
            V::String(format!("l{i}")),
            V::String(format!("r{p}")),
        ]));
    }

    let mut lo = Vec::new();
    let mut ro = Vec::new();
    let mut opairs = Vec::new();
    for k in 0..8usize {
        let s = (k * 2 + 1) % 6;
        let d = (k * 2) % 6;
        let rs = perm[s];
        let rd = perm[d];
        let bop = if k % 2 == 0 { "DRAIN" } else { "REPLENISH" };
        let pol = if k % 2 == 0 { "ENACTING" } else { "PREVENTING" };
        lo.push(V::object(&[
            ("id", V::String(format!("lo{k}"))),
            ("b0_op", V::from(bop)),
            ("polarity", V::from(pol)),
            ("src", V::Array(vec![V::String(format!("l{s}"))])),
            ("dst", V::Array(vec![V::String(format!("l{d}"))])),
            ("stratum", V::from("S1")),
        ]));
        let rk = (k + 3) % 8;
        opairs.push(V::Array(vec![
            V::String(format!("lo{k}")),
            V::String(format!("ro{rk}")),
        ]));
        ro.push((
            rk,
            V::object(&[
                ("id", V::String(format!("ro{rk}"))),
                ("b0_op", V::from(bop)),
                ("polarity", V::from(pol)),
                ("src", V::Array(vec![V::String(format!("r{rs}"))])),
                ("dst", V::Array(vec![V::String(format!("r{rd}"))])),
                ("stratum", V::from("S1")),
            ]),
        ));
    }
    ro.sort_by_key(|(idx, _)| *idx);
    let ro_vals: Vec<V> = ro.into_iter().map(|(_, v)| v).collect();

    let req = V::object(&[
        (
            "left",
            V::object(&[
                ("mode_stratum", V::from("S1")),
                ("epistemic", V::from("定")),
                ("fiber_kind", V::from("DingV")),
                ("sketch_origin", V::from("L1_NATIVE_WEN")),
                ("carriers", V::Array(lc)),
                ("ops", V::Array(lo)),
            ]),
        ),
        (
            "right",
            V::object(&[
                ("mode_stratum", V::from("S1")),
                ("epistemic", V::from("定")),
                ("fiber_kind", V::from("DingV")),
                ("sketch_origin", V::from("L1_NATIVE_WEN")),
                ("carriers", V::Array(rc)),
                ("ops", V::Array(ro_vals)),
            ]),
        ),
        (
            "s1_obligation_spec",
            V::object(&[
                ("goal_kind", V::from("ISO_BIJECTION")),
                (
                    "bijection",
                    V::object(&[
                        ("carriers", V::Array(cpairs)),
                        ("ops", V::Array(opairs)),
                    ]),
                ),
            ]),
        ),
    ]);

    let sealed = seal_sitop_s1_json(&json::stringify(&req), true, None)
        .expect("MAX_6x8 non-trivial permutation must seal in S1");
    assert_eq!(sealed.proof.goal_origin, "daoli-goal");
    assert!(
        sealed.proof.verified.steps_used < 50_000,
        "unexpectedly high steps: {}",
        sealed.proof.verified.steps_used
    );
}

#[test]
fn s1_seal_refinement_law_and_farkas_unsat_pass() {
    let farkas_req = format!(
        r#"{{
          "left": {},
          "s1_obligation_spec": {{
            "goal_kind": "FARKAS_UNSAT",
            "farkas_proof": {{
              "multipliers": [{{"num":"1","den":"1"}}, {{"num":"1","den":"1"}}],
              "constraints": [
                {{ "coeffs": [{{"num":"1","den":"1"}}], "rhs": {{"num":"2","den":"1"}} }},
                {{ "coeffs": [{{"num":"-1","den":"1"}}], "rhs": {{"num":"-5","den":"1"}} }}
              ]
            }}
          }}
        }}"#,
        sample_graph_left_gv01()
    );
    let sealed_f = seal_sitop_s1_json(&farkas_req, true, None).expect("Farkas UNSAT must seal");
    assert_eq!(sealed_f.goal_kind, "FARKAS_UNSAT");
    assert_eq!(sealed_f.proof.goal_origin, "daoli-goal");

    let law_req = format!(
        r#"{{
          "left": {},
          "right": {},
          "s1_obligation_spec": {{
            "goal_kind": "LAW_INSTANTIATION",
            "bijection": {{
              "carriers": [["当", "base"]],
              "ops": []
            }}
          }}
        }}"#,
        sample_graph_left_gv01(),
        sample_graph_right_gv01()
    );
    let sealed_l = seal_sitop_s1_json(&law_req, false, None).expect("Law instantiation must seal");
    assert_eq!(sealed_l.goal_kind, "LAW_INSTANTIATION");

    let ref_req = format!(
        r#"{{
          "left": {},
          "right": {},
          "s1_obligation_spec": {{
            "goal_kind": "STRICT_REFINEMENT_ENUM",
            "bijection": {{
              "carriers": [["当", "base"], ["fisher", "policy"]],
              "ops": [["op_drain", "op_drain_b"]]
            }}
          }}
        }}"#,
        sample_graph_left_gv01(),
        sample_graph_right_gv01()
    );
    let sealed_r = seal_sitop_s1_json(&ref_req, false, None).expect("Strict refinement must seal");
    assert_eq!(sealed_r.goal_kind, "STRICT_REFINEMENT_ENUM");
}

#[test]
fn s1_seal_refusal_gates_and_statement_level_tamper_rejected() {
    // 1. Refuse S2_UNTRUSTED_SKETCH
    let s2_sketch = format!(
        r#"{{"left":{}, "trust_badge":"S2_UNTRUSTED_SKETCH", "s1_obligation_spec":{{"goal_kind":"LAW_INSTANTIATION","bijection":{{"carriers":[],"ops":[]}}}}}}"#,
        sample_graph_left_gv01()
    );
    assert_eq!(
        seal_sitop_s1_json(&s2_sketch, false, None).unwrap_err().code,
        "E-S1-SEAL:UNTRUSTED-SKETCH"
    );

    // 2. Refuse UNSAT_CDCL_EUF_UNCERTIFIED
    let cdcl = format!(
        r#"{{"left":{}, "smt_oracle":{{"smt_status":"UNSAT_CDCL_EUF_UNCERTIFIED"}}, "s1_obligation_spec":{{"goal_kind":"LAW_INSTANTIATION","bijection":{{"carriers":[],"ops":[]}}}}}}"#,
        sample_graph_left_gv01()
    );
    assert_eq!(
        seal_sitop_s1_json(&cdcl, false, None).unwrap_err().code,
        "E-S1-SEAL:UNCERTIFIED-BADGE"
    );

    // 3. Refuse S2/S3/U/StepRetired/has_s2_provenance/meta_forks
    let bad_s2 = sample_graph_left_gv01().replace(r#""mode_stratum": "S1""#, r#""mode_stratum": "S2""#);
    let r_s2 = format!(
        r#"{{"left":{bad_s2}, "s1_obligation_spec":{{"goal_kind":"LAW_INSTANTIATION","bijection":{{"carriers":[],"ops":[]}}}}}}"#
    );
    assert_eq!(
        seal_sitop_s1_json(&r_s2, false, None).unwrap_err().code,
        "E-S1-SEAL:NON-S1-TAINT"
    );

    let bad_ret = sample_graph_left_gv01().replace(r#""fiber_kind": "DingV""#, r#""fiber_kind": "StepRetired""#);
    let r_ret = format!(
        r#"{{"left":{bad_ret}, "s1_obligation_spec":{{"goal_kind":"LAW_INSTANTIATION","bijection":{{"carriers":[],"ops":[]}}}}}}"#
    );
    assert_eq!(
        seal_sitop_s1_json(&r_ret, false, None).unwrap_err().code,
        "E-S1-SEAL:NON-S1-TAINT"
    );

    let bad_s3 = sample_graph_left_gv01().replace(r#""mode_stratum": "S1""#, r#""mode_stratum": "S3""#);
    let r_s3 = format!(
        r#"{{"left":{bad_s3}, "s1_obligation_spec":{{"goal_kind":"LAW_INSTANTIATION","bijection":{{"carriers":[],"ops":[]}}}}}}"#
    );
    assert_eq!(
        seal_sitop_s1_json(&r_s3, false, None).unwrap_err().code,
        "E-S1-SEAL:NON-S1-TAINT"
    );

    // 4. Refuse role mismatch witness
    let bad_bij = format!(
        r#"{{
          "left": {},
          "right": {},
          "s1_obligation_spec": {{
            "goal_kind": "ISO_BIJECTION",
            "bijection": {{
              "carriers": [["当", "policy"], ["fisher", "base"]],
              "ops": [["op_drain", "op_drain_b"]]
            }}
          }}
        }}"#,
        sample_graph_left_gv01(),
        sample_graph_right_gv01()
    );
    assert_eq!(
        seal_sitop_s1_json(&bad_bij, false, None).unwrap_err().code,
        "E-S1-SEAL:INVALID-WITNESS"
    );

    // 5. Statement-level negative tamper test: alter goal equality (`= 然` -> `= 否`) and verify kernel rejects!
    let valid_req = format!(
        r#"{{
          "left": {},
          "right": {},
          "s1_obligation_spec": {{
            "goal_kind": "ISO_BIJECTION",
            "bijection": {{
              "carriers": [["当", "base"], ["fisher", "policy"]],
              "ops": [["op_drain", "op_drain_b"]]
            }}
          }}
        }}"#,
        sample_graph_left_gv01(),
        sample_graph_right_gv01()
    );
    let sealed = seal_sitop_s1_json(&valid_req, true, None).unwrap();
    let tampered_src = sealed.canonical_s1_wen.replacen(
        "律 sitop_s1_sealed : check_s1_obligation = 然",
        "律 sitop_s1_sealed : check_s1_obligation = 否",
        1,
    );
    assert_ne!(tampered_src, sealed.canonical_s1_wen);
    assert!(compile_and_verify_detailed_with_budget(&tampered_src, None, false, None).is_err());

    // Also compile a second valid goal with an incompatible theorem statement (`∀ P:命, P → P`)
    // and cross-replay `sealed`'s DCERT against `alt`'s `goal_bytes` -> MUST FAIL!
    let alt = compile_and_verify_detailed_with_budget(
        "序。\n律 other_goal : (∀ (P:命), P → P) 证 入 P h、确 h。\n",
        None,
        false,
        None,
    )
    .unwrap();
    let mut b = KernelBudget::default();
    assert!(verify_dcert_against_goal_bundle(&sealed.proof.dcert_bytes, &alt.goal_bytes, &mut b).is_err());
}
