//! Integration test suite for `daoli-seed` (ZERO story words, pure abstract symbols).

use daoli_seed::json::{self, Value as V};
use daoli_seed::invoke_op;

fn call(op: u32, body: &str) -> V {
    let out = invoke_op(op, body.as_bytes());
    let s = core::str::from_utf8(&out).expect("utf8 output");
    json::parse(s).unwrap_or_else(|e| panic!("invalid json ({e}): {s}"))
}

fn call_text(op: u32, text: &str) -> V {
    let req = V::object(&[("text", V::from(text))]);
    call(op, &json::stringify(&req))
}

#[test]
fn op0_manifest() {
    let v = call(0, "{}");
    assert_eq!(v.get("ok"), Some(&V::Bool(true)));
    assert_eq!(v.str("engine"), Some("daoli-seed"));
    assert_eq!(v.str("canon_version"), Some("05-wen4-first-principles"));
    assert_eq!(v.str("trace_model"), Some("FullGlyphDelta"));
    assert_eq!(v.get("axioms").and_then(|x| x.usize().ok()), Some(0));
    assert_eq!(v.list("s0_atoms").len(), 16);
    assert_eq!(v.list("l0_plus_atoms").len(), 2);
    assert_eq!(v.list("l0_plus_calculus_atoms").len(), 5);
    assert_eq!(v.list("four_walls").len(), 4);
    assert_eq!(v.list("four_wall_guardrail").len(), 5);
    assert_eq!(v.list("scale_subops").len(), 4);
    assert_eq!(v.list("causal_poset_feedback_ops").len(), 3);
    assert_eq!(v.list("l0_plus_plus_quantum_ops").len(), 5);
    assert_eq!(v.list("ops").len(), 17);
}

#[test]
fn op1_04c_first_principles_canon() {
    // 1. 域 (carrier) + 同蕴 / 闭蕴
    let v_yun = call_text(1, "于色化，凡表皆有里实所映，且凡同蕴之实经动后仍同蕴，故此化乃动象也。");
    assert_eq!(v_yun.str("verdict"), Some("定"), "{v_yun:?}");
    assert_eq!(v_yun.str("stratum"), Some("S1"));
    assert_eq!(v_yun.get("sealable_to_dcert"), Some(&V::Bool(true)));

    // 2. 域含异实 (04c `域` carrier liberation)
    let v_yu = call_text(1, "域含异实甲乙，凡实经此化皆同于零；今甲乙所化同于零，乃断甲同于乙也。");
    assert_eq!(v_yu.str("verdict"), Some("⊥"), "{v_yu:?}");

    // 3. 闻 [U] Wall 3 isolation (`闻不入理`)
    let v_wen = call_text(1, "闻未核之录，径断器_A必守。");
    assert_eq!(v_wen.str("verdict"), Some("⊥"), "{v_wen:?}");
    assert_eq!(v_wen.str("stratum"), Some("U"));
    assert_eq!(v_wen.str("firewall_code"), Some("E-WALL3-DU-ISOLATED"));

    // 4. Unfold `量` / `不逾` / `环贯` / `乱` in canon
    let uf_scale = call(9, r#"{"glyph":"量","depth":2,"simulate_shift":false}"#);
    assert_eq!(uf_scale.get("ok"), Some(&V::Bool(true)));
    assert!(uf_scale.str("expanded_s0").unwrap_or("").contains("不逾"), "{uf_scale:?}");

    let uf_legacy = call(9, r#"{"glyph":"不越","depth":2,"simulate_shift":false}"#);
    assert_eq!(uf_legacy.get("ok"), Some(&V::Bool(true)));

    let uf_luan = call(9, r#"{"glyph":"乱","depth":2,"simulate_shift":false}"#);
    assert_eq!(uf_luan.get("ok"), Some(&V::Bool(true)));
    assert_eq!(uf_luan.get("rank").and_then(|x| x.usize().ok()), Some(4));
}

#[test]
fn op1_morphisms_and_vessels() {
    // DynamicXiang + Surjective
    let v1 = call_text(1, "于色化，凡表皆有里实所映，且凡同缕之实经动后仍同缕，故此化乃动象也。");
    assert_eq!(v1.str("verdict"), Some("定"), "{v1:?}");
    assert_eq!(v1.str("stratum"), Some("S1"));
    assert_eq!(v1.get("sealable_to_dcert"), Some(&V::Bool(true)));

    // Injective elimination
    let v2 = call_text(1, "凡经此化而同缕者，其里实必同；今甲乙经此化而同缕，故甲同于乙也。");
    assert_eq!(v2.str("verdict"), Some("定"), "{v2:?}");

    // Missing injective premise -> 缺
    let v2_miss = call_text(1, "今甲乙经此化而同缕，故甲同于乙也。");
    assert_eq!(v2_miss.str("verdict"), Some("缺"), "{v2_miss:?}");
    assert_eq!(v2_miss.str("boundary_subcode"), Some("MISSING_PREMISE"));

    // Constant map counterexample -> ⊥
    let v6 = call_text(1, "群含异实甲乙，凡实经此化皆同于零；今甲乙所化同于零，乃断甲同于乙也。");
    assert_eq!(v6.str("verdict"), Some("⊥"), "{v6:?}");
    assert_eq!(v6.get("witness").and_then(|w| w.str("kind")), Some("finite_countermodel"));

    // Viable discrete vessel -> 定 (T2.2)
    let v3 = call_text(1, "于离散量，立器甲之器，初储乃十，凡步耗乃二且补乃三，底线乃五，故此器可守不竭也。");
    assert_eq!(v3.str("verdict"), Some("定"), "{v3:?}");

    // Exhausted discrete vessel -> ⊥ (farkas_rat)
    let v7 = call_text(1, "于离散量，立器乙之器，初储有限，凡步补同于零且耗乃一，乃断此器可恒守不竭也。");
    assert_eq!(v7.str("verdict"), Some("⊥"), "{v7:?}");
    assert_eq!(v7.get("witness").and_then(|w| w.str("kind")), Some("farkas_rat"));
}

#[test]
fn op1_atlas_causal_and_firewalls() {
    // 3-cycle Z2 holonomy defect
    let v9 = call_text(1, "域_1、域_2、域_3三片成图册，各具二值；域_1同于域_2，域_2同于域_3，域_3异于域_1，乃断此图册有贯也。");
    assert_eq!(v9.str("verdict"), Some("⊥"), "{v9:?}");
    assert_eq!(v9.get("witness").and_then(|w| w.str("kind")), Some("holonomy_cycle"));

    // Causal confounding D2
    let v11 = call_text(1, "源动道_1且动道_2，道_1不在道_2之因果域；今独施止于道_1，乃断道_2必止也。");
    assert_eq!(v11.str("verdict"), Some("⊥"), "{v11:?}");

    // Wall 1: prefix-to-eternal
    let v12 = call_text(1, "取定界十立前境，历验器_A十步皆固，无他律保界外；遂据十步之验，径断器_A恒固也。");
    assert_eq!(v12.str("verdict"), Some("⊥"), "{v12:?}");
    assert_eq!(v12.str("firewall_code"), Some("E-FW1-PREFIX-TO-ETERNAL"));
    assert_eq!(v12.list("lean_anchors").len(), 0);
    assert_eq!(v12.get("sealable_to_dcert"), Some(&V::Bool(false)));

    // Wall 2: normative smuggle
    let v13 = call_text(1, "无补有耗之器必竭，此纯理之律也；今无愿向，径以此律必推应当弃竭器也。");
    assert_eq!(v13.str("verdict"), Some("⊥"), "{v13:?}");
    assert_eq!(v13.str("stratum"), Some("S3"));
    assert_eq!(v13.str("firewall_code"), Some("E-FW2-SMUGGLE"));
    assert_eq!(v13.list("lean_anchors").len(), 0);

    // Wall 3: U isolated
    let vu = call_text(1, "读未核之录，径断器_A必守。");
    assert_eq!(vu.str("verdict"), Some("⊥"), "{vu:?}");
    assert_eq!(vu.str("stratum"), Some("U"));
    assert_eq!(vu.str("firewall_code"), Some("E-WALL3-DU-ISOLATED"));

    // Wall 4: self-stratum quote
    let v14 = call_text(1, "于同格内设全映之化与全移之化，自称可于同格尽判凡句真伪，乃断同格自称无悖也。");
    assert_eq!(v14.str("verdict"), Some("⊥"), "{v14:?}");
    assert_eq!(v14.str("firewall_code"), Some("E-WALL4-STRATA"));
}

#[test]
fn op1_s2_retire_dag_and_b9_rules() {
    // S2 shift reopened
    let v16 = call_text(1, "于境_1境，甲固承重，盖然为安；越境_2，则复缺。今移境至境_2，问尚可凭旧略断其必安乎？");
    assert_eq!(v16.str("verdict"), Some("缺"), "{v16:?}");
    assert_eq!(v16.str("boundary_subcode"), Some("HORIZON_SHIFT_REOPENED"));
    assert_eq!(v16.str("stratum"), Some("S2"));

    // S1 retirement without false bot
    let v20 = call_text(1, "凡甲性且乙性者执之则稳，凡失乙性而执者必坠。物_1既甲性乙性而执之稳；既动而物_1失乙性，乃前稳之证退而坠矣。");
    assert_eq!(v20.str("verdict"), Some("退"), "{v20:?}");
    assert!(!v20.list("retired_chain").is_empty());

    // Post-retire contradiction
    let v21 = call_text(1, "唯甲性且乙性者执之始稳，失乙性则必不稳。物_1既甲性乙性而稳；既动而物_1失乙性，未换他物，乃仍断执此物必稳也。");
    assert_eq!(v21.str("verdict"), Some("⊥"), "{v21:?}");
    assert_eq!(v21.str("boundary_subcode"), Some("E-POST-RETIRE-CONTRADICTION"));

    // Stop + custom rank-2 def
    let v23 = call_text(1, "止戈为武。今既施武于戈道而复使戈道动移，问合于武乎？");
    assert_eq!(v23.str("verdict"), Some("⊥"), "{v23:?}");

    // 3-level acyclic DAG
    let v24 = call_text(1, "同缕而实异者，谓之单裂；凡境无单裂者，谓之澄；二澄相合而无戾者，谓之通。今域_1域_2二澄相合无戾，故合境必通也。");
    assert_eq!(v24.str("verdict"), Some("定"), "{v24:?}");

    // 2-step cycle + independent S2 strip check
    let v25 = call_text(1, "其一，由乙而立者，谓之甲；由甲而立者，谓之乙。其二，于境_1境，道_1通行盖然为通；越境_2，则复缺；今去境_1境，径断道_1恒通也。");
    assert_eq!(v25.str("verdict"), Some("⊥"), "{v25:?}");
    assert_eq!(v25.str("firewall_code"), Some("E_CIRCULAR_DISCHARGE"));
    assert_eq!(v25.list("s2_guards").len(), 1);

    // Dual-乎 choice question + alpha-invariance
    let q_a = call_text(1, "凡固且全者测之则稳，未固者测之不稳。物_1未固；物_2乃生命，篇未言其固与否。问测物_1必稳乎，问测物_2必稳乎？");
    let q_b = call_text(1, "凡性P且性Q者测之则稳，未性P者测之不稳。器_X未性P；器_Y乃生命，篇未言其性P与否。问测器_X必稳乎，问测器_Y必稳乎？");
    assert_eq!(q_a.list("question_verdicts").len(), 2);
    assert_eq!(q_a.list("question_verdicts")[0].str("verdict"), Some("⊥"));
    assert_eq!(q_a.list("question_verdicts")[1].str("verdict"), Some("缺"));
    assert_eq!(q_b.list("question_verdicts")[0].str("verdict"), Some("⊥"));
    assert_eq!(q_b.list("question_verdicts")[1].str("verdict"), Some("缺"));

    // B9 stress checks:
    // 1. 所观者之观 -> slot conflict AMBIGUOUS_PARSE
    let b9_1 = call_text(1, "观者之所不观者，非所观者之观也。");
    assert_eq!(b9_1.str("verdict"), Some("缺"));
    assert_eq!(b9_1.str("boundary_subcode"), Some("AMBIGUOUS_PARSE"));

    // 2. Ambiguity overflow > 4 (3 entities * 2 `其` = 9)
    let b9_2 = call_text(1, "甲观乙，乙化丙，其不守则其竭；其可恒乎？");
    assert_eq!(b9_2.str("verdict"), Some("缺"));
    assert_eq!(b9_2.str("boundary_subcode"), Some("AMBIGUITY_OVERFLOW"));

    // 3. Unclosed conditional before `,故`
    let b9_3 = call_text(1, "若境粗而表同，若里异，则必盲，不可定，故当探之。");
    assert_eq!(b9_3.str("verdict"), Some("缺"));
    assert_eq!(b9_3.str("boundary_subcode"), Some("AMBIGUOUS_PARSE"));

    // 4. Rule 2 `如` -> UNMAPPED_YET
    let b9_rule2 = call_text(1, "观甲之势，如乙过丙，问此势可守乎？");
    assert_eq!(b9_rule2.str("verdict"), Some("缺"));
    assert_eq!(b9_rule2.str("boundary_subcode"), Some("UNMAPPED_YET"));

    // 5. Contiguous open run in pivot verb position -> UNMAPPED_RUN
    let b9_run = call_text(1, "甲己庚辛壬。");
    assert_eq!(b9_run.str("verdict"), Some("缺"));
    assert_eq!(b9_run.str("boundary_subcode"), Some("UNMAPPED_RUN"));
}

#[test]
fn op2_track_b_prose_bridge() {
    let b1 = call_text(2, "器有左右二室，各须蓄量不低于一始可通行；今唯合观二室总量为二，乃断必可通行。");
    assert_eq!(b1.str("trust_badge"), Some("S2_UNTRUSTED_SKETCH"));
    assert_eq!(b1.get("sealable_to_dcert"), Some(&V::Bool(false)));
    assert_eq!(b1.list("lean_anchors").len(), 0);
    assert_eq!(b1.get("never_certified_by_finite_logs"), Some(&V::Bool(true)));
    assert_eq!(b1.str("candidate_verdict"), Some("⊥"));
    assert!(!b1.list("dropped_terms").is_empty());

    let b2 = call_text(2, "设百器连环相耦，每步耗补皆随诸器储量之立方积而变，问任意初态皆永不枯竭乎？");
    assert_eq!(b2.str("candidate_verdict"), Some("缺"));
    assert_eq!(b2.str("boundary_subcode"), Some("OUT_OF_DECIDABLE_WINDOW"));
    assert_eq!(b2.get("sealable_to_dcert"), Some(&V::Bool(false)));
}

#[test]
fn op4_cross_group_analogy() {
    // Embedding `属` with ambient sidechannel tear (`TEAR_AMBIENT_SIDECHANNEL`)
    let tear_req = r#"{
        "group_a": {"size": 1, "reserve": "10", "drain": "1", "inflow": "2", "floor": "0",
                    "elements": [{"id": "a0", "role": "vessel", "drain": "1"}]},
        "group_b": {"size": 2, "reserve": "10", "drain": "1", "inflow": "2", "floor": "0",
                    "elements": [{"id": "b0", "role": "vessel", "drain": "1"},
                                 {"id": "b1", "role": "vessel", "drain": "2"}]}
    }"#;
    let res_tear = call(4, tear_req);
    assert_eq!(res_tear.str("relation"), Some("撕裂"), "{res_tear:?}");
    assert_eq!(res_tear.str("verdict"), Some("⊥"));
    assert_eq!(
        res_tear.get("report").and_then(|r| r.str("tear_code")),
        Some("TEAR_AMBIENT_SIDECHANNEL")
    );

    // Safe embedding `属`
    let safe_emb = r#"{
        "group_a": {"size": 1, "reserve": "10", "drain": "1", "inflow": "3", "floor": "0",
                    "elements": [{"id": "a0", "role": "vessel", "drain": "1"}]},
        "group_b": {"size": 2, "reserve": "10", "drain": "1", "inflow": "3", "floor": "0",
                    "elements": [{"id": "b0", "role": "vessel", "drain": "1"},
                                 {"id": "b1", "role": "vessel", "drain": "1"}]}
    }"#;
    let res_emb = call(4, safe_emb);
    assert_eq!(res_emb.str("relation"), Some("属"), "{res_emb:?}");
    assert_eq!(res_emb.str("verdict"), Some("定"));

    // Vacuous conflict
    let vac = r#"{
        "group_a": {"size": 1, "rules": ["unsat"], "reserve": "10", "drain": "1", "inflow": "2", "floor": "0"},
        "group_b": {"size": 1, "rules": ["viable"], "reserve": "10", "drain": "1", "inflow": "2", "floor": "0"}
    }"#;
    let res_vac = call(4, vac);
    assert_eq!(res_vac.str("verdict"), Some("⊥"));
    assert_eq!(
        res_vac.get("report").and_then(|r| r.str("tear_code")),
        Some("VACUOUS_CONFLICT")
    );
}

#[test]
fn op6_direct_ir_csp_and_overflow() {
    // Tier 2.3b non-group relational CSP (unsat 3-node coloring over 2 values)
    let ir_unsat = r#"{
        "atlas": {
            "patches": ["P0", "P1", "P2"],
            "values": ["0", "1"],
            "non_group": true,
            "edges": [
                {"src": 0, "dst": 1, "relation": "admissible", "admissible": [[0,1],[1,0]]},
                {"src": 1, "dst": 2, "relation": "admissible", "admissible": [[0,1],[1,0]]},
                {"src": 0, "dst": 2, "relation": "admissible", "admissible": [[0,1],[1,0]]}
            ]
        },
        "claims": [{"kind": "atlas_consistent"}]
    }"#;
    let out = call(6, ir_unsat);
    assert_eq!(out.str("verdict"), Some("⊥"), "{out:?}");
    assert_eq!(out.get("trace_summary").and_then(|t| t.str("tier")), Some("T2.3"));

    // BigRat overflow fail-closed (`1/0`)
    let ir_ovf = r#"{
        "scale": {
            "kind": "Rat",
            "vessels": [{"id": "V0", "init_reserve": "10", "drain": "1/0", "inflow": "1", "floor": "0", "delta": "1"}]
        },
        "claims": [{"kind": "vessel_viable"}]
    }"#;
    let out_ovf = call(6, ir_ovf);
    assert_eq!(out_ovf.str("verdict"), Some("缺"), "{out_ovf:?}");
    assert_eq!(out_ovf.str("boundary_subcode"), Some("ARITH_OVERFLOW"));
}

#[test]
fn op7_op8_op9_integration() {
    // op = 7 clean S1 passes, S2/S3/U rejected
    let s1_ok = call_text(7, "于色化，凡表皆有里实所映，且凡同缕之实经动后仍同缕，故此化乃动象也。");
    assert_eq!(s1_ok.get("ok"), Some(&V::Bool(true)));
    assert_eq!(s1_ok.get("sealable"), Some(&V::Bool(true)));
    assert_eq!(
        s1_ok.get("fiber_ir").and_then(|f| f.str("fiber_kind")),
        Some("DingV")
    );

    let s3_rej = call_text(7, "无补有耗之器必竭，此纯理之律也；今无愿向，径以此律必推应当弃竭器也。");
    assert_eq!(s3_rej.get("ok"), Some(&V::Bool(false)));
    assert_eq!(s3_rej.get("sealable"), Some(&V::Bool(false)));

    // op = 8 step_trace
    let tr = call_text(8, "止戈为武。今既施武于戈道而复使戈道动移，问合于武乎？");
    assert_eq!(tr.get("ok"), Some(&V::Bool(true)));
    assert_eq!(tr.str("verdict"), Some("⊥"));
    assert!(!tr.list("tokens").is_empty());

    // op = 9 unfold_glyph: canonical S1 vs unknown open symbol U
    let uf = call(9, r#"{"glyph":"武","depth":5,"simulate_shift":false}"#);
    assert_eq!(uf.get("ok"), Some(&V::Bool(true)));
    assert_eq!(uf.str("glyph"), Some("武"));
    assert_eq!(uf.get("rank").and_then(|x| x.usize().ok()), Some(2));
    assert_eq!(uf.str("stratum"), Some("S1"));

    let uf_unk = call(9, r#"{"glyph":"磬","depth":5,"simulate_shift":false}"#);
    assert_eq!(uf_unk.get("ok"), Some(&V::Bool(true)));
    assert_eq!(uf_unk.str("stratum"), Some("U"));
}

#[test]
fn seed_adv1_4bug_regressions() {
    // 1. Direct self-referential 1-cycle caught as E_CIRCULAR_DISCHARGE
    let self_cycle = call_text(1, "由甲而立者，谓之甲。故甲必安也。");
    assert_eq!(self_cycle.str("verdict"), Some("⊥"), "{self_cycle:?}");
    assert_eq!(self_cycle.str("firewall_code"), Some("E_CIRCULAR_DISCHARGE"));
    assert_eq!(self_cycle.get("witness").and_then(|w| w.str("kind")), Some("holonomy_cycle"));

    // 2a. Non-群 two-group compatible transfer
    let ok_tx = call_text(
        4,
        "于离散量，东组有独炉之器，凡步耗乃一且补乃二，故守也；西组共补乃四，含东炉耗一且西炉耗二；以化映东组之器至西组东炉，问东组守律可迁于西组乎？",
    );
    assert_eq!(ok_tx.str("verdict"), Some("定"), "{ok_tx:?}");
    assert_eq!(ok_tx.get("report").and_then(|r| r.get("ambient_safe")), Some(&V::Bool(true)));

    // 2b. Non-群 two-group ambient sidechannel tear (inflow 4 < drain 3+3)
    let tear_tx = call_text(
        4,
        "于离散量，前庭有独盏之器，凡步耗乃三且补乃三，故守也；后庭共补乃四，含前盏耗三且后盏耗三；以化映前庭之器至后庭前盏，问前庭守律可迁于后庭乎？",
    );
    assert_eq!(tear_tx.str("verdict"), Some("⊥"), "{tear_tx:?}");
    assert_eq!(
        tear_tx.get("report").and_then(|r| r.str("tear_code")),
        Some("TEAR_AMBIENT_SIDECHANNEL")
    );
    assert_eq!(tear_tx.get("report").and_then(|r| r.get("ambient_safe")), Some(&V::Bool(false)));

    // 2c. Single-group incomplete analogy fails closed as VACUOUS_CONFLICT
    let vac_tx = call_text(4, "于离散量，独炉步耗一且补二；问可迁乎？");
    assert_eq!(vac_tx.str("verdict"), Some("⊥"), "{vac_tx:?}");
    assert_eq!(
        vac_tx.get("report").and_then(|r| r.str("tear_code")),
        Some("VACUOUS_CONFLICT")
    );
}

#[test]
fn op16_f7_calculus_and_domain_guards() {
    let diff_ok = call(
        16,
        r#"{"mode":"diff_ring","target":"x","expr":{"op":"mul","left":{"op":"pow","arg":{"op":"var","name":"x"},"exp":2},"right":{"op":"add","left":{"op":"var","name":"x"},"right":{"op":"const","val":"3/2"}}},"env":{"x":"2"}}"#,
    );
    assert_eq!(diff_ok.get("ok"), Some(&V::Bool(true)), "{diff_ok:?}");
    assert_eq!(diff_ok.str("verdict"), Some("定"));
    assert_eq!(diff_ok.get("eq_verified"), Some(&V::Bool(true)));
    assert_eq!(diff_ok.str("symbolic_val"), Some("14"));
    assert_eq!(diff_ok.str("symbolic_deriv_val"), Some("18"));
    assert!(diff_ok.get("delta").is_some());

    let diff_guard = call(
        16,
        r#"{"mode":"diff_ring","target":"x","expr":{"op":"ln","arg":{"op":"var","name":"x"}},"env":{"x":"0"}}"#,
    );
    assert_eq!(diff_guard.get("ok"), Some(&V::Bool(false)), "{diff_guard:?}");
    assert_eq!(diff_guard.str("error_code"), Some("DOMAIN_GUARD_NONPOS_LN"));
    assert_eq!(diff_guard.str("verdict"), Some("悖"));

    let eta_lt = call(
        16,
        r#"{"mode":"compare_eta_star","relation":"lt","mu":{"lo":"693/1000","hi":"694/1000"},"eta":"1/2"}"#,
    );
    assert_eq!(eta_lt.get("ok"), Some(&V::Bool(true)), "{eta_lt:?}");
    assert_eq!(eta_lt.str("verdict"), Some("定"));

    let eta_yu = call(
        16,
        r#"{"mode":"compare_eta_star","relation":"lt","mu":{"lo":"693/1000","hi":"694/1000"},"eta":"3/2"}"#,
    );
    assert_eq!(eta_yu.get("ok"), Some(&V::Bool(true)), "{eta_yu:?}");
    assert_eq!(eta_yu.str("verdict"), Some("逾"));

    let overlap_que = call(
        16,
        r#"{"mode":"compare","relation":"lt","lhs":{"lo":"0","hi":"1"},"rhs":{"lo":"1/2","hi":"3/2"}}"#,
    );
    assert_eq!(overlap_que.get("ok"), Some(&V::Bool(true)), "{overlap_que:?}");
    assert_eq!(overlap_que.str("verdict"), Some("缺"));

    let kl_ok = call(
        16,
        r#"{"mode":"kl_div","p":["1","0"],"q":["1/2","1/2"],"terms":20,"bits_p":64}"#,
    );
    assert_eq!(kl_ok.get("ok"), Some(&V::Bool(true)), "{kl_ok:?}");
    assert_eq!(kl_ok.str("verdict"), Some("定"));
}

#[test]
fn op15_drift_escalation_ladder() {
    let stage1 = call(
        15,
        r#"{
          "action": "drift_ladder",
          "from_domain": "器",
          "base_fields": ["储", "耗", "位"],
          "traces": [
            {"state_label": "器甲", "coarse_obs": "稳", "constituent_slices": {"储": "高", "耗": "低", "位": "正"}, "action_history": ["守"], "outcome_live": true},
            {"state_label": "器乙", "coarse_obs": "稳", "constituent_slices": {"储": "高", "耗": "低", "位": "正"}, "action_history": ["守"], "outcome_live": true}
          ]
        }"#,
    );
    assert_eq!(stage1.get("ok"), Some(&V::Bool(true)), "{stage1:?}");
    assert_eq!(stage1.str("stage"), Some("USE_CACHED"));

    let stage2 = call(
        15,
        r#"{
          "action": "drift_ladder",
          "from_domain": "器",
          "base_fields": ["储", "耗", "位"],
          "traces": [
            {"state_label": "器甲", "coarse_obs": "稳", "constituent_slices": {"储": "高", "耗": "低", "位": "正"}, "action_history": ["行"], "outcome_live": true},
            {"state_label": "器乙", "coarse_obs": "稳", "constituent_slices": {"储": "低", "耗": "低", "位": "正"}, "action_history": ["行"], "outcome_live": false}
          ]
        }"#,
    );
    assert_eq!(stage2.get("ok"), Some(&V::Bool(true)), "{stage2:?}");
    assert_eq!(stage2.str("stage"), Some("DECOMPRESS_LOCALIZED"));
    assert_eq!(stage2.get("all_old_slices_blind"), Some(&V::Bool(false)));
    assert_eq!(stage2.list("drifted_slices"), &[V::from("储")]);

    let stage3 = call(
        15,
        r#"{
          "action": "drift_ladder",
          "from_domain": "器",
          "base_fields": ["储", "耗", "位"],
          "next_stage_index": 1,
          "traces": [
            {"state_label": "冷杯", "coarse_obs": "同象", "constituent_slices": {"储": "足", "耗": "稳", "位": "正"}, "action_history": ["握"], "outcome_live": true},
            {"state_label": "烫杯", "coarse_obs": "同象", "constituent_slices": {"储": "足", "耗": "稳", "位": "正"}, "action_history": ["握"], "outcome_live": false}
          ]
        }"#,
    );
    assert_eq!(stage3.get("ok"), Some(&V::Bool(true)), "{stage3:?}");
    assert_eq!(stage3.str("stage"), Some("ESCALATE_ENDOGENOUS_GENESIS"));
    assert_eq!(stage3.get("all_old_slices_blind"), Some(&V::Bool(true)));
    assert!(stage3.str("synthesized_wen4").unwrap().contains("立开维曰"));
}

#[test]
fn op15_intersubjective_mirror_calibration() {
    let restored = call(
        15,
        r#"{
          "action": "intersubjective_mirror",
          "shared_base_dims": ["底一", "底二"],
          "agents": [
            {"agent_id": "甲", "yu_name": "甲观喻", "preserved_qi": ["底一"], "discarded_lieyun": ["底二"]},
            {"agent_id": "乙", "yu_name": "乙观喻", "preserved_qi": ["底二"], "discarded_lieyun": ["底一"]}
          ]
        }"#,
    );
    assert_eq!(restored.get("ok"), Some(&V::Bool(true)), "{restored:?}");
    assert_eq!(restored.str("regime"), Some("JOINT_MIRROR_RESTORED"));
    assert_eq!(restored.get("strict_complementary_lift"), Some(&V::Bool(true)));

    let blind = call(
        15,
        r#"{
          "action": "intersubjective_mirror",
          "shared_base_dims": ["底一", "底二"],
          "agents": [
            {"agent_id": "甲", "yu_name": "同甲", "preserved_qi": ["底一"], "discarded_lieyun": ["底二"]},
            {"agent_id": "乙", "yu_name": "同乙", "preserved_qi": ["底一"], "discarded_lieyun": ["底二"]}
          ]
        }"#,
    );
    assert_eq!(blind.get("ok"), Some(&V::Bool(true)), "{blind:?}");
    assert_eq!(blind.str("regime"), Some("COERCIVE_UNIFORMITY_BLIND"));

    let obstr = call(
        15,
        r#"{
          "action": "intersubjective_mirror",
          "shared_base_dims": ["底一", "底二"],
          "agents": [
            {"agent_id": "甲", "yu_name": "甲观喻", "preserved_qi": ["底一"], "discarded_lieyun": ["底二"]},
            {"agent_id": "乙", "yu_name": "乙观喻", "preserved_qi": ["底二"], "discarded_lieyun": ["底一"]}
          ],
          "gluing_cover": {
            "atlas_id": "覆::扭曲",
            "values": ["态零", "态一"],
            "patches": [
              {"name": "片甲", "local_valid": [0]},
              {"name": "片乙", "local_valid": [0]}
            ],
            "overlaps": [{"src": 0, "dst": 1, "constraint": "neq", "label": "扭曲"}]
          }
        }"#,
    );
    assert_eq!(obstr.get("ok"), Some(&V::Bool(true)), "{obstr:?}");
    assert_eq!(obstr.str("regime"), Some("COVER_HOLONOMY_OBSTRUCTED"));
    assert_eq!(obstr.str("gluing_status"), Some("obstructed"));
}
