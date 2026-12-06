//! Integration tests for `daoli_cgg::trajectory_ir` native `#![no_std]` lowering -> `Op 14` -> `daoli-kernel`.

use daoli_cgg::execute_json_op;
use daoli_cgg::ir::{CombinatorSymbol, Stratum};
use daoli_cgg::json::{self, Value};
use daoli_cgg::trajectory_ir::{
    is_unmapped_glyph, lookup_compact_glyph, lower_sequence_to_op14_json, lower_verb_sequence_to_ir,
    CompactGlyphKind, CouplingEdge, ExactRational, LocusState, PositionalShiftMode, ScalarValue,
    TrajectoryGraph, TrajectoryStep, UnfoldingMode, UnfoldingTrajectoryIR,
    ALL_POSITIONAL_SHIFT_MODES, ALL_UNFOLDING_MODES,
};

fn invoke_op14_json(raw_json: &str) -> Value {
    let out = execute_json_op(14, raw_json.as_bytes());
    json::parse(core::str::from_utf8(&out).expect("valid utf8 from op 14"))
        .expect("valid json from op 14")
}

#[test]
fn compact_lexicon_covers_8_unfolding_modes_4_shifts_and_rule2_unknowns() {
    let exemplars = [
        (UnfoldingMode::CouplingBearing, "缘", CombinatorSymbol::K4FiberPin),
        (UnfoldingMode::HaltingClosing, "止", CombinatorSymbol::K2Restrict),
        (UnfoldingMode::OpeningPassthrough, "开", CombinatorSymbol::K5Reach),
        (UnfoldingMode::SplittingMerging, "分", CombinatorSymbol::K2ProjDom),
        (UnfoldingMode::FeedbackFixpoint, "复", CombinatorSymbol::K5Gfp),
        (UnfoldingMode::ProjectingNaming, "观", CombinatorSymbol::K4ContextEq),
        (UnfoldingMode::TurningReversing, "反", CombinatorSymbol::K3Swap),
        (UnfoldingMode::SustainingDissipating, "养", CombinatorSymbol::K2SigmaRefine),
    ];

    assert_eq!(ALL_UNFOLDING_MODES.len(), 8);
    assert_eq!(ALL_POSITIONAL_SHIFT_MODES.len(), 4);

    for (mode, glyph, expected_sym) in exemplars {
        let entry = lookup_compact_glyph(glyph).expect("exemplar in compact lexicon");
        assert_eq!(entry.kind, CompactGlyphKind::UnfoldingVerb(mode));
        assert_eq!(entry.combinator, expected_sym);
        assert!(!is_unmapped_glyph(glyph));
    }

    // Positional shifts (`名动`, `意动`, `使动`)
    assert_eq!(PositionalShiftMode::MingDong.zh_name(), "名动");
    assert_eq!(PositionalShiftMode::YiDong.zh_name(), "意动");
    assert_eq!(PositionalShiftMode::ShiDong.zh_name(), "使动");
    assert_eq!(
        lookup_compact_glyph("以").map(|e| e.kind),
        Some(CompactGlyphKind::ShiftMarker(PositionalShiftMode::YiDong))
    );
    assert_eq!(
        lookup_compact_glyph("使").map(|e| e.kind),
        Some(CompactGlyphKind::ShiftMarker(PositionalShiftMode::ShiDong))
    );

    // Dual-firewall split tokens (`当@即/今/应` & `常@恒/频/纲`)
    assert_eq!(lookup_compact_glyph("当@即").map(|e| e.stratum), Some(Stratum::S1));
    assert_eq!(lookup_compact_glyph("当@应").map(|e| e.stratum), Some(Stratum::S3));
    assert_eq!(lookup_compact_glyph("常@频").map(|e| e.stratum), Some(Stratum::S2));
    assert_eq!(lookup_compact_glyph("常@纲").map(|e| e.stratum), Some(Stratum::S3));

    // Rule 2 (`依然未知`): `如` and unseen glyphs stay explicitly unmapped
    assert!(is_unmapped_glyph("如"));
    assert!(is_unmapped_glyph("依然未知"));
    assert!(is_unmapped_glyph("鲲"));
}

#[test]
fn native_lowering_to_op14_verifies_open_future_and_lean4_export() {
    let mut tgt = LocusState::new("tgt");
    tgt.attrs.push((
        String::from("reserve"),
        ScalarValue::Rational(ExactRational::new(3, 2).unwrap()),
    ));
    tgt.allowed.push(String::from("open_channel"));

    let mut obs = LocusState::new("obs");
    obs.kind = String::from("observer");

    let mut unrelated = LocusState::new("unrelated");
    unrelated
        .attrs
        .push((String::from("intact"), ScalarValue::Bool(true)));

    let mut coupling = CouplingEdge::classical("obs", "tgt");
    coupling
        .fiber_map
        .push((String::from("open"), ScalarValue::Bool(true)));

    let ir = UnfoldingTrajectoryIR {
        stratum: Stratum::S1,
        lean_anchors: vec![String::from("Becoming.Kernel.Modal")],
        unmapped_slots: Vec::new(),
        export_lean: true,
        claim_non_disturbance: true,
        unbounded: false,
        theorem_targets: vec![
            String::from("thm_unfolding_step"),
            String::from("thm_uncoupled_invariance"),
            String::from("thm_conditional_non_disturbance"),
            String::from("thm_open_future_or_capture"),
        ],
        loci: vec![tgt, obs, unrelated],
        couplings: vec![coupling],
        step: TrajectoryStep::new("开", vec![String::from("tgt")], "unrelated"),
        steps: Vec::new(),
        trajectory: TrajectoryGraph {
            nodes: vec![
                String::from("q0"),
                String::from("q1"),
                String::from("q2"),
            ],
            initial: String::from("q0"),
            transitions: vec![
                (String::from("q0"), String::from("q1")),
                (String::from("q1"), String::from("q0")),
                (String::from("q1"), String::from("q2")),
                (String::from("q2"), String::from("q2")),
            ],
            viable_nodes: vec![String::from("q2")],
            captured_basin: Vec::new(),
        },
    };

    ir.validate_bounds().expect("within bounded Op 14 limits");
    let raw = ir.lower_sequence_to_op14_json();
    let resp = invoke_op14_json(&raw);

    assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{resp:?}");
    assert_eq!(resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(true));
    assert_eq!(resp.str("open_future_branch"), Some("open_future"));
    assert_eq!(resp.str("disturbance_branch"), Some("zero_disturbance"));
    assert_eq!(
        resp.str("overall_certification"),
        Some("NEVER_CERTIFIED_BY_FINITE_LOGS")
    );
    assert!(resp.str("lean4").is_some_and(|s| s.contains("DaoliKernelExport")));

    // Direct in-crate execution matches `execute_json_op(14, ...)` byte-for-byte in sha256.
    let direct = ir.verify_via_op14();
    assert_eq!(direct.str("sha256"), resp.str("sha256"));
}

#[test]
fn native_lowering_to_op14_verifies_post_fixed_capture() {
    let mut step = TrajectoryStep::new("闭", vec![String::from("sys")], "aside");
    step.preconditions_hold = false;
    step.expected_step_admissible = false;

    let ir = UnfoldingTrajectoryIR {
        stratum: Stratum::S2,
        lean_anchors: Vec::new(),
        unmapped_slots: Vec::new(),
        export_lean: false,
        claim_non_disturbance: true,
        unbounded: false,
        theorem_targets: vec![
            String::from("thm_unfolding_step"),
            String::from("thm_uncoupled_invariance"),
            String::from("thm_conditional_non_disturbance"),
            String::from("thm_open_future_or_capture"),
        ],
        loci: vec![
            LocusState::new("sys"),
            LocusState::new("obs"),
            LocusState::new("aside"),
        ],
        couplings: vec![CouplingEdge::classical("obs", "sys")],
        step,
        steps: Vec::new(),
        trajectory: TrajectoryGraph {
            nodes: vec![
                String::from("q0"),
                String::from("q1"),
                String::from("q_viable"),
            ],
            initial: String::from("q0"),
            transitions: vec![
                (String::from("q0"), String::from("q1")),
                (String::from("q1"), String::from("q0")),
                (String::from("q_viable"), String::from("q_viable")),
            ],
            viable_nodes: vec![String::from("q_viable")],
            captured_basin: vec![String::from("q0"), String::from("q1")],
        },
    };

    let resp = invoke_op14_json(&ir.lower_sequence_to_op14_json());
    assert_eq!(resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{resp:?}");
    assert_eq!(resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(resp.str("kernel_stratum"), Some("S2"));
    assert_eq!(resp.str("open_future_branch"), Some("post_fixed_capture"));
    assert!(resp.get("lean4").is_none());
    for thm in resp.get("theorems").and_then(|v| v.as_array()).unwrap() {
        assert!(thm.get("becoming_anchor").is_none(), "non-S1 must not emit becoming_anchor: {thm:?}");
    }
}

#[test]
fn native_lowering_to_op14_rejects_backaction_preserves_rule2_and_enforces_fw2() {
    // 1. REJECTED_BACKACTION_PRESENT (non-empty ExactRational disturbance + claim_non_disturbance=true)
    let mut perf_coupling = CouplingEdge::classical("obs", "sys");
    perf_coupling.disturbance.push((
        String::from("drift"),
        ScalarValue::Rational(ExactRational::new(-1, 4).unwrap()),
    ));

    let backaction_ir = UnfoldingTrajectoryIR {
        stratum: Stratum::S1,
        lean_anchors: Vec::new(),
        unmapped_slots: Vec::new(),
        export_lean: false,
        claim_non_disturbance: true,
        unbounded: false,
        theorem_targets: vec![String::from("thm_conditional_non_disturbance")],
        loci: vec![LocusState::new("sys"), LocusState::new("obs")],
        couplings: vec![perf_coupling],
        step: TrajectoryStep::new("观", vec![String::from("sys")], "aside"),
        steps: Vec::new(),
        trajectory: TrajectoryGraph {
            nodes: vec![String::from("q0")],
            initial: String::from("q0"),
            transitions: vec![(String::from("q0"), String::from("q0"))],
            viable_nodes: vec![String::from("q0")],
            captured_basin: Vec::new(),
        },
    };
    let ba_resp = invoke_op14_json(&backaction_ir.lower_sequence_to_op14_json());
    assert_eq!(ba_resp.get("ok").and_then(|v| v.as_bool()), Some(false), "{ba_resp:?}");
    assert_eq!(ba_resp.str("status"), Some("REJECTED_BACKACTION_PRESENT"));

    // 2. UNDECIDED_UNMAPPED_YET (`如` stays open per Rule 2)
    let rule2_json = lower_sequence_to_op14_json(
        &["观", "如"],
        "tgt",
        "unrelated",
        vec![CouplingEdge::classical("obs", "tgt")],
        Stratum::S1,
        true,
        false,
    )
    .expect("rule2 lowering");
    let r2_resp = invoke_op14_json(&rule2_json);
    assert_eq!(r2_resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{r2_resp:?}");
    assert_eq!(r2_resp.str("status"), Some("UNDECIDED_UNMAPPED_YET"));
    assert_eq!(r2_resp.get("kernel_verified").and_then(|v| v.as_bool()), Some(false));

    // 3. REJECTED_FW2 (`S3` with non-empty `lean_anchors`)
    let mut fw2_ir = backaction_ir.clone();
    fw2_ir.stratum = Stratum::S3;
    fw2_ir.lean_anchors = vec![String::from("Becoming.Kernel.Modal")];
    let fw2_resp = invoke_op14_json(&fw2_ir.lower_sequence_to_op14_json());
    assert_eq!(fw2_resp.get("ok").and_then(|v| v.as_bool()), Some(false), "{fw2_resp:?}");
    assert_eq!(fw2_resp.str("status"), Some("REJECTED_FW2"));
}

#[test]
fn native_sequence_lowering_distinguishes_open_future_and_capture_sequences() {
    let open_json = lower_sequence_to_op14_json(
        &["观", "开", "养"],
        "tgt",
        "unrelated",
        vec![CouplingEdge::classical("obs", "tgt")],
        Stratum::S1,
        true,
        false,
    )
    .expect("open sequence lowers");
    let open_resp = invoke_op14_json(&open_json);
    assert_eq!(open_resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{open_resp:?}");
    assert_eq!(open_resp.str("open_future_branch"), Some("open_future"));
    assert_eq!(open_resp.get("steps_folded").and_then(|v| v.as_u64()), Some(3));

    let capture_json = lower_sequence_to_op14_json(
        &["闭", "锁"],
        "tgt",
        "unrelated",
        vec![CouplingEdge::classical("obs", "tgt")],
        Stratum::S1,
        true,
        false,
    )
    .expect("capture sequence lowers");
    let cap_resp = invoke_op14_json(&capture_json);
    assert_eq!(cap_resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{cap_resp:?}");
    assert_eq!(cap_resp.str("open_future_branch"), Some("post_fixed_capture"));
    assert_eq!(cap_resp.get("steps_folded").and_then(|v| v.as_u64()), Some(2));

    // Over-limit verb sequence fails closed with E-CGG-WALL4-UNBOUNDED
    let long_verbs = ["开"; 65];
    let err = lower_verb_sequence_to_ir(
        &long_verbs,
        "tgt",
        "unrelated",
        Vec::new(),
        Stratum::S1,
        true,
        false,
    )
    .expect_err("65 steps exceeds 64-node Wall 4 limit");
    assert_eq!(err.code, "E-CGG-WALL4-UNBOUNDED");
}

#[test]
fn lower_verb_sequence_to_ir_63_closing_verbs_never_violates_validate_bounds() {
    let close_63 = ["闭"; 63];
    match lower_verb_sequence_to_ir(
        &close_63,
        "tgt",
        "unrelated",
        vec![CouplingEdge::classical("obs", "tgt")],
        Stratum::S1,
        true,
        false,
    ) {
        Ok(ir) => {
            assert!(
                ir.validate_bounds().is_ok(),
                "Ok(ir) must satisfy validate_bounds(); got nodes.len()={}",
                ir.trajectory.nodes.len()
            );
            let resp = ir.verify_via_op14();
            assert_eq!(resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"), "{resp:?}");
        }
        Err(diag) => {
            assert_eq!(diag.code, "E-CGG-WALL4-UNBOUNDED");
        }
    }
}

#[test]
fn multi_step_trajectory_ir_preserves_per_step_coupling_mutation_and_reserve_history() {
    let mut s0 = TrajectoryStep::new("观", vec![String::from("tgt")], "unrelated");
    s0.step_index = Some(0);
    s0.reserve_before = Some(ExactRational::new(3, 2).unwrap());
    s0.reserve_after = Some(ExactRational::new(5, 4).unwrap());
    s0.floor = Some(ExactRational::new(1, 2).unwrap());

    let mut s1 = TrajectoryStep::new("闭", vec![String::from("tgt")], "unrelated");
    s1.step_index = Some(1);
    s1.reserve_before = Some(ExactRational::new(5, 4).unwrap());
    s1.reserve_after = Some(ExactRational::new(1, 4).unwrap());
    s1.floor = Some(ExactRational::new(1, 2).unwrap());
    assert!(s1.reserve_after.unwrap().is_lt(s1.floor.unwrap()));

    let ir_depleted = UnfoldingTrajectoryIR {
        stratum: Stratum::S1,
        lean_anchors: vec![String::from("Becoming.Kernel.Modal")],
        unmapped_slots: Vec::new(),
        export_lean: false,
        claim_non_disturbance: true,
        unbounded: false,
        theorem_targets: vec![
            String::from("thm_unfolding_step"),
            String::from("thm_uncoupled_invariance"),
            String::from("thm_conditional_non_disturbance"),
            String::from("thm_open_future_or_capture"),
        ],
        loci: vec![
            LocusState::new("tgt"),
            LocusState::new("obs"),
            LocusState::new("unrelated"),
        ],
        couplings: vec![CouplingEdge::classical("obs", "tgt")],
        step: s1.clone(),
        steps: vec![s0.clone(), s1],
        trajectory: TrajectoryGraph {
            nodes: vec![String::from("q0"), String::from("q1")],
            initial: String::from("q0"),
            transitions: vec![
                (String::from("q0"), String::from("q1")),
                (String::from("q1"), String::from("q1")),
            ],
            viable_nodes: vec![String::from("q1")],
            captured_basin: Vec::new(),
        },
    };
    let dep_resp = ir_depleted.verify_via_op14();
    assert_eq!(dep_resp.get("ok").and_then(|v| v.as_bool()), Some(false), "{dep_resp:?}");
    assert_eq!(dep_resp.str("status"), Some("REJECTED_RESERVE_DEPLETED"));
    assert_eq!(dep_resp.get("failing_step_index").and_then(|v| v.as_u64()), Some(1));
    assert_eq!(dep_resp.get("reserve_depleted").and_then(|v| v.as_bool()), Some(true));

    // With explicit `captured_basin`, Op 14 verifies `post_fixed_capture` in `daoli-kernel`!
    let mut ir_captured = ir_depleted;
    ir_captured.trajectory = TrajectoryGraph {
        nodes: vec![
            String::from("q0"),
            String::from("q1"),
            String::from("q_viable"),
        ],
        initial: String::from("q0"),
        transitions: vec![
            (String::from("q0"), String::from("q1")),
            (String::from("q1"), String::from("q0")),
            (String::from("q_viable"), String::from("q_viable")),
        ],
        viable_nodes: vec![String::from("q_viable")],
        captured_basin: vec![String::from("q0"), String::from("q1")],
    };
    let cap_resp = ir_captured.verify_via_op14();
    assert_eq!(cap_resp.get("ok").and_then(|v| v.as_bool()), Some(true), "{cap_resp:?}");
    assert_eq!(cap_resp.str("status"), Some("FINITE_MODEL_PROPERTY_PROVED"));
    assert_eq!(cap_resp.str("open_future_branch"), Some("post_fixed_capture"));
    assert_eq!(cap_resp.get("reserve_depleted").and_then(|v| v.as_bool()), Some(true));
}
