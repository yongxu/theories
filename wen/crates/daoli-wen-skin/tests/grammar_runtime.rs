//! Integration tests for `daoli_wen_skin::classical::general::grammar_runtime`
//! and the new `wen_general` CLI subcommands (`grammar-check`, `focus`, `drift`).

use std::process::Command;

use daoli_wen_skin::classical::general::{
    CausalRole, CollisionSource, DriftStatus, ExactRat, FocusEntry, FocusOrigin, FocusResolution,
    FocusStack, FrameValidation, GeneralSession, GradableDriftTracker, GradableVerdict,
    GrammarFamily, GrammarPrimitiveEntry, RoleBinding, RoleSlotSpec, ScaleObservation,
    SingleCharGrammarRegistry, SitOpRoleFrame, ThresholdBand, EXCLUDED_PRAGMATIC_SCOPES,
};

fn assert_pure_li_dual_edition_gwen(src: &str, label: &str) {
    assert!(
        !src.contains("立据") && !src.contains("立公") && !src.contains("sorry"),
        "{label}: emitted .gwen must contain zero 立据/立公/sorry:\n{src}"
    );
    assert!(
        !src.contains("prior_verdict : 然否 := 真然")
            && !src.contains("later_verdict : 然否 := 假然"),
        "{label}: emitted .gwen must not contain vacuous dummy boolean verdicts:\n{src}"
    );
    assert!(
        src.contains("立型 度判|DwVerdict") && src.contains("立型 数位|DwDigits"),
        "{label}: emitted .gwen must encode real 4-state DwVerdict and DwDigits:\n{src}"
    );
    let mut sess = GeneralSession::with_bootstrap().expect("bootstrap session");
    let bundle = sess
        .compile(src)
        .unwrap_or_else(|e| panic!("{label}: emitted .gwen failed to compile: {e}\n{src}"));
    assert!(!bundle.chapters.is_empty(), "{label}: expected at least 1 chapter");
    for ch in &bundle.chapters {
        assert_eq!(
            ch.wall_bits, 0,
            "{label}: expected pure 理 (wall_bits == 0), got {}",
            ch.wall_bits
        );
        assert!(
            ch.dual_edition_verified,
            "{label}: expected dual_edition_verified == true"
        );
    }
}

#[test]
fn focus_stack_unique_missing_and_zero_guess_tie() {
    let mut stack = FocusStack::new();
    // Missing on empty stack -> 缺
    let empty_res = stack.resolve_hint(Some("Agent"), None);
    assert_eq!(empty_res, FocusResolution::Missing);
    assert_eq!(empty_res.to_verdict(), GradableVerdict::Que);
    assert_eq!(empty_res.to_tri_verdict(), "openLocus");

    // Push two equal-(depth, weight) entries in the same domain -> MUST return Ambiguous (缺)
    stack.push(FocusEntry::new("x", "Agent", 1, 5, FocusOrigin::ObjectDecl));
    stack.push(FocusEntry::new("y", "Agent", 1, 5, FocusOrigin::LocalLet));
    let tie = stack.resolve_hint(Some("Agent"), None);
    match &tie {
        FocusResolution::Ambiguous(cands) => {
            assert_eq!(cands.len(), 2);
            let ids: Vec<&str> = cands.iter().map(|e| e.ident.as_str()).collect();
            assert!(ids.contains(&"x") && ids.contains(&"y"));
        }
        other => panic!("expected Ambiguous on equal (scope_depth, weight) tie, got {other:?}"),
    }
    assert_eq!(tie.to_verdict(), GradableVerdict::Que);
    assert_eq!(tie.to_tri_verdict(), "openLocus");

    // Higher scope_depth strictly dominates higher weight at shallower depth
    stack.push(FocusEntry::new("outer_heavy", "Agent", 0, 999, FocusOrigin::ParamBinder));
    assert!(matches!(stack.resolve_hint(Some("Agent"), None), FocusResolution::Ambiguous(_)));

    stack.push(FocusEntry::new("inner", "Agent", 2, 1, FocusOrigin::QuantifierBinder));
    let uniq = stack.resolve_hint(Some("Agent"), None);
    match &uniq {
        FocusResolution::Unique(e) => {
            assert_eq!(e.ident, "inner");
            assert_eq!(e.scope_depth, 2);
            assert_eq!(e.origin, FocusOrigin::QuantifierBinder);
        }
        other => panic!("expected Unique inner entry, got {other:?}"),
    }
    assert_eq!(uniq.to_verdict(), GradableVerdict::Ding);
    assert_eq!(uniq.to_tri_verdict(), "allow");

    // Hint mismatch -> Missing (缺)
    assert_eq!(
        stack.resolve_hint(Some("Horizon"), None),
        FocusResolution::Missing
    );
}

#[test]
fn sitop_role_frame_missing_conflict_and_valid_composition() {
    let f1 = SitOpRoleFrame::new(
        "take_step",
        vec![
            RoleSlotSpec { role: CausalRole::Source, required: true },
            RoleSlotSpec { role: CausalRole::Taker, required: true },
            RoleSlotSpec { role: CausalRole::Anchor, required: false },
        ],
        vec![RoleBinding { role: CausalRole::Source, value: "bay_a".into() }],
    );
    match f1.validate() {
        FrameValidation::MissingRequired { missing } => {
            assert_eq!(missing, vec![CausalRole::Taker]);
        }
        other => panic!("expected MissingRequired, got {other:?}"),
    }
    assert_eq!(f1.validate().verdict(), GradableVerdict::Que);

    let conflict = SitOpRoleFrame::new(
        "bad_dup",
        vec![RoleSlotSpec { role: CausalRole::Taker, required: true }],
        vec![
            RoleBinding { role: CausalRole::Taker, value: "fisher_1".into() },
            RoleBinding { role: CausalRole::Taker, value: "fisher_2".into() },
        ],
    );
    match conflict.validate() {
        FrameValidation::ConflictingDuplicate { role, first, second } => {
            assert_eq!(role, CausalRole::Taker);
            assert_eq!(first, "fisher_1");
            assert_eq!(second, "fisher_2");
        }
        other => panic!("expected ConflictingDuplicate, got {other:?}"),
    }
    assert_eq!(conflict.validate().verdict(), GradableVerdict::Bei);

    // Valid frames with idempotent duplicate binding compose cleanly
    let valid_a = SitOpRoleFrame::new(
        "step_a",
        vec![
            RoleSlotSpec { role: CausalRole::Source, required: true },
            RoleSlotSpec { role: CausalRole::Taker, required: true },
        ],
        vec![
            RoleBinding { role: CausalRole::Source, value: "bay_a".into() },
            RoleBinding { role: CausalRole::Taker, value: "boat_1".into() },
        ],
    );
    let valid_b = SitOpRoleFrame::new(
        "step_b",
        vec![
            RoleSlotSpec { role: CausalRole::Taker, required: true },
            RoleSlotSpec { role: CausalRole::Outcome, required: true },
        ],
        vec![
            RoleBinding { role: CausalRole::Taker, value: "boat_1".into() },
            RoleBinding { role: CausalRole::Outcome, value: "reserve_ok".into() },
        ],
    );
    let composed = valid_a
        .compose(&valid_b, "composed_ab")
        .expect("valid composition");
    assert_eq!(composed.validate().verdict(), GradableVerdict::Ding);

    // Conflicting composition fails closed with ConflictingDuplicate (悖)
    let valid_conflict = SitOpRoleFrame::new(
        "step_c",
        vec![RoleSlotSpec { role: CausalRole::Taker, required: true }],
        vec![RoleBinding { role: CausalRole::Taker, value: "boat_2".into() }],
    );
    let err = valid_a.compose(&valid_conflict, "bad_ac").unwrap_err();
    assert_eq!(err.verdict(), GradableVerdict::Bei);
    assert!(matches!(err, FrameValidation::ConflictingDuplicate { role: CausalRole::Taker, .. }));
}

#[test]
fn exact_rat_parsing_and_overflow_safe_order() {
    assert_eq!(ExactRat::parse("3/4").unwrap(), ExactRat::parse("6/8").unwrap());
    assert!(ExactRat::parse("-5/2").unwrap() < ExactRat::parse("-2").unwrap());
    assert!(ExactRat::parse("0.5").is_err(), "floats must be rejected");
    assert!(ExactRat::parse("1e3").is_err(), "scientific notation must be rejected");
    assert!(ExactRat::parse("1/0").is_err(), "zero denominator must be rejected");
    let big_a = ExactRat::new(i128::MAX - 1, i128::MAX).unwrap();
    let big_b = ExactRat::new(1, 1).unwrap();
    assert!(big_a < big_b);
}

#[test]
fn gradable_drift_tracker_and_emitted_gwen_witnesses() {
    // 1. CoherentCovariant (genuinely covariant tightening: [2,4] -> [3,4] satisfies 2<=3 && 4<=4)
    let mut ok = GradableDriftTracker::new();
    ok.push_step(
        ThresholdBand::new(ExactRat::parse("2").unwrap(), ExactRat::parse("4").unwrap()),
        vec![
            ScaleObservation { state: ExactRat::parse("1").unwrap(), verdict: GradableVerdict::Bei },
            ScaleObservation { state: ExactRat::parse("3").unwrap(), verdict: GradableVerdict::Que },
            ScaleObservation { state: ExactRat::parse("6").unwrap(), verdict: GradableVerdict::Ding },
        ],
    );
    ok.push_step(
        ThresholdBand::new(ExactRat::parse("3").unwrap(), ExactRat::parse("4").unwrap()),
        vec![
            ScaleObservation { state: ExactRat::parse("2").unwrap(), verdict: GradableVerdict::Bei },
            ScaleObservation { state: ExactRat::parse("4").unwrap(), verdict: GradableVerdict::Que },
            ScaleObservation { state: ExactRat::parse("6").unwrap(), verdict: GradableVerdict::Ding },
        ],
    );
    let ok_rep = ok.analyze(Some(&ExactRat::parse("6").unwrap()));
    assert_eq!(ok_rep.status, DriftStatus::CoherentCovariant);
    assert_eq!(ok_rep.verdict, GradableVerdict::Ding);
    assert!(ok_rep.witness_gwen.is_none());

    // 1b. Non-covariant widening/shifting ([2,4] -> [2,5] violates high_covariant 5 <= 4)
    //     MUST NOT be certified CoherentCovariant / DING — with or without observations!
    let mut unc_tracked = GradableDriftTracker::new();
    unc_tracked.push_step(
        ThresholdBand::new(ExactRat::parse("2").unwrap(), ExactRat::parse("4").unwrap()),
        vec![
            ScaleObservation { state: ExactRat::parse("1").unwrap(), verdict: GradableVerdict::Bei },
            ScaleObservation { state: ExactRat::parse("6").unwrap(), verdict: GradableVerdict::Ding },
        ],
    );
    unc_tracked.push_step(
        ThresholdBand::new(ExactRat::parse("2").unwrap(), ExactRat::parse("5").unwrap()),
        vec![
            ScaleObservation { state: ExactRat::parse("1").unwrap(), verdict: GradableVerdict::Bei },
            ScaleObservation { state: ExactRat::parse("6").unwrap(), verdict: GradableVerdict::Ding },
        ],
    );
    let unc_rep = unc_tracked.analyze(Some(&ExactRat::parse("6").unwrap()));
    assert_eq!(unc_rep.status, DriftStatus::UncalibratedDrift);
    assert_eq!(unc_rep.verdict, GradableVerdict::Que);
    assert_pure_li_dual_edition_gwen(
        unc_rep.witness_gwen.as_deref().unwrap(),
        "UncalibratedDrift(tracked)",
    );

    let mut unc_empty = GradableDriftTracker::new();
    unc_empty.push_step(
        ThresholdBand::new(ExactRat::parse("2").unwrap(), ExactRat::parse("4").unwrap()),
        vec![],
    );
    unc_empty.push_step(
        ThresholdBand::new(ExactRat::parse("2").unwrap(), ExactRat::parse("5").unwrap()),
        vec![],
    );
    let unc_empty_rep = unc_empty.analyze(None);
    assert_eq!(unc_empty_rep.status, DriftStatus::UncalibratedDrift);
    assert_eq!(unc_empty_rep.verdict, GradableVerdict::Que);
    assert_pure_li_dual_edition_gwen(
        unc_empty_rep.witness_gwen.as_deref().unwrap(),
        "UncalibratedDrift(empty)",
    );

    // 2. BandInversion (100/3 vs 5/2 -> scaled 200 vs 15, shifted 185 vs 0) + real DwDigits witness
    let mut inv = GradableDriftTracker::new();
    inv.push_step(
        ThresholdBand::new(ExactRat::parse("100/3").unwrap(), ExactRat::parse("5/2").unwrap()),
        vec![],
    );
    let inv_rep = inv.analyze(None);
    assert_eq!(inv_rep.status, DriftStatus::BandInversion);
    assert_eq!(inv_rep.verdict, GradableVerdict::Bei);
    assert_eq!(inv_rep.verdict.to_tri_verdict(), "reject");
    assert_eq!(GradableVerdict::Ding.to_tri_verdict(), "allow");
    assert_eq!(GradableVerdict::Que.to_tri_verdict(), "openLocus");
    assert_eq!(GradableVerdict::Wei.to_tri_verdict(), "openLocus");
    let inv_gwen = inv_rep.witness_gwen.as_deref().unwrap();
    assert!(
        inv_gwen.contains("公母 = 6") && inv_gwen.contains("(位接 1 (位接 8 (位接 5 位终)))"),
        "BandInversion witness must encode exact scaled coordinates:\n{inv_gwen}"
    );
    assert_pure_li_dual_edition_gwen(inv_gwen, "BandInversion");

    // 3. MonotoneContradiction (`x <= y` yet `Ding -> Bei`) + real DwDigits/DwVerdict witness
    //    Use an inverted band step so ObservationMismatch doesn't fire ahead of MonotoneContradiction.
    let mut mc = GradableDriftTracker::new();
    mc.push_step(
        ThresholdBand::new(ExactRat::parse("10").unwrap(), ExactRat::parse("0").unwrap()),
        vec![
            ScaleObservation { state: ExactRat::parse("3/2").unwrap(), verdict: GradableVerdict::Ding },
            ScaleObservation { state: ExactRat::parse("7/2").unwrap(), verdict: GradableVerdict::Bei },
        ],
    );
    let mc_rep = mc.analyze(None);
    assert!(
        mc_rep
            .findings
            .iter()
            .any(|f| matches!(f, daoli_wen_skin::classical::general::DriftFinding::MonotoneContradiction { .. })),
        "expected MonotoneContradiction finding"
    );
    let mc_finding = mc_rep
        .findings
        .iter()
        .find(|f| matches!(f, daoli_wen_skin::classical::general::DriftFinding::MonotoneContradiction { .. }))
        .unwrap();
    let mc_gwen = daoli_wen_skin::classical::general::emit_drift_witness_gwen(mc_finding).unwrap();
    assert!(
        mc_gwen.contains("定义 判甲|mc_vx : 度判 := 定") && mc_gwen.contains("定义 判乙|mc_vy : 度判 := 悖"),
        "MonotoneContradiction witness must preserve exact verdict ctors:\n{mc_gwen}"
    );
    assert_pure_li_dual_edition_gwen(&mc_gwen, "MonotoneContradiction");

    // 3b. ObservationMismatch (explicit verdict disagrees with valid band eval)
    let mut mm = GradableDriftTracker::new();
    mm.push_step(
        ThresholdBand::new(ExactRat::parse("2").unwrap(), ExactRat::parse("4").unwrap()),
        vec![ScaleObservation { state: ExactRat::parse("3").unwrap(), verdict: GradableVerdict::Ding }],
    );
    let mm_rep = mm.analyze(None);
    assert_eq!(mm_rep.status, DriftStatus::ObservationMismatch);
    assert_eq!(mm_rep.verdict, GradableVerdict::Bei);
    let mm_gwen = mm_rep.witness_gwen.as_deref().unwrap();
    assert!(
        mm_gwen.contains("定义 声判|obs_claimed : 度判 := 定")
            && mm_gwen.contains("定义 实判|obs_actual : 度判 := 缺"),
        "ObservationMismatch witness must preserve claimed 定 vs actual 缺:\n{mm_gwen}"
    );
    assert_pure_li_dual_edition_gwen(mm_gwen, "ObservationMismatch");

    // 4. DriftInvalidation (explicit obs: unchanged state `6`, `Ding -> Que` — distinct from `Bei`!)
    let mut di = GradableDriftTracker::new();
    di.push_step(
        ThresholdBand::new(ExactRat::parse("2").unwrap(), ExactRat::parse("5").unwrap()),
        vec![ScaleObservation { state: ExactRat::parse("6").unwrap(), verdict: GradableVerdict::Ding }],
    );
    di.push_step(
        ThresholdBand::new(ExactRat::parse("6").unwrap(), ExactRat::parse("9").unwrap()),
        vec![ScaleObservation { state: ExactRat::parse("6").unwrap(), verdict: GradableVerdict::Que }],
    );
    let di_rep = di.analyze(None);
    assert_eq!(di_rep.status, DriftStatus::DriftInvalidation);
    assert_eq!(di_rep.verdict, GradableVerdict::Que);
    let di_gwen = di_rep.witness_gwen.as_deref().unwrap();
    assert!(
        di_gwen.contains("定义 昔判|di_from_verdict : 度判 := 定")
            && di_gwen.contains("定义 今判|di_to_verdict : 度判 := 缺"),
        "DriftInvalidation(Que) must preserve 缺 distinctly:\n{di_gwen}"
    );
    assert_pure_li_dual_edition_gwen(di_gwen, "DriftInvalidation(obs)");

    // 4b. Trailing `Wei` MUST NOT mask an evaluated `Bei` contradiction (either order)
    let mut di_mask1 = GradableDriftTracker::new();
    di_mask1.push_step(
        ThresholdBand::new(ExactRat::parse("2").unwrap(), ExactRat::parse("4").unwrap()),
        vec![ScaleObservation { state: ExactRat::parse("5").unwrap(), verdict: GradableVerdict::Ding }],
    );
    di_mask1.push_step(
        ThresholdBand::new(ExactRat::parse("6").unwrap(), ExactRat::parse("8").unwrap()),
        vec![
            ScaleObservation { state: ExactRat::parse("5").unwrap(), verdict: GradableVerdict::Bei },
            ScaleObservation { state: ExactRat::parse("5").unwrap(), verdict: GradableVerdict::Wei },
        ],
    );
    let mask1_rep = di_mask1.analyze(None);
    assert_eq!(mask1_rep.status, DriftStatus::DriftInvalidation);
    assert_eq!(mask1_rep.verdict, GradableVerdict::Bei);
    assert_pure_li_dual_edition_gwen(mask1_rep.witness_gwen.as_deref().unwrap(), "DriftInvalidation(Bei+Wei)");

    let mut di_mask2 = GradableDriftTracker::new();
    di_mask2.push_step(
        ThresholdBand::new(ExactRat::parse("2").unwrap(), ExactRat::parse("4").unwrap()),
        vec![ScaleObservation { state: ExactRat::parse("5").unwrap(), verdict: GradableVerdict::Ding }],
    );
    di_mask2.push_step(
        ThresholdBand::new(ExactRat::parse("6").unwrap(), ExactRat::parse("8").unwrap()),
        vec![
            ScaleObservation { state: ExactRat::parse("5").unwrap(), verdict: GradableVerdict::Wei },
            ScaleObservation { state: ExactRat::parse("5").unwrap(), verdict: GradableVerdict::Bei },
        ],
    );
    let mask2_rep = di_mask2.analyze(None);
    assert_eq!(mask2_rep.status, DriftStatus::DriftInvalidation);
    assert_eq!(mask2_rep.verdict, GradableVerdict::Bei);
    assert_pure_li_dual_edition_gwen(mask2_rep.witness_gwen.as_deref().unwrap(), "DriftInvalidation(Wei+Bei)");

    // 5. DriftInvalidation via `--track-state` band evaluation (`6`: `Ding -> Bei`)
    let mut dt = GradableDriftTracker::new();
    dt.push_step(
        ThresholdBand::new(ExactRat::parse("2").unwrap(), ExactRat::parse("5").unwrap()),
        vec![],
    );
    dt.push_step(
        ThresholdBand::new(ExactRat::parse("8").unwrap(), ExactRat::parse("10").unwrap()),
        vec![],
    );
    let dt_rep = dt.analyze(Some(&ExactRat::parse("6").unwrap()));
    assert_eq!(dt_rep.status, DriftStatus::DriftInvalidation);
    assert_eq!(dt_rep.verdict, GradableVerdict::Bei);
    let dt_gwen = dt_rep.witness_gwen.as_deref().unwrap();
    assert!(
        dt_gwen.contains("定义 昔判|di_from_verdict : 度判 := 定")
            && dt_gwen.contains("定义 今判|di_to_verdict : 度判 := 悖"),
        "DriftInvalidation(Bei) must preserve 悖 distinctly:\n{dt_gwen}"
    );
    assert_pure_li_dual_edition_gwen(dt_gwen, "DriftInvalidation(track)");
}

#[test]
fn single_char_registry_zero_collisions_and_negative_detection() {
    let reg = SingleCharGrammarRegistry::canonical();
    let rep = reg.check_collisions().expect("collision check");
    assert!(
        rep.is_clean(),
        "expected 0 collisions in canonical registry, got: {:?}",
        rep.collisions
    );
    assert_eq!(rep.family_count, 12); // 11 core families + GradableScaleDrift (度/阈/移/顺)
    assert!(rep.bootstrap_name_count > 50);
    assert!(rep.general_keyword_count >= 50);
    assert!(rep.wenz_keyword_count >= 25);

    let glyphs: Vec<&str> = reg.entries().iter().map(|e| e.glyph.as_str()).collect();
    assert!(glyphs.contains(&"垣") && !glyphs.contains(&"界"));
    assert!(glyphs.contains(&"辨") && !glyphs.contains(&"析"));
    for g in ["度", "阈", "移", "顺"] {
        assert!(glyphs.contains(&g), "missing gradable primitive {g}");
    }
    let excl: Vec<&str> = EXCLUDED_PRAGMATIC_SCOPES.iter().map(|s| s.category).collect();
    assert!(excl.contains(&"irony") && excl.contains(&"metaphor") && excl.contains(&"prosody"));

    // Negative test: inserting 析, 界, 于, 体, or bootstrap 同 MUST be caught!
    let bad = reg.with_extra(vec![
        GrammarPrimitiveEntry {
            glyph: "析".into(),
            family: GrammarFamily::PolysemyVocabSplit,
            dynamics_target: "bad_match".into(),
            note: "must collide".into(),
        },
        GrammarPrimitiveEntry {
            glyph: "界".into(),
            family: GrammarFamily::NominalCarrier,
            dynamics_target: "bad_sort".into(),
            note: "must collide".into(),
        },
        GrammarPrimitiveEntry {
            glyph: "于".into(),
            family: GrammarFamily::CaseThematicRole,
            dynamics_target: "bad_yu".into(),
            note: "must collide".into(),
        },
        GrammarPrimitiveEntry {
            glyph: "同".into(),
            family: GrammarFamily::NominalCarrier,
            dynamics_target: "bad_eq".into(),
            note: "must collide".into(),
        },
        GrammarPrimitiveEntry {
            glyph: "∀".into(),
            family: GrammarFamily::ConditionalClause,
            dynamics_target: "bad_forall".into(),
            note: "must collide with lexer token".into(),
        },
    ]);
    let bad_rep = bad.check_collisions().expect("negative collision check");
    assert!(!bad_rep.is_clean());
    let has = |g: &str, s: CollisionSource| {
        bad_rep.collisions.iter().any(|c| c.glyph == g && c.source == s)
    };
    assert!(has("析", CollisionSource::GeneralParserKeyword));
    assert!(has("析", CollisionSource::WenzSurfaceKeyword));
    assert!(has("界", CollisionSource::GeneralParserKeyword));
    assert!(has("界", CollisionSource::WenzSurfaceKeyword));
    assert!(has("于", CollisionSource::GeneralParserKeyword));
    assert!(has("同", CollisionSource::BootstrapWenz));
    assert!(has("∀", CollisionSource::GeneralLexerToken));
}

#[test]
fn cli_subcommands_grammar_check_focus_and_drift() {
    let manifest = format!("{}/../../Cargo.toml", env!("CARGO_MANIFEST_DIR"));
    let run_cli = |sub_args: &[&str]| {
        Command::new(env!("CARGO"))
            .args([
                "run",
                "--quiet",
                "--offline",
                "--manifest-path",
                &manifest,
                "-p",
                "daoli-wen-skin",
                "--example",
                "wen_general",
                "--",
            ])
            .args(sub_args)
            .output()
            .expect("spawn wen_general")
    };

    // 1. grammar-check --json
    let out1 = run_cli(&["grammar-check", "--json"]);
    assert!(
        out1.status.success(),
        "grammar-check failed: {}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let s1 = String::from_utf8(out1.stdout).unwrap();
    assert!(s1.contains("\"clean\":true") && s1.contains("\"collision_count\":0"), "{s1}");

    // 2. focus --json (tie -> ambiguous / QUE)
    let out2 = run_cli(&[
        "focus",
        "--entry",
        "a:Agent:1:5:objectDecl",
        "--entry",
        "b:Agent:1:5:localLet",
        "--hint-domain",
        "Agent",
        "--json",
    ]);
    assert!(
        out2.status.success(),
        "focus failed: {}",
        String::from_utf8_lossy(&out2.stderr)
    );
    let s2 = String::from_utf8(out2.stdout).unwrap();
    assert!(
        s2.contains("\"resolution\":\"ambiguous\"") && s2.contains("\"verdict\":\"QUE\""),
        "{s2}"
    );

    // 3. drift --json (rationals + track-state -> DriftInvalidation with witness_gwen)
    let out3 = run_cli(&[
        "drift",
        "--step",
        "1/2:5/2",
        "--step",
        "7/2:9/2",
        "--track-state",
        "3",
        "--json",
    ]);
    assert!(
        out3.status.success(),
        "drift failed: {}",
        String::from_utf8_lossy(&out3.stderr)
    );
    let s3 = String::from_utf8(out3.stdout).unwrap();
    assert!(
        s3.contains("\"status\":\"DriftInvalidation\"") && s3.contains("\"has_witness_gwen\":true"),
        "{s3}"
    );
}
