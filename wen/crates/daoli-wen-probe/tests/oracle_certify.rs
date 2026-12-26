//! Tests for the untrusted oracle + tiny pure-`理` certifier pipeline.
//!
//! Covers:
//! (a) Exact linear-rational (`ExactLinearRationalOracle`) counterexamples
//!     (`ThresholdDriftInvalidation`, `LinearMarginExhaustion`,
//!     `MonotoneScaleContradiction`) certified `BeiCertified` with real encoded
//!     coordinates/digits in `.gwen` (`wall_bits == 0`,
//!     `dual_edition_verified == true`, zero `立据`, zero dummy `true ≠ false`).
//! (b) Adversarial `LyingOracle` returning bogus candidates that do NOT violate
//!     each query MUST be rejected as `CandidateRejected`.
//! (c) `BudgetExceeded` and `Exhausted` MUST return `WeiUnresolved` (`未`).
//! (d) `JsonCandidateOracle` end-to-end certification (valid + malformed + lying JSON).
//! (e) `FiniteExhaustiveOracle` end-to-end certification for
//!     `NonCommutingActionSplit` and `PrefixSplitTrace`.
//! (f) Source hygiene: zero float types / `unsafe` tokens in `src/oracle/*.rs` and
//!     `[dependencies]` in `Cargo.toml` untouched.

use daoli_wen_probe::{
    certify_oracle_candidate, run_oracle_and_certify, CertifiedVerdict, CounterexampleOracle,
    ExactLinearRationalOracle, ExactRat, FiniteExhaustiveOracle, GradableVerdict,
    JsonCandidateOracle, NonCommutingGeneratorsWitness, OracleCandidate, OracleOutcome,
    OracleQuery, PrefixSplitMonitorFailureWitness, ThresholdBand,
};

fn assert_bei_pure_li_non_vacuous(verdict: &CertifiedVerdict, must_contain: &[&str]) -> String {
    match verdict {
        CertifiedVerdict::BeiCertified {
            witness_gwen,
            face_hex,
            root_hex,
            dual_edition_verified,
            wall_bits,
            ..
        } => {
            assert_eq!(*wall_bits, 0, "witness must be pure 理 (wall_bits == 0)");
            assert!(
                *dual_edition_verified,
                "witness must pass dual-edition ZH/EN verification"
            );
            assert!(!face_hex.is_empty());
            assert!(!root_hex.is_empty());
            assert!(
                !witness_gwen.contains("立据"),
                "witness must contain zero 立据 axioms"
            );
            assert!(
                !witness_gwen.contains("真然 ≠ 假然"),
                "witness must not use dummy true != false"
            );
            assert!(
                !witness_gwen.contains("true ≠ false"),
                "witness must not use dummy true != false"
            );
            for needle in must_contain {
                assert!(
                    witness_gwen.contains(needle),
                    "witness missing expected non-vacuous token `{needle}`:\n{witness_gwen}"
                );
            }
            witness_gwen.clone()
        }
        other => panic!("expected BeiCertified, got {other:?}"),
    }
}

// ============================================================================
// (a) Exact linear-rational (`ExactLinearRationalOracle`) counterexamples
// ============================================================================

#[test]
fn smt_threshold_drift_fractional_gap_certified_pure_li() {
    // Gap (17/3, 41/7) = (119/21, 123/21) contains NO integers at all!
    let from_band = ThresholdBand::new(ExactRat::new(1, 3).unwrap(), ExactRat::new(17, 3).unwrap());
    let to_band = ThresholdBand::new(ExactRat::new(41, 7).unwrap(), ExactRat::new(53, 7).unwrap());
    let query = OracleQuery::ThresholdDriftInvalidation { from_band, to_band };

    let mut oracle = ExactLinearRationalOracle::new();
    let OracleOutcome::Candidate(cand) = oracle.search(&query) else {
        panic!("expected Candidate from ExactLinearRationalOracle");
    };
    let OracleCandidate::ThresholdDriftInvalidation { state, .. } = &cand else {
        panic!("expected ThresholdDriftInvalidation candidate");
    };
    assert!(
        state.den() > 1,
        "witness in (17/3, 41/7) must be non-integer fractional rational, got {state}"
    );
    let state_compact = state.to_compact_string();

    let verdict = certify_oracle_candidate(&query, &cand);
    let gwen = assert_bei_pure_li_non_vacuous(&verdict, &["数位", "判度", "度判", "位接"]);
    assert!(gwen.contains(&state_compact));
    assert!(gwen.contains("17/3"));
    assert!(gwen.contains("41/7"));
}

#[test]
fn smt_linear_margin_exhaustion_large_steps_certified_pure_li() {
    let floor = ExactRat::new(17, 3).unwrap();
    let cost = ExactRat::new(41, 7).unwrap();
    let max_steps: u64 = 10_000;
    let query = OracleQuery::LinearMarginExhaustion {
        floor,
        cost_per_step: cost,
        max_steps,
    };

    let mut oracle = ExactLinearRationalOracle::new();
    let verdict = run_oracle_and_certify(&mut oracle, &query);
    let gwen = assert_bei_pure_li_non_vacuous(&verdict, &["数位", "判度", "位加", "度判", "位接"]);
    assert!(gwen.contains("steps = 10000"));
    assert!(gwen.contains("17/3"));
    assert!(gwen.contains("41/7"));
}

#[test]
fn smt_monotone_scale_contradiction_certified_pure_li() {
    let query = OracleQuery::MonotoneScaleContradiction {
        min_state: Some(ExactRat::new(17, 3).unwrap()),
        max_state: Some(ExactRat::new(41, 7).unwrap()),
    };

    let mut oracle = ExactLinearRationalOracle::new();
    let OracleOutcome::Candidate(cand) = oracle.search(&query) else {
        panic!("expected Candidate from ExactLinearRationalOracle");
    };
    let OracleCandidate::MonotoneScaleContradiction { x, y, .. } = &cand else {
        panic!("expected MonotoneScaleContradiction candidate");
    };
    let x_str = x.to_compact_string();
    let y_str = y.to_compact_string();
    let verdict = certify_oracle_candidate(&query, &cand);
    let gwen = assert_bei_pure_li_non_vacuous(&verdict, &["数位", "判秩", "度判", "位接"]);
    assert!(gwen.contains(&x_str));
    assert!(gwen.contains(&y_str));
}

// ============================================================================
// (b) Adversarial LyingOracle MUST be rejected for every query family
// ============================================================================

struct LyingOracle {
    payload: OracleCandidate,
}

impl CounterexampleOracle for LyingOracle {
    fn oracle_name(&self) -> &'static str {
        "lying-adversary"
    }

    fn search(&mut self, _query: &OracleQuery) -> OracleOutcome {
        OracleOutcome::Candidate(self.payload.clone())
    }
}

#[test]
fn lying_oracle_rejected_across_all_five_families() {
    // 1. Monotone: x > y or Wei or non-decreasing rank.
    let q_mono = OracleQuery::MonotoneScaleContradiction {
        min_state: None,
        max_state: None,
    };
    let mut lie_mono_order = LyingOracle {
        payload: OracleCandidate::MonotoneScaleContradiction {
            step_index: 0,
            x: ExactRat::from_int(5),
            x_verdict: GradableVerdict::Ding,
            y: ExactRat::from_int(3),
            y_verdict: GradableVerdict::Bei,
        },
    };
    assert!(matches!(
        run_oracle_and_certify(&mut lie_mono_order, &q_mono),
        CertifiedVerdict::CandidateRejected { .. }
    ));
    let mut lie_mono_wei = LyingOracle {
        payload: OracleCandidate::MonotoneScaleContradiction {
            step_index: 0,
            x: ExactRat::from_int(1),
            x_verdict: GradableVerdict::Wei,
            y: ExactRat::from_int(2),
            y_verdict: GradableVerdict::Bei,
        },
    };
    assert!(matches!(
        run_oracle_and_certify(&mut lie_mono_wei, &q_mono),
        CertifiedVerdict::CandidateRejected { .. }
    ));

    // 2. Threshold drift: claims Ding -> Bei on state that is actually Que -> Ding.
    let q_drift = OracleQuery::ThresholdDriftInvalidation {
        from_band: ThresholdBand::new(ExactRat::new(1, 3).unwrap(), ExactRat::new(17, 3).unwrap()),
        to_band: ThresholdBand::new(ExactRat::new(41, 7).unwrap(), ExactRat::new(53, 7).unwrap()),
    };
    let mut lie_drift_verdict = LyingOracle {
        payload: OracleCandidate::ThresholdDriftInvalidation {
            state: ExactRat::from_int(6),
            from_step: 0,
            to_step: 1,
            from_verdict: GradableVerdict::Ding,
            to_verdict: GradableVerdict::Bei, // FALSE: 6 is in [41/7, 53/7] -> Que!
        },
    };
    assert!(matches!(
        run_oracle_and_certify(&mut lie_drift_verdict, &q_drift),
        CertifiedVerdict::CandidateRejected { .. }
    ));
    let mut lie_drift_steps = LyingOracle {
        payload: OracleCandidate::ThresholdDriftInvalidation {
            state: ExactRat::new(121, 21).unwrap(),
            from_step: 2,
            to_step: 1, // reversed steps!
            from_verdict: GradableVerdict::Ding,
            to_verdict: GradableVerdict::Bei,
        },
    };
    assert!(matches!(
        run_oracle_and_certify(&mut lie_drift_steps, &q_drift),
        CertifiedVerdict::CandidateRejected { .. }
    ));

    // 3. Linear margin: not actually exhausted, or wrong claimed_final_reserve.
    let q_margin = OracleQuery::LinearMarginExhaustion {
        floor: ExactRat::from_int(10),
        cost_per_step: ExactRat::from_int(3),
        max_steps: 5,
    };
    let mut lie_margin_safe = LyingOracle {
        payload: OracleCandidate::LinearMarginExhaustion {
            initial_reserve: ExactRat::from_int(30),
            cost_per_step: ExactRat::from_int(3),
            steps: 5, // 30 - 15 = 15 >= 10!
            claimed_final_reserve: None,
        },
    };
    assert!(matches!(
        run_oracle_and_certify(&mut lie_margin_safe, &q_margin),
        CertifiedVerdict::CandidateRejected { .. }
    ));
    let mut lie_margin_arith = LyingOracle {
        payload: OracleCandidate::LinearMarginExhaustion {
            initial_reserve: ExactRat::from_int(12),
            cost_per_step: ExactRat::from_int(3),
            steps: 2,
            claimed_final_reserve: Some(ExactRat::from_int(999)), // lying arithmetic!
        },
    };
    assert!(matches!(
        run_oracle_and_certify(&mut lie_margin_arith, &q_margin),
        CertifiedVerdict::CandidateRejected { .. }
    ));

    // 4. Non-commuting split: commuting identity generators.
    let q_nc = OracleQuery::NonCommutingActionSplit { max_n: 4 };
    let mut lie_nc = LyingOracle {
        payload: OracleCandidate::NonCommutingActionSplit(NonCommutingGeneratorsWitness {
            carrier_size: 2,
            gen_f: vec![0, 1],
            gen_g: vec![0, 1],
            obs: vec![false, true],
            obs_a: 0,
            obs_b: 1,
            non_comm_x: 0,
            break_x: 0,
            obs_non_comm_x: 0,
        }),
    };
    assert!(matches!(
        run_oracle_and_certify(&mut lie_nc, &q_nc),
        CertifiedVerdict::CandidateRejected { .. }
    ));

    // 5. Prefix split: traces do not share prefix or both safe.
    let q_ps = OracleQuery::PrefixSplitTrace {
        max_trace_len: 3,
        max_alpha: 2,
    };
    let mut lie_ps = LyingOracle {
        payload: OracleCandidate::PrefixSplitTrace(PrefixSplitMonitorFailureWitness {
            trace_len: 2,
            alphabet_size: 2,
            prefix_len: 1,
            t1: vec![0, 0],
            t2: vec![1, 0], // different prefix!
            safe_table: vec![true, false, false, false],
            t1_idx: 0,
            t2_idx: 2,
        }),
    };
    assert!(matches!(
        run_oracle_and_certify(&mut lie_ps, &q_ps),
        CertifiedVerdict::CandidateRejected { .. }
    ));

    // 6. Query/candidate family mismatch MUST be rejected.
    let mut mismatch = LyingOracle {
        payload: OracleCandidate::MonotoneScaleContradiction {
            step_index: 0,
            x: ExactRat::from_int(1),
            x_verdict: GradableVerdict::Ding,
            y: ExactRat::from_int(2),
            y_verdict: GradableVerdict::Bei,
        },
    };
    assert!(matches!(
        run_oracle_and_certify(&mut mismatch, &q_drift),
        CertifiedVerdict::CandidateRejected { .. }
    ));
}

// ============================================================================
// (c) BudgetExceeded and Exhausted MUST return WeiUnresolved (`未`)
// ============================================================================

struct StubOutcomeOracle {
    outcome: OracleOutcome,
}

impl CounterexampleOracle for StubOutcomeOracle {
    fn oracle_name(&self) -> &'static str {
        "stub-outcome"
    }

    fn search(&mut self, _query: &OracleQuery) -> OracleOutcome {
        self.outcome.clone()
    }
}

#[test]
fn exhausted_and_budget_exceeded_map_strictly_to_wei_unresolved() {
    let query = OracleQuery::NonCommutingActionSplit { max_n: 2 };

    let mut ex = StubOutcomeOracle {
        outcome: OracleOutcome::Exhausted {
            searched_note: String::from("searched all n <= 2"),
        },
    };
    match run_oracle_and_certify(&mut ex, &query) {
        CertifiedVerdict::WeiUnresolved { reason } => {
            assert!(reason.contains("exhausted"));
        }
        other => panic!("expected WeiUnresolved, got {other:?}"),
    }

    let mut be = StubOutcomeOracle {
        outcome: OracleOutcome::BudgetExceeded {
            reason: String::from("E-LIMIT:SMT_DECISIONS"),
        },
    };
    match run_oracle_and_certify(&mut be, &query) {
        CertifiedVerdict::WeiUnresolved { reason } => {
            assert!(reason.contains("budget"));
        }
        other => panic!("expected WeiUnresolved, got {other:?}"),
    }

    // Real FiniteExhaustiveOracle on n <= 2 for NonCommutingActionSplit also returns WeiUnresolved.
    let mut finite = FiniteExhaustiveOracle::new();
    assert!(matches!(
        run_oracle_and_certify(&mut finite, &query),
        CertifiedVerdict::WeiUnresolved { .. }
    ));
}

// ============================================================================
// (d) JsonCandidateOracle end-to-end (valid + malformed + float + lying JSON)
// ============================================================================

#[test]
fn json_candidate_oracle_valid_malformed_and_lying() {
    let q_drift = OracleQuery::ThresholdDriftInvalidation {
        from_band: ThresholdBand::new(ExactRat::new(1, 3).unwrap(), ExactRat::new(17, 3).unwrap()),
        to_band: ThresholdBand::new(ExactRat::new(41, 7).unwrap(), ExactRat::new(53, 7).unwrap()),
    };

    // Valid exact fractional rational JSON witness.
    let mut ok = JsonCandidateOracle::new(
        r#"{"kind":"threshold-drift-invalidation","state":"121/21","from_step":0,"to_step":2,"from_verdict":"DING","to_verdict":"BEI"}"#,
    );
    let v_ok = run_oracle_and_certify(&mut ok, &q_drift);
    assert_bei_pure_li_non_vacuous(&v_ok, &["121/21", "17/3", "41/7", "数位"]);

    // Valid multi-safe PrefixSplitTrace JSON (exercises general safe_table emitter!).
    let q_ps = OracleQuery::PrefixSplitTrace {
        max_trace_len: 3,
        max_alpha: 2,
    };
    let mut ok_ps = JsonCandidateOracle::new(
        r#"{"kind":"prefix-split-trace","trace_len":2,"alphabet_size":2,"prefix_len":1,"t1":[0,0],"t2":[0,1],"safe_table":[true,false,true,false],"t1_idx":0,"t2_idx":1}"#,
    );
    let v_ps = run_oracle_and_certify(&mut ok_ps, &q_ps);
    assert_bei_pure_li_non_vacuous(&v_ps, &["然或", "前缀分裂见证", "无精确前缀证"]);

    // Malformed JSON -> CandidateRejected.
    let mut bad_syntax = JsonCandidateOracle::new("{unclosed");
    assert!(matches!(
        run_oracle_and_certify(&mut bad_syntax, &q_drift),
        CertifiedVerdict::CandidateRejected { .. }
    ));

    // Decimal float JSON -> CandidateRejected (zero floats!).
    let mut bad_float = JsonCandidateOracle::new(
        r#"{"kind":"threshold-drift-invalidation","state":5.75,"from_step":0,"to_step":1,"from_verdict":"DING","to_verdict":"BEI"}"#,
    );
    assert!(matches!(
        run_oracle_and_certify(&mut bad_float, &q_drift),
        CertifiedVerdict::CandidateRejected { .. }
    ));

    // Lying JSON witness -> CandidateRejected.
    let mut lying = JsonCandidateOracle::new(
        r#"{"kind":"threshold-drift-invalidation","state":"6","from_step":0,"to_step":1,"from_verdict":"DING","to_verdict":"BEI"}"#,
    );
    assert!(matches!(
        run_oracle_and_certify(&mut lying, &q_drift),
        CertifiedVerdict::CandidateRejected { .. }
    ));
}

// ============================================================================
// (e) FiniteExhaustiveOracle end-to-end certification
// ============================================================================

#[test]
fn finite_exhaustive_oracle_certifies_noncomm_and_prefix_split() {
    let mut finite = FiniteExhaustiveOracle::new();

    let q_nc = OracleQuery::NonCommutingActionSplit { max_n: 4 };
    let v_nc = run_oracle_and_certify(&mut finite, &q_nc);
    assert_bei_pure_li_non_vacuous(&v_nc, &["甲守观", "甲乙不对易", "乙破观"]);

    let q_ps = OracleQuery::PrefixSplitTrace {
        max_trace_len: 4,
        max_alpha: 3,
    };
    let v_ps = run_oracle_and_certify(&mut finite, &q_ps);
    assert_bei_pure_li_non_vacuous(&v_ps, &["前缀分裂见证", "无精确前缀证"]);
}

// ============================================================================
// (f) Source hygiene: zero floats / unsafe in oracle.rs & [dependencies] intact
// ============================================================================

#[test]
fn oracle_source_hygiene_and_cargo_deps_untouched() {
    let oracle_files = [
        ("src/oracle/mod.rs", include_str!("../src/oracle/mod.rs")),
        ("src/oracle/query.rs", include_str!("../src/oracle/query.rs")),
        ("src/oracle/certify.rs", include_str!("../src/oracle/certify.rs")),
        ("src/oracle/oracles.rs", include_str!("../src/oracle/oracles.rs")),
    ];
    for (name, src) in oracle_files {
        for forbidden in ["f32", "f64", "unsafe", "std::", "daoli_core", "daoli_smt"] {
            assert!(
                !src.contains(forbidden),
                "{name} must not contain `{forbidden}`"
            );
        }
    }

    let cargo_toml = include_str!("../Cargo.toml");
    let deps_section = cargo_toml
        .split("[dependencies]")
        .nth(1)
        .expect("Cargo.toml must have [dependencies]")
        .split("[lints]")
        .next()
        .expect("Cargo.toml must have [lints]");
    assert!(
        deps_section.contains("daoli-wen-skin"),
        "[dependencies] must depend on daoli-wen-skin"
    );
    assert!(
        !cargo_toml.contains("daoli-smt"),
        "Cargo.toml must NOT pull in legacy daoli-smt"
    );
    assert!(
        !cargo_toml.contains("daoli-core"),
        "Cargo.toml must NOT pull in legacy daoli-core"
    );
}
