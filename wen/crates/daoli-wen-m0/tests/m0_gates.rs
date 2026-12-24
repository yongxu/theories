//! Adversarial gate tests (`31` gates) for native M0 kernel `daoli-wen-m0`.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::Path;

use daoli_wen_m0::{
    check_bandwidth_capacity, discover_operator, earns_coalescence, prior_hash_of_items, GenesisError, SEARCH_BUDGET,
    ActualState, AlphabetSymmetry, CoordFocusAgent, CoverPatch, CoverSite, DomainOp, DomainRule,
    DomainSpec, DomainVal, DomainWitness, EmpiricalReceipt, FocusVerdict, GenesisOutcome,
    GroundedStore, GroundedVerdict, GroundingGate, OperatorLibrary, ReceiptFailure, ScopeError,
    SerialTurn, StreamVerdict, TransitionEnv, WorldCell,
};
use daoli_wen_skin::Skin;
use daoli_wen_ti::Fuel;

const BOOTSTRAP_LOGIC: &str = include_str!("../../../wen-native/00_c0_bootstrap.wenz");
const TIMING_FIXTURE: &str = include_str!("../../daoli-wen-dong/examples/fixtures/timing.wenz");

struct FiniteTableEnv {
    acts: Vec<&'static str>,
    trans: HashMap<(&'static str, &'static str), &'static str>,
    obs_map: HashMap<&'static str, &'static str>,
}

impl FiniteTableEnv {
    fn new(
        acts: Vec<&'static str>,
        states: &[&'static str],
        edges: &[(&'static str, &'static str, &'static str)],
        obs_pairs: &[(&'static str, &'static str)],
    ) -> Self {
        let mut trans = HashMap::new();
        for &s in states {
            for &a in &acts {
                trans.insert((s, a), s);
            }
        }
        for &(s, a, ns) in edges {
            trans.insert((s, a), ns);
        }
        let mut obs_map = HashMap::new();
        for &(s, o) in obs_pairs {
            obs_map.insert(s, o);
        }
        Self {
            acts,
            trans,
            obs_map,
        }
    }
}

impl TransitionEnv for FiniteTableEnv {
    type State = &'static str;
    type Action = &'static str;
    type Obs = &'static str;

    fn actions(&self) -> &[Self::Action] {
        &self.acts
    }

    fn step(&self, state: &Self::State, action: &Self::Action) -> Self::State {
        self.trans[&(*state, *action)]
    }

    fn obs(&self, state: &Self::State) -> Self::Obs {
        self.obs_map[state]
    }

    fn is_halted_obs(&self, obs: &Self::Obs) -> bool {
        *obs == "halted"
    }
}

#[test]
fn stream_missing_or_empty_alt_quad_keys_yields_wei() {
    let t = SerialTurn {
        token: "w".to_string(),
        cover: None,
        prior_hash: None,
        alt: Some(Vec::new()),
    };
    match t.admit() {
        StreamVerdict::Wei { missing } => {
            assert!(missing.contains(&"Cover".to_string()));
            assert!(missing.contains(&"Prior0".to_string()));
            assert!(missing.contains(&"Alt(non-empty)".to_string()));
        }
        other => panic!("expected Wei, got {:?}", other),
    }

    // Empty string inside Alt must also be refused (`P2-1`).
    let t_empty_alt = SerialTurn {
        token: "w".to_string(),
        cover: Some("C".to_string()),
        prior_hash: Some([1u8; 32]),
        alt: Some(vec!["".to_string()]),
    };
    assert!(matches!(t_empty_alt.admit(), StreamVerdict::Wei { .. }));
}

#[test]
fn stream_complete_quad_admits_ding() {
    let t = SerialTurn {
        token: "判同".to_string(),
        cover: Some("C1".to_string()),
        prior_hash: Some([1u8; 32]),
        alt: Some(vec!["Alt1".to_string()]),
    };
    assert_eq!(t.admit(), StreamVerdict::Ding);
}

#[test]
fn cover_site_crossing_spans_compat_glue_and_disjoint_no_false_conflict() {
    let mut site = CoverSite::new();
    let mut b1 = BTreeMap::new();
    b1.insert("k_shared".to_string(), "v1".to_string());
    let mut b2 = BTreeMap::new();
    b2.insert("k_shared".to_string(), "v1".to_string());
    b2.insert("k_extra".to_string(), "v2".to_string());
    let mut b3 = BTreeMap::new();
    b3.insert("k_shared".to_string(), "disjoint_other".to_string());

    assert_eq!(
        site.add_patch(CoverPatch {
            id: "P1".to_string(),
            spans: vec![(0, 2)],
            bindings: b1,
        }),
        StreamVerdict::Ding
    );
    assert_eq!(
        site.add_patch(CoverPatch {
            id: "P2".to_string(),
            spans: vec![(1, 3)],
            bindings: b2,
        }),
        StreamVerdict::Ding
    );
    // Disjoint span `[10, 12)` may bind `k_shared` independently without false holonomy (`P1-4`).
    assert_eq!(
        site.add_patch(CoverPatch {
            id: "P3".to_string(),
            spans: vec![(10, 12)],
            bindings: b3,
        }),
        StreamVerdict::Ding
    );
    // Invalid empty/inverted span `[2, 2)` rejected as `Bei`.
    assert!(matches!(
        site.add_patch(CoverPatch {
            id: "Bad".to_string(),
            spans: vec![(2, 2)],
            bindings: BTreeMap::new(),
        }),
        StreamVerdict::Bei { .. }
    ));
    assert!(site.has_crossing_spans());
}

#[test]
fn cover_site_holonomy_conflict_yields_que() {
    let mut site = CoverSite::new();
    let mut b1 = BTreeMap::new();
    b1.insert("axis".to_string(), "true".to_string());
    let mut b2 = BTreeMap::new();
    b2.insert("axis".to_string(), "false".to_string());

    site.add_patch(CoverPatch {
        id: "P1".to_string(),
        spans: vec![(0, 2)],
        bindings: b1,
    });
    match site.add_patch(CoverPatch {
        id: "P2".to_string(),
        spans: vec![(1, 3)],
        bindings: b2,
    }) {
        StreamVerdict::Que { reason } => assert!(reason.contains("CoverTwistHolonomy")),
        other => panic!("expected Que holonomy, got {:?}", other),
    }
}

#[test]
fn scoped_charts_exact_rollback_preserves_outer_and_undoes_inner_lossy_seal() {
    let mut cell = WorldCell::new();
    cell.charts.set_assumption("outer_keep", "safe");
    cell.charts.set_assumption("visible", "ok");

    // Push outer chart, then inner lossy seal (`P0-2`): outer_keep must stay alive, and rolling back
    // the enclosing frame must undo the inner lossy seal drop taint!
    cell.charts.push_chart("outer_frame");
    cell.charts.push_chart("inner_lossy_lens");
    cell.charts.set_assumption("detail", "secret");
    cell.charts
        .pop_lossy_seal(&["visible"], &["detail"])
        .unwrap();
    assert_eq!(cell.charts.query("outer_keep"), StreamVerdict::Ding);
    assert_eq!(cell.charts.query("visible"), StreamVerdict::Ding);
    assert!(matches!(cell.charts.query("detail"), StreamVerdict::Que { .. }));

    // Clashing retained/dropped key fails cleanly.
    cell.charts.push_chart("bad");
    assert!(matches!(
        cell.charts.pop_lossy_seal(&["x"], &["x"]),
        Err(ScopeError::DisjointRetainedDroppedClash(_))
    ));
    cell.charts.pop_rollback().unwrap();

    // Roll back enclosing `outer_frame` -> `detail` drop taint from inner lens is completely gone!
    cell.charts.pop_rollback().unwrap();
    assert_eq!(cell.charts.query("outer_keep"), StreamVerdict::Ding);
    assert!(matches!(cell.charts.query("detail"), StreamVerdict::Wei { .. }));
}

#[test]
fn world_cell_irrev_cut_escapes_rollback() {
    let h = prior_hash_of_items(&[]);
    let mut agent = CoordFocusAgent::new(vec![false, false], vec![]);
    agent.apply_anchor_stream(&[(0, true), (1, false)]).unwrap();
    let mut gate = GroundingGate::new(AlphabetSymmetry::BijectiveS2, 2).unwrap();
    gate.record_joint_clash(1, true).unwrap();
    let permit = gate.authorize_cut(h, h, 2, 4, &agent).unwrap();

    let mut cell = WorldCell::new();
    cell.charts.push_chart("pre_cut");
    cell.charts.set_assumption("plan", "go");
    assert_eq!(cell.irrev_cut("EXEC", &permit), StreamVerdict::Ding);
    assert!(!cell.alive);

    cell.charts.pop_rollback().unwrap();
    assert!(!cell.alive);
    assert_eq!(cell.cut_log.len(), 1);
    assert!(matches!(cell.irrev_cut("EXEC2", &permit), StreamVerdict::Bei { .. }));
}

#[test]
fn genesis_depth2_hidden_split_earns_macro_compression() {
    let env = FiniteTableEnv::new(
        vec!["noop", "prime", "probe"],
        &["g0", "gp", "gok", "b0", "bp", "bfail"],
        &[
            ("g0", "prime", "gp"),
            ("gp", "probe", "gok"),
            ("b0", "prime", "bp"),
            ("bp", "probe", "bfail"),
        ],
        &[
            ("g0", "ok"),
            ("gp", "ok"),
            ("gok", "ok"),
            ("b0", "ok"),
            ("bp", "ok"),
            ("bfail", "alarm"),
        ],
    );
    let mut lib = OperatorLibrary::new();
    match discover_operator(&env, &mut lib, &"g0", &"b0", &[], 2, 3).unwrap() {
        GenesisOutcome::Separated {
            raw_word,
            newly_promoted_macros,
            total_macro_count,
            lifted_horizon,
            prod_halts,
            macro_steps,
            raw_steps,
            ..
        } => {
            assert_eq!(raw_word, vec!["prime", "probe"]);
            assert_eq!(newly_promoted_macros, 1);
            assert_eq!(total_macro_count, 1);
            assert!(!lifted_horizon);
            assert_eq!(prod_halts, 0);
            assert_eq!(macro_steps, 3);
            assert_eq!(raw_steps, 6);
        }
        other => panic!("expected Separated, got {:?}", other),
    }
}

#[test]
fn genesis_destructive_halted_canary_blacklisted_across_target_and_prior() {
    let env = FiniteTableEnv::new(
        vec!["poke", "check", "reset"],
        &["g0", "gchk", "gok", "b0", "bchk", "bwarn", "pg", "pb", "trap"],
        &[
            ("g0", "poke", "trap"),
            ("b0", "poke", "trap"),
            ("pg", "poke", "trap"),
            ("pb", "poke", "trap"),
            ("g0", "check", "gchk"),
            ("gchk", "reset", "gok"),
            ("b0", "check", "bchk"),
            ("bchk", "reset", "bwarn"),
        ],
        &[
            ("g0", "idle"),
            ("gchk", "idle"),
            ("gok", "idle"),
            ("b0", "idle"),
            ("bchk", "idle"),
            ("bwarn", "drift"),
            ("pg", "idle"),
            ("pb", "idle"),
            ("trap", "halted"),
        ],
    );
    let mut lib = OperatorLibrary::new();
    match discover_operator(&env, &mut lib, &"g0", &"b0", &[("pg", "pb")], 2, 3).unwrap() {
        GenesisOutcome::Separated {
            raw_word,
            discovery_halts,
            prod_halts,
            macro_steps,
            raw_steps,
            ..
        } => {
            assert_eq!(raw_word, vec!["check", "reset"]);
            // Halts counted on both prior_incidents (2) and target pair (2) once `"poke"` runs ->
            // prior runs before target check and blacklists `"poke"`, yielding 2 discovery halts, 0 prod!
            assert!(discovery_halts >= 2);
            assert_eq!(prod_halts, 0);
            assert_eq!(macro_steps, 3);
            assert_eq!(raw_steps, 6);
            assert!(lib.banned_prefixes.contains(&vec!["poke"]));
        }
        other => panic!("expected Separated, got {:?}", other),
    }
}

#[test]
fn genesis_mdl_blocks_unit_alias_and_single_reuse() {
    assert!(!earns_coalescence(5, 1, 1, 1, 0));
    assert!(!earns_coalescence(1, 4, 4, 1, 0));
    assert!(!earns_coalescence(0, 3, 1, 1, 0));
    assert!(earns_coalescence(3, 2, 2, 1, 0));
}

#[test]
fn genesis_bisimilar_same_returns_requires_exogenous_sensor() {
    let env = FiniteTableEnv::new(
        vec!["step_a", "step_b"],
        &["vis0", "vis1", "hid0", "hid1"],
        &[
            ("vis0", "step_a", "vis1"),
            ("vis1", "step_a", "vis0"),
            ("hid0", "step_a", "hid1"),
            ("hid1", "step_a", "hid0"),
        ],
        &[
            ("vis0", "nom0"),
            ("vis1", "nom1"),
            ("hid0", "nom0"),
            ("hid1", "nom1"),
        ],
    );
    let mut lib = OperatorLibrary::new();
    match discover_operator(&env, &mut lib, &"vis0", &"hid0", &[], 2, 3).unwrap() {
        GenesisOutcome::RequiresExogenousSensor {
            discovery_halts,
            explored_words,
        } => {
            assert_eq!(discovery_halts, 0);
            assert_eq!(explored_words, 6);
            assert!(lib.macros.is_empty());
        }
        other => panic!("expected RequiresExogenousSensor, got {:?}", other),
    }
}

#[test]
fn genesis_depth4_recursive_macro_lift_via_prior_incident_and_dedup() {
    let env = FiniteTableEnv::new(
        vec!["tick", "lock", "noop"],
        &[
            "g0", "g1", "g2", "g3", "g4", "b0", "b1", "b2", "b3", "b4", "m_g0", "m_g1", "m_b0",
            "m_b1",
        ],
        &[
            ("g0", "tick", "g1"),
            ("g1", "lock", "g2"),
            ("g2", "tick", "g3"),
            ("g3", "lock", "g4"),
            ("b0", "tick", "b1"),
            ("b1", "lock", "b2"),
            ("b2", "tick", "b3"),
            ("b3", "lock", "b4"),
            ("m_g0", "tick", "m_g1"),
            ("m_g1", "lock", "g4"),
            ("m_b0", "tick", "m_b1"),
            ("m_b1", "lock", "b4"),
        ],
        &[
            ("g0", "ok"),
            ("g1", "ok"),
            ("g2", "ok"),
            ("g3", "ok"),
            ("g4", "ok"),
            ("b0", "ok"),
            ("b1", "ok"),
            ("b2", "ok"),
            ("b3", "ok"),
            ("b4", "fault"),
            ("m_g0", "ok"),
            ("m_g1", "ok"),
            ("m_b0", "ok"),
            ("m_b1", "ok"),
        ],
    );
    let mut lib = OperatorLibrary::new();
    match discover_operator(&env, &mut lib, &"g0", &"b0", &[("m_g0", "m_b0")], 2, 3).unwrap() {
        GenesisOutcome::Separated {
            raw_word,
            newly_promoted_macros,
            lifted_horizon,
            macro_steps,
            raw_steps,
            ..
        } => {
            assert!(lifted_horizon);
            assert_eq!(raw_word, vec!["tick", "lock", "tick", "lock"]);
            assert_eq!(newly_promoted_macros, 1);
            assert_eq!(macro_steps, 6);
            assert_eq!(raw_steps, 12);
        }
        other => panic!("expected Separated lifted, got {:?}", other),
    }

    // Re-running with existing `lib` deduplicates `M1` (`newly_promoted_macros == 0`).
    match discover_operator(&env, &mut lib, &"g0", &"b0", &[("m_g0", "m_b0")], 2, 3).unwrap() {
        GenesisOutcome::Separated {
            newly_promoted_macros,
            total_macro_count,
            ..
        } => {
            assert_eq!(newly_promoted_macros, 0);
            assert_eq!(total_macro_count, 1);
        }
        other => panic!("expected dedup Separated, got {:?}", other),
    }
}

#[test]
fn genesis_surface_already_separated_short_circuits() {
    let env = FiniteTableEnv::new(
        vec!["a"],
        &["s1", "s2"],
        &[],
        &[("s1", "ok"), ("s2", "bad")],
    );
    let mut lib = OperatorLibrary::new();
    assert_eq!(
        discover_operator(&env, &mut lib, &"s1", &"s2", &[], 2, 3).unwrap(),
        GenesisOutcome::SurfaceAlreadySeparated { discovery_halts: 0 }
    );
}

#[test]
fn focusing_prior_handshake_mismatch_and_invalid_params_block() {
    let agent = CoordFocusAgent::new(vec![true, false], vec![1]);
    let mut gate = GroundingGate::new(AlphabetSymmetry::BijectiveS2, 2).unwrap();
    gate.record_joint_clash(1, true).unwrap();
    let err = gate
        .authorize_cut([1u8; 32], [2u8; 32], 2, 4, &agent)
        .unwrap_err();
    assert!(matches!(err, FocusVerdict::PriorDivergence { .. }));

    // Degenerate alphabets / zero dims / out-of-range calibration symbol rejected (`P1-2`).
    assert!(matches!(
        GroundingGate::new(AlphabetSymmetry::BijectiveSB(1), 1),
        Err(FocusVerdict::InvalidParameters { .. })
    ));
    assert!(matches!(
        GroundingGate::new(AlphabetSymmetry::UnconstrainedB(0), 0),
        Err(FocusVerdict::InvalidParameters { .. })
    ));
    assert!(matches!(
        gate.record_joint_clash(2, true),
        Err(FocusVerdict::InvalidCalibrationSymbol {
            symbol: 2,
            vocab_size: 2
        })
    ));
    assert!(matches!(
        gate.authorize_cut([1u8; 32], [1u8; 32], 2, 0, &agent),
        Err(FocusVerdict::InvalidParameters { .. })
    ));
}

#[test]
fn focusing_serial_bandwidth_pigeonhole_rejects_subthreshold() {
    for (d, b, t_sub) in [(4u32, 2u64, 3u32), (6, 4, 2), (8, 8, 2)] {
        let req = 1u64 << d;
        let err = check_bandwidth_capacity(b, t_sub, req).unwrap_err();
        assert!(matches!(err, FocusVerdict::BandwidthInsufficient { .. }));
        assert!(check_bandwidth_capacity(b, t_sub + 1, req).is_ok());
    }
}

#[test]
fn focusing_omitted_axis_and_out_of_bounds_axis_fail_closed() {
    let h = prior_hash_of_items(&[]);
    let mut agent = CoordFocusAgent::new(vec![false; 4], vec![9, 9]);
    // Out-of-bounds axis must error cleanly, never silently ignored (`P1-3`).
    assert_eq!(
        agent.apply_anchor(4, true),
        Err(FocusVerdict::InvalidAxis { axis: 4, dims: 4 })
    );
    agent
        .apply_anchor_stream(&[(0, true), (1, false), (2, true)])
        .unwrap();
    let mut gate = GroundingGate::new(AlphabetSymmetry::BijectiveS2, 2).unwrap();
    gate.record_joint_clash(1, true).unwrap();
    let err = gate.authorize_cut(h, h, 4, 16, &agent).unwrap_err();
    assert_eq!(
        err,
        FocusVerdict::OmittedAxes {
            missing_axes: vec![3]
        }
    );
}

#[test]
fn focusing_surface_only_ungrounded_rejected() {
    let h = prior_hash_of_items(&[]);
    let mut agent = CoordFocusAgent::new(vec![false; 2], vec![]);
    agent.apply_anchor_stream(&[(0, true), (1, false)]).unwrap();
    let gate = GroundingGate::new(AlphabetSymmetry::BijectiveS2, 2).unwrap();
    assert_eq!(
        gate.authorize_cut(h, h, 2, 4, &agent).unwrap_err(),
        FocusVerdict::SurfaceOnlyUngrounded {
            verified_clashes: 0,
            required_clashes: 1
        }
    );
}

#[test]
fn focusing_joint_conflict_blocks_cut() {
    let h = prior_hash_of_items(&[]);
    let mut agent = CoordFocusAgent::new(vec![false; 2], vec![]);
    agent.apply_anchor_stream(&[(0, true), (1, false)]).unwrap();
    let mut gate = GroundingGate::new(AlphabetSymmetry::BijectiveS2, 2).unwrap();
    gate.record_joint_clash(1, false).unwrap();
    assert_eq!(
        gate.authorize_cut(h, h, 2, 4, &agent).unwrap_err(),
        FocusVerdict::JointOutcomeConflict { failed_symbol: 1 }
    );
}

#[test]
fn focusing_symmetry_regimes_s2_unconstrained_bool_and_sb() {
    let h = prior_hash_of_items(&[]);
    let mut agent = CoordFocusAgent::new(vec![false; 4], vec![42]);
    agent
        .apply_anchor_stream(&[(0, true), (1, true), (2, false), (3, true)])
        .unwrap();

    // UnconstrainedBool: 1 clash insufficient, 2 distinct clashes issue CutPermit.
    let mut gate_bool = GroundingGate::new(AlphabetSymmetry::UnconstrainedBool, 2).unwrap();
    gate_bool.record_joint_clash(1, true).unwrap();
    assert!(matches!(
        gate_bool.authorize_cut(h, h, 4, 16, &agent),
        Err(FocusVerdict::SurfaceOnlyUngrounded {
            verified_clashes: 1,
            required_clashes: 2
        })
    ));
    gate_bool.record_joint_clash(0, true).unwrap();
    assert!(gate_bool.authorize_cut(h, h, 4, 16, &agent).is_ok());

    // BijectiveSB(4): needs B - 1 = 3 distinct clashes.
    let mut gate_sb = GroundingGate::new(AlphabetSymmetry::BijectiveSB(4), 4).unwrap();
    gate_sb.record_joint_clash(0, true).unwrap();
    gate_sb.record_joint_clash(1, true).unwrap();
    assert!(matches!(
        gate_sb.authorize_cut(h, h, 2, 16, &agent),
        Err(FocusVerdict::SurfaceOnlyUngrounded {
            verified_clashes: 2,
            required_clashes: 3
        })
    ));
    gate_sb.record_joint_clash(2, true).unwrap();
    assert!(gate_sb.authorize_cut(h, h, 2, 16, &agent).is_ok());
}

fn load_timing_store() -> (GroundedStore, Fuel) {
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(50_000_000);
    gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(TIMING_FIXTURE, Skin::Zh, &mut fuel).unwrap();
    (gs, fuel)
}

#[test]
fn reality_timing_ask_grounded_ding_with_verified_receipts() {
    let (mut gs, mut fuel) = load_timing_store();
    for pname in ["甲", "甲起", "甲规", "甲末"] {
        gs.attach_receipt(pname, EmpiricalReceipt::Verified { digest: [3u8; 32] })
            .unwrap();
    }
    match gs
        .ask_grounded("判同", 4, &["甲", "甲起", "甲规", "甲末"], &mut fuel)
        .unwrap()
    {
        GroundedVerdict::GroundedDing {
            checked,
            used_posits,
            pure_li,
            ..
        } => {
            assert_eq!(used_posits.len(), 4);
            assert!(!pure_li);
            assert!(checked.wall.contains(daoli_wen_ti::Wall::YAN));
        }
        other => panic!("expected GroundedDing, got {:?}", other),
    }
}

#[test]
fn reality_yan_helper_in_cone_and_yuan_posit_reopen_to_que() {
    // Regression for `P0-1`: a `Wall::YAN` lemma/helper in `sup.cone` (not `sup.posits`) OR a
    // `Wall::YUAN` posit must NOT slip through as `GroundedDing`!
    let extra_wenz = r#"
(子 CONE-AUDIT|"锥壁审查"|"ConeWallAudit"
(出 用 透 境真|prop_ok (理) ([x : 然否]) : 理境 := (然真 x))
(出 用 藏 实测辅|emp_helper (验) ([x : 然否] [u : (境真 x)]) : (境真 x) := u)
(出 律 藏 靠实测推|via_emp (验) ([x : 然否] [u : (境真 x)]) : (境真 x) := (实测辅 x u))
(出 律 藏 纯理律|pure_law (理) ([x : 然否] [u : (境真 x)]) : (境真 x) := u)
(出 用 立 实点|pt_x (验) () : 然否)
(出 用 立 实点证|pt_u (验) () : (境真 实点))
(出 用 立 愿点|wish_x (愿) () : 然否)
(出 用 立 愿证|wish_u (愿) () : (境真 愿点))
)
"#;
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(50_000_000);
    gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(extra_wenz, Skin::Zh, &mut fuel).unwrap();

    // Case 1: Both posits (`实点`, `实点证`) ARE verified, while `靠实测推` & `实测辅` in `sup.cone`
    // carry `Wall::YAN` without receipts. MUST return `ReopenedQue`, NOT `GroundedDing` (`P0-1`).
    gs.attach_receipt("实点", EmpiricalReceipt::Verified { digest: [1u8; 32] })
        .unwrap();
    gs.attach_receipt("实点证", EmpiricalReceipt::Verified { digest: [1u8; 32] })
        .unwrap();
    match gs
        .ask_grounded("靠实测推", 2, &["实点", "实点证"], &mut fuel)
        .unwrap()
    {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            assert!(!failed_items.is_empty());
            assert!(failed_items
                .iter()
                .all(|(_, f)| *f == ReceiptFailure::MissingReceipt));
        }
        other => panic!("expected ReopenedQue on unverified cone YAN helper, got {:?}", other),
    }

    // Attaching `Verified` receipts to `靠实测推` and `实测辅` allows `GroundedDing`.
    gs.attach_receipt("靠实测推", EmpiricalReceipt::Verified { digest: [1u8; 32] })
        .unwrap();
    gs.attach_receipt("实测辅", EmpiricalReceipt::Verified { digest: [1u8; 32] })
        .unwrap();
    assert!(matches!(
        gs.ask_grounded("靠实测推", 2, &["实点", "实点证"], &mut fuel)
            .unwrap(),
        GroundedVerdict::GroundedDing { .. }
    ));

    // Case 2: Query pure `纯理律` with `Wall::YUAN` (`愿`) posits -> reopened with
    // `UngroundedNonYanWall` (`P0-1`).
    match gs
        .ask_grounded("纯理律", 2, &["愿点", "愿证"], &mut fuel)
        .unwrap()
    {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            assert_eq!(failed_items.len(), 2);
            assert!(failed_items
                .iter()
                .all(|(_, f)| matches!(f, ReceiptFailure::UngroundedNonYanWall { .. })));
        }
        other => panic!("expected ReopenedQue on YUAN wall, got {:?}", other),
    }
}

#[test]
fn reality_refuted_yan_receipt_in_cone_reopens_to_que() {
    let (mut gs, mut fuel) = load_timing_store();
    for pname in ["甲", "甲起", "甲末"] {
        gs.attach_receipt(pname, EmpiricalReceipt::Verified { digest: [3u8; 32] })
            .unwrap();
    }
    gs.attach_receipt(
        "甲规",
        EmpiricalReceipt::Refuted {
            residual_num: 11304,
            residual_den: 1000,
            threshold_num: 2000,
            threshold_den: 1000,
            note: "phase protocol drift".to_string(),
        },
    )
    .unwrap();

    match gs
        .ask_grounded("判同", 4, &["甲", "甲起", "甲规", "甲末"], &mut fuel)
        .unwrap()
    {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            assert_eq!(failed_items.len(), 1);
            assert!(matches!(failed_items[0].1, ReceiptFailure::RefutedReceipt { .. }));
        }
        other => panic!("expected ReopenedQue, got {:?}", other),
    }
}

#[test]
fn reality_missing_or_stale_yan_receipt_reopens_to_que() {
    let (mut gs, mut fuel) = load_timing_store();
    for pname in ["甲", "甲起"] {
        gs.attach_receipt(pname, EmpiricalReceipt::Verified { digest: [1u8; 32] })
            .unwrap();
    }
    gs.attach_receipt(
        "甲规",
        EmpiricalReceipt::Stale {
            expected_digest: [1u8; 32],
            actual_digest: [2u8; 32],
        },
    )
    .unwrap();

    match gs
        .ask_grounded("判同", 4, &["甲", "甲起", "甲规", "甲末"], &mut fuel)
        .unwrap()
    {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            assert_eq!(failed_items.len(), 2);
            assert!(matches!(failed_items[0].1, ReceiptFailure::StaleReceipt { .. }));
            assert_eq!(failed_items[1].1, ReceiptFailure::MissingReceipt);
        }
        other => panic!("expected ReopenedQue, got {:?}", other),
    }
}

#[test]
fn reality_ambiguous_multi_answer_situation_fails_closed() {
    // Regression for `P1-1`: supplying two alternative posit groups yields > 1 answers,
    // which must return `AmbiguousAnswers` rather than silently taking `answers[0]`.
    let (mut gs, mut fuel) = load_timing_store();
    match gs
        .ask_grounded(
            "判同",
            4,
            &["甲", "甲起", "甲规", "甲末", "乙", "乙起", "乙规", "乙末"],
            &mut fuel,
        )
        .unwrap()
    {
        GroundedVerdict::AmbiguousAnswers { count, .. } => assert!(count > 1),
        other => panic!("expected AmbiguousAnswers, got {:?}", other),
    }
}

#[test]
fn reality_refuted_unused_posit_does_not_taint_proof() {
    let (mut gs, mut fuel) = load_timing_store();
    for pname in ["甲", "甲起", "甲规", "甲末"] {
        gs.attach_receipt(pname, EmpiricalReceipt::Verified { digest: [5u8; 32] })
            .unwrap();
    }
    gs.attach_receipt(
        "乙规",
        EmpiricalReceipt::Refuted {
            residual_num: 99,
            residual_den: 1,
            threshold_num: 2,
            threshold_den: 1,
            note: "unrelated failure".to_string(),
        },
    )
    .unwrap();

    assert!(matches!(
        gs.ask_grounded("判同", 4, &["甲", "甲起", "甲规", "甲末"], &mut fuel)
            .unwrap(),
        GroundedVerdict::GroundedDing { .. }
    ));
}

#[test]
fn reality_missing_premise_returns_wei_with_obligations() {
    let (mut gs, mut fuel) = load_timing_store();
    match gs
        .ask_grounded("判同", 4, &["甲", "甲规", "甲末"], &mut fuel)
        .unwrap()
    {
        GroundedVerdict::Wei {
            missing_indices,
            obligation_count,
        } => {
            assert_eq!(missing_indices, vec![1]);
            assert_eq!(obligation_count, 1);
        }
        other => panic!("expected Wei, got {:?}", other),
    }
}

fn stock_bay_state(floor: i64, open_bay: bool, init_stock: i64) -> ActualState {
    let mut m = BTreeMap::new();
    m.insert("floor".to_string(), DomainVal::Int(floor));
    m.insert("open_bay".to_string(), DomainVal::Bool(open_bay));
    m.insert("init_stock".to_string(), DomainVal::Int(init_stock));
    ActualState(m)
}

fn stock_bay_domain(witness: ActualState) -> DomainSpec {
    DomainSpec {
        domain_id: "EBS-BAY-V1".to_string(),
        rules: vec![
            DomainRule {
                field: "floor".to_string(),
                op: DomainOp::Ge,
                value: Some(DomainVal::Int(0)),
            },
            DomainRule {
                field: "open_bay".to_string(),
                op: DomainOp::Eq,
                value: Some(DomainVal::Bool(true)),
            },
            DomainRule {
                field: "init_stock".to_string(),
                op: DomainOp::GeField("floor".to_string()),
                value: None,
            },
        ],
        non_empty_witness: witness,
    }
}

fn load_verified_timing_store() -> (GroundedStore, Fuel) {
    let (mut gs, fuel) = load_timing_store();
    for pname in ["甲", "甲起", "甲规", "甲末"] {
        gs.attach_receipt(pname, EmpiricalReceipt::Verified { digest: [7u8; 32] })
            .unwrap();
    }
    (gs, fuel)
}

#[test]
fn reality_domain_valid_state_and_verified_receipts_yields_grounded_ding() {
    let (mut gs, mut fuel) = load_verified_timing_store();
    let domain = stock_bay_domain(stock_bay_state(0, true, 10));
    let actual = stock_bay_state(0, true, 5);
    let witness = DomainWitness {
        domain_digest: domain.digest(),
        actual_state_digest: actual.digest(),
    };
    match gs
        .ask_grounded_in_domain(
            "判同",
            4,
            &["甲", "甲起", "甲规", "甲末"],
            &domain,
            &actual,
            &witness,
            &mut fuel,
        )
        .unwrap()
    {
        GroundedVerdict::GroundedDing { used_posits, .. } => assert_eq!(used_posits.len(), 4),
        other => panic!("expected GroundedDing, got {:?}", other),
    }
}

#[test]
fn reality_domain_init_stock_below_floor_reopens_to_que_even_with_valid_receipts_and_digests() {
    let (mut gs, mut fuel) = load_verified_timing_store();
    let domain = stock_bay_domain(stock_bay_state(0, true, 10));
    // `floor=0`, `open_bay=true`, `init_stock=-1 < floor` with valid digest + valid Wall::YAN receipts.
    let actual = stock_bay_state(0, true, -1);
    let witness = DomainWitness {
        domain_digest: domain.digest(),
        actual_state_digest: actual.digest(),
    };
    match gs
        .ask_grounded_in_domain(
            "判同",
            4,
            &["甲", "甲起", "甲规", "甲末"],
            &domain,
            &actual,
            &witness,
            &mut fuel,
        )
        .unwrap()
    {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            assert_eq!(failed_items.len(), 1);
            assert!(matches!(
                &failed_items[0].1,
                ReceiptFailure::DomainViolation { reason } if reason.contains("init_stock")
            ));
        }
        other => panic!("expected ReopenedQue(DomainViolation), got {:?}", other),
    }
}

#[test]
fn reality_domain_vacuous_or_invalid_witness_reopens_to_que() {
    let (mut gs, mut fuel) = load_verified_timing_store();
    let actual = stock_bay_state(0, true, 5);

    // Empty `non_empty_witness` rejected as vacuous.
    let empty_witness_domain = stock_bay_domain(ActualState::default());
    let w1 = DomainWitness {
        domain_digest: empty_witness_domain.digest(),
        actual_state_digest: actual.digest(),
    };
    match gs
        .ask_grounded_in_domain(
            "判同",
            4,
            &["甲", "甲起", "甲规", "甲末"],
            &empty_witness_domain,
            &actual,
            &w1,
            &mut fuel,
        )
        .unwrap()
    {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            assert!(failed_items
                .iter()
                .any(|(_, f)| matches!(f, ReceiptFailure::DomainViolation { .. })));
        }
        other => panic!("expected ReopenedQue on empty witness, got {:?}", other),
    }

    // Unsatisfied `non_empty_witness` (`open_bay = false`) also rejected.
    let bad_witness_domain = stock_bay_domain(stock_bay_state(0, false, 5));
    let w2 = DomainWitness {
        domain_digest: bad_witness_domain.digest(),
        actual_state_digest: actual.digest(),
    };
    match gs
        .ask_grounded_in_domain(
            "判同",
            4,
            &["甲", "甲起", "甲规", "甲末"],
            &bad_witness_domain,
            &actual,
            &w2,
            &mut fuel,
        )
        .unwrap()
    {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            assert!(failed_items
                .iter()
                .any(|(_, f)| matches!(f, ReceiptFailure::DomainViolation { .. })));
        }
        other => panic!("expected ReopenedQue on invalid witness, got {:?}", other),
    }
}

#[test]
fn reality_domain_tampered_digest_reopens_to_que_and_preserves_receipt_failures() {
    let (mut gs, mut fuel) = load_verified_timing_store();
    let domain = stock_bay_domain(stock_bay_state(0, true, 10));
    let actual = stock_bay_state(0, true, 5);
    let tampered = DomainWitness {
        domain_digest: [0xAA; 32],
        actual_state_digest: [0xBB; 32],
    };
    match gs
        .ask_grounded_in_domain(
            "判同",
            4,
            &["甲", "甲起", "甲规", "甲末"],
            &domain,
            &actual,
            &tampered,
            &mut fuel,
        )
        .unwrap()
    {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            assert_eq!(failed_items.len(), 2);
            assert!(failed_items
                .iter()
                .all(|(_, f)| matches!(f, ReceiptFailure::DomainViolation { .. })));
        }
        other => panic!("expected ReopenedQue on tampered digest, got {:?}", other),
    }

    // Also verify `ReopenedQue` from missing Wall::YAN receipt appends domain violation without dropping it.
    let (mut gs_missing, mut fuel2) = load_timing_store();
    match gs_missing
        .ask_grounded_in_domain(
            "判同",
            4,
            &["甲", "甲起", "甲规", "甲末"],
            &domain,
            &actual,
            &tampered,
            &mut fuel2,
        )
        .unwrap()
    {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            assert!(failed_items.iter().any(|(_, f)| *f == ReceiptFailure::MissingReceipt));
            assert!(failed_items
                .iter()
                .any(|(_, f)| matches!(f, ReceiptFailure::DomainViolation { .. })));
        }
        other => panic!("expected ReopenedQue preserving both failures, got {:?}", other),
    }
}

#[test]
fn reality_unused_binders_audit_via_dong_usage() {
    let extra_wenz = r#"
(子 UNUSED-BINDER-AUDIT|"闲置束缚审查"|"UnusedBinderAudit"
(出 用 透 闲境真|u_prop (理) ([x : 然否]) : 理境 := (然真 x))
(出 律 藏 含闲律|with_unused (理) ([x : 然否] [idle : 然否] [u : (闲境真 x)]) : (闲境真 x) := u)
)
"#;
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(50_000_000);
    gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(TIMING_FIXTURE, Skin::Zh, &mut fuel).unwrap();
    gs.admit_wenz(extra_wenz, Skin::Zh, &mut fuel).unwrap();

    assert!(gs.unused_binders("判同", 4, &mut fuel).unwrap().is_empty());
    assert_eq!(gs.unused_binders("含闲律", 3, &mut fuel).unwrap(), vec![1]);
}

#[test]
fn source_hygiene_no_std_no_unsafe_no_floats() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let src_dir = manifest_dir.join("src");
    let lib_src = fs::read_to_string(src_dir.join("lib.rs")).unwrap();
    assert!(lib_src.contains("#![no_std]"));
    assert!(lib_src.contains("#![forbid(unsafe_code)]"));

    for entry in fs::read_dir(&src_dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let content = fs::read_to_string(&path).unwrap();
        assert!(
            !content.contains("std::"),
            "{} must not import std::",
            path.display()
        );
        assert!(
            !content.contains("unsafe "),
            "{} must not use unsafe",
            path.display()
        );
        assert!(
            !content.contains("f32") && !content.contains("f64"),
            "{} must not use floating point types",
            path.display()
        );
    }
}

#[test]
fn wire_verdict_maps_reopened_que_honestly() {
    use daoli_wen_dong::{Checked, ItemAt};
    use daoli_wen_ti::{FaceId, ItemIdx, RootId, Wall};

    let dummy_checked = Checked {
        face: FaceId([0u8; 32]),
        root: RootId([0u8; 32]),
        item: ItemIdx(0),
        wall: Wall::YAN,
        stratum: 0,
        held: false,
    };
    let item = ItemAt::new(FaceId([0u8; 32]), ItemIdx(0));

    let ding = GroundedVerdict::GroundedDing {
        checked: dummy_checked,
        used_posits: vec![],
        used_cone: vec![],
        pure_li: false,
    };
    assert_eq!(ding.wire_verdict_pair(), ("DING", "定"));

    let refuted = GroundedVerdict::ReopenedQue {
        inner_checked: dummy_checked,
        failed_items: vec![(
            item,
            ReceiptFailure::RefutedReceipt {
                residual_num: 11,
                residual_den: 10,
                threshold_num: 1,
                threshold_den: 1,
                note: String::from("exceeds"),
            },
        )],
    };
    assert_eq!(refuted.wire_verdict_pair(), ("BEI", "悖"));

    for failure in [
        ReceiptFailure::MissingReceipt,
        ReceiptFailure::StaleReceipt {
            expected_digest: [1u8; 32],
            actual_digest: [2u8; 32],
        },
        ReceiptFailure::UngroundedNonYanWall {
            wall_bits: Wall::YUAN.bits(),
        },
        ReceiptFailure::DomainViolation {
            reason: String::from("oob"),
        },
    ] {
        let reopened = GroundedVerdict::ReopenedQue {
            inner_checked: dummy_checked,
            failed_items: vec![(item, failure)],
        };
        assert_eq!(reopened.wire_verdict_pair(), ("WEI", "未"));
    }

    let wei = GroundedVerdict::Wei {
        missing_indices: vec![1],
        obligation_count: 1,
    };
    assert_eq!(wei.wire_verdict_pair(), ("WEI", "未"));
}

/// Four actions to depth 20 used to ask for about 10^12 stored words.
#[test]
fn genesis_search_is_lazy_and_stops_at_its_budget() {
    // Nothing tells the two states apart: the search must say it stopped, not that it finished.
    // One action keeps this quick: the words are few but long, and length is paid for.
    let same = FiniteTableEnv::new(
        vec!["a"],
        &["s1", "s2"],
        &[],
        &[("s1", "ok"), ("s2", "ok")],
    );
    let mut lib = OperatorLibrary::new();
    lib.banned_prefixes.insert(vec!["z"]);
    let untouched = lib.clone();
    let out = discover_operator(&same, &mut lib, &"s1", &"s2", &[], 100_000, 3);
    assert!(
        matches!(out, Err(GenesisError::SearchBudgetExhausted { explored_words, budget: SEARCH_BUDGET })
            if explored_words > 0),
        "{out:?}"
    );
    assert_eq!(lib, untouched);

    // A short separator is still found however deep the search was allowed to go.
    let split = FiniteTableEnv::new(
        vec!["a", "b", "c", "d"],
        &["s1", "s2", "good", "bad"],
        &[("s1", "c", "good"), ("s2", "c", "bad")],
        &[("s1", "ok"), ("s2", "ok"), ("good", "ok"), ("bad", "alarm")],
    );
    let out = discover_operator(&split, &mut OperatorLibrary::new(), &"s1", &"s2", &[], 20, 3);
    assert!(
        matches!(&out, Ok(GenesisOutcome::Separated { raw_word, .. }) if *raw_word == ["c"]),
        "{out:?}"
    );

    // A replay count nobody can wait for is refused too.
    let out = discover_operator(&split, &mut OperatorLibrary::new(), &"s1", &"s2", &[], 20, u64::MAX);
    assert!(matches!(out, Err(GenesisError::SearchBudgetExhausted { .. })), "{out:?}");
}
