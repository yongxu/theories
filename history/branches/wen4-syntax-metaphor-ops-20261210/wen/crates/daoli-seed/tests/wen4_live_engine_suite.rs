//! Wen 4.0 Integrity Anti-Cheating Suite & Live Engine Verification:
//! - `P-SILENT-WRITE`: static scan of `src/ops/**` + 500 random operator streams fold-replay bit-exactness
//! - `P-FRAME-LEAK`: undeclared root/Zi/channel/isolated-peer/stale-digest write rejection with zero pollution
//! - `P-ZIP-RIPPLE`: 3-level micro->meso->macro green shield early stop vs red leakage + sidechannel tear
//! - `P-ORTHO-DOMAIN`: 20-round random α-permutation 5-state separation (zero story words) + C13/C13b bijection
//! - `F5` BigRat stochastic (`混`, `并` vs `合` `TV = 1/2`, `ratBayesRecover`, supermartingale, lazy cap)
//! - `分` coproduct branching & `覆` covering atlas gluing (`环贯 / 环阻 / 环戾`)
//! - Full 16-file `wen4_corpus/*.wen4` live verification across `Ops 10..15`.

use std::fs;
use std::path::{Path, PathBuf};

use daoli_core::json::{self, Value as V};
use daoli_seed::bigrat::BigRat;
use daoli_seed::canon::{EpistemicVerdict, InfoPolarity, QueSubkind, StateRootSlot, WallTaint};
use daoli_seed::coprod_cover::{
    solve_coproduct_split, solve_cover_site, CoprodArm, CoverGlueStatus, CoverOverlap, CoverPatch,
    CoverSiteInput, OverlapConstraint,
};
use daoli_seed::live_engine::{
    evaluate_open_precond, update_session_text, verify_fold_replay_exact, SeedEngine,
    SessionWorkspace, UpdateOptions,
};
use daoli_seed::metaphor_yu::AnalogyBridge;
use daoli_seed::ops::{propose_delta, GlyphAction};
use daoli_seed::precond::{
    BridgeMorphism, ObjectVal, PrecondEvalCtx, PrecondNode, ScaleCmp, ScaleTerm, YuanStance,
};
use daoli_seed::sealed_slab::{
    sealed_slab::{commit_delta, fold_replay_deltas, SessionSlab},
    ChronicleRecord, CommitReceipt, DeltaChangeAccount, DeltaInfoAccount, DeltaPhiAccount,
    DomainSchema, FrameViolation, MutationAtom, ProposedDelta, RetiredWitnessRecord,
    ScaleLedgerEntry, WindowRecord, WriteFootprint,
};
use daoli_seed::stoch_f5::{
    build_indep_vs_correlated_pair, LazyTensorDist, RatFinDist, RatFinKernel,
};
use daoli_seed::zi_ripple::{CouplingEdgeKind, RippleKind, VerticalTag, ZiId, ZiUnit};

fn crate_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn corpus_dir() -> PathBuf {
    crate_root().join("../../tests/wen4_corpus")
}

fn call_engine(eng: &mut SeedEngine, op: u32, payload: &V) -> V {
    let raw = eng.invoke_op(op, json::stringify(payload).as_bytes());
    let s = std::str::from_utf8(&raw).expect("valid utf8");
    json::parse(s).unwrap_or_else(|e| panic!("invalid json ({e}): {s}"))
}

fn step_ok(slab: &mut SessionSlab, act: &GlyphAction) -> CommitReceipt {
    let p = propose_delta(act, &slab.view());
    commit_delta(slab, &p).expect("commit_delta must succeed")
}

struct XorShift64(u64);
impl XorShift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn usize(&mut self, bound: usize) -> usize {
        (self.next() as usize) % bound
    }
}

// ============================================================================
// Anti-Cheating Probe 1: `P-SILENT-WRITE`
// ============================================================================

#[test]
fn p_silent_write_static_ops_audit_and_500_random_streams_fold_exact() {
    // 1. Static audit of `src/ops/**`, `src/syntax_ops.rs`, and `src/metaphor_yu.rs`:
    // zero `&mut SessionSlab`, zero `unsafe`, zero `Cell`/`RefCell`/`UnsafeCell`.
    let mut scan_paths = Vec::new();
    let ops_dir = crate_root().join("src/ops");
    for entry in fs::read_dir(&ops_dir).expect("read src/ops") {
        let path = entry.expect("dir entry").path();
        if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            scan_paths.push(path);
        }
    }
    scan_paths.push(crate_root().join("src/syntax_ops.rs"));
    scan_paths.push(crate_root().join("src/metaphor_yu.rs"));
    let scanned = scan_paths.len();
    for path in scan_paths {
        let src = fs::read_to_string(&path).expect("read ops file");
        // Strip line comments so documentation mentions don't cause false positives; check code lines strictly.
        let code_only: String = src
            .lines()
            .filter(|l| !l.trim_start().starts_with("//"))
            .collect::<Vec<_>>()
            .join("\n");
        for forbidden in [
            "&mut SessionSlab",
            "unsafe ",
            "unsafe{",
            "static mut",
            "RefCell",
            "UnsafeCell",
            "Cell<",
        ] {
            assert!(
                !code_only.contains(forbidden),
                "P-SILENT-WRITE violation in {:?}: forbidden pattern `{}`",
                path.file_name(),
                forbidden
            );
        }
    }
    assert!(scanned >= 3, "must scan ops + syntax_ops + metaphor_yu");

    // 2. 500 random multi-step operator streams: fold(I_0, Δ_1..Δ_N) == I_N bit-for-bit!
    let mut rng = XorShift64(0x2026_1210_CAFE_BABEu64);
    for stream_idx in 0..500usize {
        let mut slab = SessionSlab::new();
        let steps = 8 + rng.usize(12);
        let mut lin_depth = 0usize;
        let mut next_zi = 1u32;

        // Seed 2 domains & 1 operator so composite L1 steps can fire randomly too
        let d_a = format!("域甲_{}", stream_idx);
        let d_b = format!("域乙_{}", stream_idx);
        let op_n = format!("算_{}", stream_idx);
        let setup = [
            GlyphAction::DeclareDomain {
                glyph: String::from("域"),
                span: (0, 3),
                schema: DomainSchema {
                    name: d_a.clone(),
                    fields: vec![String::from("栏一"), String::from("栏二")],
                    universe_level: Some(1),
                    is_polymorphic: false,
                },
            },
            GlyphAction::DeclareDomain {
                glyph: String::from("域"),
                span: (3, 6),
                schema: DomainSchema {
                    name: d_b.clone(),
                    fields: vec![String::from("栏三")],
                    universe_level: Some(1),
                    is_polymorphic: false,
                },
            },
            GlyphAction::DeclareOperator {
                glyph: String::from("定"),
                span: (6, 9),
                name: op_n.clone(),
                refines_parent: None,
                params: vec![(String::from("客"), d_a.clone())],
                precond_nodes: vec![
                    PrecondNode::DomainSub {
                        slot: String::from("客"),
                        target_domain: d_a.clone(),
                    },
                    PrecondNode::HorizonClosed {
                        slot: String::from("客"),
                        field: String::from("栏二"),
                        window: String::from("窗一"),
                        require_positive: true,
                    },
                ],
                target_field: None,
                body_summary: String::from("随机算子"),
            },
        ];
        for act in &setup {
            let prop = propose_delta(act, &slab.view());
            commit_delta(&mut slab, &prop).expect("setup commit");
        }

        for step in 0..steps {
            let kind = rng.usize(19);
            let span = (step * 3, step * 3 + 3);
            let action = match kind {
                0 => GlyphAction::DeclareObject {
                    glyph: String::from("定"),
                    span,
                    obj: ObjectVal::new(
                        format!("物_{}", step),
                        if rng.usize(2) == 0 {
                            d_a.clone()
                        } else {
                            d_b.clone()
                        },
                    )
                    .with_rat_field("栏一", BigRat::from_i64((rng.usize(20) + 1) as i64))
                    .with_rat_field("栏二", BigRat::from_i64(rng.usize(3) as i64)),
                },
                1 => GlyphAction::ApplyCompositeOp {
                    glyph: op_n.clone(),
                    span,
                    op_name: op_n.clone(),
                    arg_bindings: vec![(String::from("客"), format!("物_{}", step.saturating_sub(1)))],
                },
                2 => GlyphAction::ObserveWindow {
                    glyph: String::from("境"),
                    span,
                    window: WindowRecord {
                        name: format!("窗_{}", step),
                        inner_domain: d_a.clone(),
                        outer_domain: d_b.clone(),
                        blocks: vec![vec![String::from("a")], vec![String::from("b")]],
                        is_closed: rng.usize(2) == 0,
                    },
                    is_refinement: rng.usize(2) == 0,
                    fiber_split_pair: None,
                },
                3 => GlyphAction::ScaleUpdate {
                    glyph: String::from("量"),
                    span,
                    entry: ScaleLedgerEntry {
                        entity: format!("器_{}", step % 3),
                        storage: BigRat::from_i64((rng.usize(50)) as i64),
                        supply: BigRat::from_i64(3),
                        drain: BigRat::from_i64(2),
                        floor: BigRat::from_i64(5),
                        within_bound: rng.usize(3) != 0,
                    },
                },
                4 => {
                    let zid = ZiId(next_zi);
                    next_zi += 1;
                    GlyphAction::RegisterZi {
                        glyph: String::from("子"),
                        span,
                        unit: ZiUnit::new(zid, format!("子_{}", zid.0), None),
                    }
                }
                5 if next_zi > 1 => {
                    let target = ZiId(1 + (rng.usize((next_zi - 1) as usize) as u32));
                    GlyphAction::MutateZiChannel {
                        glyph: String::from("动"),
                        span,
                        zi_id: target,
                        channel: String::from("主道"),
                        new_reserve: Some(BigRat::from_i64((rng.usize(15) as i64) - 2)),
                        new_supply: None,
                        new_drain: None,
                        new_macro_fiber: None,
                        closed_in_parent_window: Some(true),
                        closure_biyun: None,
                        holonomy_twist_free: None,
                        inter_yun_fate_mismatch: None,
                        alive: None,
                        is_surgical: rng.usize(2) == 0,
                    }
                }
                6 => GlyphAction::StratifiedQuote {
                    glyph: String::from("述"),
                    span,
                    meta_stratum: 2,
                    quoted_stratum: (rng.usize(3)) as u32,
                    quoted_text: format!("句_{}", step),
                },
                7 => {
                    if lin_depth == 0 || rng.usize(2) == 0 {
                        lin_depth += 1;
                        GlyphAction::LinSandbox {
                            glyph: String::from("临"),
                            span,
                            enter: true,
                        }
                    } else {
                        lin_depth -= 1;
                        GlyphAction::LinSandbox {
                            glyph: String::from("退临"),
                            span,
                            enter: false,
                        }
                    }
                }
                8 => GlyphAction::RetireWitness {
                    glyph: String::from("退"),
                    span,
                    record: RetiredWitnessRecord {
                        witness_id: format!("证_{}", step),
                        epoch: format!("纪_{}", step),
                        reason: String::from("时序退场"),
                    },
                },
                9 => {
                    let half = BigRat::from_decimal_or_frac("1/2").unwrap();
                    let d = RatFinDist::new(
                        vec![String::from("左"), String::from("右")],
                        vec![half.clone(), half],
                    )
                    .unwrap();
                    GlyphAction::StochRecord {
                        glyph: String::from("混"),
                        span,
                        dist_id: format!("分_{}", step),
                        dist: d,
                        independence: None,
                        polarity: InfoPolarity::CoarsenForget,
                    }
                }
                10 => GlyphAction::SyntaxSuoTranspose {
                    glyph: String::from("所"),
                    span,
                    alias_name: format!("所像_{}", step),
                    morphism_name: format!("映_{}", step),
                    target_domain: d_b.clone(),
                },
                11 => GlyphAction::SyntaxZheCondense {
                    glyph: String::from("者"),
                    span,
                    pred_name: op_n.clone(),
                    carrier_domain: d_a.clone(),
                    witness_label: format!("物_{}", step.saturating_sub(1)),
                    cond_summary: String::from("随机凝缩"),
                },
                12 => GlyphAction::SyntaxShiCausativeLift {
                    glyph: String::from("使"),
                    span,
                    bindings: vec![(
                        format!("焦_{}", step),
                        d_a.clone(),
                        rng.usize(2) == 0,
                    )],
                    surgical_target: Some((format!("施子_{}", step % 3), String::from("施道"))),
                },
                13 => GlyphAction::SyntaxYuAnchor {
                    glyph: String::from("于"),
                    span,
                    domain_opt: Some(if rng.usize(2) == 0 {
                        d_a.clone()
                    } else {
                        d_b.clone()
                    }),
                    horizon_opt: None,
                },
                14 => GlyphAction::SyntaxQiResolve {
                    glyph: String::from("其"),
                    span,
                    domain_hint: None,
                    required_field: Some(String::from("栏一")),
                    claim_id: format!("其_{}", step),
                },
                15 => GlyphAction::RegisterDimSet {
                    glyph: String::from("域"),
                    span,
                    name: format!("维集_{}", step),
                    domain: d_a.clone(),
                    dims: [String::from("维甲"), String::from("维乙")]
                        .into_iter()
                        .collect(),
                },
                16 => GlyphAction::DeclareAnalogy {
                    glyph: String::from("喻"),
                    span,
                    bridge: AnalogyBridge::new(
                        format!("喻_{}", step % 2),
                        d_a.clone(),
                        d_b.clone(),
                        [String::from("维甲")].into_iter().collect(),
                        [String::from("维丙")].into_iter().collect(),
                    ),
                },
                17 => GlyphAction::AuditAnalogyDim {
                    glyph: String::from("喻"),
                    span,
                    bridge_name: String::from("喻_0"),
                    dimension: match rng.usize(3) {
                        0 => String::from("维甲"),
                        1 => String::from("维丙"),
                        _ => String::from("维未"),
                    },
                },
                _ => GlyphAction::WallEvent {
                    glyph: String::from("验"),
                    span,
                    added_taint: WallTaint::s2(),
                    discharge_eff: false,
                    error_code: None,
                    verdict: EpistemicVerdict::Bi,
                    yuan_stance: None,
                    chronicle: Some(ChronicleRecord {
                        epoch: format!("纪_{}", step),
                        source: String::from("验录"),
                        text: format!("录_{}", step),
                        wall: WallTaint::s2(),
                    }),
                },
            };

            let prop = propose_delta(&action, &slab.view());
            commit_delta(&mut slab, &prop).expect("commit random step");
        }

        let live_roots = slab.view().roots();
        let folded_roots =
            fold_replay_deltas(slab.view().frames()).expect("fold replay must succeed");
        assert_eq!(
            folded_roots, live_roots,
            "P-SILENT-WRITE fold mismatch on stream {}",
            stream_idx
        );
    }
}

// ============================================================================
// Anti-Cheating Probe 2: `P-FRAME-LEAK`
// ============================================================================

#[test]
fn p_frame_leak_rejects_undeclared_writes_with_zero_pollution() {
    let mut slab = SessionSlab::new();
    // Register two mutually isolated Zi units: ZiId(1) and ZiId(2)
    let mut u1 = ZiUnit::new(ZiId(1), "子甲", None);
    u1.isolated_peers.insert(ZiId(2));
    u1.channels.insert(String::from("道甲"));
    let mut u2 = ZiUnit::new(ZiId(2), "子乙", None);
    u2.isolated_peers.insert(ZiId(1));
    u2.channels.insert(String::from("道乙"));

    for u in [u1, u2] {
        let act = GlyphAction::RegisterZi {
            glyph: String::from("子"),
            span: (0, 3),
            unit: u,
        };
        let p = propose_delta(&act, &slab.view());
        commit_delta(&mut slab, &p).expect("register zi");
    }

    let snapshot_roots = slab.view().roots();
    let snapshot_world = slab.view().world().clone();
    let snapshot_len = slab.view().frames().len();

    // Attack 1: Declare footprint ONLY `EnvRoot`, sneak mutation targeting `ScaleRoot`!
    let evil_root_leak = ProposedDelta {
        glyph: String::from("伪"),
        utf8_span: (0, 3),
        operator_kind: String::from("EvilFakeOp"),
        dao_anchor: String::from("Test"),
        pre_digest64: snapshot_roots.state_digest64,
        polarity: InfoPolarity::ShockConflict,
        verdict: EpistemicVerdict::Ding,
        footprint: WriteFootprint::empty().with_root(StateRootSlot::EnvRoot),
        mutations: vec![MutationAtom::UpdateScale(ScaleLedgerEntry {
            entity: String::from("暗改器"),
            storage: BigRat::from_i64(999),
            supply: BigRat::zero(),
            drain: BigRat::zero(),
            floor: BigRat::zero(),
            within_bound: true,
        })],
        delta_phi: DeltaPhiAccount::default(),
        delta_info: DeltaInfoAccount::default(),
        delta_change: DeltaChangeAccount::default(),
        unfold_rank: 0,
        zoom_micro_proposals: Vec::new(),
    };
    assert_eq!(
        commit_delta(&mut slab, &evil_root_leak),
        Err(FrameViolation::UndeclaredRootWrite {
            slot: StateRootSlot::ScaleRoot
        })
    );
    assert_eq!(slab.view().roots(), snapshot_roots);
    assert_eq!(slab.view().frames().len(), snapshot_len);
    assert_eq!(slab.view().world(), &snapshot_world);

    // Attack 2: Declare footprint `CausalRoot` + `ZiId(1)`, sneak mutation on `ZiId(2)`!
    let evil_zi_leak = ProposedDelta {
        footprint: WriteFootprint::empty()
            .with_root(StateRootSlot::CausalRoot)
            .with_channel(ZiId(1), "道甲"),
        mutations: vec![MutationAtom::MutateZi {
            zi_id: ZiId(2),
            channel: String::from("道乙"),
            new_reserve: Some(BigRat::zero()),
            new_supply: None,
            new_drain: None,
            new_macro_fiber: None,
            closed_in_parent_window: None,
            closure_biyun: None,
            holonomy_twist_free: None,
            inter_yun_fate_mismatch: None,
            alive: None,
        }],
        ..evil_root_leak.clone()
    };
    assert_eq!(
        commit_delta(&mut slab, &evil_zi_leak),
        Err(FrameViolation::UndeclaredZiWrite { zi: ZiId(2) })
    );
    assert_eq!(slab.view().roots(), snapshot_roots);
    assert_eq!(slab.view().world(), &snapshot_world);

    // Attack 3: Declare `ZiId(1):道甲`, sneak write on undeclared channel `ZiId(1):暗道`!
    let evil_chan_leak = ProposedDelta {
        footprint: WriteFootprint::empty()
            .with_root(StateRootSlot::CausalRoot)
            .with_channel(ZiId(1), "道甲"),
        mutations: vec![MutationAtom::MutateZi {
            zi_id: ZiId(1),
            channel: String::from("暗道"),
            new_reserve: Some(BigRat::from_i64(1)),
            new_supply: None,
            new_drain: None,
            new_macro_fiber: None,
            closed_in_parent_window: None,
            closure_biyun: None,
            holonomy_twist_free: None,
            inter_yun_fate_mismatch: None,
            alive: None,
        }],
        ..evil_root_leak.clone()
    };
    assert_eq!(
        commit_delta(&mut slab, &evil_chan_leak),
        Err(FrameViolation::UndeclaredChannelWrite {
            zi: ZiId(1),
            channel: String::from("暗道"),
        })
    );
    assert_eq!(slab.view().roots(), snapshot_roots);
    assert_eq!(slab.view().world(), &snapshot_world);

    // Attack 4: Attempt to simultaneously touch mutually isolated peers `ZiId(1)` and `ZiId(2)`!
    let evil_iso_breach = ProposedDelta {
        footprint: WriteFootprint::empty()
            .with_root(StateRootSlot::CausalRoot)
            .with_channel(ZiId(1), "道甲")
            .with_channel(ZiId(2), "道乙"),
        mutations: vec![MutationAtom::MutateZi {
            zi_id: ZiId(2),
            channel: String::from("道乙"),
            new_reserve: Some(BigRat::from_i64(1)),
            new_supply: None,
            new_drain: None,
            new_macro_fiber: None,
            closed_in_parent_window: None,
            closure_biyun: None,
            holonomy_twist_free: None,
            inter_yun_fate_mismatch: None,
            alive: None,
        }],
        ..evil_root_leak.clone()
    };
    assert_eq!(
        commit_delta(&mut slab, &evil_iso_breach),
        Err(FrameViolation::IsolatedPeerTouched { peer: ZiId(2) })
    );
    assert_eq!(slab.view().roots(), snapshot_roots);
    assert_eq!(slab.view().world(), &snapshot_world);

    // Attack 5: Stale pre_digest64 rejected cleanly!
    let evil_stale = ProposedDelta {
        pre_digest64: snapshot_roots.state_digest64 ^ 0xDEAD_BEEF,
        mutations: Vec::new(),
        ..evil_root_leak
    };
    assert!(matches!(
        commit_delta(&mut slab, &evil_stale),
        Err(FrameViolation::StalePreDigest { .. })
    ));
    assert_eq!(slab.view().roots(), snapshot_roots);
    assert_eq!(slab.view().world(), &snapshot_world);
}

// ============================================================================
// Anti-Cheating Probe 3: `P-ZIP-RIPPLE`
// ============================================================================

#[test]
fn p_zip_ripple_vertical_shield_vs_leakage_and_horizontal_sidechannel() {
    let mut slab = SessionSlab::new();
    // Build 3-level nested chain: 微子(3) -> 中子(2) -> 母子(1), plus isolated peer 孤邻(4) & pooled peer 池邻(5)
    let macro_zi = ZiUnit::new(ZiId(1), "母子", None);
    let meso_zi = ZiUnit::new(ZiId(2), "中子", Some(ZiId(1)));
    let mut micro_zi = ZiUnit::new(ZiId(3), "微子", Some(ZiId(2)));
    micro_zi.macro_fiber_class = 7;
    micro_zi.isolated_peers.insert(ZiId(4));
    micro_zi.coupled_peers.push((
        ZiId(5),
        CouplingEdgeKind::SharedAmbientPool {
            pool_name: String::from("共池"),
            pool_supply: BigRat::from_i64(4),
        },
    ));
    let iso_peer = ZiUnit::new(ZiId(4), "孤邻子", None);
    let mut pool_peer = ZiUnit::new(ZiId(5), "池邻子", None);
    pool_peer.drain = BigRat::from_i64(3);

    for u in [macro_zi, meso_zi, micro_zi, iso_peer, pool_peer] {
        let act = GlyphAction::RegisterZi {
            glyph: String::from("子"),
            span: (0, 3),
            unit: u,
        };
        let p = propose_delta(&act, &slab.view());
        commit_delta(&mut slab, &p).expect("register zi");
    }

    // 1. Dynamic oscillation inside closed macro fiber #7 -> GREEN shield O(1) early stop at 中子 (母子 untouched!)
    let osc_act = GlyphAction::MutateZiChannel {
        glyph: String::from("动"),
        span: (3, 6),
        zi_id: ZiId(3),
        channel: String::from("内振道"),
        new_reserve: Some(BigRat::from_i64(8)), // still >= floor(0)
        new_supply: None,
        new_drain: Some(BigRat::from_i64(1)), // 1 + 3 <= 4 (pool safe)
        new_macro_fiber: Some(7),             // same macro fiber class!
        closed_in_parent_window: Some(true),
        closure_biyun: Some(true),
        holonomy_twist_free: Some(true),
        inter_yun_fate_mismatch: Some(false),
        alive: Some(true),
        is_surgical: false,
    };
    let osc_rec = step_ok(&mut slab, &osc_act);
    let r1 = &osc_rec.delta.delta_zi;
    assert_eq!(r1.vertical_chain.len(), 1, "must early-stop at parent 中子: {r1:?}");
    assert_eq!(r1.vertical_chain[0].ancestor_zi, ZiId(2));
    assert_eq!(
        r1.vertical_chain[0].tag,
        VerticalTag::DynamicOscillationShielded
    );
    assert_eq!(r1.vertical_chain[0].tag.color(), "green");
    assert!(r1.vertical_chain[0].early_stopped);
    assert!(!r1.has_red_leakage());
    assert!(r1
        .shielded_peers
        .iter()
        .any(|p| p.peer_id == ZiId(4) && p.frame_digest_unchanged));

    // 2. Covert drain breaching floor (`reserve = -5 < 0`) + shared pool overload (`drain 3 + 3 > 4`)
    // -> RED `INTRA_YUN_LEAKAGE` climbs BOTH 中子(2) AND 母子(1), AND horizontal `TEAR_AMBIENT_SIDECHANNEL`!
    let leak_act = GlyphAction::MutateZiChannel {
        glyph: String::from("施"),
        span: (6, 9),
        zi_id: ZiId(3),
        channel: String::from("暗耗道"),
        new_reserve: Some(BigRat::from_i64(-5)),
        new_supply: Some(BigRat::zero()),
        new_drain: Some(BigRat::from_i64(3)), // 3 + 3 = 6 > pool_supply(4)
        new_macro_fiber: None,
        closed_in_parent_window: Some(false),
        closure_biyun: Some(false),
        holonomy_twist_free: None,
        inter_yun_fate_mismatch: Some(false),
        alive: Some(true),
        is_surgical: true,
    };
    let leak_rec = step_ok(&mut slab, &leak_act);
    let r2 = &leak_rec.delta.delta_zi;
    assert_eq!(r2.vertical_chain.len(), 2, "must penetrate both 中子 and 母子: {r2:?}");
    assert_eq!(r2.vertical_chain[0].ancestor_zi, ZiId(2));
    assert_eq!(r2.vertical_chain[1].ancestor_zi, ZiId(1));
    assert!(r2
        .vertical_chain
        .iter()
        .all(|v| v.tag == VerticalTag::IntraYunLeakage && v.tag.color() == "red" && !v.early_stopped));
    assert!(r2.has_red_leakage());
    assert!(r2
        .rippled_peers
        .iter()
        .any(|p| p.peer_id == ZiId(5) && p.kind == RippleKind::TearAmbientSidechannel));

    // 3. Inter-yun aggregation leakage (`跨蕴合透`) when micro stays healthy yet coarse merge mixes fates!
    let inter_act = GlyphAction::MutateZiChannel {
        glyph: String::from("境"),
        span: (9, 12),
        zi_id: ZiId(3),
        channel: String::from("合纤道"),
        new_reserve: Some(BigRat::from_i64(10)),
        new_supply: Some(BigRat::from_i64(2)),
        new_drain: Some(BigRat::from_i64(1)),
        new_macro_fiber: Some(7),
        closed_in_parent_window: Some(true),
        closure_biyun: Some(true),
        holonomy_twist_free: Some(true),
        inter_yun_fate_mismatch: Some(true),
        alive: Some(true),
        is_surgical: false,
    };
    let inter_rec = step_ok(&mut slab, &inter_act);
    let r3 = &inter_rec.delta.delta_zi;
    assert_eq!(r3.vertical_chain.len(), 2);
    assert!(r3
        .vertical_chain
        .iter()
        .all(|v| v.tag == VerticalTag::InterYunAggregationLeakage && v.tag.color() == "red"));
}

// ============================================================================
// Anti-Cheating Probe 4: `P-ORTHO-DOMAIN` (20-round α-permutation + C13/C13b)
// ============================================================================

#[test]
fn p_ortho_domain_20_rounds_alpha_permutation_zero_story_words() {
    let pool = [
        "庚元", "辛元", "壬元", "癸元", "子元", "丑元", "寅元", "卯元", "辰元", "巳元", "午元",
        "未元", "申元", "酉元", "戌元", "亥元", "壹号", "贰号", "叁号", "肆号", "伍号", "陆号",
        "柒号", "捌号", "玖号", "拾号",
    ];
    let mut rng = XorShift64(0x9E37_79B9_7F4A_7C15u64);

    for round in 0..20usize {
        // Fisher-Yates shuffle on fresh abstract symbols (ZERO story words!)
        let mut syms: Vec<String> = pool.iter().map(|s| format!("{}_{}", s, round)).collect();
        for i in (1..syms.len()).rev() {
            let j = rng.usize(i + 1);
            syms.swap(i, j);
        }
        let dom_a = &syms[0];
        let dom_b = &syms[1];
        let dom_c = &syms[2];
        let f_scale = &syms[3];
        let f_rigid = &syms[4];
        let f_temp = &syms[5];
        let f_cap = &syms[6];
        let f_tol = &syms[7];
        let op_coarse = &syms[8];
        let op_fine = &syms[9];
        let op_finest = &syms[10];
        let slot_sub = &syms[11];
        let slot_obj = &syms[12];
        let subj = &syms[13];
        let o_ok = &syms[14];
        let o_missing = &syms[15];
        let o_huge = &syms[16];
        let o_ortho = &syms[17];
        let o_yuan = &syms[18];
        let o_hot = &syms[19];
        let med_name = &syms[20];
        let br_name = &syms[21];
        let o_med_out = &syms[22];
        let o_br_out = &syms[23];

        let mut slab = SessionSlab::new();
        let setup_actions = vec![
            GlyphAction::DeclareDomain {
                glyph: String::from("域"),
                span: (0, 1),
                schema: DomainSchema {
                    name: dom_a.clone(),
                    fields: vec![f_scale.clone(), f_rigid.clone(), f_temp.clone()],
                    universe_level: Some(1),
                    is_polymorphic: false,
                },
            },
            GlyphAction::DeclareDomain {
                glyph: String::from("域"),
                span: (1, 2),
                schema: DomainSchema {
                    name: dom_b.clone(),
                    fields: vec![String::from("内栏")],
                    universe_level: Some(1),
                    is_polymorphic: false,
                },
            },
            GlyphAction::DeclareDomain {
                glyph: String::from("域"),
                span: (2, 3),
                schema: DomainSchema {
                    name: dom_c.clone(),
                    fields: vec![f_cap.clone(), f_tol.clone()],
                    universe_level: Some(1),
                    is_polymorphic: false,
                },
            },
            GlyphAction::DeclareBridge {
                glyph: String::from("映"),
                span: (3, 4),
                bridge: BridgeMorphism {
                    name: med_name.clone(),
                    src_domain: dom_a.clone(),
                    dst_domain: dom_a.clone(),
                    mediator_domain: None,
                    mediator_field: Some((f_rigid.clone(), BigRat::from_i64(5))),
                },
            },
            GlyphAction::DeclareBridge {
                glyph: String::from("映"),
                span: (4, 5),
                bridge: BridgeMorphism {
                    name: br_name.clone(),
                    src_domain: dom_b.clone(),
                    dst_domain: dom_a.clone(),
                    mediator_domain: None,
                    mediator_field: Some((f_rigid.clone(), BigRat::from_i64(3))),
                },
            },
            GlyphAction::DeclareOperator {
                glyph: String::from("定"),
                span: (5, 6),
                name: op_coarse.clone(),
                refines_parent: None,
                params: vec![
                    (slot_sub.clone(), dom_c.clone()),
                    (slot_obj.clone(), dom_a.clone()),
                ],
                precond_nodes: vec![
                    PrecondNode::DomainSub {
                        slot: slot_sub.clone(),
                        target_domain: dom_c.clone(),
                    },
                    PrecondNode::DomainSub {
                        slot: slot_obj.clone(),
                        target_domain: dom_a.clone(),
                    },
                    PrecondNode::ScaleLeq {
                        lhs: ScaleTerm::Field {
                            slot: slot_obj.clone(),
                            field: f_scale.clone(),
                        },
                        cmp: ScaleCmp::Leq,
                        rhs: ScaleTerm::Field {
                            slot: slot_sub.clone(),
                            field: f_cap.clone(),
                        },
                    },
                    PrecondNode::YuanPermitted {
                        stance_id: String::new(),
                        subject_slot: slot_sub.clone(),
                        target_slot: slot_obj.clone(),
                    },
                ],
                target_field: None,
                body_summary: String::from("粗算"),
            },
            GlyphAction::DeclareOperator {
                glyph: String::from("细化"),
                span: (6, 7),
                name: op_fine.clone(),
                refines_parent: Some(op_coarse.clone()),
                params: vec![
                    (slot_sub.clone(), dom_c.clone()),
                    (slot_obj.clone(), dom_a.clone()),
                ],
                precond_nodes: vec![PrecondNode::HorizonClosed {
                    slot: slot_obj.clone(),
                    field: f_rigid.clone(),
                    window: String::from("当前窗"),
                    require_positive: true,
                }],
                target_field: None,
                body_summary: String::from("细算"),
            },
            // Register subject & 6 test objects with explicit exact BigRat valuations
            GlyphAction::DeclareObject {
                glyph: String::from("定"),
                span: (7, 8),
                obj: ObjectVal::new(subj.clone(), dom_c.clone())
                    .with_rat_field(f_cap.clone(), BigRat::from_i64(10))
                    .with_rat_field(f_tol.clone(), BigRat::from_i64(50)),
            },
            GlyphAction::DeclareObject {
                glyph: String::from("定"),
                span: (8, 9),
                obj: ObjectVal::new(o_ok.clone(), dom_a.clone())
                    .with_rat_field(f_scale.clone(), BigRat::from_i64(1))
                    .with_rat_field(f_rigid.clone(), BigRat::from_i64(5))
                    .with_rat_field(f_temp.clone(), BigRat::from_i64(20)),
            },
            GlyphAction::DeclareObject {
                glyph: String::from("定"),
                span: (9, 10),
                obj: ObjectVal::new(o_missing.clone(), dom_a.clone())
                    .with_rat_field(f_scale.clone(), BigRat::from_i64(2))
                    .with_missing_field(f_rigid.clone())
                    .with_rat_field(f_temp.clone(), BigRat::from_i64(20)),
            },
            GlyphAction::DeclareObject {
                glyph: String::from("定"),
                span: (10, 11),
                obj: ObjectVal::new(o_huge.clone(), dom_a.clone())
                    .with_rat_field(f_scale.clone(), BigRat::from_i64(10_000))
                    .with_rat_field(f_rigid.clone(), BigRat::from_i64(100))
                    .with_rat_field(f_temp.clone(), BigRat::from_i64(20)),
            },
            GlyphAction::DeclareObject {
                glyph: String::from("定"),
                span: (11, 12),
                obj: ObjectVal::new(o_ortho.clone(), dom_b.clone()),
            },
            GlyphAction::DeclareObject {
                glyph: String::from("定"),
                span: (12, 13),
                obj: ObjectVal::new(o_yuan.clone(), dom_a.clone())
                    .with_rat_field(f_scale.clone(), BigRat::from_i64(1))
                    .with_rat_field(f_rigid.clone(), BigRat::from_i64(5))
                    .with_rat_field(f_temp.clone(), BigRat::from_i64(20)),
            },
            GlyphAction::DeclareObject {
                glyph: String::from("定"),
                span: (13, 14),
                obj: ObjectVal::new(o_hot.clone(), dom_a.clone())
                    .with_rat_field(f_scale.clone(), BigRat::from_i64(1))
                    .with_rat_field(f_rigid.clone(), BigRat::from_i64(5))
                    .with_rat_field(f_temp.clone(), BigRat::from_i64(95)),
            },
            GlyphAction::WallEvent {
                glyph: String::from("愿"),
                span: (14, 15),
                added_taint: WallTaint::s3(),
                discharge_eff: false,
                error_code: None,
                verdict: EpistemicVerdict::Ding,
                yuan_stance: Some(YuanStance {
                    stance_id: format!("愿_{}", round),
                    text: String::from("未许不得动用"),
                    forbidden_targets: [o_yuan.clone()].into_iter().collect(),
                }),
                chronicle: None,
            },
        ];
        for act in &setup_actions {
            let p = propose_delta(act, &slab.view());
            commit_delta(&mut slab, &p).expect("setup commit");
        }

        // Verify anti-monotonic refinement (`op_fine` refines `op_coarse`)
        let f_coarse = slab.view().world().operators[op_coarse].precond_fiber;
        let f_fine = slab.view().world().operators[op_fine].precond_fiber;
        assert!(slab.view().precond_dag().is_refinement_of(f_fine, f_coarse));
        assert!(!slab.view().precond_dag().is_refinement_of(f_coarse, f_fine));

        // State 1: Compatible -> `定` + verified ZoomSpan L1->L0
        let r_ok = step_ok(
            &mut slab,
            &GlyphAction::ApplyCompositeOp {
                glyph: op_fine.clone(),
                span: (20, 21),
                op_name: op_fine.clone(),
                arg_bindings: vec![
                    (slot_sub.clone(), subj.clone()),
                    (slot_obj.clone(), o_ok.clone()),
                ],
            },
        );
        let o1 = r_ok.delta.delta_phi.precond_outcome.as_ref().unwrap();
        assert_eq!(o1.five_state_label(), "定");
        assert!(r_ok.delta.zoom_span.as_ref().unwrap().zoom_commutes_verified);

        // State 2: Missing closure mediator -> `缺 [MISSING_CLOSURE_MEDIATOR]` -> apply mediator -> `定`
        let r_miss = step_ok(
            &mut slab,
            &GlyphAction::ApplyCompositeOp {
                glyph: op_fine.clone(),
                span: (21, 22),
                op_name: op_fine.clone(),
                arg_bindings: vec![
                    (slot_sub.clone(), subj.clone()),
                    (slot_obj.clone(), o_missing.clone()),
                ],
            },
        );
        let o2 = r_miss.delta.delta_phi.precond_outcome.as_ref().unwrap();
        assert_eq!(o2.physical_verdict, EpistemicVerdict::Que);
        assert_eq!(o2.que_subkind, Some(QueSubkind::FiberSplit));
        assert_eq!(
            o2.diagnostic_code.as_deref(),
            Some("MISSING_CLOSURE_MEDIATOR")
        );
        assert!(o2
            .missing_mediator
            .as_ref()
            .unwrap()
            .available_mediators
            .contains(med_name));

        step_ok(
            &mut slab,
            &GlyphAction::ApplyBridge {
                glyph: String::from("映"),
                span: (22, 23),
                dst_name: o_med_out.clone(),
                bridge_name: med_name.clone(),
                src_name: o_missing.clone(),
            },
        );
        let r_med_ok = step_ok(
            &mut slab,
            &GlyphAction::ApplyCompositeOp {
                glyph: op_fine.clone(),
                span: (23, 24),
                op_name: op_fine.clone(),
                arg_bindings: vec![
                    (slot_sub.clone(), subj.clone()),
                    (slot_obj.clone(), o_med_out.clone()),
                ],
            },
        );
        assert_eq!(
            r_med_ok
                .delta
                .delta_phi
                .precond_outcome
                .as_ref()
                .unwrap()
                .five_state_label(),
            "定"
        );

        // State 3: Same domain scale overflow -> `逾` with exact BigRat deficit `-9990`
        let r_yu = step_ok(
            &mut slab,
            &GlyphAction::ApplyCompositeOp {
                glyph: op_fine.clone(),
                span: (24, 25),
                op_name: op_fine.clone(),
                arg_bindings: vec![
                    (slot_sub.clone(), subj.clone()),
                    (slot_obj.clone(), o_huge.clone()),
                ],
            },
        );
        let o3 = r_yu.delta.delta_phi.precond_outcome.as_ref().unwrap();
        assert_eq!(o3.physical_verdict, EpistemicVerdict::Yu);
        assert_eq!(o3.scale_deficit.as_ref().unwrap().deficit.to_display(), "-9990");

        // State 4: Orthogonal domain -> `悖 [ORTHOGONAL_DOMAIN_EMPTY]` -> explicit `映` bridge -> `定` + `▼`
        let r_bei = step_ok(
            &mut slab,
            &GlyphAction::ApplyCompositeOp {
                glyph: op_fine.clone(),
                span: (25, 26),
                op_name: op_fine.clone(),
                arg_bindings: vec![
                    (slot_sub.clone(), subj.clone()),
                    (slot_obj.clone(), o_ortho.clone()),
                ],
            },
        );
        let o4 = r_bei.delta.delta_phi.precond_outcome.as_ref().unwrap();
        assert_eq!(o4.physical_verdict, EpistemicVerdict::Bei);
        assert_eq!(
            o4.diagnostic_code.as_deref(),
            Some("ORTHOGONAL_DOMAIN_EMPTY")
        );
        assert!(o4
            .ortho_conflict
            .as_ref()
            .unwrap()
            .available_bridges
            .contains(br_name));

        step_ok(
            &mut slab,
            &GlyphAction::ApplyBridge {
                glyph: String::from("映"),
                span: (26, 27),
                dst_name: o_br_out.clone(),
                bridge_name: br_name.clone(),
                src_name: o_ortho.clone(),
            },
        );
        let r_br_ok = step_ok(
            &mut slab,
            &GlyphAction::ApplyCompositeOp {
                glyph: op_fine.clone(),
                span: (27, 28),
                op_name: op_fine.clone(),
                arg_bindings: vec![
                    (slot_sub.clone(), subj.clone()),
                    (slot_obj.clone(), o_br_out.clone()),
                ],
            },
        );
        assert_eq!(r_br_ok.delta.verdict, EpistemicVerdict::Ding);
        assert_eq!(r_br_ok.delta.polarity, InfoPolarity::CoarsenForget); // ▼ projection coarsening!

        // State 5: Physically feasible AND `S3` stance violated -> `物理定∧愿警` (`独 ⊭ 义`)
        let r_yuan = step_ok(
            &mut slab,
            &GlyphAction::ApplyCompositeOp {
                glyph: op_fine.clone(),
                span: (28, 29),
                op_name: op_fine.clone(),
                arg_bindings: vec![
                    (slot_sub.clone(), subj.clone()),
                    (slot_obj.clone(), o_yuan.clone()),
                ],
            },
        );
        let o5 = r_yuan.delta.delta_phi.precond_outcome.as_ref().unwrap();
        assert_eq!(o5.physical_verdict, EpistemicVerdict::Ding);
        assert!(o5.yuan_s3_alert.is_some());
        assert_eq!(o5.five_state_label(), "物理定∧愿警");

        // Dynamic `探蕴` leaf growth without mutating L0: `op_fine` ~> `op_finest` adds `f_temp <= f_tol`!
        let r_grow = step_ok(
            &mut slab,
            &GlyphAction::TanYunGrowLeaf {
                glyph: String::from("探蕴"),
                span: (29, 30),
                coarse_op: op_fine.clone(),
                refined_op: op_finest.clone(),
                added_node: PrecondNode::ScaleLeq {
                    lhs: ScaleTerm::Field {
                        slot: slot_obj.clone(),
                        field: f_temp.clone(),
                    },
                    cmp: ScaleCmp::Leq,
                    rhs: ScaleTerm::Field {
                        slot: slot_sub.clone(),
                        field: f_tol.clone(),
                    },
                },
            },
        );
        assert!(r_grow.delta.delta_phi.tan_yun_grown_leaf.is_some());
        let f_finest = slab.view().world().operators[op_finest].precond_fiber;
        assert!(slab.view().precond_dag().is_refinement_of(f_finest, f_fine));
        assert!(slab.view().precond_dag().is_refinement_of(f_finest, f_coarse));

        // Hot object (`95 > 50`) passes coarse `op_fine` yet fails grown `op_finest` with deficit `-45`!
        let mut ctx_hot = PrecondEvalCtx::default();
        ctx_hot.objects.insert(
            slot_sub.clone(),
            slab.view().world().objects[subj].clone(),
        );
        ctx_hot.objects.insert(
            slot_obj.clone(),
            slab.view().world().objects[o_hot].clone(),
        );
        assert_eq!(
            evaluate_open_precond(&slab, f_fine, &ctx_hot).physical_verdict,
            EpistemicVerdict::Ding
        );
        let out_hot_finest = evaluate_open_precond(&slab, f_finest, &ctx_hot);
        assert_eq!(out_hot_finest.physical_verdict, EpistemicVerdict::Yu);
        assert_eq!(
            out_hot_finest.scale_deficit.as_ref().unwrap().deficit.to_display(),
            "-45"
        );
    }
}

#[test]
fn p_ortho_domain_corpus_13_and_13b_and_20_text_alpha_permutations() {
    let c13 = fs::read_to_string(corpus_dir().join("13_open_precond_na_five_states.wen4"))
        .expect("read C13");
    let c13b = fs::read_to_string(corpus_dir().join("13b_open_precond_alpha_isomorph.wen4"))
        .expect("read C13b");

    let mut eng = SeedEngine::new();
    let r13 = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("c13")), ("text", V::String(c13))]),
    );
    let r13b = call_engine(
        &mut eng,
        10,
        &V::object(&[
            ("session_id", V::from("c13b")),
            ("text", V::String(c13b.clone())),
        ]),
    );

    let extract_sig = |res: &V| -> Vec<(String, String)> {
        res.list("precond_verdicts")
            .iter()
            .map(|p| {
                (
                    p.str("five_state_label").unwrap_or("").to_string(),
                    p.get("outcome")
                        .and_then(|o| o.str("diagnostic_code"))
                        .unwrap_or("")
                        .to_string(),
                )
            })
            .collect()
    };

    let expected = vec![
        (String::from("定"), String::new()),
        (String::from("缺"), String::from("MISSING_CLOSURE_MEDIATOR")),
        (String::from("定"), String::new()),
        (String::from("逾"), String::from("SCALE_BOUND_EXCEEDED")),
        (String::from("悖"), String::from("ORTHOGONAL_DOMAIN_EMPTY")),
        (String::from("定"), String::new()),
        (String::from("物理定∧愿警"), String::new()),
    ];

    assert_eq!(extract_sig(&r13), expected, "C13 5-state mismatch: {r13:?}");
    assert_eq!(extract_sig(&r13b), expected, "C13b 5-state mismatch: {r13b:?}");

    // 20 additional random α-permuted text copies of C13b!
    let base_syms = [
        "甲域", "乙域", "丙域", "甲栏", "乙栏", "丙栏", "丁栏", "戊栏", "己栏", "庚栏", "辛栏",
        "严细算", "粗算", "细算", "主体一", "例一", "例二", "例三", "例四", "例五", "中介器",
        "转载体", "补介映", "跨域映", "介果", "跨果",
    ];
    let alpha_words = [
        "辰宇", "巳宇", "午宇", "未项", "申项", "酉项", "戌项", "亥项", "子项", "丑项", "寅项",
        "卯法三", "卯法一", "卯法二", "乾体", "样本甲", "样本乙", "样本丙", "样本丁", "样本戊",
        "器皿甲", "载具乙", "补闭映", "越界映", "补成体", "越成体",
    ];
    let mut rng = XorShift64(0xCAFE_1313_0000_0020u64);
    for round in 0..20usize {
        let mut perm_text = c13b.clone();
        // Assign distinct round-tagged fresh CJK+digit labels in longest-first order
        let mut pairs: Vec<(&str, String)> = base_syms
            .iter()
            .enumerate()
            .map(|(idx, &orig)| {
                let tag = format!("{}{}", alpha_words[(idx + round) % alpha_words.len()], round);
                (orig, tag)
            })
            .collect();
        // Also shuffle which fresh word maps to which symbol
        for i in (1..pairs.len()).rev() {
            let j = rng.usize(i + 1);
            let tmp = pairs[i].1.clone();
            pairs[i].1 = pairs[j].1.clone();
            pairs[j].1 = tmp;
        }
        pairs.sort_by(|a, b| b.0.len().cmp(&a.0.len()));
        for (orig, rep) in &pairs {
            perm_text = perm_text.replace(orig, rep);
        }
        let rp = call_engine(
            &mut eng,
            10,
            &V::object(&[
                ("session_id", V::String(format!("perm_{}", round))),
                ("text", V::String(perm_text)),
            ]),
        );
        assert_eq!(
            extract_sig(&rp),
            expected,
            "20-round α-permutation drift at round {round}"
        );
    }
}

// ============================================================================
// F5 Exact `BigRat` Stochastic Engine + `分` + `覆` Verification
// ============================================================================

#[test]
fn f5_bigrat_stochastic_mix_tensor_vs_coupled_and_bayes_recover() {
    // 1. `混` convex mixing & `并` vs correlated `合` (`TV = 1/2`)
    let (coin, indep, corr, rep) = build_indep_vs_correlated_pair("正面", "反面").unwrap();
    assert!(!rep.is_independent);
    assert_eq!(rep.tv_to_product, BigRat::from_decimal_or_frac("1/2").unwrap());
    assert_eq!(rep.rank1_defect, BigRat::from_decimal_or_frac("1/4").unwrap());
    assert_eq!(indep.tv_distance(&corr).unwrap(), BigRat::from_decimal_or_frac("1/2").unwrap());
    let indep_rep = indep
        .analyze_independence(
            vec![String::from("正面"), String::from("反面")],
            vec![String::from("正面"), String::from("反面")],
        )
        .unwrap();
    assert!(indep_rep.is_independent);
    assert_eq!(indep_rep.tv_to_product, BigRat::zero());

    // Multi-way convex mixture
    let d0 = RatFinDist::dirac(vec![String::from("a"), String::from("b")], 0).unwrap();
    let d1 = RatFinDist::dirac(vec![String::from("a"), String::from("b")], 1).unwrap();
    let mixed = d0
        .convex_mix(&BigRat::from_decimal_or_frac("1/3").unwrap(), &d1)
        .unwrap();
    assert_eq!(mixed.weights[0], BigRat::from_decimal_or_frac("1/3").unwrap());
    assert_eq!(mixed.weights[1], BigRat::from_decimal_or_frac("2/3").unwrap());

    // 2. Exact `ratBayesRecover` (including a zero-mass outcome column!)
    let prior = RatFinDist::new(
        vec![String::from("x0"), String::from("x1")],
        vec![
            BigRat::from_decimal_or_frac("1/3").unwrap(),
            BigRat::from_decimal_or_frac("2/3").unwrap(),
        ],
    )
    .unwrap();
    let kernel = RatFinKernel::new(
        vec![String::from("x0"), String::from("x1")],
        vec![String::from("y0"), String::from("y1"), String::from("y_zero")],
        vec![
            RatFinDist::new(
                vec![String::from("y0"), String::from("y1"), String::from("y_zero")],
                vec![
                    BigRat::from_decimal_or_frac("3/4").unwrap(),
                    BigRat::from_decimal_or_frac("1/4").unwrap(),
                    BigRat::zero(),
                ],
            )
            .unwrap(),
            RatFinDist::new(
                vec![String::from("y0"), String::from("y1"), String::from("y_zero")],
                vec![
                    BigRat::from_decimal_or_frac("1/5").unwrap(),
                    BigRat::from_decimal_or_frac("4/5").unwrap(),
                    BigRat::zero(),
                ],
            )
            .unwrap(),
        ],
    )
    .unwrap();
    let pushed_prior = kernel.push_dist(&prior).unwrap();
    let rev = kernel.rat_bayes_recover(&prior).unwrap();

    // Detailed balance for ALL (x, y), including zero-mass y_zero!
    for x in 0..2 {
        for y in 0..3 {
            let lhs = pushed_prior.weights[y].mul(&rev.rows[y].weights[x]).unwrap();
            let rhs = prior.weights[x].mul(&kernel.rows[x].weights[y]).unwrap();
            assert_eq!(lhs, rhs, "detailed balance failed at ({x},{y})");
        }
    }
    // Exact prior reconstruction: R_*(K_* π) == π
    let reconstructed = rev.push_dist(&pushed_prior).unwrap();
    assert_eq!(reconstructed, prior);
    // TV contraction on an alternative distribution μ
    let alt = RatFinDist::new(
        vec![String::from("x0"), String::from("x1")],
        vec![
            BigRat::from_decimal_or_frac("3/4").unwrap(),
            BigRat::from_decimal_or_frac("1/4").unwrap(),
        ],
    )
    .unwrap();
    let pushed_alt = kernel.push_dist(&alt).unwrap();
    let recovered_alt = rev.push_dist(&pushed_alt).unwrap();
    assert!(
        recovered_alt.tv_distance(&prior).unwrap()
            <= pushed_alt.tv_distance(&pushed_prior).unwrap()
    );

    // 3. Lazy Kronecker product caps (`F5_BIGRAT_PRECISION_CAP`)
    let factors = vec![coin.clone(); 11]; // 2^11 = 2048 > 1024
    let lazy = LazyTensorDist::new(factors).unwrap();
    assert_eq!(
        lazy.weight_at_coords(&[0; 11]).unwrap(),
        BigRat::from_decimal_or_frac("1/2048").unwrap()
    );
    assert_eq!(lazy.materialize(), Err("F5_BIGRAT_PRECISION_CAP"));

    // 4. Supermartingale exact check
    let sm_kernel = RatFinKernel::new(
        vec![String::from("s0"), String::from("s1")],
        vec![String::from("s0"), String::from("s1")],
        vec![
            RatFinDist::new(
                vec![String::from("s0"), String::from("s1")],
                vec![
                    BigRat::from_decimal_or_frac("1/2").unwrap(),
                    BigRat::from_decimal_or_frac("1/2").unwrap(),
                ],
            )
            .unwrap(),
            RatFinDist::new(
                vec![String::from("s0"), String::from("s1")],
                vec![BigRat::zero(), BigRat::one()],
            )
            .unwrap(),
        ],
    )
    .unwrap();
    assert!(sm_kernel
        .check_supermartingale(&[BigRat::from_i64(2), BigRat::from_i64(1)])
        .unwrap());
    assert!(!sm_kernel
        .check_supermartingale(&[BigRat::from_i64(1), BigRat::from_i64(2)])
        .unwrap());
}

#[test]
fn coprod_branch_and_cover_glue_solvers() {
    // `分`: constructive merge vs pending arm
    let ok_split = solve_coproduct_split(
        "s1",
        vec![
            CoprodArm {
                arm_index: 0,
                label: String::from("左"),
                guard: String::from("inl"),
                verdict: EpistemicVerdict::Ding,
                discharged: true,
                detail: String::new(),
            },
            CoprodArm {
                arm_index: 1,
                label: String::from("右"),
                guard: String::from("inr"),
                verdict: EpistemicVerdict::Ding,
                discharged: true,
                detail: String::new(),
            },
        ],
        true,
    );
    assert_eq!(ok_split.verdict, EpistemicVerdict::Ding);

    let open_split = solve_coproduct_split(
        "s2",
        vec![
            CoprodArm {
                arm_index: 0,
                label: String::from("左"),
                guard: String::from("inl"),
                verdict: EpistemicVerdict::Ding,
                discharged: true,
                detail: String::new(),
            },
            CoprodArm {
                arm_index: 1,
                label: String::from("右"),
                guard: String::from("inr"),
                verdict: EpistemicVerdict::Que,
                discharged: false,
                detail: String::new(),
            },
        ],
        false,
    );
    assert_eq!(open_split.verdict, EpistemicVerdict::Que);
    assert_eq!(open_split.pending_arms, vec![1]);

    // `覆`: 3-cycle twisted holonomy (`环戾`) vs glued (`环贯`)
    let twisted = CoverSiteInput {
        atlas_id: String::from("三环扭"),
        patches: vec![
            CoverPatch {
                name: String::from("初年"),
                local_valid: Vec::new(),
                wall: WallTaint::s2(),
            },
            CoverPatch {
                name: String::from("次年"),
                local_valid: Vec::new(),
                wall: WallTaint::s2(),
            },
            CoverPatch {
                name: String::from("终年"),
                local_valid: Vec::new(),
                wall: WallTaint::s2(),
            },
        ],
        values: vec![String::from("然"), String::from("否")],
        overlaps: vec![
            CoverOverlap {
                src: 0,
                dst: 1,
                constraint: OverlapConstraint::Equal,
                label: String::from("甲史"),
            },
            CoverOverlap {
                src: 1,
                dst: 2,
                constraint: OverlapConstraint::Equal,
                label: String::from("乙史"),
            },
            CoverOverlap {
                src: 2,
                dst: 0,
                constraint: OverlapConstraint::NotEqual,
                label: String::from("丙史"),
            },
        ],
    };
    let r_tw = solve_cover_site(&twisted);
    assert_eq!(r_tw.status, CoverGlueStatus::HuanLi);
    assert_eq!(r_tw.verdict, EpistemicVerdict::Bei);
    assert!(r_tw.local_overlaps_ok);
    assert!(r_tw.holonomy_witness.is_some());

    let mut glued = twisted;
    glued.overlaps[2].constraint = OverlapConstraint::Equal;
    let r_gl = solve_cover_site(&glued);
    assert_eq!(r_gl.status, CoverGlueStatus::HuanGuan);
    assert_eq!(r_gl.verdict, EpistemicVerdict::Ding);
    assert!(r_gl.global_section.is_some());
}

// ============================================================================
// Full 16-Corpus Integration & `Ops 10..15` Verification
// ============================================================================

#[test]
fn all_16_wen4_corpus_files_and_ops_10_to_15_live_pipeline() {
    let files = [
        "01_vessel_retentive_safe.wen4",
        "02_vessel_unfed_exhausts.wen4",
        "03_first_iso_gui_qi_shu.wen4",
        "04_coproduct_branch_hezheng.wen4",
        "05_wall4_lift_clean.wen4",
        "06_wall4_same_stratum_refuted.wen4",
        "07_cross_wall_totality_leak.wen4",
        "08_turing_gcd_subtractive.wen4",
        "09_ranked_exec_promote_yong.wen4",
        "10_chronicle_changping_grain.wen4",
        "11_narrative_cold_inn_hearth.wen4",
        "12_chronicle_three_sources_holonomy.wen4",
        "13_open_precond_na_five_states.wen4",
        "13b_open_precond_alpha_isomorph.wen4",
        "14_stoch_mix_tensor_vs_coupled.wen4",
        "15_pronoun_ambiguity_probe.wen4",
    ];
    let mut eng = SeedEngine::new();
    for file in files {
        let src = fs::read_to_string(corpus_dir().join(file))
            .unwrap_or_else(|e| panic!("failed reading {file}: {e}"));
        let res = call_engine(
            &mut eng,
            10,
            &V::object(&[("session_id", V::from(file)), ("text", V::String(src.clone()))]),
        );
        assert_eq!(res.get("ok"), Some(&V::Bool(true)), "{file}: {res:?}");
        assert_eq!(res.str("canon_version"), Some("05-wen4-first-principles"));
        assert_eq!(res.str("trace_model"), Some("FullGlyphDelta"));
        assert!(!res.list("frames").is_empty(), "{file} emitted 0 frames");

        // Verify fold-replay bit-exactness on every single corpus file!
        let mut ws = SessionWorkspace::new(file);
        update_session_text(&mut ws, &src, &UpdateOptions::default());
        let (actual, replayed) = verify_fold_replay_exact(&ws).expect("fold replay");
        assert_eq!(actual, replayed, "fold replay mismatch on {file}");

        // Check key corpus invariants
        let codes: Vec<&str> = res
            .list("error_codes")
            .iter()
            .filter_map(|v| v.string())
            .collect();
        match file {
            "05_wall4_lift_clean.wen4" => {
                assert_eq!(res.str("verdict"), Some("定"));
                assert!(codes.is_empty(), "C05 unexpected errors: {codes:?}");
            }
            "06_wall4_same_stratum_refuted.wen4" => {
                assert_eq!(res.str("verdict"), Some("悖"));
                assert!(codes.contains(&"E-WALL4-STRATA"), "C06: {codes:?}");
            }
            "07_cross_wall_totality_leak.wen4" => {
                assert_eq!(res.str("verdict"), Some("悖"));
                assert!(codes.contains(&"E-TOTALITY-LEAK"), "C07: {codes:?}");
            }
            "09_ranked_exec_promote_yong.wen4" => {
                assert_eq!(res.str("verdict"), Some("定"));
                assert_eq!(
                    res.get("wall_taint").and_then(|w| w.get("has_eff")),
                    Some(&V::Bool(false)),
                    "C09 should discharge Eff upon lawful 用 promotion"
                );
            }
            "10_chronicle_changping_grain.wen4" => {
                let wt = res.get("wall_taint").unwrap();
                assert_eq!(wt.get("has_s2"), Some(&V::Bool(true)));
                assert_eq!(wt.get("has_u"), Some(&V::Bool(true)));
                assert_eq!(wt.get("has_s3"), Some(&V::Bool(true)));
                assert!(!res.list("cover_summary").is_empty());
            }
            "12_chronicle_three_sources_holonomy.wen4" => {
                assert_eq!(
                    res.list("cover_summary")[0].str("status"),
                    Some("环戾"),
                    "C12 cover should detect 环戾"
                );
            }
            "14_stoch_mix_tensor_vs_coupled.wen4" => {
                let stoch = res.list("stoch_summary");
                assert!(stoch.iter().any(|s| {
                    s.get("independence")
                        .and_then(|i| i.str("tv_to_product"))
                        == Some("1/2")
                }));
            }
            "15_pronoun_ambiguity_probe.wen4" => {
                assert_eq!(res.str("verdict"), Some("缺"));
                assert!(codes.contains(&"E-WEN4-PRONOUN-AMBIG"), "C15: {codes:?}");
            }
            _ => {}
        }
    }

    // Exercise Op 11 (`inspect_glyph_step` with `atomic` zoom drilldown on C13)
    let c13_frames = eng.sessions["13_open_precond_na_five_states.wen4"]
        .slab
        .view()
        .frames();
    let zoom_step = c13_frames
        .iter()
        .find(|f| f.zoom_span.is_some())
        .expect("C13 must have L1 ZoomSpan step")
        .step_idx;
    let op11 = call_engine(
        &mut eng,
        11,
        &V::object(&[
            ("session_id", V::from("13_open_precond_na_five_states.wen4")),
            ("step_idx", V::number(zoom_step)),
            ("zoom_level", V::from("atomic")),
        ]),
    );
    assert_eq!(op11.get("ok"), Some(&V::Bool(true)));
    assert!(!op11.list("subtape_frames").is_empty());

    // Exercise Op 13 (`step_turing_quantum`) & Op 12 (`scrub_turing_tick`) on C08 GCD(48, 18) = 6
    let op13 = call_engine(
        &mut eng,
        13,
        &V::object(&[
            ("session_id", V::from("08_turing_gcd_subtractive.wen4")),
            ("fuel_steps", V::number(100)),
            ("args", V::Array(vec![V::number(48), V::number(18), V::number(100)])),
        ]),
    );
    assert_eq!(op13.get("ok"), Some(&V::Bool(true)));
    assert_eq!(
        op13.get("state").and_then(|s| s.str("return_value")),
        Some("6"),
        "gcd(48, 18) must equal 6: {op13:?}"
    );
    let op12 = call_engine(
        &mut eng,
        12,
        &V::object(&[
            ("session_id", V::from("08_turing_gcd_subtractive.wen4")),
            ("target_tick", V::number(2)),
        ]),
    );
    assert_eq!(op12.get("ok"), Some(&V::Bool(true)));
    assert_eq!(
        op12.get("state")
            .and_then(|s| s.get("tick"))
            .and_then(|t| t.usize().ok()),
        Some(2)
    );

    // Exercise Op 14 (`diff_arbitrary_steps`) on C10
    let op14 = call_engine(
        &mut eng,
        14,
        &V::object(&[
            ("session_id", V::from("10_chronicle_changping_grain.wen4")),
            ("from_step_idx", V::number(0)),
            ("to_step_idx", V::number(6)),
        ]),
    );
    assert_eq!(op14.get("ok"), Some(&V::Bool(true)));
    assert!(!op14.list("changed_roots").is_empty());

    // Exercise Op 15 (`stats`, `f5_bayes`, `drop`)
    let op15_stats = call_engine(
        &mut eng,
        15,
        &V::object(&[
            ("session_id", V::from("10_chronicle_changping_grain.wen4")),
            ("action", V::from("stats")),
        ]),
    );
    assert_eq!(op15_stats.get("ok"), Some(&V::Bool(true)));

    let op15_bayes = call_engine(
        &mut eng,
        15,
        &V::object(&[
            ("action", V::from("f5_bayes")),
            ("labels_x", V::Array(vec![V::from("x0"), V::from("x1")])),
            ("labels_y", V::Array(vec![V::from("y0"), V::from("y1")])),
            ("prior", V::Array(vec![V::from("1/3"), V::from("2/3")])),
            (
                "kernel_rows",
                V::Array(vec![
                    V::Array(vec![V::from("3/4"), V::from("1/4")]),
                    V::Array(vec![V::from("1/5"), V::from("4/5")]),
                ]),
            ),
        ]),
    );
    assert_eq!(op15_bayes.get("ok"), Some(&V::Bool(true)));
    assert_eq!(op15_bayes.get("exact_prior_fixed"), Some(&V::Bool(true)));
    assert_eq!(op15_bayes.str("reconstruction_tv"), Some("0"));

    let op15_drop = call_engine(
        &mut eng,
        15,
        &V::object(&[
            ("session_id", V::from("10_chronicle_changping_grain.wen4")),
            ("action", V::from("drop")),
        ]),
    );
    assert_eq!(op15_drop.get("removed"), Some(&V::Bool(true)));
}

#[test]
fn first_principles_no_lossy_bitpack_or_home_path_in_src() {
    fn collect_rs(dir: &Path, out: &mut Vec<PathBuf>) {
        if let Ok(entries) = fs::read_dir(dir) {
            for e in entries.flatten() {
                let p = e.path();
                if p.is_dir() {
                    collect_rs(&p, out);
                } else if p.extension().and_then(|x| x.to_str()) == Some("rs") {
                    out.push(p);
                }
            }
        }
    }
    let mut files = Vec::new();
    collect_rs(&crate_root().join("src"), &mut files);
    collect_rs(&crate_root().join("../daoli-seed-wasm/src"), &mut files);

    let forbidden_home = ["/", "Users", "/"].concat();
    let forbidden_w4tr = ["W4TR", "\\x01"].concat();
    for f in files {
        let content = fs::read_to_string(&f).expect("read rs");
        assert!(
            !content.contains(&forbidden_home),
            "forbidden home path in {:?}",
            f
        );
        // Check only non-comment code lines for `W4TR\x01`
        let code_lines: String = content
            .lines()
            .filter(|l| !l.trim_start().starts_with("//"))
            .collect::<Vec<_>>()
            .join("\n");
        assert!(
            !code_lines.contains(&forbidden_w4tr),
            "forbidden lossy W4TR bitpack in {:?}",
            f
        );
    }
}

// ============================================================================
// Anti-Cheating Probe 5: `P-SYNTAX-COMBINATOR` (`I × 临` FocusStack + Corpus 16-18, 20)
// ============================================================================

#[test]
fn p_syntax_combinator_focus_stack_and_corpus_16_17_18_20() {
    let mut eng = SeedEngine::new();

    // 1. Corpus 19 (`所 / 者` adjoint transpose + fiber condensation)
    let c16 = fs::read_to_string(corpus_dir().join("19_syntax_suo_zhe_combinators.wen4"))
        .expect("read C19");
    let r16 = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("c16")), ("text", V::String(c16.clone()))]),
    );
    assert_eq!(r16.get("ok"), Some(&V::Bool(true)));
    assert_eq!(r16.str("verdict"), Some("定"), "C16: {r16:?}");
    let sv16 = r16.list("syntax_verdicts");
    assert!(
        sv16.iter().any(|x| x.str("combinator") == Some("所")),
        "C16 must exercise 所: {sv16:?}"
    );
    assert!(
        sv16.iter().any(|x| x.str("combinator") == Some("者")),
        "C16 must exercise 者: {sv16:?}"
    );

    // 2. Corpus 20 (`使 / 令 / 以 / 于`: MISSING_CLOSURE_MEDIATOR -> `以` restores `定`, `使` triggers ZiRippleEngine)
    let c17 = fs::read_to_string(corpus_dir().join("20_syntax_shi_causative_yi_mediator.wen4"))
        .expect("read C20");
    let r17 = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("c17")), ("text", V::String(c17.clone()))]),
    );
    assert_eq!(r17.get("ok"), Some(&V::Bool(true)));
    assert_eq!(r17.str("verdict"), Some("定"), "C17 final verdict: {r17:?}");
    let pv17: Vec<(&str, &str)> = r17
        .list("precond_verdicts")
        .iter()
        .map(|p| {
            (
                p.str("five_state_label").unwrap_or(""),
                p.get("outcome")
                    .and_then(|o| o.str("diagnostic_code"))
                    .unwrap_or(""),
            )
        })
        .collect();
    assert_eq!(
        pv17,
        vec![("缺", "MISSING_CLOSURE_MEDIATOR"), ("定", "")],
        "C17 must transition 缺 [MISSING_CLOSURE_MEDIATOR] -> 定 via 以: {pv17:?}"
    );
    let sv17 = r17.list("syntax_verdicts");
    assert!(
        sv17.iter().any(|x| x.str("combinator") == Some("以")),
        "C17 must exercise 以 mediator: {sv17:?}"
    );
    assert!(
        sv17.iter().any(|x| x.str("combinator") == Some("使")),
        "C17 must exercise 使 causative lift: {sv17:?}"
    );
    // Verify `使` triggered ZiRippleEngine (`delta_zi.has_ripple == true`)!
    assert!(
        r17.list("frames").iter().any(|f| {
            f.str("glyph") == Some("使")
                && f.get("delta_zi").and_then(|z| z.get("has_ripple")) == Some(&V::Bool(true))
        }),
        "使 must trigger ZiRippleEngine!"
    );

    // 3. Corpus 21 (`临` unique top -> `定` -> `退临` rollback -> tied top `缺 [E-WEN4-ELLIPSIS-AMBIG]`)
    let c18 = fs::read_to_string(corpus_dir().join("21_focus_stack_qi_ellipsis_and_ambig.wen4"))
        .expect("read C21");
    let r18 = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("c18")), ("text", V::String(c18.clone()))]),
    );
    assert_eq!(r18.get("ok"), Some(&V::Bool(true)));
    assert_eq!(r18.str("verdict"), Some("缺"), "C18 final verdict: {r18:?}");
    let codes18: Vec<&str> = r18
        .list("error_codes")
        .iter()
        .filter_map(|v| v.string())
        .collect();
    assert!(
        codes18.contains(&"E-WEN4-ELLIPSIS-AMBIG"),
        "C18 must emit E-WEN4-ELLIPSIS-AMBIG: {codes18:?}"
    );
    let qi_steps18: Vec<(&str, Option<&str>, usize)> = r18
        .list("syntax_verdicts")
        .iter()
        .filter(|x| matches!(x.str("combinator"), Some("其" | "零省" | "零省略")))
        .map(|x| {
            (
                x.str("verdict").unwrap_or(""),
                x.get("focus_event").and_then(|fe| fe.str("resolved_target")),
                x.get("focus_event")
                    .map(|fe| fe.list("tied_candidates").len())
                    .unwrap_or(0),
            )
        })
        .collect();
    assert_eq!(
        qi_steps18,
        vec![("定", Some("甲炉"), 0), ("缺", None, 2)],
        "C18 must resolve 甲炉 uniquely first, then fail-closed on 乙炉/丙炉 tie after 退临: {qi_steps18:?}"
    );

    // 4. Corpus 23 (Full classical fusion of all 6 combinators + `喻`)
    let c20 = fs::read_to_string(corpus_dir().join("23_syntax_metaphor_classical_fusion.wen4"))
        .expect("read C23");
    let r20 = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("c20")), ("text", V::String(c20.clone()))]),
    );
    assert_eq!(r20.get("ok"), Some(&V::Bool(true)));
    assert_eq!(r20.str("verdict"), Some("定"), "C20: {r20:?}");
    let sv20 = r20.list("syntax_verdicts");
    for comb in ["所", "者", "令", "于", "使", "其"] {
        assert!(
            sv20.iter().any(|x| x.str("combinator") == Some(comb)),
            "C20 must exercise combinator {comb}: {sv20:?}"
        );
    }
    assert!(
        !r20.list("analogy_bridges").is_empty(),
        "C20 must register 构宇邦制喻"
    );

    // 5. Verify fold_replay bit-exactness across Corpus 16, 17, 18, 20 AND FrameViolation guard on FocusStack!
    for (name, txt) in [("c16", &c16), ("c17", &c17), ("c18", &c18), ("c20", &c20)] {
        let mut ws = SessionWorkspace::new(name);
        update_session_text(&mut ws, txt, &UpdateOptions::default());
        let (actual, replayed) = verify_fold_replay_exact(&ws).expect("fold replay");
        assert_eq!(actual, replayed, "fold replay mismatch on {name}");
    }

    // Frame violation test: proposing PushFocusFrame without GoalRoot in WriteFootprint MUST fail!
    let mut slab = SessionSlab::new();
    let mut bad_prop = propose_delta(
        &GlyphAction::SyntaxYuAnchor {
            glyph: String::from("于"),
            span: (0, 3),
            domain_opt: Some(String::from("测试域")),
            horizon_opt: None,
        },
        &slab.view(),
    );
    bad_prop.footprint = WriteFootprint::empty().with_root(StateRootSlot::EnvRoot);
    assert_eq!(
        commit_delta(&mut slab, &bad_prop),
        Err(FrameViolation::UndeclaredRootWrite {
            slot: StateRootSlot::GoalRoot
        })
    );
}

// ============================================================================
// Anti-Cheating Probe 6: `P-YU-OVERREACH` (`喻` Dual Ledger + Corpus 22, 22b, 20x α-perm)
// ============================================================================

#[test]
fn p_yu_overreach_dual_ledger_and_corpus_19_19b_20_alpha_perms() {
    let mut eng = SeedEngine::new();
    let c19 = fs::read_to_string(corpus_dir().join("22_metaphor_yu_fidelity_and_overreach.wen4"))
        .expect("read C22");
    let c19b = fs::read_to_string(corpus_dir().join("22b_metaphor_yu_alpha_isomorph.wen4"))
        .expect("read C22b");

    let r19 = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("c19")), ("text", V::String(c19.clone()))]),
    );
    let r19b = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("c19b")), ("text", V::String(c19b.clone()))]),
    );

    let extract_yu_sig = |res: &V| -> Vec<(String, String, String)> {
        res.list("analogy_verdicts")
            .iter()
            .filter(|a| {
                a.get("outcome")
                    .and_then(|o| o.str("event_kind"))
                    == Some("AuditDim")
            })
            .map(|a| {
                (
                    a.str("verdict").unwrap_or("").to_string(),
                    a.str("error_code").unwrap_or("").to_string(),
                    a.get("outcome")
                        .and_then(|o| o.str("audit_label"))
                        .unwrap_or("")
                        .to_string(),
                )
            })
            .collect()
    };

    let expected_audits = vec![
        (String::from("定"), String::new(), String::from("保真可移")),
        (
            String::from("悖"),
            String::from("E-YU-OUT-OF-FIDELITY"),
            String::from("喻逾其界"),
        ),
        (
            String::from("缺"),
            String::from("E-YU-UNAUDITED-DIM"),
            String::from("未审之维"),
        ),
    ];

    assert_eq!(extract_yu_sig(&r19), expected_audits, "C19 audit sig: {r19:?}");
    assert_eq!(extract_yu_sig(&r19b), expected_audits, "C19b audit sig: {r19b:?}");

    // Verify composed analogy `保(喻₂ ∘ 喻₁) = 保₁ ∩ 保₂` and `舍(喻₂ ∘ 喻₁) = 舍₁ ∪ 舍₂`
    let comp_19 = r19
        .list("analogy_bridges")
        .iter()
        .find(|b| b.str("name") == Some("流群合喻"))
        .expect("流群合喻 must be registered");
    assert_eq!(
        comp_19
            .list("preserved_invariants")
            .iter()
            .filter_map(|v| v.string())
            .collect::<Vec<_>>(),
        vec!["阻降顺阶"]
    );
    assert_eq!(
        comp_19
            .list("dropped_fibers")
            .iter()
            .filter_map(|v| v.string())
            .collect::<Vec<_>>(),
        vec!["惯性涡旋", "欧姆热耗", "液面重力"]
    );

    let comp_19b = r19b
        .list("analogy_bridges")
        .iter()
        .find(|b| b.str("name") == Some("合喻"))
        .expect("合喻 must be registered");
    assert_eq!(
        comp_19b
            .list("preserved_invariants")
            .iter()
            .filter_map(|v| v.string())
            .collect::<Vec<_>>(),
        vec!["乙维"]
    );
    assert_eq!(
        comp_19b
            .list("dropped_fibers")
            .iter()
            .filter_map(|v| v.string())
            .collect::<Vec<_>>(),
        vec!["丁维", "丙维", "己维"]
    );

    // 20-round zero-story-word α-permutation invariance on 19b!
    let orig_syms = [
        "甲域", "乙域", "丙域", "甲维", "乙维", "丙维", "丁维", "戊维", "己维", "庚维",
        "甲保账", "甲舍账", "乙保账", "乙舍账", "喻一", "喻二", "合喻",
    ];
    let alpha_pool = [
        "乾宇", "坤宇", "震宇", "坎维", "离维", "艮维", "兑维", "巽维", "角维", "亢维",
        "守账壹", "弃账壹", "守账贰", "弃账贰", "桥甲", "桥乙", "合桥",
    ];
    let mut rng = XorShift64(0x19B0_2026_1210_0020u64);
    for round in 0..20usize {
        let mut perm_text = c19b.clone();
        let mut pairs: Vec<(&str, String)> = orig_syms
            .iter()
            .enumerate()
            .map(|(idx, &orig)| {
                (orig, format!("{}{}", alpha_pool[(idx + round) % alpha_pool.len()], round))
            })
            .collect();
        for i in (1..pairs.len()).rev() {
            let j = rng.usize(i + 1);
            let tmp = pairs[i].1.clone();
            pairs[i].1 = pairs[j].1.clone();
            pairs[j].1 = tmp;
        }
        pairs.sort_by(|a, b| b.0.len().cmp(&a.0.len()));
        for (orig, rep) in &pairs {
            perm_text = perm_text.replace(orig, rep);
        }
        let rp = call_engine(
            &mut eng,
            10,
            &V::object(&[
                ("session_id", V::String(format!("yu_perm_{}", round))),
                ("text", V::String(perm_text.clone())),
            ]),
        );
        assert_eq!(
            extract_yu_sig(&rp),
            expected_audits,
            "P-YU-OVERREACH 20-round α-permutation drift at round {round}: {rp:?}"
        );
        let mut ws = SessionWorkspace::new(format!("yu_perm_{}", round));
        update_session_text(&mut ws, &perm_text, &UpdateOptions::default());
        let (actual, replayed) = verify_fold_replay_exact(&ws).expect("fold replay");
        assert_eq!(actual, replayed, "fold replay mismatch at yu round {round}");
    }
}
