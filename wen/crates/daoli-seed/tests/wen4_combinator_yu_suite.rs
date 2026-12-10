//! Comprehensive Verification Suite for Wen 4.0 Track 2 (`M_SEED_RUNTIME`):
//! 1. Canon registration of `喻` (L1 Rank 2) & combinators (`所/者/使/令/以/于`) without altering L0 (16) / L0+ (2).
//! 2. Static purity audit across `src/ops/**`, `src/combinator.rs`, and `src/yu_functor.rs` (zero `&mut SessionSlab`, `unsafe`, `Cell`, `RefCell`, floats).
//! 3. Deterministic Combinator Algebra over `I × 临` (`FocusStack`, equal-weight tie rejection, `PushLinSandbox`/`PopLinSandbox` restore, `所/者/使·令/以·于/其/零省略/倒装`, `ZoomSpan` commutativity).
//! 4. First-class `喻` lax functor across all 3 canonical regimes, `yu_compose` monotonicity + exact `BigRat` `lax_slack`, alias/`者`/`所`/composition bypass rejection, real-time `E-YU-BEYOND-BOUND` (`喻逾其界`), and exact `SPEC.md` §4.3 JSON wire schemas.
//! 5. 25-round random α-permutation invariance + bit-exact `fold_replay_deltas` verification.

use std::fs;
use std::path::PathBuf;

use daoli_core::json::{self, Value as V};
use daoli_seed::bigrat::BigRat;
use daoli_seed::canon::{
    lookup_canon, EpistemicVerdict, InfoPolarity, L0_PLUS_ATOMS, S0_ATOMS,
};
use daoli_seed::combinator::{
    lower_to_comb_expr, resolve_focus_simple, CombExpr, FocusEntry, FocusOrigin, FocusResolution,
    FocusStack, ERROR_PRONOUN_AMBIG,
};
use daoli_seed::live_engine::{
    update_session_text, verify_fold_replay_exact, SeedEngine, SessionWorkspace, UpdateOptions,
};
use daoli_seed::ops::{propose_delta, GlyphAction};
use daoli_seed::precond::{ObjectVal, PrecondNode};
use daoli_seed::sealed_slab::{
    sealed_slab::{commit_delta, fold_replay_deltas, SessionSlab},
    CommitReceipt, DomainSchema,
};
use daoli_seed::yu_functor::{
    check_yu_boundary, yu_compose, YuActionKind, YuDualLedger, YuQueryOutcome,
    ERROR_YU_BEYOND_BOUND, LABEL_YU_BEYOND_BOUND,
};
use daoli_seed::zi_ripple::{ZiId, ZiUnit};

fn crate_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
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
    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = (self.next() as usize) % (i + 1);
            slice.swap(i, j);
        }
    }
}

#[test]
fn canon_yu_and_combinators_preserve_l0_counts() {
    assert_eq!(S0_ATOMS.len(), 16, "S0_ATOMS must remain strictly 16");
    assert_eq!(L0_PLUS_ATOMS.len(), 2, "L0_PLUS_ATOMS must remain strictly 2");
    assert!(!S0_ATOMS.contains(&"喻"), "喻 must NOT be an L0 atom");

    let yu = lookup_canon("喻").expect("喻 must be registered in CANON_TABLE");
    assert_eq!(yu.layer, 1);
    assert_eq!(yu.rank, 2);
    assert_eq!(yu.deps, &["映", "境", "覆", "分", "量"]);

    for comb in ["所", "者", "使", "令", "以", "于"] {
        let def = lookup_canon(comb).unwrap_or_else(|| panic!("{comb} must be in CANON_TABLE"));
        assert_eq!(def.layer, 1);
    }

    // Verify Op 9 unfolds `喻` cleanly to L0 atoms without circularity
    let mut eng = SeedEngine::new();
    let res = call_engine(
        &mut eng,
        9,
        &V::object(&[("glyph", V::from("喻")), ("depth", V::number(3))]),
    );
    assert_eq!(res.get("ok"), Some(&V::Bool(true)));
    assert_eq!(res.get("rank").and_then(|v| v.usize().ok()), Some(2));
    assert_eq!(res.str("stratum"), Some("S1"));
    let expanded = res.str("expanded_s0").unwrap_or("");
    assert!(expanded.contains("L0.Morphism"), "{expanded}");
    assert!(expanded.contains("L0.Observation"), "{expanded}");
    assert!(!expanded.contains("E_CIRCULAR_DISCHARGE"));
}

#[test]
fn static_purity_audit_ops_combinator_yu() {
    let mut targets = vec![
        crate_root().join("src/combinator.rs"),
        crate_root().join("src/yu_functor.rs"),
    ];
    for entry in fs::read_dir(crate_root().join("src/ops")).expect("read src/ops") {
        let p = entry.expect("entry").path();
        if p.extension().and_then(|e| e.to_str()) == Some("rs") {
            targets.push(p);
        }
    }
    assert!(targets.len() >= 3);
    for path in targets {
        let src = fs::read_to_string(&path).expect("read rs");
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
            "f32",
            "f64",
        ] {
            assert!(
                !code_only.contains(forbidden),
                "Purity violation in {:?}: found `{}`",
                path.file_name(),
                forbidden
            );
        }
    }
}

#[test]
fn combinator_focus_stack_ties_and_lin_sandbox_restore() {
    // 1. Direct FocusStack resolution laws
    let mut stack = FocusStack::new();
    assert_eq!(resolve_focus_simple(&stack, None, None), FocusResolution::Missing);

    // Push two equal-weight same-scope candidates with distinct `order_idx`: MUST be Ambiguous!
    stack.push_entry(FocusEntry {
        name: String::from("甲器"),
        domain: String::from("器"),
        weight: 1,
        scope_depth: 0,
        order_idx: 0,
        origin: FocusOrigin::QuantifierBinder,
    });
    stack.push_entry(FocusEntry {
        name: String::from("乙器"),
        domain: String::from("器"),
        weight: 1,
        scope_depth: 0,
        order_idx: 1,
        origin: FocusOrigin::QuantifierBinder,
    });
    match resolve_focus_simple(&stack, Some("器"), None) {
        FocusResolution::Ambiguous(cands) => {
            let names: Vec<&str> = cands.iter().map(|c| c.name.as_str()).collect();
            assert_eq!(names, vec!["甲器", "乙器"]);
        }
        other => panic!("equal-weight same-scope tie must be Ambiguous, got {other:?}"),
    }

    // Inner scope frame shadows outer equal-weight tie deterministically
    stack.push_frame();
    stack.push_entry(FocusEntry {
        name: String::from("丙器"),
        domain: String::from("器"),
        weight: 1,
        scope_depth: 1,
        order_idx: 2,
        origin: FocusOrigin::LocalLet,
    });
    match resolve_focus_simple(&stack, Some("器"), None) {
        FocusResolution::Unique(e) => assert_eq!(e.name, "丙器"),
        other => panic!("inner scope unique candidate expected, got {other:?}"),
    }

    // Popping inner frame restores outer tie cleanly
    stack.pop_frame();
    assert!(matches!(
        resolve_focus_simple(&stack, Some("器"), None),
        FocusResolution::Ambiguous(_)
    ));

    // 2. PushLinSandbox / PopLinSandbox saves and restores `FocusStack` inside `GoalRoot` bit-exact!
    let mut slab = SessionSlab::new();
    let act_obj1 = GlyphAction::DeclareObject {
        glyph: String::from("定"),
        span: (0, 3),
        obj: ObjectVal::new("初器", "器"),
    };
    let p1 = propose_delta(&act_obj1, &slab.view());
    commit_delta(&mut slab, &p1).expect("commit obj1");
    let pre_sandbox_roots = slab.view().roots();
    assert_eq!(slab.view().world().focus_stack.total_entries(), 1);

    let p_enter = propose_delta(
        &GlyphAction::LinSandbox {
            glyph: String::from("临"),
            span: (3, 6),
            enter: true,
        },
        &slab.view(),
    );
    commit_delta(&mut slab, &p_enter).expect("enter lin");

    let p_inner = propose_delta(
        &GlyphAction::DeclareObject {
            glyph: String::from("定"),
            span: (6, 9),
            obj: ObjectVal::new("沙箱器", "器"),
        },
        &slab.view(),
    );
    commit_delta(&mut slab, &p_inner).expect("inner obj");
    assert_eq!(slab.view().world().focus_stack.total_entries(), 2);

    let p_pop = propose_delta(
        &GlyphAction::LinSandbox {
            glyph: String::from("退临"),
            span: (9, 12),
            enter: false,
        },
        &slab.view(),
    );
    commit_delta(&mut slab, &p_pop).expect("pop lin");
    assert_eq!(slab.view().world().focus_stack.total_entries(), 1);
    assert_eq!(slab.view().roots(), pre_sandbox_roots);

    // Bit-exact fold replay across PushLinSandbox + PopLinSandbox + FocusStack!
    let replayed = fold_replay_deltas(slab.view().frames()).expect("fold replay");
    assert_eq!(replayed, slab.view().roots());
}

#[test]
fn combinator_all_forms_lowering_and_execution() {
    let mut slab = SessionSlab::new();

    // Seed domains, operator `盛水`, operator `拿`, object `赵军` (as Zi), `散水` (missing `刚度`), `杯` (rigid)
    let setup = [
        GlyphAction::DeclareDomain {
            glyph: String::from("域"),
            span: (0, 3),
            schema: DomainSchema {
                name: String::from("执者"),
                fields: vec![String::from("握力")],
                universe_level: Some(1),
                is_polymorphic: false,
            },
        },
        GlyphAction::DeclareDomain {
            glyph: String::from("域"),
            span: (3, 6),
            schema: DomainSchema {
                name: String::from("质物"),
                fields: vec![String::from("刚度")],
                universe_level: Some(1),
                is_polymorphic: false,
            },
        },
        GlyphAction::DeclareDomain {
            glyph: String::from("域"),
            span: (6, 9),
            schema: DomainSchema {
                name: String::from("器皿"),
                fields: vec![String::from("刚度")],
                universe_level: Some(1),
                is_polymorphic: false,
            },
        },
        GlyphAction::DeclareOperator {
            glyph: String::from("定"),
            span: (9, 12),
            name: String::from("盛水"),
            refines_parent: None,
            params: vec![(String::from("客"), String::from("质物"))],
            precond_nodes: vec![
                PrecondNode::DomainSub {
                    slot: String::from("客"),
                    target_domain: String::from("质物"),
                },
                PrecondNode::HorizonClosed {
                    slot: String::from("客"),
                    field: String::from("刚度"),
                    window: String::from("当前窗"),
                    require_positive: true,
                },
            ],
            target_field: Some(String::from("刚度")),
            body_summary: String::from("盛水需刚度逾零"),
        },
        GlyphAction::DeclareOperator {
            glyph: String::from("定"),
            span: (12, 15),
            name: String::from("拿"),
            refines_parent: None,
            params: vec![
                (String::from("主"), String::from("执者")),
                (String::from("客"), String::from("质物")),
            ],
            precond_nodes: vec![
                PrecondNode::DomainSub {
                    slot: String::from("主"),
                    target_domain: String::from("执者"),
                },
                PrecondNode::DomainSub {
                    slot: String::from("客"),
                    target_domain: String::from("质物"),
                },
            ],
            target_field: None,
            body_summary: String::from("主拿客"),
        },
        GlyphAction::DeclareObject {
            glyph: String::from("定"),
            span: (15, 18),
            obj: ObjectVal::new("执甲", "执者").with_rat_field("握力", BigRat::from_i64(10)),
        },
        GlyphAction::DeclareObject {
            glyph: String::from("定"),
            span: (18, 21),
            obj: ObjectVal::new("水", "质物").with_missing_field("刚度"),
        },
        GlyphAction::DeclareObject {
            glyph: String::from("定"),
            span: (21, 24),
            obj: ObjectVal::new("杯", "器皿").with_rat_field("刚度", BigRat::one()),
        },
    ];
    for act in &setup {
        let p = propose_delta(act, &slab.view());
        commit_delta(&mut slab, &p).expect("setup commit");
    }

    // 0. Existential `使` preserved, ANF `令` preserved, atomic `执者` preserved
    assert!(matches!(
        lower_to_comb_expr("有竭步属自然数使轨于竭步之储同零", &slab.view()),
        CombExpr::Atom(_)
    ));
    assert!(matches!(
        lower_to_comb_expr("令初储为轨于零之储", &slab.view()),
        CombExpr::LocalLet { ref name, .. } if name == "初储"
    ));
    assert_eq!(
        lower_to_comb_expr("执者", &slab.view()),
        CombExpr::Atom(String::from("执者"))
    );

    // 1. Bare `施盛水以水` fails with `缺 / MISSING_CLOSURE_MEDIATOR`, then `以杯盛水` resolves to `定`!
    let bare_p = propose_delta(
        &GlyphAction::ApplyCompositeOp {
            glyph: String::from("盛水"),
            span: (24, 27),
            op_name: String::from("盛水"),
            arg_bindings: vec![(String::from("客"), String::from("水"))],
        },
        &slab.view(),
    );
    let bare_rec = commit_delta(&mut slab, &bare_p).expect("bare apply");
    assert_eq!(bare_rec.delta.verdict, EpistemicVerdict::Que);
    assert_eq!(
        bare_rec.delta.delta_info.error_code.as_deref(),
        Some("MISSING_CLOSURE_MEDIATOR")
    );

    let yi_expr = lower_to_comb_expr("以杯盛水", &slab.view());
    assert!(
        matches!(yi_expr, CombExpr::InstrumentBind { .. }),
        "expected InstrumentBind, got {yi_expr:?}"
    );
    let yi_p = propose_delta(
        &GlyphAction::CombLower {
            glyph: String::from("以"),
            span: (27, 30),
            expr: yi_expr,
        },
        &slab.view(),
    );
    let yi_rec = commit_delta(&mut slab, &yi_p).expect("以杯盛水 commit");
    assert_eq!(yi_rec.delta.verdict, EpistemicVerdict::Ding);
    assert!(yi_rec.delta.zoom_span.as_ref().is_some_and(|z| z.zoom_commutes_verified));

    // 2. `所`: `所见` and `主君所见`
    let suo_expr = lower_to_comb_expr("主君所见", &slab.view());
    assert!(matches!(suo_expr, CombExpr::SuoAdjoint { agent: Some(_), .. }));
    let suo_rec = step_ok(
        &mut slab,
        &GlyphAction::CombLower {
            glyph: String::from("所"),
            span: (30, 33),
            expr: suo_expr,
        },
    );
    assert_eq!(suo_rec.delta.verdict, EpistemicVerdict::Ding);
    assert!(slab.view().world().domains.contains_key("主君所见"));
    assert!(suo_rec.delta.zoom_span.as_ref().is_some_and(|z| z.zoom_commutes_verified));

    // 3. `者`: `守界者` & `所见者`
    let zhe_expr = lower_to_comb_expr("守界者", &slab.view());
    assert!(matches!(zhe_expr, CombExpr::ZheCompress { .. }));
    let zhe_rec = step_ok(
        &mut slab,
        &GlyphAction::CombLower {
            glyph: String::from("者"),
            span: (33, 36),
            expr: zhe_expr,
        },
    );
    assert_eq!(zhe_rec.delta.verdict, EpistemicVerdict::Ding);
    assert!(slab.view().world().domains.contains_key("守界者"));
    assert!(zhe_rec.delta.zoom_span.as_ref().is_some_and(|z| z.zoom_commutes_verified));

    // 4. Classical inversions: `唯水是拿`, `水，执甲拿之`, `水所拿`
    for inv_src in ["唯水是拿", "水，执甲拿之", "水所拿"] {
        let inv_expr = lower_to_comb_expr(inv_src, &slab.view());
        assert!(
            matches!(inv_expr, CombExpr::RoleFlipApply { .. }),
            "{inv_src} must lower to RoleFlipApply, got {inv_expr:?}"
        );
        let rec = step_ok(
            &mut slab,
            &GlyphAction::CombLower {
                glyph: String::from("倒装"),
                span: (36, 39),
                expr: inv_expr,
            },
        );
        assert_eq!(rec.delta.verdict, EpistemicVerdict::Ding, "{inv_src}");
    }

    // 5. `绝其粮道` causative lift -> `SurgicalDo(CausativeLift(FieldProj(AnaphorQi, "粮道"), Atom("绝")))`
    // Push unique focus entry `赵军` (with Zi hierarchy) onto an inner frame so `其` resolves uniquely!
    step_ok(
        &mut slab,
        &GlyphAction::RegisterZi {
            glyph: String::from("母子"),
            span: (39, 42),
            unit: ZiUnit::new(ZiId(1), "大军母子", None),
        },
    );
    step_ok(
        &mut slab,
        &GlyphAction::RegisterZi {
            glyph: String::from("子"),
            span: (42, 45),
            unit: ZiUnit::new(ZiId(2), "赵军", Some(ZiId(1))),
        },
    );
    let sd_zhao = slab.view().world().focus_stack.current_scope_depth() + 1;
    let oi_zhao = slab.view().world().focus_stack.next_order_idx;
    step_ok(
        &mut slab,
        &GlyphAction::FocusScope {
            glyph: String::from("临"),
            span: (45, 48),
            push_frame: true,
            pop_frame: false,
            entries: vec![FocusEntry {
                name: String::from("赵军"),
                domain: String::from("军"),
                weight: 1,
                scope_depth: sd_zhao,
                order_idx: oi_zhao,
                origin: FocusOrigin::ObjectDecl,
            }],
            verdict: EpistemicVerdict::Ding,
            events: Vec::new(),
        },
    );

    let jue_expr = lower_to_comb_expr("绝其粮道", &slab.view());
    assert!(
        matches!(
            &jue_expr,
            CombExpr::SurgicalDo { op, .. }
            if matches!(op.as_ref(), CombExpr::CausativeLift { effect_pred, .. } if matches!(effect_pred.as_ref(), CombExpr::Atom(a) if a == "绝"))
        ),
        "expected SurgicalDo(CausativeLift(..., 绝)), got {jue_expr:?}"
    );
    let jue_rec = step_ok(
        &mut slab,
        &GlyphAction::CombLower {
            glyph: String::from("绝"),
            span: (48, 51),
            expr: jue_expr,
        },
    );
    assert_eq!(jue_rec.delta.verdict, EpistemicVerdict::Ding);
    assert!(jue_rec.delta.zoom_span.as_ref().is_some_and(|z| z.zoom_commutes_verified));
    assert!(
        !jue_rec.delta.delta_zi.vertical_chain.is_empty(),
        "绝其粮道 must trigger ZiRippleEngine"
    );

    // 6. Arity-driven ZeroEllipsis on ambiguous same-scope candidates -> `缺 [E-WEN4-PRONOUN-AMBIG]`
    let sd = slab.view().world().focus_stack.current_scope_depth() + 1;
    let oi = slab.view().world().focus_stack.next_order_idx;
    step_ok(
        &mut slab,
        &GlyphAction::FocusScope {
            glyph: String::from("临"),
            span: (51, 54),
            push_frame: true,
            pop_frame: false,
            entries: vec![
                FocusEntry {
                    name: String::from("执一"),
                    domain: String::from("执者"),
                    weight: 1,
                    scope_depth: sd,
                    order_idx: oi,
                    origin: FocusOrigin::QuantifierBinder,
                },
                FocusEntry {
                    name: String::from("执二"),
                    domain: String::from("执者"),
                    weight: 1,
                    scope_depth: sd,
                    order_idx: oi + 1,
                    origin: FocusOrigin::QuantifierBinder,
                },
            ],
            verdict: EpistemicVerdict::Ding,
            events: Vec::new(),
        },
    );

    let bare_na = lower_to_comb_expr("拿", &slab.view());
    assert!(matches!(bare_na, CombExpr::SurgicalDo { ref args, .. } if args.len() == 2));
    let ell_rec = step_ok(
        &mut slab,
        &GlyphAction::CombLower {
            glyph: String::from("拿"),
            span: (54, 57),
            expr: bare_na,
        },
    );
    assert_eq!(ell_rec.delta.verdict, EpistemicVerdict::Que);
    assert_eq!(
        ell_rec.delta.delta_info.error_code.as_deref(),
        Some(ERROR_PRONOUN_AMBIG)
    );
    assert_eq!(ell_rec.delta.delta_info.pronoun_candidates, vec!["执一", "执二"]);

    // Verify full stream bit-exact fold replay!
    let replayed = fold_replay_deltas(slab.view().frames()).expect("fold replay");
    assert_eq!(replayed, slab.view().roots());
}

#[test]
fn yu_three_regimes_dual_ledger_and_beyond_bound_json_schema() {
    let mut eng = SeedEngine::new();

    // Regime 1: Scientific / Physical approximation (Continuum model)
    let src_sci_ok = "\
立定域曰微粒域，具宏观量、离散分子碰撞皆属自然数。
立定域曰连续域，具宏观量属自然数。
立定曰气团，属微粒域。
立喻曰连续喻，自微粒域至连续域，契宏观量，裂离散分子碰撞、粘滞耗散，量容百分之一。
令连续象为连续喻喻气团。
由连续象得宏观量。";
    let res_sci_ok = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("sci_ok")), ("text", V::from(src_sci_ok))]),
    );
    assert_eq!(res_sci_ok.str("verdict"), Some("定"), "{res_sci_ok:?}");
    assert!(res_sci_ok.list("error_codes").is_empty());
    let ledgers = res_sci_ok.list("yu_ledgers");
    assert_eq!(ledgers.len(), 1);
    assert_eq!(ledgers[0].str("yu_name"), Some("连续喻"));
    assert_eq!(ledgers[0].str("source_domain"), Some("微粒域"));
    assert_eq!(ledgers[0].str("target_domain"), Some("连续域"));
    assert_eq!(ledgers[0].str("lax_slack"), Some("1/100"));

    // Verify `ZoomSpan` on `施喻`/`令...为...喻...` has 4 L0 micro-frames (`映 -> 境 -> 分 -> 量`)
    let apply_frame = res_sci_ok
        .list("frames")
        .iter()
        .find(|f| {
            f.str("operator_kind")
                .is_some_and(|k| k.starts_with("L1.YuLaxFunctor.Apply"))
        })
        .expect("must have YuLaxFunctor.Apply frame");
    let zspan = apply_frame.get("zoom_span").expect("zoom_span");
    assert_eq!(zspan.get("zoom_commutes_verified"), Some(&V::Bool(true)));
    assert_eq!(zspan.list("micro_frames").len(), 4);

    // Scientific violation: deduce discarded `离散分子碰撞` -> `悖 [E-YU-BEYOND-BOUND]`
    let src_sci_bad = format!("{src_sci_ok}\n由连续象得离散分子碰撞。");
    let res_sci_bad = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("sci_bad")), ("text", V::from(src_sci_bad.as_str()))]),
    );
    assert_eq!(res_sci_bad.str("verdict"), Some("悖"), "{res_sci_bad:?}");
    assert!(res_sci_bad
        .list("error_codes")
        .iter()
        .any(|c| c.string() == Some(ERROR_YU_BEYOND_BOUND)));
    let viols = res_sci_bad.list("yu_boundary_violations");
    assert_eq!(viols.len(), 1);
    assert_eq!(viols[0].str("error_code"), Some(ERROR_YU_BEYOND_BOUND));
    assert_eq!(viols[0].str("label"), Some(LABEL_YU_BEYOND_BOUND));
    assert_eq!(viols[0].str("yu_name"), Some("连续喻"));
    assert_eq!(viols[0].str("target_entity"), Some("连续象"));
    assert_eq!(viols[0].str("offending_dim"), Some("离散分子碰撞"));

    // Regime 2: Cross-disciplinary analogy (Fishery Commons <-> RL Reward)
    let src_cross = "\
立定域曰渔场域，具耗不逾补、生态再生极皆属自然数。
立定域曰奖赏域，具耗不逾补属自然数。
立定曰公海渔场，属渔场域。
立喻曰渔奖喻，自渔场域至奖赏域，契耗不逾补，裂生态再生极、生物不可逆灭绝。
施喻渔奖喻于公海渔场为奖赏象。
由奖赏象得耗不逾补。
由奖赏象得生态再生极。";
    let res_cross = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("cross")), ("text", V::from(src_cross))]),
    );
    assert_eq!(res_cross.str("verdict"), Some("悖"));
    assert_eq!(
        res_cross.list("yu_boundary_violations")[0].str("offending_dim"),
        Some("生态再生极")
    );

    // Regime 3: Poetic / Metaphor transformation (Emotion <-> Flame)
    let src_poet = "\
立定域曰焰火域，具炽烈度、质量守恒皆属自然数。
立定域曰情意域，具炽烈度属自然数。
立定曰炉焰，属焰火域。
立喻曰情焰喻，自焰火域至情意域，契炽烈度、耗散趋减，裂质量守恒、物理灰烬。
令心焰为情焰喻喻炉焰。
由心焰得炽烈度。
由心焰得质量守恒。";
    let res_poet = call_engine(
        &mut eng,
        10,
        &V::object(&[("session_id", V::from("poet")), ("text", V::from(src_poet))]),
    );
    assert_eq!(res_poet.str("verdict"), Some("悖"));
    assert_eq!(
        res_poet.list("yu_boundary_violations")[0].str("offending_dim"),
        Some("质量守恒")
    );

    // Verify fold replay on all three regimes!
    for (id, text) in [
        ("sci", src_sci_bad.as_str()),
        ("cross", src_cross),
        ("poet", src_poet),
    ] {
        let mut ws = SessionWorkspace::new(id);
        update_session_text(&mut ws, text, &UpdateOptions::default());
        let (a, r) = verify_fold_replay_exact(&ws).expect("fold replay");
        assert_eq!(a, r, "fold mismatch on {id}");
    }
}

#[test]
fn yu_composition_monotonicity_and_alias_bypass_rejection() {
    // 1. Algebraic `yu_compose` laws: shrinking `契`, monotone `▼ 裂蕴`, exact `BigRat` `lax_slack`
    let yu1 = YuDualLedger {
        yu_name: String::from("喻甲"),
        source_domain: String::from("甲域"),
        target_domain: String::from("乙域"),
        preserved_qi: vec![String::from("保一"), String::from("保二")],
        discarded_lieyun: vec![String::from("弃一")],
        lax_slack: Some(BigRat::from_decimal_or_frac("1/4").unwrap()),
        dim_map: vec![(String::from("保一"), String::from("中保一"))],
    };
    let yu2 = YuDualLedger {
        yu_name: String::from("喻乙"),
        source_domain: String::from("乙域"),
        target_domain: String::from("丙域"),
        preserved_qi: vec![String::from("中保一")],
        discarded_lieyun: vec![String::from("保二"), String::from("弃二")],
        lax_slack: Some(BigRat::from_decimal_or_frac("1/6").unwrap()),
        dim_map: vec![],
    };
    let comp = yu_compose(&yu1, &yu2).expect("compose");
    assert_eq!(comp.source_domain, "甲域");
    assert_eq!(comp.target_domain, "丙域");
    assert_eq!(comp.preserved_qi, vec!["保一"]);
    assert!(comp.discarded_lieyun.contains(&String::from("弃一")));
    assert!(comp.discarded_lieyun.contains(&String::from("保二")));
    assert!(comp.discarded_lieyun.contains(&String::from("弃二")));
    assert_eq!(
        comp.lax_slack.as_ref().map(BigRat::to_display).as_deref(),
        Some("5/12")
    );

    // Domain mismatch rejected cleanly
    assert!(yu_compose(&yu2, &yu1).is_err());

    // 2. Alias bypass rejection: multi-hop `令` alias, `者` carrier, `所` image, chained `喻₂∘喻₁`, and `立律曰` theorem!
    let mut eng = SeedEngine::new();
    let bypass_cases = [
        (
            "alias_multihop",
            "\
立定域曰源域，具保维、弃维皆属自然数。
立定域曰靶域，具保维属自然数。
立定曰原物，属源域。
立喻曰甲喻，自源域至靶域，契保维，裂弃维。
令初靶为甲喻喻原物。
令别一为初靶。
令别二为别一。
由别二得弃维。",
        ),
        (
            "zhe_carrier_bypass",
            "\
立定域曰源域，具保维、弃维皆属自然数。
立定域曰靶域，具保维属自然数。
立定曰原物，属源域。
立喻曰甲喻，自源域至靶域，契保维，裂弃维。
令初靶为甲喻喻原物。
初靶者。
立定曰新象，属初靶者。
由新象得弃维。",
        ),
        (
            "suo_image_bypass",
            "\
立定域曰源域，具保维、弃维皆属自然数。
立定域曰靶域，具保维属自然数。
立定曰原物，属源域。
立喻曰甲喻，自源域至靶域，契保维，裂弃维。
令初靶为甲喻喻原物。
令所观为初靶所观。
由所观得弃维。",
        ),
        (
            "chained_compose_bypass",
            "\
立定域曰甲域，具保一、弃一、弃二皆属自然数。
立定域曰乙域，具保一、弃二皆属自然数。
立定域曰丙域，具保一属自然数。
立定曰初物，属甲域。
立喻曰喻一，自甲域至乙域，契保一、弃二，裂弃一，量容四分之一。
立喻曰喻二，自乙域至丙域，契保一，裂弃二，量容六分之一。
令中象为喻一喻初物。
令终象为喻二喻中象。
由终象得弃一。",
        ),
        (
            "lilu_theorem_bypass",
            "\
立定域曰源域，具保维、弃维皆属自然数。
立定域曰靶域，具保维属自然数。
立定曰原物，属源域。
立喻曰甲喻，自源域至靶域，契保维，裂弃维。
令初靶为甲喻喻原物。
立律曰偷渡弃维：由初靶得弃维。证：由初靶，得弃维。毕。",
        ),
    ];

    for (name, src) in bypass_cases {
        let res = call_engine(
            &mut eng,
            10,
            &V::object(&[("session_id", V::from(name)), ("text", V::from(src))]),
        );
        assert_eq!(
            res.str("verdict"),
            Some("悖"),
            "bypass {name} MUST be blocked with 悖, got {res:?}"
        );
        assert!(
            res.list("error_codes")
                .iter()
                .any(|c| c.string() == Some(ERROR_YU_BEYOND_BOUND)),
            "bypass {name} MUST emit E-YU-BEYOND-BOUND"
        );
        assert!(
            res.get("first_unreasonable_idx")
                .and_then(|v| v.usize().ok())
                .is_some(),
            "bypass {name} must set first_unreasonable_idx"
        );

        let mut ws = SessionWorkspace::new(name);
        update_session_text(&mut ws, src, &UpdateOptions::default());
        let (a, r) = verify_fold_replay_exact(&ws).expect("fold replay");
        assert_eq!(a, r, "fold mismatch on {name}");
    }

    // 3. Direct `check_yu_boundary` on slab with `YuActionKind`
    let mut slab = SessionSlab::new();
    let p_decl = propose_delta(
        &GlyphAction::YuAnalogy {
            glyph: String::from("喻"),
            span: (0, 3),
            op: YuActionKind::Declare(yu1.clone()),
        },
        &slab.view(),
    );
    commit_delta(&mut slab, &p_decl).expect("decl yu1");
    let p_app = propose_delta(
        &GlyphAction::YuAnalogy {
            glyph: String::from("喻"),
            span: (3, 6),
            op: YuActionKind::Apply {
                yu_name: String::from("喻甲"),
                source_entity: String::from("源物"),
                target_alias: Some(String::from("靶物")),
            },
        },
        &slab.view(),
    );
    let app_rec = commit_delta(&mut slab, &p_app).expect("apply yu1");
    assert_eq!(app_rec.delta.polarity, InfoPolarity::CoarsenForget);
    assert!(matches!(
        check_yu_boundary(slab.view().world(), "靶物", "保一"),
        YuQueryOutcome::Preserved { .. }
    ));
    assert!(matches!(
        check_yu_boundary(slab.view().world(), "靶物", "弃一"),
        YuQueryOutcome::BeyondBound(_)
    ));
}

#[test]
fn alpha_permutation_invariance_25_rounds_combinator_and_yu() {
    let mut rng = XorShift64(0x2026_1210_A1FA_5EEDu64);
    let mut pool = vec![
        "庚域", "辛域", "壬域", "癸域", "子象", "丑象", "寅象", "卯象", "辰维", "巳维", "午维",
        "未维", "申喻", "酉喻", "戌别", "亥别", "乾算", "坤算", "震介", "巽介", "坎器", "离器",
    ];

    let mut eng = SeedEngine::new();
    for round in 0..25usize {
        rng.shuffle(&mut pool);
        let d_src = format!("{}{}", pool[0], round);
        let d_mid = format!("{}{}", pool[1], round);
        let d_tgt = format!("{}{}", pool[2], round);
        let obj_s = format!("{}{}", pool[3], round);
        let alias1 = format!("{}{}", pool[4], round);
        let alias2 = format!("{}{}", pool[5], round);
        let dim_qi = format!("{}{}", pool[6], round);
        let dim_d1 = format!("{}{}", pool[7], round);
        let dim_d2 = format!("{}{}", pool[8], round);
        let yu1 = format!("{}{}", pool[9], round);
        let yu2 = format!("{}{}", pool[10], round);
        let mid_o = format!("{}{}", pool[11], round);

        // 1. Clean `契` derivation -> always `定`
        let src_ok = format!(
            "\
立定域曰{d_src}，具{dim_qi}、{dim_d1}、{dim_d2}皆属自然数。
立定域曰{d_mid}，具{dim_qi}、{dim_d2}皆属自然数。
立定域曰{d_tgt}，具{dim_qi}属自然数。
立定曰{obj_s}，属{d_src}。
立喻曰{yu1}，自{d_src}至{d_mid}，契{dim_qi}、{dim_d2}，裂{dim_d1}，量容三分之一。
立喻曰{yu2}，自{d_mid}至{d_tgt}，契{dim_qi}，裂{dim_d2}，量容六分之一。
令{mid_o}为{yu1}喻{obj_s}。
令{alias1}为{yu2}喻{mid_o}。
令{alias2}为{alias1}。
由{alias2}得{dim_qi}。"
        );
        let ok_res = call_engine(
            &mut eng,
            10,
            &V::object(&[
                ("session_id", V::String(format!("alpha_ok_{round}"))),
                ("text", V::String(src_ok.clone())),
            ]),
        );
        assert_eq!(ok_res.str("verdict"), Some("定"), "round {round} ok failed");
        assert!(ok_res.list("yu_boundary_violations").is_empty());
        // Composed slack 1/3 + 1/6 = 1/2 exact!
        assert!(
            ok_res
                .list("yu_ledgers")
                .iter()
                .any(|l| l.str("lax_slack") == Some("1/2")),
            "round {round} composed slack must equal 1/2"
        );

        // 2. Discarded `dim_d1` (dropped in first `喻`) queried through chained alias -> always `悖 [E-YU-BEYOND-BOUND]`
        let src_bad = format!("{src_ok}\n由{alias2}得{dim_d1}。");
        let bad_res = call_engine(
            &mut eng,
            10,
            &V::object(&[
                ("session_id", V::String(format!("alpha_bad_{round}"))),
                ("text", V::String(src_bad.clone())),
            ]),
        );
        assert_eq!(bad_res.str("verdict"), Some("悖"), "round {round} bad must be 悖");
        assert!(bad_res
            .list("error_codes")
            .iter()
            .any(|c| c.string() == Some(ERROR_YU_BEYOND_BOUND)));
        assert_eq!(
            bad_res.list("yu_boundary_violations")[0].str("offending_dim"),
            Some(dim_d1.as_str())
        );

        // 3. Combinator pronoun tie α-invariance -> always `缺 [E-WEN4-PRONOUN-AMBIG]`
        let v1 = format!("{}甲", pool[12]);
        let v2 = format!("{}乙", pool[13]);
        let src_tie = format!(
            "\
立定域曰{d_tgt}，具{dim_qi}属自然数。
立律曰探歧{round}：凡{v1}、{v2}属{d_tgt}，若其之{dim_qi}逾零，则{v1}之{dim_qi}逾零。
证：由其之{dim_qi}逾零，得{v1}之{dim_qi}逾零。毕。"
        );
        let tie_res = call_engine(
            &mut eng,
            10,
            &V::object(&[
                ("session_id", V::String(format!("alpha_tie_{round}"))),
                ("text", V::String(src_tie)),
            ]),
        );
        assert_eq!(tie_res.str("verdict"), Some("缺"), "round {round} tie must be 缺");
        assert!(tie_res
            .list("error_codes")
            .iter()
            .any(|c| c.string() == Some(ERROR_PRONOUN_AMBIG)));

        // Verify fold replay exactness on `src_bad` every round!
        let mut ws = SessionWorkspace::new(format!("alpha_replay_{round}"));
        update_session_text(&mut ws, &src_bad, &UpdateOptions::default());
        let (a, r) = verify_fold_replay_exact(&ws).expect("fold replay");
        assert_eq!(a, r, "round {round} fold replay mismatch");
    }
}
