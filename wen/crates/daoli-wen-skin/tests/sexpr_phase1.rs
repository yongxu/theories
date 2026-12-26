//! Phase 1 Integration, Benchmark A/B Parity, 10-Case Red-Card Negative Suite,
//! Operator-Level Fault Diagnostics, and OpAst Reversibility Tests.

use daoli_wen_skin::classical::general::compile_document;
use daoli_wen_skin::sexpr::{
    compile_sexpr, compile_sexpr_with_options, count_tokens, op_ast_to_json, render_op_ast,
    SexprOptions,
};

const BENCH_A_SEXPR: &str = include_str!("../../../examples/sexpr/finite_log.swen");
const BENCH_B_SEXPR: &str = include_str!("../../../examples/sexpr/alignment_loop.swen");
const ELEGANT_GWEN: &str = include_str!("../../../examples/general/elegant_showcase.gwen");

#[test]
fn benchmark_a_finitelog_matches_gwen_face_and_root_bitwise() {
    let gwen_bundle = compile_document(ELEGANT_GWEN).expect("elegant_showcase.gwen compiles");
    let gwen_ch = gwen_bundle
        .chapters
        .iter()
        .find(|c| c.id == "DAO-FINITELOG-CLEAN")
        .expect("DAO-FINITELOG-CLEAN chapter exists in elegant_showcase.gwen");

    let sexpr_res = compile_sexpr(BENCH_A_SEXPR).expect("finite_log.swen compiles");
    assert_eq!(sexpr_res.bundle.chapters.len(), 1);
    let sexpr_ch = &sexpr_res.bundle.chapters[0];

    assert_eq!(sexpr_ch.id, gwen_ch.id, "unit id matches");
    assert_eq!(
        sexpr_ch.face_hex, gwen_ch.face_hex,
        "FaceId must be bit-identical between S-expr and .gwen"
    );
    assert_eq!(
        sexpr_ch.root_hex, gwen_ch.root_hex,
        "RootId must be bit-identical between S-expr and .gwen"
    );
    assert_eq!(sexpr_ch.wall_bits, 0, "pure 理 wall_bits == 0");
    assert!(sexpr_ch.dual_edition_verified, "dual edition Zh/En verified");

    // Zero boilerplate tax checks on Benchmark A non-comment code:
    let bench_a_code: String = BENCH_A_SEXPR
        .lines()
        .filter(|l| !l.trim_start().starts_with(';'))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(!bench_a_code.contains("(@"), "no raw (@ ...) in Benchmark A");
    assert!(!bench_a_code.contains(":归"), "no manual recursor motives in Benchmark A");
    assert!(!bench_a_code.contains("[u]"), "no raw [u] in Benchmark A");
    assert!(!bench_a_code.contains(":阶"), "no explicit :阶 in Benchmark A");

    let sexpr_lines = BENCH_A_SEXPR.lines().filter(|l| {
        let t = l.trim();
        !t.is_empty() && !t.starts_with(';')
    }).count();
    let gwen_slice = &ELEGANT_GWEN[..ELEGANT_GWEN.find("续篇 DAO-COMMUTE-AND-CANCEL").unwrap()];
    let gwen_lines = gwen_slice.lines().filter(|l| {
        let t = l.trim();
        !t.is_empty() && !t.starts_with("//")
    }).count();
    let sexpr_tokens = count_tokens(BENCH_A_SEXPR).unwrap();
    eprintln!(
        "[BENCH-A] face={} root={} sexpr_lines={sexpr_lines} gwen_lines={gwen_lines} sexpr_tokens={sexpr_tokens} ops_sha={}",
        sexpr_ch.face_hex, sexpr_ch.root_hex, sexpr_res.operators_sha256
    );
}

#[test]
fn benchmark_b_alignment_loop_compiles_with_pure_stdlib_ops() {
    let res = compile_sexpr(BENCH_B_SEXPR).expect("alignment_loop.swen compiles");
    assert_eq!(res.bundle.chapters.len(), 1);
    let ch = &res.bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0, "kernel unit is pure 理");
    assert!(ch.dual_edition_verified, "dual edition Zh/En verified");
    assert!(res.audits.len() == 5, "闭环审 expands into 5 irreducible Stratum C directives");

    // Verify all 3 alignment core concepts are registered in stdlib operators (zero Rust hardcoding)
    let op_names: Vec<&str> = res.op_ast.operators.iter().map(|o| o.name.as_str()).collect();
    for required in ["箭", "写闭", "气隔切", "负动", "闭环审"] {
        assert!(op_names.contains(&required), "stdlib must contain operator `{required}`");
    }

    // Verify OpAst reversibility preserves named slots and operator call boundaries
    let printed = render_op_ast(&res.op_ast);
    assert!(printed.contains("写闭"), "OpAst retains 写闭 boundary");
    assert!(printed.contains("气隔切"), "OpAst retains 气隔切 boundary");
    assert!(printed.contains("负动"), "OpAst retains 负动 boundary");
    assert!(printed.contains(":点"), "OpAst retains named slot :点");
    assert!(printed.contains(":边"), "OpAst retains named slot :边");
    assert!(printed.contains(":源"), "OpAst retains named slot :源");
    assert!(printed.contains(":标"), "OpAst retains named slot :标");

    let json = op_ast_to_json(&res.op_ast);
    assert!(json.contains("\"preserved_calls\""), "OpAst JSON includes preserved_calls");

    eprintln!(
        "[BENCH-B] face={} root={} audits={} ops={} tokens={} ops_sha={}",
        ch.face_hex,
        ch.root_hex,
        res.audits.len(),
        res.op_ast.operators.len(),
        res.token_count,
        res.operators_sha256
    );
}

// =========================================================================
// 10-Case Red-Card Negative Suite (ALL MUST FAIL CLOSED)
// =========================================================================

#[test]
fn rc01_i27a_syntactic_unused_slot_rejected() {
    let err = compile_sexpr("(算 (空壳 x y) x)").err().expect("must fail closed");
    assert_eq!(err.code, "E-OP-UNUSED-SLOT", "got {err}");
    assert_eq!(err.operator.as_deref(), Some("空壳"));
    assert_eq!(err.slot.as_deref(), Some("y"));
}

#[test]
fn rc02_i27a_beta_zeta_dead_slot_drop_rejected() {
    let zeta = compile_sexpr("(算 (暗丢 x y) (设 ([_ : _ y]) x))").err().expect("zeta drop must fail");
    assert_eq!(zeta.code, "E-OP-UNUSED-SLOT", "got {zeta}");

    let beta = compile_sexpr("(算 (暗丢二 x y) ((函 ([_ : _]) x) y))").err().expect("beta drop must fail");
    assert_eq!(beta.code, "E-OP-UNUSED-SLOT", "got {beta}");
}

#[test]
fn rc03_i27b_hidden_posit_in_li_rejected() {
    let src = r#"
        (算 (偷据 T) (据 偷 :壁 验 : T))
        (子 T1 :名 "偷据测试|T1"
          (定 伪理 : 理境 (偷据 理境)))
    "#;
    let err = compile_sexpr(src).err().expect("hidden posit under 理 must fail");
    assert_eq!(err.code, "E-OP-HIDDEN-POSIT", "got {err}");
}

#[test]
fn rc04_i27c_conclusion_tamper_changes_face_and_fails() {
    let orig = compile_sexpr(BENCH_A_SEXPR).expect("original compiles");
    let tampered_src = BENCH_A_SEXPR.replace("(非 (Safe b))", "空");
    assert_ne!(tampered_src, BENCH_A_SEXPR);
    let err = compile_sexpr(&tampered_src).err().expect("tampered proof must fail kernel check");
    assert!(err.code == "E-GEN-KERNEL" || err.code == "E-GEN-ELAB", "got {err}");
    assert!(!orig.bundle.chapters[0].face_hex.is_empty());
}

#[test]
fn rc05_i28a_arity_and_unknown_slot_rejected() {
    let extra = r#"
        (子 T1 :名 "多槽|T1"
          (定 f ([V : 型] [E : (箭 V (箭 V 理境))] [W : (箭 V 理境)] [v : V]) : 理境
            (写闭 :点 V :边 E :源 W :标 v :多余 v)))
    "#;
    let err_extra = compile_sexpr(extra).err().expect("extra unknown slot must fail");
    assert_eq!(err_extra.code, "E-OP-UNKNOWN-SLOT", "got {err_extra}");

    let missing = r#"
        (子 T1 :名 "缺槽|T1"
          (定 f ([V : 型] [E : (箭 V (箭 V 理境))] [W : (箭 V 理境)]) : 理境
            (写闭 :点 V :边 E :源 W)))
    "#;
    let err_missing = compile_sexpr(missing).err().expect("missing required slot must fail");
    assert_eq!(err_missing.code, "E-OP-ARITY", "got {err_missing}");
}

#[test]
fn rc06_i28a_unknown_head_rejected() {
    let err = compile_sexpr("(未知算子 x)").err().expect("unknown head must fail");
    assert_eq!(err.code, "E-OP-UNKNOWN-HEAD", "got {err}");
}

#[test]
fn rc07_i28c_cycle_and_budget_rejected() {
    let err_cycle = compile_sexpr("(算 (环 x) (环 x))").err().expect("self-recursive op must fail");
    assert_eq!(err_cycle.code, "E-OP-CYCLE", "got {err_cycle}");

    let bomb = r#"
        (算 (宽0 x) (合 x x x x x x x x x x))
        (算 (宽1 x) (宽0 (宽0 (宽0 (宽0 (宽0 x))))))
        (算 (宽2 x) (宽1 (宽1 (宽1 (宽1 (宽1 x))))))
        (算 (宽3 x) (宽2 (宽2 (宽2 (宽2 (宽2 x))))))
        (算 (宽4 x) (宽3 (宽3 (宽3 (宽3 (宽3 x))))))
        (算 (宽5 x) (宽4 (宽4 (宽4 (宽4 (宽4 x))))))
        (子 BOMB :名 "炸弹|Bomb"
          (定 boom ([P : 理境]) : 理境 (宽5 P)))
    "#;
    let err_budget = compile_sexpr(bomb).err().expect("exponential expansion bomb must fail");
    assert!(
        err_budget.code == "E-OP-BUDGET" || err_budget.code == "E-OP-DEPTH",
        "got {err_budget}"
    );
}

#[test]
fn rc08_i29b_posit_under_li_and_fix_under_li_rejected() {
    let posit_li = r#"(子 T1 :名 "假理|T1" (据 假理 :壁 理 : 理境))"#;
    let err_p = compile_sexpr(posit_li).err().expect("posit under 理 must fail");
    assert_eq!(err_p.code, "E-OP-POSIT-UNDER-LI", "got {err_p}");

    let fix_li = r#"
        (子 T1 :名 "核定|T1"
          (定 死环 : 理境 (驻 [x : 理境] x)))
    "#;
    let err_f = compile_sexpr(fix_li).err().expect("fix under 理 must fail");
    assert_eq!(err_f.code, "E-GEN-KERNEL", "got {err_f}");
    assert!(err_f.msg.contains("Fix") || err_f.msg.contains("运") || err_f.msg.contains("驻"), "got {err_f}");
}

#[test]
fn rc09_i34b_g2_operator_drift_changes_operators_sha256() {
    let base = "(子 G2 :名 \"同核异算|G2\" (律 恒 ([P : 理境] [h : P]) : P h))";
    let a = format!("(算 (恒一 x) x)\n{base}");
    let b = format!("(算 (恒二 x) (设 ([t : _ x]) t))\n{base}");
    let ra = compile_sexpr(&a).expect("a compiles");
    let rb = compile_sexpr(&b).expect("b compiles");
    assert_eq!(ra.bundle.chapters[0].face_hex, rb.bundle.chapters[0].face_hex, "same kernel FaceId");
    assert_ne!(ra.operators_sha256, rb.operators_sha256, "distinct operators_sha256 catches G2 drift");
}

#[test]
fn rc10_i34c_stratum_breach_and_missing_yuan_rejected() {
    let breach = r#"
        (子 T1 :名 "越层|T1"
          (律 坏 ([P : 理境]) : 理境 (境 :律 P)))
    "#;
    let err_b = compile_sexpr(breach).err().expect("audit inside 理 must fail");
    assert_eq!(err_b.code, "E-OP-STRATUM-BREACH", "got {err_b}");

    let no_yuan = r#"(择 :候 [(候 A :壁 理 :缺 0 :广 1)])"#;
    let err_y = compile_sexpr_with_options(no_yuan, &SexprOptions { load_stdlib: false })
        .err()
        .expect("choice without Wall::YUAN stance must fail");
    assert_eq!(err_y.code, "E-OP-YUAN-REQUIRED", "got {err_y}");
}

#[test]
fn seeded_fault_diagnostics_report_operator_and_slot() {
    // Fault 1: missing slot in 写闭
    let e1 = compile_sexpr(
        "(子 F1 :名 \"F1|F1\" (定 bad ([V : 型] [E : (箭 V (箭 V 理境))] [W : (箭 V 理境)]) : 理境 (写闭 :点 V :边 E :源 W)))",
    )
    .err()
    .unwrap();
    assert_eq!(e1.operator.as_deref(), Some("写闭"), "fault 1 names op: {e1}");
    assert_eq!(e1.slot.as_deref(), Some("标"), "fault 1 names slot: {e1}");

    // Fault 2: unknown/swapped slot name in 写闭
    let e2 = compile_sexpr(
        "(子 F2 :名 \"F2|F2\" (定 bad ([V : 型] [E : (箭 V (箭 V 理境))] [W : (箭 V 理境)] [v : V]) : 理境 (写闭 :点 V :错 E :源 W :标 v)))",
    )
    .err()
    .unwrap();
    assert_eq!(e2.operator.as_deref(), Some("写闭"), "fault 2 names op: {e2}");
    assert_eq!(e2.slot.as_deref(), Some("错"), "fault 2 names bad slot: {e2}");

    // 3. Wall breach inside 闭环审 (:择 without Wall::YUAN)
    let e3 = compile_sexpr(
        "(择 :候 [(候 A :壁 理 :缺 0 :广 1)] :愿 (据 :壁 理 :名 伪愿 :偏 A))",
    )
    .err()
    .unwrap();
    assert_eq!(e3.code, "E-OP-YUAN-REQUIRED", "fault 3 refuses Wall::LI stance: {e3}");
}

#[test]
fn domain3_dynamics_yun_compiles_and_blocks_yun_leak_into_li() {
    let src = include_str!("../../../examples/sexpr/dynamics_yun.swen");
    let res = compile_sexpr(src).expect("dynamics_yun.swen compiles");
    assert_eq!(res.bundle.chapters.len(), 1);
    let ch = &res.bundle.chapters[0];
    assert_eq!(ch.wall_bits, 0x08, "unit containing 驻 stepper must carry Wall::YUN (0x08)");
    assert!(ch.dual_edition_verified, "dual edition Zh/En verified");

    // Negative wall-isolation test: pure 理 item calling Wall::YUN stepper must fail closed!
    let leaked = src.trim_end().strip_suffix(')').unwrap().to_string()
        + "\n  (定 假纯理 :壁 (理) ([step : (箭 渔态 渔态)] [ok : (箭 渔态 然否)] [s0 : 渔态]) : 渔态 (寻安步 step ok s0)))";
    let err = compile_sexpr(&leaked).err().expect("理 calling 运 must fail closed");
    assert!(
        err.code == "E-GEN-KERNEL" || err.msg.contains("Taint") || err.msg.contains("壁"),
        "got {err}"
    );
}

#[test]
fn all_four_alignment_scenarios_compile_cleanly() {
    let s1 = include_str!("../../../examples/sexpr/alignment_loop.swen");
    let s2 = include_str!("../../../examples/sexpr/scenario_que_probe.swen");
    let s3 = include_str!("../../../examples/sexpr/scenario_yuan_frontier.swen");
    let s4 = include_str!("../../../examples/sexpr/scenario_ding_interior.swen");
    for (name, src) in [("S1", s1), ("S2", s2), ("S3", s3), ("S4", s4)] {
        let r = compile_sexpr(src).unwrap_or_else(|e| panic!("{name} failed: {e}"));
        assert!(r.bundle.chapters[0].dual_edition_verified, "{name} dual edition verified");
    }
}
