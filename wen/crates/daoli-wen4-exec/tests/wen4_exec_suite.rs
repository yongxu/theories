//! Integration & determinism test suite for `daoli-wen4-exec`.

use std::fs;
use std::path::PathBuf;

use daoli_wen4_exec::{
    check_wen4_hygiene, compile_wen4_to_wasm, parse_wen4_sources, verify_zero_import_zero_float,
    ExecError,
};

fn wen_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
}

const KERNEL_FILES: [&str; 6] = [
    "核格壁.wen4",
    "核施域.wen4",
    "核层阶.wen4",
    "核项归约.wen4",
    "核境校验.wen4",
    "核证解码.wen4",
];

const COMPILER_FILES: [&str; 6] = [
    "编词法.wen4",
    "编句法.wen4",
    "编一动擦除.wen4",
    "编规范形.wen4",
    "编机码发射.wen4",
    "编主入口.wen4",
];

fn load_dir_sources(subdir: &str, files: &[&str]) -> Vec<(String, String)> {
    let dir = wen_root().join(subdir);
    files
        .iter()
        .map(|f| {
            let content = fs::read_to_string(dir.join(f))
                .unwrap_or_else(|e| panic!("failed to read {}/{}: {}", subdir, f, e));
            ((*f).to_string(), content)
        })
        .collect()
}

#[test]
fn test_hygiene_rejects_western_skeleton_and_retired_tokens() {
    assert!(matches!(
        check_wen4_hygiene("立运曰甲(乙)：返乙。乃止。"),
        Err(ExecError::WesternSkeletonForbidden { .. })
    ));
    assert!(matches!(
        check_wen4_hygiene("立运曰甲，入x属自然数：返零。乃止。"),
        Err(ExecError::WesternSkeletonForbidden { .. })
    ));
    for retired in ["并证", "称", "迭", "略", "谬", "化"] {
        let src = format!("立运曰甲：令乙为{}；返乙。乃止。", retired);
        assert!(
            matches!(
                check_wen4_hygiene(&src),
                Err(ExecError::RetiredLegacyToken { .. })
            ),
            "expected retired token `{}` to be rejected",
            retired
        );
    }
    // `细化` (DECL-05) and quoted literal strings MUST be allowed.
    check_wen4_hygiene("辞曰「允许括号(test)与并证于引文内。」立运曰细化判：返然。乃止。")
        .expect("DECL-05 细化 and quoted passages must pass hygiene");
}

#[test]
fn test_c07_cross_wall_totality_leak_rejected() {
    let src = fs::read_to_string(
        wen_root()
            .join("tests")
            .join("wen4_corpus")
            .join("07_cross_wall_totality_leak.wen4"),
    )
    .expect("read 07");
    let err = compile_wen4_to_wasm(&[("07_cross_wall_totality_leak.wen4", &src)])
        .expect_err("07 must trigger E-TOTALITY-LEAK");
    assert_eq!(err.code(), "E-TOTALITY-LEAK");
}

#[test]
fn test_c08_turing_gcd_compiles_deterministically() {
    let src = fs::read_to_string(
        wen_root()
            .join("tests")
            .join("wen4_corpus")
            .join("08_turing_gcd_subtractive.wen4"),
    )
    .expect("read 08");
    let first =
        compile_wen4_to_wasm(&[("08_turing_gcd_subtractive.wen4", &src)]).expect("compile 08");
    assert_eq!(first.exported_fn_names, vec!["更相减损求等数"]);
    assert!(first.sidecar.wall_taint.has_eff);
    assert!(!first.sidecar.wall_taint.has_s2);
    assert!(!first.sidecar.wall_taint.has_s3);
    assert!(!first.sidecar.wall_taint.has_u);
    verify_zero_import_zero_float(&first.wasm_bytes).expect("zero-import zero-float 08");

    // 10-round byte-for-byte determinism check
    for round in 1..10 {
        let again = compile_wen4_to_wasm(&[("08_turing_gcd_subtractive.wen4", &src)])
            .expect("recompile 08");
        assert_eq!(
            first.wasm_bytes, again.wasm_bytes,
            "08 wasm bytes diverged at round {}",
            round
        );
    }
}

#[test]
fn test_c09_ranked_exec_promote_yong_and_proof_erasure() {
    let src = fs::read_to_string(
        wen_root()
            .join("tests")
            .join("wen4_corpus")
            .join("09_ranked_exec_promote_yong.wen4"),
    )
    .expect("read 09");
    let art =
        compile_wen4_to_wasm(&[("09_ranked_exec_promote_yong.wen4", &src)]).expect("compile 09");
    assert_eq!(art.exported_fn_names, vec!["算器历步"]);
    assert_eq!(art.sidecar.promoted_yong_fns, vec!["算器历步"]);
    assert_eq!(art.sidecar.erased_theorems, vec!["带良基秩升格为用"]);
    // Lawful promotion discharges `has_eff`!
    assert!(!art.sidecar.wall_taint.has_eff);
    verify_zero_import_zero_float(&art.wasm_bytes).expect("zero-import zero-float 09");
}

#[test]
fn test_erasure_preserves_four_axis_wall_taint_when_stripping_proof_params() {
    let src = r#"
闻曰「此乃传闻记录，不可降格为纯理。」
愿曰「向生而行，不可偷渡为定理。」
立运曰带证算步，入初值属自然数、秩证属证项：
  令果为继初值；
  返果。乃止。
"#;
    let parsed = parse_wen4_sources(&[("wall_preserve.wen4", src)]).expect("parse");
    assert_eq!(parsed.exec_fns[0].params.len(), 2);

    let art = compile_wen4_to_wasm(&[("wall_preserve.wen4", src)]).expect("compile");
    assert_eq!(art.sidecar.erased_param_count, 1);
    assert!(art.sidecar.wall_taint.has_u);
    assert!(art.sidecar.wall_taint.has_s3);
    assert!(art.sidecar.wall_taint.has_eff);
    assert!(!art.sidecar.wall_taint.has_s2);
    verify_zero_import_zero_float(&art.wasm_bytes).expect("zero-import zero-float");
}

#[test]
fn test_wen4_kernel_6_files_compile_and_deterministic() {
    let loaded = load_dir_sources("wen4-kernel", &KERNEL_FILES);
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();
    let first = compile_wen4_to_wasm(&refs).expect("compile wen4-kernel");
    assert_eq!(
        first.exported_fn_names.len(),
        75,
        "wen4-kernel should export all 75 立运曰 functions"
    );
    verify_zero_import_zero_float(&first.wasm_bytes).expect("zero-import zero-float kernel");

    for round in 1..10 {
        let again = compile_wen4_to_wasm(&refs).expect("recompile wen4-kernel");
        assert_eq!(
            first.wasm_bytes, again.wasm_bytes,
            "wen4_kernel.wasm bytes diverged at round {}",
            round
        );
    }
}

#[test]
fn test_wen4_compiler_6_files_compile_and_deterministic() {
    let loaded = load_dir_sources("wen4-compiler", &COMPILER_FILES);
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();
    let first = compile_wen4_to_wasm(&refs).expect("compile wen4-compiler");
    assert_eq!(
        first.exported_fn_names.len(),
        141,
        "wen4-compiler should export all 141 立运曰 functions"
    );
    verify_zero_import_zero_float(&first.wasm_bytes).expect("zero-import zero-float compiler");

    for round in 1..10 {
        let again = compile_wen4_to_wasm(&refs).expect("recompile wen4-compiler");
        assert_eq!(
            first.wasm_bytes, again.wasm_bytes,
            "wen4_compiler_stage1.wasm bytes diverged at round {}",
            round
        );
    }
}

#[test]
fn test_combinator_lowering_and_yu_skip_compile_to_zero_import_zero_float_wasm() {
    let src = r#"
立定域曰微粒气，具宏量、离散分子碰撞皆属自然数。
立定域曰连续流，具宏量、离散分子碰撞皆属自然数。
立喻曰连续近似，自微粒气至连续流，契宏量，裂离散分子碰撞。
立运曰加一，入甲属自然数：
  返甲益一。乃止。
立运曰合算，入甲、乙皆属自然数：
  返甲益乙。乃止。
立运曰组合子探针，入初值属自然数：
  令甲为唯初值是加一；
  使甲为以甲合算二；
  令乙为加一于甲；
  返乙。乃止。
"#;
    let art = compile_wen4_to_wasm(&[("comb_yu_probe.wen4", src)])
        .expect("combinator lowering & 立喻曰 skip must compile cleanly");
    assert_eq!(art.exported_fn_names, vec!["加一", "合算", "组合子探针"]);
    verify_zero_import_zero_float(&art.wasm_bytes).expect("zero-import zero-float comb probe");
}
