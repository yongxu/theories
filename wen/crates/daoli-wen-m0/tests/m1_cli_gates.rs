//! End-to-end M1 CLI & mirror-bridge integration gates for `wen_m0`.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

fn wen_m0_bin() -> &'static str {
    env!("CARGO_BIN_EXE_wen_m0")
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("canonicalize repo root")
}

fn run_mirror_bridge(args: &[&str]) -> String {
    let root = repo_root();
    let script = root.join("mirror/m0_draft_bridge.py");
    let out = Command::new("python3")
        .arg("-B")
        .arg(&script)
        .args(args)
        .current_dir(&root)
        .output()
        .expect("spawn python3 mirror/m0_draft_bridge.py");
    assert!(
        out.status.success(),
        "mirror/m0_draft_bridge.py failed ({}): {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).expect("valid utf8 bridge stdout")
}

fn run_wen_m0_stdin(args: &[&str], stdin_payload: &str) -> std::process::Output {
    let root = repo_root();
    let mut child = Command::new(wen_m0_bin())
        .args(args)
        .current_dir(&root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn wen_m0");
    {
        let stdin = child.stdin.as_mut().expect("open child stdin");
        stdin
            .write_all(stdin_payload.as_bytes())
            .expect("write stdin payload");
    }
    child.wait_with_output().expect("wait wen_m0")
}

fn unique_temp_path(name: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system time")
        .as_nanos();
    std::env::temp_dir().join(format!("wen_m0_gate_{}_{}_{}", std::process::id(), nanos, name))
}

#[test]
fn cli_check_receipt_and_live_evolve_on_real_snow_crab_report() {
    let root = repo_root();
    let report = root.join("empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json");
    assert!(report.is_file(), "missing snow crab report at {}", report.display());

    // 1. check-receipt on real snow-crab JSON
    let check_out = Command::new(wen_m0_bin())
        .arg("check-receipt")
        .arg(&report)
        .current_dir(&root)
        .output()
        .expect("run wen_m0 check-receipt");
    assert!(
        check_out.status.success(),
        "check-receipt failed: {}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let check_stdout = String::from_utf8_lossy(&check_out.stdout);
    assert!(check_stdout.contains("status=OK"));
    assert!(check_stdout.contains("schema=EBS-SNOW-CRAB-V1-BALANCE-REJECTION"));
    assert!(check_stdout.contains("phase1_status=PREMISE_REJECTED_VERIFIED"));
    assert!(check_stdout.contains("ratio_exact=28000/2477"));
    assert!(check_stdout.contains("receipt_kind=Refuted"));

    // 2. live-evolve on real snow-crab JSON
    let evolve_out = Command::new(wen_m0_bin())
        .arg("live-evolve")
        .arg(&report)
        .current_dir(&root)
        .output()
        .expect("run wen_m0 live-evolve");
    assert!(
        evolve_out.status.success(),
        "live-evolve failed: {}",
        String::from_utf8_lossy(&evolve_out.stderr)
    );
    let evolve_stdout = String::from_utf8_lossy(&evolve_out.stdout);
    assert!(evolve_stdout.contains("status=EVOLVED_AND_VERIFIED"));
    assert!(evolve_stdout.contains("ratio_exact=28000/2477"));
    assert!(evolve_stdout.contains("jiezi_recovered_keys=non_harvest_mortality"));
    assert!(evolve_stdout.contains("referee_kernel=daoli-kernel-v2"));
    assert!(evolve_stdout.contains("world_cell_cut_verdict=Ding"));
    assert!(evolve_stdout.contains("world_cell_alive=false"));
}

#[test]
fn cli_check_receipt_and_live_evolve_fail_closed_on_invalid_or_non_collision() {
    let root = repo_root();

    // Float-containing JSON must fail closed in check-receipt.
    let float_path = unique_temp_path("float.json");
    fs::write(
        &float_path,
        r#"{"schema":"m0-receipt/v1","status":"verified","bad":1.25}"#,
    )
    .unwrap();
    let bad_out = Command::new(wen_m0_bin())
        .arg("check-receipt")
        .arg(&float_path)
        .current_dir(&root)
        .output()
        .expect("run wen_m0 check-receipt float");
    let _ = fs::remove_file(&float_path);
    assert!(!bad_out.status.success(), "float receipt must fail closed");

    // Verified receipt has no collision -> live-evolve must reject (non-zero).
    let verified_path = unique_temp_path("verified.json");
    fs::write(
        &verified_path,
        r#"{"schema":"m0-receipt/v1","status":"verified","item_name":"蟹湾闭假","digest_hex":"0101010101010101010101010101010101010101010101010101010101010101"}"#,
    )
    .unwrap();
    let no_coll_out = Command::new(wen_m0_bin())
        .arg("live-evolve")
        .arg(&verified_path)
        .current_dir(&root)
        .output()
        .expect("run wen_m0 live-evolve verified");
    let _ = fs::remove_file(&verified_path);
    assert!(
        !no_coll_out.status.success(),
        "verified receipt without collision must not evolve"
    );
    let stderr = String::from_utf8_lossy(&no_coll_out.stderr);
    assert!(stderr.contains("REJECTED_NO_COLLISION"));
}

#[test]
fn cli_ingest_draft_piped_from_real_mirror_bridge() {
    // 1. Free-prose incomplete draft from mirror/m0_draft_bridge.py -> wen_m0 ingest-draft - MUST fail non-zero.
    let incomplete_json = run_mirror_bridge(&[
        "--text",
        "Closed bay balance failed under 2018-2021 snow crab harvest.",
    ]);
    assert!(incomplete_json.contains("\"ready_for_s1\": false"));
    let fail_out = run_wen_m0_stdin(&["ingest-draft", "-"], &incomplete_json);
    assert!(
        !fail_out.status.success(),
        "incomplete draft from mirror bridge must fail closed in wen_m0 ingest-draft"
    );
    let fail_err = String::from_utf8_lossy(&fail_out.stderr);
    assert!(fail_err.contains("NonEmptyMissingKeys"));

    // 2. Complete English 4-key draft from mirror/m0_draft_bridge.py -> wen_m0 ingest-draft - MUST exit 0.
    let complete_en = run_mirror_bridge(&[
        "--text",
        "Cover: EBS-SNOW-CRAB-2018-2021\nToken: open_bay_balance_law\nPrior0: closed_bay_balance_rejected\nAlt: open_bay | exogenous_mortality",
    ]);
    assert!(complete_en.contains("\"ready_for_s1\": true"));
    let ok_en = run_wen_m0_stdin(&["ingest-draft", "-"], &complete_en);
    assert!(
        ok_en.status.success(),
        "complete EN draft failed: {}",
        String::from_utf8_lossy(&ok_en.stderr)
    );
    let ok_en_stdout = String::from_utf8_lossy(&ok_en.stdout);
    assert!(ok_en_stdout.contains("status=ADMITTED"));
    assert!(ok_en_stdout.contains("stream_verdict=Ding"));
    assert!(ok_en_stdout.contains("alt_count=2"));

    // 3. Complete Chinese 4-key draft from mirror/m0_draft_bridge.py -> wen_m0 ingest-draft - MUST exit 0.
    let complete_zh = run_mirror_bridge(&[
        "--text",
        "境: 东白令海雪蟹2018-2021\n言: 开湾平衡律\n前设: 闭湾稳态被驳\n异解: 开湾 | 外损",
    ]);
    assert!(complete_zh.contains("\"ready_for_s1\": true"));
    let ok_zh = run_wen_m0_stdin(&["ingest-draft", "-"], &complete_zh);
    assert!(
        ok_zh.status.success(),
        "complete ZH draft failed: {}",
        String::from_utf8_lossy(&ok_zh.stderr)
    );
    let ok_zh_stdout = String::from_utf8_lossy(&ok_zh.stdout);
    assert!(ok_zh_stdout.contains("status=ADMITTED"));
    assert!(ok_zh_stdout.contains("stream_verdict=Ding"));
}

#[test]
fn cli_cut_gate_enforces_c3_prior_bandwidth_and_symmetry_breaking() {
    let root = repo_root();

    // Valid (C3) -> exit 0
    let ok = Command::new(wen_m0_bin())
        .args([
            "cut-gate",
            "--prior-match",
            "true",
            "--dims",
            "3",
            "--vocab",
            "2",
            "--turns",
            "3",
            "--sb",
            "bijective",
        ])
        .current_dir(&root)
        .output()
        .expect("run cut-gate valid");
    assert!(
        ok.status.success(),
        "valid cut-gate failed: {}",
        String::from_utf8_lossy(&ok.stderr)
    );
    assert!(String::from_utf8_lossy(&ok.stdout).contains("cut_gate=PERMITTED"));

    // Prior divergence -> fail closed
    let prior_fail = Command::new(wen_m0_bin())
        .args([
            "cut-gate",
            "--prior-match",
            "false",
            "--dims",
            "3",
            "--vocab",
            "2",
            "--turns",
            "3",
            "--sb",
            "bijective",
        ])
        .current_dir(&root)
        .output()
        .expect("run cut-gate prior-match false");
    assert!(!prior_fail.status.success());
    assert!(String::from_utf8_lossy(&prior_fail.stderr).contains("PriorDivergence"));

    // Bandwidth insufficient (2^3 = 8 < 2^4 = 16) -> fail closed
    let bw_fail = Command::new(wen_m0_bin())
        .args([
            "cut-gate",
            "--prior-match",
            "true",
            "--dims",
            "4",
            "--vocab",
            "2",
            "--turns",
            "3",
            "--sb",
            "bijective",
        ])
        .current_dir(&root)
        .output()
        .expect("run cut-gate bandwidth fail");
    assert!(!bw_fail.status.success());
    assert!(String::from_utf8_lossy(&bw_fail.stderr).contains("BandwidthInsufficient"));

    // No external symmetry-breaking calibration (--sb none) -> fail closed
    let sb_fail = Command::new(wen_m0_bin())
        .args([
            "cut-gate",
            "--prior-match",
            "true",
            "--dims",
            "3",
            "--vocab",
            "2",
            "--turns",
            "3",
            "--sb",
            "none",
        ])
        .current_dir(&root)
        .output()
        .expect("run cut-gate sb none");
    assert!(!sb_fail.status.success());
    assert!(String::from_utf8_lossy(&sb_fail.stderr).contains("SurfaceOnlyUngrounded"));
}

#[test]
fn cli_binary_source_hygiene_no_unsafe_no_floats() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let cli_src = fs::read_to_string(manifest_dir.join("src/bin/wen_m0.rs")).unwrap();
    assert!(cli_src.contains("#![forbid(unsafe_code)]"));
    assert!(!cli_src.contains("unsafe "));
    assert!(!cli_src.contains("f32") && !cli_src.contains("f64"));
}

#[test]
fn read_bools_checks_the_whole_batch_and_returns_proven_values_in_request_order() {
    use daoli_wen_m0::{hex32_lower, GroundedStore};
    use daoli_wen_skin::Skin;
    use daoli_wen_ti::{sha256::Sha256, Fuel};

    let ops = r#"(子 OPS|"运算"|"Ops"
(出 用 透 换然|flip_answer (理) ([x : 然否]) : 然否 :=
  (析 x : (函 ([_ : 然否]) 然否) [真然 () => 假然] [假然 () => 真然]))
)"#;
    let input = r#"(子 INPUT|"输入"|"Input"
(出 用 透 甲判|first_answer (理) () : 然否 := (换然 假然))
)"#;
    let query = r#"(子 QUERY|"问题"|"Query"
(出 用 透 乙判|second_answer (理) () : 然否 := (换然 甲判))
)"#;
    let first = unique_temp_path("ops.wenz");
    let second = unique_temp_path("input.wenz");
    fs::write(&first, ops).unwrap();
    fs::write(&second, input).unwrap();
    let run = |src: &str| {
        run_wen_m0_stdin(
            &[
                "read-bools", "--wenz", first.to_str().unwrap(),
                "--wenz", second.to_str().unwrap(), "--wenz", "/dev/stdin",
                "--item", "乙判", "--item", "甲判",
            ],
            src,
        )
    };
    let out = run(query);
    let changed = run(&query.replace("(换然 甲判)", "甲判"));
    let malformed = run(&format!("{query}\n(子 BROKEN"));
    let duplicate = run(&format!("{query}\n{}", input.replace("INPUT", "OTHER")));
    fs::remove_file(first).unwrap();
    fs::remove_file(second).unwrap();

    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(200_000_000);
    let bootstrap = include_str!("../../../wen-native/00_c0_bootstrap.wenz");
    for src in [bootstrap, ops, input, query] {
        gs.admit_wenz(src, Skin::Zh, &mut fuel).unwrap();
    }
    let root = gs.store.get(gs.resolve("乙判").unwrap().face).unwrap().root();
    let digest = |src: &str| hex32_lower(&Sha256::digest(src.as_bytes()));
    assert_eq!(
        String::from_utf8(out.stdout).unwrap().trim(),
        format!(
            r#"{{"schema":"m0-read-bools/v1","values":{{"乙判":false,"甲判":true}},"root_hex":"{}","source_sha256":["{}","{}","{}"]}}"#,
            hex32_lower(&root.0), digest(ops), digest(input), digest(query)
        )
    );
    assert!(changed.status.success());
    assert!(String::from_utf8_lossy(&changed.stdout).contains(r#""乙判":true,"甲判":true"#));
    for bad in [malformed, duplicate] {
        assert!(!bad.status.success());
        assert!(bad.stdout.is_empty());
    }
}

#[test]
fn read_bools_rejects_unreadable_and_duplicate_items_without_partial_output() {
    let source = r#"(子 GATES|"读取界"|"Boundaries"
(出 用 透 可读|readable (理) () : 然否 := 假然)
(出 用 藏 藏判|hidden_answer (理) () : 然否 := 真然)
(出 用 透 待判|stuck_answer (理) () : 然否 := 藏判)
(出 用 透 验判|tested_answer (验) () : 然否 := 真然)
(出 用 立 立判|postulated_answer (验) () : 然否)
(内 用 透 内判|private_answer (理) () : 然否 := 真然)
(出 用 透 层判|abstract_answer [u] (理) () : 然否 := 真然)
(出 用 透 有参|with_argument (理) ([x : 然否]) : 然否 := x)
(出 用 透 错型|wrong_type (理) () : 真 := 真立)
(出 律 藏 证书|evidence (理) () : 真 := 真立)
)"#;
    for name in [
        "藏判", "待判", "验判", "立判", "内判", "层判", "有参", "错型", "证书",
        "不存在", "可读", "readable",
    ] {
        let out = run_wen_m0_stdin(
            &["read-bools", "--wenz", "-", "--item", "可读", "--item", name],
            source,
        );
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{name}");
        assert!(out.stdout.is_empty(), "{name}");
        assert!(error.contains(&format!("`{name}`")), "{name}: {error}");
        if name == "待判" {
            assert!(error.contains("cannot establish a Boolean value"), "{error}");
        }
    }
}

#[test]
fn read_bools_requires_sources_and_items_and_rejects_unknown_flags() {
    for args in [
        &["read-bools", "--item", "真然"][..],
        &["read-bools", "--wenz", "-"],
        &["read-bools", "--wenz", "-", "--item"],
        &["read-bools", "--wenz", "-", "--wenz", "/dev/stdin", "--item", "甲判"],
        &["read-bools", "--wenz", "-", "--item", "甲判", "--receipt", "other"],
    ] {
        let out = run_wen_m0_stdin(args, "");
        assert_eq!(out.status.code(), Some(2), "{args:?}");
        assert!(out.stdout.is_empty());
    }
}
