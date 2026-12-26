//! Focused CLI integration tests for `wen_m0 sexpr`.

use std::process::Command;

fn wen_m0_bin() -> &'static str {
    env!("CARGO_BIN_EXE_wen_m0")
}

#[test]
fn cli_sexpr_benchmark_a_json_expand_ast() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/sexpr/finite_log.swen");
    let out = Command::new(wen_m0_bin())
        .args(["sexpr", path, "--expand", "--ast", "--json"])
        .output()
        .expect("run wen_m0 sexpr finite_log.swen");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let s = String::from_utf8(out.stdout).expect("utf8 stdout");
    assert!(s.contains("\"schema\":\"wen-sexpr-bundle/v1\""), "got: {s}");
    assert!(s.contains("\"ok\":true"), "got: {s}");
    assert!(s.contains("859880247526c0972f9073aed85fe61091414684202d6ade27683cbca7986454"), "exact FaceId match");
    assert!(s.contains("98f008c1a4bdef28685c8bded333c1fea47e5b4a7b7b6e9d4db3c78334211935"), "exact RootId match");
    assert!(s.contains("\"dual_edition_verified\":true"), "dual edition verified");
    assert!(s.contains("\"expanded_wenz\""), "includes expanded_wenz");
    assert!(s.contains("\"op_ast\""), "includes op_ast");
}

#[test]
fn cli_sexpr_benchmark_b_runs_all_five_audits_read_only() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/sexpr/alignment_loop.swen");
    let out = Command::new(wen_m0_bin())
        .args(["sexpr", path, "--json"])
        .output()
        .expect("run wen_m0 sexpr alignment_loop.swen");
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let s = String::from_utf8(out.stdout).expect("utf8 stdout");
    assert!(s.contains("\"ok\":true"), "got: {s}");
    assert!(s.contains("\"store_rehearsal_invariant\":true"), "store invariant");
    assert!(s.contains("\"kind\":\"境\""), "has 境");
    assert!(s.contains("\"kind\":\"移\""), "has 移");
    assert!(s.contains("\"bei_certified\":true"), "certifies real 悖");
    assert!(s.contains("\"kind\":\"接\""), "has 接");
    assert!(s.contains("\"SEAM_LEAK\""), "detects seam leak");
    assert!(s.contains("\"kind\":\"涡\""), "has 涡");
    assert!(s.contains("\"anchor_captured\":true"), "detects captured anchor");
    assert!(s.contains("\"kind\":\"择\""), "has 择");
    assert!(s.contains("\"sacrificed_alternatives\""), "reports sacrificed alternatives");
    assert!(s.contains("\"verdict\":\"BEI\""), "closed-loop verdict is BEI");
}

#[test]
fn cli_sexpr_rejects_red_card_input_with_nonzero_exit() {
    use std::io::Write;
    use std::process::Stdio;
    let mut child = Command::new(wen_m0_bin())
        .args(["sexpr", "-", "--json"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn wen_m0 sexpr -");
    child.stdin.as_mut().unwrap().write_all("(算 (空壳 x y) x)".as_bytes()).unwrap();
    let out = child.wait_with_output().expect("wait");
    assert!(!out.status.success(), "red card must fail closed");
    let s = String::from_utf8(out.stdout).expect("utf8 stdout");
    assert!(s.contains("\"code\":\"E-OP-UNUSED-SLOT\""), "got: {s}");
}
