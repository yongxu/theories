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

#[test]
fn cli_sexpr_wen_from_wen_and_roundtrip_benchmark_a() {
    use std::io::Write;
    use std::process::Stdio;

    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/sexpr/finite_log.swen");

    // 1. --wen prints classical Chinese directly to stdout
    let out_wen = Command::new(wen_m0_bin())
        .args(["sexpr", path, "--wen"])
        .output()
        .expect("run wen_m0 sexpr --wen");
    assert!(
        out_wen.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_wen.stderr)
    );
    let wen_src = String::from_utf8(out_wen.stdout).expect("utf8 wen stdout");
    assert!(wen_src.contains("篇 DAO-FINITELOG-CLEAN"), "got: {wen_src}");
    assert!(wen_src.contains("律曰 分裂纵险轨|splitPassesBad"), "got: {wen_src}");

    // 2. Pipe rendered classical Chinese back into `--from-wen --roundtrip --json`
    let mut child = Command::new(wen_m0_bin())
        .args(["sexpr", "-", "--from-wen", "--roundtrip", "--json"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn wen_m0 sexpr - --from-wen --roundtrip --json");
    child.stdin.as_mut().unwrap().write_all(wen_src.as_bytes()).unwrap();
    let out_from = child.wait_with_output().expect("wait");
    assert!(
        out_from.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_from.stderr)
    );
    let from_json = String::from_utf8(out_from.stdout).expect("utf8 stdout");
    assert!(from_json.contains("\"ok\":true"), "got: {from_json}");
    assert!(from_json.contains("\"surface\":\"wen_zh\""), "got: {from_json}");
    assert!(from_json.contains("\"roundtrip_hash_verified\":true"), "got: {from_json}");
    assert!(
        from_json.contains("859880247526c0972f9073aed85fe61091414684202d6ade27683cbca7986454"),
        "exact FaceId match: {from_json}"
    );
    assert!(
        from_json.contains("98f008c1a4bdef28685c8bded333c1fea47e5b4a7b7b6e9d4db3c78334211935"),
        "exact RootId match: {from_json}"
    );
    assert!(from_json.contains("\"rendered_wen_zh\""), "got: {from_json}");

    // 3. --roundtrip on Domain 3 (dynamics_yun.swen) preserves wall_bits == 8
    let dyn_path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/sexpr/dynamics_yun.swen");
    let out_dyn = Command::new(wen_m0_bin())
        .args(["sexpr", dyn_path, "--wen", "--roundtrip", "--json"])
        .output()
        .expect("run wen_m0 sexpr dynamics_yun.swen --wen --roundtrip --json");
    assert!(
        out_dyn.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_dyn.stderr)
    );
    let dyn_json = String::from_utf8(out_dyn.stdout).expect("utf8 stdout");
    assert!(dyn_json.contains("\"ok\":true"), "got: {dyn_json}");
    assert!(dyn_json.contains("\"wall_bits\":8"), "got: {dyn_json}");
    assert!(dyn_json.contains("\"roundtrip_hash_verified\":true"), "got: {dyn_json}");
    assert!(dyn_json.contains("壁"), "wall preserved in rendered_wen_zh: {dyn_json}");
}

#[test]
fn cli_sexpr_from_wen_rejects_anti_bleaching_posit_under_li() {
    use std::io::Write;
    use std::process::Stdio;
    let mut child = Command::new(wen_m0_bin())
        .args(["sexpr", "-", "--from-wen", "--json"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn wen_m0 sexpr - --from-wen --json");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all("篇 BAD-CLI 「假理」 「BadCli」。\n立据 壁 理 伪理 : 理境。".as_bytes())
        .unwrap();
    let out = child.wait_with_output().expect("wait");
    assert!(!out.status.success(), "立据 壁 理 must fail closed");
    let s = String::from_utf8(out.stdout).expect("utf8 stdout");
    assert!(s.contains("\"code\":\"E-OP-POSIT-UNDER-LI\""), "got: {s}");
}
