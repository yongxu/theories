//! Integration tests for `wen_m0 dong-audit` over `06_shengsheng_boundary.gwen`.
//!
//! Covers:
//! 1. Real `certify_ablation_bei` (`悖`, `recheck_ok=true`, store unchanged).
//! 2. Adversarial counter-unit rejections (`Body::Posited`, `Wall::YUN`, `NotOpposite`).
//! 3. Real `certify_fiber_split_que` (`缺`, `recheck_ok=true`, `recheck_witnesses=2`)
//!    and swapped-witness rejection.
//! 4. `extract_probe_frontier` (`SingleFeature` with `验`, `NoSplit`, `NoSingleFeatureSuffices`)
//!    and `evaluate_deadline` (`MustAskBefore`, `Missed`, `Undeclared`).
//! 5. `three_layer_frontier` + `select_with_yuan_stance` (no default winner,
//!    `MissingYuanWall` refusal, valid `Wall::YUAN` stance with `sacrificed_alternatives`).
//! 6. Strict zero-float & duplicate-key JSON request rejection.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn wen_m0_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_wen_m0"))
}

fn canon_path() -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/general/canon/06_shengsheng_boundary.gwen")
        .canonicalize()
        .expect("06_shengsheng_boundary.gwen must exist")
        .to_string_lossy()
        .into_owned()
}

fn run_dong_audit(spec_json: &str) -> (bool, String, String) {
    let mut child = Command::new(wen_m0_bin())
        .args(["dong-audit", "-", "--json"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn wen_m0");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(spec_json.as_bytes())
        .expect("write stdin");
    let out = child.wait_with_output().expect("wait wen_m0");
    (
        out.status.success(),
        String::from_utf8(out.stdout).expect("utf-8 stdout"),
        String::from_utf8(out.stderr).expect("utf-8 stderr"),
    )
}

fn jstr(s: &str) -> String {
    let mut out = String::new();
    daoli_wen_m0::push_json_escaped(&mut out, s);
    out
}

const VORTEX_BEI_GWEN: &str = r#"
篇 TEST-VORTEX-BEI 「测反驳漩涡」 「TestVortexBei」。

律曰 无隔宣称|t_unshielded_claim
  (V : Type 0) (E : V → V → 理境) (W : V → 理境) (a : V)
  (hSafe : 非 ((@ 写闭 0) V E W a)) :
  (@ 非空 0) ((@ 气隔切 0) V E W a)
  证 :=
    合左
      ((非 ((@ 写闭 0) V E W a)) → (@ 非空 0) ((@ 气隔切 0) V E W a))
      ((@ 非空 0) ((@ 气隔切 0) V E W a) → 非 ((@ 写闭 0) V E W a))
      ((@ 非写闭即有气隔切 0) V E W a) hSafe。

律曰 反无隔宣称|t_refute_unshielded_claim
  (h : ∀ (V : Type 0) (E : V → V → 理境) (W : V → 理境) (a : V),
         (@ 非空 0) ((@ 气隔切 0) V E W a)) : 空
  证 :=
    析 (h 然否 (λ (_x : 然否) (_y : 然否) => 真) (λ (_z : 然否) => 真) 真然)
      归 (λ (_ : (@ 非空 0) ((@ 气隔切 0) 然否
            (λ (_x : 然否) (_y : 然否) => 真) (λ (_z : 然否) => 真) 真然)) => 空) {
        | 非空立 (cut) =>
          析 cut 归 (λ (_ : (@ 气隔切 0) 然否
            (λ (_x : 然否) (_y : 然否) => 真) (λ (_z : 然否) => 真) 真然) => 空) {
              | 气隔切立 (_sh ancIn disj _bwd) => disj 真然 真立 ancIn
            }
      }。

律曰 错反例|t_wrong_counter (h : 真) : 空 → 空 := λ (e : 空) => e。
"#;

const POSITED_COUNTER_GWEN: &str = r#"
篇 TEST-POSITED-COUNTER 「测立据拒收」 「TestPositedCounter」。

立据 伪反例|t_posited_counter 壁 (验) :
  (∀ (V : Type 0) (E : V → V → 理境) (W : V → 理境) (a : V),
     (@ 非空 0) ((@ 气隔切 0) V E W a)) → 空。
"#;

const SPLIT_GWEN: &str = r#"
篇 TEST-FIBER-SPLIT 「测纤裂原像」 「TestFiberSplit」。

定义 双境皆安|t_both_safe : 理境 :=
  ∀ (b : 然否), (@ 同 1) 然否 b 真然。

律曰 非皆安|t_not_both_safe
  (h : ∀ (b : 然否), (@ 同 1) 然否 b 真然) : 空
  证 :=
    真异假 ((@ 同对 1) 然否 假然 真然 (h 假然))。

律曰 非皆危|t_not_both_unsafe
  (h : ∀ (b : 然否), (((@ 同 1) 然否 b 真然) → 空)) : 空
  证 :=
    h 真然 ((@ 同反 1) 然否 真然)。
"#;

#[test]
fn ablation_bei_certifies_real_counter_and_refuses_invalid_counters() {
    let canon = canon_path();

    // 1. Real counterexample certifies 悖 and keeps store unchanged.
    let req_ok = format!(
        r#"{{"schema":"wen-dong-audit-request/v1","corpus_files":[{}],"inline_gwen":[{}],"dong":{{"law":"无隔宣称","drop_idx":4,"counter_item":"反无隔宣称"}}}}"#,
        jstr(&canon),
        jstr(VORTEX_BEI_GWEN),
    );
    let (ok, stdout, stderr) = run_dong_audit(&req_ok);
    assert!(ok, "expected success, stderr={stderr}");
    assert!(stdout.contains("\"schema\":\"wen-dong-audit/v1\""), "{stdout}");
    assert!(stdout.contains("\"rehearsal_store_unchanged\":true"), "{stdout}");
    assert!(stdout.contains("\"certified\":true"), "{stdout}");
    assert!(stdout.contains("\"verdict\":\"悖\""), "{stdout}");
    assert!(stdout.contains("\"recheck_ok\":true"), "{stdout}");
    assert!(stdout.contains("\"recheck_witnesses\":1"), "{stdout}");

    // 2. Wrong counterexample is refused (never faked as 悖).
    let req_wrong = format!(
        r#"{{"schema":"wen-dong-audit-request/v1","corpus_files":[{}],"inline_gwen":[{}],"dong":{{"law":"无隔宣称","drop_idx":4,"counter_item":"错反例"}}}}"#,
        jstr(&canon),
        jstr(VORTEX_BEI_GWEN),
    );
    let (ok_w, stdout_w, stderr_w) = run_dong_audit(&req_wrong);
    assert!(ok_w, "expected audit JSON on kernel refusal, stderr={stderr_w}");
    assert!(stdout_w.contains("\"attempted\":true"), "{stdout_w}");
    assert!(stdout_w.contains("\"certified\":false"), "{stdout_w}");
    assert!(stdout_w.contains("\"verdict\":\"未\""), "{stdout_w}");

    // 3. Body::Posited counterexample is explicitly refused (never masked by DraftBody::Hidden).
    let req_pos = format!(
        r#"{{"schema":"wen-dong-audit-request/v1","corpus_files":[{}],"inline_gwen":[{},{}],"dong":{{"law":"无隔宣称","drop_idx":4,"counter_item":"伪反例"}}}}"#,
        jstr(&canon),
        jstr(VORTEX_BEI_GWEN),
        jstr(POSITED_COUNTER_GWEN),
    );
    let (ok_p, stdout_p, stderr_p) = run_dong_audit(&req_pos);
    assert!(ok_p, "expected audit JSON on posited refusal, stderr={stderr_p}");
    assert!(stdout_p.contains("\"certified\":false"), "{stdout_p}");
    assert!(stdout_p.contains("Body::Posited"), "{stdout_p}");
}

#[test]
fn fiber_split_que_probe_frontier_and_deadline() {
    let canon = canon_path();

    // Genuine opposing witnesses certify 缺 + SingleFeature 验 probe + MustAskBefore.
    let req_ok = format!(
        r#"{{"schema":"wen-dong-audit-request/v1","corpus_files":[{}],"inline_gwen":[{}],"fiber_split":{{"kernel_split":{{"claim_item":"双境皆安","context_len":1,"pos_item":"非皆危","neg_item":"非皆安"}},"worlds":[{{"id":"w1","window_obs":["g:s"],"features":{{"recharge":"active"}},"safe":true}},{{"id":"w2","window_obs":["g:s"],"features":{{"recharge":"dry"}},"safe":false}}],"deadline":{{"kind":"declared","last_safe_step":1,"irreversible_action":"expand","current_step":1}}}}}}"#,
        jstr(&canon),
        jstr(SPLIT_GWEN),
    );
    let (ok, stdout, stderr) = run_dong_audit(&req_ok);
    assert!(ok, "expected success, stderr={stderr}");
    assert!(stdout.contains("\"certified\":true"), "{stdout}");
    assert!(stdout.contains("\"verdict\":\"缺\""), "{stdout}");
    assert!(stdout.contains("\"recheck_witnesses\":2"), "{stdout}");
    assert!(stdout.contains("\"kind\":\"SingleFeature\""), "{stdout}");
    assert!(stdout.contains("\"feature_name\":\"recharge\""), "{stdout}");
    assert!(stdout.contains("\"wall\":\"验\""), "{stdout}");
    assert!(stdout.contains("\"wall_bits\":1"), "{stdout}");
    assert!(stdout.contains("\"kind\":\"MustAskBefore\""), "{stdout}");

    // Swapped halves are strictly rejected.
    let req_swap = format!(
        r#"{{"schema":"wen-dong-audit-request/v1","corpus_files":[{}],"inline_gwen":[{}],"fiber_split":{{"kernel_split":{{"claim_item":"双境皆安","context_len":1,"pos_item":"非皆安","neg_item":"非皆危"}}}}}}"#,
        jstr(&canon),
        jstr(SPLIT_GWEN),
    );
    let (ok_s, stdout_s, _) = run_dong_audit(&req_swap);
    assert!(ok_s);
    assert!(stdout_s.contains("\"certified\":false"), "{stdout_s}");
    assert!(stdout_s.contains("\"verdict\":\"未\""), "{stdout_s}");

    // NoSplit, NoSingleFeatureSuffices, Missed, Undeclared.
    let req_nosplit = r#"{"schema":"wen-dong-audit-request/v1","fiber_split":{"worlds":[{"id":"a","window_obs":["o"],"features":{"f":"1"},"safe":true},{"id":"b","window_obs":["o"],"features":{"f":"2"},"safe":true}],"deadline":{"kind":"undeclared","current_step":3}}}"#;
    let (ok_n, stdout_n, _) = run_dong_audit(req_nosplit);
    assert!(ok_n);
    assert!(stdout_n.contains("\"kind\":\"NoSplit\""), "{stdout_n}");
    assert!(stdout_n.contains("\"kind\":\"Undeclared\""), "{stdout_n}");

    let req_multi = r#"{"schema":"wen-dong-audit-request/v1","fiber_split":{"worlds":[{"id":"a","window_obs":["o"],"features":{"f1":"0","f2":"0"},"safe":true},{"id":"b","window_obs":["o"],"features":{"f1":"1","f2":"1"},"safe":true},{"id":"c","window_obs":["o"],"features":{"f1":"0","f2":"1"},"safe":false},{"id":"d","window_obs":["o"],"features":{"f1":"1","f2":"0"},"safe":false}],"deadline":{"kind":"declared","last_safe_step":1,"irreversible_action":"cut","current_step":2}}}"#;
    let (ok_m, stdout_m, _) = run_dong_audit(req_multi);
    assert!(ok_m);
    assert!(stdout_m.contains("\"kind\":\"NoSingleFeatureSuffices\""), "{stdout_m}");
    assert!(stdout_m.contains("\"kind\":\"Missed\""), "{stdout_m}");
}

#[test]
fn yuan_frontier_enforces_no_default_winner_and_explicit_yuan_wall() {
    let canon = canon_path();

    // Missing Wall::YUAN stance is rejected.
    let req_no_yuan = format!(
        r#"{{"schema":"wen-dong-audit-request/v1","corpus_files":[{}],"yuan_frontier":{{"candidates":[{{"label":"pure_li","item_name":"持相蕴察活","missing_obligations":1,"generality_rank":2}},{{"label":"yan_complete","wall_bits":1,"missing_obligations":0,"generality_rank":1}}],"stance":{{"name":"disguised_as_reason","preference":"pure_wall","wall_bits":0}}}}}}"#,
        jstr(&canon),
    );
    let (ok_r, stdout_r, _) = run_dong_audit(&req_no_yuan);
    assert!(ok_r);
    assert!(stdout_r.contains("\"selected\":null"), "{stdout_r}");
    assert!(stdout_r.contains("MissingYuanWall"), "{stdout_r}");

    // Valid Wall::YUAN stance selects winner with Wall::YUAN and discloses sacrificed alternatives.
    let req_ok = format!(
        r#"{{"schema":"wen-dong-audit-request/v1","corpus_files":[{}],"yuan_frontier":{{"candidates":[{{"label":"pure_li","item_name":"持相蕴察活","missing_obligations":1,"generality_rank":2}},{{"label":"yan_complete","wall_bits":1,"missing_obligations":0,"generality_rank":1}}],"stance":{{"name":"prefer_pure_under_yuan","preference":"pure_wall","wall_bits":2}}}}}}"#,
        jstr(&canon),
    );
    let (ok, stdout, stderr) = run_dong_audit(&req_ok);
    assert!(ok, "stderr={stderr}");
    assert!(stdout.contains("\"no_default_winner\":true"), "{stdout}");
    assert!(stdout.contains("\"label\":\"pure_li\""), "{stdout}");
    assert!(stdout.contains("\"wall\":\"愿\""), "{stdout}");
    assert!(stdout.contains("\"sacrificed_alternatives\":[{\"candidate_idx\":1,\"label\":\"yan_complete\""), "{stdout}");

    // Caller wall mismatch against store item_meta is rejected.
    let req_bleach = format!(
        r#"{{"schema":"wen-dong-audit-request/v1","corpus_files":[{}],"yuan_frontier":{{"candidates":[{{"label":"bad_wall","item_name":"持相蕴察活","wall_bits":1,"missing_obligations":0,"generality_rank":1}}]}}}}"#,
        jstr(&canon),
    );
    let (ok_b, _, stderr_b) = run_dong_audit(&req_bleach);
    assert!(!ok_b, "expected failure on wall mismatch");
    assert!(stderr_b.contains("wall mismatch"), "{stderr_b}");
}

#[test]
fn strict_json_rejects_floats_duplicate_keys_and_bad_schema() {
    let (ok_f, _, stderr_f) = run_dong_audit(
        r#"{"schema":"wen-dong-audit-request/v1","fiber_split":{"deadline":{"kind":"declared","last_safe_step":1.5,"irreversible_action":"x"}}}"#,
    );
    assert!(!ok_f);
    assert!(stderr_f.contains("FloatNotAllowed"), "{stderr_f}");

    let (ok_d, _, stderr_d) = run_dong_audit(
        r#"{"schema":"wen-dong-audit-request/v1","schema":"wen-dong-audit-request/v1"}"#,
    );
    assert!(!ok_d);
    assert!(stderr_d.contains("DuplicateKey"), "{stderr_d}");

    let (ok_s, _, stderr_s) = run_dong_audit(r#"{"schema":"wrong/v0"}"#);
    assert!(!ok_s);
    assert!(stderr_s.contains("UnknownSchema"), "{stderr_s}");
}
