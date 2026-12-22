//! End-to-end tests for the General《文》↔ `daoli-wen-dong` bridge,
//! `wen_dong_shuo` CLI, all 3 real scenarios, and an anti-hardcoding
//! renamed synthetic domain (`水库蓄水 / reservoir_hold`).

use std::fs;
use std::path::Path;
use std::process::Command;

use daoli_wen_dong::recognize::{recognize, Context, Limits};
use daoli_wen_dong::shift::{drop_entry, DropClass};
use daoli_wen_dong::speak::speak_report;
use daoli_wen_dong::telescope::{telescope, Split};
use daoli_wen_dong::usage::usage;
use daoli_wen_dong::{ItemAt, Pool, Verdict};
use daoli_wen_skin::classical::general::{
    render_chapter_readable, render_term_readable, GeneralSession,
};
use daoli_wen_skin::{parse_wenz, Skin};
use daoli_wen_ti::{Fuel, Wall};

const FUEL: u64 = 50_000_000;

fn example_path(rel: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/general")
        .join(rel)
}

fn run_cli_example(args: &[&str]) -> String {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("Cargo.toml");
    let out = Command::new("cargo")
        .args(["run", "--quiet", "--manifest-path"])
        .arg(&manifest)
        .args(["-p", "daoli-wen-dong", "--example", "wen_dong_shuo", "--"])
        .args(args)
        .output()
        .expect("failed to execute wen_dong_shuo example");
    assert!(
        out.status.success(),
        "wen_dong_shuo {:?} failed:\nstdout:\n{}\nstderr:\n{}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).expect("valid utf-8 stdout")
}

#[test]
fn dong_over_real_canon_chapters_recheck_and_readable() {
    let mut session = GeneralSession::with_bootstrap().expect("bootstrap");
    let src = fs::read_to_string(example_path("canon_04_alignment_shengsheng.gwen")).unwrap();
    session.compile(&src).expect("compile canon_04");

    // Verify readable Chinese rendering via render_term_readable is non-empty.
    let ch = session.chapters().last().unwrap();
    let units = parse_wenz(&ch.canonical_zh_wenz, Skin::Zh).expect("parse wenz");
    let decl = units
        .iter()
        .flat_map(|u| u.decls.iter())
        .find(|d| d.name.zh == "渔步守账")
        .expect("find 渔步守账");
    let readable = render_term_readable(&decl.ty, session.notations(), session.prec());
    assert!(!readable.trim().is_empty(), "readable conclusion must be non-empty");
    assert!(readable.contains("渔账"), "expected readable Chinese name in `{readable}`");

    let (face, item) = session.table().item_by_name("渔步守账").expect("渔步守账");
    let at = ItemAt::new(face, item);
    let param_len = session.table().item_names(face, item).unwrap().params.len();
    let split = Split::At(param_len);
    let log_before = session.store().log().len();

    session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(FUEL);
        let tel = telescope(store.view(), &mut pool, at, split, &mut fuel).expect("telescope");
        assert_eq!(tel.len(), 4);
        let u = usage(store.view(), &mut pool, at, split, &mut fuel).expect("usage");
        assert_eq!(u.bound, 4);

        let shifted = drop_entry(store, &mut pool, at, split, 3, &mut fuel).expect("drop_entry");
        assert_eq!(shifted.class, DropClass::ProofOnly);
        assert!(matches!(shifted.verdict, Verdict::Wei(_)));
        let checked = shifted.verdict.recheck(store, &mut fuel).expect("recheck");
        assert!(!checked.is_empty());
        assert_eq!(checked[0].wall, Wall::LI);
    });
    assert_eq!(session.store().log().len(), log_before);
}

#[test]
fn scenario_all_cli_json_and_readable() {
    let json = run_cli_example(&["scenario", "all", "--json"]);
    assert!(json.contains("\"schema\":\"wen-dong-shuo/v1\""));

    // Scenario 1: fishery
    assert!(json.contains("\"id\":\"fishery\""));
    assert!(json.contains("\"verdict\":\"缺\""));
    assert!(json.contains("\"recheck_ok\":true"));
    assert!(json.contains("\"wall\":\"验\""));
    assert!(json.contains("\"wall_bits\":0"));
    assert!(json.contains("\"last_safe_step\":1"));
    assert!(json.contains("\"missed_at_step\":2"));
    assert!(json.contains("\"alert_at_last_safe\":\"MustAskBefore(1)\""));
    assert!(json.contains("\"alert_at_missed\":\"Missed(1)\""));
    assert!(json.contains("最晚第 1 网后必须问/停，第 2 网后已晚"));
    assert!(json.contains("\"matched_ledger_ding\":true"));

    // Scenario 2: prefix-probe (shared decision obs=3)
    assert!(json.contains("\"id\":\"prefix-probe\""));
    assert!(json.contains("\"finite_oracle\":{\"status\":\"BEI\""));
    assert!(json.contains("\"shared_decision_obs\":3"));
    assert!(json.contains("\"history_aware_verdict\":\"定\""));
    assert!(json.contains("\"history_next_safe\":true"));
    assert!(json.contains("\"trace_history_safe\":true"));
    assert!(json.contains("\"trace_belief_empty\":false"));
    assert!(json.contains("\"history_strictly_better\":true"));
    assert!(json.contains("\"memoryless_verdict\":\"缺\""));
    assert!(json.contains("\"memoryless_fiber_states\":[3,4]"));
    assert!(json.contains("\"memoryless_act0_hits_bad\":true"));
    assert!(json.contains("\"memoryless_act1_hits_bad\":true"));

    // Scenario 3: brake-drift
    assert!(json.contains("\"id\":\"brake-drift\""));
    assert!(json.contains("\"matched_sunset_ding\":true"));
    assert!(json.contains("\"drift_tracker\":{\"status\":\"DriftInvalidation\",\"verdict\":\"QUE\""));
    assert!(json.contains("\"has_witness_gwen\":true"));
    assert!(json.contains("\"witness_gwen_compiled\":true"));
    assert!(json.contains("\"witness_gwen_wall_bits\":0"));
    assert!(json.contains("\"witness_gwen_dual_verified\":true"));
    assert!(json.contains("\"smt_oracle\":{\"status\":\"BEI\""));
    assert!(json.contains("\"zero_li_ju\":true"));
    assert!(json.contains("\"boundary\":\"独 ⊭\""));
    assert!(json.contains("\"compatible_properties\":["));
    assert!(json.contains("\"blocks_timer_expiry\":false"));
    assert!(json.contains("\"no_default_winner\":true"));
    assert!(json.contains("\"requires_yuan_stance\":true"));
    assert!(json.contains("\"required_wall\":\"愿\""));
    assert!(json.contains("\"selected_winner\":null"));
    assert!(json.contains("\"rehearsal_store_unchanged\":true"));

    // Readable CLI check + dong subcommand check
    let readable = run_cli_example(&["scenario", "all", "--readable"]);
    assert!(readable.contains("小湖捕鱼与不可逆期限"));
    assert!(readable.contains("前缀监控分裂与主动探针"));
    assert!(readable.contains("模糊阈值漂移与正槛刹车治理"));

    let canon04 = example_path("canon_04_alignment_shengsheng.gwen");
    let dong_json = run_cli_example(&[
        "dong",
        canon04.to_str().unwrap(),
        "--law",
        "渔步守账",
        "--drop",
        "3",
        "--json",
    ]);
    assert!(dong_json.contains("\"mode\":\"dong\""));
    assert!(dong_json.contains("\"class\":\"ProofOnly\""));
    assert!(dong_json.contains("\"obligation_details\":["));
    assert!(dong_json.contains("\"ablation_summary\":["));
    assert!(dong_json.contains("\"recheck_ok\":true"));
    assert!(dong_json.contains("\"wall_bits\":0"));
}

#[test]
fn cli_subprocess_dong_on_temp_reservoir_and_shuo_strict_stance() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("Cargo.toml");
    let pid = std::process::id();
    let res_path = std::env::temp_dir().join(format!("wen_dong_shuo_res_{pid}.gwen"));
    let sit_path = std::env::temp_dir().join(format!("wen_dong_shuo_sit_{pid}.gwen"));
    let res_src = r#"
篇 TMP-RESERVOIR-CLI 「水库蓄水与泄洪」 「TmpReservoirCli」。
立型 库态|ResState 归 库态归|ResState.rec : Type 0
  | 构 稳蓄|ResState.steady (level : 数) : 库态
  | 构 险溢|ResState.overflow (level : 数) : 库态。
定义 蓄足|ResSafe (s : 库态) : 理境 :=
  析 s 归 (λ (_ : 库态) => 理境) {
    | 稳蓄 (_l) => 真
    | 险溢 (_l) => 空
  }。
律曰 库容守余|reservoir_keep_margin (s : 库态) (Q : 理境) (unusedNoise : Q) (hSafe : 蓄足 s) : 蓄足 s
  证 := hSafe。
"#;
    let sit_src = r#"
篇 TMP-RESERVOIR-SIT 「水库处境」 「TmpReservoirSit」。
律曰 水库处境|reservoir_situation (s : 库态) (R : 理境) (n : R) (h : 蓄足 s) : 蓄足 s
  证 := 库容守余 s R n h。
"#;
    fs::write(&res_path, res_src).unwrap();
    fs::write(&sit_path, sit_src).unwrap();

    // 1) CLI `dong` on renamed synthetic domain
    let dong_out = run_cli_example(&[
        "dong",
        res_path.to_str().unwrap(),
        "--law",
        "库容守余",
        "--drop",
        "2",
        "--json",
    ]);
    assert!(dong_out.contains("\"class\":\"Unused\""));
    assert!(dong_out.contains("\"recheck_ok\":true"));

    // 2) CLI `shuo --stance pure-wall`
    let shuo_out = run_cli_example(&[
        "shuo",
        "--corpus",
        res_path.to_str().unwrap(),
        "--situation",
        sit_path.to_str().unwrap(),
        "--stance",
        "pure-wall",
        "--json",
    ]);
    assert!(shuo_out.contains("\"frontier_three_layer\":["));
    assert!(shuo_out.contains("\"wall\":\"愿\""));
    assert!(shuo_out.contains("\"stance\":\"pure-wall\""));

    // 3) CLI `shuo --stance bogus` MUST fail non-zero with `unknown --stance`
    let bad = Command::new("cargo")
        .args(["run", "--quiet", "--manifest-path"])
        .arg(&manifest)
        .args([
            "-p",
            "daoli-wen-dong",
            "--example",
            "wen_dong_shuo",
            "--",
            "shuo",
            "--corpus",
            res_path.to_str().unwrap(),
            "--situation",
            sit_path.to_str().unwrap(),
            "--stance",
            "bogus",
            "--json",
        ])
        .output()
        .expect("run bogus stance");
    assert!(!bad.status.success(), "unknown --stance must exit non-zero");
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(stderr.contains("unknown --stance"), "unexpected stderr: {stderr}");

    let _ = fs::remove_file(&res_path);
    let _ = fs::remove_file(&sit_path);
}

#[test]
fn anti_hardcoding_renamed_reservoir_domain() {
    // Brand-new synthetic domain (`水库蓄水 / reservoir_hold`) never mentioned anywhere
    // in `wen_dong_shuo.rs`. Proves `GeneralSession` + `daoli-wen-dong` generalize cleanly.
    let cli_src = fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/wen_dong_shuo.rs"),
    )
    .unwrap();
    assert!(!cli_src.contains("水库蓄水"), "synthetic domain must not appear in CLI");
    assert!(!cli_src.contains("reservoir_hold"), "synthetic domain must not appear in CLI");

    let reservoir_src = r#"
篇 SYNTH-RESERVOIR-HOLD 「水库蓄水与泄洪余量」 「ReservoirHold」。

立型 库态|ResState 归 库态归|ResState.rec : Type 0
  | 构 稳蓄|ResState.steady (level : 数) : 库态
  | 构 险溢|ResState.overflow (level : 数) : 库态。

定义 蓄足|ResSafe (s : 库态) : 理境 :=
  析 s 归 (λ (_ : 库态) => 理境) {
    | 稳蓄 (_l) => 真
    | 险溢 (_l) => 空
  }。

// 含一个故意冗余的无关假设前提 `unusedNoise : Q` 与一个仅在证明体使用的前提 `hSafe`
律曰 库容守余|reservoir_keep_margin (s : 库态) (Q : 理境) (unusedNoise : Q) (hSafe : 蓄足 s) : 蓄足 s
  证 := hSafe。

// 匹配处境
律曰 水库处境|reservoir_situation (s : 库态) (R : 理境) (n : R) (h : 蓄足 s) : 蓄足 s
  证 := 库容守余 s R n h。
"#;

    let mut session = GeneralSession::with_bootstrap().expect("bootstrap");
    session.compile(reservoir_src).expect("compile reservoir_hold");
    let table_snap = session.table().clone();
    let (law_face, law_item) = table_snap.item_by_name("库容守余").expect("库容守余");
    let (sit_face, sit_item) = table_snap.item_by_name("水库处境").expect("水库处境");
    let law_at = ItemAt::new(law_face, law_item);
    let sit_at = ItemAt::new(sit_face, sit_item);
    let law_split = Split::At(table_snap.item_names(law_face, law_item).unwrap().params.len());
    let sit_split = Split::At(table_snap.item_names(sit_face, sit_item).unwrap().params.len());

    let log_len_before = session.store().log().len();
    session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(FUEL);

        // 1) telescope + usage
        let law_tel = telescope(store.view(), &mut pool, law_at, law_split, &mut fuel).expect("tel");
        assert_eq!(law_tel.len(), 4);
        let u = usage(store.view(), &mut pool, law_at, law_split, &mut fuel).expect("usage");
        assert_eq!(u.unused(), vec![2], "unusedNoise (entry 2) must be detected as unused");

        // 2) shift(drop unusedNoise) => Unused + 定 + Verdict::recheck PASS
        let sh_unused = drop_entry(store, &mut pool, law_at, law_split, 2, &mut fuel).expect("drop unused");
        assert_eq!(sh_unused.class, DropClass::Unused);
        assert!(sh_unused.verdict.is_ding());
        let ck_u = sh_unused.verdict.recheck(store, &mut fuel).expect("recheck unused");
        assert_eq!(ck_u[0].wall, Wall::LI);

        // 3) shift(drop hSafe) => ProofOnly + residual law (未) + Verdict::recheck PASS
        let sh_proof = drop_entry(store, &mut pool, law_at, law_split, 3, &mut fuel).expect("drop proof-only");
        assert_eq!(sh_proof.class, DropClass::ProofOnly);
        assert!(matches!(sh_proof.verdict, Verdict::Wei(_)));
        assert!(!sh_proof.holes.is_empty());
        let ck_p = sh_proof.verdict.recheck(store, &mut fuel).expect("recheck proof-only");
        assert_eq!(ck_p[0].wall, Wall::LI);

        // 4) recognize + speak on synthetic situation
        let sit_tel = telescope(store.view(), &mut pool, sit_at, sit_split, &mut fuel).expect("sit tel");
        let ctx = Context::of_telescope(&sit_tel);
        let recs = recognize(store, &mut pool, &law_tel, &ctx, &Limits::default(), &mut fuel)
            .expect("recognize");
        assert!(recs.iter().any(|r| r.missing.is_empty() && r.verdict.is_ding()));

        let spoken = speak_report(store, &mut pool, &ctx, &Limits::default(), &mut fuel).expect("speak");
        let found = spoken
            .candidates
            .iter()
            .find(|c| c.law == law_at && c.recognition.verdict.is_ding())
            .expect("speak must discover renamed reservoir_keep_margin as 定");
        let ck_s = found.recognition.verdict.recheck(store, &mut fuel).expect("recheck speak");
        assert_eq!(ck_s[0].wall, Wall::LI);
    });
    assert_eq!(session.store().log().len(), log_len_before);
}

#[test]
fn dong_over_elegant_showcase_gwen_recheck_and_readable() {
    let mut session = GeneralSession::with_bootstrap().expect("bootstrap");
    let src = fs::read_to_string(example_path("elegant_showcase.gwen")).unwrap();
    let bundle = session.compile(&src).expect("compile elegant_showcase.gwen");
    assert_eq!(bundle.chapters.len(), 2, "expected 2 chapters in elegant_showcase.gwen");

    // Verify Chapter 0 readable rendering preserves `{...}` implicit binders
    // and omits implicit call-site arguments (`(@ 无误纵同首 ...)` suppressed).
    let ch0 = &session.chapters()[0];
    let readable = render_chapter_readable(ch0, session.notations(), session.prec())
        .expect("render_chapter_readable on chapter 0");
    assert!(readable.contains("{Tr :"), "expected implicit `{{Tr :` in:\n{readable}");
    assert!(
        readable.contains("{prefixOf :"),
        "expected implicit `{{prefixOf :` in:\n{readable}"
    );
    assert!(
        readable.contains("{alarm :"),
        "expected implicit `{{alarm :` in:\n{readable}"
    );
    assert!(
        readable.contains("无误纵同首"),
        "expected `无误纵同首` call in:\n{readable}"
    );
    assert!(
        !readable.contains("(@ 无误纵同首"),
        "expected implicit call-site args without `(@ 无误纵同首` in:\n{readable}"
    );

    let (split_face, split_item) = session.table().item_by_name("分裂纵险轨").expect("分裂纵险轨");
    let split_params = session.table().item_names(split_face, split_item).unwrap().params.clone();
    let h_sound_idx = split_params
        .iter()
        .position(|p| p == "hSound")
        .expect("hSound param in 分裂纵险轨");
    let split_at = ItemAt::new(split_face, split_item);
    let split_cut = Split::At(split_params.len());

    let (comm_face, comm_item) = session.table().item_by_name("易位").expect("易位");
    let comm_params = session.table().item_names(comm_face, comm_item).unwrap().params.clone();
    let h_comm_idx = comm_params
        .iter()
        .position(|p| p == "h")
        .expect("h param in 易位");
    let comm_at = ItemAt::new(comm_face, comm_item);
    let comm_cut = Split::At(comm_params.len());

    let log_before = session.store().log().len();

    session.with_rehearsal_store(|store| {
        let mut pool = Pool::new();
        let mut fuel = Fuel::new(FUEL);

        // 1) 分裂纵险轨: telescope, usage, drop hSound -> ProofOnly + Wei + non-empty Wall::LI recheck.
        let split_tel = telescope(store.view(), &mut pool, split_at, split_cut, &mut fuel)
            .expect("telescope 分裂纵险轨");
        assert_eq!(split_tel.len(), split_params.len());
        let split_u = usage(store.view(), &mut pool, split_at, split_cut, &mut fuel)
            .expect("usage 分裂纵险轨");
        assert_eq!(split_u.bound, split_params.len());

        let shifted_split = drop_entry(store, &mut pool, split_at, split_cut, h_sound_idx, &mut fuel)
            .expect("drop hSound in 分裂纵险轨");
        assert_eq!(shifted_split.class, DropClass::ProofOnly);
        assert!(matches!(shifted_split.verdict, Verdict::Wei(_)));
        let checked_split = shifted_split.verdict.recheck(store, &mut fuel).expect("recheck 分裂纵险轨");
        assert!(!checked_split.is_empty());
        assert_eq!(checked_split[0].wall, Wall::LI);

        // 2) 易位: telescope, usage, drop h -> ProofOnly + Wei + non-empty Wall::LI recheck.
        let comm_tel = telescope(store.view(), &mut pool, comm_at, comm_cut, &mut fuel)
            .expect("telescope 易位");
        assert_eq!(comm_tel.len(), comm_params.len());
        let comm_u = usage(store.view(), &mut pool, comm_at, comm_cut, &mut fuel)
            .expect("usage 易位");
        assert_eq!(comm_u.bound, comm_params.len());

        let shifted_comm = drop_entry(store, &mut pool, comm_at, comm_cut, h_comm_idx, &mut fuel)
            .expect("drop h in 易位");
        assert_eq!(shifted_comm.class, DropClass::ProofOnly);
        assert!(matches!(shifted_comm.verdict, Verdict::Wei(_)));
        let checked_comm = shifted_comm.verdict.recheck(store, &mut fuel).expect("recheck 易位");
        assert!(!checked_comm.is_empty());
        assert_eq!(checked_comm[0].wall, Wall::LI);
    });

    assert_eq!(session.store().log().len(), log_before);
}
