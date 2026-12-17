#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::io::{self, Read};
use std::process::ExitCode;

use daoli_wen_m0::{
    evolve_on_collision, parse_quad_draft_json, parse_receipt_json, prior_hash_of_items,
    AlphabetSymmetry, CoordFocusAgent, CoverSite, EmpiricalReceipt, EvolutionOutcome,
    EvolutionProposal, FocusVerdict, GroundedStore, GroundedVerdict, GroundingGate,
    ReceiptFailure, ScopedCharts, StreamVerdict, WorldCell,
};
use daoli_wen_skin::Skin;
use daoli_wen_ti::Fuel;

const BOOTSTRAP_LOGIC: &str = include_str!("../../../../wen-native/00_c0_bootstrap.wenz");

const CLOSED_BAY_WENZ: &str = r#"
(子 CLOSED-BAY-BALANCE|"闭湾稳态"|"ClosedBayBalance"
(出 体 透 湾态|BayState 湾态归|BayState.rec (理) () : (型 零)
  (构 湾录|BayState.mk ([closed_ok : 然否] [non_harvest_drop : 然否]) : 湾态))
(出 用 透 闭湾守恒|closed_bay_ok (理) ([s : 湾态]) : 理境 :=
  (然真 (析 s : (函 ([_ : 湾态]) 然否) [湾录 (c d) => c])))
(出 律 藏 闭湾稳态律|closed_bay_balance_law (理) ([s : 湾态] [hc : (闭湾守恒 s)]) : (闭湾守恒 s) := hc)
)

(子 CLOSED-BAY-SAMPLES|"闭湾取证"|"ClosedBaySamples"
(出 用 立 蟹湾实|crab_bay_obs (验) () : 湾态)
(出 用 立 蟹湾闭假|crab_closed_premise (验) () : (闭湾守恒 蟹湾实))
)
"#;

const OPEN_BAY_EVOLVED_WENZ: &str = r#"
(子 OPEN-BAY-BALANCE|"开湾平衡"|"OpenBayBalance"
(出 体 透 开湾态|OpenBayState 开湾归|OpenBayState.rec (理) () : (型 零)
  (构 开湾录|OpenBayState.mk ([harvest_ok : 然否] [ext_loss : 然否]) : 开湾态))
(出 用 透 捕捞核|harvest_checked (理) ([x : 开湾态]) : 理境 :=
  (然真 (析 x : (函 ([_ : 开湾态]) 然否) [开湾录 (h e) => h])))
(出 用 透 外损核|non_harvest_checked (理) ([x : 开湾态]) : 理境 :=
  (然真 (析 x : (函 ([_ : 开湾态]) 然否) [开湾录 (h e) => e])))
(出 用 透 开湾平衡|open_bay_balanced (理) ([x : 开湾态]) : 理境 :=
  (合 (捕捞核 x) (外损核 x)))
(出 律 藏 开湾平衡律|open_bay_balance_law (理)
  ([x : 开湾态] [hh : (捕捞核 x)] [he : (外损核 x)]) : (开湾平衡 x) :=
  (合立 (捕捞核 x) (外损核 x) hh he))
)

(子 OPEN-BAY-SAMPLES|"开湾取证"|"OpenBaySamples"
(出 用 立 蟹开湾实|crab_open_obs (验) () : 开湾态)
(出 用 立 蟹捕捞证|crab_harvest_ev (验) () : (捕捞核 蟹开湾实))
(出 用 立 蟹外损证|crab_non_harvest_ev (验) () : (外损核 蟹开湾实))
)
"#;

fn hex32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn read_path_or_stdin(arg: &str) -> Result<String, String> {
    if arg == "-" {
        let mut buf = String::new();
        io::stdin()
            .read_to_string(&mut buf)
            .map_err(|e| format!("failed to read stdin: {e}"))?;
        Ok(buf)
    } else {
        fs::read_to_string(arg).map_err(|e| format!("failed to read `{arg}`: {e}"))
    }
}

fn print_usage() {
    eprintln!(
        "usage: wen_m0 <subcommand> [args]\n\
         subcommands:\n  \
           check-receipt <path.json|->\n  \
           ingest-draft <path.json|->\n  \
           live-evolve <receipt.json>\n  \
           cut-gate --prior-match <true|false> --dims <n> --vocab <n> --turns <n> --sb <none|bijective>"
    );
}

fn cmd_check_receipt(args: &[String]) -> i32 {
    if args.len() != 1 {
        eprintln!("error: check-receipt expects exactly 1 argument: <path.json|->");
        return 2;
    }
    let raw = match read_path_or_stdin(&args[0]) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    let parsed = match parse_receipt_json(&raw) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: invalid receipt JSON: {e:?}");
            return 1;
        }
    };

    println!("status=OK");
    println!("schema={}", parsed.schema);
    if let Some(name) = &parsed.item_name {
        println!("item_name={name}");
    }
    if let Some(phase1) = &parsed.phase1_status {
        println!("phase1_status={phase1}");
    }
    if let Some((num, den)) = parsed.ratio_exact {
        println!("ratio_exact={num}/{den}");
    }
    if let Some(drop_lbs) = parsed.observed_drop_million_lbs {
        println!("observed_drop_million_lbs={drop_lbs}");
    }
    println!("raw_digest={}", hex32(&parsed.raw_digest));
    match &parsed.receipt {
        EmpiricalReceipt::Verified { digest } => {
            println!("receipt_kind=Verified");
            println!("digest={}", hex32(digest));
        }
        EmpiricalReceipt::Stale {
            expected_digest,
            actual_digest,
        } => {
            println!("receipt_kind=Stale");
            println!("expected_digest={}", hex32(expected_digest));
            println!("actual_digest={}", hex32(actual_digest));
        }
        EmpiricalReceipt::Refuted {
            residual_num,
            residual_den,
            threshold_num,
            threshold_den,
            note,
        } => {
            println!("receipt_kind=Refuted");
            println!("residual_exact={residual_num}/{residual_den}");
            println!("threshold_exact={threshold_num}/{threshold_den}");
            println!("note={note}");
        }
    }
    0
}

fn cmd_ingest_draft(args: &[String]) -> i32 {
    if args.len() != 1 {
        eprintln!("error: ingest-draft expects exactly 1 argument: <path.json|->");
        return 2;
    }
    let raw = match read_path_or_stdin(&args[0]) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    let draft = match parse_quad_draft_json(&raw) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("error: invalid quad-draft JSON: {e:?}");
            return 1;
        }
    };

    let turn = match draft.into_serial_turn(0, 1) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: S1 quad intake rejected incomplete/invalid draft: {e:?}");
            return 2;
        }
    };
    let patch = match draft.into_cover_patch("DRAFT-1", 0, 1) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: CoverPatch construction rejected draft: {e:?}");
            return 2;
        }
    };

    let mut site = CoverSite::new();
    let patch_verdict = site.add_patch(patch);
    if patch_verdict != StreamVerdict::Ding {
        eprintln!("error: CoverSite rejected draft patch: {patch_verdict:?}");
        return 2;
    }

    let mut cell = WorldCell::new();
    cell.charts.push_chart("s1_quad_intake");
    let cover_str = turn.cover.as_deref().unwrap_or("");
    let prior_hash = turn.prior_hash.unwrap_or([0u8; 32]);
    let alts = turn.alt.as_deref().unwrap_or(&[]);

    cell.charts.set_assumption("cover", cover_str);
    cell.charts.set_assumption("token", &turn.token);
    cell.charts.set_assumption("prior0_hash", hex32(&prior_hash));
    cell.charts.set_assumption("alt", alts.join(" | "));

    if cell.charts.query("cover") != StreamVerdict::Ding
        || cell.charts.query("token") != StreamVerdict::Ding
        || cell.charts.query("prior0_hash") != StreamVerdict::Ding
        || cell.charts.query("alt") != StreamVerdict::Ding
    {
        eprintln!("error: WorldCell ScopedCharts failed to bind admitted quad keys");
        return 2;
    }

    println!("status=ADMITTED");
    println!("schema={}", draft.schema);
    println!("untrusted_source={}", draft.untrusted_source);
    println!("stream_verdict=Ding");
    println!("cover={cover_str}");
    println!("token={}", turn.token);
    println!("prior_hash={}", hex32(&prior_hash));
    println!("alt_count={}", alts.len());
    println!("chart_depth={}", cell.charts.depth());
    println!("cell_alive={}", cell.alive);
    0
}

fn cmd_live_evolve(args: &[String]) -> i32 {
    if args.len() != 1 {
        eprintln!("error: live-evolve expects exactly 1 argument: <receipt.json>");
        return 2;
    }
    let raw = match fs::read_to_string(&args[0]) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed to read `{}`: {e}", args[0]);
            return 1;
        }
    };
    let parsed = match parse_receipt_json(&raw) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: invalid receipt JSON: {e:?}");
            return 1;
        }
    };

    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(100_000_000);
    if let Err(e) = gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel) {
        eprintln!("error: failed to admit bootstrap logic: {e:?}");
        return 1;
    }
    if let Err(e) = gs.admit_wenz(CLOSED_BAY_WENZ, Skin::Zh, &mut fuel) {
        eprintln!("error: failed to admit closed-bay model: {e:?}");
        return 1;
    }

    let ok_receipt = EmpiricalReceipt::Verified {
        digest: parsed.raw_digest,
    };
    match parsed.item_name.as_deref() {
        None | Some("蟹湾闭假") => {
            if let Err(e) = gs.attach_receipt("蟹湾实", ok_receipt) {
                eprintln!("error: attach_receipt failed: {e:?}");
                return 1;
            }
            if let Err(e) = gs.attach_receipt("蟹湾闭假", parsed.receipt.clone()) {
                eprintln!("error: attach_receipt failed: {e:?}");
                return 1;
            }
        }
        Some("蟹湾实") => {
            if let Err(e) = gs.attach_receipt("蟹湾实", parsed.receipt.clone()) {
                eprintln!("error: attach_receipt failed: {e:?}");
                return 1;
            }
            if let Err(e) = gs.attach_receipt("蟹湾闭假", ok_receipt) {
                eprintln!("error: attach_receipt failed: {e:?}");
                return 1;
            }
        }
        Some(other) => {
            eprintln!(
                "error: receipt item_name `{other}` is not in closed-bay cone (`蟹湾实`, `蟹湾闭假`)"
            );
            return 2;
        }
    }

    let prior_verdict = match gs.ask_grounded("闭湾稳态律", 2, &["蟹湾实", "蟹湾闭假"], &mut fuel) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: ask_grounded failed: {e:?}");
            return 1;
        }
    };

    let mut charts = ScopedCharts::new();
    charts.push_chart("snow_crab_closed_bay_lens");
    charts.set_assumption("closed_bay_ok", "true");
    charts.set_assumption("non_harvest_mortality", "omitted");
    if let Err(e) = charts.pop_lossy_seal(&["closed_bay_ok"], &["non_harvest_mortality"]) {
        eprintln!("error: pop_lossy_seal failed: {e:?}");
        return 1;
    }

    let proposal = EvolutionProposal {
        superseded_law_name: "闭湾稳态律".to_string(),
        new_law_name: "开湾平衡律".to_string(),
        new_split_at: 3,
        new_posit_names: vec![
            "蟹开湾实".to_string(),
            "蟹捕捞证".to_string(),
            "蟹外损证".to_string(),
        ],
        evolved_wenz_source: OPEN_BAY_EVOLVED_WENZ.to_string(),
        skin: Skin::Zh,
        verified_receipts: vec![
            (
                "蟹开湾实".to_string(),
                EmpiricalReceipt::Verified {
                    digest: parsed.raw_digest,
                },
            ),
            (
                "蟹捕捞证".to_string(),
                EmpiricalReceipt::Verified {
                    digest: parsed.raw_digest,
                },
            ),
            (
                "蟹外损证".to_string(),
                EmpiricalReceipt::Verified {
                    digest: parsed.raw_digest,
                },
            ),
        ],
        recovered_keys: vec!["non_harvest_mortality".to_string()],
        explicit_collision_reason: None,
        mdl_before: 6,
        mdl_after: 1,
        reuse_count: 4,
    };

    let outcome = match evolve_on_collision(&mut gs, &charts, &prior_verdict, &proposal, &mut fuel)
    {
        Ok(o) => o,
        Err(e) => {
            eprintln!("error: evolve_on_collision failed: {e:?}");
            return 1;
        }
    };

    let rec = match outcome {
        EvolutionOutcome::EvolvedAndVerified(rec) => rec,
        EvolutionOutcome::RejectedNoCollision => {
            eprintln!("status=REJECTED_NO_COLLISION (receipt did not reopen closed-bay cone)");
            return 2;
        }
        EvolutionOutcome::RejectedUnsealedOrMdl { reason } => {
            eprintln!("status=REJECTED_UNSEALED_OR_MDL: {reason}");
            return 2;
        }
        EvolutionOutcome::RejectedEvolvedNotGrounded { reason } => {
            eprintln!("status=REJECTED_EVOLVED_NOT_GROUNDED: {reason}");
            return 2;
        }
    };

    let prior_hash = prior_hash_of_items(&rec.used_posits);
    let dims = rec.used_posits.len();
    let required_classes = dims
        .try_into()
        .ok()
        .and_then(|d: u32| 1u64.checked_shl(d))
        .unwrap_or(u64::MAX);
    let turns = dims as u32;
    let vocab_size = 2u64;

    let mut agent = CoordFocusAgent::new(vec![false; dims], vec![0xAA, 0x55]);
    let anchors: Vec<(usize, bool)> = (0..dims).map(|ax| (ax, true)).collect();
    if let Err(e) = agent.apply_anchor_stream(&anchors) {
        eprintln!("error: CoordFocusAgent anchor failed: {e:?}");
        return 1;
    }
    let mut gate = match GroundingGate::new(AlphabetSymmetry::BijectiveS2, vocab_size) {
        Ok(g) => g,
        Err(e) => {
            eprintln!("error: GroundingGate init failed: {e:?}");
            return 1;
        }
    };
    if let Err(e) = gate.record_joint_clash(1, true) {
        eprintln!("error: record_joint_clash failed: {e:?}");
        return 1;
    }
    let permit = match gate.authorize_cut(prior_hash, prior_hash, turns, required_classes, &agent)
    {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: (C3) CutPermit denied: {e:?}");
            return 2;
        }
    };

    let mut cell = WorldCell::new();
    cell.charts = charts;
    let cut_verdict = cell.irrev_cut("EVOLVED_OPEN_BAY_DISPATCH", &permit);
    if cut_verdict != StreamVerdict::Ding || cell.alive {
        eprintln!("error: WorldCell::irrev_cut unexpected verdict: {cut_verdict:?}");
        return 2;
    }

    let failed_desc = match &prior_verdict {
        GroundedVerdict::ReopenedQue { failed_items, .. } => {
            let detail = failed_items
                .first()
                .map(|(_, f)| match f {
                    ReceiptFailure::RefutedReceipt {
                        residual_num,
                        residual_den,
                        threshold_num,
                        threshold_den,
                        ..
                    } => format!(
                        "RefutedReceipt({residual_num}/{residual_den} > {threshold_num}/{threshold_den})"
                    ),
                    other => format!("{other:?}"),
                })
                .unwrap_or_else(|| "none".to_string());
            format!("ReopenedQue(failed={}, {})", failed_items.len(), detail)
        }
        other => format!("{other:?}"),
    };

    println!("status=EVOLVED_AND_VERIFIED");
    println!("receipt_schema={}", parsed.schema);
    if let Some((num, den)) = parsed.ratio_exact {
        println!("ratio_exact={num}/{den}");
    }
    println!("prior_verdict={failed_desc}");
    println!("jiezi_recovered_keys={}", rec.recovered_keys.join(","));
    println!("old_face={}", hex32(&rec.old_face.0));
    println!("new_face={}", hex32(&rec.new_face.0));
    println!("retire_seq={}", rec.retire_receipt.seq);
    println!("retire_chain={}", hex32(&rec.retire_receipt.chain));
    println!("pure_face={}", hex32(&rec.pure_face.0));
    println!("skin_zh_bytes={}", rec.printed_wenz_zh.len());
    println!("skin_en_bytes={}", rec.printed_wenz_en.len());
    println!("skin_zh_preview={}", rec.printed_wenz_zh.lines().next().unwrap_or(""));
    println!("skin_en_preview={}", rec.printed_wenz_en.lines().next().unwrap_or(""));
    println!("referee_kernel=daoli-kernel-v2");
    println!("referee_root_id={}", rec.referee_root_id);
    println!("referee_goals_count={}", rec.referee_goals_count);
    println!("referee_cert_len={}", rec.referee_cert_len);
    println!(
        "c3_cut_permit=dims:{},turns:{},vocab:{},digest:{}",
        permit.dims,
        permit.turns,
        permit.vocab_size,
        hex32(&permit.permit_digest())
    );
    println!("world_cell_cut_verdict=Ding");
    println!("world_cell_alive={}", cell.alive);
    0
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SbMode {
    None,
    Bijective,
}

fn parse_bool_strict(s: &str) -> Result<bool, String> {
    match s {
        "true" => Ok(true),
        "false" => Ok(false),
        _ => Err(format!("expected `true` or `false`, got `{s}`")),
    }
}

fn cmd_cut_gate(args: &[String]) -> i32 {
    let mut prior_match: Option<bool> = None;
    let mut dims: Option<usize> = None;
    let mut vocab: Option<u64> = None;
    let mut turns: Option<u32> = None;
    let mut sb: Option<SbMode> = None;

    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        if i + 1 >= args.len() {
            eprintln!("error: missing value for `{flag}`");
            return 2;
        }
        let val = args[i + 1].as_str();
        match flag {
            "--prior-match" => {
                if prior_match.is_some() {
                    eprintln!("error: duplicate flag `--prior-match`");
                    return 2;
                }
                match parse_bool_strict(val) {
                    Ok(b) => prior_match = Some(b),
                    Err(e) => {
                        eprintln!("error: --prior-match {e}");
                        return 2;
                    }
                }
            }
            "--dims" => {
                if dims.is_some() {
                    eprintln!("error: duplicate flag `--dims`");
                    return 2;
                }
                match val.parse::<usize>() {
                    Ok(n) => dims = Some(n),
                    Err(_) => {
                        eprintln!("error: --dims expects unsigned integer, got `{val}`");
                        return 2;
                    }
                }
            }
            "--vocab" => {
                if vocab.is_some() {
                    eprintln!("error: duplicate flag `--vocab`");
                    return 2;
                }
                match val.parse::<u64>() {
                    Ok(n) => vocab = Some(n),
                    Err(_) => {
                        eprintln!("error: --vocab expects unsigned integer, got `{val}`");
                        return 2;
                    }
                }
            }
            "--turns" => {
                if turns.is_some() {
                    eprintln!("error: duplicate flag `--turns`");
                    return 2;
                }
                match val.parse::<u32>() {
                    Ok(n) => turns = Some(n),
                    Err(_) => {
                        eprintln!("error: --turns expects unsigned integer, got `{val}`");
                        return 2;
                    }
                }
            }
            "--sb" => {
                if sb.is_some() {
                    eprintln!("error: duplicate flag `--sb`");
                    return 2;
                }
                match val {
                    "none" => sb = Some(SbMode::None),
                    "bijective" => sb = Some(SbMode::Bijective),
                    _ => {
                        eprintln!("error: --sb expects `none` or `bijective`, got `{val}`");
                        return 2;
                    }
                }
            }
            other => {
                eprintln!("error: unknown flag `{other}`");
                return 2;
            }
        }
        i += 2;
    }

    let (Some(prior_match), Some(dims), Some(vocab), Some(turns), Some(sb)) =
        (prior_match, dims, vocab, turns, sb)
    else {
        eprintln!(
            "error: cut-gate requires --prior-match, --dims, --vocab, --turns, and --sb"
        );
        return 2;
    };

    let hash_a = [0x11u8; 32];
    let hash_b = if prior_match { hash_a } else { [0x22u8; 32] };
    let required_classes = if dims < 64 { 1u64 << dims } else { u64::MAX };

    let mut agent = CoordFocusAgent::new(vec![false; dims], vec![0xAA]);
    if dims > 0 {
        let anchors: Vec<(usize, bool)> = (0..dims).map(|ax| (ax, true)).collect();
        if let Err(e) = agent.apply_anchor_stream(&anchors) {
            eprintln!("error: CoordFocusAgent failed: {e:?}");
            return 2;
        }
    }

    let sym = match sb {
        SbMode::None => AlphabetSymmetry::UnconstrainedB(vocab),
        SbMode::Bijective => {
            if vocab == 2 {
                AlphabetSymmetry::BijectiveS2
            } else {
                AlphabetSymmetry::BijectiveSB(vocab)
            }
        }
    };

    let mut gate = match GroundingGate::new(sym, vocab) {
        Ok(g) => g,
        Err(e) => {
            eprintln!("cut_gate=DENIED reason={e:?}");
            return 2;
        }
    };

    if sb == SbMode::Bijective {
        if vocab > 4096 {
            eprintln!("cut_gate=DENIED reason=vocab exceeds CLI calibration bound (4096)");
            return 2;
        }
        for sym_id in 1..vocab {
            if let Err(e) = gate.record_joint_clash(sym_id, true) {
                eprintln!("cut_gate=DENIED reason={e:?}");
                return 2;
            }
        }
    }

    match gate.authorize_cut(hash_a, hash_b, turns, required_classes, &agent) {
        Ok(permit) => {
            println!("cut_gate=PERMITTED");
            println!("dims={}", permit.dims);
            println!("vocab={}", permit.vocab_size);
            println!("turns={}", permit.turns);
            println!("required_classes={required_classes}");
            println!("permit_digest={}", hex32(&permit.permit_digest()));
            0
        }
        Err(verdict) => {
            let tag = match &verdict {
                FocusVerdict::PriorDivergence { .. } => "PriorDivergence",
                FocusVerdict::BandwidthInsufficient { .. } => "BandwidthInsufficient",
                FocusVerdict::InvalidParameters { .. } => "InvalidParameters",
                FocusVerdict::OmittedAxes { .. } => "OmittedAxes",
                FocusVerdict::SurfaceOnlyUngrounded { .. } => "SurfaceOnlyUngrounded",
                FocusVerdict::JointOutcomeConflict { .. } => "JointOutcomeConflict",
                FocusVerdict::InvalidAxis { .. } => "InvalidAxis",
                FocusVerdict::InvalidCalibrationSymbol { .. } => "InvalidCalibrationSymbol",
                FocusVerdict::SynchronizedAndGrounded => "SynchronizedAndGrounded",
            };
            eprintln!("cut_gate=DENIED variant={tag} detail={verdict:?}");
            2
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some((sub, rest)) = args.split_first() else {
        print_usage();
        return ExitCode::from(2);
    };

    let code = match sub.as_str() {
        "check-receipt" => cmd_check_receipt(rest),
        "ingest-draft" => cmd_ingest_draft(rest),
        "live-evolve" => cmd_live_evolve(rest),
        "cut-gate" => cmd_cut_gate(rest),
        "--help" | "-h" | "help" => {
            print_usage();
            0
        }
        other => {
            eprintln!("error: unknown subcommand `{other}`");
            print_usage();
            2
        }
    };
    ExitCode::from(code as u8)
}
