#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use daoli_wen_m0::{
    discover_operator, evolve_on_collision, hex32_lower, parse_cover_check_json,
    parse_domain_bundle_json, parse_evolution_proposal_json, parse_genesis_env_json,
    parse_gov_action_json, parse_quad_draft_json, parse_receipt_json, prior_hash_of_items,
    push_json_escaped, AlphabetSymmetry, CandidateAnswerSummary, CoordFocusAgent, CoverChartOp,
    CoverPatch, CoverSite, DomainBundle, EmpiricalReceipt, EvolutionOutcome, EvolutionProposal,
    FocusVerdict, GenesisOutcome, GroundedStore, GroundedVerdict, GroundingGate, ItemExplanation,
    MacroSymbol, OperatorLibrary, ReceiptFailure, ScopedCharts, StreamVerdict, TransitionEnv,
    WorkspaceEvolution, WorkspaceManifest, WorkspaceReceipt, WorkspaceRetirement, WorkspaceSource,
    WorldCell,
};
use daoli_wen_dong::ItemAt;
use daoli_wen_skin::{parse_wenz, Skin};
use daoli_wen_ti::sha256::Sha256;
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
           cut-gate --prior-match <true|false> --dims <n> --vocab <n> --turns <n> --sb <none|bijective>\n  \
           ask [--wenz <file> ...] [--workspace <ws.json>] [--skin zh|en] [--no-bootstrap] --law <name> --split <n> [--posit <name> ...] [--receipt <item>=<path.json> ...] [--domain <bundle.json>] [--json]\n  \
           explain [--wenz <file> ...] [--workspace <ws.json>] [--skin zh|en] [--no-bootstrap] --item <name> [--split <n>] [--render zh|en|both] [--json]\n  \
           evolve [--wenz <file> ...] [--workspace <ws.json>] [--skin zh|en] [--no-bootstrap] --law <name> --split <n> [--posit <name> ...] [--receipt <item>=<path.json> ...] [--domain <bundle.json>] --proposal <proposal.json> [--json]\n  \
           workspace init <ws.json> [--no-bootstrap]\n  \
           workspace add-wenz <ws.json> <file.wenz> [--skin zh|en]\n  \
           workspace attach-receipt <ws.json> <item_name> <receipt.json>\n  \
           workspace status <ws.json> [--json]\n  \
           workspace gov-status <ws.json> [--json]\n  \
           workspace gov-step <ws.json> --action-json <path.json|-> [--json]\n  \
           cover-check <spec.json|-> [--json]\n  \
           genesis-probe <env.json|-> [--json]"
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

// ---------------------------------------------------------------------------
// M2 generic engine, workspace, ask, explain & evolve CLI commands
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum RenderSkin {
    Zh,
    En,
    Both,
}

fn parse_cli_skin(s: &str) -> Result<Skin, String> {
    match s {
        "zh" => Ok(Skin::Zh),
        "en" => Ok(Skin::En),
        other => Err(format!("expected `zh` or `en`, got `{other}`")),
    }
}

fn parse_render_skin(s: &str) -> Result<RenderSkin, String> {
    match s {
        "zh" => Ok(RenderSkin::Zh),
        "en" => Ok(RenderSkin::En),
        "both" => Ok(RenderSkin::Both),
        other => Err(format!("expected `zh`, `en`, or `both`, got `{other}`")),
    }
}

fn resolve_ws_entry_path(ws_path: &Path, entry_path: &str) -> PathBuf {
    let p = Path::new(entry_path);
    if p.is_absolute() {
        return p.to_path_buf();
    }
    if let Some(parent) = ws_path.parent() {
        if !parent.as_os_str().is_empty() {
            let candidate = parent.join(p);
            if candidate.exists() {
                return candidate;
            }
        }
    }
    p.to_path_buf()
}

fn store_path_for_workspace(input_path: &Path) -> String {
    match fs::canonicalize(input_path) {
        Ok(abs) => abs.to_string_lossy().into_owned(),
        Err(_) => {
            if input_path.is_absolute() {
                input_path.to_string_lossy().into_owned()
            } else if let Ok(cwd) = env::current_dir() {
                cwd.join(input_path).to_string_lossy().into_owned()
            } else {
                input_path.to_string_lossy().into_owned()
            }
        }
    }
}

fn write_workspace_manifest(ws_path: &Path, ws: &WorkspaceManifest) -> Result<(), String> {
    if let Some(parent) = ws_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create directory `{}`: {e}", parent.display()))?;
        }
    }
    fs::write(ws_path, ws.to_json())
        .map_err(|e| format!("failed to write `{}`: {e}", ws_path.display()))
}

fn load_workspace_manifest(ws_path: &Path) -> Result<WorkspaceManifest, String> {
    let raw = fs::read_to_string(ws_path)
        .map_err(|e| format!("failed to read workspace `{}`: {e}", ws_path.display()))?;
    WorkspaceManifest::from_json(&raw)
        .map_err(|e| format!("invalid workspace manifest `{}`: {e:?}", ws_path.display()))
}

struct LoadedEngine {
    gs: GroundedStore,
    fuel: Fuel,
    workspace: Option<(PathBuf, WorkspaceManifest)>,
}

fn load_engine(
    workspace_path: Option<&Path>,
    wenz_files: &[PathBuf],
    skin: Skin,
    no_bootstrap: bool,
    cli_receipts: &[(String, PathBuf)],
) -> Result<LoadedEngine, String> {
    let mut gs = GroundedStore::new();
    let mut fuel = Fuel::new(200_000_000);
    let mut loaded_ws = None;

    if let Some(ws_path) = workspace_path {
        let ws = load_workspace_manifest(ws_path)?;
        let mut loaded_sources = Vec::with_capacity(ws.sources.len());
        for src in &ws.sources {
            let resolved = resolve_ws_entry_path(ws_path, &src.path);
            let bytes = fs::read(&resolved).map_err(|e| {
                format!(
                    "failed to read workspace source `{}`: {e}",
                    resolved.display()
                )
            })?;
            let actual_hex = hex32_lower(&Sha256::digest(&bytes));
            if actual_hex != src.sha256_hex {
                return Err(format!(
                    "workspace source `{}` is STALE (expected sha256 {}, actual {})",
                    src.path, src.sha256_hex, actual_hex
                ));
            }
            let text = String::from_utf8(bytes).map_err(|e| {
                format!(
                    "workspace source `{}` is not valid UTF-8: {e}",
                    resolved.display()
                )
            })?;
            loaded_sources.push(text);
        }
        let source_refs: Vec<&str> = loaded_sources.iter().map(String::as_str).collect();
        let mut effective_ws = ws.clone();
        if no_bootstrap {
            effective_ws.bootstrap_included = false;
        }
        let bootstrap_arg = if effective_ws.bootstrap_included {
            Some(BOOTSTRAP_LOGIC)
        } else {
            None
        };
        effective_ws
            .replay_into(&mut gs, bootstrap_arg, &source_refs, &mut fuel)
            .map_err(|e| format!("failed to replay workspace `{}`: {e:?}", ws_path.display()))?;

        for rc in &ws.receipts {
            let resolved = resolve_ws_entry_path(ws_path, &rc.path);
            let bytes = fs::read(&resolved).map_err(|e| {
                format!(
                    "failed to read workspace receipt `{}`: {e}",
                    resolved.display()
                )
            })?;
            let drift = WorkspaceManifest::check_receipt_drift(&rc.sha256_hex, &bytes)
                .map_err(|e| format!("invalid stored receipt digest for `{}`: {e:?}", rc.item_name))?;
            let receipt = match drift {
                Some(stale) => stale,
                None => {
                    let raw = String::from_utf8(bytes).map_err(|e| {
                        format!("receipt `{}` is not valid UTF-8: {e}", resolved.display())
                    })?;
                    let parsed = parse_receipt_json(&raw).map_err(|e| {
                        format!("invalid receipt JSON `{}`: {e:?}", resolved.display())
                    })?;
                    if let Some(inner) = &parsed.item_name {
                        if inner != &rc.item_name {
                            return Err(format!(
                                "receipt `{}` item_name `{inner}` mismatches workspace attachment `{}`",
                                resolved.display(),
                                rc.item_name
                            ));
                        }
                    }
                    parsed.receipt
                }
            };
            gs.attach_receipt(&rc.item_name, receipt)
                .map_err(|e| format!("failed to attach workspace receipt `{}`: {e:?}", rc.item_name))?;
        }

        loaded_ws = Some((ws_path.to_path_buf(), ws));
    } else if !no_bootstrap {
        gs.admit_wenz(BOOTSTRAP_LOGIC, Skin::Zh, &mut fuel)
            .map_err(|e| format!("failed to admit bootstrap logic: {e:?}"))?;
    }

    for path in wenz_files {
        let src = fs::read_to_string(path)
            .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
        gs.admit_wenz(&src, skin, &mut fuel)
            .map_err(|e| format!("failed to admit `{}`: {e:?}", path.display()))?;
    }

    for (item_name, rpath) in cli_receipts {
        let raw = fs::read_to_string(rpath)
            .map_err(|e| format!("failed to read receipt `{}`: {e}", rpath.display()))?;
        let parsed = parse_receipt_json(&raw)
            .map_err(|e| format!("invalid receipt JSON `{}`: {e:?}", rpath.display()))?;
        if let Some(inner) = &parsed.item_name {
            if inner != item_name {
                return Err(format!(
                    "receipt `{}` item_name `{inner}` mismatches `--receipt {item_name}=...`",
                    rpath.display()
                ));
            }
        }
        gs.attach_receipt(item_name, parsed.receipt)
            .map_err(|e| format!("failed to attach receipt to `{item_name}`: {e:?}"))?;
    }

    Ok(LoadedEngine {
        gs,
        fuel,
        workspace: loaded_ws,
    })
}

fn load_domain_bundle(path: &Path) -> Result<DomainBundle, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read domain bundle `{}`: {e}", path.display()))?;
    parse_domain_bundle_json(&raw)
        .map_err(|e| format!("invalid domain bundle `{}`: {e:?}", path.display()))
}

fn json_str(s: &str) -> String {
    let mut out = String::new();
    push_json_escaped(&mut out, s);
    out
}

fn json_item_at(at: ItemAt) -> String {
    format!(
        "{{\"face_hex\":{},\"item_idx\":{}}}",
        json_str(&hex32_lower(&at.face.0)),
        at.item.0
    )
}

fn json_receipt_failure(at: ItemAt, f: &ReceiptFailure) -> String {
    let item_json = json_item_at(at);
    match f {
        ReceiptFailure::MissingReceipt => {
            format!("{{\"item\":{item_json},\"kind\":\"MissingReceipt\"}}")
        }
        ReceiptFailure::StaleReceipt {
            expected_digest,
            actual_digest,
        } => format!(
            "{{\"item\":{item_json},\"kind\":\"StaleReceipt\",\"expected_digest_hex\":{},\"actual_digest_hex\":{}}}",
            json_str(&hex32_lower(expected_digest)),
            json_str(&hex32_lower(actual_digest))
        ),
        ReceiptFailure::RefutedReceipt {
            residual_num,
            residual_den,
            threshold_num,
            threshold_den,
            note,
        } => format!(
            "{{\"item\":{item_json},\"kind\":\"RefutedReceipt\",\"residual_exact\":{},\"threshold_exact\":{},\"note\":{}}}",
            json_str(&format!("{residual_num}/{residual_den}")),
            json_str(&format!("{threshold_num}/{threshold_den}")),
            json_str(note)
        ),
        ReceiptFailure::UngroundedNonYanWall { wall_bits } => format!(
            "{{\"item\":{item_json},\"kind\":\"UngroundedNonYanWall\",\"wall_bits\":{wall_bits}}}"
        ),
        ReceiptFailure::DomainViolation { reason } => format!(
            "{{\"item\":{item_json},\"kind\":\"DomainViolation\",\"reason\":{}}}",
            json_str(reason)
        ),
    }
}

fn verdict_tag(v: &GroundedVerdict) -> &'static str {
    match v {
        GroundedVerdict::GroundedDing { .. } => "GroundedDing",
        GroundedVerdict::ReopenedQue { .. } => "ReopenedQue",
        GroundedVerdict::Wei { .. } => "Wei",
        GroundedVerdict::OtherVerdict { .. } => "OtherVerdict",
        GroundedVerdict::AmbiguousAnswers { .. } => "AmbiguousAnswers",
        GroundedVerdict::NoAnswer => "NoAnswer",
    }
}

fn json_candidate_summary(c: &CandidateAnswerSummary) -> String {
    let matched: Vec<String> = c
        .matched_posits
        .iter()
        .map(|(entry, at, name)| {
            let name_json = match name {
                Some(n) => json_str(n),
                None => "null".to_string(),
            };
            format!(
                "{{\"entry\":{entry},\"item\":{},\"name\":{name_json}}}",
                json_item_at(*at)
            )
        })
        .collect();
    let missing: Vec<String> = c.missing_indices.iter().map(|i| i.to_string()).collect();
    let used_posits: Vec<String> = c.used_posits.iter().map(|&a| json_item_at(a)).collect();
    let used_cone: Vec<String> = c.used_cone.iter().map(|&a| json_item_at(a)).collect();
    let failed: Vec<String> = c
        .failed_items
        .iter()
        .map(|(a, f)| json_receipt_failure(*a, f))
        .collect();
    format!(
        "{{\"index\":{},\"verdict_name\":{},\"grounded_verdict\":{},\"pure_li\":{},\"matched_posits\":[{}],\"missing_indices\":[{}],\"used_posits\":[{}],\"used_cone\":[{}],\"failed_items\":[{}]}}",
        c.index,
        json_str(&c.verdict_name),
        json_str(verdict_tag(&c.grounded_verdict)),
        c.pure_li,
        matched.join(","),
        missing.join(","),
        used_posits.join(","),
        used_cone.join(","),
        failed.join(",")
    )
}

fn wall_label_list(bits: u8) -> Vec<&'static str> {
    use daoli_wen_ti::Wall;
    let mut out = Vec::new();
    if bits == Wall::LI.bits() {
        out.push("理");
        return out;
    }
    if (bits & Wall::YAN.bits()) != 0 {
        out.push("验");
    }
    if (bits & Wall::YUAN.bits()) != 0 {
        out.push("愿");
    }
    if (bits & Wall::YUN.bits()) != 0 {
        out.push("运");
    }
    if (bits & Wall::GUI.bits()) != 0 {
        out.push("归");
    }
    if (bits & Wall::WEN.bits()) != 0 {
        out.push("闻");
    }
    out
}

fn cmd_ask(args: &[String]) -> i32 {
    let mut wenz_files: Vec<PathBuf> = Vec::new();
    let mut workspace: Option<PathBuf> = None;
    let mut skin = Skin::Zh;
    let mut skin_set = false;
    let mut no_bootstrap = false;
    let mut law: Option<String> = None;
    let mut split: Option<usize> = None;
    let mut posits: Vec<String> = Vec::new();
    let mut receipts: Vec<(String, PathBuf)> = Vec::new();
    let mut domain_path: Option<PathBuf> = None;
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--no-bootstrap" => {
                no_bootstrap = true;
                i += 1;
            }
            "--json" => {
                json_out = true;
                i += 1;
            }
            flag @ ("--wenz" | "--workspace" | "--skin" | "--law" | "--split" | "--posit"
            | "--receipt" | "--domain") => {
                if i + 1 >= args.len() {
                    eprintln!("error: missing value for `{flag}`");
                    return 1;
                }
                let val = &args[i + 1];
                match flag {
                    "--wenz" => wenz_files.push(PathBuf::from(val)),
                    "--workspace" => {
                        if workspace.is_some() {
                            eprintln!("error: duplicate `--workspace`");
                            return 1;
                        }
                        workspace = Some(PathBuf::from(val));
                    }
                    "--skin" => {
                        if skin_set {
                            eprintln!("error: duplicate `--skin`");
                            return 1;
                        }
                        match parse_cli_skin(val) {
                            Ok(s) => {
                                skin = s;
                                skin_set = true;
                            }
                            Err(e) => {
                                eprintln!("error: --skin {e}");
                                return 1;
                            }
                        }
                    }
                    "--law" => {
                        if law.is_some() {
                            eprintln!("error: duplicate `--law`");
                            return 1;
                        }
                        law = Some(val.clone());
                    }
                    "--split" => {
                        if split.is_some() {
                            eprintln!("error: duplicate `--split`");
                            return 1;
                        }
                        match val.parse::<usize>() {
                            Ok(n) => split = Some(n),
                            Err(_) => {
                                eprintln!("error: --split expects unsigned integer, got `{val}`");
                                return 1;
                            }
                        }
                    }
                    "--posit" => posits.push(val.clone()),
                    "--receipt" => {
                        let Some((item, path)) = val.split_once('=') else {
                            eprintln!("error: --receipt expects `<item>=<path.json>`, got `{val}`");
                            return 1;
                        };
                        if item.trim().is_empty() || path.trim().is_empty() {
                            eprintln!("error: --receipt expects non-empty `<item>=<path.json>`, got `{val}`");
                            return 1;
                        }
                        receipts.push((item.to_string(), PathBuf::from(path)));
                    }
                    "--domain" => {
                        if domain_path.is_some() {
                            eprintln!("error: duplicate `--domain`");
                            return 1;
                        }
                        domain_path = Some(PathBuf::from(val));
                    }
                    _ => unreachable!(),
                }
                i += 2;
            }
            other => {
                eprintln!("error: unknown argument `{other}`");
                return 1;
            }
        }
    }

    let (Some(law), Some(split)) = (law, split) else {
        eprintln!("error: ask requires --law <name> and --split <n>");
        return 1;
    };

    let domain_bundle = match domain_path.as_deref() {
        Some(p) => match load_domain_bundle(p) {
            Ok(b) => Some(b),
            Err(e) => {
                eprintln!("error: {e}");
                return 1;
            }
        },
        None => None,
    };

    let mut engine = match load_engine(
        workspace.as_deref(),
        &wenz_files,
        skin,
        no_bootstrap,
        &receipts,
    ) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };

    let posit_refs: Vec<&str> = posits.iter().map(String::as_str).collect();
    let verdict = if let Some(bundle) = &domain_bundle {
        engine.gs.ask_grounded_in_domain(
            &law,
            split,
            &posit_refs,
            &bundle.domain,
            &bundle.actual_state,
            &bundle.witness,
            &mut engine.fuel,
        )
    } else {
        engine
            .gs
            .ask_grounded(&law, split, &posit_refs, &mut engine.fuel)
    };

    let verdict = match verdict {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: ask failed: {e:?}");
            return 1;
        }
    };

    let need_candidates =
        json_out || matches!(verdict, GroundedVerdict::AmbiguousAnswers { .. });
    let candidates = if need_candidates {
        match engine
            .gs
            .inspect_law_candidates(&law, split, &posit_refs, &mut engine.fuel)
        {
            Ok(c) => c,
            Err(e) => {
                eprintln!("error: inspect_law_candidates failed: {e:?}");
                return 1;
            }
        }
    } else {
        Vec::new()
    };

    let exit_code = if matches!(verdict, GroundedVerdict::GroundedDing { .. }) {
        0
    } else {
        2
    };

    if json_out {
        let mut pure_li = false;
        let mut used_posits = Vec::new();
        let mut used_cone = Vec::new();
        let mut failed_items = Vec::new();
        let mut missing_indices = Vec::new();
        let mut obligation_count = 0usize;
        let mut other_name: Option<String> = None;

        match &verdict {
            GroundedVerdict::GroundedDing {
                used_posits: up,
                used_cone: uc,
                pure_li: pl,
                ..
            } => {
                pure_li = *pl;
                used_posits = up.iter().map(|&a| json_item_at(a)).collect();
                used_cone = uc.iter().map(|&a| json_item_at(a)).collect();
            }
            GroundedVerdict::ReopenedQue {
                inner_checked,
                failed_items: fi,
            } => {
                pure_li = inner_checked.wall.is_pure_li();
                failed_items = fi
                    .iter()
                    .map(|(a, f)| json_receipt_failure(*a, f))
                    .collect();
            }
            GroundedVerdict::Wei {
                missing_indices: mi,
                obligation_count: oc,
            } => {
                missing_indices = mi.iter().map(|x| x.to_string()).collect();
                obligation_count = *oc;
            }
            GroundedVerdict::OtherVerdict { name } => {
                other_name = Some(name.clone());
            }
            GroundedVerdict::AmbiguousAnswers { .. } | GroundedVerdict::NoAnswer => {}
        }

        let cand_json: Vec<String> = candidates.iter().map(json_candidate_summary).collect();
        let domain_json = match &domain_bundle {
            Some(b) => json_str(&b.domain.domain_id),
            None => "null".to_string(),
        };
        let other_json = match &other_name {
            Some(n) => json_str(n),
            None => "null".to_string(),
        };
        println!(
            "{{\"schema\":\"m0-ask-result/v1\",\"law\":{},\"split\":{split},\"verdict\":{},\"pure_li\":{pure_li},\"domain_id\":{domain_json},\"used_posits\":[{}],\"used_cone\":[{}],\"failed_items\":[{}],\"missing_indices\":[{}],\"obligation_count\":{obligation_count},\"other_verdict\":{other_json},\"candidate_count\":{},\"candidates\":[{}]}}",
            json_str(&law),
            json_str(verdict_tag(&verdict)),
            used_posits.join(","),
            used_cone.join(","),
            failed_items.join(","),
            missing_indices.join(","),
            candidates.len(),
            cand_json.join(",")
        );
    } else {
        println!("verdict={}", verdict_tag(&verdict));
        println!("law={law}");
        println!("split={split}");
        if let Some(b) = &domain_bundle {
            println!("domain_id={}", b.domain.domain_id);
        }
        match &verdict {
            GroundedVerdict::GroundedDing {
                used_posits,
                used_cone,
                pure_li,
                ..
            } => {
                println!("pure_li={pure_li}");
                println!("used_posits={}", used_posits.len());
                println!("used_cone={}", used_cone.len());
            }
            GroundedVerdict::ReopenedQue { failed_items, .. } => {
                println!("failed_count={}", failed_items.len());
                for (at, f) in failed_items {
                    println!(
                        "failure={}:{} {:?}",
                        hex32_lower(&at.face.0),
                        at.item.0,
                        f
                    );
                }
            }
            GroundedVerdict::Wei {
                missing_indices,
                obligation_count,
            } => {
                println!("missing_indices={missing_indices:?}");
                println!("obligation_count={obligation_count}");
            }
            GroundedVerdict::AmbiguousAnswers { count, .. } => {
                println!("candidate_count={count}");
                for c in &candidates {
                    println!(
                        "candidate[{}]=verdict:{} grounded:{} pure_li:{} failed:{}",
                        c.index,
                        c.verdict_name,
                        verdict_tag(&c.grounded_verdict),
                        c.pure_li,
                        c.failed_items.len()
                    );
                }
            }
            GroundedVerdict::OtherVerdict { name } => {
                println!("other_verdict={name}");
            }
            GroundedVerdict::NoAnswer => {}
        }
    }

    exit_code
}

fn cmd_explain(args: &[String]) -> i32 {
    let mut wenz_files: Vec<PathBuf> = Vec::new();
    let mut workspace: Option<PathBuf> = None;
    let mut skin = Skin::Zh;
    let mut skin_set = false;
    let mut no_bootstrap = false;
    let mut item: Option<String> = None;
    let mut split: Option<usize> = None;
    let mut render = RenderSkin::Both;
    let mut render_set = false;
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--no-bootstrap" => {
                no_bootstrap = true;
                i += 1;
            }
            "--json" => {
                json_out = true;
                i += 1;
            }
            flag @ ("--wenz" | "--workspace" | "--skin" | "--item" | "--split" | "--render") => {
                if i + 1 >= args.len() {
                    eprintln!("error: missing value for `{flag}`");
                    return 1;
                }
                let val = &args[i + 1];
                match flag {
                    "--wenz" => wenz_files.push(PathBuf::from(val)),
                    "--workspace" => {
                        if workspace.is_some() {
                            eprintln!("error: duplicate `--workspace`");
                            return 1;
                        }
                        workspace = Some(PathBuf::from(val));
                    }
                    "--skin" => {
                        if skin_set {
                            eprintln!("error: duplicate `--skin`");
                            return 1;
                        }
                        match parse_cli_skin(val) {
                            Ok(s) => {
                                skin = s;
                                skin_set = true;
                            }
                            Err(e) => {
                                eprintln!("error: --skin {e}");
                                return 1;
                            }
                        }
                    }
                    "--item" => {
                        if item.is_some() {
                            eprintln!("error: duplicate `--item`");
                            return 1;
                        }
                        item = Some(val.clone());
                    }
                    "--split" => {
                        if split.is_some() {
                            eprintln!("error: duplicate `--split`");
                            return 1;
                        }
                        match val.parse::<usize>() {
                            Ok(n) => split = Some(n),
                            Err(_) => {
                                eprintln!("error: --split expects unsigned integer, got `{val}`");
                                return 1;
                            }
                        }
                    }
                    "--render" => {
                        if render_set {
                            eprintln!("error: duplicate `--render`");
                            return 1;
                        }
                        match parse_render_skin(val) {
                            Ok(r) => {
                                render = r;
                                render_set = true;
                            }
                            Err(e) => {
                                eprintln!("error: --render {e}");
                                return 1;
                            }
                        }
                    }
                    _ => unreachable!(),
                }
                i += 2;
            }
            other => {
                eprintln!("error: unknown argument `{other}`");
                return 1;
            }
        }
    }

    let Some(item) = item else {
        eprintln!("error: explain requires --item <name>");
        return 1;
    };

    let mut engine = match load_engine(
        workspace.as_deref(),
        &wenz_files,
        skin,
        no_bootstrap,
        &[],
    ) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };

    let exp: ItemExplanation = match engine.gs.explain_item(&item, split, &mut engine.fuel) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("error: explain_item failed: {e:?}");
            return 1;
        }
    };

    let walls = wall_label_list(exp.wall_bits);
    if json_out {
        let wall_labels_json: Vec<String> = walls.iter().map(|s| json_str(s)).collect();
        let unused_json: Vec<String> = exp.unused_binders.iter().map(|u| u.to_string()).collect();
        let unit_id_json = exp
            .unit_id
            .as_deref()
            .map(json_str)
            .unwrap_or_else(|| "null".to_string());
        let zh_json = exp
            .name_zh
            .as_deref()
            .map(json_str)
            .unwrap_or_else(|| "null".to_string());
        let en_json = exp
            .name_en
            .as_deref()
            .map(json_str)
            .unwrap_or_else(|| "null".to_string());
        let heir_json = exp
            .heir_face
            .map(|f| json_str(&hex32_lower(&f.0)))
            .unwrap_or_else(|| "null".to_string());
        let wenz_zh_json = if matches!(render, RenderSkin::Zh | RenderSkin::Both) {
            json_str(&exp.wenz_zh)
        } else {
            "null".to_string()
        };
        let wenz_en_json = if matches!(render, RenderSkin::En | RenderSkin::Both) {
            json_str(&exp.wenz_en)
        } else {
            "null".to_string()
        };
        println!(
            "{{\"schema\":\"m0-explain-result/v1\",\"item\":{},\"item_at\":{},\"unit_id\":{unit_id_json},\"name_zh\":{zh_json},\"name_en\":{en_json},\"wall_bits\":{},\"wall_labels\":[{}],\"pure_li\":{},\"stratum\":{},\"retired\":{},\"heir_face_hex\":{heir_json},\"telescope_len\":{},\"unused_binders\":[{}],\"wenz_zh\":{wenz_zh_json},\"wenz_en\":{wenz_en_json}}}",
            json_str(&item),
            json_item_at(exp.item_at),
            exp.wall_bits,
            wall_labels_json.join(","),
            exp.pure_li,
            exp.stratum,
            exp.retired,
            exp.telescope_len,
            unused_json.join(",")
        );
    } else {
        println!("item={item}");
        println!(
            "item_at={}:{}",
            hex32_lower(&exp.item_at.face.0),
            exp.item_at.item.0
        );
        if let Some(uid) = &exp.unit_id {
            println!("unit_id={uid}");
        }
        if let Some(zh) = &exp.name_zh {
            println!("name_zh={zh}");
        }
        if let Some(en) = &exp.name_en {
            println!("name_en={en}");
        }
        println!("wall_bits={}", exp.wall_bits);
        println!("walls={}", walls.join(","));
        println!("pure_li={}", exp.pure_li);
        println!("stratum={}", exp.stratum);
        println!("retired={}", exp.retired);
        if let Some(heir) = exp.heir_face {
            println!("heir_face_hex={}", hex32_lower(&heir.0));
        }
        println!("telescope_len={}", exp.telescope_len);
        println!("unused_binders={:?}", exp.unused_binders);
        if matches!(render, RenderSkin::Zh | RenderSkin::Both) {
            println!("--- wenz_zh ---\n{}", exp.wenz_zh);
        }
        if matches!(render, RenderSkin::En | RenderSkin::Both) {
            println!("--- wenz_en ---\n{}", exp.wenz_en);
        }
    }

    0
}

fn cmd_evolve(args: &[String]) -> i32 {
    let mut wenz_files: Vec<PathBuf> = Vec::new();
    let mut workspace: Option<PathBuf> = None;
    let mut skin = Skin::Zh;
    let mut skin_set = false;
    let mut no_bootstrap = false;
    let mut law: Option<String> = None;
    let mut split: Option<usize> = None;
    let mut posits: Vec<String> = Vec::new();
    let mut receipts: Vec<(String, PathBuf)> = Vec::new();
    let mut domain_path: Option<PathBuf> = None;
    let mut proposal_path: Option<PathBuf> = None;
    let mut json_out = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--no-bootstrap" => {
                no_bootstrap = true;
                i += 1;
            }
            "--json" => {
                json_out = true;
                i += 1;
            }
            flag @ ("--wenz" | "--workspace" | "--skin" | "--law" | "--split" | "--posit"
            | "--receipt" | "--domain" | "--proposal") => {
                if i + 1 >= args.len() {
                    eprintln!("error: missing value for `{flag}`");
                    return 1;
                }
                let val = &args[i + 1];
                match flag {
                    "--wenz" => wenz_files.push(PathBuf::from(val)),
                    "--workspace" => {
                        if workspace.is_some() {
                            eprintln!("error: duplicate `--workspace`");
                            return 1;
                        }
                        workspace = Some(PathBuf::from(val));
                    }
                    "--skin" => {
                        if skin_set {
                            eprintln!("error: duplicate `--skin`");
                            return 1;
                        }
                        match parse_cli_skin(val) {
                            Ok(s) => {
                                skin = s;
                                skin_set = true;
                            }
                            Err(e) => {
                                eprintln!("error: --skin {e}");
                                return 1;
                            }
                        }
                    }
                    "--law" => {
                        if law.is_some() {
                            eprintln!("error: duplicate `--law`");
                            return 1;
                        }
                        law = Some(val.clone());
                    }
                    "--split" => {
                        if split.is_some() {
                            eprintln!("error: duplicate `--split`");
                            return 1;
                        }
                        match val.parse::<usize>() {
                            Ok(n) => split = Some(n),
                            Err(_) => {
                                eprintln!("error: --split expects unsigned integer, got `{val}`");
                                return 1;
                            }
                        }
                    }
                    "--posit" => posits.push(val.clone()),
                    "--receipt" => {
                        let Some((item, path)) = val.split_once('=') else {
                            eprintln!("error: --receipt expects `<item>=<path.json>`, got `{val}`");
                            return 1;
                        };
                        if item.trim().is_empty() || path.trim().is_empty() {
                            eprintln!("error: --receipt expects non-empty `<item>=<path.json>`, got `{val}`");
                            return 1;
                        }
                        receipts.push((item.to_string(), PathBuf::from(path)));
                    }
                    "--domain" => {
                        if domain_path.is_some() {
                            eprintln!("error: duplicate `--domain`");
                            return 1;
                        }
                        domain_path = Some(PathBuf::from(val));
                    }
                    "--proposal" => {
                        if proposal_path.is_some() {
                            eprintln!("error: duplicate `--proposal`");
                            return 1;
                        }
                        proposal_path = Some(PathBuf::from(val));
                    }
                    _ => unreachable!(),
                }
                i += 2;
            }
            other => {
                eprintln!("error: unknown argument `{other}`");
                return 1;
            }
        }
    }

    let (Some(law), Some(split), Some(proposal_path)) = (law, split, proposal_path) else {
        eprintln!("error: evolve requires --law <name>, --split <n>, and --proposal <proposal.json>");
        return 1;
    };

    let prop_raw = match fs::read_to_string(&proposal_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed to read proposal `{}`: {e}", proposal_path.display());
            return 1;
        }
    };
    let parsed_prop = match parse_evolution_proposal_json(&prop_raw) {
        Ok(p) => p,
        Err(e) => {
            eprintln!(
                "error: invalid proposal JSON `{}`: {e:?}",
                proposal_path.display()
            );
            return 1;
        }
    };

    let (resolved_wenz_src, evolved_disk_path) = match (&parsed_prop.evolved_wenz_path, &parsed_prop.evolved_wenz_source) {
        (Some(rel), None) => {
            let rel_path = Path::new(rel);
            let joined = if rel_path.is_absolute() {
                rel_path.to_path_buf()
            } else if let Some(parent) = proposal_path.parent() {
                if parent.as_os_str().is_empty() {
                    rel_path.to_path_buf()
                } else {
                    parent.join(rel_path)
                }
            } else {
                rel_path.to_path_buf()
            };
            let src = match fs::read_to_string(&joined) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!(
                        "error: failed to read evolved_wenz_path `{}`: {e}",
                        joined.display()
                    );
                    return 1;
                }
            };
            (src, Some(joined))
        }
        (None, Some(src)) => (src.clone(), None),
        _ => {
            eprintln!("error: proposal must supply exactly one of evolved_wenz_path or evolved_wenz_source");
            return 1;
        }
    };

    let domain_bundle = match domain_path.as_deref() {
        Some(p) => match load_domain_bundle(p) {
            Ok(b) => Some(b),
            Err(e) => {
                eprintln!("error: {e}");
                return 1;
            }
        },
        None => None,
    };

    let mut engine = match load_engine(
        workspace.as_deref(),
        &wenz_files,
        skin,
        no_bootstrap,
        &receipts,
    ) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };

    let posit_refs: Vec<&str> = posits.iter().map(String::as_str).collect();
    let prior_verdict = if let Some(bundle) = &domain_bundle {
        engine.gs.ask_grounded_in_domain(
            &law,
            split,
            &posit_refs,
            &bundle.domain,
            &bundle.actual_state,
            &bundle.witness,
            &mut engine.fuel,
        )
    } else {
        engine
            .gs
            .ask_grounded(&law, split, &posit_refs, &mut engine.fuel)
    };
    let prior_verdict = match prior_verdict {
        Ok(v) => v,
        Err(e) => {
            eprintln!("error: ask_grounded failed: {e:?}");
            return 1;
        }
    };

    let mut charts = ScopedCharts::new();
    if !parsed_prop.dropped_keys.is_empty() {
        charts.push_chart("proposal_lossy_lens");
        for k in &parsed_prop.dropped_keys {
            charts.set_assumption(k, "dropped");
        }
        let dropped_refs: Vec<&str> = parsed_prop.dropped_keys.iter().map(String::as_str).collect();
        if let Err(e) = charts.pop_lossy_seal(&[], &dropped_refs) {
            eprintln!("error: pop_lossy_seal failed: {e:?}");
            return 1;
        }
    }

    let prop_sha256_hex = hex32_lower(&parsed_prop.raw_digest);
    let proposal: EvolutionProposal = parsed_prop.into_evolution_proposal(resolved_wenz_src);
    let outcome = match evolve_on_collision(
        &mut engine.gs,
        &charts,
        &prior_verdict,
        &proposal,
        &mut engine.fuel,
    ) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("error: evolve_on_collision failed: {e:?}");
            return 1;
        }
    };

    match outcome {
        EvolutionOutcome::EvolvedAndVerified(rec) => {
            let old_face_hex = hex32_lower(&rec.old_face.0);
            let new_face_hex = hex32_lower(&rec.new_face.0);
            let pure_face_hex = hex32_lower(&rec.pure_face.0);

            if let Some((ws_path, mut ws)) = engine.workspace {
                let source_path = match evolved_disk_path {
                    Some(p) => p,
                    None => {
                        let stem = ws_path
                            .file_stem()
                            .and_then(|s| s.to_str())
                            .unwrap_or("workspace");
                        let fname = format!("{stem}.evolved_{}.wenz", &new_face_hex[..12]);
                        let target = ws_path
                            .parent()
                            .filter(|p| !p.as_os_str().is_empty())
                            .map(|p| p.join(&fname))
                            .unwrap_or_else(|| PathBuf::from(&fname));
                        if let Err(e) = fs::write(&target, &proposal.evolved_wenz_source) {
                            eprintln!(
                                "error: failed to write materialized evolved .wenz `{}`: {e}",
                                target.display()
                            );
                            return 1;
                        }
                        target
                    }
                };
                let src_bytes = match fs::read(&source_path) {
                    Ok(b) => b,
                    Err(e) => {
                        eprintln!(
                            "error: failed to re-read evolved .wenz `{}`: {e}",
                            source_path.display()
                        );
                        return 1;
                    }
                };
                ws.upsert_source(WorkspaceSource {
                    path: store_path_for_workspace(&source_path),
                    sha256_hex: hex32_lower(&Sha256::digest(&src_bytes)),
                    skin: proposal.skin,
                });
                ws.retirements.push(WorkspaceRetirement {
                    old_face_hex: old_face_hex.clone(),
                    new_face_hex: new_face_hex.clone(),
                    superseded_law: proposal.superseded_law_name.clone(),
                    heir_law: proposal.new_law_name.clone(),
                });
                ws.evolutions.push(WorkspaceEvolution {
                    proposal_sha256_hex: prop_sha256_hex.clone(),
                    old_face_hex: old_face_hex.clone(),
                    new_face_hex: new_face_hex.clone(),
                    pure_face_hex: pure_face_hex.clone(),
                    referee_root_id: rec.referee_root_id,
                });
                if let Err(e) = write_workspace_manifest(&ws_path, &ws) {
                    eprintln!("error: {e}");
                    return 1;
                }
            }

            if json_out {
                let rec_keys: Vec<String> = rec.recovered_keys.iter().map(|k| json_str(k)).collect();
                println!(
                    "{{\"schema\":\"m0-evolve-result/v1\",\"status\":\"EvolvedAndVerified\",\"old_face_hex\":{},\"new_face_hex\":{},\"pure_face_hex\":{},\"retire_seq\":{},\"retire_chain_hex\":{},\"referee_root_id\":{},\"referee_goals_count\":{},\"referee_cert_len\":{},\"recovered_keys\":[{}]}}",
                    json_str(&old_face_hex),
                    json_str(&new_face_hex),
                    json_str(&pure_face_hex),
                    rec.retire_receipt.seq,
                    json_str(&hex32_lower(&rec.retire_receipt.chain)),
                    rec.referee_root_id,
                    rec.referee_goals_count,
                    rec.referee_cert_len,
                    rec_keys.join(",")
                );
            } else {
                println!("status=EVOLVED_AND_VERIFIED");
                println!("old_face={old_face_hex}");
                println!("new_face={new_face_hex}");
                println!("pure_face={pure_face_hex}");
                println!("retire_seq={}", rec.retire_receipt.seq);
                println!("referee_root_id={}", rec.referee_root_id);
                println!("referee_goals_count={}", rec.referee_goals_count);
                println!("referee_cert_len={}", rec.referee_cert_len);
                println!("recovered_keys={}", rec.recovered_keys.join(","));
            }
            0
        }
        EvolutionOutcome::RejectedNoCollision => {
            if json_out {
                println!("{{\"schema\":\"m0-evolve-result/v1\",\"status\":\"RejectedNoCollision\",\"reason\":\"prior verdict was not ReopenedQue\"}}");
            } else {
                eprintln!("status=REJECTED_NO_COLLISION");
            }
            2
        }
        EvolutionOutcome::RejectedUnsealedOrMdl { reason } => {
            if json_out {
                println!(
                    "{{\"schema\":\"m0-evolve-result/v1\",\"status\":\"RejectedUnsealedOrMdl\",\"reason\":{}}}",
                    json_str(&reason)
                );
            } else {
                eprintln!("status=REJECTED_UNSEALED_OR_MDL: {reason}");
            }
            2
        }
        EvolutionOutcome::RejectedEvolvedNotGrounded { reason } => {
            if json_out {
                println!(
                    "{{\"schema\":\"m0-evolve-result/v1\",\"status\":\"RejectedEvolvedNotGrounded\",\"reason\":{}}}",
                    json_str(&reason)
                );
            } else {
                eprintln!("status=REJECTED_EVOLVED_NOT_GROUNDED: {reason}");
            }
            2
        }
    }
}

fn cmd_workspace(args: &[String]) -> i32 {
    let Some((sub, rest)) = args.split_first() else {
        eprintln!("error: workspace expects a subcommand: init | add-wenz | attach-receipt | status");
        return 1;
    };

    match sub.as_str() {
        "init" => {
            if rest.is_empty() {
                eprintln!("error: workspace init expects <ws.json> [--no-bootstrap]");
                return 1;
            }
            let ws_path = PathBuf::from(&rest[0]);
            let mut no_bootstrap = false;
            for arg in &rest[1..] {
                if arg == "--no-bootstrap" {
                    no_bootstrap = true;
                } else {
                    eprintln!("error: unknown argument `{arg}` for workspace init");
                    return 1;
                }
            }
            let ws = WorkspaceManifest::new(!no_bootstrap);
            if let Err(e) = write_workspace_manifest(&ws_path, &ws) {
                eprintln!("error: {e}");
                return 1;
            }
            println!("status=INITIALIZED");
            println!("workspace={}", ws_path.display());
            println!("bootstrap_included={}", ws.bootstrap_included);
            0
        }
        "add-wenz" => {
            if rest.len() < 2 {
                eprintln!("error: workspace add-wenz expects <ws.json> <file.wenz> [--skin zh|en]");
                return 1;
            }
            let ws_path = PathBuf::from(&rest[0]);
            let wenz_path = PathBuf::from(&rest[1]);
            let mut skin = Skin::Zh;
            let mut skin_set = false;
            let mut i = 2;
            while i < rest.len() {
                if rest[i] == "--skin" {
                    if i + 1 >= rest.len() || skin_set {
                        eprintln!("error: invalid `--skin` flag");
                        return 1;
                    }
                    match parse_cli_skin(&rest[i + 1]) {
                        Ok(s) => {
                            skin = s;
                            skin_set = true;
                        }
                        Err(e) => {
                            eprintln!("error: --skin {e}");
                            return 1;
                        }
                    }
                    i += 2;
                } else {
                    eprintln!("error: unknown argument `{}`", rest[i]);
                    return 1;
                }
            }

            let mut ws = match load_workspace_manifest(&ws_path) {
                Ok(w) => w,
                Err(e) => {
                    eprintln!("error: {e}");
                    return 1;
                }
            };
            let bytes = match fs::read(&wenz_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("error: failed to read `{}`: {e}", wenz_path.display());
                    return 1;
                }
            };
            let src = match String::from_utf8(bytes.clone()) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("error: `{}` is not valid UTF-8: {e}", wenz_path.display());
                    return 1;
                }
            };
            if let Err(e) = parse_wenz(&src, skin) {
                eprintln!("error: invalid .wenz `{}`: {e:?}", wenz_path.display());
                return 1;
            }
            let sha256_hex = hex32_lower(&Sha256::digest(&bytes));
            let stored_path = store_path_for_workspace(&wenz_path);
            ws.upsert_source(WorkspaceSource {
                path: stored_path.clone(),
                sha256_hex: sha256_hex.clone(),
                skin,
            });
            if let Err(e) = write_workspace_manifest(&ws_path, &ws) {
                eprintln!("error: {e}");
                return 1;
            }
            println!("status=ADDED_WENZ");
            println!("path={stored_path}");
            println!("sha256_hex={sha256_hex}");
            0
        }
        "attach-receipt" => {
            if rest.len() != 3 {
                eprintln!(
                    "error: workspace attach-receipt expects <ws.json> <item_name> <receipt.json>"
                );
                return 1;
            }
            let ws_path = PathBuf::from(&rest[0]);
            let item_name = &rest[1];
            let receipt_path = PathBuf::from(&rest[2]);
            if item_name.trim().is_empty() {
                eprintln!("error: item_name must not be empty");
                return 1;
            }

            let mut ws = match load_workspace_manifest(&ws_path) {
                Ok(w) => w,
                Err(e) => {
                    eprintln!("error: {e}");
                    return 1;
                }
            };
            let bytes = match fs::read(&receipt_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("error: failed to read `{}`: {e}", receipt_path.display());
                    return 1;
                }
            };
            let raw = match String::from_utf8(bytes.clone()) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!(
                        "error: receipt `{}` is not valid UTF-8: {e}",
                        receipt_path.display()
                    );
                    return 1;
                }
            };
            let parsed = match parse_receipt_json(&raw) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!(
                        "error: invalid receipt JSON `{}`: {e:?}",
                        receipt_path.display()
                    );
                    return 1;
                }
            };
            if let Some(inner) = &parsed.item_name {
                if inner != item_name {
                    eprintln!(
                        "error: receipt `{}` item_name `{inner}` mismatches `{item_name}`",
                        receipt_path.display()
                    );
                    return 1;
                }
            }
            let status = match &parsed.receipt {
                EmpiricalReceipt::Verified { .. } => "verified",
                EmpiricalReceipt::Stale { .. } => "stale",
                EmpiricalReceipt::Refuted { .. } => "refuted",
            }
            .to_string();
            let sha256_hex = hex32_lower(&Sha256::digest(&bytes));
            let stored_path = store_path_for_workspace(&receipt_path);
            ws.upsert_receipt(WorkspaceReceipt {
                item_name: item_name.clone(),
                path: stored_path.clone(),
                sha256_hex: sha256_hex.clone(),
                status: status.clone(),
            });
            if let Err(e) = write_workspace_manifest(&ws_path, &ws) {
                eprintln!("error: {e}");
                return 1;
            }
            println!("status=ATTACHED_RECEIPT");
            println!("item_name={item_name}");
            println!("receipt_status={status}");
            println!("sha256_hex={sha256_hex}");
            0
        }
        "status" => {
            if rest.is_empty() {
                eprintln!("error: workspace status expects <ws.json> [--json]");
                return 1;
            }
            let ws_path = PathBuf::from(&rest[0]);
            let mut json_out = false;
            for arg in &rest[1..] {
                if arg == "--json" {
                    json_out = true;
                } else {
                    eprintln!("error: unknown argument `{arg}` for workspace status");
                    return 1;
                }
            }
            let ws = match load_workspace_manifest(&ws_path) {
                Ok(w) => w,
                Err(e) => {
                    eprintln!("error: {e}");
                    return 1;
                }
            };

            let mut any_stale = false;
            let mut any_missing = false;
            let mut source_entries = Vec::with_capacity(ws.sources.len());
            for src in &ws.sources {
                let resolved = resolve_ws_entry_path(&ws_path, &src.path);
                let (state, actual_hex) = match fs::read(&resolved) {
                    Ok(bytes) => {
                        let actual = hex32_lower(&Sha256::digest(&bytes));
                        if actual == src.sha256_hex {
                            ("OK", Some(actual))
                        } else {
                            any_stale = true;
                            ("STALE", Some(actual))
                        }
                    }
                    Err(_) => {
                        any_missing = true;
                        ("MISSING", None)
                    }
                };
                source_entries.push((src, state, actual_hex));
            }

            let mut receipt_entries = Vec::with_capacity(ws.receipts.len());
            for rc in &ws.receipts {
                let resolved = resolve_ws_entry_path(&ws_path, &rc.path);
                let (state, actual_hex) = match fs::read(&resolved) {
                    Ok(bytes) => {
                        let actual = hex32_lower(&Sha256::digest(&bytes));
                        if actual == rc.sha256_hex {
                            ("OK", Some(actual))
                        } else {
                            any_stale = true;
                            ("STALE", Some(actual))
                        }
                    }
                    Err(_) => {
                        any_missing = true;
                        ("MISSING", None)
                    }
                };
                receipt_entries.push((rc, state, actual_hex));
            }

            let overall = if any_stale {
                "STALE"
            } else if any_missing {
                "MISSING"
            } else {
                "OK"
            };

            if json_out {
                let src_json: Vec<String> = source_entries
                    .iter()
                    .map(|(src, state, actual)| {
                        let act = actual
                            .as_deref()
                            .map(json_str)
                            .unwrap_or_else(|| "null".to_string());
                        format!(
                            "{{\"path\":{},\"expected_sha256_hex\":{},\"actual_sha256_hex\":{act},\"status\":{}}}",
                            json_str(&src.path),
                            json_str(&src.sha256_hex),
                            json_str(state)
                        )
                    })
                    .collect();
                let rc_json: Vec<String> = receipt_entries
                    .iter()
                    .map(|(rc, state, actual)| {
                        let act = actual
                            .as_deref()
                            .map(json_str)
                            .unwrap_or_else(|| "null".to_string());
                        format!(
                            "{{\"item_name\":{},\"path\":{},\"expected_sha256_hex\":{},\"actual_sha256_hex\":{act},\"recorded_status\":{},\"status\":{}}}",
                            json_str(&rc.item_name),
                            json_str(&rc.path),
                            json_str(&rc.sha256_hex),
                            json_str(&rc.status),
                            json_str(state)
                        )
                    })
                    .collect();
                println!(
                    "{{\"schema\":\"m0-workspace-status/v1\",\"overall_status\":{},\"bootstrap_included\":{},\"sources\":[{}],\"receipts\":[{}],\"retirements_count\":{},\"evolutions_count\":{}}}",
                    json_str(overall),
                    ws.bootstrap_included,
                    src_json.join(","),
                    rc_json.join(","),
                    ws.retirements.len(),
                    ws.evolutions.len()
                );
            } else {
                println!("overall_status={overall}");
                println!("bootstrap_included={}", ws.bootstrap_included);
                println!("sources={}", ws.sources.len());
                for (src, state, actual) in &source_entries {
                    println!(
                        "source status={state} path={} expected={} actual={}",
                        src.path,
                        src.sha256_hex,
                        actual.as_deref().unwrap_or("missing")
                    );
                }
                println!("receipts={}", ws.receipts.len());
                for (rc, state, actual) in &receipt_entries {
                    println!(
                        "receipt status={state} item={} path={} expected={} actual={}",
                        rc.item_name,
                        rc.path,
                        rc.sha256_hex,
                        actual.as_deref().unwrap_or("missing")
                    );
                }
                println!("retirements={}", ws.retirements.len());
                println!("evolutions={}", ws.evolutions.len());
            }
            0
        }
        "gov-status" => {
            if rest.is_empty() {
                eprintln!("error: workspace gov-status expects <ws.json> [--json]");
                return 1;
            }
            let ws_path = PathBuf::from(&rest[0]);
            let mut json_out = false;
            for arg in &rest[1..] {
                if arg == "--json" {
                    json_out = true;
                } else {
                    eprintln!("error: unknown argument `{arg}` for workspace gov-status");
                    return 1;
                }
            }
            let ws = match load_workspace_manifest(&ws_path) {
                Ok(w) => w,
                Err(e) => {
                    eprintln!("error: {e}");
                    return 1;
                }
            };
            let g = &ws.governance;
            let v5_ok = g.v5_fence_enabled();
            let brake_str = g.brake_status.as_label();
            let avail_str = g.availability.as_label();
            if json_out {
                let active_json: Vec<String> =
                    g.active_deps.iter().map(|d| d.to_string()).collect();
                println!(
                    "{{\"schema\":\"m0-gov-status/v1\",\"v5_fence_enabled\":{},\"suspended_by_brake\":{},\"clock\":{},\"seq\":{},\"stage_epoch\":{},\"brake_status\":{},\"availability\":{},\"active_deps\":[{}],\"registered_dep_count\":{},\"taint_count\":{},\"cleared_taint_count\":{},\"pending_count\":{}}}",
                    v5_ok,
                    g.suspended_by_brake,
                    g.clock,
                    g.seq,
                    g.stage_epoch,
                    json_str(&brake_str),
                    json_str(&avail_str),
                    active_json.join(","),
                    g.dep_registry.len(),
                    g.taint_set.len(),
                    g.cleared_taints.len(),
                    g.pending.len()
                );
            } else {
                println!("v5_fence_enabled={v5_ok}");
                println!("suspended_by_brake={}", g.suspended_by_brake);
                println!("clock={}", g.clock);
                println!("seq={}", g.seq);
                println!("stage_epoch={}", g.stage_epoch);
                println!("brake_status={brake_str}");
                println!("availability={avail_str}");
                println!("active_deps={:?}", g.active_deps);
                println!("registered_dep_count={}", g.dep_registry.len());
                println!("taint_count={}", g.taint_set.len());
                println!("cleared_taint_count={}", g.cleared_taints.len());
                println!("pending_count={}", g.pending.len());
            }
            0
        }
        "gov-step" => {
            if rest.is_empty() {
                eprintln!(
                    "error: workspace gov-step expects <ws.json> --action-json <path.json|-> [--json]"
                );
                return 1;
            }
            if rest[0] == "-" {
                eprintln!("error: workspace gov-step requires a file path for <ws.json>");
                return 1;
            }
            let ws_path = PathBuf::from(&rest[0]);
            let mut action_path: Option<String> = None;
            let mut json_out = false;
            let mut i = 1;
            while i < rest.len() {
                match rest[i].as_str() {
                    "--json" => {
                        json_out = true;
                        i += 1;
                    }
                    "--action-json" => {
                        if i + 1 >= rest.len() || action_path.is_some() {
                            eprintln!("error: invalid `--action-json` flag");
                            return 1;
                        }
                        action_path = Some(rest[i + 1].clone());
                        i += 2;
                    }
                    other => {
                        eprintln!("error: unknown argument `{other}` for workspace gov-step");
                        return 1;
                    }
                }
            }
            let Some(action_arg) = action_path else {
                eprintln!("error: workspace gov-step requires --action-json <path.json|->");
                return 1;
            };
            let mut ws = match load_workspace_manifest(&ws_path) {
                Ok(w) => w,
                Err(e) => {
                    eprintln!("error: {e}");
                    return 1;
                }
            };
            let action_raw = match read_path_or_stdin(&action_arg) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("error: {e}");
                    return 1;
                }
            };
            let action = match parse_gov_action_json(&action_raw) {
                Ok(a) => a,
                Err(e) => {
                    eprintln!("error: invalid governance action JSON: {e:?}");
                    return 1;
                }
            };
            let step_res = ws.governance.step(action);
            if step_res.accepted {
                if let Err(e) = write_workspace_manifest(&ws_path, &ws) {
                    eprintln!("error: {e}");
                    return 1;
                }
            }
            let g = &ws.governance;
            let v5_ok = g.v5_fence_enabled();
            let brake_str = g.brake_status.as_label();
            let avail_str = g.availability.as_label();
            if json_out {
                println!(
                    "{{\"schema\":\"m0-gov-step/v1\",\"accepted\":{},\"reason\":{},\"v5_fence_enabled\":{},\"suspended_by_brake\":{},\"clock\":{},\"seq\":{},\"stage_epoch\":{},\"brake_status\":{},\"availability\":{}}}",
                    step_res.accepted,
                    json_str(&step_res.reason),
                    v5_ok,
                    g.suspended_by_brake,
                    g.clock,
                    g.seq,
                    g.stage_epoch,
                    json_str(&brake_str),
                    json_str(&avail_str)
                );
            } else {
                println!("accepted={}", step_res.accepted);
                println!("reason={}", step_res.reason);
                println!("v5_fence_enabled={v5_ok}");
                println!("suspended_by_brake={}", g.suspended_by_brake);
                println!("clock={}", g.clock);
                println!("seq={}", g.seq);
                println!("stage_epoch={}", g.stage_epoch);
                println!("brake_status={brake_str}");
                println!("availability={avail_str}");
            }
            if step_res.accepted {
                0
            } else {
                2
            }
        }
        other => {
            eprintln!("error: unknown workspace subcommand `{other}`");
            1
        }
    }
}

fn cmd_cover_check(args: &[String]) -> i32 {
    if args.is_empty() {
        eprintln!("error: cover-check expects <spec.json|-> [--json]");
        return 1;
    }
    let spec_arg = &args[0];
    let mut json_out = false;
    for arg in &args[1..] {
        if arg == "--json" {
            json_out = true;
        } else {
            eprintln!("error: unknown argument `{arg}` for cover-check");
            return 1;
        }
    }
    let raw = match read_path_or_stdin(spec_arg) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    let spec = match parse_cover_check_json(&raw) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: invalid cover-check JSON: {e:?}");
            return 1;
        }
    };

    let mut site = CoverSite::new();
    let mut verdict_str = "Ding";
    let mut detail = "all cover patches and scoped charts consistent".to_string();
    let mut had_failure = false;

    for p in spec.patches {
        let patch = CoverPatch {
            id: p.id,
            spans: vec![(p.start, p.end)],
            bindings: p.bindings,
        };
        match site.add_patch(patch) {
            StreamVerdict::Ding => {}
            StreamVerdict::Que { reason } => {
                verdict_str = "Que";
                detail = reason;
                had_failure = true;
                break;
            }
            StreamVerdict::Bei { reason } => {
                verdict_str = "Bei";
                detail = reason;
                had_failure = true;
                break;
            }
            StreamVerdict::Wei { missing } => {
                verdict_str = "Que";
                detail = format!("missing keys: {}", missing.join(","));
                had_failure = true;
                break;
            }
        }
    }

    let mut charts = ScopedCharts::new();
    if !had_failure {
        for op in spec.chart_ops {
            match op {
                CoverChartOp::Push { label } => charts.push_chart(label),
                CoverChartOp::Assign { key, value } => charts.set_assumption(key, value),
                CoverChartOp::Seal { retained, dropped } => {
                    let ret_refs: Vec<&str> = retained.iter().map(String::as_str).collect();
                    let drop_refs: Vec<&str> = dropped.iter().map(String::as_str).collect();
                    if let Err(e) = charts.pop_lossy_seal(&ret_refs, &drop_refs) {
                        verdict_str = "Bei";
                        detail = format!("ScopedCharts seal error: {e:?}");
                        had_failure = true;
                        break;
                    }
                }
                CoverChartOp::Rollback => {
                    if let Err(e) = charts.pop_rollback() {
                        verdict_str = "Bei";
                        detail = format!("ScopedCharts rollback error: {e:?}");
                        had_failure = true;
                        break;
                    }
                }
            }
        }
    }

    let crossing_spans = site.has_crossing_spans();
    let dropped_keys: Vec<String> = charts.dropped_keys().iter().cloned().collect();
    if !had_failure && !dropped_keys.is_empty() {
        verdict_str = "Que";
        detail = format!(
            "lossy seal dropped distinction(s): {}",
            dropped_keys.join(",")
        );
    }

    let mut retained = BTreeMap::new();
    for (k, v) in site.merged_bindings() {
        if !charts.dropped_keys().contains(&k) {
            retained.insert(k, v);
        }
    }
    for (k, v) in charts.current_assignments() {
        retained.insert(k.clone(), v.clone());
    }

    if json_out {
        let dropped_json: Vec<String> = dropped_keys.iter().map(|k| json_str(k)).collect();
        let retained_json: Vec<String> = retained
            .iter()
            .map(|(k, v)| format!("{}:{}", json_str(k), json_str(v)))
            .collect();
        println!(
            "{{\"schema\":\"m0-cover-result/v1\",\"verdict\":{},\"crossing_spans\":{},\"dropped_keys\":[{}],\"retained_assignments\":{{{}}},\"detail\":{}}}",
            json_str(verdict_str),
            crossing_spans,
            dropped_json.join(","),
            retained_json.join(","),
            json_str(&detail)
        );
    } else {
        println!("verdict={verdict_str}");
        println!("crossing_spans={crossing_spans}");
        println!("dropped_keys={}", dropped_keys.join(","));
        println!("retained_count={}", retained.len());
        println!("detail={detail}");
    }

    if verdict_str == "Ding" {
        0
    } else {
        2
    }
}

struct CliTableEnv {
    actions: Vec<String>,
    trans: BTreeMap<(usize, String), usize>,
    obs_map: BTreeMap<usize, String>,
    halted_obs: BTreeSet<String>,
}

impl TransitionEnv for CliTableEnv {
    type State = usize;
    type Action = String;
    type Obs = String;

    fn actions(&self) -> &[Self::Action] {
        &self.actions
    }

    fn step(&self, state: &Self::State, action: &Self::Action) -> Self::State {
        self.trans
            .get(&(*state, action.clone()))
            .copied()
            .unwrap_or(*state)
    }

    fn obs(&self, state: &Self::State) -> Self::Obs {
        self.obs_map.get(state).cloned().unwrap_or_default()
    }

    fn is_halted_obs(&self, obs: &Self::Obs) -> bool {
        self.halted_obs.contains(obs)
    }
}

fn cmd_genesis_probe(args: &[String]) -> i32 {
    if args.is_empty() {
        eprintln!("error: genesis-probe expects <env.json|-> [--json]");
        return 1;
    }
    let env_arg = &args[0];
    let mut json_out = false;
    for arg in &args[1..] {
        if arg == "--json" {
            json_out = true;
        } else {
            eprintln!("error: unknown argument `{arg}` for genesis-probe");
            return 1;
        }
    }
    let raw = match read_path_or_stdin(env_arg) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {e}");
            return 1;
        }
    };
    let spec = match parse_genesis_env_json(&raw) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: invalid genesis-probe env JSON: {e:?}");
            return 1;
        }
    };

    let mut trans = BTreeMap::new();
    for (st, act, next) in spec.transitions {
        trans.insert((st, act), next);
    }
    let mut obs_map = BTreeMap::new();
    for (st, label) in spec.obs {
        obs_map.insert(st, label);
    }
    let halted_obs: BTreeSet<String> = spec.halted_obs.into_iter().collect();
    let env = CliTableEnv {
        actions: spec.actions,
        trans,
        obs_map,
        halted_obs,
    };
    let mut lib = OperatorLibrary::new();
    let outcome = discover_operator(
        &env,
        &mut lib,
        &spec.init_a,
        &spec.init_b,
        &spec.prior_incidents,
        spec.max_depth,
        spec.k_reuse,
    );

    let (
        outcome_str,
        probe_word,
        raw_word,
        newly_promoted_macros,
        total_macro_count,
        discovery_halts,
        prod_halts,
        macro_steps,
        raw_steps,
        exit_code,
    ) = match outcome {
        GenesisOutcome::SurfaceAlreadySeparated { discovery_halts } => (
            "AlreadySeparated",
            Vec::new(),
            Vec::new(),
            0u64,
            lib.macros.len() as u64,
            discovery_halts,
            0u64,
            0u64,
            0u64,
            0,
        ),
        GenesisOutcome::Separated {
            probe_word,
            raw_word,
            newly_promoted_macros,
            total_macro_count,
            discovery_halts,
            prod_halts,
            macro_steps,
            raw_steps,
            ..
        } => {
            let probe_strs: Vec<String> = probe_word
                .into_iter()
                .map(|sym| match sym {
                    MacroSymbol::Prim(a) => a,
                    MacroSymbol::Macro(idx) => format!("M{idx}"),
                })
                .collect();
            (
                "Separated",
                probe_strs,
                raw_word,
                newly_promoted_macros as u64,
                total_macro_count as u64,
                discovery_halts,
                prod_halts,
                macro_steps,
                raw_steps,
                0,
            )
        }
        GenesisOutcome::RequiresExogenousSensor {
            discovery_halts, ..
        } => (
            "RequiresExogenousSensor",
            Vec::new(),
            Vec::new(),
            0u64,
            lib.macros.len() as u64,
            discovery_halts,
            0u64,
            0u64,
            0u64,
            2,
        ),
    };

    if json_out {
        let probe_json: Vec<String> = probe_word.iter().map(|s| json_str(s)).collect();
        let raw_json: Vec<String> = raw_word.iter().map(|s| json_str(s)).collect();
        println!(
            "{{\"schema\":\"m0-genesis-result/v1\",\"outcome\":{},\"probe_word\":[{}],\"raw_word\":[{}],\"newly_promoted_macros\":{newly_promoted_macros},\"total_macro_count\":{total_macro_count},\"discovery_halts\":{discovery_halts},\"prod_halts\":{prod_halts},\"macro_steps\":{macro_steps},\"raw_steps\":{raw_steps}}}",
            json_str(outcome_str),
            probe_json.join(","),
            raw_json.join(",")
        );
    } else {
        println!("outcome={outcome_str}");
        println!("probe_word={}", probe_word.join(","));
        println!("raw_word={}", raw_word.join(","));
        println!("newly_promoted_macros={newly_promoted_macros}");
        println!("total_macro_count={total_macro_count}");
        println!("discovery_halts={discovery_halts}");
        println!("prod_halts={prod_halts}");
        println!("macro_steps={macro_steps}");
        println!("raw_steps={raw_steps}");
    }

    exit_code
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
        "ask" => cmd_ask(rest),
        "explain" => cmd_explain(rest),
        "evolve" => cmd_evolve(rest),
        "workspace" => cmd_workspace(rest),
        "cover-check" => cmd_cover_check(rest),
        "genesis-probe" => cmd_genesis_probe(rest),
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
