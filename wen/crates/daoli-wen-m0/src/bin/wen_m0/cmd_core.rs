use std::fs;
use std::path::{Path, PathBuf};

use daoli_wen_skin::Skin;
use daoli_wen_ti::sha256::Sha256;
use daoli_wen_ti::Fuel;

use daoli_wen_m0::{
    evolve_on_collision, hex32_lower, parse_evolution_proposal_json, parse_quad_draft_json,
    parse_receipt_json, prior_hash_of_items, AlphabetSymmetry, CoordFocusAgent, CoverSite,
    EmpiricalReceipt, EvolutionOutcome, EvolutionProposal, FocusVerdict, GroundedStore,
    GroundedVerdict, GroundingGate, ItemExplanation, ReceiptFailure, ScopedCharts, StreamVerdict,
    WorkspaceEvolution, WorkspaceRetirement, WorkspaceSource, WorldCell,
};

use super::cli_parse::{
    hex32, json_candidate_summary, json_item_at, json_receipt_failure, json_str,
    load_domain_bundle, load_engine, parse_bool_strict, parse_cli_skin, parse_render_skin,
    read_path_or_stdin, store_path_for_workspace, verdict_tag, wall_label_list,
    write_workspace_manifest, RenderSkin, SbMode,
};
use super::explain;
use super::fixtures::{BOOTSTRAP_LOGIC, CLOSED_BAY_WENZ, OPEN_BAY_EVOLVED_WENZ};

pub(crate) fn cmd_check_receipt(args: &[String]) -> i32 {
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

pub(crate) fn cmd_ingest_draft(args: &[String]) -> i32 {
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

pub(crate) fn cmd_live_evolve(args: &[String]) -> i32 {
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

    let prior_verdict = match gs.ask_grounded("闭湾稳态律", 2, &["蟹湾实", "蟹湾闭假"], &mut fuel)
    {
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
    println!(
        "skin_zh_preview={}",
        rec.printed_wenz_zh.lines().next().unwrap_or("")
    );
    println!(
        "skin_en_preview={}",
        rec.printed_wenz_en.lines().next().unwrap_or("")
    );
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

pub(crate) fn cmd_cut_gate(args: &[String]) -> i32 {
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
        eprintln!("error: cut-gate requires --prior-match, --dims, --vocab, --turns, and --sb");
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

pub(crate) fn cmd_ask(args: &[String]) -> i32 {
    let mut wenz_files: Vec<PathBuf> = Vec::new();
    let mut gwen_files: Vec<PathBuf> = Vec::new();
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
            flag @ ("--wenz" | "--gwen" | "--workspace" | "--skin" | "--law" | "--split"
            | "--posit" | "--receipt" | "--domain") => {
                if i + 1 >= args.len() {
                    eprintln!("error: missing value for `{flag}`");
                    return 1;
                }
                let val = &args[i + 1];
                match flag {
                    "--wenz" => wenz_files.push(PathBuf::from(val)),
                    "--gwen" => gwen_files.push(PathBuf::from(val)),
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
                            eprintln!(
                                "error: --receipt expects non-empty `<item>=<path.json>`, got `{val}`"
                            );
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
        &gwen_files,
        skin,
        no_bootstrap,
        &receipts,
        None,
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
        let (wire_verdict, wire_verdict_zh) = verdict.wire_verdict_pair();
        println!(
            "{{\"schema\":\"m0-ask-result/v1\",\"law\":{},\"split\":{split},\"verdict\":{},\"wire_verdict\":{},\"wire_verdict_zh\":{},\"pure_li\":{pure_li},\"domain_id\":{domain_json},\"used_posits\":[{}],\"used_cone\":[{}],\"failed_items\":[{}],\"missing_indices\":[{}],\"obligation_count\":{obligation_count},\"other_verdict\":{other_json},\"candidate_count\":{},\"candidates\":[{}]}}",
            json_str(&law),
            json_str(verdict_tag(&verdict)),
            json_str(wire_verdict),
            json_str(wire_verdict_zh),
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

pub(crate) fn cmd_explain(args: &[String]) -> i32 {
    let mut wenz_files: Vec<PathBuf> = Vec::new();
    let mut gwen_files: Vec<PathBuf> = Vec::new();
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
            flag @ ("--wenz" | "--gwen" | "--workspace" | "--skin" | "--item" | "--split"
            | "--render") => {
                if i + 1 >= args.len() {
                    eprintln!("error: missing value for `{flag}`");
                    return 1;
                }
                let val = &args[i + 1];
                match flag {
                    "--wenz" => wenz_files.push(PathBuf::from(val)),
                    "--gwen" => gwen_files.push(PathBuf::from(val)),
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
        &gwen_files,
        skin,
        no_bootstrap,
        &[],
        Some(&item),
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
            if let daoli_wen_m0::RealityError::Dong(
                daoli_wen_dong::DongError::SplitBeyond { asked, available },
            ) = e {
                eprintln!("「{item}」只有 {available} 项可列入前提。请把 --split {asked} 改为 0 至 {available}，或省略 --split。");
            }
            return 1;
        }
    };

    let Some(source) = engine.explain_source else {
        eprintln!("error: missing source location for `{item}`");
        return 1;
    };
    let walls = wall_label_list(exp.wall_bits);
    if json_out {
        let wall_labels_json: Vec<String> = walls.iter().map(|s| json_str(s)).collect();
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
            "{{\"schema\":\"m0-explain-result/v1\",\"item\":{},\"item_at\":{},\"unit_id\":{unit_id_json},\"name_zh\":{zh_json},\"name_en\":{en_json},\"wall_bits\":{},\"wall_labels\":[{}],\"pure_li\":{},\"stratum\":{},\"retired\":{},\"heir_face_hex\":{heir_json},\"telescope_len\":{},{},\"wenz_zh\":{wenz_zh_json},\"wenz_en\":{wenz_en_json}}}",
            json_str(&item),
            json_item_at(exp.item_at),
            exp.wall_bits,
            wall_labels_json.join(","),
            exp.pure_li,
            exp.stratum,
            exp.retired,
            exp.telescope_len,
            explain::json_fields(&exp, &source)
        );
    } else {
        println!("item={item}");
        explain::print_reading(&exp, &source, render);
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
        explain::print_identity(&exp, &source);
        if matches!(render, RenderSkin::Zh | RenderSkin::Both) {
            println!("--- wenz_zh ---\n{}", exp.wenz_zh);
        }
        if matches!(render, RenderSkin::En | RenderSkin::Both) {
            println!("--- wenz_en ---\n{}", exp.wenz_en);
        }
    }

    0
}

pub(crate) fn cmd_evolve(args: &[String]) -> i32 {
    let mut wenz_files: Vec<PathBuf> = Vec::new();
    let mut gwen_files: Vec<PathBuf> = Vec::new();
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
            flag @ ("--wenz" | "--gwen" | "--workspace" | "--skin" | "--law" | "--split"
            | "--posit" | "--receipt" | "--domain" | "--proposal") => {
                if i + 1 >= args.len() {
                    eprintln!("error: missing value for `{flag}`");
                    return 1;
                }
                let val = &args[i + 1];
                match flag {
                    "--wenz" => wenz_files.push(PathBuf::from(val)),
                    "--gwen" => gwen_files.push(PathBuf::from(val)),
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
                            eprintln!(
                                "error: --receipt expects non-empty `<item>=<path.json>`, got `{val}`"
                            );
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
            eprintln!(
                "error: failed to read proposal `{}`: {e}",
                proposal_path.display()
            );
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

    let (resolved_wenz_src, evolved_disk_path) = match (
        &parsed_prop.evolved_wenz_path,
        &parsed_prop.evolved_wenz_source,
    ) {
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
            eprintln!(
                "error: proposal must supply exactly one of evolved_wenz_path or evolved_wenz_source"
            );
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
        &gwen_files,
        skin,
        no_bootstrap,
        &receipts,
        None,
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
