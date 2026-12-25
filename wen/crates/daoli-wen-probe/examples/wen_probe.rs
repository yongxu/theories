//! Probe CLI frontend for `daoli-wen-probe` (`grammar-check`, `focus`, `drift`).
//!
//! Subcommands:
//! - `wen_probe grammar-check [--json]`
//! - `wen_probe focus --entry <id:domain:depth:weight[:origin]>... [--hint-domain <d>] [--hint-id <id>] [--json]`
//! - `wen_probe drift --step <low:high[:obs_x=verdict,...]>... [--track-state <x>] [--json]`

use std::process;

use daoli_wen_probe::{
    DriftFinding, ExactRat, FocusEntry, FocusOrigin, FocusResolution, FocusStack,
    GradableDriftTracker, GradableVerdict, ScaleObservation, SingleCharGrammarRegistry,
    ThresholdBand, EXCLUDED_PRAGMATIC_SCOPES,
};

fn usage() -> ! {
    eprintln!(
        "用法 / Usage:\n  \
         wen_probe grammar-check [--json]\n  \
         wen_probe focus --entry <id:domain:depth:weight[:origin]>... [--hint-domain <d>] [--hint-id <id>] [--json]\n  \
         wen_probe drift --step <low:high[:obs_x=verdict,...]>... [--track-state <x>] [--json]"
    );
    process::exit(2);
}

fn take_flag_value<'a>(args: &'a [String], i: &mut usize, flag: &str) -> &'a str {
    let val = args.get(*i + 1).map(String::as_str).unwrap_or_else(|| {
        eprintln!("选项 {flag} 缺少参数值 / Missing value for option {flag}");
        usage();
    });
    if val.is_empty() {
        eprintln!("选项 {flag} 的参数值不能为空 / Empty value for option {flag}");
        usage();
    }
    *i += 2;
    val
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }
    match args[0].as_str() {
        "grammar-check" => cmd_grammar_check(&args[1..]),
        "focus" => cmd_focus(&args[1..]),
        "drift" => cmd_drift(&args[1..]),
        _ => usage(),
    }
}

fn cmd_grammar_check(args: &[String]) {
    let mut as_json = false;
    for a in args {
        match a.as_str() {
            "--json" => as_json = true,
            other => {
                eprintln!("未知参数: {other}");
                usage();
            }
        }
    }
    let reg = SingleCharGrammarRegistry::canonical();
    let report = reg.check_collisions().unwrap_or_else(|e| {
        eprintln!("{e}");
        process::exit(1);
    });
    if as_json {
        println!("{}", report.to_json());
    } else {
        println!(
            "单字正典碰撞核查 / Grammar Check: clean={} | families={} | primitives={} | bootstrap={} | parser_kw={} | wenz_kw={} | collisions={}",
            report.is_clean(),
            report.family_count,
            report.checked_primitive_count,
            report.bootstrap_name_count,
            report.general_keyword_count,
            report.wenz_keyword_count,
            report.collisions.len()
        );
        for c in &report.collisions {
            println!("  ✗ 碰撞「{}」({}): {:?}", c.glyph, c.family.as_slug(), c.source);
        }
        println!("显式排除语用域 / Excluded pragmatic scopes ({}):", EXCLUDED_PRAGMATIC_SCOPES.len());
        for ex in EXCLUDED_PRAGMATIC_SCOPES {
            println!("  - {} ({}): {}", ex.zh_label, ex.category, ex.rationale);
        }
    }
    if !report.is_clean() {
        process::exit(1);
    }
}

fn parse_focus_entry(raw: &str) -> FocusEntry {
    let parts: Vec<&str> = raw.split(':').collect();
    if parts.len() < 4 || parts.len() > 5 {
        eprintln!(
            "无效的 --entry 格式「{raw}」，应为 id:domain:depth:weight[:origin] / Invalid --entry format"
        );
        usage();
    }
    let ident = parts[0].trim();
    let domain = parts[1].trim();
    if ident.is_empty() || domain.is_empty() {
        eprintln!("--entry 的 id 与 domain 不能为空 / Empty id or domain in --entry");
        usage();
    }
    let depth: u64 = parts[2].trim().parse().unwrap_or_else(|_| {
        eprintln!("无效的 scope_depth「{}」", parts[2]);
        usage();
    });
    let weight: u64 = parts[3].trim().parse().unwrap_or_else(|_| {
        eprintln!("无效的 weight「{}」", parts[3]);
        usage();
    });
    let origin = match parts.get(4) {
        Some(s) => FocusOrigin::parse(s).unwrap_or_else(|| {
            eprintln!("未知的 FocusOrigin「{s}」");
            usage();
        }),
        None => FocusOrigin::ObjectDecl,
    };
    FocusEntry::new(ident, domain, depth, weight, origin)
}

fn cmd_focus(args: &[String]) {
    let mut stack = FocusStack::new();
    let mut hint_domain: Option<String> = None;
    let mut hint_id: Option<String> = None;
    let mut as_json = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--entry" => {
                let raw = take_flag_value(args, &mut i, "--entry");
                stack.push(parse_focus_entry(raw));
            }
            "--hint-domain" => {
                hint_domain = Some(take_flag_value(args, &mut i, "--hint-domain").to_string());
            }
            "--hint-id" => {
                hint_id = Some(take_flag_value(args, &mut i, "--hint-id").to_string());
            }
            "--json" => {
                as_json = true;
                i += 1;
            }
            other => {
                eprintln!("未知参数: {other}");
                usage();
            }
        }
    }
    if stack.entries().is_empty() {
        eprintln!("至少需要一个 --entry 焦栈项 / At least one --entry is required");
        usage();
    }
    let res = stack.resolve_hint(hint_domain.as_deref(), hint_id.as_deref());
    if as_json {
        println!("{}", res.to_json());
        return;
    }
    match &res {
        FocusResolution::Unique(e) => {
            println!(
                "定 (unique / allow) => {} : {} (depth={}, weight={}, origin={})",
                e.ident,
                e.domain,
                e.scope_depth,
                e.weight,
                e.origin.as_slug()
            );
        }
        FocusResolution::Missing => {
            println!("缺 (missing / openLocus) => 无匹配焦点候选，拒绝猜测");
        }
        FocusResolution::Ambiguous(cands) => {
            let names: Vec<String> = cands
                .iter()
                .map(|e| format!("{}:{}(d={},w={})", e.ident, e.domain, e.scope_depth, e.weight))
                .collect();
            println!(
                "缺 (ambiguous / openLocus) => 并列最高候选 [{}]，拒绝猜测",
                names.join(", ")
            );
        }
    }
}

fn parse_drift_step(raw: &str) -> (ThresholdBand, Vec<ScaleObservation>) {
    let parts: Vec<&str> = raw.splitn(3, ':').collect();
    if parts.len() < 2 {
        eprintln!(
            "无效的 --step 格式「{raw}」，应为 low:high[:obs_x=verdict,...] / Invalid --step format"
        );
        usage();
    }
    let low = ExactRat::parse(parts[0]).unwrap_or_else(|e| {
        eprintln!("无效的 low 值「{}」: {e}", parts[0]);
        usage();
    });
    let high = ExactRat::parse(parts[1]).unwrap_or_else(|e| {
        eprintln!("无效的 high 值「{}」: {e}", parts[1]);
        usage();
    });
    let mut observations = Vec::new();
    if let Some(obs_raw) = parts.get(2) {
        let trimmed = obs_raw.trim();
        if !trimmed.is_empty() {
            for item in trimmed.split(',') {
                let item = item.trim();
                let Some((x_raw, v_raw)) = item.split_once('=') else {
                    eprintln!("无效的观测项「{item}」，应为 obs_x=verdict");
                    usage();
                };
                let state = ExactRat::parse(x_raw).unwrap_or_else(|e| {
                    eprintln!("无效的观测状态「{x_raw}」: {e}");
                    usage();
                });
                let verdict = GradableVerdict::parse(v_raw).unwrap_or_else(|| {
                    eprintln!("无效的裁决值「{v_raw}」（支持 定/悖/缺/未 或 ding/bei/que/wei）");
                    usage();
                });
                observations.push(ScaleObservation { state, verdict });
            }
        }
    }
    (ThresholdBand::new(low, high), observations)
}

fn cmd_drift(args: &[String]) {
    let mut tracker = GradableDriftTracker::new();
    let mut track_state: Option<ExactRat> = None;
    let mut as_json = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--step" => {
                let raw = take_flag_value(args, &mut i, "--step");
                let (band, obs) = parse_drift_step(raw);
                tracker.push_step(band, obs);
            }
            "--track-state" => {
                let raw = take_flag_value(args, &mut i, "--track-state");
                track_state = Some(ExactRat::parse(raw).unwrap_or_else(|e| {
                    eprintln!("无效的 --track-state「{raw}」: {e}");
                    usage();
                }));
            }
            "--json" => {
                as_json = true;
                i += 1;
            }
            other => {
                eprintln!("未知参数: {other}");
                usage();
            }
        }
    }
    if tracker.steps().is_empty() {
        eprintln!("至少需要一个 --step 步阶 / At least one --step is required");
        usage();
    }
    let report = tracker.analyze(track_state.as_ref());
    if as_json {
        println!("{}", report.to_json());
        return;
    }
    println!(
        "{} ({}) | status={} ({}) | findings={} | witness_gwen={}",
        report.verdict.as_zh(),
        report.verdict.as_en(),
        report.status.as_zh(),
        report.status.as_en(),
        report.findings.len(),
        report.witness_gwen.is_some()
    );
    for f in &report.findings {
        match f {
            DriftFinding::CoherentCovariant {
                checked_steps,
                checked_observations,
            } => {
                println!(
                    "  ✓ 核查 {checked_steps} 步、{checked_observations} 项观测，保持单调相协（顺）"
                );
            }
            DriftFinding::BandInversion {
                step_index,
                low,
                high,
            } => {
                println!("  ✗ 步 {step_index}: 阈带倒置 low={low} > high={high}");
            }
            DriftFinding::MonotoneContradiction {
                step_index,
                x,
                x_verdict,
                y,
                y_verdict,
            } => {
                println!(
                    "  ✗ 步 {step_index}: 逆顺自悖 x={x}({}) <= y={y}({})",
                    x_verdict.as_zh(),
                    y_verdict.as_zh()
                );
            }
            DriftFinding::DriftInvalidation {
                state,
                from_step,
                from_verdict,
                to_step,
                to_verdict,
                ..
            } => {
                println!(
                    "  ✗ 同态 x={state}: 步 {from_step}({}) → 步 {to_step}({})",
                    from_verdict.as_zh(),
                    to_verdict.as_zh()
                );
            }
            DriftFinding::ObservationMismatch {
                step_index,
                state,
                claimed_verdict,
                actual_verdict,
                ..
            } => {
                println!(
                    "  ✗ 步 {step_index}: 观判相悖 x={state} (声称={} 实判={})",
                    claimed_verdict.as_zh(),
                    actual_verdict.as_zh()
                );
            }
            DriftFinding::UncalibratedDrift {
                from_step,
                to_step,
                from_band,
                to_band,
            } => {
                println!(
                    "  ✗ 步 {from_step}→{to_step}: 未校阈移 [{}, {}] → [{}, {}]",
                    from_band.low, from_band.high, to_band.low, to_band.high
                );
            }
        }
    }
}
