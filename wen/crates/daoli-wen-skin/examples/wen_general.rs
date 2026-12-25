//! Real CLI frontend for the general dependent-type formal Classical Chinese
//! compiler (`daoli_wen_skin::classical::general`).
//!
//! Subcommands:
//! - `wen_general check <file1> [file2 ...] [--readable] [--expand] [--walls] [--wenz-zh] [--wenz-en] [--json]`
//! - `wen_general compare <fileA> <fileB> --sym-a <A> --sym-b <B> [--sample <arg1,arg2>]... [--proof <file> --thm <name>] [--json]`
//! - `wen_general diff-bundles <fileA> <fileB> [--json]`
//! - `wen_general split <file> --cand-a <A> --cand-b <B> --obs <label:obsA:obsB[:s1,s2|s3,s4]> [--obs ...]`
//! - `wen_general ask <file>`
//! - `wen_general library [word]` (what `引` can reach)

use std::fs;
use std::process;

use daoli_wen_skin::classical::general::{
    analyze_concept_split, compare_bundles, compare_independent_authors, compile_chapters,
    compile_document, library_index, render_carried, render_chapter_readable, EquivalenceVerdict,
    GeneralSession,
};

fn usage() -> ! {
    eprintln!(
        "用法 / Usage:\n  \
         wen_general check <file1> [file2 ...] [--readable] [--expand] [--walls] [--wenz-zh] [--wenz-en] [--json]\n  \
         wen_general compare <fileA> <fileB> --sym-a <A> --sym-b <B> [--sample <a,b>]... [--proof <file> --thm <name>] [--json]\n  \
         wen_general diff-bundles <fileA> <fileB> [--json]\n  \
         wen_general split <file> --cand-a <A> --cand-b <B> --obs <label:obsA:obsB[:s1,s2|s3,s4]> [--obs ...]\n  \
         wen_general ask <file>\n  \
         wen_general library [word]"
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

fn format_wall_bits(bits: u8) -> String {
    if bits == 0 {
        return String::from("理(LI)");
    }
    let mut names = Vec::new();
    if bits & (1 << 0) != 0 {
        names.push(String::from("验(YAN)"));
    }
    if bits & (1 << 1) != 0 {
        names.push(String::from("愿(YUAN)"));
    }
    if bits & (1 << 2) != 0 {
        names.push(String::from("闻(WEN)"));
    }
    if bits & (1 << 3) != 0 {
        names.push(String::from("运(YUN)"));
    }
    let unknown = bits & !0x0f;
    if unknown != 0 {
        names.push(format!("0x{unknown:x}"));
    }
    names.join(",")
}

fn format_verdict(verdict: &EquivalenceVerdict) -> String {
    match verdict {
        EquivalenceVerdict::DefinitionallyEquivalent => {
            String::from("定 (DefinitionallyEquivalent) — 内核 Eq.refl 全称相等")
        }
        EquivalenceVerdict::PropositionallyEquivalent { proof_theorem } => {
            format!("定 (PropositionallyEquivalent) — 由已证律「{proof_theorem}」全称相等")
        }
        EquivalenceVerdict::WitnessedDivergence { witness, lhs_whnf, rhs_whnf } => {
            format!("悖 (WitnessedDivergence) — 见证 ({witness}): {lhs_whnf} ≠ {rhs_whnf}")
        }
        EquivalenceVerdict::Unresolved { sample, lhs_whnf, rhs_whnf } => {
            format!("未 (Unresolved) — 样例 ({sample}): {lhs_whnf} vs {rhs_whnf}")
        }
        EquivalenceVerdict::AgreedOnSamplesOnly { tested_count } => {
            format!(
                "未 (AgreedOnSamplesOnly) — 仅在 {tested_count} 组样例上同答，不能断言全称相等"
            )
        }
    }
}

fn read_utf8(path: &str) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| {
        eprintln!("无法读取文件「{path}」: {e}");
        process::exit(1);
    })
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }
    match args[0].as_str() {
        "check" => cmd_check(&args[1..]),
        "compare" => cmd_compare(&args[1..]),
        "diff-bundles" => cmd_diff_bundles(&args[1..]),
        "split" => cmd_split(&args[1..]),
        "ask" => cmd_ask(&args[1..]),
        "library" => cmd_library(&args[1..]),
        _ => usage(),
    }
}

fn cmd_check(args: &[String]) {
    let mut files = Vec::new();
    let mut readable = false;
    let mut expand = false;
    let mut show_walls = false;
    let mut wenz_zh = false;
    let mut wenz_en = false;
    let mut as_json = false;

    for a in args {
        match a.as_str() {
            "--readable" => readable = true,
            "--expand" => expand = true,
            "--walls" => show_walls = true,
            "--wenz-zh" => wenz_zh = true,
            "--wenz-en" => wenz_en = true,
            "--json" => as_json = true,
            flag if flag.starts_with('-') => {
                eprintln!("未知选项: {flag}");
                usage();
            }
            path => files.push(path.to_string()),
        }
    }
    if files.is_empty() {
        usage();
    }

    let sources: Vec<String> = files.iter().map(|p| read_utf8(p)).collect();
    let src_refs: Vec<&str> = sources.iter().map(String::as_str).collect();
    let mut sess = GeneralSession::with_bootstrap().unwrap_or_else(|e| {
        eprintln!("{e}");
        process::exit(1);
    });
    for s in &src_refs {
        if let Err(e) = sess.compile(s) {
            eprintln!("{e}");
            process::exit(1);
        }
    }
    let bundle = sess.snapshot_bundle();

    if as_json {
        println!("{}", bundle.to_json());
        return;
    }

    for ch in &bundle.chapters {
        println!(
            "✓ 单元 {} 「{}」 「{}」 | dual_edition={} | face={} | root={}",
            ch.id,
            ch.zh_label,
            ch.en_label,
            ch.dual_edition_verified,
            &ch.face_hex[..16],
            &ch.root_hex[..16]
        );
        if show_walls {
            let pure_li = ch.wall_bits == 0;
            println!(
                "  壁/层: wall_bits={} [{}] | stratum={} | pure_li={}",
                ch.wall_bits,
                format_wall_bits(ch.wall_bits),
                ch.stratum,
                pure_li
            );
        }
        if !ch.fill_backs.is_empty() {
            for fb in &ch.fill_backs {
                println!(
                    "  回填核对 {} : {} 依 {} ({}) => verified={}",
                    fb.theorem_name,
                    fb.orig_name,
                    fb.gen_name,
                    fb.concrete_args.join(", "),
                    fb.verified
                );
            }
        }
        if expand {
            println!("{}", render_carried(ch));
        }
        if readable {
            println!("--- 可读回印 ({}) ---", ch.id);
            match render_chapter_readable(ch, sess.notations(), sess.prec()) {
                Ok(text) => println!("{text}"),
                Err(e) => {
                    eprintln!("{e}");
                    process::exit(1);
                }
            }
        }
        if wenz_zh {
            println!("--- 中文 .wenz ({}) ---\n{}", ch.id, ch.canonical_zh_wenz);
        }
        if wenz_en {
            println!("--- English .wenz ({}) ---\n{}", ch.id, ch.canonical_en_wenz);
        }
    }
}

fn cmd_compare(args: &[String]) {
    if args.len() < 2 {
        usage();
    }
    let file_a = &args[0];
    let file_b = &args[1];
    let mut sym_a: Option<String> = None;
    let mut sym_b: Option<String> = None;
    let mut samples: Vec<Vec<String>> = Vec::new();
    let mut proof_file: Option<String> = None;
    let mut thm_name: Option<String> = None;
    let mut as_json = false;

    let mut i = 2usize;
    while i < args.len() {
        match args[i].as_str() {
            "--sym-a" => {
                sym_a = Some(take_flag_value(args, &mut i, "--sym-a").to_string());
            }
            "--sym-b" => {
                sym_b = Some(take_flag_value(args, &mut i, "--sym-b").to_string());
            }
            "--sample" => {
                let raw = take_flag_value(args, &mut i, "--sample");
                let parts: Vec<String> = raw.split(',').map(|s| s.trim().to_string()).collect();
                samples.push(parts);
            }
            "--proof" => {
                proof_file = Some(take_flag_value(args, &mut i, "--proof").to_string());
            }
            "--thm" => {
                thm_name = Some(take_flag_value(args, &mut i, "--thm").to_string());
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

    let (Some(sa), Some(sb)) = (sym_a, sym_b) else {
        eprintln!("缺少必需选项 --sym-a 与 --sym-b / Missing required --sym-a and --sym-b");
        usage();
    };
    let src_a = read_utf8(file_a);
    let src_b = read_utf8(file_b);
    let sample_refs: Vec<Vec<&str>> = samples
        .iter()
        .map(|row| row.iter().map(String::as_str).collect())
        .collect();
    let proof_src = proof_file.as_deref().map(read_utf8);
    let proof_pair = match (proof_src.as_deref(), thm_name.as_deref()) {
        (Some(ps), Some(tn)) => Some((ps, tn)),
        (None, None) => None,
        _ => {
            eprintln!("--proof 与 --thm 必须同时给出 / --proof and --thm must be provided together");
            usage();
        }
    };

    let res = compare_independent_authors(&src_a, &src_b, &sa, &sb, &sample_refs, proof_pair)
        .unwrap_or_else(|e| {
            eprintln!("{e}");
            process::exit(1);
        });

    if as_json {
        println!("{}", res.definition_comparison.to_json());
        return;
    }

    let cmp = &res.definition_comparison;
    println!("甲项: {}  |  乙项: {}", cmp.name_a, cmp.name_b);
    println!("裁决: {}", format_verdict(&cmp.verdict));
    if res.bundle_comparison.kernel_identical_but_surface_divergent {
        println!("⚠ 警示 (G2): 两稿内核 FaceId/RootId 相同，但表层约定（记法/定读/推法）不同！");
    }
}

fn parse_obs_spec(raw: &str) -> (String, String, String, Vec<Vec<String>>) {
    let parts: Vec<&str> = raw.splitn(4, ':').collect();
    if parts.len() < 3 {
        eprintln!(
            "无效的 --obs 格式「{raw}」，应为 label:obsA:obsB[:s1,s2|s3,s4] / Invalid --obs format"
        );
        usage();
    }
    let label = parts[0].trim();
    let obs_a = parts[1].trim();
    let obs_b = parts[2].trim();
    if label.is_empty() || obs_a.is_empty() || obs_b.is_empty() {
        eprintln!(
            "无效的 --obs「{raw}」：label、obsA、obsB 均不能为空 / label, obsA, obsB must be non-empty"
        );
        usage();
    }
    let mut samples = Vec::new();
    if let Some(sample_part) = parts.get(3) {
        let trimmed = sample_part.trim();
        if !trimmed.is_empty() {
            for row in trimmed.split('|') {
                let row_trimmed = row.trim();
                if row_trimmed.is_empty() {
                    eprintln!("无效的 --obs 样例列表「{raw}」：存在空样例行 / Empty sample row");
                    usage();
                }
                let args: Vec<String> = row_trimmed
                    .split(',')
                    .map(|s| {
                        let a = s.trim();
                        if a.is_empty() {
                            eprintln!(
                                "无效的 --obs 样例「{raw}」：存在空参数 / Empty argument in sample"
                            );
                            usage();
                        }
                        a.to_string()
                    })
                    .collect();
                samples.push(args);
            }
        }
    }
    (label.to_string(), obs_a.to_string(), obs_b.to_string(), samples)
}

fn cmd_split(args: &[String]) {
    if args.is_empty() {
        usage();
    }
    let file = &args[0];
    let mut cand_a: Option<String> = None;
    let mut cand_b: Option<String> = None;
    let mut obs_specs: Vec<(String, String, String, Vec<Vec<String>>)> = Vec::new();

    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--cand-a" => {
                cand_a = Some(take_flag_value(args, &mut i, "--cand-a").to_string());
            }
            "--cand-b" => {
                cand_b = Some(take_flag_value(args, &mut i, "--cand-b").to_string());
            }
            "--obs" => {
                let raw = take_flag_value(args, &mut i, "--obs");
                obs_specs.push(parse_obs_spec(raw));
            }
            other => {
                eprintln!("未知参数: {other}");
                usage();
            }
        }
    }

    let (Some(ca), Some(cb)) = (cand_a, cand_b) else {
        eprintln!(
            "缺少必需选项 --cand-a 与 --cand-b / Missing required --cand-a and --cand-b"
        );
        usage();
    };
    if obs_specs.is_empty() {
        eprintln!("至少需要一个 --obs 观测项 / At least one --obs entry is required");
        usage();
    }

    let src = read_utf8(file);
    let mut sess = GeneralSession::with_bootstrap().unwrap_or_else(|e| {
        eprintln!("{e}");
        process::exit(1);
    });
    if let Err(e) = sess.compile(&src) {
        eprintln!("{e}");
        process::exit(1);
    }

    let obs_refs: Vec<(&str, &str, &str, Vec<Vec<&str>>)> = obs_specs
        .iter()
        .map(|(label, oa, ob, samples)| {
            let srefs = samples
                .iter()
                .map(|row| row.iter().map(String::as_str).collect())
                .collect();
            (label.as_str(), oa.as_str(), ob.as_str(), srefs)
        })
        .collect();

    let report = analyze_concept_split(&sess, &ca, &cb, &obs_refs).unwrap_or_else(|e| {
        eprintln!("{e}");
        process::exit(1);
    });

    println!(
        "词义分化分析 / Concept Split: 候选甲={}  |  候选乙={}",
        report.candidate_a, report.candidate_b
    );
    for check in &report.observations {
        println!(
            "  [观测 {}] {} vs {} => {}",
            check.observation_name,
            check.obs_under_a,
            check.obs_under_b,
            format_verdict(&check.verdict)
        );
    }
    if report.forced_split {
        println!("结论: 必分 (forced_split=true) — 至少一项观测见证分歧");
    } else {
        println!("结论: 未见必分 (forced_split=false) — 当前观测未见证分歧");
    }
}

fn cmd_diff_bundles(args: &[String]) {
    if args.len() < 2 {
        usage();
    }
    let as_json = args.iter().any(|a| a == "--json");
    let src_a = read_utf8(&args[0]);
    let src_b = read_utf8(&args[1]);
    let ba = compile_document(&src_a).unwrap_or_else(|e| {
        eprintln!("甲稿失败: {e}");
        process::exit(1);
    });
    let bb = compile_document(&src_b).unwrap_or_else(|e| {
        eprintln!("乙稿失败: {e}");
        process::exit(1);
    });
    let diff = compare_bundles(&ba, &bb);
    if as_json {
        println!("{}", diff.to_json());
        return;
    }
    println!(
        "same_chapters={} same_faces={} same_roots={} surface_equal={} g2_hazard={}",
        diff.same_chapter_count,
        diff.same_faces,
        diff.same_roots,
        diff.surface_conventions_equal,
        diff.kernel_identical_but_surface_divergent
    );
    for d in &diff.notation_diffs {
        println!("  [记法] {d}");
    }
    for d in &diff.precedence_diffs {
        println!("  [定读] {d}");
    }
    for d in &diff.rule_diffs {
        println!("  [推法] {d}");
    }
}

fn cmd_ask(args: &[String]) {
    if args.len() != 1 {
        usage();
    }
    let src = read_utf8(&args[0]);
    let bundle = compile_chapters(&[&src]).unwrap_or_else(|e| {
        eprintln!("{e}");
        process::exit(1);
    });
    for ch in &bundle.chapters {
        for (i, r) in ch.readings.iter().enumerate() {
            println!(
                "单元 {} 问读 #{}: 共 {} 种分组, {} 类, all_equivalent={}",
                ch.id,
                i + 1,
                r.total_groupings,
                r.classes.len(),
                r.all_equivalent
            );
            for cls in &r.classes {
                println!("  类 {} ({}): {}", cls.class_id, cls.representative, cls.groupings.join(" | "));
            }
        }
    }
}

/// Every library unit, or the one that declares `word`.
fn cmd_library(args: &[String]) {
    if args.len() > 1 {
        usage();
    }
    let index = library_index().unwrap_or_else(|e| {
        eprintln!("{e}");
        process::exit(1);
    });
    let mut shown = 0;
    for u in &index {
        if let Some(w) = args.first() {
            if !u.names.contains(w) {
                continue;
            }
        }
        shown += 1;
        let how = if u.preloaded { "（常备，不必引）" } else { "" };
        println!("{} 「{}」{how}", u.id, u.label);
        if !u.rests_on.is_empty() {
            println!("  依 {}", u.rests_on.join(" "));
        }
        println!("  字 {}", u.words.join(" "));
    }
    if shown == 0 {
        eprintln!("公共库中没有「{}」", args.first().map_or("", String::as_str));
        process::exit(1);
    }
}

