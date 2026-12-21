//! Real CLI frontend for the general dependent-type formal Classical Chinese
//! compiler (`daoli_wen_skin::classical::general`).
//!
//! Subcommands:
//! - `wen_general check <file1> [file2 ...] [--readable] [--wenz-zh] [--wenz-en] [--json]`
//! - `wen_general compare <fileA> <fileB> --sym-a <A> --sym-b <B> [--sample <arg1,arg2>]... [--proof <file> --thm <name>] [--json]`
//! - `wen_general diff-bundles <fileA> <fileB> [--json]`
//! - `wen_general ask <file>`

use std::fs;
use std::process;

use daoli_wen_skin::classical::general::{
    compare_bundles, compare_independent_authors, compile_chapters, compile_document,
    render_chapter_readable, EquivalenceVerdict, GeneralSession,
};

fn usage() -> ! {
    eprintln!(
        "用法 / Usage:\n  \
         wen_general check <file1> [file2 ...] [--readable] [--wenz-zh] [--wenz-en] [--json]\n  \
         wen_general compare <fileA> <fileB> --sym-a <A> --sym-b <B> [--sample <a,b>]... [--proof <file> --thm <name>] [--json]\n  \
         wen_general diff-bundles <fileA> <fileB> [--json]\n  \
         wen_general ask <file>"
    );
    process::exit(2);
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
        "ask" => cmd_ask(&args[1..]),
        _ => usage(),
    }
}

fn cmd_check(args: &[String]) {
    let mut files = Vec::new();
    let mut readable = false;
    let mut wenz_zh = false;
    let mut wenz_en = false;
    let mut as_json = false;

    for a in args {
        match a.as_str() {
            "--readable" => readable = true,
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
                sym_a = args.get(i + 1).cloned();
                i += 2;
            }
            "--sym-b" => {
                sym_b = args.get(i + 1).cloned();
                i += 2;
            }
            "--sample" => {
                let raw = args.get(i + 1).unwrap_or_else(|| usage());
                let parts: Vec<String> = raw.split(',').map(|s| s.trim().to_string()).collect();
                samples.push(parts);
                i += 2;
            }
            "--proof" => {
                proof_file = args.get(i + 1).cloned();
                i += 2;
            }
            "--thm" => {
                thm_name = args.get(i + 1).cloned();
                i += 2;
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
            eprintln!("--proof 与 --thm 必须同时给出");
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
    match &cmp.verdict {
        EquivalenceVerdict::DefinitionallyEquivalent => {
            println!("裁决: 定 (DefinitionallyEquivalent) — 内核 Eq.refl 全称相等");
        }
        EquivalenceVerdict::PropositionallyEquivalent { proof_theorem } => {
            println!("裁决: 定 (PropositionallyEquivalent) — 由已证律「{proof_theorem}」全称相等");
        }
        EquivalenceVerdict::WitnessedDivergence { witness, lhs_whnf, rhs_whnf } => {
            println!("裁决: 悖 (WitnessedDivergence) — 见证 ({witness}): {lhs_whnf} ≠ {rhs_whnf}");
        }
        EquivalenceVerdict::Unresolved { sample, lhs_whnf, rhs_whnf } => {
            println!("裁决: 未 (Unresolved) — 样例 ({sample}): {lhs_whnf} vs {rhs_whnf}");
        }
        EquivalenceVerdict::AgreedOnSamplesOnly { tested_count } => {
            println!("裁决: 未 (AgreedOnSamplesOnly) — 仅在 {tested_count} 组样例上同答，不能断言全称相等");
        }
    }
    if res.bundle_comparison.kernel_identical_but_surface_divergent {
        println!("⚠ 警示 (G2): 两稿内核 FaceId/RootId 相同，但表层约定（记法/定读/推法）不同！");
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
