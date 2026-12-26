//! Untrusted Oracle (`ExactLinearRationalOracle`, `FiniteExhaustiveOracle`, `JsonCandidateOracle`) → Tiny Pure-`理` Certifier CLI.
//!
//! Usage:
//!   wen_oracle_certify --demo <all|smt-drift|smt-margin|finite|json> [--json]
//!   wen_oracle_certify --candidate-json <file> --query <monotone|drift|margin|noncomm|prefix> [--json]

use std::fs;
use std::process;

use daoli_wen_probe::{
    certify_oracle_candidate, run_oracle_and_certify, CertifiedVerdict, CounterexampleOracle,
    ExactLinearRationalOracle, ExactRat, FiniteExhaustiveOracle, JsonCandidateOracle,
    OracleQuery, ThresholdBand,
};

fn usage() -> ! {
    eprintln!(
        "Usage:\n\
         \twen_oracle_certify --demo <all|smt-drift|smt-margin|finite|json> [--json]\n\
         \twen_oracle_certify --candidate-json <file> --query <monotone|drift|margin|noncomm|prefix> [--json]"
    );
    process::exit(2);
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn print_verdict(label: &str, oracle: &str, verdict: &CertifiedVerdict, as_json: bool) {
    if as_json {
        println!(
            "{{\"case\":{},\"oracle\":{},\"result\":{}}}",
            json_escape(label),
            json_escape(oracle),
            verdict.to_json()
        );
    } else {
        match verdict {
            CertifiedVerdict::BeiCertified {
                family,
                summary,
                face_hex,
                root_hex,
                dual_edition_verified,
                wall_bits,
                ..
            } => {
                println!(
                    "[悖 CERTIFIED] {label} (oracle={oracle}) | family={family} | wall_bits={wall_bits} | dual={dual_edition_verified} | face={}.. | root={}.. | {summary}",
                    &face_hex[..12.min(face_hex.len())],
                    &root_hex[..12.min(root_hex.len())],
                );
            }
            CertifiedVerdict::CandidateRejected { reason } => {
                println!("[拒 REJECTED] {label} (oracle={oracle}) | {reason}");
            }
            CertifiedVerdict::WeiUnresolved { reason } => {
                println!("[未 UNRESOLVED] {label} (oracle={oracle}) | {reason}");
            }
        }
    }
}

fn print_report(entries: &[(&str, &str, CertifiedVerdict)], as_json: bool) {
    if as_json {
        print!("{{\"schema\":\"wen-oracle-cli-report/v1\",\"entries\":[");
        for (i, (label, oracle, verdict)) in entries.iter().enumerate() {
            if i > 0 {
                print!(",");
            }
            print!(
                "{{\"case\":{},\"oracle\":{},\"result\":{}}}",
                json_escape(label),
                json_escape(oracle),
                verdict.to_json()
            );
        }
        println!("]}}");
    } else {
        for (label, oracle, verdict) in entries {
            print_verdict(label, oracle, verdict, false);
        }
    }
}

fn default_query_for_slug(slug: &str) -> Option<OracleQuery> {
    match slug {
        "monotone" | "monotone-scale-contradiction" => {
            Some(OracleQuery::MonotoneScaleContradiction {
                min_state: Some(ExactRat::new(17, 3).unwrap()),
                max_state: Some(ExactRat::new(41, 7).unwrap()),
            })
        }
        "drift" | "threshold-drift-invalidation" => {
            Some(OracleQuery::ThresholdDriftInvalidation {
                from_band: ThresholdBand::new(
                    ExactRat::new(1, 3).unwrap(),
                    ExactRat::new(17, 3).unwrap(),
                ),
                to_band: ThresholdBand::new(
                    ExactRat::new(41, 7).unwrap(),
                    ExactRat::new(53, 7).unwrap(),
                ),
            })
        }
        "margin" | "linear-margin-exhaustion" => Some(OracleQuery::LinearMarginExhaustion {
            floor: ExactRat::new(17, 3).unwrap(),
            cost_per_step: ExactRat::new(41, 7).unwrap(),
            max_steps: 10_000,
        }),
        "noncomm" | "non-commuting-action-split" => {
            Some(OracleQuery::NonCommutingActionSplit { max_n: 4 })
        }
        "prefix" | "prefix-split-trace" => Some(OracleQuery::PrefixSplitTrace {
            max_trace_len: 4,
            max_alpha: 3,
        }),
        _ => None,
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }

    let mut demo: Option<String> = None;
    let mut candidate_file: Option<String> = None;
    let mut query_slug: Option<String> = None;
    let mut as_json = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--demo" => {
                demo = Some(args.get(i + 1).cloned().unwrap_or_else(|| usage()));
                i += 2;
            }
            "--candidate-json" => {
                candidate_file = Some(args.get(i + 1).cloned().unwrap_or_else(|| usage()));
                i += 2;
            }
            "--query" => {
                query_slug = Some(args.get(i + 1).cloned().unwrap_or_else(|| usage()));
                i += 2;
            }
            "--json" => {
                as_json = true;
                i += 1;
            }
            "--help" | "-h" => usage(),
            _ => usage(),
        }
    }

    if let Some(path) = candidate_file {
        let slug = query_slug.as_deref().unwrap_or_else(|| usage());
        let query = default_query_for_slug(slug).unwrap_or_else(|| usage());
        let raw = fs::read_to_string(&path).unwrap_or_else(|e| {
            eprintln!("Failed to read candidate JSON `{path}`: {e}");
            process::exit(1);
        });
        let mut oracle = JsonCandidateOracle::new(raw);
        let verdict = run_oracle_and_certify(&mut oracle, &query);
        print_verdict(&path, oracle.oracle_name(), &verdict, as_json);
        return;
    }

    let target = demo.as_deref().unwrap_or_else(|| usage());
    let mut smt = ExactLinearRationalOracle::new();
    let mut finite = FiniteExhaustiveOracle::new();
    let mut entries: Vec<(&str, &str, CertifiedVerdict)> = Vec::new();

    let run_all = target == "all";
    if run_all || target == "smt-drift" {
        // Note: (17/3, 41/7) = (119/21, 123/21) contains NO integers!
        let q = default_query_for_slug("drift").unwrap();
        let v = run_oracle_and_certify(&mut smt, &q);
        entries.push(("smt-drift-invalidation", smt.oracle_name(), v));
    }
    if run_all || target == "smt-margin" {
        // 10,000 steps with fractional cost 41/7 and floor 17/3 (beyond brute-force).
        let q = default_query_for_slug("margin").unwrap();
        let v = run_oracle_and_certify(&mut smt, &q);
        entries.push(("smt-linear-margin-exhaustion", smt.oracle_name(), v));
    }
    if run_all {
        let q = default_query_for_slug("monotone").unwrap();
        let v = run_oracle_and_certify(&mut smt, &q);
        entries.push(("smt-monotone-contradiction", smt.oracle_name(), v));
    }
    if run_all || target == "finite" {
        let q_nc = default_query_for_slug("noncomm").unwrap();
        entries.push((
            "finite-non-commuting-split",
            finite.oracle_name(),
            run_oracle_and_certify(&mut finite, &q_nc),
        ));
        let q_ps = default_query_for_slug("prefix").unwrap();
        entries.push((
            "finite-prefix-split-trace",
            finite.oracle_name(),
            run_oracle_and_certify(&mut finite, &q_ps),
        ));
    }
    if run_all || target == "json" {
        let q_valid = default_query_for_slug("drift").unwrap();
        let valid_json = r#"{"kind":"threshold-drift-invalidation","state":"121/21","from_step":0,"to_step":2,"from_verdict":"DING","to_verdict":"BEI"}"#;
        let mut ok_oracle = JsonCandidateOracle::new(valid_json);
        entries.push((
            "json-valid-drift",
            ok_oracle.oracle_name(),
            run_oracle_and_certify(&mut ok_oracle, &q_valid),
        ));

        let lying_json = r#"{"kind":"threshold-drift-invalidation","state":"6","from_step":0,"to_step":2,"from_verdict":"DING","to_verdict":"BEI"}"#;
        let mut lie_oracle = JsonCandidateOracle::new(lying_json);
        entries.push((
            "json-lying-drift-rejected",
            lie_oracle.oracle_name(),
            run_oracle_and_certify(&mut lie_oracle, &q_valid),
        ));
    }

    if entries.is_empty() {
        usage();
    }

    // Also demonstrate direct candidate certification path stays intact when used.
    let _ = certify_oracle_candidate;
    print_report(&entries, as_json);
}
