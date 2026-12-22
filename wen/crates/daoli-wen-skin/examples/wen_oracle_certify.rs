//! Untrusted Oracle + `daoli-smt` (`QF_LRA` + `CDCL(T)` + `EUF`) → Tiny Pure-`理` Certifier CLI.
//!
//! Usage:
//!   wen_oracle_certify --demo <all|smt-drift|smt-margin|finite|json> [--json]
//!   wen_oracle_certify --candidate-json <file> --query <monotone|drift|margin|noncomm|prefix> [--json]

use std::collections::BTreeMap;
use std::fs;
use std::process;

use daoli_core::rat::Rat;
use daoli_smt::budget::SolverBudget;
use daoli_smt::cdcl::{solve_smt, SmtOutcome};
use daoli_smt::expr::{SmtExpr, Sort};
use daoli_wen_skin::classical::general::{
    certify_oracle_candidate, run_oracle_and_certify, CertifiedVerdict, CounterexampleOracle,
    ExactRat, FiniteExhaustiveOracle, GradableVerdict, JsonCandidateOracle, OracleCandidate,
    OracleOutcome, OracleQuery, ThresholdBand,
};

fn usage() -> ! {
    eprintln!(
        "Usage:\n\
         \twen_oracle_certify --demo <all|smt-drift|smt-margin|finite|json> [--json]\n\
         \twen_oracle_certify --candidate-json <file> --query <monotone|drift|margin|noncomm|prefix> [--json]"
    );
    process::exit(2);
}

fn exact_to_smt_rat(r: ExactRat) -> Rat {
    Rat::from_strings_normalized(&r.num().to_string(), &r.den().to_string())
        .expect("ExactRat always normalizes to daoli_core::Rat")
}

fn smt_to_exact_rat(r: &Rat) -> Result<ExactRat, String> {
    let n: i128 = r
        .num_string()
        .parse()
        .map_err(|_| format!("SMT rational numerator exceeds i128: {}", r.num_string()))?;
    let d: i128 = r
        .den_string()
        .parse()
        .map_err(|_| format!("SMT rational denominator exceeds i128: {}", r.den_string()))?;
    ExactRat::new(n, d).map_err(|e| e.to_string())
}

fn ceil_rat_to_u64(r: &Rat) -> Result<u64, String> {
    if r.sign() <= 0 {
        return Ok(0);
    }
    let n: u128 = r
        .num_string()
        .parse()
        .map_err(|_| format!("SMT step numerator out of u128 range: {}", r.num_string()))?;
    let d: u128 = r
        .den_string()
        .parse()
        .map_err(|_| format!("SMT step denominator out of u128 range: {}", r.den_string()))?;
    let q = n / d;
    let rem = n % d;
    let ceiled = if rem == 0 { q } else { q.saturating_add(1) };
    u64::try_from(ceiled).map_err(|_| String::from("ceiled step count exceeds u64"))
}

/// Untrusted SMT oracle backed by `daoli_smt::cdcl::solve_smt` (`QF_LRA` + `CDCL(T)` + `EUF`).
///
/// The solver's `Sat` models are passed straight into `certify_oracle_candidate`,
/// which independently verifies every rational/boolean requirement and compiles
/// a non-vacuous pure-`理` `.gwen` proof. `Unsat` strictly maps to `Exhausted` (`未`),
/// never `Proved`.
struct DaoliSmtOracle {
    budget: SolverBudget,
}

impl DaoliSmtOracle {
    fn new() -> Self {
        Self {
            budget: SolverBudget::default(),
        }
    }
}

impl CounterexampleOracle for DaoliSmtOracle {
    fn oracle_name(&self) -> &'static str {
        "daoli-smt-qf-lra"
    }

    fn search(&mut self, query: &OracleQuery) -> OracleOutcome {
        match query {
            OracleQuery::ThresholdDriftInvalidation { from_band, to_band } => {
                let mut sorts = BTreeMap::new();
                sorts.insert(String::from("x"), Sort::Real);
                sorts.insert(String::from("is_bei"), Sort::Bool);

                let x = SmtExpr::Var(String::from("x"));
                let is_bei = SmtExpr::Var(String::from("is_bei"));
                let f_hi = SmtExpr::RatLit(exact_to_smt_rat(from_band.high));
                let t_lo = SmtExpr::RatLit(exact_to_smt_rat(to_band.low));
                let t_hi = SmtExpr::RatLit(exact_to_smt_rat(to_band.high));

                let formula = SmtExpr::And(vec![
                    SmtExpr::Gt(Box::new(x.clone()), Box::new(f_hi)),
                    SmtExpr::Or(vec![
                        SmtExpr::And(vec![
                            is_bei.clone(),
                            SmtExpr::Lt(Box::new(x.clone()), Box::new(t_lo.clone())),
                        ]),
                        SmtExpr::And(vec![
                            SmtExpr::Not(Box::new(is_bei)),
                            SmtExpr::Ge(Box::new(x.clone()), Box::new(t_lo)),
                            SmtExpr::Le(Box::new(x), Box::new(t_hi)),
                        ]),
                    ]),
                ]);

                match solve_smt(&formula, &sorts, &mut self.budget) {
                    Ok(SmtOutcome::Sat(model)) => {
                        let Some(x_rat) = model.rats.get("x") else {
                            return OracleOutcome::Exhausted {
                                searched_note: String::from("SMT model omitted variable `x`"),
                            };
                        };
                        let state = match smt_to_exact_rat(x_rat) {
                            Ok(r) => r,
                            Err(reason) => return OracleOutcome::BudgetExceeded { reason },
                        };
                        let to_verdict = if model.bools.get("is_bei").copied().unwrap_or(false) {
                            GradableVerdict::Bei
                        } else {
                            GradableVerdict::Que
                        };
                        OracleOutcome::Candidate(OracleCandidate::ThresholdDriftInvalidation {
                            state,
                            from_step: 0,
                            to_step: 1,
                            from_verdict: GradableVerdict::Ding,
                            to_verdict,
                        })
                    }
                    Ok(SmtOutcome::Unsat { .. }) => OracleOutcome::Exhausted {
                        searched_note: String::from("daoli-smt returned UNSAT for drift query"),
                    },
                    Ok(SmtOutcome::OutsideWall(res)) => OracleOutcome::BudgetExceeded {
                        reason: res.reason,
                    },
                    Err(e) => OracleOutcome::BudgetExceeded {
                        reason: e.code().to_string(),
                    },
                }
            }

            OracleQuery::LinearMarginExhaustion {
                floor,
                cost_per_step,
                max_steps,
            } => {
                let mut sorts = BTreeMap::new();
                sorts.insert(String::from("initial"), Sort::Real);
                sorts.insert(String::from("steps"), Sort::Real);
                sorts.insert(String::from("drain"), Sort::Real);
                sorts.insert(String::from("final_r"), Sort::Real);

                let init = SmtExpr::Var(String::from("initial"));
                let steps_v = SmtExpr::Var(String::from("steps"));
                let drain = SmtExpr::Var(String::from("drain"));
                let final_r = SmtExpr::Var(String::from("final_r"));

                let f_lit = SmtExpr::RatLit(exact_to_smt_rat(*floor));
                let c_lit = SmtExpr::RatLit(exact_to_smt_rat(*cost_per_step));
                let max_s_lit = SmtExpr::RatLit(Rat::from_strings_normalized(&max_steps.to_string(), "1").unwrap());
                // Force a non-trivial near-boundary search (steps >= max_steps - 1 when max_steps >= 2).
                let min_s = if *max_steps >= 2 { *max_steps - 1 } else { 1 };
                let min_s_lit = SmtExpr::RatLit(Rat::from_strings_normalized(&min_s.to_string(), "1").unwrap());
                // Require initial reserve to survive at least `min_s - 1` steps when min_s >= 2.
                let survive_steps = min_s.saturating_sub(1);
                let survive_lit = SmtExpr::RatLit(
                    Rat::from_strings_normalized(&survive_steps.to_string(), "1")
                        .unwrap()
                        .mul(&exact_to_smt_rat(*cost_per_step)),
                );

                let formula = SmtExpr::And(vec![
                    SmtExpr::Gt(
                        Box::new(init.clone()),
                        Box::new(SmtExpr::Add(vec![f_lit.clone(), survive_lit])),
                    ),
                    SmtExpr::Gt(Box::new(init.clone()), Box::new(f_lit.clone())),
                    SmtExpr::Ge(Box::new(steps_v.clone()), Box::new(min_s_lit)),
                    SmtExpr::Le(Box::new(steps_v.clone()), Box::new(max_s_lit)),
                    SmtExpr::Eq(
                        Box::new(drain.clone()),
                        Box::new(SmtExpr::Mul(vec![c_lit, steps_v])),
                    ),
                    SmtExpr::Eq(
                        Box::new(final_r.clone()),
                        Box::new(SmtExpr::Sub(Box::new(init), Box::new(drain))),
                    ),
                    SmtExpr::Lt(Box::new(final_r), Box::new(f_lit)),
                ]);

                match solve_smt(&formula, &sorts, &mut self.budget) {
                    Ok(SmtOutcome::Sat(model)) => {
                        let (Some(init_r), Some(steps_r)) =
                            (model.rats.get("initial"), model.rats.get("steps"))
                        else {
                            return OracleOutcome::Exhausted {
                                searched_note: String::from("SMT model omitted `initial` or `steps`"),
                            };
                        };
                        let initial_reserve = match smt_to_exact_rat(init_r) {
                            Ok(r) => r,
                            Err(reason) => return OracleOutcome::BudgetExceeded { reason },
                        };
                        let steps = match ceil_rat_to_u64(steps_r) {
                            Ok(k) => k.min(*max_steps).max(1),
                            Err(reason) => return OracleOutcome::BudgetExceeded { reason },
                        };
                        OracleOutcome::Candidate(OracleCandidate::LinearMarginExhaustion {
                            initial_reserve,
                            cost_per_step: *cost_per_step,
                            steps,
                            claimed_final_reserve: None,
                        })
                    }
                    Ok(SmtOutcome::Unsat { .. }) => OracleOutcome::Exhausted {
                        searched_note: String::from("daoli-smt returned UNSAT for linear margin query"),
                    },
                    Ok(SmtOutcome::OutsideWall(res)) => OracleOutcome::BudgetExceeded {
                        reason: res.reason,
                    },
                    Err(e) => OracleOutcome::BudgetExceeded {
                        reason: e.code().to_string(),
                    },
                }
            }

            OracleQuery::MonotoneScaleContradiction {
                min_state,
                max_state,
            } => {
                let mut sorts = BTreeMap::new();
                sorts.insert(String::from("x"), Sort::Real);
                sorts.insert(String::from("y"), Sort::Real);
                sorts.insert(String::from("x_ding"), Sort::Bool);
                sorts.insert(String::from("y_bei"), Sort::Bool);

                let x = SmtExpr::Var(String::from("x"));
                let y = SmtExpr::Var(String::from("y"));
                let x_ding = SmtExpr::Var(String::from("x_ding"));
                let y_bei = SmtExpr::Var(String::from("y_bei"));

                let mut conjs = vec![
                    SmtExpr::Le(Box::new(x.clone()), Box::new(y.clone())),
                    SmtExpr::Or(vec![x_ding.clone(), y_bei.clone()]),
                ];
                if let Some(lo) = min_state {
                    conjs.push(SmtExpr::Ge(
                        Box::new(x.clone()),
                        Box::new(SmtExpr::RatLit(exact_to_smt_rat(*lo))),
                    ));
                }
                if let Some(hi) = max_state {
                    conjs.push(SmtExpr::Le(
                        Box::new(y),
                        Box::new(SmtExpr::RatLit(exact_to_smt_rat(*hi))),
                    ));
                }

                match solve_smt(&SmtExpr::And(conjs), &sorts, &mut self.budget) {
                    Ok(SmtOutcome::Sat(model)) => {
                        let (Some(xr), Some(yr)) = (model.rats.get("x"), model.rats.get("y"))
                        else {
                            return OracleOutcome::Exhausted {
                                searched_note: String::from("SMT model omitted `x` or `y`"),
                            };
                        };
                        let x_val = match smt_to_exact_rat(xr) {
                            Ok(r) => r,
                            Err(reason) => return OracleOutcome::BudgetExceeded { reason },
                        };
                        let y_val = match smt_to_exact_rat(yr) {
                            Ok(r) => r,
                            Err(reason) => return OracleOutcome::BudgetExceeded { reason },
                        };
                        let xd = model.bools.get("x_ding").copied().unwrap_or(false);
                        let yb = model.bools.get("y_bei").copied().unwrap_or(false);
                        let (xv, yv) = if xd && yb {
                            (GradableVerdict::Ding, GradableVerdict::Bei)
                        } else if xd {
                            (GradableVerdict::Ding, GradableVerdict::Que)
                        } else {
                            (GradableVerdict::Que, GradableVerdict::Bei)
                        };
                        OracleOutcome::Candidate(OracleCandidate::MonotoneScaleContradiction {
                            step_index: 0,
                            x: x_val,
                            x_verdict: xv,
                            y: y_val,
                            y_verdict: yv,
                        })
                    }
                    Ok(SmtOutcome::Unsat { .. }) => OracleOutcome::Exhausted {
                        searched_note: String::from("daoli-smt returned UNSAT for monotone query"),
                    },
                    Ok(SmtOutcome::OutsideWall(res)) => OracleOutcome::BudgetExceeded {
                        reason: res.reason,
                    },
                    Err(e) => OracleOutcome::BudgetExceeded {
                        reason: e.code().to_string(),
                    },
                }
            }

            _ => OracleOutcome::Exhausted {
                searched_note: format!(
                    "daoli-smt QF_LRA oracle does not handle `{}`",
                    query.as_slug()
                ),
            },
        }
    }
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
    let mut smt = DaoliSmtOracle::new();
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
