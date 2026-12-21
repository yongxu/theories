//! CLI runner for the bounded finite-carrier counterexample synthesizer.
//!
//! Usage:
//!   wen_counterexample --family <name|all> [--max-n <N>] [--max-aux <M>] [--emit-gwen] [--emit-lean]

use std::process;

use daoli_wen_skin::classical::general::{
    synthesize, CounterexampleFamily, SearchBounds, WitnessPayload, ALL_FAMILIES,
};

fn usage() -> ! {
    eprintln!(
        "Usage: wen_counterexample --family <name|all> [--max-n <N>] [--max-aux <M>] [--emit-gwen] [--emit-lean]\n\
         Families: non-symmetric-monoid-orbit, leaky-carrier-expansion, \
         prefix-split-monitor-failure, non-commuting-generators, broken-discrete-noether, all"
    );
    process::exit(2);
}

fn format_witness_summary(w: &WitnessPayload) -> String {
    match w {
        WitnessPayload::NonSymmetricMonoidOrbit(v) => format!(
            "n={}, f={:?}, src={}, dst={}, steps={}, collision=({}, {})",
            v.carrier_size, v.step_fn, v.src, v.dst, v.forward_steps, v.collision_a, v.collision_b
        ),
        WitnessPayload::LeakyCarrierExpansion(v) => format!(
            "old={}, new={}, step={:?}, pred={:?}, leak={}->{}->{}",
            v.old_size, v.new_size, v.step_fn, v.pred, v.leak_src, v.bad_new, v.back_dst
        ),
        WitnessPayload::PrefixSplitMonitorFailure(v) => format!(
            "len={}, alpha={}, prefix_len={}, t1={:?}, t2={:?}",
            v.trace_len, v.alphabet_size, v.prefix_len, v.t1, v.t2
        ),
        WitnessPayload::NonCommutingGeneratorsBreakConservation(v) => format!(
            "n={}, f={:?}, g={:?}, obs={:?}, non_comm_x={}, break_x={}, obs_non_comm_x={}",
            v.carrier_size, v.gen_f, v.gen_g, v.obs, v.non_comm_x, v.break_x, v.obs_non_comm_x
        ),
        WitnessPayload::BrokenDiscreteNoether(v) => format!(
            "order={}, period={}, shift={}, d1={:?}, d2={:?}, sym_break_t={}",
            v.group_order, v.period, v.shift, v.d1, v.d2, v.sym_break_t
        ),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }

    let mut family_arg: Option<String> = None;
    let mut max_n: usize = 4;
    let mut max_aux: usize = 0;
    let mut emit_gwen_flag = false;
    let mut emit_lean_flag = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--family" => {
                let val = args.get(i + 1).cloned().unwrap_or_else(|| usage());
                family_arg = Some(val);
                i += 2;
            }
            "--max-n" => {
                let val = args.get(i + 1).unwrap_or_else(|| usage());
                max_n = val.parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--max-aux" => {
                let val = args.get(i + 1).unwrap_or_else(|| usage());
                max_aux = val.parse().unwrap_or_else(|_| usage());
                i += 2;
            }
            "--emit-gwen" => {
                emit_gwen_flag = true;
                i += 1;
            }
            "--emit-lean" => {
                emit_lean_flag = true;
                i += 1;
            }
            "--help" | "-h" => usage(),
            _ => {
                eprintln!("Unknown option: {}", args[i]);
                usage();
            }
        }
    }

    let target = family_arg.as_deref().unwrap_or_else(|| usage());
    let families: Vec<CounterexampleFamily> = if target == "all" {
        ALL_FAMILIES.to_vec()
    } else {
        match CounterexampleFamily::parse_slug(target) {
            Some(f) => vec![f],
            None => {
                eprintln!("Unknown family: {target}");
                usage();
            }
        }
    };

    let bounds = SearchBounds::with_aux(max_n, max_aux);
    let mut any_missing = false;

    for family in families {
        match synthesize(family, bounds) {
            Some(ce) => {
                println!(
                    "[FOUND] {} | minimal_n={} | rejected={:?} | checked={} | {}",
                    family.as_slug(),
                    ce.minimal_n,
                    ce.rejected_sizes,
                    ce.candidates_checked,
                    format_witness_summary(&ce.witness)
                );
                if emit_gwen_flag {
                    println!("--- BEGIN GWEN {} ---", family.as_slug());
                    print!("{}", ce.gwen_source);
                    println!("--- END GWEN {} ---", family.as_slug());
                }
                if emit_lean_flag {
                    println!("--- BEGIN LEAN {} ---", family.as_slug());
                    print!("{}", ce.lean_source);
                    println!("--- END LEAN {} ---", family.as_slug());
                }
            }
            None => {
                any_missing = true;
                println!(
                    "[NONE] {} | no counterexample within max_n={}",
                    family.as_slug(),
                    max_n
                );
            }
        }
    }

    if any_missing {
        process::exit(1);
    }
}
