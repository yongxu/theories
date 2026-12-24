use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use daoli_wen_m0::{
    discover_operator, parse_cover_check_json, parse_genesis_env_json, parse_gov_action_json,
    CoverChartOp, CoverPatch, CoverSite, GenesisOutcome, MacroSymbol, OperatorLibrary,
    ScopedCharts, StreamVerdict, TransitionEnv,
};

use super::cli_parse::{
    json_str, load_workspace_manifest, read_path_or_stdin, write_workspace_manifest,
};

pub(crate) fn cmd_workspace_gov_status(rest: &[String]) -> i32 {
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
        let active_json: Vec<String> = g.active_deps.iter().map(|d| d.to_string()).collect();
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

pub(crate) fn cmd_workspace_gov_step(rest: &[String]) -> i32 {
    if rest.is_empty() {
        eprintln!(
            "error: workspace gov-step expects <ws.json> --action-json <path.json|-> [--json]\n\
             limits: valid_until is never renewed, and workspace init sets no practical limit; votes, \
             signatures and consent are taken on the caller's word; no proved action opens or closes a \
             contestation; no action discharges an obligation; an amendment overwrites the old \
             terms"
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
    let outside_proof = action.is_outside_proof();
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
            "{{\"schema\":\"m0-gov-step/v1\",\"accepted\":{},\"reason\":{},\"v5_fence_enabled\":{},\"suspended_by_brake\":{},\"clock\":{},\"seq\":{},\"stage_epoch\":{},\"brake_status\":{},\"availability\":{},\"outside_lean_proof\":{outside_proof}}}",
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
        println!("outside_lean_proof={outside_proof}");
    }
    if step_res.accepted {
        0
    } else {
        2
    }
}

pub(crate) fn cmd_cover_check(args: &[String]) -> i32 {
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

pub(crate) fn cmd_genesis_probe(args: &[String]) -> i32 {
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
    let outcome = match discover_operator(
        &env,
        &mut lib,
        &spec.init_a,
        &spec.init_b,
        &spec.prior_incidents,
        spec.max_depth,
        spec.k_reuse,
    ) {
        Ok(outcome) => outcome,
        Err(e) => {
            eprintln!("error: genesis-probe stopped without an answer: {e:?}");
            return 1;
        }
    };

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
