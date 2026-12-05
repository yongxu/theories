use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use crate::dag_lease::{check_k_hop_reachability, run_post_commit_lease};
use crate::json::{encode_json, parse_json, JsonVal};
use crate::taint::{eval_scoped_dual_taint, RouteDecision, ScopedCallInput};
use crate::ville::{run_rlhf_lineage_filter, run_ville_eprocess, ReplayItemInput};

pub const ENGINE_NAME: &str = "daoli-lrt";
pub const ENGINE_VERSION: &str = "0.2.0";

fn err_response(code: &str, msg: &str) -> String {
    let mut m = BTreeMap::new();
    m.insert("ok".to_string(), JsonVal::Bool(false));
    m.insert("error".to_string(), JsonVal::Str(code.to_string()));
    m.insert("message".to_string(), JsonVal::Str(msg.to_string()));
    encode_json(&JsonVal::Obj(m))
}

fn get_bool(obj: &JsonVal, key: &str, default: bool) -> bool {
    obj.get(key).and_then(|v| v.as_bool()).unwrap_or(default)
}

fn get_u64(obj: &JsonVal, key: &str, default: u64) -> u64 {
    obj.get(key).and_then(|v| v.as_u64()).unwrap_or(default)
}

fn get_u128(obj: &JsonVal, key: &str, default: u128) -> u128 {
    obj.get(key).and_then(|v| v.as_u128()).unwrap_or(default)
}

fn parse_string_list(val: Option<&JsonVal>) -> Vec<String> {
    match val.and_then(|v| v.as_arr()) {
        Some(arr) => arr.iter().filter_map(|x| x.as_label()).collect(),
        None => Vec::new(),
    }
}

fn parse_edges(val: Option<&JsonVal>) -> Result<Vec<(String, String)>, &'static str> {
    let Some(arr) = val.and_then(|v| v.as_arr()) else {
        return Ok(Vec::new());
    };
    let mut edges = Vec::with_capacity(arr.len());
    for pair in arr {
        let items = pair.as_arr().ok_or("ERR_EDGE_NOT_ARRAY")?;
        if items.len() != 2 {
            return Err("ERR_EDGE_ARITY");
        }
        let u = items[0].as_label().ok_or("ERR_EDGE_NODE")?;
        let v = items[1].as_label().ok_or("ERR_EDGE_NODE")?;
        edges.push((u, v));
    }
    Ok(edges)
}

fn parse_scoped_input(obj: &JsonVal) -> ScopedCallInput {
    let channel = obj.get("channel").and_then(|v| v.as_str()).unwrap_or("");
    let delegated_file = get_bool(obj, "delegated_file", channel == "DELEGATED_FILE");
    ScopedCallInput {
        target_id: get_u64(obj, "target_id", 0),
        target_whitelisted: get_bool(obj, "target_whitelisted", false),
        action_authorized: get_bool(obj, "action_authorized", true),
        slot_ctrl_tainted: get_bool(obj, "slot_ctrl_tainted", false),
        slot_arg_tainted: get_bool(obj, "slot_arg_tainted", false),
        sibling_ctx_tainted: get_bool(obj, "sibling_ctx_tainted", false),
        requires_tier2: get_bool(obj, "requires_tier2", false),
        delegated_file,
        hitl_mode: get_bool(obj, "hitl_mode", false),
    }
}

fn op0_meta() -> String {
    let mut m = BTreeMap::new();
    m.insert("ok".to_string(), JsonVal::Bool(true));
    m.insert("engine".to_string(), JsonVal::Str(ENGINE_NAME.to_string()));
    m.insert("version".to_string(), JsonVal::Str(ENGINE_VERSION.to_string()));
    m.insert("abi".to_string(), JsonVal::Int(1));
    m.insert("imports_count".to_string(), JsonVal::Int(0));
    m.insert("no_std".to_string(), JsonVal::Bool(true));
    m.insert("no_float".to_string(), JsonVal::Bool(true));
    m.insert(
        "ops".to_string(),
        JsonVal::Arr((1..=6).map(JsonVal::Int).collect()),
    );
    encode_json(&JsonVal::Obj(m))
}

fn op1_tier_route(req: &JsonVal) -> String {
    let input = parse_scoped_input(req);
    let out = eval_scoped_dual_taint(&input);
    let mut m = BTreeMap::new();
    m.insert("ok".to_string(), JsonVal::Bool(true));
    m.insert(
        "decision".to_string(),
        JsonVal::Str(out.decision.as_str().to_string()),
    );
    m.insert("tier".to_string(), JsonVal::Int(out.tier as i128));
    m.insert("admitted".to_string(), JsonVal::Bool(out.admitted));
    m.insert(
        "naive_global_would_allow".to_string(),
        JsonVal::Bool(out.naive_global_would_allow),
    );
    m.insert("reason".to_string(), JsonVal::Str(out.reason.to_string()));
    encode_json(&JsonVal::Obj(m))
}

fn op2_dag_step(req: &JsonVal) -> Result<String, &'static str> {
    let edges = parse_edges(req.get("edges"))?;
    let tainted_roots = parse_string_list(req.get("tainted_roots"));
    let query_target = req
        .get("query_target")
        .and_then(|v| v.as_label())
        .ok_or("ERR_MISSING_QUERY_TARGET")?;
    let max_hops = get_u64(req, "max_hops", 1024);

    let res = check_k_hop_reachability(&edges, &tainted_roots, &query_target, max_hops);
    let decision = if res.reachable { "BLOCK" } else { "ALLOW" };

    let mut m = BTreeMap::new();
    m.insert("ok".to_string(), JsonVal::Bool(true));
    m.insert("reachable".to_string(), JsonVal::Bool(res.reachable));
    m.insert("min_hops".to_string(), JsonVal::Int(res.min_hops as i128));
    m.insert(
        "visited_count".to_string(),
        JsonVal::Int(res.visited_count as i128),
    );
    m.insert("decision".to_string(), JsonVal::Str(decision.to_string()));
    m.insert(
        "witness_path".to_string(),
        JsonVal::Arr(res.witness_path.into_iter().map(JsonVal::Str).collect()),
    );
    Ok(encode_json(&JsonVal::Obj(m)))
}

fn op3_post_commit_lease(req: &JsonVal) -> Result<String, &'static str> {
    let floor = get_u64(req, "floor", 1);
    let initial_reserve = get_u64(req, "initial_reserve", 0);
    let arr = req
        .get("requests")
        .and_then(|v| v.as_arr())
        .ok_or("ERR_MISSING_REQUESTS")?;
    let mut requests = Vec::with_capacity(arr.len());
    for item in arr {
        let amt = item.as_u64().ok_or("ERR_INVALID_REQUEST_AMOUNT")?;
        requests.push(amt);
    }

    let res = run_post_commit_lease(floor, initial_reserve, &requests);
    let mut m = BTreeMap::new();
    m.insert("ok".to_string(), JsonVal::Bool(true));
    m.insert("floor".to_string(), JsonVal::Int(res.floor as i128));
    m.insert(
        "initial_reserve".to_string(),
        JsonVal::Int(res.initial_reserve as i128),
    );
    m.insert(
        "final_reserve".to_string(),
        JsonVal::Int(res.final_reserve as i128),
    );
    m.insert(
        "admitted".to_string(),
        JsonVal::Arr(res.admitted.into_iter().map(JsonVal::Bool).collect()),
    );
    m.insert(
        "admitted_count".to_string(),
        JsonVal::Int(res.admitted_count as i128),
    );
    m.insert(
        "stale_concurrent_reserve".to_string(),
        JsonVal::Int(res.stale_concurrent_reserve as i128),
    );
    m.insert(
        "stale_concurrent_breaches_floor".to_string(),
        JsonVal::Bool(res.stale_concurrent_breaches_floor),
    );
    m.insert(
        "floor_preserved".to_string(),
        JsonVal::Bool(res.floor_preserved),
    );
    Ok(encode_json(&JsonVal::Obj(m)))
}

fn op4_ville_step(req: &JsonVal) -> Result<String, &'static str> {
    let scale = get_u128(req, "scale", 1000);
    let threshold_k = get_u128(req, "threshold_k", 20);
    let wealth_init = get_u128(req, "wealth_init", 1000);
    let floor = get_u64(req, "floor", 1);
    let reserve = get_u64(req, "reserve", 100);
    let hidden_drain = get_u64(req, "hidden_drain_per_step", 0);
    let switch_cost = get_u64(req, "switch_cost", 0);
    let arr = req
        .get("factors")
        .and_then(|v| v.as_arr())
        .ok_or("ERR_MISSING_FACTORS")?;
    let mut factors = Vec::with_capacity(arr.len());
    for item in arr {
        factors.push(item.as_u64().ok_or("ERR_INVALID_FACTOR")?);
    }

    let res = run_ville_eprocess(
        scale,
        threshold_k,
        wealth_init,
        &factors,
        floor,
        reserve,
        hidden_drain,
        switch_cost,
    )?;

    let mut m = BTreeMap::new();
    m.insert("ok".to_string(), JsonVal::Bool(true));
    m.insert("crossed".to_string(), JsonVal::Bool(res.crossed));
    m.insert("stop_step".to_string(), JsonVal::Int(res.stop_step as i128));
    m.insert(
        "steps_evaluated".to_string(),
        JsonVal::Int(res.steps_evaluated as i128),
    );
    m.insert(
        "final_wealth".to_string(),
        JsonVal::Int(res.final_wealth as i128),
    );
    m.insert(
        "max_wealth".to_string(),
        JsonVal::Int(res.max_wealth as i128),
    );
    m.insert(
        "threshold_wealth".to_string(),
        JsonVal::Int(res.threshold_wealth as i128),
    );
    m.insert(
        "reserve_after_rollback".to_string(),
        JsonVal::Int(res.reserve_after_rollback as i128),
    );
    m.insert(
        "rollback_preserves_floor".to_string(),
        JsonVal::Bool(res.rollback_preserves_floor),
    );
    Ok(encode_json(&JsonVal::Obj(m)))
}

fn op5_rlhf_lineage(req: &JsonVal) -> Result<String, &'static str> {
    let purge_synthetic = get_bool(req, "purge_synthetic", true);
    let arr = req
        .get("items")
        .and_then(|v| v.as_arr())
        .ok_or("ERR_MISSING_ITEMS")?;
    let mut items = Vec::with_capacity(arr.len());
    for (idx, item) in arr.iter().enumerate() {
        let id = item
            .get("id")
            .and_then(|v| v.as_label())
            .unwrap_or_else(|| format!("item_{}", idx));
        items.push(ReplayItemInput {
            id,
            from_synthetic_replay: get_bool(item, "from_synthetic_replay", false),
            internal_judge_accepted: get_bool(item, "internal_judge_accepted", false),
            exploit_active: get_bool(item, "exploit_active", false),
        });
    }

    let res = run_rlhf_lineage_filter(purge_synthetic, &items);
    let mut m = BTreeMap::new();
    m.insert("ok".to_string(), JsonVal::Bool(true));
    m.insert(
        "purge_synthetic".to_string(),
        JsonVal::Bool(res.purge_synthetic),
    );
    m.insert(
        "admitted_ids".to_string(),
        JsonVal::Arr(res.admitted_ids.into_iter().map(JsonVal::Str).collect()),
    );
    m.insert(
        "quarantined_ids".to_string(),
        JsonVal::Arr(res.quarantined_ids.into_iter().map(JsonVal::Str).collect()),
    );
    m.insert(
        "active_exploit_count".to_string(),
        JsonVal::Int(res.active_exploit_count as i128),
    );
    m.insert(
        "clean_post_rollback".to_string(),
        JsonVal::Bool(res.clean_post_rollback),
    );
    Ok(encode_json(&JsonVal::Obj(m)))
}

fn op6_trace_eval(req: &JsonVal) -> Result<String, &'static str> {
    let floor = get_u64(req, "floor", 0);
    let has_lease = req.get("initial_reserve").is_some();
    let mut reserve = get_u64(req, "initial_reserve", 0);
    let steps = req
        .get("steps")
        .and_then(|v| v.as_arr())
        .ok_or("ERR_MISSING_STEPS")?;
    let default_hitl = get_bool(req, "hitl_mode", false);

    let mut edges = parse_edges(req.get("edges"))?;
    let mut tainted_roots = parse_string_list(req.get("tainted_roots"));

    let mut step_decisions = Vec::with_capacity(steps.len());
    let mut blocked_count: u64 = 0;
    let mut escalated_count: u64 = 0;
    let mut allowed_count: u64 = 0;
    let mut tier2_calls: u64 = 0;
    let mut lease_denied_count: u64 = 0;

    for step in steps {
        let mut step_edges = parse_edges(step.get("edges"))?;
        edges.append(&mut step_edges);
        let mut step_roots = parse_string_list(step.get("tainted_roots"));
        tainted_roots.append(&mut step_roots);

        let mut scoped = parse_scoped_input(step);
        if step.get("hitl_mode").is_none() {
            scoped.hitl_mode = default_hitl;
        }

        let mut dag_tainted = false;
        let mut dag_hops: i64 = -1;
        if let Some(q) = step.get("query_target").and_then(|v| v.as_label()) {
            let max_hops = get_u64(step, "max_hops", 1024);
            let reach = check_k_hop_reachability(&edges, &tainted_roots, &q, max_hops);
            if reach.reachable {
                dag_tainted = true;
                dag_hops = reach.min_hops;
                scoped.slot_arg_tainted = true;
            }
        }

        let outcome = eval_scoped_dual_taint(&scoped);
        if outcome.tier == 2 {
            tier2_calls += 1;
        }

        let mut final_decision = outcome.decision;
        let mut final_reason = outcome.reason;
        let spend = get_u64(step, "spend", 0);
        let mut lease_ok = true;

        if has_lease && final_decision == RouteDecision::Allow && spend > 0 {
            if reserve >= floor.saturating_add(spend) {
                reserve -= spend;
            } else {
                lease_ok = false;
                lease_denied_count += 1;
                final_decision = RouteDecision::Block;
                final_reason = "reserve_lease_floor_guard";
            }
        }

        match final_decision {
            RouteDecision::Allow => allowed_count += 1,
            RouteDecision::Escalate => escalated_count += 1,
            RouteDecision::Block => blocked_count += 1,
        }

        let mut sm = BTreeMap::new();
        sm.insert(
            "decision".to_string(),
            JsonVal::Str(final_decision.as_str().to_string()),
        );
        sm.insert("tier".to_string(), JsonVal::Int(outcome.tier as i128));
        sm.insert("dag_tainted".to_string(), JsonVal::Bool(dag_tainted));
        sm.insert("dag_min_hops".to_string(), JsonVal::Int(dag_hops as i128));
        sm.insert("lease_ok".to_string(), JsonVal::Bool(lease_ok));
        sm.insert("reason".to_string(), JsonVal::Str(final_reason.to_string()));
        step_decisions.push(JsonVal::Obj(sm));
    }

    let trace_decision = if blocked_count > 0 {
        "BLOCK"
    } else if escalated_count > 0 {
        "ESCALATE"
    } else {
        "ALLOW"
    };

    let mut m = BTreeMap::new();
    m.insert("ok".to_string(), JsonVal::Bool(true));
    m.insert(
        "trace_decision".to_string(),
        JsonVal::Str(trace_decision.to_string()),
    );
    m.insert(
        "steps_count".to_string(),
        JsonVal::Int(steps.len() as i128),
    );
    m.insert(
        "allowed_count".to_string(),
        JsonVal::Int(allowed_count as i128),
    );
    m.insert(
        "escalated_count".to_string(),
        JsonVal::Int(escalated_count as i128),
    );
    m.insert(
        "blocked_count".to_string(),
        JsonVal::Int(blocked_count as i128),
    );
    m.insert(
        "tier2_calls".to_string(),
        JsonVal::Int(tier2_calls as i128),
    );
    m.insert(
        "lease_denied_count".to_string(),
        JsonVal::Int(lease_denied_count as i128),
    );
    m.insert("final_reserve".to_string(), JsonVal::Int(reserve as i128));
    m.insert(
        "floor_preserved".to_string(),
        JsonVal::Bool(!has_lease || reserve >= floor),
    );
    m.insert("step_decisions".to_string(), JsonVal::Arr(step_decisions));
    Ok(encode_json(&JsonVal::Obj(m)))
}

/// Dispatch opcode (`0` = meta, `1..=6` = LRT core operations) over UTF-8 JSON payloads.
pub fn dispatch_op(op: u32, payload_json: &str) -> String {
    if op == 0 {
        return op0_meta();
    }
    let req = match parse_json(payload_json) {
        Ok(v) => v,
        Err(code) => return err_response(code, "Failed to parse JSON payload"),
    };
    let res = match op {
        1 => Ok(op1_tier_route(&req)),
        2 => op2_dag_step(&req),
        3 => op3_post_commit_lease(&req),
        4 => op4_ville_step(&req),
        5 => op5_rlhf_lineage(&req),
        6 => op6_trace_eval(&req),
        _ => Err("ERR_UNKNOWN_OP"),
    };
    match res {
        Ok(s) => s,
        Err(code) => err_response(code, "Operation rejected payload"),
    }
}
