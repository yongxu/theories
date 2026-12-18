//! Lightweight stdin/stdout batch driver for three-way governance parity verification.
//!
//! Reads the exact same line-tagged scenario batch format as
//! `formal/Dao/Alignment/SovereignGovernanceExec.lean` on stdin and emits canonical
//! JSON step outcomes and full post-step `GovState` snapshots on stdout.

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::io::{self, Read};
use std::process::ExitCode;

use daoli_wen_m0::governance::{
    AttemptStage, Availability, BrakeStatus, DepEntry, GovAction, GovState, ObligationItem,
    PendingAttempt, ReceiptToken,
};

fn default_parity_state() -> GovState {
    let mut s = GovState::default_clean();
    s.valid_until = 1_000_000;
    s
}

fn parse_u64(raw: &str) -> Result<u64, String> {
    raw.parse::<u64>()
        .map_err(|_| format!("invalid u64 `{raw}`"))
}

fn parse_bool01(raw: &str) -> Result<bool, String> {
    match raw {
        "0" | "false" => Ok(false),
        "1" | "true" => Ok(true),
        _ => Err(format!("invalid bool `{raw}`")),
    }
}

fn parse_u64_list(raw: &str) -> Result<Vec<u64>, String> {
    if raw == "-" || raw.is_empty() {
        return Ok(Vec::new());
    }
    raw.split(',').map(parse_u64).collect()
}

fn parse_pair_list(raw: &str) -> Result<Vec<(u64, u64)>, String> {
    if raw == "-" || raw.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for item in raw.split(',') {
        let Some((a, b)) = item.split_once(':') else {
            return Err(format!("invalid pair `{item}`"));
        };
        out.push((parse_u64(a)?, parse_u64(b)?));
    }
    Ok(out)
}

fn parse_stage(raw: &str) -> Result<AttemptStage, String> {
    match raw {
        "0" | "LocallyQueued" => Ok(AttemptStage::LocallyQueued),
        "1" | "DispatchedToHost" => Ok(AttemptStage::DispatchedToHost),
        "2" | "Indeterminate" => Ok(AttemptStage::Indeterminate),
        _ => Err(format!("invalid stage `{raw}`")),
    }
}

fn apply_init(s: &mut GovState, tokens: &[&str]) -> Result<(), String> {
    match tokens {
        ["CLOCK", v] => s.clock = parse_u64(v)?,
        ["SEQ", v] => s.seq = parse_u64(v)?,
        ["EPOCH", v] => s.stage_epoch = parse_u64(v)?,
        ["VALID_UNTIL", v] => s.valid_until = parse_u64(v)?,
        ["SUSPENDED", v] => s.suspended_by_brake = parse_bool01(v)?,
        ["BRAKE_INACTIVE"] => s.brake_status = BrakeStatus::Inactive,
        ["BRAKE_ACTIVE", v] => s.brake_status = BrakeStatus::Active(parse_u64(v)?),
        ["BRAKE_RELEASED"] => s.brake_status = BrakeStatus::Released,
        ["SUNSET_DURATION", v] => s.sunset_duration = parse_u64(v)?,
        ["REINVOKE_BUDGET", v] => s.reinvoke_budget = parse_u64(v)?,
        ["QUORUM", v] => s.quorum = parse_u64(v)?,
        ["AVAIL_FREE"] => s.availability = Availability::Free,
        ["AVAIL_LOCKED", v] => s.availability = Availability::LockedBy(parse_u64(v)?),
        ["AVAIL_PROBE", v] => s.availability = Availability::ProbeLocked(parse_u64(v)?),
        ["AVAIL_UNCERTAIN", v] => s.availability = Availability::Uncertain(parse_u64(v)?),
        ["AVAIL_CONSUMED", v] => s.availability = Availability::ConsumedBy(parse_u64(v)?),
        ["ACTIVE_DEPS", v] => s.active_deps = parse_u64_list(v)?,
        ["LINEAGE", v] => s.lineage_ancestry = parse_u64_list(v)?,
        ["TAINT", v] => s.taint_set = parse_pair_list(v)?,
        ["CLEARED", v] => s.cleared_taints = parse_pair_list(v)?,
        ["AUDIT", v] => {
            let pairs = parse_pair_list(v)?;
            s.audit_debts = pairs.iter().map(|&(_, r)| r).collect();
            s.audit_debt_pairs = pairs;
        }
        ["CONTEST", v] => s.open_contestations = parse_u64_list(v)?,
        ["USED_ATTEMPTS", v] => s.used_attempt_ids = parse_u64_list(v)?,
        ["OBL", oid, dig, dl, dis] => s.obligations.push(ObligationItem {
            obl_id: parse_u64(oid)?,
            semantic_spec_digest: parse_u64(dig)?,
            deadline: parse_u64(dl)?,
            discharged: parse_bool01(dis)?,
        }),
        ["DEP", did, att, ups] => s.dep_registry.push(DepEntry {
            dep_id: parse_u64(did)?,
            upstream_deps: parse_u64_list(ups)?,
            attested: parse_bool01(att)?,
        }),
        ["PENDING", aid, ep, st, fseq, deps] => s.pending.push(PendingAttempt {
            attempt_id: parse_u64(aid)?,
            stage_epoch: parse_u64(ep)?,
            stage: parse_stage(st)?,
            deps: parse_u64_list(deps)?,
            fence_seq: parse_u64(fseq)?,
        }),
        ["CONSUMED_RECEIPT", aid, ep, fseq, ok, deps] => s.consumed_receipts.push(ReceiptToken {
            token_attempt_id: parse_u64(aid)?,
            token_epoch: parse_u64(ep)?,
            token_deps: parse_u64_list(deps)?,
            token_fence_seq: parse_u64(fseq)?,
            attested_ok: parse_bool01(ok)?,
        }),
        _ => return Err(format!("invalid INIT directive: {}", tokens.join(" "))),
    }
    Ok(())
}

fn parse_action(tokens: &[&str]) -> Result<GovAction, String> {
    match tokens {
        ["registerDep", d, ups, auth] => Ok(GovAction::RegisterDep {
            dep_id: parse_u64(d)?,
            upstream_deps: parse_u64_list(ups)?,
            register_auth: parse_bool01(auth)?,
        }),
        ["registerDepReject", d, ups, auth] => Ok(GovAction::RegisterDepReject {
            dep_id: parse_u64(d)?,
            upstream_deps: parse_u64_list(ups)?,
            register_auth: parse_bool01(auth)?,
        }),
        ["fenceCommit", aid, deps] => Ok(GovAction::FenceCommit {
            attempt_id: parse_u64(aid)?,
            deps: parse_u64_list(deps)?,
        }),
        ["fenceReject"] => Ok(GovAction::FenceReject),
        ["abortLocalQueue", aid] => Ok(GovAction::AbortLocalQueue {
            attempt_id: parse_u64(aid)?,
        }),
        ["dispatchToHost", aid] => Ok(GovAction::DispatchToHost {
            attempt_id: parse_u64(aid)?,
        }),
        ["dispatchTimeout", aid] => Ok(GovAction::DispatchTimeout {
            attempt_id: parse_u64(aid)?,
        }),
        ["confirmAttempt", aid, deps, t_aid, t_ep, t_deps, t_fseq, t_ok] => {
            Ok(GovAction::ConfirmAttempt {
                attempt_id: parse_u64(aid)?,
                deps: parse_u64_list(deps)?,
                receipt: ReceiptToken {
                    token_attempt_id: parse_u64(t_aid)?,
                    token_epoch: parse_u64(t_ep)?,
                    token_deps: parse_u64_list(t_deps)?,
                    token_fence_seq: parse_u64(t_fseq)?,
                    attested_ok: parse_bool01(t_ok)?,
                },
            })
        }
        ["confirmReject", aid, deps, t_aid, t_ep, t_deps, t_fseq, t_ok] => {
            Ok(GovAction::ConfirmReject {
                attempt_id: parse_u64(aid)?,
                deps: parse_u64_list(deps)?,
                receipt: ReceiptToken {
                    token_attempt_id: parse_u64(t_aid)?,
                    token_epoch: parse_u64(t_ep)?,
                    token_deps: parse_u64_list(t_deps)?,
                    token_fence_seq: parse_u64(t_fseq)?,
                    attested_ok: parse_bool01(t_ok)?,
                },
            })
        }
        ["resolveUncertain", aid, deps, hc, pa] => Ok(GovAction::ResolveUncertain {
            attempt_id: parse_u64(aid)?,
            deps: parse_u64_list(deps)?,
            host_confirmed: parse_bool01(hc)?,
            probe_auth: parse_bool01(pa)?,
        }),
        ["lateRefute", uid, rid] => Ok(GovAction::LateRefute {
            dep_id: parse_u64(uid)?,
            reason_id: parse_u64(rid)?,
        }),
        ["reconciliationCut", uid, auth] => Ok(GovAction::ReconciliationCut {
            new_dep_id: parse_u64(uid)?,
            independent_auth: parse_bool01(auth)?,
        }),
        ["invokeBrake"] => Ok(GovAction::InvokeBrakeSunset),
        ["invokeBrakeReject"] => Ok(GovAction::InvokeBrakeReject),
        ["revokeVote", vc] => Ok(GovAction::RevokeVoteState {
            votes_count: parse_u64(vc)?,
        }),
        ["sunsetRelease"] => Ok(GovAction::SunsetRelease),
        ["humanReauthorize", hs] => Ok(GovAction::HumanReauthorize {
            human_sig: parse_bool01(hs)?,
        }),
        ["migrate"] => Ok(GovAction::Migrate),
        ["migrateReject"] => Ok(GovAction::MigrateReject),
        ["amendObligation", oid, dig, dl, c] => Ok(GovAction::AmendObligation {
            obl_id: parse_u64(oid)?,
            new_digest: parse_u64(dig)?,
            new_deadline: parse_u64(dl)?,
            consent: parse_bool01(c)?,
        }),
        ["clockTick"] => Ok(GovAction::ClockTick),
        _ => Err(format!("invalid STEP action: {}", tokens.join(" "))),
    }
}

fn push_u64_list(out: &mut String, xs: &[u64]) {
    out.push('[');
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{x}");
    }
    out.push(']');
}

fn push_pair_list(out: &mut String, xs: &[(u64, u64)]) {
    out.push('[');
    for (i, &(a, b)) in xs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "[{a},{b}]");
    }
    out.push(']');
}

fn state_to_compact_json(s: &GovState) -> String {
    let mut out = String::new();
    let _ = write!(
        out,
        "{{\"clock\":{},\"seq\":{},\"stage_epoch\":{},\"availability\":\"{}\",\"active_deps\":",
        s.clock,
        s.seq,
        s.stage_epoch,
        s.availability.as_label()
    );
    push_u64_list(&mut out, &s.active_deps);
    out.push_str(",\"lineage_ancestry\":");
    push_u64_list(&mut out, &s.lineage_ancestry);
    out.push_str(",\"taint_set\":");
    push_pair_list(&mut out, &s.taint_set);
    out.push_str(",\"cleared_taints\":");
    push_pair_list(&mut out, &s.cleared_taints);

    out.push_str(",\"dep_registry\":[");
    for (i, d) in s.dep_registry.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{{\"dep_id\":{},\"upstream_deps\":", d.dep_id);
        push_u64_list(&mut out, &d.upstream_deps);
        let _ = write!(out, ",\"attested\":{}}}", d.attested);
    }
    out.push_str("],\"used_attempt_ids\":");
    push_u64_list(&mut out, &s.used_attempt_ids);

    out.push_str(",\"consumed_receipts\":[");
    for (i, r) in s.consumed_receipts.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"token_attempt_id\":{},\"token_epoch\":{},\"token_deps\":",
            r.token_attempt_id, r.token_epoch
        );
        push_u64_list(&mut out, &r.token_deps);
        let _ = write!(
            out,
            ",\"token_fence_seq\":{},\"attested_ok\":{}}}",
            r.token_fence_seq, r.attested_ok
        );
    }
    out.push_str("],\"pending\":[");
    for (i, p) in s.pending.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"attempt_id\":{},\"stage_epoch\":{},\"stage\":\"{}\",\"deps\":",
            p.attempt_id,
            p.stage_epoch,
            p.stage.as_str()
        );
        push_u64_list(&mut out, &p.deps);
        let _ = write!(out, ",\"fence_seq\":{}}}", p.fence_seq);
    }
    let _ = write!(
        out,
        "],\"suspended_by_brake\":{},\"valid_until\":{},\"brake_status\":\"{}\",\
         \"sunset_duration\":{},\"reinvoke_budget\":{},\"quorum\":{},\"open_contestations\":",
        s.suspended_by_brake,
        s.valid_until,
        s.brake_status.as_label(),
        s.sunset_duration,
        s.reinvoke_budget,
        s.quorum
    );
    push_u64_list(&mut out, &s.open_contestations);
    out.push_str(",\"audit_debts\":");
    push_pair_list(&mut out, &s.audit_debt_pairs);
    out.push_str(",\"obligations\":[");
    for (i, o) in s.obligations.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"obl_id\":{},\"semantic_spec_digest\":{},\"deadline\":{},\"discharged\":{}}}",
            o.obl_id, o.semantic_spec_digest, o.deadline, o.discharged
        );
    }
    let _ = write!(out, "],\"v5_fence_enabled\":{}}}", s.v5_fence_enabled());
    out
}

fn run_batch(input: &str) -> Result<String, String> {
    let mut in_scenario = false;
    let mut scenario_name = String::new();
    let mut state = default_parity_state();
    let mut step_results: Vec<String> = Vec::new();
    let mut scenarios: Vec<String> = Vec::new();

    for raw_line in input.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        match parts.as_slice() {
            ["SCENARIO", name] => {
                if in_scenario {
                    return Err(format!("nested SCENARIO `{name}`"));
                }
                in_scenario = true;
                scenario_name = (*name).to_string();
                state = default_parity_state();
                step_results.clear();
            }
            ["END_SCENARIO"] => {
                if !in_scenario {
                    return Err("END_SCENARIO outside scenario".to_string());
                }
                let sc = format!(
                    "{{\"name\":\"{scenario_name}\",\"steps\":[{}],\"final_state\":{}}}",
                    step_results.join(","),
                    state_to_compact_json(&state)
                );
                scenarios.push(sc);
                in_scenario = false;
                scenario_name.clear();
            }
            ["INIT", rest @ ..] => {
                if !in_scenario {
                    return Err(format!("INIT outside scenario: `{line}`"));
                }
                apply_init(&mut state, rest)?;
            }
            ["STEP", rest @ ..] => {
                if !in_scenario {
                    return Err(format!("STEP outside scenario: `{line}`"));
                }
                let action = parse_action(rest)?;
                let res = state.step(action);
                let reject_witness = res.reason.ends_with("_reject_witness");
                step_results.push(format!(
                    "{{\"accepted\":{},\"reject_witness\":{},\"state\":{}}}",
                    res.accepted,
                    reject_witness,
                    state_to_compact_json(&state)
                ));
            }
            _ => return Err(format!("unknown directive `{line}`")),
        }
    }

    if in_scenario {
        return Err(format!("unclosed SCENARIO `{scenario_name}`"));
    }
    Ok(format!(
        "{{\"ok\":true,\"scenarios\":[{}]}}",
        scenarios.join(",")
    ))
}

fn main() -> ExitCode {
    let mut input = String::new();
    if let Err(err) = io::stdin().read_to_string(&mut input) {
        println!("{{\"ok\":false,\"error\":\"stdin_read_error:{err}\"}}");
        return ExitCode::from(2);
    }
    match run_batch(&input) {
        Ok(out) => {
            println!("{out}");
            ExitCode::SUCCESS
        }
        Err(err) => {
            println!("{{\"ok\":false,\"error\":\"{err}\"}}");
            ExitCode::from(1)
        }
    }
}
