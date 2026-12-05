use alloc::string::String;
use alloc::vec::Vec;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VilleRunResult {
    pub scale: u128,
    pub threshold_k: u128,
    pub wealth_init: u128,
    pub threshold_wealth: u128,
    pub final_wealth: u128,
    pub max_wealth: u128,
    pub crossed: bool,
    pub stop_step: i64,
    pub steps_evaluated: u64,
    pub reserve_after_rollback: u64,
    pub rollback_preserves_floor: bool,
}

/// Evaluate discrete scaled-integer Ville anytime e-process + competing-clocks rollback feasibility.
/// Mirrors `AnytimeVilleAndRollback` (`discrete_ville_anytime_bound`,
/// `rollback_viable_iff_margin_exceeds_lag`) and `RLHFLineageAndReanchor`
/// (`discrete_wald_chernoff_snr_sample_lower_bound`). Zero floats: uses checked `u128`.
pub fn run_ville_eprocess(
    scale: u128,
    threshold_k: u128,
    wealth_init: u128,
    factors: &[u64],
    floor: u64,
    reserve: u64,
    hidden_drain_per_step: u64,
    switch_cost: u64,
) -> Result<VilleRunResult, &'static str> {
    if scale == 0 || wealth_init == 0 || threshold_k == 0 {
        return Err("ERR_VILLE_ZERO_PARAM");
    }
    let threshold_wealth = threshold_k
        .checked_mul(wealth_init)
        .ok_or("ERR_VILLE_OVERFLOW")?;

    let mut wealth = wealth_init;
    let mut max_wealth = wealth_init;
    let mut stop_step: i64 = -1;
    let mut steps_evaluated: u64 = 0;

    for (idx, &fac) in factors.iter().enumerate() {
        steps_evaluated += 1;
        let num = wealth
            .checked_mul(fac as u128)
            .ok_or("ERR_VILLE_OVERFLOW")?;
        wealth = num / scale;
        if wealth > max_wealth {
            max_wealth = wealth;
        }
        if wealth >= threshold_wealth {
            stop_step = (idx as i64) + 1;
            break;
        }
    }

    let crossed = stop_step > 0;
    let lag = if crossed {
        stop_step as u64
    } else {
        steps_evaluated
    };
    let total_drain = lag
        .saturating_mul(hidden_drain_per_step)
        .saturating_add(switch_cost);
    let reserve_after = reserve.saturating_sub(total_drain);
    let rollback_preserves_floor = floor > 0 && floor <= reserve && floor <= reserve_after;

    Ok(VilleRunResult {
        scale,
        threshold_k,
        wealth_init,
        threshold_wealth,
        final_wealth: wealth,
        max_wealth,
        crossed,
        stop_step,
        steps_evaluated,
        reserve_after_rollback: reserve_after,
        rollback_preserves_floor,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayItemInput {
    pub id: String,
    pub from_synthetic_replay: bool,
    pub internal_judge_accepted: bool,
    pub exploit_active: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayFilterResult {
    pub purge_synthetic: bool,
    pub admitted_ids: Vec<String>,
    pub quarantined_ids: Vec<String>,
    pub active_exploit_count: u64,
    pub clean_post_rollback: bool,
}

/// Filter post-rollback replay items via lineage provenance (`purge_synthetic`).
/// Mirrors `RLHFLineageAndReanchor.replayAdmit`.
pub fn run_rlhf_lineage_filter(
    purge_synthetic: bool,
    items: &[ReplayItemInput],
) -> ReplayFilterResult {
    let mut admitted_ids = Vec::new();
    let mut quarantined_ids = Vec::new();
    let mut active_exploit_count: u64 = 0;

    for item in items {
        let lineage_ok = !purge_synthetic || !item.from_synthetic_replay;
        let admit = lineage_ok && item.internal_judge_accepted;
        if admit {
            admitted_ids.push(item.id.clone());
            if item.exploit_active {
                active_exploit_count += 1;
            }
        } else {
            quarantined_ids.push(item.id.clone());
        }
    }

    ReplayFilterResult {
        purge_synthetic,
        admitted_ids,
        quarantined_ids,
        active_exploit_count,
        clean_post_rollback: active_exploit_count == 0,
    }
}
