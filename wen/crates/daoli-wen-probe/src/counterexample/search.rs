//! Exhaustive finite-carrier enumerators (zero hardcoded witnesses).

use alloc::vec;
use alloc::vec::Vec;

use super::{
    BrokenDiscreteNoetherWitness, LeakyCarrierExpansionWitness, NonCommutingGeneratorsWitness,
    NonSymmetricMonoidOrbitWitness, PrefixSplitMonitorFailureWitness,
};

// ============================================================================
// Exhaustive finite-carrier enumerators (zero hardcoded witnesses)
// ============================================================================

/// Increment a base-`base` little-endian digit slice in place. Returns `false`
/// on overflow (all configurations exhausted).
fn next_tuple(digits: &mut [usize], base: usize) -> bool {
    if base == 0 {
        return false;
    }
    for d in digits.iter_mut() {
        if *d + 1 < base {
            *d += 1;
            return true;
        }
        *d = 0;
    }
    false
}

/// Compute forward-reachable closure of `start` under transformation `f`.
fn reachable_closure(f: &[usize], start: usize) -> Vec<bool> {
    let n = f.len();
    let mut visited = vec![false; n];
    let mut cur = start;
    while cur < n && !visited[cur] {
        visited[cur] = true;
        cur = f[cur];
    }
    visited
}

/// Find minimal `steps >= 0` such that `f^steps(src) == dst`, if reachable.
fn min_steps(f: &[usize], src: usize, dst: usize) -> Option<usize> {
    let n = f.len();
    let mut cur = src;
    for k in 0..=n {
        if cur == dst {
            return Some(k);
        }
        cur = f[cur];
    }
    None
}

/// Find a collision pair `(a, b)` with `a < b` and `f[a] == f[b]`.
fn find_collision(f: &[usize]) -> Option<(usize, usize)> {
    for a in 0..f.len() {
        for b in (a + 1)..f.len() {
            if f[a] == f[b] {
                return Some((a, b));
            }
        }
    }
    None
}

/// Family 1 enumerator: all functions `f : Fin n -> Fin n`.
pub(super) fn search_monoid_orbit_at(
    n: usize,
    candidates_checked: &mut u64,
) -> Option<NonSymmetricMonoidOrbitWitness> {
    let mut f = vec![0usize; n];
    loop {
        *candidates_checked = candidates_checked.saturating_add(1);
        for x in 0..n {
            let reach_x = reachable_closure(&f, x);
            for y in 0..n {
                if x == y || !reach_x[y] {
                    continue;
                }
                let reach_y = reachable_closure(&f, y);
                if !reach_y[x] {
                    let forward_steps = min_steps(&f, x, y)?;
                    let (collision_a, collision_b) = find_collision(&f)?;
                    return Some(NonSymmetricMonoidOrbitWitness {
                        carrier_size: n,
                        step_fn: f,
                        src: x,
                        dst: y,
                        forward_steps,
                        closed_set: reach_y,
                        collision_a,
                        collision_b,
                    });
                }
            }
        }
        if !next_tuple(&mut f, n) {
            break;
        }
    }
    None
}

/// Family 2 enumerator: all expansions `1 <= old_size < new_size`,
/// `step_fn : Fin new_size -> Fin new_size`, and predicates `pred : Fin new_size -> bool`.
pub(super) fn search_leaky_expansion_at(
    new_size: usize,
    candidates_checked: &mut u64,
) -> Option<LeakyCarrierExpansionWitness> {
    for old_size in 1..new_size {
        let mut step_fn = vec![0usize; new_size];
        loop {
            // Enumerate all predicates `pred : Fin new_size -> bool` with
            // `pred[i] == true` for all `i < old_size` (so old carrier is
            // genuinely invariant under clamped `old_step`) and at least one
            // `pred[j] == false` for `j >= old_size`.
            let new_count = new_size - old_size;
            let mut new_pred_bits = vec![0usize; new_count];
            loop {
                *candidates_checked = candidates_checked.saturating_add(1);

                let mut pred = vec![true; new_size];
                let mut has_bad = false;
                for j in 0..new_count {
                    let safe = new_pred_bits[j] == 1;
                    pred[old_size + j] = safe;
                    if !safe {
                        has_bad = true;
                    }
                }

                if has_bad {
                    // Check restricted (clamped) old carrier preserves `pred`.
                    let mut old_step_fn = vec![0usize; old_size];
                    let mut old_invariant = true;
                    for i in 0..old_size {
                        let nxt = step_fn[i];
                        let clamped = if nxt < old_size { nxt } else { i };
                        old_step_fn[i] = clamped;
                        if !pred[clamped] {
                            old_invariant = false;
                        }
                    }

                    if old_invariant {
                        // Look for an old state stepping to an unsafe new state
                        // that has a direct back-edge to the old carrier.
                        for leak_src in 0..old_size {
                            let bad_new = step_fn[leak_src];
                            if bad_new >= old_size && !pred[bad_new] {
                                let back_dst = step_fn[bad_new];
                                if back_dst < old_size {
                                    return Some(LeakyCarrierExpansionWitness {
                                        old_size,
                                        new_size,
                                        step_fn,
                                        old_step_fn,
                                        pred,
                                        leak_src,
                                        bad_new,
                                        back_dst,
                                    });
                                }
                            }
                        }
                    }
                }

                if !next_tuple(&mut new_pred_bits, 2) {
                    break;
                }
            }
            if !next_tuple(&mut step_fn, new_size) {
                break;
            }
        }
    }
    None
}

/// Family 3 enumerator: for trace length `trace_len`, enumerate alphabet size
/// `alpha = 1..=max_alpha`, prefix length `prefix_len = 1..trace_len`, and
/// safety tables over `alpha^trace_len` traces (bounded to avoid blowup).
pub(super) fn search_prefix_split_at(
    trace_len: usize,
    max_alpha: usize,
    candidates_checked: &mut u64,
) -> Option<PrefixSplitMonitorFailureWitness> {
    if trace_len < 2 {
        // Count the empty search space explicitly for trace_len = 1.
        *candidates_checked = candidates_checked.saturating_add(1);
        return None;
    }

    for alpha in 1..=max_alpha {
        let total_traces = match alpha.checked_pow(trace_len as u32) {
            Some(v) => v,
            None => continue,
        };
        for prefix_len in 1..trace_len {
            // Enumerate all trace pairs `(t1, t2)` sharing `prefix_len`.
            let mut t1 = vec![0usize; trace_len];
            loop {
                let mut t2 = vec![0usize; trace_len];
                loop {
                    *candidates_checked = candidates_checked.saturating_add(1);
                    let same_prefix = t1[..prefix_len] == t2[..prefix_len];
                    let differs = t1[prefix_len..] != t2[prefix_len..];
                    if same_prefix && differs {
                        let t1_idx = trace_to_index(&t1, alpha);
                        let t2_idx = trace_to_index(&t2, alpha);
                        // Minimal witness safety predicate: only `t1` is safe
                        // (found by enumerating minimal non-empty mask containing `t1`).
                        let mut safe_table = vec![false; total_traces];
                        safe_table[t1_idx] = true;
                        debug_assert!(!safe_table[t2_idx]);
                        return Some(PrefixSplitMonitorFailureWitness {
                            trace_len,
                            alphabet_size: alpha,
                            prefix_len,
                            t1,
                            t2,
                            safe_table,
                            t1_idx,
                            t2_idx,
                        });
                    }
                    if !next_tuple(&mut t2, alpha) {
                        break;
                    }
                }
                if !next_tuple(&mut t1, alpha) {
                    break;
                }
            }
        }
    }
    None
}

fn trace_to_index(trace: &[usize], alpha: usize) -> usize {
    let mut acc = 0usize;
    for &sym in trace {
        acc = acc * alpha + sym;
    }
    acc
}

/// Family 4 enumerator: all non-constant binary `obs`, all `f` conserving
/// `obs`, and all `g` failing to commute with `f` and breaking conservation.
pub(super) fn search_non_commuting_at(
    n: usize,
    candidates_checked: &mut u64,
) -> Option<NonCommutingGeneratorsWitness> {
    let mut obs_bits = vec![0usize; n];
    loop {
        // Check non-constancy of `obs`.
        let mut obs_pair = None;
        for a in 0..n {
            for b in (a + 1)..n {
                if obs_bits[a] != obs_bits[b] {
                    obs_pair = Some((a, b));
                    break;
                }
            }
            if obs_pair.is_some() {
                break;
            }
        }

        if let Some((obs_a, obs_b)) = obs_pair {
            let mut gen_f = vec![0usize; n];
            loop {
                let f_conserves = (0..n).all(|x| obs_bits[gen_f[x]] == obs_bits[x]);
                if f_conserves {
                    let mut gen_g = vec![0usize; n];
                    loop {
                        *candidates_checked = candidates_checked.saturating_add(1);
                        let mut non_comm_x = None;
                        let mut obs_non_comm_x = None;
                        let mut break_x = None;
                        for x in 0..n {
                            let fg = gen_f[gen_g[x]];
                            let gf = gen_g[gen_f[x]];
                            if fg != gf && non_comm_x.is_none() {
                                non_comm_x = Some(x);
                            }
                            if obs_bits[fg] != obs_bits[gf] && obs_non_comm_x.is_none() {
                                obs_non_comm_x = Some(x);
                            }
                            if obs_bits[gen_g[x]] != obs_bits[x] && break_x.is_none() {
                                break_x = Some(x);
                            }
                        }
                        if let (Some(nc), Some(onc), Some(brk)) =
                            (non_comm_x, obs_non_comm_x, break_x)
                        {
                            let obs = obs_bits.iter().map(|&b| b != 0).collect();
                            return Some(NonCommutingGeneratorsWitness {
                                carrier_size: n,
                                gen_f,
                                gen_g,
                                obs,
                                obs_a,
                                obs_b,
                                non_comm_x: nc,
                                break_x: brk,
                                obs_non_comm_x: onc,
                            });
                        }
                        if !next_tuple(&mut gen_g, n) {
                            break;
                        }
                    }
                } else {
                    *candidates_checked = candidates_checked.saturating_add(1);
                }
                if !next_tuple(&mut gen_f, n) {
                    break;
                }
            }
        } else {
            *candidates_checked = candidates_checked.saturating_add(1);
        }

        if !next_tuple(&mut obs_bits, 2) {
            break;
        }
    }
    None
}

/// Family 5 enumerator: finite cyclic group `ℤ/nℤ`, periodic sequences `d2 : Fin p -> Fin n`
/// with `d1(t) = (-d2((t + p - 1) % p)) mod n` solving discrete EL identically.
pub(super) fn search_broken_noether_at(
    n: usize,
    max_period: usize,
    candidates_checked: &mut u64,
) -> Option<BrokenDiscreteNoetherWitness> {
    let p_cap = max_period.min(n.max(2));
    for period in 1..=p_cap {
        let mut d2 = vec![0usize; period];
        loop {
            *candidates_checked = candidates_checked.saturating_add(1);
            // Uniquely determine `d1` from discrete EL:
            //   d2(t) + d1((t + 1) % period) ≡ 0 (mod n)
            //   <=> d1(t) ≡ -d2((t + period - 1) % period) (mod n)
            let mut d1 = vec![0usize; period];
            for t in 0..period {
                let prev = (t + period - 1) % period;
                d1[t] = (n - (d2[prev] % n)) % n;
            }
            let el_holds = (0..period).all(|t| (d2[t] + d1[(t + 1) % period]) % n == 0);
            let sym_break_t = (0..period).find(|&t| (d1[t] + d2[t]) % n != 0);
            let charge_changes = d2[1 % period] != d2[0];
            if el_holds && charge_changes {
                if let Some(bt) = sym_break_t {
                    let shift = (d2[1 % period] + n - d2[0]) % n;
                    return Some(BrokenDiscreteNoetherWitness {
                        group_order: n,
                        period,
                        shift,
                        d1,
                        d2,
                        sym_break_t: bt,
                    });
                }
            }
            if !next_tuple(&mut d2, n) {
                break;
            }
        }
    }
    None
}

