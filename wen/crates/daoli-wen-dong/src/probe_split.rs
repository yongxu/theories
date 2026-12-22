//! The missing half of 说 (speaking): kernel-checked fiber splits (`缺`),
//! coarsest separating probes (验路), exact finite-set belief filtering,
//! deadline alerts, and three-layer Pareto frontiers with explicit `愿` stances.
//!
//! Design reference: `docs/design/wen-unification/ONE-WEN.zh.md` §6.
//!
//! **Nothing here is trusted and nothing is stored.**
//!
//! * [`certify_fiber_split_que`] puts two untrusted opposing witness units
//!   through [`Verdict::recheck`] (scoped `Store::lin` rehearsal / twin
//!   recheck against `WenLiLaw`), returning [`Verdict::Que`] only when both
//!   stand and strictly oppose each other on the exact `claim` under
//!   `context_len`.
//! * [`extract_coarsest_probe`] and [`extract_probe_frontier`] always tag
//!   every probe with [`Wall::YAN`] and honestly report when no single
//!   feature separates all opposite-outcome pairs.
//! * [`step_belief`] and [`compare_history_vs_memoryless`] perform exact
//!   finite-set filtering (`reachable ∩ obs_fiber`) and distinguish
//!   history-dependent safety from memoryless observation-fiber safety.
//! * [`evaluate_deadline`] never invents an undeclared deadline.
//! * [`three_layer_frontier`] never collapses incomparable candidates to a
//!   default winner; selecting one requires [`select_with_yuan_stance`] with
//!   a [`YuanStance`] carrying [`Wall::YUAN`], preserving every sacrificed
//!   alternative.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Reverse;

use daoli_wen_li::Xing;
use daoli_wen_ti::{Body, CandidateZi, Fuel, ItemIdx, Reach, Wall};

use crate::pool::{Pool, Tm};
use crate::speak::frontier;
use crate::verdict::{Refusal, ShapeError, Verdict, Witness};
use crate::{DongError, WenStore};

// ------------------------------------------------------------------ 1. 缺

/// Certify a fiber split (`缺`) from two untrusted opposing witness units.
///
/// Argument roles match [`Verdict::Que`]:
/// * `pos_unit` / `pos_item` becomes `Verdict::Que::holds` and must prove
///   `(Π Δ. (S → F)) → F` (refuting "fails everywhere" on `claim = Π Δ. S`).
/// * `neg_unit` / `neg_item` becomes `Verdict::Que::fails` and must prove
///   `(Π Δ. S) → F` (refuting "holds everywhere" on `claim = Π Δ. S`).
///
/// Both witness units are put through [`Verdict::recheck`] (real `Store::lin`
/// rehearsal or `Store::recheck_twin` when a face is already held, checking
/// each candidate's own nodes under `WenLiLaw` without mutating `store`), and
/// `fails` is verified to refute the exact `claim` term under `context_len`.
///
/// Returns `Ok(Verdict::Que { .. })` only when both witnesses stand, end in
/// the same empty proposition (`is_falsum`), and strictly oppose each other
/// on `claim`. Swapped, duplicate, corrupted, tainted, or off-claim witnesses
/// are rejected with `Err(..)`.
///
/// For witnesses already committed to `store`, [`crate::verdict::attest_que`]
/// bridges them into a single derived unit with the same `Verdict::Que` check.
#[allow(clippy::too_many_arguments)]
pub fn certify_fiber_split_que(
    store: &mut WenStore,
    pool: &mut Pool,
    claim: Tm,
    context_len: usize,
    pos_unit: &CandidateZi<Xing>,
    pos_item: ItemIdx,
    neg_unit: &CandidateZi<Xing>,
    neg_item: ItemIdx,
    fuel: &mut Fuel,
) -> Result<Verdict, DongError> {
    let validate_half = |unit: &CandidateZi<Xing>, item: ItemIdx| -> Result<(), DongError> {
        let meta = match unit.items().get(item.0 as usize) {
            Some(m) if m.reach == Reach::Out => *m,
            _ => return Err(DongError::Refused(Refusal::NoSuchItem(item))),
        };
        if matches!(meta.body, Body::Posited) || meta.wall.contains(Wall::YUN) {
            return Err(DongError::Refused(Refusal::NoProof(item)));
        }
        Ok(())
    };
    validate_half(pos_unit, pos_item)?;
    validate_half(neg_unit, neg_item)?;

    let holds = Witness { unit: pos_unit.clone(), item: pos_item };
    let fails = Witness { unit: neg_unit.clone(), item: neg_item };
    let verdict = Verdict::Que { ctx_len: context_len, fails: fails.clone(), holds };
    let checked = verdict.recheck(store, fuel).map_err(DongError::Refused)?;
    if let Some(c) = checked.iter().find(|c| c.wall.contains(Wall::YUN)) {
        return Err(DongError::Refused(Refusal::NoProof(c.item)));
    }

    let (all, _) = fails.refutes(store.view(), pool).map_err(DongError::Refused)?;
    if all != claim {
        return Err(DongError::Refused(Refusal::Shape(ShapeError::NotOpposite)));
    }
    Ok(verdict)
}

// ------------------------------------------------------------------ 2. 验路

/// One finite world trace inside an observation window.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorldTrace {
    pub id: String,
    /// Candidate observable features as `(feature_name, value)` pairs.
    pub features: Vec<(String, String)>,
    /// The current observation window reading for this world.
    pub window_obs: Vec<String>,
    /// Whether the target outcome/safety property holds in this world.
    pub safe: bool,
}

/// A separating probe proposed for empirical checking (`验路`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoarseProbe {
    pub feature_name: String,
    pub value_a: String,
    pub value_b: String,
    /// Always [`Wall::YAN`]: a separating probe must be checked in the world.
    pub wall: Wall,
    /// True iff this single feature separates every opposite-outcome pair in the fiber.
    pub distinguishes_all_opposite_pairs: bool,
}

/// Result of searching for minimal single-feature separating probes on a fiber.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProbeFrontier {
    /// Fewer than 2 worlds, or all worlds have the same `safe` outcome.
    NoSplit,
    /// Worlds do not all share the same `window_obs`.
    WindowMismatch,
    /// Minimal single-feature probes (fewest distinct values across the fiber)
    /// that each separate every opposite-outcome pair.
    SingleFeature(Vec<CoarseProbe>),
    /// Mixed `safe` outcomes exist in the fiber, yet no single feature
    /// separates every opposite-outcome pair.
    NoSingleFeatureSuffices {
        /// Minimum number of opposite-outcome pairs left unseparated by any single feature.
        unseparated_pairs: usize,
        /// Best partial probes achieving `unseparated_pairs` (empty if no feature separates any pair).
        partial_probes: Vec<CoarseProbe>,
    },
}

fn feature_map(world: &WorldTrace) -> BTreeMap<&str, &str> {
    world.features.iter().map(|(k, v)| (k.as_str(), v.as_str())).collect()
}

/// Find the minimal single distinguishing feature between two worlds that agree
/// on `window_obs` yet have opposite `safe` outcomes.
///
/// Returns `None` if `world_a.window_obs != world_b.window_obs`, if
/// `world_a.safe == world_b.safe`, or if no shared feature has different values.
/// Any returned probe is always tagged [`Wall::YAN`].
pub fn extract_coarsest_probe(world_a: &WorldTrace, world_b: &WorldTrace) -> Option<CoarseProbe> {
    if world_a.window_obs != world_b.window_obs || world_a.safe == world_b.safe {
        return None;
    }
    let fa = feature_map(world_a);
    let fb = feature_map(world_b);
    for (name, va) in fa {
        if let Some(vb) = fb.get(name) {
            if va != *vb {
                return Some(CoarseProbe {
                    feature_name: String::from(name),
                    value_a: String::from(va),
                    value_b: String::from(*vb),
                    wall: Wall::YAN,
                    distinguishes_all_opposite_pairs: true,
                });
            }
        }
    }
    None
}

/// For a finite set of worlds sharing the same `window_obs` with mixed `safe`
/// outcomes, return the coarsest single-feature probe(s) (fewest distinct
/// feature values across the fiber), or honestly report when no single feature
/// suffices to separate every opposite-outcome pair.
///
/// Every returned probe is always tagged [`Wall::YAN`].
pub fn extract_probe_frontier(worlds: &[WorldTrace]) -> ProbeFrontier {
    if worlds.len() < 2 {
        return ProbeFrontier::NoSplit;
    }
    let window = &worlds[0].window_obs;
    if worlds[1..].iter().any(|w| &w.window_obs != window) {
        return ProbeFrontier::WindowMismatch;
    }
    let maps: Vec<BTreeMap<&str, &str>> = worlds.iter().map(feature_map).collect();
    let mut safe_idx = Vec::new();
    let mut unsafe_idx = Vec::new();
    for (i, w) in worlds.iter().enumerate() {
        if w.safe {
            safe_idx.push(i);
        } else {
            unsafe_idx.push(i);
        }
    }
    if safe_idx.is_empty() || unsafe_idx.is_empty() {
        return ProbeFrontier::NoSplit;
    }
    let total_pairs = safe_idx.len() * unsafe_idx.len();

    let mut feature_names: BTreeSet<&str> = BTreeSet::new();
    for m in &maps {
        feature_names.extend(m.keys().copied());
    }

    let mut full_separators: Vec<(usize, CoarseProbe)> = Vec::new();
    let mut partials: Vec<(usize, usize, CoarseProbe)> = Vec::new();
    let mut best_unseparated = total_pairs;

    for name in feature_names {
        let mut distinct: BTreeSet<&str> = BTreeSet::new();
        for m in &maps {
            if let Some(&v) = m.get(name) {
                distinct.insert(v);
            }
        }
        let mut separated = 0usize;
        let mut witness_pair: Option<(&str, &str)> = None;
        for &si in &safe_idx {
            let Some(&sv) = maps[si].get(name) else {
                continue;
            };
            for &ui in &unsafe_idx {
                let Some(&uv) = maps[ui].get(name) else {
                    continue;
                };
                if sv != uv {
                    separated += 1;
                    witness_pair = match witness_pair {
                        None => Some((sv, uv)),
                        Some(prev) if (sv, uv) < prev => Some((sv, uv)),
                        Some(prev) => Some(prev),
                    };
                }
            }
        }
        let unseparated = total_pairs - separated;
        if unseparated == 0 {
            let Some((va, vb)) = witness_pair else {
                continue;
            };
            full_separators.push((
                distinct.len(),
                CoarseProbe {
                    feature_name: String::from(name),
                    value_a: String::from(va),
                    value_b: String::from(vb),
                    wall: Wall::YAN,
                    distinguishes_all_opposite_pairs: true,
                },
            ));
        } else {
            if unseparated < best_unseparated {
                best_unseparated = unseparated;
            }
            if separated > 0 {
                if let Some((va, vb)) = witness_pair {
                    partials.push((
                        unseparated,
                        distinct.len(),
                        CoarseProbe {
                            feature_name: String::from(name),
                            value_a: String::from(va),
                            value_b: String::from(vb),
                            wall: Wall::YAN,
                            distinguishes_all_opposite_pairs: false,
                        },
                    ));
                }
            }
        }
    }

    if !full_separators.is_empty() {
        let min_values = full_separators.iter().map(|(c, _)| *c).min().unwrap_or(0);
        let probes = full_separators
            .into_iter()
            .filter(|(c, _)| *c == min_values)
            .map(|(_, p)| p)
            .collect();
        return ProbeFrontier::SingleFeature(probes);
    }

    partials.retain(|(u, _, _)| *u == best_unseparated);
    partials.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.2.feature_name.cmp(&b.2.feature_name)));
    let partial_probes = partials.into_iter().map(|(_, _, p)| p).collect();
    ProbeFrontier::NoSingleFeatureSuffices { unseparated_pairs: best_unseparated, partial_probes }
}

// ------------------------------------------------------------------ 3. 信念与期限

/// A finite set of states still compatible with history and observations.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct BeliefState {
    pub possible: BTreeSet<usize>,
}

/// Finite transition relation with observation readout.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct BeliefTransition {
    /// Allowed transitions `(from, action, to)`.
    pub transitions: Vec<(usize, usize, usize)>,
    /// Observation readout `state -> obs`.
    pub obs_of: BTreeMap<usize, usize>,
}

/// The observation fiber `{ s | obs_of[s] == obs }`.
pub fn obs_fiber(sys: &BeliefTransition, obs: usize) -> BeliefState {
    BeliefState {
        possible: sys.obs_of.iter().filter_map(|(&s, &o)| (o == obs).then_some(s)).collect(),
    }
}

/// Exact belief filtering step: `next = step_reachable(current, action) ∩ obs_fiber(obs)`.
pub fn step_belief(
    sys: &BeliefTransition,
    current: &BeliefState,
    action: usize,
    obs: usize,
) -> BeliefState {
    let mut possible = BTreeSet::new();
    for &(from, act, to) in &sys.transitions {
        if act == action && current.possible.contains(&from) && sys.obs_of.get(&to) == Some(&obs) {
            possible.insert(to);
        }
    }
    BeliefState { possible }
}

/// Comparison between history-tracking belief filtering and memoryless
/// observation-fiber reasoning over a finite action/observation trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HistoryVsMemoryless {
    pub belief_final: BeliefState,
    pub belief_trace: Vec<BeliefState>,
    pub memoryless_fiber: BeliefState,
    /// True iff `belief_final` is non-empty and contained in `safe_states`.
    pub history_safe: bool,
    /// True iff no state survives filtering (trace inconsistent with `sys` and `init`).
    pub belief_empty: bool,
    /// True iff `memoryless_fiber` is non-empty and contained in `safe_states`.
    pub memoryless_safe: bool,
    /// True iff an observation was seen, history-tracking is safe, and the
    /// memoryless observation fiber contains an unsafe state.
    pub history_strictly_better: bool,
}

/// Compare safety under exact history-tracking belief filtering against safety
/// under the final observation fiber alone (dropping history).
///
/// Mirrors the 4-state "明示零 / 明示一 → 现在选" scenario in `ONE-WEN.zh.md` §6.
/// If `actions.len() != obs_seq.len()`, only the common prefix of length
/// `actions.len().min(obs_seq.len())` is stepped.
pub fn compare_history_vs_memoryless(
    sys: &BeliefTransition,
    init: &BeliefState,
    actions: &[usize],
    obs_seq: &[usize],
    safe_states: &BTreeSet<usize>,
) -> HistoryVsMemoryless {
    let steps = actions.len().min(obs_seq.len());
    let mut belief_trace = Vec::with_capacity(steps + 1);
    let mut current = init.clone();
    belief_trace.push(current.clone());
    for i in 0..steps {
        current = step_belief(sys, &current, actions[i], obs_seq[i]);
        belief_trace.push(current.clone());
    }
    let memoryless_fiber = match steps.checked_sub(1) {
        Some(last) => obs_fiber(sys, obs_seq[last]),
        None => BeliefState::default(),
    };
    let belief_empty = current.possible.is_empty();
    let history_safe = !belief_empty && current.possible.iter().all(|s| safe_states.contains(s));
    let memoryless_safe = !memoryless_fiber.possible.is_empty()
        && memoryless_fiber.possible.iter().all(|s| safe_states.contains(s));
    let history_strictly_better = steps > 0 && history_safe && !memoryless_safe;
    HistoryVsMemoryless {
        belief_final: current,
        belief_trace,
        memoryless_fiber,
        history_safe,
        belief_empty,
        memoryless_safe,
        history_strictly_better,
    }
}

/// Declared deadline for an irreversible action, or honestly undeclared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeadlineSpec {
    Declared {
        last_safe_step: usize,
        irreversible_action: usize,
    },
    Undeclared,
}

/// Alert produced from a [`DeadlineSpec`] and the current step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeadlineAlert {
    /// Current step is `<= last_safe_step`: must ask before executing the irreversible action.
    MustAskBefore(usize),
    /// Current step is `> last_safe_step`: the deadline has already passed.
    Missed(usize),
    /// No deadline was declared; never guesses one.
    Undeclared,
}

/// Evaluate a [`DeadlineSpec`] at `current_step`. Never guesses an undeclared deadline.
pub const fn evaluate_deadline(spec: &DeadlineSpec, current_step: usize) -> DeadlineAlert {
    match *spec {
        DeadlineSpec::Declared { last_safe_step, irreversible_action: _ } => {
            if current_step <= last_safe_step {
                DeadlineAlert::MustAskBefore(last_safe_step)
            } else {
                DeadlineAlert::Missed(last_safe_step)
            }
        }
        DeadlineSpec::Undeclared => DeadlineAlert::Undeclared,
    }
}

// ------------------------------------------------------------------ 4. 前沿与愿

/// One candidate scored along the three layers (wall purity, missing
/// obligations, generality) for Pareto frontier comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrontierEntry {
    pub candidate_idx: usize,
    pub wall: Wall,
    pub missing_count: usize,
    /// Larger rank means more general.
    pub generality_rank: usize,
}

/// Wall purity rank: `(bit_count, raw_bits)`.
///
/// Strictly orders single walls as `理 (0) < 验 (1) < 愿 (2) < 闻 (4) < 运 (8)`,
/// and ranks any fewer-wall set strictly purer than any multi-wall combination.
pub const fn wall_purity_rank(wall: Wall) -> (u8, u8) {
    (wall.bits().count_ones() as u8, wall.bits())
}

/// Three-layer Pareto frontier over `candidates`:
/// 1. wall purity (smaller [`wall_purity_rank`] is better),
/// 2. fewer missing obligations (smaller `missing_count` is better),
/// 3. generality (larger `generality_rank` is better).
///
/// Never collapses incomparable candidates to a single default winner.
/// Order of surviving entries is preserved.
pub fn three_layer_frontier(candidates: &[FrontierEntry]) -> Vec<FrontierEntry> {
    let positions = frontier(candidates, &mut |a: &FrontierEntry, b: &FrontierEntry| {
        Ok(wall_purity_rank(a.wall) <= wall_purity_rank(b.wall)
            && a.missing_count <= b.missing_count
            && a.generality_rank >= b.generality_rank)
    })
    .unwrap_or_default();
    positions.into_iter().map(|i| candidates[i]).collect()
}

/// Which criterion a [`YuanStance`] prioritizes when picking from a frontier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StancePreference {
    PreferPureWall,
    PreferFewestMissing,
    PreferMostGeneral,
}

/// An explicit stance (`愿`) used to choose one candidate from a frontier.
///
/// Must carry [`Wall::YUAN`] so a value choice can never be disguised as pure
/// reason (`理`) or pure observation (`验`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct YuanStance {
    pub name: String,
    pub wall: Wall,
    pub preference: StancePreference,
}

/// The candidate selected by an explicit [`YuanStance`], carrying the joined
/// wall (guaranteed to include [`Wall::YUAN`]) and every sacrificed alternative.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelectedByStance {
    pub chosen_idx: usize,
    pub stance: YuanStance,
    pub wall: Wall,
    pub sacrificed_alternatives: Vec<usize>,
}

/// Why [`select_with_yuan_stance`] refused to select a candidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StanceError {
    /// The supplied stance does not include [`Wall::YUAN`].
    MissingYuanWall(Wall),
    /// The supplied frontier is empty.
    EmptyFrontier,
    /// Two entries share the same `candidate_idx`.
    DuplicateCandidateIdx(usize),
}

/// Select one entry from `frontier` under an explicit [`YuanStance`].
///
/// Rejects any stance that does not carry [`Wall::YUAN`] and any empty
/// frontier. The returned [`SelectedByStance::wall`] is always the join of the
/// chosen candidate's wall, the stance's wall, and [`Wall::YUAN`], and
/// `sacrificed_alternatives` lists every other entry's `candidate_idx`.
pub fn select_with_yuan_stance(
    frontier: &[FrontierEntry],
    stance: &YuanStance,
) -> Result<SelectedByStance, StanceError> {
    if !stance.wall.contains(Wall::YUAN) {
        return Err(StanceError::MissingYuanWall(stance.wall));
    }
    if frontier.is_empty() {
        return Err(StanceError::EmptyFrontier);
    }
    let mut seen_ids = BTreeSet::new();
    for e in frontier {
        if !seen_ids.insert(e.candidate_idx) {
            return Err(StanceError::DuplicateCandidateIdx(e.candidate_idx));
        }
    }
    let chosen_pos = match stance.preference {
        StancePreference::PreferPureWall => frontier
            .iter()
            .enumerate()
            .min_by_key(|(_, e)| {
                (wall_purity_rank(e.wall), e.missing_count, Reverse(e.generality_rank), e.candidate_idx)
            })
            .map(|(i, _)| i),
        StancePreference::PreferFewestMissing => frontier
            .iter()
            .enumerate()
            .min_by_key(|(_, e)| {
                (e.missing_count, wall_purity_rank(e.wall), Reverse(e.generality_rank), e.candidate_idx)
            })
            .map(|(i, _)| i),
        StancePreference::PreferMostGeneral => frontier
            .iter()
            .enumerate()
            .min_by_key(|(_, e)| {
                (Reverse(e.generality_rank), wall_purity_rank(e.wall), e.missing_count, e.candidate_idx)
            })
            .map(|(i, _)| i),
    }
    .ok_or(StanceError::EmptyFrontier)?;

    let chosen = frontier[chosen_pos];
    let sacrificed_alternatives = frontier
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != chosen_pos)
        .map(|(_, e)| e.candidate_idx)
        .collect();
    let wall = chosen.wall.join(stance.wall).join(Wall::YUAN);

    Ok(SelectedByStance {
        chosen_idx: chosen.candidate_idx,
        stance: stance.clone(),
        wall,
        sacrificed_alternatives,
    })
}
