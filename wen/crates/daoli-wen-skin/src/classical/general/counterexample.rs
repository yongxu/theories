//! Bounded finite-carrier counterexample synthesizer for `daoli-wen-skin`.
//!
//! Performs genuine exhaustive / iterative-deepening search over finite
//! carriers `n = 1, 2, 3, ...` (never hardcoded lookup tables) for five
//! structural failure families:
//!
//! 1. [`CounterexampleFamily::NonSymmetricMonoidOrbit`] — minimal finite
//!    transformation `(n, f)` generating a transformation monoid with
//!    `∃ x y, reaches f x y ∧ ¬ reaches f y x` (and no left inverse).
//! 2. [`CounterexampleFamily::LeakyCarrierExpansion`] — minimal carrier
//!    expansion `(old_size, new_size, step_fn, pred)` where `pred` is
//!    invariant on the restricted (clamped) old carrier yet fails after a step
//!    from an old state into an unsafe new state with a back-edge to the old
//!    carrier.
//! 3. [`CounterexampleFamily::PrefixSplitMonitorFailure`] — minimal pair of
//!    finite traces `(t1, t2)` sharing an identical non-empty prefix where
//!    `safe t1 ∧ ¬ safe t2`, refuting any zero-FP exact prefix certificate
//!    (`验 ⊭`).
//! 4. [`CounterexampleFamily::NonCommutingGeneratorsBreakConservation`] —
//!    minimal finite transformations `(f, g)` and non-constant binary observable
//!    `obs` conserved by `f` (`∀ x, obs (f x) = obs x`) where `f ∘ g ≠ g ∘ f`,
//!    `∃ x, obs (f (g x)) ≠ obs (g (f x))`, and `∃ x, obs (g x) ≠ obs x`.
//! 5. [`CounterexampleFamily::BrokenDiscreteNoether`] — minimal finite cyclic
//!    modular discrete step system `(ℤ/nℤ, period, shift, d1, d2)` satisfying
//!    the discrete Euler-Lagrange equation `∀ t, d2(t) + d1(t+1) ≡ 0 (mod n)`
//!    where broken step symmetry `∃ t, d1(t) + d2(t) ≢ 0 (mod n)` makes the
//!    discrete Noether charge non-conserved (`d2(1) ≠ d2(0)`).
//!
//! Every synthesized counterexample emits BOTH:
//! - A self-contained pure-`理` bilingual `.gwen` witness document
//!   (`wall_bits == 0`, `dual_edition_verified == true`, zero `立据`).
//! - A self-contained zero-axiom (`#[]`) Lean 4 witness snippet using only
//!   `Init` (`inductive`/`Nat`/`Bool`, `rfl`/`noConfusion`, camelCase, zero
//!   `sorry`/`axiom`/`propext`/`.injEq`).
//!
//! Strict crate invariants: `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`,
//! zero floating-point arithmetic.

use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

/// Structural failure families supported by the bounded finite-carrier
/// counterexample synthesizer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CounterexampleFamily {
    /// Minimal finite transformation `(n, f)` with non-symmetric orbit reachability.
    NonSymmetricMonoidOrbit,
    /// Minimal expanding carrier `(old_size, new_size, step_fn, pred)` with a leaky back-edge.
    LeakyCarrierExpansion,
    /// Minimal trace pair `(t1, t2)` sharing a prefix with opposite safety (`验 ⊭`).
    PrefixSplitMonitorFailure,
    /// Minimal `(f, g, obs)` with `f` conserving `obs`, non-commuting `f, g`, and `g` breaking `obs`.
    NonCommutingGeneratorsBreakConservation,
    /// Minimal finite cyclic discrete system satisfying EL with broken symmetry and `d2(1) ≠ d2(0)`.
    BrokenDiscreteNoether,
}

/// All five supported families in canonical order.
pub const ALL_FAMILIES: [CounterexampleFamily; 5] = [
    CounterexampleFamily::NonSymmetricMonoidOrbit,
    CounterexampleFamily::LeakyCarrierExpansion,
    CounterexampleFamily::PrefixSplitMonitorFailure,
    CounterexampleFamily::NonCommutingGeneratorsBreakConservation,
    CounterexampleFamily::BrokenDiscreteNoether,
];

impl CounterexampleFamily {
    /// Canonical lowercase CLI slug.
    pub fn as_slug(self) -> &'static str {
        match self {
            Self::NonSymmetricMonoidOrbit => "non-symmetric-monoid-orbit",
            Self::LeakyCarrierExpansion => "leaky-carrier-expansion",
            Self::PrefixSplitMonitorFailure => "prefix-split-monitor-failure",
            Self::NonCommutingGeneratorsBreakConservation => "non-commuting-generators",
            Self::BrokenDiscreteNoether => "broken-discrete-noether",
        }
    }

    /// Parse a CLI slug or enum name.
    pub fn parse_slug(s: &str) -> Option<Self> {
        match s {
            "non-symmetric-monoid-orbit" | "NonSymmetricMonoidOrbit" => {
                Some(Self::NonSymmetricMonoidOrbit)
            }
            "leaky-carrier-expansion" | "LeakyCarrierExpansion" => {
                Some(Self::LeakyCarrierExpansion)
            }
            "prefix-split-monitor-failure" | "PrefixSplitMonitorFailure" => {
                Some(Self::PrefixSplitMonitorFailure)
            }
            "non-commuting-generators"
            | "non-commuting-generators-break-conservation"
            | "NonCommutingGeneratorsBreakConservation" => {
                Some(Self::NonCommutingGeneratorsBreakConservation)
            }
            "broken-discrete-noether" | "BrokenDiscreteNoether" => {
                Some(Self::BrokenDiscreteNoether)
            }
            _ => None,
        }
    }

    /// Chinese display title.
    pub fn zh_title(self) -> &'static str {
        match self {
            Self::NonSymmetricMonoidOrbit => "幺半群轨道非对称反例",
            Self::LeakyCarrierExpansion => "扩域漏边破旧活反例",
            Self::PrefixSplitMonitorFailure => "前缀分裂拒判监测反例",
            Self::NonCommutingGeneratorsBreakConservation => "不对易生成元破守恒反例",
            Self::BrokenDiscreteNoether => "离散诺特破缺不守恒反例",
        }
    }

    /// English display title.
    pub fn en_title(self) -> &'static str {
        match self {
            Self::NonSymmetricMonoidOrbit => "NonSymmetricMonoidOrbit",
            Self::LeakyCarrierExpansion => "LeakyCarrierExpansion",
            Self::PrefixSplitMonitorFailure => "PrefixSplitMonitorFailure",
            Self::NonCommutingGeneratorsBreakConservation => "NonCommutingGeneratorsBreakConservation",
            Self::BrokenDiscreteNoether => "BrokenDiscreteNoether",
        }
    }

    /// `.gwen` chapter identifier.
    pub fn chapter_id(self) -> &'static str {
        match self {
            Self::NonSymmetricMonoidOrbit => "CE-MONOID-ORBIT",
            Self::LeakyCarrierExpansion => "CE-LEAKY-EXPANSION",
            Self::PrefixSplitMonitorFailure => "CE-PREFIX-SPLIT",
            Self::NonCommutingGeneratorsBreakConservation => "CE-NONCOMM-GENS",
            Self::BrokenDiscreteNoether => "CE-BROKEN-NOETHER",
        }
    }
}

/// Bounds controlling iterative-deepening finite-carrier search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SearchBounds {
    /// Maximum primary size `n` (carrier size, trace length, or group order).
    pub max_n: usize,
    /// Optional auxiliary bound (alphabet size for prefix split; period for
    /// discrete Noether). When `0`, defaults to `max_n.max(2)`.
    pub max_aux: usize,
}

impl SearchBounds {
    /// Create bounds with primary limit `max_n` and default auxiliary limit.
    pub const fn new(max_n: usize) -> Self {
        Self { max_n, max_aux: 0 }
    }

    /// Create bounds with explicit primary and auxiliary limits.
    pub const fn with_aux(max_n: usize, max_aux: usize) -> Self {
        Self { max_n, max_aux }
    }

    fn effective_aux(self) -> usize {
        if self.max_aux == 0 {
            if self.max_n < 2 {
                2
            } else {
                self.max_n
            }
        } else {
            self.max_aux
        }
    }
}

/// Witness payload for [`CounterexampleFamily::NonSymmetricMonoidOrbit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NonSymmetricMonoidOrbitWitness {
    /// Finite carrier size `n`.
    pub carrier_size: usize,
    /// Transformation `f : Fin n -> Fin n`.
    pub step_fn: Vec<usize>,
    /// Source state `src` with `reaches(f, src, dst)`.
    pub src: usize,
    /// Destination state `dst` with `¬ reaches(f, dst, src)`.
    pub dst: usize,
    /// Minimal `steps >= 1` such that `f^steps(src) = dst`.
    pub forward_steps: usize,
    /// Forward-reachable closure from `dst` (contains `dst`, excludes `src`).
    pub closed_set: Vec<bool>,
    /// Witness of non-injectivity: `collision_a != collision_b` with `f(a) = f(b)`.
    pub collision_a: usize,
    /// Second state of the collision pair.
    pub collision_b: usize,
}

/// Witness payload for [`CounterexampleFamily::LeakyCarrierExpansion`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeakyCarrierExpansionWitness {
    /// Size of the restricted old carrier (`1 <= old_size < new_size`).
    pub old_size: usize,
    /// Size of the expanded carrier.
    pub new_size: usize,
    /// Expanded transition function `step_fn : Fin new_size -> Fin new_size`.
    pub step_fn: Vec<usize>,
    /// Restricted (clamped) old transition function `old_step_fn : Fin old_size -> Fin old_size`.
    pub old_step_fn: Vec<usize>,
    /// Safety predicate `pred : Fin new_size -> bool` (true on all old states, false on `bad_new`).
    pub pred: Vec<bool>,
    /// Old state whose expanded step leaks into `bad_new`.
    pub leak_src: usize,
    /// Unsafe new state (`>= old_size`) reached in one step from `leak_src`.
    pub bad_new: usize,
    /// Old state (`< old_size`) reached by the back-edge `step_fn(bad_new) = back_dst`.
    pub back_dst: usize,
}

/// Witness payload for [`CounterexampleFamily::PrefixSplitMonitorFailure`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrefixSplitMonitorFailureWitness {
    /// Total finite trace length `len`.
    pub trace_len: usize,
    /// Alphabet size `alpha`.
    pub alphabet_size: usize,
    /// Observed prefix length (`1 <= prefix_len < trace_len`).
    pub prefix_len: usize,
    /// Safe trace `t1` (`safe(t1) = true`).
    pub t1: Vec<usize>,
    /// Unsafe trace `t2` (`safe(t2) = false`) sharing `prefix(t1) = prefix(t2)`.
    pub t2: Vec<usize>,
    /// Bit-table of the safety predicate over all `alpha^trace_len` traces (little-endian index).
    pub safe_table: Vec<bool>,
    /// Base-`alpha` index of `t1` in `safe_table`.
    pub t1_idx: usize,
    /// Base-`alpha` index of `t2` in `safe_table`.
    pub t2_idx: usize,
}

/// Witness payload for [`CounterexampleFamily::NonCommutingGeneratorsBreakConservation`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NonCommutingGeneratorsWitness {
    /// Finite carrier size `n`.
    pub carrier_size: usize,
    /// First generator `f : Fin n -> Fin n`, conserving `obs`.
    pub gen_f: Vec<usize>,
    /// Second generator `g : Fin n -> Fin n`, not commuting with `f` and breaking `obs`.
    pub gen_g: Vec<usize>,
    /// Non-constant binary observable `obs : Fin n -> bool`.
    pub obs: Vec<bool>,
    /// Witness state with `obs[obs_a] != obs[obs_b]`.
    pub obs_a: usize,
    /// Second witness state for non-constancy of `obs`.
    pub obs_b: usize,
    /// Witness state where `f(g(non_comm_x)) != g(f(non_comm_x))`.
    pub non_comm_x: usize,
    /// Witness state where `obs(g(break_x)) != obs(break_x)`.
    pub break_x: usize,
    /// Witness state where `obs(f(g(obs_non_comm_x))) != obs(g(f(obs_non_comm_x)))`.
    pub obs_non_comm_x: usize,
}

/// Witness payload for [`CounterexampleFamily::BrokenDiscreteNoether`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BrokenDiscreteNoetherWitness {
    /// Order `n` of the finite cyclic group `ℤ/nℤ`.
    pub group_order: usize,
    /// Trajectory period `p >= 2`.
    pub period: usize,
    /// Effective discrete shift `(d2(1) - d2(0)) mod n`.
    pub shift: usize,
    /// Periodic discrete variation `d1 : Fin p -> Fin n` (`D₁ L_t · ξ_t`).
    pub d1: Vec<usize>,
    /// Periodic discrete variation / charge `d2 : Fin p -> Fin n` (`D₂ L_t · ξ_{t+1}`).
    pub d2: Vec<usize>,
    /// Index `t < p` where step symmetry breaks: `(d1[t] + d2[t]) % n != 0`.
    pub sym_break_t: usize,
}

/// Typed witness payload across all five counterexample families.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessPayload {
    NonSymmetricMonoidOrbit(NonSymmetricMonoidOrbitWitness),
    LeakyCarrierExpansion(LeakyCarrierExpansionWitness),
    PrefixSplitMonitorFailure(PrefixSplitMonitorFailureWitness),
    NonCommutingGeneratorsBreakConservation(NonCommutingGeneratorsWitness),
    BrokenDiscreteNoether(BrokenDiscreteNoetherWitness),
}

/// Complete synthesized minimal counterexample together with emitted `.gwen`
/// and Lean 4 witnesses and search provenance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SynthesizedCounterexample {
    pub family: CounterexampleFamily,
    /// Minimal primary size `n` at which a counterexample was found.
    pub minimal_n: usize,
    /// Total candidate configurations checked during iterative-deepening search.
    pub candidates_checked: u64,
    /// Primary sizes explored in order (`1..=minimal_n`).
    pub searched_sizes: Vec<usize>,
    /// Smaller primary sizes exhaustively proven to contain NO counterexample (`1..minimal_n`).
    pub rejected_sizes: Vec<usize>,
    /// Structured witness payload discovered by the search.
    pub witness: WitnessPayload,
    /// Self-contained pure-`理` bilingual `.gwen` witness document.
    pub gwen_source: String,
    /// Self-contained `Init`-only zero-axiom Lean 4 witness snippet.
    pub lean_source: String,
}

/// Outcome of a bounded search, preserving exact search statistics even when
/// no counterexample exists within `bounds`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SearchOutcome {
    pub family: CounterexampleFamily,
    pub max_n: usize,
    pub candidates_checked: u64,
    pub searched_sizes: Vec<usize>,
    pub found: Option<SynthesizedCounterexample>,
}

/// Run bounded iterative-deepening search and return full search statistics.
pub fn search_with_stats(family: CounterexampleFamily, bounds: SearchBounds) -> SearchOutcome {
    let mut searched_sizes = Vec::new();
    let mut candidates_checked: u64 = 0;

    for n in 1..=bounds.max_n {
        searched_sizes.push(n);
        let found_witness = match family {
            CounterexampleFamily::NonSymmetricMonoidOrbit => {
                search_monoid_orbit_at(n, &mut candidates_checked)
                    .map(WitnessPayload::NonSymmetricMonoidOrbit)
            }
            CounterexampleFamily::LeakyCarrierExpansion => {
                search_leaky_expansion_at(n, &mut candidates_checked)
                    .map(WitnessPayload::LeakyCarrierExpansion)
            }
            CounterexampleFamily::PrefixSplitMonitorFailure => {
                search_prefix_split_at(n, bounds.effective_aux(), &mut candidates_checked)
                    .map(WitnessPayload::PrefixSplitMonitorFailure)
            }
            CounterexampleFamily::NonCommutingGeneratorsBreakConservation => {
                search_non_commuting_at(n, &mut candidates_checked)
                    .map(WitnessPayload::NonCommutingGeneratorsBreakConservation)
            }
            CounterexampleFamily::BrokenDiscreteNoether => {
                search_broken_noether_at(n, bounds.effective_aux(), &mut candidates_checked)
                    .map(WitnessPayload::BrokenDiscreteNoether)
            }
        };

        if let Some(witness) = found_witness {
            let rejected_sizes = (1..n).collect();
            let gwen_source = emit_gwen(family, &witness);
            let lean_source = emit_lean(family, &witness);
            let ce = SynthesizedCounterexample {
                family,
                minimal_n: n,
                candidates_checked,
                searched_sizes: searched_sizes.clone(),
                rejected_sizes,
                witness,
                gwen_source,
                lean_source,
            };
            return SearchOutcome {
                family,
                max_n: bounds.max_n,
                candidates_checked,
                searched_sizes,
                found: Some(ce),
            };
        }
    }

    SearchOutcome {
        family,
        max_n: bounds.max_n,
        candidates_checked,
        searched_sizes,
        found: None,
    }
}

/// Synthesize a minimal counterexample for `family` within `bounds`.
pub fn synthesize(
    family: CounterexampleFamily,
    bounds: SearchBounds,
) -> Option<SynthesizedCounterexample> {
    search_with_stats(family, bounds).found
}

/// Convenience helper using `SearchBounds::new(max_n)`.
pub fn synthesize_with_max_n(
    family: CounterexampleFamily,
    max_n: usize,
) -> Option<SynthesizedCounterexample> {
    synthesize(family, SearchBounds::new(max_n))
}

/// Synthesize minimal counterexamples across all five families in canonical order.
pub fn synthesize_all(bounds: SearchBounds) -> Vec<Option<SynthesizedCounterexample>> {
    ALL_FAMILIES.iter().map(|&f| synthesize(f, bounds)).collect()
}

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
fn search_monoid_orbit_at(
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
fn search_leaky_expansion_at(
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
fn search_prefix_split_at(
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
fn search_non_commuting_at(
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
fn search_broken_noether_at(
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

// ============================================================================
// Pure-`理` bilingual `.gwen` emitter (zero `立据`, dual_edition verified)
// ============================================================================

fn zh_digit_word(i: usize) -> String {
    const DIGITS: [&str; 10] = ["零", "一", "二", "三", "四", "五", "六", "七", "八", "九"];
    if i < 10 {
        return String::from(DIGITS[i]);
    }
    let mut rev = Vec::new();
    let mut x = i;
    while x > 0 {
        rev.push(DIGITS[x % 10]);
        x /= 10;
    }
    let mut out = String::new();
    for d in rev.into_iter().rev() {
        out.push_str(d);
    }
    out
}

fn zh_ctor(prefix: &str, i: usize) -> String {
    format!("{prefix}{}", zh_digit_word(i))
}

fn en_ctor(ty: &str, prefix: &str, i: usize) -> String {
    format!("{ty}.{prefix}{i}")
}

fn bool_zh(b: bool) -> &'static str {
    if b { "真然" } else { "假然" }
}

fn gwen_header(family: CounterexampleFamily) -> String {
    format!(
        "篇 {} 「{}」 「{}」。\n\
         \n\
         // 由 daoli_wen_skin::classical::general::counterexample 穷举综合生成（纯「理」壁，零公设，双语同核）。\n\
         记法 中缀 〔a〕 = 〔b〕 := (@ 同 省阶(〔a〕)) 省型(〔a〕) 〔a〕 〔b〕。\n\
         记法 前缀 ¬ 〔P〕 := 非 〔P〕。\n\
         记法 中缀 〔P〕 ∧ 〔Q〕 := 合 〔P〕 〔Q〕。\n\
         记法 中缀 〔P〕 ↔ 〔Q〕 := 合 (〔P〕 → 〔Q〕) (〔Q〕 → 〔P〕)。\n\
         定读 = 先于 ∧。\n\
         定读 ∧ 右结合。\n\
         定读 ∧ 先于 ↔。\n\
         定读 ↔ 不结合。\n\
         定读 = 不结合。\n\n",
        family.chapter_id(),
        family.zh_title(),
        family.en_title(),
    )
}

fn emit_inductive_fin(
    out: &mut String,
    zh_ty: &str,
    en_ty: &str,
    zh_rec: &str,
    en_rec: &str,
    zh_pref: &str,
    en_pref: &str,
    n: usize,
) {
    out.push_str(&format!("立型 {zh_ty}|{en_ty} 归 {zh_rec}|{en_rec} : Type 0\n"));
    for i in 0..n {
        let sep = if i + 1 == n { "。" } else { "" };
        out.push_str(&format!(
            "  | 构 {}|{} : {zh_ty}{sep}\n",
            zh_ctor(zh_pref, i),
            en_ctor(en_ty, en_pref, i)
        ));
    }
    out.push('\n');
}

fn emit_match_fin(
    out: &mut String,
    scrut: &str,
    motive_arg: &str,
    zh_ty: &str,
    motive_ret: &str,
    zh_pref: &str,
    n: usize,
    mut arm_fn: impl FnMut(usize) -> String,
) {
    out.push_str(&format!(
        "析 {scrut} 归 (λ ({motive_arg} : {zh_ty}) => {motive_ret}) {{\n"
    ));
    for i in 0..n {
        out.push_str(&format!(
            "    | {} () => {}\n",
            zh_ctor(zh_pref, i),
            arm_fn(i)
        ));
    }
    out.push_str("  }");
}

fn emit_flag_def(
    out: &mut String,
    zh_name: &str,
    en_name: &str,
    zh_ty: &str,
    zh_pref: &str,
    n: usize,
    mut pred: impl FnMut(usize) -> bool,
) {
    out.push_str(&format!("定义 {zh_name}|{en_name} (s : {zh_ty}) : 然否 :=\n  "));
    emit_match_fin(out, "s", "_", zh_ty, "然否", zh_pref, n, |i| {
        String::from(bool_zh(pred(i)))
    });
    out.push_str("。\n\n");
}

/// Emit a self-contained pure-`理` bilingual `.gwen` witness document.
pub fn emit_gwen(family: CounterexampleFamily, witness: &WitnessPayload) -> String {
    let mut out = gwen_header(family);
    match witness {
        WitnessPayload::NonSymmetricMonoidOrbit(w) => emit_gwen_monoid_orbit(&mut out, w),
        WitnessPayload::LeakyCarrierExpansion(w) => emit_gwen_leaky_expansion(&mut out, w),
        WitnessPayload::PrefixSplitMonitorFailure(w) => emit_gwen_prefix_split(&mut out, w),
        WitnessPayload::NonCommutingGeneratorsBreakConservation(w) => {
            emit_gwen_non_commuting(&mut out, w)
        }
        WitnessPayload::BrokenDiscreteNoether(w) => emit_gwen_broken_noether(&mut out, w),
    }
    out
}

fn emit_reach_step_proof(step_fn: &[usize], zh_pref: &str, src: usize, steps: usize) -> String {
    if steps == 0 {
        return format!("同反({})", zh_ctor(zh_pref, src));
    }
    // Find state just before the final step.
    let mut prev = src;
    for _ in 0..(steps - 1) {
        prev = step_fn[prev];
    }
    let dst = step_fn[prev];
    let ih = emit_reach_step_proof(step_fn, zh_pref, src, steps - 1);
    let prev_c = zh_ctor(zh_pref, prev);
    let dst_c = zh_ctor(zh_pref, dst);
    format!(
        "(@ 有立 1) 态 (λ (m : 态) => 步达 {} {} m ∧ 步 m = {dst_c}) {prev_c} \
         (合立 (步达 {} {} {prev_c}) (步 {prev_c} = {dst_c}) ({ih}) (同反({dst_c})))",
        steps - 1,
        zh_ctor(zh_pref, src),
        steps - 1,
        zh_ctor(zh_pref, src),
    )
}

fn emit_gwen_monoid_orbit(out: &mut String, w: &NonSymmetricMonoidOrbitWitness) {
    let n = w.carrier_size;
    let src_c = zh_ctor("态", w.src);
    let dst_c = zh_ctor("态", w.dst);
    let ca_c = zh_ctor("态", w.collision_a);
    let cb_c = zh_ctor("态", w.collision_b);

    out.push_str(&format!(
        "// 综合发现：n = {n}, f = {:?}, src = {}, dst = {}, steps = {}, collision = ({}, {})\n",
        w.step_fn, w.src, w.dst, w.forward_steps, w.collision_a, w.collision_b
    ));
    emit_inductive_fin(out, "态", "State", "态归", "State.rec", "态", "s", n);

    out.push_str("定义 步|step (s : 态) : 态 :=\n  ");
    emit_match_fin(out, "s", "_", "态", "态", "态", n, |i| {
        zh_ctor("态", w.step_fn[i])
    });
    out.push_str("。\n\n");

    out.push_str(
        "定义 步达|Reach (k : 数) : 态 → 态 → 理境 :=\n  \
         析 k 归 (λ (_ : 数) => 态 → 态 → 理境) {\n    \
           | 数零 () => λ (a : 态) (b : 态) => a = b\n    \
           | 数继 (_j ih) => λ (a : 态) (b : 态) => ∃ (m : 态), ih a m ∧ 步 m = b\n  \
         }。\n\n\
         定义 可达|CanReach (a : 态) (b : 态) : 理境 := ∃ (k : 数), 步达 k a b。\n\n",
    );

    emit_flag_def(out, "闭旗", "in_closed_flag", "态", "态", n, |i| w.closed_set[i]);
    emit_flag_def(out, "撞旗", "collision_flag", "态", "态", n, |i| i == w.collision_a);
    out.push_str("定义 闭集|InClosed (s : 态) : 理境 := 闭旗 s = 真然。\n\n");

    out.push_str("律曰 闭集守步|closed_step_pres (s : 态) (hs : 闭集 s) : 闭集 (步 s)\n  证 :=\n  ");
    emit_match_fin(out, "s", "t", "态", "闭集 t → 闭集 (步 t)", "态", n, |i| {
        if w.closed_set[i] {
            String::from("λ (_h : 真然 = 真然) => 同反(真然)")
        } else {
            format!(
                "λ (h : 假然 = 真然) => 空消命 (闭集 (步 {})) (真异假 (同对(h)))",
                zh_ctor("态", i)
            )
        }
    });
    out.push_str(" hs。\n\n");

    out.push_str(
        "律曰 闭集沿步|closed_reach_pres (k : 数) :\n  \
         ∀ (a : 态) (b : 态), 步达 k a b → 闭集 a → 闭集 b\n  \
         证 :=\n  \
           (@ 数归 0)\n    \
             (λ (j : 数) => ∀ (a : 态) (b : 态), 步达 j a b → 闭集 a → 闭集 b)\n    \
             (λ (a : 态) (b : 态) (heq : a = b) (ha : 闭集 a) => 同延(闭集, heq, ha))\n    \
             (λ (j : 数)\n       \
                (ih : ∀ (a : 态) (b : 态), 步达 j a b → 闭集 a → 闭集 b)\n       \
                (a : 态) (b : 态)\n       \
                (hstep : ∃ (m : 态), 步达 j a m ∧ 步 m = b)\n       \
                (ha : 闭集 a) =>\n      \
                拆 hstep 得 (m, hm, hmb);\n      \
                同延(闭集, hmb, 闭集守步 m (ih a m hm ha)))\n    \
             k。\n\n",
    );

    let reach_pf = emit_reach_step_proof(&w.step_fn, "态", w.src, w.forward_steps);
    out.push_str(&format!(
        "律曰 正向可达|forward_reach : 可达 {src_c} {dst_c}\n  \
         证 :=\n    (@ 有立 1) 数 (λ (k : 数) => 步达 k {src_c} {dst_c}) {}\n      ({reach_pf})。\n\n",
        w.forward_steps
    ));

    out.push_str(&format!(
        "律曰 反向不可达|backward_unreach : ¬ (可达 {dst_c} {src_c})\n  \
         证 :=\n    \
           λ (h : 可达 {dst_c} {src_c}) =>\n      \
             拆 h 得 (k, hk);\n      \
             真异假 (同对(闭集沿步 k {dst_c} {src_c} hk (同反(真然))))。\n\n"
    ));

    out.push_str(&format!(
        "律曰 无左逆|no_left_inv : ¬ (∃ (inv : 态 → 态), ∀ (z : 态), inv (步 z) = z)\n  \
         证 :=\n    \
           λ (hInv : ∃ (inv : 态 → 态), ∀ (z : 态), inv (步 z) = z) =>\n      \
             拆 hInv 得 (inv, hL);\n      \
             真异假 (同映(撞旗, 同传(同对(hL {ca_c}), hL {cb_c})))。\n\n"
    ));

    out.push_str(&format!(
        "律曰 幺轨非对称见证|monoid_orbit_asymm_witness :\n  \
           可达 {src_c} {dst_c} ∧\n  \
           ((¬ (可达 {dst_c} {src_c})) ∧\n   \
            (¬ (∃ (inv : 态 → 态), ∀ (z : 态), inv (步 z) = z)))\n  \
         证 :=\n    \
           合立\n      \
             (可达 {src_c} {dst_c})\n      \
             ((¬ (可达 {dst_c} {src_c})) ∧ (¬ (∃ (inv : 态 → 态), ∀ (z : 态), inv (步 z) = z)))\n      \
             正向可达\n      \
             (合立\n        \
               (¬ (可达 {dst_c} {src_c}))\n        \
               (¬ (∃ (inv : 态 → 态), ∀ (z : 态), inv (步 z) = z))\n        \
               反向不可达\n        \
               无左逆)。\n"
    ));
}

fn emit_gwen_leaky_expansion(out: &mut String, w: &LeakyCarrierExpansionWitness) {
    let old_n = w.old_size;
    let new_n = w.new_size;
    let leak_old = zh_ctor("旧", w.leak_src);
    let bad_new = zh_ctor("扩", w.bad_new);
    let back_old = zh_ctor("扩", w.back_dst);

    out.push_str(&format!(
        "// 综合发现：old_size = {old_n}, new_size = {new_n}, step_fn = {:?}, pred = {:?}, leak = {} -> {} -> {}\n",
        w.step_fn, w.pred, w.leak_src, w.bad_new, w.back_dst
    ));
    emit_inductive_fin(out, "旧态", "OldState", "旧态归", "OldState.rec", "旧", "o", old_n);
    emit_inductive_fin(out, "扩态", "ExpState", "扩态归", "ExpState.rec", "扩", "e", new_n);

    out.push_str("定义 嵌|embed (x : 旧态) : 扩态 :=\n  ");
    emit_match_fin(out, "x", "_", "旧态", "扩态", "旧", old_n, |i| {
        zh_ctor("扩", i)
    });
    out.push_str("。\n\n");

    out.push_str("定义 旧步|old_step (x : 旧态) : 旧态 :=\n  ");
    emit_match_fin(out, "x", "_", "旧态", "旧态", "旧", old_n, |i| {
        zh_ctor("旧", w.old_step_fn[i])
    });
    out.push_str("。\n\n");

    out.push_str("定义 扩步|exp_step (s : 扩态) : 扩态 :=\n  ");
    emit_match_fin(out, "s", "_", "扩态", "扩态", "扩", new_n, |i| {
        zh_ctor("扩", w.step_fn[i])
    });
    out.push_str("。\n\n");

    emit_flag_def(out, "旧卫旗", "old_pred_flag", "旧态", "旧", old_n, |i| w.pred[i]);
    emit_flag_def(out, "扩卫旗", "exp_pred_flag", "扩态", "扩", new_n, |i| w.pred[i]);
    out.push_str(
        "定义 旧卫|OldSafe (x : 旧态) : 理境 := 旧卫旗 x = 真然。\n\
         定义 扩卫|ExpSafe (s : 扩态) : 理境 := 扩卫旗 s = 真然。\n\n\
         定义 步达|Reach 设阶 u (S : Type u) (step : S → S) (k : 数) : S → S → 理境 :=\n  \
           析 k 归 (λ (_ : 数) => S → S → 理境) {\n    \
             | 数零 () => λ (a : S) (b : S) => a = b\n    \
             | 数继 (_j ih) => λ (a : S) (b : S) => ∃ (m : S), ih a m ∧ step m = b\n  \
           }。\n\n\
         定义 永活|AlwaysSafe 设阶 u (S : Type u) (step : S → S) (Safe : S → 理境) (s : S) : 理境 :=\n  \
           ∀ (k : 数) (t : S), (@ 步达 u) S step k s t → Safe t。\n\n",
    );

    out.push_str("律曰 旧卫守步|old_pred_step (x : 旧态) (hx : 旧卫 x) : 旧卫 (旧步 x)\n  证 :=\n  ");
    emit_match_fin(out, "x", "a", "旧态", "旧卫 a → 旧卫 (旧步 a)", "旧", old_n, |_| {
        String::from("λ (_h : 真然 = 真然) => 同反(真然)")
    });
    out.push_str(" hx。\n\n");

    out.push_str(&format!(
        "律曰 旧态永活|old_src_viable : (@ 永活 0) 旧态 旧步 旧卫 {leak_old}\n  \
         证 :=\n    \
           (@ 数归 0)\n      \
             (λ (k : 数) => ∀ (t : 旧态), (@ 步达 0) 旧态 旧步 k {leak_old} t → 旧卫 t)\n      \
             (λ (t : 旧态) (heq : {leak_old} = t) => 同延(旧卫, heq, 同反(真然)))\n      \
             (λ (k : 数)\n         \
                (ih : ∀ (t : 旧态), (@ 步达 0) 旧态 旧步 k {leak_old} t → 旧卫 t)\n         \
                (t : 旧态)\n         \
                (hstep : ∃ (m : 旧态), (@ 步达 0) 旧态 旧步 k {leak_old} m ∧ 旧步 m = t) =>\n        \
                拆 hstep 得 (m, hm, hmt);\n        \
                同延(旧卫, hmt, 旧卫守步 m (ih m hm)))。\n\n"
    ));

    out.push_str(
        "律曰 扩卫保旧等价|exp_pred_iff_old : ∀ (x : 旧态), 扩卫 (嵌 x) ↔ 旧卫 x\n  \
         证 :=\n    λ (x : 旧态) =>\n      ",
    );
    emit_match_fin(out, "x", "a", "旧态", "扩卫 (嵌 a) ↔ 旧卫 a", "旧", old_n, |i| {
        let ai = zh_ctor("旧", i);
        format!(
            "合立 (扩卫 (嵌 {ai}) → 旧卫 {ai}) (旧卫 {ai} → 扩卫 (嵌 {ai})) \
             (λ (h : 扩卫 (嵌 {ai})) => h) (λ (h : 旧卫 {ai}) => h)"
        )
    });
    out.push_str("。\n\n");

    out.push_str(&format!(
        "律曰 扩域失旧活|leaky_breaks_viability :\n  \
           ¬ ((@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old}))\n  \
         证 :=\n    \
           λ (hLive : (@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old})) =>\n      \
             真异假 (同对(hLive 1 {bad_new}\n        \
               ((@ 有立 1) 扩态\n          \
                 (λ (m : 扩态) => (嵌 {leak_old} = m) ∧ (扩步 m = {bad_new}))\n          \
                 (嵌 {leak_old})\n          \
                 (合立 (嵌 {leak_old} = 嵌 {leak_old}) (扩步 (嵌 {leak_old}) = {bad_new})\n            \
                   (同反(嵌 {leak_old})) (同反({bad_new}))))))。\n\n"
    ));

    out.push_str(&format!(
        "律曰 漏边破旧活|leaky_carrier_expansion_witness :\n  \
           ((@ 永活 0) 旧态 旧步 旧卫 {leak_old}) ∧\n  \
           ((∀ (x : 旧态), 扩卫 (嵌 x) ↔ 旧卫 x) ∧\n   \
            ((扩步 {bad_new} = {back_old}) ∧\n    \
             (¬ ((@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old})))))\n  \
         证 :=\n    \
           合立\n      \
             ((@ 永活 0) 旧态 旧步 旧卫 {leak_old})\n      \
             ((∀ (x : 旧态), 扩卫 (嵌 x) ↔ 旧卫 x) ∧\n       \
              ((扩步 {bad_new} = {back_old}) ∧\n        \
               (¬ ((@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old})))))\n      \
             旧态永活\n      \
             (合立\n        \
               (∀ (x : 旧态), 扩卫 (嵌 x) ↔ 旧卫 x)\n        \
               ((扩步 {bad_new} = {back_old}) ∧ (¬ ((@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old}))))\n        \
               扩卫保旧等价\n        \
               (合立\n          \
                 (扩步 {bad_new} = {back_old})\n          \
                 (¬ ((@ 永活 0) 扩态 扩步 扩卫 (嵌 {leak_old})))\n          \
                 (同反({back_old}))\n          \
                 扩域失旧活))。\n"
    ));
}

fn emit_gwen_prefix_split(out: &mut String, w: &PrefixSplitMonitorFailureWitness) {
    out.push_str(&format!(
        "// 综合发现：trace_len = {}, alphabet_size = {}, prefix_len = {}, t1 = {:?}, t2 = {:?}\n",
        w.trace_len, w.alphabet_size, w.prefix_len, w.t1, w.t2
    ));
    emit_inductive_fin(out, "符", "Sym", "符归", "Sym.rec", "符", "a", w.alphabet_size);

    out.push_str("定义 符判同|sym_eq (x : 符) (y : 符) : 然否 :=\n  ");
    emit_match_fin(out, "x", "_", "符", "然否", "符", w.alphabet_size, |i| {
        let mut inner = String::new();
        emit_match_fin(&mut inner, "y", "_", "符", "然否", "符", w.alphabet_size, |j| {
            String::from(bool_zh(i == j))
        });
        inner
    });
    out.push_str("。\n\n");

    // Prefix inductive with `prefix_len` symbol fields.
    out.push_str("立型 前缀|Prefix 归 前缀归|Prefix.rec : Type 0\n  | 构 前立|Prefix.mk");
    for i in 0..w.prefix_len {
        out.push_str(&format!(" (p{i} : 符)"));
    }
    out.push_str(" : 前缀。\n\n");

    // Trace inductive with `trace_len` symbol fields.
    out.push_str("立型 轨|Trace 归 轨归|Trace.rec : Type 0\n  | 构 轨立|Trace.mk");
    for i in 0..w.trace_len {
        out.push_str(&format!(" (s{i} : 符)"));
    }
    out.push_str(" : 轨。\n\n");

    // `prefix_of : Trace -> Prefix`
    out.push_str("定义 取前|prefix_of (t : 轨) : 前缀 :=\n  析 t 归 (λ (_ : 轨) => 前缀) {\n    | 轨立 (");
    for i in 0..w.trace_len {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(&format!("x{i}"));
    }
    out.push_str(") => 前立");
    for i in 0..w.prefix_len {
        out.push_str(&format!(" x{i}"));
    }
    out.push_str("\n  }。\n\n");

    // `safe_flag(t) := trace_eq(t, t1)` (the exact synthesized singleton safety table).
    out.push_str("定义 安旗|safe_flag (t : 轨) : 然否 :=\n  析 t 归 (λ (_ : 轨) => 然否) {\n    | 轨立 (");
    for i in 0..w.trace_len {
        if i > 0 {
            out.push(' ');
        }
        out.push_str(&format!("x{i}"));
    }
    out.push_str(") => ");
    let mut expr = format!("符判同 x{} {}", w.trace_len - 1, zh_ctor("符", w.t1[w.trace_len - 1]));
    for i in (0..(w.trace_len - 1)).rev() {
        expr = format!("然合 (符判同 x{i} {}) ({expr})", zh_ctor("符", w.t1[i]));
    }
    out.push_str(&expr);
    out.push_str("\n  }。\n\n");

    out.push_str("定义 安谓|Safe (t : 轨) : 理境 := 安旗 t = 真然。\n\n");

    let mut t1_expr = String::from("轨立");
    let mut t2_expr = String::from("轨立");
    let mut pref_expr = String::from("前立");
    for i in 0..w.trace_len {
        t1_expr.push_str(&format!(" {}", zh_ctor("符", w.t1[i])));
        t2_expr.push_str(&format!(" {}", zh_ctor("符", w.t2[i])));
        if i < w.prefix_len {
            pref_expr.push_str(&format!(" {}", zh_ctor("符", w.t1[i])));
        }
    }
    out.push_str(&format!(
        "定义 迹甲|trace_one : 轨 := {t1_expr}。\n\
         定义 迹乙|trace_two : 轨 := {t2_expr}。\n\n\
         律曰 前缀分裂见证|prefix_split_pair :\n  \
           (取前 迹甲 = 取前 迹乙) ∧ (安谓 迹甲 ∧ (¬ (安谓 迹乙)))\n  \
         证 :=\n    \
           合立\n      \
             (取前 迹甲 = 取前 迹乙)\n      \
             (安谓 迹甲 ∧ (¬ (安谓 迹乙)))\n      \
             (同反({pref_expr}))\n      \
             (合立\n        \
               (安谓 迹甲)\n        \
               (¬ (安谓 迹乙))\n        \
               (同反(真然))\n        \
               (λ (h : 假然 = 真然) => 真异假 (同对(h))))。\n\n\
         律曰 无精确前缀证|no_exact_prefix_cert :\n  \
           ¬ (∃ (cert : 前缀 → 理境), ∀ (t : 轨), 安谓 t ↔ cert (取前 t))\n  \
         证 :=\n    \
           λ (hCert : ∃ (cert : 前缀 → 理境), ∀ (t : 轨), 安谓 t ↔ cert (取前 t)) =>\n      \
             拆 hCert 得 (cert, hClf);\n      \
             拆 前缀分裂见证 得 (hPreEq, hSafe1, hNotSafe2);\n      \
             hNotSafe2\n        \
               (合右 (安谓 迹乙 → cert (取前 迹乙)) (cert (取前 迹乙) → 安谓 迹乙)\n          \
                 (hClf 迹乙)\n          \
                 (同延(cert, hPreEq,\n            \
                   合左 (安谓 迹甲 → cert (取前 迹甲)) (cert (取前 迹甲) → 安谓 迹甲)\n              \
                     (hClf 迹甲) hSafe1)))。\n"
    ));
}

fn emit_gwen_non_commuting(out: &mut String, w: &NonCommutingGeneratorsWitness) {
    let n = w.carrier_size;
    let oa = zh_ctor("态", w.obs_a);
    let ob = zh_ctor("态", w.obs_b);
    let nc = zh_ctor("态", w.non_comm_x);
    let brk = zh_ctor("态", w.break_x);
    let onc = zh_ctor("态", w.obs_non_comm_x);
    let fg_nc = w.gen_f[w.gen_g[w.non_comm_x]];

    out.push_str(&format!(
        "// 综合发现：n = {n}, f = {:?}, g = {:?}, obs = {:?}, non_comm_x = {}, break_x = {}, obs_non_comm_x = {}\n",
        w.gen_f, w.gen_g, w.obs, w.non_comm_x, w.break_x, w.obs_non_comm_x
    ));
    emit_inductive_fin(out, "态", "State", "态归", "State.rec", "态", "s", n);

    out.push_str("定义 生甲|gen_f (s : 态) : 态 :=\n  ");
    emit_match_fin(out, "s", "_", "态", "态", "态", n, |i| zh_ctor("态", w.gen_f[i]));
    out.push_str("。\n\n");

    out.push_str("定义 生乙|gen_g (s : 态) : 态 :=\n  ");
    emit_match_fin(out, "s", "_", "态", "态", "态", n, |i| zh_ctor("态", w.gen_g[i]));
    out.push_str("。\n\n");

    emit_flag_def(out, "观", "obs", "态", "态", n, |i| w.obs[i]);
    emit_flag_def(out, "别旗", "fg_flag", "态", "态", n, |i| i == fg_nc);

    let ref_bool = |lhs: bool, h_expr: &str| -> String {
        if lhs {
            format!("真异假 ({h_expr})")
        } else {
            format!("真异假 (同对({h_expr}))")
        }
    };

    out.push_str(&format!(
        "律曰 观非恒|obs_non_const : ¬ (观 {oa} = 观 {ob})\n  \
         证 := λ (h : 观 {oa} = 观 {ob}) => {}。\n\n",
        ref_bool(w.obs[w.obs_a], "h")
    ));

    out.push_str("律曰 甲守观|gen_f_conserves_obs : ∀ (s : 态), 观 (生甲 s) = 观 s\n  证 :=\n    λ (s : 态) =>\n      ");
    emit_match_fin(out, "s", "t", "态", "观 (生甲 t) = 观 t", "态", n, |i| {
        format!("同反({})", bool_zh(w.obs[i]))
    });
    out.push_str("。\n\n");

    out.push_str(&format!(
        "律曰 甲乙不对易|gens_non_commuting : ¬ (生甲 (生乙 {nc}) = 生乙 (生甲 {nc}))\n  \
         证 := λ (h : 生甲 (生乙 {nc}) = 生乙 (生甲 {nc})) => 真异假 (同映(别旗, h))。\n\n"
    ));

    out.push_str(&format!(
        "律曰 乙破观|gen_g_breaks_obs : ¬ (观 (生乙 {brk}) = 观 {brk})\n  \
         证 := λ (h : 观 (生乙 {brk}) = 观 {brk}) => {}。\n\n",
        ref_bool(w.obs[w.gen_g[w.break_x]], "h")
    ));

    out.push_str(&format!(
        "律曰 不对易破观|obs_non_comm_at : ¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc})))\n  \
         证 := λ (h : 观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc}))) => {}。\n\n",
        ref_bool(w.obs[w.gen_f[w.gen_g[w.obs_non_comm_x]]], "h")
    ));

    out.push_str(&format!(
        "律曰 不对易破守恒见证|non_commuting_breaks_conservation_witness :\n  \
           (¬ (观 {oa} = 观 {ob})) ∧\n  \
           ((∀ (s : 态), 观 (生甲 s) = 观 s) ∧\n   \
            ((¬ (生甲 (生乙 {nc}) = 生乙 (生甲 {nc}))) ∧\n    \
             ((¬ (观 (生乙 {brk}) = 观 {brk})) ∧\n     \
              (¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc})))))))\n  \
         证 :=\n    \
           合立 (¬ (观 {oa} = 观 {ob}))\n      \
             ((∀ (s : 态), 观 (生甲 s) = 观 s) ∧ ((¬ (生甲 (生乙 {nc}) = 生乙 (生甲 {nc}))) ∧ ((¬ (观 (生乙 {brk}) = 观 {brk})) ∧ (¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc})))))))\n      \
             观非恒\n      \
             (合立 (∀ (s : 态), 观 (生甲 s) = 观 s)\n        \
               ((¬ (生甲 (生乙 {nc}) = 生乙 (生甲 {nc}))) ∧ ((¬ (观 (生乙 {brk}) = 观 {brk})) ∧ (¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc}))))))\n        \
               甲守观\n        \
               (合立 (¬ (生甲 (生乙 {nc}) = 生乙 (生甲 {nc})))\n          \
                 ((¬ (观 (生乙 {brk}) = 观 {brk})) ∧ (¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc})))))\n          \
                 甲乙不对易\n          \
                 (合立 (¬ (观 (生乙 {brk}) = 观 {brk}))\n            \
                   (¬ (观 (生甲 (生乙 {onc})) = 观 (生乙 (生甲 {onc}))))\n            \
                   乙破观\n            \
                   不对易破观)))。\n"
    ));
}

fn emit_gwen_broken_noether(out: &mut String, w: &BrokenDiscreteNoetherWitness) {
    let n = w.group_order;
    let p = w.period;
    let e0 = zh_ctor("元", 0);
    let bt = w.sym_break_t;
    let bt_sum = (w.d1[bt] + w.d2[bt]) % n;

    out.push_str(&format!(
        "// 综合发现：group_order = {n}, period = {p}, shift = {}, d1 = {:?}, d2 = {:?}, sym_break_t = {bt}\n",
        w.shift, w.d1, w.d2
    ));
    emit_inductive_fin(out, "环元", "Elem", "环元归", "Elem.rec", "元", "e", n);
    emit_inductive_fin(out, "位序", "Slot", "位序归", "Slot.rec", "位", "p", p);

    // Modular addition table
    out.push_str("定义 环加|zadd (a : 环元) (b : 环元) : 环元 :=\n  ");
    emit_match_fin(out, "a", "_", "环元", "环元", "元", n, |i| {
        let mut inner = String::new();
        emit_match_fin(&mut inner, "b", "_", "环元", "环元", "元", n, |j| {
            zh_ctor("元", (i + j) % n)
        });
        inner
    });
    out.push_str("。\n\n");

    // Modular negation table
    out.push_str("定义 环负|zneg (a : 环元) : 环元 :=\n  ");
    emit_match_fin(out, "a", "_", "环元", "环元", "元", n, |i| {
        zh_ctor("元", (n - i) % n)
    });
    out.push_str("。\n\n");

    emit_flag_def(out, "非零旗", "nonzero_flag", "环元", "元", n, |i| i != 0);
    emit_flag_def(out, "荷一旗", "charge1_flag", "环元", "元", n, |i| i == w.d2[1 % p]);

    // Finite abelian group axioms & proofs for ℤ/nℤ
    out.push_str(
        "定义 加群公理|AbGroupAxioms (V : Type 0) (add : V → V → V) (neg : V → V) (zero : V) : 理境 :=\n  \
           (∀ (a : V) (b : V) (c : V), add (add a b) c = add a (add b c)) ∧\n  \
           ((∀ (a : V) (b : V), add a b = add b a) ∧\n   \
            ((∀ (a : V), add zero a = a) ∧\n    \
             (∀ (a : V), add (neg a) a = zero)))。\n\n",
    );

    out.push_str(
        "律曰 环加结合|zadd_assoc (a : 环元) (b : 环元) (c : 环元) :\n  \
           环加 (环加 a b) c = 环加 a (环加 b c)\n  \
         证 :=\n    ",
    );
    emit_match_fin(out, "a", "x", "环元", "环加 (环加 x b) c = 环加 x (环加 b c)", "元", n, |i| {
        let mut mid = String::new();
        emit_match_fin(
            &mut mid,
            "b",
            "y",
            "环元",
            &format!(
                "环加 (环加 {} y) c = 环加 {} (环加 y c)",
                zh_ctor("元", i),
                zh_ctor("元", i)
            ),
            "元",
            n,
            |j| {
                let mut inner = String::new();
                emit_match_fin(
                    &mut inner,
                    "c",
                    "z",
                    "环元",
                    &format!(
                        "环加 (环加 {} {}) z = 环加 {} (环加 {} z)",
                        zh_ctor("元", i),
                        zh_ctor("元", j),
                        zh_ctor("元", i),
                        zh_ctor("元", j)
                    ),
                    "元",
                    n,
                    |k| format!("同反({})", zh_ctor("元", (i + j + k) % n)),
                );
                inner
            },
        );
        mid
    });
    out.push_str("。\n\n");

    out.push_str(
        "律曰 环加交换|zadd_comm (a : 环元) (b : 环元) : 环加 a b = 环加 b a\n  \
         证 :=\n    ",
    );
    emit_match_fin(out, "a", "x", "环元", "环加 x b = 环加 b x", "元", n, |i| {
        let mut inner = String::new();
        emit_match_fin(
            &mut inner,
            "b",
            "y",
            "环元",
            &format!("环加 {} y = 环加 y {}", zh_ctor("元", i), zh_ctor("元", i)),
            "元",
            n,
            |j| format!("同反({})", zh_ctor("元", (i + j) % n)),
        );
        inner
    });
    out.push_str("。\n\n");

    out.push_str(&format!(
        "律曰 环加左幺|zadd_zero_l (a : 环元) : 环加 {e0} a = a\n  证 :=\n    "
    ));
    emit_match_fin(out, "a", "x", "环元", &format!("环加 {e0} x = x"), "元", n, |i| {
        format!("同反({})", zh_ctor("元", i))
    });
    out.push_str("。\n\n");

    out.push_str(&format!(
        "律曰 环加左负|zadd_neg_l (a : 环元) : 环加 (环负 a) a = {e0}\n  证 :=\n    "
    ));
    emit_match_fin(out, "a", "x", "环元", &format!("环加 (环负 x) x = {e0}"), "元", n, |_| {
        format!("同反({e0})")
    });
    out.push_str("。\n\n");

    out.push_str(&format!(
        "律曰 环成加群|z_ab_group : 加群公理 环元 环加 环负 {e0}\n  \
         证 :=\n    \
           合立 (∀ (a : 环元) (b : 环元) (c : 环元), 环加 (环加 a b) c = 环加 a (环加 b c))\n      \
             ((∀ (a : 环元) (b : 环元), 环加 a b = 环加 b a) ∧\n       \
              ((∀ (a : 环元), 环加 {e0} a = a) ∧ (∀ (a : 环元), 环加 (环负 a) a = {e0})))\n      \
             环加结合\n      \
             (合立 (∀ (a : 环元) (b : 环元), 环加 a b = 环加 b a)\n        \
               ((∀ (a : 环元), 环加 {e0} a = a) ∧ (∀ (a : 环元), 环加 (环负 a) a = {e0}))\n        \
               环加交换\n        \
               (合立 (∀ (a : 环元), 环加 {e0} a = a)\n          \
                 (∀ (a : 环元), 环加 (环负 a) a = {e0})\n          \
                 环加左幺\n          \
                 环加左负))。\n\n"
    ));

    // Periodic slot map and variations d1, d2
    out.push_str("定义 位进|slot_next (s : 位序) : 位序 :=\n  ");
    emit_match_fin(out, "s", "_", "位序", "位序", "位", p, |i| zh_ctor("位", (i + 1) % p));
    out.push_str("。\n\n");

    out.push_str(&format!(
        "定义 位之|slot_of (t : 数) : 位序 :=\n  \
           析 t 归 (λ (_ : 数) => 位序) {{\n    \
             | 数零 () => {}\n    \
             | 数继 (_k ih) => 位进 ih\n  }}。\n\n",
        zh_ctor("位", 0)
    ));

    out.push_str("定义 变甲位|d1_slot (s : 位序) : 环元 :=\n  ");
    emit_match_fin(out, "s", "_", "位序", "环元", "位", p, |i| zh_ctor("元", w.d1[i]));
    out.push_str("。\n\n");

    out.push_str("定义 变乙位|d2_slot (s : 位序) : 环元 :=\n  ");
    emit_match_fin(out, "s", "_", "位序", "环元", "位", p, |i| zh_ctor("元", w.d2[i]));
    out.push_str("。\n\n");

    out.push_str(&format!(
        "定义 变甲|d1 (t : 数) : 环元 := 变甲位 (位之 t)。\n\
         定义 变乙|d2 (t : 数) : 环元 := 变乙位 (位之 t)。\n\n\
         定义 离散欧拉|DiscreteEL : 理境 := ∀ (t : 数), 环加 (变乙 t) (变甲 (数继 t)) = {e0}。\n\
         定义 一步对称|StepSymmetry : 理境 := ∀ (t : 数), 环加 (变甲 t) (变乙 t) = {e0}。\n\n"
    ));

    out.push_str(&format!(
        "律曰 离散欧拉成立|discrete_el_holds : 离散欧拉\n  证 :=\n    λ (t : 数) =>\n      "
    ));
    emit_match_fin(
        out,
        "(位之 t)",
        "s",
        "位序",
        &format!("环加 (变乙位 s) (变甲位 (位进 s)) = {e0}"),
        "位",
        p,
        |_| format!("同反({e0})"),
    );
    out.push_str("。\n\n");

    let bt_e = zh_ctor("元", bt_sum);
    out.push_str(&format!(
        "律曰 一步对称破缺|step_symmetry_broken : ¬ 一步对称\n  \
         证 :=\n    \
           λ (hSym : 一步对称) =>\n      \
             真异假 (同映(非零旗, hSym {bt}))。\n\n\
         律曰 诺特荷不守恒|noether_charge_not_conserved : ¬ (变乙 1 = 变乙 0)\n  \
         证 :=\n    \
           λ (hEq : 变乙 1 = 变乙 0) =>\n      \
             真异假 (同映(荷一旗, hEq))。\n\n\
         // 备注：环加 (变甲 {bt}) (变乙 {bt}) = {bt_e} ≠ {e0}\n\
         律曰 破缺不守恒见证|broken_discrete_noether_witness :\n  \
           (加群公理 环元 环加 环负 {e0}) ∧\n  \
           (离散欧拉 ∧ ((¬ 一步对称) ∧ (¬ (变乙 1 = 变乙 0))))\n  \
         证 :=\n    \
           合立 (加群公理 环元 环加 环负 {e0})\n      \
             (离散欧拉 ∧ ((¬ 一步对称) ∧ (¬ (变乙 1 = 变乙 0))))\n      \
             环成加群\n      \
             (合立 离散欧拉 ((¬ 一步对称) ∧ (¬ (变乙 1 = 变乙 0)))\n        \
               离散欧拉成立\n        \
               (合立 (¬ 一步对称) (¬ (变乙 1 = 变乙 0))\n          \
                 一步对称破缺\n          \
                 诺特荷不守恒))。\n"
    ));
}

// ============================================================================
// Self-contained zero-axiom (`#[]`) `Init`-only Lean 4 emitter
// ============================================================================

fn emit_lean_inductive(name: &str, prefix: &str, n: usize) -> String {
    let mut s = format!("inductive {name} where\n");
    for i in 0..n {
        s.push_str(&format!("  | {prefix}{i}\n"));
    }
    s
}

fn emit_lean_ctor_fn(
    name: &str,
    dom_ty: &str,
    dom_pref: &str,
    cod_ty: &str,
    cod_pref: &str,
    vals: &[usize],
) -> String {
    let mut s = format!("def {name} : {dom_ty} → {cod_ty}\n");
    for (i, v) in vals.iter().enumerate() {
        s.push_str(&format!("  | .{dom_pref}{i} => .{cod_pref}{v}\n"));
    }
    s
}

fn emit_lean_bool_fn(name: &str, dom_ty: &str, dom_pref: &str, vals: &[bool]) -> String {
    let mut s = format!("def {name} : {dom_ty} → Bool\n");
    for (i, &v) in vals.iter().enumerate() {
        let lit = if v { "true" } else { "false" };
        s.push_str(&format!("  | .{dom_pref}{i} => {lit}\n"));
    }
    s
}

/// Emit a self-contained zero-axiom (`#[]`) `Init`-only Lean 4 witness snippet.
pub fn emit_lean(_family: CounterexampleFamily, witness: &WitnessPayload) -> String {
    match witness {
        WitnessPayload::NonSymmetricMonoidOrbit(w) => emit_lean_monoid_orbit(w),
        WitnessPayload::LeakyCarrierExpansion(w) => emit_lean_leaky_expansion(w),
        WitnessPayload::PrefixSplitMonitorFailure(w) => emit_lean_prefix_split(w),
        WitnessPayload::NonCommutingGeneratorsBreakConservation(w) => {
            emit_lean_non_commuting(w)
        }
        WitnessPayload::BrokenDiscreteNoether(w) => emit_lean_broken_noether(w),
    }
}

fn emit_lean_monoid_orbit(w: &NonSymmetricMonoidOrbitWitness) -> String {
    let n = w.carrier_size;
    let ty_def = emit_lean_inductive("State", "s", n);
    let f_def = emit_lean_ctor_fn("monoidStep", "State", "s", "State", "s", &w.step_fn);
    let closed_def = emit_lean_bool_fn("monoidClosed", "State", "s", &w.closed_set);
    let mut closed_arms = String::new();
    for (i, &in_c) in w.closed_set.iter().enumerate() {
        if in_c {
            closed_arms.push_str(&format!("  | .s{i}, _ => rfl\n"));
        } else {
            closed_arms.push_str(&format!("  | .s{i}, h => Bool.noConfusion h\n"));
        }
    }
    format!(
        "/- Synthesized minimal counterexample: NonSymmetricMonoidOrbit (n = {n}) -/\n\
         namespace DaoCeMonoidOrbit\n\n\
         {ty_def}\n\
         {f_def}\n\
         def monoidIter : Nat → State → State\n\
           | 0, x => x\n\
           | k + 1, x => monoidStep (monoidIter k x)\n\n\
         {closed_def}\n\
         theorem monoidClosedStep : ∀ s : State, monoidClosed s = true → monoidClosed (monoidStep s) = true\n\
         {closed_arms}\n\
         theorem monoidClosedIter : ∀ k : Nat, ∀ s : State, monoidClosed s = true → monoidClosed (monoidIter k s) = true\n\
           | 0, _, hs => hs\n\
           | k + 1, s, hs => monoidClosedStep (monoidIter k s) (monoidClosedIter k s hs)\n\n\
         theorem monoidOrbitForward : monoidIter {} .s{} = .s{} := rfl\n\n\
         theorem monoidOrbitBackwardUnreach : ∀ k : Nat, monoidIter k .s{} ≠ .s{} := by\n  \
           intro k hk\n  \
           have h := monoidClosedIter k .s{} rfl\n  \
           rw [hk] at h\n  \
           exact Bool.noConfusion h\n\n\
         theorem monoidNoLeftInv : ¬ ∃ inv : State → State, ∀ z : State, inv (monoidStep z) = z := by\n  \
           intro ⟨inv, hinv⟩\n  \
           have ha : inv (monoidStep .s{}) = .s{} := hinv .s{}\n  \
           have hb : inv (monoidStep .s{}) = .s{} := hinv .s{}\n  \
           exact State.noConfusion (ha.symm.trans hb)\n\n\
         theorem monoidOrbitAsymmWitness :\n    \
             (monoidIter {} .s{} = .s{}) ∧\n    \
             (∀ k : Nat, monoidIter k .s{} ≠ .s{}) ∧\n    \
             (¬ ∃ inv : State → State, ∀ z : State, inv (monoidStep z) = z) :=\n  \
           ⟨monoidOrbitForward, monoidOrbitBackwardUnreach, monoidNoLeftInv⟩\n\n\
         end DaoCeMonoidOrbit\n",
        w.forward_steps, w.src, w.dst,
        w.dst, w.src, w.dst,
        w.collision_a, w.collision_a, w.collision_a,
        w.collision_b, w.collision_b, w.collision_b,
        w.forward_steps, w.src, w.dst,
        w.dst, w.src,
    )
}

fn emit_lean_leaky_expansion(w: &LeakyCarrierExpansionWitness) -> String {
    let old_n = w.old_size;
    let new_n = w.new_size;
    let embed_vals: Vec<usize> = (0..old_n).collect();
    let old_pred: Vec<bool> = w.pred[..old_n].to_vec();
    let old_ty = emit_lean_inductive("OldState", "o", old_n);
    let exp_ty = emit_lean_inductive("ExpState", "e", new_n);
    let embed_def = emit_lean_ctor_fn("leakyEmbed", "OldState", "o", "ExpState", "e", &embed_vals);
    let old_step_def = emit_lean_ctor_fn("leakyOldStep", "OldState", "o", "OldState", "o", &w.old_step_fn);
    let exp_step_def = emit_lean_ctor_fn("leakyExpStep", "ExpState", "e", "ExpState", "e", &w.step_fn);
    let old_pred_def = emit_lean_bool_fn("leakyOldSafe", "OldState", "o", &old_pred);
    let exp_pred_def = emit_lean_bool_fn("leakyExpSafe", "ExpState", "e", &w.pred);
    let mut inv_arms = String::new();
    let mut guard_arms = String::new();
    for i in 0..old_n {
        inv_arms.push_str(&format!("  | .o{i}, _ => rfl\n"));
        guard_arms.push_str(&format!("  | .o{i} => rfl\n"));
    }
    format!(
        "/- Synthesized minimal counterexample: LeakyCarrierExpansion (old = {old_n}, new = {new_n}) -/\n\
         namespace DaoCeLeakyExpansion\n\n\
         {old_ty}\n\
         {exp_ty}\n\
         {embed_def}\n\
         {old_step_def}\n\
         {exp_step_def}\n\
         {old_pred_def}\n\
         {exp_pred_def}\n\
         def leakyIter {{α : Type}} (step : α → α) : Nat → α → α\n\
           | 0, x => x\n\
           | k + 1, x => step (leakyIter step k x)\n\n\
         theorem leakyOldInvariant : ∀ x : OldState, leakyOldSafe x = true → leakyOldSafe (leakyOldStep x) = true\n\
         {inv_arms}\n\
         theorem leakyOldAlwaysSafe : ∀ k : Nat, leakyOldSafe (leakyIter leakyOldStep k .o{}) = true\n\
           | 0 => rfl\n\
           | k + 1 => leakyOldInvariant _ (leakyOldAlwaysSafe k)\n\n\
         theorem leakyGuardPreservedOnOld : ∀ x : OldState, leakyExpSafe (leakyEmbed x) = leakyOldSafe x\n\
         {guard_arms}\n\
         theorem leakyBackEdgeWitness : leakyExpStep .e{} = leakyEmbed .o{} := rfl\n\n\
         theorem leakyExpansionBreaksViability :\n\
             leakyExpSafe (leakyExpStep (leakyEmbed .o{})) = false := rfl\n\n\
         end DaoCeLeakyExpansion\n",
        w.leak_src, w.bad_new, w.back_dst, w.leak_src,
    )
}

fn emit_lean_prefix_split(w: &PrefixSplitMonitorFailureWitness) -> String {
    let sym_ty = emit_lean_inductive("Sym", "a", w.alphabet_size);
    let mut pref_fields = String::new();
    let mut trace_fields = String::new();
    let mut match_vars = String::new();
    let mut pref_args = String::new();
    let mut eq_expr = String::new();
    let mut t1_args = String::new();
    let mut t2_args = String::new();
    for i in 0..w.prefix_len {
        pref_fields.push_str(&format!(" (p{i} : Sym)"));
        pref_args.push_str(&format!(" x{i}"));
    }
    let mut pref_match_vars = String::new();
    for i in 0..w.trace_len {
        trace_fields.push_str(&format!(" (s{i} : Sym)"));
        if i > 0 {
            match_vars.push(' ');
            pref_match_vars.push(' ');
        }
        match_vars.push_str(&format!("x{i}"));
        if i < w.prefix_len {
            pref_match_vars.push_str(&format!("x{i}"));
        } else {
            pref_match_vars.push('_');
        }
        t1_args.push_str(&format!(" .a{}", w.t1[i]));
        t2_args.push_str(&format!(" .a{}", w.t2[i]));
    }
    for i in (0..w.trace_len).rev() {
        let term = format!("symEq x{i} .a{}", w.t1[i]);
        if eq_expr.is_empty() {
            eq_expr = term;
        } else {
            eq_expr = format!("boolAnd ({term}) ({eq_expr})");
        }
    }
    let mut sym_eq_def = String::from("def symEq : Sym → Sym → Bool\n");
    for i in 0..w.alphabet_size {
        for j in 0..w.alphabet_size {
            let lit = if i == j { "true" } else { "false" };
            sym_eq_def.push_str(&format!("  | .a{i}, .a{j} => {lit}\n"));
        }
    }
    format!(
        "/- Synthesized minimal counterexample: PrefixSplitMonitorFailure (len = {}, alpha = {}, prefix = {}) -/\n\
         namespace DaoCePrefixSplit\n\n\
         {sym_ty}\n\
         {sym_eq_def}\n\
         def boolAnd : Bool → Bool → Bool\n\
           | true, b => b\n\
           | false, _ => false\n\n\
         inductive Prefix where\n\
           | mk{pref_fields}\n\n\
         inductive Trace where\n\
           | mk{trace_fields}\n\n\
         def prefixOf : Trace → Prefix\n  \
           | .mk {pref_match_vars} => .mk{pref_args}\n\n\
         def traceSafe : Trace → Bool\n  \
           | .mk {match_vars} => {eq_expr}\n\n\
         def traceOne : Trace := .mk{t1_args}\n\
         def traceTwo : Trace := .mk{t2_args}\n\n\
         theorem prefixSplitSamePrefix : prefixOf traceOne = prefixOf traceTwo := rfl\n\n\
         theorem prefixSplitOppositeSafety : traceSafe traceOne = true ∧ traceSafe traceTwo = false :=\n  \
           ⟨rfl, rfl⟩\n\n\
         theorem noExactPrefixCertificate :\n    \
             ¬ ∃ cert : Prefix → Bool, ∀ t : Trace, cert (prefixOf t) = traceSafe t := by\n  \
           intro ⟨cert, hcert⟩\n  \
           have h1 := hcert traceOne\n  \
           have h2 := hcert traceTwo\n  \
           rw [prefixSplitSamePrefix] at h1\n  \
           exact Bool.noConfusion (h1.symm.trans h2)\n\n\
         end DaoCePrefixSplit\n",
        w.trace_len, w.alphabet_size, w.prefix_len,
    )
}

fn emit_lean_non_commuting(w: &NonCommutingGeneratorsWitness) -> String {
    let n = w.carrier_size;
    let ty_def = emit_lean_inductive("State", "s", n);
    let f_def = emit_lean_ctor_fn("ncGenF", "State", "s", "State", "s", &w.gen_f);
    let g_def = emit_lean_ctor_fn("ncGenG", "State", "s", "State", "s", &w.gen_g);
    let obs_def = emit_lean_bool_fn("ncObs", "State", "s", &w.obs);
    let mut conserves_arms = String::new();
    for i in 0..n {
        conserves_arms.push_str(&format!("  | .s{i} => rfl\n"));
    }
    format!(
        "/- Synthesized minimal counterexample: NonCommutingGeneratorsBreakConservation (n = {n}) -/\n\
         namespace DaoCeNonCommuting\n\n\
         {ty_def}\n\
         {f_def}\n\
         {g_def}\n\
         {obs_def}\n\
         theorem ncObsNonConst : ncObs .s{} ≠ ncObs .s{} := fun h => Bool.noConfusion h\n\n\
         theorem ncGenFConservesObs : ∀ s : State, ncObs (ncGenF s) = ncObs s\n\
         {conserves_arms}\n\
         theorem ncGensDoNotCommute :\n\
             ncGenF (ncGenG .s{}) ≠ ncGenG (ncGenF .s{}) := fun h => State.noConfusion h\n\n\
         theorem ncGenGBreaksObs :\n\
             ncObs (ncGenG .s{}) ≠ ncObs .s{} := fun h => Bool.noConfusion h\n\n\
         theorem ncObsNonCommWitness :\n\
             ncObs (ncGenF (ncGenG .s{})) ≠ ncObs (ncGenG (ncGenF .s{})) := fun h => Bool.noConfusion h\n\n\
         end DaoCeNonCommuting\n",
        w.obs_a, w.obs_b,
        w.non_comm_x, w.non_comm_x,
        w.break_x, w.break_x,
        w.obs_non_comm_x, w.obs_non_comm_x,
    )
}

fn emit_lean_broken_noether(w: &BrokenDiscreteNoetherWitness) -> String {
    let n = w.group_order;
    let p = w.period;
    let elem_ty = emit_lean_inductive("Elem", "e", n);
    let slot_ty = emit_lean_inductive("Slot", "p", p);
    let mut zadd_def = String::from("def zAdd : Elem → Elem → Elem\n");
    for i in 0..n {
        for j in 0..n {
            zadd_def.push_str(&format!("  | .e{i}, .e{j} => .e{}\n", (i + j) % n));
        }
    }
    let next_vals: Vec<usize> = (0..p).map(|i| (i + 1) % p).collect();
    let slot_next_def = emit_lean_ctor_fn("slotNext", "Slot", "p", "Slot", "p", &next_vals);
    let d1_def = emit_lean_ctor_fn("noetherD1Slot", "Slot", "p", "Elem", "e", &w.d1);
    let d2_def = emit_lean_ctor_fn("noetherD2Slot", "Slot", "p", "Elem", "e", &w.d2);
    let mut el_arms = String::new();
    for i in 0..p {
        el_arms.push_str(&format!("  | .p{i} => rfl\n"));
    }
    format!(
        "/- Synthesized minimal counterexample: BrokenDiscreteNoether (n = {n}, period = {p}, shift = {}) -/\n\
         namespace DaoCeBrokenNoether\n\n\
         {elem_ty}\n\
         {slot_ty}\n\
         {zadd_def}\n\
         {slot_next_def}\n\
         def slotOf : Nat → Slot\n\
           | 0 => .p0\n\
           | k + 1 => slotNext (slotOf k)\n\n\
         {d1_def}\n\
         {d2_def}\n\
         def noetherD1 (t : Nat) : Elem := noetherD1Slot (slotOf t)\n\
         def noetherD2 (t : Nat) : Elem := noetherD2Slot (slotOf t)\n\n\
         theorem discreteElSlot : ∀ s : Slot, zAdd (noetherD2Slot s) (noetherD1Slot (slotNext s)) = .e0\n\
         {el_arms}\n\
         theorem discreteElHolds : ∀ t : Nat, zAdd (noetherD2 t) (noetherD1 (t + 1)) = .e0 :=\n\
           fun t => discreteElSlot (slotOf t)\n\n\
         theorem stepSymmetryBroken : zAdd (noetherD1 {}) (noetherD2 {}) ≠ .e0 :=\n\
           fun h => Elem.noConfusion h\n\n\
         theorem noetherChargeNotConserved : noetherD2 1 ≠ noetherD2 0 :=\n\
           fun h => Elem.noConfusion h\n\n\
         end DaoCeBrokenNoether\n",
        w.shift, w.sym_break_t, w.sym_break_t,
    )
}
