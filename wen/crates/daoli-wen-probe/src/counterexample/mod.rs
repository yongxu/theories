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

use alloc::string::String;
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


pub mod emit_gwen;
pub mod emit_lean;
pub mod search;

pub use emit_gwen::emit_gwen;
pub use emit_lean::emit_lean;
use search::*;
