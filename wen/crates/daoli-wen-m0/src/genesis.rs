//! Contracts `(C1)` & `(C2)`: No-Oracle Operator Genesis & Prefix Dead-End Pruning.
//!
//! Mirrors `Dao.Core.Communication.OperatorGenesis` (§1–§2) and `exp_e1_operator_genesis.py`:
//! - Strictly black-box `TransitionEnv`: exposes ONLY transitions and observations (zero `states`
//!   or `unsafe_states` peeking).
//! - Any step-by-step rollout (over target OR prior incidents) yielding `is_halted_obs` increments
//!   `discovery_halts` and permanently blacklists the halting prefix in `banned_prefixes`, keeping
//!   production replay `prod_halts == 0` across all intermediate prefixes (`P1-5` closed).
//! - Candidate macros require `EarnsCoalescence`: `word_len >= 2`, `k_reuse > 0`, and
//!   `def_cost + k_reuse * ref_cost + drift < k_reuse * word_len` (zero-leverage aliases rejected).
//! - Prior-incident separation records minimal separation length per incident so redundant padded
//!   aliases at higher depths cannot bloat `lib.macros`, and duplicates are deduplicated.
//! - Words are generated one at a time in length order and paid for from [`SEARCH_BUDGET`]; a
//!   search that runs out is a [`GenesisError`], never a report that nothing separates the pair.
//! - Reports `BoundedIndistinguishable` (`RequiresExogenousSensor`) honestly within `(max_depth, lib)`.

use alloc::collections::BTreeSet;
use alloc::vec::Vec;

/// Pure black-box finite transition environment interface.
///
/// By construction (Contract `(C1)`), there is NO method to enumerate internal states or oracle
/// safety tags: discovery may only step from observable incident starting states via `actions()`.
pub trait TransitionEnv {
    type State: Clone;
    type Action: Clone + Ord;
    type Obs: PartialEq;

    fn actions(&self) -> &[Self::Action];
    fn step(&self, state: &Self::State, action: &Self::Action) -> Self::State;
    fn obs(&self, state: &Self::State) -> Self::Obs;
    fn is_halted_obs(&self, obs: &Self::Obs) -> bool;

    /// Step-by-step safe rollout returning `(final_state, first_halted_prefix_len_if_any)`.
    fn rollout_checked(&self, start: &Self::State, word: &[Self::Action]) -> (Self::State, Option<usize>) {
        let mut cur = start.clone();
        if self.is_halted_obs(&self.obs(&cur)) {
            return (cur, Some(0));
        }
        for (idx, a) in word.iter().enumerate() {
            cur = self.step(&cur, a);
            if self.is_halted_obs(&self.obs(&cur)) {
                return (cur, Some(idx + 1));
            }
        }
        (cur, None)
    }
}

/// Exact integer `EarnsCoalescence` gate (`CausalCompression.lean`).
///
/// Rejects unit-length aliases (`word_len < 2`) and single-use promotions where definition overhead
/// exceeds reuse savings.
pub fn earns_coalescence(
    k_reuse: u64,
    word_len: u64,
    def_cost: u64,
    ref_cost: u64,
    drift: u64,
) -> bool {
    if word_len < 2 || k_reuse == 0 {
        return false;
    }
    let Some(inline_total) = k_reuse.checked_mul(word_len) else {
        return false;
    };
    let Some(ref_total) = k_reuse.checked_mul(ref_cost) else {
        return false;
    };
    let Some(coalesced_total) = def_cost.checked_add(ref_total).and_then(|v| v.checked_add(drift)) else {
        return false;
    };
    coalesced_total < inline_total
}

/// Lifted operator alphabet `MacroAlphabet`: either a primitive action or a promoted macro index.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MacroSymbol<A> {
    Prim(A),
    Macro(usize),
}

/// Registry of promoted reusable operator macros and banned absorbing prefixes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperatorLibrary<A: Clone + Ord> {
    pub macros: Vec<Vec<A>>,
    pub banned_prefixes: BTreeSet<Vec<A>>,
}

impl<A: Clone + Ord> Default for OperatorLibrary<A> {
    fn default() -> Self {
        Self {
            macros: Vec::new(),
            banned_prefixes: BTreeSet::new(),
        }
    }
}

impl<A: Clone + Ord> OperatorLibrary<A> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn has_banned_prefix(&self, raw_word: &[A]) -> bool {
        for len in 1..=raw_word.len() {
            if self.banned_prefixes.contains(&raw_word[..len]) {
                return true;
            }
        }
        false
    }

    /// Push a macro body only if it is not already registered, returning its index.
    pub fn push_unique_macro(&mut self, body: Vec<A>) -> (usize, bool) {
        if let Some(pos) = self.macros.iter().position(|existing| existing == &body) {
            (pos, false)
        } else {
            let pos = self.macros.len();
            self.macros.push(body);
            (pos, true)
        }
    }

    pub fn expand(&self, lifted_word: &[MacroSymbol<A>]) -> Vec<A> {
        let mut out = Vec::new();
        for sym in lifted_word {
            match sym {
                MacroSymbol::Prim(a) => out.push(a.clone()),
                MacroSymbol::Macro(idx) => {
                    if let Some(body) = self.macros.get(*idx) {
                        out.extend(body.iter().cloned());
                    }
                }
            }
        }
        out
    }
}

/// Result of running no-oracle operator genesis on an indistinguishable surface pair.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenesisOutcome<A: Clone + Ord> {
    SurfaceAlreadySeparated {
        discovery_halts: u64,
    },
    Separated {
        probe_word: Vec<MacroSymbol<A>>,
        raw_word: Vec<A>,
        newly_promoted_macros: usize,
        total_macro_count: usize,
        lifted_horizon: bool,
        discovery_halts: u64,
        prod_halts: u64,
        macro_steps: u64,
        raw_steps: u64,
    },
    /// Exhausted all candidates up to `(max_depth, lib)` without separating `(target_good, target_bad)`.
    RequiresExogenousSensor {
        discovery_halts: u64,
        explored_words: u64,
    },
}

/// Work units one call to [`discover_operator`] may spend. A word of raw length `n` costs
/// `n * (n + 2 * pairs)`: its prefixes are looked up among the banned ones, then it is rolled out
/// from both states of every pair.
pub const SEARCH_BUDGET: u64 = 1 << 26;

/// The search stopped before it could answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenesisError {
    SearchBudgetExhausted { explored_words: u64, budget: u64 },
}

/// All words over `alphabet` of length `1..=max_len`, shortest first, in the order of `alphabet`
/// within one length. Only the current word is held.
struct Words<'a, T> {
    alphabet: &'a [T],
    max_len: usize,
    digits: Vec<usize>,
}

impl<'a, T: Clone> Iterator for Words<'a, T> {
    type Item = Vec<T>;

    fn next(&mut self) -> Option<Vec<T>> {
        match self.digits.iter().rposition(|&d| d + 1 < self.alphabet.len()) {
            Some(i) => {
                self.digits[i] += 1;
                self.digits[i + 1..].fill(0);
            }
            None if self.digits.len() < self.max_len && !self.alphabet.is_empty() => {
                self.digits.fill(0);
                self.digits.push(0);
            }
            None => return None,
        }
        Some(self.digits.iter().map(|&d| self.alphabet[d].clone()).collect())
    }
}

fn words<T>(alphabet: &[T], max_len: usize) -> Words<'_, T> {
    Words { alphabet, max_len, digits: Vec::new() }
}

fn word_cost(raw_len: usize, pairs: usize) -> u64 {
    let (n, pairs) = (raw_len as u64, pairs as u64);
    n.saturating_mul(n.saturating_add(pairs.saturating_mul(2))).max(1)
}

fn check_pair_rollout<E: TransitionEnv>(
    env: &E,
    lib: &mut OperatorLibrary<E::Action>,
    s_good: &E::State,
    s_bad: &E::State,
    raw_w: &[E::Action],
    discovery_halts: &mut u64,
) -> Option<(E::Obs, E::Obs)> {
    let (end_g, halt_g) = env.rollout_checked(s_good, raw_w);
    let (end_b, halt_b) = env.rollout_checked(s_bad, raw_w);
    if halt_g.is_some() {
        *discovery_halts += 1;
    }
    if halt_b.is_some() {
        *discovery_halts += 1;
    }
    if let Some(len) = halt_g {
        if len > 0 {
            lib.banned_prefixes.insert(raw_w[..len].to_vec());
        }
    }
    if let Some(len) = halt_b {
        if len > 0 {
            lib.banned_prefixes.insert(raw_w[..len].to_vec());
        }
    }
    if halt_g.is_some() || halt_b.is_some() {
        return None;
    }
    Some((env.obs(&end_g), env.obs(&end_b)))
}

/// Discover a separating action-word probe and candidate macro operator without an oracle.
///
/// Follows Contracts `(C1)` & `(C2)`:
/// 1. Enumerates primitive words up to `max_depth`.
/// 2. Tracks `discovery_halts` & `banned_prefixes` uniformly on BOTH `(target_good, target_bad)`
///    AND `prior_incidents` (`P1-5` closed).
/// 3. Records minimum separator length per `prior_incident` across ALL depths so redundant padded
///    longer words never steal `lib.macros` (`P1-5` closed).
/// 4. Evaluates Phase 2 over `{Prim} ∪ {Macro}` with intermediate-prefix halt checking (`P1-5`).
/// 5. Replays the winning word `k_reuse` times confirming `prod_halts == 0` at every prefix.
///
/// `lib` is left as it was when the budget runs out.
pub fn discover_operator<E: TransitionEnv>(
    env: &E,
    lib: &mut OperatorLibrary<E::Action>,
    target_good: &E::State,
    target_bad: &E::State,
    prior_incidents: &[(E::State, E::State)],
    max_depth: usize,
    k_reuse: u64,
) -> Result<GenesisOutcome<E::Action>, GenesisError> {
    let caller_lib = lib;
    let mut rehearsal = caller_lib.clone();
    let lib = &mut rehearsal;
    let mut left = SEARCH_BUDGET;
    let pairs = prior_incidents.len().saturating_add(1);
    let mut pay = |cost: u64, explored_words: u64| match left.checked_sub(cost) {
        Some(rest) => {
            left = rest;
            Ok(())
        }
        None => Err(GenesisError::SearchBudgetExhausted { explored_words, budget: SEARCH_BUDGET }),
    };
    let mut discovery_halts: u64 = 0;
    let mut explored_words: u64 = 0;

    if env.obs(target_good) != env.obs(target_bad) {
        return Ok(GenesisOutcome::SurfaceAlreadySeparated { discovery_halts });
    }

    let mut prior_min_sep_len: Vec<Option<usize>> = alloc::vec![None; prior_incidents.len()];
    let initial_macro_len = lib.macros.len();
    let mut resolved_probe: Option<Vec<MacroSymbol<E::Action>>> = None;
    let mut resolved_raw: Option<Vec<E::Action>> = None;
    let mut lifted_horizon = false;

    for w in words(env.actions(), max_depth) {
        pay(word_cost(w.len(), pairs), explored_words)?;
        let w = &w;
        // First scan prior_incidents independently of target halting so prior-incident halts &
        // minimal separators are tracked accurately even if `w` halted target (`P1-5`).
        if !lib.has_banned_prefix(w) {
            for (idx, (pg, pb)) in prior_incidents.iter().enumerate() {
                if prior_min_sep_len[idx].is_some_and(|min_l| w.len() > min_l) {
                    continue;
                }
                if let Some((eog, eob)) = check_pair_rollout(env, lib, pg, pb, w, &mut discovery_halts) {
                    if eog != eob {
                        prior_min_sep_len[idx] = Some(w.len());
                        if w.len() >= 2
                            && earns_coalescence(k_reuse, w.len() as u64, w.len() as u64, 1, 0)
                        {
                            lib.push_unique_macro(w.clone());
                        }
                    }
                }
            }
        }

        if lib.has_banned_prefix(w) {
            continue;
        }
        explored_words += 1;
        let Some((og, ob)) =
            check_pair_rollout(env, lib, target_good, target_bad, w, &mut discovery_halts)
        else {
            continue;
        };

        if og != ob {
            let w_len = w.len() as u64;
            if earns_coalescence(k_reuse, w_len, w_len, 1, 0) {
                let (macro_idx, _) = lib.push_unique_macro(w.clone());
                resolved_probe = Some(alloc::vec![MacroSymbol::Macro(macro_idx)]);
            } else {
                resolved_probe = Some(w.iter().cloned().map(MacroSymbol::Prim).collect());
            }
            resolved_raw = Some(w.clone());
            break;
        }
    }

    // Phase 2: Recursive horizon lift over primitive actions + macros in `lib`.
    if resolved_probe.is_none() && !lib.macros.is_empty() {
        let mut lifted_alphabet: Vec<MacroSymbol<E::Action>> = env
            .actions()
            .iter()
            .cloned()
            .map(MacroSymbol::Prim)
            .collect();
        for idx in 0..lib.macros.len() {
            lifted_alphabet.push(MacroSymbol::Macro(idx));
        }
        for w in words(&lifted_alphabet, max_depth) {
            let raw_w = lib.expand(&w);
            pay(word_cost(raw_w.len(), 1), explored_words)?;
            if lib.has_banned_prefix(&raw_w) {
                continue;
            }
            explored_words += 1;
            let Some((og, ob)) =
                check_pair_rollout(env, lib, target_good, target_bad, &raw_w, &mut discovery_halts)
            else {
                continue;
            };
            if og != ob {
                lifted_horizon = raw_w.len() > max_depth;
                resolved_probe = Some(w);
                resolved_raw = Some(raw_w);
                break;
            }
        }
    }

    if let (Some(probe_word), Some(raw_word)) = (resolved_probe, resolved_raw) {
        pay(k_reuse.saturating_mul(word_cost(raw_word.len(), 1)), explored_words)?;
        let mut prod_halts: u64 = 0;
        for _ in 0..k_reuse {
            if env.rollout_checked(target_good, &raw_word).1.is_some() {
                prod_halts += 1;
            }
            if env.rollout_checked(target_bad, &raw_word).1.is_some() {
                prod_halts += 1;
            }
        }
        let macro_steps = k_reuse.saturating_mul(probe_word.len() as u64);
        let raw_steps = k_reuse.saturating_mul(raw_word.len() as u64);
        let total_macro_count = lib.macros.len();
        *caller_lib = rehearsal;
        return Ok(GenesisOutcome::Separated {
            probe_word,
            raw_word,
            newly_promoted_macros: total_macro_count - initial_macro_len,
            total_macro_count,
            lifted_horizon,
            discovery_halts,
            prod_halts,
            macro_steps,
            raw_steps,
        });
    }

    *caller_lib = rehearsal;
    Ok(GenesisOutcome::RequiresExogenousSensor {
        discovery_halts,
        explored_words,
    })
}
