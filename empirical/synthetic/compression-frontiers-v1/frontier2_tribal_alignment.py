"""Frontier 2: Zero-Shared-Dictionary Multi-Tribe Cut Alignment Simulator.

Evidence tier: author-built-synthetic (deterministic pure stdlib, zero bare asserts under -O).
All scores are exact `fractions.Fraction` or `int` or `bool`.

Two tribes A and B inhabit a shared world with independent private feature permutations and
independent surface token alphabets (NO shared dictionary, NO pre-aligned meaning IDs, NO naming
oracle). They interact solely through joint actions and observed operational outcomes, updating
their partitions solely by split-on-collision / merge-when-operationally-equivalent with symmetric
non-dominating turn-taking (Q13).

Conditions exported for frozen evaluation:
  1. `cooperative_contact_write_isolated`: multi-tribe contact on write-isolated compositional world
     (compares `factored_cut`, `holistic`, and `random_fixed` learners).
  2. `isolated_single_tribe_niche`: Tribe A stays in isolated niche where `acc == c1`.
  3. `scrambled_coupled_world`: non-compositional coupled XOR/mod-coupled world control.
  4. `adversarial_zero_sum`: zero-sum stakes (`uA + uB = 1`) collapsing cut alignment.

This module exports clean deterministic scoring functions and does NOT write RESULTS.md or run
final held-out evaluation.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import random
from typing import Callable, Dict, Hashable, List, Mapping, Optional, Sequence, Tuple


RawObs = Tuple[Hashable, Hashable, Hashable]
LatentState = Tuple[int, int, int]  # (c1, c2, acc)
WorldOutcome = Tuple[int, int]  # factored two-channel operational outcome (or coupled pair)


def _perm(rng: random.Random, n: int) -> List[int]:
    items = list(range(n))
    rng.shuffle(items)
    return items


class OpaqueTokenTable:
    """Assigns canonical indices strictly by first-seen discovery order.

    Guarantees bit-for-bit invariance under ANY bijection applied to external/internal
    symbol IDs: never sorts, hashes for ordering, or branches on symbol magnitude.
    """

    def __init__(self) -> None:
        self._to_idx: Dict[Hashable, int] = {}
        self._from_idx: List[Hashable] = []

    def index_of(self, token: Hashable) -> int:
        idx = self._to_idx.get(token)
        if idx is None:
            idx = len(self._from_idx)
            self._to_idx[token] = idx
            self._from_idx.append(token)
        return idx

    def token_of(self, idx: int) -> Hashable:
        return self._from_idx[idx]

    def __len__(self) -> int:
        return len(self._from_idx)


@dataclass(frozen=True)
class TribeEncoding:
    """Independent private observation/symbol relabeling for one tribe (zero shared dictionary)."""

    f0_map: Mapping[int, Hashable]  # maps latent c1 -> tribe's private coord-0 symbol
    f1_map: Mapping[int, Hashable]  # maps latent c2 -> tribe's private coord-1 symbol
    f2_map: Mapping[int, Hashable]  # maps latent acc -> tribe's private coord-2 symbol
    tok_ch0: Sequence[Hashable]  # private surface token alphabet for channel 0
    tok_ch1: Sequence[Hashable]  # private surface token alphabet for channel 1
    tok_holistic: Sequence[Hashable]  # private surface token alphabet for holistic codes
    act_ch0_map: Mapping[int, Hashable]  # private action label for channel 0
    act_ch1_map: Mapping[int, Hashable]  # private action label for channel 1
    feature_perm: Tuple[int, int, int] = (0, 1, 2)  # private ordering of raw coordinates

    def observe(self, state: LatentState) -> RawObs:
        c1, c2, acc = state
        raw = (self.f0_map[c1], self.f1_map[c2], self.f2_map[acc])
        p0, p1, p2 = self.feature_perm
        return (raw[p0], raw[p1], raw[p2])


def make_tribe_encoding(
    rng: random.Random,
    k1: int,
    k2: int,
    prefix: str,
    symbol_offset: int = 0,
    permute_features: bool = False,
) -> TribeEncoding:
    """Construct an independent randomized private encoding with no shared dictionary."""
    p0 = _perm(rng, k1)
    p1 = _perm(rng, k2)
    p2 = _perm(rng, k1)
    f0_map = {v: (f"{prefix}_a", symbol_offset + p0[v]) for v in range(k1)}
    f1_map = {v: (f"{prefix}_b", symbol_offset + p1[v]) for v in range(k2)}
    f2_map = {v: (f"{prefix}_c", symbol_offset + p2[v]) for v in range(k1)}
    tok_ch0 = tuple((f"{prefix}_t0", symbol_offset + x) for x in _perm(rng, k1))
    tok_ch1 = tuple((f"{prefix}_t1", symbol_offset + x) for x in _perm(rng, k2))
    tok_hol = tuple((f"{prefix}_th", symbol_offset + x) for x in _perm(rng, k1 * k2))
    ap0 = _perm(rng, k1)
    ap1 = _perm(rng, k2)
    act_ch0 = {v: (f"{prefix}_x0", symbol_offset + ap0[v]) for v in range(k1)}
    act_ch1 = {v: (f"{prefix}_x1", symbol_offset + ap1[v]) for v in range(k2)}
    fperm: Tuple[int, int, int] = (0, 1, 2)
    if permute_features:
        order = [0, 1, 2]
        rng.shuffle(order)
        fperm = (order[0], order[1], order[2])
    return TribeEncoding(
        f0_map=f0_map,
        f1_map=f1_map,
        f2_map=f2_map,
        tok_ch0=tok_ch0,
        tok_ch1=tok_ch1,
        tok_holistic=tok_hol,
        act_ch0_map=act_ch0,
        act_ch1_map=act_ch1,
        feature_perm=fperm,
    )


def relabel_tribe_encoding(
    enc: TribeEncoding,
    sym_bijection: Callable[[Hashable], Hashable],
    feature_perm: Optional[Tuple[int, int, int]] = None,
) -> TribeEncoding:
    """Apply an arbitrary bijection to every private symbol ID of a tribe encoding.

    Note: `feature_perm` can also be changed to verify coordinate-order invariance.
    """
    new_fperm = enc.feature_perm if feature_perm is None else feature_perm
    return TribeEncoding(
        f0_map={k: sym_bijection(v) for k, v in enc.f0_map.items()},
        f1_map={k: sym_bijection(v) for k, v in enc.f1_map.items()},
        f2_map={k: sym_bijection(v) for k, v in enc.f2_map.items()},
        tok_ch0=tuple(sym_bijection(t) for t in enc.tok_ch0),
        tok_ch1=tuple(sym_bijection(t) for t in enc.tok_ch1),
        tok_holistic=tuple(sym_bijection(t) for t in enc.tok_holistic),
        act_ch0_map={k: sym_bijection(v) for k, v in enc.act_ch0_map.items()},
        act_ch1_map={k: sym_bijection(v) for k, v in enc.act_ch1_map.items()},
        feature_perm=new_fperm,
    )


def make_write_isolated_world(k1: int, k2: int) -> Callable[[LatentState], WorldOutcome]:
    """Write-isolated compositional world outcome `outcome(w) = (c1, c2)`."""

    def world_fn(state: LatentState) -> WorldOutcome:
        return (state[0], state[1])

    return world_fn


def make_scrambled_world(
    rng: random.Random, k1: int, k2: int
) -> Callable[[LatentState], WorldOutcome]:
    """Non-compositional coupled world: XOR-like modular coupling + permutation.

    Guarantees single-channel slices induce fiber splits and L-shaped probes fail on held-out
    corners. For k1=k2=2 this reduces directly to XOR on channel 0.
    """
    table: Dict[Tuple[int, int], WorldOutcome] = {}
    perm0 = _perm(rng, k1)
    perm1 = _perm(rng, k2)
    for c1 in range(k1):
        for c2 in range(k2):
            o0 = perm0[(c1 + c2) % k1]
            o1 = perm1[(c1 ^ c2) % k2]
            table[(c1, c2)] = (o0, o1)

    def world_fn(state: LatentState) -> WorldOutcome:
        return table[(state[0], state[1])]

    return world_fn


def build_l_shape_and_holdout(
    k1: int, k2: int, anchor: Tuple[int, int] = (0, 0)
) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]:
    """Split `(k1 * k2)` latent causal pairs into L-shaped probes and held-out cross pairs."""
    x0, y0 = anchor
    probes: List[Tuple[int, int]] = []
    for c1 in range(k1):
        probes.append((c1, y0))
    for c2 in range(k2):
        if c2 != y0:
            probes.append((x0, c2))
    probe_set = set(probes)
    holdout = [
        (c1, c2)
        for c1 in range(k1)
        for c2 in range(k2)
        if (c1, c2) not in probe_set
    ]
    return probes, holdout


def make_niche_states(
    k1: int, k2: int, pairs: Sequence[Tuple[int, int]], accidental_locked: bool
) -> List[LatentState]:
    """Build world states for a given set of `(c1, c2)` pairs.

    When `accidental_locked=True` (Tribe A's isolated niche), `acc == c1` always holds.
    When `accidental_locked=False` (Tribe B contact / out-of-niche), states include witnesses
    where `acc != c1` (specifically `(c1 + 1) % k1` and all mismatching values needed).
    """
    states: List[LatentState] = []
    for c1, c2 in pairs:
        if accidental_locked:
            states.append((c1, c2, c1))
        else:
            states.append((c1, c2, (c1 + 1) % k1))
    return states


def _partition_purity(
    pairs: Sequence[Tuple[int, int]],
    cut_fn: Callable[[Tuple[int, int]], Hashable],
    true_fn: Callable[[Tuple[int, int]], Hashable],
) -> Fraction:
    """Exact operational soundness fraction: no false merges across distinct `true_fn` classes."""
    buckets: Dict[Hashable, Dict[Hashable, int]] = {}
    for p in pairs:
        c = cut_fn(p)
        t = true_fn(p)
        d = buckets.setdefault(c, {})
        d[t] = d.get(t, 0) + 1
    correct = 0
    total = len(pairs)
    for d in buckets.values():
        best = max(d.values())
        correct += best
    return Fraction(correct, total) if total > 0 else Fraction(1, 1)


def _mutual_bijection_score(
    items: Sequence[Hashable],
    map_a: Callable[[Hashable], Hashable],
    map_b: Callable[[Hashable], Hashable],
) -> Fraction:
    """Exact alignment up to automorphism: fraction of items agreeing with an optimal 1-to-1 map."""
    if not items:
        return Fraction(1, 1)
    pair_counts: Dict[Tuple[Hashable, Hashable], int] = {}
    a_best: Dict[Hashable, int] = {}
    b_best: Dict[Hashable, int] = {}
    for x in items:
        ka = map_a(x)
        kb = map_b(x)
        pair_counts[(ka, kb)] = pair_counts.get((ka, kb), 0) + 1
    # Check purity both directions (A -> B and B -> A) and take symmetric minimum.
    fwd: Dict[Hashable, Dict[Hashable, int]] = {}
    bwd: Dict[Hashable, Dict[Hashable, int]] = {}
    for (ka, kb), cnt in pair_counts.items():
        fwd.setdefault(ka, {})[kb] = cnt
        bwd.setdefault(kb, {})[ka] = cnt
    fwd_ok = sum(max(d.values()) for d in fwd.values())
    bwd_ok = sum(max(d.values()) for d in bwd.values())
    total = len(items)
    del a_best, b_best
    return Fraction(min(fwd_ok, bwd_ok), total)


class FactoredCutLearner:
    """Zero-dictionary operational partition learner using collision-driven splitting & merging.

    Operates strictly on a tribe's private `RawObs = (r0, r1, r2)` and opaque observed operational
    outcomes `(o0, o1)` from joint actions. Assigns all internal IDs strictly in discovery order
    (bit-for-bit invariant under arbitrary symbol relabeling).
    """

    def __init__(self, enc: TribeEncoding, prefer_accidental_tie: bool = False) -> None:
        self.enc = enc
        self.prefer_accidental_tie = prefer_accidental_tie
        # Per-channel discovery tables for opaque raw feature symbols (no sorting/magnitude use).
        self.raw_tables = (OpaqueTokenTable(), OpaqueTokenTable(), OpaqueTokenTable())
        # Observed mapping: raw_obs_canonical -> observed operational outcome (o0, o1)
        # (wrapped via outcome discovery tables so external outcome labels don't leak ordering)
        self.out_tables = (OpaqueTokenTable(), OpaqueTokenTable())
        self.seen_raw_to_out: Dict[Tuple[int, int, int], Tuple[int, int]] = {}
        self.seen_order: List[Tuple[int, int, int]] = []
        # Discovered single-feature predictors for each output channel o_c (c in {0, 1}):
        # None means no collision-free single feature exists yet (coupled world!).
        self.selected_feat: List[Optional[int]] = [None, None]
        self.feat_to_out: List[Dict[int, int]] = [{}, {}]
        self.collision_count: int = 0
        # Surface token emission (private alphabet mapped purely by discovery order of cut value)
        self.out_to_tok: List[Dict[int, Hashable]] = [{}, {}]
        self.tok_tables = (OpaqueTokenTable(), OpaqueTokenTable())
        # Partner-token -> own-outcome-channel action map learned purely from joint interaction
        self.partner_to_own_out: List[Dict[int, int]] = [{}, {}]
        self.partner_tok_tables = (OpaqueTokenTable(), OpaqueTokenTable())

    def _canon_raw(self, raw: RawObs) -> Tuple[int, int, int]:
        return (
            self.raw_tables[0].index_of(raw[0]),
            self.raw_tables[1].index_of(raw[1]),
            self.raw_tables[2].index_of(raw[2]),
        )

    def _canon_out(self, outcome: WorldOutcome) -> Tuple[int, int]:
        return (
            self.out_tables[0].index_of(outcome[0]),
            self.out_tables[1].index_of(outcome[1]),
        )

    def record_observation(self, state: LatentState, outcome: WorldOutcome) -> None:
        raw = self.enc.observe(state)
        craw = self._canon_raw(raw)
        cout = self._canon_out(outcome)
        if craw not in self.seen_raw_to_out:
            self.seen_raw_to_out[craw] = cout
            self.seen_order.append(craw)
        self._refit_cuts()

    def _refit_cuts(self) -> None:
        """Select collision-free single-channel cut for each output channel.

        Strictly based on operational `FiberSplit` collisions across observed records.
        On ties (as in Tribe A's isolated niche where `acc == c1`), if `prefer_accidental_tie`
        is set (representing a tribe's initial niche-accidental habit), it picks the accidental
        coordinate — which is immediately refuted as soon as contact produces a single collision.
        """
        for ch in (0, 1):
            candidates: List[Tuple[int, int, Dict[int, int]]] = []
            for f_idx in (0, 1, 2):
                mapping: Dict[int, int] = {}
                collisions = 0
                for craw in self.seen_order:
                    fv = craw[f_idx]
                    ov = self.seen_raw_to_out[craw][ch]
                    prev = mapping.get(fv)
                    if prev is None:
                        mapping[fv] = ov
                    elif prev != ov:
                        collisions += 1
                candidates.append((f_idx, collisions, mapping))
            # Filter collision-free single-feature cuts.
            clean = [c for c in candidates if c[1] == 0]
            if not clean:
                # Coupled/scrambled world: record collisions, no valid factored cut exists.
                self.collision_count += min(c[1] for c in candidates)
                self.selected_feat[ch] = None
                self.feat_to_out[ch] = {}
            else:
                # Tie-break: if accidental feature is currently collision-free and tribe prefers
                # its niche habit, retain it until refuted by contact! Otherwise pick the one
                # covering the most distinct outcome values, then earliest discovery order.
                acc_coord = self._accidental_raw_idx()
                chosen: Tuple[int, int, Dict[int, int]]
                if self.prefer_accidental_tie and any(c[0] == acc_coord for c in clean):
                    chosen = next(c for c in clean if c[0] == acc_coord)
                else:
                    # Pick feature with smallest number of distinct feature values (coarsest exact cut = OpEquiv!)
                    # Break ties deterministically by index in discovery-invariant canonical order.
                    chosen = min(clean, key=lambda c: (len(c[2]), -len(set(c[2].values())), c[0]))
                self.selected_feat[ch] = chosen[0]
                self.feat_to_out[ch] = chosen[2]

    def _accidental_raw_idx(self) -> int:
        # Internal habit indicator for Tribe A's isolated niche (position of latent coord 2).
        for pos, src in enumerate(self.enc.feature_perm):
            if src == 2:
                return pos
        return 2

    def using_accidental_feature(self) -> bool:
        acc_pos = self._accidental_raw_idx()
        return self.selected_feat[0] == acc_pos or self.selected_feat[1] == acc_pos

    def predict_outcome(self, state: LatentState) -> Tuple[Optional[int], Optional[int]]:
        """Predict canonical outcome pair for a state (including zero-shot unseen combinations)."""
        raw = self.enc.observe(state)
        preds: List[Optional[int]] = [None, None]
        for ch in (0, 1):
            f_idx = self.selected_feat[ch]
            if f_idx is None:
                continue
            fv_idx = self.raw_tables[f_idx]._to_idx.get(raw[f_idx])
            if fv_idx is None:
                continue
            preds[ch] = self.feat_to_out[ch].get(fv_idx)
        return (preds[0], preds[1])

    def decode_predicted_external(self, state: LatentState) -> Tuple[Optional[Hashable], Optional[Hashable]]:
        c0, c1 = self.predict_outcome(state)
        e0 = self.out_tables[0].token_of(c0) if c0 is not None else None
        e1 = self.out_tables[1].token_of(c1) if c1 is not None else None
        return (e0, e1)

    def speak(self, state: LatentState) -> Tuple[Optional[Hashable], Optional[Hashable]]:
        """Emit opaque private surface tokens for the tribe's current operational cut."""
        c0, c1 = self.predict_outcome(state)
        out: List[Optional[Hashable]] = [None, None]
        alphs = (self.enc.tok_ch0, self.enc.tok_ch1)
        for ch, cv in ((0, c0), (1, c1)):
            if cv is None:
                continue
            tok = self.out_to_tok[ch].get(cv)
            if tok is None:
                idx = self.tok_tables[ch].index_of(cv)
                if idx < len(alphs[ch]):
                    tok = alphs[ch][idx]
                    self.out_to_tok[ch][cv] = tok
            out[ch] = tok
        return (out[0], out[1])

    def listen_and_act(
        self, partner_tokens: Tuple[Optional[Hashable], Optional[Hashable]]
    ) -> Tuple[Optional[Hashable], Optional[Hashable]]:
        """Decode partner's opaque tokens purely via learned operational correspondence."""
        res: List[Optional[Hashable]] = [None, None]
        for ch in (0, 1):
            ptok = partner_tokens[ch]
            if ptok is None:
                continue
            pidx = self.partner_tok_tables[ch]._to_idx.get(ptok)
            if pidx is None:
                continue
            own_out_idx = self.partner_to_own_out[ch].get(pidx)
            if own_out_idx is None:
                continue
            res[ch] = self.out_tables[ch].token_of(own_out_idx)
        return (res[0], res[1])

    def update_partner_alignment(
        self,
        partner_tokens: Tuple[Optional[Hashable], Optional[Hashable]],
        observed_outcome: WorldOutcome,
    ) -> None:
        """Update partner-token -> operational-outcome mapping purely from observed joint outcome."""
        cout = self._canon_out(observed_outcome)
        for ch in (0, 1):
            ptok = partner_tokens[ch]
            if ptok is None:
                continue
            pidx = self.partner_tok_tables[ch].index_of(ptok)
            self.partner_to_own_out[ch][pidx] = cout[ch]

    def cut_key(self, state: LatentState) -> Tuple[Optional[int], Optional[int]]:
        """Canonical induced operational cut key for measuring alignment up to automorphism."""
        raw = self.enc.observe(state)
        keys: List[Optional[int]] = [None, None]
        for ch in (0, 1):
            f_idx = self.selected_feat[ch]
            if f_idx is None:
                keys[ch] = None
            else:
                keys[ch] = self.raw_tables[f_idx]._to_idx.get(raw[f_idx])
        return (keys[0], keys[1])


class HolisticLearner:
    """Non-factored baseline: memorizes atomic joint states only (no L-shaped transfer)."""

    def __init__(self, enc: TribeEncoding) -> None:
        self.enc = enc
        self.raw_tables = (OpaqueTokenTable(), OpaqueTokenTable(), OpaqueTokenTable())
        self.memory: Dict[Tuple[int, int, int], WorldOutcome] = {}

    def record_observation(self, state: LatentState, outcome: WorldOutcome) -> None:
        raw = self.enc.observe(state)
        craw = (
            self.raw_tables[0].index_of(raw[0]),
            self.raw_tables[1].index_of(raw[1]),
            self.raw_tables[2].index_of(raw[2]),
        )
        self.memory[craw] = outcome

    def decode_predicted_external(self, state: LatentState) -> Tuple[Optional[Hashable], Optional[Hashable]]:
        raw = self.enc.observe(state)
        c0 = self.raw_tables[0]._to_idx.get(raw[0])
        c1 = self.raw_tables[1]._to_idx.get(raw[1])
        c2 = self.raw_tables[2]._to_idx.get(raw[2])
        if c0 is None or c1 is None or c2 is None:
            return (None, None)
        val = self.memory.get((c0, c1, c2))
        if val is None:
            return (None, None)
        return val


class RandomFixedCodeControl:
    """Fixed random-code baseline: emits/decodes arbitrary fixed labels without updating."""

    def __init__(self, enc: TribeEncoding, k1: int, k2: int, rng: random.Random) -> None:
        self.enc = enc
        self.k1 = k1
        self.k2 = k2
        self._p0 = _perm(rng, k1)
        self._p1 = _perm(rng, k2)

    def decode_predicted_external(self, state: LatentState) -> Tuple[int, int]:
        return (self._p0[state[0] % self.k1], self._p1[state[1] % self.k2])


def _run_symmetric_contact_rounds(
    tribe_a: FactoredCutLearner,
    tribe_b: FactoredCutLearner,
    states: Sequence[LatentState],
    world_fn: Callable[[LatentState], WorldOutcome],
    turn_offset: int = 0,
) -> None:
    """Symmetric non-dominating turn-taking (Q13): tribes alternate speaker/listener roles."""
    for t, st in enumerate(states):
        out = world_fn(st)
        tribe_a.record_observation(st, out)
        tribe_b.record_observation(st, out)
        if (t + turn_offset) % 2 == 0:
            toks_a = tribe_a.speak(st)
            tribe_b.update_partner_alignment(toks_a, out)
        else:
            toks_b = tribe_b.speak(st)
            tribe_a.update_partner_alignment(toks_b, out)


def _eval_zero_shot_and_alignment(
    tribe_a: FactoredCutLearner,
    tribe_b: FactoredCutLearner,
    test_states: Sequence[LatentState],
    world_fn: Callable[[LatentState], WorldOutcome],
) -> Tuple[Fraction, Fraction, Fraction]:
    """Return `(zero_shot_comm_acc, alignment_up_to_auto, own_world_acc)` as exact Fractions."""
    if not test_states:
        return (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))
    comm_hits = 0
    own_hits = 0
    for t, st in enumerate(test_states):
        out = world_fn(st)
        if t % 2 == 0:
            pred = tribe_b.listen_and_act(tribe_a.speak(st))
            own = tribe_a.decode_predicted_external(st)
        else:
            pred = tribe_a.listen_and_act(tribe_b.speak(st))
            own = tribe_b.decode_predicted_external(st)
        if pred == out:
            comm_hits += 1
        if own == out:
            own_hits += 1
    align_score = _mutual_bijection_score(
        test_states,
        lambda s: tribe_a.cut_key(s),
        lambda s: tribe_b.cut_key(s),
    )
    # Also penalize unfactored None cuts (a constant None cut must NOT score 1.0!).
    all_none = all(tribe_a.cut_key(s) == (None, None) or tribe_b.cut_key(s) == (None, None) for s in test_states)
    if all_none:
        align_score = Fraction(0, 1)
    n = len(test_states)
    return (Fraction(comm_hits, n), align_score, Fraction(own_hits, n))


def run_cooperative_contact_write_isolated(
    seed: int = 17,
    k1: int = 4,
    k2: int = 4,
    enc_a: Optional[TribeEncoding] = None,
    enc_b: Optional[TribeEncoding] = None,
) -> Dict[str, object]:
    """Condition 1: Multi-tribe cooperative contact on write-isolated compositional world."""
    rng = random.Random(seed)
    if enc_a is None:
        enc_a = make_tribe_encoding(rng, k1, k2, "A", symbol_offset=100)
    if enc_b is None:
        enc_b = make_tribe_encoding(rng, k1, k2, "B", symbol_offset=7000)
    world_fn = make_write_isolated_world(k1, k2)

    probes, holdout = build_l_shape_and_holdout(k1, k2, anchor=(0, 0))
    # Tribe A starts in its isolated niche (acc == c1) on the L-shaped probe set.
    niche_a = make_niche_states(k1, k2, probes, accidental_locked=True)
    # Contact with Tribe B adds witnesses where acc != c1 on the same L-shaped probe set
    # (never exposing any held-out (c1, c2) corner!).
    contact_b = make_niche_states(k1, k2, probes, accidental_locked=False)
    # Held-out test states combine unseen (c1, c2) corners with decoupled acc != c1.
    test_out_of_niche = make_niche_states(k1, k2, holdout, accidental_locked=False)

    tribe_a = FactoredCutLearner(enc_a, prefer_accidental_tie=True)
    tribe_b = FactoredCutLearner(enc_b, prefer_accidental_tie=False)
    holistic_a = HolisticLearner(enc_a)
    rand_ctrl = RandomFixedCodeControl(enc_a, k1, k2, random.Random(seed + 999))

    # Phase 1: Tribe A alone in its niche.
    for st in niche_a:
        out = world_fn(st)
        tribe_a.record_observation(st, out)
        holistic_a.record_observation(st, out)
    acc_before_contact = tribe_a.using_accidental_feature()

    # Phase 2: Symmetric non-dominating contact on L-shaped probes.
    # Run pass 1 (contact_b) and pass 2 (niche_a) with flipped starting speaker parity so EVERY
    # probe is spoken by both tribes regardless of whether len(probes) is even or odd.
    _run_symmetric_contact_rounds(tribe_a, tribe_b, contact_b, world_fn, turn_offset=0)
    _run_symmetric_contact_rounds(tribe_a, tribe_b, niche_a, world_fn, turn_offset=1)
    # Extra pass on contact_b with flipped parity ensures both tribes speak/hear every symbol even
    # after Tribe A strips its accidental niche feature during pass 1.
    _run_symmetric_contact_rounds(tribe_a, tribe_b, contact_b, world_fn, turn_offset=1)
    _run_symmetric_contact_rounds(tribe_a, tribe_b, niche_a, world_fn, turn_offset=0)
    for st in contact_b:
        holistic_a.record_observation(st, world_fn(st))

    comm_acc, align_score, own_acc = _eval_zero_shot_and_alignment(
        tribe_a, tribe_b, test_out_of_niche, world_fn
    )
    holistic_hits = sum(
        1 for st in test_out_of_niche if holistic_a.decode_predicted_external(st) == world_fn(st)
    )
    rand_hits = sum(
        1 for st in test_out_of_niche if rand_ctrl.decode_predicted_external(st) == world_fn(st)
    )
    n_test = len(test_out_of_niche)

    return {
        "condition": "cooperative_contact_write_isolated",
        "seed": seed,
        "k1": k1,
        "k2": k2,
        "probe_count": len(probes),
        "full_table_size": k1 * k2,
        "accidental_before_contact": acc_before_contact,
        "accidental_feature_retained": tribe_a.using_accidental_feature(),
        "zero_shot_transfer_acc": own_acc,
        "zero_shot_comm_acc": comm_acc,
        "alignment_up_to_auto": align_score,
        "holistic_zero_shot_acc": Fraction(holistic_hits, n_test) if n_test else Fraction(1, 1),
        "random_code_zero_shot_acc": Fraction(rand_hits, n_test) if n_test else Fraction(1, 1),
        "collision_count": tribe_a.collision_count + tribe_b.collision_count,
        "n_test": n_test,
    }


def run_isolated_single_tribe_niche(
    seed: int = 17,
    k1: int = 4,
    k2: int = 4,
    enc_a: Optional[TribeEncoding] = None,
) -> Dict[str, object]:
    """Condition 2: Isolated single-tribe niche control (acc == c1 throughout training)."""
    rng = random.Random(seed)
    if enc_a is None:
        enc_a = make_tribe_encoding(rng, k1, k2, "A", symbol_offset=100)
    world_fn = make_write_isolated_world(k1, k2)

    probes, holdout = build_l_shape_and_holdout(k1, k2, anchor=(0, 0))
    niche_a = make_niche_states(k1, k2, probes, accidental_locked=True)
    in_niche_test = make_niche_states(k1, k2, holdout, accidental_locked=True)
    out_of_niche_test = make_niche_states(k1, k2, holdout, accidental_locked=False)

    tribe_a = FactoredCutLearner(enc_a, prefer_accidental_tie=True)
    for st in niche_a:
        tribe_a.record_observation(st, world_fn(st))

    in_hits = sum(
        1 for st in in_niche_test if tribe_a.decode_predicted_external(st) == world_fn(st)
    )
    out_hits = sum(
        1 for st in out_of_niche_test if tribe_a.decode_predicted_external(st) == world_fn(st)
    )
    n_test = len(holdout)

    return {
        "condition": "isolated_single_tribe_niche",
        "seed": seed,
        "k1": k1,
        "k2": k2,
        "probe_count": len(probes),
        "full_table_size": k1 * k2,
        "accidental_feature_retained": tribe_a.using_accidental_feature(),
        "in_niche_transfer_acc": Fraction(in_hits, n_test) if n_test else Fraction(1, 1),
        "zero_shot_transfer_acc": Fraction(out_hits, n_test) if n_test else Fraction(1, 1),
        "collision_count": tribe_a.collision_count,
        "n_test": n_test,
    }


def run_scrambled_coupled_world(
    seed: int = 17,
    k1: int = 4,
    k2: int = 4,
    enc_a: Optional[TribeEncoding] = None,
    enc_b: Optional[TribeEncoding] = None,
) -> Dict[str, object]:
    """Condition 3: Scrambled/coupled non-compositional world control (factored alignment fails)."""
    rng = random.Random(seed)
    if enc_a is None:
        enc_a = make_tribe_encoding(rng, k1, k2, "A", symbol_offset=100)
    if enc_b is None:
        enc_b = make_tribe_encoding(rng, k1, k2, "B", symbol_offset=7000)
    world_fn = make_scrambled_world(rng, k1, k2)

    all_pairs = [(c1, c2) for c1 in range(k1) for c2 in range(k2)]
    probes, holdout = build_l_shape_and_holdout(k1, k2, anchor=(0, 0))
    train_states = make_niche_states(k1, k2, all_pairs, accidental_locked=False)
    test_states = make_niche_states(k1, k2, holdout, accidental_locked=False)

    tribe_a = FactoredCutLearner(enc_a, prefer_accidental_tie=False)
    tribe_b = FactoredCutLearner(enc_b, prefer_accidental_tie=False)
    _run_symmetric_contact_rounds(tribe_a, tribe_b, train_states, world_fn)

    comm_acc, align_score, own_acc = _eval_zero_shot_and_alignment(
        tribe_a, tribe_b, test_states, world_fn
    )
    return {
        "condition": "scrambled_coupled_world",
        "seed": seed,
        "k1": k1,
        "k2": k2,
        "probe_count": len(probes),
        "full_table_size": k1 * k2,
        "zero_shot_transfer_acc": own_acc,
        "zero_shot_comm_acc": comm_acc,
        "alignment_up_to_auto": align_score,
        "collision_count": tribe_a.collision_count + tribe_b.collision_count,
        "factored_cut_exists": (
            tribe_a.selected_feat[0] is not None and tribe_a.selected_feat[1] is not None
        ),
        "n_test": len(test_states),
    }


def run_adversarial_zero_sum(
    seed: int = 17,
    k1: int = 4,
    k2: int = 4,
    rounds: int = 80,
    enc_a: Optional[TribeEncoding] = None,
    enc_b: Optional[TribeEncoding] = None,
) -> Dict[str, object]:
    """Condition 4: Adversarial zero-sum signaling game (`uA + uB = 1`).

    Sender Tribe A observes latent channel `c1` and tries to PREVENT Receiver Tribe B from
    decoding `c1`: whenever Receiver matches `c1`, Sender shifts/pools its surface token to a
    constant/evasive code (exact best-response pooling dynamics mirroring Theorem 5a).
    """
    rng = random.Random(seed)
    if enc_a is None:
        enc_a = make_tribe_encoding(rng, k1, k2, "A", symbol_offset=100)
    if enc_b is None:
        enc_b = make_tribe_encoding(rng, k1, k2, "B", symbol_offset=7000)

    # Sender starts with a truthful private map `c1 -> tok_ch0[idx]`; Receiver uses discovery-order map.
    sender_map: Dict[int, Hashable] = {c: enc_a.tok_ch0[c] for c in range(k1)}
    pool_token: Hashable = enc_a.tok_ch0[0]
    receiver_tok_tbl = OpaqueTokenTable()
    receiver_guess: Dict[int, int] = {}

    sender_wins = 0
    receiver_wins = 0
    # Track evasive pooling: after each receiver hit, Sender pools that state onto `pool_token`.
    eval_start = rounds // 2
    eval_receiver_hits = 0
    eval_total = 0
    last_emissions: Dict[int, Hashable] = {}

    for t in range(rounds):
        c1 = rng.randrange(k1)
        tok = sender_map[c1]
        last_emissions[c1] = tok
        tidx = receiver_tok_tbl.index_of(tok)
        guess = receiver_guess.get(tidx)
        matched = (guess == c1)
        if matched:
            receiver_wins += 1
            # Zero-sum sender adaptation: revoke truthful cut and pool with `pool_token`.
            sender_map[c1] = pool_token
        else:
            sender_wins += 1
        # Receiver learns from observed outcome (still zero-sum: cannot separate pooled tokens).
        receiver_guess[tidx] = c1
        if t >= eval_start:
            eval_total += 1
            if matched:
                eval_receiver_hits += 1

    # Measure sender cut alignment: fraction of states still uniquely separated by sender tokens.
    align_score = _mutual_bijection_score(
        list(range(k1)),
        lambda c: sender_map[c],
        lambda c: c,
    )
    # Count how many distinct tokens sender currently emits vs k1.
    distinct_tokens = len({sender_map[c] for c in range(k1)})
    return {
        "condition": "adversarial_zero_sum",
        "seed": seed,
        "k1": k1,
        "k2": k2,
        "rounds": rounds,
        "sender_total_payoff": Fraction(sender_wins, rounds),
        "receiver_total_payoff": Fraction(receiver_wins, rounds),
        "eval_decode_acc": Fraction(eval_receiver_hits, eval_total) if eval_total else Fraction(0, 1),
        "alignment_up_to_auto": align_score,
        "distinct_tokens_emitted": distinct_tokens,
        "chance_baseline": Fraction(1, k1),
    }


def score_all_conditions(
    seeds: Sequence[int],
    k1: int = 4,
    k2: int = 4,
) -> Dict[str, List[Dict[str, object]]]:
    """Deterministic multi-seed evaluation harness (called once by integrator after freeze)."""
    return {
        "cooperative_contact_write_isolated": [
            run_cooperative_contact_write_isolated(seed=s, k1=k1, k2=k2) for s in seeds
        ],
        "isolated_single_tribe_niche": [
            run_isolated_single_tribe_niche(seed=s, k1=k1, k2=k2) for s in seeds
        ],
        "scrambled_coupled_world": [
            run_scrambled_coupled_world(seed=s, k1=k1, k2=k2) for s in seeds
        ],
        "adversarial_zero_sum": [
            run_adversarial_zero_sum(seed=s, k1=k1, k2=k2) for s in seeds
        ],
    }
