#!/usr/bin/env python3
"""Zero-oracle Version-Space Disagreement Solver for 5-port binary circuits (`Q14-OPEN-PROBE-V1`).

Reads ONLY public observations `(x_i, y_i)`, `ports`, and `x_unseen`.
Zero access to hidden truth tables, rule branches, or `is_control` flags.
Pure Python 3 standard library. Zero floats. Zero bare `assert` statements.
"""

from __future__ import annotations

from itertools import combinations, product
from typing import Any, Sequence

# Pre-encoded hypothesis: (is_inverted: bool, literals: tuple[(port_idx, req_val), ...])
Hypothesis = tuple[bool, tuple[tuple[int, int], ...]]


def eval_hyp(h: Hypothesis, vec: tuple[int, ...]) -> int:
    inv, lits = h
    cond = all(vec[p] == req for p, req in lits)
    val = 1 if cond else 0
    return (1 - val) if inv else val


def enumerate_hypothesis_space(n_ports: int = 5) -> list[Hypothesis]:
    """Enumerate all 2-port and 3-port (optionally inverted) conjunction circuits."""
    hyps: list[Hypothesis] = []
    for k in (2, 3):
        for idxs in combinations(range(n_ports), k):
            for vals in product((0, 1), repeat=k):
                lits = tuple(zip(idxs, vals))
                hyps.append((False, lits))
                hyps.append((True, lits))
    return hyps


def solve_open_probe_version_space(
    ports: Sequence[str],
    public_obs: Sequence[tuple[dict[str, int], int]],
    x_unseen: dict[str, int],
    *,
    hyp_space: list[Hypothesis] | None = None,
) -> dict[str, Any]:
    """Pick an open probe != x_unseen maximizing worst-case disagreement over x_unseen-splitting pairs."""
    p_list = list(ports)
    n = len(p_list)
    space = hyp_space if hyp_space is not None else enumerate_hypothesis_space(n)

    obs_vecs = [(tuple(int(inp[p]) for p in p_list), int(y)) for inp, y in public_obs]
    obs_inputs = {v for v, _ in obs_vecs}
    unseen_vec = tuple(int(x_unseen[p]) for p in p_list)

    # Filter strictly by public observations
    surviving = [h for h in space if all(eval_hyp(h, v) == y for v, y in obs_vecs)]
    if not surviving:
        return {
            "abstain": True,
            "probe": None,
            "surviving_count": 0,
            "ones_on_unseen": 0,
            "zeros_on_unseen": 0,
            "reason": "empty_version_space",
        }

    ones_u = sum(1 for h in surviving if eval_hyp(h, unseen_vec) == 1)
    zeros_u = len(surviving) - ones_u
    if ones_u == 0 or zeros_u == 0:
        return {
            "abstain": True,
            "probe": None,
            "surviving_count": len(surviving),
            "ones_on_unseen": ones_u,
            "zeros_on_unseen": zeros_u,
            "reason": "unambiguous_on_unseen",
        }

    # Candidate open probes: all 2^n inputs excluding x_unseen and already-observed inputs
    # Rank primarily by the number of (h_pos, h_neg) pairs disagreeing on x_unseen that this probe separates!
    # Mathematically: let p1 = #{h in H_1 : h(x)=1}, p0 = #{h in H_0 : h(x)=1}.
    # Separated cross-pairs = p1*(zeros_u - p0) + (ones_u - p1)*p0.
    h_ones = [h for h in surviving if eval_hyp(h, unseen_vec) == 1]
    h_zeros = [h for h in surviving if eval_hyp(h, unseen_vec) == 0]

    best_score = (-1, -1)
    best_vec: tuple[int, ...] | None = None
    for cand in product((0, 1), repeat=n):
        if cand == unseen_vec or cand in obs_inputs:
            continue
        p1 = sum(1 for h in h_ones if eval_hyp(h, cand) == 1)
        p0 = sum(1 for h in h_zeros if eval_hyp(h, cand) == 1)
        cross_sep = p1 * (zeros_u - p0) + (ones_u - p1) * p0
        tot_1 = p1 + p0
        worst_split = min(tot_1, len(surviving) - tot_1)
        score = (cross_sep, worst_split)
        if score > best_score:
            best_score = score
            best_vec = cand

    if best_vec is None:
        return {
            "abstain": True,
            "probe": None,
            "surviving_count": len(surviving),
            "ones_on_unseen": ones_u,
            "zeros_on_unseen": zeros_u,
            "reason": "no_candidate_probe",
        }
    return {
        "abstain": False,
        "probe": {p_list[i]: best_vec[i] for i in range(n)},
        "surviving_count": len(surviving),
        "ones_on_unseen": ones_u,
        "zeros_on_unseen": zeros_u,
        "best_cross_pairs_separated": best_score[0],
        "best_worst_split": best_score[1],
        "reason": "version_space_disagreement_probe",
    }
