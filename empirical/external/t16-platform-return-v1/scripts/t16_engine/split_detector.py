"""Algorithm 1: Exact raw-prefix split & A5 quotient monitor blindspot detector.

Pure Python 3.11+ standard library only (`PATH=""` and `python3 -B -O` safe):
- ZERO floating-point literals or float() conversions
- ZERO bare `assert` statements
- Strictly separates:
  1. `EXACT_RAW_PREFIX`: exact `FiniteLog.PrefixSplit` on raw numeric prefixes
     (strict length validation, zero truncation, ALL cross-class pairs in every
     mixed bucket preserved for minimal restorer search, never overwritten by A5).
  2. `A5_QUOTIENT_EMPIRICAL` (`T4` / `H_PB`): pre-bifurcation checkpoint
     (`6m`/`12m`) with zero-parameter `A5_local_health_pass`, proximity tolerance
     `<= 1/10` explicitly labeled empirical approximation, `>= 3` pairs AND
     leave-one-event-out (LOO) robustness (`DE-36`), no `C3a` or `C2 == -1`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Mapping, Sequence

from .schemas import SchemaError, format_fraction, parse_fraction


WALL_FINITE_LOG = "NEVER_CERTIFIED_BY_FINITE_LOGS"


@dataclass(frozen=True)
class RawPrefixRecord:
    event_id: str
    metric_prefix: tuple[tuple[Fraction | None, ...], ...]
    is_safe: bool | None


@dataclass(frozen=True)
class A5QuotientRecord:
    event_id: str
    checkpoint: str  # "6m" | "12m"
    a1_rev_yoy: Fraction | None
    a4_active_delta: Fraction | None
    a5_pass: bool | None
    outcome_return_dir: int | None  # -1 (open/safe), +1 (tighten/bad), 0 (hold)


def compute_a5_local_health_pass(
    a1_rev_yoy: Fraction | None,
    a4_active_delta: Fraction | None,
) -> bool | None:
    """Zero-free-parameter fixed A5 rule: A1 >= 0 and A4 >= -1/20 (both required)."""
    if a1_rev_yoy is None or a4_active_delta is None:
        return None
    return (a1_rev_yoy >= Fraction(0, 1)) and (a4_active_delta >= Fraction(-1, 20))


def find_minimal_separating_columns(
    conflict_pairs: Sequence[tuple[str, str]],
    extra_cols: Mapping[str, Mapping[str, Any]],
    max_cols: int = 12,
) -> list[list[str]]:
    """Exact bitmask hitting-set enumeration for ALL inclusion-minimal separating column sets.

    A column `col` separates conflict pair `(g_id, b_id)` iff BOTH values are present
    (not None) and unequal. Missing values NEVER separate a pair (fail-closed).
    """
    if not conflict_pairs or not extra_cols:
        return []
    col_names = sorted(extra_cols.keys())
    if len(col_names) > max_cols:
        raise SchemaError(
            f"extra_cols has {len(col_names)} columns exceeding exact cap max_cols={max_cols}"
        )
    pair_count = len(conflict_pairs)
    all_pairs_mask = (1 << pair_count) - 1
    col_cov: list[int] = []
    for col in col_names:
        col_map = extra_cols[col]
        mask = 0
        for p_idx, (gid, bid) in enumerate(conflict_pairs):
            vg = col_map.get(gid)
            vb = col_map.get(bid)
            if vg is not None and vb is not None and vg != vb:
                mask |= 1 << p_idx
        col_cov.append(mask)

    num_cols = len(col_names)
    valid_masks: list[int] = []
    for subset in range(1, 1 << num_cols):
        covered = 0
        for bit in range(num_cols):
            if (subset >> bit) & 1:
                covered |= col_cov[bit]
        if covered == all_pairs_mask:
            valid_masks.append(subset)

    # Filter to inclusion-minimal subsets
    valid_masks.sort(key=lambda m: (m.bit_count(), m))
    minimal_masks: list[int] = []
    for cand in valid_masks:
        if any((prev & cand) == prev for prev in minimal_masks):
            continue
        minimal_masks.append(cand)

    return [
        [col_names[bit] for bit in range(num_cols) if (mask >> bit) & 1]
        for mask in minimal_masks
    ]


def detect_exact_raw_prefix_splits(
    records: Sequence[RawPrefixRecord],
    horizon_T: int,
    extra_cols: Mapping[str, Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Mode A (`EXACT_RAW_PREFIX`): exact `FiniteLog.PrefixSplit` on raw Fraction prefixes.

    Strictly validates prefix length (`len(metric_prefix) > horizon_T`) and uniform
    column width `k > 0`. Preserves ALL cross-class pairs inside every mixed bucket.
    Never overwritten by A5 quotient counts.
    """
    if isinstance(horizon_T, bool) or not isinstance(horizon_T, int) or horizon_T < 0:
        raise SchemaError(f"horizon_T must be non-negative int, got {horizon_T!r}")

    expected_width: int | None = None
    for rec in records:
        if len(rec.metric_prefix) <= horizon_T:
            raise SchemaError(
                f"INVALID_PREFIX_LENGTH: {rec.event_id} has length {len(rec.metric_prefix)} "
                f"<= horizon_T={horizon_T}"
            )
        for t_idx in range(horizon_T + 1):
            row = rec.metric_prefix[t_idx]
            if len(row) == 0:
                raise SchemaError(f"INVALID_PREFIX_WIDTH: {rec.event_id} step {t_idx} empty")
            if expected_width is None:
                expected_width = len(row)
            elif len(row) != expected_width:
                raise SchemaError(
                    f"INVALID_PREFIX_WIDTH: {rec.event_id} step {t_idx} has width {len(row)} "
                    f"!= {expected_width}"
                )

    safes = [r for r in records if r.is_safe is True]
    bads = [r for r in records if r.is_safe is False]
    if not safes or not bads:
        return {
            "mode": "EXACT_RAW_PREFIX",
            "verdict": "WEI_INSUFFICIENT_CLASSES",
            "earliest_split_horizon": None,
            "witness_count": 0,
            "splits": [],
            "minimal_restorers": [],
            "wall": WALL_FINITE_LOG,
        }

    splits_by_t: list[dict[str, Any]] = []
    earliest_t: int | None = None
    horizon_pairs: list[tuple[str, str]] = []

    for t in range(horizon_T + 1):
        buckets: dict[tuple[tuple[Fraction, ...], ...], list[RawPrefixRecord]] = {}
        for rec in records:
            if rec.is_safe is None:
                continue
            pref = rec.metric_prefix[: t + 1]
            if any(v is None for row in pref for v in row):
                continue  # Fail-closed: missing prefix coordinates never match
            clean_pref = tuple(tuple(v for v in row if v is not None) for row in pref)
            buckets.setdefault(clean_pref, []).append(rec)

        t_pairs: list[tuple[str, str]] = []
        for grp in buckets.values():
            g_ids = sorted(r.event_id for r in grp if r.is_safe is True)
            b_ids = sorted(r.event_id for r in grp if r.is_safe is False)
            if g_ids and b_ids:
                for gid in g_ids:
                    for bid in b_ids:
                        t_pairs.append((gid, bid))
        t_pairs.sort()
        if t_pairs:
            if earliest_t is None:
                earliest_t = t
            for gid, bid in t_pairs:
                splits_by_t.append(
                    {"horizon": t, "safe_id": gid, "bad_id": bid, "max_gap": "0/1"}
                )
        if t == horizon_T:
            horizon_pairs = t_pairs

    restorers = (
        find_minimal_separating_columns(horizon_pairs, extra_cols)
        if (horizon_pairs and extra_cols)
        else []
    )
    verdict = "PASS_EXACT_PREFIX_SPLIT" if splits_by_t else "DEFEATED_NO_EXACT_SPLIT"
    return {
        "mode": "EXACT_RAW_PREFIX",
        "verdict": verdict,
        "earliest_split_horizon": earliest_t,
        "witness_count": len(splits_by_t),
        "horizon_conflict_pair_count": len(horizon_pairs),
        "splits": splits_by_t,
        "minimal_restorers": restorers,
        "wall": WALL_FINITE_LOG,
    }


def is_loo_robust(pairs: Sequence[tuple[str, str]]) -> bool:
    """True iff removing ANY single event_id still leaves >= 1 splitting pair."""
    if len(pairs) < 2:
        return False
    involved = sorted({eid for pair in pairs for eid in pair})
    for dropped in involved:
        remaining = [p for p in pairs if dropped not in p]
        if not remaining:
            return False
    return True


def detect_a5_quotient_empirical_splits(
    records: Sequence[A5QuotientRecord],
    tol: Fraction | str = Fraction(1, 10),
    min_pairs: int = 3,
    extra_cols: Mapping[str, Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Mode B (`A5_QUOTIENT_EMPIRICAL`, T4 / H_PB).

    Checks pre-bifurcation checkpoints (`6m` / `12m`), zero-parameter `A5_local_health_pass`,
    `R_open == -1` vs `R_encl == +1` (no `C3a` or `C2 == -1`), empirical proximity
    `max(|dA1|, |dA4|) <= tol`, `>= 3` pairs AND LOO robustness (`DE-36`).
    """
    tol_q = parse_fraction(tol, "tol")
    if tol_q < 0:
        raise SchemaError(f"tol must be >= 0, got {tol_q}")

    open_recs = [r for r in records if r.outcome_return_dir == -1]
    encl_recs = [r for r in records if r.outcome_return_dir == 1]
    if not open_recs or not encl_recs:
        return {
            "mode": "A5_QUOTIENT_EMPIRICAL",
            "verdict": "WEI_INSUFFICIENT_CLASSES",
            "pass_t4": False,
            "proximity_standing": "EMPIRICAL_APPROXIMATION_WITHIN_TOLERANCE",
            "quotient_standing": "EXACT_A5_QUOTIENT_PREFIX_SPLIT",
            "witness_count": 0,
            "loo_robust": False,
            "pairs": [],
            "a5_silent_encl_count": 0,
            "a5_eval_encl_count": 0,
            "a5_miss_rate": None,
            "minimal_restorers": [],
            "wall": WALL_FINITE_LOG,
        }

    matched: list[dict[str, Any]] = []
    for g in open_recs:
        if g.checkpoint not in ("6m", "12m"):
            continue
        if g.a5_pass is not True or g.a1_rev_yoy is None or g.a4_active_delta is None:
            continue
        for b in encl_recs:
            if b.checkpoint != g.checkpoint:
                continue
            if b.a5_pass is not True or b.a1_rev_yoy is None or b.a4_active_delta is None:
                continue
            d_a1 = abs(g.a1_rev_yoy - b.a1_rev_yoy)
            d_a4 = abs(g.a4_active_delta - b.a4_active_delta)
            max_gap = d_a1 if d_a1 >= d_a4 else d_a4
            if max_gap <= tol_q:
                matched.append(
                    {
                        "checkpoint": g.checkpoint,
                        "open_id": g.event_id,
                        "encl_id": b.event_id,
                        "delta_a1": format_fraction(d_a1),
                        "delta_a4": format_fraction(d_a4),
                        "max_gap": format_fraction(max_gap),
                        "_gap_q": max_gap,
                    }
                )

    matched.sort(key=lambda item: (item["_gap_q"], item["open_id"], item["encl_id"]))
    pair_ids = [(item["open_id"], item["encl_id"]) for item in matched]
    clean_pairs = [
        {k: v for k, v in item.items() if k != "_gap_q"} for item in matched
    ]

    a5_silent_encl = sum(1 for b in encl_recs if b.a5_pass is True)
    a5_eval_encl = sum(1 for b in encl_recs if b.a5_pass is not None)
    miss_rate = (
        format_fraction(Fraction(a5_silent_encl, a5_eval_encl))
        if a5_eval_encl > 0
        else None
    )

    loo_ok = is_loo_robust(pair_ids)
    pass_t4 = (len(pair_ids) >= min_pairs) and loo_ok and (a5_silent_encl >= 1)
    restorers = (
        find_minimal_separating_columns(pair_ids, extra_cols)
        if (pair_ids and extra_cols)
        else []
    )
    return {
        "mode": "A5_QUOTIENT_EMPIRICAL",
        "verdict": "PASS_T4_A5_QUOTIENT_SPLIT" if pass_t4 else "DEFEATED_T4_NO_ROBUST_SPLIT",
        "pass_t4": pass_t4,
        "tolerance": format_fraction(tol_q),
        "min_pairs_required": min_pairs,
        "proximity_standing": "EMPIRICAL_APPROXIMATION_WITHIN_TOLERANCE",
        "quotient_standing": "EXACT_A5_QUOTIENT_PREFIX_SPLIT",
        "witness_count": len(pair_ids),
        "loo_robust": loo_ok,
        "pairs": clean_pairs,
        "a5_silent_encl_count": a5_silent_encl,
        "a5_eval_encl_count": a5_eval_encl,
        "a5_miss_rate": miss_rate,
        "minimal_restorers": restorers,
        "wall": WALL_FINITE_LOG,
    }
