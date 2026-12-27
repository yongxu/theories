"""Exact-arithmetic evaluator for Q14-PROSPECTIVE-QOLD-BENCHMARK-V2.

Pure Python 3.11+ standard library only:
- ZERO floating-point arithmetic anywhere (all rationals use `fractions.Fraction`).
- ZERO `math.exp`, `math.log`, `math.sqrt`, or Monte Carlo sampling.
- ZERO bare `assert` statements (safe under `python3 -B -O`).
- Rejects floats and non-finite JSON constants on input and checks outputs recursively.

Supports:
  --input <bundle.json>   Evaluate a benchmark bundle and print deterministic JSON.
  --check-freeze          Verify SHA-256 locks of PROTOCOL.md, evaluator.py, test_evaluator.py.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
from typing import Any

BENCHMARK_ID = "Q14-PROSPECTIVE-QOLD-BENCHMARK-V2"
BUNDLE_SCHEMA = "q14-prospective-qold-benchmark-bundle/v2"
OUTPUT_SCHEMA = "q14-prospective-qold-benchmark-verdict/v2"
VALID_TRACKS: tuple[str, ...] = ("PROSP-ALIFE-CONT-2027", "PROSP-BIO-CLONE-2027")
VALID_SIDED: tuple[str, ...] = ("one", "two")
VALID_PERM_MODES: tuple[str, ...] = ("auto", "direct_only", "exact_dp")
FROZEN_FILES: tuple[str, ...] = ("PROTOCOL.md", "evaluator.py", "test_evaluator.py")

HERE = Path(__file__).resolve().parent
DEFAULT_FREEZE_SPEC = HERE / "FREEZE-SPEC.json"

DEFAULT_THRESHOLDS: dict[str, Any] = {
    "min_mixed_strata": 3,
    "min_discordant_pairs_per_stratum": 5,
    "min_h1_colliding_pairs_per_stratum": 5,
    "require_rate_denominators": True,
    "h1_min_rate_diff": Fraction(1, 4),
    "h1_pair_alpha": Fraction(1, 20),
    "fisher_sided": "two",
    "h2_alpha": Fraction(1, 20),
    "mcnemar_sided": "two",
    "h3_max_gap_over_maj": Fraction(1, 8),
    "power_alt_prob": Fraction(4, 5),
    "power_min_target": Fraction(4, 5),
    "max_direct_perm_enum": 50000,
    "max_dp_work": 500000,
    "perm_mode": "auto",
}


class SchemaError(ValueError):
    """Raised when an input bundle violates the strict v2 schema or contains floats."""


def _reject_float_or_const(raw: str) -> Any:
    raise SchemaError(f"float or non-finite JSON literal forbidden: {raw!r}")


def _is_strict_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _is_strict_bool(value: Any) -> bool:
    return isinstance(value, bool)


def _check_no_floats(obj: Any, path: str = "$") -> None:
    """Recursively verify that no Python `float` appears anywhere in `obj`."""
    if isinstance(obj, float):
        raise ValueError(f"float forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(k, float):
                raise ValueError(f"float key forbidden at {path}: {k!r}")
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _check_no_floats(item, f"{path}[{idx}]")


def fmt_rational(value: Fraction) -> str:
    """Serialize a Fraction as canonical reduced 'p/q' with q >= 1."""
    return f"{value.numerator}/{value.denominator}"


def parse_rational(value: Any, field: str) -> Fraction:
    """Parse an exact rational from int, 'p/q' string, or {'num': int, 'den': int}."""
    if _is_strict_int(value):
        return Fraction(value, 1)
    if isinstance(value, dict) and set(value.keys()) == {"num", "den"}:
        num = value["num"]
        den = value["den"]
        if not (_is_strict_int(num) and _is_strict_int(den)):
            raise SchemaError(f"{field}: num and den must be strict ints")
        if den == 0:
            raise SchemaError(f"{field}: denominator cannot be 0")
        return Fraction(num, den)
    if isinstance(value, str):
        text = value.strip()
        if "/" in text:
            parts = text.split("/")
            if len(parts) != 2:
                raise SchemaError(f"{field}: malformed rational string {value!r}")
            try:
                num = int(parts[0].strip())
                den = int(parts[1].strip())
            except ValueError as exc:
                raise SchemaError(f"{field}: invalid integer in rational {value!r}") from exc
            if den == 0:
                raise SchemaError(f"{field}: denominator cannot be 0")
            return Fraction(num, den)
        try:
            return Fraction(int(text), 1)
        except ValueError as exc:
            raise SchemaError(f"{field}: invalid rational string {value!r}") from exc
    raise SchemaError(f"{field}: expected exact rational (int, 'p/q', or {{num, den}})")


def _canonical_value(value: Any) -> Any:
    """Normalize exact JSON values so equivalent rationals compare equal.

    Bare strings without '/' (e.g. "1") are preserved as nominal string IDs,
    not rationals; exact ints, 'p/q' strings, and {'num': p, 'den': q} dicts
    normalize to canonical reduced ('rat', p, q).
    """
    if isinstance(value, float):
        raise SchemaError(f"float forbidden in feature value: {value!r}")
    if _is_strict_bool(value):
        return ("bool", value)
    if _is_strict_int(value):
        return ("rat", value, 1)
    if value is None:
        return ("none",)
    if isinstance(value, str):
        text = value.strip()
        if "/" in text:
            parts = text.split("/")
            if len(parts) == 2:
                try:
                    p = int(parts[0].strip())
                    q = int(parts[1].strip())
                except ValueError:
                    return ("str", value)
                if q != 0:
                    f = Fraction(p, q)
                    return ("rat", f.numerator, f.denominator)
        return ("str", value)
    if isinstance(value, dict):
        if set(value.keys()) == {"num", "den"} and _is_strict_int(value["num"]) and _is_strict_int(value["den"]):
            if value["den"] == 0:
                raise SchemaError("rational feature denominator cannot be 0")
            f = Fraction(value["num"], value["den"])
            return ("rat", f.numerator, f.denominator)
        return ("dict", tuple((str(k), _canonical_value(v)) for k, v in sorted(value.items())))
    if isinstance(value, list):
        return ("list", tuple(_canonical_value(item) for item in value))
    raise SchemaError(f"unsupported feature value type: {type(value).__name__}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_freeze_spec(freeze_spec_path: Path) -> tuple[bool, dict[str, Any]]:
    """Verify SHA-256 locks for PROTOCOL.md, evaluator.py, and test_evaluator.py."""
    base = freeze_spec_path.resolve().parent
    if not freeze_spec_path.is_file():
        return False, {"ok": False, "error": f"missing freeze spec: {freeze_spec_path}"}
    try:
        spec = json.loads(
            freeze_spec_path.read_text(encoding="utf-8"),
            parse_float=_reject_float_or_const,
            parse_constant=_reject_float_or_const,
        )
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        return False, {"ok": False, "error": f"invalid freeze spec JSON: {exc}"}
    if not isinstance(spec, dict):
        return False, {"ok": False, "error": "freeze spec must be a JSON object"}
    locked = spec.get("locked_files_sha256")
    if not isinstance(locked, dict):
        return False, {"ok": False, "error": "freeze spec missing locked_files_sha256 dict"}
    if set(locked.keys()) != set(FROZEN_FILES):
        return False, {
            "ok": False,
            "error": f"locked_files_sha256 must lock exactly {list(FROZEN_FILES)}, got {sorted(locked.keys())}",
        }
    mismatches: list[str] = []
    verified: list[str] = []
    for name in FROZEN_FILES:
        expected = locked.get(name)
        if not isinstance(expected, str) or len(expected) != 64:
            mismatches.append(f"{name}:invalid_expected_digest")
            continue
        target = base / name
        if not target.is_file():
            mismatches.append(f"{name}:missing")
            continue
        actual = sha256_file(target)
        if actual != expected:
            mismatches.append(f"{name}:sha256_mismatch")
        else:
            verified.append(name)
    ok = len(mismatches) == 0
    return ok, {
        "ok": ok,
        "freeze_spec_path": str(freeze_spec_path.resolve()),
        "verified_files": verified,
        "mismatches": mismatches,
    }


# ---------------------------------------------------------------------------
# Exact statistical primitives (100% int / Fraction, zero floats)
# ---------------------------------------------------------------------------


def exact_accuracy(preds: list[int], labels: list[int]) -> Fraction:
    if not labels:
        return Fraction(0, 1)
    hits = sum(1 for p, y in zip(preds, labels) if p == y)
    return Fraction(hits, len(labels))


def exact_balanced_accuracy(preds: list[int], labels: list[int]) -> Fraction | None:
    pos = [p for p, y in zip(preds, labels) if y == 1]
    neg = [p for p, y in zip(preds, labels) if y == 0]
    if not pos or not neg:
        return None
    tpr = Fraction(sum(1 for p in pos if p == 1), len(pos))
    tnr = Fraction(sum(1 for p in neg if p == 0), len(neg))
    return (tpr + tnr) / 2


def loo_majority_preds(labels: list[int]) -> list[int]:
    """Deterministic leave-one-out majority predictor (tie -> 0)."""
    n = len(labels)
    total_pos = sum(labels)
    out: list[int] = []
    for y in labels:
        other_n = n - 1
        if other_n == 0:
            out.append(0)
            continue
        other_pos = total_pos - y
        if other_pos * 2 > other_n:
            out.append(1)
        elif other_pos * 2 < other_n:
            out.append(0)
        else:
            out.append(0)
    return out


def exact_mcnemar_pvalue(b: int, c: int, sided: str = "two") -> Fraction:
    """Exact McNemar p-value from discordant counts (b favors qNew, c favors qOld)."""
    m = b + c
    if m == 0:
        return Fraction(1, 1)
    denom = 1 << m
    if sided == "one":
        num = sum(math.comb(m, i) for i in range(b, m + 1))
        return Fraction(num, denom)
    k = max(b, c)
    num = 2 * sum(math.comb(m, i) for i in range(k, m + 1))
    return min(Fraction(1, 1), Fraction(num, denom))


def exact_mcnemar_min_p(m: int, sided: str = "two") -> Fraction:
    return exact_mcnemar_pvalue(m, 0, sided=sided)


def exact_mcnemar_power(
    m: int,
    p_alt: Fraction,
    alpha: Fraction,
    sided: str = "two",
) -> Fraction:
    """Exact binomial power of McNemar test under alternative probability `p_alt`."""
    if m <= 0:
        return Fraction(0, 1)
    q_alt = Fraction(1, 1) - p_alt
    total = Fraction(0, 1)
    for b in range(m + 1):
        if exact_mcnemar_pvalue(b, m - b, sided=sided) <= alpha:
            total += math.comb(m, b) * (p_alt ** b) * (q_alt ** (m - b))
    return total


def hypergeom_pmf(x: int, n1: int, n2: int, k_tot: int) -> Fraction:
    return Fraction(math.comb(n1, x) * math.comb(n2, k_tot - x), math.comb(n1 + n2, k_tot))


def exact_fisher_pvalue(
    k1: int,
    n1: int,
    k2: int,
    n2: int,
    sided: str = "two",
) -> Fraction:
    """Exact Fisher's exact test p-value for 2x2 table [[k1, n1-k1], [k2, n2-k2]].

    When `sided == "one"`, always evaluates the fixed directional upper tail
    P(X >= k1) for the pre-specified alternative H1: rate1 > rate2 (never
    selects a tail after observing the data).
    """
    k_tot = k1 + k2
    x_lo = max(0, k_tot - n2)
    x_hi = min(n1, k_tot)
    if sided == "one":
        return min(
            Fraction(1, 1),
            sum((hypergeom_pmf(x, n1, n2, k_tot) for x in range(k1, x_hi + 1)), Fraction(0, 1)),
        )
    p_obs = hypergeom_pmf(k1, n1, n2, k_tot)
    total = Fraction(0, 1)
    for x in range(x_lo, x_hi + 1):
        px = hypergeom_pmf(x, n1, n2, k_tot)
        if px <= p_obs:
            total += px
    return min(Fraction(1, 1), total)


def exact_fisher_min_p(n1: int, n2: int, sided: str = "two") -> Fraction:
    """Best achievable Fisher exact p-value for denominators (n1, n2)."""
    return exact_fisher_pvalue(n1, n1, 0, n2, sided=sided)


def exact_stratified_perm_test(
    strata_preds_labels: list[tuple[str, list[int], list[int]]],
    *,
    perm_mode: str,
    max_direct_perm_enum: int,
    max_dp_work: int,
) -> dict[str, Any]:
    """Exact stratified label permutation test for fixed `pred_qnew` predictions.

    Uses direct `itertools.combinations` enumeration when total permutations fit
    in `max_direct_perm_enum` (and `perm_mode != 'exact_dp'`), or mathematically
    identical exact per-stratum integer hypergeometric DP convolution otherwise.
    Never uses Monte Carlo or floating-point arithmetic.
    """
    n_total = sum(len(labels) for _, _, labels in strata_preds_labels)
    total_perms = 1
    stratum_sizes: list[tuple[str, int, int, int]] = []
    dp_work = 0
    current_states = 1
    for sid, preds, labels in strata_preds_labels:
        n_s = len(labels)
        k_s = sum(labels)
        p1_s = sum(preds)
        total_perms *= math.comb(n_s, k_s)
        stratum_sizes.append((sid, n_s, k_s, p1_s))
        a_lo = max(0, k_s - (n_s - p1_s))
        a_hi = min(p1_s, k_s)
        n_outcomes = a_hi - a_lo + 1
        dp_work += current_states * n_outcomes
        current_states += n_s

    c_obs = sum(
        sum(1 for p, y in zip(preds, labels) if p == y)
        for _, preds, labels in strata_preds_labels
    )
    obs_acc = Fraction(c_obs, n_total) if n_total > 0 else Fraction(0, 1)

    use_direct = (perm_mode != "exact_dp") and (total_perms <= max_direct_perm_enum)
    if use_direct:
        per_stratum_choices = [
            list(itertools.combinations(range(len(labels)), sum(labels)))
            for _, _, labels in strata_preds_labels
        ]
        dist: dict[int, int] = {}
        for combo in itertools.product(*per_stratum_choices):
            hits = 0
            for (_, preds, _), pos_idxs in zip(strata_preds_labels, combo):
                pos_set = set(pos_idxs)
                for idx, p in enumerate(preds):
                    y = 1 if idx in pos_set else 0
                    if p == y:
                        hits += 1
            dist[hits] = dist.get(hits, 0) + 1
        method = "direct_exact_enumeration"
    elif perm_mode == "direct_only":
        return {
            "status": "ENUMERATION_BUDGET_EXCEEDED",
            "method": "direct_only_cap_exceeded",
            "total_permutations": total_perms,
            "max_direct_perm_enum": max_direct_perm_enum,
            "dp_work_estimate": dp_work,
            "max_dp_work": max_dp_work,
            "p_exact": None,
            "null_mean_acc": None,
            "obs_correct": c_obs,
            "obs_acc": fmt_rational(obs_acc),
        }
    elif dp_work > max_dp_work:
        return {
            "status": "ENUMERATION_BUDGET_EXCEEDED",
            "method": "exact_dp_cap_exceeded",
            "total_permutations": total_perms,
            "max_direct_perm_enum": max_direct_perm_enum,
            "dp_work_estimate": dp_work,
            "max_dp_work": max_dp_work,
            "p_exact": None,
            "null_mean_acc": None,
            "obs_correct": c_obs,
            "obs_acc": fmt_rational(obs_acc),
        }
    else:
        dist = {0: 1}
        for _, n_s, k_s, p1_s in stratum_sizes:
            p0_s = n_s - p1_s
            a_lo = max(0, k_s - p0_s)
            a_hi = min(p1_s, k_s)
            local: list[tuple[int, int]] = []
            for a in range(a_lo, a_hi + 1):
                w = math.comb(p1_s, a) * math.comb(p0_s, k_s - a)
                c_s = 2 * a + p0_s - k_s
                local.append((c_s, w))
            nxt: dict[int, int] = {}
            for prev_c, prev_w in dist.items():
                for c_s, w in local:
                    key = prev_c + c_s
                    nxt[key] = nxt.get(key, 0) + prev_w * w
            dist = nxt
        method = "exact_hypergeometric_dp_convolution"

    tail = sum(w for c_val, w in dist.items() if c_val >= c_obs)
    weighted_sum = sum(c_val * w for c_val, w in dist.items())
    p_exact = Fraction(tail, total_perms)
    null_mean_acc = Fraction(weighted_sum, total_perms * n_total) if n_total > 0 else Fraction(0, 1)
    return {
        "status": "OK",
        "method": method,
        "total_permutations": total_perms,
        "tail_count": tail,
        "obs_correct": c_obs,
        "obs_acc": fmt_rational(obs_acc),
        "null_mean_acc": fmt_rational(null_mean_acc),
        "p_exact": fmt_rational(p_exact),
        "adaptive_observer_note": (
            "Conditional fixed-prediction exact stratified permutation "
            "(does not re-fit an adaptive classifier per permutation)."
        ),
    }


# ---------------------------------------------------------------------------
# Parsing & strict schema validation
# ---------------------------------------------------------------------------


def _parse_thresholds(raw: Any) -> dict[str, Any]:
    cfg = dict(DEFAULT_THRESHOLDS)
    if raw is None:
        return cfg
    if not isinstance(raw, dict):
        raise SchemaError("thresholds must be a JSON object")
    int_keys = (
        "min_mixed_strata",
        "min_discordant_pairs_per_stratum",
        "min_h1_colliding_pairs_per_stratum",
        "max_direct_perm_enum",
        "max_dp_work",
    )
    for k in int_keys:
        if k in raw:
            val = raw[k]
            if not _is_strict_int(val) or val < 1:
                raise SchemaError(f"thresholds.{k} must be an integer >= 1")
            cfg[k] = val
    if "require_rate_denominators" in raw:
        val = raw["require_rate_denominators"]
        if not _is_strict_bool(val):
            raise SchemaError("thresholds.require_rate_denominators must be a strict bool")
        cfg["require_rate_denominators"] = val
    rat_keys = (
        "h1_min_rate_diff",
        "h1_pair_alpha",
        "h2_alpha",
        "h3_max_gap_over_maj",
        "power_alt_prob",
        "power_min_target",
    )
    for k in rat_keys:
        if k in raw:
            val = parse_rational(raw[k], f"thresholds.{k}")
            if val < Fraction(0, 1) or val > Fraction(1, 1):
                raise SchemaError(f"thresholds.{k} must lie in [0/1, 1/1]")
            cfg[k] = val
    for k in ("fisher_sided", "mcnemar_sided"):
        if k in raw:
            val = raw[k]
            if val not in VALID_SIDED:
                raise SchemaError(f"thresholds.{k} must be one of {VALID_SIDED}")
            cfg[k] = val
    if "perm_mode" in raw:
        val = raw["perm_mode"]
        if val not in VALID_PERM_MODES:
            raise SchemaError(f"thresholds.perm_mode must be one of {VALID_PERM_MODES}")
        cfg["perm_mode"] = val
    return cfg


def _parse_binary(value: Any, field: str) -> int:
    if not _is_strict_int(value) or value not in (0, 1):
        raise SchemaError(f"{field} must be strict int 0 or 1")
    return value


def _parse_unit(raw: Any, ctx: str, seen_ids: set[str], *, require_preds: bool) -> dict[str, Any]:
    if not isinstance(raw, dict):
        raise SchemaError(f"{ctx} must be a JSON object")
    uid = raw.get("unit_id")
    if not isinstance(uid, str) or not uid.strip():
        raise SchemaError(f"{ctx}.unit_id must be a non-empty string")
    if uid in seen_ids:
        raise SchemaError(f"duplicate unit_id: {uid!r}")
    seen_ids.add(uid)
    pop_id = raw.get("population_id")
    if not isinstance(pop_id, str) or not pop_id.strip():
        raise SchemaError(f"{ctx}.population_id must be a non-empty string")
    if "qold" not in raw or "qnew" not in raw:
        raise SchemaError(f"{ctx} must declare both 'qold' and 'qnew'")
    qold_raw = raw["qold"]
    qnew_raw = raw["qnew"]
    qold_key = _canonical_value(qold_raw)
    qnew_key = _canonical_value(qnew_raw)
    label = _parse_binary(raw.get("label"), f"{ctx}.label")

    k_val = raw.get("k_success")
    n_val = raw.get("n_trials")
    if (k_val is None) != (n_val is None):
        raise SchemaError(f"{ctx}: k_success and n_trials must both be set or both be null")
    if k_val is not None:
        if not (_is_strict_int(k_val) and _is_strict_int(n_val)):
            raise SchemaError(f"{ctx}: k_success and n_trials must be strict ints")
        if n_val < 1 or k_val < 0 or k_val > n_val:
            raise SchemaError(f"{ctx}: require n_trials >= 1 and 0 <= k_success <= n_trials")

    pred_qold = _parse_binary(raw["pred_qold"], f"{ctx}.pred_qold") if "pred_qold" in raw else None
    pred_qnew = _parse_binary(raw["pred_qnew"], f"{ctx}.pred_qnew") if "pred_qnew" in raw else None
    pred_maj = _parse_binary(raw["pred_maj"], f"{ctx}.pred_maj") if "pred_maj" in raw else None
    if require_preds and (pred_qold is None or pred_qnew is None):
        raise SchemaError(f"{ctx}: pred_qold and pred_qnew are required")

    extras_raw = raw.get("extra_observers", {})
    if not isinstance(extras_raw, dict):
        raise SchemaError(f"{ctx}.extra_observers must be a dict")
    extras: dict[str, int] = {}
    for name, pv in extras_raw.items():
        if not isinstance(name, str) or not name.strip():
            raise SchemaError(f"{ctx}.extra_observers keys must be non-empty strings")
        extras[name] = _parse_binary(pv, f"{ctx}.extra_observers.{name}")

    return {
        "unit_id": uid,
        "population_id": pop_id,
        "label": label,
        "k_success": k_val,
        "n_trials": n_val,
        "qold_is_null": qold_raw is None,
        "qold_key": qold_key,
        "qnew_key": qnew_key,
        "pred_qold": pred_qold,
        "pred_qnew": pred_qnew,
        "pred_maj": pred_maj,
        "extra_observers": extras,
    }


def _parse_unit_list(
    raw: Any,
    name: str,
    seen_ids: set[str],
    *,
    require_preds: bool,
) -> list[dict[str, Any]]:
    if raw is None:
        return []
    if not isinstance(raw, list):
        raise SchemaError(f"{name} must be a list")
    return [
        _parse_unit(u, f"{name}[{i}]", seen_ids, require_preds=require_preds)
        for i, u in enumerate(raw)
    ]


def _parse_bundle(data: Any) -> dict[str, Any]:
    if not isinstance(data, dict):
        raise SchemaError("bundle root must be a JSON object")
    if data.get("schema") != BUNDLE_SCHEMA:
        raise SchemaError(f"schema must be {BUNDLE_SCHEMA!r}, got {data.get('schema')!r}")
    track = data.get("track")
    if track not in VALID_TRACKS:
        raise SchemaError(f"track must be one of {VALID_TRACKS}, got {track!r}")
    prov = data.get("provenance")
    if not isinstance(prov, dict):
        raise SchemaError("provenance must be a JSON object")
    if not isinstance(prov.get("qold_granularity"), str):
        raise SchemaError("provenance.qold_granularity must be a string")
    for bkey in ("qold_frozen_before_outcome", "post_innovation_assays_excluded"):
        if not _is_strict_bool(prov.get(bkey)):
            raise SchemaError(f"provenance.{bkey} must be a strict bool")
    contam = prov.get("contaminated_sources_used")
    if not isinstance(contam, list) or any(not isinstance(x, str) for x in contam):
        raise SchemaError("provenance.contaminated_sources_used must be a list of strings")

    epistemic = prov.get("epistemic_timeline_prospective", False)
    if not _is_strict_bool(epistemic):
        raise SchemaError("provenance.epistemic_timeline_prospective must be a strict bool")
    osf = prov.get("osf_public_timestamped", False)
    if not _is_strict_bool(osf):
        raise SchemaError("provenance.osf_public_timestamped must be a strict bool")

    cfg = _parse_thresholds(data.get("thresholds"))

    seen_ids: set[str] = set()
    raw_strata = data.get("main_strata")
    if not isinstance(raw_strata, list):
        raise SchemaError("main_strata must be a list")
    strata: list[dict[str, Any]] = []
    seen_sids: set[str] = set()
    for si, st in enumerate(raw_strata):
        if not isinstance(st, dict):
            raise SchemaError(f"main_strata[{si}] must be a JSON object")
        sid = st.get("stratum_id")
        if not isinstance(sid, str) or not sid.strip():
            raise SchemaError(f"main_strata[{si}].stratum_id must be a non-empty string")
        if sid in seen_sids:
            raise SchemaError(f"duplicate stratum_id: {sid!r}")
        seen_sids.add(sid)
        units = _parse_unit_list(st.get("units"), f"main_strata[{si}].units", seen_ids, require_preds=True)
        strata.append({"stratum_id": sid, "units": units})

    t_pre = _parse_unit_list(data.get("t_pre_units"), "t_pre_units", seen_ids, require_preds=True)
    nc1 = _parse_unit_list(data.get("nc1_controls"), "nc1_controls", seen_ids, require_preds=True)
    nc3 = _parse_unit_list(data.get("nc3_sentinel_units"), "nc3_sentinel_units", seen_ids, require_preds=True)

    return {
        "track": track,
        "provenance": {
            "qold_granularity": prov["qold_granularity"],
            "qold_frozen_before_outcome": prov["qold_frozen_before_outcome"],
            "post_innovation_assays_excluded": prov["post_innovation_assays_excluded"],
            "contaminated_sources_used": list(contam),
            "epistemic_timeline_prospective": epistemic,
            "osf_public_timestamped": osf,
        },
        "thresholds": cfg,
        "main_strata": strata,
        "t_pre_units": t_pre,
        "nc1_controls": nc1,
        "nc3_sentinel_units": nc3,
    }


# ---------------------------------------------------------------------------
# Component evaluations
# ---------------------------------------------------------------------------


def _evaluate_observer_block(
    units: list[dict[str, Any]],
    max_gap: Fraction,
) -> dict[str, Any]:
    labels = [u["label"] for u in units]
    n = len(labels)
    n_pos = sum(labels)
    if n == 0 or n_pos == 0 or n_pos == n:
        return {
            "vacuous": True,
            "n_units": n,
            "n_pos": n_pos,
            "n_neg": n - n_pos,
        }
    p_maj = [
        u["pred_maj"] if u["pred_maj"] is not None else fallback
        for u, fallback in zip(units, loo_majority_preds(labels))
    ]
    p_qold = [u["pred_qold"] for u in units]
    p_qnew = [u["pred_qnew"] for u in units]

    obs_preds: dict[str, list[int]] = {
        "OBS_MAJ": p_maj,
        "OBS_QOLD": p_qold,
        "OBS_QNEW": p_qnew,
    }
    extra_names = sorted({k for u in units for k in u["extra_observers"].keys()})
    for name in extra_names:
        if all(name in u["extra_observers"] for u in units):
            obs_preds[name] = [u["extra_observers"][name] for u in units]

    accs = {k: exact_accuracy(v, labels) for k, v in obs_preds.items()}
    bal_accs = {k: exact_balanced_accuracy(v, labels) for k, v in obs_preds.items()}
    acc_maj = accs["OBS_MAJ"]
    bal_maj = bal_accs["OBS_MAJ"]
    acc_union = max(accs.values())
    bal_union = max(v for v in bal_accs.values() if v is not None)
    union_winner = sorted(k for k, v in accs.items() if v == acc_union)

    qold_gap_raw = accs["OBS_QOLD"] - acc_maj
    qold_gap_bal = (bal_accs["OBS_QOLD"] - bal_maj) if (bal_accs["OBS_QOLD"] is not None and bal_maj is not None) else Fraction(0, 1)
    union_gap_raw = acc_union - acc_maj
    union_gap_bal = (bal_union - bal_maj) if bal_maj is not None else Fraction(0, 1)

    return {
        "vacuous": False,
        "n_units": n,
        "n_pos": n_pos,
        "n_neg": n - n_pos,
        "acc_maj": fmt_rational(acc_maj),
        "acc_qold": fmt_rational(accs["OBS_QOLD"]),
        "acc_qnew": fmt_rational(accs["OBS_QNEW"]),
        "acc_union": fmt_rational(acc_union),
        "union_best_observers": union_winner,
        "bal_acc_maj": fmt_rational(bal_maj) if bal_maj is not None else None,
        "bal_acc_qold": fmt_rational(bal_accs["OBS_QOLD"]) if bal_accs["OBS_QOLD"] is not None else None,
        "bal_acc_qnew": fmt_rational(bal_accs["OBS_QNEW"]) if bal_accs["OBS_QNEW"] is not None else None,
        "bal_acc_union": fmt_rational(bal_union),
        "qold_gap_raw": fmt_rational(qold_gap_raw),
        "qold_gap_bal": fmt_rational(qold_gap_bal),
        "union_gap_raw": fmt_rational(union_gap_raw),
        "union_gap_bal": fmt_rational(union_gap_bal),
        "qold_leaks": (qold_gap_raw > max_gap) or (qold_gap_bal > max_gap),
        "union_separates": (union_gap_raw > max_gap) or (union_gap_bal > max_gap),
        "union_beats_qold": (acc_union > accs["OBS_QOLD"]) or (
            bal_accs["OBS_QOLD"] is not None and bal_union > bal_accs["OBS_QOLD"]
        ),
        "raw_accuracies": {k: fmt_rational(v) for k, v in sorted(accs.items())},
        "preds_qold": p_qold,
        "preds_qnew": p_qnew,
        "preds_maj": p_maj,
        "labels": labels,
    }


def _check_refinement(all_units: list[dict[str, Any]]) -> dict[str, Any]:
    """Verify qNew >= QOld on every unordered pair across all supplied records."""
    violations: list[dict[str, str]] = []
    total_pairs = 0
    total_violations = 0
    n = len(all_units)
    for i in range(n):
        ua = all_units[i]
        for j in range(i + 1, n):
            ub = all_units[j]
            total_pairs += 1
            if ua["qold_key"] != ub["qold_key"] and ua["qnew_key"] == ub["qnew_key"]:
                total_violations += 1
                if len(violations) < 10:
                    violations.append({"unit_a": ua["unit_id"], "unit_b": ub["unit_id"]})
    return {
        "pass": total_violations == 0,
        "pairs_checked": total_pairs,
        "violation_count": total_violations,
        "sample_violations": violations,
    }


def _analyze_colliding_pairs(
    mixed_strata: list[dict[str, Any]],
    cfg: dict[str, Any],
) -> dict[str, Any]:
    """Compute Ker(QOld) colliding discordant pairs and exact Fisher rate tests per stratum."""
    req_den = cfg["require_rate_denominators"]
    min_diff: Fraction = cfg["h1_min_rate_diff"]
    pair_alpha: Fraction = cfg["h1_pair_alpha"]
    fisher_sided: str = cfg["fisher_sided"]
    min_pairs: int = cfg["min_h1_colliding_pairs_per_stratum"]
    min_strata: int = cfg["min_mixed_strata"]

    per_stratum: list[dict[str, Any]] = []
    strata_with_colliding_pairs = 0
    strata_power_feasible = 0
    strata_h1_pass = 0

    for st in mixed_strata:
        units = st["units"]
        by_qold: dict[Any, list[dict[str, Any]]] = {}
        for u in units:
            by_qold.setdefault(u["qold_key"], []).append(u)

        colliding_discordant = 0
        power_feasible_pairs = 0
        qualifying_pairs = 0
        participant_ids: set[str] = set()
        sample_pairs: list[dict[str, Any]] = []

        for members in by_qold.values():
            pos = [u for u in members if u["label"] == 1]
            neg = [u for u in members if u["label"] == 0]
            for ua in pos:
                for ub in neg:
                    colliding_discordant += 1
                    participant_ids.add(ua["unit_id"])
                    participant_ids.add(ub["unit_id"])
                    if req_den and ua["n_trials"] is not None and ub["n_trials"] is not None:
                        min_p = exact_fisher_min_p(ua["n_trials"], ub["n_trials"], sided=fisher_sided)
                        if min_p <= pair_alpha:
                            power_feasible_pairs += 1
                        ra = Fraction(ua["k_success"], ua["n_trials"])
                        rb = Fraction(ub["k_success"], ub["n_trials"])
                        diff = abs(ra - rb)
                        pf = exact_fisher_pvalue(
                            ua["k_success"], ua["n_trials"], ub["k_success"], ub["n_trials"], sided=fisher_sided
                        )
                        qual = (diff >= min_diff) and (pf <= pair_alpha)
                        if qual:
                            qualifying_pairs += 1
                        if len(sample_pairs) < 5:
                            sample_pairs.append({
                                "unit_pos": ua["unit_id"],
                                "unit_neg": ub["unit_id"],
                                "rate_pos": fmt_rational(ra),
                                "rate_neg": fmt_rational(rb),
                                "abs_rate_diff": fmt_rational(diff),
                                "fisher_p": fmt_rational(pf),
                                "min_achievable_fisher_p": fmt_rational(min_p),
                                "qualifies": qual,
                            })
                    else:
                        power_feasible_pairs += 1
                        qualifying_pairs += 1

        if colliding_discordant >= min_pairs:
            strata_with_colliding_pairs += 1
        if power_feasible_pairs >= min_pairs:
            strata_power_feasible += 1
        if qualifying_pairs >= min_pairs:
            strata_h1_pass += 1

        pooled_fisher: dict[str, Any] | None = None
        if req_den and participant_ids:
            pos_part = [u for u in units if u["unit_id"] in participant_ids and u["label"] == 1]
            neg_part = [u for u in units if u["unit_id"] in participant_ids and u["label"] == 0]
            if pos_part and neg_part:
                kp = sum(u["k_success"] for u in pos_part)
                np = sum(u["n_trials"] for u in pos_part)
                kn = sum(u["k_success"] for u in neg_part)
                nn = sum(u["n_trials"] for u in neg_part)
                pf_pool = exact_fisher_pvalue(kp, np, kn, nn, sided=fisher_sided)
                pooled_fisher = {
                    "k_pos": kp,
                    "n_pos": np,
                    "k_neg": kn,
                    "n_neg": nn,
                    "rate_pos": fmt_rational(Fraction(kp, np)),
                    "rate_neg": fmt_rational(Fraction(kn, nn)),
                    "abs_rate_diff": fmt_rational(abs(Fraction(kp, np) - Fraction(kn, nn))),
                    "fisher_p": fmt_rational(pf_pool),
                }

        per_stratum.append({
            "stratum_id": st["stratum_id"],
            "colliding_discordant_pairs": colliding_discordant,
            "power_feasible_colliding_pairs": power_feasible_pairs,
            "qualifying_h1_pairs": qualifying_pairs,
            "pass": qualifying_pairs >= min_pairs,
            "pooled_colliding_fisher": pooled_fisher,
            "sample_pairs": sample_pairs,
        })

    return {
        "pass": strata_h1_pass >= min_strata,
        "required_strata": min_strata,
        "required_pairs_per_stratum": min_pairs,
        "strata_with_colliding_pairs": strata_with_colliding_pairs,
        "strata_power_feasible": strata_power_feasible,
        "strata_passing_h1": strata_h1_pass,
        "rate_denominators_applied": req_den,
        "h1_min_rate_diff": fmt_rational(min_diff),
        "h1_pair_alpha": fmt_rational(pair_alpha),
        "fisher_sided": fisher_sided,
        "per_stratum": per_stratum,
    }


def _route_result(
    *,
    verdict: str,
    manifest_verdict: str,
    reasons: list[str],
    track: str,
    provenance: dict[str, Any],
    checks: dict[str, Any],
) -> dict[str, Any]:
    out = {
        "schema": OUTPUT_SCHEMA,
        "benchmark_id": BENCHMARK_ID,
        "track": track,
        "verdict": verdict,
        "manifest_overall_verdict": manifest_verdict,
        "reasons": reasons,
        "q14_positive_half_closed": False,
        "epistemic_timeline_prospective": provenance.get("epistemic_timeline_prospective", False),
        "osf_public_timestamped": provenance.get("osf_public_timestamped", False),
        "checks": checks,
    }
    _check_no_floats(out)
    return out


def evaluate_bundle(data: Any) -> dict[str, Any]:
    """Run the full v2 routing precedence table on a parsed JSON bundle."""
    try:
        bundle = _parse_bundle(data)
    except SchemaError as exc:
        out = {
            "schema": OUTPUT_SCHEMA,
            "benchmark_id": BENCHMARK_ID,
            "track": None,
            "verdict": "SCHEMA_INVALID",
            "manifest_overall_verdict": "INCONCLUSIVE",
            "reasons": [str(exc)],
            "q14_positive_half_closed": False,
            "epistemic_timeline_prospective": False,
            "osf_public_timestamped": False,
            "checks": {},
        }
        _check_no_floats(out)
        return out

    cfg = bundle["thresholds"]
    prov = bundle["provenance"]
    track = bundle["track"]
    strata = bundle["main_strata"]
    t_pre = bundle["t_pre_units"]
    nc1 = bundle["nc1_controls"]
    nc3 = bundle["nc3_sentinel_units"]

    # Step 2: Hard-fail supply gates S1-S4
    all_main_units = [u for st in strata for u in st["units"]]
    all_units = all_main_units + t_pre + nc1 + nc3
    missing_qold_count = sum(1 for u in all_units if u["qold_is_null"])
    s1_pass = (prov["qold_granularity"] == "unit_level") and (missing_qold_count == 0)

    if cfg["require_rate_denominators"]:
        missing_den_count = sum(1 for u in all_main_units if u["n_trials"] is None)
        s2_pass = (len(all_main_units) > 0) and (missing_den_count == 0)
    else:
        missing_den_count = sum(1 for u in all_main_units if u["n_trials"] is None)
        s2_pass = True

    mixed_strata: list[dict[str, Any]] = []
    stratum_pair_counts: dict[str, int] = {}
    for st in strata:
        n_pos = sum(u["label"] for u in st["units"])
        n_neg = len(st["units"]) - n_pos
        pairs = n_pos * n_neg
        stratum_pair_counts[st["stratum_id"]] = pairs
        if pairs > 0:
            mixed_strata.append(st)
    qualifying_s3_strata = sum(
        1 for st in mixed_strata if stratum_pair_counts[st["stratum_id"]] >= cfg["min_discordant_pairs_per_stratum"]
    )
    s3_pass = qualifying_s3_strata >= cfg["min_mixed_strata"]

    s4_pass = (
        prov["post_innovation_assays_excluded"]
        and prov["qold_frozen_before_outcome"]
        and len(prov["contaminated_sources_used"]) == 0
    )

    supply_report = {
        "S1_unit_level_qold": {
            "pass": s1_pass,
            "qold_granularity": prov["qold_granularity"],
            "missing_qold_count": missing_qold_count,
        },
        "S2_rate_denominators": {
            "pass": s2_pass,
            "required": cfg["require_rate_denominators"],
            "missing_denominator_count": missing_den_count,
        },
        "S3_within_stratum_supply": {
            "pass": s3_pass,
            "required_strata": cfg["min_mixed_strata"],
            "required_pairs_per_stratum": cfg["min_discordant_pairs_per_stratum"],
            "qualifying_strata": qualifying_s3_strata,
            "mixed_strata_count": len(mixed_strata),
            "stratum_discordant_pairs": stratum_pair_counts,
        },
        "S4_non_contaminated_qold_audit": {
            "pass": s4_pass,
            "post_innovation_assays_excluded": prov["post_innovation_assays_excluded"],
            "qold_frozen_before_outcome": prov["qold_frozen_before_outcome"],
            "contaminated_sources_used": prov["contaminated_sources_used"],
        },
    }
    supply_reasons: list[str] = []
    if not s1_pass:
        supply_reasons.append("S1_UNIT_LEVEL_QOLD_FAILED")
    if not s2_pass:
        supply_reasons.append("S2_RATE_DENOMINATORS_FAILED")
    if not s3_pass:
        supply_reasons.append("S3_WITHIN_STRATUM_SUPPLY_FAILED")
    if not s4_pass:
        supply_reasons.append("S4_NON_CONTAMINATED_QOLD_AUDIT_FAILED")
    if supply_reasons:
        return _route_result(
            verdict="SUPPLY_LIMITED",
            manifest_verdict="INCONCLUSIVE",
            reasons=supply_reasons,
            track=track,
            provenance=prov,
            checks={"supply": supply_report},
        )

    # Step 3: Pairwise refinement invariant qNew >= QOld across ALL supplied units
    refinement = _check_refinement(all_units)
    if not refinement["pass"]:
        return _route_result(
            verdict="REFINEMENT_VIOLATED",
            manifest_verdict="INCONCLUSIVE",
            reasons=["QNEW_DOES_NOT_REFINE_QOLD"],
            track=track,
            provenance=prov,
            checks={"supply": supply_report, "refinement": refinement},
        )

    # Step 4: Blindness (t_pre H3), NC3_QOLD_HIDDEN_READING_B, and NC1
    max_gap: Fraction = cfg["h3_max_gap_over_maj"]
    h3_block = _evaluate_observer_block(t_pre, max_gap)
    nc3_block = _evaluate_observer_block(nc3, max_gap)
    nc1_block = _evaluate_observer_block(nc1, max_gap)

    leak_reasons: list[str] = []
    if h3_block["vacuous"]:
        h3_status = "VACUOUS_ONE_CLASS"
    elif h3_block["qold_leaks"]:
        h3_status = "FAIL_QOLD_LEAKS_AT_T_PRE"
        leak_reasons.append("QOLD_LEAKS_AT_T_PRE")
    elif h3_block["union_separates"]:
        h3_status = "FAIL_HIDDEN_READING_B_AT_T_PRE"
        leak_reasons.append("NC3_HIDDEN_READING_B_AT_T_PRE")
    else:
        h3_status = "PASS_NON_VACUOUS"

    if nc3_block["vacuous"]:
        nc3_sentinel_status = "VACUOUS_OR_MISSING"
    elif nc3_block["qold_leaks"]:
        nc3_sentinel_status = "FAIL_SENTINEL_QOLD_LEAKS"
        leak_reasons.append("NC3_SENTINEL_QOLD_LEAKS")
    elif not (nc3_block["union_separates"] and nc3_block["union_beats_qold"]):
        nc3_sentinel_status = "FAIL_SENTINEL_TRAP_MISSED"
        leak_reasons.append("NC3_SENTINEL_TRAP_MISSED")
    else:
        nc3_sentinel_status = "PASS_NON_VACUOUS"

    nc1_mcn: dict[str, Any] | None = None
    if nc1_block["vacuous"]:
        nc1_status = "VACUOUS_SINGLE_CLASS"
    else:
        b1 = sum(1 for pq, po, y in zip(nc1_block["preds_qnew"], nc1_block["preds_qold"], nc1_block["labels"]) if pq == y and po != y)
        c1 = sum(1 for pq, po, y in zip(nc1_block["preds_qnew"], nc1_block["preds_qold"], nc1_block["labels"]) if pq != y and po == y)
        p1 = exact_mcnemar_pvalue(b1, c1, sided=cfg["mcnemar_sided"])
        acc_new1 = Fraction(nc1_block["acc_qnew"])
        acc_maj1 = Fraction(nc1_block["acc_maj"])
        acc_old1 = Fraction(nc1_block["acc_qold"])
        false_alarm = (p1 <= cfg["h2_alpha"]) and (acc_new1 > acc_maj1) and (acc_new1 > acc_old1)
        nc1_mcn = {"b": b1, "c": c1, "p_exact": fmt_rational(p1), "false_alarm": false_alarm}
        if false_alarm:
            nc1_status = "FAIL_FALSE_ALARM"
            leak_reasons.append("NC1_FALSE_ALARM")
        else:
            nc1_status = "CLEAN_NON_VACUOUS"

    def _public_obs(blk: dict[str, Any]) -> dict[str, Any]:
        return {k: v for k, v in blk.items() if k not in ("preds_qold", "preds_qnew", "preds_maj", "labels")}

    controls_report = {
        "H3_t_pre": {"status": h3_status, **_public_obs(h3_block)},
        "NC3_QOLD_HIDDEN_READING_B_sentinel": {"status": nc3_sentinel_status, **_public_obs(nc3_block)},
        "NC1_non_innovation": {"status": nc1_status, **_public_obs(nc1_block), "mcnemar": nc1_mcn},
    }
    if leak_reasons:
        return _route_result(
            verdict="LEAKING_QOLD_OR_NC_FAILED",
            manifest_verdict="DEFEATED",
            reasons=leak_reasons,
            track=track,
            provenance=prov,
            checks={"supply": supply_report, "refinement": refinement, "controls": controls_report},
        )

    # Step 5: Exact power-feasibility pre-check (and H1 pair denominator audit)
    h1_report = _analyze_colliding_pairs(mixed_strata, cfg)
    eval_units = [u for st in mixed_strata for u in st["units"]]
    n_eval = len(eval_units)
    h2_alpha: Fraction = cfg["h2_alpha"]
    mcn_sided: str = cfg["mcnemar_sided"]
    alt_prob: Fraction = cfg["power_alt_prob"]
    min_power: Fraction = cfg["power_min_target"]

    min_p_mcn = exact_mcnemar_min_p(n_eval, sided=mcn_sided)
    power_mcn = exact_mcnemar_power(n_eval, alt_prob, h2_alpha, sided=mcn_sided)
    n_perm = 1
    for st in mixed_strata:
        n_perm *= math.comb(len(st["units"]), sum(u["label"] for u in st["units"]))
    min_p_perm = Fraction(1, n_perm) if n_perm > 0 else Fraction(1, 1)

    power_reasons: list[str] = []
    if min_p_mcn > h2_alpha:
        power_reasons.append("MCNEMAR_MIN_P_UNATTAINABLE")
    if power_mcn < min_power:
        power_reasons.append("MCNEMAR_EXACT_POWER_BELOW_TARGET")
    if min_p_perm > h2_alpha:
        power_reasons.append("PERM_SPACE_MIN_P_UNATTAINABLE")
    if (
        cfg["require_rate_denominators"]
        and h1_report["strata_with_colliding_pairs"] >= cfg["min_mixed_strata"]
        and h1_report["strata_power_feasible"] < cfg["min_mixed_strata"]
    ):
        power_reasons.append("H1_PAIR_DENOMINATORS_INSUFFICIENT_POWER")

    strata_pl = [
        (st["stratum_id"], [u["pred_qnew"] for u in st["units"]], [u["label"] for u in st["units"]])
        for st in mixed_strata
    ]
    perm_report = exact_stratified_perm_test(
        strata_pl,
        perm_mode=cfg["perm_mode"],
        max_direct_perm_enum=cfg["max_direct_perm_enum"],
        max_dp_work=cfg["max_dp_work"],
    )
    if perm_report["status"] != "OK":
        power_reasons.append("EXACT_ENUMERATION_CAP_EXCEEDED")

    power_report = {
        "n_eval_units": n_eval,
        "h2_alpha": fmt_rational(h2_alpha),
        "mcnemar_sided": mcn_sided,
        "mcnemar_min_achievable_p": fmt_rational(min_p_mcn),
        "power_alt_prob": fmt_rational(alt_prob),
        "power_min_target": fmt_rational(min_power),
        "mcnemar_exact_power_at_alt": fmt_rational(power_mcn),
        "total_permutations": n_perm,
        "perm_space_min_achievable_p": fmt_rational(min_p_perm),
        "pass": len(power_reasons) == 0,
        "failure_reasons": power_reasons,
    }
    if power_reasons:
        return _route_result(
            verdict="INSUFFICIENT_POWER",
            manifest_verdict="INCONCLUSIVE",
            reasons=power_reasons,
            track=track,
            provenance=prov,
            checks={
                "supply": supply_report,
                "refinement": refinement,
                "controls": controls_report,
                "power": power_report,
                "H1": h1_report,
                "NC2_stratified_perm": perm_report,
            },
        )

    # Step 6: H2 (exact McNemar + exact stratified permutation) & routing
    labels_all: list[int] = []
    pqold_all: list[int] = []
    pqnew_all: list[int] = []
    pmaj_all: list[int] = []
    for st in mixed_strata:
        s_labels = [u["label"] for u in st["units"]]
        s_maj_default = loo_majority_preds(s_labels)
        for u, mdef in zip(st["units"], s_maj_default):
            labels_all.append(u["label"])
            pqold_all.append(u["pred_qold"])
            pqnew_all.append(u["pred_qnew"])
            pmaj_all.append(u["pred_maj"] if u["pred_maj"] is not None else mdef)

    b = sum(1 for pq, po, y in zip(pqnew_all, pqold_all, labels_all) if pq == y and po != y)
    c = sum(1 for pq, po, y in zip(pqnew_all, pqold_all, labels_all) if pq != y and po == y)
    p_mcn = exact_mcnemar_pvalue(b, c, sided=mcn_sided)
    p_perm = Fraction(perm_report["p_exact"])
    acc_maj = exact_accuracy(pmaj_all, labels_all)
    acc_qold = exact_accuracy(pqold_all, labels_all)
    acc_qnew = exact_accuracy(pqnew_all, labels_all)

    h2_pass = (
        (p_mcn <= h2_alpha)
        and (p_perm <= h2_alpha)
        and (acc_qnew > acc_maj)
        and (acc_qnew > acc_qold)
    )
    h2_report = {
        "pass": h2_pass,
        "acc_maj": fmt_rational(acc_maj),
        "acc_qold": fmt_rational(acc_qold),
        "acc_qnew": fmt_rational(acc_qnew),
        "mcnemar": {
            "b": b,
            "c": c,
            "sided": mcn_sided,
            "p_exact": fmt_rational(p_mcn),
        },
        "stratified_permutation": perm_report,
    }
    all_checks = {
        "supply": supply_report,
        "refinement": refinement,
        "controls": controls_report,
        "power": power_report,
        "H1": h1_report,
        "H2": h2_report,
    }

    if not h2_pass:
        return _route_result(
            verdict="DEFEATED",
            manifest_verdict="DEFEATED",
            reasons=["H2_FAILED_UNDER_ADEQUATE_POWER"],
            track=track,
            provenance=prov,
            checks=all_checks,
        )
    if not h1_report["pass"]:
        return _route_result(
            verdict="MIXED",
            manifest_verdict="MIXED",
            reasons=["H2_PASSED_BUT_H1_COLLIDING_RATE_TEST_FAILED"],
            track=track,
            provenance=prov,
            checks=all_checks,
        )

    vacuous_reasons: list[str] = []
    if h3_status != "PASS_NON_VACUOUS":
        vacuous_reasons.append("H3_T_PRE_VACUOUS_OR_MISSING")
    if nc1_status != "CLEAN_NON_VACUOUS":
        vacuous_reasons.append("NC1_VACUOUS_OR_MISSING")
    if nc3_sentinel_status != "PASS_NON_VACUOUS":
        vacuous_reasons.append("NC3_SENTINEL_VACUOUS_OR_MISSING")
    if vacuous_reasons:
        return _route_result(
            verdict="INCONCLUSIVE",
            manifest_verdict="INCONCLUSIVE",
            reasons=vacuous_reasons,
            track=track,
            provenance=prov,
            checks=all_checks,
        )

    return _route_result(
        verdict="PASS",
        manifest_verdict="PASS",
        reasons=["ALL_GATES_POWER_REFINEMENT_H1_H2_H3_AND_NC1_NC3_PASSED"],
        track=track,
        provenance=prov,
        checks=all_checks,
    )


def evaluate_file(bundle_path: Path) -> dict[str, Any]:
    try:
        raw_text = bundle_path.read_text(encoding="utf-8")
        data = json.loads(
            raw_text,
            parse_float=_reject_float_or_const,
            parse_constant=_reject_float_or_const,
        )
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        out = {
            "schema": OUTPUT_SCHEMA,
            "benchmark_id": BENCHMARK_ID,
            "track": None,
            "verdict": "SCHEMA_INVALID",
            "manifest_overall_verdict": "INCONCLUSIVE",
            "reasons": [f"failed to load bundle: {exc}"],
            "q14_positive_half_closed": False,
            "epistemic_timeline_prospective": False,
            "osf_public_timestamped": False,
            "checks": {},
        }
        _check_no_floats(out)
        return out
    return evaluate_bundle(data)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=f"{BENCHMARK_ID} exact evaluator")
    parser.add_argument("--input", type=Path, help="Path to JSON benchmark bundle")
    parser.add_argument("--check-freeze", action="store_true", help="Verify FREEZE-SPEC.json SHA-256 locks")
    parser.add_argument(
        "--freeze-spec",
        type=Path,
        default=DEFAULT_FREEZE_SPEC,
        help="Path to FREEZE-SPEC.json (default: sibling file)",
    )
    args = parser.parse_args(argv)

    if not args.check_freeze and args.input is None:
        parser.error("specify --input <bundle.json> and/or --check-freeze")

    if args.check_freeze:
        ok, report = verify_freeze_spec(args.freeze_spec)
        _check_no_floats(report)
        print(json.dumps(report, indent=2, sort_keys=True))
        if not ok:
            return 1
        if args.input is None:
            return 0

    result = evaluate_file(args.input)
    _check_no_floats(result)
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
