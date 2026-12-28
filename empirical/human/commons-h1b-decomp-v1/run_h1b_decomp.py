#!/usr/bin/env python3
"""Exact-arithmetic decomposition of COMMONS-OVERSIGHT-V1 H1b shortfall reversal.

Experiment ID: COMMONS-H1B-DECOMP-V1
Standing: external-world (secondary exploratory reanalysis of HTG-2008 microdata).

Pure Python 3.11+ standard library only; safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point literals or float math (exact `int` and `fractions.Fraction`)
- ZERO user-home paths
- ZERO imports of live repo modules

Usage:
  python3 -B -O empirical/human/commons-h1b-decomp-v1/run_h1b_decomp.py --self-check
  python3 -B -O empirical/human/commons-h1b-decomp-v1/run_h1b_decomp.py --run
  python3 -B -O empirical/human/commons-h1b-decomp-v1/run_h1b_decomp.py --check
"""

from __future__ import annotations

from collections import defaultdict
import csv
from fractions import Fraction
import hashlib
import io
import json
from math import comb
from pathlib import Path
import sys
import zipfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
ZIP_REL_PATH = "empirical/human/commons-oversight-v1/data/HerrmannThoeniGaechter.zip"
ZIP_PATH = REPO_ROOT / ZIP_REL_PATH
CSV_MEMBER = "HerrmannThoeniGaechterDATA.csv"
RESULTS_JSON_PATH = HERE / "RESULTS.json"
RESULTS_MD_PATH = HERE / "RESULTS.md"
STATUS_JSON_PATH = HERE / "status.json"

EXPERIMENT_ID = "COMMONS-H1B-DECOMP-V1"
FREEZE_SCHEMA = "COMMONS-H1B-DECOMP-V1-FREEZE-SPEC"
STATUS_SCHEMA = "empirical-verdict-manifest/v1"
EXPECTED_ZIP_SHA256 = "eb78d1128787355734ce05db8a9e0912a6eec5637adf00d278917f5a9dc4b2b0"

ENDOWMENT = 20
GROUP_SIZE = 4
EXPECTED_PERIODS = 10
HIGH_BUFFER_THRESHOLD = Fraction(15, 1)
LOW_BUFFER_THRESHOLD = Fraction(10, 1)

MIN_BALANCED_SOCIETIES = 6
MIN_MATCHED_TRANS_PER_REGIME = 5
ALPHA_ONE_SIDED = Fraction(1, 20)
EQUIV_BAND = Fraction(1, 5)  # 0.20 punishment pts/dyad (0.60 target deduction tokens)

VERDICT_TO_STATUS_MAP: dict[str, str] = {
    "CONTRAST_VIGILANCE": "PARTIAL",
    "MASKING_COMPLACENCY": "PARTIAL",
    "PURE_OPPORTUNITY_ARTIFACT": "DEFEATED",
    "SUPPLY_LIMITED": "INCONCLUSIVE",
}


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            digest.update(chunk)
    return digest.hexdigest()


def compute_manifest_sha256(manifest: dict) -> str:
    payload = {k: v for k, v in manifest.items() if k != "manifest_sha256"}
    encoded = json.dumps(
        payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def frac_str(val: Fraction | None) -> str | None:
    if val is None:
        return None
    return f"{val.numerator}/{val.denominator}"


def frac_decimal_str(val: Fraction | None, digits: int = 4) -> str | None:
    """Exact rounded decimal string using integer math only (display only)."""
    if val is None:
        return None
    neg = val < 0
    num = abs(val.numerator)
    den = val.denominator
    scale = 10**digits
    scaled = (num * scale * 2 + den) // (2 * den)
    whole, rem = divmod(scaled, scale)
    sign = "-" if neg and (whole != 0 or rem != 0) else ""
    return f"{sign}{whole}.{rem:0{digits}d}"


def signed_dec(val: Fraction | None, digits: int = 4) -> str:
    s = frac_decimal_str(val, digits)
    if s is None:
        return "—"
    if not s.startswith("-") and s != "0." + "0" * digits:
        return "+" + s
    return s


def strip_private(d: dict) -> dict:
    return {k: v for k, v in d.items() if not k.startswith("_")}


def exact_mean(values: list[Fraction]) -> Fraction:
    if not values:
        raise ValueError("Cannot compute mean of empty list")
    return sum(values, Fraction(0, 1)) / len(values)


def exact_median(values: list[Fraction]) -> Fraction:
    if not values:
        raise ValueError("Cannot compute median of empty list")
    ordered = sorted(values)
    n = len(ordered)
    mid = n // 2
    if n % 2 == 1:
        return ordered[mid]
    return (ordered[mid - 1] + ordered[mid]) / 2


def exact_midranks(values: list[Fraction]) -> list[Fraction]:
    indexed = sorted(enumerate(values), key=lambda item: item[1])
    ranks: list[Fraction] = [Fraction(0, 1)] * len(values)
    i = 0
    n = len(indexed)
    while i < n:
        j = i
        while j + 1 < n and indexed[j + 1][1] == indexed[i][1]:
            j += 1
        avg_rank = Fraction(i + j + 2, 2)
        for k in range(i, j + 1):
            ranks[indexed[k][0]] = avg_rank
        i = j + 1
    return ranks


def exact_sign_test(diffs: list[Fraction]) -> dict:
    n_pos = sum(1 for d in diffs if d > 0)
    n_neg = sum(1 for d in diffs if d < 0)
    n_zero = sum(1 for d in diffs if d == 0)
    n = n_pos + n_neg
    if n == 0:
        return {
            "n_pos": 0,
            "n_neg": 0,
            "n_zero": n_zero,
            "n_nonzero": 0,
            "p_one_sided_lt0": "1/1",
            "p_one_sided_lt0_dec": "1.000000",
            "p_one_sided_gt0": "1/1",
            "p_one_sided_gt0_dec": "1.000000",
            "p_two_sided": "1/1",
            "p_two_sided_dec": "1.000000",
            "_p_lt0": Fraction(1, 1),
            "_p_gt0": Fraction(1, 1),
        }
    denom = 1 << n
    p_lt0 = Fraction(sum(comb(n, k) for k in range(n_neg, n + 1)), denom)
    p_gt0 = Fraction(sum(comb(n, k) for k in range(n_pos, n + 1)), denom)
    k_max = max(n_pos, n_neg)
    p_two = min(Fraction(1, 1), Fraction(2 * sum(comb(n, k) for k in range(k_max, n + 1)), denom))
    return {
        "n_pos": n_pos,
        "n_neg": n_neg,
        "n_zero": n_zero,
        "n_nonzero": n,
        "p_one_sided_lt0": frac_str(p_lt0),
        "p_one_sided_lt0_dec": frac_decimal_str(p_lt0, 6),
        "p_one_sided_gt0": frac_str(p_gt0),
        "p_one_sided_gt0_dec": frac_decimal_str(p_gt0, 6),
        "p_two_sided": frac_str(p_two),
        "p_two_sided_dec": frac_decimal_str(p_two, 6),
        "_p_lt0": p_lt0,
        "_p_gt0": p_gt0,
    }


def exact_wilcoxon_signed_rank(diffs: list[Fraction]) -> dict:
    """Exact paired Wilcoxon signed-rank test via integer DP over all 2^n sign flips."""
    nonzero = [d for d in diffs if d != 0]
    n_zero = len(diffs) - len(nonzero)
    n = len(nonzero)
    if n == 0:
        return {
            "n_total": len(diffs),
            "n_nonzero": 0,
            "n_zero": n_zero,
            "w_pos": "0/1",
            "w_pos_dec": "0.0",
            "w_neg": "0/1",
            "w_neg_dec": "0.0",
            "direction": "zero",
            "p_one_sided_lt0": "1/1",
            "p_one_sided_lt0_dec": "1.000000",
            "p_one_sided_gt0": "1/1",
            "p_one_sided_gt0_dec": "1.000000",
            "p_two_sided": "1/1",
            "p_two_sided_dec": "1.000000",
            "_p_lt0": Fraction(1, 1),
            "_p_gt0": Fraction(1, 1),
            "_w_pos": Fraction(0, 1),
            "_w_neg": Fraction(0, 1),
        }

    abs_vals = [abs(d) for d in nonzero]
    ranks = exact_midranks(abs_vals)
    doubled_ranks: list[int] = []
    for r in ranks:
        twice = r * 2
        if twice.denominator != 1:
            raise ValueError(f"Expected half-integer midrank, got {r}")
        doubled_ranks.append(twice.numerator)

    w_pos_2 = sum(dr for d, dr in zip(nonzero, doubled_ranks) if d > 0)
    w_neg_2 = sum(dr for d, dr in zip(nonzero, doubled_ranks) if d < 0)
    total_2 = sum(doubled_ranks)
    if w_pos_2 + w_neg_2 != total_2:
        raise ValueError("Internal rank sum invariant violated")

    dp: dict[int, int] = {0: 1}
    for dr in doubled_ranks:
        nxt: dict[int, int] = defaultdict(int)
        for s, cnt in dp.items():
            nxt[s] += cnt
            nxt[s + dr] += cnt
        dp = nxt

    total_outcomes = 1 << n
    count_lt0 = sum(cnt for s, cnt in dp.items() if s >= w_neg_2)
    count_gt0 = sum(cnt for s, cnt in dp.items() if s >= w_pos_2)
    w_max_2 = max(w_pos_2, w_neg_2)
    count_tail = sum(cnt for s, cnt in dp.items() if s >= w_max_2)
    p_lt0 = Fraction(count_lt0, total_outcomes)
    p_gt0 = Fraction(count_gt0, total_outcomes)
    p_two = min(Fraction(1, 1), Fraction(2 * count_tail, total_outcomes))

    w_pos = Fraction(w_pos_2, 2)
    w_neg = Fraction(w_neg_2, 2)
    if w_neg > w_pos:
        direction = "negative"
    elif w_pos > w_neg:
        direction = "positive"
    else:
        direction = "tied"

    return {
        "n_total": len(diffs),
        "n_nonzero": n,
        "n_zero": n_zero,
        "w_pos": frac_str(w_pos),
        "w_pos_dec": frac_decimal_str(w_pos, 1),
        "w_neg": frac_str(w_neg),
        "w_neg_dec": frac_decimal_str(w_neg, 1),
        "direction": direction,
        "p_one_sided_lt0": frac_str(p_lt0),
        "p_one_sided_lt0_dec": frac_decimal_str(p_lt0, 6),
        "p_one_sided_gt0": frac_str(p_gt0),
        "p_one_sided_gt0_dec": frac_decimal_str(p_gt0, 6),
        "p_two_sided": frac_str(p_two),
        "p_two_sided_dec": frac_decimal_str(p_two, 6),
        "_p_lt0": p_lt0,
        "_p_gt0": p_gt0,
        "_w_pos": w_pos,
        "_w_neg": w_neg,
    }


def exact_hodges_lehmann(diffs: list[Fraction]) -> Fraction | None:
    """Exact Hodges-Lehmann pseudo-median: median of all Walsh averages (d_i + d_j)/2 (i <= j)."""
    if not diffs:
        return None
    walsh: list[Fraction] = []
    n = len(diffs)
    for i in range(n):
        for j in range(i, n):
            walsh.append((diffs[i] + diffs[j]) / 2)
    return exact_median(walsh)


def verify_freeze_manifest(freeze_path: Path = FREEZE_PATH) -> dict:
    if not freeze_path.is_file():
        raise ValueError(f"Missing freeze manifest: {freeze_path}")
    manifest = json.loads(freeze_path.read_text(encoding="utf-8"))
    if manifest.get("schema") != FREEZE_SCHEMA:
        raise ValueError(f"Unexpected freeze schema: {manifest.get('schema')!r}")
    if "freeze_commit" in manifest:
        raise ValueError("FREEZE-SPEC.json must not contain freeze_commit")
    if "code_snapshot_pins" in manifest:
        raise ValueError("FREEZE-SPEC.json must not contain code_snapshot_pins when no live code is imported")
    locked = manifest.get("locked_files_sha256", {})
    if not isinstance(locked, dict) or not locked:
        raise ValueError("Empty locked_files_sha256 in freeze manifest")
    base_dir = freeze_path.parent
    for rel_path, expected_hash in sorted(locked.items()):
        if not isinstance(rel_path, str) or not isinstance(expected_hash, str):
            raise ValueError(f"Malformed lock entry: {rel_path!r}")
        cand_local = (base_dir / rel_path).resolve()
        cand_root = (REPO_ROOT / rel_path).resolve()
        if cand_local.is_file():
            target = cand_local
        elif cand_root.is_file():
            target = cand_root
        else:
            raise ValueError(f"Locked file missing: {rel_path}")
        actual = sha256_file(target)
        if actual != expected_hash.strip().lower():
            raise ValueError(
                f"SHA-256 mismatch for {rel_path}: expected {expected_hash}, got {actual}"
            )
    return manifest


def parse_strict_int(raw: str, field_name: str, row_num: int) -> int:
    s = raw.strip()
    if s == "" or not s.lstrip("-").isdigit():
        raise ValueError(f"Row {row_num}: invalid integer for {field_name}: {raw!r}")
    return int(s)


def load_htg_dataset(zip_path: Path = ZIP_PATH) -> dict:
    """Parse HTG 2008 CSV directly from locked zip archive with exact structural checks."""
    actual_sha = sha256_file(zip_path)
    if actual_sha != EXPECTED_ZIP_SHA256:
        raise ValueError(
            f"Input zip SHA-256 mismatch: expected {EXPECTED_ZIP_SHA256}, got {actual_sha}"
        )

    subj_period_contrib: dict[tuple[str, str, str, str, int, int], int] = {}
    subj_period_count: dict[tuple[str, str, str, str, int, int], int] = defaultdict(int)
    dyad_rows_p: list[tuple[str, str, int, int, int, int, int]] = []
    cities: set[str] = set()
    city_groups_p: dict[str, set[str]] = defaultdict(set)
    n_data_rows = 0

    with zipfile.ZipFile(zip_path) as zf:
        with zf.open(CSV_MEMBER) as fh:
            reader = csv.reader(io.TextIOWrapper(fh, encoding="utf-8-sig"))
            for _ in range(3):
                next(reader)
            header = [c.strip() for c in next(reader)]
            required = [
                "sessionid",
                "groupid",
                "subjectid",
                "p",
                "secseq",
                "city",
                "period",
                "senderscontribution",
                "otherscontribution",
                "punishment",
            ]
            for col in required:
                if col not in header:
                    raise ValueError(f"Missing required column: {col}")
            idx = {c: i for i, c in enumerate(header)}

            for row_num, row in enumerate(reader, start=5):
                if not any(row):
                    continue
                n_data_rows += 1
                gid = row[idx["groupid"]].strip()
                sub = row[idx["subjectid"]].strip()
                p = row[idx["p"]].strip()
                sec = parse_strict_int(row[idx["secseq"]], "secseq", row_num)
                city = row[idx["city"]].strip()
                per = parse_strict_int(row[idx["period"]], "period", row_num)
                sc = parse_strict_int(row[idx["senderscontribution"]], "senderscontribution", row_num)
                oc = parse_strict_int(row[idx["otherscontribution"]], "otherscontribution", row_num)
                pun_raw = row[idx["punishment"]].strip()

                if p not in ("N-experiment", "P-experiment"):
                    raise ValueError(f"Row {row_num}: unexpected p={p!r}")
                if sec not in (0, 1):
                    raise ValueError(f"Row {row_num}: unexpected secseq={sec}")
                if not (1 <= per <= EXPECTED_PERIODS):
                    raise ValueError(f"Row {row_num}: unexpected period={per}")
                if not (0 <= sc <= ENDOWMENT) or not (0 <= oc <= ENDOWMENT):
                    raise ValueError(f"Row {row_num}: contribution out of [0,{ENDOWMENT}]")

                cities.add(city)
                key = (city, gid, sub, p, sec, per)
                subj_period_count[key] += 1
                if key in subj_period_contrib:
                    if subj_period_contrib[key] != sc:
                        raise ValueError(f"Row {row_num}: inconsistent senderscontribution for {key}")
                else:
                    subj_period_contrib[key] = sc

                if p == "P-experiment":
                    pun = parse_strict_int(pun_raw, "punishment", row_num)
                    if pun < 0:
                        raise ValueError(f"Row {row_num}: negative punishment={pun}")
                    city_groups_p[city].add(gid)
                    dyad_rows_p.append((city, gid, sec, per, sc, oc, pun))
                else:
                    if pun_raw != "":
                        raise ValueError(f"Row {row_num}: expected empty punishment in N")

    bad_mult = [k for k, cnt in subj_period_count.items() if cnt != GROUP_SIZE - 1]
    if bad_mult:
        raise ValueError(f"Expected {GROUP_SIZE - 1} dyad rows per subject-period; found {len(bad_mult)}")

    grp_per_counts: dict[tuple[str, str, str, int], int] = defaultdict(int)
    for city, gid, _sub, p, _sec, per in subj_period_contrib:
        grp_per_counts[(city, gid, p, per)] += 1
    bad_grp = [k for k, cnt in grp_per_counts.items() if cnt != GROUP_SIZE]
    if bad_grp:
        raise ValueError(f"Expected {GROUP_SIZE} subjects per group-period; found {len(bad_grp)}")

    return {
        "n_data_rows": n_data_rows,
        "n_dyad_rows_p": len(dyad_rows_p),
        "cities": sorted(cities),
        "city_groups_p": {c: sorted(v) for c, v in city_groups_p.items()},
        "subj_period_contrib": subj_period_contrib,
        "dyad_rows_p": dyad_rows_p,
    }


def classify_period_bin(period: int) -> str:
    if period <= 4:
        return "early_2_4"
    if period <= 7:
        return "mid_5_7"
    return "late_8_10"


def classify_target_bin(oc: int) -> str:
    if oc <= 4:
        return "t0_4"
    if oc <= 9:
        return "t5_9"
    if oc <= 14:
        return "t10_14"
    return "t15_20"


def classify_dev_bin(dev: int) -> str:
    if dev == 0:
        return "d0"
    if dev > 0:
        if dev <= 3:
            return "d1_3"
        if dev <= 6:
            return "d4_6"
        if dev <= 10:
            return "d7_10"
        return "d11_20"
    adev = -dev
    if adev <= 3:
        return "dm1_3"
    if adev <= 6:
        return "dm4_6"
    if adev <= 10:
        return "dm7_10"
    return "dm11_20"


def build_transition_dyads(ds: dict) -> dict:
    """Attach prior-round regime (high / mid / low) to every P-experiment dyad at periods 2..10."""
    grp_contrib_sum: dict[tuple[str, str, int], int] = defaultdict(int)
    for (city, gid, _sub, p, _sec, per), sc in ds["subj_period_contrib"].items():
        if p == "P-experiment":
            grp_contrib_sum[(city, gid, per)] += sc

    # Regime of round t in {1..9}
    grp_round_regime: dict[tuple[str, str, int], str] = {}
    raw_trans_counts: dict[str, dict[str, int]] = {
        c: {"high": 0, "mid": 0, "low": 0} for c in ds["cities"]
    }
    for c in ds["cities"]:
        for gid in ds["city_groups_p"][c]:
            for t in range(1, EXPECTED_PERIODS):
                c_t = Fraction(grp_contrib_sum[(c, gid, t)], GROUP_SIZE)
                if c_t >= HIGH_BUFFER_THRESHOLD:
                    reg = "high"
                elif c_t < LOW_BUFFER_THRESHOLD:
                    reg = "low"
                else:
                    reg = "mid"
                grp_round_regime[(c, gid, t)] = reg
                raw_trans_counts[c][reg] += 1

    # Each transition dyad: (city, gid, period_next, sc, oc, pun, regime)
    # where period_next = t + 1 in 2..10, pun is int or Fraction (Fraction allowed in synthetic tests).
    trans_dyads: list[tuple[str, str, int, int, int, int | Fraction, str]] = []
    for city, gid, _sec, per, sc, oc, pun in ds["dyad_rows_p"]:
        if per < 2:
            continue
        reg = grp_round_regime[(city, gid, per - 1)]
        trans_dyads.append((city, gid, per, sc, oc, pun, reg))

    return {
        "cities": ds["cities"],
        "city_groups_p": ds["city_groups_p"],
        "grp_round_regime": grp_round_regime,
        "raw_trans_counts": raw_trans_counts,
        "trans_dyads": trans_dyads,
    }


def dyad_matches_bucket(sc: int, oc: int, bucket: str) -> bool:
    if bucket == "pro_strict":
        return oc < sc
    if bucket == "anti_ge":
        return oc >= sc
    if bucket == "same_eq":
        return oc == sc
    if bucket == "anti_strict":
        return oc > sc
    if bucket == "pro_ge":
        return oc <= sc
    if bucket == "total":
        return True
    raise ValueError(f"Unknown bucket: {bucket!r}")


def classify_four_way_verdict(diffs: list[Fraction]) -> dict:
    """Apply the pre-registered 4-way verdict rule to society-level exact Fraction contrasts."""
    n = len(diffs)
    if n < MIN_BALANCED_SOCIETIES:
        return {
            "verdict": "SUPPLY_LIMITED",
            "sub_reason": "insufficient_balanced_societies",
            "status_manifest_verdict": VERDICT_TO_STATUS_MAP["SUPPLY_LIMITED"],
            "n_balanced_societies": n,
            "min_balanced_societies_required": MIN_BALANCED_SOCIETIES,
            "equiv_band": frac_str(EQUIV_BAND),
            "equiv_band_dec": frac_decimal_str(EQUIV_BAND, 4),
            "alpha_one_sided": frac_str(ALPHA_ONE_SIDED),
            "median_delta": frac_str(exact_median(diffs)) if diffs else None,
            "median_delta_dec": frac_decimal_str(exact_median(diffs), 4) if diffs else None,
            "mean_delta": frac_str(exact_mean(diffs)) if diffs else None,
            "mean_delta_dec": frac_decimal_str(exact_mean(diffs), 4) if diffs else None,
            "hodges_lehmann": frac_str(exact_hodges_lehmann(diffs)) if diffs else None,
            "hodges_lehmann_dec": frac_decimal_str(exact_hodges_lehmann(diffs), 4) if diffs else None,
            "wilcoxon_vs_0": strip_private(exact_wilcoxon_signed_rank(diffs)),
            "sign_test_vs_0": strip_private(exact_sign_test(diffs)),
            "tost_vs_equiv_band": None,
        }

    med = exact_median(diffs)
    mean_d = exact_mean(diffs)
    hl = exact_hodges_lehmann(diffs)
    wx0 = exact_wilcoxon_signed_rank(diffs)
    st0 = exact_sign_test(diffs)

    # TOST exact Wilcoxon tests against +EQUIV_BAND and -EQUIV_BAND
    diffs_minus_eq = [d - EQUIV_BAND for d in diffs]
    diffs_plus_eq = [d + EQUIV_BAND for d in diffs]
    wx_upper = exact_wilcoxon_signed_rank(diffs_minus_eq)
    wx_lower = exact_wilcoxon_signed_rank(diffs_plus_eq)
    tost_equiv_cleared = (
        abs(med) <= EQUIV_BAND
        and wx_upper["_p_lt0"] < ALPHA_ONE_SIDED
        and wx_lower["_p_gt0"] < ALPHA_ONE_SIDED
    )
    strict_gt_band = wx_upper["_p_gt0"] < ALPHA_ONE_SIDED
    strict_lt_neg_band = wx_lower["_p_lt0"] < ALPHA_ONE_SIDED

    if (
        med > EQUIV_BAND
        and wx0["_w_pos"] > wx0["_w_neg"]
        and wx0["_p_gt0"] < ALPHA_ONE_SIDED
    ):
        verdict = "CONTRAST_VIGILANCE"
        sub_reason = "clears_positive_band_and_wilcoxon_gt0"
    elif (
        med < -EQUIV_BAND
        and wx0["_w_neg"] > wx0["_w_pos"]
        and wx0["_p_lt0"] < ALPHA_ONE_SIDED
    ):
        verdict = "MASKING_COMPLACENCY"
        sub_reason = "clears_negative_band_and_wilcoxon_lt0"
    elif tost_equiv_cleared:
        verdict = "PURE_OPPORTUNITY_ARTIFACT"
        sub_reason = "tost_cleared_inside_equiv_band"
    else:
        verdict = "SUPPLY_LIMITED"
        sub_reason = "indeterminate_precision"

    return {
        "verdict": verdict,
        "sub_reason": sub_reason,
        "status_manifest_verdict": VERDICT_TO_STATUS_MAP[verdict],
        "n_balanced_societies": n,
        "min_balanced_societies_required": MIN_BALANCED_SOCIETIES,
        "equiv_band": frac_str(EQUIV_BAND),
        "equiv_band_dec": frac_decimal_str(EQUIV_BAND, 4),
        "alpha_one_sided": frac_str(ALPHA_ONE_SIDED),
        "median_delta": frac_str(med),
        "median_delta_dec": frac_decimal_str(med, 4),
        "mean_delta": frac_str(mean_d),
        "mean_delta_dec": frac_decimal_str(mean_d, 4),
        "hodges_lehmann": frac_str(hl),
        "hodges_lehmann_dec": frac_decimal_str(hl, 4),
        "wilcoxon_vs_0": strip_private(wx0),
        "sign_test_vs_0": strip_private(st0),
        "tost_vs_equiv_band": {
            "upper_bound_test_lt_plus_band": strip_private(wx_upper),
            "lower_bound_test_gt_minus_band": strip_private(wx_lower),
            "tost_equiv_cleared": tost_equiv_cleared,
            "strict_gt_plus_band": strict_gt_band,
            "strict_lt_minus_band": strict_lt_neg_band,
        },
    }


def evaluate_matched_cells(
    td: dict,
    *,
    scope: str,
    key_mode: str,
    bucket: str,
    weighting: str = "equal_cell",
    apply_balance_filter: bool = True,
) -> dict:
    """Exact matched cell decomposition.

    scope: 'society' (within-society) or 'group' (within-group, aggregated to society)
    key_mode: 'exact_dtp' (dev, oc, per), 'exact_dt' (dev, oc), or 'coarsened_dtp'
    bucket: 'pro_strict' | 'anti_ge' | 'same_eq' | 'anti_strict' | 'pro_ge' | 'total'
    weighting: 'equal_cell' or 'min_pair'
    """
    cities = td["cities"]
    raw_trans = td["raw_trans_counts"]

    # Track total high/low eligible dyads in bucket per society for exact coverage reporting
    eligible_dyads_high: dict[str, int] = defaultdict(int)
    eligible_dyads_low: dict[str, int] = defaultdict(int)
    eligible_dyads_mid: dict[str, int] = defaultdict(int)

    # cell_buckets[(city, unit_key, cell_key)][regime] -> list of (pun, gid, t_prior)
    cell_buckets: dict[tuple[str, str, tuple], dict[str, list[tuple[Fraction, str, int]]]] = defaultdict(
        lambda: {"high": [], "low": []}
    )

    for city, gid, per_next, sc, oc, pun, reg in td["trans_dyads"]:
        if not dyad_matches_bucket(sc, oc, bucket):
            continue
        if reg == "high":
            eligible_dyads_high[city] += 1
        elif reg == "low":
            eligible_dyads_low[city] += 1
        else:
            eligible_dyads_mid[city] += 1
            continue

        dev = sc - oc
        if key_mode == "exact_dtp":
            cell_key: tuple = (dev, oc, per_next)
        elif key_mode == "exact_dt":
            cell_key = (dev, oc)
        elif key_mode == "coarsened_dtp":
            cell_key = (classify_dev_bin(dev), classify_target_bin(oc), classify_period_bin(per_next))
        else:
            raise ValueError(f"Unknown key_mode: {key_mode!r}")

        unit_key = city if scope == "society" else gid
        cell_buckets[(city, unit_key, cell_key)][reg].append((Fraction(pun), gid, per_next - 1))

    soc_cells: dict[str, list[tuple[Fraction, int, set[tuple[str, int]], set[tuple[str, int]], int, int]]] = defaultdict(list)
    soc_matched_dyads_high: dict[str, int] = defaultdict(int)
    soc_matched_dyads_low: dict[str, int] = defaultdict(int)
    soc_total_cells_seen: dict[str, int] = defaultdict(int)

    for (city, _unit_key, _cell_key), regimes in cell_buckets.items():
        soc_total_cells_seen[city] += 1
        hl = regimes["high"]
        ll = regimes["low"]
        if not hl or not ll:
            continue
        mh = exact_mean([x[0] for x in hl])
        ml = exact_mean([x[0] for x in ll])
        delta = mh - ml
        trans_h = {(x[1], x[2]) for x in hl}
        trans_l = {(x[1], x[2]) for x in ll}
        weight = 1 if weighting == "equal_cell" else min(len(hl), len(ll))
        soc_cells[city].append((delta, weight, trans_h, trans_l, len(hl), len(ll)))
        soc_matched_dyads_high[city] += len(hl)
        soc_matched_dyads_low[city] += len(ll)

    per_society: dict[str, dict] = {}
    included_cities: list[str] = []
    dropped_imbalanced: list[str] = []
    dropped_no_match: list[str] = []
    diffs_included: list[Fraction] = []
    diffs_all_matched: list[Fraction] = []

    tot_elig_h = 0
    tot_elig_l = 0
    tot_elig_mid = 0
    tot_match_h = 0
    tot_match_l = 0
    tot_matched_cells = 0
    tot_seen_cells = 0

    for c in cities:
        eh = eligible_dyads_high[c]
        el = eligible_dyads_low[c]
        em = eligible_dyads_mid[c]
        mh_cnt = soc_matched_dyads_high[c]
        ml_cnt = soc_matched_dyads_low[c]
        cells = soc_cells[c]
        tot_elig_h += eh
        tot_elig_l += el
        tot_elig_mid += em
        tot_match_h += mh_cnt
        tot_match_l += ml_cnt
        tot_matched_cells += len(cells)
        tot_seen_cells += soc_total_cells_seen[c]

        all_th: set[tuple[str, int]] = set()
        all_tl: set[tuple[str, int]] = set()
        w_sum = 0
        wd_sum = Fraction(0, 1)
        for delta, w, th, tl, _nh, _nl in cells:
            all_th.update(th)
            all_tl.update(tl)
            w_sum += w
            wd_sum += delta * w

        n_mth = len(all_th)
        n_mtl = len(all_tl)
        is_balanced = (
            n_mth >= MIN_MATCHED_TRANS_PER_REGIME
            and n_mtl >= MIN_MATCHED_TRANS_PER_REGIME
        )

        entry: dict = {
            "raw_trans_high": raw_trans[c]["high"],
            "raw_trans_mid": raw_trans[c]["mid"],
            "raw_trans_low": raw_trans[c]["low"],
            "eligible_dyads_high": eh,
            "eligible_dyads_low": el,
            "eligible_dyads_mid_dropped": em,
            "matched_cells": len(cells),
            "unmatched_cells_dropped": soc_total_cells_seen[c] - len(cells),
            "matched_dyads_high": mh_cnt,
            "matched_dyads_low": ml_cnt,
            "unmatched_dyads_high_dropped": eh - mh_cnt,
            "unmatched_dyads_low_dropped": el - ml_cnt,
            "matched_trans_high": n_mth,
            "matched_trans_low": n_mtl,
            "dyad_coverage_high_pct": frac_decimal_str(Fraction(mh_cnt * 100, eh), 2) if eh else None,
            "dyad_coverage_low_pct": frac_decimal_str(Fraction(ml_cnt * 100, el), 2) if el else None,
            "balanced_ge5_each": is_balanced,
        }

        if cells:
            dc = wd_sum / w_sum
            diffs_all_matched.append(dc)
            entry["delta_high_minus_low"] = frac_str(dc)
            entry["delta_high_minus_low_dec"] = frac_decimal_str(dc, 4)
            if not apply_balance_filter or is_balanced:
                included_cities.append(c)
                diffs_included.append(dc)
                entry["included"] = True
                entry["drop_reason"] = None
            else:
                dropped_imbalanced.append(c)
                entry["included"] = False
                entry["drop_reason"] = f"imbalanced_matched_trans({n_mth}_high_vs_{n_mtl}_low)"
        else:
            dropped_no_match.append(c)
            entry["delta_high_minus_low"] = None
            entry["delta_high_minus_low_dec"] = None
            entry["included"] = False
            entry["drop_reason"] = "zero_matched_cells"

        per_society[c] = entry

    coverage = {
        "total_eligible_dyads_high": tot_elig_h,
        "total_eligible_dyads_low": tot_elig_l,
        "total_eligible_dyads_mid_dropped": tot_elig_mid,
        "total_matched_dyads_high": tot_match_h,
        "total_matched_dyads_low": tot_match_l,
        "total_unmatched_dyads_high_dropped": tot_elig_h - tot_match_h,
        "total_unmatched_dyads_low_dropped": tot_elig_l - tot_match_l,
        "total_matched_cells": tot_matched_cells,
        "total_seen_cells": tot_seen_cells,
        "total_unmatched_cells_dropped": tot_seen_cells - tot_matched_cells,
        "dyad_coverage_high_pct": frac_decimal_str(Fraction(tot_match_h * 100, tot_elig_h), 2) if tot_elig_h else None,
        "dyad_coverage_low_pct": frac_decimal_str(Fraction(tot_match_l * 100, tot_elig_l), 2) if tot_elig_l else None,
    }

    stats = classify_four_way_verdict(diffs_included)
    return {
        "scope": scope,
        "key_mode": key_mode,
        "bucket": bucket,
        "weighting": weighting,
        "balance_filter_applied": apply_balance_filter,
        "min_matched_trans_per_regime": MIN_MATCHED_TRANS_PER_REGIME,
        "included_societies": included_cities,
        "dropped_imbalanced": dropped_imbalanced,
        "dropped_no_match": dropped_no_match,
        "coverage": coverage,
        "summary": stats,
        "per_society": per_society,
        "_diffs_included": diffs_included,
        "_diffs_all_matched": diffs_all_matched,
    }


def evaluate_naive_ratio_decomposition(td: dict) -> dict:
    """Reproduce COMMONS-OVERSIGHT-V1 H1b naive shortfall ratios and decompose by bucket."""
    cities = td["cities"]
    soc_stats: dict[str, dict[str, dict[str, Fraction]]] = {
        c: {
            reg: {
                "n_trans": Fraction(0),
                "total": Fraction(0),
                "pro_strict": Fraction(0),
                "anti_ge": Fraction(0),
                "same_eq": Fraction(0),
                "anti_strict": Fraction(0),
                "shortfall": Fraction(0),
                "pro_dyads": Fraction(0),
                "anti_ge_dyads": Fraction(0),
            }
            for reg in ("high", "mid", "low")
        }
        for c in cities
    }

    for (city, _gid, t), reg in td["grp_round_regime"].items():
        soc_stats[city][reg]["n_trans"] += 1

    for city, _gid, _per, sc, oc, pun, reg in td["trans_dyads"]:
        st = soc_stats[city][reg]
        pf = Fraction(pun)
        st["total"] += pf
        st["shortfall"] += Fraction(ENDOWMENT - oc)
        if oc < sc:
            st["pro_strict"] += pf
            st["pro_dyads"] += 1
        else:
            st["anti_ge"] += pf
            st["anti_ge_dyads"] += 1
        if oc == sc:
            st["same_eq"] += pf
        if oc > sc:
            st["anti_strict"] += pf

    def _summarize(num_key: str, den_key: str, scale: int = 1, filter_ge5: bool = False) -> dict:
        diffs: list[Fraction] = []
        used: list[str] = []
        dropped: list[str] = []
        for c in cities:
            sh = soc_stats[c]["high"]
            sl = soc_stats[c]["low"]
            if filter_ge5 and (sh["n_trans"] < MIN_MATCHED_TRANS_PER_REGIME or sl["n_trans"] < MIN_MATCHED_TRANS_PER_REGIME):
                dropped.append(c)
                continue
            dh = sh[den_key] * scale
            dl = sl[den_key] * scale
            if dh > 0 and dl > 0:
                used.append(c)
                diffs.append(sh[num_key] / dh - sl[num_key] / dl)
            else:
                dropped.append(c)
        if not diffs:
            return {"n_societies": 0, "dropped": dropped, "median_delta": None, "wilcoxon": None}
        return {
            "n_societies": len(diffs),
            "used": used,
            "dropped": dropped,
            "median_delta": frac_str(exact_median(diffs)),
            "median_delta_dec": frac_decimal_str(exact_median(diffs), 4),
            "mean_delta": frac_str(exact_mean(diffs)),
            "mean_delta_dec": frac_decimal_str(exact_mean(diffs), 4),
            "wilcoxon_exact": strip_private(exact_wilcoxon_signed_rank(diffs)),
            "_median": exact_median(diffs),
            "_p_gt0": exact_wilcoxon_signed_rank(diffs)["_p_gt0"],
        }

    return {
        "v1_reproduction_all_16": {
            "raw_total_pun_per_subj": _summarize("total", "n_trans", scale=GROUP_SIZE),
            "raw_pro_strict_per_subj": _summarize("pro_strict", "n_trans", scale=GROUP_SIZE),
            "raw_anti_ge_per_subj": _summarize("anti_ge", "n_trans", scale=GROUP_SIZE),
            "total_per_shortfall_token": _summarize("total", "shortfall"),
            "pro_strict_per_target_dyad": _summarize("pro_strict", "pro_dyads"),
        },
        "shortfall_ratio_decomposition_all_16": {
            "pro_strict_per_shortfall_token": _summarize("pro_strict", "shortfall"),
            "anti_ge_per_shortfall_token": _summarize("anti_ge", "shortfall"),
            "same_eq_per_shortfall_token": _summarize("same_eq", "shortfall"),
            "anti_strict_per_shortfall_token": _summarize("anti_strict", "shortfall"),
            "anti_ge_per_anti_dyad": _summarize("anti_ge", "anti_ge_dyads"),
        },
        "shortfall_ratio_decomposition_raw_balanced_ge5": {
            "total_per_shortfall_token": _summarize("total", "shortfall", filter_ge5=True),
            "pro_strict_per_shortfall_token": _summarize("pro_strict", "shortfall", filter_ge5=True),
            "anti_ge_per_shortfall_token": _summarize("anti_ge", "shortfall", filter_ge5=True),
            "pro_strict_per_target_dyad": _summarize("pro_strict", "pro_dyads", filter_ge5=True),
        },
    }


def make_synthetic_dataset(
    *,
    n_societies: int = 10,
    prosocial_slope: int = 1,
    antisocial_floor: int = 1,
    high_pro_shift: int = 0,
) -> dict:
    """Deterministic pure-integer synthetic dataset for negative & positive controls.

    Constructs balanced societies where every group visits BOTH high (C >= 15) and
    low (C < 10) prior-round regimes across periods 1..9, with:
      - Exact constant prosocial slope: pun = prosocial_slope * (sc - oc) + (high_pro_shift if high else 0)
      - Exact flat antisocial floor: pun = antisocial_floor whenever sc <= oc
      - Shrinking shortfall denominator after high rounds (smaller 20 - oc)
      - Exact overlapping (dev, oc, period) cells BOTH within-society AND within-group!
    """
    cities = [f"Synth_{i:02d}" for i in range(1, n_societies + 1)]
    city_groups_p: dict[str, list[str]] = {}
    grp_round_regime: dict[tuple[str, str, int], str] = {}
    raw_trans_counts: dict[str, dict[str, int]] = {}
    trans_dyads: list[tuple[str, str, int, int, int, int | Fraction, str]] = []

    for c in cities:
        gids = [f"{c}_G1", f"{c}_G2"]
        city_groups_p[c] = gids
        raw_trans_counts[c] = {"high": 0, "mid": 0, "low": 0}
        for g_idx, gid in enumerate(gids):
            for t in range(1, EXPECTED_PERIODS):
                # Alternate regimes so every group has >=4 high and >=4 low transitions
                # and both groups together have 9 high and 9 low per society across periods 2..10.
                reg = "high" if ((t + g_idx) % 2 == 0) else "low"
                grp_round_regime[(c, gid, t)] = reg
                raw_trans_counts[c][reg] += 1
                per_next = t + 1

                # Shared exact prosocial dyad (dev=2, oc=12, sc=14) in BOTH regimes at EVERY period
                # AND shared exact antisocial dyads (flat floor=1) in BOTH regimes!
                pro_pun = prosocial_slope * (14 - 12) + (high_pro_shift if reg == "high" else 0)
                trans_dyads.append((c, gid, per_next, 14, 12, pro_pun, reg))
                trans_dyads.append((c, gid, per_next, 12, 12, antisocial_floor, reg))

                if reg == "high":
                    # Shrinking denominator: remaining dyads have high oc (small shortfall = 20 - oc)
                    trans_dyads.append((c, gid, per_next, 18, 20, antisocial_floor, reg))
                    trans_dyads.append((c, gid, per_next, 19, 19, antisocial_floor, reg))
                else:
                    # Large denominator: remaining dyads have low oc (large shortfall = 20 - oc)
                    trans_dyads.append((c, gid, per_next, 2, 2, antisocial_floor, reg))
                    trans_dyads.append((c, gid, per_next, 0, 2, antisocial_floor, reg))

    return {
        "cities": cities,
        "city_groups_p": city_groups_p,
        "grp_round_regime": grp_round_regime,
        "raw_trans_counts": raw_trans_counts,
        "trans_dyads": trans_dyads,
    }


def run_synthetic_controls() -> dict:
    """Run mandatory negative control (exact 0) and positive controls (+1, -1)."""
    # 1. Negative control: constant slope=1, flat floor=1, shrinking denominator
    neg_td = make_synthetic_dataset(n_societies=10, prosocial_slope=1, antisocial_floor=1, high_pro_shift=0)
    neg_naive = evaluate_naive_ratio_decomposition(neg_td)
    neg_naive_sf = neg_naive["v1_reproduction_all_16"]["total_per_shortfall_token"]
    neg_ws_pro = evaluate_matched_cells(neg_td, scope="society", key_mode="exact_dtp", bucket="pro_strict")
    neg_ws_anti = evaluate_matched_cells(neg_td, scope="society", key_mode="exact_dtp", bucket="anti_ge")
    neg_wg_pro = evaluate_matched_cells(neg_td, scope="group", key_mode="exact_dt", bucket="pro_strict")
    neg_wg_anti = evaluate_matched_cells(neg_td, scope="group", key_mode="exact_dt", bucket="anti_ge")
    neg_wg_dtp = evaluate_matched_cells(neg_td, scope="group", key_mode="exact_dtp", bucket="pro_strict")

    neg_ok = (
        neg_naive_sf["_median"] > 0
        and neg_naive_sf["_p_gt0"] < ALPHA_ONE_SIDED
        and neg_ws_pro["summary"]["median_delta"] == "0/1"
        and neg_ws_pro["summary"]["mean_delta"] == "0/1"
        and neg_ws_anti["summary"]["median_delta"] == "0/1"
        and neg_wg_pro["summary"]["median_delta"] == "0/1"
        and neg_wg_anti["summary"]["median_delta"] == "0/1"
        and neg_wg_dtp["coverage"]["total_matched_cells"] == 0
    )

    # 2. Positive control: true vigilance (+1 extra pun point on prosocial dyads after high)
    pos_hi_td = make_synthetic_dataset(n_societies=10, prosocial_slope=1, antisocial_floor=1, high_pro_shift=1)
    pos_hi_ws = evaluate_matched_cells(pos_hi_td, scope="society", key_mode="exact_dtp", bucket="pro_strict")
    pos_hi_wg = evaluate_matched_cells(pos_hi_td, scope="group", key_mode="exact_dt", bucket="pro_strict")
    pos_hi_ok = (
        pos_hi_ws["summary"]["median_delta"] == "1/1"
        and pos_hi_ws["summary"]["verdict"] == "CONTRAST_VIGILANCE"
        and pos_hi_wg["summary"]["median_delta"] == "1/1"
        and pos_hi_wg["summary"]["verdict"] == "CONTRAST_VIGILANCE"
    )

    # 3. Positive control: true complacency (-1 pun point on prosocial dyads after high)
    pos_lo_td = make_synthetic_dataset(n_societies=10, prosocial_slope=1, antisocial_floor=1, high_pro_shift=-1)
    pos_lo_ws = evaluate_matched_cells(pos_lo_td, scope="society", key_mode="exact_dtp", bucket="pro_strict")
    pos_lo_wg = evaluate_matched_cells(pos_lo_td, scope="group", key_mode="exact_dt", bucket="pro_strict")
    pos_lo_ok = (
        pos_lo_ws["summary"]["median_delta"] == "-1/1"
        and pos_lo_ws["summary"]["verdict"] == "MASKING_COMPLACENCY"
        and pos_lo_wg["summary"]["median_delta"] == "-1/1"
        and pos_lo_wg["summary"]["verdict"] == "MASKING_COMPLACENCY"
    )

    return {
        "all_passed": neg_ok and pos_hi_ok and pos_lo_ok,
        "negative_control_constant_slope_flat_floor_shrinking_denom": {
            "passed": neg_ok,
            "naive_total_per_shortfall_median": neg_naive_sf["median_delta"],
            "naive_total_per_shortfall_median_dec": neg_naive_sf["median_delta_dec"],
            "naive_total_per_shortfall_p_gt0": neg_naive_sf["wilcoxon_exact"]["p_one_sided_gt0"],
            "within_society_exact_dtp_pro_median": neg_ws_pro["summary"]["median_delta"],
            "within_society_exact_dtp_pro_mean": neg_ws_pro["summary"]["mean_delta"],
            "within_society_exact_dtp_anti_median": neg_ws_anti["summary"]["median_delta"],
            "within_group_exact_dt_pro_median": neg_wg_pro["summary"]["median_delta"],
            "within_group_exact_dt_anti_median": neg_wg_anti["summary"]["median_delta"],
            "within_group_exact_dtp_matched_cells": neg_wg_dtp["coverage"]["total_matched_cells"],
        },
        "positive_control_true_vigilance_plus1": {
            "passed": pos_hi_ok,
            "within_society_median": pos_hi_ws["summary"]["median_delta"],
            "within_society_verdict": pos_hi_ws["summary"]["verdict"],
            "within_group_median": pos_hi_wg["summary"]["median_delta"],
            "within_group_verdict": pos_hi_wg["summary"]["verdict"],
        },
        "positive_control_true_complacency_minus1": {
            "passed": pos_lo_ok,
            "within_society_median": pos_lo_ws["summary"]["median_delta"],
            "within_society_verdict": pos_lo_ws["summary"]["verdict"],
            "within_group_median": pos_lo_wg["summary"]["median_delta"],
            "within_group_verdict": pos_lo_wg["summary"]["verdict"],
        },
    }


def strip_all_private(obj: object) -> object:
    if isinstance(obj, dict):
        return {k: strip_all_private(v) for k, v in obj.items() if not k.startswith("_")}
    if isinstance(obj, list):
        return [strip_all_private(v) for v in obj]
    return obj


def compute_results() -> dict:
    freeze = verify_freeze_manifest()
    synth = run_synthetic_controls()
    if not synth["all_passed"]:
        raise RuntimeError("Mandatory synthetic control check failed")

    ds = load_htg_dataset()
    td = build_transition_dyads(ds)

    naive = evaluate_naive_ratio_decomposition(td)

    # Structural impossibility verification: within-group exact (dev, target, period) == 0 matches
    wg_exact_dtp = evaluate_matched_cells(
        td, scope="group", key_mode="exact_dtp", bucket="pro_strict", apply_balance_filter=False
    )

    # PRIMARY pre-registered estimand (gating 4-way verdict)
    primary = evaluate_matched_cells(
        td, scope="society", key_mode="exact_dtp", bucket="pro_strict", weighting="equal_cell", apply_balance_filter=True
    )
    # Co-reported exact within-group (dev, target) diagnostic (strict group FE, pools periods)
    wg_exact_dt = evaluate_matched_cells(
        td, scope="group", key_mode="exact_dt", bucket="pro_strict", weighting="equal_cell", apply_balance_filter=True
    )

    # Sensitivity & decomposition tables (all non-gating / clearly labeled)
    sensitivities = {
        "within_society_exact_dtp_pro_strict_full_sample": evaluate_matched_cells(
            td, scope="society", key_mode="exact_dtp", bucket="pro_strict", apply_balance_filter=False
        ),
        "within_society_exact_dtp_pro_strict_min_pair_weighted": evaluate_matched_cells(
            td, scope="society", key_mode="exact_dtp", bucket="pro_strict", weighting="min_pair", apply_balance_filter=True
        ),
        "within_society_exact_dtp_anti_ge_balanced": evaluate_matched_cells(
            td, scope="society", key_mode="exact_dtp", bucket="anti_ge", apply_balance_filter=True
        ),
        "within_society_exact_dtp_same_eq_balanced": evaluate_matched_cells(
            td, scope="society", key_mode="exact_dtp", bucket="same_eq", apply_balance_filter=True
        ),
        "within_society_exact_dtp_anti_strict_balanced": evaluate_matched_cells(
            td, scope="society", key_mode="exact_dtp", bucket="anti_strict", apply_balance_filter=True
        ),
        "within_society_exact_dtp_pro_ge_balanced": evaluate_matched_cells(
            td, scope="society", key_mode="exact_dtp", bucket="pro_ge", apply_balance_filter=True
        ),
        "within_society_exact_dtp_total_balanced": evaluate_matched_cells(
            td, scope="society", key_mode="exact_dtp", bucket="total", apply_balance_filter=True
        ),
        "within_group_exact_dt_pro_strict_full_sample": evaluate_matched_cells(
            td, scope="group", key_mode="exact_dt", bucket="pro_strict", apply_balance_filter=False
        ),
        "within_group_exact_dt_anti_ge_balanced": evaluate_matched_cells(
            td, scope="group", key_mode="exact_dt", bucket="anti_ge", apply_balance_filter=True
        ),
        "exploratory_coarsened_within_group_dtp_pro_strict_balanced": evaluate_matched_cells(
            td, scope="group", key_mode="coarsened_dtp", bucket="pro_strict", apply_balance_filter=True
        ),
        "exploratory_coarsened_within_group_dtp_pro_strict_full": evaluate_matched_cells(
            td, scope="group", key_mode="coarsened_dtp", bucket="pro_strict", apply_balance_filter=False
        ),
        "exploratory_coarsened_within_society_dtp_pro_strict_balanced": evaluate_matched_cells(
            td, scope="society", key_mode="coarsened_dtp", bucket="pro_strict", apply_balance_filter=True
        ),
    }

    payload = {
        "schema": "COMMONS-H1B-DECOMP-V1-RESULTS",
        "experiment_id": EXPERIMENT_ID,
        "standing": "external-world",
        "exploratory_secondary_reanalysis": True,
        "freeze_spec_sha256": sha256_file(FREEZE_PATH),
        "input_zip_path": ZIP_REL_PATH,
        "input_zip_sha256": freeze["locked_files_sha256"][ZIP_REL_PATH],
        "dataset_checks": {
            "n_data_rows": ds["n_data_rows"],
            "n_dyad_rows_p": ds["n_dyad_rows_p"],
            "n_societies": len(ds["cities"]),
            "n_transition_dyads_p_per2_10": len(td["trans_dyads"]),
        },
        "definitions": {
            "prosocial_primary_repo_def": "otherscontribution < senderscontribution (run_commons_audit.py:722-726)",
            "antisocial_primary_repo_def": "otherscontribution >= senderscontribution (FREEZE-SPEC.json:55)",
            "high_buffer_threshold": frac_str(HIGH_BUFFER_THRESHOLD),
            "low_buffer_threshold": frac_str(LOW_BUFFER_THRESHOLD),
            "equiv_band": frac_str(EQUIV_BAND),
            "alpha_one_sided": frac_str(ALPHA_ONE_SIDED),
            "min_balanced_societies": MIN_BALANCED_SOCIETIES,
            "min_matched_trans_per_regime": MIN_MATCHED_TRANS_PER_REGIME,
        },
        "synthetic_controls": synth,
        "naive_v1_reproduction_and_decomposition": naive,
        "structural_check_within_group_exact_dtp": {
            "note": (
                "Exact within-group matching on (deviation, target_contrib, period) has "
                "identically 0 matches because each (city, groupid, period) has exactly one "
                "prior round t = period - 1 and therefore one regime."
            ),
            "total_matched_cells": wg_exact_dtp["coverage"]["total_matched_cells"],
        },
        "primary_within_society_exact_dtp_pro_strict": primary,
        "diagnostic_within_group_exact_dt_pro_strict": wg_exact_dt,
        "sensitivities_non_gating": sensitivities,
    }
    return strip_all_private(payload)


def render_results_md(res: dict) -> str:
    p = res["primary_within_society_exact_dtp_pro_strict"]
    ps = p["summary"]
    wg = res["diagnostic_within_group_exact_dt_pro_strict"]
    wgs = wg["summary"]
    sc = res["synthetic_controls"]
    nc = sc["negative_control_constant_slope_flat_floor_shrinking_denom"]
    v1 = res["naive_v1_reproduction_and_decomposition"]["v1_reproduction_all_16"]
    dec16 = res["naive_v1_reproduction_and_decomposition"]["shortfall_ratio_decomposition_all_16"]
    sens = res["sensitivities_non_gating"]

    def _srow(label: str, d: dict) -> str:
        s = d["summary"]
        cov = d["coverage"]
        wx = s["wilcoxon_vs_0"]
        p_gt = wx["p_one_sided_gt0_dec"] if wx else "—"
        p_lt = wx["p_one_sided_lt0_dec"] if wx else "—"
        med = s["median_delta_dec"] if s["median_delta_dec"] is not None else "—"
        hl = s["hodges_lehmann_dec"] if s["hodges_lehmann_dec"] is not None else "—"
        return (
            f"| {label} | `{s['n_balanced_societies']}` | `{cov['total_matched_cells']}` | "
            f"`{cov['total_matched_dyads_high']}/{cov['total_matched_dyads_low']}` | "
            f"`{med}` | `{hl}` | `{p_gt}` / `{p_lt}` | **`{s['verdict']}`** |"
        )

    lines = [
        "# `COMMONS-H1B-DECOMP-V1` — Results (Secondary Exploratory Reanalysis)",
        "",
        f"- **Experiment ID:** `{res['experiment_id']}` (`empirical/human/commons-h1b-decomp-v1/`)",
        "- **Standing:** `external-world` — **secondary exploratory reanalysis** of published HTG (2008) data (NOT a confirmatory fresh-sample claim).",
        f"- **Primary 4-Way Verdict:** **`{ps['verdict']}`** (`{ps['sub_reason']}` → `status.json`: `{ps['status_manifest_verdict']}`)",
        f"- **Dataset Verified:** `{res['dataset_checks']['n_data_rows']:,}` total dyad rows, `{res['dataset_checks']['n_dyad_rows_p']:,}` `P-experiment` dyad rows, `{res['dataset_checks']['n_transition_dyads_p_per2_10']:,}` round `2..10` transition dyads, `{res['dataset_checks']['n_societies']}` societies.",
        f"- **Freeze Manifest SHA-256:** `{res['freeze_spec_sha256']}`",
        f"- **Input Zip SHA-256:** `{res['input_zip_sha256']}`",
        "- **Exactness:** Pure `int`/`Fraction` arithmetic (zero floats, zero bare `assert`s, zero user-home paths).",
        "",
        "---",
        "",
        "## 1. Mandatory Synthetic Controls (Anti-Playhouse Check)",
        "",
        f"- **All synthetic controls passed:** **`{sc['all_passed']}`**",
        f"- **Negative control** (constant prosocial slope `1`, flat antisocial floor `1`, shrinking denominator):",
        f"  - Naive `total / shortfall` ratio: **median `{nc['naive_total_per_shortfall_median_dec']}`** (`{nc['naive_total_per_shortfall_median']}`), spurious `p_gt0 = {nc['naive_total_per_shortfall_p_gt0']}`",
        f"  - Within-society exact `(dev, oc, period)`: prosocial median **`{nc['within_society_exact_dtp_pro_median']}`**, mean **`{nc['within_society_exact_dtp_pro_mean']}`**, antisocial median **`{nc['within_society_exact_dtp_anti_median']}`**",
        f"  - Within-group exact `(dev, oc)`: prosocial median **`{nc['within_group_exact_dt_pro_median']}`**, antisocial median **`{nc['within_group_exact_dt_anti_median']}`**",
        f"  - Structural check (within-group exact `(dev, oc, period)`): **`{nc['within_group_exact_dtp_matched_cells']}`** matches (impossible by construction)",
        f"- **Positive control (`+1` after high):** within-society `{sc['positive_control_true_vigilance_plus1']['within_society_median']}` (`{sc['positive_control_true_vigilance_plus1']['within_society_verdict']}`), within-group `{sc['positive_control_true_vigilance_plus1']['within_group_median']}` (`{sc['positive_control_true_vigilance_plus1']['within_group_verdict']}`)",
        f"- **Positive control (`-1` after high):** within-society `{sc['positive_control_true_complacency_minus1']['within_society_median']}` (`{sc['positive_control_true_complacency_minus1']['within_society_verdict']}`), within-group `{sc['positive_control_true_complacency_minus1']['within_group_median']}` (`{sc['positive_control_true_complacency_minus1']['within_group_verdict']}`)",
        "",
        "---",
        "",
        "## 2. Exact Reproduction & Bucket Decomposition of v1 Naive Ratios (All `16` Societies)",
        "",
        "| Naive Estimator (v1 family) | Exact Median (`Fraction`) | Decimal | Exact `W+ / W-` | One-Sided `p_gt0` | One-Sided `p_lt0` |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for label, row in [
        ("Raw `total / subj` (v1 H1b primary)", v1["raw_total_pun_per_subj"]),
        ("Raw `pro_strict / subj`", v1["raw_pro_strict_per_subj"]),
        ("Raw `anti_ge / subj`", v1["raw_anti_ge_per_subj"]),
        ("**Naive `total / shortfall` (v1 reversal)**", v1["total_per_shortfall_token"]),
        ("Naive `pro_strict / pro_dyads`", v1["pro_strict_per_target_dyad"]),
        ("`pro_strict / shortfall`", dec16["pro_strict_per_shortfall_token"]),
        ("`anti_ge / shortfall`", dec16["anti_ge_per_shortfall_token"]),
        ("`same_eq / shortfall` (`sc == oc`)", dec16["same_eq_per_shortfall_token"]),
        ("`anti_strict / shortfall` (`sc < oc`)", dec16["anti_strict_per_shortfall_token"]),
        ("`anti_ge / anti_dyads`", dec16["anti_ge_per_anti_dyad"]),
    ]:
        wx = row["wilcoxon_exact"]
        lines.append(
            f"| {label} | `{row['median_delta']}` | `{row['median_delta_dec']}` | "
            f"`{wx['w_pos_dec']} / {wx['w_neg_dec']}` | `{wx['p_one_sided_gt0']}` (`{wx['p_one_sided_gt0_dec']}`) | "
            f"`{wx['p_one_sided_lt0']}` (`{wx['p_one_sided_lt0_dec']}`) |"
        )

    lines += [
        "",
        "---",
        "",
        "## 3. Primary & Sensitivity Matched-Cell Results",
        "",
        f"- **Structural check — exact within-group `(dev, target_contrib, period)`:** **`{res['structural_check_within_group_exact_dtp']['total_matched_cells']}`** matched cells (identically zero because each `(city, groupid, period)` has only one prior round `t = period - 1`).",
        f"- **Pre-registered equivalence band:** `[-{ps['equiv_band_dec']}, +{ps['equiv_band_dec']}]` (`±{ps['equiv_band']}` pts/dyad), `alpha_one_sided = {ps['alpha_one_sided']}`, `>= {p['min_matched_trans_per_regime']}` matched transitions/regime, `>= {ps['min_balanced_societies_required']}` balanced societies.",
        "",
        "| Estimand | Balanced / Kept Soc | Matched Cells | Matched Dyads (H/L) | Median | HL Pseudo-Med | `p_gt0` / `p_lt0` | Verdict |",
        "|---|---:|---:|---:|---:|---:|---:|---|",
        _srow("**PRIMARY: Within-soc exact `(dev, oc, per)` `pro_strict` (balanced)**", p),
        _srow("DIAGNOSTIC: Within-group exact `(dev, oc)` `pro_strict` (balanced)", wg),
        _srow("Sens: Within-soc exact `(dev, oc, per)` `pro_strict` (full sample)", sens["within_society_exact_dtp_pro_strict_full_sample"]),
        _srow("Sens: Within-soc exact `(dev, oc, per)` `pro_strict` (`min_pair` wt)", sens["within_society_exact_dtp_pro_strict_min_pair_weighted"]),
        _srow("Sens: Within-soc exact `(dev, oc, per)` `anti_ge` (balanced)", sens["within_society_exact_dtp_anti_ge_balanced"]),
        _srow("Sens: Within-soc exact `(dev, oc, per)` `same_eq` (balanced)", sens["within_society_exact_dtp_same_eq_balanced"]),
        _srow("Sens: Within-soc exact `(dev, oc, per)` `anti_strict` (balanced)", sens["within_society_exact_dtp_anti_strict_balanced"]),
        _srow("Sens: Within-soc exact `(dev, oc, per)` `pro_ge` (balanced)", sens["within_society_exact_dtp_pro_ge_balanced"]),
        _srow("Sens: Within-soc exact `(dev, oc, per)` `total` (balanced)", sens["within_society_exact_dtp_total_balanced"]),
        _srow("Sens: Within-group exact `(dev, oc)` `pro_strict` (full sample)", sens["within_group_exact_dt_pro_strict_full_sample"]),
        _srow("Sens: Within-group exact `(dev, oc)` `anti_ge` (balanced)", sens["within_group_exact_dt_anti_ge_balanced"]),
        _srow("EXPLORATORY coarsened: Within-grp `(d,t,p)` `pro_strict` (balanced)", sens["exploratory_coarsened_within_group_dtp_pro_strict_balanced"]),
        _srow("EXPLORATORY coarsened: Within-grp `(d,t,p)` `pro_strict` (full)", sens["exploratory_coarsened_within_group_dtp_pro_strict_full"]),
        _srow("EXPLORATORY coarsened: Within-soc `(d,t,p)` `pro_strict` (balanced)", sens["exploratory_coarsened_within_society_dtp_pro_strict_balanced"]),
        "",
    ]

    if ps["tost_vs_equiv_band"] is not None:
        tost = ps["tost_vs_equiv_band"]
        lines += [
            "### TOST Equivalence Check (Primary Estimand)",
            f"- `H1: delta < +{ps['equiv_band_dec']}`: `p = {tost['upper_bound_test_lt_plus_band']['p_one_sided_lt0']}` (`{tost['upper_bound_test_lt_plus_band']['p_one_sided_lt0_dec']}`)",
            f"- `H1: delta > -{ps['equiv_band_dec']}`: `p = {tost['lower_bound_test_gt_minus_band']['p_one_sided_gt0']}` (`{tost['lower_bound_test_gt_minus_band']['p_one_sided_gt0_dec']}`)",
            f"- `tost_equiv_cleared`: **`{tost['tost_equiv_cleared']}`** | `strict_gt_plus_band`: `{tost['strict_gt_plus_band']}` | `strict_lt_minus_band`: `{tost['strict_lt_minus_band']}`",
            "",
        ]

    pcov = p["coverage"]
    lines += [
        "### Coverage & Unmatched Drop Summary (Primary Estimand)",
        f"- Eligible `pro_strict` dyads: `{pcov['total_eligible_dyads_high']}` high, `{pcov['total_eligible_dyads_low']}` low (`{pcov['total_eligible_dyads_mid_dropped']}` mid dropped).",
        f"- Matched `pro_strict` dyads: `{pcov['total_matched_dyads_high']}` high (`{pcov['dyad_coverage_high_pct']}%`), `{pcov['total_matched_dyads_low']}` low (`{pcov['dyad_coverage_low_pct']}%`).",
        f"- Unmatched `pro_strict` dyads dropped: `{pcov['total_unmatched_dyads_high_dropped']}` high, `{pcov['total_unmatched_dyads_low_dropped']}` low.",
        f"- Matched cells: `{pcov['total_matched_cells']}` / `{pcov['total_seen_cells']}` (`{pcov['total_unmatched_cells_dropped']}` unmatched cells dropped).",
        f"- Dropped imbalanced societies (`< {p['min_matched_trans_per_regime']}` matched transitions/regime): `{p['dropped_imbalanced'] or 'none'}`",
        f"- Dropped zero-match societies: `{p['dropped_no_match'] or 'none'}`",
        "",
        "---",
        "",
        "## 4. Per-Society Table (Primary Within-Society Exact `(dev, oc, per)` `pro_strict`)",
        "",
        "| Society | Raw Trans (H/M/L) | Matched Cells | Matched Trans (H/L) | Matched Dyads (H/L) | Delta (H − L) | Included / Drop Reason |",
        "|---|---:|---:|---:|---:|---:|---|",
    ]
    for c in sorted(p["per_society"]):
        e = p["per_society"][c]
        status_s = "INCLUDED" if e["included"] else f"DROPPED: `{e['drop_reason']}`"
        d_s = e["delta_high_minus_low_dec"] if e["delta_high_minus_low_dec"] is not None else "—"
        lines.append(
            f"| {c} | `{e['raw_trans_high']}/{e['raw_trans_mid']}/{e['raw_trans_low']}` | "
            f"`{e['matched_cells']}` | `{e['matched_trans_high']}/{e['matched_trans_low']}` | "
            f"`{e['matched_dyads_high']}/{e['matched_dyads_low']}` | `{d_s}` | {status_s} |"
        )

    lines += [
        "",
        "---",
        "",
        "## 5. Limitations & Honest Interpretation",
        "",
        "1. **Secondary exploratory reanalysis (`standing = external-world`):** HTG (2008) was already inspected in `COMMONS-OVERSIGHT-V1`. Any residual finding here requires independent fresh-sample confirmation before being cited as confirmatory.",
        "2. **Within-society vs within-group identification trade-off:** Exact within-society `(dev, oc, period)` removes period trends and exact composition, **but does NOT remove between-group selection** inside a society. Exact within-group `(dev, oc)` removes group fixed effects, **but pools periods** (and exact within-group `(dev, oc, period)` has structurally `0` matches).",
        "3. **Known-horizon laboratory game ≠ renewable open-ended commons.**",
        "4. **Full machine-readable output:** [`RESULTS.json`](RESULTS.json) (deterministic replay via `python3 -B -O empirical/human/commons-h1b-decomp-v1/run_h1b_decomp.py --check`).",
    ]
    return "\n".join(lines) + "\n"


def build_status_manifest(res: dict) -> dict:
    p = res["primary_within_society_exact_dtp_pro_strict"]["summary"]
    wg = res["diagnostic_within_group_exact_dt_pro_strict"]["summary"]
    nc = res["synthetic_controls"]["negative_control_constant_slope_flat_floor_shrinking_denom"]
    v1_sf = res["naive_v1_reproduction_and_decomposition"]["v1_reproduction_all_16"]["total_per_shortfall_token"]
    manifest = {
        "schema": STATUS_SCHEMA,
        "experiment_id": EXPERIMENT_ID,
        "standing": "external-world",
        "overall_verdict": p["status_manifest_verdict"],
        "freeze_spec_path": "empirical/human/commons-h1b-decomp-v1/FREEZE-SPEC.json",
        "freeze_spec_sha256": sha256_file(FREEZE_PATH),
        "results_path": "empirical/human/commons-h1b-decomp-v1/RESULTS.md",
        "results_sha256": sha256_file(RESULTS_MD_PATH),
        "results_json_path": "empirical/human/commons-h1b-decomp-v1/RESULTS.json",
        "results_json_sha256": sha256_file(RESULTS_JSON_PATH),
        "erratum_path": None,
        "quarantined": False,
        "external_private_files": [],
        "sub_verdicts": {
            "primary_within_society_exact_dtp_pro_strict": p["verdict"],
            "diagnostic_within_group_exact_dt_pro_strict": wg["verdict"],
            "synthetic_controls": "PASS" if res["synthetic_controls"]["all_passed"] else "DEFEATED",
        },
        "declared_caveats": [
            "Secondary exploratory reanalysis of existing HTG-2008 data (NOT a confirmatory fresh-sample claim).",
            f"Primary 4-way verdict is {p['verdict']} ({p['sub_reason']}), median={p['median_delta_dec']}, n_balanced={p['n_balanced_societies']}.",
            f"Within-society exact (dev, oc, period) controls exact composition & period trends but does NOT eliminate between-group selection; within-group exact (dev, oc) diagnostic is {wg['verdict']} (median={wg['median_delta_dec']}, n_balanced={wg['n_balanced_societies']}).",
            f"Exact within-group (dev, oc, period) matching has structurally 0 matches.",
            f"v1 naive total/shortfall median reproduced at {v1_sf['median_delta_dec']}; synthetic constant-slope/flat-floor control yields naive {nc['naive_total_per_shortfall_median_dec']} vs exact 0/1.",
        ],
    }
    manifest["manifest_sha256"] = compute_manifest_sha256(manifest)
    return manifest


def write_all_outputs(res: dict) -> None:
    RESULTS_JSON_PATH.write_text(
        json.dumps(res, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    RESULTS_MD_PATH.write_text(render_results_md(res), encoding="utf-8")
    status = build_status_manifest(res)
    STATUS_JSON_PATH.write_text(
        json.dumps(status, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )


def main(argv: list[str] | None = None) -> int:
    args = argv if argv is not None else sys.argv[1:]
    if args == ["--self-check"]:
        synth = run_synthetic_controls()
        print(json.dumps(synth, indent=2, sort_keys=True))
        return 0 if synth["all_passed"] else 1
    if args == ["--run"]:
        res = compute_results()
        write_all_outputs(res)
        p = res["primary_within_society_exact_dtp_pro_strict"]["summary"]
        wg = res["diagnostic_within_group_exact_dt_pro_strict"]["summary"]
        print(
            f"Wrote RESULTS.json, RESULTS.md, status.json | "
            f"primary={p['verdict']} ({p['sub_reason']}, median={p['median_delta_dec']}, n={p['n_balanced_societies']}) | "
            f"within_group_dt={wg['verdict']} (median={wg['median_delta_dec']}, n={wg['n_balanced_societies']})"
        )
        return 0
    if args == ["--check"]:
        if not RESULTS_JSON_PATH.is_file():
            print("Missing RESULTS.json", file=sys.stderr)
            return 1
        fresh = compute_results()
        existing = json.loads(RESULTS_JSON_PATH.read_text(encoding="utf-8"))
        if fresh != existing:
            print("Replay mismatch against RESULTS.json", file=sys.stderr)
            return 1
        if STATUS_JSON_PATH.is_file():
            st = json.loads(STATUS_JSON_PATH.read_text(encoding="utf-8"))
            if st.get("manifest_sha256") != compute_manifest_sha256(st):
                print("status.json manifest_sha256 mismatch", file=sys.stderr)
                return 1
        print("OK: deterministic offline replay matches RESULTS.json and status.json")
        return 0
    print("Usage: run_h1b_decomp.py [--self-check | --run | --check]", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
