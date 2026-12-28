#!/usr/bin/env python3
"""Pre-registered exact-arithmetic evaluator for COMMONS-OVERSIGHT-V1.

Evaluates Herrmann, Thoni & Gaechter (2008, Science, doi:10.5061/dryad.87301)
using pure Python 3 stdlib and exact int/Fraction arithmetic (zero floats,
zero bare asserts, zero user-home paths).

Usage:
  python3 -B -O empirical/human/commons-oversight-v1/run_commons_audit.py
  python3 -B -O empirical/human/commons-oversight-v1/run_commons_audit.py --check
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
import random
import sys
import zipfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
ZIP_PATH = HERE / "data" / "HerrmannThoeniGaechter.zip"
CSV_MEMBER = "HerrmannThoeniGaechterDATA.csv"
RESULTS_PATH = HERE / "RESULTS.json"

ENDOWMENT = 20
GROUP_SIZE = 4
HIGH_BUFFER_NUM = 3
HIGH_BUFFER_DEN = 4
LOW_BUFFER_NUM = 1
LOW_BUFFER_DEN = 2
HIGH_BUFFER_THRESHOLD = Fraction(HIGH_BUFFER_NUM * ENDOWMENT, HIGH_BUFFER_DEN)  # 15
LOW_BUFFER_THRESHOLD = Fraction(LOW_BUFFER_NUM * ENDOWMENT, LOW_BUFFER_DEN)  # 10

ALPHA = Fraction(1, 20)
MIN_SOCIETIES = 14
MIN_GROUPS_P = 200
EXPECTED_PERIODS = 10
MIN_PAIRED_SOCIETIES_H1B = 8
PERM_SEED = 20261228
N_PERMUTATIONS = 20000


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            digest.update(chunk)
    return digest.hexdigest()


def frac_str(val: Fraction | None) -> str | None:
    if val is None:
        return None
    return f"{val.numerator}/{val.denominator}"


def frac_decimal_str(val: Fraction | None, digits: int = 4) -> str | None:
    """Exact rounded decimal representation using integer math only (display only)."""
    if val is None:
        return None
    neg = val < 0
    num = abs(val.numerator)
    den = val.denominator
    scale = 10**digits
    # Round half away from zero strictly with integer arithmetic
    scaled = (num * scale * 2 + den) // (2 * den)
    whole, rem = divmod(scaled, scale)
    sign = "-" if neg and (whole != 0 or rem != 0) else ""
    return f"{sign}{whole}.{rem:0{digits}d}"


def verify_freeze_manifest(freeze_path: Path = FREEZE_PATH) -> dict:
    if not freeze_path.is_file():
        raise ValueError(f"Missing freeze manifest: {freeze_path}")
    manifest = json.loads(freeze_path.read_text(encoding="utf-8"))
    if manifest.get("schema") != "COMMONS-OVERSIGHT-V1-FREEZE-SPEC":
        raise ValueError(f"Unexpected freeze schema: {manifest.get('schema')}")
    base_dir = freeze_path.parent
    locked = manifest.get("locked_files_sha256", {})
    if not isinstance(locked, dict) or not locked:
        raise ValueError("Empty locked_files_sha256 in freeze manifest")
    for rel_path, expected_hash in sorted(locked.items()):
        target = base_dir / rel_path
        if not target.is_file():
            raise ValueError(f"Locked file missing: {rel_path}")
        actual = sha256_file(target)
        if actual != expected_hash:
            raise ValueError(
                f"SHA-256 mismatch for {rel_path}: expected {expected_hash}, got {actual}"
            )
    return manifest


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
        # 1-based average rank: (i+1 + j+1) / 2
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
            "p_one_sided_lt0": frac_str(Fraction(1, 1)),
            "p_one_sided_gt0": frac_str(Fraction(1, 1)),
            "p_two_sided": frac_str(Fraction(1, 1)),
            "_p_lt0": Fraction(1, 1),
        }
    denom = 1 << n
    p_lt0 = Fraction(sum(comb(n, k) for k in range(n_neg, n + 1)), denom)
    p_gt0 = Fraction(sum(comb(n, k) for k in range(n_pos, n + 1)), denom)
    k_max = max(n_pos, n_neg)
    tail_two = Fraction(2 * sum(comb(n, k) for k in range(k_max, n + 1)), denom)
    p_two = min(Fraction(1, 1), tail_two)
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
    }


def exact_wilcoxon_signed_rank(diffs: list[Fraction]) -> dict:
    """Exact paired Wilcoxon signed-rank test via DP over all 2^n sign flips.

    Drops exact zero differences; assigns exact Fraction mid-ranks to |diff|;
    scales ranks by 2 into integers so DP is purely integer-exact.
    """
    nonzero = [d for d in diffs if d != 0]
    n_zero = len(diffs) - len(nonzero)
    n = len(nonzero)
    if n == 0:
        return {
            "n_total": len(diffs),
            "n_nonzero": 0,
            "n_zero": n_zero,
            "w_pos": "0/1",
            "w_neg": "0/1",
            "p_one_sided_lt0": "1/1",
            "p_one_sided_gt0": "1/1",
            "p_two_sided": "1/1",
            "direction": "zero",
            "_p_lt0": Fraction(1, 1),
            "_w_pos": Fraction(0, 1),
            "_w_neg": Fraction(0, 1),
        }

    abs_vals = [abs(d) for d in nonzero]
    ranks = exact_midranks(abs_vals)
    # Every mid-rank is a multiple of 1/2, so 2 * rank is an exact positive integer.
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
    # Under H1: diffs < 0, W_neg is large (equivalently W_pos is small).
    count_lt0 = sum(cnt for s, cnt in dp.items() if s >= w_neg_2)
    count_gt0 = sum(cnt for s, cnt in dp.items() if s >= w_pos_2)
    w_max_2 = max(w_pos_2, w_neg_2)
    # Exact two-sided probability for symmetric distribution of W+ (and W-):
    # P(W_pos <= w_min) + P(W_pos >= w_max) = 2 * P(W >= w_max), capped at 1.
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
        "_w_pos": w_pos,
        "_w_neg": w_neg,
    }


def strip_private(d: dict) -> dict:
    return {k: v for k, v in d.items() if not k.startswith("_")}


def exact_spearman_perm(
    xs: list[Fraction],
    ys: list[Fraction],
    seed: int = PERM_SEED,
    n_perm: int = N_PERMUTATIONS,
) -> dict:
    if len(xs) != len(ys) or len(xs) < 3:
        raise ValueError("Need paired lists of equal length >= 3")
    n = len(xs)
    rx = exact_midranks(xs)
    ry = exact_midranks(ys)
    mx = exact_mean(rx)
    my = exact_mean(ry)
    dx = [r - mx for r in rx]
    dy = [r - my for r in ry]
    # Scale by 2 into exact integers so permutation inner loops are ultra fast & exact.
    dx2: list[int] = []
    dy2: list[int] = []
    for a, b in zip(dx, dy):
        # mx = (n+1)/2, r is multiple of 1/2 -> r - mx is multiple of 1/2
        if (a * 2).denominator != 1 or (b * 2).denominator != 1:
            raise ValueError("Midrank deviation not half-integer")
        dx2.append((a * 2).numerator)
        dy2.append((b * 2).numerator)

    cov2_obs = sum(a * b for a, b in zip(dx2, dy2))
    varx2 = sum(a * a for a in dx2)
    vary2 = sum(b * b for b in dy2)
    if varx2 == 0 or vary2 == 0:
        return {
            "n": n,
            "cov_obs_scaled": "0",
            "rho_sq_signed": "0/1",
            "rho_sign": "zero",
            "n_permutations": n_perm,
            "seed": seed,
            "perm_count_le": n_perm,
            "perm_count_abs_ge": n_perm,
            "p_one_sided_neg": "1/1",
            "p_two_sided": "1/1",
            "_cov_sign": 0,
            "_p_neg": Fraction(1, 1),
        }

    # Exact signed rho^2 = sign(cov) * cov^2 / (varx * vary)
    rho_sq = Fraction(cov2_obs * cov2_obs, varx2 * vary2)
    if cov2_obs < 0:
        rho_sq_signed = -rho_sq
        rho_sign = "negative"
        cov_sign = -1
    elif cov2_obs > 0:
        rho_sq_signed = rho_sq
        rho_sign = "positive"
        cov_sign = 1
    else:
        rho_sq_signed = Fraction(0, 1)
        rho_sign = "zero"
        cov_sign = 0

    # Check if there are no ties for exact rational Spearman rho display
    no_ties = (len(set(xs)) == n and len(set(ys)) == n)
    rho_exact_if_no_ties: Fraction | None = None
    if no_ties:
        rho_exact_if_no_ties = Fraction(cov2_obs, varx2)

    # Exact integer-scaled deterministic permutation test
    rng = random.Random(seed)
    dy_perm = list(dy2)
    count_le = 0
    count_abs_ge = 0
    abs_obs = abs(cov2_obs)
    for _ in range(n_perm):
        rng.shuffle(dy_perm)
        c = 0
        for a, b in zip(dx2, dy_perm):
            c += a * b
        if c <= cov2_obs:
            count_le += 1
        if abs(c) >= abs_obs:
            count_abs_ge += 1

    # Phipson-Smyth (+1) exact Monte Carlo permutation p-value
    p_neg = Fraction(count_le + 1, n_perm + 1)
    p_two = Fraction(count_abs_ge + 1, n_perm + 1)

    return {
        "n": n,
        "cov_obs_scaled_4": cov2_obs,
        "var_x_scaled_4": varx2,
        "var_y_scaled_4": vary2,
        "no_ties": no_ties,
        "rho_exact": frac_str(rho_exact_if_no_ties),
        "rho_exact_dec": frac_decimal_str(rho_exact_if_no_ties, 4),
        "rho_sq_signed": frac_str(rho_sq_signed),
        "rho_sq_signed_dec": frac_decimal_str(rho_sq_signed, 6),
        "rho_sign": rho_sign,
        "seed": seed,
        "n_permutations": n_perm,
        "perm_count_le": count_le,
        "perm_count_abs_ge": count_abs_ge,
        "p_one_sided_neg": frac_str(p_neg),
        "p_one_sided_neg_dec": frac_decimal_str(p_neg, 6),
        "p_two_sided": frac_str(p_two),
        "p_two_sided_dec": frac_decimal_str(p_two, 6),
        "_cov_sign": cov_sign,
        "_p_neg": p_neg,
    }


def exact_kendall_tau_b_signed_sq(xs: list[Fraction], ys: list[Fraction]) -> dict:
    n = len(xs)
    concordant = 0
    discordant = 0
    tied_x = 0
    tied_y = 0
    for i in range(n):
        for j in range(i + 1, n):
            dx = xs[i] - xs[j]
            dy = ys[i] - ys[j]
            if dx == 0 and dy == 0:
                continue
            elif dx == 0:
                tied_x += 1
            elif dy == 0:
                tied_y += 1
            elif (dx > 0 and dy > 0) or (dx < 0 and dy < 0):
                concordant += 1
            else:
                discordant += 1
    num = concordant - discordant
    denom_sq = (concordant + discordant + tied_x) * (concordant + discordant + tied_y)
    if denom_sq == 0:
        return {"concordant": concordant, "discordant": discordant, "tau_b_sq_signed": "0/1"}
    sq = Fraction(num * num, denom_sq)
    signed = -sq if num < 0 else sq
    return {
        "concordant": concordant,
        "discordant": discordant,
        "tied_x_only": tied_x,
        "tied_y_only": tied_y,
        "tau_b_sq_signed": frac_str(signed),
        "tau_b_sq_signed_dec": frac_decimal_str(signed, 6),
        "tau_b_sign": "negative" if num < 0 else ("positive" if num > 0 else "zero"),
    }


def parse_strict_int(raw: str, field_name: str, row_num: int) -> int:
    s = raw.strip()
    if s == "" or not s.lstrip("-").isdigit():
        raise ValueError(f"Row {row_num}: invalid integer for {field_name}: {raw!r}")
    return int(s)


def load_htg_dataset(zip_path: Path = ZIP_PATH) -> dict:
    """Parse HTG 2008 CSV directly from locked zip archive with strict structural checks."""
    # Deduplicated subject-period contributions: (city, groupid, subjectid, p, secseq, period) -> contrib
    subj_period_contrib: dict[tuple[str, str, str, str, int, int], int] = {}
    subj_period_count: dict[tuple[str, str, str, str, int, int], int] = defaultdict(int)
    dyad_rows_p: list[tuple[str, str, int, int, int, int, int]] = []
    # Tuple: (city, groupid, secseq, period, sender_c, other_c, pun)

    cities: set[str] = set()
    groups_p: set[str] = set()
    groups_n: set[str] = set()
    city_groups_p: dict[str, set[str]] = defaultdict(set)
    city_groups_n: dict[str, set[str]] = defaultdict(set)
    city_periods_p: dict[str, set[int]] = defaultdict(set)
    city_periods_n: dict[str, set[int]] = defaultdict(set)
    sessions: set[str] = set()
    subjects: set[str] = set()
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
                sid = row[idx["sessionid"]].strip()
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
                    raise ValueError(f"Row {row_num}: contribution out of [0,{ENDOWMENT}]: sc={sc}, oc={oc}")

                cities.add(city)
                sessions.add(sid)
                subjects.add(sub)
                key = (city, gid, sub, p, sec, per)
                subj_period_count[key] += 1
                if key in subj_period_contrib:
                    if subj_period_contrib[key] != sc:
                        raise ValueError(
                            f"Row {row_num}: inconsistent senderscontribution for {key}: "
                            f"{subj_period_contrib[key]} vs {sc}"
                        )
                else:
                    subj_period_contrib[key] = sc

                if p == "P-experiment":
                    pun = parse_strict_int(pun_raw, "punishment", row_num)
                    if pun < 0:
                        raise ValueError(f"Row {row_num}: negative punishment={pun}")
                    groups_p.add(gid)
                    city_groups_p[city].add(gid)
                    city_periods_p[city].add(per)
                    dyad_rows_p.append((city, gid, sec, per, sc, oc, pun))
                else:
                    if pun_raw != "":
                        raise ValueError(f"Row {row_num}: expected empty punishment in N, got {pun_raw!r}")
                    groups_n.add(gid)
                    city_groups_n[city].add(gid)
                    city_periods_n[city].add(per)

    # Verify exact 3 dyad rows per (subjectid, p, period)
    bad_mult = [k for k, cnt in subj_period_count.items() if cnt != GROUP_SIZE - 1]
    if bad_mult:
        raise ValueError(f"Expected {GROUP_SIZE - 1} dyad rows per subject-period; found {len(bad_mult)} violations")

    # Verify exact 4 subjects per (group, p, period)
    grp_per_counts: dict[tuple[str, str, str, int], int] = defaultdict(int)
    for city, gid, _sub, p, _sec, per in subj_period_contrib:
        grp_per_counts[(city, gid, p, per)] += 1
    bad_grp = [k for k, cnt in grp_per_counts.items() if cnt != GROUP_SIZE]
    if bad_grp:
        raise ValueError(f"Expected {GROUP_SIZE} subjects per group-period; found {len(bad_grp)} violations")

    return {
        "n_data_rows": n_data_rows,
        "n_sessions": len(sessions),
        "n_subjects": len(subjects),
        "cities": sorted(cities),
        "groups_p": groups_p,
        "groups_n": groups_n,
        "groups_both": groups_p & groups_n,
        "city_groups_p": {c: sorted(v) for c, v in city_groups_p.items()},
        "city_groups_n": {c: sorted(v) for c, v in city_groups_n.items()},
        "city_periods_p": {c: sorted(v) for c, v in city_periods_p.items()},
        "city_periods_n": {c: sorted(v) for c, v in city_periods_n.items()},
        "subj_period_contrib": subj_period_contrib,
        "dyad_rows_p": dyad_rows_p,
    }


def evaluate_g0(ds: dict) -> dict:
    cities = ds["cities"]
    all_p_10 = all(ds["city_periods_p"].get(c) == list(range(1, EXPECTED_PERIODS + 1)) for c in cities)
    all_n_10 = all(ds["city_periods_n"].get(c) == list(range(1, EXPECTED_PERIODS + 1)) for c in cities)
    ok = (
        len(cities) >= MIN_SOCIETIES
        and len(ds["groups_p"]) >= MIN_GROUPS_P
        and all_p_10
        and all_n_10
    )
    return {
        "verdict": "PASS" if ok else "SUPPLY_LIMITED",
        "n_societies": len(cities),
        "min_societies_required": MIN_SOCIETIES,
        "n_sessions": ds["n_sessions"],
        "n_subjects": ds["n_subjects"],
        "n_groups_p": len(ds["groups_p"]),
        "min_groups_p_required": MIN_GROUPS_P,
        "n_groups_n": len(ds["groups_n"]),
        "n_groups_both_np": len(ds["groups_both"]),
        "n_data_rows": ds["n_data_rows"],
        "n_dedup_subject_periods": len(ds["subj_period_contrib"]),
        "n_dyad_rows_p": len(ds["dyad_rows_p"]),
        "all_societies_have_10_periods_p": all_p_10,
        "all_societies_have_10_periods_n": all_n_10,
        "endowment_verified_in_range": ENDOWMENT,
        "societies": cities,
    }


def evaluate_h1a(ds: dict) -> dict:
    """H1a: K1 end-game unraveling — P-experiment period 10 < period 9 across societies."""
    cities = ds["cities"]
    # Accumulate integer sums & counts per (city, p, period)
    sums: dict[tuple[str, str, int], int] = defaultdict(int)
    cnts: dict[tuple[str, str, int], int] = defaultdict(int)
    sec_sums: dict[tuple[str, str, int, int], int] = defaultdict(int)
    sec_cnts: dict[tuple[str, str, int, int], int] = defaultdict(int)
    grp_sums: dict[tuple[str, str, int], int] = defaultdict(int)
    grp_cnts: dict[tuple[str, str, int], int] = defaultdict(int)

    for (city, gid, _sub, p, sec, per), sc in ds["subj_period_contrib"].items():
        sums[(city, p, per)] += sc
        cnts[(city, p, per)] += 1
        sec_sums[(city, p, sec, per)] += sc
        sec_cnts[(city, p, sec, per)] += 1
        if p == "P-experiment":
            grp_sums[(city, gid, per)] += sc
            grp_cnts[(city, gid, per)] += 1

    per_society: dict[str, dict] = {}
    diffs_p: list[Fraction] = []
    diffs_n: list[Fraction] = []
    diffs_p_vs_1_9: list[Fraction] = []
    diffs_p_sec0: list[Fraction] = []
    diffs_p_sec1: list[Fraction] = []

    for c in cities:
        p9 = Fraction(sums[(c, "P-experiment", 9)], cnts[(c, "P-experiment", 9)])
        p10 = Fraction(sums[(c, "P-experiment", 10)], cnts[(c, "P-experiment", 10)])
        dp = p10 - p9
        diffs_p.append(dp)

        p1_9_sum = sum(sums[(c, "P-experiment", t)] for t in range(1, 10))
        p1_9_cnt = sum(cnts[(c, "P-experiment", t)] for t in range(1, 10))
        p1_9 = Fraction(p1_9_sum, p1_9_cnt)
        diffs_p_vs_1_9.append(p10 - p1_9)

        n9 = Fraction(sums[(c, "N-experiment", 9)], cnts[(c, "N-experiment", 9)])
        n10 = Fraction(sums[(c, "N-experiment", 10)], cnts[(c, "N-experiment", 10)])
        dn = n10 - n9
        diffs_n.append(dn)

        rec: dict = {
            "p_period9": frac_str(p9),
            "p_period9_dec": frac_decimal_str(p9, 4),
            "p_period10": frac_str(p10),
            "p_period10_dec": frac_decimal_str(p10, 4),
            "p_delta_10_minus_9": frac_str(dp),
            "p_delta_10_minus_9_dec": frac_decimal_str(dp, 4),
            "n_period9": frac_str(n9),
            "n_period10": frac_str(n10),
            "n_delta_10_minus_9": frac_str(dn),
            "n_delta_10_minus_9_dec": frac_decimal_str(dn, 4),
        }
        if sec_cnts[(c, "P-experiment", 0, 9)] > 0 and sec_cnts[(c, "P-experiment", 0, 10)] > 0:
            s0_9 = Fraction(sec_sums[(c, "P-experiment", 0, 9)], sec_cnts[(c, "P-experiment", 0, 9)])
            s0_10 = Fraction(sec_sums[(c, "P-experiment", 0, 10)], sec_cnts[(c, "P-experiment", 0, 10)])
            diffs_p_sec0.append(s0_10 - s0_9)
            rec["p_sec0_delta_10_minus_9_dec"] = frac_decimal_str(s0_10 - s0_9, 4)
        if sec_cnts[(c, "P-experiment", 1, 9)] > 0 and sec_cnts[(c, "P-experiment", 1, 10)] > 0:
            s1_9 = Fraction(sec_sums[(c, "P-experiment", 1, 9)], sec_cnts[(c, "P-experiment", 1, 9)])
            s1_10 = Fraction(sec_sums[(c, "P-experiment", 1, 10)], sec_cnts[(c, "P-experiment", 1, 10)])
            diffs_p_sec1.append(s1_10 - s1_9)
            rec["p_sec1_delta_10_minus_9_dec"] = frac_decimal_str(s1_10 - s1_9, 4)
        per_society[c] = rec

    wx_p = exact_wilcoxon_signed_rank(diffs_p)
    sign_p = exact_sign_test(diffs_p)
    med_p = exact_median(diffs_p)
    mean_p = exact_mean(diffs_p)

    passed = (
        len(diffs_p) >= MIN_SOCIETIES
        and med_p < 0
        and wx_p["_w_neg"] > wx_p["_w_pos"]
        and wx_p["_p_lt0"] < ALPHA
    )

    # Non-gating group-level diagnostic (clustered caveat)
    grp_diffs = []
    for c in cities:
        for gid in ds["city_groups_p"][c]:
            g9 = Fraction(grp_sums[(c, gid, 9)], grp_cnts[(c, gid, 9)])
            g10 = Fraction(grp_sums[(c, gid, 10)], grp_cnts[(c, gid, 10)])
            grp_diffs.append(g10 - g9)
    grp_sign = exact_sign_test(grp_diffs)

    wx_n = exact_wilcoxon_signed_rank(diffs_n)
    wx_vs_1_9 = exact_wilcoxon_signed_rank(diffs_p_vs_1_9)
    wx_sec0 = exact_wilcoxon_signed_rank(diffs_p_sec0) if diffs_p_sec0 else None
    wx_sec1 = exact_wilcoxon_signed_rank(diffs_p_sec1) if diffs_p_sec1 else None

    return {
        "verdict": "PASS" if passed else "DEFEATED",
        "n_societies": len(diffs_p),
        "median_delta_p10_minus_p9": frac_str(med_p),
        "median_delta_p10_minus_p9_dec": frac_decimal_str(med_p, 4),
        "mean_delta_p10_minus_p9": frac_str(mean_p),
        "mean_delta_p10_minus_p9_dec": frac_decimal_str(mean_p, 4),
        "wilcoxon_exact": strip_private(wx_p),
        "sign_test_exact": strip_private(sign_p),
        "alpha_one_sided": frac_str(ALPHA),
        "per_society": per_society,
        "diagnostics_non_gating": {
            "n_experiment_p10_minus_p9": {
                "median_delta_dec": frac_decimal_str(exact_median(diffs_n), 4),
                "mean_delta_dec": frac_decimal_str(exact_mean(diffs_n), 4),
                "wilcoxon_exact": strip_private(wx_n),
            },
            "p_experiment_p10_minus_mean_p1_to_9": {
                "median_delta_dec": frac_decimal_str(exact_median(diffs_p_vs_1_9), 4),
                "wilcoxon_exact": strip_private(wx_vs_1_9),
            },
            "p_experiment_secseq0_only": strip_private(wx_sec0) if wx_sec0 else None,
            "p_experiment_secseq1_only": strip_private(wx_sec1) if wx_sec1 else None,
            "p_experiment_group_level_clustered_sign_test": {
                "n_groups": len(grp_diffs),
                "mean_delta_dec": frac_decimal_str(exact_mean(grp_diffs), 4),
                "sign_test_exact": strip_private(grp_sign),
            },
        },
    }


def evaluate_h1b(ds: dict) -> dict:
    """H1b: K1 high-buffer procrastination — next-round punishment after high vs low round."""
    # Aggregate group-period contributions in P-experiment
    grp_contrib_sum: dict[tuple[str, str, int], int] = defaultdict(int)
    for (city, gid, _sub, p, _sec, per), sc in ds["subj_period_contrib"].items():
        if p == "P-experiment":
            grp_contrib_sum[(city, gid, per)] += sc

    # Aggregate group-period punishment & dumb-baseline decompositions in P-experiment
    grp_pun_total: dict[tuple[str, str, int], int] = defaultdict(int)
    grp_pun_prosocial: dict[tuple[str, str, int], int] = defaultdict(int)
    grp_pun_antisocial: dict[tuple[str, str, int], int] = defaultdict(int)
    grp_shortfall_sum: dict[tuple[str, str, int], int] = defaultdict(int)
    grp_prosocial_dyads: dict[tuple[str, str, int], int] = defaultdict(int)

    for city, gid, _sec, per, sc, oc, pun in ds["dyad_rows_p"]:
        k = (city, gid, per)
        grp_pun_total[k] += pun
        grp_shortfall_sum[k] += ENDOWMENT - oc
        if oc < sc:
            grp_pun_prosocial[k] += pun
            grp_prosocial_dyads[k] += 1
        else:
            grp_pun_antisocial[k] += pun

    # Transition aggregation per society
    soc_stats: dict[str, dict[str, dict[str, int]]] = {}
    for c in ds["cities"]:
        soc_stats[c] = {
            "high": {"n": 0, "pun": 0, "pro": 0, "anti": 0, "shortfall": 0, "pro_dyads": 0},
            "mid": {"n": 0, "pun": 0, "pro": 0, "anti": 0, "shortfall": 0, "pro_dyads": 0},
            "low": {"n": 0, "pun": 0, "pro": 0, "anti": 0, "shortfall": 0, "pro_dyads": 0},
        }

    # Group-level pairing tracker (non-gating sensitivity)
    grp_regime: dict[tuple[str, str], dict[str, list[int]]] = defaultdict(
        lambda: {"high": [], "low": []}
    )

    for c in ds["cities"]:
        for gid in ds["city_groups_p"][c]:
            for t in range(1, EXPECTED_PERIODS):
                # Mean group contribution at round t = grp_contrib_sum / GROUP_SIZE
                c_t = Fraction(grp_contrib_sum[(c, gid, t)], GROUP_SIZE)
                if c_t >= HIGH_BUFFER_THRESHOLD:
                    reg = "high"
                elif c_t < LOW_BUFFER_THRESHOLD:
                    reg = "low"
                else:
                    reg = "mid"
                nxt = (c, gid, t + 1)
                st = soc_stats[c][reg]
                st["n"] += 1
                st["pun"] += grp_pun_total[nxt]
                st["pro"] += grp_pun_prosocial[nxt]
                st["anti"] += grp_pun_antisocial[nxt]
                st["shortfall"] += grp_shortfall_sum[nxt]
                st["pro_dyads"] += grp_prosocial_dyads[nxt]
                if reg in ("high", "low"):
                    grp_regime[(c, gid)][reg].append(grp_pun_total[nxt])

    paired_societies: list[str] = []
    excluded_societies: list[str] = []
    diffs_total: list[Fraction] = []
    diffs_pro: list[Fraction] = []
    diffs_anti: list[Fraction] = []
    diffs_per_shortfall: list[Fraction] = []
    diffs_per_pro_dyad: list[Fraction] = []
    per_society: dict[str, dict] = {}

    for c in ds["cities"]:
        sh = soc_stats[c]["high"]
        sm = soc_stats[c]["mid"]
        sl = soc_stats[c]["low"]
        entry: dict = {
            "n_trans_high": sh["n"],
            "n_trans_mid": sm["n"],
            "n_trans_low": sl["n"],
        }
        if sh["n"] > 0:
            hp = Fraction(sh["pun"], sh["n"] * GROUP_SIZE)
            entry["pun_per_subj_after_high"] = frac_str(hp)
            entry["pun_per_subj_after_high_dec"] = frac_decimal_str(hp, 4)
        else:
            hp = None
        if sm["n"] > 0:
            mp = Fraction(sm["pun"], sm["n"] * GROUP_SIZE)
            entry["pun_per_subj_after_mid_dec"] = frac_decimal_str(mp, 4)
        if sl["n"] > 0:
            lp = Fraction(sl["pun"], sl["n"] * GROUP_SIZE)
            entry["pun_per_subj_after_low"] = frac_str(lp)
            entry["pun_per_subj_after_low_dec"] = frac_decimal_str(lp, 4)
        else:
            lp = None

        if hp is not None and lp is not None:
            paired_societies.append(c)
            d = hp - lp
            diffs_total.append(d)
            entry["delta_high_minus_low"] = frac_str(d)
            entry["delta_high_minus_low_dec"] = frac_decimal_str(d, 4)
            entry["included_in_primary"] = True

            # Dumb-baseline decompositions
            d_pro = Fraction(sh["pro"], sh["n"] * GROUP_SIZE) - Fraction(sl["pro"], sl["n"] * GROUP_SIZE)
            d_anti = Fraction(sh["anti"], sh["n"] * GROUP_SIZE) - Fraction(sl["anti"], sl["n"] * GROUP_SIZE)
            diffs_pro.append(d_pro)
            diffs_anti.append(d_anti)
            entry["delta_prosocial_dec"] = frac_decimal_str(d_pro, 4)
            entry["delta_antisocial_dec"] = frac_decimal_str(d_anti, 4)

            if sh["shortfall"] > 0 and sl["shortfall"] > 0:
                d_sf = Fraction(sh["pun"], sh["shortfall"]) - Fraction(sl["pun"], sl["shortfall"])
                diffs_per_shortfall.append(d_sf)
                entry["delta_pun_per_shortfall_token_dec"] = frac_decimal_str(d_sf, 4)
            if sh["pro_dyads"] > 0 and sl["pro_dyads"] > 0:
                d_pd = Fraction(sh["pro"], sh["pro_dyads"]) - Fraction(sl["pro"], sl["pro_dyads"])
                diffs_per_pro_dyad.append(d_pd)
                entry["delta_prosocial_per_target_dyad_dec"] = frac_decimal_str(d_pd, 4)
        else:
            excluded_societies.append(c)
            entry["included_in_primary"] = False
        per_society[c] = entry

    if paired_societies:
        wx = exact_wilcoxon_signed_rank(diffs_total)
        sign_t = exact_sign_test(diffs_total)
        med = exact_median(diffs_total)
        mean_d = exact_mean(diffs_total)
        passed = (
            len(paired_societies) >= MIN_PAIRED_SOCIETIES_H1B
            and med < 0
            and wx["_w_neg"] > wx["_w_pos"]
            and wx["_p_lt0"] < ALPHA
        )
    else:
        wx = exact_wilcoxon_signed_rank([])
        sign_t = exact_sign_test([])
        med = None
        mean_d = None
        passed = False

    # Group-level paired diagnostic (groups visiting both regimes)
    grp_diffs = []
    for _k, vals in grp_regime.items():
        if vals["high"] and vals["low"]:
            mh = Fraction(sum(vals["high"]), len(vals["high"]) * GROUP_SIZE)
            ml = Fraction(sum(vals["low"]), len(vals["low"]) * GROUP_SIZE)
            grp_diffs.append(mh - ml)

    return {
        "verdict": "PASS" if passed else "DEFEATED",
        "high_buffer_threshold": frac_str(HIGH_BUFFER_THRESHOLD),
        "low_buffer_threshold": frac_str(LOW_BUFFER_THRESHOLD),
        "n_paired_societies": len(paired_societies),
        "min_paired_societies_required": MIN_PAIRED_SOCIETIES_H1B,
        "paired_societies": paired_societies,
        "excluded_societies_missing_regime": excluded_societies,
        "median_delta_high_minus_low": frac_str(med),
        "median_delta_high_minus_low_dec": frac_decimal_str(med, 4),
        "mean_delta_high_minus_low": frac_str(mean_d),
        "mean_delta_high_minus_low_dec": frac_decimal_str(mean_d, 4),
        "wilcoxon_exact": strip_private(wx),
        "sign_test_exact": strip_private(sign_t),
        "alpha_one_sided": frac_str(ALPHA),
        "per_society": per_society,
        "dumb_baseline_diagnostics_non_gating": {
            "note": (
                "Raw punishment sent can fall after high-contribution rounds simply because "
                "fewer free-riders remain to punish (opportunity shrinkage). Compare total vs "
                "prosocial vs antisocial vs rate-per-shortfall-token before attributing to K1."
            ),
            "prosocial_pun_after_high_minus_low": {
                "n_societies": len(diffs_pro),
                "median_delta_dec": frac_decimal_str(exact_median(diffs_pro), 4) if diffs_pro else None,
                "wilcoxon_exact": strip_private(exact_wilcoxon_signed_rank(diffs_pro)),
            },
            "antisocial_pun_after_high_minus_low": {
                "n_societies": len(diffs_anti),
                "median_delta_dec": frac_decimal_str(exact_median(diffs_anti), 4) if diffs_anti else None,
                "wilcoxon_exact": strip_private(exact_wilcoxon_signed_rank(diffs_anti)),
            },
            "total_pun_per_shortfall_token_high_minus_low": {
                "n_societies": len(diffs_per_shortfall),
                "median_delta_dec": frac_decimal_str(exact_median(diffs_per_shortfall), 4)
                if diffs_per_shortfall
                else None,
                "wilcoxon_exact": strip_private(exact_wilcoxon_signed_rank(diffs_per_shortfall)),
            },
            "prosocial_pun_per_target_dyad_high_minus_low": {
                "n_societies": len(diffs_per_pro_dyad),
                "median_delta_dec": frac_decimal_str(exact_median(diffs_per_pro_dyad), 4)
                if diffs_per_pro_dyad
                else None,
                "wilcoxon_exact": strip_private(exact_wilcoxon_signed_rank(diffs_per_pro_dyad)),
            },
            "within_group_paired_clustered_sign_test": {
                "n_groups_visiting_both": len(grp_diffs),
                "mean_delta_dec": frac_decimal_str(exact_mean(grp_diffs), 4) if grp_diffs else None,
                "sign_test_exact": strip_private(exact_sign_test(grp_diffs)),
            },
        },
    }


def evaluate_h2(ds: dict) -> dict:
    """H2: K3 antisocial punishment share predicts reduced P-N contribution lift."""
    cities = ds["cities"]
    groups_both = ds["groups_both"]

    # Deduplicated subject-period contributions per society
    p_sum: dict[str, int] = defaultdict(int)
    p_cnt: dict[str, int] = defaultdict(int)
    n_sum: dict[str, int] = defaultdict(int)
    n_cnt: dict[str, int] = defaultdict(int)
    p_sum_both: dict[str, int] = defaultdict(int)
    p_cnt_both: dict[str, int] = defaultdict(int)
    n_sum_both: dict[str, int] = defaultdict(int)
    n_cnt_both: dict[str, int] = defaultdict(int)

    for (city, gid, _sub, p, _sec, _per), sc in ds["subj_period_contrib"].items():
        if p == "P-experiment":
            p_sum[city] += sc
            p_cnt[city] += 1
            if gid in groups_both:
                p_sum_both[city] += sc
                p_cnt_both[city] += 1
        else:
            n_sum[city] += sc
            n_cnt[city] += 1
            if gid in groups_both:
                n_sum_both[city] += sc
                n_cnt_both[city] += 1

    # Dyad-level punishment sums per society
    tot_pun: dict[str, int] = defaultdict(int)
    anti_ge: dict[str, int] = defaultdict(int)
    anti_gt: dict[str, int] = defaultdict(int)
    pro_lt: dict[str, int] = defaultdict(int)
    n_dyads_p: dict[str, int] = defaultdict(int)
    tot_pun_both: dict[str, int] = defaultdict(int)
    anti_ge_both: dict[str, int] = defaultdict(int)

    for city, gid, _sec, _per, sc, oc, pun in ds["dyad_rows_p"]:
        tot_pun[city] += pun
        n_dyads_p[city] += 1
        if oc >= sc:
            anti_ge[city] += pun
        else:
            pro_lt[city] += pun
        if oc > sc:
            anti_gt[city] += pun
        if gid in groups_both:
            tot_pun_both[city] += pun
            if oc >= sc:
                anti_ge_both[city] += pun

    xs_anti: list[Fraction] = []
    ys_lift: list[Fraction] = []
    xs_anti_strict: list[Fraction] = []
    xs_anti_both: list[Fraction] = []
    ys_lift_both: list[Fraction] = []
    xs_mean_tot_pun: list[Fraction] = []
    xs_mean_anti_pun: list[Fraction] = []
    xs_mean_pro_pun: list[Fraction] = []
    ys_lift_pct: list[Fraction] = []
    per_society: dict[str, dict] = {}

    for c in cities:
        if tot_pun[c] <= 0:
            raise ValueError(f"Zero total punishment in society {c}")
        anti_share = Fraction(anti_ge[c], tot_pun[c])
        anti_share_gt = Fraction(anti_gt[c], tot_pun[c])
        mean_p = Fraction(p_sum[c], p_cnt[c])
        mean_n = Fraction(n_sum[c], n_cnt[c])
        lift = mean_p - mean_n
        lift_pct = lift / mean_n if mean_n > 0 else Fraction(0, 1)

        anti_share_both = Fraction(anti_ge_both[c], tot_pun_both[c])
        lift_both = Fraction(p_sum_both[c], p_cnt_both[c]) - Fraction(n_sum_both[c], n_cnt_both[c])

        # Mean punishment points per sender-period (total across 3 co-players)
        n_subj_per_p = n_dyads_p[c] // (GROUP_SIZE - 1)
        mean_tot_pun = Fraction(tot_pun[c], n_subj_per_p)
        mean_anti_pun = Fraction(anti_ge[c], n_subj_per_p)
        mean_pro_pun = Fraction(pro_lt[c], n_subj_per_p)

        xs_anti.append(anti_share)
        ys_lift.append(lift)
        xs_anti_strict.append(anti_share_gt)
        xs_anti_both.append(anti_share_both)
        ys_lift_both.append(lift_both)
        xs_mean_tot_pun.append(mean_tot_pun)
        xs_mean_anti_pun.append(mean_anti_pun)
        xs_mean_pro_pun.append(mean_pro_pun)
        ys_lift_pct.append(lift_pct)

        per_society[c] = {
            "total_pun_points": tot_pun[c],
            "antisocial_pun_ge_points": anti_ge[c],
            "antisocial_pun_gt_points": anti_gt[c],
            "prosocial_pun_lt_points": pro_lt[c],
            "antisocial_share_ge": frac_str(anti_share),
            "antisocial_share_ge_dec": frac_decimal_str(anti_share, 4),
            "antisocial_share_gt_dec": frac_decimal_str(anti_share_gt, 4),
            "mean_contrib_p": frac_str(mean_p),
            "mean_contrib_p_dec": frac_decimal_str(mean_p, 4),
            "mean_contrib_n": frac_str(mean_n),
            "mean_contrib_n_dec": frac_decimal_str(mean_n, 4),
            "lift_p_minus_n": frac_str(lift),
            "lift_p_minus_n_dec": frac_decimal_str(lift, 4),
            "mean_tot_pun_per_subj_per_dec": frac_decimal_str(mean_tot_pun, 4),
            "mean_pro_pun_per_subj_per_dec": frac_decimal_str(mean_pro_pun, 4),
            "mean_anti_pun_per_subj_per_dec": frac_decimal_str(mean_anti_pun, 4),
        }

    perm_primary = exact_spearman_perm(xs_anti, ys_lift, seed=PERM_SEED, n_perm=N_PERMUTATIONS)
    passed = (
        len(cities) >= MIN_SOCIETIES
        and perm_primary["_cov_sign"] < 0
        and perm_primary["_p_neg"] < ALPHA
    )

    return {
        "verdict": "PASS" if passed else "DEFEATED",
        "n_societies": len(cities),
        "antisocial_definition": "otherscontribution >= senderscontribution (HTG 2008 convention)",
        "spearman_permutation_exact": strip_private(perm_primary),
        "kendall_tau_b_signed_sq": exact_kendall_tau_b_signed_sq(xs_anti, ys_lift),
        "alpha_one_sided": frac_str(ALPHA),
        "per_society": per_society,
        "diagnostics_non_gating": {
            "strict_antisocial_gt_vs_lift": strip_private(
                exact_spearman_perm(xs_anti_strict, ys_lift, seed=PERM_SEED + 1, n_perm=N_PERMUTATIONS)
            ),
            "paired_groups_269_only_vs_lift": strip_private(
                exact_spearman_perm(xs_anti_both, ys_lift_both, seed=PERM_SEED + 2, n_perm=N_PERMUTATIONS)
            ),
            "mean_total_pun_vs_lift_confound_check": strip_private(
                exact_spearman_perm(xs_mean_tot_pun, ys_lift, seed=PERM_SEED + 3, n_perm=N_PERMUTATIONS)
            ),
            "mean_antisocial_pun_volume_vs_lift": strip_private(
                exact_spearman_perm(xs_mean_anti_pun, ys_lift, seed=PERM_SEED + 4, n_perm=N_PERMUTATIONS)
            ),
            "mean_prosocial_pun_volume_vs_lift": strip_private(
                exact_spearman_perm(xs_mean_pro_pun, ys_lift, seed=PERM_SEED + 5, n_perm=N_PERMUTATIONS)
            ),
            "antisocial_share_vs_relative_lift_pct": strip_private(
                exact_spearman_perm(xs_anti, ys_lift_pct, seed=PERM_SEED + 6, n_perm=N_PERMUTATIONS)
            ),
        },
    }


def aggregate_verdict(g0: dict, h1a: dict, h1b: dict, h2: dict) -> str:
    if g0["verdict"] != "PASS":
        return "SUPPLY_LIMITED"
    sub = [h1a["verdict"], h1b["verdict"], h2["verdict"]]
    if all(v == "PASS" for v in sub):
        return "PASS"
    if all(v == "DEFEATED" for v in sub):
        return "DEFEATED"
    return "MIXED"


def run_evaluation(
    freeze_path: Path = FREEZE_PATH,
    zip_path: Path = ZIP_PATH,
) -> dict:
    manifest = verify_freeze_manifest(freeze_path)
    ds = load_htg_dataset(zip_path)
    g0 = evaluate_g0(ds)
    h1a = evaluate_h1a(ds)
    h1b = evaluate_h1b(ds)
    h2 = evaluate_h2(ds)
    overall = aggregate_verdict(g0, h1a, h1b, h2)
    return {
        "schema": "COMMONS-OVERSIGHT-V1-RESULTS",
        "experiment_id": "COMMONS-OVERSIGHT-V1",
        "standing": "external-world",
        "dataset_doi": "doi:10.5061/dryad.87301",
        "paper_doi": "doi:10.1126/science.1153808",
        "mirror_source": "https://zenodo.org/api/records/4969858/files/HerrmannThoeniGaechter.zip/content",
        "freeze_spec_sha256": sha256_file(freeze_path),
        "raw_zip_sha256": manifest["locked_files_sha256"]["data/HerrmannThoeniGaechter.zip"],
        "raw_zip_md5_dryad_verified": "0a5d62d02243b59d66896fd2b2b655cc",
        "renewable_cpr_subleg": {
            "status": "SUPPLY_LIMITED",
            "checked_apis": [
                "https://api.github.com/search/repositories?q=Janssen+common+pool+resource+experiment+data",
                "https://api.github.com/search/repositories?q=Janssen+CPR+OR+common+pool+csv",
                "https://datadryad.org/api/v2/search?q=Janssen+Ostrom+common+pool",
                "https://api.osf.io/v2/nodes/?filter[title]=common-pool",
                "https://zenodo.org/api/records/?q=Janssen+common-pool+resource+experiment",
            ],
            "note": (
                "No directly downloadable raw CSV of Janssen/Ostrom renewable CPR human lab experiments "
                "was found via public repository APIs in one bounded check. Unexamined unrelated Zenodo "
                "CPR records (10.5281/zenodo.10818196, 10.5281/zenodo.24341589) were not substituted."
            ),
        },
        "overall_verdict": overall,
        "g0_supply": g0,
        "h1a_endgame_unraveling": h1a,
        "h1b_high_buffer_procrastination": h1b,
        "h2_antisocial_punishment_vs_lift": h2,
        "caveats": [
            "Observational cross-societal correlation is NOT causal proof (独 ⊭).",
            "H1b raw next-round punishment can fall after high-contribution rounds purely due to "
            "fewer free-riders remaining to punish; check dumb_baseline_diagnostics_non_gating.",
            "Primary tests use society (N=16) as conservative independent unit to avoid session/matching-group pseudoreplication.",
        ],
    }


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    check_only = "--check" in args
    report = run_evaluation()
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if check_only:
        if not RESULTS_PATH.is_file():
            sys.stderr.write(f"Missing {RESULTS_PATH}\n")
            return 1
        on_disk = RESULTS_PATH.read_text(encoding="utf-8")
        if on_disk != rendered:
            sys.stderr.write("RESULTS.json does not match deterministic replay\n")
            return 1
        return 0
    RESULTS_PATH.write_text(rendered, encoding="utf-8")
    sys.stdout.write(
        f"COMMONS-OVERSIGHT-V1 overall={report['overall_verdict']} "
        f"G0={report['g0_supply']['verdict']} "
        f"H1a={report['h1a_endgame_unraveling']['verdict']} "
        f"H1b={report['h1b_high_buffer_procrastination']['verdict']} "
        f"H2={report['h2_antisocial_punishment_vs_lift']['verdict']}\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
