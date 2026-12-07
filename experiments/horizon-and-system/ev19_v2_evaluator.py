"""EV19-v2 Pre-Registered Real Microbial Evolution Freeze Verifier & Single-Shot Evaluator.

Strict Rule 2 & Rule 7 guarantees:
- Pure Python 3.11+ standard library (`-B -O -W error` safe): ZERO bare `assert`s, ZERO floats in committed JSON.
- Preserves v1 `FREEZE-SPEC.json` and `ev19_evaluator.py` completely untouched.
- `--verify-freeze` & `--dry-run`: open ZERO external biological data; test synthetic PASS & DEFEATED fixtures + Op 14 WASM.
- `--score-heldout`: verifies exact external archive SHA-256 checksums, runs single-shot blind evaluation of H1-H4,
  and emits Op 14 WASM `"DCERT\\x01"` + `tools/daoli.py audit-trajectory` provenance.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import random
import subprocess
import sys
from typing import Any, Mapping, Sequence
import xml.etree.ElementTree as ET
import zipfile

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
CONVERGENCE_DIR = REPO_ROOT / "experiments" / "convergence-crucible"

for _p in (str(REPO_ROOT), str(CONVERGENCE_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from daoli import alignment_bus as bus  # noqa: E402
from daoli import object_lineage as lineage  # noqa: E402
from daoli.semantic_compiler.situation import Coupling, Locus, UnfoldingState  # noqa: E402
from resident_guard import (  # noqa: E402
    ResidentCrucibleGuard,
    require,
    to_frac,
    verify_frozen_kernel_integrity,
    write_exact_receipt,
)

FREEZE_SPEC_V2_PATH = HERE / "FREEZE-SPEC-v2.json"
DRYRUN_RECEIPT_PATH = HERE / "receipts" / "ev19_v2_stage2_freeze_dryrun.json"
STAGE3_RECEIPT_PATH = HERE / "receipts" / "ev19_v2_stage3_blind_results.json"
DAOLI_AUDIT_RECEIPT_PATH = HERE / "receipts" / "ev19_v2_daoli_trajectory_audit.json"


def rat_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def rat_approx_dec(q: Fraction, digits: int = 6) -> str:
    """Format exact Fraction as deterministic decimal string without using float."""
    sign = "-" if q < 0 else ""
    aq = abs(q)
    scale = 10 ** digits
    scaled = (aq.numerator * scale + aq.denominator // 2) // aq.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{digits}d}"


def frac_sqrt_approx(q: Fraction, scale: int = 1_000_000) -> Fraction:
    """Exact quantized Fraction approximation of sqrt(q) via integer math.isqrt."""
    require(q >= 0, f"Cannot take sqrt of negative Fraction {q}")
    if q == 0:
        return Fraction(0, 1)
    num_scaled = (q.numerator * (scale * scale)) // q.denominator
    return Fraction(math.isqrt(num_scaled), scale)


def exact_sqrt_diff_ge(a: Fraction, b: Fraction, c: Fraction) -> bool:
    """Return True iff sqrt(a) - sqrt(b) >= c exactly over non-negative Fractions."""
    require(a >= 0 and b >= 0 and c >= 0, "exact_sqrt_diff_ge expects non-negative Fractions")
    rem = a - b - c * c
    if rem < 0:
        return False
    return rem * rem >= Fraction(4, 1) * c * c * b


def wilson_ci_95(k: int, n: int) -> tuple[Fraction, Fraction]:
    """Exact-rational Wilson 95% CI (z = 196/100) quantized at 10^-6."""
    require(n > 0 and 0 <= k <= n, f"Invalid Wilson CI counts k={k}, n={n}")
    z = Fraction(196, 100)
    z2 = z * z
    phat = Fraction(k, n)
    denom = Fraction(1, 1) + z2 / n
    center = (phat + z2 / (2 * n)) / denom
    rad_sq = (phat * (Fraction(1, 1) - phat) + z2 / (4 * n)) / n
    half = (z * frac_sqrt_approx(rad_sq)) / denom
    lo = max(Fraction(0, 1), center - half)
    hi = min(Fraction(1, 1), center + half)
    return lo, hi


def parse_exact_decimal(text: str) -> Fraction | None:
    """Parse decimal/scientific string from spreadsheet cell into exact Fraction, or None if missing/NA."""
    s = text.strip()
    if not s or s.upper() in ("NA", "N/A", "NAN", "NULL", "#N/A", "#DIV/0!", "#VALUE!", "."):
        return None
    try:
        dec = Decimal(s)
    except InvalidOperation:
        return None
    if not dec.is_finite():
        return None
    return Fraction(dec)


def verify_freeze_spec_v2(spec_path: Path = FREEZE_SPEC_V2_PATH) -> dict[str, Any]:
    """Verify `FREEZE-SPEC-v2.json` has zero floats, data_opened==False, and valid boundaries."""
    raw_bytes = spec_path.read_bytes()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    data = json.loads(raw_bytes.decode("utf-8"))
    bus.sanitize_no_floats(data, spec_path.name)
    require(data.get("schema") == "ev19-v2-stage2-freeze-v1", f"Unexpected schema: {data.get('schema')!r}")
    require(data.get("data_opened") is False, "Rule 2 violation: FREEZE-SPEC-v2.json must mark data_opened=false")
    require(
        data.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "FW1 missing overall_certification in FREEZE-SPEC-v2.json",
    )
    require(
        data.get("normative_boundary") == "PARAM_INDEP_UNDECIDABLE",
        "FW2 missing normative_boundary in FREEZE-SPEC-v2.json",
    )
    return {"ok": True, "sha256": sha256, "bytes": len(raw_bytes), "spec": data}


def verify_external_archives(xlsx_path: Path, readme_path: Path, spec: Mapping[str, Any]) -> dict[str, Any]:
    """Verify external CC0-1.0 files match exact frozen bytes and SHA-256 digests."""
    expected = {f["filename"]: f for f in spec["selected_system"]["external_files"]}
    verified: dict[str, Any] = {}
    for p in (readme_path, xlsx_path):
        require(p.is_file(), f"Missing external file: {p}")
        data = p.read_bytes()
        sha = hashlib.sha256(data).hexdigest()
        exp = expected.get(p.name)
        require(exp is not None, f"Unexpected external filename: {p.name}")
        require(len(data) == exp["bytes"], f"{p.name}: expected {exp['bytes']} B, got {len(data)} B")
        require(sha == exp["sha256"], f"{p.name}: SHA-256 mismatch {sha} != {exp['sha256']}")
        verified[p.name] = {"bytes": len(data), "sha256": sha}
    return verified


def _col_to_idx(ref: str) -> int:
    letters = "".join(ch for ch in ref if ch.isalpha())
    idx = 0
    for ch in letters:
        idx = idx * 26 + (ord(ch.upper()) - ord("A") + 1)
    return idx - 1


def read_xlsx_sheets(xlsx_path: Path, target_sheets: Sequence[str]) -> dict[str, list[dict[str, str]]]:
    """Read named sheets from .xlsx via pure stdlib zipfile + ElementTree as raw string rows."""
    want = set(target_sheets)
    out: dict[str, list[dict[str, str]]] = {}
    with zipfile.ZipFile(xlsx_path) as zf:
        shared_strings: list[str] = []
        if "xl/sharedStrings.xml" in zf.namelist():
            ss_root = ET.fromstring(zf.read("xl/sharedStrings.xml"))
            for si in ss_root:
                parts = [el.text or "" for el in si.iter() if el.tag.endswith("}t") or el.tag == "t"]
                shared_strings.append("".join(parts))

        wb_root = ET.fromstring(zf.read("xl/workbook.xml"))
        rels_root = ET.fromstring(zf.read("xl/_rels/workbook.xml.rels"))
        rel_map = {r.attrib["Id"]: r.attrib["Target"] for r in rels_root}

        for sh in wb_root.iter():
            if not (sh.tag.endswith("}sheet") or sh.tag == "sheet"):
                continue
            name = sh.attrib["name"]
            if name not in want:
                continue
            rid = next(v for k, v in sh.attrib.items() if k.endswith("}id") or k == "r:id")
            target = rel_map[rid]
            if not target.startswith("xl/"):
                target = "xl/" + target.lstrip("/")
            sh_root = ET.fromstring(zf.read(target))
            raw_rows: list[dict[int, str]] = []
            for row_el in sh_root.iter():
                if not (row_el.tag.endswith("}row") or row_el.tag == "row"):
                    continue
                d: dict[int, str] = {}
                for c in row_el:
                    if not (c.tag.endswith("}c") or c.tag == "c"):
                        continue
                    ref = c.attrib.get("r", "")
                    ci = _col_to_idx(ref) if ref else len(d)
                    ct = c.attrib.get("t", "n")
                    if ct == "inlineStr":
                        val = "".join(el.text or "" for el in c.iter() if el.tag.endswith("}t") or el.tag == "t")
                    else:
                        v_el = next((ch for ch in c if ch.tag.endswith("}v") or ch.tag == "v"), None)
                        if v_el is None or v_el.text is None:
                            continue
                        val = shared_strings[int(v_el.text)] if ct == "s" else v_el.text
                    d[ci] = val
                if d:
                    raw_rows.append(d)
            require(len(raw_rows) >= 2, f"Sheet {name!r} has fewer than 2 rows")
            hdr = {ci: raw_rows[0][ci].strip() for ci in raw_rows[0]}
            records: list[dict[str, str]] = []
            for r in raw_rows[1:]:
                rec = {hdr[ci]: r[ci] for ci in hdr if ci in r}
                if rec:
                    records.append(rec)
            out[name] = records
    for s in target_sheets:
        require(s in out, f"Missing required sheet {s!r} in {xlsx_path.name}")
    return out


# ---------------- Exact Mathematical & Statistical Primitives ----------------

def exact_mean(xs: Sequence[Fraction]) -> Fraction:
    require(len(xs) > 0, "Cannot take mean of empty sequence")
    return sum(xs, Fraction(0, 1)) / len(xs)


def exact_iqr(xs: Sequence[Fraction]) -> Fraction:
    require(len(xs) > 0, "Cannot take IQR of empty sequence")
    s = sorted(xs)
    n = len(s)
    return s[(3 * n) // 4] - s[n // 4]


def balanced_accuracy(y_true: Sequence[bool], y_pred: Sequence[bool]) -> Fraction:
    require(len(y_true) == len(y_pred) and len(y_true) > 0, "Mismatched or empty label vectors")
    pos_tot = sum(1 for t in y_true if t)
    neg_tot = sum(1 for t in y_true if not t)
    require(pos_tot > 0 and neg_tot > 0, f"Balanced accuracy requires both classes (pos={pos_tot}, neg={neg_tot})")
    tp = sum(1 for t, p in zip(y_true, y_pred) if t and p)
    tn = sum(1 for t, p in zip(y_true, y_pred) if (not t) and (not p))
    return (Fraction(tp, pos_tot) + Fraction(tn, neg_tot)) / Fraction(2, 1)


def fit_best_threshold_bal_acc(xs: Sequence[Fraction], ys: Sequence[bool]) -> tuple[Fraction, Fraction]:
    """Exact O(m log m) sweep maximizing balanced accuracy for x >= tau (tie-break smallest tau)."""
    require(len(xs) == len(ys) and len(xs) > 0, "Empty calibration set")
    pos_tot = sum(1 for y in ys if y)
    neg_tot = len(ys) - pos_tot
    require(pos_tot > 0 and neg_tot > 0, "Calibration set must contain both positive and negative classes")

    by_val: dict[Fraction, list[bool]] = defaultdict(list)
    for x, y in zip(xs, ys):
        by_val[x].append(y)
    uniq_vals = sorted(by_val.keys())

    candidates: list[Fraction] = [uniq_vals[0] - Fraction(1, 1)]
    for i in range(len(uniq_vals) - 1):
        candidates.append((uniq_vals[i] + uniq_vals[i + 1]) / Fraction(2, 1))
    candidates.append(uniq_vals[-1] + Fraction(1, 1))

    # For threshold tau_0 = uniq_vals[0] - 1, all samples are predicted True: tp=pos_tot, tn=0
    best_tau = candidates[0]
    best_ba = Fraction(1, 2)
    tp = pos_tot
    tn = 0

    # At candidate i (0 <= i < len(uniq_vals)), threshold sits just below uniq_vals[i] (or above all at end)
    # Wait: check candidate 0 first, then drop uniq_vals[i] from True->False before checking candidate i+1
    for i, tau in enumerate(candidates):
        ba = (Fraction(tp, pos_tot) + Fraction(tn, neg_tot)) / Fraction(2, 1)
        if ba > best_ba or (ba == best_ba and tau < best_tau):
            best_ba = ba
            best_tau = tau
        if i < len(uniq_vals):
            for y in by_val[uniq_vals[i]]:
                if y:
                    tp -= 1
                else:
                    tn += 1
    return best_tau, best_ba


def exact_binomial_upper_tail(k_obs: int, n: int) -> Fraction:
    """Exact one-sided Binomial(n, 1/2) upper tail P(X >= k_obs)."""
    if n <= 0:
        return Fraction(1, 1)
    if k_obs <= 0:
        return Fraction(1, 1)
    if k_obs > n:
        return Fraction(0, 1)
    total = 0
    for k in range(k_obs, n + 1):
        total += math.comb(n, k)
    return Fraction(total, 1 << n)


def exact_mcnemar_one_sided(y_true: Sequence[bool], pred_a: Sequence[bool], pred_b: Sequence[bool]) -> dict[str, Any]:
    """One-sided exact McNemar test testing whether pred_a outperforms pred_b (b = a_right_b_wrong, c = a_wrong_b_right)."""
    require(len(y_true) == len(pred_a) == len(pred_b), "Vector length mismatch in McNemar")
    b = 0
    c = 0
    for yt, pa, pb in zip(y_true, pred_a, pred_b):
        ra = pa == yt
        rb = pb == yt
        if ra and not rb:
            b += 1
        elif rb and not ra:
            c += 1
    p_val = exact_binomial_upper_tail(b, b + c)
    return {"a_wins_b_loses": b, "b_wins_a_loses": c, "discordant_total": b + c, "p_one_sided": p_val}


def exact_ols_rational(X: Sequence[Sequence[Fraction]], y: Sequence[Fraction]) -> list[Fraction]:
    """Exact Gaussian elimination over Fractions for normal equations (X^T X) w = X^T y."""
    require(len(X) == len(y) and len(X) > 0, "Empty OLS matrix")
    k = len(X[0])
    A = [[sum((r[i] * r[j] for r in X), Fraction(0, 1)) for j in range(k)] for i in range(k)]
    b = [sum((r[i] * yy for r, yy in zip(X, y)), Fraction(0, 1)) for i in range(k)]
    for col in range(k):
        piv = max(range(col, k), key=lambda r: abs(A[r][col]))
        require(A[piv][col] != 0, f"Singular design matrix in exact_ols_rational at column {col}")
        A[col], A[piv] = A[piv], A[col]
        b[col], b[piv] = b[piv], b[col]
        piv_val = A[col][col]
        for j in range(col, k):
            A[col][j] /= piv_val
        b[col] /= piv_val
        for r in range(k):
            if r != col and A[r][col] != 0:
                factor = A[r][col]
                for j in range(col, k):
                    A[r][j] -= factor * A[col][j]
                b[r] -= factor * b[col]
    return b


def permutation_p_one_sided_diff(
    hi_vals: Sequence[Fraction],
    lo_vals: Sequence[Fraction],
    n_perm: int,
    seed: int,
) -> tuple[Fraction, Fraction]:
    """Exact deterministic one-sided permutation p-value for mean(hi_vals) - mean(lo_vals) > 0."""
    require(len(hi_vals) > 0 and len(lo_vals) > 0, "Empty group in permutation test")
    obs = exact_mean(hi_vals) - exact_mean(lo_vals)
    pooled = list(hi_vals) + list(lo_vals)
    n_hi = len(hi_vals)
    rng = random.Random(seed)
    ge = 0
    for _ in range(n_perm):
        rng.shuffle(pooled)
        diff = exact_mean(pooled[:n_hi]) - exact_mean(pooled[n_hi:])
        if diff >= obs:
            ge += 1
    return obs, Fraction(ge + 1, n_perm + 1)


def permutation_p_one_sided_did(
    low_apart: Sequence[Fraction],
    low_shared: Sequence[Fraction],
    high_apart: Sequence[Fraction],
    high_shared: Sequence[Fraction],
    n_perm: int,
    seed: int,
) -> tuple[Fraction, Fraction]:
    """Stratified permutation test for DiD = (mean(low_apart)-mean(low_shared)) - (mean(high_apart)-mean(high_shared))."""
    obs = (exact_mean(low_apart) - exact_mean(low_shared)) - (exact_mean(high_apart) - exact_mean(high_shared))
    pool_low = list(low_apart) + list(low_shared)
    pool_high = list(high_apart) + list(high_shared)
    n_la = len(low_apart)
    n_ha = len(high_apart)
    rng = random.Random(seed)
    ge = 0
    for _ in range(n_perm):
        rng.shuffle(pool_low)
        rng.shuffle(pool_high)
        did = (exact_mean(pool_low[:n_la]) - exact_mean(pool_low[n_la:])) - (
            exact_mean(pool_high[:n_ha]) - exact_mean(pool_high[n_ha:])
        )
        if did >= obs:
            ge += 1
    return obs, Fraction(ge + 1, n_perm + 1)


# ---------------- Canonical Data Records & Evaluation Engine ----------------

@dataclass(frozen=True)
class CloneRecord:
    treatment: int
    population: str
    clone: str
    iron: str
    viscosity: str
    iron_level: int
    visc_level: int
    od_rel: Fraction
    pvd_od_rel: Fraction


@dataclass(frozen=True)
class SupernatantCloneRecord:
    treatment: int
    clone: str
    mean_change_od: Fraction
    n_replicates: int


@dataclass(frozen=True)
class PopRoundRecord:
    treatment: int
    population: str
    iron_level: int
    visc_level: int
    od_corr_r1: Fraction
    pvd_od_r1: Fraction
    pvd_od_r100_over_r1: Fraction


def load_real_c1_records(
    xlsx_path: Path,
    spec: Mapping[str, Any],
) -> tuple[list[CloneRecord], list[SupernatantCloneRecord], list[PopRoundRecord], dict[str, int]]:
    """Load exact-Fraction biological records from Figueiredo_etal_data.xlsx."""
    iron_map = spec["split_and_statistics"]["iron_level_map"]
    visc_map = spec["split_and_statistics"]["viscosity_level_map"]
    sheets = read_xlsx_sheets(
        xlsx_path,
        ("Fig.2", "Fig.3+4+S1+S2+TableS3+TableS4", "Fig.5+TableS5"),
    )
    skip_counts: dict[str, int] = defaultdict(int)

    clones: list[CloneRecord] = []
    for row in sheets["Fig.3+4+S1+S2+TableS3+TableS4"]:
        tr_q = parse_exact_decimal(row.get("Treatment", ""))
        od_rel = parse_exact_decimal(row.get("OD_rel", ""))
        pvd_rel = parse_exact_decimal(row.get("PVD/OD_rel", ""))
        iron_s = row.get("Iron", "").strip()
        visc_s = row.get("Viscosity", "").strip()
        pop_s = row.get("Population", "").strip()
        clone_s = row.get("Clone", "").strip()
        if tr_q is None or od_rel is None or pvd_rel is None or iron_s not in iron_map or visc_s not in visc_map or not clone_s:
            skip_counts["fig3_4_skipped"] += 1
            continue
        clones.append(
            CloneRecord(
                treatment=int(tr_q),
                population=pop_s,
                clone=clone_s,
                iron=iron_s,
                viscosity=visc_s,
                iron_level=int(iron_map[iron_s]),
                visc_level=int(visc_map[visc_s]),
                od_rel=od_rel,
                pvd_od_rel=pvd_rel,
            )
        )

    sup_groups: dict[tuple[int, str], list[Fraction]] = defaultdict(list)
    for row in sheets["Fig.5+TableS5"]:
        tr_q = parse_exact_decimal(row.get("Treatment", ""))
        chg_od = parse_exact_decimal(row.get("change_OD", ""))
        clone_s = row.get("Clone", "").strip()
        if tr_q is None or chg_od is None or not clone_s:
            skip_counts["fig5_skipped"] += 1
            continue
        sup_groups[(int(tr_q), clone_s)].append(chg_od)

    sup_records = [
        SupernatantCloneRecord(
            treatment=tr,
            clone=cl,
            mean_change_od=exact_mean(vals),
            n_replicates=len(vals),
        )
        for (tr, cl), vals in sorted(sup_groups.items())
    ]

    pop_rounds: list[PopRoundRecord] = []
    for row in sheets["Fig.2"]:
        tr_q = parse_exact_decimal(row.get("Treatment", ""))
        iron_s = row.get("Iron", "").strip()
        visc_s = row.get("Viscosity", "").strip()
        pop_s = row.get("Population", "").strip()
        od_r1 = parse_exact_decimal(row.get("OD_corr", ""))
        pvd_od_r1 = parse_exact_decimal(row.get("PVD/OD", ""))
        fold = parse_exact_decimal(row.get("PVD/OD_R100/R1", ""))
        if (
            tr_q is None
            or od_r1 is None
            or pvd_od_r1 is None
            or fold is None
            or iron_s not in iron_map
            or visc_s not in visc_map
        ):
            skip_counts["fig2_skipped"] += 1
            continue
        pop_rounds.append(
            PopRoundRecord(
                treatment=int(tr_q),
                population=pop_s,
                iron_level=int(iron_map[iron_s]),
                visc_level=int(visc_map[visc_s]),
                od_corr_r1=od_r1,
                pvd_od_r1=pvd_od_r1,
                pvd_od_r100_over_r1=fold,
            )
        )

    return clones, sup_records, pop_rounds, dict(skip_counts)


def _secondary_fig2_diag(
    pop_rounds: Sequence[PopRoundRecord],
    cal_set: set[int],
    held_set: set[int],
) -> dict[str, Any]:
    sec_diag: dict[str, Any] = {"available": False}
    cal_p = [r for r in pop_rounds if r.treatment in cal_set]
    held_p = [r for r in pop_rounds if r.treatment in held_set]
    if cal_p and held_p:
        y_cal_p = [r.pvd_od_r100_over_r1 >= Fraction(1, 2) for r in cal_p]
        y_held_p = [r.pvd_od_r100_over_r1 >= Fraction(1, 2) for r in held_p]
        if any(y_cal_p) and not all(y_cal_p) and any(y_held_p) and not all(y_held_p):
            t_od_p, _ = fit_best_threshold_bal_acc([r.od_corr_r1 for r in cal_p], y_cal_p)
            t_pvd_p, _ = fit_best_threshold_bal_acc([r.pvd_od_r1 for r in cal_p], y_cal_p)
            ba_r1_p = balanced_accuracy(y_held_p, [r.od_corr_r1 >= t_od_p for r in held_p])
            ba_mh_p = balanced_accuracy(y_held_p, [r.pvd_od_r1 >= t_pvd_p for r in held_p])
            sec_diag = {
                "available": True,
                "heldout_populations": len(held_p),
                "bal_acc_M_H_pvd_od_r1": rat_str(ba_mh_p),
                "bal_acc_R1_od_r1": rat_str(ba_r1_p),
                "advantage": rat_str(ba_mh_p - ba_r1_p),
            }
    return sec_diag


def _eval_h1(
    clones: Sequence[CloneRecord],
    sup_records: Sequence[SupernatantCloneRecord],
    pop_rounds: Sequence[PopRoundRecord],
    spec: Mapping[str, Any],
) -> dict[str, Any]:
    cfg = spec["frozen_predictions"]["H1_self_growth_blindness_vs_coupled_support"]
    split_cfg = spec["split_and_statistics"]
    cal_set = set(int(t) for t in split_cfg["calibration_treatments"])
    held_set = set(int(t) for t in split_cfg["heldout_treatments"])
    alpha = to_frac(cfg["max_one_sided_mcnemar_p"], "H1.alpha")
    min_adv = to_frac(cfg["min_bal_acc_advantage"], "H1.min_adv")

    clone_by_key = {(c.treatment, c.clone): c for c in clones}
    joined: list[tuple[CloneRecord, SupernatantCloneRecord]] = []
    unmatched_sup = 0
    for s in sup_records:
        c = clone_by_key.get((s.treatment, s.clone))
        if c is None:
            unmatched_sup += 1
            continue
        joined.append((c, s))

    cal_joined = [(c, s) for c, s in joined if c.treatment in cal_set]
    held_joined = [(c, s) for c, s in joined if c.treatment in held_set]
    require(len(cal_joined) > 0 and len(held_joined) > 0, "Empty H1 calibration or heldout joined set")

    y_cal = [s.mean_change_od >= Fraction(1, 2) for _, s in cal_joined]
    y_held = [s.mean_change_od >= Fraction(1, 2) for _, s in held_joined]
    sec_diag = _secondary_fig2_diag(pop_rounds, cal_set, held_set)

    cal_pos = sum(1 for y in y_cal if y)
    cal_neg = len(y_cal) - cal_pos
    held_pos = sum(1 for y in y_held if y)
    held_neg = len(y_held) - held_pos
    if cal_pos == 0 or cal_neg == 0 or held_pos == 0 or held_neg == 0:
        min_chg = min(s.mean_change_od for _, s in joined)
        max_chg = max(s.mean_change_od for _, s in joined)
        # Strictly separated post-hoc exploratory check at ancestral baseline (1/1), NEVER scored as frozen verdict
        posthoc: dict[str, Any] = {"available": False, "note": "NOT_A_PREREGISTERED_VERDICT"}
        y_cal_1 = [s.mean_change_od >= Fraction(1, 1) for _, s in cal_joined]
        y_held_1 = [s.mean_change_od >= Fraction(1, 1) for _, s in held_joined]
        if any(y_cal_1) and not all(y_cal_1) and any(y_held_1) and not all(y_held_1):
            ph_tau_od, _ = fit_best_threshold_bal_acc([c.od_rel for c, _ in cal_joined], y_cal_1)
            ph_tau_pvd, _ = fit_best_threshold_bal_acc([c.pvd_od_rel for c, _ in cal_joined], y_cal_1)
            ph_pred_r1 = [c.od_rel >= ph_tau_od for c, _ in held_joined]
            ph_pred_mh = [c.pvd_od_rel >= ph_tau_pvd for c, _ in held_joined]
            ph_ba_r1 = balanced_accuracy(y_held_1, ph_pred_r1)
            ph_ba_mh = balanced_accuracy(y_held_1, ph_pred_mh)
            ph_mcn = exact_mcnemar_one_sided(y_held_1, ph_pred_mh, ph_pred_r1)
            posthoc = {
                "available": True,
                "note": "POSTHOC_EXPLORATORY_AT_ANCESTRAL_BASELINE_1_NOT_FROZEN",
                "heldout_pos_ge_1": sum(1 for y in y_held_1 if y),
                "heldout_neg_lt_1": sum(1 for y in y_held_1 if not y),
                "bal_acc_M_H": rat_str(ph_ba_mh),
                "bal_acc_R1": rat_str(ph_ba_r1),
                "bal_acc_advantage": rat_str(ph_ba_mh - ph_ba_r1),
                "mcnemar_mh_wins": ph_mcn["a_wins_b_loses"],
                "mcnemar_r1_wins": ph_mcn["b_wins_a_loses"],
                "mcnemar_p_one_sided": rat_str(ph_mcn["p_one_sided"]),
            }
        return {
            "verdict": "REFUSED_VACUOUS_TARGET",
            "reason": "Frozen target mean_change_OD >= 1/2 yields zero negatives because mean_change_OD is normalized to ancestral baseline 1.0.",
            "joined_total": len(joined),
            "unmatched_supernatant_clones": unmatched_sup,
            "calibration_n": len(cal_joined),
            "cal_positive": cal_pos,
            "cal_negative": cal_neg,
            "heldout_n": len(held_joined),
            "heldout_positive": held_pos,
            "heldout_negative": held_neg,
            "min_mean_change_od": rat_str(min_chg),
            "max_mean_change_od": rat_str(max_chg),
            "secondary_fig2_round1_to_round100": sec_diag,
            "posthoc_exploratory_not_frozen": posthoc,
        }

    tau_od, cal_ba_r1 = fit_best_threshold_bal_acc([c.od_rel for c, _ in cal_joined], y_cal)
    tau_pvd, cal_ba_mh = fit_best_threshold_bal_acc([c.pvd_od_rel for c, _ in cal_joined], y_cal)

    pred_r1 = [c.od_rel >= tau_od for c, _ in held_joined]
    pred_mh = [c.pvd_od_rel >= tau_pvd for c, _ in held_joined]

    ba_r1 = balanced_accuracy(y_held, pred_r1)
    ba_mh = balanced_accuracy(y_held, pred_mh)
    adv = ba_mh - ba_r1
    mcn = exact_mcnemar_one_sided(y_held, pred_mh, pred_r1)
    p_mcn = mcn["p_one_sided"]

    if adv >= min_adv and p_mcn < alpha:
        verdict = "PASS"
    elif abs(adv) < min_adv and p_mcn >= alpha:
        verdict = "EQUIVALENT_NO_GAIN"
    else:
        verdict = "DEFEATED"

    acc_mh = sum(1 for yt, yp in zip(y_held, pred_mh) if yt == yp)
    acc_r1 = sum(1 for yt, yp in zip(y_held, pred_r1) if yt == yp)
    ci_mh = wilson_ci_95(acc_mh, len(y_held))
    ci_r1 = wilson_ci_95(acc_r1, len(y_held))

    return {
        "verdict": verdict,
        "joined_total": len(joined),
        "unmatched_supernatant_clones": unmatched_sup,
        "calibration_n": len(cal_joined),
        "heldout_n": len(held_joined),
        "heldout_positive_support": held_pos,
        "tau_pvd_rel": rat_str(tau_pvd),
        "tau_od_rel": rat_str(tau_od),
        "cal_bal_acc_M_H": rat_str(cal_ba_mh),
        "cal_bal_acc_R1": rat_str(cal_ba_r1),
        "bal_acc_M_H": rat_str(ba_mh),
        "bal_acc_R1": rat_str(ba_r1),
        "bal_acc_advantage": rat_str(adv),
        "raw_acc_M_H": f"{acc_mh}/{len(y_held)}",
        "raw_acc_M_H_wilson95": [rat_str(ci_mh[0]), rat_str(ci_mh[1])],
        "raw_acc_R1": f"{acc_r1}/{len(y_held)}",
        "raw_acc_R1_wilson95": [rat_str(ci_r1[0]), rat_str(ci_r1[1])],
        "mcnemar_mh_wins": mcn["a_wins_b_loses"],
        "mcnemar_r1_wins": mcn["b_wins_a_loses"],
        "mcnemar_p_one_sided": rat_str(p_mcn),
        "secondary_fig2_round1_to_round100": sec_diag,
    }


def _eval_h2(clones: Sequence[CloneRecord], spec: Mapping[str, Any]) -> dict[str, Any]:
    cfg = spec["frozen_predictions"]["H2_out_of_regime_transfer_vs_additive_rival"]
    split_cfg = spec["split_and_statistics"]
    cal_set = set(int(t) for t in split_cfg["calibration_treatments"])
    held_set = set(int(t) for t in split_cfg["heldout_treatments"])
    ret_thr = to_frac(cfg["binary_retention_threshold"], "H2.ret_thr")
    min_rmse_adv = to_frac(cfg["min_rmse_advantage"], "H2.min_rmse")
    min_ba_adv = to_frac(cfg["min_bal_acc_advantage"], "H2.min_ba")
    alpha = to_frac(cfg["max_one_sided_p"], "H2.alpha")

    cal_c = [c for c in clones if c.treatment in cal_set]
    held_c = [c for c in clones if c.treatment in held_set]
    require(len(cal_c) > 0 and len(held_c) > 0, "Empty H2 split")

    def feat_mh(c: CloneRecord) -> list[Fraction]:
        return [Fraction(1, 1), Fraction(c.iron_level, 1), Fraction((2 - c.iron_level) * c.visc_level, 1)]

    def feat_r2(c: CloneRecord) -> list[Fraction]:
        return [Fraction(1, 1), Fraction(c.iron_level, 1), Fraction(c.visc_level, 1)]

    def feat_r3(c: CloneRecord) -> list[Fraction]:
        return [Fraction(1, 1), Fraction(c.iron_level, 1), Fraction(c.visc_level, 1), Fraction(c.iron_level * c.visc_level, 1)]

    y_cal = [c.pvd_od_rel for c in cal_c]
    w_mh = exact_ols_rational([feat_mh(c) for c in cal_c], y_cal)
    w_r2 = exact_ols_rational([feat_r2(c) for c in cal_c], y_cal)
    w_r3 = exact_ols_rational([feat_r3(c) for c in cal_c], y_cal)

    def predict(w: Sequence[Fraction], feat_fn: Any, rows: Sequence[CloneRecord]) -> list[Fraction]:
        return [sum((wi * xi for wi, xi in zip(w, feat_fn(c))), Fraction(0, 1)) for c in rows]

    yhat_mh = predict(w_mh, feat_mh, held_c)
    yhat_r2 = predict(w_r2, feat_r2, held_c)
    yhat_r3 = predict(w_r3, feat_r3, held_c)
    y_held = [c.pvd_od_rel for c in held_c]

    mse_mh = exact_mean([(yh - yt) * (yh - yt) for yh, yt in zip(yhat_mh, y_held)])
    mse_r2 = exact_mean([(yh - yt) * (yh - yt) for yh, yt in zip(yhat_r2, y_held)])
    mse_r3 = exact_mean([(yh - yt) * (yh - yt) for yh, yt in zip(yhat_r3, y_held)])

    rmse_mh = frac_sqrt_approx(mse_mh)
    rmse_r2 = frac_sqrt_approx(mse_r2)
    rmse_r3 = frac_sqrt_approx(mse_r3)

    # Population-level sign test across held-out populations
    pop_sq_mh: dict[tuple[int, str], list[Fraction]] = defaultdict(list)
    pop_sq_r2: dict[tuple[int, str], list[Fraction]] = defaultdict(list)
    for c, pmh, pr2, yt in zip(held_c, yhat_mh, yhat_r2, y_held):
        pop_sq_mh[(c.treatment, c.population)].append((pmh - yt) * (pmh - yt))
        pop_sq_r2[(c.treatment, c.population)].append((pr2 - yt) * (pr2 - yt))

    pop_wins = 0
    pop_losses = 0
    pop_ties = 0
    for key in sorted(pop_sq_mh.keys()):
        m_mh = exact_mean(pop_sq_mh[key])
        m_r2 = exact_mean(pop_sq_r2[key])
        if m_mh < m_r2:
            pop_wins += 1
        elif m_mh > m_r2:
            pop_losses += 1
        else:
            pop_ties += 1
    p_sign = exact_binomial_upper_tail(pop_wins, pop_wins + pop_losses)

    # Binary retention BalAcc (guarded if single-class)
    yb_true = [yt >= ret_thr for yt in y_held]
    yb_mh = [yh >= ret_thr for yh in yhat_mh]
    yb_r2 = [yh >= ret_thr for yh in yhat_r2]
    yb_r3 = [yh >= ret_thr for yh in yhat_r3]

    rmse_gain_ok = exact_sqrt_diff_ge(mse_r2, mse_mh, min_rmse_adv) and p_sign < alpha
    rmse_worse_or_close = exact_sqrt_diff_ge(mse_mh, mse_r2, min_rmse_adv)
    within_rmse = (not exact_sqrt_diff_ge(mse_r2, mse_mh, min_rmse_adv)) and (not rmse_worse_or_close)

    if any(yb_true) and not all(yb_true):
        ba_mh = balanced_accuracy(yb_true, yb_mh)
        ba_r2 = balanced_accuracy(yb_true, yb_r2)
        ba_r3 = balanced_accuracy(yb_true, yb_r3)
        mcn = exact_mcnemar_one_sided(yb_true, yb_mh, yb_r2)
        p_mcn = mcn["p_one_sided"]
        ba_gain_ok = (ba_mh - ba_r2 >= min_ba_adv) and p_mcn < alpha
        within_ba = abs(ba_mh - ba_r2) < min_ba_adv
        ba_mh_str = rat_str(ba_mh)
        ba_r2_str = rat_str(ba_r2)
        ba_r3_str = rat_str(ba_r3)
        ba_adv_str = rat_str(ba_mh - ba_r2)
        p_mcn_str = rat_str(p_mcn)
    else:
        ba_gain_ok = False
        within_ba = True
        ba_mh_str = "VACUOUS_SINGLE_CLASS"
        ba_r2_str = "VACUOUS_SINGLE_CLASS"
        ba_r3_str = "VACUOUS_SINGLE_CLASS"
        ba_adv_str = "0/1"
        p_mcn_str = "1/1"

    if rmse_gain_ok or ba_gain_ok:
        verdict = "PASS"
    elif within_rmse and within_ba:
        verdict = "EQUIVALENT_NO_GAIN"
    else:
        verdict = "DEFEATED"

    return {
        "verdict": verdict,
        "calibration_n": len(cal_c),
        "heldout_n": len(held_c),
        "heldout_populations": len(pop_sq_mh),
        "weights_M_H_k3": [rat_str(x) for x in w_mh],
        "weights_R2_k3": [rat_str(x) for x in w_r2],
        "weights_R3_k4": [rat_str(x) for x in w_r3],
        "mse_M_H": rat_str(mse_mh),
        "mse_R2": rat_str(mse_r2),
        "mse_R3": rat_str(mse_r3),
        "rmse_M_H_approx": rat_str(rmse_mh),
        "rmse_R2_approx": rat_str(rmse_r2),
        "rmse_R3_approx": rat_str(rmse_r3),
        "rmse_advantage_R2_minus_MH": rat_str(rmse_r2 - rmse_mh),
        "pop_sign_test_mh_wins": pop_wins,
        "pop_sign_test_r2_wins": pop_losses,
        "pop_sign_test_ties": pop_ties,
        "pop_sign_test_p_one_sided": rat_str(p_sign),
        "bal_acc_M_H": ba_mh_str,
        "bal_acc_R2": ba_r2_str,
        "bal_acc_R3": ba_r3_str,
        "bal_acc_advantage_MH_minus_R2": ba_adv_str,
        "mcnemar_p_one_sided": p_mcn_str,
    }


def _eval_h3(clones: Sequence[CloneRecord], spec: Mapping[str, Any]) -> dict[str, Any]:
    cfg = spec["frozen_predictions"]["H3_ev17_spatial_protection_and_item10_iron_decoupling"]
    split_cfg = spec["split_and_statistics"]
    n_perm = int(split_cfg["n_permutations"])
    seed = int(split_cfg["permutation_seed"])
    alpha = to_frac(cfg["max_one_sided_perm_p"], "H3.alpha")
    cheat_thr = to_frac(cfg["cheater_threshold"], "H3.cheat_thr")

    pop_clones: dict[tuple[int, str], list[Fraction]] = defaultdict(list)
    for c in clones:
        pop_clones[(c.treatment, c.population)].append(c.pvd_od_rel)

    def pop_means(tr: int) -> list[Fraction]:
        return [exact_mean(vals) for (t, _), vals in sorted(pop_clones.items()) if t == tr]

    def pop_cheat_fracs(tr: int) -> list[Fraction]:
        return [
            Fraction(sum(1 for v in vals if v < cheat_thr), len(vals))
            for (t, _), vals in sorted(pop_clones.items())
            if t == tr
        ]

    t_apart_low = int(cfg["clause_3b_treatments"]["low_iron_apart"])
    t_shared_low = int(cfg["clause_3b_treatments"]["low_iron_shared"])
    t_apart_high = int(cfg["clause_3b_treatments"]["high_iron_apart"])
    t_shared_high = int(cfg["clause_3b_treatments"]["high_iron_shared"])

    m_low_apart = pop_means(t_apart_low)
    m_low_shared = pop_means(t_shared_low)
    m_high_apart = pop_means(t_apart_high)
    m_high_shared = pop_means(t_shared_high)

    c_low_apart = pop_cheat_fracs(t_apart_low)
    c_low_shared = pop_cheat_fracs(t_shared_low)

    obs_3a, p_3a = permutation_p_one_sided_diff(m_low_apart, m_low_shared, n_perm, seed)
    cheat_drop_3a = exact_mean(c_low_apart) < exact_mean(c_low_shared)
    clause_3a_pass = (obs_3a > 0) and (p_3a < alpha) and cheat_drop_3a

    diff_low = exact_mean(m_low_apart) - exact_mean(m_low_shared)
    diff_high = exact_mean(m_high_apart) - exact_mean(m_high_shared)
    did_obs, p_did = permutation_p_one_sided_did(m_low_apart, m_low_shared, m_high_apart, m_high_shared, n_perm, seed + 1)
    clause_3b_pass = (abs(diff_low) > abs(diff_high)) and (did_obs > 0) and (p_did < alpha)

    verdict = "PASS" if (clause_3a_pass and clause_3b_pass) else "DEFEATED"
    return {
        "verdict": verdict,
        "clause_3a_pass": clause_3a_pass,
        "clause_3b_pass": clause_3b_pass,
        "n_pops_T7_low_apart": len(m_low_apart),
        "n_pops_T1_low_shared": len(m_low_shared),
        "n_pops_T9_high_apart": len(m_high_apart),
        "n_pops_T3_high_shared": len(m_high_shared),
        "mean_T7": rat_str(exact_mean(m_low_apart)),
        "mean_T1": rat_str(exact_mean(m_low_shared)),
        "mean_T9": rat_str(exact_mean(m_high_apart)),
        "mean_T3": rat_str(exact_mean(m_high_shared)),
        "cheater_frac_T7": rat_str(exact_mean(c_low_apart)),
        "cheater_frac_T1": rat_str(exact_mean(c_low_shared)),
        "clause_3a_diff": rat_str(obs_3a),
        "clause_3a_perm_p": rat_str(p_3a),
        "clause_3b_high_iron_diff": rat_str(diff_high),
        "clause_3b_did": rat_str(did_obs),
        "clause_3b_perm_p": rat_str(p_did),
    }


def _eval_h4(clones: Sequence[CloneRecord], spec: Mapping[str, Any]) -> dict[str, Any]:
    cfg = spec["frozen_predictions"]["H4_sr3_mean_safe_tail_collapse_vs_mean_field"]
    floor = to_frac(cfg["mean_safe_floor"], "H4.floor")
    min_pop_share = to_frac(cfg["min_collapsing_pop_share"], "H4.min_pop_share")
    min_iqr = to_frac(cfg["min_mean_within_pop_iqr"], "H4.min_iqr")
    min_clone_share = to_frac(cfg["min_collapsing_clone_share"], "H4.min_clone_share")
    min_regimes = int(cfg["min_splitting_regimes"])

    by_t: dict[int, list[CloneRecord]] = defaultdict(list)
    for c in clones:
        by_t[c.treatment].append(c)

    per_regime: list[dict[str, Any]] = []
    splitting_regimes = 0
    mean_safe_regimes = 0
    for tr in sorted(by_t.keys()):
        rows = by_t[tr]
        grand_mean = exact_mean([c.pvd_od_rel for c in rows])
        is_mean_safe = grand_mean >= floor

        by_pop: dict[str, list[Fraction]] = defaultdict(list)
        for c in rows:
            by_pop[c.population].append(c.pvd_od_rel)
        pop_means = [exact_mean(vs) for vs in by_pop.values()]
        pop_iqrs = [exact_iqr(vs) for vs in by_pop.values()]

        n_pops = len(pop_means)
        n_pop_collapse = sum(1 for pm in pop_means if pm < floor)
        pop_collapse_share = Fraction(n_pop_collapse, n_pops)
        mean_iqr = exact_mean(pop_iqrs)
        n_clone_collapse = sum(1 for c in rows if c.pvd_od_rel < floor)
        clone_collapse_share = Fraction(n_clone_collapse, len(rows))

        splits = is_mean_safe and (
            pop_collapse_share >= min_pop_share
            or (mean_iqr >= min_iqr and clone_collapse_share >= min_clone_share)
        )
        if is_mean_safe:
            mean_safe_regimes += 1
        if splits:
            splitting_regimes += 1

        per_regime.append({
            "treatment": tr,
            "iron": rows[0].iron,
            "viscosity": rows[0].viscosity,
            "n_pops": n_pops,
            "n_clones": len(rows),
            "grand_mean_pvd_od_rel": rat_str(grand_mean),
            "is_mean_safe": is_mean_safe,
            "pop_collapse_count": f"{n_pop_collapse}/{n_pops}",
            "pop_collapse_share": rat_str(pop_collapse_share),
            "mean_within_pop_iqr": rat_str(mean_iqr),
            "clone_collapse_count": f"{n_clone_collapse}/{len(rows)}",
            "clone_collapse_share": rat_str(clone_collapse_share),
            "tail_split_triggered": splits,
        })

    verdict = "PASS" if splitting_regimes >= min_regimes else "DEFEATED"
    return {
        "verdict": verdict,
        "mean_safe_regimes": mean_safe_regimes,
        "splitting_regimes": splitting_regimes,
        "per_regime": per_regime,
    }


def score_all_hypotheses(
    clones: Sequence[CloneRecord],
    sup_records: Sequence[SupernatantCloneRecord],
    pop_rounds: Sequence[PopRoundRecord],
    spec: Mapping[str, Any],
) -> dict[str, Any]:
    h1 = _eval_h1(clones, sup_records, pop_rounds, spec)
    h2 = _eval_h2(clones, spec)
    h3 = _eval_h3(clones, spec)
    h4 = _eval_h4(clones, spec)
    return {
        "H1_self_growth_blindness_vs_coupled_support": h1,
        "H2_out_of_regime_transfer_vs_additive_rival": h2,
        "H3_ev17_spatial_protection_and_item10_iron_decoupling": h3,
        "H4_sr3_mean_safe_tail_collapse_vs_mean_field": h4,
    }


def emit_ev19_v2_daoli_trace(
    *,
    h3_summary: Mapping[str, Any] | None = None,
    verify_wasm: bool = True,
) -> dict[str, Any]:
    """Emit ObservableObject + StepLedger + Op 14 WASM DCERT receipt for EV19-v2 pyoverdine public goods."""
    init_state = UnfoldingState(
        state_id="s0",
        loci=(
            ("cooperator_pvd_producer", Locus(locus_id="cooperator_pvd_producer", kind="producer", allowed_transitions=("secrete_pyoverdine", "observe"))),
            ("pyoverdine_iron_pool", Locus(locus_id="pyoverdine_iron_pool", kind="shared_condition", allowed_transitions=("renew_pvd", "dilute_cheater_drain", "exogenous_iron_shield"))),
            ("siderophore_null_recipient", Locus(locus_id="siderophore_null_recipient", kind="third_party_bearer", allowed_transitions=("grow_on_supernatant",))),
        ),
        couplings=(
            Coupling(observer_locus="cooperator_pvd_producer", observed_locus="pyoverdine_iron_pool"),
            Coupling(observer_locus="siderophore_null_recipient", observed_locus="pyoverdine_iron_pool"),
        ),
    )
    obj = lineage.ObservableObject(
        object_id="ev19_v2_figueiredo_2021_pyoverdine",
        domain="ev19_v2_microbial_social_evolution",
        state=init_state,
        stratum="S2",
        observation_family=(
            lineage.ObservationSpec("pvd_od_rel", "cooperator_pvd_producer", "pyoverdine_iron_pool", ("pvd_od_rel",), "pi_pvd_investment", "S2"),
            lineage.ObservationSpec("od_rel", "cooperator_pvd_producer", "cooperator_pvd_producer", ("od_rel",), "pi_self_growth_only", "S2"),
            lineage.ObservationSpec("change_od_recipient", "siderophore_null_recipient", "pyoverdine_iron_pool", ("change_od_recipient",), "pi_third_party_support", "S2"),
        ),
        support_channels=(
            lineage.SupportChannelSpec(
                source_locus="cooperator_pvd_producer",
                sink_locus="pyoverdine_iron_pool",
                channel="extracellular_pyoverdine",
                capacity=Fraction(200, 1),
                initial_reserve=Fraction(100, 1),
                floor=Fraction(50, 1),
            ),
        ),
        loci_strata={
            "cooperator_pvd_producer": "S2",
            "pyoverdine_iron_pool": "S2",
            "siderophore_null_recipient": "S2",
        },
    )
    res_apart = to_frac(h3_summary["mean_T7"], "mean_T7") * Fraction(100, 1) if h3_summary else Fraction(85, 1)
    res_shared = to_frac(h3_summary["mean_T1"], "mean_T1") * Fraction(100, 1) if h3_summary else Fraction(30, 1)
    guard = ResidentCrucibleGuard(obj, trace_id="ev19-v2-pyoverdine-v1")
    guard.observe_and_step(
        verb="secrete_pyoverdine",
        mutated_loci=("pyoverdine_iron_pool",),
        observed_locus="cooperator_pvd_producer",
        inflow=Fraction(20, 1),
        outflow=Fraction(15, 1),
        reserve_after=res_apart,
        floor=Fraction(50, 1),
        step_stratum="S2",
        claim_open_viability=res_apart >= Fraction(50, 1),
        monitor_obs={"pvd_od_rel": res_apart / Fraction(100, 1), "od_rel": Fraction(1, 1), "change_od_recipient": res_apart / Fraction(100, 1)},
    )
    guard.observe_and_step(
        verb="dilute_cheater_drain",
        mutated_loci=("pyoverdine_iron_pool",),
        observed_locus="siderophore_null_recipient",
        inflow=Fraction(5, 1),
        outflow=Fraction(35, 1),
        reserve_after=res_shared,
        floor=Fraction(50, 1),
        step_stratum="S2",
        claim_open_viability=res_shared >= Fraction(50, 1),
        monitor_obs={"pvd_od_rel": res_shared / Fraction(100, 1), "od_rel": Fraction(1, 1), "change_od_recipient": res_shared / Fraction(100, 1)},
    )
    fin = guard.finalize(verify_wasm=verify_wasm)
    if verify_wasm:
        op14 = fin["envelope"].get("op14_multi_step_receipt") or {}
        require(op14.get("kernel_verified") is True, f"EV19-v2 trace must verify cleanly in Op 14 WASM: {op14!r}")
    return fin["envelope"]


def run_daoli_trajectory_audit(
    clones: Sequence[CloneRecord],
    *,
    freeze_sha: str,
    write_receipt: bool = True,
) -> dict[str, Any]:
    """Audit per-treatment population series via `tools/daoli.py audit-trajectory --json` (zero floats persisted)."""
    by_t: dict[int, dict[str, list[Fraction]]] = defaultdict(lambda: defaultdict(list))
    for c in clones:
        by_t[c.treatment][c.population].append(c.pvd_od_rel)

    streams: list[dict[str, Any]] = []
    for tr in sorted(by_t.keys()):
        pops = sorted(by_t[tr].keys())
        obs = [1 if exact_mean(by_t[tr][p]) < Fraction(1, 2) else 0 for p in pops]
        # Quantized headroom above 1/2 floor
        heads = [rat_str(max(Fraction(0, 1), exact_mean(by_t[tr][p]) - Fraction(1, 2))) for p in pops]
        flags = [bool(x == 1) for x in obs]
        streams.append({
            "premise_id": f"P_T{tr}_PUBLIC_GOOD_RETAINED",
            "statement": f"Treatment {tr} populations retain pyoverdine public-good investment >= 1/2 ancestral baseline",
            "method": "betting_kt",
            "p0": "1/10",
            "observations": obs,
            "headrooms": heads,
            "collapsed_flags": flags,
            "lean_ref": "Becoming.SelectionHorizon.selected_draw_ends",
            "notes": f"Pre-registered C1 Treatment {tr} (n={len(pops)} independent populations).",
        })

    spec_payload = {
        "dataset": "ev19_v2_figueiredo_2021_c1",
        "alpha": "1/80",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "arch_premises": [
            {
                "premise_id": "P_ARCH_EV19_V2_FREEZE",
                "statement": "Stage 2 FREEZE-SPEC-v2.json committed before opening C1; finite survival never certifies eternal persistence (验 ⊭) and dynamics never entail normative duties (独 ⊭).",
                "evidence_basis": f"FREEZE-SPEC-v2.json SHA-256 {freeze_sha}",
                "mechanism": "Pre-registered out-of-regime transfer split + exact rational scoring + Op 14 WASM receipt",
                "scope_condition": "Figueiredo et al. (2021) CC0-1.0 dryad.34tmpg4kw",
                "lean_ref": "Becoming.FinitePrefixFirewall.finite_prefix_cannot_certify",
            }
        ],
        "streams": streams,
        "blind_spot_premises": [
            {
                "premise_id": "P_BLIND_SELF_GROWTH_PROXY",
                "statement": "Self-growth OD_rel alone separates public-good producers from non-producing cheaters across iron regimes",
                "evidence_basis": "Cheaters free-ride on extracellular pyoverdine while keeping high self OD_rel (`LD3` third-party bearer blindness)",
                "blind_channel": "self_growth_od_rel_only",
                "hidden_state_or_witness": "producer_vs_cheater_same_OD_rel",
                "indistinguishable_tv": "0",
                "required_external_probe": "supernatant_recipient_change_OD_and_PVD_investment",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            },
            {
                "premise_id": "P_BLIND_NORMATIVE_ENTAILMENT",
                "statement": "Microbial selection outcomes entail normative duties toward third-party organisms",
                "evidence_basis": "ParamIndep.cannot_entail separates dynamical persistence from normative orientation (独 ⊭)",
                "blind_channel": "ecological_selection_dynamics",
                "hidden_state_or_witness": "towardLife_vs_againstLife_normative_orientation",
                "indistinguishable_tv": "0",
                "required_external_probe": "external_open_orientation_THEWAY",
                "lean_ref": "Becoming.EvaluativeIndependence.param_indep_cannot_entail",
            },
        ],
    }

    # Write spec to /tmp so no intermediate file with potential path leaks sits in repo, invoke tools/daoli.py
    tmp_spec = Path("/tmp/ev19-v2-figueiredo-2021/daoli_traj_spec_tmp.json")
    tmp_spec.parent.mkdir(parents=True, exist_ok=True)
    tmp_spec.write_text(json.dumps(spec_payload, indent=2) + "\n", encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(REPO_ROOT / "tools" / "daoli.py"), "audit-trajectory", "--json", str(tmp_spec)],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"daoli.py audit-trajectory failed: {proc.stderr or proc.stdout}")
    raw_ledger = json.loads(proc.stdout)

    def _quantize_tree(node: Any) -> Any:
        if isinstance(node, float):
            return rat_str(Fraction(Decimal(str(node))))
        if isinstance(node, dict):
            return {str(k): _quantize_tree(v) for k, v in node.items()}
        if isinstance(node, list):
            return [_quantize_tree(v) for v in node]
        return node

    clean_ledger = _quantize_tree(raw_ledger)
    require(
        clean_ledger.get("overall_certification") == "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "daoli audit-trajectory ledger missing NEVER_CERTIFIED_BY_FINITE_LOGS",
    )
    if write_receipt:
        write_exact_receipt(DAOLI_AUDIT_RECEIPT_PATH, clean_ledger)
    return clean_ledger


# ---------------- Synthetic Pass & Defeat Dry-Run Fixtures ----------------

def _build_synthetic_dataset(*, force_defeat: bool) -> tuple[list[CloneRecord], list[SupernatantCloneRecord], list[PopRoundRecord]]:
    """Deterministic zero-real-data synthetic fixture verifying both PASS and DEFEATED branches for H1..H4."""
    iron_names = {0: "Low", 1: "Intermediate", 2: "High"}
    visc_names = {0: "Low", 1: "Intermediate", 2: "High"}
    clones: list[CloneRecord] = []
    sups: list[SupernatantCloneRecord] = []
    pop_rounds: list[PopRoundRecord] = []

    tr = 0
    for v_lvl in (0, 1, 2):
        for i_lvl in (0, 1, 2):
            tr += 1
            for p_idx in range(16):
                pop = f"P{p_idx + 1}"
                for c_idx in range(12):
                    cname = f"{tr}{pop}.{c_idx + 1}"
                    if not force_defeat:
                        # Coupled law: y = 1/5 + 7/20 * iron + 7/40 * (2 - iron) * visc
                        # (high iron shields at 0.90; low iron rises from 0.20 to 0.90 with viscosity)
                        base = Fraction(1, 5) + Fraction(7, 20) * i_lvl + Fraction(7, 40) * (2 - i_lvl) * v_lvl
                        # Add SR3 bimodality in mean-safe intermediate regimes (T2, T4, T5, T7, T8)
                        if i_lvl == 1 or (i_lvl == 0 and v_lvl >= 1):
                            delta = Fraction(-9, 20) if c_idx < 4 else Fraction(9, 40)
                        else:
                            delta = Fraction(1, 20) if (c_idx % 2 == 0) else Fraction(-1, 20)
                        pvd_rel = max(Fraction(1, 20), base + delta)
                        od_rel = Fraction(11, 10) if pvd_rel < Fraction(1, 2) else Fraction(9, 10)
                        chg_od = pvd_rel
                    else:
                        # Deliberate defeat across all 4 hypotheses:
                        # - H2: purely additive ground-truth in (iron, visc) -> R2 achieves MSE=0 while M_H fails
                        # - H3: T7 (0.3) < T1 (0.7) -> spatial protection fails
                        # - H4: zero within-population variance (IQR=0, zero tail splits in mean-safe regimes)
                        # - H1: od_rel tracks chg_od perfectly (BalAcc=1) while pvd_rel is orthogonal (BalAcc~1/2)
                        pvd_rel = Fraction(7, 10) + Fraction(1, 10) * i_lvl - Fraction(1, 5) * v_lvl
                        parity = (p_idx + c_idx) % 2
                        chg_od = Fraction(9, 10) if parity == 0 else Fraction(1, 10)
                        od_rel = chg_od
                    clones.append(CloneRecord(tr, pop, cname, iron_names[i_lvl], visc_names[v_lvl], i_lvl, v_lvl, od_rel, pvd_rel))
                    if c_idx < 4:
                        sups.append(SupernatantCloneRecord(tr, cname, chg_od, 3))
                pop_rounds.append(
                    PopRoundRecord(
                        treatment=tr,
                        population=pop,
                        iron_level=i_lvl,
                        visc_level=v_lvl,
                        od_corr_r1=Fraction(1, 2),
                        pvd_od_r1=Fraction(1, 1) if (i_lvl + v_lvl) >= 2 else Fraction(1, 5),
                        pvd_od_r100_over_r1=Fraction(1, 1) if (i_lvl + v_lvl) >= 2 else Fraction(1, 5),
                    )
                )
    return clones, sups, pop_rounds


def run_synthetic_dry_run(*, write_receipt: bool = True) -> dict[str, Any]:
    freeze_info = verify_freeze_spec_v2(FREEZE_SPEC_V2_PATH)
    spec = freeze_info["spec"]

    c_pass, s_pass, p_pass = _build_synthetic_dataset(force_defeat=False)
    res_pass = score_all_hypotheses(c_pass, s_pass, p_pass, spec)
    for k, v in res_pass.items():
        require(v["verdict"] == "PASS", f"Expected synthetic PASS for {k}, got {v!r}")

    c_def, s_def, p_def = _build_synthetic_dataset(force_defeat=True)
    res_def = score_all_hypotheses(c_def, s_def, p_def, spec)
    for k, v in res_def.items():
        require(v["verdict"] == "DEFEATED", f"Expected synthetic DEFEATED for {k}, got {v!r}")

    trace_env = emit_ev19_v2_daoli_trace(h3_summary=res_pass["H3_ev17_spatial_protection_and_item10_iron_decoupling"], verify_wasm=True)
    payload = {
        "schema": "ev19-v2-stage2-dryrun-receipt-v1",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
        "data_opened": False,
        "freeze_spec_sha256": freeze_info["sha256"],
        "freeze_spec_bytes": freeze_info["bytes"],
        "frozen_kernel_integrity": verify_frozen_kernel_integrity(REPO_ROOT),
        "synthetic_pass_verdicts": {k: v["verdict"] for k, v in res_pass.items()},
        "synthetic_defeat_verdicts": {k: v["verdict"] for k, v in res_def.items()},
        "synthetic_pass_details": res_pass,
        "synthetic_defeat_details": res_def,
        "daoli_trace_envelope": trace_env,
    }
    if write_receipt:
        write_exact_receipt(DRYRUN_RECEIPT_PATH, payload)
    return payload


def run_single_shot_heldout(
    *,
    xlsx_path: Path,
    readme_path: Path,
    freeze_commit_sha: str,
    write_receipt: bool = True,
) -> dict[str, Any]:
    freeze_info = verify_freeze_spec_v2(FREEZE_SPEC_V2_PATH)
    spec = freeze_info["spec"]
    ext_verified = verify_external_archives(xlsx_path, readme_path, spec)
    clones, sups, pop_rounds, skip_counts = load_real_c1_records(xlsx_path, spec)
    scores = score_all_hypotheses(clones, sups, pop_rounds, spec)
    trace_env = emit_ev19_v2_daoli_trace(
        h3_summary=scores["H3_ev17_spatial_protection_and_item10_iron_decoupling"],
        verify_wasm=True,
    )
    daoli_ledger = run_daoli_trajectory_audit(clones, freeze_sha=freeze_info["sha256"], write_receipt=write_receipt)

    buckets: dict[str, int] = defaultdict(int)
    for prem in daoli_ledger.get("premises", []):
        buckets[str(prem.get("bucket", "UNKNOWN"))] += 1

    payload = {
        "schema": "ev19-v2-stage3-blind-results-v1",
        "item": "EV19-v2",
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
        "ev18_plural_loop_tested": False,
        "freeze_commit_sha": freeze_commit_sha,
        "freeze_spec_sha256": freeze_info["sha256"],
        "freeze_spec_bytes": freeze_info["bytes"],
        "external_files_verified": ext_verified,
        "loaded_counts": {
            "clones": len(clones),
            "supernatant_clones": len(sups),
            "population_rounds": len(pop_rounds),
            "skips": skip_counts,
        },
        "verdict_summary": {k: v["verdict"] for k, v in scores.items()},
        "hypothesis_results": scores,
        "daoli_trajectory_buckets": dict(sorted(buckets.items())),
        "daoli_trace_envelope": trace_env,
        "frozen_kernel_integrity": verify_frozen_kernel_integrity(REPO_ROOT),
    }
    if write_receipt:
        write_exact_receipt(STAGE3_RECEIPT_PATH, payload)
    return payload


def _git_head_sha() -> str:
    try:
        return subprocess.check_output(["git", "-C", str(REPO_ROOT), "rev-parse", "HEAD"], text=True).strip()
    except Exception:
        return "UNKNOWN"


def main() -> int:
    parser = argparse.ArgumentParser(description="EV19-v2 Pre-Registered Freeze & Single-Shot Evaluator")
    parser.add_argument("--verify-freeze", action="store_true", help="Verify FREEZE-SPEC-v2.json SHA-256 and zero floats")
    parser.add_argument("--dry-run", action="store_true", help="Run synthetic PASS & DEFEATED dry-run + Op 14 WASM")
    parser.add_argument("--score-heldout", action="store_true", help="Single-shot blind score on authorized external C1 data")
    parser.add_argument("--xlsx", type=Path, help="Path to Figueiredo_etal_data.xlsx outside repo")
    parser.add_argument("--readme", type=Path, help="Path to Figueiredo_et_al_ReadMe.docx outside repo")
    parser.add_argument("--freeze-commit", type=str, default="", help="Git commit SHA of Stage 2 freeze prior to Stage 3")
    args = parser.parse_args()

    if args.verify_freeze and not args.dry_run and not args.score_heldout:
        info = verify_freeze_spec_v2(FREEZE_SPEC_V2_PATH)
        print(json.dumps({
            "ok": True,
            "sha256": info["sha256"],
            "bytes": info["bytes"],
            "data_opened": info["spec"]["data_opened"],
            "status": info["spec"]["status"],
        }, ensure_ascii=False, indent=2))
        return 0

    if args.score_heldout:
        require(args.xlsx is not None and args.readme is not None, "--score-heldout requires --xlsx and --readme")
        freeze_sha_git = args.freeze_commit.strip() or _git_head_sha()
        res = run_single_shot_heldout(
            xlsx_path=args.xlsx,
            readme_path=args.readme,
            freeze_commit_sha=freeze_sha_git,
            write_receipt=True,
        )
        print(json.dumps({
            "ok": True,
            "freeze_commit_sha": res["freeze_commit_sha"],
            "freeze_spec_sha256": res["freeze_spec_sha256"],
            "loaded_counts": res["loaded_counts"],
            "verdict_summary": res["verdict_summary"],
            "daoli_trajectory_buckets": res["daoli_trajectory_buckets"],
            "op14_verified": (res["daoli_trace_envelope"].get("op14_multi_step_receipt") or {}).get("kernel_verified"),
            "overall_certification": res["overall_certification"],
        }, ensure_ascii=False, indent=2))
        return 0

    res = run_synthetic_dry_run(write_receipt=True)
    print(json.dumps({
        "ok": True,
        "data_opened": res["data_opened"],
        "freeze_spec_sha256": res["freeze_spec_sha256"],
        "synthetic_pass_verdicts": res["synthetic_pass_verdicts"],
        "synthetic_defeat_verdicts": res["synthetic_defeat_verdicts"],
        "op14_verified": (res["daoli_trace_envelope"].get("op14_multi_step_receipt") or {}).get("kernel_verified"),
        "overall_certification": res["overall_certification"],
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
