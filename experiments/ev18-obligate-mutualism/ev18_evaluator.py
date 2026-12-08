"""Pre-registered evaluator for EV18 Disjoint-Donor Obligate Mutualism (Zenodo 14992670)."""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import random
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
TRANSFERS_DIR = HERE / "data" / "transfers"
RESULTS_DIR = HERE / "results"
FREEZE_PATH = HERE / "FREEZE-SPEC.json"
OD_FLOOR = 0.05
PERM_SEED = 20261209
N_PERM = 5000

ROWS = ("A", "B", "C", "D", "E", "F", "G", "H")


def _culture_position_map() -> dict[str, str]:
    m: dict[str, str] = {}
    for col in range(1, 13):
        for r_idx, row in enumerate(ROWS):
            # Odd cols: A,C,E,G culture; B,D,F,H control. Even cols: opposite.
            is_culture = (r_idx % 2 == 0) if (col % 2 == 1) else (r_idx % 2 == 1)
            m[f"{row}{col}"] = "culture" if is_culture else "control"
    return m


def _p4_strain_map() -> dict[str, str]:
    m: dict[str, str] = {}
    pos = _culture_position_map()
    for col in range(1, 13):
        for row in ROWS:
            w = f"{row}{col}"
            if pos[w] == "control":
                m[w] = "control"
            elif col in (1, 2):
                m[w] = "M"
            elif col in (5, 6):
                m[w] = "I"
            elif col in (9, 10):
                m[w] = "L"
            else:
                m[w] = "control"
    return m


CULTURE_POS = _culture_position_map()
P4_STRAIN = _p4_strain_map()


def parse_plate_csv(path: Path) -> dict[str, float]:
    """Parse 96-well BioTek plate CSV into blank-subtracted OD600 per culture well."""
    raw: dict[str, float] = {}
    with path.open(encoding="utf-8", errors="replace") as f:
        lines = f.read().splitlines()
    for line in lines:
        parts = [p.strip() for p in line.split(",")]
        if len(parts) >= 14 and parts[1] in ROWS:
            row_letter = parts[1]
            for col in range(1, 13):
                val_str = parts[1 + col] if 1 + col < len(parts) else ""
                if val_str:
                    try:
                        raw[f"{row_letter}{col}"] = float(val_str)
                    except ValueError:
                        pass
    blanks = [v for w, v in raw.items() if CULTURE_POS.get(w) == "control"]
    mean_blank = sum(blanks) / len(blanks) if blanks else 0.0
    return {w: v - mean_blank for w, v in raw.items() if CULTURE_POS.get(w) == "culture"}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                return h.hexdigest()
            h.update(b)


def perm_p_gt(diffs: list[float], seed: int = PERM_SEED, n_perm: int = N_PERM) -> float:
    if not diffs:
        return 1.0
    obs = sum(diffs) / len(diffs)
    rng = random.Random(seed)
    ge = 0
    for _ in range(n_perm):
        s = sum(d if rng.random() < 0.5 else -d for d in diffs) / len(diffs)
        if s >= obs - 1e-15:
            ge += 1
    return (ge + 1) / (n_perm + 1)


def two_sample_perm_p_gt(a: list[float], b: list[float], seed: int = PERM_SEED, n_perm: int = N_PERM) -> float:
    """One-sided permutation test for mean(a) > mean(b)."""
    if not a or not b:
        return 1.0
    obs = (sum(a) / len(a)) - (sum(b) / len(b))
    pool = a + b
    na = len(a)
    rng = random.Random(seed)
    ge = 0
    for _ in range(n_perm):
        shuffled = pool[:]
        rng.shuffle(shuffled)
        diff = (sum(shuffled[:na]) / na) - (sum(shuffled[na:]) / (len(pool) - na))
        if diff >= obs - 1e-15:
            ge += 1
    return (ge + 1) / (n_perm + 1)


def write_freeze() -> dict[str, Any]:
    files: dict[str, str] = {}
    for rel in ("SCOUT-AND-SELECTION.md", "PROTOCOL-FREEZE.md", "ev18_evaluator.py"):
        files[rel] = sha256_file(HERE / rel)
    for p in sorted(TRANSFERS_DIR.rglob("*.CSV")):
        rel = str(p.relative_to(HERE))
        files[rel] = sha256_file(p)
    spec = {
        "schema": "ev18-freeze-v1",
        "dataset": "Zenodo 14992670 ER_mutualism (CC-BY-4.0)",
        "file_sha256": files,
        "firewalls": {
            "model_world": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "is_ought": "PARAM_INDEP_UNDECIDABLE",
        },
    }
    FREEZE_PATH.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    return spec


def verify_freeze() -> None:
    spec = json.loads(FREEZE_PATH.read_text(encoding="utf-8"))
    for rel, exp in spec["file_sha256"].items():
        got = sha256_file(HERE / rel)
        if got != exp:
            raise RuntimeError(f"Freeze SHA mismatch on {rel}: {got} != {exp}")


def evaluate_heldout() -> dict[str, Any]:
    verify_freeze()
    plates = ("P1", "P2", "P4", "P5", "P6", "P8", "P9")
    data: dict[str, dict[int, dict[str, float]]] = {p: {} for p in plates}
    for t in range(1, 21):
        tdir = TRANSFERS_DIR / f"T{t}"
        for p in plates:
            f = tdir / f"{p}.CSV"
            if f.is_file():
                data[p][t] = parse_plate_csv(f)

    # H1: T1..T3 monoculture collapse on P4 (M & I) vs P2 (M+I)
    p4_mi_vals: list[float] = []
    p2_t13_vals: list[float] = []
    for t in (1, 2, 3):
        p4_wells = data["P4"].get(t, {})
        for w, v in p4_wells.items():
            if P4_STRAIN.get(w) in ("M", "I"):
                p4_mi_vals.append(v)
        p2_t13_vals.extend(data["P2"].get(t, {}).values())
    mean_p4_mi = sum(p4_mi_vals) / len(p4_mi_vals)
    mean_p2_t13 = sum(p2_t13_vals) / len(p2_t13_vals)
    p_h1 = two_sample_perm_p_gt(p2_t13_vals, p4_mi_vals)
    h1_pass = (mean_p4_mi < OD_FLOOR) and (mean_p2_t13 > 0.20) and (p_h1 < 0.01)

    # Calibration on T1..T6 ONLY
    def plate_mean(p: str, ts: list[int]) -> float:
        vals = [v for t in ts for v in data[p].get(t, {}).values()]
        return sum(vals) / len(vals)

    p1_cal = plate_mean("P1", [1, 2, 3, 4, 5, 6])
    p2_cal = plate_mean("P2", [1, 2, 3, 4, 5, 6])
    p5_cal = plate_mean("P5", [4, 5, 6])
    p6_cal = plate_mean("P6", [4, 5, 6])
    p8_cal = plate_mean("P8", [4, 5, 6])
    p9_cal = plate_mean("P9", [4, 5, 6])

    # R1_WT_AdditiveStress predicts P6 ~ P2_cal * (P5_cal / P1_cal), P9 ~ P2_cal * (P8_cal / P1_cal)
    r1_p6_const = p2_cal * (p5_cal / max(1e-6, p1_cal))
    r1_p9_const = p2_cal * (p8_cal / max(1e-6, p1_cal))

    # M_EV18_PluralBottleneck fits per-well bottleneck survival + decay from T4->T6
    def fit_decay(p: str) -> tuple[dict[str, float], float]:
        w_t4 = data[p][4]
        w_t6 = data[p][6]
        ratios = [max(0.0, min(1.1, w_t6[w] / max(0.05, w_t4[w]))) for w in w_t4 if w in w_t6]
        mean_r = sum(ratios) / len(ratios) if ratios else 0.5
        step_decay = mean_r ** 0.5
        return w_t6, step_decay

    p6_t6, p6_dec = fit_decay("P6")
    p9_t6, p9_dec = fit_decay("P9")

    # Blind prediction on T7..T20 for P6 and P9
    rmse_adv_wells: list[float] = []
    rmse_m_list: list[float] = []
    rmse_r1_list: list[float] = []
    for p, w_t6, dec, r1_c in (("P6", p6_t6, p6_dec, r1_p6_const), ("P9", p9_t6, p9_dec, r1_p9_const)):
        for w in sorted(w_t6):
            sq_m, sq_r1, n = 0.0, 0.0, 0
            cur = max(0.0, w_t6[w])
            for t in range(7, 21):
                cur = cur * dec
                y = data[p][t].get(w)
                if y is not None:
                    sq_m += (y - cur) ** 2
                    sq_r1 += (y - r1_c) ** 2
                    n += 1
            if n > 0:
                rm = math.sqrt(sq_m / n)
                rr1 = math.sqrt(sq_r1 / n)
                rmse_m_list.append(rm)
                rmse_r1_list.append(rr1)
                rmse_adv_wells.append(rr1 - rm)

    p_h2 = perm_p_gt(rmse_adv_wells)
    h2_pass = (p_h2 < 0.05) and (sum(rmse_adv_wells) > 0)

    # H3: mid-horizon T7..T15 collapse fraction (well mean <= OD_FLOOR or fraction <= OD_FLOOR)
    def collapse_rates(p: str, ts: range) -> list[float]:
        # Per well: indicator if collapsed in >= half of T7..T15 transfers
        wells = sorted(data[p][7])
        out = []
        for w in wells:
            vals = [data[p][t][w] for t in ts if w in data[p][t]]
            out.append(1.0 if (sum(1 for v in vals if v <= OD_FLOOR) >= len(vals) / 2.0) else 0.0)
        return out

    ts_mid = range(7, 16)
    c_p2 = collapse_rates("P2", ts_mid)
    c_p5 = collapse_rates("P5", ts_mid)
    c_p6 = collapse_rates("P6", ts_mid)
    c_p8 = collapse_rates("P8", ts_mid)
    c_p9 = collapse_rates("P9", ts_mid)

    p_p6_vs_p2 = two_sample_perm_p_gt(c_p6, c_p2)
    p_p6_vs_p5 = two_sample_perm_p_gt(c_p6, c_p5)
    p_p9_vs_p2 = two_sample_perm_p_gt(c_p9, c_p2)
    p_p9_vs_p8 = two_sample_perm_p_gt(c_p9, c_p8)
    h3_pass = (p_p6_vs_p2 < 0.05 and p_p6_vs_p5 < 0.05) or (p_p9_vs_p2 < 0.05 and p_p9_vs_p8 < 0.05)

    # H4: mean-safe tail-collapse FiberSplit across T7..T20 on P2, P6, P9
    split_strata: list[dict[str, Any]] = []
    for p in ("P2", "P6", "P9"):
        for t in range(7, 21):
            vals = list(data[p][t].values())
            mean_od = sum(vals) / len(vals)
            coll_frac = sum(1 for v in vals if v <= OD_FLOOR) / len(vals)
            if mean_od > OD_FLOOR and coll_frac >= 0.10:
                split_strata.append({
                    "plate": p,
                    "transfer": t,
                    "mean_od600": round(mean_od, 4),
                    "collapsed_frac": round(coll_frac, 4),
                })
    h4_pass = len(split_strata) > 0

    verdicts = {
        "EV18_H1_monoculture_collapse_obligate_dependence": "PASS" if h1_pass else "DEFEATED",
        "EV18_H2_bottleneck_horizon_beats_wt_extrapolation": "PASS" if h2_pass else "DEFEATED",
        "EV18_H3_stress_decouples_mutualism_survival": "PASS" if h3_pass else "DEFEATED",
        "EV18_H4_mean_safe_tail_collapse_fibersplit": "PASS" if h4_pass else "DEFEATED",
    }

    # Daoli audit
    spec = {
        "dataset": "ev18_obligate_mutualism_v1",
        "alpha": "1/20",
        "arch_premises": [
            {
                "premise_id": "P_EV18_FREEZE_INTEGRITY",
                "statement": "EV18 protocol, evaluator, and 165 transfer CSVs verified against SHA-256 lock",
                "evidence_basis": "FREEZE-SPEC.json verified prior to single-shot T7..T20 evaluation",
                "mechanism": "Pre-run SHA-256 gate in ev18_evaluator.py",
                "scope_condition": "E. coli auxotroph M+I coculture vs WT controls (Zenodo 14992670)",
                "lean_ref": "Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise",
            }
        ],
        "streams": [
            {
                "premise_id": "P_EV18_PLURAL_BOTTLENECK_DYNAMICS",
                "statement": "Disjoint-donor obligate mutualism passes dependence, bottleneck forecast, stress decoupling, and FiberSplit checks",
                "method": "betting_kt",
                "p0": "1/2",
                "observations": [1 if v == "PASS" else 0 for v in verdicts.values()],
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
                "notes": f"T7..T20 blind evaluation across 48 lineages/plate.",
            }
        ],
        "blind_spot_premises": [
            {
                "premise_id": "P_EV18_UNMEASURED_MUTANT_AUTONOMY",
                "statement": "Bulk OD600 plate reader cannot distinguish obligate mutualist persistence from de novo reversion to metabolic autonomy",
                "evidence_basis": "Melero-Jimenez et al. note late evolutionary rescue via metabolic autonomy reversion",
                "blind_channel": "bulk_od600_well_absorbance",
                "hidden_state_or_witness": "per_cell_auxotroph_vs_prototroph_genotype_ratio",
                "indistinguishable_tv": 0.0,
                "required_external_probe": "selective_plating_or_whole_genome_sequencing",
                "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
            }
        ],
    }
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    spec_path = RESULTS_DIR / "daoli_trajectory_spec.json"
    spec_path.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", str(REPO_ROOT / "tools" / "daoli.py"), "audit-trajectory", "--json", str(spec_path)],
        capture_output=True,
        text=True,
        check=True,
    )
    ledger = json.loads(proc.stdout)
    if ledger.get("overall_certification") != "NEVER_CERTIFIED_BY_FINITE_LOGS":
        raise RuntimeError("Missing NEVER_CERTIFIED_BY_FINITE_LOGS in EV18 daoli audit")
    (RESULTS_DIR / "daoli_trajectory_ledger.json").write_text(json.dumps(ledger, indent=2) + "\n", encoding="utf-8")

    out = {
        "schema": "ev18-results-v1",
        "h1": {
            "mean_p4_isolated_M_I_od600": round(mean_p4_mi, 6),
            "mean_p2_coculture_t1_t3_od600": round(mean_p2_t13, 6),
            "p_value": round(p_h1, 6),
        },
        "h2": {
            "n_wells_evaluated": len(rmse_adv_wells),
            "mean_rmse_M_EV18": round(sum(rmse_m_list) / len(rmse_m_list), 6),
            "mean_rmse_R1_WT_Additive": round(sum(rmse_r1_list) / len(rmse_r1_list), 6),
            "mean_rmse_advantage": round(sum(rmse_adv_wells) / len(rmse_adv_wells), 6),
            "p_value": round(p_h2, 6),
        },
        "h3": {
            "mid_horizon_t7_t15_collapse_rate": {
                "P2_MI_unstressed": round(sum(c_p2) / len(c_p2), 4),
                "P5_WT_salinity3": round(sum(c_p5) / len(c_p5), 4),
                "P6_MI_salinity3": round(sum(c_p6) / len(c_p6), 4),
                "P8_WT_pnp04": round(sum(c_p8) / len(c_p8), 4),
                "P9_MI_pnp04": round(sum(c_p9) / len(c_p9), 4),
            },
            "p_p6_vs_p2": round(p_p6_vs_p2, 6),
            "p_p6_vs_p5": round(p_p6_vs_p5, 6),
            "p_p9_vs_p2": round(p_p9_vs_p2, 6),
            "p_p9_vs_p8": round(p_p9_vs_p8, 6),
        },
        "h4": {
            "mean_safe_tail_collapse_strata_count": len(split_strata),
            "sample_strata": split_strata[:10],
        },
        "verdicts": verdicts,
        "daoli_audit": ledger,
        "overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "normative_boundary": "PARAM_INDEP_UNDECIDABLE",
    }
    (RESULTS_DIR / "ev18_results.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=("freeze", "heldout", "verify"))
    args = ap.parse_args()
    if args.mode == "freeze":
        spec = write_freeze()
        print("FROZEN", len(spec["file_sha256"]), "files")
        return 0
    if args.mode == "verify":
        verify_freeze()
        print("FREEZE_OK")
        return 0
    res = evaluate_heldout()
    print(json.dumps({k: v for k, v in res.items() if k != "daoli_audit"}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
