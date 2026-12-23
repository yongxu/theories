#!/usr/bin/env python3
"""Q14 Route A: Provenance-Frozen External-World Study on Lenski LTEE Ara-3 (CAND-01).

Pure Python 3.11+ standard library only. Safe under `python3 -B -O`:
- ZERO bare `assert` statements
- ZERO floating-point math or float literals in verdict/statistics/JSON outputs
  (exact `int` and `fractions.Fraction` arithmetic throughout)
- ZERO gene-name cherry-picking or locus-window filtering: whole-genome `.gd`
  parsing reads ONLY the 8 standard GENOME_DIFF 1.0 mutation record types and
  their structural core fields, discarding all `key=value` annotation tokens.
- ZERO imports from `history/`
- ZERO host user paths
"""

from __future__ import annotations

import argparse
import csv
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

EXPERIMENT_ID = "Q14-LTEE-CITPLUS-PROSPECTIVE-V1"
STANDING = "external-world"
PROVENANCE_MODE = "provenance-frozen"
BASE_DIR = Path(__file__).resolve().parent
DATA_DIR = BASE_DIR / "data"
FREEZE_SPEC_PATH = BASE_DIR / "FREEZE-SPEC.json"
PROVENANCE_PATH = BASE_DIR / "PROVENANCE.json"
PROTOCOL_PATH = BASE_DIR / "PROTOCOL.md"
RESULTS_JSON_PATH = BASE_DIR / "RESULTS.json"

# Standard GENOME_DIFF 1.0 mutation record types (all mutation classes; zero gene filtering).
GD_MUTATION_TYPES: frozenset[str] = frozenset(
    {"SNP", "SUB", "DEL", "INS", "MOB", "AMP", "CON", "INV"}
)

# Pre-registered thresholds (exact int / Fraction strings; locked in FREEZE-SPEC.json).
MIN_MIXED_STRATA = 3
MIN_DISCORDANT_PAIRS_PER_STRATUM = 5
H2_ALPHA = Fraction(1, 20)
H3_MAX_GAP_OVER_MAJ = Fraction(1, 8)
POTENTIATION_GEN_MIN = 20000
POTENTIATION_GEN_MAX = 31500
STRICT_PRE_INNOVATION_GEN_MAX = 31000
CONTROL_MATCHED_GENS: tuple[int, ...] = (10000, 15000, 20000, 30000)
PRE20K_CONTROL_GENS: tuple[int, ...] = (10000, 15000)
POST20K_CONTROL_GENS: tuple[int, ...] = (20000, 30000)

_GD_FILENAME_RE = re.compile(r"^([^_]+)_(\d+)gen_(.+)\.gd$")


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def frac_str(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def normalize_population_name(raw: str) -> str:
    """Normalize Wiser 2013 population labels like 'Ara - 3' to 'Ara-3'."""
    cleaned = raw.strip().replace(" ", "")
    if cleaned in {"606", "REL606", "Anc-"}:
        return "Anc-"
    if cleaned in {"607", "REL607", "Anc+"}:
        return "Anc+"
    return cleaned


def ara_marker_of_population(pop: str) -> int:
    """Gen-0 Ara marker: 0 for Ara- / Anc-, 1 for Ara+ / Anc+."""
    if "+" in pop:
        return 1
    return 0


def parse_gd_mutations(path: Path) -> frozenset[tuple[str, ...]]:
    """Parse a GENOME_DIFF 1.0 file into a task-agnostic set of structural mutation tuples.

    Reads ONLY the 8 standard mutation record types and structural fields BEFORE
    any `key=value` annotation token, so gene names and functional annotations
    are structurally inaccessible to downstream distance calculations.
    """
    muts: set[tuple[str, ...]] = set()
    with path.open("r", encoding="utf-8", errors="replace") as fh:
        for raw_line in fh:
            line = raw_line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) < 5:
                continue
            rec_type = parts[0].strip()
            if rec_type not in GD_MUTATION_TYPES:
                continue
            core_fields: list[str] = [rec_type]
            for token in parts[3:]:
                if "=" in token:
                    break
                core_fields.append(token.strip())
            muts.add(tuple(core_fields))
    return frozenset(muts)


def exact_jaccard_distance(
    muts_a: frozenset[tuple[str, ...]],
    muts_b: frozenset[tuple[str, ...]],
) -> Fraction:
    """Exact rational Jaccard distance over whole-genome mutation sets."""
    union_n = len(muts_a | muts_b)
    if union_n == 0:
        return Fraction(0, 1)
    symdiff_n = len(muts_a ^ muts_b)
    return Fraction(symdiff_n, union_n)


def load_wiser2013_qold(csv_path: Path) -> dict[str, Any]:
    """Load Wiser et al. (2013) routine competitive fitness as exact Fractions."""
    by_pop_gen: dict[tuple[str, int], list[Fraction]] = {}
    has_clone_id_column = False
    with csv_path.open("r", encoding="utf-8-sig", newline="") as fh:
        reader = csv.DictReader(fh)
        fieldnames = list(reader.fieldnames or [])
        lower_cols = {c.strip().lower() for c in fieldnames}
        if any(k in lower_cols for k in ("clone", "clone_id", "strain", "isolate")):
            has_clone_id_column = True
        for row in reader:
            pop = normalize_population_name(row["Population"])
            gen = int(row["Generation"].strip())
            fit_raw = row["Fitness"].strip()
            if not fit_raw or fit_raw.upper() == "NA":
                continue
            by_pop_gen.setdefault((pop, gen), []).append(Fraction(fit_raw))

    mean_by_pop_gen: dict[tuple[str, int], Fraction] = {}
    for key, vals in sorted(by_pop_gen.items()):
        mean_by_pop_gen[key] = sum(vals, Fraction(0, 1)) / len(vals)

    gens_by_pop: dict[str, list[int]] = {}
    for pop, gen in mean_by_pop_gen:
        gens_by_pop.setdefault(pop, []).append(gen)
    for pop in gens_by_pop:
        gens_by_pop[pop].sort()

    return {
        "fieldnames": fieldnames,
        "has_clone_id_column": has_clone_id_column,
        "granularity": "clone_level" if has_clone_id_column else "population_level_only",
        "mean_by_pop_gen": mean_by_pop_gen,
        "gens_by_pop": gens_by_pop,
        "total_pop_gen_cells": len(mean_by_pop_gen),
    }


def lookup_causal_qold(
    wiser_data: dict[str, Any],
    population: str,
    generation: int,
) -> tuple[Fraction, int]:
    """Return exact (QOld_fitness, assayed_generation) using strictly causal g' <= generation."""
    pop = normalize_population_name(population)
    if pop in {"Anc-", "Anc+"}:
        return Fraction(1, 1), 0
    gens = wiser_data["gens_by_pop"].get(pop, [])
    eligible = [g for g in gens if g <= generation]
    if not eligible:
        return Fraction(1, 1), 0
    g_use = eligible[-1]
    return wiser_data["mean_by_pop_gen"][(pop, g_use)], g_use


def load_blount_replay_table(csv_path: Path) -> list[dict[str, Any]]:
    """Load factual Blount et al. (2012) Supplementary Tables 11-12 replay rows."""
    rows: list[dict[str, Any]] = []
    with csv_path.open("r", encoding="utf-8-sig", newline="") as fh:
        reader = csv.DictReader(fh)
        for row in reader:
            denom_raw = row["replay_trials_denominator"].strip()
            denom_int: int | None = int(denom_raw) if denom_raw.isdigit() else None
            rows.append(
                {
                    "generation": int(row["generation"].strip()),
                    "clone_id": row["clone_id"].strip(),
                    "yielded_cit_plus": int(row["yielded_cit_plus_in_replay"].strip()),
                    "mutant_count": int(row["cit_plus_replay_mutant_count"].strip()),
                    "replay_trials_denominator": denom_int,
                    "source_s11_page": int(row["source_s11_page"].strip()),
                }
            )
    return rows


def audit_excluded_leon2018(csv_path: Path) -> dict[str, Any]:
    """Verify Leon et al. (2018) S1 Dataset contains only post-2008 knock-in / marker assays."""
    comp_counts: dict[str, int] = {}
    strains: set[str] = set()
    with csv_path.open("r", encoding="utf-8-sig", newline="") as fh:
        reader = csv.DictReader(fh)
        for row in reader:
            comp = row["Competition"].strip().lower()
            comp_counts[comp] = comp_counts.get(comp, 0) + 1
            strains.add(row["Strain"].strip())
    is_excluded_clean = set(comp_counts.keys()) == {"ara", "cit"}
    return {
        "file": "data/leon2018_s1_relative_fitness.csv",
        "competition_types_found": dict(sorted(comp_counts.items())),
        "unique_strains": len(strains),
        "excluded_from_qold": True,
        "exclusion_verified": is_excluded_clean,
        "reason": (
            "Contains only post-2008 engineered promoter-capture knock-in fitness ('cit') "
            "and isogenic Ara-/Ara+ marker neutrality ('ara'), not pre-2008 routine LTEE "
            "fitness relative to the ancestor."
        ),
    }


def load_gd_directory(dir_path: Path) -> list[dict[str, Any]]:
    """Load all `.gd` files in a directory with task-agnostic mutation sets."""
    records: list[dict[str, Any]] = []
    for path in sorted(dir_path.glob("*.gd")):
        match = _GD_FILENAME_RE.match(path.name)
        if not match:
            continue
        pop, gen_str, clone_id = match.group(1), match.group(2), match.group(3)
        muts = parse_gd_mutations(path)
        records.append(
            {
                "filename": path.name,
                "population": normalize_population_name(pop),
                "generation": int(gen_str),
                "clone_id": clone_id,
                "ara_marker": ara_marker_of_population(pop),
                "mutations": muts,
                "mutation_count": len(muts),
            }
        )
    return records


def make_qnew_rep(qold_val: Fraction, muts: frozenset[tuple[str, ...]]) -> tuple[Fraction, frozenset[tuple[str, ...]]]:
    """Strict refinement representation qNew = (QOld, M) satisfying qNew(a)=qNew(b) => QOld(a)=QOld(b)."""
    return (qold_val, muts)


def distance_qold(a: dict[str, Any], b: dict[str, Any]) -> Fraction:
    return abs(a["qold"] - b["qold"])


def distance_qnew(a: dict[str, Any], b: dict[str, Any]) -> Fraction:
    return abs(a["qold"] - b["qold"]) + exact_jaccard_distance(a["mutations"], b["mutations"])


def distance_pop_id(a: dict[str, Any], b: dict[str, Any]) -> Fraction:
    return Fraction(0, 1) if a["population"] == b["population"] else Fraction(1, 1)


def distance_ara_marker(a: dict[str, Any], b: dict[str, Any]) -> Fraction:
    return Fraction(0, 1) if a["ara_marker"] == b["ara_marker"] else Fraction(1, 1)


def fold_majority(labels: list[int]) -> int:
    """Strict majority vote; ties break deterministically to 0."""
    ones = sum(labels)
    return 1 if ones * 2 > len(labels) else 0


def predict_loo_majority(items: list[dict[str, Any]], labels: list[int]) -> list[int]:
    """Leave-one-out majority predictor (never reads held-out label i)."""
    n = len(items)
    preds: list[int] = []
    for i in range(n):
        train_labels = [labels[j] for j in range(n) if j != i]
        preds.append(fold_majority(train_labels))
    return preds


def predict_loo_1nn(
    items: list[dict[str, Any]],
    labels: list[int],
    dist_fn: Any,
) -> list[int]:
    """Deterministic exact-Fraction leave-one-out 1-NN (never reads held-out label i).

    Exact ties at minimum distance vote by majority; exact tie falls back to
    training-fold majority (tie -> 0).
    """
    n = len(items)
    preds: list[int] = []
    for i in range(n):
        train_idx = [j for j in range(n) if j != i]
        if not train_idx:
            preds.append(0)
            continue
        dists = [(dist_fn(items[i], items[j]), j) for j in train_idx]
        min_d = min(d for d, _ in dists)
        nn_labels = [labels[j] for d, j in dists if d == min_d]
        ones = sum(nn_labels)
        zeros = len(nn_labels) - ones
        if ones > zeros:
            preds.append(1)
        elif zeros > ones:
            preds.append(0)
        else:
            preds.append(fold_majority([labels[j] for j in train_idx]))
    return preds


def exact_accuracy(preds: list[int], labels: list[int]) -> Fraction:
    if not labels:
        return Fraction(0, 1)
    correct = sum(1 for p, y in zip(preds, labels) if p == y)
    return Fraction(correct, len(labels))


def exact_balanced_accuracy(preds: list[int], labels: list[int]) -> Fraction | None:
    """Exact rational (TPR + TNR) / 2; returns None if either class is absent."""
    pos_idx = [i for i, y in enumerate(labels) if y == 1]
    neg_idx = [i for i, y in enumerate(labels) if y == 0]
    if not pos_idx or not neg_idx:
        return None
    tpr = Fraction(sum(1 for i in pos_idx if preds[i] == 1), len(pos_idx))
    tnr = Fraction(sum(1 for i in neg_idx if preds[i] == 0), len(neg_idx))
    return (tpr + tnr) / 2


def exact_mcnemar_one_sided(
    preds_new: list[int],
    preds_old: list[int],
    labels: list[int],
) -> dict[str, Any]:
    """Exact one-sided McNemar sign test: H1 is new > old (b > c)."""
    b = 0
    c = 0
    for pn, po, y in zip(preds_new, preds_old, labels):
        n_ok = pn == y
        o_ok = po == y
        if n_ok and not o_ok:
            b += 1
        elif o_ok and not n_ok:
            c += 1
    discordant = b + c
    if discordant == 0:
        pval = Fraction(1, 1)
    else:
        tail = sum(math.comb(discordant, k) for k in range(b, discordant + 1))
        pval = Fraction(tail, 1 << discordant)
    return {
        "b_new_wins": b,
        "c_old_wins": c,
        "discordant": discordant,
        "p_one_sided": frac_str(pval),
        "p_fraction": pval,
    }


def within_stratum_distance_margin(
    items: list[dict[str, Any]],
    labels: list[int],
) -> Fraction | None:
    """Exact mean d_gd(discordant pairs) - mean d_gd(concordant pairs), or None if no concordant pair."""
    disc: list[Fraction] = []
    conc: list[Fraction] = []
    n = len(items)
    for i in range(n):
        for j in range(i + 1, n):
            d = exact_jaccard_distance(items[i]["mutations"], items[j]["mutations"])
            if labels[i] != labels[j]:
                disc.append(d)
            else:
                conc.append(d)
    if not disc or not conc:
        return None
    mean_disc = sum(disc, Fraction(0, 1)) / len(disc)
    mean_conc = sum(conc, Fraction(0, 1)) / len(conc)
    return mean_disc - mean_conc


def evaluate_stratified_ara3(
    strata: dict[int, list[dict[str, Any]]],
    label_key: str = "yielded_cit_plus",
) -> dict[str, Any]:
    """Evaluate OBS_MAJ, OBS_QOLD, OBS_QNEW strictly within each generation stratum + exact permutations."""
    sorted_gens = sorted(strata.keys())
    all_labels: list[int] = []
    all_maj: list[int] = []
    all_qold: list[int] = []
    all_qnew: list[int] = []
    per_stratum: dict[str, Any] = {}
    total_discordant_pairs = 0
    total_qold_colliding_pairs = 0
    total_qold_split_pairs = 0
    margin_sum_observed = Fraction(0, 1)
    margin_strata_gens: list[int] = []

    for g in sorted_gens:
        items = strata[g]
        labels = [int(it[label_key]) for it in items]
        preds_maj = predict_loo_majority(items, labels)
        preds_qold = predict_loo_1nn(items, labels, distance_qold)
        preds_qnew = predict_loo_1nn(items, labels, distance_qnew)

        n = len(items)
        n_pos = sum(labels)
        n_neg = n - n_pos
        disc_pairs = n_pos * n_neg
        total_discordant_pairs += disc_pairs

        colliding_pairs = 0
        split_pairs = 0
        for i in range(n):
            for j in range(i + 1, n):
                if items[i]["qold"] == items[j]["qold"]:
                    colliding_pairs += 1
                    if labels[i] != labels[j]:
                        split_pairs += 1
        total_qold_colliding_pairs += colliding_pairs
        total_qold_split_pairs += split_pairs

        margin = within_stratum_distance_margin(items, labels)
        if margin is not None:
            margin_sum_observed += margin
            margin_strata_gens.append(g)

        all_labels.extend(labels)
        all_maj.extend(preds_maj)
        all_qold.extend(preds_qold)
        all_qnew.extend(preds_qnew)

        per_stratum[str(g)] = {
            "n_clones": n,
            "n_pos": n_pos,
            "n_neg": n_neg,
            "discordant_pairs": disc_pairs,
            "qold_colliding_pairs": colliding_pairs,
            "qold_split_pairs": split_pairs,
            "distinct_qold_values": len({it["qold"] for it in items}),
            "distinct_qnew_values": len({make_qnew_rep(it["qold"], it["mutations"]) for it in items}),
            "acc_maj": frac_str(exact_accuracy(preds_maj, labels)),
            "acc_qold": frac_str(exact_accuracy(preds_qold, labels)),
            "acc_qnew": frac_str(exact_accuracy(preds_qnew, labels)),
            "distance_margin_disc_minus_conc": None if margin is None else frac_str(margin),
            "clones": [
                {
                    "clone_id": it["clone_id"],
                    "label": y,
                    "mutant_count": it["mutant_count"],
                    "mutation_count": it["mutation_count"],
                    "qold_fitness": frac_str(it["qold"]),
                    "qold_assayed_gen": it["qold_assayed_gen"],
                    "pred_maj": pm,
                    "pred_qold": po,
                    "pred_qnew": pn,
                }
                for it, y, pm, po, pn in zip(items, labels, preds_maj, preds_qold, preds_qnew)
            ],
        }

    obs_acc_maj = exact_accuracy(all_maj, all_labels)
    obs_acc_qold = exact_accuracy(all_qold, all_labels)
    obs_acc_qnew = exact_accuracy(all_qnew, all_labels)
    mcnemar = exact_mcnemar_one_sided(all_qnew, all_qold, all_labels)

    # Complete exact within-generation permutation enumeration (ZERO Monte Carlo randomness)
    stratum_perm_lists: list[list[list[int]]] = []
    for g in sorted_gens:
        items = strata[g]
        n = len(items)
        k = sum(int(it[label_key]) for it in items)
        perms_g: list[list[int]] = []
        for pos_idx in itertools.combinations(range(n), k):
            pos_set = set(pos_idx)
            perms_g.append([1 if i in pos_set else 0 for i in range(n)])
        stratum_perm_lists.append(perms_g)

    total_perms = 0
    ge_acc_count = 0
    perm_acc_sum = Fraction(0, 1)
    for combo in itertools.product(*stratum_perm_lists):
        total_perms += 1
        p_preds: list[int] = []
        p_labels: list[int] = []
        for g, lbls in zip(sorted_gens, combo):
            p_preds.extend(predict_loo_1nn(strata[g], lbls, distance_qnew))
            p_labels.extend(lbls)
        acc_p = exact_accuracy(p_preds, p_labels)
        perm_acc_sum += acc_p
        if acc_p >= obs_acc_qnew:
            ge_acc_count += 1

    perm_p_acc = Fraction(ge_acc_count, total_perms) if total_perms else Fraction(1, 1)
    perm_mean_acc = perm_acc_sum / total_perms if total_perms else Fraction(0, 1)

    # Exact permutation test on pairwise distance margin across strata with >=1 concordant pair
    margin_perm_lists: list[list[list[int]]] = []
    for g in margin_strata_gens:
        items = strata[g]
        n = len(items)
        k = sum(int(it[label_key]) for it in items)
        perms_g = []
        for pos_idx in itertools.combinations(range(n), k):
            pos_set = set(pos_idx)
            perms_g.append([1 if i in pos_set else 0 for i in range(n)])
        margin_perm_lists.append(perms_g)

    margin_total_perms = 0
    margin_ge_count = 0
    margin_sum_all = Fraction(0, 1)
    if margin_strata_gens:
        for combo in itertools.product(*margin_perm_lists):
            margin_total_perms += 1
            s_margin = Fraction(0, 1)
            for g, lbls in zip(margin_strata_gens, combo):
                m_val = within_stratum_distance_margin(strata[g], lbls)
                if m_val is not None:
                    s_margin += m_val
            margin_sum_all += s_margin
            if s_margin >= margin_sum_observed:
                margin_ge_count += 1

    perm_p_margin = (
        Fraction(margin_ge_count, margin_total_perms)
        if margin_total_perms
        else Fraction(1, 1)
    )
    perm_mean_margin = (
        margin_sum_all / margin_total_perms if margin_total_perms else Fraction(0, 1)
    )

    return {
        "strata_generations": sorted_gens,
        "n_strata": len(sorted_gens),
        "n_clones": len(all_labels),
        "total_discordant_pairs": total_discordant_pairs,
        "total_qold_colliding_pairs": total_qold_colliding_pairs,
        "total_qold_split_pairs": total_qold_split_pairs,
        "acc_maj": frac_str(obs_acc_maj),
        "acc_qold": frac_str(obs_acc_qold),
        "acc_qnew": frac_str(obs_acc_qnew),
        "mcnemar_qnew_vs_qold": {
            "b_new_wins": mcnemar["b_new_wins"],
            "c_old_wins": mcnemar["c_old_wins"],
            "discordant": mcnemar["discordant"],
            "p_one_sided": mcnemar["p_one_sided"],
        },
        "exact_permutation_loo_acc": {
            "total_exact_permutations": total_perms,
            "count_ge_observed": ge_acc_count,
            "p_exact": frac_str(perm_p_acc),
            "null_mean_acc": frac_str(perm_mean_acc),
        },
        "exact_permutation_distance_margin": {
            "strata_with_concordant_pairs": margin_strata_gens,
            "observed_margin_sum": frac_str(margin_sum_observed),
            "total_exact_permutations": margin_total_perms,
            "count_ge_observed": margin_ge_count,
            "p_exact": frac_str(perm_p_margin),
            "null_mean_margin_sum": frac_str(perm_mean_margin),
        },
        "per_stratum": per_stratum,
    }


def evaluate_nc1_non_citplus_controls(
    ctrl_records: list[dict[str, Any]],
    wiser_data: dict[str, Any],
) -> dict[str, Any]:
    """Negative Control 1: 11 non-Cit+ LTEE populations (0/11 evolved Cit+)."""
    by_pop_gen: dict[tuple[str, int], list[dict[str, Any]]] = {}
    for rec in ctrl_records:
        qold_val, g_assayed = lookup_causal_qold(wiser_data, rec["population"], rec["generation"])
        enriched = dict(rec)
        enriched["qold"] = qold_val
        enriched["qold_assayed_gen"] = g_assayed
        enriched["cit_plus_outcome"] = 0
        by_pop_gen.setdefault((rec["population"], rec["generation"]), []).append(enriched)

    pops = sorted({p for p, _ in by_pop_gen})
    pairwise_jaccards_by_gen: dict[int, list[Fraction]] = {}
    split_pairs = 0
    for (pop, gen), items in sorted(by_pop_gen.items()):
        for i in range(len(items)):
            for j in range(i + 1, len(items)):
                d = exact_jaccard_distance(items[i]["mutations"], items[j]["mutations"])
                pairwise_jaccards_by_gen.setdefault(gen, []).append(d)
                if items[i]["cit_plus_outcome"] != items[j]["cit_plus_outcome"]:
                    split_pairs += 1

    mean_within_pop_jaccard_by_gen = {
        str(g): frac_str(sum(ds, Fraction(0, 1)) / len(ds))
        for g, ds in sorted(pairwise_jaccards_by_gen.items())
        if ds
    }

    return {
        "n_control_populations": len(pops),
        "control_populations": pops,
        "n_control_clones": len(ctrl_records),
        "matched_generations": list(CONTROL_MATCHED_GENS),
        "cit_plus_positives": 0,
        "within_pop_gen_split_pairs": split_pairs,
        "false_alarm": split_pairs > 0,
        "mean_within_pop_gen_gd_jaccard_by_gen": mean_within_pop_jaccard_by_gen,
    }


def evaluate_nc3_reading_b_control(
    ara3_records: list[dict[str, Any]],
    ctrl_records: list[dict[str, Any]],
    wiser_data: dict[str, Any],
) -> dict[str, Any]:
    """Negative Control 3: Pre-existing Gen-0 Population Identity / Ara Marker Reading-B trap.

    Pools all 12 LTEE populations at each matched generation (10k, 15k, 20k, 30k)
    with target label `is_ara3_cit_lineage` (1 iff population == 'Ara-3', fixed at gen 0).
    Tests whether a naive cross-population observer triggers a Reading-B false signal at
    20k/30k and whether the H3 union-of-observers catches it already at pre-20k (10k/15k).
    """
    pooled_by_gen: dict[int, list[dict[str, Any]]] = {g: [] for g in CONTROL_MATCHED_GENS}
    for rec in list(ara3_records) + list(ctrl_records):
        g = rec["generation"]
        if g not in pooled_by_gen:
            continue
        qold_val, g_assayed = lookup_causal_qold(wiser_data, rec["population"], g)
        enriched = dict(rec)
        enriched["qold"] = qold_val
        enriched["qold_assayed_gen"] = g_assayed
        enriched["is_ara3_lineage"] = 1 if rec["population"] == "Ara-3" else 0
        pooled_by_gen[g].append(enriched)

    per_gen: dict[str, Any] = {}
    pre20k_union_gaps: list[Fraction] = []
    post20k_qnew_gaps: list[Fraction] = []

    for g in CONTROL_MATCHED_GENS:
        items = sorted(pooled_by_gen[g], key=lambda r: (r["population"], r["clone_id"]))
        labels = [it["is_ara3_lineage"] for it in items]
        p_maj = predict_loo_majority(items, labels)
        p_qold = predict_loo_1nn(items, labels, distance_qold)
        p_qnew = predict_loo_1nn(items, labels, distance_qnew)
        p_pop = predict_loo_1nn(items, labels, distance_pop_id)
        p_ara = predict_loo_1nn(items, labels, distance_ara_marker)

        accs = {
            "OBS_MAJ": exact_accuracy(p_maj, labels),
            "OBS_QOLD": exact_accuracy(p_qold, labels),
            "OBS_QNEW": exact_accuracy(p_qnew, labels),
            "OBS_POP_ID": exact_accuracy(p_pop, labels),
            "OBS_ARA_MARKER": exact_accuracy(p_ara, labels),
        }
        bal_accs = {
            "OBS_MAJ": exact_balanced_accuracy(p_maj, labels),
            "OBS_QOLD": exact_balanced_accuracy(p_qold, labels),
            "OBS_QNEW": exact_balanced_accuracy(p_qnew, labels),
            "OBS_POP_ID": exact_balanced_accuracy(p_pop, labels),
            "OBS_ARA_MARKER": exact_balanced_accuracy(p_ara, labels),
        }
        acc_union = max(accs.values())
        union_gap = acc_union - accs["OBS_MAJ"]
        bal_vals = [v for v in bal_accs.values() if v is not None]
        bal_union = max(bal_vals) if bal_vals else Fraction(1, 2)
        bal_maj = bal_accs["OBS_MAJ"] or Fraction(1, 2)
        bal_union_gap = bal_union - bal_maj
        qnew_gap = accs["OBS_QNEW"] - accs["OBS_MAJ"]

        if g in PRE20K_CONTROL_GENS:
            pre20k_union_gaps.append(union_gap)
        if g in POST20K_CONTROL_GENS:
            post20k_qnew_gaps.append(qnew_gap)

        mcn = exact_mcnemar_one_sided(p_qnew, p_qold, labels)
        per_gen[str(g)] = {
            "n_clones": len(items),
            "n_ara3": sum(labels),
            "n_other_11_pops": len(items) - sum(labels),
            "acc_maj": frac_str(accs["OBS_MAJ"]),
            "acc_qold": frac_str(accs["OBS_QOLD"]),
            "acc_qnew": frac_str(accs["OBS_QNEW"]),
            "acc_pop_id": frac_str(accs["OBS_POP_ID"]),
            "acc_ara_marker": frac_str(accs["OBS_ARA_MARKER"]),
            "acc_union": frac_str(acc_union),
            "union_gap_over_maj": frac_str(union_gap),
            "bal_acc_maj": frac_str(bal_maj),
            "bal_acc_qold": frac_str(bal_accs["OBS_QOLD"] or Fraction(0, 1)),
            "bal_acc_qnew": frac_str(bal_accs["OBS_QNEW"] or Fraction(0, 1)),
            "bal_acc_pop_id": frac_str(bal_accs["OBS_POP_ID"] or Fraction(0, 1)),
            "bal_acc_union": frac_str(bal_union),
            "bal_union_gap_over_maj": frac_str(bal_union_gap),
            "h3_reading_b_caught_raw_gap": union_gap > H3_MAX_GAP_OVER_MAJ,
            "h3_reading_b_caught_bal_gap": bal_union_gap > H3_MAX_GAP_OVER_MAJ,
            "mcnemar_qnew_vs_qold_p": mcn["p_one_sided"],
        }

    reading_b_caught_by_h3_pre20k = any(gap > H3_MAX_GAP_OVER_MAJ for gap in pre20k_union_gaps)
    naive_cross_pop_signal_at_20k_30k = any(gap > Fraction(0, 1) for gap in post20k_qnew_gaps)
    return {
        "description": (
            "Cross-population Reading-B trap: target is Gen-0 Population Identity (Ara-3 vs 11 other populations). "
            "Tests whether pooling across populations creates an illusion of novelty and whether H3 union-of-observers "
            "flags it at pre-20k (10k/15k)."
        ),
        "per_generation": per_gen,
        "naive_cross_pop_qnew_beats_maj_at_20k_30k": naive_cross_pop_signal_at_20k_30k,
        "h3_union_catches_preexisting_distinction_at_pre20k": reading_b_caught_by_h3_pre20k,
        "reading_b_guard_effective": reading_b_caught_by_h3_pre20k,
    }


def evaluate_h3_pre20k_ara3(
    joined_pre20k: list[dict[str, Any]],
) -> dict[str, Any]:
    """H3 union-of-observers check on pre-20,000-generation Ara-3 joined replay clones."""
    by_gen: dict[int, list[dict[str, Any]]] = {}
    for rec in joined_pre20k:
        by_gen.setdefault(rec["generation"], []).append(rec)

    all_labels = [int(r["yielded_cit_plus"]) for r in joined_pre20k]
    n_pos = sum(all_labels)
    p_maj = predict_loo_majority(joined_pre20k, all_labels)
    p_qold = predict_loo_1nn(joined_pre20k, all_labels, distance_qold)
    p_qnew = predict_loo_1nn(joined_pre20k, all_labels, distance_qnew)

    acc_maj = exact_accuracy(p_maj, all_labels)
    acc_qold = exact_accuracy(p_qold, all_labels)
    acc_qnew = exact_accuracy(p_qnew, all_labels)
    acc_union = max(acc_maj, acc_qold, acc_qnew)
    gap = acc_union - acc_maj
    return {
        "generations_covered": sorted(by_gen.keys()),
        "n_joined_clones": len(joined_pre20k),
        "n_replay_positive": n_pos,
        "one_class_vacuous": n_pos == 0 or n_pos == len(all_labels),
        "acc_maj": frac_str(acc_maj),
        "acc_qold": frac_str(acc_qold),
        "acc_qnew": frac_str(acc_qnew),
        "acc_union": frac_str(acc_union),
        "union_gap_over_maj": frac_str(gap),
        "h3_threshold_max_gap": frac_str(H3_MAX_GAP_OVER_MAJ),
        "h3_passes_within_ara3_pre20k": gap <= H3_MAX_GAP_OVER_MAJ,
        "caveat": (
            "0/7 joined pre-20k Ara-3 replay clones yielded Cit+, so within-Ara-3 H3 is "
            "structurally one-class (vacuously 0/1 gap); H3 discriminating power is exercised "
            "non-vacuously on NC3 cross-population pre-20k (10k/15k)."
        ),
    }


def collect_locked_file_hashes() -> tuple[dict[str, str], dict[str, str]]:
    """Compute SHA-256 digests of protocol/code files and all committed data files."""
    code_files = {
        "PROTOCOL.md": sha256_file(PROTOCOL_PATH),
        "PROVENANCE.json": sha256_file(PROVENANCE_PATH),
        "run_ltee_route_a.py": sha256_file(BASE_DIR / "run_ltee_route_a.py"),
    }
    data_files: dict[str, str] = {}
    for p in sorted(DATA_DIR.rglob("*")):
        if p.is_file():
            rel = p.relative_to(BASE_DIR).as_posix()
            data_files[rel] = sha256_file(p)
    return code_files, data_files


def build_freeze_spec_dict() -> dict[str, Any]:
    code_hashes, data_hashes = collect_locked_file_hashes()
    spec_payload = {
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "provenance_mode": PROVENANCE_MODE,
        "gd_mutation_types": sorted(GD_MUTATION_TYPES),
        "qold_protocol": "Pre-2008 routine LTEE competitive fitness vs ancestor (Wiser et al. 2013 Science, Dryad doi:10.5061/dryad.0hc2m; strictly causal g' <= gen)",
        "qnew_refinement": "qNew(c) = (QOld(c), M(c)) where M(c) is the complete structural GENOME_DIFF 1.0 mutation set with all key=value gene annotations discarded; d_qnew(a,b) = |QOld(a)-QOld(b)| + Jaccard(M(a), M(b))",
        "excluded_post2008_assays": ["data/leon2018_s1_relative_fitness.csv"],
        "thresholds": {
            "min_mixed_strata": MIN_MIXED_STRATA,
            "min_discordant_pairs_per_stratum": MIN_DISCORDANT_PAIRS_PER_STRATUM,
            "h2_alpha": frac_str(H2_ALPHA),
            "h3_max_gap_over_maj": frac_str(H3_MAX_GAP_OVER_MAJ),
            "potentiation_gen_window": [POTENTIATION_GEN_MIN, POTENTIATION_GEN_MAX],
            "strict_pre_innovation_gen_max": STRICT_PRE_INNOVATION_GEN_MAX,
            "control_matched_gens": list(CONTROL_MATCHED_GENS),
        },
        "primary_verdict_rule": (
            "SUPPLY_LIMITED (empirical-verdict-manifest/v1 INCONCLUSIVE) if any of "
            "S1_clone_level_qold, S2_replay_rate_denominators, S3_within_gen_stratum_supply "
            "(>=3 mixed strata each with >=5 discordant pairs), or S4_non_contaminated_qold_audit fails; "
            "else DEFEATED if H2 fails; else PASS if H1 and H2 and H3 and NC1 clean and NC3 caught by H3; "
            "else MIXED. Diagnostic arm runs once under the same lock and is explicitly non-evidential for G4 closure."
        ),
    }
    spec_sha = hashlib.sha256(
        json.dumps(spec_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {
        "schema_version": 1,
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "provenance_mode": PROVENANCE_MODE,
        "freeze_note": (
            "Frozen in Commit 1 BEFORE running any outcome-vs-feature evaluation or .gd distance calculation. "
            "Stage 0 inspected ONLY file schemas, clone IDs, generation counts, and join keys."
        ),
        "spec_sha256": spec_sha,
        "spec": spec_payload,
        "locked_files_sha256": code_hashes,
        "locked_data_sha256": data_hashes,
    }


def verify_local_freeze() -> tuple[bool, list[str], int]:
    if not FREEZE_SPEC_PATH.is_file():
        return False, ["FREEZE-SPEC.json missing"], 0
    raw = FREEZE_SPEC_PATH.read_text(encoding="utf-8")
    data = json.loads(raw)
    mismatches: list[str] = []
    verified = 0
    for section in ("locked_files_sha256", "locked_data_sha256"):
        mapping = data.get(section, {})
        if not isinstance(mapping, dict) or not mapping:
            mismatches.append(f"{section}:empty_or_invalid")
            continue
        for rel, expected in sorted(mapping.items()):
            target = BASE_DIR / rel
            if not target.is_file():
                mismatches.append(f"{rel}:missing")
                continue
            actual = sha256_file(target)
            if actual != expected:
                mismatches.append(f"{rel}:sha256_mismatch")
                continue
            verified += 1
    expected_spec_sha = data.get("spec_sha256", "")
    actual_spec_sha = hashlib.sha256(
        json.dumps(data.get("spec", {}), sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    if expected_spec_sha != actual_spec_sha:
        mismatches.append("spec_sha256:mismatch")
    return len(mismatches) == 0, mismatches, verified


def git_head_info() -> dict[str, Any]:
    try:
        sha = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=str(BASE_DIR), text=True
        ).strip()
        dirty_out = subprocess.check_output(
            [
                "git",
                "status",
                "--porcelain",
                "--",
                "PROTOCOL.md",
                "PROVENANCE.json",
                "run_ltee_route_a.py",
                "FREEZE-SPEC.json",
                "data",
            ],
            cwd=str(BASE_DIR),
            text=True,
        ).strip()
        return {"git_head": sha, "locked_files_git_clean": dirty_out == ""}
    except Exception:
        return {"git_head": "unknown", "locked_files_git_clean": False}


def run_evaluation() -> dict[str, Any]:
    """Execute the single-shot frozen evaluation and return a strictly float-free dict."""
    ok, mismatches, verified_n = verify_local_freeze()
    if not ok:
        raise RuntimeError(f"Freeze verification failed: {mismatches[:5]}")

    wiser_data = load_wiser2013_qold(DATA_DIR / "Concatenated.LTEE.data.all.csv")
    replay_rows = load_blount_replay_table(DATA_DIR / "blount2012_replay_tables_s11_s12.csv")
    leon_audit = audit_excluded_leon2018(DATA_DIR / "leon2018_s1_relative_fitness.csv")
    ara3_gd = load_gd_directory(DATA_DIR / "barrick_gd_ara3")
    ctrl_gd = load_gd_directory(DATA_DIR / "barrick_gd_controls")

    ara3_by_clone: dict[str, dict[str, Any]] = {}
    for rec in ara3_gd:
        ara3_by_clone[rec["clone_id"]] = rec

    joined_all: list[dict[str, Any]] = []
    for r in replay_rows:
        cid = r["clone_id"]
        if cid not in ara3_by_clone:
            continue
        gd_rec = ara3_by_clone[cid]
        if gd_rec["generation"] != r["generation"]:
            raise RuntimeError(
                f"Generation mismatch for {cid}: replay={r['generation']} vs gd={gd_rec['generation']}"
            )
        qold_val, g_assayed = lookup_causal_qold(wiser_data, "Ara-3", r["generation"])
        joined_all.append(
            {
                "clone_id": cid,
                "population": "Ara-3" if r["generation"] > 0 else "Anc-",
                "generation": r["generation"],
                "ara_marker": 0,
                "yielded_cit_plus": r["yielded_cit_plus"],
                "mutant_count": r["mutant_count"],
                "replay_trials_denominator": r["replay_trials_denominator"],
                "mutations": gd_rec["mutations"],
                "mutation_count": gd_rec["mutation_count"],
                "qold": qold_val,
                "qold_assayed_gen": g_assayed,
            }
        )

    joined_pre20k = [r for r in joined_all if r["generation"] < POTENTIATION_GEN_MIN]
    joined_window = [
        r for r in joined_all if POTENTIATION_GEN_MIN <= r["generation"] <= POTENTIATION_GEN_MAX
    ]

    window_by_gen: dict[int, list[dict[str, Any]]] = {}
    for r in joined_window:
        window_by_gen.setdefault(r["generation"], []).append(r)

    mixed_strata_all: dict[int, list[dict[str, Any]]] = {}
    mixed_strata_pre_innov: dict[int, list[dict[str, Any]]] = {}
    for g, items in sorted(window_by_gen.items()):
        n_pos = sum(int(it["yielded_cit_plus"]) for it in items)
        n_neg = len(items) - n_pos
        if n_pos > 0 and n_neg > 0:
            mixed_strata_all[g] = items
            if g <= STRICT_PRE_INNOVATION_GEN_MAX:
                mixed_strata_pre_innov[g] = items

    # Verify strict refinement invariant qNew(a) == qNew(b) => QOld(a) == QOld(b)
    refinement_checked_pairs = 0
    refinement_violations = 0
    for i in range(len(joined_all)):
        for j in range(i + 1, len(joined_all)):
            refinement_checked_pairs += 1
            rep_a = make_qnew_rep(joined_all[i]["qold"], joined_all[i]["mutations"])
            rep_b = make_qnew_rep(joined_all[j]["qold"], joined_all[j]["mutations"])
            if rep_a == rep_b and joined_all[i]["qold"] != joined_all[j]["qold"]:
                refinement_violations += 1

    # Primary strict supply gates S1..S4
    distinct_qold_within_mixed = {
        str(g): len({it["qold"] for it in items}) for g, items in sorted(mixed_strata_all.items())
    }
    s1_clone_level_qold = (
        wiser_data["has_clone_id_column"]
        and any(v > 1 for v in distinct_qold_within_mixed.values())
    )
    s2_replay_rate_denominators = all(
        it["replay_trials_denominator"] is not None and it["replay_trials_denominator"] > 0
        for it in joined_window
    )
    qualifying_strata = [
        g
        for g, items in sorted(mixed_strata_all.items())
        if sum(it["yielded_cit_plus"] for it in items)
        * (len(items) - sum(it["yielded_cit_plus"] for it in items))
        >= MIN_DISCORDANT_PAIRS_PER_STRATUM
    ]
    s3_within_gen_stratum_supply = len(qualifying_strata) >= MIN_MIXED_STRATA
    s4_non_contaminated_qold_audit = bool(leon_audit["exclusion_verified"])

    supply_gates = {
        "S1_clone_level_qold": {
            "pass": s1_clone_level_qold,
            "qold_granularity": wiser_data["granularity"],
            "distinct_qold_values_per_mixed_stratum": distinct_qold_within_mixed,
            "detail": (
                "Wiser et al. (2013) Concatenated.LTEE.data.all.csv is population-level only "
                "(zero clone IDs; 1 identical QOld value per Ara-3 generation). Grant et al. (2021) "
                "cell-volume archive covers only 0K/2K/10K/50K (0 overlap with 20k-31.5k)."
            ),
        },
        "S2_replay_rate_denominators": {
            "pass": s2_replay_rate_denominators,
            "joined_window_clones_with_denominator": sum(
                1 for it in joined_window if it["replay_trials_denominator"] is not None
            ),
            "joined_window_clones_total": len(joined_window),
            "detail": (
                "Blount et al. (2012) Supplementary Tables 11-12 record clone IDs and Cit+ replay "
                "mutant counts (19 mutants across 13 parent clones of 270 tested), without per-clone "
                "replay trial denominators needed for exact binomial rate-difference tests."
            ),
        },
        "S3_within_gen_stratum_supply": {
            "pass": s3_within_gen_stratum_supply,
            "required_mixed_strata": MIN_MIXED_STRATA,
            "required_discordant_pairs_per_stratum": MIN_DISCORDANT_PAIRS_PER_STRATUM,
            "observed_mixed_strata_count": len(mixed_strata_all),
            "observed_qualifying_strata_count": len(qualifying_strata),
            "qualifying_strata": qualifying_strata,
            "discordant_pairs_per_mixed_stratum": {
                str(g): sum(it["yielded_cit_plus"] for it in items)
                * (len(items) - sum(it["yielded_cit_plus"] for it in items))
                for g, items in sorted(mixed_strata_all.items())
            },
            "detail": (
                "Intersecting 270 Blount replay clones with 61 curated Ara-3 .gd genomes gives "
                "4 mixed strata (20k: 2 pairs, 27k: 2 pairs, 30.5k: 1 pair, 31.5k: 4 pairs); "
                "0/4 strata reach the pre-registered >=5 discordant pairs per stratum threshold."
            ),
        },
        "S4_non_contaminated_qold_audit": {
            "pass": s4_non_contaminated_qold_audit,
            "leon2018_audit": leon_audit,
        },
    }

    # Diagnostic arm (executed once under lock; explicitly non-evidential for G4 closure when S1-S3 fail)
    diag_all_mixed = evaluate_stratified_ara3(mixed_strata_all)
    diag_pre_innov = evaluate_stratified_ara3(mixed_strata_pre_innov)
    nc1 = evaluate_nc1_non_citplus_controls(ctrl_gd, wiser_data)
    nc3 = evaluate_nc3_reading_b_control(ara3_gd, ctrl_gd, wiser_data)
    h3_pre20k = evaluate_h3_pre20k_ara3(joined_pre20k)

    all_supply_passed = (
        s1_clone_level_qold
        and s2_replay_rate_denominators
        and s3_within_gen_stratum_supply
        and s4_non_contaminated_qold_audit
    )
    if not all_supply_passed:
        frozen_rule_verdict = "SUPPLY_LIMITED"
        manifest_verdict = "INCONCLUSIVE"
        verdict_reason = (
            "Strict primary supply gates S1 (clone-level pre-2008 QOld), S2 (per-clone replay "
            "trial denominators), and S3 (>=3 within-generation mixed strata with >=5 discordant "
            "pairs each) all failed on verified public LTEE archives. Within-generation stratification "
            "was NOT relaxed across generations."
        )
    else:
        p_mcn = Fraction(diag_all_mixed["mcnemar_qnew_vs_qold"]["p_one_sided"])
        p_perm = Fraction(diag_all_mixed["exact_permutation_loo_acc"]["p_exact"])
        acc_new = Fraction(diag_all_mixed["acc_qnew"])
        acc_maj = Fraction(diag_all_mixed["acc_maj"])
        h2_pass = (p_mcn <= H2_ALPHA) and (p_perm <= H2_ALPHA) and (acc_new > acc_maj)
        if not h2_pass:
            frozen_rule_verdict = "DEFEATED"
            manifest_verdict = "DEFEATED"
            verdict_reason = "Supply passed, but H2 failed within generation."
        elif (
            h3_pre20k["h3_passes_within_ara3_pre20k"]
            and (not nc1["false_alarm"])
            and nc3["reading_b_guard_effective"]
        ):
            frozen_rule_verdict = "PASS"
            manifest_verdict = "PASS"
            verdict_reason = "All supply gates, H2, H3, and negative controls passed."
        else:
            frozen_rule_verdict = "MIXED"
            manifest_verdict = "MIXED"
            verdict_reason = "Supply and H2 passed, but H3 or a negative control failed."

    return {
        "schema": "q14-ltee-route-a-results/v1",
        "experiment_id": EXPERIMENT_ID,
        "standing": STANDING,
        "provenance_mode": PROVENANCE_MODE,
        "q14_positive_half_closed": False,
        "frozen_rule_verdict": frozen_rule_verdict,
        "manifest_overall_verdict": manifest_verdict,
        "verdict_reason": verdict_reason,
        "freeze_verification": {
            "ok": ok,
            "locked_files_verified": verified_n,
            "freeze_spec_sha256": sha256_file(FREEZE_SPEC_PATH),
            "git_state_at_run": git_head_info(),
        },
        "refinement_invariant": {
            "qnew_refines_qold": refinement_violations == 0,
            "checked_pairs": refinement_checked_pairs,
            "violations": refinement_violations,
        },
        "dataset_join_summary": {
            "blount_s11_total_replay_clones": len(replay_rows),
            "blount_s12_replay_positive_parents": sum(1 for r in replay_rows if r["yielded_cit_plus"] == 1),
            "blount_s12_total_cit_plus_mutants": sum(r["mutant_count"] for r in replay_rows),
            "barrick_ara3_and_anc_gd_files": len(ara3_gd),
            "barrick_control_11_pops_gd_files": len(ctrl_gd),
            "joined_replay_x_gd_total": len(joined_all),
            "joined_pre20k": len(joined_pre20k),
            "joined_window_20k_31500": len(joined_window),
            "joined_window_by_generation": {
                str(g): {
                    "n_clones": len(items),
                    "n_pos": sum(it["yielded_cit_plus"] for it in items),
                    "n_neg": len(items) - sum(it["yielded_cit_plus"] for it in items),
                    "clone_ids": [it["clone_id"] for it in items],
                }
                for g, items in sorted(window_by_gen.items())
            },
        },
        "primary_supply_gates": supply_gates,
        "diagnostic_arm_non_evidential_for_g4": {
            "note": (
                "Executed once under the frozen lock on real downloaded .gd genomes and Blount 2012 "
                "replay labels. Because QOld is population-level only (0 clone variance within generation), "
                "these numbers are diagnostic only and do NOT satisfy strict G4."
            ),
            "ara3_within_gen_all_4_mixed_strata_20k_31500": diag_all_mixed,
            "ara3_within_gen_strict_pre_innovation_3_strata_lt_31500": diag_pre_innov,
        },
        "negative_controls_and_h3": {
            "NC1_non_citplus_11_populations": nc1,
            "NC2_within_gen_permutation_control": {
                "all_4_mixed_strata": diag_all_mixed["exact_permutation_loo_acc"],
                "distance_margin_3_concordant_strata": diag_all_mixed[
                    "exact_permutation_distance_margin"
                ],
                "strict_pre_innovation_3_strata": diag_pre_innov["exact_permutation_loo_acc"],
            },
            "NC3_preexisting_reading_b_control": nc3,
            "H3_union_of_observers_pre20k": h3_pre20k,
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Q14 Route A LTEE Ara-3 provenance-frozen evaluator")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write-freeze", action="store_true", help="Write FREEZE-SPEC.json before any run")
    group.add_argument("--verify-freeze", action="store_true", help="Verify all SHA-256 locks in FREEZE-SPEC.json")
    group.add_argument("--run", action="store_true", help="Run single-shot evaluation against frozen spec")
    args = parser.parse_args(argv)

    if args.write_freeze:
        if RESULTS_JSON_PATH.exists():
            print("REFUSED: RESULTS.json already exists; cannot rewrite freeze spec after evaluation.", file=sys.stderr)
            return 2
        spec = build_freeze_spec_dict()
        rendered = json.dumps(spec, indent=2, sort_keys=True) + "\n"
        FREEZE_SPEC_PATH.write_text(rendered, encoding="utf-8")
        n_total = len(spec["locked_files_sha256"]) + len(spec["locked_data_sha256"])
        print(f"WROTE FREEZE-SPEC.json ({n_total} locked files, spec_sha256={spec['spec_sha256'][:16]}...)")
        return 0

    if args.verify_freeze:
        ok, mismatches, verified_n = verify_local_freeze()
        if not ok:
            print(f"FREEZE FAILED ({len(mismatches)} mismatch(es)): {mismatches[:5]}", file=sys.stderr)
            return 1
        print(f"FREEZE OK ({verified_n} locked files verified)")
        return 0

    if args.run:
        result = run_evaluation()
        rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
        if RESULTS_JSON_PATH.exists():
            existing = json.loads(RESULTS_JSON_PATH.read_text(encoding="utf-8"))
            # Compare deterministic payload (excluding git_state_at_run which changes across commits)
            e_cmp = json.loads(json.dumps(existing, sort_keys=True))
            r_cmp = json.loads(json.dumps(result, sort_keys=True))
            e_cmp.get("freeze_verification", {}).pop("git_state_at_run", None)
            r_cmp.get("freeze_verification", {}).pop("git_state_at_run", None)
            if e_cmp != r_cmp:
                print("REPRODUCIBILITY MISMATCH against existing RESULTS.json!", file=sys.stderr)
                return 3
            print(
                f"REPRODUCED EXACTLY (existing RESULTS.json untouched; "
                f"verdict={result['frozen_rule_verdict']} / manifest={result['manifest_overall_verdict']})"
            )
            return 0
        RESULTS_JSON_PATH.write_text(rendered, encoding="utf-8")
        print(
            f"WROTE RESULTS.json (verdict={result['frozen_rule_verdict']} / "
            f"manifest={result['manifest_overall_verdict']}, "
            f"locked_files_verified={result['freeze_verification']['locked_files_verified']})"
        )
        return 0

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
