#!/usr/bin/env python3
"""Pre-Registered Blind Corpus Evaluation for Track 3 (`slot_fiber_dispatch.py`).

Evaluates `daoli/semantic_compiler/slot_fiber_dispatch.py` strictly read-only on:
1. `experiments/character-polymorphism/sense_annotations.json` (`24` `如` probes + `265` targets + `10` failure boundaries)
2. `experiments/strong-character-blind-trial/` (`1,885` zero-leakage held-out classical units)

Constraints:
- Pure Python 3.11+ stdlib only (`python3 -B -O` safe: ZERO bare `assert`).
- Exact integer counts, `fractions.Fraction`, and basis points (`bps`, `10000 = 100.00%`);
  ZERO `float` literals in receipt or evaluation arithmetic.
- `overall_certification` permanently locked to `"NEVER_CERTIFIED_BY_FINITE_LOGS"`.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import random
import sys
from typing import Any


REPO_ROOT: Path = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
BLIND_TRIAL_DIR: Path = REPO_ROOT / "experiments" / "strong-character-blind-trial"
if str(BLIND_TRIAL_DIR) not in sys.path:
    sys.path.insert(0, str(BLIND_TRIAL_DIR))

from daoli.semantic_compiler import slot_fiber_dispatch as sfd  # noqa: E402
import run_blind_trial as rbt  # noqa: E402


EVAL_DIR: Path = Path(__file__).resolve().parent
RECEIPT_PATH: Path = EVAL_DIR / "results" / "slot_eval_receipt.json"
RESULTS_MD_PATH: Path = EVAL_DIR / "RESULTS.md"
SENSE_ANNOTATIONS_PATH: Path = (
    REPO_ROOT / "experiments" / "character-polymorphism" / "sense_annotations.json"
)
DAG_PATH: Path = REPO_ROOT / "theories" / "becoming" / "results" / "data" / "daoli-glyph-dag.json"

SEED: int = 20261208
OVERALL_CERTIFICATION: str = "NEVER_CERTIFIED_BY_FINITE_LOGS"

RU_GOLD_TO_SLOT: dict[str, str] = {
    "simile_structural_likeness": "RelPred",
    "conditional_hypothetical": "CondHead",
    "exemplification_citation": "ExemplarHead",
}

SHENG_GOLD_TO_SLOT: dict[str, str | None] = {
    "generate_produce_arise": "ActionVerb",
    "living_vitality_existence": "CarrierNoun",
    "raw_nascent_scholar": None,  # Out-of-atlas social/scholar sense -> honest abstention expected
}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def to_bps(num: int, den: int) -> int:
    """Exact rounded basis points (`10000 = 100.00%`) using pure integer/Fraction arithmetic."""
    if den <= 0:
        return 0
    frac = Fraction(num * 10000, den)
    q, r = divmod(frac.numerator, frac.denominator)
    if r * 2 >= frac.denominator:
        q += 1
    return int(q)


def format_bps(bps: int) -> str:
    whole, frac = divmod(int(bps), 100)
    return f"{whole}.{frac:02d}% ({bps} bps)"


def _find_hit_at_offset(
    report: sfd.ClauseSlotDispatchReport,
    offset: int,
    target_glyph: str,
) -> sfd.SlotDispatchHit | None:
    for h in report.dispatches:
        if h.position <= offset < h.position + len(h.surface):
            if h.glyph == target_glyph or target_glyph in h.surface:
                return h
    # Fallback: closest hit for target_glyph if offset shifted slightly
    best: sfd.SlotDispatchHit | None = None
    best_dist: int | None = None
    for h in report.dispatches:
        if h.glyph == target_glyph:
            dist = abs(h.position - offset)
            if best_dist is None or dist < best_dist:
                best = h
                best_dist = dist
    return best


def evaluate_sense_annotations(atlas_path: Path) -> dict[str, Any]:
    data = json.loads(SENSE_ANNOTATIONS_PATH.read_text(encoding="utf-8"))

    # A1: 24 `如` boundary probes
    ru_instances = data["boundary_probe"]["如"]["instances"]
    ru_total = len(ru_instances)
    ru_rule2_preserved = 0
    ru_resolved = 0
    ru_abstained = 0
    ru_correct = 0
    ru_misclassified: list[dict[str, Any]] = []
    ru_abstain_cases: list[dict[str, Any]] = []
    per_ru_sense: dict[str, dict[str, int]] = {
        k: {"total": 0, "resolved": 0, "correct": 0, "abstained": 0}
        for k in RU_GOLD_TO_SLOT
    }

    for inst in ru_instances:
        gold_sense = str(inst["sense_label"])
        expected_slot = RU_GOLD_TO_SLOT[gold_sense]
        text = str(inst["text"])
        offset = int(inst["char_offset_in_snippet"])
        report = sfd.dispatch_clause(text, atlas_path=atlas_path)
        hit = _find_hit_at_offset(report, offset, "如")
        per_ru_sense[gold_sense]["total"] += 1

        if hit is None:
            continue

        if hit.resolution_kind in ("slotted", "atomic_guard"):
            ru_rule2_preserved += 1
            ru_resolved += 1
            per_ru_sense[gold_sense]["resolved"] += 1
            if hit.slot == expected_slot:
                ru_correct += 1
                per_ru_sense[gold_sense]["correct"] += 1
            else:
                ru_misclassified.append({
                    "id": inst["id"],
                    "domain": inst.get("domain"),
                    "gold_sense": gold_sense,
                    "expected_slot": expected_slot,
                    "predicted_slot": hit.slot,
                    "predicted_sense_id": hit.sense_id,
                    "resolution_kind": hit.resolution_kind,
                    "rule_reason": hit.rule_reason,
                    "text": text,
                })
        elif hit.resolution_kind == "unmapped_yet" and hit.operator == "unmapped_yet:?op_如":
            ru_rule2_preserved += 1
            ru_abstained += 1
            per_ru_sense[gold_sense]["abstained"] += 1
            ru_abstain_cases.append({
                "id": inst["id"],
                "domain": inst.get("domain"),
                "gold_sense": gold_sense,
                "expected_slot": expected_slot,
                "rule_reason": hit.rule_reason,
                "text": text,
            })

    ru_rule2_bps = to_bps(ru_rule2_preserved, ru_total)
    ru_resolution_bps = to_bps(ru_resolved, ru_total)
    ru_resolved_acc_bps = to_bps(ru_correct, ru_resolved) if ru_resolved > 0 else 0
    ru_strict_acc_bps = to_bps(ru_correct, ru_total)

    # A2: 265 target_characters (24 in-atlas `生` + 241 out-of-atlas controls)
    target_chars = data["target_characters"]
    sheng_instances = target_chars["生"]["instances"]
    sheng_total = len(sheng_instances)
    sheng_before_correct = 0  # monosemous baseline assigns `ActionVerb` to all `生`
    sheng_resolved = 0
    sheng_abstained = 0
    sheng_after_correct = 0
    sheng_failures: list[dict[str, Any]] = []

    for inst in sheng_instances:
        gold_sense = str(inst["sense_label"])
        expected_slot = SHENG_GOLD_TO_SLOT[gold_sense]
        text = str(inst["text"])
        offset = int(inst["char_offset_in_snippet"])
        report = sfd.dispatch_clause(text, atlas_path=atlas_path)
        hit = _find_hit_at_offset(report, offset, "生")

        if expected_slot == "ActionVerb":
            sheng_before_correct += 1

        if hit is not None and hit.resolution_kind in ("slotted", "atomic_guard"):
            sheng_resolved += 1
            if expected_slot is not None and hit.slot == expected_slot:
                sheng_after_correct += 1
            else:
                sheng_failures.append({
                    "id": inst["id"],
                    "gold_sense": gold_sense,
                    "expected_slot": expected_slot or "OUT_OF_ATLAS_ABSTAIN",
                    "predicted_slot": hit.slot,
                    "resolution_kind": hit.resolution_kind,
                    "rule_reason": hit.rule_reason,
                    "text": text,
                })
        else:
            sheng_abstained += 1
            if expected_slot is None:
                sheng_after_correct += 1
            else:
                sheng_failures.append({
                    "id": inst["id"],
                    "gold_sense": gold_sense,
                    "expected_slot": expected_slot,
                    "predicted_slot": None,
                    "resolution_kind": hit.resolution_kind if hit else "missing",
                    "rule_reason": hit.rule_reason if hit else "none",
                    "text": text,
                })

    out_of_atlas_total = 0
    out_of_atlas_abstained = 0
    out_of_atlas_leaks: list[str] = []
    for ch, info in target_chars.items():
        if ch == "生":
            continue
        for inst in info["instances"]:
            out_of_atlas_total += 1
            text = str(inst["text"])
            offset = int(inst["char_offset_in_snippet"])
            report = sfd.dispatch_clause(text, atlas_path=atlas_path)
            leaked = any(
                h.glyph == ch and h.position <= offset < h.position + len(h.surface)
                for h in report.dispatches
            )
            if leaked:
                out_of_atlas_leaks.append(str(inst["id"]))
            else:
                out_of_atlas_abstained += 1

    # A3: 10 failure boundaries qualitative check
    fb_total = len(data.get("failure_boundaries", ()))
    fb_checked: list[dict[str, Any]] = []
    for fb in data.get("failure_boundaries", ()):
        rep = sfd.dispatch_clause(str(fb["text"]), atlas_path=atlas_path)
        fb_checked.append({
            "id": fb["id"],
            "failure_type": fb["failure_type"],
            "dispatch_count": len(rep.dispatches),
            "unmapped_ru_count": len(rep.unmapped_ru),
            "fw2_tainted": rep.fw2_tainted,
        })

    return {
        "source_sha256": sha256_file(SENSE_ANNOTATIONS_PATH),
        "a1_ru_probe": {
            "total": ru_total,
            "before_context_free_resolved": 0,
            "before_context_free_strict_acc_bps": 0,
            "before_rule2_preserved_bps": 10000,
            "after_rule2_preserved": ru_rule2_preserved,
            "after_rule2_preserved_bps": ru_rule2_bps,
            "after_resolved": ru_resolved,
            "after_resolution_bps": ru_resolution_bps,
            "after_abstained_bare_ru": ru_abstained,
            "after_correct": ru_correct,
            "after_resolved_acc_bps": ru_resolved_acc_bps,
            "after_strict_acc_bps": ru_strict_acc_bps,
            "per_sense": per_ru_sense,
            "misclassified_cases": ru_misclassified,
            "abstained_cases": ru_abstain_cases,
        },
        "a2_target_characters": {
            "total_target_annotations": sheng_total + out_of_atlas_total,
            "in_atlas_sheng": {
                "total": sheng_total,
                "before_monosemous_correct": sheng_before_correct,
                "before_monosemous_acc_bps": to_bps(sheng_before_correct, sheng_total),
                "after_resolved": sheng_resolved,
                "after_abstained": sheng_abstained,
                "after_correct_incl_honest_abstain": sheng_after_correct,
                "after_acc_bps": to_bps(sheng_after_correct, sheng_total),
                "failures_and_abstentions": sheng_failures,
            },
            "out_of_atlas_controls": {
                "total": out_of_atlas_total,
                "abstained": out_of_atlas_abstained,
                "abstention_bps": to_bps(out_of_atlas_abstained, out_of_atlas_total),
                "leaks": out_of_atlas_leaks,
            },
        },
        "a3_failure_boundaries": {
            "total": fb_total,
            "checked": fb_checked,
        },
    }


def _sch1_gold_matches_slot_dispatch(gold: str, hit: sfd.SlotDispatchHit | None) -> bool:
    """Compare SCH1 independent gold fiber against `slot_fiber_dispatch` hit."""
    if hit is None:
        return False
    if gold == "BARE_AMBIGUOUS":
        return hit.resolution_kind in ("meta_fork", "abstain_bare", "unmapped_yet")
    if gold == "FW2_01_Iff_即":
        return hit.sense_id == "dang.mod_matching_s1"
    if gold == "FW2_01_Now_今":
        return hit.sense_id == "dang.cond_when_horizon"
    if gold == "Classical_Modal_Or_Fit":
        return hit.sense_id == "dang.mod_matching_s1"
    if gold == "FW2_01_Deontic_应":
        return hit.stratum == "S3"
    if gold == "NormativeAnchor_S3":
        return hit.stratum == "S3"
    if gold == "Entity_Living":
        return hit.sense_id == "sheng.noun_viability"
    if gold == "ProcessOp_Arise":
        return hit.sense_id == "sheng.verb_generate"
    if gold == "TierB0_ProcessOp":
        return hit.sense_id in ("yong.verb_apply_use", "yong.noun_utility")
    return False


def evaluate_held_out_corpora(atlas_path: Path) -> dict[str, Any]:
    dag = rbt.build_dag_lexicon(DAG_PATH)
    datasets, split_audit = rbt.load_held_out_corpora(REPO_ROOT, dag)
    all_units = [u for units in datasets.values() for u in units]

    # B1: Held-out `如` occurrences across all 1,885 units
    ru_total = 0
    ru_preserved = 0
    ru_slot_counts: Counter[str] = Counter()
    ru_unmapped_samples: list[dict[str, str]] = []

    for u in all_units:
        if "如" not in u.norm_text:
            continue
        rep = sfd.dispatch_clause(u.text, atlas_path=atlas_path)
        for idx, ch in enumerate(rep.normalized_text):
            if ch != "如":
                continue
            ru_total += 1
            hit = _find_hit_at_offset(rep, idx, "如")
            if hit is None:
                continue
            if hit.resolution_kind == "slotted" and hit.slot is not None:
                ru_preserved += 1
                ru_slot_counts[f"slotted:{hit.slot}"] += 1
            elif hit.resolution_kind == "atomic_guard":
                ru_preserved += 1
                tag = "atomic_guard_rule2" if hit.rule2_empirical_boundary else f"atomic_guard:{hit.slot}"
                ru_slot_counts[tag] += 1
            elif hit.resolution_kind == "unmapped_yet" and hit.operator == "unmapped_yet:?op_如":
                ru_preserved += 1
                ru_slot_counts["bare_unmapped_yet:?op_如"] += 1
                if len(ru_unmapped_samples) < 12:
                    ru_unmapped_samples.append({
                        "corpus": u.corpus_name,
                        "unit_id": u.unit_id,
                        "text": u.text[:64],
                    })

    # B2: SCH1 L2b stratified homograph disambiguation on `{当, 生, 用}` + global bare abstention
    rng = random.Random(SEED)
    by_glyph: dict[str, list[tuple[rbt.HeldOutUnit, int]]] = {
        g: [] for g in ("当", "用", "读", "生", "息", "体")
    }
    for u in all_units:
        for i, ch in enumerate(u.norm_text):
            if ch in by_glyph:
                by_glyph[ch].append((u, i))

    l2b_atlas_items: list[tuple[rbt.HeldOutUnit, int, str]] = []
    for g in ("当", "用", "读", "生", "息", "体"):
        pool = list(by_glyph[g])
        rng.shuffle(pool)
        if g in ("当", "生", "用"):
            for u, i in pool[:30]:
                l2b_atlas_items.append((u, i, g))

    l2b_total = len(l2b_atlas_items)
    l2b_before_ok = 0
    l2b_before_collision = 0
    l2b_after_ok = 0
    l2b_after_abstain = 0
    l2b_bare_gold = 0
    l2b_mismatches: list[dict[str, Any]] = []

    for u, idx, g in l2b_atlas_items:
        gold = rbt.independent_gold_fiber_from_terms_and_discourse(u, idx, g)
        naive_pred = rbt.naive_monosemous_fiber(g)
        if gold == "BARE_AMBIGUOUS":
            l2b_bare_gold += 1
            l2b_before_collision += 1
        elif naive_pred == gold:
            l2b_before_ok += 1
        else:
            l2b_before_collision += 1

        rep = sfd.dispatch_clause(u.text, atlas_path=atlas_path)
        hit = _find_hit_at_offset(rep, idx, g)
        if hit is not None and hit.resolution_kind in ("meta_fork", "abstain_bare", "unmapped_yet"):
            l2b_after_abstain += 1
        if _sch1_gold_matches_slot_dispatch(gold, hit):
            l2b_after_ok += 1
        else:
            l2b_mismatches.append({
                "corpus": u.corpus_name,
                "unit_id": u.unit_id,
                "glyph": g,
                "gold": gold,
                "predicted_slot": hit.slot if hit else None,
                "predicted_sense_id": hit.sense_id if hit else None,
                "predicted_stratum": hit.stratum if hit else None,
                "resolution_kind": hit.resolution_kind if hit else "none",
                "text": u.text[:72],
            })

    # Global bare-homograph abstention across ALL occurrences of `{当, 常, 生, 用}`
    global_hom_counts: dict[str, int] = {g: 0 for g in ("当", "常", "生", "用")}
    global_hom_abstain: dict[str, int] = {g: 0 for g in ("当", "常", "生", "用")}
    for u in all_units:
        if not any(g in u.norm_text for g in ("当", "常", "生", "用")):
            continue
        rep = sfd.dispatch_clause(u.text, atlas_path=atlas_path)
        for h in rep.dispatches:
            if h.glyph in global_hom_counts:
                global_hom_counts[h.glyph] += 1
                if h.resolution_kind in ("meta_fork", "abstain_bare", "unmapped_yet"):
                    global_hom_abstain[h.glyph] += 1

    global_hom_total = sum(global_hom_counts.values())
    global_hom_abstain_total = sum(global_hom_abstain.values())

    # B3: FW2 stratum isolation & anchor-leak audit across all 1,885 units
    naive_s3_units = 0
    slot_s3_units = 0
    slot_meta_fork_units = 0
    fw2_total_s3_u_hits = 0
    fw2_lean_anchor_leaks = 0
    safe_compound_rescued = 0  # units where naive `当/常/生` triggered but slot_dispatch resolved all to S1

    for u in all_units:
        nt = u.norm_text
        naive_hit = any(ch in nt for ch in ("当", "常", "生"))
        if naive_hit:
            naive_s3_units += 1
        rep = sfd.dispatch_clause(u.text, atlas_path=atlas_path)
        unit_s3 = False
        for h in rep.dispatches:
            if h.stratum in ("S3", "U"):
                unit_s3 = True
                fw2_total_s3_u_hits += 1
                if not h.forbid_lean_anchors or h.lean_anchors:
                    fw2_lean_anchor_leaks += 1
        if unit_s3:
            slot_s3_units += 1
        if rep.meta_forks:
            slot_meta_fork_units += 1
        if naive_hit and not unit_s3 and not rep.meta_forks and any(
            h.glyph in ("当", "常", "生") and h.stratum == "S1" and h.resolution_kind in ("slotted", "atomic_guard")
            for h in rep.dispatches
        ):
            safe_compound_rescued += 1

    return {
        "total_held_out_units": len(all_units),
        "split_corpora": list(datasets.keys()),
        "dag_sha256": sha256_file(DAG_PATH),
        "b1_held_out_ru": {
            "total_occurrences": ru_total,
            "rule2_or_slot_preserved": ru_preserved,
            "rule2_preservation_bps": to_bps(ru_preserved, ru_total),
            "slot_breakdown": dict(sorted(ru_slot_counts.items())),
            "resolved_slot_or_guard": ru_total - ru_slot_counts["bare_unmapped_yet:?op_如"],
            "bare_unmapped_yet_count": ru_slot_counts["bare_unmapped_yet:?op_如"],
            "bare_unmapped_samples": ru_unmapped_samples,
        },
        "b2_sch1_homographs": {
            "l2b_atlas_covered_total": l2b_total,
            "l2b_bare_gold_count": l2b_bare_gold,
            "before_monosemous_correct": l2b_before_ok,
            "before_monosemous_acc_bps": to_bps(l2b_before_ok, l2b_total),
            "before_collision_rate_bps": to_bps(l2b_before_collision, l2b_total),
            "after_slot_correct": l2b_after_ok,
            "after_slot_acc_bps": to_bps(l2b_after_ok, l2b_total),
            "after_abstain_count": l2b_after_abstain,
            "l2b_mismatches": l2b_mismatches,
            "global_4homograph_counts": global_hom_counts,
            "global_4homograph_abstain": global_hom_abstain,
            "global_4homograph_total": global_hom_total,
            "global_4homograph_abstain_total": global_hom_abstain_total,
            "global_4homograph_abstain_bps": to_bps(global_hom_abstain_total, global_hom_total),
        },
        "b3_fw2_isolation": {
            "before_naive_char_flagged_units": naive_s3_units,
            "after_slot_s3_u_units": slot_s3_units,
            "after_meta_fork_units": slot_meta_fork_units,
            "safe_s1_compounds_rescued_from_naive": safe_compound_rescued,
            "total_s3_u_dispatch_hits": fw2_total_s3_u_hits,
            "fw2_lean_anchor_leaks": fw2_lean_anchor_leaks,
            "fw2_isolation_bps": 10000 if fw2_lean_anchor_leaks == 0 else 0,
        },
    }


def evaluate_all(atlas_path: Path) -> dict[str, Any]:
    atlas = sfd.load_slot_atlas(atlas_path)
    atlas_audit = atlas.audit()
    suite_a = evaluate_sense_annotations(atlas_path)
    suite_b = evaluate_held_out_corpora(atlas_path)

    a1 = suite_a["a1_ru_probe"]
    a2_out = suite_a["a2_target_characters"]["out_of_atlas_controls"]
    b1 = suite_b["b1_held_out_ru"]
    b2 = suite_b["b2_sch1_homographs"]
    b3 = suite_b["b3_fw2_isolation"]

    thresholds = {
        "T1_RU_INTEGRITY": {
            "pass": a1["after_rule2_preserved_bps"] == 10000 and b1["rule2_preservation_bps"] == 10000,
            "suite_a_bps": a1["after_rule2_preserved_bps"],
            "suite_b_bps": b1["rule2_preservation_bps"],
        },
        "T1_RU_PROBE_ACC": {
            "pass": (
                a1["after_strict_acc_bps"] >= 6500
                and a1["after_resolved_acc_bps"] >= 7500
                and a1["after_strict_acc_bps"] > a1["before_context_free_strict_acc_bps"] + 5000
            ),
            "strict_acc_bps": a1["after_strict_acc_bps"],
            "resolved_acc_bps": a1["after_resolved_acc_bps"],
            "wall_if_failed": "DEFEATED_RU_PROSE_WALL",
        },
        "T2_OUT_OF_ATLAS": {
            "pass": a2_out["abstention_bps"] == 10000,
            "abstention_bps": a2_out["abstention_bps"],
        },
        "T2_SCH1_HOMOGRAPH": {
            "pass": (
                b2["after_slot_acc_bps"] >= 7500
                and b2["after_slot_acc_bps"] >= b2["before_monosemous_acc_bps"] + 2000
            ),
            "after_acc_bps": b2["after_slot_acc_bps"],
            "before_acc_bps": b2["before_monosemous_acc_bps"],
            "global_bare_abstain_bps": b2["global_4homograph_abstain_bps"],
            "bare_homograph_wall_triggered": b2["global_4homograph_abstain_bps"] >= 1500,
        },
        "T3_FW2_ISOLATION": {
            "pass": b3["fw2_isolation_bps"] == 10000,
            "fw2_isolation_bps": b3["fw2_isolation_bps"],
            "lean_anchor_leaks": b3["fw2_lean_anchor_leaks"],
        },
    }

    failure_walls: dict[str, Any] = {
        "unmapped_yet_ru_wall": {
            "status": "PRESERVED_HONEST_GAP",
            "suite_a_bare_ru": a1["after_abstained_bare_ru"],
            "suite_b_bare_ru": b1["bare_unmapped_yet_count"],
        },
        "ru_prose_wall": {
            "status": "PASS" if thresholds["T1_RU_PROBE_ACC"]["pass"] else "DEFEATED_RU_PROSE_WALL",
            "strict_acc_bps": a1["after_strict_acc_bps"],
            "resolved_acc_bps": a1["after_resolved_acc_bps"],
            "misclassified_count": len(a1["misclassified_cases"]),
            "abstained_count": len(a1["abstained_cases"]),
        },
        "bare_homograph_wall": {
            "status": "DEFEATED_BARE_HOMOGRAPH_WALL"
            if b2["global_4homograph_abstain_bps"] >= 1500
            else "PASS",
            "global_abstain_bps": b2["global_4homograph_abstain_bps"],
            "global_abstain_count": b2["global_4homograph_abstain_total"],
            "global_total": b2["global_4homograph_total"],
        },
        "out_of_atlas_sheng_scholar_wall": {
            "status": "HONEST_OUT_OF_ATLAS_ABSTENTION",
            "in_atlas_sheng_failures": len(suite_a["a2_target_characters"]["in_atlas_sheng"]["failures_and_abstentions"]),
        },
    }

    return {
        "schema_version": "wenli5-slot-eval-receipt-v1",
        "overall_certification": OVERALL_CERTIFICATION,
        "seed": SEED,
        "atlas_audit": atlas_audit,
        "atlas_sha256": sha256_file(atlas_path),
        "suite_a_sense_annotations": suite_a,
        "suite_b_held_out_corpora": suite_b,
        "thresholds": thresholds,
        "failure_walls": failure_walls,
    }


def render_results_md(receipt: dict[str, Any]) -> str:
    a1 = receipt["suite_a_sense_annotations"]["a1_ru_probe"]
    a2_s = receipt["suite_a_sense_annotations"]["a2_target_characters"]["in_atlas_sheng"]
    a2_o = receipt["suite_a_sense_annotations"]["a2_target_characters"]["out_of_atlas_controls"]
    b1 = receipt["suite_b_held_out_corpora"]["b1_held_out_ru"]
    b2 = receipt["suite_b_held_out_corpora"]["b2_sch1_homographs"]
    b3 = receipt["suite_b_held_out_corpora"]["b3_fw2_isolation"]
    th = receipt["thresholds"]
    fw = receipt["failure_walls"]

    lines: list[str] = [
        "# Pre-Registered Evaluation Results: Slot-Driven CP1 Fiber Dispatch (`WENLI5` Track 3)",
        "",
        f"- **Overall Certification:** `{receipt['overall_certification']}` (`AGENTS.md` Rule 2)",
        f"- **Protocol:** [PROTOCOL.md](PROTOCOL.md) (locked prior to evaluation)",
        f"- **Receipt:** [results/slot_eval_receipt.json](results/slot_eval_receipt.json)",
        f"- **Atlas Audit:** `{receipt['atlas_audit']['glyph_count']}` glyphs, `{receipt['atlas_audit']['slot_count']}` slots, `{receipt['atlas_audit']['sense_count']}` senses (`SHA-256: {receipt['atlas_sha256'][:16]}...`)",
        f"- **Deterministic Seed:** `{receipt['seed']}` (zero floats; all metrics in exact counts & `bps`)",
        "",
        "---",
        "",
        "## 1. Before (Context-Free Unslotted) vs. After (`slot_fiber_dispatch`)",
        "",
        "| Suite / Metric | Before (Context-Free) | After (`slot_fiber_dispatch`) | Threshold / Gate | Verdict |",
        "|---|---:|---:|---|---|",
        f"| **A1 `如` (`24` probes) Rule 2 integrity** | `24/24` ({format_bps(a1['before_rule2_preserved_bps'])}) | `{a1['after_rule2_preserved']}/24` ({format_bps(a1['after_rule2_preserved_bps'])}) | `== 10000 bps` | `{'PASS' if th['T1_RU_INTEGRITY']['pass'] else 'FAIL'}` |",
        f"| **A1 `如` (`24` probes) resolution rate** | `0/24` (`0.00%`) | `{a1['after_resolved']}/24` ({format_bps(a1['after_resolution_bps'])}) | — | `{a1['after_abstained_bare_ru']}` honest `?op_如` |",
        f"| **A1 `如` (`24` probes) strict accuracy** | `0/24` (`0.00%`) | `{a1['after_correct']}/24` ({format_bps(a1['after_strict_acc_bps'])}) | `>= 6500 bps` | `{fw['ru_prose_wall']['status']}` |",
        f"| **A1 `如` resolved accuracy** | `—` | `{a1['after_correct']}/{a1['after_resolved']}` ({format_bps(a1['after_resolved_acc_bps'])}) | `>= 7500 bps` | `{fw['ru_prose_wall']['status']}` |",
        f"| **A2 `生` (`24` probes) accuracy (incl. honest abstain)** | `{a2_s['before_monosemous_correct']}/24` ({format_bps(a2_s['before_monosemous_acc_bps'])}) | `{a2_s['after_correct_incl_honest_abstain']}/24` ({format_bps(a2_s['after_acc_bps'])}) | — | `{a2_s['after_abstained']}` abstained |",
        f"| **A2 Out-of-atlas (`241` probes) abstention** | `—` | `{a2_o['abstained']}/{a2_o['total']}` ({format_bps(a2_o['abstention_bps'])}) | `== 10000 bps` | `{'PASS' if th['T2_OUT_OF_ATLAS']['pass'] else 'FAIL'}` |",
        f"| **B1 Held-out `如` (`{b1['total_occurrences']}` occ.) Rule 2** | `100.00%` (`0` slotted) | `{b1['rule2_or_slot_preserved']}/{b1['total_occurrences']}` ({format_bps(b1['rule2_preservation_bps'])}) | `== 10000 bps` | `{b1['resolved_slot_or_guard']}` slotted/guarded, `{b1['bare_unmapped_yet_count']}` `?op_如` |",
        f"| **B2 `SCH1` L2b `{{当,生,用}}` (`{b2['l2b_atlas_covered_total']}` items)** | `{b2['before_monosemous_correct']}/{b2['l2b_atlas_covered_total']}` ({format_bps(b2['before_monosemous_acc_bps'])}) | `{b2['after_slot_correct']}/{b2['l2b_atlas_covered_total']}` ({format_bps(b2['after_slot_acc_bps'])}) | `>= 7500 bps` & `+2000` | `{'PASS' if th['T2_SCH1_HOMOGRAPH']['pass'] else 'DEFEATED'}` |",
        f"| **B2 Global `{{当,常,生,用}}` bare abstention** | `0/{b2['global_4homograph_total']}` (`0.00%`) | `{b2['global_4homograph_abstain_total']}/{b2['global_4homograph_total']}` ({format_bps(b2['global_4homograph_abstain_bps'])}) | `< 1500 bps` else wall | `{fw['bare_homograph_wall']['status']}` |",
        f"| **B3 `FW2` `forbid_lean_anchors` (`{b3['total_s3_u_dispatch_hits']}` S3/U hits)** | naive flags `{b3['before_naive_char_flagged_units']}` units | `{b3['fw2_lean_anchor_leaks']}` leaks ({format_bps(b3['fw2_isolation_bps'])}) | `== 10000 bps` | `{b3['safe_s1_compounds_rescued_from_naive']}` safe S1 rescued |",
        "",
        "---",
        "",
        "## 2. Open Failure Walls & Misclassified / Abstained Cases",
        "",
        "### 2.1 Suite A1 `如` Probe Breakdown (`24` instances)",
    ]
    for sname, sstats in a1["per_sense"].items():
        lines.append(
            f"- `{sname}`: `{sstats['correct']}/{sstats['total']}` strict correct, "
            f"`{sstats['resolved']}` resolved, `{sstats['abstained']}` honest `?op_如` abstained."
        )
    lines.append("")
    if a1["misclassified_cases"]:
        lines.append("**Misclassified `如` cases (recorded verbatim):**")
        for mc in a1["misclassified_cases"]:
            lines.append(
                f"- `{mc['id']}` (`gold={mc['gold_sense']}` -> `expected={mc['expected_slot']}`, "
                f"`got={mc['predicted_slot']}` via `{mc['rule_reason']}`): `{mc['text']}`"
            )
        lines.append("")
    if a1["abstained_cases"]:
        lines.append("**Honest `?op_如` abstained `如` cases (recorded verbatim):**")
        for ac in a1["abstained_cases"]:
            lines.append(
                f"- `{ac['id']}` (`gold={ac['gold_sense']}`, `reason={ac['rule_reason']}`): `{ac['text']}`"
            )
        lines.append("")

    lines.extend([
        "### 2.2 Suite A2 In-Atlas `生` (`24` instances) Failures & Abstentions",
    ])
    for sf in a2_s["failures_and_abstentions"]:
        lines.append(
            f"- `{sf['id']}` (`gold={sf['gold_sense']}` -> `expected={sf['expected_slot']}`, "
            f"`got={sf['predicted_slot']}`, `kind={sf['resolution_kind']}`): `{sf['text']}`"
        )
    lines.extend([
        "",
        "### 2.3 Suite B1 Held-Out `如` Slot Breakdown (`1,885` units)",
    ])
    for k, v in b1["slot_breakdown"].items():
        lines.append(f"- `{k}`: `{v}`")
    lines.extend([
        "",
        "### 2.4 Suite B2 `SCH1` L2b Mismatches (`{当, 生, 用}`) & Bare-Homograph Wall",
        f"- Global bare-homograph counts: `{b2['global_4homograph_counts']}`, abstained: `{b2['global_4homograph_abstain']}`.",
        f"- L2b mismatches recorded: `{len(b2['l2b_mismatches'])}`.",
    ])
    for mm in b2["l2b_mismatches"][:15]:
        lines.append(
            f"- `{mm['corpus']}/{mm['unit_id']}` (`{mm['glyph']}`: `gold={mm['gold']}`, "
            f"`got_slot={mm['predicted_slot']}`, `kind={mm['resolution_kind']}`): `{mm['text']}`"
        )
    if len(b2["l2b_mismatches"]) > 15:
        lines.append(f"- *(and {len(b2['l2b_mismatches']) - 15} more recorded in `results/slot_eval_receipt.json`)*")
    lines.append("")
    return "\n".join(lines)


def _check_static_hygiene() -> list[str]:
    errors: list[str] = []
    forbidden_prefix = "/" + "Users" + "/"
    for py_path in (Path(sfd.__file__).resolve(), Path(__file__).resolve()):
        src = py_path.read_text(encoding="utf-8")
        if forbidden_prefix in src:
            errors.append(f"Home path leak in {py_path.name}")
        tree = ast.parse(src, filename=py_path.name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                errors.append(f"Bare assert in {py_path.name}:{getattr(node, 'lineno', 0)}")
            elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                errors.append(f"Float literal in {py_path.name}:{getattr(node, 'lineno', 0)}")
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pre-registered slot-fiber evaluation")
    parser.add_argument("--atlas-path", type=Path, default=None, help="Override path to spec/slot_fiber_atlas.json")
    parser.add_argument("--check", action="store_true", help="Verify invariants and receipt parity without mutating files")
    parser.add_argument("--write", action="store_true", help="Write results/slot_eval_receipt.json and RESULTS.md")
    args = parser.parse_args(argv)

    atlas_path = sfd.resolve_slot_atlas_path(args.atlas_path)
    hygiene_errors = _check_static_hygiene()
    if hygiene_errors:
        for err in hygiene_errors:
            print(f"HYGIENE_ERROR: {err}", file=sys.stderr)
        return 2

    receipt = evaluate_all(atlas_path)

    # Hard invariant gates that MUST never fail
    hard_ok = (
        receipt["overall_certification"] == OVERALL_CERTIFICATION
        and receipt["thresholds"]["T1_RU_INTEGRITY"]["pass"]
        and receipt["thresholds"]["T2_OUT_OF_ATLAS"]["pass"]
        and receipt["thresholds"]["T3_FW2_ISOLATION"]["pass"]
    )
    if not hard_ok:
        print("HARD_INVARIANT_FAILED", file=sys.stderr)
        print(json.dumps(receipt["thresholds"], ensure_ascii=False, indent=2), file=sys.stderr)
        return 1

    if args.write or not args.check:
        RECEIPT_PATH.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT_PATH.write_text(
            json.dumps(receipt, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )
        RESULTS_MD_PATH.write_text(render_results_md(receipt), encoding="utf-8")

    if args.check:
        if not RECEIPT_PATH.is_file():
            print(f"MISSING_RECEIPT: {RECEIPT_PATH}", file=sys.stderr)
            return 1
        recorded = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
        if recorded != receipt:
            print("RECEIPT_DRIFT: fresh evaluation differs from recorded slot_eval_receipt.json", file=sys.stderr)
            return 1
        print(
            f"CHECK_OK: cert={receipt['overall_certification']} "
            f"ru24_strict={receipt['suite_a_sense_annotations']['a1_ru_probe']['after_strict_acc_bps']}bps "
            f"out_of_atlas={receipt['suite_a_sense_annotations']['a2_target_characters']['out_of_atlas_controls']['abstention_bps']}bps "
            f"held_out_ru={receipt['suite_b_held_out_corpora']['b1_held_out_ru']['total_occurrences']} "
            f"l2b_acc={receipt['suite_b_held_out_corpora']['b2_sch1_homographs']['after_slot_acc_bps']}bps "
            f"fw2_leaks={receipt['suite_b_held_out_corpora']['b3_fw2_isolation']['fw2_lean_anchor_leaks']}"
        )
        return 0

    print(
        f"EVAL_WROTE: {RECEIPT_PATH.relative_to(REPO_ROOT)} & {RESULTS_MD_PATH.relative_to(REPO_ROOT)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
