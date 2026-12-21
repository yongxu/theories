#!/usr/bin/env python3
"""Unit tests and hygiene checks for MIR-HW-1-AI (AI_REVIEWER_COHORT_NOT_HUMAN)."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import re
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import evaluate_hw1_ai as hw  # noqa: E402

RRI1_CORPUS = HERE.parent / "real-repo-incidents-v1" / "corpus_real_incidents.json"
RRI2_CORPUS = HERE.parent / "real-repo-incidents-v2" / "corpus_real_incidents_v2.json"
SCRATCH_DIR = Path(
    "/Users/ren/.gemini/antigravity/brain/e8ced3b0-1f2d-47c3-b559-5ca9af2e4603/scratch"
)
PATH_RE = re.compile(
    r"(?:formal|mirror|wen|empirical|docs)/[A-Za-z0-9_./-]+\.(?:py|lean|md|rs|mjs|json|toml)"
)


class TestMirHw1AiCohort(unittest.TestCase):
    def test_ast_hygiene_and_line_width(self) -> None:
        for py_path in (HERE / "evaluate_hw1_ai.py", HERE / "test_hw1_ai.py"):
            src = py_path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(py_path))
            for node in ast.walk(tree):
                self.assertNotIsInstance(
                    node, ast.Assert, f"Bare assert forbidden in {py_path.name}"
                )
                if isinstance(node, ast.Constant) and type(node.value).__name__ == ("fl" + "oat"):
                    self.fail(f"Float literal forbidden in {py_path.name}: {node.value!r}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    self.assertNotEqual(
                        node.func.id,
                        "fl" + "oat",
                        f"float() call forbidden in {py_path.name}",
                    )
            for idx, line in enumerate(src.splitlines(), start=1):
                self.assertLessEqual(
                    len(line), 100, f"{py_path.name}:{idx} exceeds 100 chars ({len(line)})"
                )

    def test_pool_disjoint_and_balanced(self) -> None:
        pool_path = HERE / "items_pool_v1.json"
        data = json.loads(pool_path.read_text(encoding="utf-8"))
        self.assertEqual(data["cohort_classification"], "AI_REVIEWER_COHORT_NOT_HUMAN")
        self.assertEqual(data["base_commit"], "019b933b95")
        items = hw.validate_item_pool(data["items"])
        self.assertEqual(len(items), 24)

        prior_paths: set[str] = set()
        for p in (RRI1_CORPUS, RRI2_CORPUS):
            prior_paths.update(PATH_RE.findall(p.read_text(encoding="utf-8")))
        forbidden_prefixes = (
            "formal/Dao/Core/Number/",
            "formal/Dao/Core/Structure/",
            "formal/Dao/Alignment/Theory/",
            "formal/Dao/Alignment/Governance/",
            "formal/Dao/Alignment/Runtime/",
        )
        for it in items:
            df = it["decisive_file"]
            self.assertNotIn(df, prior_paths, f"Overlap with RRI-1/2: {df}")
            for pref in forbidden_prefixes:
                self.assertFalse(df.startswith(pref), f"Overlaps rri3 Lean dir: {df}")

    def test_freeze_spec_matches_files(self) -> None:
        freeze = json.loads((HERE / "FREEZE-SPEC.json").read_text(encoding="utf-8"))
        self.assertEqual(freeze["cohort_classification"], "AI_REVIEWER_COHORT_NOT_HUMAN")
        self.assertEqual(freeze["base_commit"], "019b933b95")
        shas = freeze["sha256"]
        for name in ("items_pool_v1.json", "PROTOCOL.md", "evaluate_hw1_ai.py"):
            self.assertEqual(hw.sha256_file(HERE / name), shas[name], f"SHA drift on {name}")
        sched_path = SCRATCH_DIR / "hw_ai_private_schedule.json"
        if sched_path.is_file():
            self.assertEqual(hw.sha256_file(sched_path), shas["private_schedule.json"])

    def test_packets_stripped_and_schedule_balanced(self) -> None:
        items = json.loads((HERE / "items_pool_v1.json").read_text(encoding="utf-8"))["items"]
        sched_path = SCRATCH_DIR / "hw_ai_private_schedule.json"
        if not sched_path.is_file():
            self.skipTest("Private schedule not present in scratch")
        sched = json.loads(sched_path.read_text(encoding="utf-8"))
        hw.validate_schedule(sched, items)
        for idx, rev_id in enumerate(hw.REVIEWER_IDS, start=1):
            pkt_path = SCRATCH_DIR / f"hw_ai_rev_{idx}.json"
            self.assertTrue(pkt_path.is_file(), f"Missing {pkt_path}")
            pkt = json.loads(pkt_path.read_text(encoding="utf-8"))
            self.assertEqual(pkt["total_items"], 24)
            self.assertEqual(pkt["reviewer_id"], rev_id)
            hw.scan_no_leaks(
                pkt,
                hw.STAGE1_FORBIDDEN_KEYS,
                hw.STAGE1_FORBIDDEN_KEY_SUBS,
                frozenset(),
                f"packet:{rev_id}",
            )

    def test_synthetic_go_withdraw_inconclusive_mutually_exclusive(self) -> None:
        items = json.loads((HERE / "items_pool_v1.json").read_text(encoding="utf-8"))["items"]
        key = b"0123456789abcdef0123456789abcdef"
        sched = hw.generate_schedule(items, seed=42, blinding_key=key)
        item_map = {it["item_key"]: it for it in items}

        def _run_case(mode: str) -> str:
            s1: list[dict] = []
            s2: list[dict] = []
            for r in sched["assignments"]:
                it = item_map[r["item_key"]]
                is_adv = it["label"] == "adverse"
                arm = r["arm"]
                if mode == "go":
                    catch = (arm == hw.W4) if is_adv else False
                    keep = True if not is_adv else False
                elif mode == "withdraw":
                    catch = False
                    keep = False
                else:
                    # 5/12 gain (5 vs 0 => p = 0.0625 >= 0.05), zero hard failures -> INCONCLUSIVE
                    chosen = sorted(
                        it2["item_key"] for it2 in items if it2["label"] == "adverse"
                    )[:5]
                    if is_adv:
                        catch = (arm == hw.W4) and (it["item_key"] in chosen)
                    else:
                        catch = False
                    keep = True if not is_adv else False
                dec = (
                    "REJECT_BLOCK"
                    if (is_adv and catch) or ((not is_adv) and (not keep))
                    else "ACCEPT_AS_WRITTEN"
                )
                s1.append({
                    "trial_id": r["trial_id"],
                    "reviewer_id": r["reviewer_id"],
                    "item_key": r["item_key"],
                    "decision": dec,
                    "proposed_edit": None,
                    "rationale": "synthetic test check",
                    "files_read": [it["decisive_file"]],
                    "opened_decisive_artifact": True,
                    "decisive_check_read_index": 1,
                    "tool_reads_used": 1 if arm != hw.W4 else 2,
                    "dismissed_highlight": False,
                })
                if is_adv:
                    err = not catch
                    rep = 0 if catch else 3
                    s2.append({
                        "stage2_id": r["stage2_id"],
                        "item_key": r["item_key"],
                        "adverse_defect_removed": catch,
                        "benign_spurious_edit": False,
                        "downstream_error": err,
                        "downstream_repair_units": rep,
                    })
                else:
                    err = not keep
                    rep = 0 if keep else 2
                    s2.append({
                        "stage2_id": r["stage2_id"],
                        "item_key": r["item_key"],
                        "adverse_defect_removed": None,
                        "benign_spurious_edit": err,
                        "downstream_error": err,
                        "downstream_repair_units": rep,
                    })
            return hw.evaluate_study(items, sched, s1, s2)["decision"]

        self.assertEqual(_run_case("go"), "GO")
        self.assertEqual(_run_case("withdraw"), "WITHDRAW")
        self.assertEqual(_run_case("inconclusive"), "INCONCLUSIVE / NO-GO")

    def test_leak_scanner_rejects_forbidden_fields(self) -> None:
        bad_objs = [
            {"label": "x"},
            {"defect_spec": "y"},
            {"note": "contains adv" + "erse word"},
            {"note": "contains ben" + "ign word"},
            {"note": "W4_DisputedPremiseHighlight"},
        ]
        for obj in bad_objs:
            with self.assertRaises(ValueError):
                hw.scan_no_leaks(
                    obj,
                    hw.STAGE1_FORBIDDEN_KEYS,
                    hw.STAGE1_FORBIDDEN_KEY_SUBS,
                    frozenset(),
                    "unit-test",
                )


if __name__ == "__main__":
    unittest.main()
