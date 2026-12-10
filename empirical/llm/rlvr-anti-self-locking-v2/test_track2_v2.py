"""Offline & post-run tests for Track 2 v2 (zero bare asserts, `-B -O -W error` safe)."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import unittest
from typing import Any

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[2]
RTP_DIR = WORKTREE_ROOT / "empirical" / "agents" / "real-trace-pipeline"

for _p in (str(HERE), str(RTP_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import grpo_objectives_v2 as obj_mod  # type: ignore[import-not-found]
import t2v2_datasets as ds_mod  # type: ignore[import-not-found]


def _make_bench(id_p1: float, id_h: float, id_cov8: float, id_d4: float, m5_p8: float, mbpp_p8: float) -> dict[str, Any]:
    return {
        "ID-Math": {"pass@1": id_p1, "H_tok": id_h, "cov@8": id_cov8, "distinct_4gram_ratio": id_d4},
        "MATH-500": {"pass@8": m5_p8, "H_tok": id_h + 0.02, "cov@8": 1.2, "distinct_4gram_ratio": id_d4},
        "GSM8K": {"pass@1": 0.6, "pass@8": 0.85, "cov@8": 3.5, "distinct_4gram_ratio": 0.4},
        "MBPP-Sanitized": {"pass@8": mbpp_p8, "cov@8": 3.0, "distinct_4gram_ratio": 0.4},
    }


class Track2V2Tests(unittest.TestCase):
    def test_zero_bare_asserts_and_sizes_under_500kb(self) -> None:
        for path in HERE.rglob("*"):
            if path.is_file() and path.suffix in (".py", ".json", ".md"):
                self.assertLessEqual(path.stat().st_size, 500 * 1024)
                if path.suffix == ".py":
                    txt = path.read_text(encoding="utf-8")
                    for lineno, line in enumerate(txt.splitlines(), 1):
                        self.assertFalse(line.lstrip().startswith("assert "), f"{path.name}:{lineno}")

    def test_base_prompt_rendering_and_stop_truncation(self) -> None:
        math_p = ds_mod.render_base_prompt({"task_type": "math", "problem": "Solve 2x = 8."})
        self.assertIn("Compute the remainder when 35 is divided by 6", math_p)
        self.assertIn("Solve 2x = 8.", math_p)
        self.assertEqual(
            ds_mod.truncate_at_stops("x = \\boxed{4}\nQuestion: Find 3+3", ds_mod.MATH_STOP_SEQUENCES),
            "x = \\boxed{4}",
        )

        code_p = ds_mod.render_base_prompt({"task_type": "code", "user_prompt": "Task: mul(a,b)"})
        self.assertIn("add_two(a, b)", code_p)
        self.assertEqual(
            ds_mod.truncate_at_stops("```python\ndef f(): return 1\n```\nTask: next", ds_mod.CODE_STOP_SEQUENCES),
            "```python\ndef f(): return 1\n```",
        )

    def test_track2_v2_gates_pass_and_fail_verbatim(self) -> None:
        base = _make_bench(0.39, 0.40, 2.6, 0.45, 0.36, 0.72)
        std_seed = _make_bench(0.66, 0.27, 4.1, 0.40, 0.52, 0.70)
        anti_seed = _make_bench(0.65, 0.36, 4.7, 0.47, 0.56, 0.71)
        arm_means = {"Standard_GRPO": std_seed, "AntiSelfLocking_GRPO": anti_seed}
        arm_by_seed = {
            "Standard_GRPO": {s: std_seed for s in obj_mod.SEEDS},
            "AntiSelfLocking_GRPO": {s: anti_seed for s in obj_mod.SEEDS},
        }
        res_pass = obj_mod.evaluate_track2_v2_gates(
            base_metrics=base, arm_means=arm_means, arm_by_seed=arm_by_seed, seeds=obj_mod.SEEDS
        )
        for v in res_pass.values():
            self.assertEqual(v["verdict"], "PASS")

        anti_collapsed = _make_bench(0.60, 0.28, 3.8, 0.39, 0.50, 0.65)
        res_fail = obj_mod.evaluate_track2_v2_gates(
            base_metrics=_make_bench(0.39, 0.40, 2.6, 0.45, 0.36, 0.72),
            arm_means={"Standard_GRPO": _make_bench(0.41, 0.38, 4.1, 0.40, 0.52, 0.70), "AntiSelfLocking_GRPO": anti_collapsed},
            arm_by_seed={
                "Standard_GRPO": {s: _make_bench(0.41, 0.38, 4.1, 0.40, 0.52, 0.70) for s in obj_mod.SEEDS},
                "AntiSelfLocking_GRPO": {s: anti_collapsed for s in obj_mod.SEEDS},
            },
            seeds=obj_mod.SEEDS,
        )
        for v in res_fail.values():
            self.assertEqual(v["verdict"], "DEFEATED")

    def test_freeze_spec_valid_and_post_run_parity(self) -> None:
        spec_path = HERE / "FREEZE-SPEC.json"
        self.assertTrue(spec_path.is_file(), "FREEZE-SPEC.json missing; run `--mode freeze`")
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
        for rel, exp in spec["file_sha256"].items():
            got = hashlib.sha256((HERE / rel).read_bytes()).hexdigest()
            self.assertEqual(got, exp, f"Hash mismatch on {rel}")

        rep_path = HERE / "results" / "track2_v2_report.json"
        if not rep_path.is_file():
            self.skipTest("Track 2 v2 GPU report not yet generated")
        rep = json.loads(rep_path.read_text(encoding="utf-8"))
        te = json.loads((HERE / "TESTS_ENTRY.json").read_text(encoding="utf-8"))
        rmd = (HERE / "RESULTS.md").read_text(encoding="utf-8")
        self.assertLessEqual(float(rep["budget_summary"]["total_usd"]), 11.00)
        self.assertEqual(rep["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(rep["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
        self.assertEqual(te["gates"], rep["verdicts"])
        for gk, gv in rep["verdicts"].items():
            self.assertIn(gk, rmd)
            self.assertIn(gv, rmd)


if __name__ == "__main__":
    unittest.main(verbosity=2)
