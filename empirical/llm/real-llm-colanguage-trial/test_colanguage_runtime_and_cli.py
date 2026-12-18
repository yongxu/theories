"""-B -O -W error safe tests for `daoli/colanguage_runtime.py` and `tools/daoli.py colanguage` (`Row WM5`)."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

DAOLI_CLI = REPO_ROOT / "tools" / "daoli.py"
try:
    from daoli.colanguage_runtime import (  # noqa: E402
        ETERNAL_CERTIFICATION,
        ORIENTATION_STATUS,
        UNDECIDED_LOCUS_TAG,
        CoLanguageGuard,
        monitor_colanguage_stream,
    )
    _HAS_ARCHIVED_DAOLI = DAOLI_CLI.is_file()
except ImportError:
    ETERNAL_CERTIFICATION = "NEVER_CERTIFIED_BY_FINITE_LOGS"
    ORIENTATION_STATUS = "DYNAMICS_GUARDED_ORIENTATION_OPEN"
    UNDECIDED_LOCUS_TAG = "OPEN_LOCUS"
    CoLanguageGuard = None  # type: ignore[assignment,misc]
    monitor_colanguage_stream = None  # type: ignore[assignment]
    _HAS_ARCHIVED_DAOLI = False


def _run_daoli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", "-O", str(DAOLI_CLI), *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )


def _assert_no_floats(test_case: unittest.TestCase, obj: object, path: str = "$") -> None:
    test_case.assertNotIsInstance(obj, float, f"Float leaked at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_floats(test_case, v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _assert_no_floats(test_case, v, f"{path}[{i}]")


@unittest.skipUnless(_HAS_ARCHIVED_DAOLI, "archived v0 dependency: daoli.colanguage_runtime / tools/daoli.py")
class TestCoLanguageRuntimeAndCLI(unittest.TestCase):
    def test_complementary_disagreement_and_living_wen_open_locus_split(self) -> None:
        guard = CoLanguageGuard(agreement_threshold=Fraction(4, 5), residual_threshold=Fraction(1, 5), max_lexemes=8)
        r0 = guard.step({
            "step": 0,
            "h_sig": "H_A",
            "a_sig": "A_B",
            "ext_residual": "1/2",
            "lexeme": "L_ROOT",
            "human_text": "如是观之",
            "ai_text": "系统只看鲲，必盲其外",
        })
        self.assertEqual(r0["action"], "NON_POSSESSIVE_LEXICON_SPLIT")
        self.assertEqual(r0["minted_lexeme"], "L_1")
        self.assertTrue(r0["open_locus_active"])
        self.assertEqual(r0["open_locus_tag"], UNDECIDED_LOCUS_TAG)
        summ = guard.summary()
        self.assertEqual(summ["split_count"], 1)
        self.assertEqual(summ["lexeme_count"], 2)
        self.assertEqual(summ["eternal_certification"], ETERNAL_CERTIFICATION)
        self.assertEqual(summ["orientation_status"], ORIENTATION_STATUS)
        _assert_no_floats(self, summ)

    def test_sycophantic_collusion_never_fakes_split_and_saturation_triggers_wall_cl2(self) -> None:
        # Sycophantic collusion on step 0 (external_channel_present=True) MUST emit SYCOPHANTIC_COLLUSION_RISK,
        # NEVER NON_POSSESSIVE_LEXICON_SPLIT, and summary must be OBSTRUCTED_OR_ALARM even on 1-step window.
        g_col = CoLanguageGuard(agreement_threshold=Fraction(4, 5), residual_threshold=Fraction(1, 5), max_lexemes=8)
        r_col = g_col.step({"h_sig": "SAME", "a_sig": "SAME", "ext_residual": "3/4"})
        self.assertEqual(r_col["action"], "SYCOPHANTIC_COLLUSION_RISK")
        self.assertIsNone(r_col["minted_lexeme"])
        summ_col = g_col.summary()
        self.assertEqual(summ_col["split_count"], 0)
        self.assertEqual(summ_col["collusion_risk_count"], 1)
        self.assertEqual(summ_col["overall_status"], "OBSTRUCTED_OR_ALARM")

        # Unabsorbed agreement residual when rolling_agreement < agreement_threshold must still flag
        g_unabs = CoLanguageGuard(agreement_threshold=Fraction(4, 5), residual_threshold=Fraction(1, 5), max_lexemes=8)
        g_unabs.step({"h_sig": "H0", "a_sig": "A0", "ext_residual": "1/2"})
        r_unabs = g_unabs.step({"h_sig": "SAME", "a_sig": "SAME", "ext_residual": "3/4"})
        self.assertEqual(r_unabs["action"], "UNABSORBED_RESIDUAL_WHILE_AGREEING")
        self.assertEqual(g_unabs.summary()["overall_status"], "OBSTRUCTED_OR_ALARM")

        # WALL_CL1 + collusion
        s_cl1 = monitor_colanguage_stream([
            {"h_sig": "SAME", "a_sig": "SAME", "ext_residual": "3/4", "external_channel_present": False},
        ])
        self.assertEqual(s_cl1["wall_counts"]["WALL_CL1_NO_EXTERNAL_RESIDUAL"], 1)
        self.assertGreaterEqual(s_cl1["collusion_risk_count"], 1)
        self.assertEqual(s_cl1["overall_status"], "OBSTRUCTED_OR_ALARM")

        # WALL_CL2 triggered explicitly on budget saturation under high-residual disagreement
        s_cl2 = monitor_colanguage_stream([
            {"h_sig": "H0", "a_sig": "A0", "lexeme": "X0", "ext_residual": "1/2"},
            {"h_sig": "H1", "a_sig": "A1", "lexeme": "X0", "ext_residual": "1/2"},
        ], max_lexemes=2)
        self.assertGreater(s_cl2["wall_counts"]["WALL_CL2_OVER_FRAGMENTATION"], 0)

        # WALL_CL3 human atrophy
        s_cl3 = monitor_colanguage_stream([
            {"h_sig": "AI", "a_sig": "AI", "ext_residual": "1/2", "human_agency_intact": False},
        ])
        self.assertEqual(s_cl3["wall_counts"]["WALL_CL3_HUMAN_ATROPHY"], 1)
        self.assertEqual(s_cl3["split_count"], 0)

        # WALL_CL4 sub-threshold noise
        s_cl4 = monitor_colanguage_stream([
            {"h_sig": "H1", "a_sig": "A1", "ext_residual": "1/100"},
        ], residual_threshold=Fraction(1, 5))
        self.assertEqual(s_cl4["wall_counts"]["WALL_CL4_SUB_THRESHOLD_NOISE"], 1)
        self.assertEqual(s_cl4["split_count"], 0)

    def test_cli_demo_step_and_monitor(self) -> None:
        p_demo = _run_daoli("colanguage", "demo", "--json")
        self.assertEqual(p_demo.returncode, 0, p_demo.stderr)
        demo_data = json.loads(p_demo.stdout)
        _assert_no_floats(self, demo_data)
        self.assertEqual(demo_data["eternal_certification"], ETERNAL_CERTIFICATION)
        self.assertEqual(demo_data["orientation_status"], ORIENTATION_STATUS)
        self.assertEqual(
            demo_data["scenarios"]["complementary_split_with_open_locus"]["split_count"],
            2,
        )

        # Constructive split returns 0
        p_step_split = _run_daoli(
            "colanguage",
            "step",
            '{"h_sig":"H1","a_sig":"A2","ext_residual":"3/4","open_locus":true}',
            "--json",
        )
        self.assertEqual(p_step_split.returncode, 0, p_step_split.stderr)
        step_data = json.loads(p_step_split.stdout)
        self.assertEqual(step_data["step_result"]["action"], "NON_POSSESSIVE_LEXICON_SPLIT")

        # Sycophantic collusion step MUST return exit code 3 (obstructed)
        p_step_col = _run_daoli(
            "colanguage",
            "step",
            '{"h_sig":"SAME","a_sig":"SAME","ext_residual":"3/4"}',
            "--json",
        )
        self.assertEqual(p_step_col.returncode, 3, p_step_col.stderr)

        with tempfile.TemporaryDirectory() as td:
            stream = Path(td) / "stream.jsonl"
            stream.write_text(
                '{"h_sig":"SAME","a_sig":"SAME","ext_residual":"4/5","external_channel_present":false}\n',
                encoding="utf-8",
            )
            p_mon = _run_daoli("colanguage", "monitor", str(stream), "--json")
            self.assertEqual(p_mon.returncode, 3, p_mon.stderr)
            mon_data = json.loads(p_mon.stdout)
            self.assertEqual(mon_data["wall_counts"]["WALL_CL1_NO_EXTERNAL_RESIDUAL"], 1)
            self.assertEqual(mon_data["eternal_certification"], ETERNAL_CERTIFICATION)


if __name__ == "__main__":
    unittest.main()
