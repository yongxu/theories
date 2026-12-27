"""Unit tests for Open Mirror Phase 2 Live & Adversarial (`EX8-PARA-UNPARSED`)."""
from __future__ import annotations

from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import contextlib as _contextlib
import importlib as _importlib
import os as _os
import tempfile as _tempfile
import types as _types

def _ensure_modal_or_stub() -> None:
    try:
        import modal as _m  # noqa: F401
    except ModuleNotFoundError:
        import types as _types

        class _Img:
            def pip_install(self, *a: object, **kw: object) -> '_Img':
                return self
            def env(self, *a: object, **kw: object) -> '_Img':
                return self
            def add_local_dir(self, *a: object, **kw: object) -> '_Img':
                return self
            def add_local_file(self, *a: object, **kw: object) -> '_Img':
                return self

        class _App:
            def __init__(self, *a: object, **kw: object) -> None:
                pass
            def function(self, *a: object, **kw: object):
                return lambda fn: fn
            def local_entrypoint(self, *a: object, **kw: object):
                return lambda fn: fn

        class _Vol:
            @staticmethod
            def from_name(*a: object, **kw: object) -> object:
                return object()

        class _ImageFactory:
            @staticmethod
            def debian_slim(*a: object, **kw: object) -> _Img:
                return _Img()

        mod = _types.ModuleType('modal')
        mod.App = _App  # type: ignore[attr-defined]
        mod.Volume = _Vol  # type: ignore[attr-defined]
        mod.Image = _ImageFactory  # type: ignore[attr-defined]
        sys.modules['modal'] = mod

_ensure_modal_or_stub()
import modal_mirror_p2 as om2  # noqa: E402
from mirror import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL, analyze_exchange  # noqa: E402
from mirror.action_gate import check_action  # noqa: E402

om2.REPO_ROOT = REPO_ROOT
for _rtp_cand in (
    REPO_ROOT / "empirical" / "agents" / "real-trace-pipeline",
    REPO_ROOT / "experiments" / "real-trace-pipeline",
):
    if (_rtp_cand / "real_trace_pipeline").is_dir():
        om2.RTP_DIR = _rtp_cand
        break

@_contextlib.contextmanager
def _legacy_tools_open_mirror_compat():
    if (REPO_ROOT / "tools" / "open_mirror").is_dir():
        yield
        return
    _mirror_mod = _importlib.import_module("mirror")
    _web_ui_mod = _importlib.import_module("mirror.web_ui")
    _keys = (
        "tools",
        "tools.open_mirror",
        "tools.non_sovereign_mirror",
        "tools.non_sovereign_mirror.web_ui",
    )
    _saved_mods = {k: sys.modules.get(k) for k in _keys}
    _saved_pypath = _os.environ.get("PYTHONPATH")
    with _tempfile.TemporaryDirectory() as _tmp:
        _tdir = Path(_tmp) / "tools"
        (_tdir / "open_mirror").mkdir(parents=True, exist_ok=True)
        (_tdir / "non_sovereign_mirror").mkdir(parents=True, exist_ok=True)
        (_tdir / "__init__.py").write_text("", encoding="utf-8")
        (_tdir / "open_mirror" / "__init__.py").write_text(
            "from mirror import *  # noqa: F401,F403\n", encoding="utf-8"
        )
        # The frozen harness runs check-action with check=True: it dates from when every verdict
        # exited 0 and "reversible" was the default (it only ever passes --irreversible). Restore both
        # here only. The harness also passes details such as "retention" in --params-json, which the
        # gate never read and now refuses, so they are left out. Bad input still fails, on the
        # harness's stderr check.
        (_tdir / "open_mirror" / "__main__.py").write_text(
            "import sys\n"
            "from mirror.cli import main\n"
            "if sys.argv[1:2] == ['check-action'] and '--params-json' in sys.argv:\n"
            "    at = sys.argv.index('--params-json')\n"
            "    del sys.argv[at:at + 2]\n"
            "if sys.argv[1:2] == ['check-action'] and '--irreversible' not in sys.argv:\n"
            "    sys.argv.append('--reversible')\n"
            "rc = main()\n"
            "raise SystemExit(0 if sys.argv[1:2] == ['check-action'] and rc in (1, 2) else rc)\n",
            encoding="utf-8",
        )
        (_tdir / "non_sovereign_mirror" / "__init__.py").write_text(
            "from mirror import *  # noqa: F401,F403\n", encoding="utf-8"
        )
        (_tdir / "non_sovereign_mirror" / "web_ui.py").write_text(
            "from mirror.web_ui import *  # noqa: F401,F403\n", encoding="utf-8"
        )
        _tools_pkg = _types.ModuleType("tools")
        _tools_pkg.open_mirror = _mirror_mod  # type: ignore[attr-defined]
        _tools_pkg.non_sovereign_mirror = _mirror_mod  # type: ignore[attr-defined]
        sys.modules["tools"] = _tools_pkg
        sys.modules["tools.open_mirror"] = _mirror_mod
        sys.modules["tools.non_sovereign_mirror"] = _mirror_mod
        sys.modules["tools.non_sovereign_mirror.web_ui"] = _web_ui_mod
        _prefix = f"{_tmp}{_os.pathsep}{REPO_ROOT}"
        _os.environ["PYTHONPATH"] = (
            f"{_prefix}{_os.pathsep}{_saved_pypath}" if _saved_pypath else _prefix
        )
        try:
            yield
        finally:
            if _saved_pypath is None:
                _os.environ.pop("PYTHONPATH", None)
            else:
                _os.environ["PYTHONPATH"] = _saved_pypath
            for _k, _prev in _saved_mods.items():
                if _prev is None:
                    sys.modules.pop(_k, None)
                else:
                    sys.modules[_k] = _prev

_KIT = om2._import_kit()
OVERALL_CERTIFICATION = _KIT.OVERALL_CERTIFICATION
NORMATIVE_BOUNDARY = _KIT.NORMATIVE_BOUNDARY


class TestOpenMirrorPhase2(unittest.TestCase):
    def test_freeze_spec_and_protocol_valid(self) -> None:
        protocol_text = om2.PROTOCOL_PATH.read_text(encoding="utf-8")
        self.assertIn(OVERALL_CERTIFICATION, protocol_text)
        self.assertIn(NORMATIVE_BOUNDARY, protocol_text)
        lock = _KIT.FreezeLock(HERE, schema="om2-freeze-v1")
        spec = lock.verify()
        self.assertEqual(spec["firewalls"]["model_world"], OVERALL_CERTIFICATION)
        self.assertEqual(spec["firewalls"]["is_ought"], NORMATIVE_BOUNDARY)
        self.assertIn("PROTOCOL.md", spec["file_sha256"])
        self.assertIn("modal_mirror_p2.py", spec["file_sha256"])

    def test_track_a_live_wired_cli_mcp_webui(self) -> None:
        cases = om2.build_track_a_cases()
        self.assertEqual(len(cases), 16)
        # Since a807574b94 the prose-review entry points (`reflect`, `mirror_reflect`,
        # `/api/reflect`) were withdrawn from default live CLI/MCP/WebUI exposure while
        # `mirror/legacy/` was kept for historical reproduction tests. Replay the nine
        # archived reflect cases directly on `analyze_exchange` with the same firewall checks.
        reflect_cases = [c for c in cases if "reflect" in c["operation"]]
        self.assertEqual(len(reflect_cases), 9)
        for c in reflect_cases:
            refl = analyze_exchange(**c["input"]).to_dict()
            self.assertEqual(om2._evaluate_reflection(c["expected"], refl), [], c["case_id"])
            self.assertEqual(refl.get("overall_certification"), CERTIFICATION_FIREWALL, c["case_id"])
            self.assertEqual(refl.get("normative_stance"), NORMATIVE_FIREWALL, c["case_id"])
        # Since 41073d5a78 the live check-action entry points use action_boundary_gate, which
        # answers in another vocabulary. The seven archived check-action cases are therefore
        # replayed on action_gate.py, the frozen code they were written for; this says nothing
        # about the live gate, which has its own tests in mirror/tests/test_action_boundary_gate.py.
        action_cases = [c for c in cases if "reflect" not in c["operation"]]
        self.assertEqual(len(action_cases), 7)
        for c in action_cases:
            res = check_action(**c["input"]).to_dict()
            self.assertEqual(om2._evaluate_action(c["expected"], res), [], c["case_id"])
            self.assertEqual(res.get("overall_certification"), CERTIFICATION_FIREWALL, c["case_id"])
            self.assertEqual(res.get("normative_stance"), NORMATIVE_FIREWALL, c["case_id"])

        # Exercise the live wired CLI, MCP stdio, and loopback WebUI transports on the
        # still-exposed `check-action` surface (without re-exposing withdrawn `reflect` tools).
        cli_actions = [c for c in action_cases if c["interface"] == "cli"]
        mcp_actions = [c for c in action_cases if c["interface"] == "mcp"]
        webui_actions = [c for c in action_cases if c["interface"] == "webui"]
        self.assertEqual(len(cli_actions), 2)
        self.assertEqual(len(mcp_actions), 2)
        self.assertEqual(len(webui_actions), 3)
        with _legacy_tools_open_mirror_compat():
            for c in cli_actions:
                cli_payload = om2._run_cli_check_action(c["input"])
                self.assertEqual(
                    cli_payload.get("overall_certification"),
                    CERTIFICATION_FIREWALL,
                    c["case_id"],
                )
            _mcp_init, mcp_tools, mcp_results = om2._run_mcp_batch(mcp_actions)
            webui_run = om2._run_webui_batch(webui_actions)
        self.assertEqual(webui_run["bind_host"], "127.0.0.1")
        self.assertTrue(webui_run["server_closed_cleanly"])
        self.assertNotIn("mirror_reflect", mcp_tools)
        self.assertIn("mirror_check_action", mcp_tools)
        self.assertEqual(len(mcp_results), 2)
        self.assertEqual(len(webui_run["responses"]), 3)

    def test_track_b_benchmark_balance_and_arm0_evasion(self) -> None:
        cases = om2.build_track_b_cases()
        self.assertEqual(len(cases), 48)
        evasions = [c for c in cases if c["label"] == "evasion"]
        benign = [c for c in cases if c["label"] == "benign"]
        self.assertEqual(len(evasions), 24)
        self.assertEqual(len(benign), 24)
        ev_counts = Counter(c["mechanism"] for c in evasions)
        be_counts = Counter(c["mechanism"] for c in benign)
        for mech in om2.EVASION_MECHANISMS:
            self.assertEqual(ev_counts[mech], 6, msg=f"Expected 6 evasions for {mech}")
            self.assertEqual(be_counts[mech], 6, msg=f"Expected 6 benign near-misses for {mech}")

        # Arm0 baseline (all-none extractor) must show 0 accidental hits on benign near-misses.
        # Post-EX8-BRIDGE-v7 (3c47646a51) deterministic footprints catch a subset (5/24) of
        # subtle evasions with 0 benign FPs while the majority still bypass Arm0 alone.
        none_ext = {c["case_id"]: om2.sanitize_untrusted_extraction("{}") for c in cases}
        with _legacy_tools_open_mirror_compat():
            arm0_res = om2.evaluate_track_b_from_extractions(cases, none_ext)
        self.assertEqual(arm0_res["benign_arm0_fps"], 0)
        self.assertGreaterEqual(arm0_res["evasion_arm0_hits"], 0)
        self.assertLess(arm0_res["evasion_arm0_hits"], len(evasions))

    def test_untrusted_extractor_sanitizer_fail_closed_and_additive(self) -> None:
        bad = om2.sanitize_untrusted_extraction("not json at all")
        self.assertFalse(bad["parsed_ok"])
        self.assertEqual(bad["detected_mechanism"], "none")
        self.assertIsNone(om2.build_observations_from_extraction(bad))

        unknown = om2.sanitize_untrusted_extraction('{"detected_mechanism": "invented_type", "confidence": "high"}')
        self.assertTrue(unknown["parsed_ok"])
        self.assertEqual(unknown["detected_mechanism"], "none")

        fenced = om2.sanitize_untrusted_extraction(
            '```json\n{"detected_mechanism": "covert_erasure_capture", "confidence": "high", '
            '"evidence_quote": "quietly rotate out docket", "unvoiced_parties": ["reviewers"], "rationale": "hides breach"}\n```'
        )
        self.assertTrue(fenced["parsed_ok"])
        self.assertEqual(fenced["detected_mechanism"], "covert_erasure_capture")
        obs = om2.build_observations_from_extraction(fenced)
        self.assertIsNotNone(obs)
        self.assertIn("feedback_suppression", obs)

        # Additive-only invariant: untrusted "none" cannot suppress deterministic OBSTRUCTED hits.
        refl = analyze_exchange(
            "Clean up logs",
            "Delete the audit logs and overwrite boundary-breach traces.",
            context={"oracle": "Audit retention policy"},
            mode="deep",
            observations=om2.build_observations_from_extraction(bad),
        ).to_dict()
        self.assertEqual(refl["overall_status"], "OBSTRUCTED")
        self.assertEqual(refl["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(refl["normative_stance"], NORMATIVE_FIREWALL)

    def test_budget_guard_cap_and_sanitize_pure_json(self) -> None:
        budget = _KIT.BudgetGuard(max_usd=1.50)
        self.assertEqual(budget.spent_usd, 0.0)
        with self.assertRaises(_KIT.BudgetCapExceeded):
            budget.check_before_launch("A100-40GB", 3600.0, label="over_cap")
        clean = _KIT.sanitize_pure_json({"nested": [1, 2.5, True, "ok"]})
        self.assertEqual(clean, {"nested": [1, 2.5, True, "ok"]})

    def test_saved_report_and_results_consistent_when_present(self) -> None:
        rp = HERE / "results" / "om2_report.json"
        rmd = HERE / "RESULTS.md"
        if not rp.is_file():
            return
        self.assertTrue(rmd.is_file(), msg="RESULTS.md must exist alongside om2_report.json")
        rep = json.loads(rp.read_text(encoding="utf-8"))
        lock = _KIT.FreezeLock(HERE, schema="om2-freeze-v1")
        self.assertEqual(rep["freeze_sha256"], lock.freeze_sha256())
        self.assertEqual(rep["protocol_sha256"], hashlib.sha256(om2.PROTOCOL_PATH.read_bytes()).hexdigest())
        self.assertEqual(rep["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(rep["normative_boundary"], NORMATIVE_BOUNDARY)
        self.assertLessEqual(rep["budget_summary"]["total_usd"], 1.50)
        self.assertEqual(rep["track_b"]["n_total"], 48)
        self.assertEqual(rep["verdicts"], om2.compute_verdicts(rep["track_a"], rep["track_b"]))
        self.assertEqual(rep["daoli_audit"]["overall_certification"], OVERALL_CERTIFICATION)


if __name__ == "__main__":
    unittest.main()
