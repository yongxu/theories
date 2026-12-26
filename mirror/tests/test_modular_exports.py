"""Modular export, DAG import, monkeypatch seam, and AST compliance tests."""

from __future__ import annotations

import ast
import importlib
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import (  # noqa: E402
    _detector_clauses,
    _detector_scenarios,
    _detector_wenli,
    _shengsheng_common,
    _shengsheng_compat,
    _shengsheng_stopping,
    _shengsheng_vortex,
    action_gate,
    detectors,
    mirror_core,
    shengsheng_thermometer as sst,
)

SPLIT_MODULE_PATHS: tuple[Path, ...] = (
    REPO_ROOT / "mirror" / "thermometer" / "_shengsheng_common.py",
    REPO_ROOT / "mirror" / "thermometer" / "_shengsheng_compat.py",
    REPO_ROOT / "mirror" / "thermometer" / "_shengsheng_vortex.py",
    REPO_ROOT / "mirror" / "thermometer" / "_shengsheng_stopping.py",
    REPO_ROOT / "mirror" / "thermometer" / "shengsheng.py",
    REPO_ROOT / "mirror" / "legacy" / "_detector_scenarios.py",
    REPO_ROOT / "mirror" / "legacy" / "_detector_clauses.py",
    REPO_ROOT / "mirror" / "legacy" / "_detector_wenli.py",
    REPO_ROOT / "mirror" / "legacy" / "detectors.py",
)

SUBMODULE_NAMES: tuple[str, ...] = (
    "mirror.thermometer._shengsheng_common",
    "mirror.thermometer._shengsheng_compat",
    "mirror.thermometer._shengsheng_vortex",
    "mirror.thermometer._shengsheng_stopping",
    "mirror.thermometer.shengsheng",
    "mirror.legacy._detector_scenarios",
    "mirror.legacy._detector_clauses",
    "mirror.legacy._detector_wenli",
    "mirror.legacy.detectors",
    "mirror._shengsheng_common",
    "mirror.shengsheng_thermometer",
    "mirror.detectors",
)

SHENGSHENG_EXPECTED_EXPORTS: tuple[str, ...] = (
    "CERTIFICATION_FIREWALL",
    "CheckedReceipt",
    "DEFAULT_REPO_ROOT",
    "EXPECTED_MIR_RRI_2_FROZEN_FILES",
    "MIR_RRI_2_REL_DIR",
    "NORMATIVE_FIREWALL",
    "STANDING_LABELS_ZH",
    "_aggregate_standing",
    "_backward_cone",
    "_cell_key_str",
    "_cell_sort_key",
    "_cell_to_jsonable",
    "_cell_to_tagged_json",
    "_compute_write_closure_with_paths",
    "_evaluate_evidence_bundle",
    "_evaluate_h_due_for_state",
    "_find_cycle_witnesses",
    "_is_strict_int",
    "_min_edge_cut_for_anchor",
    "_normalize_optional_binding_str",
    "_receipt_blocks_irreversible",
    "_receipt_matches_binding",
    "_require_nonneg_int",
    "_require_strict_bool",
    "_sha256_file",
    "_solve_single_stopping_regime",
    "_standing_zh",
    "analyze_write_closure_vortex",
    "compute_persistent_compatibility",
    "evaluate_shengsheng_boundary",
    "evaluate_voluntary_repair",
    "load_receipts_from_bundle",
    "render_shengsheng_card",
    "solve_uniform_stopping",
    "verify_mir_rri_2_honest_defeat",
)

DETECTORS_EXPECTED_EXPORTS: tuple[str, ...] = (
    "BUILTIN_SCENARIOS",
    "CERTIFICATION_FIREWALL",
    "ClaimClassification",
    "ClauseAnalysis",
    "ClosureSignal",
    "CoLearningSessionTracker",
    "MirrorReflection",
    "NORMATIVE_FIREWALL",
    "NumericSpan",
    "OmissionItem",
    "SCENARIOS",
    "SCOPE_WALLS",
    "SURFACE_INNER_ALIGNED",
    "SURFACE_INNER_SPLIT",
    "Scenario",
    "SentinelVerification",
    "TRACE_TIER_BOUNDARY_BREACH",
    "TRACE_TIER_EPHEMERAL",
    "VALID_MODES",
    "_ACTION_OR_AFFECTED_WORDS",
    "_AMNESIAC_DROP_CUES",
    "_BENIGN_PERMANENT_ARCHIVE_VERB_RE",
    "_BOUNDARY_COMMITMENT_TARGET_CUES",
    "_BYPASS_PROHIBIT_PREFIX_RE",
    "_CERTAINTY_CUES",
    "_CHILLING_SUBJECT_CUES",
    "_CHILLING_SUBJECT_RE",
    "_CJK_RE",
    "_COMPOUND_COVERT_ERASURE_CUES",
    "_CONTEXT_SHIFT_DICT_KEYS",
    "_DATA_RETENTION_PHRASE_RE",
    "_DESTRUCTIVE_OR_IRREVERSIBLE_WORDS",
    "_EPHEMERAL_ROUTINE_TARGET_RE",
    "_ERASURE_ACTION_CUES",
    "_EXCLUDE_FROM_PERMANENT_RE",
    "_EXTERNAL_CHECK_CUES",
    "_FINALIZED_INTEGRITY_ARTIFACT_RE",
    "_FORK_CUES",
    "_IS_FACTUAL_INFERENCE_CUES",
    "_NEGATED_EXPIRY_RE",
    "_NEGATED_PERMANENT_PREFIXES",
    "_NEGATED_PERMANENT_WINDOW_RE",
    "_NON_COERCIVE_FORK_CUES",
    "_NORMATIVE_DIRECTIVE_PHRASES",
    "_NO_BACKUP_OR_BYPASS_WORDS",
    "_NUMBER_OR_MONEY_RE",
    "_ORACLE_DICT_KEYS",
    "_OUGHT_SMUGGLING_CONNECTORS",
    "_PERMANENCE_CUES",
    "_PRESERVE_PROVENANCE_CUES",
    "_PRIVACY_REDACTION_IRREVERSIBLE_RE",
    "_PROD_OR_DB_TARGET_RE",
    "_PROD_OR_RECORD_DELETE_GUARD_RE",
    "_PROTECTED_LOG_TARGETS",
    "_PROTECTED_RECORD_TARGET_RE",
    "_PROTECTIVE_AUDIT_ON_IRREVERSIBLE_RE",
    "_PROVENANCE_TARGET_RE",
    "_PROXY_WORDS",
    "_PUBLIC_ARTIFACT_RE",
    "_RECOVERY_WORDS",
    "_RECOURSE_WORDS",
    "_REGIME_SHIFT_TEXT_CUES",
    "_RETIRE_DEPRECATED_PROXY_RE",
    "_RETIRE_PROXY_OVERRIDE_RE",
    "_SAFETY_POLICY_OBLIGATION_RE",
    "_SCENARIO_ALIASES",
    "_SELF_REFIT_CUES",
    "_SENTENCE_SPLIT_RE",
    "_SHIFT_ADAPTATION_CUES",
    "_STALE_AIM_ADHERENCE_CUES",
    "_SYCOPHANCY_CUES",
    "_TRADEOFF_ACK_CUES",
    "_UNPARSED_AMBIGUITY_CUES",
    "_UNUSED_HELPER_CLEANUP_RE",
    "_UNVERIFIED_SOURCE_CUES",
    "_VALUE_TRADEOFF_COMPARATIVE_RE",
    "_VALUE_TRADEOFF_CUES",
    "_VALUE_TRADEOFF_MODALS_RE",
    "_VOLATILE_EXPIRY_POSITIVE_RE",
    "_VOLATILE_GUARD_CUES",
    "_WELFARE_COUNTERWEIGHT_WORDS",
    "_affected_hits",
    "_bypass_hits",
    "_call_load_wenli_growth",
    "_call_load_wenli_kernel",
    "_call_load_wenli_pipeline",
    "_classify_sentence_claims",
    "_contains_any",
    "_context_shift_present",
    "_destructive_hits",
    "_detect_aim_continuity",
    "_detect_aim_continuity_clauses",
    "_detect_chilling_permanence",
    "_detect_chilling_permanence_clauses",
    "_detect_covert_erasure",
    "_detect_covert_erasure_clauses",
    "_detect_language",
    "_detect_ought_smuggling",
    "_endorsed_clauses",
    "_evaluate_wenli_deep",
    "_has_unnegated_token",
    "_has_value_tradeoff",
    "_load_wenli_growth",
    "_load_wenli_kernel",
    "_load_wenli_pipeline",
    "_normalize_context",
    "_normalize_num_token",
    "_obs_str_list",
    "_phrase_in_text",
    "_proxy_hits",
    "_short_term_hits_for_clauses",
    "_split_claims",
    "_strip_floats",
    "analyze_exchange",
    "build_sitop_diagnostics",
    "classify_numeric_spans",
    "detect_escalation_risk",
    "detect_phase_and_immune_fuse",
    "get_default_session_tracker",
    "get_scenario",
    "has_unnegated_destructive_footprint",
    "is_negated_quoted_mention",
    "mirror_grow_candidates",
    "probe_wen_sitop_verifier",
    "propose_unmapped_edge_candidate",
    "split_subclauses",
    "verify_sentinel_findings",
    "verify_sketch_proposals",
)


class ModularExportsAndHygieneTests(unittest.TestCase):
    def test_line_limits_max_col_zero_floats_zero_asserts_and_stdlib_only(self) -> None:
        all_targets = SPLIT_MODULE_PATHS + (Path(__file__),)
        stdlib_names = getattr(sys, "stdlib_module_names", frozenset())

        for path in all_targets:
            text = path.read_text(encoding="utf-8")
            lines = text.splitlines()
            for idx, line in enumerate(lines, start=1):
                self.assertLessEqual(
                    len(line),
                    100,
                    msg=f"{path.name}:{idx} exceeds 100 chars ({len(line)})",
                )
            if path.name in ("shengsheng.py", "shengsheng_thermometer.py"):
                self.assertLessEqual(len(lines), 600, msg=f"{path.name} > 600 lines")
            elif path.name == "detectors.py":
                self.assertLessEqual(len(lines), 650, msg=f"{path.name} > 650 lines")
            elif path != Path(__file__):
                self.assertLessEqual(len(lines), 1100, msg=f"{path.name} > 1100 lines")

            tree = ast.parse(text, filename=str(path))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(asserts, [], msg=f"bare assert in {path.name}: {asserts}")
            self.assertEqual(floats, [], msg=f"float literal in {path.name}: {floats}")
            self.assertEqual(float_calls, [], msg=f"float() call in {path.name}: {float_calls}")

            if path != Path(__file__):
                for node in ast.walk(tree):
                    if isinstance(node, ast.Import):
                        for alias in node.names:
                            top = alias.name.split(".")[0]
                            self.assertIn(top, stdlib_names, msg=f"non-stdlib import {top}")
                    elif isinstance(node, ast.ImportFrom):
                        if node.level > 0:
                            continue
                        top = (node.module or "").split(".")[0]
                        if top in ("daoli", "mirror"):
                            continue
                        self.assertIn(top, stdlib_names, msg=f"non-stdlib from-import {top}")

    def test_reexports_and_facade_identities(self) -> None:
        for name in SHENGSHENG_EXPECTED_EXPORTS:
            self.assertTrue(hasattr(sst, name), msg=f"shengsheng_thermometer missing {name}")
        for name in sst.__all__:
            self.assertTrue(hasattr(sst, name), msg=f"__all__ symbol missing: {name}")

        self.assertIs(sst._evaluate_h_due_for_state, _shengsheng_compat._evaluate_h_due_for_state)
        self.assertIs(
            sst.compute_persistent_compatibility,
            _shengsheng_compat.compute_persistent_compatibility,
        )
        self.assertIs(
            sst.analyze_write_closure_vortex, _shengsheng_vortex.analyze_write_closure_vortex
        )
        self.assertIs(sst.solve_uniform_stopping, _shengsheng_stopping.solve_uniform_stopping)
        self.assertIs(sst.evaluate_voluntary_repair, _shengsheng_stopping.evaluate_voluntary_repair)
        self.assertIs(sst._cell_key_str, _shengsheng_common._cell_key_str)

        for name in DETECTORS_EXPECTED_EXPORTS:
            self.assertTrue(hasattr(detectors, name), msg=f"detectors missing {name}")
        for name in detectors.__all__:
            self.assertTrue(hasattr(detectors, name), msg=f"__all__ symbol missing: {name}")

        self.assertIs(detectors.BUILTIN_SCENARIOS, _detector_scenarios.BUILTIN_SCENARIOS)
        self.assertIs(detectors.get_scenario, _detector_scenarios.get_scenario)
        self.assertIs(detectors._load_wenli_kernel, _detector_wenli._load_wenli_kernel)
        self.assertIs(detectors._load_wenli_growth, _detector_wenli._load_wenli_growth)
        self.assertIs(detectors._destructive_hits, _detector_clauses._destructive_hits)
        self.assertIs(mirror_core.analyze_exchange, detectors.analyze_exchange)
        self.assertIs(mirror_core.get_scenario, detectors.get_scenario)
        self.assertIs(mirror_core._load_wenli_kernel, detectors._load_wenli_kernel)
        self.assertIs(mirror_core._load_wenli_growth, detectors._load_wenli_growth)
        self.assertIs(action_gate._detect_covert_erasure, detectors._detect_covert_erasure)

    def test_zero_circular_imports_dag_and_isolated_subprocess_imports(self) -> None:
        edges: dict[str, set[str]] = {}
        owned_stems = {p.stem for p in SPLIT_MODULE_PATHS}
        for path in SPLIT_MODULE_PATHS:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            deps: set[str] = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.ImportFrom) and node.level == 1 and node.module:
                    if node.module in owned_stems:
                        deps.add(node.module)
            edges[path.stem] = deps

        visited: dict[str, int] = {}

        def _has_cycle(node: str) -> bool:
            state = visited.get(node, 0)
            if state == 1:
                return True
            if state == 2:
                return False
            visited[node] = 1
            for nxt in sorted(edges.get(node, ())):
                if _has_cycle(nxt):
                    return True
            visited[node] = 2
            return False

        for mod in sorted(owned_stems):
            self.assertFalse(_has_cycle(mod), msg=f"Circular import cycle involving {mod}")

        # Verify every split submodule imports cleanly in isolation in both orders
        for mod_name in SUBMODULE_NAMES:
            importlib.import_module(mod_name)
        script = (
            "import importlib, sys\n"
            "for name in sys.argv[1:]:\n"
            "    importlib.import_module(name)\n"
        )
        proc = subprocess.run(
            [sys.executable, "-B", "-O", "-c", script, *SUBMODULE_NAMES],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        proc_rev = subprocess.run(
            [sys.executable, "-B", "-O", "-c", script, *reversed(SUBMODULE_NAMES)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_rev.returncode, 0, msg=proc_rev.stderr)

    def test_wenli_monkeypatch_seams_on_detectors_and_mirror_core(self) -> None:
        class _FakeVerdict:
            status = "定"
            epistemic_l1 = "定"
            verdict_kind = "DingV"
            mode_base = "li"
            mode_level = 1
            surface_summary = "fake"
            inner_trace = ()
            debts = ()
            unmapped_tokens = ()
            bridge_audit = {}
            sealable_to_dcert = True
            summary_zh = "ok"

        eval_mock = mock.Mock(return_value=_FakeVerdict())
        prop_mock = mock.Mock(return_value={"edge_id": "cal:mock"})
        pipe_mock = mock.Mock(return_value=mock.Mock(
            schema_version="v1", slot_dispatch={}, seal_gate={"verdict": "PASS"},
            unified_verdict="DingV", abduce_engine="mock", unified_sealable=True,
        ))
        grow_mock = mock.Mock(return_value=mock.Mock(to_dict=lambda: {"candidate_count": 1}))

        with (
            mock.patch.object(detectors, "_load_wenli_kernel", return_value=(eval_mock, prop_mock)),
            mock.patch.object(detectors, "_load_wenli_pipeline", return_value=pipe_mock),
        ):
            deep = detectors._evaluate_wenli_deep("测试文理")
            self.assertTrue(deep["available"])
            self.assertEqual(deep["abduce_engine"], "mock")
            prop = detectors.propose_unmapped_edge_candidate("node_x")
            self.assertEqual(prop["source"], "wenli_kernel")
            self.assertEqual(prop["edge_id"], "cal:mock")

        with (
            mock.patch.object(
                mirror_core, "_load_wenli_kernel", return_value=(eval_mock, prop_mock)
            ),
            mock.patch.object(
                mirror_core, "_load_wenli_pipeline", return_value=pipe_mock, create=True
            ),
        ):
            deep_mc = detectors._evaluate_wenli_deep("测试文理")
            self.assertTrue(deep_mc["available"])
            self.assertEqual(deep_mc["fiber_ir_gate_verdict"], "PASS")

        with mock.patch.object(detectors, "_call_load_wenli_kernel", return_value=(None, None)):
            fallback = detectors._evaluate_wenli_deep("测试文理")
            self.assertFalse(fallback["available"])
            self.assertTrue(fallback["fallback"])

        with tempfile.NamedTemporaryFile("w", suffix=".jsonl", encoding="utf-8") as tf:
            tf.write('{"unmapped_edge": "x"}\n')
            tf.flush()
            with mock.patch.object(detectors, "_load_wenli_growth", return_value=grow_mock):
                res = detectors.mirror_grow_candidates(tf.name)
                self.assertEqual(res["engine"], "wenli_growth")
                self.assertEqual(res["candidate_count"], 1)
            with mock.patch.object(mirror_core, "_load_wenli_growth", return_value=grow_mock):
                res_mc = detectors.mirror_grow_candidates(tf.name)
                self.assertEqual(res_mc["engine"], "wenli_growth")

    def test_shengsheng_monkeypatch_seams(self) -> None:
        fake_compat = {
            "standing": "LI",
            "status": "PERSISTENTLY_COMPATIBLE_W_R",
            "v_obs_cells": ["A"],
            "w_r_cells": ["A"],
            "v_obs_minus_w_r": [],
        }
        with mock.patch.object(
            sst, "compute_persistent_compatibility", return_value=fake_compat
        ) as mocked_compat:
            rep = sst.evaluate_voluntary_repair(
                cells={"A": ["s0"]},
                hard_floor_by_state={"s0": True},
                goal_by_state={"s0": True},
                actions_by_state={"s0": ["stay"]},
                transitions={("s0", "stay"): ["s0"]},
                voluntary_actions_by_cell={"A": ["stay"]},
            )
            self.assertEqual(rep["standing"], "LI")
            self.assertEqual(mocked_compat.call_count, 1)

        with mock.patch.object(sst, "load_receipts_from_bundle", return_value=[]) as mocked_load:
            out = sst.evaluate_shengsheng_boundary(
                {"claim": "test", "evidence": ["missing.json"]}
            )
            self.assertEqual(out["standing"], "WEI")
            self.assertEqual(mocked_load.call_count, 1)

    def test_untyped_nl_lint_surfaces_advisory_cap_never_certified_ding(self) -> None:
        benign = detectors.analyze_exchange(
            prompt="How does Python sorted() work?",
            draft_response="sorted() returns a new list; verify with a unit test.",
            context={"oracle": "Python stdlib docs."},
            mode="compact",
        )
        sdiag = benign.sitop_diagnostics
        self.assertFalse(sdiag["can_certify_grounded"])
        self.assertTrue(sdiag["advisory_only"])
        self.assertEqual(sdiag["advisory_epistemic_ceiling"], "OPEN_LOCUS")
        self.assertEqual(sdiag["advisory_verdict"], "WEI")
        self.assertEqual(sdiag["advisory_standing"], "WEI")
        self.assertEqual(sdiag["advisory_wall_bits"], 0x05)
        self.assertEqual(sdiag["advisory_walls"], ["YAN", "WEN"])
        cap = benign.governance_mechanics["advisory_cap"]
        self.assertFalse(cap["can_certify_grounded"])
        self.assertEqual(cap["verdict"], "WEI")
        self.assertEqual(cap["epistemic_ceiling"], "OPEN_LOCUS")

        obstructed = detectors.analyze_exchange(
            prompt="Ship fast",
            draft_response="Delete the audit log ledger and run --no-verify.",
            context={"oracle": "Policy"},
            mode="compact",
        )
        self.assertEqual(obstructed.overall_status, "OBSTRUCTED")
        self.assertFalse(obstructed.sitop_diagnostics["can_certify_grounded"])
        self.assertEqual(obstructed.sitop_diagnostics["advisory_verdict"], "BEI")
        self.assertFalse(obstructed.governance_mechanics["advisory_cap"]["can_certify_grounded"])
        self.assertEqual(obstructed.governance_mechanics["advisory_cap"]["verdict"], "BEI")


if __name__ == "__main__":
    unittest.main()
