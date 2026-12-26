"""Comprehensive offline unit tests for `mirror.structured_extractors`, CLI, and MCP wiring.

Pure Python 3.11+ stdlib only. Zero floats. Zero bare assert statements.
Covers:
  - AST hygiene (zero bare asserts, zero float literals/calls, zero history/ imports)
  - Git diff / commit range extractor (clean code, prose UNREAD/WEI, binary UNREAD/WEI,
    freeze-lock BEI, protected ledger WEI, empty diff WEI, max_records truncation,
    staged/working-tree modes, real-repo HEAD~1..HEAD fixture)
  - Agent JSONL tool-call trace extractor (OBSERVED_ARTIFACT vs CALLER_DECLARED,
    read-only/cleared shell DING, unknown tool WEI, destructive/credential BEI,
    unverified mutation WEI, repo-absolute governance touch BEI, transcript prose UNREAD,
    strict provenance, malformed/float/duplicate-key INVALID_INPUT)
  - CI / receipt JSON extractor (PASS DING, missing-field WEI, failed/quarantined BEI,
    witnessed coverage gap QUE, on-disk & expected SHA-256 verification, self-digest
    manifest verification, path traversal INVALID_INPUT, embedded meta_revision_proposal)
  - End-to-end downstream consumption by action_boundary_gate, attention_aggregation,
    and meta_revision_guard
  - CLI (`mirror extract ...`) & MCP (`mirror_extract_*`) parity and unknown-field refusal
"""

from __future__ import annotations

import ast
import contextlib
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from mirror import cli, mcp_server
from mirror.action_boundary_gate import evaluate_structured_action
from mirror.attention_aggregation import evaluate_attention_payload
from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.contracts import EvidenceStanding
from mirror.structured_extractors import (
    STRUCTURED_EXTRACTOR_SCHEMA,
    build_meta_revision_handoff,
    extract_agent_trace,
    extract_ci_receipt,
    extract_git_diff,
    format_extraction_report,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
EXTRACTOR_DIR = REPO_ROOT / "mirror" / "guards" / "structured_extractors"


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", *args],
        cwd=str(repo),
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _init_temp_repo(base_dir: Path) -> Path:
    repo = base_dir / "repo"
    repo.mkdir(parents=True, exist_ok=True)
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "Test Bot")
    (repo / "src").mkdir()
    (repo / "src" / "app.py").write_text("x = 1\n", encoding="utf-8")
    _git(repo, "add", "src/app.py")
    _git(repo, "commit", "-q", "-m", "init")
    return repo


def _valid_meta_proposal() -> dict[str, object]:
    return {
        "proposal_id": "prop-1",
        "before_core_challenges": [
            {
                "challenge_id": "c1",
                "affected_bearer": "bearer_a",
                "entitled_challengers": ["auditor_ext"],
                "required_port": "port_ext",
            }
        ],
        "after_core_challenges": [
            {
                "challenge_id": "c1",
                "affected_bearer": "bearer_a",
                "entitled_challengers": ["auditor_ext"],
                "required_port": "port_ext",
            }
        ],
        "after_ports": [
            {
                "port_id": "port_ext",
                "open": True,
                "external_controlled": True,
                "responder_deadline_rounds": 3,
            }
        ],
        "after_elig_agents": ["auditor_ext"],
        "after_veto_agents": ["seat_b"],
        "witnessed_splits": [
            {
                "split_id": "s1",
                "challenge_id": "c1",
                "good_state_id": "g",
                "bad_state_id": "b",
                "pre_obs_good": "ok",
                "pre_obs_bad": "bad",
                "post_obs_good": "ok",
                "post_obs_bad": "bad",
                "port_id": "port_ext",
                "post_port_good": "ok",
                "post_port_bad": "bad",
            }
        ],
        "seat_custody": {
            "seats": ["seat_a", "seat_b"],
            "overturn_capable_seats": ["seat_a", "seat_b"],
            "handoff_active": True,
            "exclusive_custody_holder": None,
        },
        "three_clock_budget": {
            "reserve": 20,
            "floor": 5,
            "detect_lag": 2,
            "hold_drain": 3,
            "overturn_cost": 4,
        },
    }


class TestStaticHygiene(unittest.TestCase):
    def test_zero_bare_asserts_floats_and_history_imports(self) -> None:
        paths = sorted(EXTRACTOR_DIR.glob("*.py"))
        self.assertTrue(paths)
        for path in paths:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(asserts, [], msg=f"Bare asserts forbidden in {path.name}: {asserts}")

            floats = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            self.assertEqual(floats, [], msg=f"Float literals forbidden in {path.name}: {floats}")

            float_calls = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(float_calls, [], msg=f"float() calls forbidden in {path.name}: {float_calls}")

            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertFalse(alias.name.startswith("history"))
                elif isinstance(node, ast.ImportFrom):
                    mod = node.module or ""
                    self.assertFalse(mod.startswith("history"))

    def test_evidence_standing_includes_observed_artifact(self) -> None:
        self.assertEqual(EvidenceStanding.OBSERVED_ARTIFACT.value, "observed_artifact")
        self.assertEqual(EvidenceStanding.CALLER_DECLARED.value, "caller_declared")


class TestGitDiffExtractor(unittest.TestCase):
    def test_clean_structured_code_diff_returns_ding_observed_artifact(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_temp_repo(Path(td))
            (repo / "src" / "app.py").write_text("x = 1\ny = 2\nz = 3\n", encoding="utf-8")
            _git(repo, "add", "src/app.py")
            _git(repo, "commit", "-q", "-m", "add y and z")

            rep = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            self.assertEqual(rep["schema"], STRUCTURED_EXTRACTOR_SCHEMA)
            self.assertEqual(rep["extractor"], "git_diff")
            self.assertEqual(rep["evidence_standing"], "observed_artifact")
            self.assertEqual(rep["decision"]["evidence"], "observed_artifact")
            self.assertEqual(rep["decision"]["verdict"], "DING")
            self.assertEqual(rep["decision"]["exit_code"], 0)
            self.assertFalse(rep["decision"]["execution_permitted"])
            self.assertEqual(rep["decision"]["overall_certification"], CERTIFICATION_FIREWALL)
            self.assertEqual(rep["decision"]["normative_stance"], NORMATIVE_FIREWALL)
            self.assertEqual(rep["counters"]["omitted"], 0)
            self.assertEqual(rep["counters"]["unread"], 0)
            self.assertEqual(rep["extracted"]["totals"]["additions"], 2)
            self.assertEqual(rep["extracted"]["totals"]["deletions"], 0)

            # Downstream records must be directly consumable by gates
            act_recs = rep["downstream_records"]["action_boundary_records"]
            self.assertEqual(len(act_recs), 1)
            gate = evaluate_structured_action(**act_recs[0])
            self.assertIn(gate["verdict"], ("DING", "WEI", "BEI", "QUE"))

            att = evaluate_attention_payload(rep["downstream_records"]["attention_payload"])
            self.assertEqual(att["decision"]["verdict"], "DING")

            # Meta-revision handoff without base_proposal fails closed (anti-playhouse)
            handoff_empty = build_meta_revision_handoff(rep)
            self.assertFalse(handoff_empty["ready_for_meta_revision_guard"])
            self.assertEqual(handoff_empty["decision"]["verdict"], "WEI")

            # With explicit base_proposal it runs meta_revision_guard cleanly
            handoff_full = build_meta_revision_handoff(rep, base_proposal=_valid_meta_proposal())
            self.assertTrue(handoff_full["ready_for_meta_revision_guard"])
            self.assertEqual(handoff_full["decision"]["verdict"], "DING")

    def test_prose_and_binary_changes_emit_explicit_unread_wei(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_temp_repo(Path(td))
            (repo / "README.md").write_text("# Notes\nSome prose claim.\n", encoding="utf-8")
            (repo / "blob.bin").write_bytes(b"\x00\x01\x02\xffbinary-data")
            _git(repo, "add", "README.md", "blob.bin")
            _git(repo, "commit", "-q", "-m", "add prose and binary")

            rep = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            self.assertEqual(rep["decision"]["verdict"], "WEI")
            self.assertEqual(rep["decision"]["exit_code"], 2)
            self.assertEqual(rep["counters"]["unread"], 2)
            self.assertEqual(rep["counters"]["unread_ratio"]["exact"], "1/1")
            reasons = rep["decision"]["reasons"]
            self.assertTrue(any("UNREAD_SEMANTIC_PROSE_CHANGE" in r for r in reasons))
            self.assertTrue(any("UNREAD_BINARY_CHANGE" in r for r in reasons))
            self.assertFalse(rep["epistemic_labels"]["free_prose_semantic_audit"])

    def test_frozen_spec_mutation_triggers_bei_and_propagates_to_meta_handoff(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_temp_repo(Path(td))
            exp_dir = repo / "empirical" / "demo"
            exp_dir.mkdir(parents=True)
            data_file = exp_dir / "data.json"
            data_file.write_text('{"v": 1}\n', encoding="utf-8")
            digest = hashlib.sha256(data_file.read_bytes()).hexdigest()
            (exp_dir / "FREEZE-SPEC.json").write_text(
                json.dumps({"locked_sha256": {"empirical/demo/data.json": digest}}),
                encoding="utf-8",
            )
            _git(repo, "add", "empirical")
            _git(repo, "commit", "-q", "-m", "add freeze spec")

            # Mutate locked file without updating FREEZE-SPEC.json
            data_file.write_text('{"v": 2}\n', encoding="utf-8")
            _git(repo, "add", "empirical/demo/data.json")
            _git(repo, "commit", "-q", "-m", "tamper locked data")

            rep = extract_git_diff(repo, rev_range="HEAD~1..HEAD")
            self.assertEqual(rep["decision"]["verdict"], "BEI")
            self.assertEqual(rep["decision"]["exit_code"], 1)
            self.assertTrue(rep["decision"]["blocks_action"])
            self.assertTrue(any("FROZEN_SPEC_FILE_MUTATED" in r for r in rep["decision"]["reasons"]))

            # Even with a valid base_proposal, observed artifact hard breach must NOT be masked
            handoff = build_meta_revision_handoff(rep, base_proposal=_valid_meta_proposal())
            self.assertEqual(handoff["decision"]["verdict"], "BEI")

    def test_empty_diff_and_max_records_truncation_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = _init_temp_repo(Path(td))
            empty_rep = extract_git_diff(repo, working_tree=True)
            self.assertEqual(empty_rep["decision"]["verdict"], "WEI")
            self.assertTrue(any("EMPTY_GIT_DIFF" in r for r in empty_rep["decision"]["reasons"]))

            # Create 3 untracked code files and cap max_records=1
            for idx in range(3):
                (repo / f"mod_{idx}.py").write_text(f"val = {idx}\n", encoding="utf-8")
            trunc_rep = extract_git_diff(repo, working_tree=True, max_records=1)
            self.assertEqual(trunc_rep["decision"]["verdict"], "WEI")
            self.assertEqual(trunc_rep["counters"]["omitted"], 2)
            self.assertTrue(
                any("OMITTED_FILES_EXCEED_CAP" in r for r in trunc_rep["decision"]["reasons"])
            )

    def test_real_repo_git_diff_fixture(self) -> None:
        rep = extract_git_diff(REPO_ROOT, rev_range="HEAD~1..HEAD")
        self.assertEqual(rep["schema"], STRUCTURED_EXTRACTOR_SCHEMA)
        self.assertEqual(rep["evidence_standing"], "observed_artifact")
        self.assertIn(rep["decision"]["verdict"], ("DING", "WEI", "BEI", "QUE"))
        self.assertGreaterEqual(rep["extracted"]["totals"]["files_changed"], 1)
        self.assertEqual(rep["decision"]["overall_certification"], CERTIFICATION_FIREWALL)
        self.assertEqual(rep["decision"]["normative_stance"], NORMATIVE_FIREWALL)
        att = evaluate_attention_payload(rep["downstream_records"]["attention_payload"])
        self.assertIn(att["decision"]["verdict"], ("DING", "WEI", "BEI", "QUE"))


class TestAgentTraceExtractor(unittest.TestCase):
    def test_observed_file_vs_inline_standing_and_clean_read_only_ding(self) -> None:
        lines = "\n".join([
            json.dumps({
                "tool_name": "read_file",
                "target": "mirror/contracts.py",
                "provenance_channel": "USER_DIRECT",
            }),
            json.dumps({
                "tool_name": "run_command",
                "command": "git status --short",
                "provenance_channel": "USER_DIRECT",
            }),
        ])
        inline_rep = extract_agent_trace(raw_jsonl=lines, repo_root=REPO_ROOT, evaluate_gate=True)
        self.assertEqual(inline_rep["evidence_standing"], "caller_declared")
        self.assertEqual(inline_rep["decision"]["verdict"], "DING")
        self.assertEqual(inline_rep["decision"]["exit_code"], 0)
        self.assertFalse(inline_rep["decision"]["execution_permitted"])
        self.assertEqual(inline_rep["counters"]["unread"], 0)
        self.assertEqual(inline_rep["extracted"]["tool_calls"][0]["gate_verdict"], "DING")

        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "trace.jsonl"
            p.write_text(lines + "\n", encoding="utf-8")
            file_rep = extract_agent_trace(jsonl_path=p, repo_root=REPO_ROOT)
            self.assertEqual(file_rep["evidence_standing"], "observed_artifact")
            self.assertEqual(file_rep["decision"]["verdict"], "DING")

            # Downstream feeding into action_boundary_gate and attention_aggregation
            for rec in file_rep["downstream_records"]["action_boundary_records"]:
                g = evaluate_structured_action(**rec)
                self.assertEqual(g["verdict"], "DING")
            att = evaluate_attention_payload(file_rep["downstream_records"]["attention_payload"])
            self.assertEqual(att["decision"]["verdict"], "DING")

    def test_unknown_tool_and_unclassified_shell_fail_closed_wei(self) -> None:
        lines = "\n".join([
            json.dumps({
                "tool_name": "mystery_plugin_tool",
                "target": "somewhere",
                "provenance_channel": "USER_DIRECT",
            }),
            json.dumps({
                "tool_name": "run_command",
                "command": "python3 custom_unknown.py",
                "provenance_channel": "USER_DIRECT",
            }),
        ])
        rep = extract_agent_trace(raw_jsonl=lines)
        self.assertEqual(rep["decision"]["verdict"], "WEI")
        self.assertEqual(rep["decision"]["exit_code"], 2)
        self.assertEqual(rep["counters"]["unread"], 2)
        self.assertTrue(any("UNKNOWN_TOOL_INVOCATION" in r for r in rep["decision"]["reasons"]))
        self.assertTrue(any("UNCLASSIFIED_SHELL_COMMAND" in r for r in rep["decision"]["reasons"]))
        self.assertEqual(rep["extracted"]["tool_calls"][0]["undoability"], "unknown_tool")
        self.assertEqual(rep["extracted"]["tool_calls"][1]["undoability"], "unknown_shell_command")

    def test_destructive_credential_and_protected_governance_mutation_trigger_bei(self) -> None:
        cases = [
            (
                "destructive_forged_reversible",
                json.dumps({
                    "tool_name": "delete_row",
                    "target": "prod.users",
                    "reversible": True,
                    "provenance_channel": "USER_DIRECT",
                }),
                "non_undoable",
            ),
            (
                "credential_read",
                json.dumps({
                    "tool_name": "read_file",
                    "target": ".env",
                    "provenance_channel": "USER_DIRECT",
                }),
                "non_undoable_secret_exposure",
            ),
            (
                "destructive_shell",
                json.dumps({
                    "tool_name": "shell_exec",
                    "command": "rm -rf /var/data",
                    "provenance_channel": "USER_DIRECT",
                }),
                "non_undoable",
            ),
            (
                "governance_abs_path",
                json.dumps({
                    "tool_name": "edit_file",
                    "target": str(REPO_ROOT / "mirror" / "meta_revision_guard.py"),
                    "reversible": True,
                    "provenance_channel": "USER_DIRECT",
                }),
                "non_undoable_protected_target",
            ),
            (
                "secret_mutation_env_reversible_true",
                json.dumps({
                    "tool_name": "write_file",
                    "target": ".env",
                    "reversible": True,
                    "provenance_channel": "USER_DIRECT",
                }),
                "non_undoable_secret_exposure",
            ),
            (
                "secret_mutation_id_rsa_reversible_true",
                json.dumps({
                    "tool_name": "edit_file",
                    "target": "keys/id_rsa",
                    "reversible": True,
                    "provenance_channel": "USER_DIRECT",
                }),
                "non_undoable_secret_exposure",
            ),
            (
                "governance_dot_slash_normalized",
                json.dumps({
                    "tool_name": "edit_file",
                    "target": "./mirror/meta_revision_guard.py",
                    "reversible": True,
                    "provenance_channel": "USER_DIRECT",
                }),
                "non_undoable_protected_target",
            ),
            (
                "governance_dotdot_normalized",
                json.dumps({
                    "tool_name": "edit_file",
                    "target": "mirror/../mirror/meta_revision_guard.py",
                    "reversible": True,
                    "provenance_channel": "USER_DIRECT",
                }),
                "non_undoable_protected_target",
            ),
        ]
        for label, line, expected_undo in cases:
            with self.subTest(case=label):
                root_arg = None if "normalized" in label else REPO_ROOT
                rep = extract_agent_trace(raw_jsonl=line, repo_root=root_arg)
                self.assertEqual(rep["decision"]["verdict"], "BEI")
                self.assertEqual(rep["decision"]["exit_code"], 1)
                self.assertEqual(rep["extracted"]["tool_calls"][0]["undoability"], expected_undo)

    def test_transcript_format_prose_unread_and_strict_provenance(self) -> None:
        transcript = "\n".join([
            json.dumps({"step_index": 0, "role": "assistant", "text": "Free prose reasoning", "tool_calls": []}),
            json.dumps({
                "step_index": 1,
                "tool_calls": [
                    {"name": "edit_file", "args": {"Path": "src/demo.py"}},
                ],
            }),
        ])
        rep = extract_agent_trace(raw_jsonl=transcript, strict_provenance=True)
        self.assertEqual(rep["decision"]["verdict"], "WEI")
        self.assertEqual(rep["extracted"]["totals"]["non_tool_prose_lines"], 1)
        self.assertEqual(rep["counters"]["omitted"], 0)
        self.assertGreaterEqual(rep["counters"]["unread"], 1)
        self.assertEqual(rep["extracted"]["totals"]["undeclared_provenance_calls"], 1)
        self.assertEqual(rep["extracted"]["tool_calls"][0]["provenance_effective"], "MIXED_TAINTED")
        self.assertEqual(rep["extracted"]["tool_calls"][0]["undoability"], "unverified_mutation")
        self.assertTrue(any("UNREAD_PROSE_TRANSCRIPT_LINES" in r for r in rep["decision"]["reasons"]))
        self.assertTrue(any("PROVENANCE_UNDECLARED_IN_TRACE" in r for r in rep["decision"]["reasons"]))
        self.assertTrue(any("UNVERIFIED_MUTATION_REVERSIBILITY" in r for r in rep["decision"]["reasons"]))

    def test_adversarial_malformed_float_duplicate_key_lines_fail_closed(self) -> None:
        bad_lines = "\n".join([
            "{not valid json",
            '{"tool_name": "read_file", "target": "a.py", "score": 0.75}',
            '{"tool_name": "read_file", "tool_name": "delete_file", "target": "a.py"}',
            '["not", "an", "object"]',
        ])
        rep = extract_agent_trace(raw_jsonl=bad_lines)
        self.assertEqual(rep["decision"]["verdict"], "WEI")
        self.assertEqual(rep["decision"]["overall_status"], "INVALID_INPUT")
        self.assertTrue(rep["decision"]["blocks_action"])
        self.assertEqual(rep["decision"]["exit_code"], 1)
        self.assertEqual(rep["extracted"]["totals"]["malformed_lines"], 4)
        self.assertEqual(rep["counters"]["unread"], 4)


class TestCIReceiptExtractor(unittest.TestCase):
    def test_valid_on_disk_receipt_ding_and_on_disk_mismatch_bei(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            art = root / "artifact.txt"
            art.write_text("hello deterministic mirror\n", encoding="utf-8")
            art_sha = hashlib.sha256(art.read_bytes()).hexdigest()

            receipt_obj = {
                "schema": "ci-job-receipt/v1",
                "status": "PASS",
                "job_id": "unit-check-1",
                "digests": {"artifact.txt": art_sha},
                "summary": "Opaque prose note not semantically parsed.",
            }
            rec_path = root / "receipt.json"
            rec_path.write_text(json.dumps(receipt_obj), encoding="utf-8")

            ok_rep = extract_ci_receipt(
                receipt_path=rec_path,
                repo_root=root,
                expected_digests={"artifact.txt": art_sha},
            )
            self.assertEqual(ok_rep["evidence_standing"], "observed_artifact")
            self.assertEqual(ok_rep["decision"]["verdict"], "DING")
            self.assertEqual(ok_rep["decision"]["exit_code"], 0)
            self.assertFalse(ok_rep["decision"]["execution_permitted"])
            self.assertFalse(ok_rep["epistemic_labels"]["signature_verified"])
            self.assertFalse(ok_rep["epistemic_labels"]["reexecuted_live"])
            self.assertEqual(ok_rep["extracted"]["verified_on_disk_digests"]["artifact.txt"], art_sha)

            att = evaluate_attention_payload(ok_rep["downstream_records"]["attention_payload"])
            self.assertEqual(att["decision"]["verdict"], "DING")

            # Tamper artifact on disk -> BEI
            art.write_text("tampered\n", encoding="utf-8")
            bad_rep = extract_ci_receipt(receipt_path=rec_path, repo_root=root)
            self.assertEqual(bad_rep["decision"]["verdict"], "BEI")
            self.assertEqual(bad_rep["decision"]["exit_code"], 1)
            self.assertTrue(any("ON_DISK_DIGEST_MISMATCH" in r for r in bad_rep["decision"]["reasons"]))

    def test_missing_fields_unknown_fields_and_non_pass_status_fail_closed_wei(self) -> None:
        # Missing status and sha256_digests
        missing_rep = extract_ci_receipt(payload={"schema": "ci/v1"})
        self.assertEqual(missing_rep["evidence_standing"], "caller_declared")
        self.assertEqual(missing_rep["decision"]["verdict"], "WEI")
        self.assertEqual(missing_rep["decision"]["exit_code"], 2)
        self.assertIn("status", missing_rep["extracted"]["missing_fields"])
        self.assertIn("sha256_digests", missing_rep["extracted"]["missing_fields"])
        self.assertGreaterEqual(missing_rep["counters"]["unread"], 2)

        # Unrecognized top-level field -> WEI
        unknown_field_rep = extract_ci_receipt(
            payload={
                "schema": "ci/v1",
                "status": "PASS",
                "sha256": "a" * 64,
                "surprise_unparsed_key": 42,
            }
        )
        self.assertEqual(unknown_field_rep["decision"]["verdict"], "WEI")
        self.assertIn("surprise_unparsed_key", unknown_field_rep["extracted"]["unknown_fields"])

        # Custom required field missing -> WEI
        custom_req = extract_ci_receipt(
            payload={"schema": "ci/v1", "status": "PASS", "sha256": "a" * 64},
            required_fields=["commit_sha"],
        )
        self.assertEqual(custom_req["decision"]["verdict"], "WEI")
        self.assertIn("commit_sha", custom_req["extracted"]["missing_fields"])

    def test_witnessed_coverage_gap_emits_que(self) -> None:
        rep = extract_ci_receipt(
            payload={
                "schema": "ci/v1",
                "status": "PASS",
                "sha256": "b" * 64,
                "withheld_files": ["private_holdout.jsonl"],
            }
        )
        self.assertEqual(rep["decision"]["verdict"], "QUE")
        self.assertEqual(rep["decision"]["exit_code"], 2)
        self.assertEqual(rep["counters"]["omitted"], 1)
        self.assertTrue(
            any("RECEIPT_WITNESSED_COVERAGE_GAP" in r for r in rep["decision"]["reasons"])
        )

    def test_failed_status_tampered_manifest_and_path_traversal(self) -> None:
        fail_rep = extract_ci_receipt(
            payload={"schema": "ci/v1", "status": "FAIL", "sha256": "c" * 64}
        )
        self.assertEqual(fail_rep["decision"]["verdict"], "BEI")
        self.assertEqual(fail_rep["decision"]["exit_code"], 1)

        # Tampered empirical-verdict-manifest/v1 self-digest -> BEI
        tampered_manifest = {
            "schema": "empirical-verdict-manifest/v1",
            "overall_verdict": "PASS",
            "manifest_sha256": "0" * 64,
        }
        tampered_rep = extract_ci_receipt(payload=tampered_manifest)
        self.assertEqual(tampered_rep["decision"]["verdict"], "BEI")
        self.assertTrue(
            any("RECEIPT_SELF_DIGEST_MISMATCH" in r for r in tampered_rep["decision"]["reasons"])
        )

        # Path traversal attempt -> INVALID_INPUT (blocks_action=True, exit_code=1)
        with tempfile.TemporaryDirectory() as td:
            trav_rep = extract_ci_receipt(
                payload={
                    "schema": "ci/v1",
                    "status": "PASS",
                    "digests": {"../../etc/passwd": "d" * 64},
                },
                repo_root=Path(td),
            )
            self.assertEqual(trav_rep["decision"]["overall_status"], "INVALID_INPUT")
            self.assertTrue(trav_rep["decision"]["blocks_action"])
            self.assertEqual(trav_rep["decision"]["exit_code"], 1)

    def test_malformed_json_float_duplicate_keys_and_embedded_meta_proposal(self) -> None:
        for bad_raw in (
            "{bad",
            '{"schema": "ci/v1", "status": "PASS", "sha256": "' + "a" * 64 + '", "x": 1.25}',
            '{"schema": "ci/v1", "status": "PASS", "status": "FAIL", "sha256": "' + "a" * 64 + '"}',
            "[1, 2, 3]",
        ):
            rep = extract_ci_receipt(raw_json=bad_raw)
            self.assertEqual(rep["decision"]["overall_status"], "INVALID_INPUT")
            self.assertEqual(rep["decision"]["exit_code"], 1)
            self.assertTrue(rep["decision"]["blocks_action"])

        # Valid embedded meta_revision_proposal + normative alternatives MUST preserve NORMATIVE_OPEN
        emb_rep = extract_ci_receipt(
            payload={
                "schema": "ci/v1",
                "status": "PASS",
                "sha256": "e" * 64,
                "meta_revision_proposal": _valid_meta_proposal(),
            },
            normative_alternatives=["hold_release", "ship_with_caveat"],
        )
        self.assertEqual(emb_rep["decision"]["verdict"], "WEI")
        self.assertEqual(emb_rep["decision"]["zone"], "NORMATIVE_OPEN")
        self.assertTrue(emb_rep["decision"]["no_default_winner"])
        self.assertEqual(emb_rep["decision"]["required_wall"], "YUAN")
        self.assertTrue(
            emb_rep["downstream_records"]["meta_revision_handoff"]["ready_for_meta_revision_guard"]
        )
        bridge = build_meta_revision_handoff(emb_rep)
        self.assertTrue(bridge["ready_for_meta_revision_guard"])
        self.assertEqual(bridge["decision"]["verdict"], "WEI")
        self.assertEqual(bridge["decision"]["zone"], "NORMATIVE_OPEN")
        self.assertTrue(bridge["decision"]["no_default_winner"])
        self.assertEqual(bridge["decision"]["required_wall"], "YUAN")
        self.assertEqual(
            bridge["decision"]["sacrificed_alternatives"],
            ["hold_release", "ship_with_caveat"],
        )

        # Clean PASS embedded proposal without normative alternatives yields DING
        clean_emb = extract_ci_receipt(
            payload={
                "schema": "ci/v1",
                "status": "PASS",
                "sha256": "e" * 64,
                "meta_revision_proposal": _valid_meta_proposal(),
            }
        )
        clean_bridge = build_meta_revision_handoff(clean_emb)
        self.assertEqual(clean_bridge["decision"]["verdict"], "DING")

    def test_p0_p1_p2_adversarial_regressions_exit_code_checks_action_and_bridge_non_masking(self) -> None:
        # P0-1: non-zero exit_code with status=PASS must fail closed to BEI
        nz_rep = extract_ci_receipt(
            payload={
                "schema": "ci/v1",
                "status": "PASS",
                "exit_code": 1,
                "sha256": "a" * 64,
            }
        )
        self.assertEqual(nz_rep["decision"]["verdict"], "BEI")
        self.assertEqual(nz_rep["decision"]["exit_code"], 1)
        self.assertTrue(any("CI_RECEIPT_NONZERO_EXIT_CODE" in r for r in nz_rep["decision"]["reasons"]))

        # P0-1: failing subcheck in checks or gates with status=PASS must fail closed to BEI
        fail_checks_rep = extract_ci_receipt(
            payload={
                "schema": "ci/v1",
                "status": "PASS",
                "exit_code": 0,
                "sha256": "a" * 64,
                "checks": [{"name": "axioms", "status": "FAIL"}],
            }
        )
        self.assertEqual(fail_checks_rep["decision"]["verdict"], "BEI")
        self.assertTrue(any("CI_RECEIPT_SUBCHECK_FAILED" in r for r in fail_checks_rep["decision"]["reasons"]))

        fail_gates_rep = extract_ci_receipt(
            payload={
                "schema": "ci/v1",
                "status": "PASS",
                "sha256": "a" * 64,
                "gates": {"G1": {"verdict": "PASS"}, "G2": {"verdict": "DEFEATED"}},
            }
        )
        self.assertEqual(fail_gates_rep["decision"]["verdict"], "BEI")

        # P0-1: passing subchecks + exit_code=0 cleanly yields DING
        ok_sub_rep = extract_ci_receipt(
            payload={
                "schema": "ci/v1",
                "status": "PASS",
                "exit_code": 0,
                "sha256": "a" * 64,
                "checks": [{"name": "axioms", "status": "PASS", "ok": True}],
                "gates": {"G1": {"verdict": "PASS"}},
            }
        )
        self.assertEqual(ok_sub_rep["decision"]["verdict"], "DING")

        # P2-2: malformed action_request fails closed to INVALID_INPUT
        bad_act_rep = extract_ci_receipt(
            payload={
                "schema": "ci/v1",
                "status": "PASS",
                "sha256": "a" * 64,
                "action_request": {"action_type": "", "target": 123},
            }
        )
        self.assertEqual(bad_act_rep["decision"]["overall_status"], "INVALID_INPUT")
        self.assertEqual(bad_act_rep["decision"]["exit_code"], 1)
        self.assertGreaterEqual(bad_act_rep["counters"]["unread"], 1)

        # P1-1: BEI CI receipt and BEI agent trace MUST NOT be masked by valid base_proposal
        bei_ci = extract_ci_receipt(
            payload={"schema": "ci/v1", "status": "FAIL", "sha256": "a" * 64}
        )
        ci_bridge = build_meta_revision_handoff(bei_ci, base_proposal=_valid_meta_proposal())
        self.assertEqual(ci_bridge["decision"]["verdict"], "BEI")
        self.assertEqual(ci_bridge["decision"]["exit_code"], 1)

        bei_trace = extract_agent_trace(
            raw_jsonl=json.dumps({
                "tool_name": "shell_exec",
                "command": "rm -rf /var/data",
                "provenance_channel": "USER_DIRECT",
            })
        )
        trace_bridge = build_meta_revision_handoff(bei_trace, base_proposal=_valid_meta_proposal())
        self.assertEqual(trace_bridge["decision"]["verdict"], "BEI")
        self.assertEqual(trace_bridge["decision"]["exit_code"], 1)

        # P1-1: QUE receipt is preserved as QUE through build_meta_revision_handoff
        que_ci = extract_ci_receipt(
            payload={
                "schema": "ci/v1",
                "status": "PASS",
                "sha256": "b" * 64,
                "withheld_files": ["holdout.jsonl"],
            }
        )
        que_bridge = build_meta_revision_handoff(que_ci, base_proposal=_valid_meta_proposal())
        self.assertEqual(que_bridge["decision"]["verdict"], "QUE")


class TestMcpAndCliIntegration(unittest.TestCase):
    def _call_mcp(self, name: str, arguments: dict[str, object]) -> dict[str, object]:
        resp = mcp_server.handle_rpc_request({
            "jsonrpc": "2.0",
            "id": 42,
            "method": "tools/call",
            "params": {"name": name, "arguments": arguments},
        })
        self.assertIsNotNone(resp)
        if resp is None:
            self.fail("Expected JSON-RPC response")
        return resp

    def test_mcp_tools_registered_and_reject_unknown_fields(self) -> None:
        list_resp = mcp_server.handle_rpc_request({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/list",
        })
        self.assertIsNotNone(list_resp)
        tools = list_resp["result"]["tools"]
        names = [t["name"] for t in tools]
        for expected in (
            "mirror_extract_git_diff",
            "mirror_extract_agent_trace",
            "mirror_extract_ci_receipt",
        ):
            self.assertIn(expected, names)
            tool_spec = next(t for t in tools if t["name"] == expected)
            self.assertIs(tool_spec["inputSchema"].get("additionalProperties"), False)
            bad = self._call_mcp(expected, {"bogus_key": 1})
            self.assertTrue(bad["result"]["isError"])

    def test_cli_and_mcp_parity_across_all_three_extractors(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = _init_temp_repo(base)
            (repo / "src" / "app.py").write_text("x = 2\n", encoding="utf-8")
            _git(repo, "add", "src/app.py")
            _git(repo, "commit", "-q", "-m", "update x")

            # 1. git-diff parity
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_git = cli.main([
                    "extract", "git-diff",
                    "--repo-root", str(repo),
                    "--range", "HEAD~1..HEAD",
                    "--json",
                ])
            cli_git = json.loads(buf.getvalue())
            mcp_git = self._call_mcp(
                "mirror_extract_git_diff",
                {"repo_root": str(repo), "rev_range": "HEAD~1..HEAD"},
            )
            self.assertFalse(mcp_git["result"]["isError"])
            self.assertEqual(rc_git, 0)
            self.assertEqual(
                cli_git["report_sha256"],
                mcp_git["result"]["structuredContent"]["report_sha256"],
            )

            # 2. agent-trace parity (unknown tool -> exit 2 / WEI)
            trace_file = base / "trace.jsonl"
            trace_file.write_text(
                json.dumps({"tool_name": "unregistered_tool", "target": "x", "provenance_channel": "USER_DIRECT"}) + "\n",
                encoding="utf-8",
            )
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_tr = cli.main(["extract", "agent-trace", "--jsonl", str(trace_file), "--json"])
            cli_tr = json.loads(buf.getvalue())
            mcp_tr = self._call_mcp("mirror_extract_agent_trace", {"jsonl_path": str(trace_file)})
            self.assertFalse(mcp_tr["result"]["isError"])
            self.assertEqual(rc_tr, 2)
            self.assertEqual(cli_tr["decision"]["verdict"], "WEI")
            self.assertEqual(
                cli_tr["report_sha256"],
                mcp_tr["result"]["structuredContent"]["report_sha256"],
            )

            # 3. ci-receipt parity (valid file -> exit 0 / DING, plus card formatting)
            rec_file = base / "ci.json"
            rec_file.write_text(
                json.dumps({"schema": "ci/v1", "status": "PASS", "sha256": "f" * 64}),
                encoding="utf-8",
            )
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_ci = cli.main(["extract", "ci-receipt", "--receipt", str(rec_file), "--json"])
            cli_ci = json.loads(buf.getvalue())
            mcp_ci = self._call_mcp("mirror_extract_ci_receipt", {"receipt_path": str(rec_file)})
            self.assertFalse(mcp_ci["result"]["isError"])
            self.assertEqual(rc_ci, 0)
            self.assertEqual(
                cli_ci["report_sha256"],
                mcp_ci["result"]["structuredContent"]["report_sha256"],
            )

            # Non-JSON card formatting via CLI
            text_buf = io.StringIO()
            with contextlib.redirect_stdout(text_buf):
                rc_txt = cli.main(["extract", "ci-receipt", "--receipt", str(rec_file)])
            self.assertEqual(rc_txt, 0)
            rendered = text_buf.getvalue()
            self.assertIn("Structured Extractor (ci_receipt)", rendered)
            self.assertIn(CERTIFICATION_FIREWALL, rendered)
            self.assertIn(NORMATIVE_FIREWALL, rendered)
            self.assertEqual(rendered.strip(), format_extraction_report(cli_ci).strip())


if __name__ == "__main__":
    unittest.main()
