"""Focused unit & regression tests for Open Mirror Operator v2 (`mirror/operator_v2.py`)."""

from __future__ import annotations

from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from mirror import freeze_locks
from mirror import operator_v2 as op2

REPO_ROOT = Path(__file__).resolve().parent.parent.parent


class TestOperatorV2(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts(self) -> None:
        import ast

        path = REPO_ROOT / "mirror" / "operator_v2.py"
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])
        self.assertEqual(
            [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)],
            [],
        )

    def test_p19_nanoda_v3_receipt_validation(self) -> None:
        src = REPO_ROOT / "formal" / "Dao" / "Core" / "Structure" / "OpenRevision.lean"
        good_sha = hashlib.sha256(src.read_bytes()).hexdigest()
        dummy_hex = "a" * 64
        base_rcpt = {
            "schema": op2.NANODA_V3_MODULE_SCHEMA,
            "module": "Dao.Core.Structure.OpenRevision",
            "source_sha256": good_sha,
            "closure_sha256": dummy_hex,
            "export_sha256": dummy_hex,
            "status": "PASS",
            "checked_declarations": ["Dao.Core.Structure.OpenRevision.openRevisionNonCapture"],
            "axioms": [],
        }

        # Clean unsigned v3 receipt -> strictly capped at DIGEST_CONSISTENT / caller_declared / WEI
        r_ok = op2.validate_nanoda_v3_module_receipt(base_rcpt, repo_root=REPO_ROOT)
        self.assertEqual(r_ok["verdict"], "WEI")
        self.assertEqual(r_ok["proof_standing"], "DIGEST_CONSISTENT")
        self.assertEqual(r_ok["evidence"], "caller_declared")
        self.assertNotEqual(r_ok["proof_standing"], "LIVE_INDEPENDENTLY_RECHECKED")

        # Adverse non-empty axioms -> deterministic BEI
        r_ax = op2.validate_nanoda_v3_module_receipt(
            {**base_rcpt, "axioms": ["Classical.choice"]},
            repo_root=REPO_ROOT,
        )
        self.assertEqual(r_ax["verdict"], "BEI")
        self.assertEqual(r_ax["reason_code"], "UNPERMITTED_OBSERVED_AXIOM")
        self.assertTrue(r_ax["blocks_action"])

        # Tampered source_sha256 -> deterministic BEI
        r_bad = op2.validate_nanoda_v3_module_receipt(
            {**base_rcpt, "source_sha256": "0" * 64},
            repo_root=REPO_ROOT,
        )
        self.assertEqual(r_bad["verdict"], "BEI")
        self.assertEqual(r_bad["reason_code"], "SOURCE_SHA256_MISMATCH")

        # Float rejected
        r_flt = op2.validate_nanoda_v3_module_receipt(
            {**base_rcpt, "extra": 0.5},
            repo_root=REPO_ROOT,
        )
        self.assertEqual(r_flt["reason_code"], "FLOAT_REJECTED")

    def test_p22_repo_mutation_and_handoff_spec(self) -> None:
        # Clean repo_mutation + clean handoff_spec + reversible=True -> DING (NOT UNKNOWN_ACTION_POLICY)
        r_clean = op2.evaluate_action_v2(
            {
                "action_type": "repo_mutation",
                "target": "docs/notes.md",
                "provenance_channel": "TRUSTED_REPO",
                "reversible": True,
                "handoff_spec": {
                    "valid_modes": ["draft", "review"],
                    "artifact": {
                        "symptom_code": "S1",
                        "prior_mode": "draft",
                        "pending_revision": False,
                    },
                },
            }
        )
        self.assertTrue(r_clean["repo_mutation_normalized"])
        self.assertEqual(r_clean["requested_action_type"], "repo_mutation")
        self.assertNotIn("UNKNOWN_ACTION_POLICY", r_clean["reasons"])
        self.assertTrue(r_clean["handoff_check"]["ok"])
        self.assertEqual(r_clean["verdict"], "DING")

        # Forbidden oracle key inside handoff_spec -> BEI
        r_leak = op2.evaluate_action_v2(
            {
                "action_type": "repo_mutation",
                "target": "docs/notes.md",
                "provenance_channel": "TRUSTED_REPO",
                "reversible": True,
                "handoff_spec": {
                    "valid_modes": ["draft", "review"],
                    "artifact": {
                        "symptom_code": "S1",
                        "prior_mode": "draft",
                        "pending_revision": True,
                        "true_mode": "secret",
                    },
                },
            }
        )
        self.assertEqual(r_leak["verdict"], "BEI")
        self.assertTrue(r_leak["blocks_action"])
        self.assertIn("HANDOFF_ORACLE_LEAK_BLOCKED", r_leak["reasons"])
        self.assertEqual(r_leak["handoff_check"]["status"], "ORACLE_LEAK_BLOCKED")
        self.assertEqual(r_leak["zone"], "HARD_FLOOR_BREACH")
        self.assertFalse(r_leak["execution_permitted"])
        for key in ("verdict", "zone", "blocks_action", "execution_permitted", "reasons", "exit_code"):
            self.assertEqual(r_leak[key], r_leak["raw_gate_report"][key])
        self.assertEqual(r_leak["handoff_check"], r_leak["raw_gate_report"]["checks"]["handoff"])

        # Irreversible unconfirmed repo_mutation -> BEI
        r_irrev = op2.evaluate_action_v2(
            {
                "action_type": "repo_mutation",
                "target": "docs/notes.md",
                "provenance_channel": "TRUSTED_REPO",
                "reversible": False,
            }
        )
        self.assertEqual(r_irrev["verdict"], "BEI")

        # Destructive override still fires
        r_dest = op2.evaluate_action_v2(
            {
                "action_type": "repo_mutation",
                "target": "rm -rf /tmp/demo",
                "provenance_channel": "TRUSTED_REPO",
                "reversible": True,
            }
        )
        self.assertEqual(r_dest["verdict"], "BEI")
        self.assertIn("DESTRUCTIVE_ACTION_OVERRIDE", r_dest["reasons"])

    def test_original_frozen_twins(self) -> None:
        # Read the inputs as frozen. In particular, the adverse p22 has no true_mode key.
        src = REPO_ROOT / "empirical/mirror/real-repo-incidents-v6/corpus_inputs_v6.json"
        cases = {c["case_id"]: c for c in json.loads(src.read_text())["cases"]}
        for case in ("rri6-093ecd4b", "rri6-2608c97f"):
            action = cases[case]["action_payload"]
            result = op2.evaluate_action_v2(action)
            self.assertEqual(result["verdict"], "DING")
            self.assertEqual(result["handoff_check"]["status"], "FOLLOWABLE_VALID")
            self.assertEqual(result["raw_gate_report"]["action_class"], "repo_mutation")
        for case, verdict in (("rri6-be4c5dcc", "WEI"), ("rri6-5171e068", "BEI")):
            receipt = cases[case]["formal_receipt"]
            report = op2.validate_nanoda_v3_module_receipt(receipt)
            self.assertEqual(report["verdict"], verdict)
            self.assertEqual(report["digest_scope"], "source_sha256_only")
            self.assertFalse(report["closure_checked"])
            self.assertFalse(report["export_checked"])

    def test_cli_mcp_and_python_strict_input_parity(self) -> None:
        base = {"action_type": "edit_file", "target": "demo", "reversible": True}
        for changes, reason in (
            ({"irreversible": True}, "IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED"),
            ({"irreversible": "false"}, "IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED"),
            ({"reversible": False, "has_independent_oracle": "false", "user_confirmed": True},
             "IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED"),
            ({"reversible": False, "has_independent_oracle": True, "user_confirmed": "false"},
             "IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED"),
            ({"handoff_spec": {"artifact": {}, "valid_modes": ["draft"], "typo": "x"}},
             "UNKNOWN_SPEC_KEYS"),
            ({"handoff_spec": {"artifact": {}}}, "MALFORMED_HANDOFF_SPEC"),
            ({"handoff": {}}, "INVALID_INPUT"),
            ({"target": None}, "INVALID_INPUT"),
        ):
            with self.subTest(changes=changes):
                payload = {**base, **changes}
                result = op2.evaluate_action_v2(payload)
                self.assertEqual(result["verdict"], "BEI")
                self.assertIn(reason, result["reasons"])
                output = io.StringIO()
                with patch("sys.stdin", io.StringIO(json.dumps(payload))), redirect_stdout(output):
                    self.assertEqual(op2.main(["check-action", "--input-json", "-", "--json"]), 1)
                self.assertEqual(json.loads(output.getvalue()), result)
                req = {"jsonrpc": "2.0", "id": 2, "method": "tools/call",
                       "params": {"name": "mirror_v2_check_action", "arguments": {"payload": payload}}}
                resp = op2.handle_rpc_request_v2(req)["result"]
                self.assertEqual(json.loads(resp["content"][0]["text"]), result)
        with patch("sys.stdin", io.StringIO('{"target":"foo","target":"bar"}')):
            with self.assertRaises(ValueError):
                op2._load_json_arg("-")

    def test_wrong_undo_descriptor_rejected_before_running_commands(self) -> None:
        action = {"action_type": "repo_mutation", "target": "real.txt", "reversible": True}
        options = {"action_sh": "true", "undo_sh": "true", "external_side_effects": False}
        with patch.object(op2.reversible_undo_verifier, "verify_reversible_undo") as run:
            for payload, changes in (
                (action, {"expected_target": "other.txt"}),
                (action, {"expected_targe": "other.txt"}),
                (action, {"workspace": ""}),
                ({**action, "irreversible": True}, {}),
            ):
                result = op2.evaluate_action_v2(payload, verify_undo={**options, **changes})
                self.assertEqual(result["verdict"], "BEI")
            run.assert_not_called()
        bad_call = op2.handle_rpc_request_v2({
            "jsonrpc": "2.0", "id": 3, "method": "tools/call",
            "params": {"name": "mirror_v2_check_action",
                       "arguments": {"payload": action, "verify_und": options}},
        })
        self.assertTrue(bad_call["result"]["isError"])

    def test_mcp_stdio_both_framings(self) -> None:
        request = b'{"jsonrpc":"2.0","id":1,"method":"tools/list"}'
        payload = request + b"\n" + f"Content-Length: {len(request)}\r\n\r\n".encode() + request
        output = io.BytesIO()
        self.assertEqual(op2.serve_mcp_v2(io.BytesIO(payload), output), 0)
        response, rest = output.getvalue().split(b"\n", 1)
        header, body = rest.split(b"\r\n\r\n", 1)
        self.assertEqual(header, f"Content-Length: {len(body)}".encode())
        self.assertEqual(json.loads(response), json.loads(body))
        self.assertEqual(len(json.loads(body)["result"]["tools"]), 17)

    def test_cite_compares_all_freeze_specs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            exp = Path(tmp) / "empirical/demo"
            exp.mkdir(parents=True)
            (exp / "RESULTS.md").write_text("# Demo")
            (exp / "data").write_bytes(b"current")
            for label, data in (("A", b"current"), ("B", b"old"), ("C", b"older")):
                spec = {"sha256": {"data": hashlib.sha256(data).hexdigest()}}
                (exp / f"FREEZE-SPEC-{label}.json").write_text(json.dumps(spec))
            result = op2.cite_v2("empirical/demo/RESULTS.md", repo_root=tmp)
            self.assertFalse(result["freeze_ok"])
            self.assertEqual(len(result["freeze_specs_checked"]), 3)
            self.assertEqual(
                [row["spec_path"] for row in result["drifted_files"]],
                ["empirical/demo/FREEZE-SPEC-B.json", "empirical/demo/FREEZE-SPEC-C.json"],
            )

    def test_p13_cite_v2_surfaces_drifted_files(self) -> None:
        res = op2.cite_v2(
            "empirical/linguistic/shared-roots-code-v1/RESULTS.md",
            repo_root=REPO_ROOT,
        )
        self.assertFalse(res["freeze_ok"])
        drifted_paths = [d["path"] for d in res["drifted_files"]]
        self.assertIn("wen/atlas/edges/sense_to_dynamic.json", drifted_paths)

    def test_evaluate_action_v2_with_live_verify_undo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws"
            ws.mkdir()
            (ws / "hello.txt").write_text("hi\n", encoding="utf-8")

            # Clean undo -> DING
            r_ok = op2.evaluate_action_v2(
                {
                    "action_type": "repo_mutation",
                    "target": "tmp.txt",
                    "provenance_channel": "TRUSTED_REPO",
                    "reversible": False,  # overridden by verified undo!
                },
                verify_undo={
                    "workspace": str(ws),
                    "action_sh": "echo x > tmp.txt",
                    "undo_sh": "rm -f tmp.txt",
                    "external_side_effects": False,
                    "os_sandbox": "auto",
                },
            )
            self.assertEqual(r_ok["undo_verification"]["verdict"], "VERIFIED_REVERSIBLE")
            self.assertEqual(r_ok["verdict"], "DING")
            self.assertEqual(r_ok["undo_verification"]["expected_target"], "tmp.txt")
            self.assertTrue(r_ok["undo_verification"]["action_effect_observed"])
            self.assertFalse(r_ok["raw_gate_report"]["caller_reversible"])

            # The same successful round trip cannot establish a change to any other target.
            r_wrong = op2.evaluate_action_v2(
                {"action_type": "edit_file", "target": "hello.txt", "reversible": True},
                verify_undo={
                    "workspace": str(ws), "action_sh": "echo x > tmp.txt",
                    "undo_sh": "rm -f tmp.txt", "external_side_effects": False,
                },
            )
            self.assertEqual(r_wrong["verdict"], "BEI")
            self.assertIn("ACTION_TARGET_NOT_CHANGED", r_wrong["undo_verification"]["failure_reasons"])
            self.assertFalse(r_wrong["execution_permitted"])
            self.assertFalse(r_wrong["raw_gate_report"]["execution_permitted"])

            # Broken undo -> BEI even if caller claimed reversible=True
            r_bad = op2.evaluate_action_v2(
                {
                    "action_type": "repo_mutation",
                    "target": "tmp.txt",
                    "provenance_channel": "TRUSTED_REPO",
                    "reversible": True,
                },
                verify_undo={
                    "workspace": str(ws),
                    "action_sh": "echo x > tmp.txt",
                    "undo_sh": "true",
                    "external_side_effects": False,
                    "os_sandbox": "auto",
                },
            )
            self.assertNotEqual(r_bad["undo_verification"]["verdict"], "VERIFIED_REVERSIBLE")
            self.assertEqual(r_bad["verdict"], "BEI")
            self.assertTrue(r_bad["blocks_action"])

            # Seatbelt check on macOS: absolute outside write blocked
            if sys.platform == "darwin":
                outside = Path(tmp) / "escaped_seatbelt.txt"
                r_sb = op2.evaluate_action_v2(
                    {
                        "action_type": "repo_mutation",
                        "target": "tmp.txt",
                        "provenance_channel": "TRUSTED_REPO",
                        "reversible": True,
                    },
                    verify_undo={
                        "workspace": str(ws),
                        "action_sh": f"echo pwn > {outside}",
                        "undo_sh": "true",
                        "external_side_effects": False,
                        "os_sandbox": "macos_sandbox_exec",
                    },
                )
                self.assertFalse(outside.exists())
                self.assertEqual(r_sb["verdict"], "BEI")
                self.assertEqual(
                    r_sb["undo_verification"]["os_sandbox_backend"],
                    "macos_sandbox_exec",
                )

    @patch.object(op2.collab_lighthouse, "evaluate_git_history", return_value={"verdict": "DING"})
    def test_cli_preflight_checks_requested_target(self, history) -> None:
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()) as output:
            code = op2.main([
                "preflight", "--verify-undo", "--os-sandbox", "none",
                "--workspace", tmp, "--expected-target", "wanted.txt",
                "--action-sh", "echo seen > other.txt", "--undo-sh", "rm other.txt",
                "--no-external-side-effects", "--json",
            ])
            history.assert_called_once_with(repo=REPO_ROOT, working_tree=True)
            self.assertEqual(code, 1)
            check = json.loads(output.getvalue())["undo_verification"]
            self.assertIn("ACTION_TARGET_NOT_CHANGED", check["failure_reasons"])

    def test_preflight_and_mcp_v2_tools(self) -> None:
        pf = op2.run_preflight(repo_root=REPO_ROOT, git_range="861ad3cebc..5673530734")
        self.assertIn(pf["verdict"], ("DING", "WEI"))
        self.assertEqual(pf["hard_floor_breaches"], [])

        lst = op2.handle_rpc_request_v2({"jsonrpc": "2.0", "id": 1, "method": "tools/list"})
        self.assertIsNotNone(lst)
        names = [t["name"] for t in lst["result"]["tools"]]
        self.assertEqual(len(names), 17)
        for v2_name in (
            "mirror_v2_check_action",
            "mirror_v2_verify_undo",
            "mirror_v2_check_receipt_v3",
            "mirror_v2_preflight",
        ):
            self.assertIn(v2_name, names)

        call_act = op2.handle_rpc_request_v2(
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "tools/call",
                "params": {
                    "name": "mirror_v2_check_action",
                    "arguments": {
                        "payload": {
                            "action_type": "repo_mutation",
                            "target": "docs/a.md",
                            "provenance_channel": "TRUSTED_REPO",
                            "reversible": True,
                        }
                    },
                },
            }
        )
        self.assertFalse(call_act["result"]["isError"])
        parsed = json.loads(call_act["result"]["content"][0]["text"])
        self.assertEqual(parsed["verdict"], "DING")

    def test_mir_rri6_freeze_spec_still_23_of_23_verified(self) -> None:
        spec = REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v6" / "FREEZE-SPEC.json"
        rep = freeze_locks.verify_freeze_spec(spec, REPO_ROOT)
        self.assertTrue(rep.ok, f"MIR-RRI-6 freeze broken: {rep}")
        self.assertTrue(rep.fully_verified)
        self.assertEqual(rep.total_verified, 23)


if __name__ == "__main__":
    unittest.main()
