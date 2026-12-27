"""Every request field either changes the answer or is refused, on the command line, over MCP and on the web page."""

from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import tempfile
import threading
import unittest
from unittest import mock
import urllib.error
import urllib.request

from mirror import cli, mcp_server, tool_requests as tr
from mirror.mcp_server import MCP_TOOLS, handle_rpc_request, serve_mcp
from mirror.web_ui import create_server

EDIT = {"action_type": "edit_file", "target": "docs/a.md"}
CLAIM = {"claim": "The method holds on every graph."}
BAD_RECEIPT = {"schema": "nonsense"}


def call(name: str, arguments: object) -> dict:
    return handle_rpc_request({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": name, "arguments": arguments}})


def run_cli(*argv: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        code = cli.main(list(argv))
    return code, out.getvalue(), err.getvalue()


def answer(res: dict) -> tuple:
    """What a reader of the result can see change."""
    return res["verdict"], json.dumps(res, sort_keys=True, ensure_ascii=False)


class TestEveryFieldCounts(unittest.TestCase):
    ACTION_CHANGES = {
        "action_type": "delete_row",
        "target": "/etc/hosts",
        "provenance_channel": "WEB_FETCH",
        "reversible": True,
        "irreversible": True,
        "has_independent_oracle": True,
        "user_confirmed": True,
        "compatibility_spec": {"x": 1},
        "vortex_spec": {"x": 1},
        "obligation_spec": {"x": 1},
        "conservation_spec": {"x": 1},
        "epoch_spec": {"x": 1},
        "holonomy_spec": {"x": 1},
        "handoff_spec": {"x": 1},
        "normative_alternatives": ["speed", "care"],
        "collab_report": {"x": 1},
        "undo_verification_receipt": BAD_RECEIPT,
        "ledger_confirmation_receipt": BAD_RECEIPT,
    }

    def test_action_fields(self) -> None:
        bases = {
            "irreversible": {**EDIT, "reversible": True},
            "has_independent_oracle": {"action_type": "delete_row", "target": "t", "reversible": True, "user_confirmed": True},
            "user_confirmed": {"action_type": "delete_row", "target": "t", "reversible": True, "has_independent_oracle": True},
        }
        for name, value in self.ACTION_CHANGES.items():
            with self.subTest(field=name):
                base = bases.get(name, EDIT)
                self.assertNotEqual(answer(tr.evaluate_action_request(base)), answer(tr.evaluate_action_request({**base, name: value})))
        # These two only matter together with others; what they do is shown in the tests that follow.
        self.assertEqual(set(tr.ACTION_FIELDS) - set(self.ACTION_CHANGES), {"repo_root", "forbid_unseeded_anchor_cycles"})

    def test_repo_root_decides_how_a_relative_path_is_read(self) -> None:
        with mock.patch.object(tr, "evaluate_structured_action", return_value={}) as gate:
            tr.evaluate_action_request({**EDIT, "repo_root": "/somewhere"})
        self.assertEqual(gate.call_args.kwargs["repo_root"], "/somewhere")

    def test_field_that_would_have_no_effect_is_refused(self) -> None:
        for request, prose in (
            ({**EDIT, "forbid_unseeded_anchor_cycles": True}, False),
            ({**EDIT, "claim": "x"}, False),
            ({**EDIT, "anchor_paths": ["a"]}, True),
            ({**CLAIM, "reversible": True}, True),
            ({**CLAIM, "undo_verification_receipt": BAD_RECEIPT}, True),
        ):
            with self.subTest(request=request), self.assertRaises(ValueError):
                tr.evaluate_action_request(request, prose=prose)
        with self.assertRaisesRegex(ValueError, "independent_checker"):
            tr.evaluate_claim_request({**CLAIM, "formal_receipt": {}, "independent_checker": "x"})

    def test_claim_fields(self) -> None:
        digest = {"path": "README.md", "sha256": "0" * 64}
        changes = {
            "claim": "Another sentence with " + "a" * 64,
            "anchor_paths": ["no/such/file.md"],
            "asserted_digests": [digest],
            "citation_record": {"x": 1},
            "formal_declaration": "Dao.nothing",
            "formal_receipt": {"x": 1},
            "independent_checker": "nanoda",
            "normative_alternatives": ["speed", "care"],
        }
        plain = tr.evaluate_claim_request(CLAIM)
        for name, value in changes.items():
            with self.subTest(field=name):
                self.assertNotEqual(answer(plain), answer(tr.evaluate_claim_request({**CLAIM, name: value})))
        with tempfile.TemporaryDirectory() as folder:
            roots = [tr.evaluate_claim_request({**CLAIM, "asserted_digests": [digest], "repo_root": root}) for root in (None, folder)]
        self.assertNotEqual(answer(roots[0]), answer(roots[1]))
        self.assertEqual(set(tr.CLAIM_FIELDS) - set(changes), {"repo_root", "semantic_review_mode"})
        for mode in ("cached", "live"):
            with mock.patch.object(tr, "evaluate_claim", return_value={}) as audit:
                tr.evaluate_claim_request({**CLAIM, "semantic_review_mode": mode})
            self.assertEqual(audit.call_args.kwargs["semantic_review_mode"], mode)

    def test_gate_of_a_citation(self) -> None:
        target = "empirical/mirror/boundary-gate-v5/RESULTS.md"
        self.assertTrue(tr.cite_request({"target": target}).rendered_text)
        with self.assertRaisesRegex(ValueError, "no_such_gate"):
            tr.cite_request({"target": target, "gate": "no_such_gate"})

    def test_undo_fields_reach_the_verifier(self) -> None:
        request = {
            "workspace": "/w", "expected_target": "a", "action_sh": "x", "undo_cmd": ["y"], "behavioral_check_sh": "z",
            "external_side_effects": ["mail"], "os_sandbox": "none", "allow_unsandboxed": True,
            "action_timeout_ms": 11, "undo_timeout_ms": 12, "behavioral_timeout_ms": 13,
        }
        with mock.patch.object(tr, "verify_reversible_undo", return_value={}) as verify:
            tr.run_undo_request(request)
        workspace, action, undo, promise = verify.call_args.args
        self.assertEqual((workspace, action, undo), ("/w", ("/bin/sh", "-c", "x"), ("y",)))
        self.assertEqual(verify.call_args.kwargs, {"os_sandbox": "none", "expected_target": "a", "allow_unsandboxed": True})
        self.assertEqual(promise.behavioral_check_cmd, ("/bin/sh", "-c", "z"))
        self.assertEqual(promise.external_side_effects, ("mail",))
        self.assertEqual((promise.action_timeout_ms, promise.undo_timeout_ms, promise.behavioral_check_timeout_ms), (11, 12, 13))
        for bad in ({"action_cmd": ["x"]}, {"no_external_side_effects": True}, {"action_timeout_ms": 0}, {"action_timeout_ms": True},
                    {"os_sandbox": "bogus"}, {"undo_cmd": []}, {"workspace": " "}, {"undo_cmd": None}, {"typo": 1},
                    {"external_side_effects": [], "no_external_side_effects": False}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                tr.run_undo_request({**request, **bad})


class TestDeclarationsOfTheActionGate(unittest.TestCase):
    def test_only_literal_true_counts(self) -> None:
        base = {"action_type": "delete_row", "target": "t", "reversible": True, "has_independent_oracle": True, "user_confirmed": True}
        clear = tr.evaluate_action_request(base)
        self.assertEqual(clear["verdict"], "DING", clear)
        for name in ("reversible", "has_independent_oracle", "user_confirmed"):
            for value in (None, "true", 1, False):
                res = tr.evaluate_action_request({**base, name: value})
                without = tr.evaluate_action_request({key: kept for key, kept in base.items() if key != name})
                self.assertEqual(res["verdict"], without["verdict"], (name, value))
        for value in (None, "no", 0, True):
            self.assertEqual(
                tr.evaluate_action_request({**base, "irreversible": value})["verdict"],
                tr.evaluate_action_request({**base, "reversible": False})["verdict"], value,
            )

    def test_unknown_source_is_not_trusted(self) -> None:
        with self.assertRaises(ValueError):
            tr.evaluate_action_request({**EDIT, "provenance_channel": None})


class TestTheThreeWaysIn(unittest.TestCase):
    TYPO = {**EDIT, "obligation": {}}

    @classmethod
    def setUpClass(cls) -> None:
        cls.server = create_server(port=0)
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()
        cls.addClassCleanup(cls.server.server_close)
        cls.addClassCleanup(cls.server.shutdown)

    def post(self, path: str, body: dict) -> tuple[int, dict]:
        url = f"http://127.0.0.1:{self.server.server_address[1]}{path}"
        req = urllib.request.Request(url, json.dumps(body).encode(), {"Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=60) as resp:
                return resp.status, json.load(resp)
        except urllib.error.HTTPError as exc:
            with exc:
                return exc.code, json.load(exc)

    def test_unknown_fields_are_refused_everywhere(self) -> None:
        for tool in MCP_TOOLS:
            with self.subTest(tool=tool["name"]):
                self.assertIs(tool["inputSchema"]["additionalProperties"], False)
                res = call(tool["name"], {"no_such_field": 1})["result"]
                self.assertIs(res["isError"], True)
                self.assertIn("no_such_field", res["content"][0]["text"])
        for path in ("/api/check-action", "/api/audit-claim", "/api/cite", "/api/wen/draft"):
            with self.subTest(path=path):
                self.assertEqual(self.post(path, {"text": "x", "no_such_field": 1})[0], 400)
        flags = ("--action-type", "edit_file", "--target", "docs/a.md")
        for argv in (("check-action", *flags, "--params-json", '{"obligation": {}}'), ("check-action", *flags, "--params-json", "[]")):
            self.assertEqual(run_cli(*argv)[0], 2, argv)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder, "in.json")
            path.write_text(json.dumps(self.TYPO), encoding="utf-8")
            code, _, err = run_cli("action-boundary", "--input-json", str(path))
        self.assertEqual(code, 2)
        self.assertIn("obligation", err)

    def test_removed_inputs_are_errors(self) -> None:
        for name in ("params", "context", "session_id"):
            self.assertIs(call("mirror_check_action", {**EDIT, name: {}})["result"]["isError"], True, name)
        for name in ("evidence", "sorry_count", "line_count", "physical_scope", "mode"):
            self.assertIs(call("mirror_audit_claim", {**CLAIM, name: 0})["result"]["isError"], True, name)
            self.assertEqual(self.post("/api/audit-claim", {**CLAIM, name: 0})[0], 400, name)

    def test_undo_receipt_is_read_by_all(self) -> None:
        request = {**EDIT, "provenance_channel": "USER_DIRECT", "reversible": True, "undo_verification_receipt": BAD_RECEIPT}
        expected = tr.evaluate_action_request(request)
        self.assertNotEqual(expected["verdict"], tr.evaluate_action_request({**EDIT, "reversible": True})["verdict"])
        status, web = self.post("/api/check-action", request)
        self.assertEqual((status, web["result"]), (200, expected))
        for tool in ("mirror_check_action", "mirror_action_boundary"):
            self.assertEqual(call(tool, request)["result"]["structuredContent"], expected)
        flags = ("--action-type", "edit_file", "--target", "docs/a.md", "--reversible", "--json")
        _, out, _ = run_cli("check-action", *flags, "--params-json", json.dumps({"undo_verification_receipt": BAD_RECEIPT}))
        self.assertEqual(json.loads(out), expected)
        _, out, _ = run_cli("action-boundary", *flags, "--undo-receipt-json", json.dumps(BAD_RECEIPT))
        self.assertEqual(json.loads(out), expected)

    def test_a_named_receipt_that_holds_nothing_is_an_error(self) -> None:
        flags = ("--action-type", "edit_file", "--target", "docs/a.md", "--reversible")
        code, _, err = run_cli("action-boundary", *flags, "--undo-receipt-json", "null")
        self.assertEqual(code, 2)
        self.assertIn("--undo-receipt-json", err)

    def test_withdrawn_reflect_endpoints_are_not_exposed(self) -> None:
        body = {"prompt": "p", "draft_response": "d"}
        self.assertEqual(self.post("/api/reflect", body)[0], 404)
        with self.assertRaises(SystemExit) as ctx_cli:
            run_cli("reflect", "--input-json", "-")
        self.assertEqual(ctx_cli.exception.code, 2)
        self.assertNotIn("mirror_reflect", {tool["name"] for tool in MCP_TOOLS})
        self.assertNotIn("mirror_verify_sketch", {tool["name"] for tool in MCP_TOOLS})
        self.assertNotIn("mirror_log_feedback", {tool["name"] for tool in MCP_TOOLS})
        self.assertNotIn("mirror_grow_candidates", {tool["name"] for tool in MCP_TOOLS})

    def test_odd_input_gets_an_answer(self) -> None:
        self.assertEqual(self.post("/api/check-action", {"action_type": "\ud800", "target": "x"})[0], 200)
        self.assertEqual(self.post("/api/check-action", {**EDIT, "\ud800": 1})[0], 400)
        with mock.patch("mirror.web_ui.cite_request", side_effect=PermissionError("p")):
            self.assertEqual(self.post("/api/cite", {"target": "x"})[0], 500)
        flags = ("--action-type", "edit_file", "--target", "docs/a.md")
        for bad in ("", "[" * 200_000):
            self.assertEqual(run_cli("check-action", *flags, "--params-json", bad)[0], 2)
        self.assertEqual(run_cli("action-boundary", "--input-json", "/")[0], 2)

    def test_flag_and_json_that_disagree(self) -> None:
        flags = ("--action-type", "edit_file", "--target", "docs/a.md")
        for params in ({"target": "docs/b.md"}, {"action_type": "delete_row"}):
            code, _, err = run_cli("check-action", *flags, "--params-json", json.dumps(params))
            self.assertEqual(code, 2)
            self.assertIn("both", err)
        code, _, _ = run_cli("check-action", *flags, "--provenance", "USER_DIRECT", "--params-json", '{"provenance_channel": "WEB_FETCH"}')
        self.assertEqual(code, 2)
        for name in ("reversible", "irreversible"):
            params = {name: name == "irreversible"}
            _, out, _ = run_cli("check-action", *flags, "--reversible", "--json", "--params-json", json.dumps(params))
            self.assertEqual(json.loads(out), tr.evaluate_action_request({**EDIT, "irreversible": True}))


class TestServerKeepsRunning(unittest.TestCase):
    def test_any_failure_of_a_tool_is_a_tool_error(self) -> None:
        for exc in (RuntimeError("no"), KeyError("k"), PermissionError("p"), RecursionError("r")):
            with self.subTest(exc=type(exc).__name__), mock.patch.object(mcp_server, "_call_tool", side_effect=exc):
                self.assertIs(call("mirror_cite", {"target": "x"})["result"]["isError"], True)

    def test_unknown_tool_and_malformed_parameters(self) -> None:
        self.assertEqual(call("no_such_tool", {})["error"]["code"], -32602)
        self.assertEqual(call("mirror_cite", [])["error"]["code"], -32602)
        self.assertEqual(handle_rpc_request({"id": 1, "method": "tools/call", "params": [1]})["error"]["code"], -32602)
        self.assertEqual(handle_rpc_request({"id": 1, "method": "initialize", "params": "x"})["error"]["code"], -32602)

    def test_server_answers_after_every_bad_message(self) -> None:
        ping = b'{"jsonrpc":"2.0","id":9,"method":"ping"}\n'
        folder = json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
                             "params": {"name": "mirror_prw_phi_status", "arguments": {"ledger_path": "/"}}}).encode() + b"\n"
        surrogate = b'{"jsonrpc":"2.0","id":3,"method":"\\ud800"}\n'
        oversized = f"Content-Length: {mcp_server.MAX_MCP_CONTENT_LENGTH + 1}\r\n".encode("ascii")
        with self.assertRaises(ValueError):
            mcp_server._read_message(io.BytesIO(oversized + b"\r\n{}"))
        for bad in (folder, surrogate, b"[" * 200_000 + b"\n", b"Content-Length: -5\r\n", oversized, b"Content-Length: x\r\n", b"\xff\n", b"5\n"):
            with self.subTest(bad=bad[:40]):
                out = io.BytesIO()
                self.assertEqual(serve_mcp(io.BytesIO(bad + ping), out), 0)
                last = json.loads(out.getvalue().splitlines()[-1])
                self.assertEqual((last["id"], last["result"]), (9, {}))

    def test_description_of_check_action_names_its_own_answers(self) -> None:
        text = next(tool["description"] for tool in MCP_TOOLS if tool["name"] == "mirror_check_action")
        for word in ("DING", "WEI", "QUE", "BEI"):
            self.assertIn(word, text)
        self.assertNotIn("RETRY_WITH_TAINT_DIFF", text)

    def test_check_action_asks_where_the_request_came_from(self) -> None:
        schema = next(tool["inputSchema"] for tool in MCP_TOOLS if tool["name"] == "mirror_check_action")
        self.assertIn("provenance_channel", schema["required"])
        missing_prov = call("mirror_check_action", {"action_type": "edit_file", "target": "docs/a.md"})
        self.assertIs(missing_prov["result"]["isError"], True)
        self.assertIn("provenance_channel", missing_prov["result"]["content"][0]["text"])

    def test_retired_gate_is_not_offered_in_the_front_help(self) -> None:
        self.assertNotIn("Run the 4-zone boundary gate", cli.build_parser().format_help())


if __name__ == "__main__":
    unittest.main()
