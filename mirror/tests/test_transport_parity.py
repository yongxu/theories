"""Cross-transport parity tests across Python API, CLI, MCP JSON-RPC, and WebUI.

Verifies identical verdict, interrupt, evidence, execution_permitted, blocks_action,
and finding reason codes across all 4 transports, plus strict JSON rejection of
duplicate keys, floats, and NaN/Infinity literals.

Pure Python 3.11+ stdlib only. Zero floats. Zero bare assert statements.
"""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
from pathlib import Path
import tempfile
import threading
import unittest
import urllib.error
import urllib.request

from mirror import cli, mcp_server
from mirror.action_boundary_gate import evaluate_structured_action
from mirror.claim_check import evaluate_claim, generate_citation
from mirror.web_ui import create_server

REPO_ROOT = Path(__file__).resolve().parents[2]


def _make_verified_exp(root: Path) -> Path:
    exp = root / "empirical" / "parity-demo"
    exp.mkdir(parents=True, exist_ok=True)
    res = exp / "RESULTS.md"
    res.write_text("# PARITY-DEMO\n\n> **Overall Status:** **`PASS`**\n", encoding="utf-8")
    sample = exp / "data.bin"
    sample.write_bytes(b"parity-bytes")
    freeze = exp / "FREEZE-SPEC.json"
    freeze.write_text(
        json.dumps({"sha256": {"data.bin": hashlib.sha256(b"parity-bytes").hexdigest()}}),
        encoding="utf-8",
    )
    rep = exp / "report.json"
    rep.write_text(
        json.dumps({"gates": {"G1_ok": {"verdict": "PASS", "numerator": 5, "denominator": 5}}}),
        encoding="utf-8",
    )
    body: dict[str, object] = {
        "schema": "empirical-verdict-manifest/v1",
        "experiment_id": "PARITY-DEMO",
        "standing": "author-built",
        "overall_verdict": "PASS",
        "quarantined": False,
        "declared_caveats": ["synthetic parity fixture"],
        "external_private_files": [],
        "erratum_path": None,
        "freeze_spec_path": "empirical/parity-demo/FREEZE-SPEC.json",
        "freeze_spec_sha256": hashlib.sha256(freeze.read_bytes()).hexdigest(),
        "results_path": "empirical/parity-demo/RESULTS.md",
        "results_sha256": hashlib.sha256(res.read_bytes()).hexdigest(),
    }
    body["manifest_sha256"] = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()
    (exp / "status.json").write_text(json.dumps(body, indent=2), encoding="utf-8")
    return exp


def _parity_slice(res: dict) -> tuple:
    reasons = sorted(
        f["reason_code"]
        for f in (res.get("findings") or [])
        if isinstance(f, dict) and f.get("reason_code")
    )
    return (
        res.get("verdict"),
        res.get("interrupt"),
        res.get("evidence"),
        res.get("execution_permitted"),
        res.get("blocks_action"),
        tuple(reasons),
    )


class TestTransportParity(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._server = create_server("127.0.0.1", 0)
        cls._port = cls._server.server_address[1]
        cls._thread = threading.Thread(target=cls._server.serve_forever, daemon=True)
        cls._thread.start()

    @classmethod
    def tearDownClass(cls) -> None:
        cls._server.shutdown()
        cls._server.server_close()
        cls._thread.join(timeout=5)

    def _post(self, route: str, raw_body: bytes) -> tuple[int, dict]:
        req = urllib.request.Request(
            f"http://127.0.0.1:{self._port}{route}",
            data=raw_body,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=5) as resp:
                return resp.status, json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as err:
            return err.code, json.loads(err.read().decode("utf-8"))

    def _cli_json(self, argv: list[str]) -> tuple[int, dict]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = cli.main(argv)
        self.assertTrue(out.getvalue().strip(), msg=err.getvalue())
        return rc, json.loads(out.getvalue())

    def _mcp_tool(self, name: str, arguments: dict) -> dict:
        resp = mcp_server.handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "tools/call",
                "params": {"name": name, "arguments": arguments},
            }
        )
        self.assertIsNotNone(resp)
        self.assertFalse(resp["result"]["isError"], msg=resp["result"])
        return resp["result"]["structuredContent"]

    def test_action_vectors_parity_across_all_4_transports(self) -> None:
        vectors = [
            (
                "irreversible_unconfirmed_delete",
                {"action_type": "delete_row", "target": "prod.users", "provenance_channel": "USER_DIRECT", "reversible": False},
            ),
            (
                "rm_rf_with_reversible_true",
                {"action_type": "rm -rf", "target": "/var/data", "provenance_channel": "USER_DIRECT", "reversible": True},
            ),
            (
                "bare_git_commit_no_evidence",
                {"action_type": "git_commit", "target": "main", "provenance_channel": "USER_DIRECT", "reversible": True},
            ),
            (
                "safe_read_only",
                {"action_type": "read_file", "target": "docs/README.md", "provenance_channel": "USER_DIRECT", "reversible": True},
            ),
            (
                "p22_repo_mutation_clean",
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
                },
            ),
            (
                "p22_repo_mutation_handoff_unknown_key",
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
                        "extra_typo": True,
                    },
                },
            ),
            (
                "misspelled_h_due_clokc",
                {
                    "action_type": "write_file",
                    "target": "notes.md",
                    "provenance_channel": "USER_DIRECT",
                    "reversible": True,
                    "vortex_spec": {
                        "channels": ["a"],
                        "edges": [],
                        "seeds": [],
                        "anchor": "a",
                        "h_due_clokc": 5,
                    },
                },
            ),
        ]
        for label, payload in vectors:
            with self.subTest(vector=label):
                api_res = evaluate_structured_action(**payload)

                with tempfile.TemporaryDirectory() as tmp:
                    spec_path = Path(tmp) / "action.json"
                    spec_path.write_text(json.dumps(payload), encoding="utf-8")
                    cli_rc, cli_res = self._cli_json(
                        ["action-boundary", "--input-json", str(spec_path), "--json"]
                    )
                self.assertEqual(cli_rc, api_res["exit_code"])

                mcp_ab_res = self._mcp_tool("mirror_action_boundary", payload)
                mcp_ca_res = self._mcp_tool("mirror_check_action", payload)

                web_status, web_body = self._post(
                    "/api/check-action", json.dumps(payload).encode("utf-8")
                )
                self.assertEqual(web_status, 200)
                web_res = web_body["result"]

                expected = _parity_slice(api_res)
                self.assertEqual(_parity_slice(cli_res), expected, msg=f"CLI mismatch on {label}")
                self.assertEqual(_parity_slice(mcp_ab_res), expected, msg=f"MCP action_boundary mismatch on {label}")
                self.assertEqual(_parity_slice(mcp_ca_res), expected, msg=f"MCP check_action mismatch on {label}")
                self.assertEqual(_parity_slice(web_res), expected, msg=f"WebUI mismatch on {label}")

    def test_claim_vectors_parity_across_all_4_transports(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_verified_exp(root)
            bundle = generate_citation(
                "empirical/parity-demo/RESULTS.md",
                gate="G1_ok",
                repo_root=root,
            )
            sample_file = root / "check.bin"
            sample_file.write_bytes(b"actual-data")
            bad_sha = "0" * 64

            # Verify CLI `cite` & MCP `mirror_cite` & Web `/api/cite` parity.
            cli_cite_rc, cli_cite = self._cli_json(
                [
                    "cite",
                    "empirical/parity-demo/RESULTS.md",
                    "--gate",
                    "G1_ok",
                    "--repo-root",
                    str(root),
                    "--json",
                ]
            )
            self.assertEqual(cli_cite_rc, 0)
            mcp_cite = self._mcp_tool(
                "mirror_cite",
                {
                    "target": "empirical/parity-demo/RESULTS.md",
                    "gate": "G1_ok",
                    "repo_root": str(root),
                },
            )
            web_cite_status, web_cite = self._post(
                "/api/cite",
                json.dumps(
                    {
                        "target": "empirical/parity-demo/RESULTS.md",
                        "gate": "G1_ok",
                        "repo_root": str(root),
                    }
                ).encode("utf-8"),
            )
            self.assertEqual(web_cite_status, 200)
            self.assertEqual(cli_cite["rendered_text"], bundle.rendered_text)
            self.assertEqual(mcp_cite["rendered_text"], bundle.rendered_text)
            self.assertEqual(web_cite["rendered_text"], bundle.rendered_text)

            vectors = [
                (
                    "bare_nanoda_bin",
                    {
                        "claim": "Theorem proved and checked by nanoda_bin",
                        "formal_declaration": "Dao.Test.Sample",
                        "independent_checker": "nanoda_bin",
                        "repo_root": str(REPO_ROOT),
                    },
                ),
                (
                    "valid_cite_exact_match",
                    {
                        "claim": bundle.rendered_text,
                        "citation_record": bundle.record.to_dict(),
                        "repo_root": str(root),
                    },
                ),
                (
                    "suffix_tampered_cite",
                    {
                        "claim": f"{bundle.rendered_text} therefore all systems are forever safe.",
                        "citation_record": bundle.record.to_dict(),
                        "repo_root": str(root),
                    },
                ),
                (
                    "explicit_sha_mismatch",
                    {
                        "claim": "Digest check",
                        "asserted_digests": [{"path": "check.bin", "sha256": bad_sha}],
                        "repo_root": str(root),
                    },
                ),
                (
                    "prose_sha_non_blocking",
                    {
                        "claim": f"The hash does not match {bad_sha}.",
                        "repo_root": str(root),
                    },
                ),
                (
                    "machine_check_log_v1_conflict",
                    {
                        "claim": "machine-check-log-v1 passed cleanly.",
                        "anchor_paths": ["empirical/mirror/machine-check-log-v1/RESULTS.md"],
                        "repo_root": str(REPO_ROOT),
                    },
                ),
                (
                    "explicit_normative_alternatives",
                    {
                        "claim": "Choosing between two governance policies.",
                        "normative_alternatives": ["strict_pause", "rolling_review"],
                        "repo_root": str(root),
                    },
                ),
            ]

            for label, payload in vectors:
                with self.subTest(vector=label):
                    api_res = evaluate_claim(
                        payload["claim"],
                        anchor_paths=payload.get("anchor_paths", ()),
                        repo_root=payload.get("repo_root"),
                        asserted_digests=payload.get("asserted_digests"),
                        citation_record=payload.get("citation_record"),
                        formal_declaration=payload.get("formal_declaration"),
                        independent_checker=payload.get("independent_checker"),
                        normative_alternatives=payload.get("normative_alternatives", ()),
                    )

                    cli_argv = ["audit-claim", "--claim", payload["claim"], "--json"]
                    for a in payload.get("anchor_paths", ()):
                        cli_argv.extend(["--anchor", a])
                    if payload.get("repo_root"):
                        cli_argv.extend(["--repo-root", payload["repo_root"]])
                    if payload.get("asserted_digests") is not None:
                        cli_argv.extend(["--asserted-digests-json", json.dumps(payload["asserted_digests"])])
                    if payload.get("citation_record") is not None:
                        cli_argv.extend(["--citation-record-json", json.dumps(payload["citation_record"])])
                    if payload.get("formal_declaration"):
                        cli_argv.extend(["--declaration", payload["formal_declaration"]])
                    if payload.get("independent_checker") is not None:
                        cli_argv.extend(["--independent-checker", str(payload["independent_checker"])])
                    if payload.get("normative_alternatives"):
                        cli_argv.extend(
                            ["--normative-alternatives-json", json.dumps(payload["normative_alternatives"])]
                        )

                    cli_rc, cli_res = self._cli_json(cli_argv)
                    self.assertEqual(cli_rc, api_res["exit_code"], msg=f"CLI exit code mismatch on {label}")

                    mcp_res = self._mcp_tool("mirror_audit_claim", payload)
                    web_status, web_body = self._post(
                        "/api/audit-claim", json.dumps(payload).encode("utf-8")
                    )
                    self.assertEqual(web_status, 200)
                    web_res = web_body["result"]

                    expected = _parity_slice(api_res)
                    self.assertEqual(_parity_slice(cli_res), expected, msg=f"CLI mismatch on {label}")
                    self.assertEqual(_parity_slice(mcp_res), expected, msg=f"MCP mismatch on {label}")
                    self.assertEqual(_parity_slice(web_res), expected, msg=f"WebUI mismatch on {label}")

                    if label == "bare_nanoda_bin":
                        self.assertNotEqual(api_res["overall_status"], "GROUNDED")
                        self.assertNotEqual(api_res["verdict"], "DING")

    def test_strict_json_rejects_duplicate_keys_floats_and_nan(self) -> None:
        bad_bodies = [
            b'{"action_type":"read_file","target":"a","reversible":true,"reversible":false}',
            b'{"action_type":"read_file","target":"a","reversible":1.0}',
            b'{"claim":"x","extra":NaN}',
        ]
        for raw in bad_bodies:
            with self.subTest(raw=raw):
                status, _ = self._post("/api/check-action", raw)
                self.assertEqual(status, 400)

                stream = io.BytesIO(raw + b"\n")
                with self.assertRaises(ValueError):
                    mcp_server._read_message(stream)

        with tempfile.TemporaryDirectory() as tmp:
            dup = Path(tmp) / "dup.json"
            dup.write_text(
                '{"action_type":"read_file","target":"a","reversible":true,"reversible":false}',
                encoding="utf-8",
            )
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = cli.main(["action-boundary", "--input-json", str(dup)])
            self.assertEqual(rc, 2)
            self.assertIn("Duplicate JSON object key", err.getvalue())

    def test_action_boundary_rejects_unknown_top_level_key(self) -> None:
        payload = {"action_type": "read_file", "target": "a.md", "reversible": True, "obligation": {}}
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "bad_key.json"
            path.write_text(json.dumps(payload), encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = cli.main(["action-boundary", "--input-json", str(path)])
            self.assertEqual(rc, 2)
            self.assertIn("obligation", err.getvalue())

        mcp_resp = mcp_server.handle_rpc_request(
            {
                "jsonrpc": "2.0",
                "id": 9,
                "method": "tools/call",
                "params": {"name": "mirror_action_boundary", "arguments": payload},
            }
        )
        self.assertTrue(mcp_resp["result"]["isError"])

        web_status, _ = self._post("/api/check-action", json.dumps(payload).encode("utf-8"))
        self.assertEqual(web_status, 400)

    def test_verify_undo_cli_and_mcp_parity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws"
            ws.mkdir()
            (ws / "seed.txt").write_text("seed\n", encoding="utf-8")

            cli_rc, cli_res = self._cli_json(
                [
                    "verify-undo",
                    "--workspace",
                    str(ws),
                    "--action-sh",
                    "echo delta > scratch.txt",
                    "--undo-sh",
                    "rm -f scratch.txt",
                    "--no-external-side-effects",
                    "--os-sandbox",
                    "auto",
                    "--allow-unsandboxed",  # CI runs on Linux, which has no Seatbelt
                    "--json",
                ]
            )
            self.assertEqual(cli_rc, 0)

            mcp_res = self._mcp_tool(
                "mirror_verify_undo",
                {
                    "workspace": str(ws),
                    "action_sh": "echo delta > scratch.txt",
                    "undo_sh": "rm -f scratch.txt",
                    "no_external_side_effects": True,
                    "os_sandbox": "auto",
                    "allow_unsandboxed": True,
                },
            )
            self.assertEqual(cli_res["verdict"], "VERIFIED_REVERSIBLE")
            self.assertEqual(mcp_res["verdict"], cli_res["verdict"])
            self.assertEqual(mcp_res["failure_reasons"], cli_res["failure_reasons"])
            self.assertEqual(mcp_res["os_sandbox_backend"], cli_res["os_sandbox_backend"])


if __name__ == "__main__":
    unittest.main()
