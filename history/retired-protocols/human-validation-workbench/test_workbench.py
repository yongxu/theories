#!/usr/bin/env python3
"""Unit and smoke tests for HVW1 (human-validation-workbench).

Pure Python 3.11+ stdlib (`-B -O` safe: zero bare `assert` statements).
Tests loopback HTTP UI, CLI subcommands, JSON schema validation,
actor_type == 'human' guard, SHA-256 lock tamper rejection, 7-day kill
criteria, and zero-external-socket invariants.
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest
import urllib.error
import urllib.request

HERE: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = HERE.parents[1]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import workbench  # noqa: E402


class TestHumanValidationWorkbench(unittest.TestCase):
    def test_01_actor_type_guard_and_schema_firewalls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = Path(td) / "ws"
            man = workbench.init_workspace(ws, participant_id="p_human_01")
            self.assertEqual(man["status"], "awaiting_human_run")
            self.assertEqual(man["lean_anchors"], [])

            for bad_actor in ("ai", "llm", "synthetic", "bot", ""):
                with self.assertRaises(ValueError):
                    workbench.build_and_record_session(
                        ws,
                        {
                            "actor_type": bad_actor,
                            "day_index": 1,
                            "mode": "compact",
                            "user_kept_on": True,
                            "flag_count": 1,
                            "open_locus_count": 0,
                            "helped_spot_blindspot": True,
                            "too_verbose": False,
                            "unmapped_edge": "",
                            "verbatim_notes": "Must be rejected",
                        },
                    )

            # Non-empty lean_anchors refused (独 ⊭)
            with self.assertRaises(ValueError):
                workbench.build_and_record_session(
                    ws,
                    {
                        "actor_type": "human",
                        "day_index": 1,
                        "mode": "compact",
                        "user_kept_on": True,
                        "flag_count": 1,
                        "open_locus_count": 0,
                        "helped_spot_blindspot": True,
                        "too_verbose": False,
                        "unmapped_edge": "",
                        "verbatim_notes": "Attempt smuggling Lean anchor",
                        "lean_anchors": ["Becoming.Kernel.Modal"],
                    },
                )

            rec = workbench.build_and_record_session(
                ws,
                {
                    "actor_type": "human",
                    "day_index": 1,
                    "timestamp_utc": "2026-12-09T10:00:00Z",
                    "mode": "compact",
                    "user_kept_on": True,
                    "flag_count": 2,
                    "open_locus_count": 1,
                    "helped_spot_blindspot": True,
                    "too_verbose": False,
                    "unmapped_edge": "dialect_idiom_unmapped",
                    "verbatim_notes": "Spotted silent assumption on vendor invoice.",
                },
            )
            self.assertEqual(rec["actor_type"], "human")
            self.assertEqual(rec["lean_anchors"], [])
            self.assertEqual(rec["epistemic_firewalls"]["model_world"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(rec["epistemic_firewalls"]["is_ought"], "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS")
            self.assertEqual(rec["unmapped_edge"], "dialect_idiom_unmapped")
            self.assertEqual(workbench.validate_session_record(rec), [])

    def test_02_sha256_tamper_detection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = Path(td) / "ws"
            workbench.init_workspace(ws, participant_id="p_human_02")
            workbench.build_and_record_session(
                ws,
                {
                    "actor_type": "human",
                    "day_index": 1,
                    "timestamp_utc": "2026-12-09T11:00:00Z",
                    "mode": "compact",
                    "user_kept_on": True,
                    "flag_count": 1,
                    "open_locus_count": 0,
                    "helped_spot_blindspot": False,
                    "too_verbose": False,
                    "unmapped_edge": "",
                    "verbatim_notes": "Original human note.",
                },
            )
            self.assertTrue(workbench.validate_workspace(ws)["valid"])

            # Tamper with verbatim_notes in sessions.jsonl
            sfile = ws / "sessions.jsonl"
            row = json.loads(sfile.read_text(encoding="utf-8").strip())
            row["verbatim_notes"] = "Tampered post-hoc note."
            sfile.write_text(json.dumps(row) + "\n", encoding="utf-8")

            res = workbench.validate_workspace(ws)
            self.assertFalse(res["valid"])
            self.assertIn("payload_sha256 mismatch", " ".join(res["errors"][0]["errors"]))

    def test_03_seven_day_kill_criteria_pass_and_kills(self) -> None:
        def _run_days(days_spec: list[dict[str, object]]) -> dict[str, object]:
            with tempfile.TemporaryDirectory() as td:
                ws = Path(td) / "ws"
                workbench.init_workspace(ws, participant_id="p_human_03")
                for idx, item in enumerate(days_spec, start=1):
                    workbench.build_and_record_session(
                        ws,
                        {
                            "actor_type": "human",
                            "day_index": idx,
                            "timestamp_utc": f"2026-12-{idx:02d}T12:00:00Z",
                            "mode": item.get("mode", "compact"),
                            "user_kept_on": item.get("user_kept_on", True),
                            "flag_count": item.get("flag_count", 2),
                            "open_locus_count": 1,
                            "helped_spot_blindspot": True,
                            "too_verbose": item.get("too_verbose", False),
                            "unmapped_edge": item.get("unmapped_edge", ""),
                            "verbatim_notes": f"Day {idx} human check.",
                        },
                    )
                return workbench.compute_seven_day_report(ws)

        # Insufficient data (< 7 days, high retention)
        insuff = _run_days([{"user_kept_on": True} for _ in range(3)])
        self.assertEqual(insuff["verdict"], "INSUFFICIENT_DATA")

        # 7-day PASS
        passed = _run_days([{"user_kept_on": idx != 6, "flag_count": 3, "too_verbose": idx == 2} for idx in range(7)])
        self.assertEqual(passed["verdict"], "PASS")
        self.assertEqual(passed["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(passed["lean_anchors"], [])

        # Kill 1: retention < 70%
        kill_ret = _run_days([{"user_kept_on": idx < 4} for idx in range(7)])
        self.assertEqual(kill_ret["verdict"], "KILL_TRIGGERED")

        # Kill 2: compact_flags > 6.0
        kill_flags = _run_days([{"flag_count": 7} for _ in range(7)])
        self.assertEqual(kill_flags["verdict"], "KILL_TRIGGERED")

        # Kill 3: too_verbose > 50%
        kill_verb = _run_days([{"too_verbose": idx < 4} for idx in range(7)])
        self.assertEqual(kill_verb["verdict"], "KILL_TRIGGERED")

    def test_04_loopback_http_and_zero_external_sockets(self) -> None:
        for bad_host in ("0.0.0.0", "192.168.1.10", "example.com", ""):
            with self.assertRaises(ValueError):
                workbench.validate_loopback_host(bad_host)

        html = workbench.build_workbench_html()
        self.assertNotIn("http://", html)
        self.assertNotIn("https://", html)

        with tempfile.TemporaryDirectory() as td:
            ws = Path(td) / "ws"
            workbench.init_workspace(ws, participant_id="p_http")
            srv = workbench.make_http_server(ws, host="127.0.0.1", port=0)
            port = int(srv.server_address[1])
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{port}/", timeout=5) as r:
                    self.assertEqual(r.status, 200)
                    self.assertIn("default-src 'self'", r.headers.get("Content-Security-Policy", ""))

                # Reject non-human actor via HTTP POST
                bad_req = urllib.request.Request(
                    f"http://127.0.0.1:{port}/api/session",
                    data=json.dumps({"actor_type": "ai", "day_index": 1, "user_kept_on": True, "verbatim_notes": "x"}).encode("utf-8"),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with self.assertRaises(urllib.error.HTTPError) as http_err:
                    urllib.request.urlopen(bad_req, timeout=5)
                self.assertEqual(http_err.exception.code, 400)

                # Accept valid human actor via HTTP POST
                ok_req = urllib.request.Request(
                    f"http://127.0.0.1:{port}/api/session",
                    data=json.dumps(
                        {
                            "actor_type": "human",
                            "day_index": 1,
                            "mode": "compact",
                            "user_kept_on": True,
                            "flag_count": 2,
                            "open_locus_count": 1,
                            "helped_spot_blindspot": True,
                            "too_verbose": False,
                            "unmapped_edge": "new_edge_x",
                            "verbatim_notes": "Loopback UI human note.",
                        }
                    ).encode("utf-8"),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(ok_req, timeout=5) as ok_resp:
                    self.assertEqual(ok_resp.status, 201)
                    body = json.loads(ok_resp.read().decode("utf-8"))
                    self.assertEqual(body["actor_type"], "human")
                    self.assertEqual(body["lean_anchors"], [])
            finally:
                srv.shutdown()
                srv.server_close()

    def test_05_cli_subcommands_and_dry_run(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = Path(td) / "cli_ws"
            env = {"PYTHONDONTWRITEBYTECODE": "1", "PATH": "/usr/bin:/bin:/usr/local/bin:/opt/homebrew/bin"}
            cmd_base = [sys.executable, "-B", "-O", str(HERE / "workbench.py")]

            r1 = subprocess.run(cmd_base + ["init", "--workspace", str(ws), "--participant", "cli_human"], capture_output=True, text=True, env=env, check=True)
            self.assertEqual(json.loads(r1.stdout)["status"], "awaiting_human_run")

            # Negative CLI non-human check
            r_bad = subprocess.run(
                cmd_base + ["session", "--workspace", str(ws), "--actor-type", "synthetic", "--notes", "bad"],
                capture_output=True,
                text=True,
                env=env,
            )
            self.assertNotEqual(r_bad.returncode, 0)

            r2 = subprocess.run(
                cmd_base + [
                    "session", "--workspace", str(ws), "--actor-type", "human",
                    "--day-index", "1", "--mode", "compact", "--kept-on", "true",
                    "--flag-count", "1", "--helped", "true", "--unmapped-edge", "cli_edge",
                    "--notes", "CLI human session note.",
                ],
                capture_output=True,
                text=True,
                env=env,
                check=True,
            )
            self.assertEqual(json.loads(r2.stdout)["actor_type"], "human")

            r3 = subprocess.run(cmd_base + ["validate", "--workspace", str(ws)], capture_output=True, text=True, env=env, check=True)
            self.assertTrue(json.loads(r3.stdout)["valid"])

            r4 = subprocess.run(cmd_base + ["report", "--workspace", str(ws)], capture_output=True, text=True, env=env, check=True)
            self.assertEqual(json.loads(r4.stdout)["verdict"], "INSUFFICIENT_DATA")

            r5 = subprocess.run(cmd_base + ["dry-run"], capture_output=True, text=True, env=env, check=True)
            dry = json.loads(r5.stdout)
            self.assertEqual(dry["dry_run_status"], "PASS")
            self.assertTrue(dry["ai_actor_refused"])
            self.assertTrue(dry["loopback_http_ok"])
            self.assertEqual(dry["smoke_report_verdict"], "PASS")
            self.assertEqual(dry["lean_anchors"], [])

    def test_06_hygiene_no_bare_asserts_no_paid_libs(self) -> None:
        banned_mods = {"requests", "httpx", "torch", "ollama"}
        for py in (HERE / "workbench.py", HERE / "test_workbench.py"):
            tree = ast.parse(py.read_text(encoding="utf-8"), filename=str(py))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert found in {py}")
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertNotIn(alias.name.split(".")[0], banned_mods)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    self.assertNotIn(node.module.split(".")[0], banned_mods)

    def test_07_malformed_http_payloads_and_bool_day_index_rejected(self) -> None:
        import socket

        with tempfile.TemporaryDirectory() as td:
            ws = Path(td) / "ws"
            workbench.init_workspace(ws, participant_id="p_adv")

            # Bool coerced to int on day_index must be rejected
            with self.assertRaises(ValueError):
                workbench.build_and_record_session(
                    ws,
                    {
                        "actor_type": "human",
                        "day_index": True,
                        "mode": "compact",
                        "user_kept_on": True,
                        "verbatim_notes": "bool day_index attempt",
                    },
                )

            srv = workbench.make_http_server(ws, host="127.0.0.1", port=0)
            port = int(srv.server_address[1])
            th = threading.Thread(target=srv.serve_forever, daemon=True)
            th.start()
            try:
                for body in (b"[]", b"null", b"123"):
                    req = (
                        f"POST /api/session HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\n"
                        f"Content-Type: application/json\r\nContent-Length: {len(body)}\r\n\r\n"
                    ).encode("ascii") + body
                    with socket.create_connection(("127.0.0.1", port), timeout=3) as sock:
                        sock.sendall(req)
                        sock.shutdown(socket.SHUT_WR)
                        resp = sock.recv(4096)
                    self.assertTrue(resp.startswith(b"HTTP/1."), f"Expected HTTP 400 response for {body!r}, got {resp!r}")
                    self.assertIn(b"400", resp.split(b"\r\n", 1)[0])

                bad_cl = b"POST /api/session HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: abc\r\n\r\n{}"
                with socket.create_connection(("127.0.0.1", port), timeout=3) as sock:
                    sock.sendall(bad_cl)
                    sock.shutdown(socket.SHUT_WR)
                    resp_cl = sock.recv(4096)
                self.assertTrue(resp_cl.startswith(b"HTTP/1."), f"Expected HTTP 400 for bad Content-Length, got {resp_cl!r}")
                self.assertIn(b"400", resp_cl.split(b"\r\n", 1)[0])
            finally:
                srv.shutdown()
                srv.server_close()


if __name__ == "__main__":
    unittest.main()
