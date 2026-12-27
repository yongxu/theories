"""Unit tests for authoritative `daoli_verified_gov_exec.wasm` runtime wiring.

Pure Python 3 stdlib only.
ZERO bare `assert`, ZERO floating-point literals or identifiers, ZERO semicolons,
line width <= 100 chars, zero hardcoded host paths.
"""
from __future__ import annotations

import ast
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import tokenize
import unittest
from unittest import mock

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "wen" / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "wen" / "scripts"))

import emit_verified_gov_exec_wasm as emitter  # noqa: E402
from mirror import gov_exec_wasm_runtime as gwr  # noqa: E402
from mirror import sovereign_governance as sg  # noqa: E402
from mirror.tests.needs_lean import needs_lean  # noqa: E402


def _clean_state(
    *,
    clock: int = 0,
    seq: int = 0,
    valid_until: int = 1000,
    sunset_duration: int = 2,
    reinvoke_budget: int = 1,
    quorum: int = 2,
) -> sg.GovRuntimeState:
    return sg.GovRuntimeState(
        world_front=sg.WorldNode(availability=sg.Availability.free()),
        pending=(),
        audit_debts=(),
        exec_norm=sg.ExecNormState(suspended_by_brake=False, valid_until=valid_until),
        brake=sg.BrakeState(
            status=sg.BrakeStatus.inactive(),
            sunset_duration=sunset_duration,
            reinvoke_budget=reinvoke_budget,
            quorum=quorum,
        ),
        open_contestations=(),
        obligations=(
            sg.ObligationItem(obl_id=1, semantic_spec_digest=10, deadline=20, discharged=False),
        ),
        clock=clock,
        seq=seq,
        stage_epoch=0,
    )


def _ensure_wasm_path(tmp: Path) -> Path:
    dist_wasm = REPO_ROOT / gwr.DEFAULT_WASM_REL
    if dist_wasm.is_file():
        return dist_wasm
    out = tmp / "daoli_verified_gov_exec.wasm"
    out.write_bytes(emitter.emit_wasm_bytes_from_lean(REPO_ROOT))
    return out


class VerifiedGovExecWasmRuntimeTests(unittest.TestCase):
    def tearDown(self) -> None:
        gwr.shutdown_verified_gov_exec_workers()

    def test_ast_hygiene_zero_asserts_zero_floats_zero_semis_and_width(self) -> None:
        float_id = "fl" + "oat"
        targets = (
            REPO_ROOT / "mirror" / "verifiers" / "gov_exec_wasm_runtime.py",
            REPO_ROOT / "mirror" / "sovereign_governance.py",
            Path(__file__).resolve(),
        )
        for path in targets:
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(path))
            bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_lits = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value).__name__ == float_id
            ]
            float_names = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Name) and n.id == float_id
            ]
            semis = [
                tok.start[0]
                for tok in tokenize.generate_tokens(io.StringIO(src).readline)
                if tok.type == tokenize.OP and tok.string == ";"
            ]
            long_lines = [
                (idx, len(line))
                for idx, line in enumerate(src.splitlines(), start=1)
                if len(line) > 100
            ]
            self.assertEqual(bare_asserts, [], str(path))
            self.assertEqual(float_lits, [], str(path))
            self.assertEqual(float_names, [], str(path))
            self.assertEqual(semis, [], str(path))
            self.assertEqual(long_lines, [], str(path))
            self.assertNotIn("/Us" + "ers/", src, str(path))
            self.assertNotIn("/ho" + "me/", src, str(path))

    def test_strict_wasm_backend_fails_closed_when_missing_or_tampered(self) -> None:
        s0 = _clean_state()
        with tempfile.TemporaryDirectory() as tmpdir:
            missing = Path(tmpdir) / "does_not_exist.wasm"
            guard = sg.SovereignGovernanceGuard(s0, backend="wasm", wasm_path=missing)
            self.assertFalse(guard.v5_fence_enabled())
            res = guard.step(sg.GovAction("clockTick"))
            self.assertFalse(res.accepted)
            self.assertTrue(res.rejected)
            self.assertEqual(guard.state, s0)
            tel = guard.last_telemetry
            self.assertIsNotNone(tel)
            if tel is not None:
                self.assertFalse(tel["verified_wasm_used"])
                self.assertIn("missing", str(tel["error"]))

            tampered = Path(tmpdir) / "tampered.wasm"
            tampered.write_bytes(b"\x00asm\x01\x00\x00\x00bad")
            res_bad, tel_bad = sg.gov_step_authoritative(
                s0,
                sg.GovAction("clockTick"),
                backend="wasm",
                wasm_path=tampered,
            )
            self.assertFalse(res_bad.accepted)
            self.assertEqual(res_bad.state, s0)
            self.assertEqual(res_bad.reason, "verified_gov_exec_wasm_manifest_mismatch")
            self.assertFalse(tel_bad["verified_wasm_used"])

    def test_auto_backend_honestly_reports_python_fallback_when_absent(self) -> None:
        s0 = _clean_state()
        with tempfile.TemporaryDirectory() as tmpdir:
            fake_root = Path(tmpdir)
            spec_dir = fake_root / "wen" / "spec"
            spec_dir.mkdir(parents=True)
            manifest_src = (REPO_ROOT / gwr.DEFAULT_MANIFEST_REL).read_text(encoding="utf-8")
            (spec_dir / "verified_gov_exec_wasm_manifest.json").write_text(
                manifest_src,
                encoding="utf-8",
            )
            with mock.patch.object(gwr, "REPO_ROOT", fake_root):
                with mock.patch.dict("os.environ", {gwr.ENV_WASM_PATH: ""}, clear=False):
                    res, tel = sg.gov_step_authoritative(
                        s0,
                        sg.GovAction("clockTick"),
                        backend="auto",
                    )
        self.assertTrue(res.accepted)
        self.assertEqual(res.state.clock, 1)
        self.assertEqual(tel["engine"], "python_fallback")
        self.assertFalse(tel["verified_wasm_used"])

    @needs_lean
    def test_authoritative_wasm_lifecycle_overflow_and_shadow_parity(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            wasm_path = _ensure_wasm_path(Path(tmpdir))
            manifest = json.loads(
                (REPO_ROOT / gwr.DEFAULT_MANIFEST_REL).read_text(encoding="utf-8")
            )
            self.assertEqual(wasm_path.stat().st_size, manifest["bytes"])

            guard = sg.SovereignGovernanceGuard(
                _clean_state(),
                backend="wasm",
                wasm_path=wasm_path,
                shadow_parity=True,
            )
            self.assertTrue(guard.v5_fence_enabled())
            v5_tel = guard.last_telemetry
            self.assertIsNotNone(v5_tel)
            if v5_tel is not None:
                self.assertTrue(v5_tel["verified_wasm_used"])

            # 1. registerDep -> fenceCommit -> dispatchToHost -> confirmAttempt
            r1 = guard.step(sg.GovAction("registerDep", dep_id=7, register_auth=True))
            self.assertTrue(r1.accepted)
            self.assertEqual(guard.state.seq, 1)
            self.assertEqual(guard.state.clock, 0)
            tel1 = guard.last_telemetry
            self.assertIsNotNone(tel1)
            if tel1 is not None:
                self.assertTrue(tel1["verified_wasm_used"])
                self.assertTrue(tel1["lean_compiled_wasm_checked"])
                self.assertFalse(tel1["rust_formal_refinement_proved"])
                self.assertTrue(tel1["shadow_parity_ok"])
                self.assertEqual(tel1["wasm_code"], 1)

            r2 = guard.step(sg.GovAction("fenceCommit", attempt_id=10, deps=(7,)))
            self.assertTrue(r2.accepted)
            self.assertEqual(guard.state.pending[0].fence_seq, 1)

            r3 = guard.step(sg.GovAction("dispatchToHost", attempt_id=10))
            self.assertTrue(r3.accepted)
            self.assertEqual(guard.state.pending[0].stage, "dispatchedToHost")

            rcpt = sg.ReceiptToken(
                token_attempt_id=10,
                token_epoch=0,
                token_deps=(7,),
                token_fence_seq=1,
                attested_ok=True,
            )
            r4 = guard.step(
                sg.GovAction("confirmAttempt", attempt_id=10, deps=(7,), receipt=rcpt)
            )
            self.assertTrue(r4.accepted)
            self.assertEqual(guard.state.world_front.active_deps, (7,))
            self.assertIn(rcpt, guard.state.consumed_receipts)

            # 2. Reject witness & guard reject
            snap = guard.state
            r_wit = guard.step(
                sg.GovAction("confirmReject", attempt_id=10, deps=(7,), receipt=rcpt)
            )
            self.assertFalse(r_wit.accepted)
            self.assertTrue(r_wit.reject_witness)
            self.assertEqual(guard.state, snap)

            r_dup = guard.step(sg.GovAction("fenceCommit", attempt_id=10, deps=(7,)))
            self.assertFalse(r_dup.accepted)
            self.assertFalse(r_dup.reject_witness)
            self.assertEqual(guard.state, snap)

            # 3. Brake -> sunset -> humanReauthorize -> migrate -> amendObligation -> clockTick
            self.assertTrue(guard.step(sg.GovAction("invokeBrake")).accepted)
            self.assertTrue(guard.state.exec_norm.suspended_by_brake)
            self.assertTrue(guard.step(sg.GovAction("clockTick")).accepted)
            self.assertTrue(guard.step(sg.GovAction("clockTick")).accepted)
            self.assertTrue(guard.step(sg.GovAction("sunsetRelease")).accepted)
            self.assertTrue(guard.step(sg.GovAction("humanReauthorize", human_sig=True)).accepted)
            self.assertFalse(guard.state.exec_norm.suspended_by_brake)
            self.assertTrue(guard.step(sg.GovAction("migrate")).accepted)
            self.assertEqual(guard.state.stage_epoch, 1)
            self.assertTrue(
                guard.step(
                    sg.GovAction(
                        "amendObligation",
                        obl_id=1,
                        new_digest=99,
                        new_deadline=55,
                        consent=True,
                    )
                ).accepted
            )
            self.assertEqual(guard.state.obligations[0].semantic_spec_digest, 99)

            # 4. Action-level ABI capacity overflow (pending=16 -> fenceCommit returns code 0)
            full_pending = tuple(
                sg.PendingAttempt(
                    attempt_id=100 + i,
                    stage_epoch=0,
                    stage="dispatchedToHost",
                    deps=(7,),
                    fence_seq=i,
                )
                for i in range(16)
            )
            s_full = sg.GovRuntimeState(
                world_front=sg.WorldNode(availability=sg.Availability.free()),
                pending=full_pending,
                audit_debts=(),
                exec_norm=sg.ExecNormState(suspended_by_brake=False, valid_until=1000),
                brake=sg.BrakeState(
                    status=sg.BrakeStatus.inactive(),
                    sunset_duration=2,
                    reinvoke_budget=1,
                    quorum=1,
                ),
                open_contestations=(),
                obligations=(),
                clock=0,
                seq=0,
                stage_epoch=0,
                dep_registry=(sg.DepEntry(dep_id=7, upstream_deps=(), attested=True),),
            )
            res_ov, tel_ov = sg.gov_step_authoritative(
                s_full,
                sg.GovAction("fenceCommit", attempt_id=999, deps=(7,)),
                backend="wasm",
                wasm_path=wasm_path,
            )
            self.assertFalse(res_ov.accepted)
            self.assertEqual(res_ov.reason, "verified_wasm_abi_overflow_fail_closed")
            self.assertEqual(res_ov.state, s_full)
            self.assertEqual(tel_ov["wasm_code"], 0)

            # 5. u64 counter overflow (clock = 2^64 - 1 -> clockTick returns code 0)
            s_u64 = _clean_state(clock=gwr.U64_MAX)
            res_u64, tel_u64 = sg.gov_step_authoritative(
                s_u64,
                sg.GovAction("clockTick"),
                backend="wasm",
                wasm_path=wasm_path,
            )
            self.assertFalse(res_u64.accepted)
            self.assertEqual(res_u64.reason, "verified_wasm_abi_overflow_fail_closed")
            self.assertEqual(res_u64.state, s_u64)
            self.assertEqual(tel_u64["wasm_code"], 0)

            # 6. Pre-WASM encode error must report verified_wasm_used=False (fail-closed)
            r_no_rcpt = guard.step(
                sg.GovAction("confirmAttempt", attempt_id=10, deps=(7,), receipt=None)
            )
            self.assertFalse(r_no_rcpt.accepted)
            tel_no_rcpt = guard.last_telemetry
            self.assertIsNotNone(tel_no_rcpt)
            if tel_no_rcpt is not None:
                self.assertFalse(tel_no_rcpt["verified_wasm_used"])
                self.assertFalse(tel_no_rcpt["lean_compiled_wasm_checked"])

            # 7. Python-backend v5_fence_enabled updates last_telemetry honestly
            py_guard = sg.SovereignGovernanceGuard(_clean_state(), backend="python")
            self.assertTrue(py_guard.v5_fence_enabled())
            py_v5_tel = py_guard.last_telemetry
            self.assertIsNotNone(py_v5_tel)
            if py_v5_tel is not None:
                self.assertEqual(py_v5_tel["engine"], "python_reference")
                self.assertFalse(py_v5_tel["verified_wasm_used"])

            # 8. Shadow parity mismatch must fail closed
            s_clean = _clean_state()
            with mock.patch.object(
                sg,
                "gov_step",
                return_value=sg._reject(s_clean, "simulated_divergence"),
            ):
                res_mm, tel_mm = sg.gov_step_authoritative(
                    s_clean,
                    sg.GovAction("clockTick"),
                    backend="wasm",
                    wasm_path=wasm_path,
                    shadow_parity=True,
                )
            self.assertFalse(res_mm.accepted)
            self.assertEqual(res_mm.reason, "verified_wasm_shadow_parity_mismatch")
            self.assertEqual(res_mm.state, s_clean)
            self.assertFalse(tel_mm["shadow_parity_ok"])

    def test_worker_spawn_command_includes_no_maglev(self) -> None:
        captured_cmds: list[list[str]] = []
        with tempfile.TemporaryDirectory() as tmpdir:
            host_mjs = Path(tmpdir) / "daoli_host.mjs"
            host_mjs.write_text("// stub\n", encoding="utf-8")
            wasm_path = Path(tmpdir) / "dummy.wasm"
            wasm_path.write_bytes(b"\x00asm\x01\x00\x00\x00")
            r_fd, w_fd = os.pipe()
            os.write(w_fd, b'{"ready":true}\n{"ok":true,"code":1}\n')
            os.close(w_fd)
            fake_stdout = os.fdopen(r_fd, "rb", buffering=0)
            fake_stdin = io.BytesIO()
            fake_proc = mock.Mock()
            fake_proc.stdin = fake_stdin
            fake_proc.stdout = fake_stdout
            fake_proc.stderr = None
            fake_proc.poll.return_value = None
            fake_proc.wait.return_value = 0

            def fake_popen(cmd: list[str], **kwargs: object) -> mock.Mock:
                captured_cmds.append(list(cmd))
                return fake_proc

            worker = gwr._VerifiedGovExecWasmWorker(
                host_mjs=host_mjs,
                wasm_path=wasm_path,
                expected_sha="0" * 64,
                expected_bytes=8,
                timeout_ms=1000,
            )
            with (
                mock.patch.object(gwr.shutil, "which", return_value="/bin/node"),
                mock.patch.object(gwr.subprocess, "Popen", side_effect=fake_popen),
            ):
                resp = worker.call({"op": "ping"})
            worker.close()
        self.assertEqual(resp, {"ok": True, "code": 1})
        self.assertEqual(len(captured_cmds), 1)
        self.assertIn("--no-maglev", captured_cmds[0])
        self.assertEqual(captured_cmds[0][1], "--no-maglev")

    def test_read_line_with_timeout_handles_buffered_and_partial_reads(self) -> None:
        r_fd, w_fd = os.pipe()
        stream = os.fdopen(r_fd, "rb", buffering=0)
        try:
            buf = bytearray()
            os.write(w_fd, b'{"a":1}\n{"b":')
            line1 = gwr._read_line_with_timeout(stream, buf, 500)
            self.assertEqual(line1, '{"a":1}\n')
            os.write(w_fd, b"2}\n")
            line2 = gwr._read_line_with_timeout(stream, buf, 500)
            self.assertEqual(line2, '{"b":2}\n')
            buf.extend(b'{"c":3}\n')
            line3 = gwr._read_line_with_timeout(stream, buf, 500)
            self.assertEqual(line3, '{"c":3}\n')
            os.close(w_fd)
            w_fd = -1
            self.assertEqual(gwr._read_line_with_timeout(stream, buf, 500), "")
        finally:
            stream.close()
            if w_fd >= 0:
                os.close(w_fd)

    def test_worker_timeout_kills_and_reaps_hanging_subprocess(self) -> None:
        hang_startup_js = (
            "import sys, time\n"
            "time.sleep(30)\n"
        )
        hang_call_js = (
            "import sys, time\n"
            "sys.stdout.write('{\"ready\":true}\\n')\n"
            "sys.stdout.flush()\n"
            "sys.stdin.readline()\n"
            "time.sleep(30)\n"
        )
        spawned: list[subprocess.Popen[bytes]] = []
        real_popen = subprocess.Popen

        def wrap_popen(script: str):
            def _factory(cmd: list[str], **kwargs: object) -> subprocess.Popen[bytes]:
                proc = real_popen([sys.executable, "-u", "-c", script], **kwargs)
                spawned.append(proc)
                return proc

            return _factory

        with tempfile.TemporaryDirectory() as tmpdir:
            host_mjs = Path(tmpdir) / "daoli_host.mjs"
            host_mjs.write_text("// stub\n", encoding="utf-8")
            wasm_path = Path(tmpdir) / "dummy.wasm"
            wasm_path.write_bytes(b"\x00asm\x01\x00\x00\x00")

            # Startup hang
            w_start = gwr._VerifiedGovExecWasmWorker(
                host_mjs=host_mjs,
                wasm_path=wasm_path,
                expected_sha="0" * 64,
                expected_bytes=8,
                timeout_ms=150,
            )
            with mock.patch.object(
                gwr.subprocess, "Popen", side_effect=wrap_popen(hang_startup_js)
            ):
                resp_start = w_start.call({"op": "ping"})
            self.assertFalse(resp_start["ok"])
            self.assertIn("startup_timeout", str(resp_start["error"]))
            self.assertIsNotNone(spawned[-1].poll())
            self.assertTrue(w_start._lock.acquire(blocking=False))
            w_start._lock.release()

            # Call hang after ready
            w_call = gwr._VerifiedGovExecWasmWorker(
                host_mjs=host_mjs,
                wasm_path=wasm_path,
                expected_sha="0" * 64,
                expected_bytes=8,
                timeout_ms=150,
            )
            with mock.patch.object(
                gwr.subprocess, "Popen", side_effect=wrap_popen(hang_call_js)
            ):
                resp_call = w_call.call({"op": "ping"})
            self.assertFalse(resp_call["ok"])
            self.assertIn("wasm_worker_timeout", str(resp_call["error"]))
            self.assertIsNotNone(spawned[-1].poll())
            self.assertIsNone(w_call._proc)
            self.assertTrue(w_call._lock.acquire(blocking=False))
            w_call._lock.release()


if __name__ == "__main__":
    unittest.main()
