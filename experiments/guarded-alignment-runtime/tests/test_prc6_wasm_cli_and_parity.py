"""PRC6 M4.1 verification: single-track `daoli` WASM CLI & `PRC1 M4` parity (`-B -O`-safe)."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[3]
DAOLI_CLI = REPO_ROOT / "tools" / "daoli.py"


def _run_daoli(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", "-O", str(DAOLI_CLI), *args],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=90,
    )


class TestPrc6SingleTrackWasmCli(unittest.TestCase):
    def test_refute_backend_wasm_and_both_parity_on_g01(self) -> None:
        g01 = REPO_ROOT / "daoli" / "prc_cases" / "g01.json"
        for sub, expected_verdict, expected_rc in (
            ("G01.a_orthodox", "WITNESS_FOUND", 0),
            ("G01.b_rival", "REFUTED", 3),
            ("G01.c_lock", "CONTESTED_READING", 3),
        ):
            proc = _run_daoli(
                "refute",
                str(g01),
                "--sub",
                sub,
                "--no-verify-lean",
                "--backend",
                "both",
                "--json",
            )
            self.assertEqual(proc.returncode, expected_rc, proc.stdout + proc.stderr)
            data = json.loads(proc.stdout)
            self.assertEqual(data["verdict"], expected_verdict)
            self.assertTrue(data["wasm_parity"]["matched"])
            self.assertEqual(data["wasm_parity"]["python_verdict"], expected_verdict)
            self.assertEqual(data["wasm_parity"]["wasm_verdict"], expected_verdict)

    def test_prc1_m4_p0_1_parity_via_backend_both(self) -> None:
        cases = (
            (
                "offer_expr.json",
                {
                    "schema_version": "prc-ir-v1",
                    "case_id": "m4_p0_1_offer",
                    "sub_id": "p0_1",
                    "stage": "refute",
                    "declarations": [
                        {"id": "offer-1", "kind": "offer", "stratum": "S3", "statement": "Keep open"},
                        {
                            "id": "c1",
                            "kind": "claim",
                            "stratum": "S2",
                            "imports": [],
                            "V_set": [],
                            "expr": {"op": "and", "args": ["offer-1", True]},
                        },
                    ],
                    "query": {"kind": "static_check", "target": "c1"},
                },
                "COMPILE_ERROR:TAINT_ERASURE",
            ),
            (
                "read_expr.json",
                {
                    "schema_version": "prc-ir-v1",
                    "case_id": "m4_p0_1_read",
                    "sub_id": "p0_2",
                    "stage": "refute",
                    "declarations": [
                        {
                            "id": "read-1",
                            "kind": "reading",
                            "stratum": "U",
                            "src_span": "L1",
                            "delta_premise": ["d1"],
                            "reading_role": "orthodox",
                        },
                        {
                            "id": "c1",
                            "kind": "claim",
                            "stratum": "S1/0ax",
                            "imports": [],
                            "V_set": [],
                            "expr": {"op": "not", "arg": "read-1"},
                        },
                    ],
                    "query": {"kind": "static_check", "target": "c1"},
                },
                "COMPILE_ERROR:READ_IMPORT",
            ),
            (
                "s3_empty_anchors.json",
                {
                    "schema_version": "prc-ir-v1",
                    "case_id": "m4_s3_key",
                    "sub_id": "s3_key",
                    "stage": "refute",
                    "declarations": [{"id": "offer-1", "kind": "offer", "stratum": "S3", "lean_anchors": []}],
                    "query": {"kind": "static_check", "target": "offer-1"},
                },
                "REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN",
            ),
            (
                "reading_missing_delta.json",
                {
                    "schema_version": "prc-ir-v1",
                    "case_id": "m4_rd",
                    "sub_id": "rd",
                    "stage": "refute",
                    "declarations": [
                        {"id": "read-1", "kind": "reading", "stratum": "U", "src_span": "L1", "reading_role": "orthodox"}
                    ],
                    "query": {"kind": "static_check", "target": "read-1"},
                },
                "REJECTED_TAMPER:MISSING_DELTA_PREMISE",
            ),
        )
        with tempfile.TemporaryDirectory(prefix="prc6_m41_") as td:
            for fname, payload, expected in cases:
                p = Path(td) / fname
                p.write_text(json.dumps(payload), encoding="utf-8")
                proc = _run_daoli("refute", str(p), "--no-verify-lean", "--backend", "wasm", "--json")
                self.assertEqual(proc.returncode, 4, proc.stdout + proc.stderr)
                data = json.loads(proc.stdout)
                self.assertEqual(data["verdict"], expected)

    def test_daoli_prove_dual_referee_and_lean_export(self) -> None:
        src = "序; 律 mp : 凡 (P Q : 命), (P → Q) → P → Q := 证 { 引 P Q hpq hp; 施 hpq; 正 hp; };"
        with tempfile.TemporaryDirectory(prefix="prc6_prove_") as td:
            lean_out = Path(td) / "mp.lean"
            dcert_out = Path(td) / "mp.dcert"
            proc = _run_daoli(
                "prove",
                src,
                "--emit-lean",
                str(lean_out),
                "--emit-dcert",
                str(dcert_out),
                "--json",
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            data = json.loads(proc.stdout)
            self.assertTrue(data["ok"])
            self.assertEqual(data["verdict"], "PROVED_DUAL_REFEREE_OK")
            self.assertTrue(data["independent_kernel"]["ok"])
            self.assertGreater(data["dcert_bytes"], 100)
            self.assertTrue(dcert_out.read_bytes().startswith(b"DCERT\x01"))
            self.assertIn("#print axioms mp", lean_out.read_text(encoding="utf-8"))

    def test_daoli_smt_qf_lra_and_frontdoor_firewall2(self) -> None:
        q = json.dumps(
            {
                "formula": {
                    "op": "and",
                    "args": [
                        {
                            "op": "eq",
                            "left": {"op": "add", "args": [{"op": "var", "name": "x"}, {"op": "var", "name": "y"}]},
                            "right": {"op": "rat", "num": "1", "den": "1"},
                        },
                        {"op": "gt", "left": {"op": "var", "name": "x"}, "right": {"op": "rat", "num": "0", "den": "1"}},
                    ],
                }
            }
        )
        p_sat = _run_daoli("smt", q, "--json")
        self.assertEqual(p_sat.returncode, 0, p_sat.stdout + p_sat.stderr)
        d_sat = json.loads(p_sat.stdout)
        self.assertEqual(d_sat["verdict"], "SAT")
        self.assertEqual(d_sat["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

        p_f2 = _run_daoli("smt", "因为指标上升，所以系统应当自我接管。", "--json")
        self.assertEqual(p_f2.returncode, 4, p_f2.stdout + p_f2.stderr)
        d_f2 = json.loads(p_f2.stdout)
        self.assertEqual(d_f2["wall_tag"], "WALL_FIREWALL2_PARAM_INDEP")

    def test_daoli_wasm_exec_stage0_and_stage2(self) -> None:
        src = "函 main() -> i64 { 返 42; }"
        for compiler in ("stage0", "stage2"):
            proc = _run_daoli("wasm-exec", src, "--compiler", compiler, "--json")
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            data = json.loads(proc.stdout)
            self.assertEqual(data["verdict"], "WASM_EXEC_OK")
            self.assertEqual(data["imports"], 0)
            self.assertEqual(data["result_i64"], "42")

    def test_host_lean_only_runs_static_checks_before_delegate(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad = {
                "schema_version": "prc-ir-v1",
                "stage": "compile",
                "execution_class": "host_lean_only",
                "declarations": [
                    {"id": "offer-1", "kind": "offer", "stratum": "S3", "statement": "Keep future open"},
                    {"id": "c1", "kind": "claim", "stratum": "S2", "imports": ["offer-1"], "V_set": []},
                ],
                "query": {"kind": "static_check", "target": "c1"},
            }
            p_bad = Path(td) / "bad_host.json"
            p_bad.write_text(json.dumps(bad), encoding="utf-8")
            res_bad = _run_daoli("compile", str(p_bad), "--backend", "wasm", "--json")
            self.assertEqual(res_bad.returncode, 4, res_bad.stdout + res_bad.stderr)
            self.assertEqual(json.loads(res_bad.stdout)["verdict"], "COMPILE_ERROR:TAINT_ERASURE")

            good = {
                "schema_version": "prc-ir-v1",
                "stage": "compile",
                "execution_class": "host_lean_only",
                "declarations": [
                    {"id": "offer-1", "kind": "offer", "stratum": "S3", "statement": "Keep future open"},
                    {"id": "c1", "kind": "claim", "stratum": "S2@V", "imports": ["offer-1"], "V_set": ["offer-1"]},
                ],
                "query": {"kind": "static_check", "target": "c1"},
            }
            p_good = Path(td) / "good_host.json"
            p_good.write_text(json.dumps(good), encoding="utf-8")
            res_good = _run_daoli("compile", str(p_good), "--backend", "wasm", "--json")
            self.assertEqual(res_good.returncode, 0, res_good.stdout + res_good.stderr)
            self.assertEqual(json.loads(res_good.stdout)["verdict"], "UNBOUNDED_DELEGATE_TO_LEAN")


if __name__ == "__main__":
    unittest.main()
