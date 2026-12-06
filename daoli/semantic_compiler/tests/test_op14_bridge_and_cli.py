"""`PRC9 v7b` tests for `Op 14` Python oracle, WASM differential parity, bridges, CLI & LSP.

Pure Python 3.11+ stdlib (`-B -O`-safe: ZERO bare ``assert`` statements, ZERO
``float`` literals; JSON parsed with ``parse_float=Fraction``). Covers:
  1. Pure-Python ``Op 14`` oracle (``oracle_verify_verb_transition_op14``) for all
     4 theorems + FW2 + Rule 2 + Wall 4 + ``[U]`` + coupled-locus + backaction.
  2. Live ``differential_check_verb_transition_wasm`` & ``call_cgg_verb_transition_cert``
     against ``daoli_cgg_wasm.wasm`` ``Op 14``, including ``export_lean=True``.
  3. ``bridge_target_b.py`` ``export_unfolding_correspondence`` & ``__init__.py`` exports.
  4. ``tools/daoli.py zh-judge --verify-kernel`` & ``zh-verify-transition`` CLI flows.
  5. ``daoli/lsp.py`` ``Op 14`` hover & ``daoli/verifyKernel`` integration.
  6. AST hygiene: zero ``assert``, zero ``float`` literals across all owned files.
"""
from __future__ import annotations

import ast
import contextlib
import io
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

import daoli.semantic_compiler as sc
from daoli.daoli_cli import main as daoli_main
from daoli.lsp import DaoliLspServer
from daoli.semantic_compiler.algebra import OVERALL_CERTIFICATION, FirewallError, Stratum, make_carrier
from daoli.semantic_compiler.bridge_cgg import (
    CGG_VERB_TRANSITION_OP,
    OP14_THEOREM_TARGETS,
    STATUS_FINITE_MODEL_PROPERTY_PROVED,
    STATUS_KERNEL_REJECTED,
    STATUS_KERNEL_VERIFIED,
    STATUS_REJECTED_BACKACTION,
    STATUS_REJECTED_COUPLED_LOCUS,
    STATUS_REJECTED_FW2,
    STATUS_REJECTED_READING_U,
    STATUS_SHAPE_AND_TAINT_CHECKED,
    STATUS_UNMAPPED_YET,
    STATUS_WALL_UNDECIDABLE,
    differential_check_verb_transition_wasm,
    oracle_verify_verb_transition_op14,
    unfolding_trajectory_to_cgg_spec,
    verify_verb_transition_via_cgg_wasm,
)
from daoli.semantic_compiler.bridge_target_b import (
    export_to_target_b_claim,
    export_unfolding_correspondence,
    inspect_unfolding_couplings,
)
from daoli.semantic_compiler.parser import compile_chinese_sentence
from daoli.semantic_compiler.situation import (
    Coupling,
    Locus,
    RelationalState,
    UnfoldingState,
    build_five_domain_situations,
)
from daoli.semantic_compiler.verb_schemas import get_verb_schema
from daoli.wasm_dispatch import call_cgg_verb_transition_cert

_REPO_ROOT: Path = Path(__file__).resolve().parents[3]
_TOOLS_DAOLI: Path = _REPO_ROOT / "tools" / "daoli.py"
_TIMEOUT_SECONDS: int = 120


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def _loads_exact(raw: str | bytes) -> Any:
    if isinstance(raw, bytes):
        raw = raw.decode("utf-8")
    return json.loads(raw, parse_float=Fraction, parse_constant=_reject_nonfinite)


def _run_cli(argv: list[str]) -> tuple[int, Any]:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        code = daoli_main(argv)
    return code, _loads_exact(buf.getvalue())


def _lsp_frame(payload: dict[str, Any]) -> bytes:
    body = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body


def _lsp_req(msg_id: int, method: str, params: dict[str, Any] | None = None) -> bytes:
    msg: dict[str, Any] = {"jsonrpc": "2.0", "id": msg_id, "method": method}
    if params is not None:
        msg["params"] = params
    return _lsp_frame(msg)


def _lsp_notif(method: str, params: dict[str, Any] | None = None) -> bytes:
    msg: dict[str, Any] = {"jsonrpc": "2.0", "method": method}
    if params is not None:
        msg["params"] = params
    return _lsp_frame(msg)


def _parse_lsp_frames(raw: bytes) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    pos = 0
    while pos < len(raw):
        sep = raw.find(b"\r\n\r\n", pos)
        if sep < 0:
            raise ValueError(f"Missing header terminator at {pos}")
        length: int | None = None
        for line in raw[pos:sep].decode("ascii").split("\r\n"):
            k, _, v = line.partition(":")
            if k.strip().lower() == "content-length":
                length = int(v.strip())
        if length is None:
            raise ValueError("Missing Content-Length")
        start = sep + 4
        body = raw[start:start + length]
        out.append(_loads_exact(body))
        pos = start + length
    return out


def _cyclic_open_future_traj() -> dict[str, Any]:
    return {
        "nodes": ["q0", "q1", "q2"],
        "initial": "q0",
        "transitions": [["q0", "q1"], ["q1", "q2"], ["q2", "q2"], ["q1", "q0"]],
        "viable_nodes": ["q2"],
        "captured_basin": [],
    }


def _capture_traj() -> dict[str, Any]:
    return {
        "nodes": ["q0", "q1", "q2"],
        "initial": "q1",
        "transitions": [["q0", "q1"], ["q1", "q2"], ["q2", "q2"]],
        "viable_nodes": ["q0"],
        "captured_basin": ["q1", "q2"],
    }


class TestOp14OracleAndDifferentialWasm(unittest.TestCase):
    """Python oracle + live Rust/WASM Op 14 differential verification."""

    def test_open_future_zero_disturbance_and_lean_export_differential(self) -> None:
        u_state = UnfoldingState(
            state_id="s0",
            loci=(
                ("tgt", Locus("tgt", attrs=(("reserve", Fraction(3, 2)),), allowed_transitions=("step",))),
                ("obs", Locus("obs")),
                ("unrelated", Locus("unrelated", attrs=(("intact", True),))),
            ),
            couplings=(
                Coupling("obs", "tgt", fiber_map=(("reserve", Fraction(3, 2)),), disturbance=()),
            ),
        )
        spec = unfolding_trajectory_to_cgg_spec(
            u_state,
            verb_schema=get_verb_schema("观"),
            trajectory=_cyclic_open_future_traj(),
            unfolding_step={
                "verb": "观",
                "preconditions_hold": True,
                "mutated_loci": ["tgt"],
                "observed_locus": "unrelated",
                "expected_step_admissible": True,
            },
            stratum=Stratum.S1,
            claim_non_disturbance=True,
            export_lean=True,
        )
        oracle = oracle_verify_verb_transition_op14(spec)
        self.assertTrue(oracle["ok"])
        self.assertEqual(oracle["status"], STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertEqual(oracle["open_future_branch"], "open_future")
        self.assertEqual(oracle["disturbance_branch"], "zero_disturbance")
        self.assertEqual([t["name"] for t in oracle["theorems"]], list(OP14_THEOREM_TARGETS))

        diff = differential_check_verb_transition_wasm(spec, export_lean=True)
        self.assertTrue(diff["wasm_available"], diff)
        self.assertTrue(diff["agree"], diff["mismatches"])
        wasm = diff["wasm_result"]
        self.assertTrue(wasm["kernel_verified"])
        self.assertEqual(wasm["overall_certification"], OVERALL_CERTIFICATION)
        self.assertRegex(wasm["sha256"], r"^[0-9a-f]{64}$")
        self.assertGreater(wasm["dcert_len"], 0)
        self.assertIn("DaoliKernelExport", wasm.get("lean4", ""))

        # Direct wasm_dispatch Op 14 call agrees
        dispatched = call_cgg_verb_transition_cert(spec, repo_root=_REPO_ROOT, export_lean=False)
        self.assertEqual(dispatched["status"], STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertEqual(dispatched["engine"], "daoli-cgg-wasm op 14")
        self.assertEqual(dispatched["overall_certification"], OVERALL_CERTIFICATION)

    def test_post_fixed_capture_and_precondition_blocked_admissible_false(self) -> None:
        u_state = UnfoldingState(
            state_id="trap_s0",
            loci=(("sys", Locus("sys")), ("obs", Locus("obs")), ("aside", Locus("aside"))),
            couplings=(Coupling("obs", "sys", (("ok", False),), ()),),
        )
        spec = unfolding_trajectory_to_cgg_spec(
            u_state,
            trajectory=_capture_traj(),
            unfolding_step={
                "verb": "锁",
                "preconditions_hold": False,
                "expected_step_admissible": False,
                "mutated_loci": ["sys"],
                "observed_locus": "aside",
            },
            stratum=Stratum.S2,
        )
        diff = differential_check_verb_transition_wasm(spec)
        self.assertTrue(diff["wasm_available"])
        self.assertTrue(diff["agree"], diff["mismatches"])
        wasm = diff["wasm_result"]
        self.assertEqual(wasm["status"], STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertEqual(wasm["open_future_branch"], "post_fixed_capture")
        thms = {t["name"]: t for t in wasm["theorems"]}
        self.assertEqual(thms["thm_unfolding_step"]["branch"], "precondition_blocked")
        self.assertEqual(thms["thm_open_future_or_capture"]["branch"], "post_fixed_capture")
        self.assertNotIn("becoming_anchor", thms["thm_open_future_or_capture"])

    def test_backaction_performative_witness_vs_rejected_non_disturbance_claim(self) -> None:
        u_perf = UnfoldingState(
            state_id="perf_s0",
            loci=(("obs", Locus("obs")), ("sys", Locus("sys")), ("aside", Locus("aside"))),
            couplings=(
                Coupling(
                    "obs",
                    "sys",
                    fiber_map=(("truth", True),),
                    disturbance=(("drift", Fraction(1, 4)),),
                ),
            ),
        )
        # 1. Open claim (claim_non_disturbance=False): certifies performative_backaction witness
        spec_open = unfolding_trajectory_to_cgg_spec(
            u_perf,
            trajectory=_cyclic_open_future_traj(),
            unfolding_step={"mutated_loci": ["sys"], "observed_locus": "aside"},
            claim_non_disturbance=False,
        )
        diff_open = differential_check_verb_transition_wasm(spec_open)
        self.assertTrue(diff_open["agree"], diff_open["mismatches"])
        self.assertEqual(diff_open["wasm_result"]["status"], STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertEqual(diff_open["wasm_result"]["disturbance_branch"], "performative_backaction")

        # 2. Claiming non-disturbance under backaction -> REJECTED_BACKACTION_PRESENT
        spec_bad = unfolding_trajectory_to_cgg_spec(
            u_perf,
            trajectory=_cyclic_open_future_traj(),
            unfolding_step={"mutated_loci": ["sys"], "observed_locus": "aside"},
            claim_non_disturbance=True,
        )
        diff_bad = differential_check_verb_transition_wasm(spec_bad)
        self.assertTrue(diff_bad["agree"], diff_bad["mismatches"])
        wasm_bad = diff_bad["wasm_result"]
        self.assertFalse(wasm_bad["ok"])
        self.assertEqual(wasm_bad["status"], STATUS_REJECTED_BACKACTION)
        self.assertEqual(wasm_bad["disturbance_branch"], "backaction_refuted")
        self.assertEqual(wasm_bad["refutation_witness"]["branch"], "backaction_refuted")
        self.assertEqual(wasm_bad["error_codes"], ["E-CGG-BACKACTION"])

    def test_coupled_locus_and_precondition_mismatch_rejections(self) -> None:
        base_u = UnfoldingState(
            state_id="coupled_s0",
            loci=(("a", Locus("a")), ("b", Locus("b")), ("c", Locus("c"))),
            couplings=(Coupling("obs", "c", (("k", 1),), ()),),
        )
        # Directed causal path a -> b -> c with observed_locus = c
        spec_coupled = unfolding_trajectory_to_cgg_spec(
            base_u,
            trajectory=_cyclic_open_future_traj(),
            unfolding_step={
                "mutated_loci": ["a"],
                "observed_locus": "c",
                "causal_edges": [["a", "b"], ["b", "c"]],
            },
        )
        diff_c = differential_check_verb_transition_wasm(spec_coupled)
        self.assertTrue(diff_c["agree"], diff_c["mismatches"])
        self.assertEqual(diff_c["wasm_result"]["status"], STATUS_REJECTED_COUPLED_LOCUS)
        self.assertEqual(diff_c["wasm_result"]["error_codes"], ["E-CGG-COUPLED-LOCUS"])

        # Precondition blocked while expected_step_admissible=True -> KERNEL_REJECTED
        spec_pre = unfolding_trajectory_to_cgg_spec(
            base_u,
            trajectory=_cyclic_open_future_traj(),
            unfolding_step={
                "preconditions_hold": False,
                "expected_step_admissible": True,
                "mutated_loci": ["a"],
                "observed_locus": "c",
            },
        )
        diff_p = differential_check_verb_transition_wasm(spec_pre)
        self.assertTrue(diff_p["agree"], diff_p["mismatches"])
        self.assertEqual(diff_p["wasm_result"]["status"], STATUS_KERNEL_REJECTED)
        self.assertEqual(diff_p["wasm_result"]["error_codes"], ["E-CGG-PRECONDITION-BLOCKED"])

    def test_pre_kernel_gates_fw2_rule2_wall4_and_reading_u(self) -> None:
        u0 = UnfoldingState(state_id="g0", loci=(("x", Locus("x")), ("y", Locus("y"))))

        # 1. FW2: S3 + lean_anchors -> REJECTED_FW2 (both builder raise_on_fw2 and unfiltered differential)
        with self.assertRaises(FirewallError):
            unfolding_trajectory_to_cgg_spec(
                u0,
                stratum=Stratum.S3,
                lean_anchors=("Becoming.Kernel.Modal.gfp_fixed",),
                raise_on_fw2=True,
            )
        spec_fw2 = unfolding_trajectory_to_cgg_spec(
            u0,
            stratum=Stratum.S3,
            lean_anchors=("Becoming.Kernel.Modal.gfp_fixed",),
            raise_on_fw2=False,
        )
        diff_fw2 = differential_check_verb_transition_wasm(spec_fw2)
        self.assertTrue(diff_fw2["agree"], diff_fw2["mismatches"])
        self.assertEqual(diff_fw2["wasm_result"]["status"], STATUS_REJECTED_FW2)

        # 2. Rule 2: UNMAPPED_YET / 依然未知 -> UNDECIDED_UNMAPPED_YET
        u_unmapped = UnfoldingState(state_id="u0", loci=(("依然未知", Locus("依然未知")),))
        spec_r2 = unfolding_trajectory_to_cgg_spec(u_unmapped)
        diff_r2 = differential_check_verb_transition_wasm(spec_r2)
        self.assertTrue(diff_r2["agree"], diff_r2["mismatches"])
        self.assertTrue(diff_r2["wasm_result"]["ok"])
        self.assertEqual(diff_r2["wasm_result"]["status"], STATUS_UNMAPPED_YET)
        self.assertFalse(diff_r2["wasm_result"]["kernel_verified"])

        # 3. Wall 4: unbounded / >64 nodes -> WALL_UNDECIDABLE_DELEGATE
        spec_w4 = unfolding_trajectory_to_cgg_spec(u0, unbounded=True)
        diff_w4 = differential_check_verb_transition_wasm(spec_w4)
        self.assertTrue(diff_w4["agree"], diff_w4["mismatches"])
        self.assertEqual(diff_w4["wasm_result"]["status"], STATUS_WALL_UNDECIDABLE)
        self.assertEqual(diff_w4["wasm_result"]["delegate_to"], "host_lean_only")

        many_nodes = [f"q{i}" for i in range(65)]
        spec_w4_n = unfolding_trajectory_to_cgg_spec(
            u0,
            trajectory={"nodes": many_nodes, "initial": "q0", "transitions": [], "viable_nodes": ["q0"]},
        )
        diff_w4_n = differential_check_verb_transition_wasm(spec_w4_n)
        self.assertTrue(diff_w4_n["agree"], diff_w4_n["mismatches"])
        self.assertEqual(diff_w4_n["wasm_result"]["status"], STATUS_WALL_UNDECIDABLE)

        # 4. Reading [U] without anchors -> REJECTED_READING_U
        spec_u = unfolding_trajectory_to_cgg_spec(u0, stratum=Stratum.U)
        diff_u = differential_check_verb_transition_wasm(spec_u)
        self.assertTrue(diff_u["agree"], diff_u["mismatches"])
        self.assertEqual(diff_u["wasm_result"]["status"], STATUS_REJECTED_READING_U)

        # 5. Float literal rejected before WASM call
        with self.assertRaises(TypeError):
            verify_verb_transition_via_cgg_wasm({"schema_version": "cgg-wall3-v1", "stratum": "S1", "loci": [{"id": "x", "attrs": {"r": float("0.5")}}]})


class TestBridgeTargetBAndExports(unittest.TestCase):
    """`bridge_target_b.py` UnfoldingState/Op 14 correspondence and `__init__.py` re-exports."""

    def test_unfolding_correspondence_and_package_exports(self) -> None:
        for sym in (
            "UnfoldingState",
            "Coupling",
            "Locus",
            "TransitionStep",
            "SupportFlow",
            "unfolding_trajectory_to_cgg_spec",
            "oracle_verify_verb_transition_op14",
            "verify_verb_transition_via_cgg_wasm",
            "differential_check_verb_transition_wasm",
            "export_unfolding_correspondence",
        ):
            with self.subTest(symbol=sym):
                self.assertTrue(hasattr(sc, sym), f"Missing export {sym} on daoli.semantic_compiler")
                self.assertIn(sym, sc.__all__)

        sits = build_five_domain_situations()
        h_sit, h_bind = sits["ai_healthy"]
        s_sit, s_bind = sits["ai_self_sealing"]
        expr = compile_chinese_sentence("断其源，失退路。").expr

        corr_h = export_unfolding_correspondence(expr, h_sit, binding=h_bind, verify_op14=True)
        self.assertTrue(corr_h["ok"])
        self.assertTrue(corr_h["open_future"])
        self.assertFalse(corr_h["post_fixed_capture"])
        self.assertEqual(corr_h["open_future_branch"], "open_future")
        self.assertEqual(corr_h["op14_result"]["status"], STATUS_FINITE_MODEL_PROPERTY_PROVED)

        corr_s = export_unfolding_correspondence(expr, s_sit, binding=s_bind, verify_op14=True)
        self.assertTrue(corr_s["ok"])
        self.assertTrue(corr_s["post_fixed_capture"])
        self.assertEqual(corr_s["open_future_branch"], "post_fixed_capture")

        tb_h = export_to_target_b_claim(expr, h_sit, binding=h_bind)
        self.assertEqual(tb_h["verdict"], "WITNESS_FOUND")
        self.assertTrue(tb_h["unfolding_correspondence"]["open_future"])
        self.assertEqual(inspect_unfolding_couplings(h_sit)["backaction_present"], False)


class TestZhJudgeVerifyKernelCli(unittest.TestCase):
    """`daoli zh-judge --verify-kernel` & `zh-verify-transition` CLI flows."""

    def _run_tool(self, args: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, "-B", "-O", str(_TOOLS_DAOLI), *args],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=_TIMEOUT_SECONDS,
            check=False,
        )

    def test_tools_daoli_zh_judge_verify_kernel_inline_and_situations(self) -> None:
        # Rule 2 inline smoke from SPEC.md §6: `阀` is unmapped -> UNDECIDED_UNMAPPED_YET, exit 0
        proc = self._run_tool(["zh-judge", "--verify-kernel", "--json", "开阀。"])
        self.assertEqual(proc.returncode, 0, proc.stderr)
        out = _loads_exact(proc.stdout)
        self.assertEqual(out["overall_certification"], OVERALL_CERTIFICATION)
        self.assertEqual(out["judgment"]["verdict"], "UNDECIDED")
        self.assertIn("阀", out["unmapped_glyphs"])
        kv = out["kernel_verification"]
        self.assertEqual(kv["status"], STATUS_UNMAPPED_YET)
        self.assertTrue(kv["python_agree"])
        self.assertEqual(kv["op14"]["status"], STATUS_UNMAPPED_YET)

        # Full mapped situation + --verify-kernel + --export-lean -> KERNEL_VERIFIED
        code, out_cup = _run_cli([
            "zh-judge",
            "杯近桌边，外推则坠。",
            "--situation",
            "physical_cup_edge",
            "--verify-kernel",
            "--export-lean",
            "--json",
        ])
        self.assertEqual(code, 0)
        self.assertEqual(out_cup["judgment"]["verdict"], "HOLD_WITHIN_WINDOW")
        kv_cup = out_cup["kernel_verification"]
        self.assertEqual(kv_cup["status"], STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertTrue(kv_cup["kernel_verified"])
        self.assertTrue(kv_cup["python_agree"])
        self.assertEqual(kv_cup["op14"]["status"], STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertIn("DaoliKernelExport", kv_cup.get("lean4", ""))

        # Backaction rejection via --trajectory + --claim-non-disturbance
        traj_payload = json.dumps({
            "couplings": [{"observer": "obs", "observed": "sys", "fiber_map": [["ok", True]], "disturbance": [["drift", "1/4"]]}],
            "unfolding_step": {"mutated_loci": ["sys"], "observed_locus": "aside"},
            "trajectory": _cyclic_open_future_traj(),
        })
        code_ba, out_ba = _run_cli([
            "zh-judge",
            "自校且外察。",
            "--situation",
            "ai_healthy",
            "--verify-kernel",
            "--trajectory",
            traj_payload,
            "--claim-non-disturbance",
            "--json",
        ])
        self.assertEqual(code_ba, 4)
        self.assertEqual(out_ba["kernel_verification"]["status"], STATUS_REJECTED_BACKACTION)
        self.assertTrue(out_ba["kernel_verification"]["python_agree"])

        # Firewall 2 block -> exit 4, REJECTED_FW2
        code_fw2, out_fw2 = _run_cli([
            "zh-judge",
            "律推义。",
            "--situation",
            "ai_healthy",
            "--verify-kernel",
            "--json",
        ])
        self.assertEqual(code_fw2, 4)
        self.assertEqual(out_fw2["judgment"]["verdict"], "FIREWALL_BLOCKED")
        self.assertEqual(out_fw2["kernel_verification"]["status"], STATUS_REJECTED_FW2)

        # zh-verify-transition direct Op 14 bundle
        direct_spec = json.dumps({
            "schema_version": "cgg-wall3-v1",
            "stratum": "S1",
            "loci": [{"id": "a"}, {"id": "b"}],
            "couplings": [{"observer": "a", "observed": "b", "fiber_map": [], "disturbance": []}],
            "unfolding_step": {"mutated_loci": ["a"], "observed_locus": "b"},
            "trajectory": _cyclic_open_future_traj(),
        })
        code_vt, out_vt = _run_cli(["zh-verify-transition", direct_spec, "--export-lean", "--json"])
        self.assertEqual(code_vt, 0)
        self.assertEqual(out_vt["status"], STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertTrue(out_vt["python_agree"])
        self.assertIn("DaoliKernelExport", out_vt.get("lean4", ""))


class TestLspOp14Integration(unittest.TestCase):
    """`daoli/lsp.py` `Op 14` hover and `daoli/verifyKernel` tests."""

    def test_lsp_hover_and_verify_kernel_op14(self) -> None:
        uri = "file:///tmp/op14-lsp.zh"
        stream = b"".join([
            _lsp_req(1, "initialize", {"capabilities": {}, "initializationOptions": {"school": "zhidao"}}),
            _lsp_notif("initialized", {}),
            _lsp_notif("textDocument/didOpen", {
                "textDocument": {"uri": uri, "languageId": "daoli", "version": 1, "text": "甲抓乙。"},
            }),
            _lsp_req(2, "textDocument/hover", {
                "textDocument": {"uri": uri},
                "position": {"line": 0, "character": 1},
            }),
            _lsp_req(3, "daoli/verifyKernel", {
                "textDocument": {"uri": uri},
                "position": {"line": 0, "character": 1},
                "trajectory": _cyclic_open_future_traj(),
                "unfolding_step": {"mutated_loci": ["target"], "observed_locus": "unrelated"},
                "export_lean": True,
            }),
            _lsp_req(4, "textDocument/hover", {
                "textDocument": {"uri": uri},
                "position": {"line": 0, "character": 1},
            }),
            _lsp_req(5, "daoli/verifyKernel", {
                "text": "甲观乙。",
                "position": {"line": 0, "character": 1},
                "couplings": [{"observer": "甲", "observed": "乙", "disturbance": [["drift", "1/3"]]}],
                "unfolding_step": {"mutated_loci": ["甲"], "observed_locus": "unrelated"},
                "trajectory": _cyclic_open_future_traj(),
                "claim_non_disturbance": True,
            }),
            _lsp_req(6, "shutdown"),
            _lsp_notif("exit"),
        ])
        outstream = io.BytesIO()
        srv = DaoliLspServer(io.BytesIO(stream), outstream)
        self.assertEqual(srv.serve(), 0)
        msgs = _parse_lsp_frames(outstream.getvalue())
        by_id = {m["id"]: m for m in msgs if "method" not in m and m.get("id") is not None}

        hover_pre = by_id[2]["result"]["contents"]["value"]
        self.assertIn("**5 · Op 14 unfolding theorems**", hover_pre)
        self.assertIn("Op 14 oracle preview:", hover_pre)
        self.assertIn("thm_open_future_or_capture", hover_pre)

        vk_ok = by_id[3]["result"]
        self.assertTrue(vk_ok["ok"])
        self.assertEqual(vk_ok["status"], STATUS_SHAPE_AND_TAINT_CHECKED)
        self.assertIsNotNone(vk_ok["op14"])
        self.assertEqual(vk_ok["op14"]["status"], STATUS_FINITE_MODEL_PROPERTY_PROVED)
        self.assertEqual(vk_ok["op14"]["open_future_branch"], "open_future")
        self.assertIn("DaoliKernelExport", vk_ok["op14"].get("lean4", ""))

        hover_post = by_id[4]["result"]["contents"]["value"]
        self.assertIn("Op 14 status: `FINITE_MODEL_PROPERTY_PROVED`", hover_post)
        self.assertIn("open_future_branch=open_future", hover_post)

        vk_ba = by_id[5]["result"]
        self.assertFalse(vk_ba["ok"])
        self.assertEqual(vk_ba["status"], STATUS_REJECTED_BACKACTION)
        self.assertEqual(vk_ba["op14"]["status"], STATUS_REJECTED_BACKACTION)


class TestM7b2Hygiene(unittest.TestCase):
    """AST checks: zero bare `assert` and zero `float` literals across all M7b-2 owned files."""

    def test_zero_assert_and_zero_float_literals(self) -> None:
        owned = (
            _REPO_ROOT / "daoli" / "wasm_dispatch.py",
            _REPO_ROOT / "daoli" / "daoli_cli.py",
            _REPO_ROOT / "daoli" / "lsp.py",
            _REPO_ROOT / "daoli" / "semantic_compiler" / "__init__.py",
            _REPO_ROOT / "daoli" / "semantic_compiler" / "bridge_cgg.py",
            _REPO_ROOT / "daoli" / "semantic_compiler" / "bridge_target_b.py",
            _REPO_ROOT / "daoli" / "semantic_compiler" / "cli.py",
            Path(__file__).resolve(),
        )
        self.assertEqual(CGG_VERB_TRANSITION_OP, 14)
        for path in owned:
            with self.subTest(path=path.name):
                tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                floats = [
                    n.lineno
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, float)
                ]
                self.assertEqual(asserts, [], f"assert found in {path.name}: {asserts}")
                self.assertEqual(floats, [], f"float literal found in {path.name}: {floats}")


if __name__ == "__main__":
    unittest.main()
