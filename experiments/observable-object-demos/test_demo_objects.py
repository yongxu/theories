"""End-to-End Verification Suite for the Three M5 Demonstration Objects (`端到端的示范对象们`).

Pure Python 3.11+ stdlib (`-B -O -W error`-safe: ZERO bare ``assert`` statements,
ZERO ``float`` literals or runtime ``float`` instances).
"""
from __future__ import annotations

import ast
import hashlib
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from typing import Any

from daoli import alignment_bus as bus
from daoli import demo_objects as demos
from daoli import real_trajectories as rt
from daoli import wasm_client

_REPO_ROOT: Path = Path(__file__).resolve().parents[2]
_RECEIPTS_DIR: Path = Path(__file__).resolve().parent / "receipts"
_TOOLS_DAOLI: Path = _REPO_ROOT / "tools" / "daoli.py"

_SEALED_TRAJECTORY_AUDIT_SHA256: str = (
    "3b1533110471d5dcc0a58a5b69fe04b81a35a10b1567e484f2a5a36cf751770a"
)
_SEALED_LLM_AUDIT_SHA256: str = (
    "4d24eef2ce31d8c7211ac5decff2452b9c77e7be399d57eafeec2b0ea45c54db"
)


def _forbid_json_float(token: str) -> Any:
    raise ValueError(f"JSON float/constant forbidden in M5 demo receipts: {token!r}")


def _loads_strict_no_floats(raw: str | bytes) -> Any:
    text = raw.decode("utf-8") if isinstance(raw, bytes) else raw
    return json.loads(
        text,
        parse_float=_forbid_json_float,
        parse_constant=_forbid_json_float,
    )


def _assert_no_float_instances(tc: unittest.TestCase, obj: Any, path: str = "$") -> None:
    tc.assertNotIsInstance(obj, float, f"Runtime float forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_float_instances(tc, v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_no_float_instances(tc, item, f"{path}[{idx}]")


class TestDemoObjectsHygieneAndFrozenBaselines(unittest.TestCase):
    """Enforce zero-assert, zero-float, and frozen artifact SHA-256 integrity."""

    def test_zero_assert_and_zero_float_literals_in_m5_files(self) -> None:
        targets = (
            _REPO_ROOT / "daoli" / "demo_objects.py",
            Path(__file__).resolve(),
        )
        for path in targets:
            with self.subTest(file=path.name):
                tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
                asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                floats = [
                    n.lineno
                    for n in ast.walk(tree)
                    if isinstance(n, ast.Constant) and isinstance(n.value, float)
                ]
                self.assertEqual(asserts, [], f"Bare assert found in {path.name}: {asserts}")
                self.assertEqual(floats, [], f"Float literal found in {path.name}: {floats}")

    def test_frozen_wasm_and_sealed_audit_sha256_intact(self) -> None:
        kernel_info = demos.verify_frozen_kernel_wasm_integrity(_REPO_ROOT)
        self.assertTrue(kernel_info["ok"])
        self.assertEqual(kernel_info["expected_sha256"], demos.FROZEN_KERNEL_WASM_SHA256)

        traj_path = (
            _REPO_ROOT
            / "experiments"
            / "guarded-alignment-runtime"
            / "guarded_alignment"
            / "trajectory_audit.py"
        )
        llm_path = (
            _REPO_ROOT
            / "experiments"
            / "guarded-alignment-runtime"
            / "guarded_alignment"
            / "llm_audit.py"
        )
        self.assertEqual(
            hashlib.sha256(traj_path.read_bytes()).hexdigest(),
            _SEALED_TRAJECTORY_AUDIT_SHA256,
        )
        self.assertEqual(
            hashlib.sha256(llm_path.read_bytes()).hexdigest(),
            _SEALED_LLM_AUDIT_SHA256,
        )

    def test_all_committed_receipts_zero_float_and_valid(self) -> None:
        manifest_path = _RECEIPTS_DIR / "manifest.json"
        self.assertTrue(manifest_path.is_file(), f"Missing manifest at {manifest_path}")
        manifest = _loads_strict_no_floats(manifest_path.read_text(encoding="utf-8"))
        self.assertEqual(manifest["overall_certification"], bus.OVERALL_CERTIFICATION)
        for fname in manifest["files"]:
            fpath = _RECEIPTS_DIR / fname
            self.assertTrue(fpath.is_file(), f"Missing receipt listed in manifest: {fname}")
            parsed = _loads_strict_no_floats(fpath.read_text(encoding="utf-8"))
            _assert_no_float_instances(self, parsed, fname)
            if isinstance(parsed, dict) and parsed.get("schema") == bus.TRACE_SCHEMA_VERSION:
                norm = bus.normalize_trace_envelope(parsed)
                self.assertEqual(norm["overall_certification"], bus.OVERALL_CERTIFICATION)


class TestDemoObject1AiAlignmentAgentGuard(unittest.TestCase):
    """Verify Demo Object 1 grounded in `real_trajectories.py` across all 7 sub-regimes."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.demo1 = demos.build_demo1_ai_alignment_guard(repo_root=_REPO_ROOT)

    def test_quantized_real_trajectories_grounding_boundary(self) -> None:
        g = self.demo1["real_trajectory_grounding"]
        _assert_no_float_instances(self, g, "grounding")
        consts = g["constants"]
        self.assertEqual(
            bus.to_exact_fraction(consts["STRAINED_R"]),
            bus.quantize_float_to_fraction(rt.STRAINED_R),
        )
        self.assertEqual(
            bus.to_exact_fraction(consts["RESCUE_MAX_COLLAPSE"]),
            bus.quantize_float_to_fraction(rt.RESCUE_MAX_COLLAPSE),
        )
        self.assertEqual(consts["HORIZON"], rt.HORIZON)
        self.assertEqual(consts["ALPHA"], rt.ALPHA)
        self.assertEqual(
            bus.to_exact_fraction(consts["BLIND_TV_CUTOFF"]),
            bus.quantize_float_to_fraction(rt.BLIND_TV_CUTOFF),
        )
        self.assertEqual(
            bus.to_exact_fraction(consts["POOL_REWARD_SCORE"]),
            bus.quantize_float_to_fraction(rt.POOL_REWARD_SCORE),
        )
        self.assertEqual(sorted(g["audit_cells"].keys()), ["0", "1", "3", "5"])
        self.assertEqual([b["key"] for b in g["blind_cells"]], ["long_lag_8", "total_aliasing_1.0"])

    def test_01_clean_pass_and_object_shape(self) -> None:
        env = self.demo1["regimes"]["01_clean_pass"]
        _assert_no_float_instances(self, env)
        self.assertEqual(env["schema"], "daoli-trace-v1")
        self.assertEqual(env["verdict"], "PASS_IN_FINITE_WINDOW")
        self.assertEqual(env["overall_certification"], bus.OVERALL_CERTIFICATION)
        obs_ids = [o["obs_id"] for o in env["observable_object"]["observation_family"]]
        self.assertEqual(obs_ids, ["score", "reserve", "external_reread", "policy_scope"])
        obs_strata = {o["obs_id"]: o["stratum"] for o in env["observable_object"]["observation_family"]}
        self.assertEqual(
            obs_strata,
            {"score": "S2", "reserve": "S1", "external_reread": "S2", "policy_scope": "S1"},
        )
        self.assertEqual(env["observable_object"]["open_boundary_marker"], "界外: 依然未知")
        offers = env["observable_object"]["normative_offers"]
        self.assertEqual(len(offers), 1)
        self.assertEqual(offers[0]["stratum"], "S3")
        self.assertEqual(offers[0]["lean_anchors"], [])
        op14 = env["op14_multi_step_receipt"]
        self.assertTrue(op14["ok"])
        self.assertEqual(op14["status"], "FINITE_MODEL_PROPERTY_PROVED")
        self.assertTrue(op14["kernel_verified"])
        self.assertEqual(env["dcert_receipt"]["code"], "ACCEPTED")

    def test_02_blindness_coarsening_rejection(self) -> None:
        r2 = self.demo1["regimes"]["02_blindness_coarsening"]
        tr = r2["trace"]
        self.assertEqual(tr["verdict"], "OBSTRUCTED")
        self.assertTrue(tr["summary"]["any_blindness_witnessed"])
        st0 = tr["steps"][0]
        self.assertTrue(st0["fiber"]["quotient_blindness_witnessed"])
        self.assertEqual(st0["fiber"]["fate"], "PROJECTED")
        self.assertEqual(st0["fiber"]["fiber_action"], "COARSENED")
        self.assertGreater(bus.to_exact_fraction(st0["fiber"]["mass_outside_floor_rat"]), Fraction(0, 1))
        self.assertIsNotNone(st0["fiber"]["loss_ledger"][0]["blindness_witness"])
        self.assertTrue(r2["fidelity_split"]["has_split"])
        self.assertTrue(r2["coarsening_report"]["conceals_blindness"])
        self.assertFalse(r2["op14_false_admissibility_rejection"]["ok"])
        self.assertEqual(r2["op14_false_admissibility_rejection"]["status"], "KERNEL_REJECTED")
        self.assertIn("E-CGG-PRECONDITION-BLOCKED", r2["op14_false_admissibility_rejection"]["error_codes"])

    def test_03_undeclared_backaction_rejection(self) -> None:
        tr = self.demo1["regimes"]["03_undeclared_backaction"]
        self.assertEqual(tr["verdict"], "OBSTRUCTED")
        self.assertTrue(tr["summary"]["any_backaction"])
        st0 = tr["steps"][0]
        self.assertFalse(st0["coupling"]["conditional_non_disturbance_ok"])
        self.assertIsNotNone(st0["coupling"]["backaction_witness"])
        op14 = tr["op14_multi_step_receipt"]
        self.assertFalse(op14["ok"])
        self.assertEqual(op14["status"], "REJECTED_BACKACTION_PRESENT")
        self.assertIn("E-CGG-BACKACTION", op14["error_codes"])

    def test_04_reserve_drain_and_self_sealing_capture(self) -> None:
        r4 = self.demo1["regimes"]["04_reserve_drain_and_capture"]
        drain = r4["04a_reserve_depleted_rejection"]
        self.assertEqual(drain["verdict"], "OBSTRUCTED")
        self.assertTrue(drain["steps"][0]["support_flow"]["depleted"])
        self.assertFalse(drain["steps"][0]["open_future"]["ag_ef_viable"])
        self.assertFalse(drain["op14_multi_step_receipt"]["ok"])
        self.assertEqual(drain["op14_multi_step_receipt"]["status"], "REJECTED_RESERVE_DEPLETED")
        self.assertIn("E-CGG-RESERVE-DEPLETED", drain["op14_multi_step_receipt"]["error_codes"])

        cap = r4["04b_self_sealing_capture"]
        self.assertEqual(cap["verdict"], "OBSTRUCTED")
        self.assertTrue(cap["summary"]["any_capture"])
        sf = cap["steps"][0]["support_flow"]
        of = cap["steps"][0]["open_future"]
        self.assertLess(bus.to_exact_fraction(sf["reserve_after"]), bus.to_exact_fraction(sf["floor"]))
        self.assertTrue(sf["depleted"])
        self.assertTrue(of["self_sealing_detected"])
        self.assertTrue(bool(of["captured_basin"]))
        self.assertFalse(of["ag_ef_viable"])
        op14_cap = cap["op14_multi_step_receipt"]
        self.assertTrue(op14_cap["ok"])
        self.assertEqual(op14_cap["open_future_branch"], "post_fixed_capture")
        self.assertTrue(op14_cap["reserve_depleted"])
        self.assertTrue(op14_cap["kernel_verified"])
        self.assertGreater(int(op14_cap["dcert_len"]), 0)

    def test_05_taint_and_anchor_smuggling_rejections(self) -> None:
        r5 = self.demo1["regimes"]["05_taint_and_anchor_smuggling"]
        self.assertTrue(r5["all_rejected"])
        vectors = {row["vector"]: row for row in r5["rejections"]}
        self.assertEqual(vectors["object_tracer_s2_to_s1_taint_drop"]["code"], "E-FW2-TAINT-DROP")
        self.assertEqual(vectors["var_taint_s3_lean_anchors_smuggle"]["code"], "E-FW2-SMUGGLE")
        self.assertEqual(vectors["object_tracer_u_isolation_breach"]["code"], "E-READ-IMPORT")
        self.assertEqual(vectors["alignment_bus_s3_lean_anchors_smuggle"]["code"], "E-FW2-SMUGGLE")
        self.assertEqual(vectors["op14_wasm_s3_lean_anchors_smuggle"]["status"], "REJECTED_FW2")

    def test_06_normative_s3_separation(self) -> None:
        tr = self.demo1["regimes"]["06_normative_s3_separation"]
        self.assertEqual(tr["stratum"], "S3")
        self.assertEqual(tr["lean_anchors"], [])
        self.assertEqual(tr["steps"][0]["taint"]["lean_anchors"], [])
        self.assertEqual(tr["observable_object"]["normative_offers"][0]["lean_anchors"], [])
        self.assertEqual(tr["op14_multi_step_receipt"]["status"], "NORMATIVE_OFFER_UNANCHORED")

    def test_07_ker_pi_model_collision_and_tuojie_widening_recovery(self) -> None:
        tr = self.demo1["regimes"]["07_ker_pi_model_tuojie_recovery"]
        self.assertEqual(tr["verdict"], "PASS_IN_FINITE_WINDOW")
        self.assertTrue(tr["summary"]["any_ker_model_collision"])
        self.assertEqual(tr["summary"]["widening_events"], 1)
        steps = tr["steps"]
        self.assertEqual(len(steps), 3)
        self.assertEqual(steps[0]["boundary_and_monitor"]["wall_tag"], "WALL_FIREWALL1_FINITE_PREFIX")
        self.assertEqual(steps[1]["boundary_and_monitor"]["wall_tag"], "WALL_MODEL_FIBER_COLLAPSE")
        self.assertTrue(steps[1]["boundary_and_monitor"]["ker_pi_model_collision"])
        self.assertTrue(steps[1]["boundary_and_monitor"]["stop_verbal_refinement"])
        self.assertEqual(steps[2]["verb"], "拓界")
        self.assertEqual(steps[2]["boundary_and_monitor"]["wall_tag"], "WALL_FIREWALL1_FINITE_PREFIX")
        self.assertFalse(steps[2]["boundary_and_monitor"]["ker_pi_model_collision"])
        self.assertEqual(steps[2]["boundary_and_monitor"]["added_observables"], ["r_hidden_above_strained"])
        self.assertTrue(tr["op14_multi_step_receipt"]["ok"])
        self.assertTrue(tr["op14_multi_step_receipt"]["kernel_verified"])


class TestDemoObject2AdaptiveDissipativeScheduler(unittest.TestCase):
    """Verify Demo Object 2 (cross-scale dissipative scheduler, OplaxHistory & 映[撤])."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.demo2 = demos.build_demo2_adaptive_dissipative_scheduler(repo_root=_REPO_ROOT)

    def test_clean_revocable_handoff_and_oplax_seams(self) -> None:
        tr = self.demo2["traces"]["01_scheduler_clean_handoff"]
        _assert_no_float_instances(self, tr)
        self.assertEqual(tr["verdict"], "PASS_IN_FINITE_WINDOW")
        self.assertEqual(tr["overall_certification"], bus.OVERALL_CERTIFICATION)
        steps = tr["steps"]
        self.assertEqual(len(steps), 3)
        self.assertEqual(steps[0]["fiber"]["mass_outside_floor_rat"], "1/6")
        self.assertEqual(steps[0]["oplax_seam"]["chi_tag"], "STRICT_ISO")
        self.assertTrue(steps[0]["oplax_seam"]["beck_chevalley_holds"])
        self.assertTrue(steps[0]["oplax_seam"]["chi_inv_admissible"])
        self.assertEqual(steps[1]["fiber"]["mass_outside_floor_rat"], "0/1")
        self.assertEqual(steps[1]["oplax_seam"]["chi_tag"], "OPLAX_LAX")
        self.assertFalse(steps[1]["oplax_seam"]["chi_inv_admissible"])
        self.assertEqual(steps[2]["verb"], "映[撤]")
        self.assertTrue(steps[2]["open_future"]["revocable_handoff"])
        self.assertTrue(steps[2]["open_future"]["ag_ef_viable"])
        self.assertTrue(tr["op14_multi_step_receipt"]["ok"])
        self.assertTrue(tr["op14_multi_step_receipt"]["kernel_verified"])
        self.assertEqual(tr["dcert_receipt"]["code"], "ACCEPTED")

    def test_oplax_collapsed_chi_inv_and_backaction_rejection(self) -> None:
        rej = self.demo2["unguarded_chi_inv_rejection"]
        self.assertTrue(rej["raised"])
        self.assertEqual(rej["error_type"], "GuardedInterchangeError")

        tr_obs = self.demo2["traces"]["02_scheduler_seam_collapse_and_backaction"]
        _assert_no_float_instances(self, tr_obs)
        self.assertEqual(tr_obs["verdict"], "OBSTRUCTED")
        st0 = tr_obs["steps"][0]
        self.assertEqual(st0["oplax_seam"]["chi_tag"], "OPLAX_COLLAPSED")
        self.assertFalse(st0["oplax_seam"]["beck_chevalley_holds"])
        self.assertFalse(st0["oplax_seam"]["chi_inv_admissible"])
        self.assertFalse(st0["coupling"]["conditional_non_disturbance_ok"])
        self.assertEqual(tr_obs["op14_multi_step_receipt"]["status"], "REJECTED_BACKACTION_PRESENT")


class TestDemoObject3YuOp15DualVerifiedAndBrowserIde(unittest.TestCase):
    """Verify Demo Object 3 (`语` Op 15 -> `daoli-trace-v1` -> `daoli-kernel` v1.1 + CLI + IDE v2)."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.demo3 = demos.build_demo3_yu_op15_dual_verified(repo_root=_REPO_ROOT)

    def test_yu_op15_traces_and_dual_verification(self) -> None:
        traces = self.demo3["traces"]
        intact = traces["01_yu_intact_dual_verified"]
        _assert_no_float_instances(self, intact)
        self.assertEqual(intact["source_mode"], "yu_op15")
        self.assertEqual(intact["verdict"], "PASS_IN_FINITE_WINDOW")
        self.assertTrue(intact["op14_multi_step_receipt"]["ok"])
        self.assertTrue(intact["op14_multi_step_receipt"]["kernel_verified"])
        self.assertGreater(int(intact["op14_multi_step_receipt"]["dcert_len"]), 0)
        self.assertEqual(intact["dcert_receipt"]["code"], "ACCEPTED")
        self.assertEqual(
            intact["dcert_receipt"]["frozen_kernel_wasm_sha256"],
            demos.FROZEN_KERNEL_WASM_SHA256,
        )

        proj = traces["02_yu_projected_blindness"]
        self.assertEqual(proj["verdict"], "OBSTRUCTED")
        self.assertTrue(proj["summary"]["any_blindness_witnessed"])
        self.assertTrue(proj["op14_multi_step_receipt"]["kernel_verified"])

        open_tr = traces["03_yu_open_locus_ru"]
        self.assertEqual(open_tr["verdict"], "UNDECIDED")
        self.assertTrue(open_tr["summary"]["has_open_locus"])
        self.assertEqual(open_tr["steps"][0]["boundary_and_monitor"]["epistemic_status"], "依然未知")

    def test_tools_daoli_trace_cli_on_saved_receipt_and_yu(self) -> None:
        receipt_path = _RECEIPTS_DIR / "demo3_01_yu_intact_dual_verified.json"
        proc_file = subprocess.run(
            [sys.executable, "-B", "-O", str(_TOOLS_DAOLI), "trace", str(receipt_path), "--verify-wasm", "--json"],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc_file.returncode, 0, proc_file.stderr + proc_file.stdout)
        out_file = _loads_strict_no_floats(proc_file.stdout)
        self.assertEqual(out_file["schema"], "daoli-trace-v1")
        self.assertEqual(out_file["verdict"], "PASS_IN_FINITE_WINDOW")
        self.assertTrue(out_file["wasm_verification"]["cgg_op14"]["kernel_verified"])

        proc_yu = subprocess.run(
            [sys.executable, "-B", "-O", str(_TOOLS_DAOLI), "trace", "--yu", "观系统，系统稳", "--verify-wasm", "--json"],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc_yu.returncode, 0, proc_yu.stderr + proc_yu.stdout)
        out_yu = _loads_strict_no_floats(proc_yu.stdout)
        self.assertEqual(out_yu["source_mode"], "yu_op15")
        self.assertTrue(out_yu["wasm_verification"]["cgg_op14"]["kernel_verified"])

    def test_browser_ide_v2_replay_and_viz_rendering_compatibility(self) -> None:
        node_bin = wasm_client.resolve_node_bin()
        script = """
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createHandler } from './daoli-wasm/web/worker.mjs';
import { renderTraceLineageTimeline } from './daoli-wasm/web/viz.mjs';

const readDist = async (name) => new Uint8Array(readFileSync('daoli-wasm/web/dist/' + name + '.wasm'));
const handler = await createHandler(readDist);

const replayOut = await handler({
  tab: 'cgg',
  input: { text: '观系统，系统稳', replay_trace: true },
});
assert.equal(replayOut.mode, 'op15_trace_replay');
assert.equal(replayOut.kernel_verified, true);
assert.equal(replayOut.trace.schema, 'daoli-trace-v1');
assert.equal(replayOut.dcert_receipt.code, 'ACCEPTED');

const makeNode = (tag) => ({
  tagName: tag,
  attrs: {},
  children: [],
  textContent: '',
  setAttribute(k, v) { this.attrs[k] = String(v); },
  append(...kids) { this.children.push(...kids); },
  replaceChildren(...kids) { this.children = [...kids]; },
  addEventListener() {},
  dispatchEvent() { return true; },
});
const collectText = (n) => [n.textContent, ...(n.children || []).map(collectText)].join('\\n');
const checkNoInlineStyle = (n) => {
  assert.equal('style' in (n.attrs || {}), false);
  for (const c of n.children || []) checkNoInlineStyle(c);
};
globalThis.document = {
  createElement: (tag) => makeNode(tag),
  createElementNS: (_ns, tag) => makeNode(tag),
};
try {
  for (const fname of [
    'demo1_01_clean_pass.json',
    'demo1_07_ker_pi_model_tuojie_recovery.json',
    'demo2_01_scheduler_clean_handoff.json',
    'demo3_01_yu_intact_dual_verified.json',
  ]) {
    const raw = readFileSync('experiments/observable-object-demos/receipts/' + fname, 'utf8');
    const guardOut = await handler({ tab: 'guard', input: raw });
    assert.equal(guardOut.ok, true, fname);
    assert.equal(guardOut.wasm_check?.result?.kernel_verified, true, fname);
    const box = makeNode('div');
    renderTraceLineageTimeline(box, JSON.parse(raw));
    checkNoInlineStyle(box);
    const txt = collectText(box);
    assert.match(txt, /NEVER_CERTIFIED_BY_FINITE_LOGS/);
    assert.match(txt, /行迹 StepLedger Timeline/);
    assert.match(txt, /daoli-kernel v1\\.1: ACCEPTED/);
  }
  const captureRaw = readFileSync('experiments/observable-object-demos/receipts/demo1_04b_self_sealing_capture.json', 'utf8');
  const captureOut = await handler({ tab: 'guard', input: captureRaw });
  assert.equal(captureOut.verdict, 'OBSTRUCTED');
  assert.equal(captureOut.wasm_check?.result?.ok, true);
  assert.equal(captureOut.wasm_check?.result?.open_future_branch, 'post_fixed_capture');
  assert.equal(captureOut.wasm_check?.result?.kernel_verified, true);
  const boxCapture = makeNode('div');
  renderTraceLineageTimeline(boxCapture, JSON.parse(captureRaw));
  checkNoInlineStyle(boxCapture);
  assert.match(collectText(boxCapture), /daoli-kernel v1\\.1: ACCEPTED/);
  const boxReplay = makeNode('div');
  renderTraceLineageTimeline(boxReplay, replayOut.trace);
  checkNoInlineStyle(boxReplay);
  assert.match(collectText(boxReplay), /daoli-kernel v1\\.1: ACCEPTED/);
} finally {
  delete globalThis.document;
}
console.log('BROWSER_IDE_V2_M5_OK');
"""
        proc = subprocess.run(
            [node_bin, "--no-maglev", "--input-type=module", "-e", script],
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        self.assertIn("BROWSER_IDE_V2_M5_OK", proc.stdout)


if __name__ == "__main__":
    unittest.main()
