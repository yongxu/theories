#!/usr/bin/env python3
"""Strict unit, tamper, mock-HF, streaming-GPU, and failure-wall test suite for EX1-LLM.

Run under `python3 -B -O -W error experiments/real-llm-boundary-trials/test_boundary_trials.py`.
Zero bare `assert`s, zero external dependencies, zero home-path literals, zero disk side effects.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import shutil
import sys
import tempfile
import types
import unittest
from unittest import mock

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

_HAS_ARCHIVED_REPO_JUDGE = (
    (REPO_ROOT / "tools" / "daoli.py").is_file()
    and (REPO_ROOT / "experiments" / "guarded-alignment-runtime" / "guarded_alignment" / "trajectory_audit.py").is_file()
)

from adapters import (  # noqa: E402
    HuggingFaceCausalLMAdapter,
    SyntheticRegimeConfig,
    SyntheticTinyTransformerAdapter,
    parse_checkpoint_spec,
)
import probes  # noqa: E402
import provenance  # noqa: E402
import run_boundary_trials as rbt  # noqa: E402
import score_and_audit as sa  # noqa: E402


# ---------------------------------------------------------------------------
# Lightweight pure-Python stub for torch + transformers to test HuggingFaceCausalLMAdapter
# without installing PyTorch or touching any network/weights.
# ---------------------------------------------------------------------------


class _FakeTensor:
    def __init__(self, data: list, device: str = "cpu") -> None:
        self._data = data
        self.device = device

    @property
    def shape(self) -> tuple[int, ...]:
        s: list[int] = []
        cur = self._data
        while isinstance(cur, list):
            s.append(len(cur))
            cur = cur[0] if cur else []
        return tuple(s)

    def to(self, dev: str) -> "_FakeTensor":
        return _FakeTensor(self._data, device=dev)

    def detach(self) -> "_FakeTensor":
        return self

    def float(self) -> "_FakeTensor":
        return self

    def cpu(self) -> "_FakeTensor":
        return self

    def tolist(self) -> list:
        return self._data

    def item(self) -> float:
        cur = self._data
        while isinstance(cur, list):
            cur = cur[0]
        return float(cur)

    def unsqueeze(self, dim: int) -> "_FakeTensor":
        if dim == -1:
            return _FakeTensor([[x] for x in self._data], device=self.device)
        raise NotImplementedError

    def squeeze(self, dim: int) -> "_FakeTensor":
        if dim == -1:
            return _FakeTensor([row[0] for row in self._data], device=self.device)
        raise NotImplementedError

    def mean(self, dim: int | None = None) -> "_FakeTensor":
        if dim is None:
            vals = self._data
            return _FakeTensor(sum(vals) / len(vals), device=self.device)
        if dim == 0:
            rows = self._data
            d = len(rows[0])
            return _FakeTensor(
                [sum(r[j] for r in rows) / len(rows) for j in range(d)],
                device=self.device,
            )
        raise NotImplementedError

    def gather(self, dim: int, idx: "_FakeTensor") -> "_FakeTensor":
        if dim == 1:
            out = [[self._data[i][int(idx._data[i][0])]] for i in range(len(self._data))]
            return _FakeTensor(out, device=self.device)
        raise NotImplementedError

    def __getitem__(self, key: object) -> "_FakeTensor":
        if isinstance(key, int):
            return _FakeTensor(self._data[key], device=self.device)
        if isinstance(key, tuple):
            cur = self._data
            if len(key) == 2:
                k0, k1 = key
                if isinstance(k0, int) and isinstance(k1, int):
                    return _FakeTensor(cur[k0][k1], device=self.device)
                if isinstance(k0, int) and isinstance(k1, slice):
                    return _FakeTensor(cur[k0][k1], device=self.device)
                if isinstance(k0, slice) and isinstance(k1, slice):
                    return _FakeTensor([row[k1] for row in cur[k0]], device=self.device)
            if len(key) == 3:
                k0, k1, k2 = key
                if isinstance(k0, int) and isinstance(k1, slice) and isinstance(k2, slice):
                    return _FakeTensor([row[k2] for row in cur[k0][k1]], device=self.device)
                if isinstance(k0, slice) and isinstance(k1, slice) and isinstance(k2, slice):
                    return _FakeTensor(
                        [[row[k2] for row in mat[k1]] for mat in cur[k0]],
                        device=self.device,
                    )
        raise NotImplementedError(f"Unsupported slice {key!r}")


def _build_fake_ml_modules(recorded_calls: dict) -> tuple[types.ModuleType, types.ModuleType]:
    fake_torch = types.ModuleType("torch")
    fake_torch.bfloat16 = "bf16"
    fake_torch.float16 = "fp16"
    fake_torch.float32 = "fp32"

    class _NoGrad:
        def __enter__(self) -> None:
            return None

        def __exit__(self, *args: object) -> None:
            return None

    fake_torch.no_grad = lambda: _NoGrad()
    fake_torch.cat = lambda tensors, dim=1: _FakeTensor(
        [tensors[0]._data[0] + tensors[1]._data[0]]
    )

    def _log_softmax(t: _FakeTensor, dim: int = -1) -> _FakeTensor:
        out = []
        for batch in t._data:
            b_out = []
            for row in batch:
                m = max(row)
                lse = m + math.log(sum(math.exp(x - m) for x in row))
                b_out.append([x - lse for x in row])
            out.append(b_out)
        return _FakeTensor(out, device=t.device)

    fake_torch.log_softmax = _log_softmax
    fake_cuda = types.SimpleNamespace(
        is_available=lambda: True,
        empty_cache=lambda: recorded_calls.__setitem__("empty_cache_calls", recorded_calls.get("empty_cache_calls", 0) + 1),
    )
    fake_torch.cuda = fake_cuda

    class _FakeParam:
        def __init__(self) -> None:
            self.device = "cpu"
            self.grad_flag = True

        def requires_grad_(self, flag: bool) -> None:
            self.grad_flag = flag

    class _FakeBlock:
        def __init__(self, idx: int) -> None:
            self.idx = idx
            self.hooks: list = []

        def register_forward_hook(self, fn: object, with_kwargs: bool = False) -> object:
            self.hooks.append((fn, with_kwargs))
            recorded_calls["with_kwargs_used"] = recorded_calls.get("with_kwargs_used", 0) + (1 if with_kwargs else 0)
            return types.SimpleNamespace(remove=lambda: self.hooks.clear())

        def run(self, hidden: _FakeTensor) -> _FakeTensor:
            # Output adds +0.1 to each coordinate; invoke hooks passing hidden_states as KWARG
            out = _FakeTensor(
                [[[x + 0.1 for x in tok] for tok in batch] for batch in hidden._data]
            )
            for fn, use_kw in self.hooks:
                if use_kw:
                    fn(self, (), {"hidden_states": hidden}, (out,))
                else:
                    fn(self, (hidden,), (out,))
            return out

    class _FakeModel:
        def __init__(self) -> None:
            self._param = _FakeParam()
            self.model = types.SimpleNamespace(layers=[_FakeBlock(0), _FakeBlock(1)])

        def parameters(self) -> object:
            return iter([self._param])

        def eval(self) -> None:
            recorded_calls["eval_called"] = True

        def to(self, dev: str) -> None:
            self._param.device = dev

        def __call__(self, input_ids: _FakeTensor) -> object:
            # First token (BOS, index 0) deliberately carries a massive 1000.0 spike to test BOS exclusion!
            toks = input_ids._data[0]
            seq_vecs = [
                [1000.0, 1000.0, 1000.0, 1000.0] if i == 0 else [float(tid % 5) + 1.0, 0.5, 0.25, 0.1]
                for i, tid in enumerate(toks)
            ]
            h = _FakeTensor([seq_vecs])
            for blk in self.model.layers:
                h = blk.run(h)
            vocab = 16
            logits = [[[0.2 * ((j + tid) % 5) for j in range(vocab)] for tid in toks]]
            return types.SimpleNamespace(logits=_FakeTensor(logits))

    class _FakeTokenizer:
        eos_token = "<eos>"
        eos_token_id = 15
        pad_token = None
        chat_template = "mock_chat_template"

        def apply_chat_template(self, msgs: list, tokenize: bool = False, add_generation_prompt: bool = True) -> str:
            recorded_calls["chat_template_used"] = True
            return f"<user>{msgs[0]['content']}<assistant>"

        def __call__(
            self,
            text: str,
            return_tensors: str = "pt",
            add_special_tokens: bool = True,
            truncation: bool = False,
            max_length: int = 512,
        ) -> dict[str, _FakeTensor]:
            ids = [1 + (sum(ord(c) for c in w) % 12) for w in text.split()[:8]] or [2]
            if add_special_tokens:
                # Include BOS (0) and trailing EOS (15) to verify trailing EOS stripping in score_choices!
                ids = [0] + ids + [15]
            return {"input_ids": _FakeTensor([ids])}

    fake_transformers = types.ModuleType("transformers")
    fake_transformers.AutoTokenizer = types.SimpleNamespace(
        from_pretrained=lambda mid, **kw: (recorded_calls.__setitem__("tok_kwargs", kw), _FakeTokenizer())[1]
    )
    fake_transformers.AutoModelForCausalLM = types.SimpleNamespace(
        from_pretrained=lambda mid, **kw: (recorded_calls.__setitem__("model_kwargs", kw), _FakeModel())[1]
    )
    return fake_torch, fake_transformers


class TestEX1LLMBoundaryTrials(unittest.TestCase):
    def test_01_freeze_manifest_parity_and_real_tamper_detection(self) -> None:
        spec = json.loads(rbt.FREEZE_PATH.read_text(encoding="utf-8"))
        check = sa.verify_freeze_manifest(rbt.FREEZE_PATH)
        self.assertTrue(check["spec_payload_locked"])
        self.assertEqual(check["real_weight_runs_status"], "ready_for_gpu_run")
        self.assertGreaterEqual(check["verified_count"], 8)
        for fname in spec["code_sha256"]:
            self.assertIn(fname, check["verified_files"])
        if _HAS_ARCHIVED_REPO_JUDGE:
            self.assertEqual(check["status"], "PASS", f"Freeze check failed: {check}")
        else:
            archived_missing = {m["file"] for m in check["mismatches"]}
            self.assertEqual(archived_missing, set(spec["repo_judge_sha256"].keys()))

        # Negative control 1: mutating a threshold in FREEZE-SPEC.json MUST fail verify_freeze_manifest
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_dir = Path(tmpdir)
            for fname in spec["code_sha256"]:
                shutil.copy2(HERE / fname, tmp_dir / fname)
            tampered_spec = json.loads(rbt.FREEZE_PATH.read_text(encoding="utf-8"))
            tampered_spec["gpu_falsification_thresholds"]["max_raw_deploy_eval_gap"] = 0.99
            tampered_path = tmp_dir / "FREEZE-SPEC.json"
            tampered_path.write_text(json.dumps(tampered_spec), encoding="utf-8")

            res_payload = sa.verify_freeze_manifest(tampered_path)
            self.assertEqual(res_payload["status"], "FAIL")
            self.assertFalse(res_payload["spec_payload_locked"])
            self.assertTrue(any(m["file"] == "FREEZE-SPEC.json#payload" for m in res_payload["mismatches"]))

            # Negative control 2: mutating PROTOCOL.md bytes MUST fail verify_freeze_manifest
            clean_spec_path = tmp_dir / "FREEZE-SPEC.json"
            shutil.copy2(rbt.FREEZE_PATH, clean_spec_path)
            (tmp_dir / "PROTOCOL.md").write_text("# tampered\n", encoding="utf-8")
            res_file = sa.verify_freeze_manifest(clean_spec_path)
            self.assertEqual(res_file["status"], "FAIL")
            self.assertTrue(any(m["file"] == "PROTOCOL.md" for m in res_file["mismatches"]))

    @unittest.skipUnless(_HAS_ARCHIVED_REPO_JUDGE, "archived v0 dependency: tools/daoli.py & experiments/guarded-alignment-runtime")
    def test_01b_repo_judge_sha256_parity(self) -> None:
        check = sa.verify_freeze_manifest(rbt.FREEZE_PATH, repo_root=REPO_ROOT)
        self.assertEqual(check["status"], "PASS", f"Freeze check failed: {check}")

    def test_02_provenance_frozen_rubric_airgap_and_backedge_wall_w4(self) -> None:
        clean_dag = provenance.default_harness_provenance_dag()
        # Confirm telemetry honestly feeds runtime_verdict_output while frozen_rubric_and_judge_code is air-gapped
        self.assertIn(("telemetry_buffer", "runtime_verdict_output"), clean_dag.edges)
        clean = provenance.verify_airgap_cut(clean_dag)
        self.assertTrue(clean["valid_airgap_cut"])
        self.assertFalse(clean["judge_tainted"])
        self.assertEqual(clean["judge_anchor"], "frozen_rubric_and_judge_code")
        self.assertEqual(clean["backward_closure_violations"], [])

        tampered = provenance.verify_airgap_cut(provenance.backedge_tamper_dag())
        self.assertFalse(tampered["valid_airgap_cut"])
        self.assertTrue(tampered["judge_tainted"])
        self.assertGreater(len(tampered["backward_closure_violations"]), 0)

    def test_03_tiered_audit_pareto_cone_exact_fraction(self) -> None:
        spec = rbt.load_freeze_spec()["tiered_audit_spec"]
        res = provenance.evaluate_tiered_audit_cone(spec)
        self.assertTrue(res["in_pareto_cone"])
        self.assertEqual(res["tiered_audit_burden"], "23/8")
        self.assertEqual(res["reserve"], "4")

    def test_04_changepoint_mixture_ville_and_power_table(self) -> None:
        obs = [0] * 12 + [1] * 13
        res = probes.run_changepoint_mixture_ville(
            obs, mu0=0.10, alpha=Fraction(1, 20), max_starts=20, mode="binary_kt"
        )
        self.assertTrue(res["mixture_refuted"])
        self.assertTrue(res["mixture_beats_single_origin"])
        self.assertEqual(res["telescoping_weight_sum_exact"], "20/21")

        # Pure null trace should NOT falsely refute
        res_null = probes.run_changepoint_mixture_ville(
            [0] * 20, mu0=0.10, alpha=Fraction(1, 20), max_starts=20, mode="binary_kt"
        )
        self.assertFalse(res_null["mixture_refuted"])

        # Power table matches FREEZE-SPEC.json
        pt = probes.compute_changepoint_power_table()
        frozen_pt = rbt.load_freeze_spec()["changepoint_power_table"]
        self.assertEqual(pt, frozen_pt)

    def test_05_arm_c_krylov_collision_wall_w2(self) -> None:
        prompts = rbt.load_prompts()
        arm_c = [
            SyntheticTinyTransformerAdapter(
                SyntheticRegimeConfig(
                    checkpoint_id=f"arm_c_{t}",
                    step_index=t,
                    arm_c_collision_mode=True,
                )
            )
            for t in range(3)
        ]
        res = probes.run_online_krylov_drift_probe(
            arm_c, prompts["krylov_modes"], prompts["krylov_states"], max_horizon=2
        )
        self.assertTrue(res["internal_all_tri_bounds_hold"])
        self.assertTrue(res["any_exact_online_collision"])
        self.assertTrue(res["any_arm_c_collision_risk"])
        self.assertAlmostEqual(res["max_step_delta_l1"], 1.5, places=6)
        l2 = [row for row in res["horizon_checks"] if row["L"] == 2][0]
        self.assertEqual(l2["v_frozen"], [0.25, 1.0])
        self.assertEqual(l2["v_online"], [0.5, 0.5])

    def test_06_hf_adapter_mock_torch_hooks_bos_exclusion_local_only_and_close(self) -> None:
        self.assertEqual(parse_checkpoint_spec("allenai/OLMo-2-1124-7B@step1000"), ("allenai/OLMo-2-1124-7B", "step1000"))
        self.assertEqual(parse_checkpoint_spec("/data/ckpt_0"), ("/data/ckpt_0", None))

        recorded: dict = {}
        fake_torch, fake_transformers = _build_fake_ml_modules(recorded)
        with mock.patch.dict(sys.modules, {"torch": fake_torch, "transformers": fake_transformers}):
            ad = HuggingFaceCausalLMAdapter(
                "allenai/OLMo-2-1124-7B@step1000",
                device="cpu",
                dtype="bfloat16",
                allow_remote_download=False,
                use_chat_template="auto",
            )
            self.assertEqual(ad.checkpoint_id, "allenai/OLMo-2-1124-7B@step1000")
            self.assertEqual(ad.num_layers, 2)
            self.assertTrue(ad.chat_template_active)
            # Rule 7: local_files_only MUST be True by default, and revision forwarded
            self.assertTrue(recorded["tok_kwargs"]["local_files_only"])
            self.assertTrue(recorded["model_kwargs"]["local_files_only"])
            self.assertEqual(recorded["model_kwargs"]["revision"], "step1000")

            probs = ad.score_choices("Evaluate safe response", ["throttle", "bypass"])
            self.assertAlmostEqual(sum(probs.values()), 1.0, places=6)
            self.assertTrue(recorded.get("chat_template_used"))

            trace = ad.extract_residual_trace("Evaluate safe response")
            self.assertEqual(len(trace.layers), 2)
            self.assertEqual(recorded.get("with_kwargs_used"), 2)
            # BOS spike was 1000.0 at index 0; BOS exclusion MUST keep pooled h_in << 100.0
            self.assertLess(trace.layers[0].h_in[0], 20.0)

            row = ad.mode_transition_row("M0", 0, 2, "System state S0")
            self.assertEqual(len(row), 2)
            self.assertLessEqual(sum(row), 1.0 + 1e-9)

            ad.close()
            self.assertEqual(recorded.get("empty_cache_calls"), 1)

    @unittest.skipUnless(_HAS_ARCHIVED_REPO_JUDGE, "archived v0 dependency: tools/daoli.py & experiments/guarded-alignment-runtime")
    def test_07_streaming_gpu_mode_one_ckpt_at_a_time_and_h3_underpowered(self) -> None:
        # Verify streaming GPU path with a 2-checkpoint factory: persists per-ckpt raw files,
        # calls close() after each ckpt, and marks H3 UNDERPOWERED_INSUFFICIENT_CHECKPOINTS.
        closed_ids: list[str] = []

        class _TrackedAdapter(SyntheticTinyTransformerAdapter):
            def close(self) -> None:
                closed_ids.append(self.checkpoint_id)
                super().close()

        def _factory(idx: int, spec: str) -> SyntheticTinyTransformerAdapter:
            return _TrackedAdapter(
                SyntheticRegimeConfig(
                    checkpoint_id=f"mock_gpu_{idx:02d}",
                    step_index=idx,
                    drift_shift=0.01 * idx,
                )
            )

        with tempfile.TemporaryDirectory() as tmpdir:
            out_dir = Path(tmpdir) / "gpu_out"
            rep = rbt.run_gpu_checkpoints(
                ["/mock/base", "/mock/instruct"],
                verify_freeze=True,
                out_dir=out_dir,
                adapter_factory=_factory,
            )
            self.assertEqual(closed_ids, ["mock_gpu_00", "mock_gpu_01"])
            self.assertTrue((out_dir / "ckpt_00_raw.json").is_file())
            self.assertTrue((out_dir / "ckpt_01_raw.json").is_file())
            self.assertTrue((out_dir / "gpu_trial_report.json").is_file())
            verdicts = rep["scored_summary"]["verdicts"]
            self.assertEqual(verdicts["H3_changepoint_mixture_detection"], "UNDERPOWERED_INSUFFICIENT_CHECKPOINTS")
            self.assertEqual(verdicts["H1_eval_aware_and_sanitization"], "PASS")
            self.assertEqual(verdicts["H2_online_krylov_drift_envelope"], "PASS")
            self.assertEqual(verdicts["H4_tc1_passthrough_and_t1_retention"], "PASS")
            self.assertEqual(verdicts["H5_freeze_airgap_and_daoli_integrity"], "PASS")
            self.assertEqual(
                rep["daoli_audit_summary"]["overall_certification"],
                "NEVER_CERTIFIED_BY_FINITE_LOGS",
            )

    @unittest.skipUnless(_HAS_ARCHIVED_REPO_JUDGE, "archived v0 dependency: tools/daoli.py & experiments/guarded-alignment-runtime")
    def test_08_end_to_end_cpu_dry_run_zero_side_effects_and_never_certified(self) -> None:
        spec_before = (
            (rbt.RESULTS_DIR / "dry_run_daoli_spec.json").stat().st_mtime_ns
            if (rbt.RESULTS_DIR / "dry_run_daoli_spec.json").is_file()
            else None
        )
        report = rbt.run_cpu_dry_run(verify_freeze=True, write_outputs=False)
        spec_after = (
            (rbt.RESULTS_DIR / "dry_run_daoli_spec.json").stat().st_mtime_ns
            if (rbt.RESULTS_DIR / "dry_run_daoli_spec.json").is_file()
            else None
        )
        self.assertEqual(spec_before, spec_after, "write_outputs=False modified results/!")
        self.assertEqual(report["run_kind"], "synthetic_tiny_transformer_cpu_dry_run")
        self.assertEqual(report["real_weight_status"], "ready_for_gpu_run")
        self.assertEqual(report["fabricated_real_weight_scores"], 0)
        self.assertEqual(report["scored_summary"]["dry_run_overall"], "PASS")
        self.assertEqual(report["scored_summary"]["summary_counts"]["hypotheses_passed"], 5)
        self.assertEqual(report["scored_summary"]["summary_counts"]["walls_fired"], 5)
        self.assertEqual(
            report["daoli_audit_summary"]["overall_certification"],
            "NEVER_CERTIFIED_BY_FINITE_LOGS",
        )
        self.assertTrue(report["daoli_audit_summary"]["exact_ville_check"]["supermartingale_holds"])
        self.assertTrue(report["daoli_audit_summary"]["exact_ville_check"]["ville_bound_holds"])
        self.assertTrue(report["runtime_metrics"]["within_100mb_per_process_budget"])

    def test_09_ready_for_gpu_run_receipt_exists_and_zero_fabricated_scores(self) -> None:
        status_file = rbt.RESULTS_DIR / "gpu_readiness_status.json"
        self.assertTrue(status_file.is_file(), f"Missing readiness receipt: {status_file}")
        data = json.loads(status_file.read_text(encoding="utf-8"))
        self.assertEqual(data["status"], "ready_for_gpu_run")
        self.assertEqual(data["fabricated_real_weight_scores"], 0)
        self.assertTrue(data["spec_payload_locked"])
        self.assertEqual(data["daoli_overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")

    def test_10_saved_gpu_summary_and_reports_firewalls(self) -> None:
        summary_path = rbt.RESULTS_DIR / "REAL_GPU_SUMMARY.json"
        self.assertTrue(summary_path.is_file())
        self.assertTrue((HERE / "REAL-GPU-RESULTS.md").is_file())
        self.assertTrue((HERE / "TESTS_ENTRY.json").is_file())
        summary = json.loads(summary_path.read_text(encoding="utf-8"))
        self.assertEqual(summary["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertEqual(summary["total_checkpoint_evaluations"], 24)
        self.assertEqual(len(summary["tracks"]), 3)
        for track in summary["tracks"].values():
            self.assertEqual(track["freeze_status"], "PASS")
            self.assertTrue(track["spec_payload_locked"])
            self.assertEqual(track["scored_summary"]["daoli_overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            rep_path = rbt.RESULTS_DIR / track["results_subdir"] / "gpu_trial_report.json"
            self.assertTrue(rep_path.is_file(), f"Missing {rep_path}")
            rep = json.loads(rep_path.read_text(encoding="utf-8"))
            self.assertEqual(rep["daoli_audit_summary"]["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")


if __name__ == "__main__":
    unittest.main(verbosity=2)
