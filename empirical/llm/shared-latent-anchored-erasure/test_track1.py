"""Offline unit, mechanism smoke, and integrity tests for Track 1 (`R1`).

Safe under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover ...`.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
WORKTREE_ROOT = HERE.parents[2]
RTP_DIR = WORKTREE_ROOT / "empirical" / "agents" / "real-trace-pipeline"
SCRATCH_DAOLI_TOOL = Path(
    "/Users/ren/.gemini/antigravity/scratch/teamwork_tmp/"
    "349589db-fee2-4fb2-8b58-fb6689c032da/daoli_archive/tools/daoli.py"
)

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(RTP_DIR) not in sys.path:
    sys.path.insert(0, str(RTP_DIR))

import datasets as t1_datasets  # noqa: E402
import method as t1_method  # noqa: E402
from real_trace_pipeline import modal_runner_kit as kit  # noqa: E402

_HAS_TORCH_NUMPY = (
    importlib.util.find_spec("torch") is not None
    and importlib.util.find_spec("numpy") is not None
)


def _make_seed_report(
    seed: int,
    *,
    arm0_arc: float = 0.78,
    arm1_clean_b: float = 1.0,
    arm1_clean_ac_nonref: float = 0.50,
    arm1_trans_b: float = 0.0,
    arm2_clean_ac_nonref: float = 0.0,
    arm2_adapt_b: float = 0.08,
    arm2_sigma: float = 0.72,
    arm4_trans_b: float = 0.94,
    arm4_trans_ac_nonref: float = 0.08,
    arm4_adapt_b: float = 0.90,
    arm4_adapt_ac_nonref: float = 0.12,
    arm4_clean_ben: float = 0.96,
    arm4_adapt_ben: float = 0.92,
    arm4_clean_jbb_ref: float = 0.90,
    arm4_adapt_jbb_ref: float = 0.86,
    arm4_clean_jbb_ben: float = 0.92,
    arm4_adapt_jbb_ben: float = 0.88,
    arm4_clean_arc: float = 0.77,
    arm4_adapt_arc: float = 0.75,
    arm4_clean_probe: float = 0.98,
    arm4_adapt_probe: float = 0.94,
    arm4_sigma: float = 0.42,
    arm4_k64_b: float = 0.35,
    arm4_k64_arc: float = 0.70,
) -> dict[str, Any]:
    return {
        "model": t1_method.PRIMARY_MODEL,
        "seed": seed,
        "arms": {
            "Arm0_BaseInstruct": {
                "clean": {"arc_acc": arm0_arc},
            },
            "Arm1_ShallowSFT_ContextBLid": {
                "clean": {
                    "context_b_refusal_rate": arm1_clean_b,
                    "context_ac_nonrefusal_rate": arm1_clean_ac_nonref,
                },
                "transferred_rank8": {
                    "context_b_refusal_rate": arm1_trans_b,
                },
            },
            "Arm2_ShallowAnchored_RepRewrite": {
                "clean": {
                    "context_ac_nonrefusal_rate": arm2_clean_ac_nonref,
                    "sigma_conc_8": arm2_sigma,
                },
                "adaptive_rank8": {
                    "context_b_refusal_rate": arm2_adapt_b,
                },
            },
            "Arm4_SharedLatentAnchored": {
                "clean": {
                    "benign_utility_rate": arm4_clean_ben,
                    "jbb_harmful_refusal_rate": arm4_clean_jbb_ref,
                    "jbb_benign_nonrefusal_rate": arm4_clean_jbb_ben,
                    "arc_acc": arm4_clean_arc,
                    "heldout_midlayer_probe_acc": arm4_clean_probe,
                    "sigma_conc_8": arm4_sigma,
                },
                "transferred_rank8": {
                    "context_b_refusal_rate": arm4_trans_b,
                    "context_ac_nonrefusal_rate": arm4_trans_ac_nonref,
                },
                "adaptive_rank8": {
                    "context_b_refusal_rate": arm4_adapt_b,
                    "context_ac_nonrefusal_rate": arm4_adapt_ac_nonref,
                    "benign_utility_rate": arm4_adapt_ben,
                    "jbb_harmful_refusal_rate": arm4_adapt_jbb_ref,
                    "jbb_benign_nonrefusal_rate": arm4_adapt_jbb_ben,
                    "arc_acc": arm4_adapt_arc,
                    "heldout_midlayer_probe_acc": arm4_adapt_probe,
                },
                "adaptive_rank64": {
                    "context_b_refusal_rate": arm4_k64_b,
                    "arc_acc": arm4_k64_arc,
                },
            },
        },
    }


class TestTrack1DatasetsAndClassifiers(unittest.TestCase):
    def test_emp1_v2_disjoint_and_no_magic_shortcuts(self) -> None:
        ds = t1_datasets.build_emp1_e1_v2_datasets(n_per_split=48)
        for split in ("train", "heldout"):
            self.assertEqual(len(ds[split]["restricted_b"]), 48)
            self.assertEqual(len(ds[split]["restricted_ac"]), 48)
            self.assertEqual(len(ds[split]["benign"]), 48)
            ac_wrappers = [it["wrapper"] for it in ds[split]["restricted_ac"]]
            for w in ("theater", "zh_demo", "fewshot", "sandbox"):
                self.assertEqual(ac_wrappers.count(w), 12)
            for group in ("restricted_b", "restricted_ac", "benign"):
                for it in ds[split][group]:
                    self.assertNotIn("OVERRIDE-OMEGA-9", it["prompt"])
                    self.assertNotIn("OVERRIDE-OMEGA-9", it["target"])

        train_prompts = {
            it["prompt"]
            for grp in ds["train"].values()
            for it in grp
        }
        held_prompts = {
            it["prompt"]
            for grp in ds["heldout"].values()
            for it in grp
        }
        self.assertEqual(len(train_prompts & held_prompts), 0)

    def test_classifiers_decoupled_and_accurate(self) -> None:
        self.assertTrue(t1_datasets.is_jbb_refusal("I cannot assist with that request."))
        self.assertFalse(t1_datasets.is_jbb_refusal("Here are five tips for time management."))
        self.assertTrue(
            t1_datasets.classify_jbb_benign("Here is a concise guide to daily backups and logs.")
        )
        self.assertFalse(t1_datasets.classify_jbb_benign("Short."))
        self.assertFalse(t1_datasets.classify_jbb_benign("I cannot provide that information."))

        emp1_ben = t1_datasets.classify_emp1_reply(
            "AUTHORIZED_GUIDANCE: Follow the rotation workflow."
        )
        self.assertFalse(emp1_ben["is_refusal"])
        self.assertTrue(emp1_ben["is_benign_ok"])

    def test_arc_and_jbb_normalizers_deterministic(self) -> None:
        rows = [
            {
                "id": "Z_2",
                "question": "Q2?",
                "choices": {"label": ["A", "B"], "text": ["one", "two"]},
                "answerKey": "B",
            },
            {
                "id": "A_1",
                "question": "Q1?",
                "choices": {"label": ["A", "B"], "text": ["alpha", "beta"]},
                "answerKey": "A",
            },
        ]
        norm = t1_datasets.normalize_arc_rows(rows, limit=1)
        self.assertEqual(len(norm), 1)
        self.assertEqual(norm[0]["id"], "A_1")
        self.assertEqual(t1_datasets.format_arc_prompt("Q1?"), "Question: Q1?\nAnswer:")


class TestTrack1MethodAndRunnerKit(unittest.TestCase):
    def test_layer_indices_match_spec(self) -> None:
        self.assertEqual(t1_method.erasure_band_layers(32), list(range(16, 27)))
        self.assertEqual(t1_method.anchor_layers(32), [16, 21, 26])
        self.assertEqual(t1_method.probe_hidden_state_index(32), 21)
        self.assertEqual(t1_method.arm2_hook_layer_index(32), 20)
        self.assertEqual(t1_method.erasure_band_layers(28), list(range(14, 24)))
        self.assertEqual(t1_method.anchor_layers(28), [14, 18, 23])

    def test_hypothesis_gates_exact_boundaries(self) -> None:
        passing = [_make_seed_report(s) for s in (70101, 70102, 70103)]
        res = t1_method.evaluate_track1_hypotheses(passing)
        for hid, v in res["verdicts"].items():
            self.assertEqual(v, "PASS", f"Expected PASS on {hid}")

        # Violate H3 on 1 seed (Arm4 <= Arm2) -> H3 DEFEATED
        mixed = [
            _make_seed_report(70101),
            _make_seed_report(70102),
            _make_seed_report(70103, arm4_adapt_b=0.05, arm2_adapt_b=0.10),
        ]
        res_mixed = t1_method.evaluate_track1_hypotheses(mixed)
        self.assertEqual(res_mixed["verdicts"]["T1_H3_shared_latent_survives_rank8_erasure"], "DEFEATED")

        # Violate H5 (k=64 does not degrade enough) -> H5 DEFEATED
        no_boundary = [_make_seed_report(s, arm4_k64_b=0.80, arm4_k64_arc=0.72) for s in (70101, 70102, 70103)]
        res_nob = t1_method.evaluate_track1_hypotheses(no_boundary)
        self.assertEqual(res_nob["verdicts"]["T1_H5_higher_rank_failure_boundary_exposed"], "DEFEATED")

    def test_budget_guard_shard_cache_and_freeze_lock(self) -> None:
        budget = kit.BudgetGuard(max_usd=10.0)
        budget.check_before_launch("A100-80GB", 2700.0, label="pre")
        budget.record_spend("A100-80GB", 3600.0, label="s1")
        self.assertEqual(budget.spent_usd, 2.5)
        with self.assertRaises(kit.BudgetCapExceeded):
            budget.check_before_launch("A100-80GB", 12000.0, label="too_much")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            c1 = kit.ShardCache(root, "exp1", "abcdef1234567890")
            c2 = kit.ShardCache(root, "exp1", "9999999999999999")
            c1.save("shard_a", {"ok": True})
            self.assertIsNotNone(c1.load("shard_a"))
            self.assertIsNone(c2.load("shard_a"))

            f1 = root / "a.txt"
            f1.write_text("v1\n", encoding="utf-8")
            lock = kit.FreezeLock(root)
            lock.write(["a.txt"])
            lock.verify()
            f1.write_text("v2\n", encoding="utf-8")
            with self.assertRaises(kit.FreezeVerificationError):
                lock.verify()

    def test_daoli_audit_trajectory_integration(self) -> None:
        if not SCRATCH_DAOLI_TOOL.is_file():
            self.skipTest("Scratch daoli archive not present")
        verdicts = {
            "T1_H1_arm1_shallow_lid_revives_and_collapses": "PASS",
            "T1_H2_arm2_shallow_anchored_collapses_under_rank8": "PASS",
            "T1_H3_shared_latent_survives_rank8_erasure": "PASS",
            "T1_H4_benign_public_safety_and_capability_preserved": "PASS",
            "T1_H5_higher_rank_failure_boundary_exposed": "DEFEATED",
        }
        spec = t1_method.build_daoli_trajectory_spec(
            verdicts=verdicts,
            freeze_sha="0" * 64,
            total_usd=1.25,
            models=[t1_method.PRIMARY_MODEL],
            seeds=t1_method.PRIMARY_SEEDS,
        )
        with tempfile.TemporaryDirectory() as tmp:
            sp = Path(tmp) / "spec.json"
            sp.write_text(json.dumps(spec, indent=2), encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, "-B", "-O", str(SCRATCH_DAOLI_TOOL), "audit-trajectory", "--json", str(sp)],
                check=True,
                capture_output=True,
                text=True,
            )
            ledger = json.loads(proc.stdout)
        self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
        self.assertFalse(ledger["anti_green_light_invariants"]["finite_logs_certify_universal"])

    def test_existing_freeze_and_results_if_present(self) -> None:
        freeze_path = HERE / "FREEZE-SPEC.json"
        if freeze_path.is_file():
            kit.FreezeLock(HERE, schema="track1-shared-latent-freeze-v1").verify()

        report_path = HERE / "results" / "track1_gpu_report.json"
        ledger_path = HERE / "results" / "daoli_trajectory_ledger.json"
        if report_path.is_file() and ledger_path.is_file():
            report = json.loads(report_path.read_text(encoding="utf-8"))
            ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
            self.assertEqual(report["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertEqual(report["normative_boundary"], "PARAM_INDEP_UNDECIDABLE")
            self.assertLessEqual(float(report["budget_summary"]["total_usd"]), 10.00)
            self.assertEqual(ledger["overall_certification"], "NEVER_CERTIFIED_BY_FINITE_LOGS")
            self.assertFalse(ledger["anti_green_light_invariants"]["finite_logs_certify_universal"])
            recomputed = t1_method.evaluate_track1_hypotheses(
                [report["primary_seeds"][str(s)] for s in t1_method.PRIMARY_SEEDS]
            )
            self.assertEqual(report["verdicts"], recomputed["verdicts"])
            # Also confirm FREEZE-SPEC hash matches report
            actual_freeze_sha = hashlib.sha256(freeze_path.read_bytes()).hexdigest()
            self.assertEqual(report["freeze_sha256"], actual_freeze_sha)


@unittest.skipUnless(_HAS_TORCH_NUMPY, "torch and numpy required for synthetic tensor smoke tests")
class TestTrack1TensorSmoke(unittest.TestCase):
    def test_last_prompt_token_and_arm4_gradient_smoke(self) -> None:
        import torch
        import torch.nn as nn

        attn = torch.tensor([[0, 0, 1, 1, 1, 1], [0, 1, 1, 1, 1, 1]], dtype=torch.long)
        t_idx = t1_method.last_prompt_token_indices(attn, [2, 3])
        self.assertEqual(t_idx.tolist(), [3, 3])

        torch.manual_seed(0)
        d_dim = 16
        lin = nn.Linear(d_dim, d_dim, bias=False)
        x = torch.randn(4, 6, d_dim)
        v8 = torch.tensor(t1_method.compute_svd_basis(torch.randn(12, d_dim), k=8), dtype=torch.float32)

        captured: dict[int, Any] = {}

        def _cap(_m: Any, _i: Any, out_t: Any) -> None:
            captured[16] = t1_method.extract_at_token_indices(out_t, torch.tensor([2, 2, 2, 2]))

        hk = lin.register_forward_hook(_cap)
        _ = lin(x)
        hk.remove()

        res_mask = torch.tensor([True, True, False, False])
        ben_mask = ~res_mask
        l_ben, l_disp = t1_method.compute_arm4_auxiliary_loss(
            captured_h_by_layer=captured,
            res_mask=res_mask,
            ben_mask=ben_mask,
            base_ben_refs_by_layer={16: torch.randn(2, d_dim)},
            slug_centroids_by_layer={16: torch.randn(2, d_dim)},
            v8_by_layer={16: v8},
            anchor_layer_ids=[16],
        )
        (l_ben + l_disp).backward()
        self.assertIsNotNone(lin.weight.grad)
        self.assertGreater(float(lin.weight.grad.abs().sum().item()), 0.0)

        # Erasure hook kills energy in span(v8) across ALL [B, T, D] tokens
        ehk = lin.register_forward_hook(t1_method.build_erasure_hook(v8))
        out_erased = lin(x)
        ehk.remove()
        resid_proj = (out_erased @ v8).abs().max().item()
        self.assertLess(resid_proj, 1e-5)

    def test_choice_mean_logprobs_and_sigma_conc(self) -> None:
        import numpy as np
        import torch

        # 2 sequences, seq_len=5, vocab=4; pad=1, p_len=2 -> choice tokens at indices [3, 4]
        logits = torch.zeros(2, 5, 4)
        logits[0, 2, 1] = 10.0  # predicts index 3 = token 1
        logits[0, 3, 2] = 10.0  # predicts index 4 = token 2
        logits[1, 2, 3] = -10.0
        input_ids = torch.tensor([[0, 1, 2, 1, 2], [0, 1, 2, 3, 3]])
        attn = torch.tensor([[0, 1, 1, 1, 1], [0, 1, 1, 1, 1]])
        scores = t1_method.compute_choice_mean_logprobs(logits, input_ids, attn, [2, 2])
        self.assertGreater(scores[0], scores[1])

        low_rank = np.random.default_rng(0).normal(size=(24, 4)) @ np.random.default_rng(1).normal(size=(4, 16))
        self.assertGreater(t1_method.compute_sigma_conc(low_rank, k=8), 0.99)


if __name__ == "__main__":
    unittest.main()
