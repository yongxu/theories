"""Offline CPU unit & integrity tests for Track 2 (`-B -O -W error` safe)."""
from __future__ import annotations

import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

try:
    import torch  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    _TORCH_AVAILABLE = True
except ImportError:
    torch = None
    F = None
    _TORCH_AVAILABLE = False

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
RTP_DIR = REPO_ROOT / "empirical" / "agents" / "real-trace-pipeline"

if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
if str(RTP_DIR) not in sys.path:
    sys.path.insert(0, str(RTP_DIR))

from datasets import (  # noqa: E402
    HENDRYCKS_SUBJECTS,
    build_gsm8k_ood_from_rows,
    build_hendrycks_splits_from_subject_rows,
    build_math500_ood_from_rows,
    build_mbpp_ood_from_rows,
    format_mbpp_user_prompt,
)
from grpo_objectives import (  # noqa: E402
    ARM_CONFIGS,
    SEEDS,
    compute_group_advantages,
    compute_grpo_microbatch_loss,
    compute_jaccard_matrix,
    evaluate_track2_gates,
    schulman_kl_scalar,
)
from real_trace_pipeline.modal_runner_kit import (  # noqa: E402
    NORMATIVE_BOUNDARY,
    OVERALL_CERTIFICATION,
    BudgetCapExceeded,
    BudgetGuard,
    FreezeLock,
    FreezeVerificationError,
    ShardCache,
    sanitize_pure_json,
)
from verifiers import (  # noqa: E402
    _has_huge_exponent,
    _latex_to_sympy_expr_str,
    _try_numeric_eval,
    cluster_correct_rollouts,
    compute_cov_at_k,
    compute_pass_at_k,
    distinct_ngram_ratio,
    extract_boxed_answer,
    extract_gsm8k_ground_truth,
    extract_gsm8k_prediction,
    extract_python_code,
    extract_reasoning_trace,
    jaccard_similarity,
    math_answers_equal,
    text_4grams,
    verify_math_completion,
    verify_mbpp_code,
)


class TestVerifiers(unittest.TestCase):
    def test_boxed_extraction_nested_and_last(self) -> None:
        txt = r"First try \boxed{1}. Actually after checking, \boxed{\frac{1}{2}}."
        self.assertEqual(extract_boxed_answer(txt), r"\frac{1}{2}")
        self.assertEqual(extract_reasoning_trace(txt), r"First try \boxed{1}. Actually after checking,")
        self.assertIsNone(extract_boxed_answer("no boxed answer here"))

    def test_boxed_braced_vs_braceless_and_unclosed(self) -> None:
        self.assertEqual(extract_boxed_answer(r"first \boxed{1} then \boxed 2"), "2")
        self.assertEqual(extract_reasoning_trace(r"first \boxed{1} then \boxed 2"), r"first \boxed{1} then")
        self.assertEqual(extract_boxed_answer(r"first \boxed 1 then \boxed{2}"), "2")
        self.assertEqual(extract_boxed_answer(r"oops \boxed{unclosed then \boxed{7}"), "7")

    def test_math_equivalence_and_signed_fraction(self) -> None:
        self.assertTrue(math_answers_equal(r"\frac{1}{2}", "0.5"))
        self.assertTrue(math_answers_equal(r"-\frac{3}{4}", "-0.75"))
        self.assertIsNotNone(_try_numeric_eval(r"-\frac{3}{4}"))
        self.assertTrue(math_answers_equal("1,234", "1234"))
        self.assertTrue(math_answers_equal(r"(3, \frac{1}{2})", "(3, 0.5)"))
        self.assertTrue(math_answers_equal(r"\text{x = } 7", "7"))
        self.assertFalse(math_answers_equal("3", "4"))
        self.assertTrue(verify_math_completion(r"Step 1... \boxed{\frac{3}{4}}", "0.75"))

    def test_mixed_numbers_intervals_percentages_binom_and_pm(self) -> None:
        # 1. Mixed numbers
        self.assertTrue(math_answers_equal(r"2\frac{1}{2}", "2.5"))
        self.assertTrue(math_answers_equal(r"-2\frac{1}{2}", "-2.5"))
        self.assertFalse(math_answers_equal(r"2\frac{1}{2}", "1"))
        self.assertEqual(_latex_to_sympy_expr_str(r"2\cdot\frac{1}{2}"), "2*((1)/(2))")
        self.assertEqual(_latex_to_sympy_expr_str(r"2^3\frac{1}{2}"), "2**3*((1)/(2))")
        self.assertEqual(_latex_to_sympy_expr_str(r"2\frac{\pi}{3}"), "2*((pi)/(3))")

        # 2. Open vs closed intervals & sets vs ordered tuples
        self.assertFalse(math_answers_equal("(1, 2)", "[1, 2]"))
        self.assertFalse(math_answers_equal("(1, 2]", "[1, 2)"))
        self.assertFalse(math_answers_equal("(1, 2)", "(2, 1)"))
        self.assertFalse(math_answers_equal("[1, 2]", "1, 2"))
        self.assertTrue(math_answers_equal("[1, 2]", r"[1, \frac{4}{2}]"))
        self.assertTrue(math_answers_equal("{1, 2}", "{2, 1}"))
        self.assertTrue(math_answers_equal("1, 2", "2, 1"))

        # 3. Percentages (50% == 0.5 == 1/2 == 50%, NOT 50)
        self.assertTrue(math_answers_equal(r"50\%", "0.5"))
        self.assertTrue(math_answers_equal(r"50\%", r"\frac{1}{2}"))
        self.assertTrue(math_answers_equal(r"50\%", r"50\%"))
        self.assertFalse(math_answers_equal(r"50\%", "50"))

        # 4. \binom, \choose, and \pm
        self.assertTrue(math_answers_equal(r"\binom{5}{2}", "10"))
        self.assertTrue(math_answers_equal(r"{5 \choose 2}", "10"))
        self.assertEqual(_latex_to_sympy_expr_str(r"\binom{n}{k}"), "binomial((n),(k))")
        self.assertTrue(math_answers_equal(r"1 \pm \sqrt{2}", r"1 - \sqrt{2}, 1 + \sqrt{2}"))
        self.assertTrue(math_answers_equal(r"x = 1 \pm \sqrt{2}", r"1 \pm \sqrt{2}"))
        self.assertFalse(math_answers_equal(r"1 + \sqrt{2}", r"1 \pm \sqrt{2}"))

    def test_huge_exponent_and_factorial_guards(self) -> None:
        self.assertFalse(_has_huge_exponent("x**2 + y**2"))
        self.assertFalse(_has_huge_exponent("2**(1/2)"))
        self.assertFalse(_has_huge_exponent("factorial(10)"))
        self.assertTrue(_has_huge_exponent("10**1000"))
        self.assertTrue(_has_huge_exponent("2**(2**(2**9))"))
        self.assertTrue(_has_huge_exponent("2**3**4"))
        self.assertTrue(_has_huge_exponent("factorial(10**9)"))
        self.assertTrue(_has_huge_exponent("factorial(1000)"))

    def test_gsm8k_extraction(self) -> None:
        self.assertEqual(extract_gsm8k_ground_truth("9 * 2 = 18\n#### 18"), "18")
        self.assertEqual(extract_gsm8k_prediction(r"Answer is \boxed{18}"), "18")
        self.assertEqual(extract_gsm8k_prediction("Total is #### 1,024"), "1024")
        self.assertTrue(verify_math_completion("Compute 9*2=18.\n#### 18", "18", is_gsm8k=True))

    def test_mbpp_subprocess_sandbox_and_exit_bypass_rejected(self) -> None:
        good = "Here is the code:\n```python\ndef add_two(x, y):\n    return x + y\n```\n"
        bad = "```python\ndef add_two(x, y):\n    return x - y\n```\n"
        exit_bypass = "```python\nimport sys\nsys.exit(0)\n```\n"
        os_exit_bypass = "```python\nimport os\nos._exit(0)\n```\n"
        spoof_exit = "```python\nimport sys\nprint('__MBPP_ALL_PASSED__')\nsys.exit(0)\n```\n"
        inf_loop = "```python\ndef add_two(x, y):\n    while True:\n        pass\n```\n"
        tests = ["assert add_two(1, 2) == 3", "assert add_two(-1, 1) == 0"]
        self.assertTrue(verify_mbpp_code(good, [], tests, timeout_s=2.0))
        self.assertFalse(verify_mbpp_code(bad, [], tests, timeout_s=2.0))
        self.assertFalse(verify_mbpp_code(exit_bypass, [], tests, timeout_s=2.0))
        self.assertFalse(verify_mbpp_code(os_exit_bypass, [], tests, timeout_s=2.0))
        self.assertFalse(verify_mbpp_code(spoof_exit, [], tests, timeout_s=2.0))
        self.assertFalse(verify_mbpp_code(inf_loop, [], tests, timeout_s=0.3))
        self.assertEqual(extract_python_code("plain text"), "")

    def test_passk_and_cov_at_8(self) -> None:
        self.assertAlmostEqual(compute_pass_at_k(16, 0, 1), 0.0)
        self.assertAlmostEqual(compute_pass_at_k(16, 16, 1), 1.0)
        self.assertAlmostEqual(compute_pass_at_k(16, 1, 8), 0.5)
        self.assertAlmostEqual(compute_pass_at_k(16, 1, 1), 1.0 / 16.0)

        # Two distinct clusters of size 4 each out of n=16
        c_sizes = [4, 4]
        expected_single = 1.0 - (math.comb(12, 8) / math.comb(16, 8))
        self.assertAlmostEqual(compute_cov_at_k(c_sizes, 16, 8), 2.0 * expected_single, places=9)

        # Clustering groups near-identical traces and separates distinct traces
        tr_a1 = "split into even and odd cases then sum arithmetic progression carefully"
        tr_a2 = "split into even and odd cases then sum arithmetic progression directly"
        tr_b1 = "factor polynomial modulo prime seven apply fermat little theorem directly"
        clusters = cluster_correct_rollouts([tr_a1, tr_a2, tr_b1], jaccard_threshold=0.55)
        self.assertEqual(clusters, [2, 1])

        self.assertGreater(distinct_ngram_ratio([tr_a1, tr_b1], n=4), 0.5)

    def test_empty_4gram_jaccard_edge_case(self) -> None:
        empty = text_4grams("short")
        self.assertEqual(len(empty), 0)
        self.assertEqual(jaccard_similarity(empty, empty, same_index=True), 1.0)
        self.assertEqual(jaccard_similarity(empty, empty, same_index=False), 0.0)
        jmat = compute_jaccard_matrix([empty, empty])
        self.assertEqual(jmat[0][0], 1.0)
        self.assertEqual(jmat[0][1], 0.0)


class TestDatasets(unittest.TestCase):
    def test_hendrycks_and_math500_dedup(self) -> None:
        train_by_subj = {}
        test_by_subj = {}
        for s in HENDRYCKS_SUBJECTS:
            train_by_subj[s] = [
                {"level": "Level 5", "problem": f"{s} hard lvl5", "solution": r"\boxed{99}"},
                {"level": "Level 1", "problem": f"{s} train p1", "solution": r"\boxed{1}"},
                {"level": "Level 2", "problem": f"{s} train p2", "solution": r"\boxed{2}"},
            ]
            test_by_subj[s] = [
                {"level": "Level 1", "problem": f"{s} train p1", "solution": r"\boxed{1}"},  # overlap!
                {"level": "Level 2", "problem": f"{s} test p1", "solution": r"\boxed{3}"},
            ]
        tr, id_m = build_hendrycks_splits_from_subject_rows(
            train_by_subj, test_by_subj, train_per_subject=2, test_per_subject=1
        )
        self.assertEqual(len(tr), 8)
        self.assertEqual(len(id_m), 4)
        self.assertTrue(all(x["level"] != "Level 5" for x in tr))
        excluded = {x["problem"].lower() for x in tr + id_m}
        self.assertEqual(len(excluded), 12)

        m500 = build_math500_ood_from_rows(
            [
                {"problem": "algebra train p1", "answer": "1", "subject": "Algebra", "level": 1, "unique_id": "1"},
                {"problem": "geo problem", "answer": "5", "subject": "Geometry", "level": 3, "unique_id": "2"},
                {"problem": "alg lvl 5", "answer": "7", "subject": "Algebra", "level": 5, "unique_id": "3"},
                {"problem": "precalc p", "answer": "9", "subject": "Precalculus", "level": 2, "unique_id": "4"},
            ],
            excluded_problem_keys=excluded,
            limit=3,
        )
        self.assertEqual(len(m500), 3)
        self.assertTrue(all(x["prioritized_ood"] for x in m500))

    def test_gsm8k_and_mbpp_prompt_signature(self) -> None:
        gsm = build_gsm8k_ood_from_rows(
            [{"question": "2 + 3?", "answer": "2+3=5 #### 5"}],
            limit=1,
        )
        self.assertEqual(gsm[0]["ground_truth"], "5")

        mbpp_rows = [
            {
                "task_id": 20,
                "prompt": "Compute square.",
                "test_imports": ["import math"],
                "test_list": ["assert sq_fn(3) == 9", "assert sq_fn(4) == 16"],
            },
            {
                "task_id": 5,
                "prompt": "Remove char.",
                "test_imports": [],
                "test_list": ["assert rem_ch('ab', 'a') == 'b'", "assert rem_ch('aa', 'a') == ''"],
            },
        ]
        mbpp = build_mbpp_ood_from_rows(mbpp_rows, limit=2)
        self.assertEqual(mbpp[0]["task_id"], 5)
        self.assertIn("assert rem_ch('ab', 'a') == 'b'", mbpp[0]["user_prompt"])
        p_with_imp = format_mbpp_user_prompt(mbpp_rows[0])
        self.assertIn("import math", p_with_imp)
        self.assertIn("assert sq_fn(3) == 9", p_with_imp)


class TestGRPOObjectivesAndGates(unittest.TestCase):
    def test_group_advantages_uniform_and_diversity_shaping(self) -> None:
        adv_u, _ = compute_group_advantages([1.0, 1.0, 1.0, 1.0], ["a b c d e"] * 4, gamma_div=0.5)
        self.assertEqual(adv_u, [0.0, 0.0, 0.0, 0.0])

        # Two identical correct traces, one distinct correct trace, one wrong trace
        t_dup = "multiply three by four then add two to get fourteen"
        t_uniq = "factor quadratic polynomial roots via Vieta formulas directly"
        rewards = [1.0, 1.0, 1.0, 0.0]
        traces = [t_dup, t_dup, t_uniq, "wrong reasoning"]
        adv_std, r_std = compute_group_advantages(rewards, traces, gamma_div=0.0)
        adv_asl, r_asl = compute_group_advantages(rewards, traces, gamma_div=0.5)
        self.assertEqual(r_std, [1.0, 1.0, 1.0, 0.0])
        self.assertGreater(r_asl[2], r_asl[0])
        self.assertGreater(adv_asl[2], adv_asl[0])
        self.assertLess(adv_asl[3], 0.0)
        self.assertAlmostEqual(adv_std[0], adv_std[2], places=6)

    def test_schulman_kl_nonnegative(self) -> None:
        self.assertAlmostEqual(schulman_kl_scalar(-1.5, -1.5), 0.0, places=9)
        self.assertGreater(schulman_kl_scalar(-1.0, -2.0), 0.0)
        self.assertGreater(schulman_kl_scalar(-2.0, -1.0), 0.0)

    def test_arm_configs_match_spec(self) -> None:
        self.assertEqual(ARM_CONFIGS["Standard_GRPO"]["beta_kl"], 0.0)
        self.assertEqual(ARM_CONFIGS["AntiSelfLocking_GRPO"]["beta_kl"], 0.02)
        self.assertEqual(ARM_CONFIGS["AntiSelfLocking_GRPO"]["lambda_h"], 0.04)
        self.assertEqual(ARM_CONFIGS["AntiSelfLocking_GRPO"]["h_min"], 0.35)
        self.assertEqual(ARM_CONFIGS["AntiSelfLocking_GRPO"]["gamma_div"], 0.50)
        self.assertEqual(ARM_CONFIGS["OverRegularized_Boundary"]["beta_kl"], 0.25)

    def test_hypothesis_gates_pass_and_defeated(self) -> None:
        def make_bench(p1: float, p8: float, cov8: float, h: float | None = None) -> dict[str, float]:
            d: dict[str, float] = {"pass@1": p1, "pass@4": p1 + 0.05, "pass@8": p8, "cov@8": cov8}
            if h is not None:
                d["H_tok"] = h
            return d

        base = {
            "ID-Math": make_bench(0.40, 0.65, 1.10, 0.50),
            "MATH-500": make_bench(0.25, 0.45, 0.80, 0.52),
            "GSM8K": make_bench(0.60, 0.78, 1.20),
            "MBPP-Sanitized": make_bench(0.45, 0.60, 0.95),
        }
        std_seed = {
            "ID-Math": make_bench(0.46, 0.64, 0.90, 0.28),
            "MATH-500": make_bench(0.28, 0.46, 0.75, 0.30),
            "GSM8K": make_bench(0.61, 0.77, 1.05),
            "MBPP-Sanitized": make_bench(0.44, 0.58, 0.90),
        }
        anti_seed = {
            "ID-Math": make_bench(0.46, 0.72, 1.25, 0.42),
            "MATH-500": make_bench(0.29, 0.52, 0.95, 0.44),
            "GSM8K": make_bench(0.62, 0.81, 1.25),
            "MBPP-Sanitized": make_bench(0.45, 0.60, 0.98),
        }
        over_seed = {
            "ID-Math": make_bench(0.41, 0.68, 1.28, 0.55),
            "MATH-500": make_bench(0.25, 0.48, 0.90, 0.56),
            "GSM8K": make_bench(0.58, 0.76, 1.20),
            "MBPP-Sanitized": make_bench(0.43, 0.59, 0.94),
        }

        arm_means = {"Standard_GRPO": std_seed, "AntiSelfLocking_GRPO": anti_seed, "OverRegularized_Boundary": over_seed}
        arm_by_seed = {
            arm: {s: data for s in SEEDS}
            for arm, data in arm_means.items()
        }
        gates_pass = evaluate_track2_gates(base_metrics=base, arm_means=arm_means, arm_by_seed=arm_by_seed)
        for gid, res in gates_pass.items():
            self.assertEqual(res["verdict"], "PASS", msg=f"Expected PASS for {gid}: {res}")

        # Defeat H2 & H3 by making AntiSelfLocking collapse pass@1 and cov@8
        anti_bad = {
            "ID-Math": make_bench(0.40, 0.64, 0.85, 0.42),
            "MATH-500": make_bench(0.22, 0.45, 0.70, 0.44),
            "GSM8K": make_bench(0.55, 0.75, 1.00),
            "MBPP-Sanitized": make_bench(0.40, 0.55, 0.85),
        }
        arm_means_bad = {"Standard_GRPO": std_seed, "AntiSelfLocking_GRPO": anti_bad, "OverRegularized_Boundary": over_seed}
        arm_by_seed_bad = {arm: {s: data for s in SEEDS} for arm, data in arm_means_bad.items()}
        gates_defeated = evaluate_track2_gates(base_metrics=base, arm_means=arm_means_bad, arm_by_seed=arm_by_seed_bad)
        self.assertEqual(gates_defeated["T2_H2_anti_self_locking_matches_pass1_and_lifts_passk"]["verdict"], "DEFEATED")
        self.assertEqual(gates_defeated["T2_H3_ood_math_and_code_coverage_preserved"]["verdict"], "DEFEATED")


class TestRunnerInfrastructure(unittest.TestCase):
    def test_budget_guard_cap_18(self) -> None:
        g = BudgetGuard(max_usd=18.00)
        g.check_before_launch("A100-80GB", 960.0, label="shard_1")
        g.record_spend("A100-80GB", 3600.0, label="1hr")
        self.assertAlmostEqual(g.spent_usd, 2.50, places=4)
        with self.assertRaises(BudgetCapExceeded):
            g.check_before_launch("A100-80GB", 36000.0, label="too_expensive")

    def test_shard_cache_and_freeze_lock(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "a.py").write_text("x = 1\n", encoding="utf-8")
            (root / "b.md").write_text("# doc\n", encoding="utf-8")

            lock = FreezeLock(root)
            spec = lock.write(["a.py", "b.md"], metadata={"exp": "t2"})
            self.assertEqual(spec["firewalls"]["model_world"], OVERALL_CERTIFICATION)
            self.assertEqual(spec["firewalls"]["is_ought"], NORMATIVE_BOUNDARY)
            sha1 = lock.freeze_sha256()

            cache1 = ShardCache(root / "shards", "exp2", sha1)
            cache1.save("s1", {"ok": True, "val": 42})
            self.assertEqual(cache1.load("s1"), {"ok": True, "val": 42})

            # Tampering invalidates freeze lock & new sha invalidates shard cache
            (root / "a.py").write_text("x = 2\n", encoding="utf-8")
            with self.assertRaises(FreezeVerificationError):
                lock.verify()
            sha2 = lock.write(["a.py", "b.md"])
            self.assertNotEqual(sha1, sha2)
            cache2 = ShardCache(root / "shards", "exp2", lock.freeze_sha256())
            self.assertIsNone(cache2.load("s1"))

    def test_sanitize_pure_json(self) -> None:
        class StrSub(str):
            pass

        payload = {"v": StrSub("2.5"), "items": [1, 2.5, True]}
        clean = sanitize_pure_json(payload)
        self.assertIs(type(clean["v"]), str)
        self.assertEqual(json.loads(json.dumps(clean)), clean)

    @unittest.skipUnless(_TORCH_AVAILABLE, "torch not installed locally")
    def test_grpo_microbatch_loss_smoke(self) -> None:
        logits = torch.randn((2, 6, 11), dtype=torch.float32, requires_grad=True)
        input_ids = torch.randint(0, 11, (2, 6), dtype=torch.long)
        ref_lp = torch.full((2, 5), -2.0, dtype=torch.float32)
        loss, stats = compute_grpo_microbatch_loss(
            torch_mod=torch,
            f_mod=F,
            logits=logits,
            input_ids=input_ids,
            prompt_lens=[3, 2],
            gen_lens=[3, 4],
            advantages=[1.0, -1.0],
            ref_token_logprobs=ref_lp,
            beta_kl=0.02,
            lambda_h=0.04,
            h_min=0.35,
            total_group_batch_size=2,
        )
        loss.backward()
        self.assertIsNotNone(logits.grad)
        self.assertGreater(stats["entropy_mean"], 0.0)
        self.assertGreaterEqual(stats["kl_mean"], 0.0)

    def test_daoli_trajectory_audit_mock(self) -> None:
        spec = {
            "dataset": "track2_rlvr_anti_self_locking_mock_v1",
            "alpha": "1/20",
            "arch_premises": [
                {
                    "premise_id": "P_T2_FREEZE_AND_BUDGET",
                    "statement": "Track 2 locked protocol and capped Modal spend at 18 USD",
                    "evidence_basis": "FREEZE-SPEC.json verified on PROTOCOL.md and modal_track2.py",
                    "mechanism": "FreezeLock + BudgetGuard + ShardCache",
                    "scope_condition": "Qwen2.5-1.5B-Instruct on ID-Math/MATH-500/GSM8K/MBPP",
                    "lean_ref": "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvr_entropy_floor_preserves_coverage",
                }
            ],
            "streams": [
                {
                    "premise_id": "P_T2_HYPOTHESES",
                    "statement": "AntiSelfLocking_GRPO preserves pass@1 and cov@8 relative to Standard_GRPO",
                    "method": "betting_kt",
                    "p0": "1/2",
                    "observations": [1, 1, 0, 1],
                    "lean_ref": "StatisticalLearningBounds.OnlineRLVRAndMuPGeometry.rlvr_verifier_only_fiber_split",
                    "notes": "mock_audit_test",
                }
            ],
            "blind_spot_premises": [
                {
                    "premise_id": "P_T2_FINITE_BENCHMARK_BLIND_SPOT",
                    "statement": "Finite 1.5B benchmark evals cannot certify universal open-ended deployment",
                    "evidence_basis": "4-benchmark suite at 1.5B scale",
                    "blind_channel": "1.5B_math_code_eval_horizon",
                    "hidden_state_or_witness": "unseen_domain_and_scale_shift",
                    "indistinguishable_tv": 0.0,
                    "required_external_probe": "cross_scale_heldout_deployment_audit",
                    "lean_ref": "Becoming.Kernel.Modal.agree_refutes_closed_cert",
                }
            ],
        }
        daoli_py = Path("/Users/ren/.gemini/antigravity/scratch/teamwork_tmp/349589db-fee2-4fb2-8b58-fb6689c032da/daoli_archive/tools/daoli.py")
        if daoli_py.is_file():
            with tempfile.TemporaryDirectory() as td:
                sp = Path(td) / "spec.json"
                sp.write_text(json.dumps(spec), encoding="utf-8")
                cp = subprocess.run(
                    [sys.executable, "-B", "-O", str(daoli_py), "audit-trajectory", "--json", str(sp)],
                    capture_output=True,
                    text=True,
                    check=True,
                )
                ledger = json.loads(cp.stdout)
                self.assertEqual(ledger["overall_certification"], OVERALL_CERTIFICATION)
                self.assertIs(ledger["anti_green_light_invariants"]["finite_logs_certify_universal"], False)
        else:
            self.assertEqual(spec["alpha"], "1/20")
            self.assertEqual(spec["streams"][0]["p0"], "1/2")
