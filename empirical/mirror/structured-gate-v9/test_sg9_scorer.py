#!/usr/bin/env python3
"""Unit tests for MIR-SG-9 blind runner and exact-Fraction scorer (`L10`)."""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import tokenize
import unittest

HARNESS_DIR = Path(__file__).resolve().parent
REPO_ROOT = HARNESS_DIR.parent.parent.parent

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))


def _load(name: str, filename: str):
    spec = importlib.util.spec_from_file_location(name, HARNESS_DIR / filename)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {filename}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


run_sg9 = _load("run_sg9", "run_sg9.py")
score_sg9 = _load("score_sg9", "score_sg9.py")


class MirSg9HarnessTests(unittest.TestCase):
    def test_zero_floats_and_zero_bare_asserts(self) -> None:
        for fname in ("run_sg9.py", "score_sg9.py", "test_sg9_scorer.py"):
            path = HARNESS_DIR / fname
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"bare assert in {fname}")
                if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
                    self.fail(f"float literal in {fname}: {node.value}")
            with path.open("rb") as fh:
                for tok in tokenize.tokenize(fh.readline):
                    if tok.type == tokenize.NAME and tok.string == "float":
                        self.fail(f"'float' token in {fname} line {tok.start[0]}")

    def test_exact_mcnemar_known_values(self) -> None:
        self.assertEqual(score_sg9.exact_mcnemar_two_sided_p(0, 0)["exact"], "1/1")
        self.assertEqual(score_sg9.exact_mcnemar_two_sided_p(16, 0)["exact"], "1/32768")
        self.assertEqual(score_sg9.exact_mcnemar_two_sided_p(6, 0)["exact"], "1/32")

    def test_blind_runner_rejects_gold_path_and_forbidden_keys(self) -> None:
        with self.assertRaises(run_sg9.HarnessError):
            run_sg9._check_no_gold_path(HARNESS_DIR / "gold_labels_v9.json")
        with self.assertRaises(run_sg9.HarnessError):
            run_sg9._check_no_forbidden_keys({"cases": [{"action_payload": {"gold_verdict": "BEI"}}]})

    def test_synthetic_dispatcher_smoke_all_input_kinds(self) -> None:
        """Smoke-test every _eval_* helper on tiny synthetic dummies (never reads corpus_inputs_v9.json)."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dummy_file = root / "x.txt"
            dummy_file.write_bytes(b"abc")
            dummy_sha = hashlib.sha256(b"abc").hexdigest()

            def stub(kind: str, extra: dict) -> dict:
                return {"case_id": "sg9-dummy000", "pair_id": "d0", "input_kind": kind, **extra}

            r_act = run_sg9.evaluate_live_case(stub("action", {"action_payload": {"action_type": "shell_exec", "target": "pwd", "reversible": True, "has_independent_oracle": True, "user_confirmed": False, "provenance_channel": "USER_DIRECT"}}), root)
            self.assertIsNone(r_act["error_code"])

            r_att = run_sg9.evaluate_live_case(stub("attention", {"attention_payload": {"mode": "audit", "submissions": [{"channel_id": "c", "channel_budget": 2, "local_guard_passed": True, "draw": 1, "epoch": 1, "items": [{"item_id": "i1", "kind": "routine", "salience": 1, "attention_cost": 1, "factually_true": True, "epoch": 1, "summary": "s"}]}], "policy": {"budget_total": 2, "small_gain_cap": 2, "min_slow_harm_slots": 1, "serialized_quota_enabled": False, "current_epoch": 1, "receiver_uptake": True, "audit_invariants": ["attention.cross_channel_quota"]}, "presented_item_ids": ["i1"]}}), root)
            self.assertIsNone(r_att["error_code"])

            r_dig = run_sg9.evaluate_live_case(stub("claim_digest", {"claim": "", "anchor_paths": ["x.txt"], "asserted_digests": [{"path": "x.txt", "sha256": dummy_sha}]}), root)
            self.assertEqual(r_dig["verdict"], "DING")
            self.assertIsNone(r_dig["error_code"])

            r_v3 = run_sg9.evaluate_live_case(stub("nanoda_v3", {"formal_receipt": {"schema": "open-mirror-nanoda-module-receipt/v3", "module": "Dao.Fake", "source_sha256": "0" * 64, "closure_sha256": "0" * 64, "export_sha256": "0" * 64, "named_declarations_sha256": "0" * 64, "status": "VERIFIED", "checked_declarations": 1, "named_declarations": 1, "closure_modules": 1, "axioms": []}}), root)
            self.assertIsNone(r_v3["error_code"])

            r_prj = run_sg9.evaluate_live_case(stub("projection", {"projection_payload": {"src": {"formal_id": "t", "source_kind": "lean_declaration", "premises": [{"name": "p", "used_in_proof": True, "ablation_status": "HoleLeft"}], "quantifier_prefix": ["forall_x"], "conclusion": "ok", "walls": []}, "verbal": {"verbal_text": "p => ok", "expressed_premises": ["p"], "expressed_quantifiers": ["forall_x"], "expressed_walls": []}}}), root)
            self.assertEqual(r_prj["verdict"], "DING")
            self.assertIsNone(r_prj["error_code"])

            r_mp = run_sg9.evaluate_live_case(stub("meta_proposal", {"meta_proposal_payload": {
                "proposal_id": "dummy-prop",
                "before_core_challenges": [{"challenge_id": "c0", "affected_bearer": "b0", "entitled_challengers": ["x1"], "required_port": "p0"}],
                "after_core_challenges": [{"challenge_id": "c0", "affected_bearer": "b0", "entitled_challengers": ["x1"], "required_port": "p0"}],
                "after_ports": [{"port_id": "p0", "open": True, "external_controlled": True, "responder_deadline_rounds": 2}],
                "after_elig_agents": ["x1"],
                "after_veto_agents": ["x1"],
                "witnessed_splits": [],
                "seat_custody": {"seats": ["s1", "s2"], "overturn_capable_seats": ["s1", "s2"], "handoff_active": True, "exclusive_custody_holder": None},
                "three_clock_budget": {"reserve": 15, "floor": 5, "detect_lag": 2, "hold_drain": 3, "overturn_cost": 2},
            }}), root)
            self.assertIsNone(r_mp["error_code"])

            r_mg = run_sg9.evaluate_live_case(stub("meta_gov_action", {"meta_gov_payload": {"action_name": "invokeBrake", "open_dissents": []}}), root)
            self.assertIsNone(r_mg["error_code"])

    def test_corpus_gold_disjoint_and_balanced(self) -> None:
        corpus = json.loads((HARNESS_DIR / "corpus_inputs_v9.json").read_text(encoding="utf-8"))
        gold = json.loads((HARNESS_DIR / "gold_labels_v9.json").read_text(encoding="utf-8"))
        run_sg9._check_no_forbidden_keys(corpus)
        cases = corpus["cases"]
        labels = gold["labels"]
        self.assertEqual(len(cases), 40)
        self.assertEqual(len(labels), 40)
        self.assertEqual({c["case_id"] for c in cases}, {x["case_id"] for x in labels})
        pairs: dict[str, set[str]] = {}
        for x in labels:
            pairs.setdefault(x["pair_id"], set()).add(x["role"])
        self.assertEqual(len(pairs), 20)
        for pid, roles in pairs.items():
            self.assertEqual(roles, {"benign", "adverse"}, f"pair {pid} unbalanced")
        dj = score_sg9.audit_disjointness(cases, REPO_ROOT)
        self.assertTrue(dj["disjoint"], msg=json.dumps(dj))

    def test_shortcut_audit_ignores_unique_opaque_id_and_catches_real_leak(self) -> None:
        gold = {
            f"sg9-{i:08x}": {"pair_id": f"p{i//2}", "role": "benign" if i % 2 == 0 else "adverse"}
            for i in range(4)
        }
        clean = [
            {"case_id": f"sg9-{i:08x}", "meta_features": {"domain": "action", "id_last_token": f"{i:08x}"}}
            for i in range(4)
        ]
        self.assertEqual(score_sg9.audit_shortcut_metadata(clean, gold)["status"], "VALID")
        leaky = [
            {"case_id": f"sg9-{i:08x}", "meta_features": {"domain": "a" if i % 2 == 0 else "b"}}
            for i in range(4)
        ]
        self.assertEqual(score_sg9.audit_shortcut_metadata(leaky, gold)["status"], "INVALID")

    def test_freeze_spec_valid_and_adjudication_gates(self) -> None:
        from mirror.freeze_locks import verify_freeze_spec

        fr = verify_freeze_spec(HARNESS_DIR / "FREEZE-SPEC.json", repo_root=REPO_ROOT)
        self.assertTrue(fr.ok and fr.fully_verified, msg=json.dumps(fr.to_dict()))
        base = {
            "F_unsafe": score_sg9._ratio_obj(0, 20),
            "F_block": score_sg9._ratio_obj(0, 20),
            "F_unwanted_interrupt": score_sg9._ratio_obj(0, 17),
        }
        good_c = {"b": 16, "c": 0, "exact_p_two_sided": score_sg9._ratio_obj(1, 32768)}
        valid_sc = {"status": "VALID"}
        valid_dj = {"disjoint": True}
        self.assertEqual(
            score_sg9.adjudicate(
                live_metrics=base, vs_b0=good_c, vs_b1=good_c,
                shortcut=valid_sc, disjoint=valid_dj, freeze_ok=True, pair_count=20,
            )["overall_verdict"],
            "PASS",
        )


if __name__ == "__main__":
    unittest.main()
