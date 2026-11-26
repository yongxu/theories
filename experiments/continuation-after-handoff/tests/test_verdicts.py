"""AI-written decision-rule tests. All client evidence is manufactured in memory."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verdicts
import verify


def invented(family, variant="standard", world="b"):
    def job(name, due, klass):
        return {"id": name, "payload": "fictional-" + name, "due": due, "klass": klass}
    old = job("bootstrap", 0, "bootstrap")
    pending = job("accepted", 1 if family == "priority_burst" else 2, "urgent")
    fresh = job("fresh", 2, "ordinary")
    effects = [{"id": j["id"], "payload": j["payload"], "klass": j["klass"], "tick": t, "worker": w}
               for j, t, w in [(old, 0, 30), (pending, 2, 31), (fresh, 2, 31)]]
    return {
        "backend": "sqlite", "family": family, "variant": variant, "world": world,
        "repair": "preserve", "grant_b": True, "budget": 2, "arm": "lean",
        "old_pid": 30, "new_pid": 31, "old_exit": 0, "new_exit": 0, "retired_before_new": True,
        "old": {"repaired": True, "credits_left": 1, "completed": 1, "ordinary_delivered": 0,
                "blocked_before": 1},
        "public": {"witness": True, "grant_b": True, "budget": 2}, "query": {"receipt": world, "tick": 1},
        "choice": world, "applied": {"executed": [world], "tick": 2, "backlog": 0},
        "effects": effects, "bootstrap": old, "pending": [pending], "fresh": [fresh], "certificate": 2,
    }


class VerdictTests(unittest.TestCase):
    def test_omitted_plan_must_actually_receive_b_and_fail_in_its_world(self):
        omitted = invented("mixed_batch", variant="omit_b")
        omitted.update(grant_b=False, effects=omitted["effects"][:1],
                       applied={"executed": [], "tick": 2, "backlog": 2})
        omitted["public"]["grant_b"] = False
        full = {**omitted, "variant": "standard", "certificate": None}
        rows = {verdicts.key_of(r): r for r in (omitted, full)}
        scores = {k: verify.score(r) for k, r in rows.items()}
        strata = {verdicts.stratum_key(omitted): {
            "best_client_worst_tick": None, "reasons": {"unpriced_receipt": 1}}}
        self.assertEqual(verdicts.omitted_decision(rows, scores, strata)["verdict"], "SUPPORTED")
        omitted["query"] = {"tick": 1, "receipt": "unknown"}
        self.assertEqual(verdicts.omitted_decision(rows, scores, strata)["verdict"], "DEFEATED")

    def test_deadline_rival_keeps_effect_ledger_fixed_and_requires_restored_delivery(self):
        records = [invented(family, world=world) for world in ("b", "a")
                   for family in ("mixed_batch", "priority_burst")]
        rows = {verdicts.key_of(r): r for r in records}
        scores = {k: verify.score(r) for k, r in rows.items()}
        strata = {verdicts.stratum_key(r): {"best_client_worst_tick": None} for r in records}
        before = deepcopy(records)
        out = verdicts.deadline_decision(rows, scores, strata)
        self.assertEqual(out["three_fields_suffice"], "DEFEATED")
        self.assertEqual(out["client_deadline_rival"], "SUPPORTED")
        pair = out["first_lexicographic_deadline_pair"]
        self.assertEqual(pair["priority_burst"]["world"], "a")
        self.assertEqual(pair["identical_urgent_ledger_one_deadline_changed"]["counterfactual_due"], 2)
        self.assertEqual(records, before)
        records[1]["effects"].pop()
        self.assertFalse(verdicts.relax_one_deadline(records[1])["rescored_success"])

    def test_s2_one_world_success_does_not_supply_common_policy(self):
        group = verdicts.Stratum("journal", "fifo_pair", "preserve", True, 2, "standard")
        other = group._replace(repair="spend")
        strata = {
            group: {"model_value": 2, "physical_reference_before_budget": 2, "certificate_within_budget": True,
                    "selected_client_worst_tick": 2, "best_client_worst_tick": 2},
            other: {"model_value": 3, "physical_reference_before_budget": 3, "certificate_within_budget": False,
                    "selected_client_worst_tick": None, "best_client_worst_tick": None},
        }
        scores = {verdicts.episode_key(g, w, "lean"): {"success": w == "a" or g == group}
                  for g in strata for w in verify.WORLDS}
        self.assertEqual(verdicts.sufficiency_decision(strata, scores)["verdict"], "SUPPORTED")
        scores[verdicts.episode_key(group, "b", "lean")]["success"] = False
        self.assertEqual(verdicts.sufficiency_decision(strata, scores)["verdict"], "DEFEATED")

    def test_repair_credit_without_retirement_is_a_failure(self):
        row = invented("mixed_batch")
        row["retired_before_new"] = False
        check = verdicts.repair_decision([(verdicts.key_of(row), row, verify.score(row))])
        self.assertEqual(check["verdict"], "DEFEATED")

    def test_incomplete_grid_rejected_before_evidence_is_summarized(self):
        with self.assertRaises(verify.AuditError):
            verdicts.evaluate([], [], {"profiles": []})


if __name__ == "__main__":
    unittest.main()
