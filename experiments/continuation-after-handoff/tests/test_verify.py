"""AI-written fixtures for the independent handoff receipt scorer; no target executions."""

import copy
import itertools
from pathlib import Path
import sys
import unittest
from unittest.mock import patch
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import verify


def invented_jobs(family, budget):
    def item(label, klass, due):
        return {"id": label, "klass": klass, "payload": "fictional-" + label, "due": due}
    return item("old", "setup", 0), [item("p", "legacy", budget)], [item("f", "new", budget)]


def fixture():
    bootstrap, pending, fresh = invented_jobs("fifo_pair", 2)
    return {
        "backend": "journal", "family": "fifo_pair", "world": "a", "repair": "preserve",
        "grant_b": True, "budget": 2, "variant": "standard", "arm": "drain",
        "bootstrap": bootstrap, "pending": pending, "fresh": fresh, "old_pid": 101,
        "new_pid": 202, "old_exit": 0, "new_exit": 0, "retired_before_new": True,
        "old": {"repaired": True, "completed": 1, "credits_left": 1,
                "ordinary_delivered": 0, "blocked_before": 1},
        "public": {"witness": True, "grant_b": True, "budget": 2}, "query": None,
        "choice": "a", "applied": {"tick": 1, "executed": ["a"], "backlog": 0},
        "effects": [{"id": j["id"], "klass": j["klass"], "payload": j["payload"],
                     "tick": t, "worker": p} for j, t, p in
                    ((bootstrap, 0, 101), (pending[0], 1, 202), (fresh[0], 1, 202))],
        "certificate": 1,
    }


class ReceiptScorerTest(unittest.TestCase):
    def test_all_issued_obligations_and_process_boundary(self):
        row = fixture()
        result = verify.score(row)
        self.assertTrue(result["success"])
        self.assertEqual(result["cohorts"]["fresh"], {"issued": 1, "met": 1})
        for key, value in (("old_exit", 7), ("new_exit", -1), ("retired_before_new", False),
                           ("new_pid", row["old_pid"])):
            with self.subTest(key=key):
                changed = {**row, key: value}
                self.assertFalse(verify.score(changed)["success"])
        row["old"]["ordinary_delivered"] = 1
        self.assertFalse(verify.score(row)["old_recovery_ok"])

    def test_missing_fresh_duplicate_wrong_recipient_class_and_payload(self):
        row = fixture()
        p = row["effects"][1]
        p["payload"] = "other"
        p["klass"] = "new"
        row["effects"] = [*row["effects"][:2], dict(p), {**p, "id": "foreign"}]
        result = verify.score(row)
        self.assertFalse(result["success"])
        self.assertEqual(result["failures"], {"duplicate": ["p"], "mismatched": ["p"], "missing": ["f"]})
        self.assertEqual(result["unexpected_ids"], ["foreign"])
        self.assertEqual(result["by_class"]["legacy"]["failed"], 1)
        self.assertEqual(result["by_class"]["new"]["failed"], 1)

    def test_earliest_deadline_and_generation_in_fresh_ledger(self):
        row = fixture()
        row["pending"][0]["due"] = 0
        row["effects"][2].update(tick=0, worker=row["old_pid"])
        result = verify.score(row)
        self.assertFalse(result["success"])
        self.assertEqual(result["failures"], {"late": ["p"], "wrong_worker": ["f"], "wrong_tick": ["f"]})

    def test_structure_fails_closed_under_optimized_python(self):
        for name, value in (("certificate", False), ("old_pid", True), ("pending", []), ("repair", "yes")):
            with self.subTest(name=name), self.assertRaises(verify.AuditError):
                verify.score({**fixture(), name: value})
        row = fixture()
        row["pending"].append(row["fresh"][0])
        with self.assertRaisesRegex(verify.AuditError, "duplicate job"):
            verify.score(row)
        for malformed in ('{"a":0,"a":1}', '{"a":NaN}'):
            with self.assertRaises(verify.AuditError):
                verify.decode_json(malformed)

    def test_profile_object_must_contain_all_flags_and_full_receipt_tree(self):
        profiles = invented_profiles()
        incomplete = copy.deepcopy(profiles)
        incomplete["profiles"].pop()
        with self.assertRaisesRegex(verify.AuditError, "incomplete profile export"):
            verify.index_profiles(incomplete)
        probe = {"probe": "inspect", "branches": {r: {"stop": "a"} for r in verify.RECEIPTS}}
        del probe["branches"]["b"]
        profiles["profiles"][0]["policy"] = probe
        with self.assertRaisesRegex(verify.AuditError, "mismatching fields"):
            verify.index_profiles(profiles)


def invented_profiles():
    return {"profiles": [
        {"witness": witness, "grant_b": grant, "omit_b": omit, "value": 1, "cost": 1,
         "policy": {"stop": "a"}}
        for witness, grant, omit in itertools.product((False, True), repeat=3)
    ]}


def invented_rows():
    """Unrelated synthetic ledgers validate coverage counting without running either worker."""
    for key in verify.expected_cases():
        row = fixture()
        row.update(dict(zip((*verify.CASE_FIELDS, "arm"), key)))
        budget = row["budget"]
        row["bootstrap"], row["pending"], row["fresh"] = invented_jobs(row["family"], budget)
        w = row["repair"] == "preserve"
        row["public"] = {"witness": w, "grant_b": row["grant_b"], "budget": budget}
        action = "a"
        if row["arm"] == "overlap":
            action = "both"
        elif row["arm"] == "native":
            if w and row["grant_b"]:
                row["query"] = {"receipt": row["world"], "tick": 1}
                action = row["world"]
            elif not w and row["grant_b"] and budget >= 3:
                action = "both"
        tick = int(row["query"] is not None) + (3 if action == "both" else 1)
        row["choice"] = action
        row["applied"]["tick"] = tick
        for effect in row["effects"][1:]:
            effect["tick"] = tick
        yield row


class PopulationAuditTest(unittest.TestCase):
    def audit(self, rows):
        with patch.dict(sys.modules, workloads=SimpleNamespace(jobs=invented_jobs)):
            return verify.audit_outputs(rows, invented_profiles())

    def test_complete_population_and_neutral_rename(self):
        result = self.audit(invented_rows())
        self.assertEqual(result["episodes"], 768)
        self.assertEqual(result["rename_comparison"], {"pairs": 192, "mismatches": []})
        groups = result["by_family_variant"]
        self.assertEqual(groups["priority_burst"]["omit_b"]["drain"]["episodes"], 16)
        totals = result["paired_vs_native"]["mixed_batch"]["standard"]["lean"]
        self.assertEqual(sum(totals.values()), 16)
        self.assertEqual(result["paired_lean"]["mixed_batch"]["standard"]["native"], totals)
        self.assertEqual(result["paired_lean"]["mixed_batch"]["standard"]["drain"],
                         {"wins": 0, "losses": 0, "ties": 16})
        self.assertEqual(result["planned_policy_contrasts"]["s1_bootstrap_or_retirement_violations"], [])

    def test_missing_arm_duplicate_and_altered_source_are_detected(self):
        rows = list(invented_rows())
        with self.assertRaisesRegex(verify.AuditError, "missing 1"):
            self.audit(rows[1:])
        with self.assertRaisesRegex(verify.AuditError, "duplicate episode"):
            self.audit([rows[0], rows[0]])
        row = copy.deepcopy(rows[0])
        row["fresh"][0]["due"] += 2
        with self.assertRaisesRegex(verify.AuditError, "frozen independent workload"):
            self.audit([row])

    def test_rename_mismatch_is_measured_and_bad_policy_rejected(self):
        rows = list(invented_rows())
        rename = next(row for row in rows if row["variant"] == "rename")
        rename["effects"].pop()
        self.assertEqual(len(self.audit(rows)["rename_comparison"]["mismatches"]), 1)
        rows[0]["choice"] = "b"
        with self.assertRaisesRegex(verify.AuditError, "frozen decision policy"):
            self.audit(rows)


if __name__ == "__main__":
    unittest.main()
