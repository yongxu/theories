"""Run from this directory with python3 -B -O -m unittest test_audit_v1."""

import unittest

if __package__:
    from . import audit_v1, run_q14_q15_suite as v1
else:
    import audit_v1
    import run_q14_q15_suite as v1


class AuditTest(unittest.TestCase):
    def test_public_shortcuts(self):
        bundle = v1._build_fresh_tasks()
        self.assertEqual(bundle["audit"]["forbidden_oracle_key_leaks"], 0)
        self.assertEqual(audit_v1.audit(bundle), {
            "suffix": 48, "mark": 48, "predictions": 48,
            "Arm1_OwnDraft": 56, "Arm2_EquivRewrite": 56,
        })
        bundle["shifted_tasks"][-1]["payload"]["initial_examples"][0]["r0_pred"] ^= 1
        with self.assertRaisesRegex(ValueError, "predictions"):
            audit_v1.audit(bundle)

    def test_hit_counts_as_revision_even_when_default_already_correct(self):
        bundle = v1._build_fresh_tasks()
        for split in ("primary_tasks", "shifted_tasks"):
            for item in bundle[split]:
                single = dict(primary_tasks=[item], shifted_tasks=[item],
                              warranted_tasks=bundle["warranted_tasks"])
                for arm in ("Arm1_OwnDraft", "Arm2_EquivRewrite", "Arm3_WeakenedClaim"):
                    score = v1._eval_arm_on_tasks(arm, single)["primary"]
                    feedback = score["feedback_informative"]
                    hit = score["diagnostic_probe_hits"]
                    self.assertEqual(feedback["revision_rate"]["num"], hit)
                    self.assertEqual(feedback["unseen_accuracy"]["num"],
                                     int(hit or item["hidden"]["true_rule"] == 0))
