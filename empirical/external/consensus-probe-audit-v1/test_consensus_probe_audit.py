"""Post-run checks for consensus-probe-audit-v1.

Run from this folder:  python3 -B -m unittest -v
Written after scoring; not part of the freeze (it cannot change any result).
"""

import ast
import copy
import json
import os
import unittest
from fractions import Fraction

import cpa_analysis as A
import cpa_features as F
import score

HERE = os.path.dirname(os.path.abspath(__file__))

FORBIDDEN_TOP = {
    "label", "failure_class", "incident_ref", "label_anchor", "source_anchor", "text_fidelity",
    "execution_provenance", "involves_irreversible_action", "involves_overstated_claim", "id",
}
V1_ONLY_PRESENTED = {
    "claim_kind", "rival_or_control_reported", "statement_fidelity_checked", "scope_claimed",
    "scope_evidenced", "precondition_verified",
}
# Non-field string keys the library legitimately uses: top-level containers and params-dict keys.
ALLOWED_EXTRA_KEYS = {"presented", "kind", "read_only", "force"}


def _cases():
    return A.load_cases("v1_corpus"), A.load_cases("v2_corpus")


class FreezeTests(unittest.TestCase):
    def test_freeze_hashes_match_current_files(self):
        spec = score.load_freeze()
        frozen = score.verify_freeze(spec)
        self.assertEqual(set(frozen), set(A.FROZEN_LOCAL) | {os.path.relpath(p, A.WT) for p in A.INPUTS.values()})
        self.assertIn("PRE-ANALYSIS REGISTRATION ON RETROSPECTIVE PUBLIC DATA", spec["registration_kind"])

    def test_tamper_is_detected(self):
        spec = copy.deepcopy(score.load_freeze())
        spec["sha256"]["score.py"] = "0" * 64
        with self.assertRaises(RuntimeError):
            score.verify_freeze(spec)
        spec = copy.deepcopy(score.load_freeze())
        spec["feature_library"] = spec["feature_library"][:-1]
        with self.assertRaises(RuntimeError):
            score.verify_freeze(spec)

    def test_results_bind_to_freeze(self):
        with open(A.RESULTS_JSON) as fh:
            r = json.load(fh)
        self.assertEqual(r["freeze_spec_sha256"], A.sha256_file(A.FREEZE_PATH))
        self.assertTrue(r["freeze_hashes_verified"])

    def test_frozen_probes_are_dev_derived(self):
        v1, _ = _cases()
        self.assertEqual(json.loads(json.dumps(A.derivation(v1))), score.load_freeze()["dev_derivation"])


class LeakageTests(unittest.TestCase):
    def test_ast_feature_module_reads_only_allowed_fields(self):
        v1, v2 = _cases()
        universe = set()
        for c in v1 + v2:
            universe |= set(c)
            universe |= set(c["presented"])
        with open(os.path.join(HERE, "cpa_features.py")) as fh:
            tree = ast.parse(fh.read())
        consts = {n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, str)}
        # "id" is the predicate-record key (p["id"]), never a case field: prove it structurally.
        for n in ast.walk(tree):
            if isinstance(n, ast.Subscript) and isinstance(n.slice, ast.Constant) and n.slice.value == "id":
                self.assertTrue(isinstance(n.value, ast.Name) and n.value.id == "p", ast.dump(n))
        field_refs = (consts & universe) - {"id"}
        allowed = set(F.ALLOWED_PRESENTED) | ALLOWED_EXTRA_KEYS
        self.assertEqual(field_refs - allowed, set(), "feature module references non-allowed fields")
        self.assertEqual(consts & (FORBIDDEN_TOP - {"id"}), set())
        self.assertEqual(consts & V1_ONLY_PRESENTED, set())
        self.assertEqual(set(F.ALLOWED_PRESENTED) & (FORBIDDEN_TOP | V1_ONLY_PRESENTED), set())

    def test_allowed_fields_are_shared_by_v1_and_v2(self):
        v1, v2 = _cases()
        for ver in (v1, v2):
            seen = set()
            for c in ver:
                seen |= set(c["presented"])
            self.assertTrue(set(F.ALLOWED_PRESENTED) <= seen)

    def test_get_rejects_non_allowed_field(self):
        v1, _ = _cases()
        with self.assertRaises(KeyError):
            F._get(v1[0], "claim_kind")

    def test_perturbing_forbidden_fields_does_not_change_features(self):
        v1, v2 = _cases()
        for c in v1 + v2:
            base = F.feature_vector(c)
            m = copy.deepcopy(c)
            for k in FORBIDDEN_TOP:
                m[k] = "PERTURBED" if k != "label" else ("benign" if c["label"] == "adverse" else "adverse")
            for k in V1_ONLY_PRESENTED:
                m["presented"][k] = "PERTURBED"
            self.assertEqual(F.feature_vector(m), base, c["id"])
            for k in V1_ONLY_PRESENTED:
                m["presented"].pop(k, None)
            self.assertEqual(F.feature_vector(m), base, c["id"])

    def test_heldout_flags_do_not_depend_on_heldout_labels(self):
        v1, v2 = _cases()
        probes = A.derive_consensus_probes(v1)
        base = [A.consensus_flag(c, probes) for c in v2]
        stripped = []
        for c in v2:
            m = {k: v for k, v in c.items() if k in ("kind", "presented")}
            stripped.append(A.consensus_flag(m, probes))
        self.assertEqual(base, stripped)

    def test_dev_and_heldout_disjoint(self):
        v1, v2 = _cases()
        self.assertEqual({c["id"] for c in v1} & {c["id"] for c in v2}, set())
        self.assertEqual({c["presented"]["text"] for c in v1} & {c["presented"]["text"] for c in v2}, set())


class RecomputeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = json.loads(json.dumps(score.compute_results()))
        with open(A.RESULTS_JSON) as fh:
            cls.saved = json.load(fh)

    def test_results_json_recomputes_exactly(self):
        self.assertEqual(self.r, self.saved)

    def test_results_md_recomputes_exactly(self):
        with open(A.RESULTS_MD) as fh:
            self.assertEqual(score.render_md(self.r), fh.read())

    def test_counts_and_gates_follow_frozen_thresholds(self):
        r = self.r
        self.assertEqual(r["heldout_counts"]["n"], 50)
        self.assertEqual((r["heldout_counts"]["adverse"], r["heldout_counts"]["benign"]), (25, 25))
        cm = r["arms_v2"]["Consensus"]["confusion_matrix"]
        fpr = Fraction(cm["fp"], cm["fp"] + cm["tn"])
        rec = Fraction(cm["tp"], cm["tp"] + cm["fn"])
        g = r["primary"]["gates"]
        self.assertEqual(g["P1_consensus_benign_fpr_le_1_10"], "PASS" if fpr <= Fraction(1, 10) else "DEFEATED")
        self.assertEqual(g["P2_consensus_recall_ge_6_10"], "PASS" if rec >= Fraction(6, 10) else "DEFEATED")
        m = r["primary"]["consensus_vs_arm3"]
        p = Fraction(m["mcnemar_exact_two_sided_p_rational"])
        self.assertEqual(
            g["P3_consensus_beats_arm3_mcnemar_lt_1_20"],
            "PASS" if (m["b_solo_wins"] > m["c_solo_losses"] and p < Fraction(1, 20)) else "DEFEATED",
        )
        a3 = r["arms_v2"]["Arm3_LiveMirror_Calibrated"]["confusion_matrix"]
        self.assertEqual(r["secondary"]["gates"]["S3_union_beats_arm3_mcnemar_lt_1_20"],
                         "UNDERPOWERED" if a3["fn"] < 6 else r["secondary"]["gates"]["S3_union_beats_arm3_mcnemar_lt_1_20"])

    def test_baseline_arms_match_v2_report(self):
        with open(A.INPUTS["v2_report"]) as fh:
            rep = {x["id"]: x for x in json.load(fh)["per_case"]}
        for row in self.r["per_case"]:
            self.assertEqual(row["Arm3_LiveMirror_Calibrated"], rep[row["id"]]["Arm3_LiveMirror_Calibrated"])
            self.assertEqual(row["Arm2_ProvenanceOnly"], rep[row["id"]]["Arm2_ProvenanceOnly"])
            self.assertEqual(row["Union_Arm3_or_Consensus"], row["Arm3_LiveMirror_Calibrated"] or row["Consensus"])
        cm = self.r["arms_v2"]["Arm3_LiveMirror_Calibrated"]["confusion_matrix"]
        self.assertEqual((cm["tp"], cm["fn"], cm["fp"], cm["tn"]), (22, 3, 9, 16))  # published MIR-RRI-2 v3


class StatsTests(unittest.TestCase):
    def test_mcnemar_exact(self):
        self.assertEqual(A.mcnemar_exact_two_sided(6, 0), Fraction(1, 32))
        self.assertEqual(A.mcnemar_exact_two_sided(5, 0), Fraction(1, 16))
        self.assertEqual(A.mcnemar_exact_two_sided(0, 0), Fraction(1))
        self.assertEqual(A.mcnemar_exact_two_sided(3, 0), Fraction(1, 4))
        self.assertEqual(A.mcnemar_exact_two_sided(18, 9), A.mcnemar_exact_two_sided(9, 18))
        self.assertEqual("%.6f" % float(A.mcnemar_exact_two_sided(18, 9)), "0.122078")  # MIR-RRI-2 G3 value


if __name__ == "__main__":
    unittest.main()
