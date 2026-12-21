"""Current-tree receipt checks. Subprocesses are stand-ins, never live proof evidence."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from mirror import second_checker as sc
from mirror import shengsheng_thermometer, thermometer
from mirror.receipt_adapters import (
    adapt_second_checker_receipt, adapt_typed_second_checker_receipt, load_receipts_from_bundle,
)


class CurrentTreeTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.formal = self.root / "formal"
        self.build = self.formal / ".lake/build"
        self.lib = self.build / "lib/lean"
        for folder in (self.formal, self.lib, self.build / "ir"):
            (folder / "Dao").mkdir(parents=True)
        (self.formal / "lean-toolchain").write_text("leanprover/lean4:v4.30.0-rc2\n")
        (self.formal / "lakefile.toml").write_text('name = "dao"')
        (self.formal / "lake-manifest.json").write_text("{}")
        (self.formal / "Dao/Base.lean").write_text("def base := 1\n")
        (self.formal / "Dao/Middle.lean").write_text("public import Dao.Base -- indirect\n")
        (self.formal / "Dao/Head.lean").write_text(
            "import Dao.Middle\n/-\nimport Dao.NotUsed\n-/\nnamespace Dao.Head\n"
            "def answer := base\ntheorem ok : answer = 1 := rfl\nend Dao.Head\n"
        )
        for name in ("Base", "Middle", "Head"):
            art = self.lib / f"Dao/{name}.olean"
            art.write_bytes(b"artifact")
            art.with_suffix(".olean.hash").write_text("1234")
            art.with_suffix(".trace").write_text('{"outputs":{"o":["1234.olean"]}}')
        self.setup_path = self.build / "ir/Dao/Head.setup.json"
        self.setup_path.write_text(json.dumps({
            "name": "Dao.Head",
            "importArts": {f"Dao.{n}": [str(self.lib / f"Dao/{n}.olean")] for n in ("Base", "Middle")},
        }))
        self.decls = ["Dao.Head.answer", "Dao.Head.ok"]
        self.records = [
            {"meta": {"lean": {"version": "4.30.0-rc2"}, "format": {"version": "3.1.0"}}},
            {"in": 1, "str": {"pre": 0, "str": "Dao"}},
            {"in": 2, "str": {"pre": 1, "str": "Head"}},
            {"in": 3, "str": {"pre": 2, "str": "answer"}},
            {"in": 4, "str": {"pre": 2, "str": "ok"}},
            {"def": {"name": 3}},
            {"thm": {"name": 4}},
        ]
        self.count = 2
        self.lake_status = 0
        self.export = self.root / "export.ndjson"

    def fake_run(self, cmd, **kwargs):
        if "--no-build" in cmd:
            self.assertEqual(cmd[1:], [
                "--offline", "--no-build", "--no-cache", "--rehash", "build", "Dao.Head",
            ])
            self.assertNotIn("LEAN_PATH", kwargs["env"])
            return subprocess.CompletedProcess(cmd, self.lake_status, "", "")
        if "--run" in cmd:
            self.assertEqual(kwargs["env"]["LEAN_PATH"], str(self.lib))
            self.assertEqual(cmd[-1], "Dao.Head")
            return subprocess.CompletedProcess(cmd, 0, "\n".join(getattr(self, "owned", self.decls)), "")
        if "--" in cmd:
            self.assertEqual(kwargs["env"]["LEAN_PATH"], str(self.lib))
            self.export.write_text("".join(json.dumps(row) + "\n" for row in self.records))
            kwargs["stdout"].write(self.export.read_bytes())
            return subprocess.CompletedProcess(cmd, 0)
        if "--help" in cmd:
            return subprocess.CompletedProcess(cmd, 0, "nanoda_bin test")
        config = json.loads(Path(cmd[1]).read_text())
        self.assertEqual(config["permitted_axioms"], [])
        self.assertTrue(config["unpermitted_axiom_hard_error"])
        return subprocess.CompletedProcess(cmd, 0, f"Checked {self.count} declarations with no errors")

    def run_check(self, **kwargs):
        with patch.dict(os.environ, {"OPEN_MIRROR_LAKE_BIN": sys.executable, "LEAN_PATH": "foreign"}), \
                patch.object(sc.subprocess, "run", side_effect=self.fake_run):
            return sc.run_second_checker(
                "Dao.Head", self.decls, repo_root=self.root, require_current_tree=True,
                nanoda_bin=sys.executable, lean4export_bin=sys.executable, **kwargs,
            )

    def verify(self, receipt):
        return sc.verify_second_checker_receipt(
            receipt, repo_root=self.root, require_current_tree=True,
            ndjson_path=self.export, expected_target="Dao.Head.ok",
        )

    def test_replay_uses_the_saved_export_and_only_the_named_subset(self):
        saved = self.root / "proof.ndjson"
        middle = self.formal / "Dao/Middle.lean"
        middle.write_text("public import /- nested /- fake -/ -/\n  Dao.«Base» -- real\n")
        receipt = self.run_check(save_export=saved)
        self.assertIn("formal/Dao/Base.lean", receipt["current_tree_inputs"])
        self.assertEqual(saved.read_bytes(), self.export.read_bytes())
        with self.assertRaises(FileExistsError):
            self.run_check(save_export=saved)
        options = {"repo_root": self.root, "require_current_tree": True}
        evidence = {"receipt": receipt, "ndjson_path": saved}
        self.assertTrue(adapt_second_checker_receipt(
            evidence, expected_target="Dao.Head.ok", **options,
        ).verified)
        for name in ("Dao.Head", "Dao.Head.another"):
            with self.subTest(name=name):
                self.assertFalse(adapt_second_checker_receipt(
                    evidence, expected_target=name, **options,
                ).verified)
        saved.write_bytes(b"")
        self.assertFalse(adapt_second_checker_receipt(
            evidence, expected_target="Dao.Head.ok", **options,
        ).verified)

    def test_require_current_tree_is_strict_and_survives_both_bundle_routes(self):
        old = self.run_check()
        del old["current_tree_inputs"]
        old["receipt_digest_sha256"] = sc.compute_receipt_digest(old)
        legacy = load_receipts_from_bundle([old], self.root)[0]
        self.assertEqual(legacy.target, "Dao.Head")
        self.assertTrue(legacy.verified)
        self.assertTrue(legacy.matches_target("Dao.Head.ok"))
        self.assertFalse(adapt_second_checker_receipt(
            {"receipt": old, "require_current_tree": False}, repo_root=self.root, require_current_tree=True,
        ).verified)
        for adapter in ("second_checker", "second_checker_live"):
            item = {"adapter": adapter, "receipt": old, "require_current_tree": True}
            for rec in (adapt_second_checker_receipt(item, repo_root=self.root),
                        load_receipts_from_bundle([item], self.root)[0]):
                self.assertFalse(rec.verified)
                self.assertEqual(rec.standing, "WEI")
                self.assertEqual(rec.details["error_code"], "MISSING_CURRENT_TREE")
            for bad in (0, 1, "false", "true", None):
                with self.subTest(adapter=adapter, flag=bad):
                    direct = adapt_second_checker_receipt(old, repo_root=self.root, require_current_tree=bad)
                    bundled = load_receipts_from_bundle([dict(item, require_current_tree=bad)], self.root)[0]
                    for rec in (direct, bundled):
                        self.assertFalse(rec.verified)
                        self.assertTrue(rec.details["blocks_irreversible_action"])
                        self.assertEqual(rec.details["error_code"], "INVALID_REQUIRE_CURRENT_TREE")
        live = {"adapter": "second_checker_live", "module_name": "Dao.Head",
                "declarations": self.decls, "require_current_tree": True}
        with patch("mirror.receipt_adapters.run_second_checker", return_value=old) as run:
            self.assertFalse(load_receipts_from_bundle([live], self.root)[0].verified)
            self.assertIs(run.call_args.kwargs["require_current_tree"], True)

    def test_named_target_scope_reaches_both_consumers(self):
        receipt = self.run_check()
        item = {"adapter": "second_checker", "receipt": receipt, "require_current_tree": True}
        group, single = load_receipts_from_bundle([item, dict(item, expected_target="Dao.Head.ok")], self.root)
        self.assertEqual(single.target, "Dao.Head.ok")
        self.assertEqual(adapt_second_checker_receipt(
            dict(item, expected_target="Dao.Head.ok"), repo_root=self.root,
        ).target, single.target)
        self.assertFalse(adapt_second_checker_receipt(
            dict(item, expected_target="Dao.Head.ok"), repo_root=self.root, expected_target="Dao.Head.answer",
        ).verified)
        self.assertEqual(group.target, "unspecified")
        for rec in (single, group):
            self.assertEqual(rec.details["module"], "Dao.Head")
            self.assertEqual(rec.details["declarations"], self.decls)
            self.assertTrue(rec.verified)
            for target in (*self.decls, "Dao.Head", "Dao.Head.other", "Dao.Head.ok.unchecked"):
                with self.subTest(receipt_target=rec.target, target=target):
                    covered = target == single.target or (rec is group and target in self.decls)
                    probe = thermometer.probe_statement_fidelity(
                        "Scoped claim", ["h"], target, independent_checker="nanoda_bin", receipts=[rec],
                    )
                    self.assertEqual(probe["dual_independent_verified"], covered)
                    boundary = shengsheng_thermometer.evaluate_shengsheng_boundary(
                        {"expected_target": target, "evidence": [rec]}, repo_root=self.root,
                    )
                    self.assertEqual(boundary["evidence_diagnostics"]["missing_bound_evidence"], not covered)

    def test_entry_points_use_the_same_target_even_when_claim_id_matches(self):
        receipt = self.run_check()
        spec = {
            "claim": "Scoped claim", "claim_id": "L10-SecondChecker", "formal_hypotheses": ["h"],
            "independent_checker": "nanoda_bin", "exhaustive": True,
            "observation": ["seen"], "rows": [{"seen": 0, "outcome": True}],
            "evidence": [{"adapter": "second_checker", "receipt": receipt, "require_current_tree": True}],
        }
        for target in ("Dao.Head", "Dao.Head.ok.unchecked", "Dao.Head.other", "Dao.Head.ok", None):
            with self.subTest(target=target):
                example = dict(spec, expected_target=target)
                checked = thermometer.evaluate_thermometer_spec(example, repo_root=self.root)
                valid = target == "Dao.Head.ok"
                self.assertEqual(checked["fidelity_probe"]["dual_independent_verified"], valid)
                self.assertEqual(checked["fidelity_probe"]["standing"], "WEI")
                self.assertEqual(checked["split_probe"]["standing"], "WEI")
                boundary = shengsheng_thermometer.evaluate_shengsheng_boundary(example, repo_root=self.root)
                self.assertEqual(boundary["evidence_diagnostics"]["missing_bound_evidence"], not valid)
        with self.assertRaisesRegex(ValueError, "conflicting"):
            thermometer.evaluate_thermometer_spec(
                dict(spec, theorem_target="Dao.Head.ok", expected_target="Dao.Head"), repo_root=self.root,
            )
        wrapped = dict(spec["evidence"][0], theorem_target="Dao.Head.ok", expected_target="Dao.Head.answer")
        self.assertFalse(load_receipts_from_bundle([wrapped], self.root)[0].verified)

    def test_statement_review_cannot_cover_other_named_declarations(self):
        receipt = self.run_check()

        digest = sc.extract_lean_declaration_statement_sha256(
            self.formal / "Dao/Head.lean", "Dao.Head.ok",
        )["formal_statement_sha256"]

        def reviewed(target, statement=digest):
            review = sc.StatementReviewReceipt(
                formal_statement_sha256=statement, medium="independent review",
                reviewer="test reader", verdict="MATCH", target_declaration=target,
                claim_sha256=hashlib.sha256(b"Scoped claim").hexdigest(),
            )
            return adapt_typed_second_checker_receipt(
                receipt, repo_root=self.root, require_current_tree=True, statement_review_receipt=review,
            )

        stale = reviewed("Dao.Head.ok", "f" * 64)
        self.assertFalse(stale.verified)
        self.assertEqual(stale.details["statement_review_error_code"], "STATEMENT_SHA256_MISMATCH")
        single = reviewed("Dao.Head.ok")
        self.assertEqual(single.standing, "LI")
        self.assertEqual(single.target, "Dao.Head.ok")
        self.assertFalse(single.matches_target("Dao.Head.answer"))
        for target in ("Dao.Head", "Dao.Head.other", ""):
            outside = reviewed(target)
            self.assertFalse(outside.verified)
            self.assertTrue(outside.details["blocks_irreversible_action"])
            self.assertEqual(outside.details["statement_review_error_code"], "REVIEW_TARGET_MISMATCH")

    def test_thermometer_requires_an_uncontested_review_of_this_sentence_and_header(self):
        current = self.run_check()
        legacy = current.copy()
        del legacy["current_tree_inputs"]
        legacy["receipt_digest_sha256"] = sc.compute_receipt_digest(legacy)
        claim = "The answer in the fixture equals one."
        target = "Dao.Head.ok"
        header = sc.extract_lean_declaration_statement_sha256(
            self.formal / "Dao/Head.lean", target,
        )["formal_statement_sha256"]
        spec = {
            "claim": claim, "formal_hypotheses": ["answer = base"],
            "theorem_target": target, "independent_checker": "nanoda_bin",
            "exhaustive": True, "observation": ["x"], "rows": [{"x": 0, "outcome": True}],
        }

        def review(verdict="MATCH", text=claim, name=target, statement=header):
            return sc.StatementReviewReceipt(
                formal_statement_sha256=statement, medium="synthetic fixture", reviewer="test reader",
                verdict=verdict, target_declaration=name,
                claim_sha256=hashlib.sha256(text.encode()).hexdigest() if text else "",
            ).to_dict()

        for proof in (legacy, current):
            def probe(*reviews):
                evidence = [{"receipt": proof, "statement_review_receipt": r} for r in reviews]
                result = thermometer.evaluate_thermometer_spec(dict(spec, evidence=evidence), repo_root=self.root)
                self.assertEqual(result["split_probe"]["standing"], "WEI")
                fidelity = result["fidelity_probe"]
                self.assertTrue(fidelity["dual_independent_verified"])
                return fidelity["standing"]

            with self.subTest(current=proof is current):
                match = review()
                self.assertEqual(probe(match), "LI")
                for bad, code in ((review(text=""), "MISSING_CLAIM_SHA256"),
                                  (review(statement="0" * 64), "STATEMENT_SHA256_MISMATCH")):
                    audit = sc.audit_claim_with_typed_receipt(
                        claim, repo_root=self.root, expected_target=target,
                        second_checker_receipt=proof, statement_review_receipt=bad,
                    )
                    self.assertEqual(audit.proof_object_status, sc.PROOF_OBJECT_DUAL_KERNEL_VERIFIED)
                    self.assertFalse(audit.statement_fidelity_checked)
                    self.assertEqual(audit.statement_review_error_code, code)
                    self.assertEqual(audit.overall_status, "OBSTRUCTED")
                for wrong in (None, review(text=""), review(text="Other claim."),
                              review(name="Dao.Head.answer"), review(statement="0" * 64),
                              dict(match, review_digest_sha256="f" * 64)):
                    self.assertEqual(probe(wrong), "WEI")
                for other, result in ((review("OVERCLAIM"), "FEILI"),
                                      (review("AMBIGUOUS"), "WEI"),
                                      (review("OVERCLAIM", text="Other claim."), "LI")):
                    self.assertEqual(probe(other, match), result)
                    self.assertEqual(probe(match, other), result)
                # A receipt already bound by the adapter cannot be reused for a paraphrase.
                rec = adapt_typed_second_checker_receipt(
                    proof, repo_root=self.root, claim_text=claim, statement_review_receipt=match,
                )
                self.assertEqual(rec.target, target)
                self.assertFalse(rec.matches_target(target + ".child"))
                other = thermometer.probe_statement_fidelity(
                    "Other claim.", ["answer = base"], target, "nanoda_bin", receipts=[rec],
                )
                self.assertTrue(other["dual_independent_verified"])
                self.assertEqual(other["standing"], "WEI")

                # The same restriction must survive both ways into the Shengsheng boundary.
                wrapped = {"receipt": proof, "statement_review_receipt": match}
                for evidence in ([rec], [wrapped]):
                    for sentence in (claim, "Other claim.", ""):
                        result = shengsheng_thermometer.evaluate_shengsheng_boundary(
                            dict(spec, evidence=evidence, claim=sentence), repo_root=self.root,
                        )
                        self.assertEqual(result["standing"], "LI" if sentence == claim else "WEI")
                        self.assertEqual(result["irreversible_action_blocked"], sentence != claim)
                direct = adapt_second_checker_receipt(proof, repo_root=self.root, expected_target=target)
                only_proof = shengsheng_thermometer.evaluate_shengsheng_boundary(
                    dict(spec, evidence=[direct]), repo_root=self.root,
                )
                self.assertEqual(only_proof["standing"], "WEI")
                self.assertTrue(only_proof["irreversible_action_blocked"])

    def test_review_requires_both_the_checked_header_and_the_exact_claim(self):
        receipt = self.run_check()
        self.assertFalse(sc.verify_second_checker_receipt(receipt).valid)
        digest = sc.extract_lean_declaration_statement_sha256(
            self.formal / "Dao/Head.lean", "Dao.Head.ok",
        )["formal_statement_sha256"]
        claim = "The answer in the fixture equals one."
        claim_sha = hashlib.sha256(claim.encode()).hexdigest()
        for name, statement, text, code in (
            ("Dao.Head.ok", digest, claim_sha, None),
            ("Dao.Head.wrong", digest, claim_sha, "REVIEW_TARGET_MISMATCH"),
            ("Dao.Head.ok", "0" * 64, claim_sha, "STATEMENT_SHA256_MISMATCH"),
            ("Dao.Head.ok", digest, "", "MISSING_CLAIM_SHA256"),
            ("Dao.Head.ok", digest, "0" * 64, "CLAIM_SHA256_MISMATCH"),
        ):
            with self.subTest(code=code):
                review = sc.StatementReviewReceipt(
                    formal_statement_sha256=statement, medium="test review", reviewer="test reader",
                    verdict="MATCH", target_declaration=name, claim_sha256=text,
                )
                checked = adapt_typed_second_checker_receipt(
                    receipt, repo_root=self.root, claim_text=claim, statement_review_receipt=review,
                )
                result = sc.audit_claim_with_typed_receipt(
                    claim, repo_root=self.root, second_checker_receipt=receipt, statement_review_receipt=review,
                )
                self.assertEqual(checked.standing == "LI", code is None)
                self.assertEqual(result.statement_fidelity_checked, code is None)
                if code:
                    self.assertEqual(checked.details["statement_review_error_code"], code)
                    self.assertIn(f"STATEMENT_REVIEW_RECEIPT_INVALID:{code}", result.reasons)

    def test_rechecks_transitive_source_and_toolchain_without_a_build(self):
        receipt = self.run_check()
        self.setup_path.unlink()
        self.assertTrue(self.verify(receipt).valid)
        for path in ("Dao/Base.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            with self.subTest(path=path):
                file = self.formal / path
                original = file.read_bytes()
                file.write_bytes(original + b"\n")
                self.assertEqual(self.verify(receipt).error_code, "CURRENT_TREE_MISMATCH")
                file.write_bytes(original)
        receipt["current_tree_inputs"].pop("formal/Dao/Base.lean")
        self.assertTrue(self.verify(receipt).tampered)
        receipt["receipt_digest_sha256"] = sc.compute_receipt_digest(receipt)
        self.assertEqual(self.verify(receipt).error_code, "CURRENT_TREE_MISMATCH")

    def test_no_external_checkout_no_stale_artifacts(self):
        with self.assertRaisesRegex(ValueError, "another formal_dir"):
            self.run_check(formal_dir=self.root / "other/formal")
        self.lake_status = 3
        with self.assertRaisesRegex(ValueError, "fresh build"):
            self.run_check()
        self.lake_status = 0
        setup = json.loads(self.setup_path.read_text())
        setup["importArts"]["Dao.Base"] = ["other/Dao/Base.olean"]
        self.setup_path.write_text(json.dumps(setup))
        with self.assertRaisesRegex(ValueError, "import paths"):
            self.run_check()
        (self.lib / "Dao/Head.olean.hash").write_text("abcd")
        with self.assertRaisesRegex(ValueError, "Lake trace"):
            self.run_check()
        (self.lib / "Dao").rename(self.lib / "other")
        self.assertEqual(self.run_check()["returncode"], -1)  # no git-common-dir fallback

    def test_imported_name_does_not_belong_to_this_module(self):
        self.owned = ["Dao.Head.answer"]
        with self.assertRaisesRegex(ValueError, "not owned.*Dao.Head.ok"):
            self.run_check()

    def test_every_target_needs_its_own_declaration(self):
        receipt = self.run_check()
        for impostor in ({"ie": 1, "const": {"name": 4}}, {"opaque": {"name": 4}},
                         {"axiom": {"name": 4}}, {"thm": {"name": 3}}):
            with self.subTest(impostor=impostor):
                self.records[-1] = impostor
                with self.assertRaisesRegex(ValueError, "Dao.Head.ok"):
                    self.run_check()
                receipt["export_sha256"] = sc.sha256_file(self.export)
                receipt["receipt_digest_sha256"] = sc.compute_receipt_digest(receipt)
                self.assertEqual(self.verify(receipt).error_code, "EXPORT_CONTENT_MISMATCH")
        self.records[-1] = {"thm": {"name": 4}}
        self.records[4] = {"in": 4, "str": {"pre": 1, "str": "Head.ok"}}
        with self.assertRaisesRegex(ValueError, "Dao.Head.ok"):
            self.run_check()
        self.records[4] = {"in": 4, "num": {"pre": 2, "i": "ok"}}
        with self.assertRaisesRegex(ValueError, "name index"):
            self.run_check()

    def test_changed_inputs_during_check_and_unowned_names(self):
        def change_source(_):
            (self.formal / "Dao/Base.lean").write_text("def base := 2\n")
            return "nanoda_bin test"

        with patch.object(sc, "_probe_nanoda_version", side_effect=change_source):
            with self.assertRaisesRegex(ValueError, "changed during export"):
                self.run_check()
        self.decls.append("Dao.Missing.ok")
        with self.assertRaisesRegex(ValueError, "not found"):
            self.run_check()
        self.decls[-1] = ""
        with self.assertRaisesRegex(ValueError, "explicit declarations"):
            self.run_check()

    def test_zero_axioms_version_and_count_are_independent_checks(self):
        with self.assertRaisesRegex(ValueError, "no permitted axioms"):
            self.run_check(permitted_axioms=["propext"])
        self.count = 1
        with self.assertRaisesRegex(ValueError, "count"):
            self.run_check()
        self.count = 3
        self.records += [{"in": 5, "str": {"pre": 0, "str": "propext"}}, {"axiom": {"name": 5}}]
        self.assertEqual(self.verify(self.run_check()).error_code, "UNPERMITTED_OBSERVED_AXIOM")
        self.records[0]["meta"]["lean"]["version"] = "4.29.1"
        with self.assertRaisesRegex(ValueError, "toolchain"):
            self.run_check()

    def test_legacy_digest_does_not_certify_a_current_tree(self):
        path = ROOT / "empirical/mirror/nanoda-receipts-v1/mir_rri2_head_receipts.json"
        for item in json.loads(path.read_text())["modules"]:
            receipt = item["receipt"]
            self.assertTrue(sc.verify_second_checker_receipt(receipt).valid)
            self.assertEqual(self.verify(receipt).error_code, "MISSING_CURRENT_TREE")
