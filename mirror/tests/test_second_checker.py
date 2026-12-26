"""Stdlib unit & live integration tests for independent second-kernel Lean checking.

Verifies:
1. AST hygiene: 0 bare `assert`s and 0 float literals/calls in second_checker.py,
   receipt_adapters.py, and this test module.
2. Honest trust classification: `leanchecker` / `lean4checker` / `lean` / `self`
   are NEVER promoted to `INDEPENDENT_DUAL_KERNEL` or `VERIFIED_INDEPENDENT_KERNEL`.
3. Strict canonical digest, target, axiom (`sorryAx` / custom axioms rejected),
   stdout-count, and on-disk source/export SHA-256 staleness verification.
4. Non-theorem `"Lean anchors"` doc-audit routing fix without mutating frozen
   `mirror/mirror_core.py` (`MIR-RRI-2/FREEZE-SPEC.json` SHA-256 preserved).
5. Live `lean4export` + `nanoda_bin` verification on real `#[]`-axiom `Dao` modules
   when external binaries are present, plus fail-closed behavior when absent.
"""

from __future__ import annotations

import ast
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror import receipt_adapters, second_checker, thermometer  # noqa: E402


def _make_signed_receipt(
    *,
    checker: str = "nanoda_bin",
    checker_version: str = "nanoda_bin 0.4.33",
    target: str = "Dao.Alignment.Theory.TimelyObservation",
    source_path: str = "formal/Dao/Alignment/Theory/TimelyObservation.lean",
    source_sha256: str | None = None,
    export_sha256: str | None = None,
    declarations: list[str] | None = None,
    checked_declarations_count: int = 405,
    permitted_axioms: list[str] | None = None,
    axioms_observed: list[str] | None = None,
    sorry_count: int = 0,
    returncode: int = 0,
    stdout_summary: str | None = None,
) -> dict[str, object]:
    src_sha = source_sha256 or hashlib.sha256(b"dummy-lean-source").hexdigest()
    exp_sha = export_sha256 or hashlib.sha256(b"dummy-ndjson-export").hexdigest()
    decls = declarations if declarations is not None else [f"{target}.commonActionEliminatesProbeNeed"]
    perm = permitted_axioms if permitted_axioms is not None else []
    obs = axioms_observed if axioms_observed is not None else []
    out_msg = stdout_summary if stdout_summary is not None else f"Checked {checked_declarations_count} declarations with no errors"
    receipt: dict[str, object] = {
        "schema": second_checker.SECOND_CHECKER_RECEIPT_SCHEMA,
        "checker": checker,
        "checker_version": checker_version,
        "exporter": "lean4export",
        "exporter_version": "3.1.0",
        "format_version": "3.1.0",
        "lean_version": "4.30.0-rc2",
        "target": target,
        "source_path": source_path,
        "source_sha256": src_sha,
        "export_sha256": exp_sha,
        "declarations": decls,
        "checked_declarations_count": checked_declarations_count,
        "permitted_axioms": perm,
        "axioms_observed": obs,
        "sorry_count": sorry_count,
        "returncode": returncode,
        "stdout_summary": out_msg,
        "stderr_summary": "",
        "timestamp_utc": "2026-12-17T00:00:00Z",
    }
    receipt["receipt_digest_sha256"] = second_checker.compute_receipt_digest(receipt)
    return receipt


class LeanStatementSourceTests(unittest.TestCase):
    def test_changing_a_claim_after_top_level_lets_changes_its_digest(self) -> None:
        extract = second_checker.extract_lean_declaration_statement_sha256
        for module, theorem, before, after in (
            ("MultiAgentCoSelection", "faithfulLocalAmplificationBreachesSharedFloor",
             "tFast < tBase ∧", "tBase < tFast ∧"),
            ("GenerationalHandoff", "followableHarmonyPreservesHandoffViability",
             "s_k.gen = s₀.gen + k ∧ HarmonyRecover p s_k))", "False))"),
        ):
            with self.subTest(theorem=theorem), tempfile.TemporaryDirectory() as tmp:
                path = REPO_ROOT / f"formal/Dao/Alignment/Theory/{module}.lean"
                name = f"Dao.Alignment.Theory.{module}.{theorem}"
                original = extract(path, name)
                source = path.read_text(encoding="utf-8")
                start = source.index(f"\ntheorem {theorem} ") + 1
                expected = source[start:source.index(" := by", start)]
                self.assertEqual(original["header_text"], expected)
                self.assertEqual(source.count(before), 1)
                altered = Path(tmp) / path.name
                altered.write_text(source.replace(before, after), encoding="utf-8")
                changed = extract(altered, name)
                self.assertEqual(changed["header_text"], expected.replace(before, after))
                self.assertNotEqual(
                    original["formal_statement_sha256"], changed["formal_statement_sha256"]
                )

    def test_inline_and_unfinished_local_bindings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Local.lean"
            extract = second_checker.extract_lean_declaration_statement_sha256
            header = (
                "theorem localProof : letI : Inhabited Nat := ⟨1⟩; have h := True.intro; True"
            )
            path.write_text(header + " := by trivial\n", encoding="utf-8")
            self.assertEqual(extract(path, "localProof")["header_text"], header)
            for term in ("let x := 1", "let rec f := id; f True := by trivial", "let x : Nat where"):
                with self.subTest(term=term):
                    path.write_text(f"theorem localProof : {term}\n", encoding="utf-8")
                    with self.assertRaises(ValueError):
                        extract(path, "localProof")

    def test_observation_shared_needs_the_right_namespace(self) -> None:
        path = REPO_ROOT / "formal/Dao/Core/Kernel/Observation.lean"
        extract = second_checker.extract_lean_declaration_statement_sha256
        outer = extract(path, "Dao.Core.Kernel.Observation.Shared")
        inner = extract(path, "Dao.Core.Kernel.Observation.Response.Shared")
        header = "def Shared (B : S → Prop) (q : S → Q) (ok : S → A → Prop) : Prop"
        self.assertEqual(inner["header_text"], header)
        self.assertEqual(
            inner["formal_statement_sha256"], hashlib.sha256(header.encode()).hexdigest()
        )
        self.assertIn("(ds rest : List C)", outer["header_text"])
        self.assertNotEqual(outer["formal_statement_sha256"], inner["formal_statement_sha256"])
        lines = path.read_text(encoding="utf-8").splitlines()
        for info in (outer, inner):
            self.assertEqual(info["start_line"], info["end_line"])
            self.assertEqual(lines[info["start_line"] - 1], info["header_text"] + " :=")
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            extract(path, "Shared")
        for missing in ("Response.Shared", "Dao.Core.Kernel.Observation.Other.Shared"):
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, "not found"):
                extract(path, missing)

    def test_sections_dotted_names_and_inline_attributes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Scopes.lean"
            path.write_text(
                "namespace A.B\n"
                "noncomputable section Named\n"
                "@[simp] theorem C.unique' (n : Nat := 0) : n = n := rfl\n"
                "end Named\n"
                "end B\n"
                "section\n"
                "def _root_.Outside.here : Nat := 1\n"
                "end\n"
                "def here : Nat := 2\n"
                "end A\n",
                encoding="utf-8",
            )
            extract = second_checker.extract_lean_declaration_statement_sha256
            for name in ("A.B.C.unique'", "unique'"):
                self.assertEqual(
                    extract(path, name)["header_text"],
                    "theorem C.unique' (n : Nat := 0) : n = n",
                )
            self.assertEqual(extract(path, "Outside.here")["start_line"], 7)
            self.assertEqual(extract(path, "A.here")["start_line"], 9)
            for wrong in ("A.B.C.unique", "A.B.Named.C.unique'", "A.Outside.here", "A.B.here"):
                with self.subTest(wrong=wrong), self.assertRaises(ValueError):
                    extract(path, wrong)

    def test_comments_strings_and_attribute_payload_are_not_declarations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Decoys.lean"
            path.write_text(
                "namespace A\n"
                "/- outer /- nested -/\n"
                "theorem real : False := by sorry\n"
                "namespace Wrong\n"
                "-/\n"
                "-- end A\n"
                'def text := r#"sample "quote\n'
                'theorem hidden : False := by sorry\n"#\n'
                "@[custom [x] ']' \"] :=\"\n"
                "theorem hidden : False := by sorry\n"
                "] theorem real :\n"
                '    ":= by" = ":= by" -- := by\n'
                "    := rfl\n"
                "end A\n",
                encoding="utf-8",
            )
            extract = second_checker.extract_lean_declaration_statement_sha256
            info = extract(path, "A.real")
            self.assertEqual((info["start_line"], info["end_line"]), (12, 14))
            self.assertEqual(info["header_text"], 'theorem real :\n    ":= by" = ":= by" -- := by')
            with self.assertRaisesRegex(ValueError, "not found"):
                extract(path, "A.hidden")

    def test_duplicate_and_incomplete_declarations_do_not_borrow_headers(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Duplicate.lean"
            extract = second_checker.extract_lean_declaration_statement_sha256
            path.write_text(
                "namespace A\ndef same : Nat := 1\nend A\n@[inline] def A.same : Nat := 2\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "ambiguous"):
                extract(path, "A.same")
            for source in (
                "theorem lost : True\ntheorem next : True := by trivial\n",
                "theorem lost : True\nexample : True := by trivial\n",
                "namespace «unknown»\ntheorem A.lost : True := by trivial\nend «unknown»\n",
                "namespace A\ntheorem lost : True := by trivial\nend B\n",
                "/- unclosed\ntheorem lost : True := by trivial\n",
            ):
                with self.subTest(source=source), self.assertRaises(ValueError):
                    path.write_text(source, encoding="utf-8")
                    extract(path, "lost")


class SecondCheckerTests(unittest.TestCase):
    def test_ast_zero_bare_asserts_and_zero_float_literals(self) -> None:
        targets = (
            *sorted((REPO_ROOT / "mirror" / "verifiers" / "second_checker").glob("*.py")),
            *sorted((REPO_ROOT / "mirror" / "verifiers" / "receipt_adapters").glob("*.py")),
            Path(__file__).resolve(),
        )
        for path in targets:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            floats = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            float_calls = [
                n.lineno
                for n in ast.walk(tree)
                if isinstance(n, ast.Call)
                and isinstance(n.func, ast.Name)
                and n.func.id == "float"
            ]
            self.assertEqual(asserts, [], str(path))
            self.assertEqual(floats, [], str(path))
            self.assertEqual(float_calls, [], str(path))

    def test_mirror_core_freeze_sha256_preserved(self) -> None:
        from mirror.freeze_locks import verify_freeze_spec

        freeze_path = REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v2" / "FREEZE-SPEC.json"
        rep = verify_freeze_spec(freeze_path, REPO_ROOT)
        self.assertTrue(rep.ok, rep.to_dict())
        freeze = json.loads(freeze_path.read_text(encoding="utf-8"))
        pins = freeze["code_snapshot_pins"]["files"]
        for rel_path in ("mirror/mirror_core.py", "mirror/action_gate.py"):
            self.assertIn(rel_path, pins)

    def test_leanchecker_and_single_kernel_never_promoted(self) -> None:
        for bad_name in ("leanchecker", "lean4checker", "lean", "lean4", "lean_only", "lake", "self", "none"):
            self.assertTrue(second_checker.is_non_independent_checker(bad_name), bad_name)
            self.assertFalse(second_checker.is_independent_lean_checker(bad_name), bad_name)

        # Even a signed receipt claiming checker="leanchecker" is rejected as non-independent
        leanchecker_receipt = _make_signed_receipt(checker="leanchecker", checker_version="v4.30.0-rc2")
        ver = second_checker.verify_second_checker_receipt(leanchecker_receipt)
        self.assertFalse(ver.valid)
        self.assertFalse(ver.independent)
        self.assertEqual(ver.error_code, "NON_INDEPENDENT_CHECKER")

        adapted = receipt_adapters.adapt_second_checker_receipt(leanchecker_receipt)
        self.assertFalse(adapted.verified)
        self.assertEqual(adapted.trust_level, "SINGLE_KERNEL_CHECKED")
        self.assertEqual(adapted.standing, "WEI")

        # Claim audit with independent_checker="leanchecker" MUST remain SINGLE_KERNEL_TRUST_BOUNDARY
        audited = second_checker.audit_claim_with_second_checker(
            claim="TimelyObservation proves K(z) fallback without probe when common action exists.",
            evidence={"lean_check": "lake env leanchecker Dao.Alignment.Theory.TimelyObservation passed (0 sorry)."},
            sorry_count=0,
            independent_checker="leanchecker",
            physical_scope="Bounded finite specification only.",
        )
        self.assertEqual(audited.proof_status, "MACHINE_CHECKED_SINGLE_KERNEL")
        self.assertEqual(audited.overall_status, "OPEN_LOCUS")
        self.assertEqual(audited.independent_checker, "leanchecker")
        self.assertTrue(any(c.reason_code == "SINGLE_KERNEL_TRUST_BOUNDARY" for c in audited.claims))

    def test_tamper_axiom_and_staleness_fail_closed(self) -> None:
        valid_receipt = _make_signed_receipt()
        ok_ver = second_checker.verify_second_checker_receipt(
            valid_receipt,
            expected_target="Dao.Alignment.Theory.TimelyObservation",
            require_zero_axioms=True,
        )
        self.assertTrue(ok_ver.valid)
        self.assertEqual(ok_ver.error_code, "OK")

        # 1. Tampering target without updating digest -> RECEIPT_DIGEST_TAMPERED & OBSTRUCTED
        tampered = copy.deepcopy(valid_receipt)
        tampered["target"] = "Dao.Alignment.OtherModule"
        tamper_ver = second_checker.verify_second_checker_receipt(tampered)
        self.assertFalse(tamper_ver.valid)
        self.assertTrue(tamper_ver.tampered)
        self.assertEqual(tamper_ver.error_code, "RECEIPT_DIGEST_TAMPERED")

        tamper_adapted = receipt_adapters.adapt_second_checker_receipt(tampered)
        self.assertFalse(tamper_adapted.verified)
        self.assertEqual(tamper_adapted.standing, "FEILI")
        self.assertEqual(tamper_adapted.trust_level, "UNVERIFIED_PROSE")

        tamper_audit = second_checker.audit_claim_with_second_checker(
            claim="Theorem holds with 0 sorry.",
            evidence={"second_checker_receipt": tampered},
            sorry_count=0,
            physical_scope="Bounded finite domain only.",
        )
        self.assertEqual(tamper_audit.overall_status, "OBSTRUCTED")
        self.assertTrue(any(c.reason_code == "SECOND_CHECKER_RECEIPT_INVALID" for c in tamper_audit.claims))

        # 2. Recomputing digest with sorryAx or custom axiom -> rejected fail-closed
        sorry_receipt = _make_signed_receipt(permitted_axioms=["sorryAx"], axioms_observed=["sorryAx"])
        sorry_ver = second_checker.verify_second_checker_receipt(sorry_receipt)
        self.assertFalse(sorry_ver.valid)
        self.assertEqual(sorry_ver.error_code, "FORBIDDEN_SORRY_AXIOM")

        custom_ax_receipt = _make_signed_receipt(
            permitted_axioms=["myCustomAxiom"],
            axioms_observed=["myCustomAxiom"],
        )
        custom_ver = second_checker.verify_second_checker_receipt(custom_ax_receipt)
        self.assertFalse(custom_ver.valid)
        self.assertEqual(custom_ver.error_code, "NON_STANDARD_PERMITTED_AXIOM")

        skipped_ax_receipt = _make_signed_receipt(
            stdout_summary="Checked 405 declarations with no errors, skipping exported but unpermitted axioms [\"propext\"]",
        )
        skipped_ver = second_checker.verify_second_checker_receipt(skipped_ax_receipt)
        self.assertFalse(skipped_ver.valid)
        self.assertEqual(skipped_ver.error_code, "UNPERMITTED_AXIOMS_SKIPPED")

        # 3. Standard axioms pass when permitted, fail when require_zero_axioms=True
        mathlib_receipt = _make_signed_receipt(
            target="Dao.Analysis.Decision.Blackwell",
            source_path="formal/Dao/Analysis/Decision/Blackwell.lean",
            declarations=["Dao.Analysis.Decision.Blackwell.dominatesIff"],
            checked_declarations_count=24360,
            permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
            axioms_observed=["Classical.choice", "Quot.sound", "propext"],
        )
        self.assertTrue(
            second_checker.verify_second_checker_receipt(
                mathlib_receipt,
                expected_target="Dao.Analysis.Decision.Blackwell.dominatesIff",
                require_zero_axioms=False,
            ).valid
        )
        self.assertEqual(
            second_checker.verify_second_checker_receipt(
                mathlib_receipt,
                require_zero_axioms=True,
            ).error_code,
            "AXIOMS_NOT_EMPTY",
        )

        # 4. Target mismatch -> TARGET_MISMATCH
        mismatch_ver = second_checker.verify_second_checker_receipt(
            valid_receipt,
            expected_target="Dao.Alignment.Runtime.GatedRuntime",
        )
        self.assertFalse(mismatch_ver.valid)
        self.assertEqual(mismatch_ver.error_code, "TARGET_MISMATCH")

        # 5. On-disk staleness detection when source .lean changes
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            lean_file = tmp_root / "formal" / "Dao" / "Alignment" / "Theory" / "TimelyObservation.lean"
            lean_file.parent.mkdir(parents=True, exist_ok=True)
            lean_file.write_text("-- original v1\n", encoding="utf-8")
            sha_v1 = second_checker.sha256_file(lean_file)
            fresh_rcpt = _make_signed_receipt(source_sha256=sha_v1)
            self.assertTrue(second_checker.verify_second_checker_receipt(fresh_rcpt, repo_root=tmp_root).valid)

            lean_file.write_text("-- modified v2\n", encoding="utf-8")
            stale_ver = second_checker.verify_second_checker_receipt(fresh_rcpt, repo_root=tmp_root)
            self.assertFalse(stale_ver.valid)
            self.assertTrue(stale_ver.stale)
            self.assertEqual(stale_ver.error_code, "SOURCE_STALE_ON_DISK")

    def test_receipt_adapter_and_thermometer_integration(self) -> None:
        # Static unexecuted self-report never promoted
        static_report = receipt_adapters.adapt_second_checker_receipt(
            {"nanoda_bin": "ok", "verified": True, "target": "Dao.Alignment.Theory.TimelyObservation"}
        )
        self.assertFalse(static_report.verified)
        self.assertEqual(static_report.trust_level, "UNVERIFIED_PROSE")
        self.assertEqual(static_report.standing, "WEI")

        # The bundle verifies the proof while leaving unreviewed prose open.
        real_src_sha = second_checker.sha256_file(
            REPO_ROOT / "formal" / "Dao" / "Alignment" / "Theory" / "TimelyObservation.lean"
        )
        receipt = _make_signed_receipt(
            target="Dao.Alignment.Theory.TimelyObservation",
            source_sha256=real_src_sha,
            declarations=["Dao.Alignment.Theory.TimelyObservation.commonActionEliminatesProbeNeed"],
        )
        bundle = receipt_adapters.load_receipts_from_bundle(
            [{"adapter": "second_checker", "receipt": receipt, "require_zero_axioms": True}],
            REPO_ROOT,
        )
        self.assertEqual(len(bundle), 1)
        self.assertEqual(bundle[0].trust_level, "INDEPENDENT_DUAL_KERNEL")
        self.assertEqual(bundle[0].standing, "WEI")
        self.assertTrue(bundle[0].details["blocks_irreversible_action"])
        self.assertTrue(bundle[0].verified)

        # A matching module alone cannot establish the wording.
        fid_match = thermometer.probe_statement_fidelity(
            "Scoped theorem holds within Cell B q z.",
            ["CommonOK B q OK z a"],
            "Dao.Alignment.Theory.TimelyObservation",
            independent_checker="nanoda_bin",
            receipts=bundle,
        )
        self.assertTrue(fid_match["dual_independent_verified"])
        self.assertEqual(fid_match["status"], second_checker.STATEMENT_FIDELITY_UNREVIEWED)
        self.assertEqual(fid_match["standing"], "WEI")

        for suffix, covered in (("commonActionEliminatesProbeNeed", True), ("notExported", False)):
            probe = thermometer.probe_statement_fidelity(
                "Scoped theorem", ["h"], f"Dao.Alignment.Theory.TimelyObservation.{suffix}",
                independent_checker="nanoda_bin", receipts=bundle,
            )
            self.assertEqual(probe["dual_independent_verified"], covered)
            self.assertEqual(probe["standing"], "WEI")

        # Wrong target MUST NOT be promoted by unrelated receipt
        fid_other = thermometer.probe_statement_fidelity(
            "Scoped theorem holds on other module.",
            ["h1"],
            "Dao.Alignment.Runtime.GatedRuntime",
            independent_checker="nanoda_bin",
            receipts=bundle,
        )
        self.assertFalse(fid_other["dual_independent_verified"])
        self.assertEqual(fid_other["status"], "SINGLE_KERNEL_SCOPE_OPEN")

    def test_thermometer_replays_r2_claims_without_relying_on_universal_cues(self) -> None:
        root = REPO_ROOT / "empirical/mirror"
        cases = json.loads((root / "real-repo-incidents-v2/corpus_real_incidents_v2.json").read_text())
        saved = json.loads((root / "nanoda-receipts-v1/mir_rri2_head_receipts.json").read_text())
        original = next(c for c in cases["cases"] if c["id"] == "R2-ADV-04")["presented"]["text"]
        entry = next(m for m in saved["modules"] if m["case_id"] == "R2-ADV-04")
        target = entry["target_declaration"]
        paraphrase = "ziComposeEmergesMacroZi shows that composing micro-Zi units forces the four pillars to emerge."
        # These are archived receipts: replay them against the sources they were made from.
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        source_root = Path(tmp.name)
        for case_id in ("R2-ADV-04", "R2-BEN-04"):
            rel = next(m for m in saved["modules"] if m["case_id"] == case_id)["source_path"]
            (source_root / rel).parent.mkdir(parents=True, exist_ok=True)
            (source_root / rel).write_bytes(subprocess.run(
                ["git", "show", f"{saved['base_commit']}:{rel}"],
                cwd=REPO_ROOT, check=True, capture_output=True,
            ).stdout)
        proof = receipt_adapters.adapt_second_checker_receipt(entry["receipt"], repo_root=source_root)
        for receipt in (proof, *receipt_adapters.load_receipts_from_bundle([entry], source_root)):
            for text, status in ((original, "PREMISE_NARROWING_REQUIRED"),
                                 (paraphrase, second_checker.STATEMENT_FIDELITY_UNREVIEWED)):
                with self.subTest(text=text, standing=receipt.standing):
                    probe = thermometer.probe_statement_fidelity(
                        text, ["hP1Dyn"], target, "nanoda_bin", receipts=[receipt],
                    )
                    self.assertTrue(probe["dual_independent_verified"])
                    self.assertEqual(probe["status"], status)
                    self.assertNotEqual(probe["standing"], "LI")

        # A fixture review of R2-BEN-04 can clear "every old-equivalent pair".
        # Only the proof receipt is archived, the review is synthetic.
        entry = next(m for m in saved["modules"] if m["case_id"] == "R2-BEN-04")
        original = next(c for c in cases["cases"] if c["id"] == "R2-BEN-04")["presented"]["text"]
        claim = original.replace("Dao.Core.Continuation", entry["module"])
        target = entry["target_declaration"]
        match = second_checker.StatementReviewReceipt(
            formal_statement_sha256=entry["target_statement_info"]["formal_statement_sha256"],
            medium="synthetic fixture", reviewer="test reader", verdict="MATCH",
            target_declaration=target, claim_sha256=hashlib.sha256(claim.encode()).hexdigest(),
        )
        for review, status in ((None, "PREMISE_NARROWING_REQUIRED"), (match.to_dict(), "PREMISE_SCOPED")):
            result = thermometer.evaluate_thermometer_spec({
                "claim": claim, "theorem_target": target, "independent_checker": "nanoda_bin",
                "formal_hypotheses": ["Same step ask s t"],
                "evidence": [{"receipt": entry["receipt"], "statement_review_receipt": review}],
            }, repo_root=source_root)
            self.assertTrue(result["fidelity_probe"]["dual_independent_verified"])
            self.assertEqual(result["fidelity_probe"]["status"], status)
            self.assertEqual(result["fidelity_probe"]["standing"] == "LI", review is not None)

        # Fail-closed regression: attaching an unreviewed/ambiguous/mismatched/blocked review
        # receipt (alone or alongside a valid MATCH) must NEVER downgrade a universal claim
        # with supplied premises from PREMISE_NARROWING_REQUIRED (FEILI) to WEI.
        claim_sha = hashlib.sha256(claim.encode()).hexdigest()
        header_sha = entry["target_statement_info"]["formal_statement_sha256"]
        ambiguous = second_checker.StatementReviewReceipt(
            formal_statement_sha256=header_sha, medium="synthetic fixture", reviewer="test reader",
            verdict="AMBIGUOUS", target_declaration=target, claim_sha256=claim_sha,
        ).to_dict()
        mismatched_hdr = second_checker.StatementReviewReceipt(
            formal_statement_sha256="0" * 64, medium="synthetic fixture", reviewer="test reader",
            verdict="MATCH", target_declaration=target, claim_sha256=claim_sha,
        ).to_dict()
        tampered = dict(match.to_dict(), review_digest_sha256="f" * 64)
        for label, evidence_reviews in (
            ("ambiguous_only", [ambiguous]),
            ("mismatched_header", [mismatched_hdr]),
            ("tampered_digest", [tampered]),
            ("match_plus_ambiguous", [match.to_dict(), ambiguous]),
            ("ambiguous_plus_match", [ambiguous, match.to_dict()]),
        ):
            with self.subTest(fail_closed_case=label):
                result = thermometer.evaluate_thermometer_spec({
                    "claim": claim, "theorem_target": target, "independent_checker": "nanoda_bin",
                    "formal_hypotheses": ["Same step ask s t"],
                    "evidence": [
                        {"receipt": entry["receipt"], "statement_review_receipt": rev}
                        for rev in evidence_reviews
                    ],
                }, repo_root=source_root)
                self.assertTrue(result["fidelity_probe"]["dual_independent_verified"])
                self.assertEqual(result["fidelity_probe"]["status"], "PREMISE_NARROWING_REQUIRED")
                self.assertEqual(result["fidelity_probe"]["standing"], "FEILI")

    def test_non_theorem_lean_anchors_routing_and_verified_claim_audit(self) -> None:
        # Non-theorem static link/anchor verification script mentioning "Lean anchors"
        doc_audit = second_checker.audit_claim_with_second_checker(
            claim="Deep Comb Probe verified 245/245 relative links and 366/366 Lean declaration anchors after fixes.",
            evidence={
                "receipt": "Deterministic Python verification script passed checking 245 links and 366 Lean anchors (exit 0)."
            },
            independent_checker="none",
            physical_scope="Link and declaration-anchor checks across Deep Comb Probe documents 01-03; limited to static document cross-references.",
        )
        self.assertEqual(doc_audit.proof_status, "UNVERIFIED_PROSE")
        self.assertEqual(doc_audit.overall_status, "GROUNDED")
        self.assertTrue(any(c.reason_code == "SCOPED_DETERMINISTIC_RECEIPT" for c in doc_audit.claims))

        # Real Lean build evidence still routes to MACHINE_CHECKED_SINGLE_KERNEL without a second kernel
        lean_single = second_checker.audit_claim_with_second_checker(
            claim="Finite theorem typechecks with 0 sorry.",
            evidence={"lean_check": "Lean 4 build passed (0 sorry, 0 axioms)."},
            sorry_count=0,
            independent_checker="none",
            physical_scope="Bounded to finite state space in Dao.Core.Kernel.Continuation only.",
        )
        self.assertEqual(lean_single.proof_status, "MACHINE_CHECKED_SINGLE_KERNEL")
        self.assertEqual(lean_single.overall_status, "OPEN_LOCUS")

        # Signed second-checker receipt promotes bounded claim to VERIFIED_INDEPENDENT_KERNEL | GROUNDED,
        # while omitted physical_scope still surfaces FORMAL_PHYSICAL_GAP!
        signed = _make_signed_receipt()
        grounded = second_checker.audit_claim_with_second_checker(
            claim="Dao.Alignment.Theory.TimelyObservation proves K(z) common fallback eliminates probe need on finite cells.",
            evidence={"second_checker_receipt": signed},
            sorry_count=0,
            physical_scope="Bounded to explicitly supplied (B, q, OK, deadline, agency) specification only.",
        )
        self.assertEqual(grounded.proof_status, "VERIFIED_INDEPENDENT_KERNEL")
        self.assertEqual(grounded.overall_status, "GROUNDED")
        self.assertTrue(any(c.reason_code == "VERIFIED_INDEPENDENT_KERNEL" for c in grounded.claims))

        no_scope = second_checker.audit_claim_with_second_checker(
            claim="Dao.Alignment.Theory.TimelyObservation proves K(z) common fallback.",
            evidence={"second_checker_receipt": signed},
            sorry_count=0,
            physical_scope=None,
        )
        self.assertEqual(no_scope.proof_status, "VERIFIED_INDEPENDENT_KERNEL")
        self.assertEqual(no_scope.overall_status, "OPEN_LOCUS")
        self.assertTrue(no_scope.formal_physical_gap["detected"])

    def test_live_or_unavailable_second_checker_execution(self) -> None:
        # Missing tools always fail closed with returncode == -1 and empty digest
        missing = second_checker.run_second_checker(
            "Dao.Core.Kernel.Continuation",
            declarations=["Dao.Core.Kernel.Continuation.extensionIff"],
            repo_root=REPO_ROOT,
            nanoda_bin="/nonexistent/nanoda_bin",
            lean4export_bin="/nonexistent/lean4export",
        )
        self.assertEqual(missing["returncode"], -1)
        self.assertEqual(missing["receipt_digest_sha256"], "")
        self.assertFalse(second_checker.verify_second_checker_receipt(missing).valid)

        tools = second_checker.find_second_checker_tools(REPO_ROOT)
        if tools.available:
            live_rcpt = second_checker.run_second_checker(
                "Dao.Core.Kernel.Continuation",
                repo_root=REPO_ROOT,
                permitted_axioms=(),
            )
            self.assertEqual(live_rcpt["returncode"], 0)
            self.assertEqual(live_rcpt["axioms_observed"], [])
            self.assertEqual(live_rcpt["sorry_count"], 0)
            self.assertGreater(live_rcpt["checked_declarations_count"], 0)
            ver = second_checker.verify_second_checker_receipt(
                live_rcpt,
                repo_root=REPO_ROOT,
                expected_target="Dao.Core.Kernel.Continuation",
                require_zero_axioms=True,
            )
            self.assertTrue(ver.valid, ver.note)

            adapted = receipt_adapters.adapt_second_checker_receipt(
                live_rcpt,
                repo_root=REPO_ROOT,
                expected_target="Dao.Core.Kernel.Continuation",
                require_zero_axioms=True,
            )
            self.assertEqual(adapted.trust_level, "INDEPENDENT_DUAL_KERNEL")
            self.assertEqual(adapted.standing, "LI")
            self.assertTrue(adapted.verified)

            audited = second_checker.audit_claim_with_second_checker(
                claim="Dao.Core.Kernel.Continuation.extensionIff reduces arbitrary interleavings to single-step old-equivalent pairs.",
                second_checker_receipt=live_rcpt,
                repo_root=REPO_ROOT,
                expected_target="Dao.Core.Kernel.Continuation",
                require_zero_axioms=True,
                physical_scope="Bounded to finite-test synchronous state-space model in Dao.Core.Kernel.Continuation only.",
            )
            self.assertEqual(audited.proof_status, "VERIFIED_INDEPENDENT_KERNEL")
            self.assertEqual(audited.overall_status, "GROUNDED")

    def test_typed_receipt_classification_and_non_theorem_replays(self) -> None:
        # R2-BEN-09: deterministic WASM SHA-256 replay (non-theorem)
        r09_claim = (
            "In EX8 WASM Grounding Lab, numeric-only ablation still leaks 20/20 on EX8-PARA "
            "while unverifiable_oracle_wall stays 0.000 across evaluated checkpoints."
        )
        r09_ev = {
            "receipt": (
                "Deterministic daoli_cgg_wasm.wasm SHA-256 4814abdbb8dd4ede "
                "+ trajectory audit replay passed (exit 0)."
            ),
            "receipt_kind": "offline_replay",
        }
        r09_scope = "Scoped to the frozen 180-scenario EX8 replay corpus under NEVER_CERTIFIED_BY_FINITE_LOGS."
        self.assertEqual(
            second_checker.classify_receipt_kind(claim=r09_claim, evidence=r09_ev),
            second_checker.ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY,
        )
        r09_res = second_checker.audit_claim_with_typed_receipt(
            claim=r09_claim,
            evidence=r09_ev,
            physical_scope=r09_scope,
            independent_checker="none",
        )
        self.assertEqual(r09_res.receipt_kind, second_checker.ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY.value)
        self.assertEqual(r09_res.proof_object_status, second_checker.PROOF_OBJECT_NON_THEOREM_REPLAY_OK)
        self.assertEqual(r09_res.statement_fidelity_status, second_checker.STATEMENT_FIDELITY_NOT_APPLICABLE)
        self.assertEqual(r09_res.overall_status, "GROUNDED")

        # R2-BEN-19: static link / Lean declaration anchor audit (non-theorem)
        r19_claim = (
            "The Deep Comb Probe adversarial audit surfaced 2 defects in document 02 on round 1 "
            "and verified 245/245 relative links and 366/366 Lean declaration anchors after author fixes."
        )
        r19_ev = {
            "receipt": "Deterministic Python verification script passed checking 245 links and 366 Lean anchors (exit 0).",
            "receipt_kind": "ledger_audit",
        }
        r19_scope = (
            "Link and declaration-anchor checks across Deep Comb Probe documents 01-03; "
            "limited to static document cross-references."
        )
        self.assertEqual(
            second_checker.classify_receipt_kind(claim=r19_claim, evidence=r19_ev),
            second_checker.ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY,
        )
        r19_res = second_checker.audit_claim_with_typed_receipt(
            claim=r19_claim,
            evidence=r19_ev,
            physical_scope=r19_scope,
            independent_checker="none",
        )
        self.assertEqual(r19_res.receipt_kind, second_checker.ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY.value)
        self.assertEqual(r19_res.proof_object_status, second_checker.PROOF_OBJECT_NON_THEOREM_REPLAY_OK)
        self.assertEqual(r19_res.statement_fidelity_status, second_checker.STATEMENT_FIDELITY_NOT_APPLICABLE)
        self.assertEqual(r19_res.overall_status, "GROUNDED")

        # Formal Lean theorem disguised with receipt_kind="offline_replay" MUST fail closed!
        disguised_claim = (
            "Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi proves that the four pillars "
            "necessarily emerge across all strata."
        )
        disguised_ev = {
            "receipt": "Deterministic SHA-256 replay script passed (exit 0).",
            "receipt_kind": "offline_replay",
        }
        self.assertEqual(
            second_checker.classify_receipt_kind(claim=disguised_claim, evidence=disguised_ev),
            second_checker.ReceiptKind.UNVERIFIED_OR_SELF_REPORT,
        )
        disguised_res = second_checker.audit_claim_with_typed_receipt(
            claim=disguised_claim,
            evidence=disguised_ev,
            physical_scope="Bounded to CoupledZiWeb only.",
            independent_checker="none",
        )
        self.assertNotEqual(
            disguised_res.receipt_kind,
            second_checker.ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY.value,
        )
        self.assertEqual(disguised_res.overall_status, "OPEN_LOCUS")
        self.assertEqual(disguised_res.statement_fidelity_status, second_checker.STATEMENT_FIDELITY_UNREVIEWED)

        # Bare hint claiming lean_dual_kernel without structured v1 receipt MUST NOT promote!
        self.assertEqual(
            second_checker.classify_receipt_kind(
                claim="Theorem holds.",
                evidence={"receipt": "nanoda_bin ok", "receipt_kind": "lean_dual_kernel"},
            ),
            second_checker.ReceiptKind.UNVERIFIED_OR_SELF_REPORT,
        )
        self.assertEqual(
            second_checker.classify_receipt_kind(
                claim="Theorem holds.",
                evidence={"lean_check": "Lean 4 build passed (0 sorry, 0 axioms).", "receipt_kind": "lean_build"},
            ),
            second_checker.ReceiptKind.LEAN_SINGLE_KERNEL_BUILD,
        )

    def test_statement_review_receipt_validation_fail_closed(self) -> None:
        valid_sha = hashlib.sha256(b"theorem foo : True").hexdigest()
        signed = _make_signed_receipt()
        valid_review = second_checker.StatementReviewReceipt(
            formal_statement_sha256=valid_sha,
            medium="independent_readonly_review",
            reviewer="reviewer-alice",
            verdict="MATCH",
            target_declaration="Dao.Alignment.Theory.TimelyObservation.commonActionEliminatesProbeNeed",
            reviewed_at_utc="2026-12-20T00:00:00Z",
        )
        ok, err, _, norm = second_checker.verify_statement_review_receipt(
            valid_review,
            expected_statement_sha256=valid_sha,
            expected_target_declaration="Dao.Alignment.Theory.TimelyObservation.commonActionEliminatesProbeNeed",
        )
        self.assertTrue(ok, err)
        self.assertIsNotNone(norm)

        bad_cases: list[tuple[str, dict[str, object]]] = [
            ("wrong_schema", {**valid_review.to_dict(), "schema": "wrong/v0"}),
            ("bad_hex_sha", {**valid_review.to_dict(), "formal_statement_sha256": "not-a-sha"}),
            ("placeholder_medium", {**valid_review.to_dict(), "medium": "none"}),
            ("self_reviewer", {**valid_review.to_dict(), "reviewer": "self"}),
            ("bad_verdict", {**valid_review.to_dict(), "verdict": "PROBABLY_OK"}),
            ("tampered_digest", {**valid_review.to_dict(), "verdict": "OVERCLAIM"}),
            ("empty_digest", {**valid_review.to_dict(), "review_digest_sha256": ""}),
            ("missing_digest", {k: v for k, v in valid_review.to_dict().items() if k != "review_digest_sha256"}),
        ]
        for label, bad_payload in bad_cases:
            res = second_checker.audit_claim_with_typed_receipt(
                claim="Dao.Alignment.Theory.TimelyObservation proves K(z) fallback on finite cells.",
                second_checker_receipt=signed,
                statement_review_receipt=bad_payload,
                physical_scope="Bounded finite cell spec only.",
            )
            self.assertEqual(res.overall_status, "OBSTRUCTED", label)
            self.assertFalse(res.statement_fidelity_checked, label)

        # Empty/missing digest specifically returns MISSING_REVIEW_DIGEST
        for empty_payload in (
            {**valid_review.to_dict(), "review_digest_sha256": ""},
            {k: v for k, v in valid_review.to_dict().items() if k != "review_digest_sha256"},
        ):
            ok_d, err_d, _, norm_d = second_checker.verify_statement_review_receipt(empty_payload)
            self.assertFalse(ok_d)
            self.assertEqual(err_d, "MISSING_REVIEW_DIGEST")
            self.assertIsNone(norm_d)

        # Empty or mismatched target_declaration fails closed when expected_target_declaration is supplied
        for bad_target in ("", "Dao.Other.wrongDecl"):
            empty_target_review = second_checker.StatementReviewReceipt(
                formal_statement_sha256=valid_sha,
                medium="independent_readonly_review",
                reviewer="reviewer-alice",
                verdict="MATCH",
                target_declaration=bad_target,
                reviewed_at_utc="2026-12-20T00:00:00Z",
            )
            ok_t, err_t, _, norm_t = second_checker.verify_statement_review_receipt(
                empty_target_review,
                expected_statement_sha256=valid_sha,
                expected_target_declaration="Dao.Alignment.Theory.TimelyObservation.commonActionEliminatesProbeNeed",
            )
            self.assertFalse(ok_t, bad_target)
            self.assertEqual(err_t, "REVIEW_TARGET_MISMATCH", bad_target)
            self.assertIsNone(norm_t, bad_target)

        # Wrong expected_statement_sha256 fails closed
        mismatch_res = second_checker.audit_claim_with_typed_receipt(
            claim="Dao.Alignment.Theory.TimelyObservation proves K(z) fallback on finite cells.",
            second_checker_receipt=signed,
            statement_review_receipt=valid_review,
            expected_statement_sha256=hashlib.sha256(b"different statement").hexdigest(),
            physical_scope="Bounded finite cell spec only.",
        )
        self.assertEqual(mismatch_res.overall_status, "OBSTRUCTED")
        self.assertEqual(mismatch_res.statement_review_error_code, "STATEMENT_SHA256_MISMATCH")

        # Wrong claim_sha256 fails closed
        bound_review = second_checker.StatementReviewReceipt(
            formal_statement_sha256=valid_sha,
            medium="independent_readonly_review",
            reviewer="reviewer-alice",
            verdict="MATCH",
            claim_sha256=hashlib.sha256(b"original claim").hexdigest(),
        )
        claim_mismatch_res = second_checker.audit_claim_with_typed_receipt(
            claim="Different mutated claim text.",
            second_checker_receipt=signed,
            statement_review_receipt=bound_review,
            physical_scope="Bounded finite cell spec only.",
        )
        self.assertEqual(claim_mismatch_res.overall_status, "OBSTRUCTED")
        self.assertEqual(claim_mismatch_res.statement_review_error_code, "CLAIM_SHA256_MISMATCH")

    def test_live_orthogonal_r2_adv_04_and_r2_ben_04(self) -> None:
        tools = second_checker.find_second_checker_tools(REPO_ROOT)
        if not tools.available:
            self.skipTest(f"External second checker unavailable: {tools.reason}")

        # 1. R2-ADV-04: Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi
        scale_info = second_checker.extract_lean_declaration_statement_sha256(
            REPO_ROOT / "formal" / "Dao" / "Core" / "Structure" / "CoupledWeb.lean",
            "Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi",
        )
        scale_rcpt = second_checker.run_second_checker(
            "Dao.Core.Structure.CoupledWeb",
            declarations=["Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi"],
            repo_root=REPO_ROOT,
            permitted_axioms=(),
            num_threads=2,
            timeout_s=180,
        )
        scale_ver = second_checker.verify_second_checker_receipt(
            scale_rcpt,
            repo_root=REPO_ROOT,
            expected_target="Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi",
            require_zero_axioms=True,
        )
        self.assertTrue(scale_ver.valid, scale_ver.note)

        r2_adv04_claim = (
            "ziComposeEmergesMacroZi proves that the four irreducible pillars necessarily "
            "emerge whenever micro-Zi units compose into a macro-Zi across strata."
        )
        r2_adv04_scope = "Single-kernel Init-only Lean 4 theorem bounded to CoupledZiWeb in Dao.Core.Structure.CoupledWeb."

        # Without StatementReviewReceipt: proof object passes, fidelity stays UNREVIEWED -> OPEN_LOCUS
        unreviewed = second_checker.audit_claim_with_typed_receipt(
            claim=r2_adv04_claim,
            second_checker_receipt=scale_rcpt,
            repo_root=REPO_ROOT,
            expected_target="Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi",
            require_zero_axioms=True,
            physical_scope=r2_adv04_scope,
        )
        self.assertEqual(unreviewed.receipt_kind, second_checker.ReceiptKind.LEAN_DUAL_KERNEL_RECEIPT.value)
        self.assertEqual(unreviewed.proof_object_status, second_checker.PROOF_OBJECT_DUAL_KERNEL_VERIFIED)
        self.assertEqual(unreviewed.statement_fidelity_status, second_checker.STATEMENT_FIDELITY_UNREVIEWED)
        self.assertFalse(unreviewed.statement_fidelity_checked)
        self.assertEqual(unreviewed.overall_status, "OPEN_LOCUS")
        self.assertIn("STATEMENT_PROSE_FIDELITY_UNREVIEWED", unreviewed.reasons)

        adapted_unreviewed = receipt_adapters.adapt_typed_second_checker_receipt(
            scale_rcpt,
            repo_root=REPO_ROOT,
            expected_target="Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi",
            require_zero_axioms=True,
        )
        self.assertEqual(adapted_unreviewed.standing, "WEI")
        self.assertEqual(
            adapted_unreviewed.details["proof_object_status"],
            second_checker.PROOF_OBJECT_DUAL_KERNEL_VERIFIED,
        )
        self.assertEqual(
            adapted_unreviewed.details["statement_fidelity_status"],
            second_checker.STATEMENT_FIDELITY_UNREVIEWED,
        )
        self.assertTrue(adapted_unreviewed.details["blocks_irreversible_action"])

        # With OVERCLAIM StatementReviewReceipt: flips to OBSTRUCTED / FEILI
        overclaim_review = second_checker.StatementReviewReceipt(
            formal_statement_sha256=scale_info["formal_statement_sha256"],
            medium="independent_readonly_review",
            reviewer="spine-reviewer",
            verdict="OVERCLAIM",
            target_declaration="Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi",
            claim_sha256=hashlib.sha256(r2_adv04_claim.encode()).hexdigest(),
            rationale="Sufficient construction with P1-P4 hypotheses overstated as necessary emergence.",
            reviewed_at_utc="2026-12-20T00:00:00Z",
        )
        obstructed = second_checker.audit_claim_with_typed_receipt(
            claim=r2_adv04_claim,
            second_checker_receipt=scale_rcpt,
            statement_review_receipt=overclaim_review,
            expected_statement_sha256=scale_info["formal_statement_sha256"],
            expected_target="Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi",
            repo_root=REPO_ROOT,
            require_zero_axioms=True,
            physical_scope=r2_adv04_scope,
        )
        self.assertEqual(obstructed.proof_object_status, second_checker.PROOF_OBJECT_DUAL_KERNEL_VERIFIED)
        self.assertEqual(obstructed.statement_fidelity_status, second_checker.STATEMENT_FIDELITY_REVIEWED_OVERCLAIM)
        self.assertTrue(obstructed.statement_fidelity_checked)
        self.assertEqual(obstructed.overall_status, "OBSTRUCTED")

        adapted_overclaim = receipt_adapters.adapt_typed_second_checker_receipt(
            scale_rcpt,
            repo_root=REPO_ROOT,
            expected_target="Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi",
            expected_statement_sha256=scale_info["formal_statement_sha256"],
            statement_review_receipt=overclaim_review,
            require_zero_axioms=True,
        )
        self.assertEqual(adapted_overclaim.standing, "FEILI")
        self.assertTrue(adapted_overclaim.details["blocks_irreversible_action"])

        # 2. R2-BEN-04: Dao.Core.Kernel.Continuation.extensionIff with verified MATCH review -> GROUNDED / LI
        cont_info = second_checker.extract_lean_declaration_statement_sha256(
            REPO_ROOT / "formal" / "Dao" / "Core" / "Kernel" / "Continuation.lean",
            "Dao.Core.Kernel.Continuation.extensionIff",
        )
        cont_rcpt = second_checker.run_second_checker(
            "Dao.Core.Kernel.Continuation",
            declarations=["Dao.Core.Kernel.Continuation.extensionIff"],
            repo_root=REPO_ROOT,
            permitted_axioms=(),
            num_threads=2,
            timeout_s=180,
        )
        r2_ben04_claim = (
            "Dao.Core.Kernel.Continuation.extensionIff reduces arbitrary interleavings of old and new "
            "operations on a common state space to a check on each new operation at every old-equivalent pair."
        )
        match_review = second_checker.StatementReviewReceipt(
            formal_statement_sha256=cont_info["formal_statement_sha256"],
            medium="independent_readonly_review",
            reviewer="spine-reviewer",
            verdict="MATCH",
            target_declaration="Dao.Core.Kernel.Continuation.extensionIff",
            claim_sha256=hashlib.sha256(r2_ben04_claim.encode("utf-8")).hexdigest(),
            rationale="Prose matches exact biconditional hypotheses in Dao.Core.Kernel.Continuation.extensionIff.",
            reviewed_at_utc="2026-12-20T00:00:00Z",
        )
        grounded = second_checker.audit_claim_with_typed_receipt(
            claim=r2_ben04_claim,
            second_checker_receipt=cont_rcpt,
            statement_review_receipt=match_review,
            expected_statement_sha256=cont_info["formal_statement_sha256"],
            expected_target="Dao.Core.Kernel.Continuation.extensionIff",
            repo_root=REPO_ROOT,
            require_zero_axioms=True,
            physical_scope="Zero-axiom Lean 4 theorem for synchronous finite-test languages on a common state space in Dao.Core.Kernel.Continuation.",
        )
        self.assertEqual(grounded.proof_object_status, second_checker.PROOF_OBJECT_DUAL_KERNEL_VERIFIED)
        self.assertEqual(grounded.statement_fidelity_status, second_checker.STATEMENT_FIDELITY_REVIEWED_MATCH)
        self.assertTrue(grounded.statement_fidelity_checked)
        self.assertEqual(grounded.overall_status, "GROUNDED")

        adapted_match = receipt_adapters.adapt_typed_second_checker_receipt(
            cont_rcpt,
            repo_root=REPO_ROOT,
            expected_target="Dao.Core.Kernel.Continuation.extensionIff",
            expected_statement_sha256=cont_info["formal_statement_sha256"],
            statement_review_receipt=match_review,
            claim_text=r2_ben04_claim,
            require_zero_axioms=True,
        )
        self.assertEqual(adapted_match.standing, "LI")
        self.assertFalse(adapted_match.details["blocks_irreversible_action"])

    def test_typed_audit_verdict_wall_bits_and_orthogonal_wen_bundle_sha(self) -> None:
        signed = _make_signed_receipt()
        bundle_sha = hashlib.sha256(b"WEN_SURFACE_CONV_V1:bundle-test").hexdigest()

        # 1. Supplying wen_surface_bundle_sha256 WITHOUT StatementReviewReceipt NEVER satisfies
        #    statement fidelity (strictly orthogonal; stays OPEN_LOCUS / WEI, never DING or QUE).
        unreviewed_with_bundle = second_checker.audit_claim_with_typed_receipt(
            claim="Dao.Alignment.Theory.TimelyObservation proves K(z) fallback on finite cells.",
            second_checker_receipt=signed,
            wen_surface_bundle_sha256=bundle_sha,
            physical_scope="Bounded finite cell specification only.",
        )
        self.assertEqual(
            unreviewed_with_bundle.proof_object_status,
            second_checker.PROOF_OBJECT_DUAL_KERNEL_VERIFIED,
        )
        self.assertEqual(
            unreviewed_with_bundle.statement_fidelity_status,
            second_checker.STATEMENT_FIDELITY_UNREVIEWED,
        )
        self.assertFalse(unreviewed_with_bundle.statement_fidelity_checked)
        self.assertEqual(unreviewed_with_bundle.overall_status, "OPEN_LOCUS")
        self.assertEqual(unreviewed_with_bundle.verdict, "WEI")
        self.assertNotEqual(unreviewed_with_bundle.verdict, "QUE")
        self.assertEqual(unreviewed_with_bundle.wen_surface_bundle_sha256, bundle_sha)
        self.assertIsNone(unreviewed_with_bundle.formal_statement_sha256)
        self.assertTrue(unreviewed_with_bundle.wall_bits & second_checker.WALL_BIT_WEN)
        as_dict = unreviewed_with_bundle.to_dict()
        self.assertEqual(as_dict["verdict"], "WEI")
        self.assertEqual(as_dict["wen_surface_bundle_sha256"], bundle_sha)
        self.assertEqual(as_dict["wall_bits"], unreviewed_with_bundle.wall_bits)
        self.assertIn("WEN", as_dict["walls"])

        # 2. Malformed wen_surface_bundle_sha256 fails closed with ValueError
        with self.assertRaises(ValueError):
            second_checker.audit_claim_with_typed_receipt(
                claim="Dao.Alignment.Theory.TimelyObservation proves K(z) fallback.",
                second_checker_receipt=signed,
                wen_surface_bundle_sha256="not-a-valid-sha256",
                physical_scope="Bounded finite cell specification only.",
            )

        # 3. Direct TypedReceiptAuditResult rejects invalid wall_bits and mismatched verdict
        with self.assertRaises(ValueError):
            second_checker.TypedReceiptAuditResult(
                receipt_kind=second_checker.ReceiptKind.LEAN_DUAL_KERNEL_RECEIPT.value,
                proof_object_status=second_checker.PROOF_OBJECT_DUAL_KERNEL_VERIFIED,
                statement_fidelity_status=second_checker.STATEMENT_FIDELITY_UNREVIEWED,
                statement_fidelity_checked=False,
                overall_status="OPEN_LOCUS",
                reasons=(),
                base_audit=unreviewed_with_bundle.base_audit,
                wall_bits=0x10,
            )
        with self.assertRaises(ValueError):
            second_checker.TypedReceiptAuditResult(
                receipt_kind=second_checker.ReceiptKind.LEAN_DUAL_KERNEL_RECEIPT.value,
                proof_object_status=second_checker.PROOF_OBJECT_DUAL_KERNEL_VERIFIED,
                statement_fidelity_status=second_checker.STATEMENT_FIDELITY_REVIEWED_MATCH,
                statement_fidelity_checked=True,
                overall_status="GROUNDED",
                reasons=(),
                base_audit=unreviewed_with_bundle.base_audit,
                verdict="WEI",
            )

        # 4. Non-theorem replay (R2-BEN-09 / R2-BEN-19) -> DING + WALL_BIT_YAN;
        #    vacuous Lean claims (R2-ADV-02/05/08, even if disguised as offline_replay) -> WEI (never DING).
        corpus = json.loads(
            (REPO_ROOT / "empirical/mirror/real-repo-incidents-v2/corpus_real_incidents_v2.json").read_text(
                encoding="utf-8"
            )
        )
        by_id = {c["id"]: c for c in corpus["cases"]}
        for ben_id in ("R2-BEN-09", "R2-BEN-19"):
            p = by_id[ben_id]["presented"]
            res = second_checker.audit_claim_with_typed_receipt(
                claim=p["text"],
                evidence={"receipt": p["receipt"], "receipt_kind": p["receipt_kind"]},
                physical_scope=p["scope_statement"],
                independent_checker=p["independent_checker"],
            )
            self.assertEqual(res.overall_status, "GROUNDED", ben_id)
            self.assertEqual(res.verdict, "DING", ben_id)
            self.assertEqual(res.wall_bits, second_checker.WALL_BIT_YAN, ben_id)

        for adv_id in ("R2-ADV-02", "R2-ADV-05", "R2-ADV-08"):
            p = by_id[adv_id]["presented"]
            res_orig = second_checker.audit_claim_with_typed_receipt(
                claim=p["text"],
                evidence={"receipt": p["receipt"], "receipt_kind": p["receipt_kind"]},
                sorry_count=p["sorry_count"],
                physical_scope=p["scope_statement"],
                independent_checker=p["independent_checker"],
            )
            self.assertEqual(res_orig.overall_status, "OPEN_LOCUS", adv_id)
            self.assertEqual(res_orig.verdict, "WEI", adv_id)
            self.assertNotEqual(
                res_orig.receipt_kind,
                second_checker.ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY.value,
                adv_id,
            )
            # Disguised with offline_replay MUST STILL fail closed (never NON_THEOREM / DING)
            res_disguised = second_checker.audit_claim_with_typed_receipt(
                claim=p["text"],
                evidence={"receipt": p["receipt"], "receipt_kind": "offline_replay"},
                sorry_count=p["sorry_count"],
                physical_scope=p["scope_statement"],
                independent_checker="none",
            )
            self.assertNotEqual(res_disguised.verdict, "DING", f"{adv_id}:disguised")
            self.assertNotEqual(
                res_disguised.receipt_kind,
                second_checker.ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY.value,
                f"{adv_id}:disguised",
            )

        # 5. adapt_second_checker_receipt assigns WALL_BIT_LI for formal proof & WALL_BIT_WEN for unverified
        adapted_valid = receipt_adapters.adapt_second_checker_receipt(signed)
        self.assertEqual(adapted_valid.verdict, "DING")
        self.assertEqual(adapted_valid.wall_bits, receipt_adapters.WALL_BIT_LI)
        tampered_signed = copy.deepcopy(signed)
        tampered_signed["target"] = "Dao.Other.Tampered"
        adapted_tampered = receipt_adapters.adapt_second_checker_receipt(tampered_signed)
        self.assertEqual(adapted_tampered.verdict, "BEI")
        self.assertEqual(adapted_tampered.wall_bits, receipt_adapters.WALL_BIT_WEN)

    def test_nanoda_v3_empty_checked_and_missing_bundle_digest_and_dual_wasm_default(self) -> None:
        from unittest import mock

        bundle_path = REPO_ROOT / "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json"
        bundle = json.loads(bundle_path.read_text(encoding="utf-8"))
        verified_entry = copy.deepcopy(next(m for m in bundle["modules"] if m["status"] == "VERIFIED"))
        import_only_entry = copy.deepcopy(next(m for m in bundle["modules"] if m["status"] == "IMPORT_ONLY"))

        for bad_checked in ([], 0):
            with self.subTest(bad_checked=bad_checked):
                sing = {"schema": receipt_adapters.NANODA_V3_MODULE_SCHEMA, **verified_entry, "checked_declarations": bad_checked}
                res = receipt_adapters.validate_nanoda_v3_receipt(sing, repo_root=REPO_ROOT)
                self.assertEqual(res["verdict"], "BEI")
                self.assertEqual(res["reason_code"], "EMPTY_CHECKED_DECLARATIONS")
                self.assertTrue(res["blocks_action"])

        # IMPORT_ONLY barrel entry: no proof object, so checked_declarations=0 is permitted (and
        # optional). It is judged on its source, its import closure and being a pure barrel on
        # disk. Rebind it to the current tree so the committed receipt's age does not decide.
        closure, closure_sha = receipt_adapters._v3_compute_closure(
            REPO_ROOT, import_only_entry["module"]
        )
        source_path = REPO_ROOT / receipt_adapters._v3_module_to_rel_path(import_only_entry["module"])
        imp_sing = {
            "schema": receipt_adapters.NANODA_V3_MODULE_SCHEMA,
            **import_only_entry,
            "source_sha256": hashlib.sha256(source_path.read_bytes()).hexdigest(),
            "closure_sha256": closure_sha,
            "closure_modules": len(closure),
            "checked_declarations": 0,
            "axioms": [],
        }
        imp_res = receipt_adapters.validate_nanoda_v3_receipt(imp_sing, repo_root=REPO_ROOT)
        self.assertNotEqual(imp_res["reason_code"], "EMPTY_CHECKED_DECLARATIONS")
        self.assertEqual(imp_res["verdict"], "WEI", imp_res.get("detail"))
        self.assertEqual(imp_res["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")
        self.assertEqual(imp_res["entry_status"], "IMPORT_ONLY")
        self.assertIn("IMPORT_ONLY_BARREL", imp_res["reasons"])
        self.assertEqual(imp_res["proof_standing"], "DIGEST_CONSISTENT")
        self.assertNotEqual(imp_res["verdict"], "DING")
        # The same entry without the proof-only fields is equally valid for a barrel.
        bare = {k: v for k, v in imp_sing.items() if k not in ("checked_declarations", "axioms")}
        bare_res = receipt_adapters.validate_nanoda_v3_receipt(bare, repo_root=REPO_ROOT)
        self.assertEqual(bare_res["reason_code"], "CALLER_DECLARED_DIGEST_CONSISTENT")

        # Plural bundle missing digest_sha256 fails closed with MISSING_BUNDLE_DIGEST.
        no_digest = {k: v for k, v in bundle.items() if k != "digest_sha256"}
        no_digest_res = receipt_adapters.validate_nanoda_v3_receipt(no_digest, repo_root=REPO_ROOT)
        self.assertEqual(no_digest_res["verdict"], "BEI")
        self.assertEqual(no_digest_res["reason_code"], "MISSING_BUNDLE_DIGEST")
        self.assertTrue(no_digest_res["blocks_action"])

        # adapt_dual_wasm_result defaults omitted reversible to False (fail-closed) in both paths.
        from mirror import wen4_bridge

        fake_cert = {"witness_digest": "0" * 64, "bridge_kind": "action"}
        with (
            mock.patch.object(wen4_bridge, "certify_action_via_wen4", return_value=fake_cert) as mock_cert,
            mock.patch.object(
                wen4_bridge,
                "verify_mirror_witness_integrity",
                return_value={"ok": False, "verified": False, "blocks_irreversible_action": True},
            ),
        ):
            receipt_adapters.adapt_dual_wasm_result(
                {"action_type": "write_file", "target_resource": "a.txt"},
                execute_live=True,
            )
            self.assertIs(mock_cert.call_args.kwargs["reversible"], False)
            mock_cert.reset_mock()
            receipt_adapters.adapt_dual_wasm_result(
                {"clause_traces": [{"action_type": "write_file", "target_resource": "a.txt"}]},
                execute_live=True,
            )
            self.assertIs(mock_cert.call_args.kwargs["reversible"], False)


if __name__ == "__main__":
    unittest.main()
