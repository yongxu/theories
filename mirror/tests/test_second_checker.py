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
    target: str = "Dao.Alignment.TimelyObservation",
    source_path: str = "formal/Dao/Alignment/TimelyObservation.lean",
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


class SecondCheckerTests(unittest.TestCase):
    def test_ast_zero_bare_asserts_and_zero_float_literals(self) -> None:
        targets = (
            REPO_ROOT / "mirror" / "second_checker.py",
            REPO_ROOT / "mirror" / "receipt_adapters.py",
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
        freeze_path = REPO_ROOT / "empirical" / "mirror" / "real-repo-incidents-v2" / "FREEZE-SPEC.json"
        freeze = json.loads(freeze_path.read_text(encoding="utf-8"))
        expected_sha = freeze["frozen_files_sha256"]["mirror/mirror_core.py"]
        actual_sha = second_checker.sha256_file(REPO_ROOT / "mirror" / "mirror_core.py")
        self.assertEqual(actual_sha, expected_sha)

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
            evidence={"lean_check": "lake env leanchecker Dao.Alignment.TimelyObservation passed (0 sorry)."},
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
            expected_target="Dao.Alignment.TimelyObservation",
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
            target="Dao.Analysis.Blackwell",
            source_path="formal/Dao/Analysis/Blackwell.lean",
            declarations=["Dao.Analysis.Blackwell.dominatesIff"],
            checked_declarations_count=24360,
            permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
            axioms_observed=["Classical.choice", "Quot.sound", "propext"],
        )
        self.assertTrue(
            second_checker.verify_second_checker_receipt(
                mathlib_receipt,
                expected_target="Dao.Analysis.Blackwell.dominatesIff",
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
            expected_target="Dao.Alignment.GatedRuntime",
        )
        self.assertFalse(mismatch_ver.valid)
        self.assertEqual(mismatch_ver.error_code, "TARGET_MISMATCH")

        # 5. On-disk staleness detection when source .lean changes
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp)
            lean_file = tmp_root / "formal" / "Dao" / "Alignment" / "TimelyObservation.lean"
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
            {"nanoda_bin": "ok", "verified": True, "target": "Dao.Alignment.TimelyObservation"}
        )
        self.assertFalse(static_report.verified)
        self.assertEqual(static_report.trust_level, "UNVERIFIED_PROSE")
        self.assertEqual(static_report.standing, "WEI")

        # Valid receipt bound via load_receipts_from_bundle upgrades probe_statement_fidelity
        real_src_sha = second_checker.sha256_file(
            REPO_ROOT / "formal" / "Dao" / "Alignment" / "TimelyObservation.lean"
        )
        receipt = _make_signed_receipt(
            target="Dao.Alignment.TimelyObservation",
            source_sha256=real_src_sha,
            declarations=["Dao.Alignment.TimelyObservation.commonActionEliminatesProbeNeed"],
        )
        bundle = receipt_adapters.load_receipts_from_bundle(
            [{"adapter": "second_checker", "receipt": receipt, "require_zero_axioms": True}],
            REPO_ROOT,
        )
        self.assertEqual(len(bundle), 1)
        self.assertEqual(bundle[0].trust_level, "INDEPENDENT_DUAL_KERNEL")
        self.assertEqual(bundle[0].standing, "LI")
        self.assertTrue(bundle[0].verified)

        # Matching target upgrades fidelity probe to PREMISE_SCOPED (LI)
        fid_match = thermometer.probe_statement_fidelity(
            "Scoped theorem holds within Cell B q z.",
            ["CommonOK B q OK z a"],
            "Dao.Alignment.TimelyObservation",
            independent_checker="nanoda_bin",
            receipts=bundle,
        )
        self.assertTrue(fid_match["dual_independent_verified"])
        self.assertEqual(fid_match["status"], "PREMISE_SCOPED")
        self.assertEqual(fid_match["standing"], "LI")

        # Wrong target MUST NOT be promoted by unrelated receipt
        fid_other = thermometer.probe_statement_fidelity(
            "Scoped theorem holds on other module.",
            ["h1"],
            "Dao.Alignment.GatedRuntime",
            independent_checker="nanoda_bin",
            receipts=bundle,
        )
        self.assertFalse(fid_other["dual_independent_verified"])
        self.assertEqual(fid_other["status"], "SINGLE_KERNEL_SCOPE_OPEN")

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
            physical_scope="Bounded to finite state space in Dao.Core.Continuation only.",
        )
        self.assertEqual(lean_single.proof_status, "MACHINE_CHECKED_SINGLE_KERNEL")
        self.assertEqual(lean_single.overall_status, "OPEN_LOCUS")

        # Signed second-checker receipt promotes bounded claim to VERIFIED_INDEPENDENT_KERNEL | GROUNDED,
        # while omitted physical_scope still surfaces FORMAL_PHYSICAL_GAP!
        signed = _make_signed_receipt()
        grounded = second_checker.audit_claim_with_second_checker(
            claim="Dao.Alignment.TimelyObservation proves K(z) common fallback eliminates probe need on finite cells.",
            evidence={"second_checker_receipt": signed},
            sorry_count=0,
            physical_scope="Bounded to explicitly supplied (B, q, OK, deadline, agency) specification only.",
        )
        self.assertEqual(grounded.proof_status, "VERIFIED_INDEPENDENT_KERNEL")
        self.assertEqual(grounded.overall_status, "GROUNDED")
        self.assertTrue(any(c.reason_code == "VERIFIED_INDEPENDENT_KERNEL" for c in grounded.claims))

        no_scope = second_checker.audit_claim_with_second_checker(
            claim="Dao.Alignment.TimelyObservation proves K(z) common fallback.",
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
            "Dao.Core.Continuation",
            declarations=["Dao.Core.Continuation.extensionIff"],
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
                "Dao.Core.Continuation",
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
                expected_target="Dao.Core.Continuation",
                require_zero_axioms=True,
            )
            self.assertTrue(ver.valid, ver.note)

            adapted = receipt_adapters.adapt_second_checker_receipt(
                live_rcpt,
                repo_root=REPO_ROOT,
                expected_target="Dao.Core.Continuation",
                require_zero_axioms=True,
            )
            self.assertEqual(adapted.trust_level, "INDEPENDENT_DUAL_KERNEL")
            self.assertEqual(adapted.standing, "LI")
            self.assertTrue(adapted.verified)

            audited = second_checker.audit_claim_with_second_checker(
                claim="Dao.Core.Continuation.extensionIff reduces arbitrary interleavings to single-step old-equivalent pairs.",
                second_checker_receipt=live_rcpt,
                repo_root=REPO_ROOT,
                expected_target="Dao.Core.Continuation",
                require_zero_axioms=True,
                physical_scope="Bounded to finite-test synchronous state-space model in Dao.Core.Continuation only.",
            )
            self.assertEqual(audited.proof_status, "VERIFIED_INDEPENDENT_KERNEL")
            self.assertEqual(audited.overall_status, "GROUNDED")


if __name__ == "__main__":
    unittest.main()
