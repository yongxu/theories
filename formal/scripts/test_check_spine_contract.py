#!/usr/bin/env python3
"""Unit tests for `formal/scripts/check_spine_contract.py`."""
from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_spine_contract as csc  # noqa: E402

REPO_ROOT = SCRIPTS_DIR.parents[1]


class TestCheckSpineContract(unittest.TestCase):
    def setUp(self) -> None:
        self.contract_path = REPO_ROOT / csc.CONTRACT_REL
        self.spine_path = REPO_ROOT / csc.SPINE_REL
        self.real_text = self.contract_path.read_text(encoding="utf-8")

    def test_real_contract_passes(self) -> None:
        errors = csc.check_repo(REPO_ROOT)
        self.assertEqual(errors, [], f"expected zero errors on real spine contract, got: {errors}")
        ext_errors = csc.check_extension_repo(REPO_ROOT)
        self.assertEqual(
            ext_errors, [], f"expected zero errors on real extension contract, got: {ext_errors}"
        )
        spine_pin, s_errs = csc.load_comparator_manifest(
            REPO_ROOT, csc.SPINE_MANIFEST_REL, contract_rel=csc.CONTRACT_REL
        )
        self.assertEqual(s_errs, [])
        self.assertIsNotNone(spine_pin)
        self.assertEqual(len(spine_pin["declarations"]), 22)

        ext_pin, e_errs = csc.load_comparator_manifest(
            REPO_ROOT, csc.EXTENSION_MANIFEST_REL, contract_rel=csc.EXTENSION_CONTRACT_REL
        )
        self.assertEqual(e_errs, [])
        self.assertIsNotNone(ext_pin)
        self.assertEqual(len(ext_pin["declarations"]), 114)

        self.assertEqual(csc.main(["--root", str(REPO_ROOT), "--quiet"]), 0)
        out = io.StringIO()
        err = io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            rc = csc.main(["--root", str(REPO_ROOT), "--require-extension"])
        self.assertEqual(rc, 0, f"stderr={err.getvalue()!r}")
        self.assertIn("22 pinned flagship spine bindings", out.getvalue())
        self.assertIn("114 pinned extension bindings", out.getvalue())

    def test_injected_sorry_fails(self) -> None:
        tampered = self.real_text.replace(
            "@Dao.Alignment.Spine.lockInDichotomyOnSpine",
            "sorry",
            1,
        )
        errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
        self.assertTrue(
            any("forbidden token 'sorry'" in e for e in errors),
            f"expected forbidden sorry diagnostic, got: {errors}",
        )

    def test_injected_admit_and_native_decide_fail(self) -> None:
        for tok in ("admit", "native_decide", "unsafe"):
            tampered = self.real_text.replace(
                "@Dao.Alignment.Spine.lockInDichotomyOnSpine",
                tok,
                1,
            )
            errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
            self.assertTrue(
                any(f"forbidden token '{tok}'" in e for e in errors),
                f"expected forbidden {tok} diagnostic, got: {errors}",
            )

    def test_injected_axiom_fails(self) -> None:
        tampered = self.real_text + "\naxiom injectedFakeAxiom : False\n"
        errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
        self.assertTrue(
            any("forbidden token 'axiom'" in e for e in errors),
            f"expected forbidden axiom diagnostic, got: {errors}",
        )

    def test_weakened_signature_fails(self) -> None:
        # Quietly weaken `↔` to `→` in lockInDichotomyOnSpine
        old_fragment = "((∃ T, Locked p (compoundingTraj p defectSched s₀ T)) ↔ p.counterStep < p.reinvest)"
        self.assertIn(old_fragment, self.real_text)
        weakened = self.real_text.replace(
            old_fragment,
            "((∃ T, Locked p (compoundingTraj p defectSched s₀ T)) → p.counterStep < p.reinvest)",
            1,
        )
        errors = csc.check_contract_text(weakened, spine_path=self.spine_path)
        self.assertTrue(
            any("signature drift on 'challenge_lockInDichotomyOnSpine'" in e for e in errors),
            f"expected signature drift diagnostic, got: {errors}",
        )
        self.assertTrue(
            any("contract file SHA-256 drift" in e for e in errors),
            f"expected file SHA-256 drift diagnostic, got: {errors}",
        )

    def test_missing_binding_fails(self) -> None:
        # Delete the challenge_lockInDichotomyOnSpine theorem block
        target_block = (
            "theorem challenge_lockInDichotomyOnSpine :\n"
            "    ∀ (p : CompoundingParams) (defectSched : Nat → Bool) (s₀ : CompoundingState),\n"
            "      ¬ Locked p s₀ → Wins s₀ →\n"
            "      ((∃ T, Locked p (compoundingTraj p defectSched s₀ T)) ↔ p.counterStep < p.reinvest) :=\n"
            "  @Dao.Alignment.Spine.lockInDichotomyOnSpine\n"
        )
        self.assertIn(target_block, self.real_text)
        dropped = self.real_text.replace(target_block, "", 1)
        errors = csc.check_contract_text(dropped, spine_path=self.spine_path)
        self.assertTrue(
            any("missing pinned challenge binding 'challenge_lockInDichotomyOnSpine'" in e for e in errors),
            f"expected missing binding diagnostic, got: {errors}",
        )

    def test_wrong_target_or_tactic_body_fails(self) -> None:
        wrong_target = self.real_text.replace(
            "@Dao.Alignment.Spine.lockInDichotomyOnSpine",
            "@Dao.Alignment.Spine.releaseWindowVsObservationLag",
            1,
        )
        errors = csc.check_contract_text(wrong_target, spine_path=self.spine_path)
        self.assertTrue(
            any("binds '@Dao.Alignment.Spine.releaseWindowVsObservationLag'" in e for e in errors),
            f"expected wrong target diagnostic, got: {errors}",
        )

        tactic_body = self.real_text.replace(
            "@Dao.Alignment.Spine.lockInDichotomyOnSpine",
            "by exact @Dao.Alignment.Spine.lockInDichotomyOnSpine",
            1,
        )
        errors2 = csc.check_contract_text(tactic_body, spine_path=self.spine_path)
        self.assertTrue(
            any("body must be exact '@Dao.Alignment.Spine.lockInDichotomyOnSpine'" in e for e in errors2),
            f"expected tactic body rejection, got: {errors2}",
        )

    def test_pre_colon_binder_rejected(self) -> None:
        shifted = self.real_text.replace(
            "theorem challenge_lockInDichotomyOnSpine :",
            "theorem challenge_lockInDichotomyOnSpine (h : False) :",
            1,
        )
        errors = csc.check_contract_text(shifted, spine_path=self.spine_path)
        self.assertTrue(
            any("no pre-colon binders" in e for e in errors),
            f"expected pre-colon binder rejection, got: {errors}",
        )

    def test_forbidden_imports_rejected(self) -> None:
        for bad_imp in ("import Mathlib.Data.Nat.Basic", "import Lean"):
            tampered = bad_imp + "\n" + self.real_text
            errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
            self.assertTrue(
                any("forbidden import" in e for e in errors),
                f"expected forbidden import diagnostic for {bad_imp!r}, got: {errors}",
            )

    def test_disallowed_helper_def_rejected(self) -> None:
        tampered = self.real_text.replace(
            "end Dao.Test.SpineChallengeContract",
            "def helperBypass : Nat := 0\n\nend Dao.Test.SpineChallengeContract",
            1,
        )
        errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
        self.assertTrue(
            any("disallowed declaration keyword 'def'" in e for e in errors),
            f"expected disallowed def diagnostic, got: {errors}",
        )

    def test_disallowed_set_option_and_indented_decl_rejected(self) -> None:
        bad_opt = self.real_text.replace(
            "set_option autoImplicit false",
            "set_option autoImplicit false\nset_option debug.skipKernelTC true",
            1,
        )
        errors = csc.check_contract_text(bad_opt, spine_path=self.spine_path)
        self.assertTrue(
            any("disallowed set_option 'set_option debug.skipKernelTC true'" in e for e in errors),
            f"expected disallowed set_option diagnostic, got: {errors}",
        )

        indented = self.real_text.replace(
            "universe u v w x y z",
            "universe u v w x y z\n  theorem sneaky : True := trivial",
            1,
        )
        errors2 = csc.check_contract_text(indented, spine_path=self.spine_path)
        self.assertTrue(
            any("<indented:theorem>" in e for e in errors2),
            f"expected indented theorem rejection, got: {errors2}",
        )

    def test_comment_scrubbing_avoids_token_false_positive_but_catches_file_drift(self) -> None:
        tampered = self.real_text + "\n-- harmless note mentioning sorry and axiom in a comment\n"
        errors = csc.check_contract_text(tampered, spine_path=self.spine_path)
        self.assertFalse(
            any("forbidden token" in e for e in errors),
            f"comment text should not trigger forbidden token error: {errors}",
        )
        self.assertTrue(
            any("contract file SHA-256 drift" in e for e in errors),
            f"unpinned comment edit must still trigger file SHA-256 drift: {errors}",
        )
        self.assertTrue(
            any("audit_comparator_readiness.py --write-manifest" in e for e in errors),
            f"drift diagnostic should mention --write-manifest remediation: {errors}",
        )

    def test_declaration_order_mismatch_fails(self) -> None:
        pin, errs = csc.load_comparator_manifest(
            REPO_ROOT, csc.SPINE_MANIFEST_REL, contract_rel=csc.CONTRACT_REL
        )
        self.assertEqual(errs, [])
        self.assertIsNotNone(pin)
        items = list(pin["declarations"].items())
        items[0], items[1] = items[1], items[0]
        swapped_pin = dict(pin)
        swapped_pin["declarations"] = dict(items)
        errors = csc.check_contract_text(
            self.real_text, manifest=swapped_pin, spine_path=self.spine_path
        )
        self.assertTrue(
            any("theorem declaration order does not match" in e for e in errors),
            f"expected declaration order mismatch diagnostic, got: {errors}",
        )

    def test_load_comparator_manifest_fail_closed(self) -> None:
        good_sha = "a" * 64
        good_sig = "b" * 64
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mrel = csc.SPINE_MANIFEST_REL
            mpath = root / mrel
            mpath.parent.mkdir(parents=True, exist_ok=True)

            # Missing file
            pin, errs = csc.load_comparator_manifest(root, mrel, contract_rel=csc.CONTRACT_REL)
            self.assertIsNone(pin)
            self.assertTrue(any("missing comparator manifest file" in e for e in errs))

            bad_cases: list[tuple[str, str, str]] = [
                ("invalid_json", "{broken", "invalid JSON manifest"),
                (
                    "duplicate_json_key",
                    f'{{"contract_sha256": "{good_sha}", "contract_sha256": "{good_sha}", "theorems": []}}',
                    "duplicate JSON key",
                ),
                ("root_array", "[]", "manifest root must be a JSON object"),
                (
                    "bad_contract_sha_len",
                    json.dumps({"contract_sha256": "abc", "theorems": []}),
                    "64-char lowercase hex",
                ),
                (
                    "bad_contract_sha_upper",
                    json.dumps({"contract_sha256": "A" * 64, "theorems": []}),
                    "64-char lowercase hex",
                ),
                (
                    "theorems_not_list",
                    json.dumps({"contract_sha256": good_sha, "theorems": {}}),
                    "'theorems' must be a JSON array",
                ),
                (
                    "theorems_empty",
                    json.dumps({"contract_sha256": good_sha, "theorems": []}),
                    "non-empty JSON array",
                ),
                (
                    "theorem_not_dict",
                    json.dumps({"contract_sha256": good_sha, "theorems": ["bad"]}),
                    "must be a JSON object",
                ),
                (
                    "empty_challenge_decl",
                    json.dumps({
                        "contract_sha256": good_sha,
                        "theorems": [{"challenge_decl": "", "target_decl": "T", "signature_sha256": good_sig}],
                    }),
                    "challenge_decl must be a non-empty string",
                ),
                (
                    "duplicate_challenge_decl",
                    json.dumps({
                        "contract_sha256": good_sha,
                        "theorems": [
                            {"challenge_decl": "M.challenge_a", "target_decl": "T1", "signature_sha256": good_sig},
                            {"challenge_decl": "M.challenge_a", "target_decl": "T2", "signature_sha256": good_sig},
                        ],
                    }),
                    "duplicate challenge_decl",
                ),
                (
                    "short_name_collision",
                    json.dumps({
                        "contract_sha256": good_sha,
                        "theorems": [
                            {"challenge_decl": "M1.challenge_a", "target_decl": "T1", "signature_sha256": good_sig},
                            {"challenge_decl": "M2.challenge_a", "target_decl": "T2", "signature_sha256": good_sig},
                        ],
                    }),
                    "duplicate challenge_decl 'challenge_a'",
                ),
                (
                    "wrong_challenge_module_prefix",
                    json.dumps({
                        "challenge_module": "Dao.Test.SpineChallengeContract",
                        "contract_sha256": good_sha,
                        "theorems": [
                            {"challenge_decl": "Other.Mod.challenge_a", "target_decl": "T1", "signature_sha256": good_sig},
                        ],
                    }),
                    "does not start with challenge_module prefix",
                ),
                (
                    "empty_target_decl",
                    json.dumps({
                        "contract_sha256": good_sha,
                        "theorems": [{"challenge_decl": "M.challenge_a", "target_decl": "", "signature_sha256": good_sig}],
                    }),
                    "target_decl must be a non-empty string",
                ),
                (
                    "bad_signature_sha",
                    json.dumps({
                        "contract_sha256": good_sha,
                        "theorems": [{"challenge_decl": "M.challenge_a", "target_decl": "T1", "signature_sha256": "xyz"}],
                    }),
                    "signature_sha256 must be a 64-char lowercase hex",
                ),
            ]
            for label, payload, expected_msg in bad_cases:
                with self.subTest(case=label):
                    mpath.write_text(payload, encoding="utf-8")
                    got_pin, got_errs = csc.load_comparator_manifest(
                        root, mrel, contract_rel=csc.CONTRACT_REL
                    )
                    self.assertIsNone(got_pin)
                    self.assertTrue(
                        any(expected_msg in e for e in got_errs),
                        f"[{label}] expected {expected_msg!r} in {got_errs}",
                    )

            # check_repo fails closed when manifest is invalid
            cpath = root / csc.CONTRACT_REL
            cpath.parent.mkdir(parents=True, exist_ok=True)
            cpath.write_text(self.real_text, encoding="utf-8")
            mpath.write_text("{bad", encoding="utf-8")
            repo_errs = csc.check_repo(root, check_spine=False)
            self.assertTrue(any("invalid JSON manifest" in e for e in repo_errs))

            # check_extension_repo fails closed when manifest is missing
            ext_path = root / csc.EXTENSION_CONTRACT_REL
            ext_path.parent.mkdir(parents=True, exist_ok=True)
            ext_path.write_text(TestExtensionChallengeContract.SAMPLE_EXT_CONTRACT, encoding="utf-8")
            ext_errs = csc.check_extension_repo(root, check_targets=False)
            self.assertTrue(any("missing comparator manifest file" in e for e in ext_errs))


class TestExtensionChallengeContract(unittest.TestCase):
    """Standalone fixture tests for Tier-E direct-module ExtensionChallengeContract."""

    SAMPLE_EXT_CONTRACT = (
        "import Dao.Core.Structure.FalsifiabilityBoundary\n"
        "import Dao.Alignment.Theory.AsyncStrategicCompat\n"
        "\n"
        "set_option autoImplicit false\n"
        "set_option genInjectivity false\n"
        "set_option backward.match.sparseCases false\n"
        "\n"
        "namespace Dao.Test.ExtensionChallengeContract\n"
        "\n"
        "theorem challenge_insulatesIffDense :\n"
        "    ∀ (p : Prop), p ↔ p :=\n"
        "  @Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense\n"
        "\n"
        "theorem challenge_nestedTheorem :\n"
        "    ∀ (p : Prop), p → p :=\n"
        "  @Dao.Alignment.Theory.AsyncStrategicCompat.Sub.nestedTheorem\n"
        "\n"
        "end Dao.Test.ExtensionChallengeContract\n"
    )

    def _build_fixture_repo(self, root: Path, contract_text: str | None = None) -> dict:
        text = self.SAMPLE_EXT_CONTRACT if contract_text is None else contract_text
        ext_path = root / csc.EXTENSION_CONTRACT_REL
        ext_path.parent.mkdir(parents=True, exist_ok=True)
        ext_path.write_text(text, encoding="utf-8")

        core_mod = root / "formal/Dao/Core/Structure/FalsifiabilityBoundary.lean"
        core_mod.parent.mkdir(parents=True, exist_ok=True)
        core_mod.write_text(
            "namespace Dao.Core.Structure.FalsifiabilityBoundary\n"
            "theorem insulatesIffDense (p : Prop) : p ↔ p := Iff.rfl\n"
            "private theorem hiddenHelper : True := trivial\n"
            "end Dao.Core.Structure.FalsifiabilityBoundary\n",
            encoding="utf-8",
        )

        align_mod = root / "formal/Dao/Alignment/Theory/AsyncStrategicCompat.lean"
        align_mod.parent.mkdir(parents=True, exist_ok=True)
        align_mod.write_text(
            "namespace Dao.Alignment.Theory.AsyncStrategicCompat\n"
            "namespace Sub\n"
            "section Inner\n"
            "end Inner\n"
            "theorem nestedTheorem (p : Prop) : p → p := id\n"
            "end Sub\n"
            "end Dao.Alignment.Theory.AsyncStrategicCompat\n",
            encoding="utf-8",
        )

        manifest, errs = csc.build_extension_manifest(text)
        self.assertEqual(errs, [], f"fixture contract failed to parse: {errs}")
        return manifest

    def test_valid_extension_contract_and_manifest_round_trip(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            manifest = self._build_fixture_repo(root)
            errors = csc.check_extension_repo(root, manifest=manifest, check_targets=True)
            self.assertEqual(errors, [], f"expected zero errors, got: {errors}")

            out = io.StringIO()
            err = io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc = csc.main(["--root", str(root), "--print-extension-manifest"])
            self.assertEqual(rc, 0, f"stderr={err.getvalue()!r}")
            printed = json.loads(out.getvalue())
            self.assertEqual(printed, manifest)
            self.assertEqual(len(printed["declarations"]), 2)

            ext_manifest_json = {
                "challenge_module": csc.EXTENSION_NAMESPACE,
                "contract_sha256": manifest["file_sha256"],
                "theorems": [
                    {
                        "challenge_decl": f"{csc.EXTENSION_NAMESPACE}.{name}",
                        "target_decl": info["target"],
                        "signature_sha256": info["signature_sha256"],
                    }
                    for name, info in manifest["declarations"].items()
                ],
            }
            ext_manifest_path = root / csc.EXTENSION_MANIFEST_REL
            ext_manifest_path.parent.mkdir(parents=True, exist_ok=True)
            ext_manifest_path.write_text(json.dumps(ext_manifest_json, indent=2) + "\n", encoding="utf-8")

            out2 = io.StringIO()
            err2 = io.StringIO()
            with redirect_stdout(out2), redirect_stderr(err2):
                rc2 = csc.main(["--root", str(root), "--extension-only"])
            self.assertEqual(rc2, 0, f"stderr={err2.getvalue()!r}")
            self.assertIn(f"OK: {csc.EXTENSION_CONTRACT_REL}", out2.getvalue())
            self.assertIn("2 pinned extension bindings", out2.getvalue())

    def test_extension_hygiene_rejections(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            manifest = self._build_fixture_repo(root)

            cases = [
                (
                    "forbidden_token_sorry",
                    self.SAMPLE_EXT_CONTRACT.replace(
                        "@Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
                        "sorry",
                    ),
                    "forbidden token 'sorry'",
                ),
                (
                    "tactic_body",
                    self.SAMPLE_EXT_CONTRACT.replace(
                        "@Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
                        "by exact @Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
                    ),
                    "body must be exact",
                ),
                (
                    "mathlib_import",
                    "import Mathlib.Data.Nat.Basic\n" + self.SAMPLE_EXT_CONTRACT,
                    "forbidden import 'Mathlib.Data.Nat.Basic'",
                ),
                (
                    "quarantined_import",
                    "import Dao.Alignment.Quarantined.SharedPulse\n" + self.SAMPLE_EXT_CONTRACT,
                    "forbidden import 'Dao.Alignment.Quarantined.SharedPulse'",
                ),
                (
                    "core_meta_import",
                    "import Dao.Core.Meta\n" + self.SAMPLE_EXT_CONTRACT,
                    "forbidden import 'Dao.Core.Meta'",
                ),
                (
                    "spine_import",
                    "import Dao.Alignment.Spine\n" + self.SAMPLE_EXT_CONTRACT,
                    "forbidden import 'Dao.Alignment.Spine'",
                ),
                (
                    "spine_sub_import",
                    "import Dao.Alignment.Spine.Extra\n" + self.SAMPLE_EXT_CONTRACT,
                    "forbidden import 'Dao.Alignment.Spine.Extra'",
                ),
                (
                    "helper_def",
                    self.SAMPLE_EXT_CONTRACT.replace(
                        "end Dao.Test.ExtensionChallengeContract",
                        "def helper : Nat := 0\nend Dao.Test.ExtensionChallengeContract",
                    ),
                    "disallowed declaration keyword 'def'",
                ),
                (
                    "pre_colon_binder",
                    self.SAMPLE_EXT_CONTRACT.replace(
                        "theorem challenge_insulatesIffDense :",
                        "theorem challenge_insulatesIffDense (h : False) :",
                    ),
                    "no pre-colon binders",
                ),
                (
                    "wrong_namespace",
                    self.SAMPLE_EXT_CONTRACT.replace(
                        "namespace Dao.Test.ExtensionChallengeContract",
                        "namespace Dao.Test.WrongNamespace",
                    ),
                    "expected 'namespace Dao.Test.ExtensionChallengeContract'",
                ),
                (
                    "quarantined_target",
                    self.SAMPLE_EXT_CONTRACT.replace(
                        "@Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
                        "@Dao.Alignment.Quarantined.SharedPulse.someThm",
                    ),
                    "targets forbidden module",
                ),
                (
                    "spine_target",
                    self.SAMPLE_EXT_CONTRACT.replace(
                        "@Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
                        "@Dao.Alignment.Spine.someWrapper",
                    ),
                    "targets forbidden Spine wrapper",
                ),
                (
                    "non_matching_target_regex",
                    self.SAMPLE_EXT_CONTRACT.replace(
                        "@Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
                        "@Mathlib.Logic.Basic.iff_rfl",
                    ),
                    "body must be exact",
                ),
            ]

            for label, tampered, expected_msg in cases:
                with self.subTest(case=label):
                    errs = csc.check_extension_contract_text(
                        tampered, manifest=manifest, repo_root=root
                    )
                    self.assertTrue(
                        any(expected_msg in e for e in errs),
                        f"[{label}] expected {expected_msg!r} in {errs}",
                    )

    def test_extension_target_existence_and_privacy_checks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._build_fixture_repo(root)

            # Missing owning .lean file
            missing_mod = self.SAMPLE_EXT_CONTRACT.replace(
                "@Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
                "@Dao.Core.Structure.NoSuchModule.insulatesIffDense",
            )
            m_missing, _ = csc.build_extension_manifest(missing_mod)
            errs = csc.check_extension_contract_text(
                missing_mod, manifest=m_missing, repo_root=root
            )
            self.assertTrue(
                any("owning `.lean` file under formal/Dao/ not found" in e for e in errs),
                f"expected missing owning module error, got: {errs}",
            )

            # Missing theorem in existing owning .lean file
            missing_thm = self.SAMPLE_EXT_CONTRACT.replace(
                "@Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
                "@Dao.Core.Structure.FalsifiabilityBoundary.noSuchTheorem",
            )
            m_thm, _ = csc.build_extension_manifest(missing_thm)
            errs2 = csc.check_extension_contract_text(
                missing_thm, manifest=m_thm, repo_root=root
            )
            self.assertTrue(
                any("not found as a public theorem/lemma" in e for e in errs2),
                f"expected missing theorem error, got: {errs2}",
            )

            # Private theorem must not satisfy public target check
            priv_thm = self.SAMPLE_EXT_CONTRACT.replace(
                "@Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
                "@Dao.Core.Structure.FalsifiabilityBoundary.hiddenHelper",
            )
            m_priv, _ = csc.build_extension_manifest(priv_thm)
            errs3 = csc.check_extension_contract_text(
                priv_thm, manifest=m_priv, repo_root=root
            )
            self.assertTrue(
                any("not found as a public theorem/lemma" in e for e in errs3),
                f"expected private theorem rejection, got: {errs3}",
            )

    def test_extension_silent_drift_and_duplicate_target(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            manifest = self._build_fixture_repo(root)

            # Signature drift
            weakened = self.SAMPLE_EXT_CONTRACT.replace("p ↔ p", "p → p", 1)
            errs = csc.check_extension_contract_text(
                weakened, manifest=manifest, repo_root=root
            )
            self.assertTrue(
                any("signature drift on 'challenge_insulatesIffDense'" in e for e in errs),
                f"expected signature drift error, got: {errs}",
            )
            self.assertTrue(
                any("extension contract file SHA-256 drift" in e for e in errs),
                f"expected file SHA-256 drift error, got: {errs}",
            )

            # Comment-only edit still triggers file SHA-256 drift (no false positive on 'sorry')
            commented = self.SAMPLE_EXT_CONTRACT + "\n-- note mentioning sorry\n"
            errs_c = csc.check_extension_contract_text(
                commented, manifest=manifest, repo_root=root
            )
            self.assertFalse(any("forbidden token" in e for e in errs_c))
            self.assertTrue(
                any("extension contract file SHA-256 drift" in e for e in errs_c)
            )

            # Declaration order mismatch
            items = list(manifest["declarations"].items())
            items[0], items[1] = items[1], items[0]
            swapped = dict(manifest)
            swapped["declarations"] = dict(items)
            errs_o = csc.check_extension_contract_text(
                self.SAMPLE_EXT_CONTRACT, manifest=swapped, repo_root=root
            )
            self.assertTrue(
                any("extension theorem declaration order does not match" in e for e in errs_o),
                f"expected extension declaration order mismatch, got: {errs_o}",
            )

            # Unpinned extra declaration
            extra = self.SAMPLE_EXT_CONTRACT.replace(
                "end Dao.Test.ExtensionChallengeContract",
                "theorem challenge_extra : True := @Dao.Core.Structure.FalsifiabilityBoundary.extra\n"
                "end Dao.Test.ExtensionChallengeContract",
            )
            errs_e = csc.check_extension_contract_text(extra, manifest=manifest, repo_root=root)
            self.assertTrue(
                any("unpinned extension challenge declaration 'challenge_extra'" in e for e in errs_e),
                f"expected unpinned declaration error, got: {errs_e}",
            )

            # Duplicate target across two challenge declarations
            dup_target = self.SAMPLE_EXT_CONTRACT.replace(
                "@Dao.Alignment.Theory.AsyncStrategicCompat.Sub.nestedTheorem",
                "@Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
            )
            errs_d = csc.check_extension_contract_text(
                dup_target, manifest=manifest, repo_root=root
            )
            self.assertTrue(
                any("duplicate target" in e for e in errs_d),
                f"expected duplicate target error, got: {errs_d}",
            )

    def test_backward_compat_stdout_and_missing_extension_flag(self) -> None:
        out = io.StringIO()
        err = io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            rc = csc.main(["--root", str(REPO_ROOT)])
        self.assertEqual(rc, 0, f"stderr={err.getvalue()!r}")
        self.assertIn("OK: formal/Dao/Test/SpineChallengeContract.lean", out.getvalue())

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Only spine contract present, missing extension contract: fails with --require-extension
            out2 = io.StringIO()
            err2 = io.StringIO()
            with redirect_stdout(out2), redirect_stderr(err2):
                rc2 = csc.main(["--root", str(root), "--extension-only", "--require-extension"])
            self.assertEqual(rc2, 1)
            self.assertIn("missing extension challenge contract file", err2.getvalue())

    def test_extension_allows_learning_discrete_rejects_learning_neural(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            disc_file = root / "formal" / "Dao" / "Learning" / "Discrete" / "FakeDisc.lean"
            disc_file.parent.mkdir(parents=True, exist_ok=True)
            disc_file.write_text(
                "namespace Dao.Learning.Discrete.FakeDisc\n"
                "theorem okThm : True := trivial\n"
                "end Dao.Learning.Discrete.FakeDisc\n",
                encoding="utf-8",
            )
            neural_file = root / "formal" / "Dao" / "Learning" / "Neural" / "FakeNeural.lean"
            neural_file.parent.mkdir(parents=True, exist_ok=True)
            neural_file.write_text(
                "namespace Dao.Learning.Neural.FakeNeural\n"
                "theorem badThm : True := trivial\n"
                "end Dao.Learning.Neural.FakeNeural\n",
                encoding="utf-8",
            )
            ok_text = (
                "import Dao.Learning.Discrete.FakeDisc\n"
                "namespace Dao.Test.ExtensionChallengeContract\n"
                "theorem challenge_okThm : True := @Dao.Learning.Discrete.FakeDisc.okThm\n"
                "end Dao.Test.ExtensionChallengeContract\n"
            )
            ok_manifest, ok_parse_errs = csc.build_extension_manifest(ok_text)
            self.assertEqual(ok_parse_errs, [])
            ok_errs = csc.check_extension_contract_text(ok_text, manifest=ok_manifest, repo_root=root)
            self.assertEqual(ok_errs, [], f"expected Dao.Learning.Discrete accepted, got: {ok_errs}")
            mod_ok, path_ok = csc.resolve_owning_module(root, "Dao.Learning.Discrete.FakeDisc.okThm")
            self.assertEqual(mod_ok, "Dao.Learning.Discrete.FakeDisc")
            self.assertEqual(path_ok, disc_file.resolve())
            self.assertEqual(
                csc.resolve_owning_module(root, "Dao.Learning.Neural.FakeNeural.badThm"),
                (None, None),
            )
            self.assertEqual(
                csc.resolve_owning_module(root, "Dao.Learning.badThm"),
                (None, None),
            )
            self.assertEqual(
                csc.resolve_owning_module(root, "Dao.Learning.Discrete.okThm"),
                (None, None),
            )

            for label, bad_imp, bad_target in (
                (
                    "neural",
                    "Dao.Learning.Neural.FakeNeural",
                    "@Dao.Learning.Neural.FakeNeural.badThm",
                ),
                (
                    "bare_learning",
                    "Dao.Learning",
                    "@Dao.Learning.badThm",
                ),
            ):
                with self.subTest(case=label):
                    bad_text = (
                        f"import {bad_imp}\n"
                        "namespace Dao.Test.ExtensionChallengeContract\n"
                        f"theorem challenge_bad : True := {bad_target}\n"
                        "end Dao.Test.ExtensionChallengeContract\n"
                    )
                    bad_manifest, _ = csc.build_extension_manifest(bad_text)
                    bad_errs = csc.check_extension_contract_text(
                        bad_text, manifest=bad_manifest, repo_root=root
                    )
                    self.assertTrue(
                        any("forbidden import" in e for e in bad_errs),
                        f"[{label}] expected forbidden import error, got: {bad_errs}",
                    )
                    self.assertTrue(
                        any("body must be exact" in e for e in bad_errs),
                        f"[{label}] expected target regex rejection, got: {bad_errs}",
                    )


if __name__ == "__main__":
    unittest.main()
