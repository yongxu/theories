#!/usr/bin/env python3
"""Unit tests for `formal/scripts/audit_comparator_readiness.py`."""
from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import audit_comparator_readiness as acr  # noqa: E402
import check_spine_contract as csc  # noqa: E402

REPO_ROOT = SCRIPTS_DIR.parents[1]

FIXTURE_FILES = (
    csc.CONTRACT_REL,
    csc.SPINE_REL,
    acr.MANIFEST_REL,
    csc.EXTENSION_CONTRACT_REL,
    acr.EXTENSION_MANIFEST_REL,
    acr.TOOLCHAIN_REL,
    acr.LAYERS_REL,
)


def _copy_minimal_repo(dst_root: Path, *, include_extension: bool = True) -> None:
    for rel in FIXTURE_FILES:
        if not include_extension and rel in (
            csc.EXTENSION_CONTRACT_REL,
            acr.EXTENSION_MANIFEST_REL,
        ):
            continue
        src = REPO_ROOT / rel
        if not src.is_file():
            continue
        dst = dst_root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
    if include_extension:
        ext_manifest_path = REPO_ROOT / acr.EXTENSION_MANIFEST_REL
        if ext_manifest_path.is_file():
            ext_data = json.loads(ext_manifest_path.read_text(encoding="utf-8"))
            for mod in ext_data.get("solution_modules", []):
                rel = Path("formal") / Path(*mod.split(".")).with_suffix(".lean")
                src = REPO_ROOT / rel
                dst = dst_root / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)


def _run_main(argv: list[str]) -> tuple[int, str, str]:
    out = io.StringIO()
    err = io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        rc = acr.main(argv)
    return rc, out.getvalue(), err.getvalue()


class TestAuditComparatorReadiness(unittest.TestCase):
    def test_real_repo_check_passes(self) -> None:
        spine_pin, s_errs = csc.load_comparator_manifest(
            REPO_ROOT, csc.SPINE_MANIFEST_REL, contract_rel=csc.CONTRACT_REL
        )
        self.assertEqual(s_errs, [])
        self.assertIsNotNone(spine_pin)
        expected_count = len(spine_pin["declarations"])
        self.assertEqual(expected_count, 22)

        ext_pin, e_errs = csc.load_comparator_manifest(
            REPO_ROOT, csc.EXTENSION_MANIFEST_REL, contract_rel=csc.EXTENSION_CONTRACT_REL
        )
        self.assertEqual(e_errs, [])
        self.assertIsNotNone(ext_pin)
        expected_ext_count = len(ext_pin["declarations"])
        self.assertEqual(expected_ext_count, 114)

        errors, expected = acr.audit_repo(REPO_ROOT)
        self.assertEqual(errors, [], f"expected zero errors on real repo, got: {errors}")
        self.assertIsNotNone(expected)
        self.assertEqual(len(expected["theorems"]), expected_count)

        rc, stdout, stderr = _run_main(["--root", str(REPO_ROOT), "--check"])
        self.assertEqual(rc, 0, f"expected exit 0, stderr={stderr!r}")
        self.assertEqual(stderr, "")
        self.assertIn("PASS: formal/Dao/Test/spine_comparator_manifest.json", stdout)
        self.assertIn(f"theorems={expected_count}", stdout)
        self.assertIn("PASS: formal/Dao/Test/extension_comparator_manifest.json", stdout)
        self.assertIn(f"theorems={expected_ext_count}", stdout)
        self.assertIn("allowed_axioms=[]", stdout)

        # Default mode without --check/--write must also check and pass.
        rc_default, stdout_default, stderr_default = _run_main(["--root", str(REPO_ROOT)])
        self.assertEqual(rc_default, 0)
        self.assertEqual(stdout_default, stdout)
        self.assertEqual(stderr_default, "")

        # Cross-check manifest contents against SpineChallengeContract.lean.
        built, b_errs = csc.build_manifest(
            (REPO_ROOT / csc.CONTRACT_REL).read_text(encoding="utf-8")
        )
        self.assertEqual(b_errs, [])
        manifest = json.loads((REPO_ROOT / acr.MANIFEST_REL).read_text(encoding="utf-8"))
        self.assertEqual(manifest["schema_version"], "dao-comparator-manifest-v1")
        self.assertEqual(manifest["challenge_module"], "Dao.Test.SpineChallengeContract")
        self.assertEqual(manifest["solution_module"], "Dao.Alignment.Spine")
        self.assertEqual(manifest["allowed_axioms"], [])
        self.assertEqual(
            manifest["lean_toolchain"],
            (REPO_ROOT / acr.TOOLCHAIN_REL).read_text(encoding="utf-8").strip(),
        )
        self.assertEqual(manifest["contract_sha256"], built["file_sha256"])
        self.assertEqual(len(manifest["theorems"]), expected_count)
        self.assertEqual(
            manifest["theorems"],
            [
                {
                    "challenge_decl": f"Dao.Test.SpineChallengeContract.{name}",
                    "target_decl": info["target"],
                    "signature_sha256": info["signature_sha256"],
                }
                for name, info in built["declarations"].items()
            ],
        )

    def test_drifted_contract_sha256_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo(root)
            mpath = root / acr.MANIFEST_REL
            data = json.loads(mpath.read_text(encoding="utf-8"))
            data["contract_sha256"] = "0" * 64
            mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

            rc, stdout, stderr = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc, 1)
            self.assertEqual(stdout, "")
            self.assertIn("contract_sha256 drift", stderr)
            self.assertIn("FAIL:", stderr)

    def test_non_empty_allowed_axioms_fails(self) -> None:
        for bad_axioms in (["propext"], ["Classical.choice"], None, "propext", False):
            with self.subTest(bad_axioms=bad_axioms):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _copy_minimal_repo(root)
                    mpath = root / acr.MANIFEST_REL
                    data = json.loads(mpath.read_text(encoding="utf-8"))
                    data["allowed_axioms"] = bad_axioms
                    mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

                    rc, stdout, stderr = _run_main(["--root", str(root), "--check"])
                    self.assertEqual(rc, 1)
                    self.assertEqual(stdout, "")
                    self.assertIn("allowed_axioms must be empty []", stderr)
                    self.assertIn("FAIL:", stderr)

    def test_missing_theorem_entry_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo(root)
            mpath = root / acr.MANIFEST_REL
            data = json.loads(mpath.read_text(encoding="utf-8"))
            dropped = data["theorems"].pop(3)
            mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

            rc, stdout, stderr = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc, 1)
            self.assertEqual(stdout, "")
            self.assertIn("theorem count mismatch", stderr)
            self.assertIn(f"missing theorem entry '{dropped['challenge_decl']}'", stderr)

    def test_tampered_theorem_entry_fails(self) -> None:
        with self.subTest("signature_sha256_tampered"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                mpath = root / acr.MANIFEST_REL
                data = json.loads(mpath.read_text(encoding="utf-8"))
                data["theorems"][0]["signature_sha256"] = "f" * 64
                mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("signature_sha256 drift", stderr)

        with self.subTest("target_decl_tampered"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                mpath = root / acr.MANIFEST_REL
                data = json.loads(mpath.read_text(encoding="utf-8"))
                data["theorems"][1]["target_decl"] = "Dao.Alignment.Spine.fakeTheorem"
                mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("target_decl mismatch", stderr)

        with self.subTest("challenge_decl_renamed"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                mpath = root / acr.MANIFEST_REL
                data = json.loads(mpath.read_text(encoding="utf-8"))
                data["theorems"][2]["challenge_decl"] = (
                    "Dao.Test.SpineChallengeContract.challenge_bogus"
                )
                mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("missing theorem entry", stderr)
                self.assertIn("unexpected theorem entry", stderr)

        with self.subTest("theorem_order_swapped"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                mpath = root / acr.MANIFEST_REL
                data = json.loads(mpath.read_text(encoding="utf-8"))
                data["theorems"][0], data["theorems"][1] = (
                    data["theorems"][1],
                    data["theorems"][0],
                )
                mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("order does not match", stderr)

    def test_toolchain_mismatch_fails(self) -> None:
        with self.subTest("manifest_toolchain_stale"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                mpath = root / acr.MANIFEST_REL
                data = json.loads(mpath.read_text(encoding="utf-8"))
                data["lean_toolchain"] = "leanprover/lean4:v4.29.0"
                mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("lean_toolchain mismatch", stderr)

        with self.subTest("repo_toolchain_drifted"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                tc_path = root / acr.TOOLCHAIN_REL
                tc_path.write_text("leanprover/lean4:v4.31.0-rc1\n", encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("lean_toolchain mismatch", stderr)

    def test_layers_policy_violations_fail(self) -> None:
        with self.subTest("missing_from_zero_axiom_prefixes"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                lpath = root / acr.LAYERS_REL
                text = lpath.read_text(encoding="utf-8").replace('  "Dao.Alignment.Spine",\n', "")
                lpath.write_text(text, encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("missing from policy.zero_axiom_prefixes", stderr)

        with self.subTest("listed_in_exclude_zero_axiom"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                lpath = root / acr.LAYERS_REL
                text = lpath.read_text(encoding="utf-8").replace(
                    'exclude_zero_axiom = ["Dao.Core.Meta"]',
                    'exclude_zero_axiom = ["Dao.Core.Meta", "Dao.Alignment.Spine"]',
                )
                lpath.write_text(text, encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("must NOT appear in policy.exclude_zero_axiom", stderr)

        with self.subTest("listed_in_quarantined_modules"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                lpath = root / acr.LAYERS_REL
                text = lpath.read_text(encoding="utf-8").replace(
                    "quarantined_modules = [\n",
                    'quarantined_modules = [\n  "Dao.Alignment.Spine",\n',
                )
                lpath.write_text(text, encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("must NOT appear in policy.quarantined_modules", stderr)

        with self.subTest("demoted_from_spine_prefix_tier"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                lpath = root / acr.LAYERS_REL
                text = lpath.read_text(encoding="utf-8").replace(
                    '"Dao.Alignment.Spine" = "spine"',
                    '"Dao.Alignment.Spine" = "extension"',
                )
                lpath.write_text(text, encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("must have tier 'spine' in policy.prefix_tiers", stderr)

    def test_contract_tampering_caught_and_reviewed_write_manifest_updates(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo(root)
            cpath = root / csc.CONTRACT_REL
            mpath = root / acr.MANIFEST_REL
            orig_manifest_bytes = mpath.read_bytes()
            orig_contract_text = cpath.read_text(encoding="utf-8")

            # 1. Hygiene violation (`sorry`) fails both --check and --write-manifest.
            bad_contract = orig_contract_text.replace(
                "@Dao.Alignment.Spine.lockInDichotomyOnSpine",
                "sorry",
                1,
            )
            cpath.write_text(bad_contract, encoding="utf-8")
            rc_bad_chk, _, err_bad_chk = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_bad_chk, 1)
            self.assertIn("forbidden token 'sorry'", err_bad_chk)

            rc_bad_w, _, err_bad_w = _run_main(["--root", str(root), "--write-manifest"])
            self.assertEqual(rc_bad_w, 1)
            self.assertIn("forbidden token 'sorry'", err_bad_w)
            self.assertEqual(mpath.read_bytes(), orig_manifest_bytes)

            # 2. Unreviewed clean edit fails --check with SHA-256 drift.
            cpath.write_text(orig_contract_text + "\n-- reviewed contract note\n", encoding="utf-8")
            rc_check, _, stderr_check = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_check, 1)
            self.assertIn("contract file SHA-256 drift", stderr_check)
            self.assertIn("contract_sha256 drift", stderr_check)

            # 3. After review, --write-manifest regenerates JSON cleanly and --check passes.
            rc_write, out_write, stderr_write = _run_main(["--root", str(root), "--write-manifest"])
            self.assertEqual(rc_write, 0, f"stderr={stderr_write!r}")
            self.assertIn(f"PASS: wrote {acr.MANIFEST_REL}", out_write)
            self.assertNotEqual(mpath.read_bytes(), orig_manifest_bytes)

            rc_after, out_after, err_after = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_after, 0, f"stderr={err_after!r}")
            self.assertIn(f"PASS: {acr.MANIFEST_REL}", out_after)

    def test_write_round_trip_idempotence_on_temp_copy(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo(root)
            mpath = root / acr.MANIFEST_REL
            mpath.unlink()

            # Missing manifest fails --check.
            rc_missing, _, stderr_missing = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_missing, 1)
            self.assertIn("missing comparator manifest file", stderr_missing)

            # First --write regenerates deterministically.
            rc_w1, out_w1, err_w1 = _run_main(["--root", str(root), "--write"])
            self.assertEqual(rc_w1, 0, f"stderr={err_w1!r}")
            self.assertIn("PASS: wrote", out_w1)
            first_bytes = mpath.read_bytes()

            # Must match the committed manifest byte-for-byte.
            self.assertEqual(first_bytes, (REPO_ROOT / acr.MANIFEST_REL).read_bytes())

            # --check passes after --write.
            rc_chk, out_chk, err_chk = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_chk, 0, f"stderr={err_chk!r}")
            self.assertIn("PASS:", out_chk)

            # Second --write is byte-for-byte idempotent.
            rc_w2, out_w2, err_w2 = _run_main(["--root", str(root), "--write"])
            self.assertEqual(rc_w2, 0, f"stderr={err_w2!r}")
            self.assertIn("PASS: wrote", out_w2)
            self.assertEqual(mpath.read_bytes(), first_bytes)

    def test_schema_and_malformed_json_fail(self) -> None:
        with self.subTest("wrong_schema_and_extra_key"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                mpath = root / acr.MANIFEST_REL
                data = json.loads(mpath.read_text(encoding="utf-8"))
                data["schema_version"] = "wrong-v0"
                data["unexpected_key"] = 42
                mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("schema_version mismatch", stderr)
                self.assertIn("unexpected top-level key(s)", stderr)

        with self.subTest("invalid_json"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                (root / acr.MANIFEST_REL).write_text("{not valid json", encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("invalid JSON manifest", stderr)

        with self.subTest("duplicate_json_keys"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                mpath = root / acr.MANIFEST_REL
                raw = mpath.read_text(encoding="utf-8").replace(
                    '"allowed_axioms": [],',
                    '"allowed_axioms": ["Classical.choice"],\n  "allowed_axioms": [],',
                    1,
                )
                mpath.write_text(raw, encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("duplicate JSON key 'allowed_axioms'", stderr)

    def test_duplicate_theorem_entries_fail(self) -> None:
        with self.subTest("duplicate_challenge_decl"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                mpath = root / acr.MANIFEST_REL
                data = json.loads(mpath.read_text(encoding="utf-8"))
                data["theorems"][1] = dict(data["theorems"][0])
                mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("duplicate challenge_decl", stderr)

        with self.subTest("duplicate_target_decl"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo(root)
                mpath = root / acr.MANIFEST_REL
                data = json.loads(mpath.read_text(encoding="utf-8"))
                data["theorems"][1]["target_decl"] = data["theorems"][0]["target_decl"]
                mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

                rc, _, stderr = _run_main(["--root", str(root), "--check"])
                self.assertEqual(rc, 1)
                self.assertIn("duplicate target_decl", stderr)

    def test_stale_partial_14_theorem_manifest_drift_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo(root)
            mpath = root / acr.MANIFEST_REL
            data = json.loads(mpath.read_text(encoding="utf-8"))
            total = len(data["theorems"])
            dropped = data["theorems"][14:]
            self.assertEqual(len(dropped), total - 14)
            data["contract_sha256"] = "5" * 64
            data["theorems"] = data["theorems"][:14]
            mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

            rc, stdout, stderr = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc, 1)
            self.assertEqual(stdout, "")
            self.assertIn("contract_sha256 drift", stderr)
            self.assertIn(f"theorem count mismatch (got 14, expected {total})", stderr)
            for entry in dropped:
                self.assertIn(f"missing theorem entry '{entry['challenge_decl']}'", stderr)

    def test_extension_manifest_round_trip_and_drift(self) -> None:
        sample_ext = (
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
            "theorem challenge_other :\n"
            "    ∀ (p : Prop), p → p :=\n"
            "  @Dao.Alignment.Theory.AsyncStrategicCompat.otherThm\n"
            "\n"
            "end Dao.Test.ExtensionChallengeContract\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo(root, include_extension=False)
            ext_contract = root / csc.EXTENSION_CONTRACT_REL
            ext_contract.parent.mkdir(parents=True, exist_ok=True)
            ext_contract.write_text(sample_ext, encoding="utf-8")

            m1 = root / "formal/Dao/Core/Structure/FalsifiabilityBoundary.lean"
            m1.parent.mkdir(parents=True, exist_ok=True)
            m1.write_text(
                "namespace Dao.Core.Structure.FalsifiabilityBoundary\n"
                "theorem insulatesIffDense (p : Prop) : p ↔ p := Iff.rfl\n"
                "end Dao.Core.Structure.FalsifiabilityBoundary\n",
                encoding="utf-8",
            )
            m2 = root / "formal/Dao/Alignment/Theory/AsyncStrategicCompat.lean"
            m2.parent.mkdir(parents=True, exist_ok=True)
            m2.write_text(
                "namespace Dao.Alignment.Theory.AsyncStrategicCompat\n"
                "theorem otherThm (p : Prop) : p → p := id\n"
                "end Dao.Alignment.Theory.AsyncStrategicCompat\n",
                encoding="utf-8",
            )

            # Missing extension manifest fails --check.
            rc_miss, _, err_miss = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_miss, 1)
            self.assertIn("missing extension comparator manifest file", err_miss)

            # --write-manifest writes BOTH spine and extension manifests.
            rc_w, out_w, err_w = _run_main(["--root", str(root), "--write-manifest"])
            self.assertEqual(rc_w, 0, f"stderr={err_w!r}")
            self.assertIn(f"PASS: wrote {acr.MANIFEST_REL}", out_w)
            self.assertIn(f"PASS: wrote {acr.EXTENSION_MANIFEST_REL}", out_w)

            # Spine manifest schema stays unchanged.
            spine_data = json.loads((root / acr.MANIFEST_REL).read_text(encoding="utf-8"))
            self.assertEqual(set(spine_data.keys()), set(acr.REQUIRED_TOP_KEYS))
            self.assertEqual(spine_data["schema_version"], "dao-comparator-manifest-v1")

            # Extension manifest schema and contents match.
            ext_mpath = root / acr.EXTENSION_MANIFEST_REL
            ext_bytes = ext_mpath.read_bytes()
            ext_data = json.loads(ext_bytes.decode("utf-8"))
            self.assertEqual(set(ext_data.keys()), set(acr.EXTENSION_REQUIRED_TOP_KEYS))
            self.assertEqual(
                ext_data["schema_version"], "dao-extension-comparator-manifest-v1"
            )
            self.assertEqual(
                ext_data["challenge_module"], "Dao.Test.ExtensionChallengeContract"
            )
            self.assertEqual(
                ext_data["solution_modules"],
                [
                    "Dao.Alignment.Theory.AsyncStrategicCompat",
                    "Dao.Core.Structure.FalsifiabilityBoundary",
                ],
            )
            self.assertEqual(ext_data["allowed_axioms"], [])
            self.assertEqual(len(ext_data["theorems"]), 2)

            # --check passes and emits both PASS lines.
            rc_ok, out_ok, err_ok = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_ok, 0, f"stderr={err_ok!r}")
            self.assertIn("PASS: formal/Dao/Test/spine_comparator_manifest.json", out_ok)
            self.assertIn(
                "PASS: formal/Dao/Test/extension_comparator_manifest.json", out_ok
            )

            # Idempotence on second --write-manifest.
            rc_w2, _, err_w2 = _run_main(["--root", str(root), "--write-manifest"])
            self.assertEqual(rc_w2, 0, f"stderr={err_w2!r}")
            self.assertEqual(ext_mpath.read_bytes(), ext_bytes)

            # Unreviewed extension .lean edit fails --check, then --write-manifest updates it.
            ext_contract.write_text(sample_ext + "\n-- reviewed extension note\n", encoding="utf-8")
            rc_ext_drift, _, err_ext_drift = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_ext_drift, 1)
            self.assertIn("extension contract file SHA-256 drift", err_ext_drift)
            self.assertIn("contract_sha256 drift", err_ext_drift)

            rc_ext_w, _, err_ext_w = _run_main(["--root", str(root), "--write-manifest"])
            self.assertEqual(rc_ext_w, 0, f"stderr={err_ext_w!r}")
            rc_ext_ok, _, err_ext_ok = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_ext_ok, 0, f"stderr={err_ext_ok!r}")

            # Restore original contract & manifest for drift cases below.
            ext_contract.write_text(sample_ext, encoding="utf-8")
            ext_mpath.write_bytes(ext_bytes)

            # Drift cases on extension_comparator_manifest.json
            drift_cases = [
                ("solution_modules", ["Dao.Core.Structure.FalsifiabilityBoundary"], "solution_modules mismatch"),
                ("allowed_axioms", ["propext"], "allowed_axioms must be empty []"),
                ("contract_sha256", "0" * 64, "contract_sha256 drift"),
                ("lean_toolchain", "leanprover/lean4:v4.29.0", "lean_toolchain mismatch"),
            ]
            for key, bad_val, expected_msg in drift_cases:
                with self.subTest(drift=key):
                    bad = dict(ext_data)
                    bad[key] = bad_val
                    ext_mpath.write_text(json.dumps(bad, indent=2) + "\n", encoding="utf-8")
                    rc_b, _, err_b = _run_main(["--root", str(root), "--check"])
                    self.assertEqual(rc_b, 1)
                    self.assertIn(expected_msg, err_b)

            # target_module tamper
            bad_tm = json.loads(ext_bytes.decode("utf-8"))
            bad_tm["theorems"][0]["target_module"] = "Dao.Alignment.Wrong"
            ext_mpath.write_text(json.dumps(bad_tm, indent=2) + "\n", encoding="utf-8")
            rc_tm, _, err_tm = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_tm, 1)
            self.assertIn("target_module mismatch", err_tm)

            # order tamper
            bad_ord = json.loads(ext_bytes.decode("utf-8"))
            bad_ord["theorems"][0], bad_ord["theorems"][1] = (
                bad_ord["theorems"][1],
                bad_ord["theorems"][0],
            )
            ext_mpath.write_text(json.dumps(bad_ord, indent=2) + "\n", encoding="utf-8")
            rc_ord, _, err_ord = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_ord, 1)
            self.assertIn("order does not match", err_ord)

            # Restore good manifest and test layers.toml exclusion violation.
            ext_mpath.write_bytes(ext_bytes)
            lpath = root / acr.LAYERS_REL
            orig_layers = lpath.read_text(encoding="utf-8")
            lpath.write_text(
                orig_layers.replace(
                    'exclude_zero_axiom = ["Dao.Core.Meta"]',
                    'exclude_zero_axiom = ["Dao.Core.Meta", "Dao.Core.Structure.FalsifiabilityBoundary"]',
                ),
                encoding="utf-8",
            )
            rc_ly, _, err_ly = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_ly, 1)
            self.assertIn("must NOT appear in policy.exclude_zero_axiom", err_ly)

    def test_require_extension_fails_when_missing(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo(root, include_extension=False)
            rc, _, stderr = _run_main(["--root", str(root), "--check", "--require-extension"])
            self.assertEqual(rc, 1)
            self.assertIn("missing extension challenge contract file", stderr)

    def test_zero_bare_asserts_in_comparator_scripts(self) -> None:
        for rel in (
            "formal/scripts/audit_comparator_readiness.py",
            "formal/scripts/check_spine_contract.py",
            "formal/scripts/test_audit_comparator_readiness.py",
        ):
            src = (REPO_ROOT / rel).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=rel)
            asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
            self.assertEqual(asserts, 0, f"{rel} has bare assert(s)")


if __name__ == "__main__":
    unittest.main()
