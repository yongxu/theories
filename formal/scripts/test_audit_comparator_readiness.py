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
    acr.TOOLCHAIN_REL,
    acr.LAYERS_REL,
)


def _copy_minimal_repo(dst_root: Path) -> None:
    for rel in FIXTURE_FILES:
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
        errors, expected = acr.audit_repo(REPO_ROOT)
        self.assertEqual(errors, [], f"expected zero errors on real repo, got: {errors}")
        self.assertIsNotNone(expected)
        self.assertEqual(len(expected["theorems"]), 22)
        self.assertEqual(len(expected["theorems"]), len(csc.PINNED_MANIFEST["declarations"]))

        rc, stdout, stderr = _run_main(["--root", str(REPO_ROOT), "--check"])
        self.assertEqual(rc, 0, f"expected exit 0, stderr={stderr!r}")
        self.assertEqual(stderr, "")
        self.assertIn("PASS:", stdout)
        self.assertIn("theorems=22", stdout)
        self.assertIn("allowed_axioms=[]", stdout)

        # Default mode without --check/--write must also check and pass.
        rc_default, stdout_default, stderr_default = _run_main(["--root", str(REPO_ROOT)])
        self.assertEqual(rc_default, 0)
        self.assertEqual(stdout_default, stdout)
        self.assertEqual(stderr_default, "")

        # Cross-check manifest contents against check_spine_contract.PINNED_MANIFEST.
        manifest = json.loads((REPO_ROOT / acr.MANIFEST_REL).read_text(encoding="utf-8"))
        self.assertEqual(manifest["schema_version"], "dao-comparator-manifest-v1")
        self.assertEqual(manifest["challenge_module"], "Dao.Test.SpineChallengeContract")
        self.assertEqual(manifest["solution_module"], "Dao.Alignment.Spine")
        self.assertEqual(manifest["allowed_axioms"], [])
        self.assertEqual(
            manifest["lean_toolchain"],
            (REPO_ROOT / acr.TOOLCHAIN_REL).read_text(encoding="utf-8").strip(),
        )
        self.assertEqual(manifest["contract_sha256"], csc.PINNED_MANIFEST["file_sha256"])
        self.assertEqual(len(manifest["theorems"]), 22)
        self.assertEqual(
            manifest["theorems"],
            [
                {
                    "challenge_decl": f"Dao.Test.SpineChallengeContract.{name}",
                    "target_decl": info["target"],
                    "signature_sha256": info["signature_sha256"],
                }
                for name, info in csc.PINNED_MANIFEST["declarations"].items()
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

    def test_contract_tampering_caught_and_blocks_write(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo(root)
            cpath = root / csc.CONTRACT_REL
            cpath.write_text(
                cpath.read_text(encoding="utf-8") + "\n-- unpinned drift\n",
                encoding="utf-8",
            )

            rc_check, _, stderr_check = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc_check, 1)
            self.assertIn("contract file SHA-256 drift", stderr_check)
            self.assertIn("contract_sha256 drift", stderr_check)

            rc_write, _, stderr_write = _run_main(["--root", str(root), "--write"])
            self.assertEqual(rc_write, 1)
            self.assertIn("contract file SHA-256 drift", stderr_write)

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
            dropped = data["theorems"][14:]
            self.assertEqual(len(dropped), 8)
            data["contract_sha256"] = "5" * 64
            data["theorems"] = data["theorems"][:14]
            mpath.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

            rc, stdout, stderr = _run_main(["--root", str(root), "--check"])
            self.assertEqual(rc, 1)
            self.assertEqual(stdout, "")
            self.assertIn("contract_sha256 drift", stderr)
            self.assertIn("theorem count mismatch (got 14, expected 22)", stderr)
            for entry in dropped:
                self.assertIn(f"missing theorem entry '{entry['challenge_decl']}'", stderr)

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
