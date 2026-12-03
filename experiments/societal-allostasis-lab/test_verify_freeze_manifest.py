"""Freeze integrity regressions. Mutations are in memory and never touch the receipt."""

import ast
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_lab as lab
import verify_freeze_manifest as freeze


class ManifestTests(unittest.TestCase):
    def test_no_assert_nodes(self):
        for path in freeze.HERE.rglob("*.py"):
            tree = ast.parse(path.read_bytes(), filename=str(path))
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)), path.name)

    def test_frozen_bytes_and_inventory(self):
        expected = freeze.manifest(lab.design())
        data = (freeze.HERE / freeze.NAME).read_bytes()
        freeze.check_bytes(data, expected)
        self.assertEqual(len(expected["sha256"]), 6)
        self.assertEqual(set(expected["sha256"]), {p.name for p in freeze.HERE.glob("*.py")} | {"PROTOCOL.md"})
        self.assertEqual(len(expected["auditor_sha256"]), 3)
        self.assertEqual(freeze.verify(lab.design()), (expected, None))

    def test_source_hash_tampering_and_omissions(self):
        spec = freeze.manifest(lab.design())
        for group in ("sha256", "auditor_sha256"):
            for name in spec[group]:
                altered = deepcopy(spec)
                altered[group][name] = "0" * 64
                with self.assertRaises(ValueError):
                    freeze.check_bytes(freeze.encode(altered), spec)
                del altered[group][name]
                with self.assertRaises(ValueError):
                    freeze.check_bytes(freeze.encode(altered), spec)

    def test_design_tampering(self):
        spec = freeze.manifest(lab.design())
        edits = [
            lambda d: d["regimes"]["S3"]["heldout_seeds"].append(1),
            lambda d: d["regimes"]["S2"]["arms"].pop(),
            lambda d: d["hypotheses"].update({"H-S4-1": "always passes"}),
            lambda d: d.update({"alpha": "1/5"}),
            lambda d: d["walls"].pop(),
            lambda d: d.update({"unregistered": True}),
        ]
        for edit in edits:
            altered = deepcopy(spec)
            edit(altered["design"])
            with self.assertRaises(ValueError):
                freeze.check_bytes(freeze.encode(altered), spec)

    def test_duplicate_key_and_noncanonical_document_rejected(self):
        spec = freeze.manifest(lab.design())
        good = freeze.encode(spec)
        for bad in (b'{"design": {},' + good[1:], good.strip(), b""):
            with self.assertRaises(ValueError):
                freeze.check_bytes(bad, spec)

    def test_changed_working_source_rejected_even_with_original_manifest(self):
        real = Path.read_bytes

        def changed(path):
            data = real(path)
            return data + b"\n" if path.name == "sim_engine.py" else data

        with patch.object(Path, "read_bytes", changed), self.assertRaises(ValueError):
            freeze.verify(lab.design())

    def test_frozen_design_cannot_be_silently_replaced(self):
        spec = lab.design()
        spec["audit_seed"] = 1
        with self.assertRaisesRegex(ValueError, "refusing to replace"):
            freeze.write_freeze(spec)

    def test_commit_check_covers_each_blob_at_one_revision(self):
        revision = "9" * 40
        seen = []
        def lookup(cmd, arg, *extra):
            if cmd == "rev-parse":
                return revision.encode()
            pin, name = arg.split(":", 1)
            self.assertEqual((cmd, pin), ("show", revision))
            seen.append(name)
            return (freeze.ROOT / name).read_bytes()

        with patch.object(freeze, "git_read", side_effect=lookup):
            self.assertEqual(freeze.check_commit(), revision)
        local = freeze.HERE.relative_to(freeze.ROOT)
        self.assertEqual(set(seen), {str(local / n) for n in (*freeze.OWNED, freeze.NAME)}
                         | set(freeze.AUDITOR))

    def test_missing_or_mismatched_git_receipt_blocks_execution(self):
        with patch.object(freeze, "git_read", side_effect=ValueError("missing")), self.assertRaises(ValueError):
            freeze.verify(lab.design(), committed=True)
        with patch.object(freeze, "git_read", side_effect=[b"oldrev", b"old bytes"]), self.assertRaises(ValueError):
            freeze.verify(lab.design(), committed=True)

    def test_freeze_cli_never_calls_episode_or_heldout_entry_point(self):
        with patch.object(sys, "argv", ["run_lab.py", "--freeze"]), patch("builtins.print"), \
                patch.object(lab.sim, "episode", side_effect=RuntimeError("episode drawn")), \
                patch.object(lab, "run_heldout", side_effect=RuntimeError("held-out entered")):
            self.assertEqual(lab.main(), 0)
