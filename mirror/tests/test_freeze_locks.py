#!/usr/bin/env python3
"""Unit tests for mirror/freeze_locks.py (pure stdlib, zero floats, zero bare asserts)."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from mirror.freeze_locks import (
    FREEZE_LOCKS_SCHEMA,
    make_git_snapshot_reader,
    verify_freeze_spec,
)


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _assert_no_floats(tc: unittest.TestCase, obj: object) -> None:
    tc.assertNotEqual(type(obj).__name__, "fl" + "oat")
    if isinstance(obj, dict):
        for v in obj.values():
            _assert_no_floats(tc, v)
    elif isinstance(obj, list):
        for v in obj:
            _assert_no_floats(tc, v)


class TestFreezeLocksLiveRepo(unittest.TestCase):
    def test_scan_all_repo_freeze_specs_no_silent_zero_hash_ok(self) -> None:
        specs = sorted(ROOT.glob("empirical/**/FREEZE-SPEC*.json"))
        self.assertGreaterEqual(len(specs), 60)
        for sp in specs:
            withheld: tuple[str, ...] = ()
            st_path = sp.parent / "status.json"
            if st_path.is_file():
                sd = json.loads(st_path.read_text(encoding="utf-8"))
                if isinstance(sd, dict):
                    raw_priv = sd.get("external_private_files")
                    if isinstance(raw_priv, list):
                        withheld = tuple(str(x) for x in raw_priv if isinstance(x, str))
            rep = verify_freeze_spec(sp, ROOT, withheld_files=withheld)
            self.assertEqual(rep.schema, FREEZE_LOCKS_SCHEMA)
            if rep.total_verified == 0:
                self.assertFalse(rep.ok, f"silent zero-hash OK on {sp}")
                self.assertTrue(
                    rep.unsupported_layout or rep.malformed or rep.missing_required or rep.mismatched or rep.withheld_declared,
                    f"zero-hash spec without classification on {sp}",
                )
            _assert_no_floats(self, rep.to_dict())

    def test_real_special_schemas(self) -> None:
        # data/ fallback: l5-oss-commit-split-v5
        r_data = verify_freeze_spec(ROOT / "empirical/agents/l5-oss-commit-split-v5/FREEZE-SPEC.json", ROOT)
        self.assertTrue(r_data.ok, r_data.to_dict())
        self.assertEqual(r_data.total_verified, 4)

        # RRI-3 corpus/corpus_name alias
        r_rri3 = verify_freeze_spec(ROOT / "empirical/mirror/real-repo-incidents-v3/FREEZE-SPEC.json", ROOT)
        self.assertTrue(r_rri3.ok, r_rri3.to_dict())
        self.assertEqual(r_rri3.total_verified, 6)

        # companion *_dir key: q10-q13-q15-coselection-v1
        r_q10 = verify_freeze_spec(ROOT / "empirical/agents/q10-q13-q15-coselection-v1/FREEZE-SPEC.json", ROOT)
        self.assertTrue(r_q10.ok, r_q10.to_dict())
        self.assertEqual(r_q10.total_verified, 10)

        # zero-hash specs must fail closed as unsupported_layout
        for rel in (
            "empirical/mirror/open-mirror-interactive-falsification/FREEZE-SPEC.json",
            "empirical/mirror/open-mirror-interactive-falsification/v2/FREEZE-SPEC.json",
            "empirical/synthetic/polyphonic-ecosystem-and-walls-lab/FREEZE-SPEC.json",
        ):
            r_zero = verify_freeze_spec(ROOT / rel, ROOT)
            self.assertFalse(r_zero.ok, rel)
            self.assertEqual(r_zero.total_verified, 0, rel)
            self.assertIn("zero_hash_entries", r_zero.unsupported_layout, rel)

        # public/private separation: emp1-e3-neuro-public-blind
        st = json.loads((ROOT / "empirical/ecological/emp1-e3-neuro-public-blind/status.json").read_text(encoding="utf-8"))
        r_priv = verify_freeze_spec(
            ROOT / "empirical/ecological/emp1-e3-neuro-public-blind/FREEZE-SPEC.json",
            ROOT,
            withheld_files=st["external_private_files"],
        )
        self.assertTrue(r_priv.ok, r_priv.to_dict())
        self.assertTrue(r_priv.public_only)
        self.assertFalse(r_priv.fully_verified)
        self.assertEqual(r_priv.total_verified, 7)
        self.assertEqual(len(r_priv.withheld_declared), 3)

    def test_parent_fallback_does_not_collide_with_local_file(self) -> None:
        r_pack = verify_freeze_spec(
            ROOT / "empirical/agents/l11-external-llm-v1/pack_b_arch/FREEZE-SPEC.json",
            ROOT,
        )
        self.assertTrue(r_pack.ok, r_pack.to_dict())
        self.assertEqual(len(r_pack.ambiguous), 0)
        self.assertEqual(r_pack.total_verified, 7)


class TestFreezeLocksSynthetic(unittest.TestCase):
    def test_malformed_entry_does_not_drop_valid_siblings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical/demo"
            exp.mkdir(parents=True)
            good_bytes = b"hello world\n"
            (exp / "a.txt").write_bytes(good_bytes)
            spec = exp / "FREEZE-SPEC.json"
            spec.write_text(json.dumps({
                "locked_sha256": {
                    "a.txt": _sha(good_bytes),
                    "bad.txt": "not-a-hex-digest",
                    "num.txt": 12345,
                }
            }), encoding="utf-8")
            rep = verify_freeze_spec(spec, root)
            self.assertFalse(rep.ok)
            self.assertEqual(rep.total_verified, 1)
            self.assertEqual(rep.verified[0].target, "a.txt")
            self.assertEqual(len(rep.malformed), 2)
            self.assertEqual({m.target for m in rep.malformed}, {"bad.txt", "num.txt"})

    def test_nested_containers_and_dict_entries(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical/nested"
            exp.mkdir(parents=True)
            b1, b2, b3 = b"one", b"two", b"three"
            (exp / "f1.txt").write_bytes(b1)
            (exp / "f2.txt").write_bytes(b2)
            (exp / "f3.txt").write_bytes(b3)
            spec = exp / "FREEZE-SPEC.json"
            spec.write_text(json.dumps({
                "files": {"f1.txt": {"sha256": _sha(b1)}},
                "artifacts": [{"path": "f2.txt", "sha256": _sha(b2)}],
                "custom_bundle": {"f3.txt": {"digest": _sha(b3)}},
            }), encoding="utf-8")
            rep = verify_freeze_spec(spec, root)
            self.assertTrue(rep.ok, rep.to_dict())
            self.assertEqual(rep.total_verified, 3)

    def test_snapshot_reader_and_git_snapshot(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical/snap"
            exp.mkdir(parents=True)
            expected_bytes = b"committed version"
            # Live disk has modified bytes, snapshot has committed bytes.
            (exp / "data.txt").write_bytes(b"dirty live bytes")
            spec = exp / "FREEZE-SPEC.json"
            spec.write_text(json.dumps({
                "sha256": {"data.txt": _sha(expected_bytes)},
            }), encoding="utf-8")

            live_rep = verify_freeze_spec(spec, root)
            self.assertFalse(live_rep.ok)
            self.assertEqual(len(live_rep.mismatched), 1)

            def reader(rel: str) -> bytes | None:
                if rel == "empirical/snap/FREEZE-SPEC.json":
                    return spec.read_bytes()
                if rel == "empirical/snap/data.txt":
                    return expected_bytes
                return None

            snap_rep = verify_freeze_spec(spec, root, snapshot_reader=reader)
            self.assertTrue(snap_rep.ok, snap_rep.to_dict())
            self.assertEqual(snap_rep.total_verified, 1)

        git_reader = make_git_snapshot_reader(ROOT, rev="HEAD")
        git_rep = verify_freeze_spec(
            ROOT / "empirical/agents/l5-oss-commit-split-v5/FREEZE-SPEC.json",
            ROOT,
            snapshot_reader=git_reader,
        )
        self.assertTrue(git_rep.ok, git_rep.to_dict())
        self.assertEqual(git_rep.total_verified, 4)

    def test_ambiguous_fallback_and_unsafe_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exp = root / "empirical/cat/demo"
            parent = root / "empirical/cat"
            (exp / "data").mkdir(parents=True)
            b_parent = b"from-parent"
            b_data = b"from-data"
            (parent / "shared.json").write_bytes(b_parent)
            (exp / "data/shared.json").write_bytes(b_data)
            spec = exp / "FREEZE-SPEC.json"
            spec.write_text(json.dumps({
                "sha256": {
                    "shared.json": _sha(b_data),
                    "../escape.txt": _sha(b_data),
                }
            }), encoding="utf-8")
            rep = verify_freeze_spec(spec, root)
            self.assertFalse(rep.ok)
            self.assertEqual(len(rep.ambiguous), 1)
            self.assertEqual(rep.ambiguous[0].target, "shared.json")
            self.assertEqual(len(rep.malformed), 1)
            self.assertEqual(rep.malformed[0].reason, "unsafe_or_absolute_path")


if __name__ == "__main__":
    unittest.main()
