"""Check semantic metadata failures separately from byte-level binding failures."""
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import verify_freeze_manifest as freeze


class TestFreezeManifest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        for name in (*freeze.SOURCE_HASHES, "FREEZE-SPEC.json", "results.json"):
            shutil.copyfile(HERE / name, self.root / name)
        self.manifest = self.root / "FREEZE-SPEC.json"

    def reject(self, modify, reason):
        spec = json.loads((HERE / "FREEZE-SPEC.json").read_bytes())
        modify(spec)
        self.manifest.write_text(json.dumps(spec, indent=2) + "\n")
        with self.assertRaisesRegex(ValueError, reason):
            freeze.verify_freeze_manifest(self.root)

    def test_live_release(self):
        self.assertEqual(freeze.verify_freeze_manifest()["row"], "EA2")

    def test_execution_metadata(self):
        for field, value in (("n_per_arm", 5), ("version", "1.0.1"), ("schema_version", True),
                             ("arms_total", 16), ("total_episodes", 80), ("row", "EA1"), ("lab", "other")):
            with self.subTest(field=field):
                self.reject(lambda s: s.update({field: value}), field)

    def test_seed_blocks(self):
        for start, reason in ((1, "overlap"), (91180, "overlap"), (92201, "Incorrect seed block")):
            with self.subTest(start=start):
                self.reject(lambda s: s["seeds"].update(C2_start=start), reason)

    def test_criterion_definitions(self):
        self.reject(lambda s: s["pre_registered_criteria"].__setitem__(0, "H-C1-1: changed"), "Criterion")

    def test_source_hashes(self):
        self.reject(lambda s: s["frozen_file_sha256"].update({"sim_engine.py": "0" * 64}), "inventory")
        shutil.copyfile(HERE / self.manifest.name, self.manifest)
        (self.root / "sim_engine.py").write_bytes(b"")
        with self.assertRaisesRegex(ValueError, "Source hash mismatch"):
            freeze.verify_freeze_manifest(self.root)

    def test_pinned_digest_and_results_binding(self):
        self.manifest.write_bytes(self.manifest.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "Pinned manifest digest"):
            freeze.verify_freeze_manifest(self.root)
        shutil.copyfile(HERE / self.manifest.name, self.manifest)
        (self.root / "results.json").write_text('{"freeze_spec_sha256": null}')
        with self.assertRaisesRegex(ValueError, "Results manifest digest"):
            freeze.verify_freeze_manifest(self.root)


if __name__ == "__main__":
    unittest.main()
