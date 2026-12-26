import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import seed_lean_packages as seeder


class SeedTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.src, self.dst = [Path(tmp.name) / name for name in ("source", "copy")]
        self.pkg = self.src / ".lake/packages/demo"
        self.target = self.dst / ".lake/packages"
        self.pkg.mkdir(parents=True)
        self.dst.mkdir()
        git = seeder.git
        git(self.pkg, "init", "-q")
        (self.pkg / "file").write_text("original")
        git(self.pkg, "add", "file")
        git(self.pkg, "-c", "user.name=Test", "-c", "user.email=test@example.org",
            "-c", "commit.gpgSign=false", "-c", "core.hooksPath=/dev/null", "commit", "-qm", "pin")
        pin = git(self.pkg, "rev-parse", "HEAD")
        manifest = {"packagesDir": ".lake/packages",
                    "packages": [{"name": "demo", "type": "git", "rev": pin}]}
        for directory in (self.src, self.dst):
            (directory / "lake-manifest.json").write_text(json.dumps(manifest))
            (directory / "lakefile.toml").touch()
            (directory / "lean-toolchain").touch()

    def test_existing_or_dangling_link(self):
        self.target.mkdir(parents=True)
        self.assertFalse(seeder.seed(self.src, self.dst))
        self.target.rmdir()
        self.target.symlink_to("missing")
        self.assertFalse(seeder.seed(self.src, self.dst))
        self.assertTrue(self.target.is_symlink())

    def test_mismatch(self):
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            path = self.dst / name
            old = path.read_bytes()
            path.write_text("different")
            with self.assertRaisesRegex(ValueError, "different"):
                seeder.seed(self.src, self.dst)
            path.write_bytes(old)
        self.assertFalse(self.target.exists())

    def test_wrong_revision(self):
        for directory in (self.src, self.dst):
            path = directory / "lake-manifest.json"
            data = json.loads(path.read_text())
            data["packages"][0]["rev"] = "0" * 40
            path.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "clean"):
            seeder.seed(self.src, self.dst)
        self.assertFalse(self.target.exists())

    def test_dirty(self):
        (self.pkg / "file").write_text("edited")
        with self.assertRaisesRegex(ValueError, "clean"):
            seeder.seed(self.src, self.dst)

    @unittest.skipUnless(sys.platform == "darwin", "APFS")
    def test_isolation(self):
        self.assertTrue(seeder.seed(self.src, self.dst))
        copy = self.target / "demo/file"
        self.assertFalse(copy.samefile(self.pkg / "file"))
        copy.write_text("local")
        self.assertEqual((self.pkg / "file").read_text(), "original")
        self.assertFalse(seeder.seed(self.src, self.dst))

    @unittest.skipUnless(sys.platform == "darwin", "APFS")
    def test_concurrent_creation(self):
        call = seeder.darwin_call

        def race(fn, source, dest, flags):
            if dest == self.target:
                dest.mkdir()
            call(fn, source, dest, flags)

        with patch.object(seeder, "darwin_call", race), self.assertRaises(FileExistsError):
            seeder.seed(self.src, self.dst)
        self.assertEqual(list(self.target.iterdir()), [])
        self.assertEqual(list(self.target.parent.iterdir()), [self.target])

    @unittest.skipUnless(sys.platform == "darwin", "APFS")
    def test_lakefile_cache_option_diff_still_seeds_when_require_matches(self):
        base = 'name = "dao"\n[[require]]\nname = "demo"\nrev = "abc"\n'
        (self.src / "lakefile.toml").write_text(base)
        (self.dst / "lakefile.toml").write_text(
            'name = "dao"\nenableArtifactCache = true\nrestoreAllArtifacts = true\n'
            '[[require]]\nname = "demo"\nrev = "abc"\n'
        )
        self.assertTrue(seeder.seed(self.src, self.dst))

    def test_lakefile_require_mismatch_still_rejected(self):
        (self.src / "lakefile.toml").write_text('[[require]]\nname = "demo"\nrev = "abc"\n')
        (self.dst / "lakefile.toml").write_text('[[require]]\nname = "demo"\nrev = "def"\n')
        with self.assertRaisesRegex(ValueError, "different"):
            seeder.seed(self.src, self.dst)


if __name__ == "__main__":
    unittest.main()
