import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import prune_stale_oleans as pruner  # noqa: E402


class PruneStaleOleansTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.formal = self.root / "formal"
        (self.formal / "Dao" / "Core" / "Kernel").mkdir(parents=True)
        (self.formal / "Dao" / "Core" / "Kernel" / "Live.lean").write_text("def live := 1\n")
        (self.formal / "lakefile.toml").write_text('name = "dao"\nversion = "0.1.0"\n')

        # Populate live + stale artifacts under .lake/build
        self.lib_dao = self.formal / ".lake" / "build" / "lib" / "lean" / "Dao"
        self.ir_dao = self.formal / ".lake" / "build" / "ir" / "Dao"
        for sub in (self.lib_dao / "Core" / "Kernel", self.lib_dao / "Obsolete" / "Sub"):
            sub.mkdir(parents=True)
        for sub in (self.ir_dao / "Core" / "Kernel", self.ir_dao / "Obsolete" / "Sub"):
            sub.mkdir(parents=True)

        # Live artifacts
        for ext in (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"):
            (self.lib_dao / "Core" / "Kernel" / f"Live{ext}").write_text("live")
        for ext in (".c", ".c.hash", ".setup.json"):
            (self.ir_dao / "Core" / "Kernel" / f"Live{ext}").write_text("live")

        # Stale artifacts in live directory and in obsolete directory
        for ext in (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace", ".olean.private"):
            (self.lib_dao / "Core" / "Kernel" / f"Deleted{ext}").write_text("stale1")
            (self.lib_dao / "Obsolete" / "Sub" / f"OldMod{ext}").write_text("stale2")
        for ext in (".c", ".c.hash", ".setup.json", ".bc", ".bc.hash"):
            (self.ir_dao / "Core" / "Kernel" / f"Deleted{ext}").write_text("stale1")
            (self.ir_dao / "Obsolete" / "Sub" / f"OldMod{ext}").write_text("stale2")

        # Package artifact that must NEVER be touched
        self.pkg_olean = self.formal / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
        self.pkg_olean.parent.mkdir(parents=True)
        self.pkg_olean.write_text("pkg-keep")

        # Unknown file extension inside Dao build dir that must be skipped, not deleted
        self.unknown_file = self.lib_dao / "Core" / "Kernel" / "notes.txt"
        self.unknown_file.write_text("keep-me")

    def test_dry_run_is_default_and_deletes_nothing(self):
        plan = pruner.plan_prune(self.formal)
        self.assertEqual(plan.live_module_count, 1)
        self.assertEqual(plan.stale_modules, ("Dao.Core.Kernel.Deleted", "Dao.Obsolete.Sub.OldMod"))
        self.assertEqual(len(plan.stale_files), 22)
        self.assertEqual(plan.skipped_unknown, (self.unknown_file,))

        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(SCRIPTS_DIR / "prune_stale_oleans.py"),
             "--project-dir", str(self.formal), "--json"],
            capture_output=True, text=True, check=True,
        )
        data = json.loads(proc.stdout)
        self.assertEqual(data["mode"], "dry-run")
        self.assertEqual(data["deleted_files"], 0)
        self.assertEqual(data["stale_module_count"], 2)
        self.assertEqual(data["stale_file_count"], 22)
        # All files still exist after default dry-run
        self.assertTrue((self.lib_dao / "Core" / "Kernel" / "Deleted.olean").is_file())

    def test_apply_deletes_only_stale_artifacts_and_empty_subdirs(self):
        plan = pruner.plan_prune(self.formal)
        deleted_files, deleted_dirs = pruner.apply_prune(plan)
        self.assertEqual(deleted_files, 22)
        self.assertEqual(deleted_dirs, 4)  # Obsolete/Sub and Obsolete under both lib/lean and ir

        # Live artifacts, package files, unknown files, and Dao build roots remain untouched
        self.assertTrue((self.lib_dao / "Core" / "Kernel" / "Live.olean").is_file())
        self.assertTrue((self.ir_dao / "Core" / "Kernel" / "Live.setup.json").is_file())
        self.assertTrue(self.pkg_olean.is_file())
        self.assertTrue(self.unknown_file.is_file())
        self.assertTrue(self.lib_dao.is_dir())
        self.assertTrue(self.ir_dao.is_dir())
        self.assertFalse((self.lib_dao / "Obsolete").exists())
        self.assertFalse((self.ir_dao / "Obsolete").exists())

        # Re-planning is now clean
        self.assertEqual(pruner.plan_prune(self.formal).stale_files, ())

    def test_unlinking_readonly_hardlinked_cache_artifact_preserves_cache_copy(self):
        cache_art = self.root / "cache_art.olean"
        cache_art.write_text("cached-bytes")
        os.chmod(cache_art, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)  # 0444 like Lake cache
        stale_link = self.lib_dao / "Core" / "Kernel" / "CachedStale.olean"
        os.link(cache_art, stale_link)

        plan = pruner.plan_prune(self.formal)
        self.assertIn(stale_link, plan.stale_files)
        pruner.apply_prune(plan)
        self.assertFalse(stale_link.exists())
        self.assertTrue(cache_art.is_file())
        self.assertEqual(cache_art.read_text(), "cached-bytes")

    def test_core_isolated_src_dir_parent_resolution(self):
        iso = self.formal / "core-isolated"
        iso.mkdir()
        (iso / "lakefile.toml").write_text('name = "daoCoreIsolated"\nsrcDir = ".."\n')
        iso_lib = iso / ".lake" / "build" / "lib" / "lean" / "Dao" / "Core" / "Kernel"
        iso_lib.mkdir(parents=True)
        (iso_lib / "Live.olean").write_text("live")
        (iso_lib / "Ghost.olean").write_text("stale")

        plan = pruner.plan_prune(iso)
        self.assertEqual(plan.dao_src_dir, self.formal / "Dao")
        self.assertEqual(plan.stale_modules, ("Dao.Core.Kernel.Ghost",))
        pruner.apply_prune(plan)
        self.assertTrue((iso_lib / "Live.olean").is_file())
        self.assertFalse((iso_lib / "Ghost.olean").exists())

    def test_refuses_symlinked_build_dir_and_missing_or_empty_dao_src(self):
        # Empty Dao dir
        empty_proj = self.root / "empty_proj"
        (empty_proj / "Dao").mkdir(parents=True)
        with self.assertRaisesRegex(ValueError, "zero live"):
            pruner.plan_prune(empty_proj)

        # Missing Dao dir
        missing_proj = self.root / "missing_proj"
        missing_proj.mkdir()
        with self.assertRaisesRegex(ValueError, "not found"):
            pruner.plan_prune(missing_proj)

        # Symlinked .lake/build
        sym_proj = self.root / "sym_proj"
        (sym_proj / "Dao").mkdir(parents=True)
        (sym_proj / "Dao" / "A.lean").write_text("def a := 1\n")
        (sym_proj / ".lake").mkdir()
        (sym_proj / ".lake" / "build").symlink_to(self.formal / ".lake" / "build")
        with self.assertRaisesRegex(ValueError, "symlink"):
            pruner.plan_prune(sym_proj)


if __name__ == "__main__":
    unittest.main()
