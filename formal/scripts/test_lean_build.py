import json
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import lean_build  # noqa: E402


class LeanBuildTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.project = self.root / "formal"
        self.lib = self.project / ".lake" / "build" / "lib" / "lean"
        self.ir = self.project / ".lake" / "build" / "ir"
        (self.lib / "Dao" / "Core").mkdir(parents=True)
        (self.ir / "Dao" / "Core").mkdir(parents=True)
        self.fake_lake = self.root / "fake-lake"

    def _write_module(self, mod: str, ohash: str, *, synthetic: bool = False):
        rel = Path(*mod.split("."))
        olean = (self.lib / rel).with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        olean.write_bytes(b"olean-" + mod.encode())
        olean.with_suffix(".olean.hash").write_text(ohash + "\n", encoding="utf-8")
        trace = {
            "synthetic": synthetic,
            "outputs": {"o": [f"{ohash}.olean"]},
            "depHash": ohash,
        }
        olean.with_suffix(".trace").write_text(json.dumps(trace), encoding="utf-8")
        return olean

    def _write_fake_lake(self, query_lines: list[str] | None = None, build_rc: int = 0):
        lines_payload = "\n".join(query_lines or [])
        self.fake_lake.write_text(
            "#!/bin/sh\n"
            'for arg in "$@"; do\n'
            '  if [ "$arg" = "query" ]; then\n'
            f"    cat <<'EOF'\n{lines_payload}\nEOF\n"
            "    exit 0\n"
            "  fi\n"
            "done\n"
            f"exit {build_rc}\n",
            encoding="utf-8",
        )
        self.fake_lake.chmod(0o755)

    def test_local_compiled_build_with_setup_json_passes(self):
        dep_art = self._write_module("Dao.Core.Dep", "1111")
        self._write_module("Dao.Core.Top", "2222")
        setup_path = self.ir / "Dao" / "Core" / "Top.setup.json"
        setup_path.write_text(
            json.dumps({"name": "Dao.Core.Top", "importArts": {"Dao.Core.Dep": [str(dep_art)]}}),
            encoding="utf-8",
        )
        self._write_fake_lake()
        env = lean_build.checked_dao_env(
            self.project, "Dao.Core.Top", ["Dao.Core.Dep", "Dao.Core.Top"],
            toolchain="tc", lake=self.fake_lake,
        )
        self.assertEqual(env["LEAN_PATH"], str(self.lib))

    def test_cache_restored_synthetic_build_without_setup_json_passes(self):
        dep_art = self._write_module("Dao.Core.Dep", "1111", synthetic=True)
        self._write_module("Dao.Core.Top", "2222", synthetic=True)
        self._write_fake_lake(
            query_lines=[
                json.dumps({"name": "Dao.Core.Top", "importArts": {"Dao.Core.Dep": [str(dep_art)]}}),
                json.dumps(["Dao.Core.Dep"]),
                json.dumps(str(dep_art)),
            ]
        )
        env = lean_build.checked_dao_env(
            self.project, "Dao.Core.Top", ["Dao.Core.Dep", "Dao.Core.Top"],
            toolchain="tc", lake=self.fake_lake,
        )
        self.assertEqual(env["LEAN_PATH"], str(self.lib))

    def test_missing_setup_json_on_non_synthetic_build_is_rejected(self):
        dep_art = self._write_module("Dao.Core.Dep", "1111", synthetic=False)
        self._write_module("Dao.Core.Top", "2222", synthetic=False)
        self._write_fake_lake(
            query_lines=[
                json.dumps({"name": "Dao.Core.Top", "importArts": {"Dao.Core.Dep": [str(dep_art)]}}),
                json.dumps(["Dao.Core.Dep"]),
                json.dumps(str(dep_art)),
            ]
        )
        with self.assertRaisesRegex(ValueError, "Missing setup metadata"):
            lean_build.checked_dao_env(
                self.project, "Dao.Core.Top", ["Dao.Core.Dep", "Dao.Core.Top"],
                toolchain="tc", lake=self.fake_lake,
            )

    def test_cache_restored_extra_transitive_import_is_rejected(self):
        dep_art = self._write_module("Dao.Core.Dep", "1111", synthetic=True)
        self._write_module("Dao.Core.Top", "2222", synthetic=True)
        self._write_fake_lake(
            query_lines=[
                json.dumps({"name": "Dao.Core.Top", "importArts": {"Dao.Core.Dep": [str(dep_art)]}}),
                json.dumps(["Dao.Core.Dep", "Dao.Core.Sneaky"]),
                json.dumps(str(dep_art)),
            ]
        )
        with self.assertRaisesRegex(ValueError, "import paths differ"):
            lean_build.checked_dao_env(
                self.project, "Dao.Core.Top", ["Dao.Core.Dep", "Dao.Core.Top"],
                toolchain="tc", lake=self.fake_lake,
            )

    def test_cache_restored_external_olean_path_is_rejected(self):
        dep_art = self._write_module("Dao.Core.Dep", "1111", synthetic=True)
        self._write_module("Dao.Core.Top", "2222", synthetic=True)
        foreign = str(self.root / "elsewhere" / "Dep.olean")
        self._write_fake_lake(
            query_lines=[
                json.dumps({"name": "Dao.Core.Top", "importArts": {"Dao.Core.Dep": [str(dep_art)]}}),
                json.dumps(["Dao.Core.Dep"]),
                json.dumps(foreign),
            ]
        )
        with self.assertRaisesRegex(ValueError, "import paths differ"):
            lean_build.checked_dao_env(
                self.project, "Dao.Core.Top", ["Dao.Core.Dep", "Dao.Core.Top"],
                toolchain="tc", lake=self.fake_lake,
            )

    def test_hash_mismatch_and_symlinked_olean_are_rejected(self):
        dep_art = self._write_module("Dao.Core.Dep", "1111", synthetic=True)
        top_art = self._write_module("Dao.Core.Top", "2222", synthetic=True)
        self._write_fake_lake(
            query_lines=[
                json.dumps({"name": "Dao.Core.Top", "importArts": {"Dao.Core.Dep": [str(dep_art)]}}),
                json.dumps(["Dao.Core.Dep"]),
                json.dumps(str(dep_art)),
            ]
        )
        # Tamper .olean.hash
        top_art.with_suffix(".olean.hash").write_text("9999\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "differs from Lake trace"):
            lean_build.checked_dao_env(
                self.project, "Dao.Core.Top", ["Dao.Core.Dep", "Dao.Core.Top"],
                toolchain="tc", lake=self.fake_lake,
            )
        # Restore hash, replace dep .olean with symlink
        top_art.with_suffix(".olean.hash").write_text("2222\n", encoding="utf-8")
        target = self.root / "real.olean"
        target.write_bytes(b"real")
        dep_art.unlink()
        dep_art.symlink_to(target)
        with self.assertRaisesRegex(ValueError, "local compiled module"):
            lean_build.checked_dao_env(
                self.project, "Dao.Core.Top", ["Dao.Core.Dep", "Dao.Core.Top"],
                toolchain="tc", lake=self.fake_lake,
            )


if __name__ == "__main__":
    unittest.main()
