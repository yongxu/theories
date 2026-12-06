"""Verification gates for Warp & Weft Living Lenses (`tools/research/living_lenses.py`).

Pure Python stdlib, `-B -O`-safe (zero bare `assert`, zero literal home paths).
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.research import living_lenses  # noqa: E402

HOME_NEEDLE = "/" + "Users" + "/"
LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
VALID_ROLES = frozenset({
    "spine-operational",
    "spine-constructive",
    "living-lens",
    "transverse-bridge",
    "archived-capstone",
    "unmapped_yet",
})


class LivingLensesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.snap = json.loads(living_lenses.OUT_JSON.read_text(encoding="utf-8"))
        cls.manifest = json.loads(living_lenses.MANIFEST_PATH.read_text(encoding="utf-8"))

    def test_cli_check_matches_committed_outputs_exactly(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(ROOT / "tools/research/living_lenses.py"), "--check"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["status"], "ok")

    def test_full_manifest_coverage_and_valid_roles(self) -> None:
        manifest_mods = {m["module"] for m in self.manifest["modules"]}
        snap_mods = {m["module"] for m in self.snap["modules"]}
        self.assertEqual(snap_mods, manifest_mods)
        self.assertEqual(self.snap["manifest_total_modules"], len(manifest_mods))
        for row in self.snap["modules"]:
            self.assertIn(row["role"], VALID_ROLES)
        self.assertEqual(self.snap["unmapped_yet_modules"], [])

    def test_irreducible_carrier_razor_and_verified_pillars(self) -> None:
        required_keys = (
            "native_predicament_en",
            "native_predicament_zh",
            "irreducible_carrier_en",
            "irreducible_carrier_zh",
            "divergence_and_walls_en",
            "divergence_and_walls_zh",
        )
        for lens in self.snap["living_lenses"]:
            self.assertGreater(lens["module_count"], 0, lens["id"])
            for k in required_keys:
                self.assertTrue(lens["razor"][k].strip(), f"{lens['id']}:{k}")
            self.assertTrue(lens["verified_pillar_coverage"], f"{lens['id']} has empty pillar coverage")
        tb = self.snap["transverse_bridge"]
        self.assertGreater(tb["module_count"], 0)
        self.assertTrue(tb["verified_pillar_coverage"])
        for k in required_keys:
            self.assertTrue(tb[k].strip(), f"transverse:{k}")

    def test_anti_duplication_ratchet_non_increasing(self) -> None:
        dups = self.snap["duplicate_primitives"]
        for prim, limit in dups["baseline"].items():
            self.assertLessEqual(
                dups["observed"][prim],
                limit,
                f"Duplicate {prim} count exceeded baseline ({dups['observed'][prim]} > {limit})",
            )

    def test_links_resolve_and_en_zh_section_parity(self) -> None:
        en_text = living_lenses.OUT_EN.read_text(encoding="utf-8")
        zh_text = living_lenses.OUT_ZH.read_text(encoding="utf-8")
        en_h2 = [ln for ln in en_text.splitlines() if ln.startswith("## ")]
        zh_h2 = [ln for ln in zh_text.splitlines() if ln.startswith("## ")]
        self.assertEqual(len(en_h2), len(zh_h2))
        self.assertGreaterEqual(len(en_h2), 5)
        for doc_path, text in ((living_lenses.OUT_EN, en_text), (living_lenses.OUT_ZH, zh_text)):
            for target in LINK_RE.findall(text):
                if target.startswith(("http://", "https://", "#")):
                    continue
                rel_target = target.split("#", 1)[0]
                resolved = (doc_path.parent / rel_target).resolve()
                self.assertTrue(resolved.exists(), f"Broken link {target!r} in {doc_path.name}")

    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        for py_path in (
            ROOT / "tools/research/living_lenses.py",
            Path(__file__).resolve(),
        ):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)


if __name__ == "__main__":
    unittest.main()
