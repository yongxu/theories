"""Unit tests for `tools/research/physics_fast_head.py`.

Pure Python stdlib, `-B -O -W error`-safe (zero bare `assert`, zero literal home paths).
"""
from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.research import physics_fast_head  # noqa: E402

HOME_NEEDLE = "/" + "Users" + "/"


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _commit_file(repo: Path, rel_path: str, content: str, message: str) -> str:
    full = repo / rel_path
    full.parent.mkdir(parents=True, exist_ok=True)
    full.write_text(content, encoding="utf-8")
    _git(repo, "add", rel_path)
    _git(repo, "commit", "-m", message)
    return _git(repo, "rev-parse", "HEAD")


class PhysicsFastHeadTests(unittest.TestCase):
    def _init_temp_repo(self, tmp: str) -> Path:
        repo = Path(tmp) / "repo"
        repo.mkdir()
        _git(repo, "init", "-b", "main")
        _git(repo, "config", "user.name", "Test User")
        _git(repo, "config", "user.email", "test@example.com")
        _commit_file(repo, "README.md", "# Base\n", "init main")
        _git(repo, "branch", "integration/physics-frontier", "main")
        return repo

    def test_disjoint_land_and_idempotent_reland(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._init_temp_repo(tmp)
            main_before = _git(repo, "rev-parse", "main")

            _git(repo, "checkout", "-b", "antigravity/cfp11a-test", "main")
            sha_a = _commit_file(repo, "pkg_a/A.lean", "-- A\n", "add A")

            _git(repo, "checkout", "-b", "antigravity/cfp11c-test", "main")
            sha_b = _commit_file(repo, "pkg_b/B.lean", "-- B\n", "add B")
            _git(repo, "checkout", "main")

            res_a = physics_fast_head.cmd_land(
                repo, "antigravity/cfp11a-test", "land A", "integration/physics-frontier", False
            )
            self.assertEqual(res_a["status"], "fast_forwarded")
            self.assertFalse(res_a["build_check"])
            self.assertEqual(res_a["new_sha"], sha_a)

            res_b = physics_fast_head.cmd_land(
                repo, "antigravity/cfp11c-test", "land B", "integration/physics-frontier", False
            )
            self.assertEqual(res_b["status"], "merged")
            self.assertFalse(res_b["build_check"])
            self.assertEqual(res_b["merged_sha"], sha_b)

            # Fast-head sees both files; main and worktree list remain untouched.
            self.assertEqual(_git(repo, "rev-parse", "main"), main_before)
            self.assertEqual(
                _git(repo, "show", "integration/physics-frontier:pkg_a/A.lean"),
                "-- A",
            )
            self.assertEqual(
                _git(repo, "show", "integration/physics-frontier:pkg_b/B.lean"),
                "-- B",
            )
            wt_lines = _git(repo, "worktree", "list").splitlines()
            self.assertEqual(len(wt_lines), 1)

            res_re = physics_fast_head.cmd_land(
                repo, "antigravity/cfp11c-test", "reland B", "integration/physics-frontier", False
            )
            self.assertEqual(res_re["status"], "already_merged")
            self.assertEqual(res_re["new_sha"], res_b["new_sha"])

    def test_hotspot_guard_blocks_all_protected_hotspots(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._init_temp_repo(tmp)
            head_before = _git(repo, "rev-parse", "integration/physics-frontier")

            cases = [
                (
                    "antigravity/bad-lakefile",
                    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
                ),
                (
                    "antigravity/bad-core",
                    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Modal.lean",
                ),
                (
                    "antigravity/bad-lenses-json",
                    "theories/becoming/results/data/living-lenses.json",
                ),
                (
                    "antigravity/bad-one-page",
                    "theories/becoming/ONE-PAGE.md",
                ),
                (
                    "antigravity/bad-kernel-md",
                    "theories/becoming/KERNEL.md",
                ),
            ]
            for bname, rel in cases:
                _git(repo, "checkout", "-b", bname, "main")
                _commit_file(repo, rel, "bad edit\n", f"touch {rel}")
            _git(repo, "checkout", "main")

            for bname, _ in cases:
                with self.assertRaises(physics_fast_head.FastHeadError) as ctx:
                    physics_fast_head.cmd_land(
                        repo, bname, "bad", "integration/physics-frontier", False
                    )
                self.assertEqual(ctx.exception.code, "hotspot_violation")
                self.assertEqual(
                    _git(repo, "rev-parse", "integration/physics-frontier"),
                    head_before,
                )

    def test_peer_branched_off_newer_main_with_hc1_hotspots_lands_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._init_temp_repo(tmp)

            # Advance fast-head on an older main.
            _git(repo, "checkout", "-b", "antigravity/cfp11a-old", "main")
            _commit_file(repo, "pkg_a/A.lean", "-- A\n", "add A")
            _git(repo, "checkout", "main")
            physics_fast_head.cmd_land(
                repo, "antigravity/cfp11a-old", "land A", "integration/physics-frontier", False
            )

            # Advance main with HC1 hotspot edits while integration/physics-frontier is still behind.
            _commit_file(
                repo,
                "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
                "name = 'HC1'\n",
                "HC1 update on main",
            )
            _commit_file(
                repo,
                "theories/becoming/results/data/living-lenses.json",
                "{}\n",
                "HC1 lens json",
            )

            # Peer branches off newer main and only edits its own disjoint path.
            _git(repo, "checkout", "-b", "antigravity/cfp12-new-main", "main")
            _commit_file(repo, "pkg_c/C.lean", "-- C\n", "add C")
            _git(repo, "checkout", "main")

            res = physics_fast_head.cmd_land(
                repo, "antigravity/cfp12-new-main", "land C", "integration/physics-frontier", False
            )
            self.assertEqual(res["status"], "merged")
            self.assertFalse(res["build_check"])
            self.assertEqual(
                _git(repo, "show", "integration/physics-frontier:pkg_c/C.lean"),
                "-- C",
            )

    def test_conflict_rejected_cleanly_without_ref_mutation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._init_temp_repo(tmp)

            _git(repo, "checkout", "-b", "antigravity/cfp11-left", "main")
            _commit_file(repo, "shared/Note.md", "left line\n", "left")

            _git(repo, "checkout", "-b", "antigravity/cfp12-right", "main")
            _commit_file(repo, "shared/Note.md", "right line\n", "right")
            _git(repo, "checkout", "main")

            first = physics_fast_head.cmd_land(
                repo, "antigravity/cfp11-left", "land left", "integration/physics-frontier", False
            )
            head_mid = first["new_sha"]

            with self.assertRaises(physics_fast_head.FastHeadError) as ctx:
                physics_fast_head.cmd_land(
                    repo, "antigravity/cfp12-right", "land right", "integration/physics-frontier", False
                )
            self.assertEqual(ctx.exception.code, "merge_conflict")
            self.assertIn("shared/Note.md", ctx.exception.details.get("conflicts", []))
            self.assertEqual(_git(repo, "rev-parse", "integration/physics-frontier"), head_mid)

    def test_sync_main_and_status_peer_visibility(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = self._init_temp_repo(tmp)

            _git(repo, "checkout", "-b", "antigravity/cfp11a-feat", "main")
            _commit_file(repo, "feat/F.lean", "-- F\n", "add F")

            _git(repo, "checkout", "-b", "antigravity/cfp11b-unlanded", "main")
            sha_unlanded = _commit_file(repo, "feat/G.lean", "-- G\n", "add G")
            _git(repo, "checkout", "main")

            physics_fast_head.cmd_land(
                repo, "antigravity/cfp11a-feat", "land F", "integration/physics-frontier", False
            )
            _commit_file(repo, "upstream/U.md", "upstream update\n", "advance main")

            sync_res = physics_fast_head.cmd_sync_main(repo, "integration/physics-frontier", "main")
            self.assertEqual(sync_res["status"], "synced")
            self.assertFalse(sync_res["build_check"])
            self.assertEqual(
                _git(repo, "show", "integration/physics-frontier:upstream/U.md"),
                "upstream update",
            )
            self.assertEqual(
                _git(repo, "show", "integration/physics-frontier:feat/F.lean"),
                "-- F",
            )

            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-O",
                    "-W",
                    "error",
                    str(ROOT / "tools/research/physics_fast_head.py"),
                    "--repo",
                    str(repo),
                    "status",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
            status_json = json.loads(proc.stdout)
            self.assertEqual(status_json["status"], "ok")
            self.assertFalse(status_json["build_check"])
            self.assertGreaterEqual(status_json["ahead_of_base"], 1)

            peers = status_json["peer_branches"]
            self.assertTrue(peers["antigravity/cfp11a-feat"]["merged_into_head"])
            self.assertEqual(peers["antigravity/cfp11a-feat"]["ahead_of_head"], 0)
            self.assertEqual(peers["antigravity/cfp11b-unlanded"]["sha"], sha_unlanded)
            self.assertFalse(peers["antigravity/cfp11b-unlanded"]["merged_into_head"])
            self.assertEqual(peers["antigravity/cfp11b-unlanded"]["ahead_of_head"], 1)

    def test_python_hygiene_no_bare_asserts_or_home_paths(self) -> None:
        for py_path in (
            ROOT / "tools/research/physics_fast_head.py",
            Path(__file__).resolve(),
        ):
            src = py_path.read_text(encoding="utf-8")
            self.assertNotIn(HOME_NEEDLE, src, py_path.name)
            tree = ast.parse(src, filename=str(py_path))
            bare_asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(bare_asserts, [], py_path.name)


if __name__ == "__main__":
    unittest.main()
