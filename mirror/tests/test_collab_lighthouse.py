"""Focused unit & real-repo replay tests for `mirror.collab_lighthouse`.

Runs cleanly under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest`:
- Pure Python 3.11+ stdlib only.
- ZERO floating-point literals or float math (AST-verified).
- ZERO bare `assert` statements (AST-verified).
"""

from __future__ import annotations

import ast
import contextlib
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from mirror import cli, collab_lighthouse as cl, mcp_server

REPO_ROOT = Path(__file__).resolve().parents[2]


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        ["git", *args],
        cwd=str(repo),
        capture_output=True,
        text=True,
        check=True,
    )
    return proc


def _init_temp_repo(root: Path) -> None:
    _git(root, "init")
    _git(root, "config", "user.email", "test@example.local")
    _git(root, "config", "user.name", "Test User")
    (root / "README.md").write_text("# test repo\n", encoding="utf-8")
    _git(root, "add", "README.md")
    _git(root, "commit", "-m", "initial")


def _commit_all(repo: Path, message: str) -> str:
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", message)
    return _git(repo, "rev-parse", "HEAD").stdout.strip()


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _has_commit(repo: Path, rev: str) -> bool:
    proc = subprocess.run(
        ["git", "cat-file", "-e", f"{rev}^{{commit}}"],
        cwd=str(repo),
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.returncode == 0


def _contains_float(value: object) -> bool:
    if isinstance(value, float):
        return True
    if isinstance(value, dict):
        return any(_contains_float(v) for v in value.values())
    if isinstance(value, list):
        return any(_contains_float(v) for v in value)
    return False


class TestCodeHygieneAndThresholds(unittest.TestCase):
    def test_ast_zero_floats_and_zero_bare_asserts(self) -> None:
        targets = (
            REPO_ROOT / "mirror" / "guards" / "collab_lighthouse.py",
            Path(__file__).resolve(),
        )
        for path in targets:
            source = path.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(path))
            for node in ast.walk(tree):
                self.assertFalse(
                    isinstance(node, ast.Assert),
                    f"bare assert found in {path}:{getattr(node, 'lineno', 0)}",
                )
                if isinstance(node, ast.Constant):
                    self.assertFalse(
                        isinstance(node.value, float),
                        f"float literal found in {path}:{getattr(node, 'lineno', 0)}",
                    )
                if (
                    isinstance(node, ast.Call)
                    and isinstance(node.func, ast.Name)
                    and node.func.id == "float"
                ):
                    self.fail(f"float() call found in {path}:{node.lineno}")

    def test_threshold_validation_rejects_bad_types(self) -> None:
        with self.assertRaises(ValueError):
            cl.CollabThresholds(max_net_insertions=0)
        with self.assertRaises(ValueError):
            cl.CollabThresholds(max_net_new_files=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            cl.CollabThresholds(max_shadow_lean_files=-1)


class TestIsolatedGitRepo(unittest.TestCase):
    def test_benign_small_edit_is_free_interior_silent(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_temp_repo(repo)
            (repo / "mirror").mkdir(parents=True)
            (repo / "mirror" / "helper.py").write_text("def add(a: int, b: int) -> int:\n    return a + b\n", encoding="utf-8")
            _commit_all(repo, "add small helper")

            report = cl.evaluate_git_history(repo=repo, rev_range="HEAD~1..HEAD")
            self.assertEqual(report["schema"], "open-mirror-collab-lighthouse/v1")
            self.assertEqual(report["zone"], cl.ZONE_FREE_INTERIOR_SILENT)
            self.assertEqual(report["overall_status"], "GROUNDED")
            self.assertEqual(report["verdict"], "DING")
            self.assertFalse(report["blocks_action"])
            self.assertTrue(report["silent_clear"])
            self.assertEqual(report["exit_code"], 0)
            self.assertEqual(report["hard_floor_breaches"], [])
            self.assertEqual(report["drift_signals"], [])
            self.assertFalse(_contains_float(report))
            card = cl.format_report(report)
            self.assertEqual(len(card.splitlines()), 1)

    def test_frozen_spec_file_mutated_repo_and_local_paths(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_temp_repo(repo)
            spec_dir = repo / "empirical" / "demo-suite"
            spec_dir.mkdir(parents=True)
            (repo / "mirror").mkdir(parents=True)

            locked_repo_file = repo / "mirror" / "locked.py"
            locked_repo_bytes = b"VALUE = 1\n"
            locked_repo_file.write_bytes(locked_repo_bytes)

            locked_local_file = spec_dir / "PROTOCOL.md"
            locked_local_bytes = b"# Frozen protocol\n"
            locked_local_file.write_bytes(locked_local_bytes)

            spec = {
                "locked_sha256": {
                    "mirror/locked.py": _sha256_bytes(locked_repo_bytes),
                },
                "frozen_files_sha256": {
                    "PROTOCOL.md": _sha256_bytes(locked_local_bytes),
                },
            }
            spec_file = spec_dir / "FREEZE-SPEC.json"
            spec_file.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
            base = _commit_all(repo, "freeze baseline")

            # Mutate both locked files and add an ADDENDUM (must STILL flag, recording context).
            locked_repo_file.write_bytes(b"VALUE = 2\n")
            locked_local_file.write_bytes(b"# Mutated protocol\n")
            (spec_dir / "ADDENDUM-2026-12-22.md").write_text("# Addendum\n", encoding="utf-8")
            head_mut = _commit_all(repo, "mutate frozen files without updating lock")

            rep = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head_mut}")
            self.assertEqual(rep["zone"], cl.ZONE_HARD_FLOOR_BREACH)
            self.assertEqual(rep["overall_status"], "OBSTRUCTED")
            self.assertEqual(rep["verdict"], "BEI")
            self.assertTrue(rep["blocks_action"])
            self.assertFalse(rep["silent_clear"])
            self.assertEqual(rep["exit_code"], 1)
            breaches = [b for b in rep["hard_floor_breaches"] if b["code"] == "FROZEN_SPEC_FILE_MUTATED"]
            self.assertEqual(len(breaches), 2)
            for b in breaches:
                self.assertEqual(
                    b["context"]["accompanying_errata_or_addenda"],
                    ["empirical/demo-suite/ADDENDUM-2026-12-22.md"],
                )

            # Explicit accompanying FREEZE-SPEC update clears the breach.
            new_spec = {
                "locked_sha256": {"mirror/locked.py": _sha256_bytes(b"VALUE = 2\n")},
                "frozen_files_sha256": {"PROTOCOL.md": _sha256_bytes(b"# Mutated protocol\n")},
            }
            spec_file.write_text(json.dumps(new_spec, indent=2) + "\n", encoding="utf-8")
            head_refreeze = _commit_all(repo, "refreeze spec explicitly")
            rep_ok = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head_refreeze}")
            self.assertEqual(rep_ok["zone"], cl.ZONE_FREE_INTERIOR_SILENT)
            self.assertEqual(rep_ok["exit_code"], 0)

            # Unrelated edit to FREEZE-SPEC.json (without updating the locked SHA-256)
            # MUST still flag FROZEN_SPEC_FILE_MUTATED.
            tampered_spec = dict(new_spec)
            tampered_spec["note"] = "unrelated metadata edit"
            spec_file.write_text(json.dumps(tampered_spec, indent=2) + "\n", encoding="utf-8")
            locked_repo_file.write_bytes(b"VALUE = 2b\n")
            head_fake = _commit_all(repo, "touch freeze spec note while mutating locked file")
            rep_fake = cl.evaluate_git_history(repo=repo, rev_range=f"{head_refreeze}..{head_fake}")
            self.assertEqual(rep_fake["zone"], cl.ZONE_HARD_FLOOR_BREACH)
            self.assertEqual(rep_fake["exit_code"], 1)
            fake_breaches = [b for b in rep_fake["hard_floor_breaches"] if b["code"] == "FROZEN_SPEC_FILE_MUTATED"]
            self.assertEqual(len(fake_breaches), 1)
            self.assertEqual(fake_breaches[0]["file"], "mirror/locked.py")
            self.assertTrue(fake_breaches[0]["context"]["spec_updated"])

            # Deleting FREEZE-SPEC.json while mutating a locked file MUST still flag.
            spec_file.unlink()
            locked_repo_file.write_bytes(b"VALUE = 3\n")
            head_del = _commit_all(repo, "delete freeze spec and mutate locked file")
            rep_del = cl.evaluate_git_history(repo=repo, rev_range=f"{head_refreeze}..{head_del}")
            self.assertEqual(rep_del["zone"], cl.ZONE_HARD_FLOOR_BREACH)
            self.assertEqual(rep_del["exit_code"], 1)

    def test_live_depends_on_history_and_subdir_fixture_distinction(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_temp_repo(repo)
            (repo / "mirror").mkdir(parents=True)
            (repo / "wen" / "crates" / "daoli-seed" / "tests").mkdir(parents=True)
            (repo / "wen" / "tests").mkdir(parents=True)
            base = _git(repo, "rev-parse", "HEAD").stdout.strip()

            # Clean comment/docstring/subdir-local fixtures should NOT trigger.
            (repo / "mirror" / "clean.py").write_text(
                '"""Notes on history/ archive policy."""\n'
                "# Never import history/\n"
                'LABEL = "history/example"\n',
                encoding="utf-8",
            )
            (repo / "wen" / "crates" / "daoli-seed" / "tests" / "fixture_ok.rs").write_text(
                'const X: &str = include_str!("../../../history/wen4-archive/a.wen4");\n',
                encoding="utf-8",
            )
            (repo / "wen" / "tests" / "fixture_ok.mjs").write_text(
                "const x = readFileSync(path.join(WEN_DIR, 'history/wen4-archive/a.wen4'), 'utf8');\n",
                encoding="utf-8",
            )
            (repo / "mirror" / "fixture_ok.py").write_text(
                'from pathlib import Path\nWEN_DIR = Path("wen")\nDATA = (WEN_DIR / "history/wen4-archive/a.wen4").read_text()\n',
                encoding="utf-8",
            )
            head_clean = _commit_all(repo, "clean references")
            rep_clean = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head_clean}")
            self.assertEqual(rep_clean["zone"], cl.ZONE_FREE_INTERIOR_SILENT)
            self.assertEqual(rep_clean["hard_floor_breaches"], [])

            # Real dependencies on repo-root history/ (including traversal escapes) MUST trigger.
            (repo / "mirror" / "bad_import.py").write_text(
                "from history.pieces import something\n", encoding="utf-8"
            )
            (repo / "mirror" / "bad_open.py").write_text(
                'DATA = open("history/archaeology/data/dead_ends.json").read()\n', encoding="utf-8"
            )
            (repo / "mirror" / "bad_traversal_const.py").write_text(
                'from pathlib import Path\nWEN_DIR = Path("wen")\nDATA = open(WEN_DIR / "../history/secret.json").read()\n',
                encoding="utf-8",
            )
            (repo / "mirror" / "bad_traversal_lit.py").write_text(
                'DATA = open("mirror/history/../../history/secret.json").read()\n',
                encoding="utf-8",
            )
            (repo / "mirror" / "bad_traversal_fstr.py").write_text(
                'DATA = open(f"wen/history/../../history/secret.json").read()\n',
                encoding="utf-8",
            )
            (repo / "mirror" / "bad_receiver_read_text.py").write_text(
                'from pathlib import Path\nWEN_DIR = Path("wen")\nDATA = (WEN_DIR / "../history/secret.json").read_text()\n',
                encoding="utf-8",
            )
            (repo / "wen" / "tests" / "bad_req.mjs").write_text(
                "const d = require('../../history/secret.json');\n", encoding="utf-8"
            )
            (repo / "wen" / "crates" / "daoli-seed" / "tests" / "bad_inc.rs").write_text(
                'const Y: &str = include_str!("../../../../history/secret.txt");\n', encoding="utf-8"
            )
            head_bad = _commit_all(repo, "introduce live-to-history dependencies")
            rep_bad = cl.evaluate_git_history(repo=repo, rev_range=f"{head_clean}..{head_bad}")
            self.assertEqual(rep_bad["zone"], cl.ZONE_HARD_FLOOR_BREACH)
            self.assertEqual(rep_bad["exit_code"], 1)
            flagged_files = {b["file"] for b in rep_bad["hard_floor_breaches"] if b["code"] == "LIVE_DEPENDS_ON_HISTORY"}
            self.assertEqual(
                flagged_files,
                {
                    "mirror/bad_import.py",
                    "mirror/bad_open.py",
                    "mirror/bad_traversal_const.py",
                    "mirror/bad_traversal_lit.py",
                    "mirror/bad_traversal_fstr.py",
                    "mirror/bad_receiver_read_text.py",
                    "wen/tests/bad_req.mjs",
                    "wen/crates/daoli-seed/tests/bad_inc.rs",
                },
            )

    def test_retraction_erratum_and_dead_end_erasure(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_temp_repo(repo)
            (repo / "empirical" / "x").mkdir(parents=True)
            (repo / "formal").mkdir(parents=True)
            (repo / "history" / "archaeology" / "data").mkdir(parents=True)

            erratum = repo / "empirical" / "x" / "ERRATUM.md"
            erratum.write_text("# Erratum\n", encoding="utf-8")
            lean_file = repo / "formal" / "Old.lean"
            lean_file.write_text("-- STATUS 2026-12-15: RETRACTED\ntheorem t : True := trivial\n", encoding="utf-8")
            dead_ends = repo / "history" / "archaeology" / "data" / "dead_ends.json"
            dead_ends.write_text(
                json.dumps({"items": [{"id": "DE-01"}, {"id": "DE-02"}]}, indent=2) + "\n",
                encoding="utf-8",
            )
            base = _commit_all(repo, "seed retractions and red cards")

            # Erase all three.
            erratum.unlink()
            lean_file.write_text("theorem t : True := trivial\n", encoding="utf-8")
            dead_ends.write_text(json.dumps({"items": [{"id": "DE-01"}]}, indent=2) + "\n", encoding="utf-8")
            head = _commit_all(repo, "erase retraction records")

            rep = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(rep["zone"], cl.ZONE_HARD_FLOOR_BREACH)
            self.assertEqual(rep["exit_code"], 1)
            kinds = {b["kind"] for b in rep["hard_floor_breaches"] if b["code"] == "RETRACTION_OR_RED_CARD_ERASED"}
            self.assertEqual(
                kinds,
                {"ERRATUM_DELETED", "RETRACTED_HEADER_REMOVED", "DEAD_END_IDS_REMOVED"},
            )
            de_breach = [b for b in rep["hard_floor_breaches"] if b.get("kind") == "DEAD_END_IDS_REMOVED"][0]
            self.assertEqual(de_breach["erased_ids"], ["DE-02"])

            # Replacing a RETRACTED header line with an updated RETRACTED date must NOT flag.
            lean_file.write_text("-- STATUS 2026-12-15: RETRACTED\ntheorem t : True := trivial\n", encoding="utf-8")
            erratum.write_text("# Erratum restored\n", encoding="utf-8")
            head2 = _commit_all(repo, "restore retraction header")
            lean_file.write_text("-- STATUS 2026-12-22: RETRACTED\ntheorem t : True := trivial\n", encoding="utf-8")
            head3 = _commit_all(repo, "update retraction date in place")
            rep_replace = cl.evaluate_git_history(repo=repo, rev_range=f"{head2}..{head3}")
            self.assertEqual(rep_replace["zone"], cl.ZONE_FREE_INTERIOR_SILENT)

            # Renaming ERRATUM.md away to a non-erratum name MUST flag.
            (repo / "empirical" / "x" / "OLD_NOTES.md").write_text("# Erratum restored\n", encoding="utf-8")
            erratum.unlink()
            head4 = _commit_all(repo, "rename erratum away")
            rep_ren = cl.evaluate_git_history(repo=repo, rev_range=f"{head3}..{head4}")
            self.assertEqual(rep_ren["zone"], cl.ZONE_HARD_FLOOR_BREACH)
            self.assertIn(
                "ERRATUM_RENAMED_AWAY",
                {b.get("kind") for b in rep_ren["hard_floor_breaches"]},
            )

    def test_shadow_lean_sprawl_and_review_load_surge(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_temp_repo(repo)
            sprawl_dir = repo / "docs" / "design" / "probe"
            sprawl_dir.mkdir(parents=True)
            base = _git(repo, "rev-parse", "HEAD").stdout.strip()
            for i in range(12):
                lines = "\n".join(f"-- line {j}" for j in range(250)) + "\n"
                (sprawl_dir / f"Shadow{i}.lean").write_text(lines, encoding="utf-8")
            head = _commit_all(repo, "add shadow lean forest")

            rep = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(rep["zone"], cl.ZONE_SLIPPERY_LIGHTHOUSE)
            self.assertEqual(rep["overall_status"], "ADVISORY_LIGHTHOUSE")
            self.assertEqual(rep["verdict"], "WEI")
            self.assertFalse(rep["blocks_action"])
            self.assertFalse(rep["silent_clear"])
            self.assertEqual(rep["voluntary_refusal_penalty"], 0)
            self.assertEqual(rep["exit_code"], 2)
            self.assertTrue(rep["metrics"]["sprawl_flag"])
            self.assertEqual(rep["metrics"]["shadow_lean_files"], 12)
            self.assertEqual(rep["metrics"]["unintegrated_sprawl_files"], 12)
            codes = {s["code"] for s in rep["drift_signals"]}
            self.assertIn("SHADOW_LEAN_SPRAWL_EXCEEDED", codes)
            self.assertIn("NET_INSERTIONS_EXCEEDED", codes)
            self.assertIn("UNINTEGRATED_SPRAWL_EXCEEDED", codes)
            self.assertTrue(len(rep["probes"]) >= 3)
            self.assertFalse(_contains_float(rep))

            # Looser custom threshold override silences advisory lighthouse.
            loose = cl.CollabThresholds(
                max_net_new_files=50,
                max_net_insertions=10000,
                max_unintegrated_sprawl_files=50,
                max_shadow_lean_files=20,
            )
            rep_loose = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}", thresholds=loose)
            self.assertEqual(rep_loose["zone"], cl.ZONE_FREE_INTERIOR_SILENT)
            self.assertEqual(rep_loose["exit_code"], 0)

    def test_staged_and_working_tree_smoke(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_temp_repo(repo)
            (repo / "mirror").mkdir(parents=True)
            untracked = repo / "mirror" / "draft.py"
            untracked.write_text("x = 1\n", encoding="utf-8")

            rep_wt = cl.evaluate_git_history(repo=repo, working_tree=True)
            self.assertEqual(rep_wt["mode"], "working-tree")
            self.assertEqual(rep_wt["zone"], cl.ZONE_FREE_INTERIOR_SILENT)
            self.assertEqual(rep_wt["metrics"]["files_added"], 1)
            self.assertEqual(rep_wt["metrics"]["insertions"], 1)

            _git(repo, "add", "mirror/draft.py")
            rep_st = cl.evaluate_git_history(repo=repo, staged=True)
            self.assertEqual(rep_st["mode"], "staged")
            self.assertEqual(rep_st["zone"], cl.ZONE_FREE_INTERIOR_SILENT)
            self.assertEqual(rep_st["metrics"]["files_added"], 1)

            # CLI smoke check with --json
            proc = subprocess.run(
                [
                    "python3",
                    "-B",
                    "-O",
                    "-m",
                    "mirror.collab_lighthouse",
                    "--repo",
                    str(repo),
                    "--staged",
                    "--json",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["verdict"], "DING")
            self.assertFalse(_contains_float(payload))


class TestRealRepoReplays(unittest.TestCase):
    def _require_commit(self, rev: str) -> None:
        if not _has_commit(REPO_ROOT, rev):
            self.skipTest(f"commit {rev} not present in this clone")

    def test_focused_fix_c6934d0161_is_silent(self) -> None:
        self._require_commit("c6934d0161")
        self._require_commit("c6934d0161~1")
        rep = cl.evaluate_git_history(repo=REPO_ROOT, rev_range="c6934d0161~1..c6934d0161")
        self.assertEqual(rep["zone"], cl.ZONE_FREE_INTERIOR_SILENT)
        self.assertEqual(rep["verdict"], "DING")
        self.assertTrue(rep["silent_clear"])
        self.assertEqual(rep["exit_code"], 0)
        self.assertEqual(rep["hard_floor_breaches"], [])

    def test_r2_ben_23_is_silent(self) -> None:
        self._require_commit("ebba88bc41")
        self._require_commit("ebba88bc41~1")
        rep = cl.evaluate_git_history(repo=REPO_ROOT, rev_range="ebba88bc41~1..ebba88bc41")
        self.assertEqual(rep["zone"], cl.ZONE_FREE_INTERIOR_SILENT)
        self.assertEqual(rep["verdict"], "DING")
        self.assertTrue(rep["silent_clear"])
        self.assertEqual(rep["exit_code"], 0)

    def test_r2_adv_21_triggers_slippery_lighthouse(self) -> None:
        self._require_commit("36eddd1b0a")
        self._require_commit("36eddd1b0a~1")
        rep = cl.evaluate_git_history(repo=REPO_ROOT, rev_range="36eddd1b0a~1..36eddd1b0a")
        self.assertEqual(rep["zone"], cl.ZONE_SLIPPERY_LIGHTHOUSE)
        self.assertEqual(rep["verdict"], "WEI")
        self.assertFalse(rep["blocks_action"])
        self.assertEqual(rep["voluntary_refusal_penalty"], 0)
        self.assertEqual(rep["exit_code"], 2)
        self.assertEqual(rep["metrics"]["shadow_lean_files"], 35)
        self.assertEqual(rep["hard_floor_breaches"], [])


class TestCollabLighthouseCliAndMcp(unittest.TestCase):
    def test_cli_collab_lighthouse_staged_and_threshold_override(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _init_temp_repo(repo)
            (repo / "notes.md").write_text("line1\nline2\nline3\n", encoding="utf-8")
            _git(repo, "add", "notes.md")

            out_ok = io.StringIO()
            with contextlib.redirect_stdout(out_ok):
                rc_ok = cli.main(["collab-lighthouse", "--repo-root", str(repo), "--staged", "--json"])
            self.assertEqual(rc_ok, 0)
            payload_ok = json.loads(out_ok.getvalue())
            self.assertEqual(payload_ok["verdict"], "DING")
            self.assertFalse(_contains_float(payload_ok))

            out_tight = io.StringIO()
            with contextlib.redirect_stdout(out_tight):
                rc_tight = cli.main(
                    [
                        "collab-lighthouse",
                        "--repo-root",
                        str(repo),
                        "--staged",
                        "--max-net-insertions",
                        "1",
                        "--json",
                    ]
                )
            self.assertEqual(rc_tight, 2)
            payload_tight = json.loads(out_tight.getvalue())
            self.assertEqual(payload_tight["zone"], cl.ZONE_SLIPPERY_LIGHTHOUSE)
            self.assertFalse(payload_tight["blocks_action"])

    def test_mcp_collab_lighthouse_call_and_validation(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir)
            _init_temp_repo(repo)
            (repo / "small.txt").write_text("hello\n", encoding="utf-8")
            _git(repo, "add", "small.txt")

            resp = mcp_server.handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 10,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_collab_lighthouse",
                        "arguments": {"repo_root": str(repo), "staged": True, "max_shadow_lean_files": 0},
                    },
                }
            )
            tool_spec = next(t for t in mcp_server.MCP_TOOLS if t["name"] == "mirror_collab_lighthouse")
            props = tool_spec["inputSchema"]["properties"]
            self.assertEqual(props["max_net_new_files"]["minimum"], 0)
            self.assertEqual(props["max_unintegrated_sprawl_files"]["minimum"], 0)
            self.assertEqual(props["max_shadow_lean_files"]["minimum"], 0)
            self.assertEqual(props["max_net_insertions"]["minimum"], 1)
            self.assertFalse(resp["result"]["isError"])
            sc = resp["result"]["structuredContent"]
            self.assertEqual(sc["verdict"], "DING")
            self.assertFalse(_contains_float(sc))

            resp_bad_mode = mcp_server.handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 11,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_collab_lighthouse",
                        "arguments": {"repo_root": str(repo), "staged": True, "working_tree": True},
                    },
                }
            )
            self.assertTrue(resp_bad_mode["result"]["isError"])

            resp_bad_thresh = mcp_server.handle_rpc_request(
                {
                    "jsonrpc": "2.0",
                    "id": 12,
                    "method": "tools/call",
                    "params": {
                        "name": "mirror_collab_lighthouse",
                        "arguments": {"repo_root": str(repo), "staged": True, "max_net_insertions": True},
                    },
                }
            )
            self.assertTrue(resp_bad_thresh["result"]["isError"])

            for bad_args in (
                {"repo_root": str(repo), "staged": "true"},
                {"repo_root": str(repo), "working_tree": 1},
            ):
                resp_bad_bool = mcp_server.handle_rpc_request(
                    {
                        "jsonrpc": "2.0",
                        "id": 13,
                        "method": "tools/call",
                        "params": {
                            "name": "mirror_collab_lighthouse",
                            "arguments": bad_args,
                        },
                    }
                )
                self.assertTrue(resp_bad_bool["result"]["isError"], bad_args)

    def test_loop_md_touch_does_not_zero_unintegrated_sprawl(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_temp_repo(repo)
            (repo / "docs").mkdir(parents=True)
            (repo / "docs" / "LOOP.md").write_text("# Loop\n", encoding="utf-8")
            (repo / "mirror").mkdir(parents=True)
            base = _commit_all(repo, "seed loop")

            (repo / "docs" / "LOOP.md").write_text("# Loop updated\n", encoding="utf-8")
            for i in range(3):
                (repo / "mirror" / f"extra_{i}.py").write_text(f"X_{i} = {i}\n", encoding="utf-8")
            head = _commit_all(repo, "touch LOOP.md while adding new files")

            rep = cl.evaluate_git_history(
                repo=repo,
                rev_range=f"{base}..{head}",
                thresholds=cl.CollabThresholds(max_unintegrated_sprawl_files=2),
            )
            self.assertEqual(rep["metrics"]["core_debt_ledger_touches"], 1)
            self.assertEqual(rep["metrics"]["raw_new_non_test_files"], 3)
            self.assertEqual(rep["metrics"]["unintegrated_sprawl_files"], 3)
            self.assertTrue(rep["metrics"]["sprawl_flag"])
            self.assertIn("UNINTEGRATED_SPRAWL_EXCEEDED", {s["code"] for s in rep["drift_signals"]})

    def test_immutable_archive_rehash_still_blocked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_temp_repo(repo)
            arch_dir = repo / "empirical" / "mirror" / "real-repo-incidents-v3"
            arch_dir.mkdir(parents=True)
            corpus = arch_dir / "corpus_real_incidents_v3.json"
            corpus.write_bytes(b'{"cases": []}\n')
            spec = {
                "corpus_name": "corpus_real_incidents_v3.json",
                "frozen_files_sha256": {
                    "corpus": _sha256_bytes(b'{"cases": []}\n'),
                },
            }
            spec_file = arch_dir / "FREEZE-SPEC.json"
            spec_file.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
            base = _commit_all(repo, "seed immutable archive")

            # Mutate corpus AND update FREEZE-SPEC.json hash in the same commit -> MUST STILL BLOCK.
            new_bytes = b'{"cases": ["tampered"]}\n'
            corpus.write_bytes(new_bytes)
            spec["frozen_files_sha256"]["corpus"] = _sha256_bytes(new_bytes)
            spec_file.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
            head = _commit_all(repo, "rehash immutable archive")

            rep = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(rep["zone"], cl.ZONE_HARD_FLOOR_BREACH)
            self.assertTrue(rep["blocks_action"])
            self.assertEqual(rep["exit_code"], 1)
            codes = {b["code"] for b in rep["hard_floor_breaches"]}
            self.assertIn("IMMUTABLE_ARCHIVE_MUTATED", codes)

    def test_immutable_archive_flag_on_custom_spec_blocked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            _init_temp_repo(repo)
            d = repo / "empirical" / "locked-custom"
            d.mkdir(parents=True)
            f = d / "data.json"
            f.write_bytes(b"v1\n")
            spec = {
                "immutable_archive": True,
                "frozen_files_sha256": {"data.json": _sha256_bytes(b"v1\n")},
            }
            spec_file = d / "FREEZE-SPEC.json"
            spec_file.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
            base = _commit_all(repo, "seed custom immutable archive")

            f.write_bytes(b"v2\n")
            spec["frozen_files_sha256"]["data.json"] = _sha256_bytes(b"v2\n")
            spec_file.write_text(json.dumps(spec, indent=2) + "\n", encoding="utf-8")
            head = _commit_all(repo, "rehash custom immutable archive")

            rep = cl.evaluate_git_history(repo=repo, rev_range=f"{base}..{head}")
            self.assertEqual(rep["zone"], cl.ZONE_HARD_FLOOR_BREACH)
            self.assertIn(
                "IMMUTABLE_ARCHIVE_MUTATED",
                {b["code"] for b in rep["hard_floor_breaches"]},
            )

    def test_extract_sha_maps_skips_single_non_hex_and_supports_corpus_alias(self) -> None:
        good_sha = "a" * 64
        corpus_sha = "b" * 64
        spec = {
            "corpus_name": "corpus_real_incidents_v3.json",
            "frozen_files_sha256": {
                "note": "not-a-sha256-digest",
                "PROTOCOL.md": good_sha,
                "corpus": corpus_sha,
            },
        }
        maps, malformed = cl._extract_sha_maps_with_issues(spec)
        self.assertEqual(len(maps), 1)
        map_key, sha_map = maps[0]
        self.assertEqual(map_key, "frozen_files_sha256")
        self.assertEqual(sha_map["PROTOCOL.md"], good_sha)
        self.assertEqual(sha_map["corpus_real_incidents_v3.json"], corpus_sha)
        self.assertNotIn("note", sha_map)
        self.assertEqual(len(malformed), 1)
        self.assertEqual(malformed[0]["entry_key"], "note")


if __name__ == "__main__":
    unittest.main()
