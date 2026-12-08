"""E2E-A1: Phase 0 Artifacts, Theorems, Benchmarks & Board/Source/Worktree Hygiene (40 cases).

Covers Features F1, F2, F7, F8 across Tier 1 (20 cases) and Tier 2 (20 cases).
Pure Python 3.11+ stdlib, `-B -O`-safe (zero `assert` statements), zero `_BANNED_WORDS`.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

try:
    from ._opaque_harness import (
        PINNED_LEAN_TOOLCHAIN,
        find_lean_toolchain_dir,
        find_repo_root,
        read_plan_v21,
        resolve_pinned_lean_env,
        scan_banned_words,
        should_skip_live_lean,
    )
except ImportError:
    from _opaque_harness import (
        PINNED_LEAN_TOOLCHAIN,
        find_lean_toolchain_dir,
        find_repo_root,
        read_plan_v21,
        resolve_pinned_lean_env,
        scan_banned_words,
        should_skip_live_lean,
    )


FILING_COMMIT = "466e5ba50b"
HC_TRAIN_TIPS = (
    "c8b4ba473f",  # HC-TRAIN-1
    "4e815f96ca",  # HC-TRAIN-2
    "e00034c750",  # HC-TRAIN-3
    "31fd627bec",  # HC-TRAIN-4
)
PRC1_ROW_REL = Path("_process/board/rows/PRC1.md")
PRC1_CLOSED_REL = Path("_process/board/closed/PRC1.md")


def _live_prc1_row_rel(root: Path) -> Path:
    return PRC1_ROW_REL if (root / PRC1_ROW_REL).is_file() else PRC1_CLOSED_REL
SOURCE_CONV_REL = Path(
    "sources/15-codex-theory-conversations/2026-12-03-premise-refutation-compiler-and-high-density-language.md"
)
DAG_JSON_REL = Path("theories/becoming/results/data/daoli-glyph-dag.json")
K_SURFACE = frozenset({"系", "耦", "映", "律", "测", "愿", "行", "监", "读", "策"})
STRATUM3_GLYPHS = frozenset({"生", "计", "愿"})
STRATUM3_LEX_BAN = STRATUM3_GLYPHS | frozenset({"道", "善", "仁", "义"})

GIT_TEST_ENV = {
    "GIT_AUTHOR_NAME": "E2E Test",
    "GIT_AUTHOR_EMAIL": "e2e@example.invalid",
    "GIT_COMMITTER_NAME": "E2E Test",
    "GIT_COMMITTER_EMAIL": "e2e@example.invalid",
}


def _parse_front_matter(text: str) -> tuple[dict[str, str], str]:
    if not text.startswith("---\n"):
        raise ValueError("Missing YAML front matter opening delimiter")
    end_idx = text.index("\n---\n", 3)
    meta: dict[str, str] = {}
    for line in text[4:end_idx].splitlines():
        key, sep, val = line.partition(": ")
        if not sep:
            raise ValueError(f"Malformed front-matter line: {line!r}")
        meta[key.strip()] = val.strip()
    return meta, text[end_idx + 5 :]


def _run_git(cwd: Path, *args: str, env_extra: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    return subprocess.run(
        ["git", "-C", str(cwd), *args],
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
    )


def _main_checkout_for(root: Path) -> Path:
    proc = _run_git(root, "worktree", "list", "--porcelain")
    for line in proc.stdout.splitlines():
        if line.startswith("worktree "):
            return Path(line[len("worktree ") :]).resolve()
    return root.resolve()


def _extract_section(plan_text: str, start_heading: str, end_marker: str) -> str:
    start = plan_text.index(start_heading)
    rest = plan_text[start:]
    if end_marker in rest[len(start_heading) :]:
        end = rest.index(end_marker, len(start_heading))
        return rest[:end]
    return rest


def _setup_board_temp_repo(root: Path, tmp_dir: Path) -> tuple[Path, Path]:
    """Create an isolated temp git repo with board.py, stores.py, and live _process/board."""
    repo_dir = tmp_dir / "board_repo"
    repo_dir.mkdir(parents=True, exist_ok=True)
    env = {
        **{k: v for k, v in os.environ.items() if not k.startswith("GIT_")},
        **GIT_TEST_ENV,
        "GIT_CONFIG_GLOBAL": str(tmp_dir / "gitconfig"),
        "GIT_CONFIG_NOSYSTEM": "1",
    }
    (tmp_dir / "gitconfig").write_text("", encoding="utf-8")

    def git_ok(*args: str) -> str:
        res = subprocess.run(
            ["git", "-C", str(repo_dir), *args],
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=True,
        )
        return res.stdout

    git_ok("init", "-q", "-b", "main")
    for rel in (
        "tools/research/__init__.py",
        "tools/research/board.py",
        "tools/research/stores.py",
    ):
        src = root / rel
        dst = repo_dir / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(src.read_text(encoding="utf-8"), encoding="utf-8")

    board_src = root / "_process/board"
    board_dst = repo_dir / "_process/board"
    shutil.copytree(board_src, board_dst)
    (repo_dir / ".gitignore").write_text("/_process/BECOMING-WORKBOARD.md\n", encoding="utf-8")
    git_ok("add", "-A")
    git_ok("commit", "-q", "-m", "baseline board snapshot")
    return repo_dir, (tmp_dir / "gitconfig")


class TestE2EA1Phase0AndWorktree(unittest.TestCase):
    """40 opaque-box tests for E2E-A1 (F1, F2, F7, F8)."""

    root: Path
    plan_text: str

    @classmethod
    def setUpClass(cls) -> None:
        cls.root = find_repo_root()
        cls.plan_text = read_plan_v21(cls.root)

    # ------------------------------------------------------------------
    # Tier 1: F1 — Board & Source Filing (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f1_01_prc1_board_row_front_matter_and_columns(self) -> None:
        row_path = self.root / _live_prc1_row_rel(self.root)
        self.assertTrue(row_path.is_file(), f"Missing {row_path}")
        meta, body = _parse_front_matter(row_path.read_text(encoding="utf-8"))
        self.assertEqual(meta.get("item"), "PRC1")
        order_str = meta.get("order", "")
        self.assertTrue(order_str.isdigit(), f"Non-integer order: {order_str!r}")
        self.assertEqual(int(order_str), 123)
        self.assertGreaterEqual(int(order_str), 123)

        table_lines = [ln.strip() for ln in body.splitlines() if ln.strip().startswith("|")]
        self.assertEqual(len(table_lines), 1)
        row_line = table_lines[0]
        self.assertTrue(row_line.startswith("|") and row_line.endswith("|"))
        cells = [c.strip() for c in row_line[1:-1].split("|")]
        self.assertEqual(len(cells), 5)

    def test_t1_f1_02_source_message8_verbatim_before_ai_reading(self) -> None:
        src_path = self.root / SOURCE_CONV_REL
        self.assertTrue(src_path.is_file(), f"Missing {src_path}")
        text = src_path.read_text(encoding="utf-8")
        verbatim_idx = text.index("## Verbatim messages from Ren")
        ai_idx = text.index("## AI reading (not Ren's words)")
        self.assertLess(verbatim_idx, ai_idx)
        verbatim_block = text[verbatim_idx:ai_idx]
        for msg_num in range(1, 9):
            self.assertIn(f"### Message {msg_num}", verbatim_block)
        msg7_idx = verbatim_block.index("### Message 7")
        msg8_idx = verbatim_block.index("### Message 8")
        self.assertLess(msg7_idx, msg8_idx)

    def test_t1_f1_03_board_py_check_clean_and_unique_orders(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-B", str(self.root / "tools/research/board.py"), "check"],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=60,
        )
        self.assertEqual(proc.returncode, 0, msg=f"board.py check failed: {proc.stdout} {proc.stderr}")
        payload = json.loads(proc.stdout)
        self.assertEqual(payload.get("errors"), [])
        self.assertEqual(payload.get("flagged"), 0)

        orders_by_row: dict[str, int] = {}
        for folder in (self.root / "_process/board/rows", self.root / "_process/board/closed"):
            if not folder.is_dir():
                continue
            for row_file in sorted(folder.glob("*.md")):
                meta, _ = _parse_front_matter(row_file.read_text(encoding="utf-8"))
                orders_by_row[row_file.name] = int(meta["order"])
        self.assertEqual(orders_by_row.get("PRC1.md"), 123)
        holders_123 = [name for name, val in orders_by_row.items() if val == 123]
        self.assertEqual(holders_123, ["PRC1.md"], msg=f"Order 123 collision: {holders_123}")

    def test_t1_f1_04_filing_commit_466e5ba50b_isolated_and_non_disruptive(self) -> None:
        show_proc = _run_git(self.root, "show", "--name-only", "--pretty=format:", FILING_COMMIT)
        self.assertEqual(show_proc.returncode, 0, msg=show_proc.stderr)
        touched = {ln.strip() for ln in show_proc.stdout.splitlines() if ln.strip()}
        expected_touched = {
            PRC1_ROW_REL.as_posix(),
            SOURCE_CONV_REL.as_posix(),
        }
        self.assertEqual(touched, expected_touched)

        for tip in HC_TRAIN_TIPS[:3]:
            anc = _run_git(self.root, "merge-base", "--is-ancestor", tip, "HEAD")
            self.assertEqual(anc.returncode, 0, msg=f"Train tip {tip} not ancestor of HEAD")

    def test_t1_f1_05_rule7_local_compliance_in_filing_and_row(self) -> None:
        diff_proc = _run_git(self.root, "show", FILING_COMMIT)
        self.assertEqual(diff_proc.returncode, 0)
        row_text = (self.root / _live_prc1_row_rel(self.root)).read_text(encoding="utf-8")
        self.assertIn("strictly local per Rule 7", row_text)
        for forbidden in (
            "git push",
            "git prune",
            "git gc --prune",
            "git clean",
            "https://api.openai.com",
            "https://api.anthropic.com",
            "https://generativelanguage.googleapis.com",
        ):
            self.assertNotIn(forbidden, row_text)
        # In the verbatim filing diff, only Rule 7 prohibitions ("never `git prune`...") are permitted.
        for forbidden in (
            "git push",
            "https://api.openai.com",
            "https://api.anthropic.com",
            "https://generativelanguage.googleapis.com",
        ):
            self.assertNotIn(forbidden, diff_proc.stdout)
        for line in diff_proc.stdout.splitlines():
            if any(cmd in line for cmd in ("git prune", "git gc --prune", "git clean")):
                self.assertIn("never", line.lower(), msg=f"Unnegated Rule 7 violation: {line!r}")

    # ------------------------------------------------------------------
    # Tier 1: F2 — Topic 1: 5 Core Theorems & DL6/JD1 Disambiguation (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f2_01_topic1_five_core_theorems_side_by_side(self) -> None:
        sec3 = _extract_section(self.plan_text, "## 三、", "## 四、")
        for marker in (
            "同盲不可两全",
            "察转早于三限",
            "偶环中和守核",
            "偶环中和守核_泛",
            "险差即熵",
            "跨种同道收敛",
            "Raw Lean 4",
            "Daoli.Native",
            "四通道 `文` & `EN ASCII`",
        ):
            self.assertIn(marker, sec3, msg=f"Missing Topic 1 marker {marker!r}")

    def test_t1_f2_02_topic1_premise_gates_and_axiom_tags(self) -> None:
        sec3 = _extract_section(self.plan_text, "## 三、", "## 四、")
        for req in (
            "[S1/0ax]",
            "[S1/Std3]",
            "前[同[R] u₁ u₂; P u₁; ¬P u₂; 闭[R] C]",
            "hI : 交换[M]",
            "hRC : 右消[M]",
            "满支[S] π; 单纯[S] q; 0 < θ",
            "hNoSelfOther : StandpointInvariant sig",
            "hSub",
            "同观[obs_rel]",
        ):
            self.assertIn(req, sec3, msg=f"Missing premise/axiom tag {req!r}")

    def test_t1_f2_03_dl6_vs_jd1_canonical_disambiguation_table(self) -> None:
        sec21 = _extract_section(self.plan_text, "### 2.1", "### 2.2")
        for token in (
            "同[R] u₁ u₂",
            "界同[L] s t",
            "拟确[L, q]",
            "通[q, L]",
            "□[R] P x",
            "承[R]",
            "核[F] x",
            "前[H₁; H₂; ...] ⊩ (C)",
            "term:10",
            "零[M]",
            "M.zero",
            "GetElem",
        ):
            self.assertIn(token, sec21, msg=f"Missing disambiguation token {token!r}")
        self.assertIn("同观[obs_rel]", self.plan_text)
        self.assertIn("(M i).«观»", self.plan_text)

    def test_t1_f2_04_cited_lean_theorem_identifiers_resolve_verbatim(self) -> None:
        lean_dir = find_lean_toolchain_dir(self.root)
        checks = (
            ("becoming/Becoming/Kernel/Modal.lean", "agree_refutes_closed_cert"),
            ("constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureClocks.lean", "reflective_competing_clocks_iff"),
            ("becoming/Becoming/Kernel/DissipativeOpen.lean", "cyclic_pair_dissipative_invariant"),
            ("becoming/Becoming/Kernel/DissipativeOpen.lean", "neutral_pair_invariant"),
            ("probability-core/ProbabilityCore/DonskerVaradhan.lean", "dv_gap_eq_kl"),
            ("seeing-the-way/SeeingTheWay/NonDualityAndWay.lean", "«跨种同道收敛»"),
            ("daoli-l2/DaoliNativeKernel.lean", "«同盲不可两全»"),
            ("daoli-l2/DaoliNativeKernel.lean", "«察转早于三限»"),
            ("daoli-l2/DaoliNativeKernel.lean", "«偶环中和守核»"),
            ("daoli-l2/DaoliNativePeriphery.lean", "«险差即熵»"),
        )
        for rel_path, ident in checks:
            fpath = lean_dir / rel_path
            self.assertTrue(fpath.is_file(), msg=f"Missing Lean file {fpath}")
            content = fpath.read_text(encoding="utf-8")
            self.assertIn(ident, content, msg=f"Identifier {ident!r} missing in {rel_path}")

    def test_t1_f2_05_topic1_density_and_parameter_factoring_without_boilerplate(self) -> None:
        sec3 = _extract_section(self.plan_text, "## 三、", "## 四、")
        self.assertIn("系 (U : Type u, R : 际 U)", sec3)
        self.assertIn("系 C : CompetingClocks", sec3)
        self.assertIn("系 (V : Type u, M : 序尺 V)", sec3)
        self.assertIn("映[撤]  π : C → 世", sec3)
        self.assertIn("Optimal Effective Information Density", self.plan_text)

    # ------------------------------------------------------------------
    # Tier 1: F7 — Converged Plan v2.1 & Primer v1 (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f7_01_plan_v21_header_and_five_topics_converged(self) -> None:
        head_lines = "\n".join(self.plan_text.splitlines()[:10])
        self.assertIn("v2.1", head_lines)
        self.assertIn("Phase 0 收敛冻结版 `v2.1`", head_lines)
        for topic in ("Topic 1", "Topic 2", "Topic 3", "Topic 4", "Topic 5"):
            self.assertIn(topic, self.plan_text)
        self.assertIn("v4.30.0-rc2", self.plan_text)

    def test_t1_f7_02_six_cross_layer_survey_gaps_resolved(self) -> None:
        for gap_marker in (
            "cmd:* ∩ glyph:* = ∅",
            "`DL6` (`Daoli.Native`) 与 `JD1`",
            "coupledPairScale",
            "check_daoli_native.py",
            "Import Manifest",
            "z3` / `cvc5",
            "v4.30.0-rc2",
        ):
            self.assertIn(gap_marker, self.plan_text, msg=f"Missing gap resolution marker {gap_marker!r}")

    def test_t1_f7_03_primer_v1_under_150_lines_and_four_channels_complete(self) -> None:
        primer = _extract_section(self.plan_text, "## 四、启蒙字表 Primer v1", "## 五、")
        lines = primer.rstrip().splitlines()
        self.assertGreaterEqual(len(lines), 25)
        self.assertLess(len(lines), 150)
        for marker in (
            "Table 1",
            "Table 2",
            "Table 3",
            "Table 4",
            "PR1",
            "PR2",
            "PR3",
            "PR4",
            "PR5",
            "零[M]",
            "前[H₁; ...] ⊩ (C)",
            ".hub",
        ):
            self.assertIn(marker, primer, msg=f"Primer v1 missing {marker!r}")

    def test_t1_f7_04_primer_v1_scope_uniqueness_and_alpha_round_trip_rule(self) -> None:
        self.assertIn("resolve(parse文(print文(A)), Γ) ≡α A", self.plan_text)
        self.assertIn("resolve(parseASCII(printASCII(A)), Γ) ≡α A", self.plan_text)
        primer = _extract_section(self.plan_text, "## 四、启蒙字表 Primer v1", "## 五、")
        self.assertIn("Strict per-scope uniqueness", primer)
        self.assertIn("映[撤]", primer)

    def test_t1_f7_05_seven_boundary_armor_matrix_preserved(self) -> None:
        sec26 = _extract_section(self.plan_text, "### 2.6 七条硬边界负向门禁矩阵", "## 三、")
        for b_tag in ("**B1**", "**B2**", "**B3**", "**B4**", "**B5**", "**B6**", "**B7**"):
            self.assertIn(b_tag, sec26, msg=f"Missing boundary row {b_tag}")
        self.assertIn("Phase 1", sec26)
        self.assertIn("Phase 2", sec26)
        self.assertIn("Phase 3", sec26)

    # ------------------------------------------------------------------
    # Tier 1: F8 — Isolated APFS CoW Worktree Bootstrap (5 cases)
    # ------------------------------------------------------------------

    def test_t1_f8_01_hc_train_ancestry_before_worktree_base(self) -> None:
        for tip in HC_TRAIN_TIPS[:3]:
            proc = _run_git(self.root, "merge-base", "--is-ancestor", tip, "HEAD")
            self.assertEqual(proc.returncode, 0, msg=f"{tip} is not ancestor of HEAD")

    def test_t1_f8_02_worktree_dedicated_branch_and_cleanliness(self) -> None:
        wt_list = _run_git(self.root, "worktree", "list", "--porcelain")
        self.assertEqual(wt_list.returncode, 0)
        self.assertIn(str(self.root.resolve()), wt_list.stdout)

        branch_proc = _run_git(self.root, "branch", "--show-current")
        self.assertEqual(branch_proc.returncode, 0)
        branch_name = branch_proc.stdout.strip()
        if (self.root / ".git").is_file():
            self.assertNotEqual(branch_name, "main")

        status_proc = _run_git(self.root, "status", "--porcelain")
        self.assertEqual(status_proc.returncode, 0)
        for line in status_proc.stdout.splitlines():
            self.assertFalse(
                line.startswith(("UU", "AA", "DD")),
                msg=f"Unmerged conflict marker in worktree: {line}",
            )

    def test_t1_f8_03_lake_packages_and_build_are_non_symlink_clones(self) -> None:
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            self.skipTest("EXACT_LEAN=0: .lake packages/build absent in worktree")
        lake_dir = find_lean_toolchain_dir(self.root) / ".lake"
        for sub in ("packages", "build"):
            p = lake_dir / sub
            self.assertTrue(p.is_dir(), msg=f"Missing .lake/{sub} at {p}")
            self.assertFalse(p.is_symlink(), msg=f".lake/{sub} must not be a symlink")

    def test_t1_f8_04_pinned_lean_v4_30_0_rc2_in_worktree(self) -> None:
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            self.skipTest("EXACT_LEAN=0: .lake absent for lake env")
        lean_dir = find_lean_toolchain_dir(self.root)
        proc = subprocess.run(
            ["lake", f"+{PINNED_LEAN_TOOLCHAIN}", "env", "lean", "--version"],
            cwd=str(lean_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertIn("4.30.0-rc2", proc.stdout)
        self.assertNotIn("4.36.0", proc.stdout)

    def test_t1_f8_05_main_checkout_uncontaminated_by_worktree_tests(self) -> None:
        main_dir = _main_checkout_for(self.root)
        diff_before = _run_git(main_dir, "diff", "--name-only")
        status_before = _run_git(main_dir, "status", "--porcelain")
        self.assertEqual(diff_before.returncode, 0)
        self.assertEqual(diff_before.stdout.strip(), "", msg=f"Dirty tracked files in main: {diff_before.stdout}")
        if not should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            # Trigger a read-only pinned Lean resolution in self.root and confirm main stays untouched.
            _ = resolve_pinned_lean_env(self.root)
        status_after = _run_git(main_dir, "status", "--porcelain")
        self.assertEqual(status_before.stdout, status_after.stdout)

    # ------------------------------------------------------------------
    # Tier 2: F1 — Board & Source Filing Boundary/Tamper (5 cases)
    # ------------------------------------------------------------------

    def test_t2_f1_01_verbatim_message8_exact_placement_and_prior_messages_byte_identical(self) -> None:
        cur_text = (self.root / SOURCE_CONV_REL).read_text(encoding="utf-8")
        base_proc = _run_git(self.root, "show", f"{FILING_COMMIT}~1:{SOURCE_CONV_REL.as_posix()}")
        self.assertEqual(base_proc.returncode, 0, msg=base_proc.stderr)
        base_text = base_proc.stdout

        base_ai_idx = base_text.index("## AI reading (not Ren's words)")
        cur_msg8_idx = cur_text.index("### Message 8")
        cur_ai_idx = cur_text.index("## AI reading (not Ren's words)")
        self.assertLess(cur_msg8_idx, cur_ai_idx)
        # Messages 1..7 prefix must be byte-identical to baseline before AI reading.
        self.assertEqual(cur_text[:base_ai_idx], base_text[:base_ai_idx])
        msg8_block = cur_text[cur_msg8_idx:cur_ai_idx]
        self.assertIn("> Continue refining and then execute the Premise & Refutation Compiler", msg8_block)

    def test_t2_f1_02_board_row_item_stem_and_order_123_tamper_rejected(self) -> None:
        live_rel = _live_prc1_row_rel(self.root)
        live_meta, _ = _parse_front_matter((self.root / live_rel).read_text(encoding="utf-8"))
        self.assertEqual(live_meta["item"], "PRC1")
        self.assertEqual(int(live_meta["order"]), 123)

        with tempfile.TemporaryDirectory(prefix="e2e_board_tamper_") as td:
            tmp_dir = Path(td)
            repo_dir, gitconfig = _setup_board_temp_repo(self.root, tmp_dir)
            env = {
                **{k: v for k, v in os.environ.items() if not k.startswith("GIT_")},
                **GIT_TEST_ENV,
                "GIT_CONFIG_GLOBAL": str(gitconfig),
                "GIT_CONFIG_NOSYSTEM": "1",
            }
            prc_path = repo_dir / live_rel
            orig_prc = prc_path.read_text(encoding="utf-8")

            # Tamper (a): item mismatching filename stem PRC1.md
            prc_path.write_text(orig_prc.replace("item: PRC1", "item: WRONG", 1), encoding="utf-8")
            subprocess.run(["git", "-C", str(repo_dir), "add", live_rel.as_posix()], env=env, check=True)
            subprocess.run(["git", "-C", str(repo_dir), "commit", "-q", "-m", "tamper item"], env=env, check=True)
            chk_a = subprocess.run(
                [sys.executable, "-B", "tools/research/board.py", "check", "--base", "main"],
                cwd=str(repo_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            self.assertNotEqual(chk_a.returncode, 0)

            # Tamper (b): non-whole-number order on an active open row (order: -1)
            open_rows = sorted((repo_dir / "_process/board/rows").glob("*.md"))
            order_path = prc_path if prc_path.parent.name == "rows" else open_rows[0]
            orig_order_text = order_path.read_text(encoding="utf-8")
            tampered_order_text = re.sub(r"^order:\s*\d+", "order: -1", orig_order_text, count=1, flags=re.MULTILINE)
            order_path.write_text(tampered_order_text, encoding="utf-8")
            order_rel = order_path.relative_to(repo_dir).as_posix()
            subprocess.run(["git", "-C", str(repo_dir), "add", order_rel], env=env, check=True)
            subprocess.run(["git", "-C", str(repo_dir), "commit", "-q", "-m", "tamper order"], env=env, check=True)
            chk_b = subprocess.run(
                [sys.executable, "-B", "tools/research/board.py", "check", "--base", "main"],
                cwd=str(repo_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            self.assertNotEqual(chk_b.returncode, 0)

    def test_t2_f1_03_held_head_guard_blocks_heavy_payload_to_main(self) -> None:
        with tempfile.TemporaryDirectory(prefix="e2e_board_head_") as td:
            tmp_dir = Path(td)
            repo_dir, gitconfig = _setup_board_temp_repo(self.root, tmp_dir)
            env = {
                **{k: v for k, v in os.environ.items() if not k.startswith("GIT_")},
                **GIT_TEST_ENV,
                "GIT_CONFIG_GLOBAL": str(gitconfig),
                "GIT_CONFIG_NOSYSTEM": "1",
            }
            # Put a state: head clause onto main so HEAD guard is active.
            head_clause = repo_dir / "_process/board/queue/20261203T005900Z-HELD.md"
            head_clause.write_text(
                "---\nitem: HELD\nstate: head\n---\nHELD holds head.\n",
                encoding="utf-8",
            )
            subprocess.run(["git", "-C", str(repo_dir), "add", "-A"], env=env, check=True)
            subprocess.run(["git", "-C", str(repo_dir), "commit", "-q", "-m", "add head clause"], env=env, check=True)

            # Branch off main and touch a heavy non-row payload file.
            subprocess.run(["git", "-C", str(repo_dir), "checkout", "-q", "-b", "feature"], env=env, check=True)
            (repo_dir / "tools/foo.py").write_text("# payload\n", encoding="utf-8")
            subprocess.run(["git", "-C", str(repo_dir), "add", "tools/foo.py"], env=env, check=True)
            subprocess.run(["git", "-C", str(repo_dir), "commit", "-q", "-m", "heavy payload"], env=env, check=True)

            saved_tools = {k: v for k, v in sys.modules.items() if k == "tools" or k.startswith("tools.")}
            sys.path.insert(0, str(repo_dir))
            try:
                import importlib.util
                spec = importlib.util.spec_from_file_location(
                    "tmp_board_mod", repo_dir / "tools/research/board.py"
                )
                assert_mod_not_none = spec is not None and spec.loader is not None
                self.assertTrue(assert_mod_not_none)
                board_mod = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(board_mod)
                res_bad = board_mod.check(base="main", root=repo_dir, reach=lambda _b, _r: ["strict"])
                self.assertTrue(res_bad["errors"], msg="Expected held-head guard to block heavy payload")
                res_light = board_mod.check(base="main", root=repo_dir, reach=lambda _b, _r: [])
                self.assertEqual(res_light["errors"], [])
            finally:
                if str(repo_dir) in sys.path:
                    sys.path.remove(str(repo_dir))
                for k in [k for k in sys.modules if k == "tools" or k.startswith("tools.")]:
                    sys.modules.pop(k, None)
                sys.modules.update(saved_tools)

    def test_t2_f1_04_queue_timestamp_strict_ordering_after_dl6_and_monotone_state(self) -> None:
        queue_dir = self.root / "_process/board/queue"
        dl6_name = "20261202T234245Z-DL6.md"
        dl6_path = queue_dir / dl6_name
        if not dl6_path.is_file():
            dl6_path = queue_dir / "archive" / dl6_name
        self.assertTrue(dl6_path.is_file(), msg=f"Missing {dl6_name} in queue or queue/archive")
        for post_name in (
            "20261203T000815Z-HC-TRAIN-3.md",
            "20261203T003300Z-HC-TRAIN-4.md",
            "20261203T004400Z-OF1-OF6.md",
        ):
            self.assertGreater(post_name, dl6_name)
            post_path = queue_dir / post_name
            if not post_path.is_file():
                post_path = queue_dir / "archive" / post_name
            meta, _ = _parse_front_matter(post_path.read_text(encoding="utf-8"))
            self.assertIn(meta.get("state"), {"head", "waiting", "landed", "left"})

        with tempfile.TemporaryDirectory(prefix="e2e_queue_tamper_") as td:
            tmp_dir = Path(td)
            repo_dir, gitconfig = _setup_board_temp_repo(self.root, tmp_dir)
            env = {
                **{k: v for k, v in os.environ.items() if not k.startswith("GIT_")},
                **GIT_TEST_ENV,
                "GIT_CONFIG_GLOBAL": str(gitconfig),
                "GIT_CONFIG_NOSYSTEM": "1",
            }
            subprocess.run(["git", "-C", str(repo_dir), "checkout", "-q", "-b", "tamper"], env=env, check=True)
            # (a) Backdated queue file sorting before latest baseline clause
            backdated = repo_dir / "_process/board/queue/20261202T234000Z-PRC1.md"
            backdated.write_text("---\nitem: PRC1\nstate: waiting\n---\nBackdated.\n", encoding="utf-8")
            # (b) Rewinding a landed clause back to waiting
            hc1 = repo_dir / "_process/board/queue/20261202T223130Z-HC-TRAIN-1.md"
            if not hc1.is_file():
                hc1 = repo_dir / "_process/board/queue/archive/20261202T223130Z-HC-TRAIN-1.md"
            hc1.write_text(hc1.read_text(encoding="utf-8").replace("state: landed", "state: waiting", 1), encoding="utf-8")
            subprocess.run(["git", "-C", str(repo_dir), "add", "-A"], env=env, check=True)
            subprocess.run(["git", "-C", str(repo_dir), "commit", "-q", "-m", "queue tamper"], env=env, check=True)
            chk = subprocess.run(
                [sys.executable, "-B", "tools/research/board.py", "check", "--base", "main"],
                cwd=str(repo_dir),
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            self.assertNotEqual(chk.returncode, 0)

    def test_t2_f1_05_rule7_no_remote_push_or_destructive_git_cleanup(self) -> None:
        scan_roots = (
            self.root / "tools",
            self.root / "experiments/guarded-alignment-runtime",
        )
        forbidden_re = re.compile(
            r"\b" + "git" + r"\s+(?:" + "pu" + "sh|" + "pru" + "ne|" + "gc" + r"\s+--" + "pru" + "ne|" + "cle" + "an)\b"
        )
        hits: list[str] = []
        for scan_root in scan_roots:
            for path in sorted(scan_root.rglob("*")):
                if not path.is_file() or path.suffix not in {".py", ".sh", ".json", ".toml", ".yml", ".yaml"}:
                    continue
                txt = path.read_text(encoding="utf-8", errors="replace")
                if forbidden_re.search(txt):
                    hits.append(str(path.relative_to(self.root)))
        self.assertEqual(hits, [], msg=f"Forbidden Rule 7 git command found in: {hits}")

    # ------------------------------------------------------------------
    # Tier 2: F2 — Topic 1: 5 Core Theorems & Disambiguation (5 cases)
    # ------------------------------------------------------------------

    def test_t2_f2_01_five_core_theorems_preserve_all_lean_premises(self) -> None:
        sec3 = _extract_section(self.plan_text, "## 三、", "## 四、")
        required_premises = (
            "hAgree",
            "hClosed",
            "hI",
            "hRC",
            "0 < θ",
            "hInit",
            "hPass",
            "hObsCompat",
            "hRelEdge",
            "hCov",
            "hSub",
            "hNoSelfOther",
            "hPStep",
            "hProjInit",
            "hQStep",
            "hOpen",
            "hRev",
        )
        for p in required_premises:
            self.assertIn(p, sec3, msg=f"Core theorem section missing premise {p!r}")

    def test_t2_f2_02_dl6_vs_jd1_homograph_collisions_uniquely_resolved(self) -> None:
        sec21b = _extract_section(self.plan_text, "#### B. Canonical Disambiguation Table", "### 2.2")
        self.assertIn("废弃 `JD1` `同[L]`", sec21b)
        self.assertIn("`拟确[L, q]`", sec21b)
        self.assertIn("(q, L) → (L, q)", sec21b)
        self.assertIn("`□[R] P x`", sec21b)
        self.assertIn("`零[M]`", sec21b)
        self.assertIn("`term:10`", sec21b)
        self.assertIn("`前[False] ⊩ (True ↔ False)`", sec21b)

    def test_t2_f2_03_kuazhong_tongdao_preserves_firewall2_standpoint_premise(self) -> None:
        sec35 = _extract_section(self.plan_text, "### 3.5 `跨种同道收敛`", "## 四、")
        lean_file = find_lean_toolchain_dir(self.root) / "seeing-the-way/SeeingTheWay/NonDualityAndWay.lean"
        lean_txt = lean_file.read_text(encoding="utf-8")
        self.assertIn("hNoSelfOther : StandpointInvariant sig", lean_txt)
        for premise in ("hInit", "hPass", "hObsCompat", "hCov", "hSub", "hNoSelfOther", "hOpen", "hRev"):
            self.assertIn(premise, sec35, msg=f"3.5 dropped {premise!r}")
        self.assertIn("同观[obs_rel]", sec35)
        self.assertIn("映[撤]  π : C → 世", sec35)

    def test_t2_f2_04_donsker_varadhan_endpoint_and_std3_tag_explicit(self) -> None:
        sec34 = _extract_section(self.plan_text, "### 3.4 `险差即熵`", "### 3.5")
        self.assertIn("[S1/Std3]", sec34)
        self.assertNotIn("[S1/0ax]", sec34)
        self.assertIn("propext, Classical.choice, Quot.sound", sec34)
        self.assertIn("0 < θ", sec34)
        self.assertIn("IsFullSupportPrior", sec34)
        self.assertIn("IsSimplexDist", sec34)

    def test_t2_f2_05_surface_keywords_separated_from_307_closed_vocab(self) -> None:
        dag_path = self.root / DAG_JSON_REL
        self.assertTrue(dag_path.is_file(), msg=f"Missing {dag_path}")
        dag = json.loads(dag_path.read_text(encoding="utf-8"))
        roots = {entry["char"] for entry in dag["roots"]}
        derived = {entry["char"] for entry in dag["derived"]}
        if str(dag.get("schema_version", "")).startswith("3."):
            glue = {ch for text in dag["lexical_substrate"].values() for ch in text}
            self.assertEqual(len(roots), 30)
            self.assertEqual(len(derived), 239)
            self.assertEqual(len(glue), 162)
            vocab = roots | derived | glue
            self.assertEqual(len(vocab), 431)
            expected_overlap = frozenset({"耦", "律", "测", "愿", "读", "策", "映", "行"})
            expected_oov = frozenset({"系", "监"})
        elif "lexical_substrate" in dag:
            glue = {ch for text in dag["lexical_substrate"].values() for ch in text}
            self.assertEqual(len(roots), 30)
            self.assertEqual(len(derived), 223)
            self.assertEqual(len(glue), 54)
            vocab = roots | derived | glue
            self.assertEqual(len(vocab), 307)
            expected_overlap = frozenset({"耦", "律", "测", "愿", "读", "策"})
            expected_oov = frozenset({"系", "映", "行", "监"})
        else:
            glue = set(dag["strict_glue"])
            self.assertEqual(len(roots), 30)
            self.assertEqual(len(derived), 203)
            self.assertEqual(len(glue), 74)
            vocab = roots | derived | glue
            self.assertEqual(len(vocab), 307)
            expected_overlap = frozenset({"耦", "律", "测", "愿", "读", "策"})
            expected_oov = frozenset({"系", "映", "行", "监"})

        overlap = K_SURFACE & vocab
        oov = K_SURFACE - vocab
        self.assertEqual(overlap, expected_overlap)
        self.assertEqual(oov, expected_oov)
        self.assertIn("cmd:* ∩ glyph:* = ∅", self.plan_text)
        self.assertIn("Δ|ROOTS|=0, Δ|GLYPHS|=0", self.plan_text)

    # ------------------------------------------------------------------
    # Tier 2: F7 — Plan v2.1 & Primer v1 Negative/Boundary (5 cases)
    # ------------------------------------------------------------------

    def test_t2_f7_01_plan_v21_revision_log_and_all_five_topics_verified(self) -> None:
        self.assertIn("### 修订记录", self.plan_text)
        for ver in ("`v1.0`", "`v2.0`", "`v2.1`"):
            self.assertIn(ver, self.plan_text)
        for topic_hdr in ("Topic 1", "Topic 2", "Topic 3", "Topic 4", "Topic 5"):
            self.assertIn(topic_hdr, self.plan_text)
        self.assertIn("leanprover/lean4:v4.30.0-rc2", self.plan_text)

    def test_t2_f7_02_primer_v1_defines_4_channels_dot_enum_and_pr1_pr5(self) -> None:
        primer = _extract_section(self.plan_text, "## 四、启蒙字表 Primer v1", "## 五、")
        for tok in (
            "① Construct / Domain",
            "② Logic / Algebra",
            "③ Carriers / Vars",
            "④ Params / Enums",
            ".hub",
            "resolve(parse文(print文(A)), Γ) ≡α A",
            "resolve(parseASCII(printASCII(A)), Γ) ≡α A",
            "PR1",
            "PR2",
            "PR3",
            "PR4",
            "PR5",
        ):
            self.assertIn(tok, primer, msg=f"Primer missing {tok!r}")

    def test_t2_f7_03_primer_sync_distinguishes_unregistered_surface_glyph(self) -> None:
        dag = json.loads((self.root / DAG_JSON_REL).read_text(encoding="utf-8"))
        substrate = (
            {ch for text in dag["lexical_substrate"].values() for ch in text}
            if "lexical_substrate" in dag
            else set(dag["strict_glue"])
        )
        vocab_307 = (
            {e["char"] for e in dag["roots"]}
            | {e["char"] for e in dag["derived"]}
            | substrate
        )
        unregistered = "玄"
        self.assertNotIn(unregistered, K_SURFACE)
        self.assertNotIn(unregistered, vocab_307)

        # Verify live daoli_glyph_dag.py --verify passes cleanly on the 307 vocab.
        proc = subprocess.run(
            [sys.executable, "-B", str(self.root / "tools/research/daoli_glyph_dag.py"), "--verify"],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, msg=f"daoli_glyph_dag --verify failed: {proc.stdout} {proc.stderr}")

    def test_t2_f7_04_primer_lexical_blacklist_separates_yi_slot_from_s1_primitives(self) -> None:
        for ch in STRATUM3_LEX_BAN:
            self.assertIn(ch, self.plan_text)
        self.assertIn("STRATUM3_GLYPHS ∪ {道, 善, 仁, 义}", self.plan_text)
        self.assertIn("«见道».«道»", self.plan_text)
        self.assertIn("«义» : D → V → Prop", self.plan_text)
        dag_py = (self.root / "tools/research/daoli_glyph_dag.py").read_text(encoding="utf-8")
        self.assertIn('STRATUM3_GLYPHS = frozenset({"生", "计", "愿"})', dag_py)

    def test_t2_f7_05_no_external_wen_to_lean_string_transpiler_in_v21(self) -> None:
        sec25 = _extract_section(self.plan_text, "### 2.5 Target A", "### 2.6")
        self.assertIn("CompilerTarget", sec25)
        self.assertIn("DaoliDSL", sec25)
        self.assertIn("CompilerTarget.Periphery", sec25)
        self.assertIn("CompilerTarget.Way", sec25)
        self.assertIn("CompilerTarget` **绝对不** `import DaoliDSL`", sec25)
        self.assertNotIn("*.wen -> *.lean", sec25)

    # ------------------------------------------------------------------
    # Tier 2: F8 — Isolated APFS CoW Worktree Guardrails (5 cases)
    # ------------------------------------------------------------------

    def test_t2_f8_01_worktree_wait_gate_respects_hc_trains_ancestry(self) -> None:
        for tip in HC_TRAIN_TIPS[:3]:
            anc_main = _run_git(self.root, "merge-base", "--is-ancestor", tip, "main")
            self.assertEqual(anc_main.returncode, 0, msg=f"{tip} not ancestor of main")
            anc_head = _run_git(self.root, "merge-base", "--is-ancestor", tip, "HEAD")
            self.assertEqual(anc_head.returncode, 0, msg=f"{tip} not ancestor of HEAD")
        gate_proc = subprocess.run(
            [sys.executable, "-B", str(self.root / "tools/research/gate.py"), "status"],
            cwd=str(self.root),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=60,
        )
        self.assertEqual(gate_proc.returncode, 0, msg=gate_proc.stderr)

    def test_t2_f8_02_worktree_new_lake_clones_never_symlink_and_init_olean_writable(self) -> None:
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            self.skipTest("EXACT_LEAN=0: .lake packages/build absent in worktree")
        lean_dir = find_lean_toolchain_dir(self.root)
        lake_dir = lean_dir / ".lake"
        for sub in ("packages", "build"):
            p = lake_dir / sub
            self.assertTrue(p.exists(), msg=f"Missing {p}")
            self.assertFalse(p.is_symlink(), msg=f"{p} must not be a symlink")
        init_olean = lake_dir / "packages/mathlib/.lake/build/lib/lean/Mathlib/Init.olean"
        self.assertTrue(init_olean.is_file(), msg=f"Missing {init_olean}")
        if (self.root / ".git").is_file():
            # Worktree clones make Mathlib writable (`tools/machine/worktree.py`), while main keeps it read-only (`packages.py`).
            self.assertTrue(bool(init_olean.stat().st_mode & stat.S_IWUSR), msg="Mathlib Init.olean must be user-writable")

    def test_t2_f8_03_worktree_pinned_lean_toolchain_is_v4_30_0_rc2_not_4_36(self) -> None:
        lean_dir = find_lean_toolchain_dir(self.root)
        tc_text = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
        self.assertEqual(tc_text, PINNED_LEAN_TOOLCHAIN)
        if should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=self.root):
            self.skipTest("EXACT_LEAN=0: .lake absent for lake env")
        lean_bin, _ = resolve_pinned_lean_env(self.root)
        ver_proc = subprocess.run(
            [lean_bin, "--version"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=30,
        )
        self.assertEqual(ver_proc.returncode, 0)
        self.assertIn("4.30.0-rc2", ver_proc.stdout)
        self.assertNotIn("4.36.0", ver_proc.stdout)

    def test_t2_f8_04_worktree_new_refuses_existing_nonempty_target_dir(self) -> None:
        with tempfile.TemporaryDirectory(prefix="e2e_wt_dirty_") as td:
            existing = Path(td) / "nonempty_target"
            existing.mkdir(parents=True, exist_ok=True)
            sentinel = existing / "keep.txt"
            sentinel.write_text("preserve_me\n", encoding="utf-8")

            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(self.root / "tools/machine/worktree.py"),
                    "new",
                    str(existing),
                    "--branch",
                    "e2e-should-not-overwrite",
                ],
                cwd=str(self.root),
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=30,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertEqual(sentinel.read_text(encoding="utf-8"), "preserve_me\n")

    def test_t2_f8_05_zero_tracked_mutation_to_main_checkout(self) -> None:
        main_dir = _main_checkout_for(self.root)
        diff_proc = _run_git(main_dir, "diff", "--name-only")
        self.assertEqual(diff_proc.returncode, 0)
        self.assertEqual(diff_proc.stdout.strip(), "", msg=f"Tracked diff in main: {diff_proc.stdout}")
        # Confirm this test file itself has zero banned tokens.
        hits = scan_banned_words(Path(__file__).read_text(encoding="utf-8"))
        self.assertEqual(hits, [])


if __name__ == "__main__":
    unittest.main()
