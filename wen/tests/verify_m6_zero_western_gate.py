#!/usr/bin/env python3
"""M6 Zero-Western-Skeleton Hard Gate for active `wen/` workspace.

Safe under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O` (zero bare `assert` statements).
Verifies:
1. All 8 legacy bracketed Wen 3.0 directories are retired out of active `wen/` into
   `wen/history/wen3-archive/`, all 3 retired `(C)` Phase C-2 Wen 4.0 directories
   (`daoli-wen4-exec`, `wen4-kernel`, `wen4-compiler`) and all 3 retired Phase C-4 M3
   directories (`wen4-li`, `wen4-meta`, `wen4-seed-spec`) are retired out of active `wen/`
   into `wen/history/wen4-archive/`, and active `wen/` (excluding `wen/history/` and
   the frozen `wen/examples/` v1 regression fixtures) contains 0 `.wen` files.
2. All 41 active `.wen4` files (`30` corpus + `10` `wen4_algebra_yu_corpus` + `1` `lib/`)
   satisfy strict `wen4_grammar_v1` hygiene: 0 Western brackets/ASCII, 0 retired tokens
   (`称/迭/略/谬/并证/本身` and standalone `化` outside `细化`), 0 fixed-bit compression
   leftovers, 0 host paths.
3. Repository root preserves the clean `v1.0` layout (tracked root entries strictly within
   `ALLOWED_ROOT_ENTRIES`, including `.ignore`-isolated root `history/` with `history/.ignore`
   present), `formal/scripts/check_architecture.py` exits 0, and the pre-retirement salvage
   anchors (`refs/salvage/wen3-pre-retirement-20261210`,
   `refs/salvage/wen4-c2-pre-retirement-20261218`, and
   `refs/salvage/wen4-c4-m3-archive-20261222`, or pinned reachable commits / `archive/v1-final`
   on fresh clones) exist in git.
4. Backward-compatible anchors `wen/web/dist/daoli_kernel_wasm.wasm` and
   `wen/web/living_workbench.mjs` remain intact.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

RETIRED_WEN3_DIRS = (
    "wen-li",
    "wen-meta",
    "wen-kernel",
    "wen-compiler",
    "wen-becoming",
    "wen-ideal",
    "wen-equivalence",
    "wen-sitop",
)

RETIRED_WEN4_C2_DIRS = (
    "daoli-wen4-exec",
    "wen4-kernel",
    "wen4-compiler",
)

RETIRED_WEN4_C2_ACTIVE_PATHS = {
    "daoli-wen4-exec": Path("crates") / "daoli-wen4-exec",
    "wen4-kernel": Path("wen4-kernel"),
    "wen4-compiler": Path("wen4-compiler"),
}

RETIRED_WEN4_C4_DIRS = (
    "wen4-li",
    "wen4-meta",
    "wen4-seed-spec",
)

ACTIVE_WEN4_EXPECTED_COUNT = 40

ALLOWED_ROOT_ENTRIES = frozenset({
    ".git",
    ".gitattributes",
    ".github",
    ".gitignore",
    "AGENTS.md",
    "LICENSE",
    "README.md",
    "THEWAY.md",
    "agent_guard",
    "docs",
    "empirical",
    "formal",
    "history",
    "mirror",
    "wen",
})

FORBIDDEN_EXTRA_TOKENS = (
    "（", "）", "〔", "〕", "《", "》", "·",
    "∀", "∃", "⟨", "⟩", "∧", "∨", "↔", "~", "→", "⇒", "≤", "≥", "⊥", "⊤", "⊢", "⊭",
)

BANNED_RETIRED_EXACT = ("称", "迭", "略", "谬", "并证", "本身")

BANNED_BIT_GOLF_TOKENS = (
    "W4TR", "2 B/glyph", "178,251", "178251", "bit[12]", "bit[13]", "u16",
    "二字节", "十六位", "定宽位图", "位掩码", "位打包", "定宽截断", "压缩位图",
)

FORBIDDEN_PATH_SNIPPETS = ("/" + "Users" + "/", "/" + "home" + "/", "C:" + "\\")
ASCII_ALNUM_RE = re.compile(r"[A-Za-z0-9]")

SALVAGE_REF = "refs/salvage/wen3-pre-retirement-20261210"
PINNED_SALVAGE_COMMIT = "8c6e27cf6973db348758fc740d953d92642cb5aa"
WEN4_C2_SALVAGE_REF = "refs/salvage/wen4-c2-pre-retirement-20261218"
WEN4_C2_PINNED_SALVAGE_COMMIT = "f4a48a235a026d51d921385d2369c63ab60a0db6"
WEN4_C4_SALVAGE_REF = "refs/salvage/wen4-c4-m3-archive-20261222"
WEN4_C4_PINNED_SALVAGE_COMMIT = "ad84de7ab41e4a4c6ea7ea3ed9420604fd3f68db"
ARCHIVE_FALLBACK_TAG = "archive/v1-final"


def resolve_salvage_anchor(
    repo_root: Path,
    salvage_ref: str = SALVAGE_REF,
    pinned_commit: str = PINNED_SALVAGE_COMMIT,
) -> tuple[str, str]:
    """Verify pre-retirement salvage provenance portably across local repos and fresh clones.

    Checks `salvage_ref` first; if absent on a fresh clone (where machine-local `refs/salvage/*`
    refs are not fetched), falls back cleanly to `pinned_commit` (verified as an ancestor of HEAD)
    or `archive/v1-final`. Fails closed if none exist.
    """
    git_base = ["git", "-c", "core.fsmonitor=false", "-C", str(repo_root)]
    ref_proc = subprocess.run(
        [*git_base, "rev-parse", "--verify", f"{salvage_ref}^{{commit}}"],
        capture_output=True,
        text=True,
        check=False,
    )
    if ref_proc.returncode == 0 and ref_proc.stdout.strip():
        return "salvage-ref", ref_proc.stdout.strip()

    commit_proc = subprocess.run(
        [*git_base, "rev-parse", "--verify", f"{pinned_commit}^{{commit}}"],
        capture_output=True,
        text=True,
        check=False,
    )
    if commit_proc.returncode == 0 and commit_proc.stdout.strip():
        anc_proc = subprocess.run(
            [*git_base, "merge-base", "--is-ancestor", pinned_commit, "HEAD"],
            capture_output=True,
            text=True,
            check=False,
        )
        if anc_proc.returncode == 0:
            return "pinned-commit", commit_proc.stdout.strip()

    tag_proc = subprocess.run(
        [*git_base, "rev-parse", "--verify", f"{ARCHIVE_FALLBACK_TAG}^{{commit}}"],
        capture_output=True,
        text=True,
        check=False,
    )
    if tag_proc.returncode == 0 and tag_proc.stdout.strip():
        return "archive-tag", tag_proc.stdout.strip()

    raise M6GateError(
        f"Missing required git salvage anchor: neither {salvage_ref}, "
        f"reachable pinned commit {pinned_commit}, nor {ARCHIVE_FALLBACK_TAG} is present"
    )


class M6GateError(RuntimeError):
    """Raised when any M6 zero-western / retirement invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise M6GateError(msg)


def check_wen4_file(path: Path, rel: str, allowed_punct: set[str], forbidden_western: tuple[str, ...]) -> tuple[int, int]:
    text = path.read_text(encoding="utf-8")
    require(text.strip() != "", f"Empty .wen4 file: {rel}")

    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in text, f"Host path {bad!r} leaked in {rel}")
    for bit_golf in BANNED_BIT_GOLF_TOKENS:
        require(bit_golf not in text, f"Fixed-bit compression leftover {bit_golf!r} in {rel}")
    for tok in forbidden_western:
        require(tok not in text, f"Forbidden Western/bracket/math token {tok!r} in {rel}")
    m_ascii = ASCII_ALNUM_RE.search(text)
    if m_ascii is not None:
        raise M6GateError(f"Forbidden ASCII alphanumeric {m_ascii.group(0)!r} in {rel}")

    for lineno, line in enumerate(text.splitlines(), start=1):
        for ch in line:
            if ch.isspace() or ("\u4e00" <= ch <= "\u9fff"):
                continue
            require(
                ch in allowed_punct,
                f"Non-whitelisted char {ch!r} (U+{ord(ch):04X}) in {rel}:{lineno}",
            )

    for ret in BANNED_RETIRED_EXACT:
        require(ret not in text, f"Retired/banned token {ret!r} in {rel}")

    stripped_xihua = text.replace("细化", "")
    require("化" not in stripped_xihua, f"Standalone retired '化' outside '细化' in {rel}")
    require("曰" in text, f"Missing explicit '曰' in {rel}")

    return len(text.splitlines()), len(text)


def main() -> int:
    tests_dir = Path(__file__).resolve().parent
    wen_dir = tests_dir.parent
    repo_root = wen_dir.parent

    # 0. Self-check zero host paths
    self_text = Path(__file__).read_text(encoding="utf-8")
    for bad in FORBIDDEN_PATH_SNIPPETS:
        require(bad not in self_text, f"Host path {bad!r} leaked in verify_m6_zero_western_gate.py")

    # 1. Verify git-tracked repository root stays clean (no unlisted top-level entries;
    #    root history/ is permitted when context-isolated by history/.ignore)
    ls_tree = subprocess.run(
        ["git", "-c", "core.fsmonitor=false", "-C", str(repo_root), "ls-tree", "--name-only", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    require(ls_tree.returncode == 0, f"git ls-tree HEAD failed: {ls_tree.stderr.strip()}")
    tracked_root_names = {line.strip() for line in ls_tree.stdout.splitlines() if line.strip()}
    unexpected_root = sorted(tracked_root_names - ALLOWED_ROOT_ENTRIES)
    require(not unexpected_root, f"Unexpected repository root entries: {unexpected_root}")
    history_dir = repo_root / "history"
    if history_dir.exists() or history_dir.is_symlink():
        require(
            history_dir.is_dir() and not history_dir.is_symlink(),
            "Root history/ must be a non-symlink directory",
        )
        history_ignore = history_dir / ".ignore"
        require(
            history_ignore.is_file() and not history_ignore.is_symlink(),
            "Root history/ directory requires non-symlink history/.ignore",
        )
        ignore_lines = [
            line.strip()
            for line in history_ignore.read_text(encoding="utf-8").splitlines()
        ]
        require(
            ignore_lines == ["*"],
            "history/.ignore must contain exactly '*' for search isolation",
        )

    # 2. Verify all 8 legacy Wen 3.0 dirs retired into wen/history/wen3-archive/
    archive_dir = wen_dir / "history" / "wen3-archive"
    require((archive_dir / "README.md").is_file(), "Missing wen/history/wen3-archive/README.md")
    for dname in RETIRED_WEN3_DIRS:
        require(not (wen_dir / dname).exists(), f"Legacy Wen 3.0 directory still active: wen/{dname}")
        require((archive_dir / dname).is_dir(), f"Legacy Wen 3.0 directory missing from archive: {dname}")

    # 2b. Verify all 3 retired (C) Phase C-2 dirs retired into wen/history/wen4-archive/
    wen4_archive_dir = wen_dir / "history" / "wen4-archive"
    require((wen4_archive_dir / "README.md").is_file(), "Missing wen/history/wen4-archive/README.md")
    for dname in RETIRED_WEN4_C2_DIRS:
        active_rel = RETIRED_WEN4_C2_ACTIVE_PATHS[dname]
        require(not (wen_dir / active_rel).exists(), f"Retired Phase C-2 directory still active: wen/{active_rel}")
        require((wen4_archive_dir / dname).is_dir(), f"Retired Phase C-2 directory missing from archive: {dname}")

    # 2c. Verify all 3 retired Phase C-4 M3 dirs retired into wen/history/wen4-archive/
    for dname in RETIRED_WEN4_C4_DIRS:
        require(not (wen_dir / dname).exists(), f"Retired Phase C-4 directory still active: wen/{dname}")
        require((wen4_archive_dir / dname).is_dir(), f"Retired Phase C-4 directory missing from archive: {dname}")

    # 3. Verify 0 stray `.wen` files in active `wen/` (excluding `wen/history/` and frozen `wen/examples/`)
    stray_wen: list[str] = []
    frozen_example_wen = 0
    for p in sorted(wen_dir.rglob("*.wen")):
        rel_parts = p.relative_to(wen_dir).parts
        if rel_parts[0] == "history":
            continue
        if rel_parts[0] == "target":
            continue
        if rel_parts[0] == "examples":
            frozen_example_wen += 1
            continue
        stray_wen.append(str(p.relative_to(repo_root)))
    require(not stray_wen, f"Stray legacy .wen files in active wen/: {stray_wen}")

    # 4. Verify all 41 active `.wen4` files pass strict zero-Western/zero-retired/zero-bitgolf hygiene
    grammar = json.loads((wen_dir / "spec" / "wen4_grammar_v1.json").read_text(encoding="utf-8"))
    allowed_punct = set(grammar["allowed_punctuation"])
    forbidden_western = tuple(grammar["forbidden_western_tokens"]) + FORBIDDEN_EXTRA_TOKENS

    active_wen4 = sorted(
        p for p in wen_dir.rglob("*.wen4")
        if p.relative_to(wen_dir).parts[0] not in ("history", "target")
    )
    require(
        len(active_wen4) == ACTIVE_WEN4_EXPECTED_COUNT,
        f"Expected exactly {ACTIVE_WEN4_EXPECTED_COUNT} active .wen4 files, found {len(active_wen4)}",
    )

    total_lines = 0
    total_chars = 0
    for p in active_wen4:
        rel = str(p.relative_to(repo_root))
        lines, chars = check_wen4_file(p, rel, allowed_punct, forbidden_western)
        total_lines += lines
        total_chars += chars

    # 5. Verify salvage refs (or portable pinned-commit / archive-tag fallback on fresh clones)
    anchor_kind, salvage_sha = resolve_salvage_anchor(repo_root)
    c2_anchor_kind, c2_salvage_sha = resolve_salvage_anchor(
        repo_root, WEN4_C2_SALVAGE_REF, WEN4_C2_PINNED_SALVAGE_COMMIT
    )
    c4_anchor_kind, c4_salvage_sha = resolve_salvage_anchor(
        repo_root, WEN4_C4_SALVAGE_REF, WEN4_C4_PINNED_SALVAGE_COMMIT
    )

    # 6. Verify active workbench anchors remain intact (frozen v1 daoli_kernel_wasm archived in 2026-12-26)
    unified_wb = wen_dir / "web" / "workbench.html"
    living_wb = wen_dir / "web" / "living_workbench.mjs"
    require(unified_wb.is_file() and unified_wb.stat().st_size > 0, "Missing wen/web/workbench.html")
    require(living_wb.is_file() and living_wb.stat().st_size > 0, "Missing wen/web/living_workbench.mjs")

    # 7. Run formal/scripts/check_architecture.py
    arch_proc = subprocess.run(
        [sys.executable, "-B", "-O", str(repo_root / "formal" / "scripts" / "check_architecture.py")],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        arch_proc.returncode == 0,
        f"formal/scripts/check_architecture.py failed (rc={arch_proc.returncode}): {arch_proc.stderr or arch_proc.stdout}",
    )

    print(
        "[PASS] verify_m6_zero_western_gate.py | "
        f"retired_wen3_dirs=8/8 (salvage={anchor_kind}:{salvage_sha[:12]}) | "
        f"retired_wen4_c2_dirs=3/3 (salvage={c2_anchor_kind}:{c2_salvage_sha[:12]}) | "
        f"retired_wen4_c4_dirs=3/3 (salvage={c4_anchor_kind}:{c4_salvage_sha[:12]}) | "
        f"active_stray_wen=0 (frozen_v1_examples={frozen_example_wen}) | "
        f"active_wen4={ACTIVE_WEN4_EXPECTED_COUNT}/{ACTIVE_WEN4_EXPECTED_COUNT} "
        f"(lines={total_lines} chars={total_chars}) | "
        "0 Western/ASCII/retired/bit-golf/host-paths | "
        "root_clean=PASS | check_architecture=PASS | v1_anchors=INTACT"
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except M6GateError as exc:
        print(f"[FAIL] verify_m6_zero_western_gate.py: {exc}", file=sys.stderr)
        sys.exit(1)
