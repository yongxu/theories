#!/usr/bin/env python3
"""Standalone Clean-Root Cutover Verification Gate for Seeing the Way v1.0.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(ZERO bare ``assert`` statements, ZERO floating-point literals).

Default mode runs with ``EXACT_LEAN=0`` (no ``lake``/``lean`` subprocesses).
Pass ``--with-lean`` to additionally run ``lake build`` inside ``formal/`` plus
full Wen→Dao bridge verification (30 classic bridges + 88 general ``.gwen`` bridges).
Pass ``--with-lean --with-cargo`` to additionally enforce fresh Cargo exports for
both bridge suites and run the 36-case Lean↔Rust Xing parity check
(``wen/scripts/check_xing_lean_rust_parity.py``).
Pass ``--static-only`` to run root layout, .gitignore, frozen kernel SHA-256,
formal architecture, formal doc SSOT sync, SitOp wire parity, Lean anchor registry,
Markdown relative links, zero-codename, secrets, host-path privacy, FREEZE-SPEC
live-code guard, the hash of every file a FREEZE-SPEC locks, freeze-before-results order for new
studies, TESTS.md/TESTS.zh.md ledger integrity, history integrity, LOOP.md
4-leg consistency, classic & general Wen→Dao bridges ledgers, verified verdict/gov_exec
wasm manifests, SpineChallengeContract manifest integrity, and non-vacuous
nanoda receipt integrity gates without invoking Node/Cargo/Lean/unittest suites.

Every mode also lists, under ``warnings`` and on stderr, the Lean modules that have no entry in
``wen/atlas``. A warning never changes ``overall_ok`` or the exit code.
"""
from __future__ import annotations

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tomllib
from typing import Any, Callable

FROZEN_KERNEL_BYTES: int = 178251
FROZEN_KERNEL_SHA256: str = (
    "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
)

EXPECTED_FROZEN_EXPLORATION_COUNT: int = 4058
EXPECTED_EXPLORATION_INVENTORY_SHA256: str = (
    "6c6ea22c85ea4350edd735e62f6fd8af3d485745aa56e8eecf614df67258f00b"
)
# Git tree id of history/explorations/, inventory included: it fixes every name, mode and byte.
# The archive is read-only. If Ren approves a change to it, take the new value from
# `git rev-parse HEAD:history/explorations` in the commit that makes the change.
EXPECTED_EXPLORATION_TREE: str = "b3772a1cfda62312b0387b2514b0681e55a122b9"
EXPECTED_HISTORY_PIECE_DESCRIPTORS: frozenset[str] = frozenset(
    {
        "history/pieces/alignment-and-governance/PIECE.md",
        "history/pieces/cognition-and-aesthetics/PIECE.md",
        "history/pieces/foundations-and-logic/PIECE.md",
        "history/pieces/language-and-codes/PIECE.md",
        "history/pieces/learning-and-ml/PIECE.md",
        "history/pieces/life-and-ecology/PIECE.md",
        "history/pieces/physics-and-quantum/PIECE.md",
    }
)
MIN_LOOP_ROWS: int = 10
MAX_LOOP_ROWS: int = 15
EXPECTED_LOOP_COLUMNS: int = 10
EXPECTED_ATLAS_MIN_ITEMS: int = 238
EXPECTED_SALVAGE_MIN_REFS: int = 1349

REQUIRED_ROOT_ENTRIES: frozenset[str] = frozenset(
    {
        "README.md",
        "THEWAY.md",
        "wen",
        "mirror",
        "formal",
        "empirical",
        "docs",
        "history",
        ".gitignore",
        ".gitattributes",
        ".github",
    }
)

OPTIONAL_ROOT_ENTRIES: frozenset[str] = frozenset(
    {
        ".git",
        "AGENTS.md",
        "LICENSE",
        "Makefile",
        "agent_guard",
    }
)

REQUIRED_GITIGNORE_RULES: tuple[str, ...] = (
    "/sources/12-claude-ai-chats/",
    "/sources/13-claude-memories/",
    "/sources/18-friend-conversations/",
    "experiments/guardian-anarchy/",
    ".lake/",
)

BANNED_CODENAME_RE: re.Pattern[str] = re.compile(
    r"\b("
    r"V1G0|V1P[1-4]|RTP[1-8]|DAO[1-3]|WENSITOP1|WENMF1|WENLIFOLD|AFP[1-3]|IT12[A-Z]|"
    r"HC-TRAIN(?:-\d+)?|OM[1-4]|LA4(?:\s+Stage\s+B)?|WENLI[1-5]|OMB[1-2]|"
    r"EX8-PARA(?:-v\d+)?|PRC[1-9]|"
    r"Op\s*1[67]|C1_he|619/139|M5\.3|SD8"
    r")\b"
)

CODENAME_CHECK_FILES: tuple[str, ...] = (
    "README.md",
    "THEWAY.md",
    "docs/README.md",
    "docs/LIVING-SEED.md",
    "docs/LIVING-SEED.zh.md",
    "mirror/README.md",
    "wen/web/README.md",
)

# Canonical public/entry docs under wen/ where EVERY broken relative link is a hard FAIL.
WEN_CANONICAL_ENTRY_DOCS: frozenset[str] = frozenset(
    {
        "wen/web/README.md",
        "wen/LANGUAGE.md",
    }
)

# Retired pre-cutover path prefixes (archived under git tag archive/v1-final).
RETIRED_ARCHIVE_PREFIXES: tuple[str, ...] = (
    "theories/",
    "_process/",
    "tools/",
    "experiments/",
    "drafts/",
    "daoli/",
    "sources/",
    "papers/",
    "palomar/",
    "worldbuilding/",
    "spec/",
    "wen/wen-core/",
    "wen/history/wen3-archive/wen-li/文理执核.wen",
    "wen/tests/rust-test.log",
    "wen/tests/step5-rust-test.log",
    "wen/tests/step5-build.log",
    "README.zh.md",
    "AGENTS.md",
)

# Single source of truth: (kind, compiled_regex, exact_necessary_ascii_literals).
# Every match of a pattern MUST contain at least one of its literals, so skipping regex
# evaluation when none of the literals appear in the decoded text is 100% lossless.
_SECRET_PATTERN_SPECS: tuple[tuple[str, re.Pattern[str], tuple[str, ...]], ...] = (
    ("private_key_block", re.compile(r"-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----"), ("PRIVATE KEY-----",)),
    ("aws_access_key", re.compile(r"\bAKIA[0-9A-Z]{16}\b"), ("AKIA",)),
    ("github_pat", re.compile(r"\bgh[pousr]_[A-Za-z0-9]{30,}\b"), ("ghp_", "gho_", "ghu_", "ghs_", "ghr_")),
    ("openai_sk", re.compile(r"\bsk-(?:proj-|live-)?[A-Za-z0-9]{24,}\b"), ("sk-",)),
    ("anthropic_key", re.compile(r"\bsk-ant-[A-Za-z0-9_-]{20,}\b"), ("sk-ant-",)),
    ("google_api_key", re.compile(r"\bAIza[0-9A-Za-z_-]{35}\b"), ("AIza",)),
)

SECRET_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = tuple(
    (kind, pat) for kind, pat, _ in _SECRET_PATTERN_SPECS
)

_SECRET_SKIP_EXTS: frozenset[str] = frozenset(
    {".wasm", ".png", ".jpg", ".jpeg", ".gif", ".pdf", ".olean", ".ilean"}
)

MD_LINK_RE: re.Pattern[str] = re.compile(r"\[[^\]]*\]\(([^)]+)\)")

FRONT_DOOR_ISOLATION_FILES: tuple[str, ...] = (
    "README.md",
    "docs/README.md",
    "THEWAY.md",
)

FRONT_DOOR_FORBIDDEN_PREFIXES: tuple[str, ...] = (
    "history/explorations/",
    "docs/design/direction-review/",
)

_SCRIPT_ROOT: Path = Path(__file__).resolve().parents[2]

WALK_SKIP_DIRS: frozenset[str] = frozenset(
    {
        ".lake",
        "target",
        "node_modules",
        ".git",
        ".claude",
        ".codex",
        "__pycache__",
    }
)

ALLOWED_LIVE_LEAN_PREFIXES: tuple[str, ...] = (
    "formal/Dao/",
    "wen/bridges/",
    "wen/proofs/",
)

# Exact set-subtraction grandfather list for pre-existing non-spine .lean files
# (117 pre-existing non-DR outliers; 22 formal-spine-review drafts archived under
# history/design-archive/formal-spine-review/ and tracked in ARCHIVED_DESIGN_LEAN_PATHS).
# Never replace this with a count ceiling; any new .lean outside formal/Dao/ or wen/{bridges,proofs}/ fails.
ARCHIVED_DESIGN_LEAN_PATHS: frozenset[str] = frozenset(
    {
        "history/design-archive/formal-spine-review/round1/lean/arch-MetaB.lean",
        "history/design-archive/formal-spine-review/round1/lean/arch-MotherA.lean",
        "history/design-archive/formal-spine-review/round1/lean/arch-UnitC.lean",
        "history/design-archive/formal-spine-review/round1/lean/codex-Spine.lean",
        "history/design-archive/formal-spine-review/round1/lean/pillars-Glue.lean",
        "history/design-archive/formal-spine-review/round1/lean/pillars-Joint.lean",
        "history/design-archive/formal-spine-review/round1/lean/pillars-Open.lean",
        "history/design-archive/formal-spine-review/round1/lean/pillars-Pipeline.lean",
        "history/design-archive/formal-spine-review/round2/lean/attack-Attack1.lean",
        "history/design-archive/formal-spine-review/round2/lean/attack-Attack2.lean",
        "history/design-archive/formal-spine-review/round2/lean/attack-Attack3.lean",
        "history/design-archive/formal-spine-review/round2/lean/build-Kernel.lean",
        "history/design-archive/formal-spine-review/round2/lean/build-MacroUnit.lean",
        "history/design-archive/formal-spine-review/round2/lean/build-Seams.lean",
        "history/design-archive/formal-spine-review/round2/lean/codex-M13.lean",
        "history/design-archive/formal-spine-review/round3/lean/zi-Zi.lean",
        "history/design-archive/formal-spine-review/round4/lean/build-Blind.lean",
        "history/design-archive/formal-spine-review/round4/lean/codex-LandedCatch.lean",
        "history/design-archive/formal-spine-review/round4/lean/codex-WindowBudget.lean",
        "history/design-archive/formal-spine-review/tools/depgraph.lean",
        "history/design-archive/formal-spine-review/tools/depgraph_with_private.lean",
        "history/design-archive/formal-spine-review/tools/extract_laws.lean",
    }
)

# Exact set-subtraction allowlist for the 9 zero-caller experimental verified WASM Lean modules
# extracted to history/verified-wasm-experimental-20261227/ (salvage ref
# refs/salvage/verified-wasm-experimental-20261227).
ARCHIVED_EXPERIMENTAL_WASM_LEAN_PATHS: frozenset[str] = frozenset(
    {
        "history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/DcertWasmParser.lean",
        "history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingWasmCore.lean",
        "history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingLevelWasm.lean",
        "history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingLevelDecWasm.lean",
        "history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingLevelApiWasm.lean",
        "history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingTmWasm.lean",
        "history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingTmGateWasm.lean",
        "history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingTypeWasm.lean",
        "history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingWasmModule.lean",
    }
)

GRANDFATHERED_LEAN_PATHS: frozenset[str] = frozenset(
    {
        "empirical/synthetic/inquiry-inheritance/before-reserving/LastChance.lean",
        "empirical/synthetic/inquiry-inheritance/before-reserving/asking/Reopening.lean",
        "empirical/synthetic/inquiry-inheritance/before-reserving/fixtures/Feedback.lean",
        "empirical/synthetic/inquiry-inheritance/before-reserving/fixtures/Stake.lean",
        "empirical/synthetic/learning-opportunities/proof/Advice.lean",
        "empirical/synthetic/learning-opportunities/proof/Carry.lean",
        "empirical/synthetic/learning-opportunities/proof/Certificate.lean",
        "empirical/synthetic/learning-opportunities/proof/Check.lean",
        "empirical/synthetic/learning-opportunities/proof/Coordinates.lean",
        "empirical/synthetic/learning-opportunities/proof/Menus.lean",
        "empirical/synthetic/learning-opportunities/proof/Opportunity.lean",
        "empirical/synthetic/learning-opportunities/proof/Questions.lean",
        "empirical/synthetic/learning-opportunities/proof/Readback.lean",
        "empirical/synthetic/learning-opportunities/proof/Reopen.lean",
        "empirical/synthetic/learning-opportunities/proof/TwoQuestions.lean",
        "empirical/synthetic/learning-opportunities/proof/Witnesses.lean",
        "empirical/synthetic/paid-concepts/CheckPrice.lean",
        "empirical/synthetic/paid-concepts/Price.lean",
        "empirical/synthetic/paid-concepts/Settlement.lean",
        "empirical/synthetic/shared-relearning/Funding.lean",
        "empirical/synthetic/shared-relearning/Terms.lean",
        "empirical/synthetic/shared-relearning/joint/Handoff.lean",
        "empirical/synthetic/shared-relearning/joint/consent/Expense.lean",
        "empirical/synthetic/shared-relearning/timing/Choice.lean",
        "empirical/synthetic/shared-relearning/timing/Peak.lean",
        "empirical/synthetic/shared-relearning/timing/fixtures/Prefix.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/DeriveCountingEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/DeriveDiagonalEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/DeriveDissipativeEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/DeriveEnrichedEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/DeriveEvalIndepEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/DeriveFirewallEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/DerivePredIterEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/DeriveViabilityEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/P1ModalEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/P2PersistenceEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/P3GluingCrtEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/P3GluingEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreEquiv/P4DiagonalEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/CoreSpineExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/DeriveCountingExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/DeriveDiagonalExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/DeriveDissipativeExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/DeriveEnrichedExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/DeriveEvalIndepExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/DeriveFirewallExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/DerivePredIterExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/DeriveViabilityExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/P1ModalExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/P2PersistenceExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/P3GluingCrtExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/P3GluingExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenCoreExport/P4DiagonalExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/DiagonalEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/DissipativeOpenEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/EnrichedEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/EvaluativeIndependenceEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/EvaluativeIndependenceLowerEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/FiniteBasisRefinementEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/FiniteCountingEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/FiniteCountingLowerEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/FirewallEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/ModalEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/PredicateIterationEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenEquivalence/ViabilityEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/DiagonalExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/DissipativeOpenExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/EnrichedExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/EvaluativeIndependenceLowerExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/EvaluativeIndependenceUpperExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/FiniteBasisRefinementExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/FiniteCountingExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/FiniteCountingLowerExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/FirewallExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/ModalExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/PredicateIterationExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenExport/ViabilityExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealEquiv/DiagonalIdealEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealEquiv/FirewallIdealEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealEquiv/GluingIdealEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealEquiv/ModalIdealEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealEquiv/OpenGrowthSeamLoopEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealEquiv/PersistenceIdealEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealEquiv/SeamLoopIdealEquiv.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealExport/DiagonalIdealExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealExport/FirewallIdealExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealExport/GluingIdealExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealExport/ModalIdealExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealExport/OpenGrowthSeamLoopExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealExport/PersistenceIdealExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenIdealExport/SeamLoopIdealExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenMetaExport/BoundedSoundnessExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenMetaExport/CodecReductionSpecExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenMetaExport/ErasurePreservationExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenMetaExport/LevelAlgebraExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenMetaExport/TaintNonInterferenceExport.lean",
        "wen/history/wen3-archive/wen-equivalence/WenMetaExport/WenKernelSpecExport.lean",
        "history/wen-legacy-archive-20261226/scripts/cert_sources/Finite.lean",
        "history/wen-legacy-archive-20261226/scripts/cert_sources/FiniteRows.lean",
        "history/wen-legacy-archive-20261226/scripts/cert_sources/Surface.lean",
        "history/wen-legacy-archive-20261226/scripts/cert_sources/SurfaceCorrespondence.lean",
        "history/wen-legacy-archive-20261226/scripts/cert_sources/SurfaceScope.lean",
        "history/wen-legacy-archive-20261226/scripts/cert_sources/SurfaceTheorem.lean",
        "history/wen-legacy-archive-20261226/scripts/cert_sources/Taint.lean",
        "history/wen-legacy-archive-20261226/scripts/oracles/FiniteWitnessSoundness.lean",
        "history/wen-legacy-archive-20261226/scripts/oracles/SurfaceCorrespondence.lean",
        "history/wen-legacy-archive-20261226/scripts/oracles/TaintCorrespondence.lean",
        "history/wen-legacy-archive-20261226/scripts/oracles/TaintPreservation.lean",
        "history/wen-legacy-archive-20261226/scripts/oracles/TriSurfaceRoundtrip.lean",
        "history/wen-legacy-archive-20261226/scripts/oracles/export_FiniteWitnessSoundness.lean",
        "history/wen-legacy-archive-20261226/scripts/oracles/export_TaintPreservation.lean",
        "history/wen-legacy-archive-20261226/scripts/oracles/export_TriSurfaceRoundtrip.lean",
        "history/wen-legacy-archive-20261226/scripts/phase4b_audit_rows.lean",
        "history/wen-legacy-archive-20261226/scripts/phase4b_translate.lean",
        "history/wen-legacy-archive-20261226/tests/delegated_umegaki.lean",
        "history/wen-legacy-archive-20261226/tests/finite_modal_oracle.lean",
        "history/wen-legacy-archive-20261226/tests/finite_modal_refutation.lean",
    }
)


def find_node() -> str | None:
    pinned = "/opt/homebrew/Cellar/node/23.11.0/bin/node"
    if os.path.isfile(pinned) and os.access(pinned, os.X_OK):
        return pinned
    return shutil.which("node")


def find_cargo() -> str | None:
    found = shutil.which("cargo")
    if found:
        return found
    home_cargo = Path.home() / ".cargo" / "bin" / "cargo"
    if home_cargo.is_file() and os.access(str(home_cargo), os.X_OK):
        return str(home_cargo)
    return None


def find_lake() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    home_lake = Path.home() / ".elan" / "bin" / "lake"
    if home_lake.is_file() and os.access(str(home_lake), os.X_OK):
        return str(home_lake)
    return None


def _prepend_path(env: dict[str, str], directory: str) -> None:
    old_path = env.get("PATH", "")
    parts = old_path.split(os.pathsep) if old_path else []
    if directory not in parts:
        env["PATH"] = f"{directory}{os.pathsep}{old_path}" if old_path else directory


def _exec_cmd(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    timeout_s: int = 300,
) -> tuple[int, str, str]:
    merged_env = os.environ.copy() if env is None else dict(env)
    merged_env["PYTHONDONTWRITEBYTECODE"] = "1"
    if "EXACT_LEAN" not in merged_env:
        merged_env["EXACT_LEAN"] = "0"
    try:
        cp = subprocess.run(
            cmd,
            cwd=str(cwd),
            env=merged_env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except Exception as exc:
        return -1, "", f"{type(exc).__name__}: {exc}"
    return cp.returncode, cp.stdout, cp.stderr


def _tail(stdout: str, stderr: str, limit: int = 1200) -> str:
    combined = (stdout + "\n" + stderr).strip()
    if len(combined) > limit:
        return combined[-limit:]
    return combined


def _git(root: Path, *args: str, timeout_s: int = 120) -> tuple[int, str, str]:
    return _exec_cmd(["git", "-c", "core.fsmonitor=false", "-c", "core.quotepath=false", *args],
                     cwd=root, timeout_s=timeout_s)


def _list_tracked_files(root: Path) -> tuple[str, ...] | None:
    """Run `git ls-files -z` once for reuse across read-only file-scanning gates."""
    if not (root / ".git").exists():
        return None
    try:
        cp = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "-C", str(root), "ls-files", "-z"],
            capture_output=True,
            timeout=30,
            check=False,
        )
    except OSError:
        return None
    if cp.returncode != 0:
        return None
    return tuple(s.decode("utf-8", errors="ignore") for s in cp.stdout.split(b"\0") if s)


class _GitBatchReader:
    """Reusable `git cat-file --batch-check` / `--batch` reader for fast commit & blob lookups."""

    def __init__(self, root: Path) -> None:
        self._root = str(root)
        self._check_proc: subprocess.Popen[bytes] | None = None
        self._batch_proc: subprocess.Popen[bytes] | None = None

    def __enter__(self) -> "_GitBatchReader":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        for proc in (self._check_proc, self._batch_proc):
            if proc is None:
                continue
            try:
                if proc.stdin is not None:
                    proc.stdin.close()
            except OSError:
                pass
            try:
                if proc.stdout is not None:
                    proc.stdout.close()
            except OSError:
                pass
            try:
                if proc.poll() is None:
                    proc.wait(timeout=5)
            except Exception:
                proc.kill()
                proc.wait()
        self._check_proc = None
        self._batch_proc = None

    def _ensure_check(self) -> subprocess.Popen[bytes]:
        if self._check_proc is None:
            self._check_proc = subprocess.Popen(
                ["git", "-c", "core.fsmonitor=false", "-C", self._root, "cat-file", "--batch-check"],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
            )
        return self._check_proc

    def _ensure_batch(self) -> subprocess.Popen[bytes]:
        if self._batch_proc is None:
            self._batch_proc = subprocess.Popen(
                ["git", "-c", "core.fsmonitor=false", "-C", self._root, "cat-file", "--batch"],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
            )
        return self._batch_proc

    def resolve_oid(self, spec: str) -> tuple[str, str] | None:
        """Return `(oid_hex, obj_type)` for `spec`, or `None` if missing/invalid."""
        if "\n" in spec or "\r" in spec:
            return None
        proc = self._ensure_check()
        if proc.stdin is None or proc.stdout is None:
            return None
        proc.stdin.write(spec.encode("utf-8") + b"\n")
        proc.stdin.flush()
        line = proc.stdout.readline()
        if not line:
            return None
        stripped = line.strip()
        if stripped.endswith(b" missing") or stripped.endswith(b" ambiguous"):
            return None
        parts = stripped.split()
        if len(parts) < 3:
            return None
        return parts[0].decode("ascii", errors="ignore"), parts[1].decode("ascii", errors="ignore")

    def commit_exists(self, sha: str) -> bool:
        info = self.resolve_oid(f"{sha}^{{commit}}")
        return info is not None and info[1] == "commit"

    def blob_sha256(self, commit: str, rel_path: str) -> str | None:
        if "\n" in commit or "\r" in commit or "\n" in rel_path or "\r" in rel_path:
            return None
        proc = self._ensure_batch()
        if proc.stdin is None or proc.stdout is None:
            return None
        spec = f"{commit}:{rel_path}"
        proc.stdin.write(spec.encode("utf-8") + b"\n")
        proc.stdin.flush()
        header = proc.stdout.readline()
        if not header:
            return None
        stripped = header.strip()
        if stripped.endswith(b" missing") or stripped.endswith(b" ambiguous"):
            return None
        parts = stripped.split()
        if len(parts) < 3:
            return None
        obj_type = parts[1]
        try:
            size = int(parts[2])
        except ValueError:
            return None
        remaining = size
        chunks: list[bytes] = []
        while remaining > 0:
            chunk = proc.stdout.read(remaining)
            if not chunk:
                return None
            chunks.append(chunk)
            remaining -= len(chunk)
        # Consume trailing newline emitted by `git cat-file --batch`.
        proc.stdout.read(1)
        if obj_type != b"blob":
            return None
        digest = hashlib.sha256()
        for chunk in chunks:
            digest.update(chunk)
        return digest.hexdigest()


def run_cmd(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    timeout_s: int = 300,
) -> tuple[bool, int, str]:
    rc, stdout, stderr = _exec_cmd(cmd, cwd=cwd, env=env, timeout_s=timeout_s)
    return rc == 0, rc, _tail(stdout, stderr)


def run_cmd_json(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str] | None = None,
    timeout_s: int = 300,
) -> tuple[int, Any | None, str | None, str]:
    """Run a command expected to emit JSON on stdout; returns (rc, data, parse_err, tail)."""
    rc, stdout, stderr = _exec_cmd(cmd, cwd=cwd, env=env, timeout_s=timeout_s)
    tail = _tail(stdout, stderr)
    stripped = stdout.strip()
    if not stripped:
        return rc, None, "empty_stdout", tail
    try:
        data = json.loads(stripped)
    except json.JSONDecodeError as exc:
        return rc, None, f"json_decode_error: {exc}", tail
    return rc, data, None, tail


def validate_demo_payload(
    rc: int,
    data: Any,
    parse_err: str | None,
    *,
    rebuilt_kernel_ok: bool = False,
) -> dict[str, Any]:
    errors: list[str] = []
    if rc != 0:
        errors.append(f"nonzero_rc:{rc}")
    if parse_err:
        errors.append(parse_err)
    if not isinstance(data, dict):
        errors.append("payload_not_object")
        return {"ok": False, "rc": rc, "errors": errors}

    total = data.get("total")
    passed = data.get("passed")
    failed = data.get("failed")
    engine = data.get("engine")
    wen_sitop_loaded = data.get("wen_sitop_loaded")
    kernel_sha = data.get("frozen_kernel_sha256")
    sha_ok = (
        (isinstance(kernel_sha, str) and len(kernel_sha) == 64)
        if rebuilt_kernel_ok
        else (kernel_sha == FROZEN_KERNEL_SHA256)
    )

    if data.get("ok") is not True:
        errors.append("demo_ok_not_true")
    if not isinstance(total, int) or isinstance(total, bool) or total < 26:
        errors.append(f"expected_total_ge_26_got:{total}")
    if not isinstance(passed, int) or isinstance(passed, bool) or passed != total:
        errors.append(f"expected_passed_eq_total_got:{passed}/{total}")
    if failed != 0:
        errors.append(f"expected_failed_0_got:{failed}")
    if engine != "wen-sitop":
        errors.append(f"expected_engine_wen_sitop_got:{engine}")
    if wen_sitop_loaded is not True:
        errors.append(f"wen_sitop_loaded_not_true:{wen_sitop_loaded}")
    if not sha_ok:
        errors.append("frozen_kernel_sha256_mismatch")

    return {
        "ok": len(errors) == 0,
        "rc": rc,
        "passed": passed,
        "total": total,
        "failed": failed,
        "engine": engine,
        "wen_sitop_loaded": wen_sitop_loaded,
        "frozen_kernel_sha256_match": sha_ok,
        "errors": errors,
    }


def validate_tamper_payload(
    rc: int,
    data: Any,
    parse_err: str | None,
    *,
    rebuilt_kernel_ok: bool = False,
) -> dict[str, Any]:
    errors: list[str] = []
    if rc != 0:
        errors.append(f"nonzero_rc:{rc}")
    if parse_err:
        errors.append(parse_err)
    if not isinstance(data, dict):
        errors.append("payload_not_object")
        return {"ok": False, "rc": rc, "errors": errors}

    total = data.get("total")
    rejected_count = data.get("rejected_count")
    engine = data.get("engine")
    kernel_sha = data.get("frozen_kernel_sha256")
    sha_ok = (
        (isinstance(kernel_sha, str) and len(kernel_sha) == 64)
        if rebuilt_kernel_ok
        else (kernel_sha == FROZEN_KERNEL_SHA256)
    )

    if data.get("ok") is not True:
        errors.append("tamper_ok_not_true")
    if not isinstance(total, int) or isinstance(total, bool) or total < 6:
        errors.append(f"expected_total_ge_6_got:{total}")
    if not isinstance(rejected_count, int) or isinstance(rejected_count, bool) or rejected_count != total:
        errors.append(f"expected_rejected_eq_total_got:{rejected_count}/{total}")
    if engine is not None and engine != "wen-sitop":
        errors.append(f"expected_engine_wen_sitop_got:{engine}")
    if not sha_ok:
        errors.append("frozen_kernel_sha256_mismatch")

    return {
        "ok": len(errors) == 0,
        "rc": rc,
        "rejected_count": rejected_count,
        "total": total,
        "engine": engine,
        "frozen_kernel_sha256_match": sha_ok,
        "errors": errors,
    }


def validate_mirror_golden_payload(rc: int, data: Any, parse_err: str | None) -> dict[str, Any]:
    errors: list[str] = []
    if rc != 0:
        errors.append(f"nonzero_rc:{rc}")
    if parse_err:
        errors.append(parse_err)
    if not isinstance(data, dict):
        errors.append("payload_not_object")
        return {"ok": False, "rc": rc, "errors": errors}

    passed = data.get("passed")
    checked = data.get("checked")
    failed = data.get("failed")
    parity_checked = data.get("wasm_parity_checked")
    parity_passed = data.get("wasm_parity_passed")
    wv = data.get("wasm_verifier")

    if data.get("available") is not True:
        errors.append("golden_available_not_true")
    if failed != 0:
        errors.append(f"expected_failed_0_got:{failed}")
    if not isinstance(passed, int) or isinstance(passed, bool) or passed < 7:
        errors.append(f"expected_passed_ge_7_got:{passed}")
    if not isinstance(wv, dict):
        errors.append("wasm_verifier_missing")
        wv_avail = False
        wv_zero_floats = False
        wv_engine = None
    else:
        wv_avail = wv.get("available") is True
        wv_zero_floats = wv.get("zero_floats") is True
        wv_engine = wv.get("engine")
        if not wv_avail:
            errors.append(f"wasm_verifier_unavailable:{wv.get('reason', 'unknown')}")
        if not wv_zero_floats:
            errors.append("wasm_verifier_zero_floats_not_true")
    if not isinstance(parity_checked, int) or isinstance(parity_checked, bool) or parity_checked < 7:
        errors.append(f"expected_wasm_parity_checked_ge_7_got:{parity_checked}")
    if not isinstance(parity_passed, int) or isinstance(parity_passed, bool) or parity_passed != parity_checked:
        errors.append(f"expected_wasm_parity_passed_eq_checked_got:{parity_passed}/{parity_checked}")

    return {
        "ok": len(errors) == 0,
        "rc": rc,
        "passed": passed,
        "checked": checked,
        "failed": failed,
        "wasm_available": wv_avail,
        "wasm_zero_floats": wv_zero_floats,
        "wasm_engine": wv_engine,
        "wasm_parity_passed": parity_passed,
        "wasm_parity_checked": parity_checked,
        "errors": errors,
    }


def validate_bridge_verify_output(
    ok: bool,
    rc: int,
    tail: str,
    *,
    kind: str,
    min_bridges: int,
) -> dict[str, Any]:
    """Validate output from verify_bridges.py or verify_general_bridges.py."""
    errors: list[str] = []
    if not ok or rc != 0:
        errors.append(f"nonzero_rc:{rc}")
    ledger_ok = "ledger: up to date" in tail
    if not ledger_ok:
        errors.append("missing_ledger_up_to_date_marker")
    if kind == "general":
        m = re.search(r"^OK:\s+(\d+)\s+general bridge\(s\)\s+verified", tail, re.M)
    else:
        m = re.search(r"^OK:\s+(\d+)\s+bridge\(s\)\s+verified", tail, re.M)
    verified_count = int(m.group(1)) if m else 0
    if m is None:
        errors.append("missing_ok_verified_marker")
    elif verified_count < min_bridges:
        errors.append(f"expected_verified_ge_{min_bridges}_got:{verified_count}")
    return {
        "ok": len(errors) == 0,
        "rc": rc,
        "verified_count": verified_count,
        "min_bridges": min_bridges,
        "ledger_up_to_date": ledger_ok,
        "errors": errors,
        "tail": tail,
    }


def validate_xing_parity_payload(
    rc: int,
    data: Any,
    parse_err: str | None,
    *,
    min_total: int = 36,
) -> dict[str, Any]:
    """Validate JSON output from wen/scripts/check_xing_lean_rust_parity.py."""
    errors: list[str] = []
    if rc != 0:
        errors.append(f"nonzero_rc:{rc}")
    if parse_err:
        errors.append(parse_err)
    if not isinstance(data, dict):
        errors.append("payload_not_object")
        return {"ok": False, "rc": rc, "errors": errors}

    schema = data.get("schema")
    total = data.get("total")
    mismatches = data.get("mismatches")
    mismatch_details = data.get("mismatch_details")
    pure_li = data.get("pure_li_referee_agreed")
    non_li = data.get("non_li_referee_refused")
    rejected = data.get("rejected_in_both")

    if schema != "xing-lean-rust-parity-report/v1":
        errors.append(f"unexpected_schema:{schema}")
    if not isinstance(total, int) or isinstance(total, bool) or total < min_total:
        errors.append(f"expected_total_ge_{min_total}_got:{total}")
    if not isinstance(mismatches, int) or isinstance(mismatches, bool) or mismatches != 0:
        errors.append(f"expected_mismatches_0_got:{mismatches}")
    if not isinstance(mismatch_details, list) or len(mismatch_details) != 0:
        errors.append("mismatch_details_not_empty")
    counts = (pure_li, non_li, rejected)
    if all(isinstance(v, int) and not isinstance(v, bool) for v in counts):
        if isinstance(total, int) and not isinstance(total, bool) and sum(counts) != total:
            errors.append(f"bucket_sum_mismatch:{sum(counts)}!={total}")
    else:
        errors.append("parity_bucket_counts_invalid")

    return {
        "ok": len(errors) == 0,
        "rc": rc,
        "schema": schema,
        "total": total,
        "mismatches": mismatches,
        "pure_li_referee_agreed": pure_li,
        "non_li_referee_refused": non_li,
        "rejected_in_both": rejected,
        "errors": errors,
    }


def check_root_entries(
    root: Path,
    *,
    tracked_files: tuple[str, ...] | None = None,
) -> dict[str, Any]:
    actual_fs = {p.name for p in root.iterdir()}
    allowed = REQUIRED_ROOT_ENTRIES | OPTIONAL_ROOT_ENTRIES

    tracked_top: set[str] = set()
    if tracked_files is not None:
        for rel in tracked_files:
            top = rel.split("/", 1)[0]
            if top:
                tracked_top.add(top)
    else:
        cp = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "-C", str(root), "ls-files", "-z"],
            capture_output=True,
            timeout=30,
            check=False,
        )
        if cp.returncode == 0:
            for raw in cp.stdout.split(b"\0"):
                if not raw:
                    continue
                rel = raw.decode("utf-8", errors="ignore")
                top = rel.split("/", 1)[0]
                if top:
                    tracked_top.add(top)

    # Check all git-tracked top-level entries plus all non-dotfile filesystem entries.
    # Untracked local developer dotfiles/dotdirs (e.g. .claude, .DS_Store) are surfaced as info.
    enforced = {name for name in actual_fs if (not name.startswith(".")) or (name in tracked_top)}
    local_untracked_dotfiles = sorted(
        name for name in actual_fs if name.startswith(".") and (name not in allowed) and (name not in tracked_top)
    )
    missing = sorted(REQUIRED_ROOT_ENTRIES - actual_fs)
    unexpected = sorted(enforced - allowed)
    ok = (len(missing) == 0) and (len(unexpected) == 0)
    return {
        "ok": ok,
        "missing": missing,
        "unexpected": unexpected,
        "local_untracked_dotfiles": local_untracked_dotfiles,
        "present_count": len(actual_fs),
    }


def check_gitignore(root: Path) -> dict[str, Any]:
    gi = root / ".gitignore"
    if not gi.is_file():
        return {"ok": False, "missing_rules": list(REQUIRED_GITIGNORE_RULES)}
    lines = {line.strip() for line in gi.read_text(encoding="utf-8").splitlines()}
    missing = [rule for rule in REQUIRED_GITIGNORE_RULES if rule not in lines]
    return {"ok": len(missing) == 0, "missing_rules": missing}


def check_frozen_kernel(root: Path, *, rebuilt_kernel_ok: bool = False) -> dict[str, Any]:
    kp = root / "history" / "wen-legacy-archive-20261226" / "web" / "dist" / "daoli_kernel_wasm.wasm"
    if not kp.is_file():
        return {"ok": False, "error": f"missing archived v1 kernel {kp}"}
    raw = kp.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    wasm_magic = raw.startswith(b"\x00asm")
    if rebuilt_kernel_ok:
        ok = wasm_magic and len(raw) > 1000
    else:
        ok = wasm_magic and (len(raw) == FROZEN_KERNEL_BYTES) and (digest == FROZEN_KERNEL_SHA256)
    return {
        "ok": ok,
        "mode": "rebuilt_ci_wasm" if rebuilt_kernel_ok else "archived_v1_kernel_sha256_exact",
        "wasm_magic": wasm_magic,
        "bytes": len(raw),
        "expected_bytes": FROZEN_KERNEL_BYTES,
        "sha256": digest,
        "expected_sha256": FROZEN_KERNEL_SHA256,
    }


def _is_retired_archive_escape(root: Path, md: Path, resolved: Path) -> bool:
    """Return True if a link in an internal wen/ historical report points to a retired archive path."""
    root_resolved = root.resolve()
    try:
        rel_from_root = resolved.relative_to(root_resolved).as_posix()
    except ValueError:
        return False
    return any(
        rel_from_root == pref.rstrip("/") or rel_from_root.startswith(pref)
        for pref in RETIRED_ARCHIVE_PREFIXES
    )


def check_relative_links(root: Path) -> dict[str, Any]:
    """Verify relative Markdown links.

    - Canonical entry docs (README.md, THEWAY.md, all docs/**/*.md, all mirror/**/*.md,
      wen/web/README.md, wen/LANGUAGE.md): ANY broken relative link is a hard FAIL.
    - Internal historical engineering notes under wen/**/*.md: broken live intra-wen links
      are a hard FAIL; links pointing to retired pre-cutover archive paths (archived under
      git tag archive/v1-final, including retired wen/wen-core/) are surfaced as non-blocking
      advisory telemetry.
    """
    root = root.resolve()
    canonical_targets: list[Path] = []
    internal_wen_targets: list[Path] = []

    for name in (
        "README.md",
        "THEWAY.md",
        "AGENTS.md",
        "empirical/TESTS.md",
        "empirical/TESTS.zh.md",
        "history/README.md",
        "history/RAW-ARCHIVE.md",
        "history/branches/README.md",
    ):
        p = root / name
        if p.is_file():
            canonical_targets.append(p)
    for sub in ("docs", "mirror", "formal"):
        base = root / sub
        if not base.is_dir():
            continue
        for md in sorted(base.rglob("*.md")):
            if ".lake" in md.parts or "target" in md.parts or "node_modules" in md.parts:
                continue
            canonical_targets.append(md)

    # Check curated history descriptor & archaeology docs (exempting raw unpacked payloads & frozen explorations).
    pieces_base = root / "history" / "pieces"
    if pieces_base.is_dir():
        for md in sorted(pieces_base.glob("*/PIECE.md")):
            if md.is_file():
                canonical_targets.append(md)
    arch_base = root / "history" / "archaeology"
    if arch_base.is_dir():
        for md in sorted(arch_base.rglob("*.md")):
            if md.is_file():
                canonical_targets.append(md)

    wen_base = root / "wen"
    if wen_base.is_dir():
        for md in sorted(wen_base.rglob("*.md")):
            if ".lake" in md.parts or "target" in md.parts or "node_modules" in md.parts:
                continue
            rel_posix = md.relative_to(root).as_posix()
            if rel_posix in WEN_CANONICAL_ENTRY_DOCS:
                canonical_targets.append(md)
            else:
                internal_wen_targets.append(md)

    broken: list[dict[str, str]] = []
    advisory_archive_links: list[dict[str, str]] = []
    links_checked = 0
    resolve_cache: dict[tuple[Path, str], tuple[Path, bool, bool]] = {}

    def scan_file(md: Path, *, allow_retired_escape: bool) -> None:
        nonlocal links_checked
        text = md.read_text(encoding="utf-8", errors="replace")
        md_parent = md.parent
        md_rel: str | None = None
        in_fence = False
        for lineno, line in enumerate(text.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("```"):
                in_fence = not in_fence
                continue
            if in_fence:
                continue
            for m in MD_LINK_RE.finditer(line):
                raw_target = m.group(1).strip()
                if (
                    not raw_target
                    or raw_target.startswith(("#", "http://", "https://", "mailto:"))
                ):
                    continue
                path_part = raw_target.split("#", 1)[0].split("?", 1)[0]
                if path_part.startswith(("file:./", "file:../")):
                    path_part = path_part[5:]
                if not path_part:
                    continue
                links_checked += 1
                cache_key = (md_parent, path_part)
                cached = resolve_cache.get(cache_key)
                if cached is None:
                    resolved = (md_parent / path_part).resolve()
                    escapes_repo = False
                    try:
                        resolved.relative_to(root)
                    except ValueError:
                        escapes_repo = True
                    exists = (not escapes_repo) and resolved.exists()
                    cached = (resolved, escapes_repo, exists)
                    resolve_cache[cache_key] = cached
                resolved, escapes_repo, exists = cached
                if escapes_repo or not exists:
                    if md_rel is None:
                        md_rel = md.relative_to(root).as_posix()
                    item = {
                        "file": md_rel,
                        "line": str(lineno),
                        "target": raw_target,
                    }
                    if (
                        not escapes_repo
                        and allow_retired_escape
                        and _is_retired_archive_escape(root, md, resolved)
                    ):
                        advisory_archive_links.append(item)
                    else:
                        broken.append(item)

    for md in canonical_targets:
        scan_file(md, allow_retired_escape=False)
    for md in internal_wen_targets:
        scan_file(md, allow_retired_escape=True)

    return {
        "ok": len(broken) == 0,
        "canonical_files_checked": len(canonical_targets),
        "internal_wen_files_checked": len(internal_wen_targets),
        "links_checked": links_checked,
        "broken_count": len(broken),
        "broken": broken,
        "advisory_archive_links_count": len(advisory_archive_links),
        "advisory_archive_links": advisory_archive_links[:20],
    }


def check_banned_codenames(root: Path) -> dict[str, Any]:
    findings: list[dict[str, str]] = []
    checked = 0
    for rel in CODENAME_CHECK_FILES:
        p = root / rel
        if not p.is_file():
            continue
        checked += 1
        for lineno, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            for m in BANNED_CODENAME_RE.finditer(line):
                findings.append(
                    {"file": rel, "line": str(lineno), "token": m.group(0)}
                )
    return {
        "ok": len(findings) == 0,
        "files_checked": checked,
        "finding_count": len(findings),
        "findings": findings[:30],
    }


def check_secrets(
    root: Path,
    *,
    tracked_files: tuple[str, ...] | None = None,
) -> dict[str, Any]:
    root = root.resolve()
    root_str = str(root)
    rel_set: set[str] = set()
    if tracked_files is not None:
        rel_set.update(tracked_files)
    else:
        cp = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "-C", root_str, "ls-files", "-z"],
            capture_output=True,
            timeout=30,
            check=False,
        )
        if cp.returncode == 0:
            for s in cp.stdout.split(b"\0"):
                if s:
                    rel_set.add(s.decode("utf-8", errors="ignore"))
        else:
            for dirpath, dirnames, filenames in os.walk(root_str):
                dirnames[:] = sorted(d for d in dirnames if d not in WALK_SKIP_DIRS)
                rel_dir = os.path.relpath(dirpath, root_str)
                prefix = "" if rel_dir == "." else rel_dir.replace(os.sep, "/") + "/"
                for fn in filenames:
                    rel_set.add(prefix + fn)

    # Always include all files under history/ and docs/LOOP.md even before git add.
    # Reject ALL file and directory symlinks under history/ (never silently skip).
    symlinks: list[str] = []
    symlinks_set: set[str] = set()
    hist_path = os.path.join(root_str, "history")
    if os.path.islink(hist_path):
        symlinks.append("history")
        symlinks_set.add("history")
    elif os.path.isdir(hist_path):
        for dirpath, dirnames, filenames in os.walk(hist_path, followlinks=False):
            rel_dir = os.path.relpath(dirpath, root_str).replace(os.sep, "/")
            kept_dirs: list[str] = []
            for d in sorted(dirnames):
                dp = os.path.join(dirpath, d)
                if os.path.islink(dp):
                    sym_rel = f"{rel_dir}/{d}/"
                    symlinks.append(sym_rel)
                    symlinks_set.add(sym_rel)
                    continue
                if d not in WALK_SKIP_DIRS:
                    kept_dirs.append(d)
            dirnames[:] = kept_dirs
            prefix = rel_dir + "/"
            for fn in sorted(filenames):
                fp = os.path.join(dirpath, fn)
                rel = prefix + fn
                if os.path.islink(fp):
                    symlinks.append(rel)
                    symlinks_set.add(rel)
                    continue
                rel_set.add(rel)
    loop_path = os.path.join(root_str, "docs", "LOOP.md")
    if os.path.isfile(loop_path) and not os.path.islink(loop_path):
        rel_set.add("docs/LOOP.md")

    hits: list[dict[str, str]] = []
    scanned = 0
    for rel in sorted(rel_set):
        full = os.path.join(root_str, rel)
        try:
            st = os.lstat(full)
        except OSError:
            continue
        mode = st.st_mode
        if stat.S_ISLNK(mode):
            if rel not in symlinks_set:
                symlinks.append(rel)
                symlinks_set.add(rel)
            continue
        if not stat.S_ISREG(mode):
            continue
        if os.path.splitext(rel)[1].lower() in _SECRET_SKIP_EXTS:
            continue
        if os.path.basename(rel) == "cutover_verify.py":
            continue
        try:
            with open(full, "rb") as fh:
                raw = fh.read()
        except OSError:
            continue
        if b"\x00" in raw[:4096]:
            continue
        scanned += 1
        txt = raw.decode("utf-8", errors="ignore")
        for kind, pat, needles in _SECRET_PATTERN_SPECS:
            if any(needle in txt for needle in needles):
                for m in pat.finditer(txt):
                    digest = hashlib.sha256(m.group(0).encode("utf-8")).hexdigest()[:16]
                    hits.append({"file": rel, "kind": kind, "sha256_prefix": digest})
    return {
        "ok": (len(hits) == 0) and (len(symlinks) == 0),
        "files_scanned": scanned,
        "finding_count": len(hits),
        "findings": hits[:20],
        "history_symlinks": symlinks[:20],
    }


def check_lean_location_firewall(root: Path) -> dict[str, Any]:
    """Enforce Lean file placement by exact set subtraction and freeze history/explorations/."""
    root = root.resolve()
    errors: list[str] = []

    manifest_path = root / "history" / "pieces" / "MANIFEST.json"
    manifest_lean_paths: set[str] = set()
    if manifest_path.is_file():
        try:
            mdata = json.loads(manifest_path.read_text(encoding="utf-8"))
            for entry in mdata.get("files", []):
                if isinstance(entry, dict) and isinstance(entry.get("path"), str):
                    ep = entry["path"]
                    if ep.endswith(".lean"):
                        manifest_lean_paths.add(ep)
        except (OSError, ValueError) as exc:
            errors.append(f"unreadable history/pieces/MANIFEST.json: {exc}")
    else:
        errors.append("missing history/pieces/MANIFEST.json")

    branch_manifest_path = root / "history" / "branches" / "MANIFEST.json"
    branch_manifest_lean_paths: set[str] = set()
    if branch_manifest_path.is_file():
        try:
            bmdata = json.loads(branch_manifest_path.read_text(encoding="utf-8"))
            for entry in bmdata.get("files", []):
                if isinstance(entry, dict) and isinstance(entry.get("path"), str):
                    ep = entry["path"]
                    if ep.endswith(".lean"):
                        branch_manifest_lean_paths.add(ep)
        except (OSError, ValueError) as exc:
            errors.append(f"unreadable history/branches/MANIFEST.json: {exc}")
    else:
        errors.append("missing history/branches/MANIFEST.json")

    inv_path = root / "history" / "explorations" / "INVENTORY.json"
    frozen_expl_paths: set[str] = set()
    frozen_root_prefix = "history/explorations/direction-review-20261216/"
    if inv_path.is_file():
        try:
            idata = json.loads(inv_path.read_text(encoding="utf-8"))
            fr = idata.get("frozen_root")
            if isinstance(fr, str) and fr.strip():
                frozen_root_prefix = fr.strip().rstrip("/") + "/"
            for fp in idata.get("files", []):
                if isinstance(fp, str):
                    frozen_expl_paths.add(fp)
        except (OSError, ValueError) as exc:
            errors.append(f"unreadable history/explorations/INVENTORY.json: {exc}")
    else:
        errors.append("missing history/explorations/INVENTORY.json")

    disallowed_lean: list[str] = []
    frozen_additions: list[str] = []
    lean_total = 0
    grandfathered_present = 0
    design_archive_present = 0
    manifest_present = 0
    branch_manifest_present = 0
    frozen_lean_present = 0

    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in WALK_SKIP_DIRS)
        for fn in filenames:
            rel = (Path(dirpath) / fn).relative_to(root).as_posix()
            # Reject ANY addition across ALL extensions under history/explorations/ (except INVENTORY.json itself).
            if rel.startswith("history/explorations/") and rel != "history/explorations/INVENTORY.json":
                if rel not in frozen_expl_paths:
                    frozen_additions.append(rel)
            if not fn.endswith(".lean"):
                continue
            lean_total += 1
            if rel.startswith(ALLOWED_LIVE_LEAN_PREFIXES):
                continue
            if rel in GRANDFATHERED_LEAN_PATHS:
                grandfathered_present += 1
                continue
            if rel in ARCHIVED_DESIGN_LEAN_PATHS:
                design_archive_present += 1
                continue
            if rel in ARCHIVED_EXPERIMENTAL_WASM_LEAN_PATHS:
                continue
            if rel in manifest_lean_paths:
                manifest_present += 1
                continue
            if rel in branch_manifest_lean_paths:
                branch_manifest_present += 1
                continue
            if rel in frozen_expl_paths and rel.startswith(frozen_root_prefix):
                frozen_lean_present += 1
                continue
            disallowed_lean.append(rel)

    ok = (len(errors) == 0) and (len(disallowed_lean) == 0) and (len(frozen_additions) == 0)
    return {
        "ok": ok,
        "lean_files_scanned": lean_total,
        "grandfathered_present": grandfathered_present,
        "grandfathered_allowlist_size": len(GRANDFATHERED_LEAN_PATHS),
        "design_archive_lean": design_archive_present,
        "history_pieces_manifest_lean": manifest_present,
        "history_branches_manifest_lean": branch_manifest_present,
        "frozen_explorations_lean": frozen_lean_present,
        "disallowed_lean_count": len(disallowed_lean),
        "disallowed_lean": disallowed_lean[:30],
        "frozen_exploration_additions_count": len(frozen_additions),
        "frozen_exploration_additions": frozen_additions[:30],
        "errors": errors,
    }


def _iter_markdown_links(md_path: Path) -> list[tuple[int, str]]:
    """Yield (lineno, raw_target) for all non-fenced relative Markdown links."""
    found: list[tuple[int, str]] = []
    text = md_path.read_text(encoding="utf-8", errors="replace")
    in_fence = False
    for lineno, line in enumerate(text.splitlines(), 1):
        if line.strip().startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        for m in MD_LINK_RE.finditer(line):
            raw_target = m.group(1).strip()
            if not raw_target or raw_target.startswith(("#", "http://", "https://", "mailto:")):
                continue
            found.append((lineno, raw_target))
    return found


def check_front_door_isolation(root: Path) -> dict[str, Any]:
    """Forbid front-door files (README.md, docs/README.md, THEWAY.md) from linking directly into history/explorations/."""
    root = root.resolve()
    violations: list[dict[str, str]] = []
    checked = 0
    for rel in FRONT_DOOR_ISOLATION_FILES:
        md = root / rel
        if not md.is_file():
            continue
        checked += 1
        for lineno, raw_target in _iter_markdown_links(md):
            path_part = raw_target.split("#", 1)[0].split("?", 1)[0]
            if path_part.startswith(("file:./", "file:../")):
                path_part = path_part[5:]
            if not path_part:
                continue
            resolved = (md.parent / path_part).resolve()
            try:
                norm_rel = resolved.relative_to(root).as_posix()
            except ValueError:
                continue
            for pref in FRONT_DOOR_FORBIDDEN_PREFIXES:
                if norm_rel == pref.rstrip("/") or norm_rel.startswith(pref):
                    violations.append(
                        {
                            "file": rel,
                            "line": str(lineno),
                            "target": raw_target,
                            "resolved": norm_rel,
                        }
                    )
                    break
    return {
        "ok": len(violations) == 0,
        "files_checked": checked,
        "violation_count": len(violations),
        "violations": violations[:20],
    }


def _strip_outer_md_token(text: str) -> str:
    """Strip ONLY outer paired Markdown emphasis/code wrappers (never internal underscores)."""
    s = text.strip()
    while True:
        changed = False
        for marker in ("**", "__", "`", "*", "_"):
            if len(s) >= 2 * len(marker) and s.startswith(marker) and s.endswith(marker):
                s = s[len(marker) : -len(marker)].strip()
                changed = True
                break
        if not changed:
            break
    return s


def _norm_md_cell(cell: str) -> str:
    """Normalize outer Markdown decoration on a table cell without stripping internal underscores."""
    s = _strip_outer_md_token(cell)
    m = re.match(r"^([^\s(]+(?:\s+[^\s(]+)*?)\s+([*`_]*\([^()]+\)[*`_]*)$", s)
    if m:
        head = _strip_outer_md_token(m.group(1))
        tail = _strip_outer_md_token(m.group(2))
        if tail.startswith("(") and tail.endswith(")"):
            inner_tokens = [_strip_outer_md_token(tok) for tok in tail[1:-1].split()]
            tail = "(" + " ".join(inner_tokens) + ")"
        s = f"{head} {tail}"
    return s.strip().lower()


def _parse_loop_table_consistency(loop_text: str) -> tuple[int, list[dict[str, str]], list[str]]:
    """Parse ALL rows in `## Active Alignment Loop` of docs/LOOP.md without blank-line truncation.

    Enforces:
      - Parses ALL pipe-containing rows inside `## Active Alignment Loop` (including rows without
        a leading/trailing `|`, so pipe-less rendered rows cannot bypass validation).
      - Exact 10 distinct expected headers in exact positional order (`Row`,
        `Alignment Question / Claim`, `Evidential`, `Formal`, `Empirical`, `Runnable`,
        `Fidelity`, `Outcome`, `Overall`, `Anchors`).
      - Exact unique sequential row set L1..LN (10 <= N <= 15).
      - Outer-only Markdown normalization (rejects internal underscores like `p_ass`).
      - Valid `Evidential` (`evidential` / `non-evidential`).
      - Valid 4 audit leg tokens (`pass` / `contested` / `open` / `n/a` before any parenthetical note).
      - Valid `Outcome` token (`proved` / `supported` / `defeated` / `mixed` / `undecided` / `archived`).
      - Valid `Overall` (`closed` / `partial` / `open` before any parenthetical note).
      - No `closed` row has any `contested` or `open` verification leg.
      - No `defeated` `Outcome` row has `Overall` claiming `proved` or `supported`.
    """
    errors: list[str] = []
    violations: list[dict[str, str]] = []
    seen_rows: dict[str, int] = {}

    col_map: dict[str, int] | None = None
    seen_separator = False
    found_active_section = False
    in_active_section = False
    expected_exact_headers: dict[int, str] = {
        0: "row",
        1: "alignment question / claim",
        2: "evidential",
        3: "formal",
        4: "empirical",
        5: "runnable",
        6: "fidelity",
        7: "outcome",
        8: "overall",
    }
    leg_names = (("Formal", "formal"), ("Empirical", "empirical"), ("Runnable", "runnable"), ("Fidelity", "fidelity"))
    valid_evidential = frozenset({"evidential", "non-evidential"})
    leg_token_re = re.compile(r"^(pass|contested|open|n/a)(?:\s*\([^()]+\))?$")
    outcome_token_re = re.compile(r"^(proved|supported|defeated|mixed|undecided|archived)(?:\s*\([^()]+\))?$")
    overall_token_re = re.compile(r"^(closed|partial|open)(?:\s*\([^()]+\))?$")
    in_fence = False

    for lineno, raw_line in enumerate(loop_text.splitlines(), 1):
        stripped = raw_line.strip()
        if stripped.startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue

        if stripped.startswith("## "):
            if re.match(r"^##\s+Active Alignment Loop\b", stripped):
                found_active_section = True
                in_active_section = True
            elif in_active_section:
                in_active_section = False
            continue

        if not in_active_section:
            continue
        if not stripped or re.fullmatch(r"-{3,}", stripped):
            # Never break on blank lines or horizontal rules inside `## Active Alignment Loop`.
            continue
        if "|" not in stripped:
            continue

        body = stripped
        if body.startswith("|"):
            body = body[1:]
        if body.endswith("|"):
            body = body[:-1]
        cells = [c.strip() for c in body.split("|")]

        if col_map is None:
            norm_headers = [_norm_md_cell(c) for c in cells]
            if len(cells) != EXPECTED_LOOP_COLUMNS:
                errors.append(
                    f"docs/LOOP.md line {lineno}: header has {len(cells)} columns, expected {EXPECTED_LOOP_COLUMNS}"
                )
                continue
            if len(set(norm_headers)) != EXPECTED_LOOP_COLUMNS:
                errors.append(
                    f"docs/LOOP.md line {lineno}: header contains duplicate column names: {norm_headers}"
                )
                continue
            hdr_mismatch = [
                f"col[{idx}]={norm_headers[idx]!r}!=expected {exp!r}"
                for idx, exp in expected_exact_headers.items()
                if norm_headers[idx] != exp
            ]
            if not norm_headers[9].startswith("anchors"):
                hdr_mismatch.append(f"col[9]={norm_headers[9]!r} does not start with 'anchors'")
            if hdr_mismatch:
                errors.append(f"docs/LOOP.md line {lineno}: invalid table headers ({'; '.join(hdr_mismatch)})")
                continue
            col_map = {
                "row": 0,
                "evidential": 2,
                "formal": 3,
                "empirical": 4,
                "runnable": 5,
                "fidelity": 6,
                "outcome": 7,
                "overall": 8,
            }
            continue

        # Markdown separator row (|---|---|... or ---|---|...)
        if not seen_separator and all(re.fullmatch(r":?-{3,}:?", c.replace(" ", "")) for c in cells):
            if len(cells) != EXPECTED_LOOP_COLUMNS:
                errors.append(
                    f"docs/LOOP.md line {lineno}: separator row has {len(cells)} columns, expected {EXPECTED_LOOP_COLUMNS}"
                )
            seen_separator = True
            continue

        if len(cells) != EXPECTED_LOOP_COLUMNS:
            errors.append(
                f"docs/LOOP.md line {lineno}: table row has {len(cells)} columns, expected {EXPECTED_LOOP_COLUMNS}"
            )
            continue

        row_raw = cells[col_map["row"]]
        row_norm = _norm_md_cell(row_raw)
        m_row = re.match(r"^(l\d+)(?:\s*\([^()]+\))?$", row_norm)
        if not m_row:
            errors.append(f"docs/LOOP.md line {lineno}: invalid Row identifier {row_raw!r}")
            continue

        row_id = m_row.group(1).upper()
        if row_id in seen_rows:
            errors.append(
                f"docs/LOOP.md line {lineno}: duplicate row {row_id} (first seen at line {seen_rows[row_id]})"
            )
            continue
        seen_rows[row_id] = lineno

        evid_raw = cells[col_map["evidential"]]
        evid_norm = _norm_md_cell(evid_raw)
        if evid_norm not in valid_evidential:
            errors.append(
                f"docs/LOOP.md line {lineno} ({row_id}): invalid Evidential value {evid_raw!r} "
                "(expected 'evidential' or 'non-evidential')"
            )

        outcome_raw = cells[col_map["outcome"]]
        outcome_norm = _norm_md_cell(outcome_raw)
        m_outcome = outcome_token_re.match(outcome_norm)
        outcome_primary = ""
        if m_outcome is None:
            errors.append(
                f"docs/LOOP.md line {lineno} ({row_id}): invalid Outcome token {outcome_raw!r} "
                "(expected proved/supported/defeated/mixed/undecided/archived)"
            )
        else:
            outcome_primary = m_outcome.group(1)

        overall_raw = cells[col_map["overall"]]
        overall_norm = _norm_md_cell(overall_raw)
        m_overall = overall_token_re.match(overall_norm)
        if m_overall is None:
            errors.append(
                f"docs/LOOP.md line {lineno} ({row_id}): invalid Overall status {overall_raw!r} "
                "(expected closed/partial/open)"
            )
            is_closed = False
        else:
            is_closed = m_overall.group(1) == "closed"

        if outcome_primary == "defeated" and re.search(r"\b(?:proved|supported)\b", overall_norm):
            violations.append(
                {
                    "row": row_id,
                    "line": str(lineno),
                    "overall": overall_raw,
                    "leg": "Outcome",
                    "leg_value": outcome_raw,
                }
            )
            errors.append(
                f"docs/LOOP.md line {lineno} ({row_id}): Outcome is defeated ({outcome_raw}) "
                f"while Overall claims {overall_raw}"
            )

        for display_leg, key_leg in leg_names:
            leg_raw = cells[col_map[key_leg]]
            leg_norm = _norm_md_cell(leg_raw)
            m_leg = leg_token_re.match(leg_norm)
            if m_leg is None:
                errors.append(
                    f"docs/LOOP.md line {lineno} ({row_id}): invalid {display_leg} leg token {leg_raw!r} "
                    "(expected pass/contested/open/n/a)"
                )
                continue
            leg_tok = m_leg.group(1)
            if is_closed and leg_tok in ("contested", "open"):
                violations.append(
                    {
                        "row": row_id,
                        "line": str(lineno),
                        "overall": overall_raw,
                        "leg": display_leg,
                        "leg_value": leg_raw,
                    }
                )
                errors.append(
                    f"docs/LOOP.md line {lineno} ({row_id}): Overall marks closed ({overall_raw}) "
                    f"while {display_leg} leg is {leg_raw}"
                )

    if not found_active_section:
        errors.append("docs/LOOP.md missing '## Active Alignment Loop' section")
    elif col_map is None:
        errors.append(
            f"docs/LOOP.md missing {EXPECTED_LOOP_COLUMNS}-column verification table header "
            "in '## Active Alignment Loop'"
        )
    else:
        if not seen_separator:
            errors.append("docs/LOOP.md missing Markdown separator row in '## Active Alignment Loop' table")
        seen_set = set(seen_rows)
        row_count = len(seen_rows)
        if row_count < MIN_LOOP_ROWS or row_count > MAX_LOOP_ROWS:
            errors.append(
                f"docs/LOOP.md row count={row_count} outside allowed range [{MIN_LOOP_ROWS}, {MAX_LOOP_ROWS}]"
            )
        target_n = max(MIN_LOOP_ROWS, min(row_count, MAX_LOOP_ROWS))
        expected_seq_list = [f"L{i}" for i in range(1, target_n + 1)]
        expected_seq_set = set(expected_seq_list)
        missing_rows = sorted(expected_seq_set - seen_set, key=lambda r: int(r[1:]))
        extra_rows = sorted(seen_set - expected_seq_set, key=lambda r: int(r[1:]))
        if missing_rows:
            errors.append(f"docs/LOOP.md missing required sequential loop row(s): {missing_rows}")
        if extra_rows:
            errors.append(f"docs/LOOP.md has unexpected loop row(s): {extra_rows}")
        if not missing_rows and not extra_rows and list(seen_rows.keys()) != expected_seq_list:
            errors.append(
                f"docs/LOOP.md rows are not in sequential order L1..L{target_n}: {list(seen_rows.keys())}"
            )

    return len(seen_rows), violations, errors


def check_loop_ledger(root: Path) -> dict[str, Any]:
    """Verify docs/LOOP.md exists, is non-empty, linked from both READMEs, has valid relative links,
    and satisfies 4-leg self-consistency across its sequential L1..LN table (10 <= N <= 15)."""
    root = root.resolve()
    loop_path = root / "docs" / "LOOP.md"
    errors: list[str] = []
    links_checked = 0
    broken: list[dict[str, str]] = []

    if not loop_path.is_file():
        return {"ok": False, "errors": ["missing docs/LOOP.md"]}
    loop_text = loop_path.read_text(encoding="utf-8", errors="replace").strip()
    if not loop_text:
        errors.append("docs/LOOP.md is empty")

    linked_from: dict[str, bool] = {}
    for entry_rel in ("README.md", "docs/README.md"):
        entry_path = root / entry_rel
        found_link = False
        if entry_path.is_file():
            for _ln, raw_target in _iter_markdown_links(entry_path):
                path_part = raw_target.split("#", 1)[0].split("?", 1)[0]
                if not path_part:
                    continue
                resolved = (entry_path.parent / path_part).resolve()
                if resolved == loop_path.resolve():
                    found_link = True
                    break
        linked_from[entry_rel] = found_link
        if not found_link:
            errors.append(f"{entry_rel} does not link to docs/LOOP.md")

    for lineno, raw_target in _iter_markdown_links(loop_path):
        path_part = raw_target.split("#", 1)[0].split("?", 1)[0]
        if not path_part:
            continue
        links_checked += 1
        resolved = (loop_path.parent / path_part).resolve()
        escapes = False
        try:
            resolved.relative_to(root)
        except ValueError:
            escapes = True
        if escapes or not resolved.exists():
            broken.append({"line": str(lineno), "target": raw_target})

    if broken:
        errors.append(f"docs/LOOP.md has {len(broken)} broken relative link(s)")

    rows_parsed, violations, table_errors = _parse_loop_table_consistency(loop_text)
    errors.extend(table_errors)
    propagation_errors = _check_loop_erratum_propagation(root, loop_text)
    errors.extend(propagation_errors)
    answers_rows_parsed, answers_errors = _check_loop_answers_consistency(loop_text)
    errors.extend(answers_errors)

    return {
        "ok": len(errors) == 0,
        "bytes": len(loop_text.encode("utf-8")),
        "linked_from": linked_from,
        "links_checked": links_checked,
        "broken": broken[:20],
        "rows_parsed": rows_parsed,
        "answers_rows_parsed": answers_rows_parsed,
        "consistency_violations_count": len(violations),
        "consistency_violations": violations[:20],
        "propagation_errors": propagation_errors[:20],
        "answers_errors": answers_errors[:20],
        "errors": errors,
    }


LOOP_QUALIFICATION_RE: re.Pattern[str] = re.compile(
    r"\b(?:quarantined|defeated|erratum|falsified|narrowed|retracted)\b",
    re.IGNORECASE,
)
LOOP_DEFEATED_REPORT_RE: re.Pattern[str] = re.compile(
    r"(?:verdict|headline|scoreboard|overall|status|kill rule)[^\n]{0,120}\bDEFEATED\b",
    re.IGNORECASE,
)
LOOP_MD_LINK_RE: re.Pattern[str] = re.compile(r"\[[^\]]*\]\(([^)#?]+)(?:[?#][^)]*)?\)")
LOOP_ANSWERS_DEFEATED_ACK_RE: re.Pattern[str] = re.compile(
    r"\b(?:defeated|withdrawn|retracted)\b|\bnot\s+supported\b",
    re.IGNORECASE,
)


def _check_loop_answers_consistency(loop_text: str) -> tuple[int, list[str]]:
    """Verify the human-readable `## Answers` table in docs/LOOP.md stays aligned
    with `## Active Alignment Loop` (identical ordered row set L1..LN and consistent
    acknowledgement of defeated outcomes)."""
    errors: list[str] = []
    active_order: list[str] = []
    active_outcomes: dict[str, str] = {}
    answers_order: list[str] = []
    answers_cells: dict[str, tuple[int, str]] = {}

    found_answers = False
    in_answers = False
    in_active = False
    in_fence = False
    answers_seen_header = False
    active_seen_header = False

    for lineno, raw_line in enumerate(loop_text.splitlines(), 1):
        stripped = raw_line.strip()
        if stripped.startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        if stripped.startswith("## "):
            in_active = bool(re.match(r"^##\s+Active Alignment Loop\b", stripped))
            if re.match(r"^##\s+Answers\b", stripped):
                found_answers = True
                in_answers = True
                answers_seen_header = False
            else:
                in_answers = False
            active_seen_header = False
            continue
        if "|" not in stripped:
            continue
        body = stripped
        if body.startswith("|"):
            body = body[1:]
        if body.endswith("|"):
            body = body[:-1]
        cells = [c.strip() for c in body.split("|")]
        if all(re.fullmatch(r":?-{3,}:?", c.replace(" ", "")) for c in cells):
            continue

        if in_answers:
            if not answers_seen_header:
                answers_seen_header = True
                continue
            if len(cells) < 3:
                errors.append(f"docs/LOOP.md line {lineno}: '## Answers' row has {len(cells)} columns, expected >= 3")
                continue
            row_label = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", cells[0])
            row_norm = _norm_md_cell(row_label)
            m_row = re.match(r"^(l\d+)(?:\s*\([^()]+\))?$", row_norm)
            if not m_row:
                errors.append(f"docs/LOOP.md line {lineno}: invalid '## Answers' row id {cells[0]!r}")
                continue
            row_id = m_row.group(1).upper()
            if row_id in answers_cells:
                errors.append(
                    f"docs/LOOP.md line {lineno}: duplicate '## Answers' row {row_id} "
                    f"(first seen at line {answers_cells[row_id][0]})"
                )
                continue
            answers_order.append(row_id)
            answers_cells[row_id] = (lineno, cells[2])
        elif in_active:
            if len(cells) != EXPECTED_LOOP_COLUMNS:
                continue
            if not active_seen_header:
                active_seen_header = True
                continue
            row_norm = _norm_md_cell(cells[0])
            m_row = re.match(r"^(l\d+)(?:\s*\([^()]+\))?$", row_norm)
            if not m_row:
                continue
            row_id = m_row.group(1).upper()
            if row_id not in active_outcomes:
                active_order.append(row_id)
                active_outcomes[row_id] = _norm_md_cell(cells[7])

    if not found_answers:
        errors.append("docs/LOOP.md missing '## Answers' section")
        return 0, errors

    if not answers_order:
        errors.append("docs/LOOP.md '## Answers' table has no rows")
        return 0, errors

    missing_in_answers = [r for r in active_order if r not in answers_cells]
    extra_in_answers = [r for r in answers_order if r not in active_outcomes]
    if missing_in_answers:
        errors.append(f"docs/LOOP.md '## Answers' missing row(s) present in Active Alignment Loop: {missing_in_answers}")
    if extra_in_answers:
        errors.append(f"docs/LOOP.md '## Answers' has extra row(s) absent from Active Alignment Loop: {extra_in_answers}")
    if not missing_in_answers and not extra_in_answers and answers_order != active_order:
        errors.append(
            f"docs/LOOP.md '## Answers' row order {answers_order} does not match Active Alignment Loop {active_order}"
        )

    for row_id in active_order:
        if row_id not in answers_cells:
            continue
        ans_line, ans_raw = answers_cells[row_id]
        ans_norm = _norm_md_cell(re.sub(r"\]\([^)]+\)", "]", ans_raw))
        outcome_norm = active_outcomes[row_id]
        m_primary = re.match(r"^(proved|supported|defeated|mixed|undecided|archived)\b", outcome_norm)
        outcome_primary = m_primary.group(1) if m_primary else ""
        if outcome_primary == "defeated" or re.search(r"\bdefeated\b", outcome_norm):
            if not LOOP_ANSWERS_DEFEATED_ACK_RE.search(ans_norm):
                errors.append(
                    f"docs/LOOP.md line {ans_line} ({row_id}): Active Alignment Loop Outcome is {outcome_norm!r} "
                    f"but '## Answers' Answer cell ({ans_raw!r}) does not mention defeated/withdrawn/retracted/not supported"
                )
        if outcome_primary == "defeated" and re.search(r"(?<!not\s)\b(?:proved|supported)\b", ans_norm):
            errors.append(
                f"docs/LOOP.md line {ans_line} ({row_id}): Active Alignment Loop Outcome is defeated ({outcome_norm!r}) "
                f"but '## Answers' Answer cell ({ans_raw!r}) claims proved/supported"
            )

    return len(answers_order), errors


def _load_quarantined_lean_paths(root: Path) -> set[str]:
    layers_path = root / "formal" / "layers.toml"
    if not layers_path.is_file():
        return set()
    try:
        with layers_path.open("rb") as f:
            data = tomllib.load(f)
    except (OSError, ValueError):
        return set()
    mods = data.get("policy", {}).get("quarantined_modules", [])
    if not isinstance(mods, list):
        return set()
    return {
        "formal/" + str(m).replace(".", "/") + ".lean"
        for m in mods
        if isinstance(m, str) and m.strip()
    }


def _check_loop_erratum_propagation(root: Path, loop_text: str) -> list[str]:
    """Ensure every docs/LOOP.md row linking to a quarantined module, ERRATUM.md,
    or DEFEATED RESULTS report carries an explicit honest qualification."""
    errors: list[str] = []
    quarantined_paths = _load_quarantined_lean_paths(root)
    loop_dir = (root / "docs").resolve()
    in_active = False
    in_fence = False
    seen_header = False

    for lineno, raw_line in enumerate(loop_text.splitlines(), 1):
        stripped = raw_line.strip()
        if stripped.startswith("```"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        if stripped.startswith("## "):
            in_active = bool(re.match(r"^##\s+Active Alignment Loop\b", stripped))
            seen_header = False
            continue
        if not in_active or "|" not in stripped:
            continue
        body = stripped.strip("|")
        cells = [c.strip() for c in body.split("|")]
        if len(cells) != EXPECTED_LOOP_COLUMNS:
            continue
        if not seen_header:
            seen_header = True
            continue
        if all(re.fullmatch(r":?-{3,}:?", c.replace(" ", "")) for c in cells):
            continue
        m_row = re.match(r"^(l\d+)(?:\s*\([^()]+\))?$", _norm_md_cell(cells[0]))
        if not m_row:
            continue
        row_id = m_row.group(1).upper()

        triggers: list[str] = []
        for target in LOOP_MD_LINK_RE.findall(raw_line):
            resolved = (loop_dir / target).resolve()
            try:
                rel = resolved.relative_to(root).as_posix()
            except ValueError:
                continue
            if not resolved.is_file():
                continue
            if rel in quarantined_paths:
                triggers.append(f"quarantined:{rel}")
            elif resolved.name.lower().startswith("erratum") and resolved.suffix.lower() == ".md":
                triggers.append(f"erratum:{rel}")
            elif resolved.name.startswith("RESULTS") and resolved.suffix.lower() == ".md":
                txt = resolved.read_text(encoding="utf-8", errors="replace")
                if LOOP_DEFEATED_REPORT_RE.search(txt):
                    triggers.append(f"defeated:{rel}")

        if triggers:
            visible = re.sub(r"\]\([^)]+\)", "]", f"{cells[7]} {cells[9]}")
            if not LOOP_QUALIFICATION_RE.search(visible):
                errors.append(
                    f"docs/LOOP.md line {lineno} ({row_id}): links to {triggers} "
                    "without an explicit qualification in Outcome/Anchors "
                    "(quarantined/defeated/erratum/falsified/narrowed/retracted)"
                )
    return errors


VALID_RED_CARD_STATUSES: frozenset[str] = frozenset({"standing", "narrowed", "resolved"})
EXPECTED_RED_CARD_IDS: frozenset[str] = frozenset(f"DE-{i:02d}" for i in range(1, 48))
RED_CARD_ID_PATTERN: re.Pattern[str] = re.compile(r"^DE-(?:0[1-9]|[1-9]\d+)$", re.ASCII)
RED_LINE_ID_PATTERN: re.Pattern[str] = re.compile(r"^RL-(?:0[1-9]|[1-9]\d+)$", re.ASCII)
IMMUTABLE_COMMIT_HEX_RE: re.Pattern[str] = re.compile(r"^[0-9a-f]{10,40}$", re.ASCII)
FROZEN_LEDGER_PREFIX_LINES: int = 184
FROZEN_LEDGER_PREFIX_SHA256: str = "c0c48f4ea7aa9f2876ec1d0eead6cf49e1f86c5ed2bb9adda3dec0f1c0aa64ec"
DEAD_ENDS_ORIGINAL_FIELDS: tuple[str, ...] = (
    "id",
    "title",
    "era",
    "date",
    "domain",
    "kind",
    "grade",
    "action",
    "location",
    "metrics",
    "what_it_did",
    "value_verdict",
    "lenses",
    "evidence",
)
DEAD_ENDS_STATUS_FIELDS: tuple[str, ...] = (
    "status",
    "status_detail",
    "resolved_by",
    "status_note",
    "status_as_of",
)
KNOWN_ARCHETYPE_KEYS: frozenset[str] = frozenset(
    {
        "baked_in_premises_and_vacuity",
        "toy_model_and_meta_guojiajia_loops",
        "synthetic_overiteration_and_metric_drift",
        "real_world_empirical_defeats",
        "engineering_hollowness_and_packaging_inflation",
        "cutover_and_governance_pathologies",
    }
)
RUNTIME_DE30_SCAN_TARGETS: tuple[str, ...] = (
    "mirror/guards",
    "mirror/mcp_server.py",
    "mirror/tools",
    "mirror/thermometer",
    "mirror/wen",
    "mirror/legacy",
    "mirror/verify_seed.py",
    "wen/scripts",
)
RUNTIME_DE30_ALLOWLIST: frozenset[tuple[str, str]] = frozenset()
RUNTIME_DE30_SUFFIXES: frozenset[str] = frozenset(
    {".py", ".md", ".sh", ".mjs", ".js", ".toml", ".json", ".yml", ".yaml"}
)
# S5_DE30_LINT_BEGIN
BARE_DE30_TOKEN_RE: re.Pattern[str] = re.compile(r"(?<![A-Za-z0-9_])DE-30(?![A-Za-z0-9_])")
# S5_DE30_LINT_END


def validate_keys_toml(
    root: Path,
    keys_toml_path: Path | None = None,
    *,
    raw_text: str | None = None,
) -> tuple[bool, int, list[str]]:
    """Strictly validate docs/KEYS.toml schema: TOML table, non-empty keys list of dicts,
    non-empty name/pattern/home, valid regex compilation, and on-disk home path inside root."""
    root_resolved = root.resolve()
    target = keys_toml_path if keys_toml_path is not None else (root_resolved / "docs" / "KEYS.toml")
    errs: list[str] = []

    if raw_text is None:
        if not target.is_file() or target.is_symlink():
            return False, 0, ["missing or symlinked docs/KEYS.toml"]
        try:
            raw_text = target.read_text(encoding="utf-8")
        except OSError as exc:
            return False, 0, [f"docs/KEYS.toml read error: {exc}"]

    try:
        kdata = tomllib.loads(raw_text)
    except (tomllib.TOMLDecodeError, ValueError) as exc:
        return False, 0, [f"docs/KEYS.toml parse error: {exc}"]

    if not isinstance(kdata, dict):
        return False, 0, ["docs/KEYS.toml root must be a TOML table"]

    schema = kdata.get("schema")
    if not isinstance(schema, int) or isinstance(schema, bool) or schema != 1:
        errs.append(f"docs/KEYS.toml schema must be integer 1, got {schema!r}")

    klist = kdata.get("keys")
    if not isinstance(klist, list) or len(klist) == 0:
        errs.append("docs/KEYS.toml missing non-empty 'keys' list")
        return False, 0, errs

    seen_names: set[str] = set()
    for idx, entry in enumerate(klist):
        if not isinstance(entry, dict):
            errs.append(f"docs/KEYS.toml keys[{idx}] must be a TOML table")
            continue
        missing_or_empty = [
            fld
            for fld in ("name", "pattern", "home")
            if not isinstance(entry.get(fld), str) or not str(entry.get(fld)).strip()
        ]
        if missing_or_empty:
            errs.append(
                f"docs/KEYS.toml keys[{idx}] missing/empty required field(s): {missing_or_empty}"
            )
            continue
        name = str(entry["name"]).strip()
        pattern = str(entry["pattern"]).strip()
        home = str(entry["home"]).strip()
        if name in seen_names:
            errs.append(f"docs/KEYS.toml duplicate key namespace name {name!r}")
        else:
            seen_names.add(name)
        raw_note = entry.get("note", "")
        if not isinstance(raw_note, str):
            errs.append(f"docs/KEYS.toml keys[{idx}] ({name!r}) field 'note' must be a string")
        try:
            re.compile(pattern)
        except re.error as exc:
            errs.append(
                f"docs/KEYS.toml keys[{idx}] ({name!r}) invalid regex {pattern!r}: {exc}"
            )
        home_path = (root_resolved / home).resolve()
        try:
            home_path.relative_to(root_resolved)
        except ValueError:
            errs.append(
                f"docs/KEYS.toml keys[{idx}] ({name!r}) home path escapes repo root: {home!r}"
            )
        else:
            if not home_path.exists():
                errs.append(
                    f"docs/KEYS.toml keys[{idx}] ({name!r}) home path does not exist: {home!r}"
                )

    return len(errs) == 0, len(klist), errs


def validate_red_card_statuses(
    items: list[Any],
    source_label: str,
    *,
    require_all_canonical_ids: bool = False,
) -> list[str]:
    """Validate contiguous monotonic canonical DE-01..DE-N (N >= 47) red cards."""
    errs: list[str] = []
    seen_red_cards: set[str] = set()
    ordered_nums: list[int] = []
    for idx, it in enumerate(items):
        if not isinstance(it, dict):
            errs.append(f"{source_label} items[{idx}] is not a JSON object")
            continue
        raw_id = it.get("id")
        if isinstance(raw_id, str) and raw_id != raw_id.strip():
            errs.append(
                f"{source_label} items[{idx}] DE card id contains surrounding whitespace: {raw_id!r}"
            )
            continue
        it_id = str(raw_id or "").strip()
        st = it.get("status")
        if (require_all_canonical_ids or it_id.startswith("DE-")) and not RED_CARD_ID_PATTERN.fullmatch(it_id):
            errs.append(
                f"{source_label} items[{idx}] malformed non-canonical DE card id {it_id!r} "
                "(expected DE-01..DE-99 or DE-100.. without leading-zero padding)"
            )
            continue
        if RED_CARD_ID_PATTERN.fullmatch(it_id):
            num = int(it_id.split("-", 1)[1])
            if it_id in seen_red_cards:
                errs.append(f"{source_label} duplicate red card id {it_id}")
            seen_red_cards.add(it_id)
            ordered_nums.append(num)
            if not isinstance(st, str) or st not in VALID_RED_CARD_STATUSES:
                errs.append(
                    f"{source_label} red card {it_id} invalid/missing status {st!r} "
                    f"(expected one of {sorted(VALID_RED_CARD_STATUSES)})"
                )
            as_of = it.get("status_as_of")
            if not isinstance(as_of, str) or not as_of.strip():
                errs.append(
                    f"{source_label} red card {it_id} missing non-empty 'status_as_of'"
                )
        elif st is not None and (not isinstance(st, str) or st not in VALID_RED_CARD_STATUSES):
            errs.append(
                f"{source_label} items[{idx}] ({it_id}) invalid status {st!r}"
            )

    missing_rc = sorted(EXPECTED_RED_CARD_IDS - seen_red_cards)
    if missing_rc:
        errs.append(
            f"{source_label} missing required numbered red card(s): {missing_rc[:10]}"
        )
    if ordered_nums:
        expected_nums = list(range(1, len(seen_red_cards) + 1))
        if ordered_nums != expected_nums:
            errs.append(
                f"{source_label} red card IDs must be contiguous monotonic DE-01..DE-{len(seen_red_cards):02d} "
                f"(got {len(ordered_nums)} entries, first={ordered_nums[0]}, last={ordered_nums[-1]})"
            )
    return errs


def _strip_markdown_fenced_blocks(md_text: str) -> str:
    """Replace fenced code block bodies with blank lines, tracking opener char and length."""
    out: list[str] = []
    fence_char = ""
    fence_len = 0
    for line in md_text.splitlines():
        m = re.match(r"^\s*(`{3,}|~{3,})", line)
        if not fence_char:
            if m:
                fence_char = m.group(1)[0]
                fence_len = len(m.group(1))
                out.append("")
                continue
            out.append(line)
        else:
            close_m = re.match(rf"^\s*({re.escape(fence_char)}{{{fence_len},}})\s*$", line)
            if close_m:
                fence_char = ""
                fence_len = 0
            out.append("")
    return "\n".join(out)


def extract_ledger_md_ids(md_text: str) -> tuple[list[str], list[str]]:
    """Extract canonical DE-xx IDs from the ledger tables (lines 1..184 + section 5.1 table only)."""
    cleaned_lines = _strip_markdown_fenced_blocks(md_text).splitlines()
    ids: list[str] = []
    errs: list[str] = []
    in_sec51 = False
    for lineno, line in enumerate(cleaned_lines, start=1):
        if lineno > FROZEN_LEDGER_PREFIX_LINES:
            if re.match(r"^###\s+5\.1(?:\s|$)", line):
                in_sec51 = True
                continue
            if in_sec51 and line.startswith("### "):
                in_sec51 = False
                continue
            if not in_sec51:
                continue
        m = re.match(r"^\|\s*\*\*(DE-[^*]+)\*\*\s*\|", line)
        if not m:
            continue
        raw_id = m.group(1).strip()
        if not RED_CARD_ID_PATTERN.fullmatch(raw_id):
            errs.append(
                f"dead-ends-and-retractions.zh.md:{lineno}: malformed DE card id {raw_id!r}"
            )
        else:
            ids.append(raw_id)
    return ids, errs


def check_dead_ends_prefix_freeze(md_path: Path) -> list[str]:
    """Check 1: Ensure lines 1..184 of dead-ends-and-retractions.zh.md stay byte-identical."""
    if not md_path.is_file() or md_path.is_symlink():
        return ["missing or symlinked history/archaeology/ledgers/dead-ends-and-retractions.zh.md"]
    try:
        raw_lines = md_path.read_bytes().splitlines(keepends=True)
    except OSError as exc:
        return [f"unreadable dead-ends-and-retractions.zh.md: {exc}"]
    if len(raw_lines) < FROZEN_LEDGER_PREFIX_LINES:
        return [
            f"dead-ends-and-retractions.zh.md has only {len(raw_lines)} lines "
            f"(frozen prefix requires >= {FROZEN_LEDGER_PREFIX_LINES})"
        ]
    digest = hashlib.sha256(b"".join(raw_lines[:FROZEN_LEDGER_PREFIX_LINES])).hexdigest()
    if digest != FROZEN_LEDGER_PREFIX_SHA256:
        return [
            f"dead-ends-and-retractions.zh.md frozen prefix (lines 1..{FROZEN_LEDGER_PREFIX_LINES}) "
            f"SHA-256 mismatch: got {digest}, expected {FROZEN_LEDGER_PREFIX_SHA256}"
        ]
    return []


def check_dead_ends_append_only_vs_base(
    root: Path,
    dedata: dict[str, Any],
    diff_range: str | None,
    *,
    env: dict[str, str] | None = None,
) -> list[str]:
    """Check 1b: Enforce item immutability, no tail drop, and append-only log[] vs diff base."""
    resolved_range, range_err = resolve_frozen_range(
        root, env if env is not None else dict(os.environ), diff_range
    )
    if range_err is not None:
        return [f"dead_ends.json append-only check failed to resolve diff range: {range_err}"]
    if resolved_range is None:
        return []
    sep = "..." if "..." in resolved_range else ".."
    if sep not in resolved_range:
        return [f"dead_ends.json append-only check got malformed range: {resolved_range!r}"]
    base_ref = resolved_range.split(sep, 1)[0].strip()
    if not base_ref:
        return [f"dead_ends.json append-only check got empty base ref in range: {resolved_range!r}"]
    try:
        cp = subprocess.run(
            ["git", "-C", str(root), "show", f"{base_ref}:history/archaeology/data/dead_ends.json"],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        return [f"dead_ends.json append-only check failed reading base {base_ref}: {exc}"]
    if cp.returncode != 0:
        stderr_l = (cp.stderr or "").lower()
        if "does not exist in" in stderr_l or "exists on disk, but not in" in stderr_l:
            return []
        return [
            f"dead_ends.json append-only check failed reading base {base_ref} "
            f"(rc={cp.returncode}): {(cp.stderr or '').strip()}"
        ]
    try:
        base_data = json.loads(cp.stdout)
    except ValueError as exc:
        return [f"unparseable base dead_ends.json at {base_ref}: {exc}"]
    if not isinstance(base_data, dict) or not isinstance(base_data.get("items"), list):
        return [f"malformed base dead_ends.json at {base_ref}: missing 'items' list"]

    errs: list[str] = []
    base_items = [it for it in base_data["items"] if isinstance(it, dict)]
    curr_items = [it for it in dedata.get("items", []) if isinstance(it, dict)]
    base_ids = [str(it.get("id") or "").strip() for it in base_items]
    curr_ids = [str(it.get("id") or "").strip() for it in curr_items]

    if curr_ids[: len(base_ids)] != base_ids:
        errs.append(
            f"dead_ends.json violates append-only order/no-deletion vs {base_ref}: "
            f"base prefix ({len(base_ids)} items) altered or truncated in current ({len(curr_ids)} items)"
        )
        return errs

    curr_by_id = {str(it.get("id") or "").strip(): it for it in curr_items}
    for b_it in base_items:
        de_id = str(b_it.get("id") or "").strip()
        c_it = curr_by_id[de_id]
        for fld in DEAD_ENDS_ORIGINAL_FIELDS:
            if fld in b_it and c_it.get(fld) != b_it.get(fld):
                errs.append(
                    f"dead_ends.json {de_id}.{fld} mutated relative to immutable base {base_ref}"
                )

        b_log = b_it.get("log")
        c_log = c_it.get("log")
        if b_log is not None and not isinstance(b_log, list):
            errs.append(f"dead_ends.json base {de_id}.log is malformed")
            continue
        if c_log is not None and not isinstance(c_log, list):
            errs.append(f"dead_ends.json {de_id}.log must be a list")
            continue
        b_log_list = list(b_log) if isinstance(b_log, list) else []
        c_log_list = list(c_log) if isinstance(c_log, list) else []
        if c_log_list[: len(b_log_list)] != b_log_list:
            errs.append(
                f"dead_ends.json {de_id}.log violates append-only prefix vs base {base_ref}"
            )
            continue
        new_logs = c_log_list[len(b_log_list) :]
        status_changed = any(c_it.get(sf) != b_it.get(sf) for sf in DEAD_ENDS_STATUS_FIELDS)
        if status_changed:
            has_status_log = any(isinstance(e, dict) and e.get("kind") == "status" for e in new_logs)
            if not has_status_log:
                errs.append(
                    f"dead_ends.json {de_id} changed status/status_* vs {base_ref} "
                    "without appending a kind='status' log[] entry"
                )
        # Protect established evidence_commit pins (initial adoption on items lacking one at base is allowed).
        if "evidence_commit" in b_it and b_it.get("evidence_commit") is not None:
            if c_it.get("evidence_commit") != b_it.get("evidence_commit"):
                has_pin_log = any(
                    isinstance(e, dict) and e.get("kind") in ("correction", "status")
                    for e in new_logs
                )
                if not has_pin_log:
                    errs.append(
                        f"dead_ends.json {de_id} changed or removed pinned evidence_commit vs {base_ref} "
                        "without appending a kind='correction' or 'status' log[] entry"
                    )
    return errs


ATLAS_ENRICHED_ITEM_FIELDS: frozenset[str] = frozenset(
    {
        "source_section",
        "location_bucket",
        "git_command",
        "head_rel_path",
        "history_path",
        "related_paths",
        "revision_note",
    }
)


def _json_values_strictly_equal(left: Any, right: Any) -> bool:
    """Compare JSON values recursively requiring exact Python types (int != float != bool)."""
    if type(left) is not type(right):
        return False
    if isinstance(left, list):
        return len(left) == len(right) and all(
            _json_values_strictly_equal(a, b) for a, b in zip(left, right)
        )
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(
            _json_values_strictly_equal(left[k], right[k]) for k in left
        )
    return left == right


def check_dead_ends_atlas_parity(dedata: dict[str, Any], adata: dict[str, Any]) -> list[str]:
    """Check 1c: Enforce full field parity (presence, type, value) & source summary parity."""
    errs: list[str] = []
    de_items = [
        it for it in dedata.get("items", []) if isinstance(it, dict) and RED_CARD_ID_PATTERN.fullmatch(str(it.get("id") or "").strip())
    ]
    atlas_items = [
        it for it in adata.get("items", []) if isinstance(it, dict) and RED_CARD_ID_PATTERN.fullmatch(str(it.get("id") or "").strip())
    ]
    de_ids = [str(it.get("id") or "").strip() for it in de_items]
    atlas_ids = [str(it.get("id") or "").strip() for it in atlas_items]
    if atlas_ids != de_ids:
        errs.append(f"atlas.json DE IDs ({len(atlas_ids)}) drift from dead_ends.json ({len(de_ids)})")
        return errs
    atlas_by_id = {str(it.get("id") or "").strip(): it for it in atlas_items}
    for d_it in de_items:
        de_id = str(d_it.get("id") or "").strip()
        a_it = atlas_by_id[de_id]
        source_fields = sorted(
            (set(d_it.keys()) | set(a_it.keys())) - ATLAS_ENRICHED_ITEM_FIELDS
        )
        for fld in source_fields:
            in_d = fld in d_it
            in_a = fld in a_it
            if in_d != in_a:
                errs.append(
                    f"atlas.json {de_id}.{fld} presence drifted from dead_ends.json "
                    f"(dead_ends={in_d}, atlas={in_a})"
                )
            elif not _json_values_strictly_equal(d_it[fld], a_it[fld]):
                errs.append(
                    f"atlas.json {de_id}.{fld} drifted from dead_ends.json (rebuild atlas.json)"
                )
        # Also verify source-supplied history_path/related_paths if declared in dead_ends.json
        # (matching build_atlas.py trailing-slash normalization).
        if "history_path" in d_it:
            d_hp = d_it["history_path"].strip().rstrip("/") if isinstance(d_it["history_path"], str) else d_it["history_path"]
            if not _json_values_strictly_equal(d_hp, a_it.get("history_path")):
                errs.append(
                    f"atlas.json {de_id}.history_path drifted from dead_ends.json (rebuild atlas.json)"
                )
        if "related_paths" in d_it:
            d_rp = (
                [p.strip().rstrip("/") if isinstance(p, str) else p for p in d_it["related_paths"]]
                if isinstance(d_it["related_paths"], list)
                else d_it["related_paths"]
            )
            if not _json_values_strictly_equal(d_rp, a_it.get("related_paths")):
                errs.append(
                    f"atlas.json {de_id}.related_paths drifted from dead_ends.json (rebuild atlas.json)"
                )
    de_summary = dedata.get("summary")
    a_sources = adata.get("source_summaries")
    if isinstance(de_summary, dict):
        a_de_summary = a_sources.get("dead_ends") if isinstance(a_sources, dict) else None
        if not isinstance(a_de_summary, dict):
            errs.append("atlas.json source_summaries.dead_ends missing (rebuild atlas.json)")
        elif not _json_values_strictly_equal(de_summary, a_de_summary):
            for sk in sorted(set(de_summary.keys()) | set(a_de_summary.keys())):
                if (sk in de_summary) != (sk in a_de_summary) or not _json_values_strictly_equal(
                    de_summary.get(sk), a_de_summary.get(sk)
                ):
                    errs.append(
                        f"atlas.json source_summaries.dead_ends.{sk} drifted from dead_ends.json "
                        f"(atlas={a_de_summary.get(sk)!r}, dead_ends={de_summary.get(sk)!r})"
                    )
    return errs


def check_dead_ends_immutable_commits(
    root: Path,
    dedata: dict[str, Any],
    *,
    verify_git: bool = True,
    require_ancestor: bool = True,
) -> list[str]:
    """Check 2: Reject non-hex, short (<10), unresolvable, or unreachable commit anchors."""
    errs: list[str] = []
    shas_to_check: list[tuple[str, str]] = []

    top_as_of = dedata.get("status_as_of")
    if not isinstance(top_as_of, str) or not IMMUTABLE_COMMIT_HEX_RE.fullmatch(top_as_of.strip()):
        errs.append(f"dead_ends.json top-level status_as_of must be 10-40 char commit hex, got {top_as_of!r}")
    else:
        shas_to_check.append(("top-level status_as_of", top_as_of.strip()))

    for it in dedata.get("items", []):
        if not isinstance(it, dict):
            continue
        it_id = str(it.get("id") or "?")
        as_of = it.get("status_as_of")
        if not isinstance(as_of, str) or not IMMUTABLE_COMMIT_HEX_RE.fullmatch(as_of.strip()):
            errs.append(f"dead_ends.json {it_id} status_as_of must be 10-40 char commit hex, got {as_of!r}")
        else:
            shas_to_check.append((f"{it_id}.status_as_of", as_of.strip()))

        ev_commit = it.get("evidence_commit")
        if ev_commit is not None:
            if not isinstance(ev_commit, str) or not IMMUTABLE_COMMIT_HEX_RE.fullmatch(ev_commit):
                errs.append(
                    f"dead_ends.json {it_id}.evidence_commit must be 10-40 char commit hex without padding, got {ev_commit!r}"
                )
            else:
                shas_to_check.append((f"{it_id}.evidence_commit", ev_commit))
        raw_log = it.get("log")
        if raw_log is not None and not isinstance(raw_log, list):
            errs.append(f"dead_ends.json {it_id}.log must be a list")
        elif isinstance(raw_log, list):
            for l_idx, entry in enumerate(raw_log):
                if not isinstance(entry, dict):
                    errs.append(f"dead_ends.json {it_id}.log[{l_idx}] must be a JSON object")
                    continue
                l_commit = entry.get("commit")
                if not isinstance(l_commit, str) or not IMMUTABLE_COMMIT_HEX_RE.fullmatch(l_commit.strip()):
                    errs.append(
                        f"dead_ends.json {it_id}.log[{l_idx}].commit must be 10-40 char commit hex, got {l_commit!r}"
                    )
                else:
                    shas_to_check.append((f"{it_id}.log[{l_idx}].commit", l_commit.strip()))

    if verify_git and shas_to_check:
        resolved_cache: dict[str, bool] = {}
        ancestor_cache: dict[str, bool] = {}
        for label, sha in shas_to_check:
            if sha not in resolved_cache:
                try:
                    cp = subprocess.run(
                        ["git", "-C", str(root), "cat-file", "-e", f"{sha}^{{commit}}"],
                        capture_output=True,
                        timeout=10,
                        check=False,
                    )
                    resolved_cache[sha] = cp.returncode == 0
                except (OSError, subprocess.SubprocessError):
                    resolved_cache[sha] = False
            if not resolved_cache[sha]:
                errs.append(f"dead_ends.json {label} commit hex does not resolve locally: {sha}")
                continue
            if require_ancestor:
                if sha not in ancestor_cache:
                    try:
                        cp_anc = subprocess.run(
                            ["git", "-C", str(root), "merge-base", "--is-ancestor", sha, "HEAD"],
                            capture_output=True,
                            timeout=10,
                            check=False,
                        )
                        ancestor_cache[sha] = cp_anc.returncode == 0
                    except (OSError, subprocess.SubprocessError):
                        ancestor_cache[sha] = False
                if not ancestor_cache[sha]:
                    errs.append(f"dead_ends.json {label} commit hex is not an ancestor of HEAD: {sha}")
    return errs


def _strip_anchor_line_suffix(
    rel_path: str, *, strict_file_ref: bool = False
) -> tuple[str, str | None]:
    """Strip trailing line/section anchor; enforce #L<n> and no trailing slash when strict_file_ref."""
    cleaned = rel_path.strip()
    if "#" in cleaned:
        path_part, frag = cleaned.split("#", 1)
        if strict_file_ref:
            m_frag = re.fullmatch(r"L(\d+)(?:-L(\d+))?", frag, re.ASCII)
            if not m_frag:
                return "", f"invalid fragment anchor '#{frag}' (expected #L<n> or #L<n>-L<m>)"
            n1 = int(m_frag.group(1))
            n2 = int(m_frag.group(2)) if m_frag.group(2) is not None else n1
            if n1 < 1 or n2 < n1:
                return "", f"invalid line range anchor '#{frag}' (require 1 <= start <= end)"
        elif not re.fullmatch(r"[A-Za-z0-9_.\-]+", frag, re.ASCII):
            return "", f"invalid fragment anchor '#{frag}'"
        cleaned = path_part
    else:
        m = re.match(r"^(.*?):([^:/]+)$", cleaned)
        if m:
            if re.fullmatch(r"\d+(?:[-,]\d+)*", m.group(2), re.ASCII):
                cleaned = m.group(1)
            else:
                return "", f"invalid colon anchor ':{m.group(2)}'"
    if cleaned.endswith("/"):
        if strict_file_ref:
            return "", "trailing slash not allowed for pinned file evidence ref"
        cleaned = cleaned.rstrip("/")
    return cleaned, None


def _validate_evidence_ref(
    root: Path,
    raw_ref: str,
    label: str,
    *,
    entry_commit: str | None = None,
    allow_bare_rel: bool = False,
    reject_unknown: bool = False,
) -> list[str]:
    """Check 3 helper: Validate containment, regular-blob type, and revision-scoped existence."""
    ref_val = raw_ref.strip()
    if not ref_val:
        return [f"{label} is empty"]
    if "HEAD:" in ref_val and not ref_val.startswith("HEAD:"):
        return [f"{label} contains malformed embedded 'HEAD:' prefix: {ref_val!r}"]
    if ref_val.startswith("commit "):
        sha = ref_val[len("commit ") :].strip()
        if not IMMUTABLE_COMMIT_HEX_RE.fullmatch(sha):
            return [f"{label} malformed commit ref {ref_val!r} (expected 10-40 char hex)"]
        if (root / ".git").exists():
            try:
                cp = subprocess.run(
                    ["git", "-C", str(root), "cat-file", "-e", f"{sha}^{{commit}}"],
                    capture_output=True,
                    timeout=10,
                    check=False,
                )
            except (OSError, subprocess.SubprocessError) as exc:
                return [f"{label} git commit check failed for {sha}: {exc}"]
            if cp.returncode != 0:
                return [f"{label} commit ref does not resolve locally: {sha}"]
        return []
    if ref_val.startswith(("http://", "https://", "tag ", "archive/v1-final:", "refs/salvage/")):
        return []
    if ref_val.startswith("HEAD:"):
        rel_raw = ref_val[5:]
    elif allow_bare_rel:
        rel_raw = ref_val
    elif reject_unknown:
        return [f"{label} unrecognized evidence reference format: {raw_ref!r}"]
    else:
        return []

    rel_clean, anchor_err = _strip_anchor_line_suffix(rel_raw, strict_file_ref=not allow_bare_rel)
    if anchor_err is not None:
        return [f"{label} {anchor_err}: {raw_ref!r}"]
    if not rel_clean:
        return [f"{label} has empty path after stripping prefix/anchor: {raw_ref!r}"]
    if rel_clean.startswith("/") or "\\" in rel_clean:
        return [f"{label} must be a repo-relative POSIX path, got {raw_ref!r}"]
    parts = rel_clean.split("/")
    if any(part in ("", ".", "..") for part in parts):
        return [f"{label} contains unsafe traversal segment: {raw_ref!r}"]

    root_resolved = root.resolve()
    candidate = root / rel_clean
    try:
        cand_resolved = candidate.resolve(strict=False)
        cand_resolved.relative_to(root_resolved)
    except ValueError:
        return [f"{label} escapes repository root: {raw_ref!r}"]
    if candidate.is_symlink():
        try:
            candidate.resolve(strict=True).relative_to(root_resolved)
        except (OSError, ValueError):
            return [f"{label} symlink escapes repository root or is broken: {raw_ref!r}"]

    if ref_val.startswith("HEAD:") and entry_commit and IMMUTABLE_COMMIT_HEX_RE.fullmatch(entry_commit):
        try:
            cp = subprocess.run(
                ["git", "-C", str(root), "ls-tree", "-z", entry_commit, "--", rel_clean],
                capture_output=True,
                timeout=10,
                check=False,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            return [f"{label} git ls-tree failed at {entry_commit}: {exc}"]
        if cp.returncode != 0:
            return [f"{label} git ls-tree error at {entry_commit}: {rel_clean}"]
        raw_rows = [r for r in cp.stdout.decode("utf-8", errors="replace").split("\0") if r]
        if not raw_rows:
            return [f"{label} missing at entry commit {entry_commit}: {rel_clean}"]
        if len(raw_rows) != 1:
            return [f"{label} ambiguous ls-tree output at {entry_commit}: {rel_clean}"]
        meta, sep, matched_path = raw_rows[0].partition("\t")
        meta_parts = meta.split()
        if sep != "\t" or len(meta_parts) != 3 or matched_path != rel_clean:
            return [f"{label} malformed or non-exact ls-tree entry at {entry_commit}: {raw_rows[0]!r}"]
        mode, obj_type, oid = meta_parts
        if obj_type != "blob" or mode not in ("100644", "100755"):
            return [
                f"{label} at entry commit {entry_commit} must be regular-file blob "
                f"(got mode={mode} type={obj_type}): {rel_clean}"
            ]
        # Verify the blob object itself actually exists in the object database.
        try:
            cp_obj = subprocess.run(
                ["git", "-C", str(root), "cat-file", "-e", f"{oid}^{{blob}}"],
                capture_output=True,
                timeout=10,
                check=False,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            return [f"{label} git cat-file check failed for blob {oid}: {exc}"]
        if cp_obj.returncode != 0:
            return [f"{label} blob object {oid} missing in git DB at {entry_commit}: {rel_clean}"]
        return []

    if not candidate.exists():
        return [f"{label} missing on disk: {rel_clean}"]
    return []


def _parse_red_lines_md(rl_text: str) -> tuple[dict[str, set[str]], list[str]]:
    """Parse RL-xx card sections strictly by heading boundaries (exactly 1 basis per card)."""
    errs: list[str] = []
    rl_to_des: dict[str, set[str]] = {}
    cleaned = _strip_markdown_fenced_blocks(rl_text)
    heading_matches = list(re.finditer(r"^###\s+`(RL-[^`]+)`.*$", cleaned, re.MULTILINE))
    if not heading_matches:
        return {}, ["docs/RED-LINES.zh.md parsed zero RL-xx card headings"]

    for idx, hm in enumerate(heading_matches):
        rl_id = hm.group(1).strip()
        if not RED_LINE_ID_PATTERN.fullmatch(rl_id):
            errs.append(f"docs/RED-LINES.zh.md malformed rule id {rl_id!r}")
            continue
        if rl_id in rl_to_des:
            errs.append(f"docs/RED-LINES.zh.md duplicate rule heading {rl_id}")
            continue
        start = hm.end()
        end = heading_matches[idx + 1].start() if idx + 1 < len(heading_matches) else len(cleaned)
        section = cleaned[start:end]
        next_h2 = re.search(r"^##\s+", section, re.MULTILINE)
        if next_h2:
            section = section[: next_h2.start()]
        basis_like_lines = list(
            re.finditer(r"^\s*(?:[-*+]\s+)?\*\*basis:\*\*.*$", section, re.MULTILINE)
        )
        basis_matches = list(re.finditer(r"^-\s+\*\*basis:\*\*\s+`\[([^\]]+)\]`\s*$", section, re.MULTILINE))
        if len(basis_like_lines) != 1 or len(basis_matches) != 1:
            errs.append(
                f"docs/RED-LINES.zh.md {rl_id} expected exactly 1 parseable '- **basis:** `[...]`' line "
                f"(got {len(basis_matches)} valid / {len(basis_like_lines)} basis-like)"
            )
            rl_to_des[rl_id] = set()
            continue
        basis_tokens = [tok.strip() for tok in basis_matches[0].group(1).split(",") if tok.strip()]
        rl_to_des[rl_id] = set(basis_tokens)
    return rl_to_des, errs


def _parse_red_lines_quick_index(rl_text: str) -> tuple[dict[str, set[str]], list[str]]:
    """Parse docs/RED-LINES.zh.md quick-index table rows strictly (required section, exact 6 cols, #rl-xx)."""
    errs: list[str] = []
    idx_to_des: dict[str, set[str]] = {}
    cleaned_lines = _strip_markdown_fenced_blocks(rl_text).splitlines()
    # Require the designated '## 快速扫描索引' section (fail closed if missing; never fall back to preamble).
    sec_start: int | None = None
    sec_end = len(cleaned_lines)
    for lineno, line in enumerate(cleaned_lines, start=1):
        if re.match(r"^##\s+快速扫描索引", line):
            sec_start = lineno + 1
            for end_no in range(sec_start, len(cleaned_lines) + 1):
                if re.match(r"^##\s+", cleaned_lines[end_no - 1]):
                    sec_end = end_no - 1
                    break
            break
    if sec_start is None:
        return {}, ["docs/RED-LINES.zh.md missing required '## 快速扫描索引' section heading"]

    for lineno in range(sec_start, sec_end + 1):
        line = cleaned_lines[lineno - 1]
        if "|" not in line:
            continue
        stripped = line.strip()
        if re.match(r"^\|?\s*ID\s*\|", stripped) or re.fullmatch(r"\|?[\s:\-|]+\|?", stripped):
            continue
        # Reject valid Markdown table rows missing a leading pipe (e.g., "[`RL-01`](#rl-01) | ...")
        if not stripped.startswith("|") or line != line.lstrip():
            if "RL-" in line:
                errs.append(f"docs/RED-LINES.zh.md:{lineno}: malformed quick-index row: {line!r}")
            continue
        m = re.match(r"^\|\s*\[`(RL-[^`]+)`\]\(([^)]+)\)\s*\|", stripped)
        if not m:
            if "RL-" in line:
                errs.append(f"docs/RED-LINES.zh.md:{lineno}: malformed quick-index row: {line!r}")
            continue
        rl_id = m.group(1)
        anchor = m.group(2).strip()
        if not RED_LINE_ID_PATTERN.fullmatch(rl_id):
            errs.append(f"docs/RED-LINES.zh.md:{lineno}: malformed quick-index rule id {rl_id!r}")
            continue
        expected_anchor = f"#{rl_id.lower()}"
        if anchor != expected_anchor:
            errs.append(
                f"docs/RED-LINES.zh.md:{lineno}: quick-index anchor mismatch for {rl_id} "
                f"(got {anchor!r}, expected {expected_anchor!r})"
            )
        if rl_id in idx_to_des:
            errs.append(f"docs/RED-LINES.zh.md:{lineno}: duplicate quick-index row for {rl_id}")
            continue
        if not stripped.endswith("|"):
            errs.append(f"docs/RED-LINES.zh.md:{lineno}: quick-index row for {rl_id} missing trailing '|'")
            idx_to_des[rl_id] = set()
            continue
        cols = [c.strip() for c in stripped[1:-1].split("|")]
        if len(cols) != 6:
            errs.append(
                f"docs/RED-LINES.zh.md:{lineno}: quick-index row for {rl_id} has {len(cols)} columns (expected exactly 6)"
            )
            idx_to_des[rl_id] = set()
            continue
        raw_basis = cols[5].strip()
        if raw_basis.count("`") not in (0, 2) or (
            raw_basis.count("`") == 2 and not (raw_basis.startswith("`") and raw_basis.endswith("`"))
        ):
            errs.append(
                f"docs/RED-LINES.zh.md:{lineno}: quick-index row for {rl_id} has malformed/unmatched backticks: {raw_basis!r}"
            )
            idx_to_des[rl_id] = set()
            continue
        basis_col = raw_basis[1:-1].strip() if raw_basis.startswith("`") else raw_basis
        if not basis_col:
            errs.append(f"docs/RED-LINES.zh.md:{lineno}: quick-index row for {rl_id} has empty basis column")
            idx_to_des[rl_id] = set()
            continue
        tokens = [tok.strip() for tok in basis_col.split(",") if tok.strip()]
        bad_tokens = [tok for tok in tokens if not RED_CARD_ID_PATTERN.fullmatch(tok)]
        if bad_tokens:
            errs.append(
                f"docs/RED-LINES.zh.md:{lineno}: quick-index row for {rl_id} has malformed DE token(s): {bad_tokens}"
            )
        idx_to_des[rl_id] = set(tokens)
    if not idx_to_des:
        errs.append("docs/RED-LINES.zh.md parsed zero quick-index RL-xx table rows")
    return idx_to_des, errs


def check_rl_de_bidirectional_and_evidence(root: Path, dedata: dict[str, Any]) -> list[str]:
    """Check 3: Bidirectional RL-xx <-> DE-xx parity (incl. quick-index) plus revision-scoped evidence validation."""
    errs: list[str] = []
    rl_path = root / "docs" / "RED-LINES.zh.md"
    if not rl_path.is_file() or rl_path.is_symlink():
        return ["missing or symlinked docs/RED-LINES.zh.md"]
    try:
        rl_text = rl_path.read_text(encoding="utf-8")
    except OSError as exc:
        return [f"unreadable docs/RED-LINES.zh.md: {exc}"]

    rl_to_des, parse_errs = _parse_red_lines_md(rl_text)
    errs.extend(parse_errs)
    quick_idx_to_des, idx_errs = _parse_red_lines_quick_index(rl_text)
    errs.extend(idx_errs)
    if not rl_to_des:
        return errs
    if quick_idx_to_des:
        for rl_id in sorted(set(rl_to_des.keys()) | set(quick_idx_to_des.keys())):
            if rl_id not in quick_idx_to_des:
                errs.append(f"docs/RED-LINES.zh.md quick-index missing row for {rl_id}")
            elif rl_id not in rl_to_des:
                errs.append(f"docs/RED-LINES.zh.md quick-index has orphan row for {rl_id}")
            elif quick_idx_to_des[rl_id] != rl_to_des[rl_id]:
                only_in_idx = sorted(quick_idx_to_des[rl_id] - rl_to_des[rl_id])
                only_in_card = sorted(rl_to_des[rl_id] - quick_idx_to_des[rl_id])
                errs.append(
                    f"docs/RED-LINES.zh.md quick-index vs card basis mismatch for {rl_id}: "
                    f"only_in_index={only_in_idx}, only_in_card={only_in_card}"
                )

    de_items = [it for it in dedata.get("items", []) if isinstance(it, dict)]
    known_de_ids = {
        str(it.get("id") or "").strip()
        for it in de_items
        if RED_CARD_ID_PATTERN.fullmatch(str(it.get("id") or "").strip())
    }
    known_rl_ids = set(rl_to_des.keys())

    de_to_rls: dict[str, set[str]] = {}
    for it in de_items:
        de_id = str(it.get("id") or "").strip()
        if not RED_CARD_ID_PATTERN.fullmatch(de_id):
            continue
        raw_rules = it.get("rules")
        rules_set: set[str] = set()
        if raw_rules is not None:
            if not isinstance(raw_rules, list):
                errs.append(f"dead_ends.json {de_id}.rules must be a list")
            else:
                for rv in raw_rules:
                    if not isinstance(rv, str) or not RED_LINE_ID_PATTERN.fullmatch(rv.strip()):
                        errs.append(f"dead_ends.json {de_id}.rules invalid entry {rv!r}")
                    else:
                        rules_set.add(rv.strip())
        de_to_rls[de_id] = rules_set

        for rl_ref in sorted(rules_set - known_rl_ids):
            errs.append(f"dead_ends.json {de_id}.rules references unknown rule {rl_ref}")

        if it.get("status") == "standing":
            has_note = isinstance(it.get("rules_note"), str) and bool(str(it["rules_note"]).strip())
            if not rules_set and not has_note:
                errs.append(f"dead_ends.json standing card {de_id} must have non-empty rules[] or rules_note")

        raw_log = it.get("log")
        if raw_log is not None and not isinstance(raw_log, list):
            errs.append(f"dead_ends.json {de_id}.log must be a list")
        elif isinstance(raw_log, list):
            for l_idx, entry in enumerate(raw_log):
                if not isinstance(entry, dict):
                    continue
                l_ref = entry.get("ref")
                if isinstance(l_ref, str) and l_ref.strip():
                    l_commit = entry.get("commit")
                    commit_str = l_commit.strip() if isinstance(l_commit, str) else None
                    errs.extend(
                        _validate_evidence_ref(
                            root,
                            l_ref,
                            f"dead_ends.json {de_id}.log[{l_idx}].ref",
                            entry_commit=commit_str,
                            allow_bare_rel=True,
                        )
                    )

        ev_list_any = it.get("evidence")
        if not isinstance(ev_list_any, list) or len(ev_list_any) == 0:
            errs.append(f"dead_ends.json {de_id}.evidence must be a non-empty list")

        num = int(de_id.split("-", 1)[1])
        if num >= 45:
            ev_list = it.get("evidence")
            if isinstance(ev_list, list):
                raw_ev_commit = it.get("evidence_commit")
                if isinstance(raw_ev_commit, str) and raw_ev_commit.strip():
                    ev_commit: str | None = raw_ev_commit.strip()
                else:
                    ev_commit = str(it.get("status_as_of") or "").strip() or None
                for e_idx, ev in enumerate(ev_list):
                    if isinstance(ev, str):
                        errs.extend(
                            _validate_evidence_ref(
                                root,
                                ev,
                                f"dead_ends.json {de_id}.evidence[{e_idx}]",
                                entry_commit=ev_commit,
                                allow_bare_rel=False,
                                reject_unknown=True,
                            )
                        )

    for rl_id, des in sorted(rl_to_des.items()):
        for de_ref in sorted(des - known_de_ids):
            errs.append(f"docs/RED-LINES.zh.md {rl_id}.basis references unknown DE card {de_ref}")
        rev_des = {de_id for de_id, rls in de_to_rls.items() if rl_id in rls}
        if des != rev_des:
            only_in_rl = sorted(des - rev_des)
            only_in_de = sorted(rev_des - des)
            errs.append(
                f"RL<->DE asymmetry for {rl_id}: only_in_RL={only_in_rl}, only_in_DE={only_in_de}"
            )
    return errs


def _is_strict_nonneg_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool) and val >= 0


def check_dead_ends_anti_immunization_and_summary(dedata: dict[str, Any]) -> list[str]:
    """Check 4: Enforce residual_defect on correction logs and strict-int summary counts."""
    errs: list[str] = []
    items = [it for it in dedata.get("items", []) if isinstance(it, dict)]

    by_grade: dict[str, int] = {}
    by_action: dict[str, int] = {}
    by_status: dict[str, int] = {}
    by_archetype: dict[str, int] = {}
    for it in items:
        de_id = str(it.get("id") or "?")
        g = it.get("grade")
        a = it.get("action")
        s = it.get("status")
        arch = it.get("archetype")
        if not isinstance(g, str) or not g:
            errs.append(f"dead_ends.json {de_id} missing non-empty 'grade'")
        else:
            by_grade[g] = by_grade.get(g, 0) + 1
        if not isinstance(a, str) or not a:
            errs.append(f"dead_ends.json {de_id} missing non-empty 'action'")
        else:
            by_action[a] = by_action.get(a, 0) + 1
        if not isinstance(s, str) or not s:
            errs.append(f"dead_ends.json {de_id} missing non-empty 'status'")
        else:
            by_status[s] = by_status.get(s, 0) + 1
        if arch is None:
            if RED_CARD_ID_PATTERN.fullmatch(de_id):
                errs.append(f"dead_ends.json {de_id} missing non-empty 'archetype'")
        elif not isinstance(arch, str) or arch not in KNOWN_ARCHETYPE_KEYS:
            errs.append(
                f"dead_ends.json {de_id} invalid archetype {arch!r} "
                f"(expected one of {sorted(KNOWN_ARCHETYPE_KEYS)})"
            )
        else:
            by_archetype[arch] = by_archetype.get(arch, 0) + 1
        raw_log = it.get("log")
        if raw_log is not None and not isinstance(raw_log, list):
            errs.append(f"dead_ends.json {de_id}.log must be a list")
        elif isinstance(raw_log, list):
            for l_idx, entry in enumerate(raw_log):
                if not isinstance(entry, dict):
                    errs.append(f"dead_ends.json {de_id}.log[{l_idx}] must be a JSON object")
                    continue
                if entry.get("kind") == "correction":
                    rd = entry.get("residual_defect")
                    if not isinstance(rd, str) or not rd.strip():
                        errs.append(
                            f"dead_ends.json {de_id}.log[{l_idx}] kind='correction' "
                            "missing non-empty residual_defect"
                        )

    summary = dedata.get("summary")
    if not isinstance(summary, dict):
        errs.append("dead_ends.json missing 'summary' dict")
        return errs

    total_val = summary.get("total_items")
    if not _is_strict_nonneg_int(total_val) or total_val != len(items):
        errs.append(
            f"dead_ends.json summary.total_items={total_val!r} != len(items)={len(items)}"
        )

    for key, expected in (
        ("by_grade", by_grade),
        ("by_action", by_action),
        ("by_status", by_status),
    ):
        actual_map = summary.get(key)
        if not isinstance(actual_map, dict) or not all(_is_strict_nonneg_int(v) for v in actual_map.values()):
            errs.append(f"dead_ends.json summary.{key} must be a dict of strict non-negative ints")
        elif actual_map != expected:
            errs.append(
                f"dead_ends.json summary.{key}={actual_map!r} != actual {expected!r}"
            )

    by_arch = summary.get("by_archetype")
    if not isinstance(by_arch, dict) or not all(_is_strict_nonneg_int(v) for v in by_arch.values()):
        errs.append("dead_ends.json summary.by_archetype must be a dict of strict non-negative ints")
    else:
        unknown_keys = sorted(set(by_arch.keys()) - KNOWN_ARCHETYPE_KEYS)
        if unknown_keys:
            errs.append(f"dead_ends.json summary.by_archetype contains unknown key(s): {unknown_keys}")
        if sum(by_arch.values()) != len(items):
            errs.append(
                f"dead_ends.json summary.by_archetype sum={sum(by_arch.values())} != len(items)={len(items)}"
            )
        if by_arch != by_archetype:
            errs.append(
                f"dead_ends.json summary.by_archetype={by_arch!r} != derived {by_archetype!r}"
            )
    return errs


# S5_DE30_LINT_BEGIN
def check_runtime_de30_boundary_lint(root: Path, *, require_all_targets: bool = True) -> list[str]:
    """Check 5: Reject bare DE-30 trust-boundary tags (incl. CJK-adjacent) in active runtime files.

    `require_all_targets=True` is fail-closed: archiving, moving, or removing any mirror/ or
    wen/scripts path listed in `RUNTIME_DE30_SCAN_TARGETS` requires updating that tuple in the
    same change.
    """
    errs: list[str] = []
    for rel_target in RUNTIME_DE30_SCAN_TARGETS:
        target = root / rel_target
        if not target.exists():
            if require_all_targets:
                errs.append(f"runtime DE-30 lint target missing: {rel_target}")
            continue
        files: list[Path]
        if target.is_file():
            files = [target]
        else:
            files = sorted(p for p in target.rglob("*") if p.is_file())
        for fpath in files:
            if "__pycache__" in fpath.parts:
                continue
            if fpath.suffix not in RUNTIME_DE30_SUFFIXES:
                continue
            rel_posix = fpath.relative_to(root).as_posix()
            try:
                lines = fpath.read_text(encoding="utf-8").splitlines()
            except (OSError, UnicodeDecodeError) as exc:
                errs.append(f"{rel_posix}: unreadable during DE-30 lint: {exc}")
                continue
            if rel_posix == "wen/scripts/cutover_verify.py":
                begin_lines = [i for i, l in enumerate(lines, start=1) if l.strip() == "# S5_DE30_LINT_BEGIN"]
                end_lines = [i for i, l in enumerate(lines, start=1) if l.strip() == "# S5_DE30_LINT_END"]
                bad_marker_lines = [
                    i
                    for i, l in enumerate(lines, start=1)
                    if re.match(r"^\s*#.*S5_DE30_LINT_", l)
                    and l.strip() not in ("# S5_DE30_LINT_BEGIN", "# S5_DE30_LINT_END")
                ]
                if bad_marker_lines:
                    errs.append(
                        f"{rel_posix}: malformed S5_DE30_LINT_* marker comment line(s): {bad_marker_lines}"
                    )
                    continue
                valid_pairs = (
                    len(begin_lines) in (1, 2)
                    and len(begin_lines) == len(end_lines)
                    and all(begin_lines[i] < end_lines[i] for i in range(len(begin_lines)))
                    and all(end_lines[i] < begin_lines[i + 1] for i in range(len(begin_lines) - 1))
                )
                if not valid_pairs:
                    errs.append(
                        f"{rel_posix}: expected 1 or 2 non-nested S5_DE30_LINT_BEGIN/END pairs "
                        f"(begin={begin_lines}, end={end_lines})"
                    )
                    continue
            in_self_block = False
            for lineno, line in enumerate(lines, start=1):
                if rel_posix == "wen/scripts/cutover_verify.py":
                    stripped = line.strip()
                    if stripped == "# S5_DE30_LINT_BEGIN":
                        in_self_block = True
                        continue
                    if stripped == "# S5_DE30_LINT_END":
                        in_self_block = False
                        continue
                    if in_self_block:
                        continue
                if BARE_DE30_TOKEN_RE.search(line):
                    if (rel_posix, line.strip()) in RUNTIME_DE30_ALLOWLIST:
                        continue
                    if fpath.suffix == ".md":
                        # Narrow exemption: every bare DE-30 hit must sit within 25 chars of ONTOLOGY-100.
                        if all(
                            "ONTOLOGY-100" in line[max(0, m.start() - 25) : m.end() + 25]
                            for m in BARE_DE30_TOKEN_RE.finditer(line)
                        ):
                            continue
                    errs.append(
                        f"{rel_posix}:{lineno}: bare 'DE-30' token in active runtime target; "
                        "use B-TCB / B-INPUT / B-ORACLE (docs/TCB-ASSUMPTIONS.zh.md)"
                    )
    return errs
# S5_DE30_LINT_END


def git_tree_id(directory: Path, blobs: dict[str, str], prefix: str = "") -> str:
    """The id Git would give this directory, from the files as they are on disk.

    Fills `blobs` with path -> blob id. Finder and Python leftovers are not part of the tree.
    """
    def object_id(kind: bytes, data: bytes) -> str:
        return hashlib.sha1(kind + b" %d\0" % len(data) + data, usedforsecurity=False).hexdigest()

    rows: list[tuple[bytes, bytes, str]] = []
    for entry in os.scandir(directory):
        name = os.fsencode(entry.name)
        rel = prefix + entry.name
        if entry.name in (".DS_Store", "__pycache__") or entry.name.endswith(".pyc"):
            continue
        if entry.is_symlink():
            blobs[rel] = object_id(b"blob", os.fsencode(os.readlink(entry.path)))
            rows.append((name, b"120000", blobs[rel]))
        elif entry.is_dir():
            rows.append((name + b"/", b"40000", git_tree_id(Path(entry.path), blobs, rel + "/")))
        else:
            blobs[rel] = object_id(b"blob", Path(entry.path).read_bytes())
            mode = b"100755" if entry.stat().st_mode & 0o100 else b"100644"
            rows.append((name, mode, blobs[rel]))
    body = b"".join(
        mode + b" " + name.rstrip(b"/") + b"\0" + bytes.fromhex(oid) for name, mode, oid in sorted(rows)
    )
    return object_id(b"tree", body)


def check_exploration_content(root: Path, expected_tree: str = EXPECTED_EXPLORATION_TREE) -> list[str]:
    """Compare every byte of the frozen explorations with the pinned Git tree."""
    directory = root / "history" / "explorations"
    if not directory.is_dir():
        return ["missing history/explorations/"]
    blobs: dict[str, str] = {}
    actual = git_tree_id(directory, blobs)
    if actual == expected_tree:
        return []
    errors = [f"history/explorations content differs from the pinned tree: actual={actual} != {expected_tree}"]
    rc, stdout, _ = _git(root, "ls-tree", "-r", "-z", expected_tree)
    if rc != 0:
        return [*errors, "the pinned tree is not in this clone, so the changed files cannot be named"]
    pinned = {}
    for row in filter(None, stdout.split("\0")):
        meta, path = row.split("\t", 1)
        pinned[path] = meta.split()[2]
    changed = sorted(p for p in {*pinned, *blobs} if pinned.get(p) != blobs.get(p))
    return [*errors, *(f"changed: history/explorations/{p}" for p in changed[:20]),
            *([f"and {len(changed) - 20} more"] if len(changed) > 20 else []),
            *([] if changed else ["only file modes changed"])]


def check_history_integrity(root: Path, *, diff_range: str | None = None) -> dict[str, Any]:
    """Tamper-resistance gate for history/ and docs/KEYS.toml: pinned .ignore + live rg check,
    query.py & test_query.py AST checks (0 bare asserts, 0 floats), docs/KEYS.toml tomllib parse,
    zero file/directory symlinks, history/pieces/MANIFEST.json <-> disk exact bijection + 100% SHA-256
    with exact 7 PIECE.md descriptors, history/branches/MANIFEST.json <-> disk exact bijection + 100%
    SHA-256, frozen INVENTORY.json pinned SHA-256 & exact 4,058/4,058 bidirectional set match,
    every byte of history/explorations against a pinned Git tree id,
    atlas.json schema validation, and zero junk files anywhere under history/."""
    root = root.resolve()
    hist_dir = root / "history"
    errors: list[str] = []

    if hist_dir.is_symlink():
        return {"ok": False, "errors": ["history/ must not be a symlink"]}
    if not hist_dir.is_dir():
        return {"ok": False, "errors": ["missing history/ directory"]}

    # 1. Check history/.ignore exists, has stripped lines == ["*"], and rg honors it
    ignore_path = hist_dir / ".ignore"
    ignore_ok = False
    rg_ignore_checked = False
    rg_ignore_ok = True
    if not ignore_path.is_file() or ignore_path.is_symlink():
        errors.append("missing or symlinked history/.ignore")
    else:
        ignore_lines = [
            line.strip()
            for line in ignore_path.read_text(encoding="utf-8", errors="replace").splitlines()
        ]
        if ignore_lines == ["*"]:
            ignore_ok = True
        else:
            errors.append(f"history/.ignore stripped lines must equal ['*'], got {ignore_lines!r}")

    rg_bin = shutil.which("rg")
    if rg_bin:
        rg_ignore_checked = True
        try:
            cp_rg = subprocess.run(
                [rg_bin, "-l", "UmegakiDPI", "history/"],
                cwd=str(root),
                capture_output=True,
                text=True,
                timeout=15,
                check=False,
            )
            rg_hits = [ln.strip() for ln in cp_rg.stdout.splitlines() if ln.strip()]
            if cp_rg.returncode not in (0, 1) or len(rg_hits) > 0:
                rg_ignore_ok = False
                errors.append(
                    f"rg -l 'UmegakiDPI' history/ expected 0 hits (rc=1), got rc={cp_rg.returncode}, hits={rg_hits[:5]}"
                )
        except Exception as exc:
            rg_ignore_ok = False
            errors.append(f"rg ignore verification failed: {exc}")

    # 2. Check history/query.py exists and parses cleanly via ast.parse (0 bare asserts, 0 floats)
    query_path = hist_dir / "query.py"
    query_py_ok = False
    query_bare_asserts = 0
    query_float_literals = 0
    if not query_path.is_file() or query_path.is_symlink():
        errors.append("missing or symlinked history/query.py")
    else:
        try:
            q_src = query_path.read_text(encoding="utf-8")
            q_tree = ast.parse(q_src, filename=str(query_path))
            query_bare_asserts = sum(1 for n in ast.walk(q_tree) if isinstance(n, ast.Assert))
            query_float_literals = sum(
                1 for n in ast.walk(q_tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)
            )
            if query_bare_asserts > 0:
                errors.append(f"history/query.py contains {query_bare_asserts} bare assert statement(s)")
            if query_float_literals > 0:
                errors.append(f"history/query.py contains {query_float_literals} float literal(s)")
            if query_bare_asserts == 0 and query_float_literals == 0:
                query_py_ok = True
        except (OSError, SyntaxError, ValueError) as exc:
            errors.append(f"history/query.py parse error: {exc}")

    # 2b. Check history/test_query.py exists and parses cleanly via ast.parse (0 bare asserts, 0 floats)
    test_query_path = hist_dir / "test_query.py"
    test_query_py_ok = False
    test_query_bare_asserts = 0
    test_query_float_literals = 0
    if not test_query_path.is_file() or test_query_path.is_symlink():
        errors.append("missing or symlinked history/test_query.py")
    else:
        try:
            tq_src = test_query_path.read_text(encoding="utf-8")
            tq_tree = ast.parse(tq_src, filename=str(test_query_path))
            test_query_bare_asserts = sum(1 for n in ast.walk(tq_tree) if isinstance(n, ast.Assert))
            test_query_float_literals = sum(
                1 for n in ast.walk(tq_tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)
            )
            if test_query_bare_asserts > 0:
                errors.append(f"history/test_query.py contains {test_query_bare_asserts} bare assert statement(s)")
            if test_query_float_literals > 0:
                errors.append(f"history/test_query.py contains {test_query_float_literals} float literal(s)")
            if test_query_bare_asserts == 0 and test_query_float_literals == 0:
                test_query_py_ok = True
        except (OSError, SyntaxError, ValueError) as exc:
            errors.append(f"history/test_query.py parse error: {exc}")

    # 2c. Check docs/KEYS.toml exists, parses cleanly via stdlib tomllib, and matches strict schema
    keys_toml_path = root / "docs" / "KEYS.toml"
    keys_toml_ok, keys_toml_count, keys_toml_errors = validate_keys_toml(root, keys_toml_path)
    errors.extend(keys_toml_errors)

    # 3. Scan ALL of history/ for junk entries AND file/directory symlinks (never silently skip)
    junk_dir_names = frozenset({".ruff_cache", "__pycache__"})
    junk_entries: list[str] = []
    history_symlinks: list[str] = []
    for dirpath, dirnames, filenames in os.walk(hist_dir, followlinks=False):
        kept_dirs: list[str] = []
        for d in sorted(dirnames):
            dp = Path(dirpath) / d
            if dp.is_symlink():
                history_symlinks.append(dp.relative_to(root).as_posix() + "/")
                continue
            if d in junk_dir_names:
                junk_entries.append(dp.relative_to(root).as_posix() + "/")
            else:
                kept_dirs.append(d)
        dirnames[:] = kept_dirs
        for fn in sorted(filenames):
            fp = Path(dirpath) / fn
            if fp.is_symlink():
                history_symlinks.append(fp.relative_to(root).as_posix())
                continue
            if fn == ".DS_Store" or fn.endswith(".pyc"):
                junk_entries.append(fp.relative_to(root).as_posix())

    if junk_entries:
        errors.append(f"found {len(junk_entries)} junk file(s)/dir(s) under history/")
    if history_symlinks:
        errors.append(f"found {len(history_symlinks)} symlink(s) under history/")

    # 4. Verify history/pieces/MANIFEST.json <-> disk exact bijection + 100% SHA-256
    manifest_path = hist_dir / "pieces" / "MANIFEST.json"
    manifest_map: dict[str, str] = {}
    fs_pieces: set[str] = set()
    found_piece_descriptors: set[str] = set()
    pieces_missing: list[str] = []
    pieces_extra: list[str] = []
    sha256_mismatches: list[dict[str, str]] = []
    pieces_sha256_verified = 0

    if not manifest_path.is_file() or manifest_path.is_symlink():
        errors.append("missing or symlinked history/pieces/MANIFEST.json")
    else:
        try:
            mdata = json.loads(manifest_path.read_text(encoding="utf-8"))
            mfiles = mdata.get("files")
            if not isinstance(mfiles, list):
                errors.append("history/pieces/MANIFEST.json missing 'files' list")
            else:
                for entry in mfiles:
                    if not isinstance(entry, dict):
                        errors.append("history/pieces/MANIFEST.json has non-object file entry")
                        continue
                    ep = entry.get("path")
                    es = entry.get("sanitized_sha256")
                    if not isinstance(ep, str) or not ep:
                        errors.append("history/pieces/MANIFEST.json entry missing 'path'")
                        continue
                    if not isinstance(es, str) or len(es) != 64:
                        errors.append(f"history/pieces/MANIFEST.json invalid sanitized_sha256 for {ep}")
                        continue
                    if ep in manifest_map:
                        errors.append(f"history/pieces/MANIFEST.json duplicate path: {ep}")
                        continue
                    manifest_map[ep] = es

                if len(manifest_map) == 0:
                    errors.append("history/pieces/MANIFEST.json has 0 valid file entries")
                summary_unpacked = (mdata.get("summary") or {}).get("unpacked_files")
                if (
                    not isinstance(summary_unpacked, int)
                    or isinstance(summary_unpacked, bool)
                    or summary_unpacked != len(manifest_map)
                ):
                    errors.append(
                        f"history/pieces/MANIFEST.json summary.unpacked_files={summary_unpacked!r} "
                        f"!= manifest entries {len(manifest_map)}"
                    )
        except (OSError, ValueError) as exc:
            errors.append(f"unreadable history/pieces/MANIFEST.json: {exc}")

    pieces_dir = hist_dir / "pieces"
    if pieces_dir.is_dir() and not pieces_dir.is_symlink():
        for dirpath, dirnames, filenames in os.walk(pieces_dir, followlinks=False):
            dirnames[:] = sorted(
                d for d in dirnames if d not in junk_dir_names and not (Path(dirpath) / d).is_symlink()
            )
            for fn in sorted(filenames):
                fp = Path(dirpath) / fn
                if fp.is_symlink():
                    continue
                if fn == ".DS_Store" or fn.endswith(".pyc"):
                    continue
                rel = fp.relative_to(root).as_posix()
                if rel == "history/pieces/MANIFEST.json":
                    continue
                if rel in EXPECTED_HISTORY_PIECE_DESCRIPTORS:
                    found_piece_descriptors.add(rel)
                    continue
                fs_pieces.add(rel)

    missing_descriptors = sorted(EXPECTED_HISTORY_PIECE_DESCRIPTORS - found_piece_descriptors)
    if missing_descriptors:
        errors.append(f"history/pieces missing required domain PIECE.md descriptor(s): {missing_descriptors}")

    pieces_missing = sorted(set(manifest_map) - fs_pieces)
    pieces_extra = sorted(fs_pieces - set(manifest_map))
    if pieces_missing:
        errors.append(f"history/pieces missing {len(pieces_missing)} manifest file(s)")
    if pieces_extra:
        errors.append(f"history/pieces has {len(pieces_extra)} unlisted file(s)")

    for rel, expected_sha in sorted(manifest_map.items()):
        p = root / rel
        if p.is_symlink():
            errors.append(f"history/pieces manifest entry is a symlink: {rel}")
            continue
        if not p.is_file():
            continue
        actual_sha = hashlib.sha256(p.read_bytes()).hexdigest()
        if actual_sha != expected_sha:
            sha256_mismatches.append(
                {"path": rel, "expected_sha256": expected_sha, "actual_sha256": actual_sha}
            )
        else:
            pieces_sha256_verified += 1

    if sha256_mismatches:
        errors.append(f"history/pieces SHA-256 mismatch on {len(sha256_mismatches)} file(s)")
    if pieces_sha256_verified != len(manifest_map):
        errors.append(
            f"history/pieces SHA-256 verified count={pieces_sha256_verified} "
            f"!= manifest count {len(manifest_map)}"
        )

    # 5. Verify history/explorations/INVENTORY.json pinned SHA-256 & exact 4,058 bidirectional match
    inv_path = hist_dir / "explorations" / "INVENTORY.json"
    inv_set: set[str] = set()
    fs_expl: set[str] = set()
    explorations_missing: list[str] = []
    explorations_extra: list[str] = []
    inv_actual_sha = ""
    inv_sha256_ok = False

    if not inv_path.is_file() or inv_path.is_symlink():
        errors.append("missing or symlinked history/explorations/INVENTORY.json")
    else:
        try:
            inv_raw_bytes = inv_path.read_bytes()
            inv_actual_sha = hashlib.sha256(inv_raw_bytes).hexdigest()
            if inv_actual_sha == EXPECTED_EXPLORATION_INVENTORY_SHA256:
                inv_sha256_ok = True
            else:
                errors.append(
                    f"history/explorations/INVENTORY.json SHA-256 mismatch: "
                    f"actual={inv_actual_sha} != pinned={EXPECTED_EXPLORATION_INVENTORY_SHA256}"
                )
            idata = json.loads(inv_raw_bytes.decode("utf-8"))
            ifiles = idata.get("files")
            if not isinstance(ifiles, list):
                errors.append("history/explorations/INVENTORY.json missing 'files' list")
            else:
                for fp in ifiles:
                    if not isinstance(fp, str) or not fp:
                        errors.append("history/explorations/INVENTORY.json has invalid file entry")
                        continue
                    if fp in inv_set:
                        errors.append(f"history/explorations/INVENTORY.json duplicate path: {fp}")
                        continue
                    inv_set.add(fp)
                declared_total = idata.get("total_files")
                if (
                    not isinstance(declared_total, int)
                    or isinstance(declared_total, bool)
                    or declared_total != EXPECTED_FROZEN_EXPLORATION_COUNT
                ):
                    errors.append(
                        f"history/explorations/INVENTORY.json total_files={declared_total!r} "
                        f"!= pinned {EXPECTED_FROZEN_EXPLORATION_COUNT}"
                    )
                if len(inv_set) != EXPECTED_FROZEN_EXPLORATION_COUNT:
                    errors.append(
                        f"history/explorations/INVENTORY.json entries={len(inv_set)} "
                        f"!= pinned {EXPECTED_FROZEN_EXPLORATION_COUNT}"
                    )
        except (OSError, ValueError) as exc:
            errors.append(f"unreadable history/explorations/INVENTORY.json: {exc}")

    expl_dir = hist_dir / "explorations"
    if expl_dir.is_dir() and not expl_dir.is_symlink():
        for dirpath, dirnames, filenames in os.walk(expl_dir, followlinks=False):
            dirnames[:] = sorted(
                d for d in dirnames if d not in junk_dir_names and not (Path(dirpath) / d).is_symlink()
            )
            for fn in sorted(filenames):
                fp = Path(dirpath) / fn
                if fp.is_symlink():
                    continue
                if fn == ".DS_Store" or fn.endswith(".pyc"):
                    continue
                rel = fp.relative_to(root).as_posix()
                if rel == "history/explorations/INVENTORY.json":
                    continue
                fs_expl.add(rel)

    explorations_missing = sorted(inv_set - fs_expl)
    explorations_extra = sorted(fs_expl - inv_set)
    if explorations_missing:
        errors.append(f"history/explorations missing {len(explorations_missing)} inventory file(s)")
    if explorations_extra:
        errors.append(f"history/explorations has {len(explorations_extra)} unlisted file(s)")
    if len(fs_expl) != EXPECTED_FROZEN_EXPLORATION_COUNT:
        errors.append(
            f"history/explorations fs_count={len(fs_expl)} != pinned {EXPECTED_FROZEN_EXPLORATION_COUNT}"
        )

    errors.extend(check_exploration_content(root))

    # 6. Verify history/archaeology/data/atlas.json exists, parses as valid JSON, and matches schema
    atlas_path = hist_dir / "archaeology" / "data" / "atlas.json"
    atlas_ok = False
    atlas_items_count = 0
    if not atlas_path.is_file() or atlas_path.is_symlink():
        errors.append("missing or symlinked history/archaeology/data/atlas.json")
    else:
        try:
            adata = json.loads(atlas_path.read_text(encoding="utf-8"))
            if not isinstance(adata, dict):
                errors.append("history/archaeology/data/atlas.json root must be a JSON object")
            else:
                a_items = adata.get("items")
                a_summary = adata.get("summary")
                a_sources = adata.get("source_summaries")
                a_epochs = adata.get("epochs")
                a_schema_ver = adata.get("schema_version")
                atlas_required_item_fields = (
                    "id",
                    "title",
                    "era",
                    "date",
                    "domain",
                    "kind",
                    "grade",
                    "action",
                    "location",
                    "metrics",
                    "what_it_did",
                    "value_verdict",
                    "lenses",
                    "evidence",
                )
                atlas_nonempty_str_fields = (
                    "id",
                    "title",
                    "date",
                    "location",
                    "metrics",
                    "what_it_did",
                    "value_verdict",
                )
                atlas_valid_eras = frozenset(
                    {"pre-repo", "E1", "E2", "E3", "E4", "E5", "E6", "cutover", "post-v1-early", "astra-era", "post-cutover"}
                )
                atlas_valid_domains = frozenset(
                    {
                        "alignment",
                        "foundation",
                        "formal-core",
                        "learning-ml",
                        "physics-quantum",
                        "physics-spacetime",
                        "biology-ecology",
                        "cognition-affect",
                        "language-wen",
                        "mirror-runtime",
                        "methodology",
                        "meta-process",
                    }
                )
                atlas_valid_kinds = frozenset(
                    {"paper", "lean-pkg", "lean-module", "shadow-dir", "experiment", "subsystem", "salvage", "dead-end"}
                )
                atlas_valid_grades = frozenset({"A", "B", "C", "D"})
                atlas_valid_actions = frozenset({"keep", "harvest", "archive_ref", "freeze_retire"})
                atlas_valid_lenses = frozenset({"truth", "farthest", "connection", "wisdom", "dynamics"})
                atlas_local_errors: list[str] = []
                if not isinstance(a_items, list) or len(a_items) < EXPECTED_ATLAS_MIN_ITEMS:
                    atlas_local_errors.append(
                        f"atlas.json 'items' must be a list with len >= {EXPECTED_ATLAS_MIN_ITEMS}"
                    )
                else:
                    atlas_items_count = len(a_items)
                    seen_atlas_ids: set[str] = set()
                    stale_evidence_hits: list[str] = []
                    for idx, it in enumerate(a_items):
                        if not isinstance(it, dict):
                            atlas_local_errors.append(f"atlas.json items[{idx}] is not a JSON object")
                            continue
                        missing_f = [f for f in atlas_required_item_fields if f not in it]
                        if missing_f:
                            atlas_local_errors.append(
                                f"atlas.json items[{idx}] ({it.get('id', '?')!r}) missing required fields: {missing_f}"
                            )
                            continue
                        empty_f = [
                            f
                            for f in atlas_nonempty_str_fields
                            if not isinstance(it.get(f), str) or not str(it.get(f)).strip()
                        ]
                        if empty_f:
                            atlas_local_errors.append(
                                f"atlas.json items[{idx}] ({it.get('id', '?')!r}) has empty/non-string fields: {empty_f}"
                            )
                        it_id = str(it.get("id") or "").strip()
                        if it_id:
                            if it_id in seen_atlas_ids:
                                atlas_local_errors.append(f"atlas.json duplicate item id {it_id!r} at items[{idx}]")
                            else:
                                seen_atlas_ids.add(it_id)
                        if it.get("era") not in atlas_valid_eras:
                            atlas_local_errors.append(f"atlas.json items[{idx}] ({it_id}) invalid era {it.get('era')!r}")
                        if it.get("domain") not in atlas_valid_domains:
                            atlas_local_errors.append(f"atlas.json items[{idx}] ({it_id}) invalid domain {it.get('domain')!r}")
                        if it.get("kind") not in atlas_valid_kinds:
                            atlas_local_errors.append(f"atlas.json items[{idx}] ({it_id}) invalid kind {it.get('kind')!r}")
                        if it.get("grade") not in atlas_valid_grades:
                            atlas_local_errors.append(f"atlas.json items[{idx}] ({it_id}) invalid grade {it.get('grade')!r}")
                        if it.get("action") not in atlas_valid_actions:
                            atlas_local_errors.append(f"atlas.json items[{idx}] ({it_id}) invalid action {it.get('action')!r}")
                        it_lenses = it.get("lenses")
                        if not isinstance(it_lenses, list) or any(
                            not isinstance(ls, str) or ls not in atlas_valid_lenses for ls in it_lenses
                        ):
                            atlas_local_errors.append(f"atlas.json items[{idx}] ({it_id}) invalid lenses {it_lenses!r}")
                        it_ev = it.get("evidence")
                        if not isinstance(it_ev, list) or any(not isinstance(ev, str) for ev in it_ev):
                            atlas_local_errors.append(f"atlas.json items[{idx}] ({it_id}) invalid evidence list")
                        else:
                            for ev in it_ev:
                                if "docs/design/direction-review/" in ev:
                                    stale_evidence_hits.append(f"{it_id}: {ev}")
                    if stale_evidence_hits:
                        atlas_local_errors.append(
                            f"atlas.json has {len(stale_evidence_hits)} stale docs/design/direction-review/ evidence path(s): "
                            f"{stale_evidence_hits[:5]}"
                        )
                    atlas_local_errors.extend(validate_red_card_statuses(a_items, "atlas.json"))
                if not isinstance(a_summary, dict):
                    atlas_local_errors.append("atlas.json missing 'summary' dict")
                elif isinstance(a_items, list) and a_summary.get("total_items") != len(a_items):
                    atlas_local_errors.append(
                        f"atlas.json summary.total_items={a_summary.get('total_items')!r} != len(items)={len(a_items)}"
                    )
                if not isinstance(a_sources, dict):
                    atlas_local_errors.append("atlas.json missing 'source_summaries' dict")
                if not isinstance(a_epochs, list) or len(a_epochs) < 10:
                    atlas_local_errors.append("atlas.json missing 'epochs' list (len >= 10)")
                if not isinstance(a_schema_ver, str) or not a_schema_ver.strip():
                    atlas_local_errors.append("atlas.json missing non-empty 'schema_version'")
                if atlas_local_errors:
                    errors.extend(atlas_local_errors)
                else:
                    atlas_ok = True
        except (OSError, ValueError) as exc:
            errors.append(f"unreadable history/archaeology/data/atlas.json: {exc}")

    # 6b. Verify dead_ends.json, atlas.json, and dead-ends-and-retractions.zh.md share
    # contiguous monotonic canonical DE-01..DE-N (N >= 47) plus S5 governance checks 1..5.
    dead_ends_path = hist_dir / "archaeology" / "data" / "dead_ends.json"
    dead_ends_md_path = hist_dir / "archaeology" / "ledgers" / "dead-ends-and-retractions.zh.md"
    if not dead_ends_path.is_file() or dead_ends_path.is_symlink():
        errors.append("missing or symlinked history/archaeology/data/dead_ends.json")
    else:
        try:
            dedata = json.loads(dead_ends_path.read_text(encoding="utf-8"))
            if not isinstance(dedata, dict) or not isinstance(dedata.get("items"), list):
                errors.append("history/archaeology/data/dead_ends.json must be a JSON object with 'items' list")
            else:
                errors.extend(validate_red_card_statuses(dedata["items"], "dead_ends.json", require_all_canonical_ids=True))
                json_ids = [
                    str(it.get("id") or "").strip()
                    for it in dedata["items"]
                    if isinstance(it, dict) and RED_CARD_ID_PATTERN.fullmatch(str(it.get("id") or "").strip())
                ]
                if atlas_path.is_file() and not atlas_path.is_symlink():
                    try:
                        _adata = json.loads(atlas_path.read_text(encoding="utf-8"))
                        if isinstance(_adata, dict) and isinstance(_adata.get("items"), list):
                            errors.extend(check_dead_ends_atlas_parity(dedata, _adata))
                    except (OSError, ValueError):
                        pass
                errors.extend(check_dead_ends_prefix_freeze(dead_ends_md_path))
                if dead_ends_md_path.is_file() and not dead_ends_md_path.is_symlink():
                    md_ids, md_errs = extract_ledger_md_ids(dead_ends_md_path.read_text(encoding="utf-8"))
                    errors.extend(md_errs)
                    if md_ids != json_ids:
                        errors.append(
                            f"dead-ends-and-retractions.zh.md IDs ({len(md_ids)}) drift from "
                            f"dead_ends.json ({len(json_ids)})"
                        )
                errors.extend(check_dead_ends_append_only_vs_base(root, dedata, diff_range))
                errors.extend(check_dead_ends_immutable_commits(root, dedata, verify_git=True, require_ancestor=True))
                errors.extend(check_rl_de_bidirectional_and_evidence(root, dedata))
                errors.extend(check_dead_ends_anti_immunization_and_summary(dedata))
        except (OSError, ValueError) as exc:
            errors.append(f"unreadable history/archaeology/data/dead_ends.json: {exc}")

    errors.extend(check_runtime_de30_boundary_lint(root, require_all_targets=True))

    # 7. Verify history/SALVAGE-INDEX.json exists, parses cleanly, has required fields, unique refs, and zero host paths
    salvage_path = hist_dir / "SALVAGE-INDEX.json"
    salvage_index_ok = False
    salvage_refs_count = 0
    if not salvage_path.is_file() or salvage_path.is_symlink():
        errors.append("missing or symlinked history/SALVAGE-INDEX.json")
    else:
        try:
            sdata = json.loads(salvage_path.read_text(encoding="utf-8"))
            salvage_local_errors: list[str] = []
            if not isinstance(sdata, dict):
                salvage_local_errors.append("SALVAGE-INDEX.json root must be a JSON object")
            else:
                s_summary = sdata.get("summary")
                s_refs = sdata.get("refs")
                if not isinstance(s_summary, dict):
                    salvage_local_errors.append("SALVAGE-INDEX.json missing 'summary' dict")
                if not isinstance(s_refs, list) or len(s_refs) < EXPECTED_SALVAGE_MIN_REFS:
                    salvage_local_errors.append(
                        f"SALVAGE-INDEX.json 'refs' must be a list with len >= {EXPECTED_SALVAGE_MIN_REFS}"
                    )
                else:
                    salvage_refs_count = len(s_refs)
                    if isinstance(s_summary, dict) and s_summary.get("total_refs") != len(s_refs):
                        salvage_local_errors.append(
                            f"SALVAGE-INDEX.json summary.total_refs={s_summary.get('total_refs')!r} != len(refs)={len(s_refs)}"
                        )
                    req_salvage_fields = (
                        "ref",
                        "short_ref",
                        "object",
                        "type",
                        "reachability",
                        "family",
                        "inspect_cmd",
                    )
                    valid_reach = frozenset({"unique", "main", "archive_v1_final", "both"})
                    seen_salvage_refs: set[str] = set()
                    host_path_hits: list[str] = []
                    for idx, entry in enumerate(s_refs):
                        if not isinstance(entry, dict):
                            salvage_local_errors.append(f"SALVAGE-INDEX.json refs[{idx}] is not a JSON object")
                            continue
                        missing_sf = [
                            f
                            for f in req_salvage_fields
                            if not isinstance(entry.get(f), str) or not str(entry.get(f)).strip()
                        ]
                        if missing_sf:
                            salvage_local_errors.append(
                                f"SALVAGE-INDEX.json refs[{idx}] missing/empty required fields: {missing_sf}"
                            )
                            continue
                        if not isinstance(entry.get("subject"), str) or not isinstance(entry.get("date"), str):
                            salvage_local_errors.append(
                                f"SALVAGE-INDEX.json refs[{idx}] subject/date must be strings"
                            )
                        rname = str(entry.get("ref") or "")
                        if rname in seen_salvage_refs:
                            salvage_local_errors.append(f"SALVAGE-INDEX.json duplicate ref {rname!r}")
                        else:
                            seen_salvage_refs.add(rname)
                        if entry.get("reachability") not in valid_reach:
                            salvage_local_errors.append(
                                f"SALVAGE-INDEX.json refs[{idx}] ({rname}) invalid reachability {entry.get('reachability')!r}"
                            )
                        for fv in entry.values():
                            if isinstance(fv, str) and ("/" + "Users/" in fv or "/" + "home/" in fv):
                                host_path_hits.append(rname)
                                break
                    if host_path_hits:
                        salvage_local_errors.append(
                            f"SALVAGE-INDEX.json contains host path(s) in refs: {host_path_hits[:5]}"
                        )
            if salvage_local_errors:
                errors.extend(salvage_local_errors[:20])
            else:
                salvage_index_ok = True
        except (OSError, ValueError) as exc:
            errors.append(f"unreadable history/SALVAGE-INDEX.json: {exc}")

    # 8. Verify history/branches/README.md and history/branches/MANIFEST.json <-> disk exact bijection + 100% SHA-256
    branches_dir = hist_dir / "branches"
    branches_readme = branches_dir / "README.md"
    branches_manifest_path = branches_dir / "MANIFEST.json"
    branches_map: dict[str, str] = {}
    fs_branches: set[str] = set()
    branches_missing: list[str] = []
    branches_extra: list[str] = []
    branches_sha256_mismatches: list[dict[str, str]] = []
    branches_sha256_verified = 0
    branches_ok = False

    if not branches_readme.is_file() or branches_readme.is_symlink():
        errors.append("missing or symlinked history/branches/README.md")
    if not branches_manifest_path.is_file() or branches_manifest_path.is_symlink():
        errors.append("missing or symlinked history/branches/MANIFEST.json")
    else:
        try:
            bmdata = json.loads(branches_manifest_path.read_text(encoding="utf-8"))
            b_files = bmdata.get("files") if isinstance(bmdata, dict) else None
            if not isinstance(b_files, list):
                errors.append("history/branches/MANIFEST.json missing 'files' list")
            else:
                for entry in b_files:
                    if not isinstance(entry, dict):
                        errors.append("history/branches/MANIFEST.json has non-object file entry")
                        continue
                    ep = entry.get("path")
                    es = entry.get("sanitized_sha256")
                    if not isinstance(ep, str) or not ep:
                        errors.append("history/branches/MANIFEST.json entry missing 'path'")
                        continue
                    if not isinstance(es, str) or len(es) != 64:
                        errors.append(f"history/branches/MANIFEST.json invalid sanitized_sha256 for {ep}")
                        continue
                    if ep in branches_map:
                        errors.append(f"history/branches/MANIFEST.json duplicate path: {ep}")
                        continue
                    branches_map[ep] = es

                if len(branches_map) == 0:
                    errors.append("history/branches/MANIFEST.json has 0 valid file entries")
                summary_total = ((bmdata.get("summary") or {}).get("total_files")) if isinstance(bmdata, dict) else None
                if (
                    not isinstance(summary_total, int)
                    or isinstance(summary_total, bool)
                    or summary_total != len(branches_map)
                ):
                    errors.append(
                        f"history/branches/MANIFEST.json summary.total_files={summary_total!r} "
                        f"!= manifest entries {len(branches_map)}"
                    )
        except (OSError, ValueError) as exc:
            errors.append(f"unreadable history/branches/MANIFEST.json: {exc}")

    if branches_dir.is_dir() and not branches_dir.is_symlink():
        for dirpath, dirnames, filenames in os.walk(branches_dir, followlinks=False):
            dirnames[:] = sorted(
                d for d in dirnames if d not in junk_dir_names and not (Path(dirpath) / d).is_symlink()
            )
            for fn in sorted(filenames):
                fp = Path(dirpath) / fn
                if fp.is_symlink():
                    continue
                if fn == ".DS_Store" or fn.endswith(".pyc"):
                    continue
                rel = fp.relative_to(root).as_posix()
                if rel in ("history/branches/MANIFEST.json", "history/branches/README.md"):
                    continue
                fs_branches.add(rel)

    branches_missing = sorted(set(branches_map) - fs_branches)
    branches_extra = sorted(fs_branches - set(branches_map))
    if branches_missing:
        errors.append(f"history/branches missing {len(branches_missing)} manifest file(s)")
    if branches_extra:
        errors.append(f"history/branches has {len(branches_extra)} unlisted file(s)")

    for rel, expected_sha in sorted(branches_map.items()):
        p = root / rel
        if p.is_symlink():
            errors.append(f"history/branches manifest entry is a symlink: {rel}")
            continue
        if not p.is_file():
            continue
        actual_sha = hashlib.sha256(p.read_bytes()).hexdigest()
        if actual_sha != expected_sha:
            branches_sha256_mismatches.append(
                {"path": rel, "expected_sha256": expected_sha, "actual_sha256": actual_sha}
            )
        else:
            branches_sha256_verified += 1

    if branches_sha256_mismatches:
        errors.append(f"history/branches SHA-256 mismatch on {len(branches_sha256_mismatches)} file(s)")
    if branches_sha256_verified != len(branches_map):
        errors.append(
            f"history/branches SHA-256 verified count={branches_sha256_verified} "
            f"!= manifest count {len(branches_map)}"
        )

    branches_ok = (
        branches_readme.is_file()
        and not branches_readme.is_symlink()
        and len(branches_map) > 0
        and len(fs_branches) == len(branches_map)
        and len(branches_missing) == 0
        and len(branches_extra) == 0
        and len(branches_sha256_mismatches) == 0
        and branches_sha256_verified == len(branches_map)
    )

    ok = (
        len(errors) == 0
        and ignore_ok
        and rg_ignore_ok
        and query_py_ok
        and test_query_py_ok
        and keys_toml_ok
        and atlas_ok
        and salvage_index_ok
        and branches_ok
        and inv_sha256_ok
        and len(junk_entries) == 0
        and len(history_symlinks) == 0
        and len(missing_descriptors) == 0
        and len(manifest_map) > 0
        and len(fs_pieces) == len(manifest_map)
        and len(pieces_missing) == 0
        and len(pieces_extra) == 0
        and pieces_sha256_verified == len(manifest_map)
        and len(sha256_mismatches) == 0
        and len(inv_set) == EXPECTED_FROZEN_EXPLORATION_COUNT
        and len(fs_expl) == EXPECTED_FROZEN_EXPLORATION_COUNT
        and len(explorations_missing) == 0
        and len(explorations_extra) == 0
    )
    return {
        "ok": ok,
        "ignore_ok": ignore_ok,
        "rg_ignore_checked": rg_ignore_checked,
        "rg_ignore_ok": rg_ignore_ok,
        "query_py_ok": query_py_ok,
        "query_bare_asserts": query_bare_asserts,
        "query_float_literals": query_float_literals,
        "test_query_py_ok": test_query_py_ok,
        "test_query_bare_asserts": test_query_bare_asserts,
        "test_query_float_literals": test_query_float_literals,
        "keys_toml_ok": keys_toml_ok,
        "keys_toml_count": keys_toml_count,
        "atlas_ok": atlas_ok,
        "atlas_items_count": atlas_items_count,
        "salvage_index_ok": salvage_index_ok,
        "salvage_refs_count": salvage_refs_count,
        "branches_ok": branches_ok,
        "branches_manifest_count": len(branches_map),
        "branches_fs_count": len(fs_branches),
        "branches_sha256_verified": branches_sha256_verified,
        "branches_missing_count": len(branches_missing),
        "branches_extra_count": len(branches_extra),
        "branches_sha256_mismatches_count": len(branches_sha256_mismatches),
        "pieces_manifest_count": len(manifest_map),
        "pieces_fs_count": len(fs_pieces),
        "pieces_sha256_verified": pieces_sha256_verified,
        "pieces_descriptors_found": len(found_piece_descriptors),
        "pieces_missing_count": len(pieces_missing),
        "pieces_missing": pieces_missing[:20],
        "pieces_extra_count": len(pieces_extra),
        "pieces_extra": pieces_extra[:20],
        "sha256_mismatches_count": len(sha256_mismatches),
        "sha256_mismatches": sha256_mismatches[:20],
        "explorations_inventory_sha256": inv_actual_sha,
        "explorations_inventory_sha256_ok": inv_sha256_ok,
        "explorations_inventory_count": len(inv_set),
        "explorations_fs_count": len(fs_expl),
        "explorations_missing_count": len(explorations_missing),
        "explorations_missing": explorations_missing[:20],
        "explorations_extra_count": len(explorations_extra),
        "explorations_extra": explorations_extra[:20],
        "history_symlinks_count": len(history_symlinks),
        "history_symlinks": history_symlinks[:20],
        "junk_count": len(junk_entries),
        "junk": junk_entries[:20],
        "errors": errors[:30],
    }


def check_bridges_ledger(root: Path) -> dict[str, Any]:
    """wen/spec/bridges_ledger.json against the committed files it was written from (no cargo, no
    lean): the export's sha256, every Dao source's sha256, every bridge's source file."""
    ledger_rel = "wen/spec/bridges_ledger.json"
    rerun = "rerun python3 -B -O wen/bridges/verify_bridges.py (then commit the ledger)"
    lp = root / ledger_rel
    if not lp.is_file():
        return {"ok": False, "error": f"missing {ledger_rel}"}
    try:
        ledger = json.loads(lp.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return {"ok": False, "error": f"cannot read {ledger_rel}: {exc}"}

    def digest(rel: str) -> str | None:
        p = root / rel
        return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None

    moved: list[str] = []
    export = ledger.get("export", {})
    export_rel = export.get("path", "wen/bridges/export/NativeCorpus.lean")
    export_sha = digest(export_rel)
    recorded = {export.get("sha256")} | {b.get("export_sha256") for b in ledger.get("bridges", [])}
    if export_sha is None:
        moved.append(f"{export_rel} is missing")
    elif recorded != {export_sha}:
        moved.append(f"{export_rel} moved: its sha256 differs from the ledger's")
    dao = dict(ledger.get("dao_sources_sha256", {}))
    for b in ledger.get("bridges", []):
        d = b.get("dao", {})
        if d.get("file") and d.get("source_sha256"):
            if dao.setdefault(d["file"], d["source_sha256"]) != d["source_sha256"]:
                moved.append(f"{d['file']}: the ledger records two different sha256")
    for rel, sha in sorted(dao.items()):
        now = digest(rel)
        if now is None:
            moved.append(f"{rel} is missing")
        elif now != sha:
            moved.append(f"{rel} moved: its sha256 differs from the ledger's")
    sources = [b.get("source", "") for b in ledger.get("bridges", [])]
    for rel in sources:
        if not rel or not (root / rel).is_file():
            moved.append(f"bridge source {rel or '(none recorded)'} is missing")
    return {
        "ok": len(moved) == 0,
        "bridges": len(sources),
        "dao_sources_checked": len(dao),
        "export_sha256": export_sha,
        "failures": moved,
        "hint": rerun if moved else "",
    }


def check_general_bridges_ledger(root: Path) -> dict[str, Any]:
    """Static verification of wen/bridges/general/general_bridges_ledger.json (no cargo, no lean):
    all bridges (minimum floor 59; 88 currently in ledger) across 18+ files, export sha256,
    all 48+ Dao source sha256s, every bridge .lean and referenced .gwen file on disk, and zero dirty axioms."""
    ledger_rel = "wen/bridges/general/general_bridges_ledger.json"
    rerun = "rerun python3 -B -O wen/bridges/general/verify_general_bridges.py --check --require-fresh"
    lp = root / ledger_rel
    if not lp.is_file():
        return {"ok": False, "error": f"missing {ledger_rel}"}
    try:
        ledger = json.loads(lp.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return {"ok": False, "error": f"cannot read {ledger_rel}: {exc}"}
    if not isinstance(ledger, dict):
        return {"ok": False, "error": f"{ledger_rel} root must be a JSON object"}

    def digest(rel: str) -> str | None:
        p = root / rel
        return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None

    failures: list[str] = []
    bridges = ledger.get("bridges")
    if not isinstance(bridges, list):
        return {"ok": False, "error": f"{ledger_rel} missing 'bridges' list"}

    export = ledger.get("export") if isinstance(ledger.get("export"), dict) else {}
    export_rel = str(export.get("path") or "wen/bridges/general/export/GeneralCorpus.lean")
    export_sha = digest(export_rel)
    recorded_exports = {export.get("sha256")} | {
        b.get("export_sha256") for b in bridges if isinstance(b, dict)
    }
    if export_sha is None:
        failures.append(f"{export_rel} is missing")
    elif recorded_exports != {export_sha}:
        failures.append(f"{export_rel} moved: its sha256 differs from {ledger_rel}")

    dao_map = dict(ledger.get("dao_sources_sha256") or {})
    seen_ids: set[str] = set()
    bridge_sources: set[str] = set()
    gwen_sources: set[str] = set()
    dao_theorems: set[str] = set()
    for idx, b in enumerate(bridges):
        if not isinstance(b, dict):
            failures.append(f"bridges[{idx}] is not an object")
            continue
        raw_id = b.get("id")
        if isinstance(raw_id, str) and raw_id.strip():
            bid = raw_id.strip()
            if bid in seen_ids:
                failures.append(f"{bid}: duplicate bridge id in {ledger_rel}")
            else:
                seen_ids.add(bid)
        else:
            bid = f"bridges[{idx}]"
            failures.append(f"{bid}: missing or blank bridge id")
        src_rel = str(b.get("source") or "")
        if not src_rel or not (root / src_rel).is_file():
            failures.append(f"{bid}: bridge source {src_rel or '(none)'} is missing")
        else:
            bridge_sources.add(src_rel)
        wen_info = b.get("wen") if isinstance(b.get("wen"), dict) else {}
        gwen_rel = str(wen_info.get("file") or "")
        if not gwen_rel or not (root / gwen_rel).is_file():
            failures.append(f"{bid}: referenced .gwen source {gwen_rel or '(none)'} is missing")
        else:
            gwen_sources.add(gwen_rel)
        d_info = b.get("dao") if isinstance(b.get("dao"), dict) else {}
        d_name = d_info.get("name")
        if isinstance(d_name, str) and d_name.strip():
            dao_theorems.add(d_name.strip())
        else:
            failures.append(f"{bid}: missing dao.name")
        d_file = d_info.get("file")
        d_sha = d_info.get("source_sha256")
        if isinstance(d_file, str) and d_file and isinstance(d_sha, str) and d_sha:
            if dao_map.setdefault(d_file, d_sha) != d_sha:
                failures.append(f"{d_file}: {ledger_rel} records two different sha256 values")
        else:
            failures.append(f"{bid}: missing dao.file or dao.source_sha256")
        axs = b.get("axioms")
        if not isinstance(axs, list) or not axs:
            failures.append(f"{bid}: missing axioms list")
        else:
            dirty = [
                a.get("theorem", "?")
                for a in axs
                if not isinstance(a, dict) or bool(a.get("axioms"))
            ]
            if dirty:
                failures.append(f"{bid}: dirty axioms in {dirty[:5]}")

    for rel, sha in sorted(dao_map.items()):
        now = digest(rel)
        if now is None:
            failures.append(f"{rel} is missing")
        elif now != sha:
            failures.append(f"{rel} moved: its sha256 differs from {ledger_rel}")

    if len(bridges) < 59:
        failures.append(f"expected >= 59 general bridges, got {len(bridges)}")
    if len(dao_theorems) < 59:
        failures.append(f"expected >= 59 distinct Dao theorems in general ledger, got {len(dao_theorems)}")
    if len(bridge_sources) < 18:
        failures.append(f"expected >= 18 general bridge .lean files, got {len(bridge_sources)}")
    if len(dao_map) < 48:
        failures.append(f"expected >= 48 Dao sources in general ledger, got {len(dao_map)}")

    return {
        "ok": len(failures) == 0,
        "bridges": len(bridges),
        "distinct_dao_theorems": len(dao_theorems),
        "bridge_files": len(bridge_sources),
        "gwen_files": len(gwen_sources),
        "dao_sources_checked": len(dao_map),
        "export_sha256": export_sha,
        "failures": failures[:30],
        "hint": rerun if failures else "",
    }


def _check_verified_wasm_manifest(
    root: Path,
    *,
    manifest_rel: str,
    expected_schema: str,
    emit_script_rel: str,
    require_built_wasm: bool = False,
) -> dict[str, Any]:
    """Always validate a Lean-emitted WASM manifest structure and its referenced Lean source(s)
    statically (never a silent no-op). When the built `.wasm` exists on disk, verify its exact
    byte length, WASM magic, and SHA-256; when absent, record an explicit warning
    (`binary_not_built_locally`) or hard FAIL if `require_built_wasm=True`."""
    mp = root / manifest_rel
    if not mp.is_file():
        return {"ok": False, "error": f"missing {manifest_rel}"}
    try:
        manifest = json.loads(mp.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return {"ok": False, "error": f"cannot read {manifest_rel}: {type(exc).__name__}: {exc}"}
    if not isinstance(manifest, dict):
        return {"ok": False, "error": f"{manifest_rel} root must be a JSON object"}

    errors: list[str] = []
    if manifest.get("schema") != expected_schema:
        errors.append(f"unexpected schema: {manifest.get('schema')!r}")
    for key in ("module_name", "lean_module", "lean_export", "dist_relpath"):
        val = manifest.get(key)
        if not isinstance(val, str) or not val.strip():
            errors.append(f"missing/empty string field {key!r}")
    size = manifest.get("bytes")
    if not isinstance(size, int) or isinstance(size, bool) or size <= 0:
        errors.append(f"invalid positive integer field 'bytes': {size!r}")
    sha = manifest.get("sha256")
    if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{64}", sha):
        errors.append(f"invalid 64-hex field 'sha256': {sha!r}")
    for bkey in ("zero_imports", "zero_floats", "webassembly_validate"):
        if manifest.get(bkey) is not True:
            errors.append(f"required boolean flag {bkey!r} must be true")
    exports = manifest.get("exports")
    if not isinstance(exports, list) or len(exports) == 0:
        errors.append("manifest 'exports' must be a non-empty list")
    abi = manifest.get("abi")
    if not isinstance(abi, dict) or not abi:
        errors.append("manifest 'abi' must be a non-empty object")
    anchors = manifest.get("theorem_anchors")
    if not isinstance(anchors, list) or len(anchors) == 0 or any(not isinstance(a, str) or not a.strip() for a in anchors):
        errors.append("manifest 'theorem_anchors' must be a non-empty list of strings")
    expected_lean_src_sha = manifest.get("lean_source_sha256")
    if not isinstance(expected_lean_src_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", expected_lean_src_sha):
        errors.append(f"missing/invalid 64-hex field 'lean_source_sha256': {expected_lean_src_sha!r}")

    # Static Lean source verification (always runs even if wasm binary is absent locally)
    lean_module = str(manifest.get("lean_module") or "")
    lean_rel = "formal/" + lean_module.replace(".", "/") + ".lean" if lean_module else ""
    lean_source_sha256: str | None = None
    lean_sources_checked = 0
    if lean_rel:
        lp = root / lean_rel
        if not lp.is_file():
            errors.append(f"referenced Lean module source missing: {lean_rel}")
        else:
            raw_lean = lp.read_bytes()
            lean_source_sha256 = hashlib.sha256(raw_lean).hexdigest()
            lean_sources_checked += 1
            lean_txt = raw_lean.decode("utf-8", errors="replace")
            if isinstance(anchors, list):
                for anchor in anchors:
                    if isinstance(anchor, str) and anchor.startswith(lean_module + "."):
                        decl_name = anchor[len(lean_module) + 1 :]
                        decl_re = re.compile(
                            rf"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|inductive|structure)\s+{re.escape(decl_name)}\b",
                            re.M,
                        )
                        if decl_name and not decl_re.search(lean_txt):
                            errors.append(f"theorem anchor {anchor!r} declaration line not found in {lean_rel}")

    # If the manifest also records explicit Lean source SHA-256 locks, verify every one statically.
    for map_key in ("lean_sources_sha256", "sources_sha256", "dao_sources_sha256"):
        smap = manifest.get(map_key)
        if isinstance(smap, dict):
            for srel, expected_sha in sorted(smap.items()):
                sp = root / str(srel)
                if not sp.is_file():
                    errors.append(f"{map_key}: missing Lean source {srel}")
                else:
                    actual_sha = hashlib.sha256(sp.read_bytes()).hexdigest()
                    lean_sources_checked += 1
                    if actual_sha != str(expected_sha):
                        errors.append(f"{map_key}: SHA-256 mismatch on {srel}")
    if isinstance(expected_lean_src_sha, str) and re.fullmatch(r"[0-9a-f]{64}", expected_lean_src_sha) and lean_source_sha256 is not None:
        if lean_source_sha256 != expected_lean_src_sha:
            errors.append(f"lean_source_sha256 mismatch on {lean_rel}")

    dist_rel = str(manifest.get("dist_relpath") or "")
    wasm = root / dist_rel if dist_rel else None
    if wasm is None or not wasm.is_file():
        if require_built_wasm:
            errors.append(f"binary_not_built_locally: required {dist_rel or 'wasm'} is missing")
        return {
            "ok": len(errors) == 0,
            "manifest_valid": len([e for e in errors if not e.startswith("binary_not_built_locally")]) == 0,
            "binary_present": False,
            "lean_source": lean_rel,
            "lean_source_sha256": lean_source_sha256,
            "lean_sources_checked": lean_sources_checked,
            "warning": "binary_not_built_locally" if not require_built_wasm else "",
            "errors": errors,
            "hint": f"emit with python3 -B -O {emit_script_rel} --out {dist_rel}",
        }

    try:
        data = wasm.read_bytes()
    except OSError as exc:
        errors.append(f"cannot read {dist_rel}: {exc}")
        return {"ok": False, "binary_present": True, "errors": errors}

    now = hashlib.sha256(data).hexdigest()
    if not data.startswith(b"\x00asm"):
        errors.append(f"{dist_rel} missing WASM magic header")
    if isinstance(size, int) and len(data) != size:
        errors.append(f"{dist_rel} byte length {len(data)} != manifest {size}")
    if isinstance(sha, str) and now != sha:
        errors.append(f"{dist_rel} sha256 {now} != manifest {sha}")
    return {
        "ok": len(errors) == 0,
        "manifest_valid": True,
        "binary_present": True,
        "bytes": len(data),
        "sha256": now,
        "lean_source": lean_rel,
        "lean_source_sha256": lean_source_sha256,
        "lean_sources_checked": lean_sources_checked,
        "errors": errors,
        "hint": "" if not errors else f"{dist_rel} differs from {manifest_rel}; see {emit_script_rel}",
    }


def check_verified_verdict_wasm(
    root: Path,
    *,
    require_built_wasm: bool = False,
) -> dict[str, Any]:
    """Always validate wen/spec/verified_verdict_wasm_manifest.json structure and its referenced
    Lean source(s) statically (never a silent no-op). When daoli_verified_verdict.wasm exists on
    disk, verify its exact byte length, WASM magic, and SHA-256; when absent, record an explicit
    warning (`binary_not_built_locally`) or hard FAIL if `require_built_wasm=True`."""
    return _check_verified_wasm_manifest(
        root,
        manifest_rel="wen/spec/verified_verdict_wasm_manifest.json",
        expected_schema="daoli-verified-verdict-wasm-manifest/v1",
        emit_script_rel="wen/scripts/emit_verified_verdict_wasm.py",
        require_built_wasm=require_built_wasm,
    )


def check_verified_gov_exec_wasm(
    root: Path,
    *,
    require_built_wasm: bool = False,
) -> dict[str, Any]:
    """Always validate wen/spec/verified_gov_exec_wasm_manifest.json structure and its referenced
    Lean source(s) statically (never a silent no-op). When daoli_verified_gov_exec.wasm exists on
    disk, verify its exact byte length, WASM magic, and SHA-256; when absent, record an explicit
    warning (`binary_not_built_locally`) or hard FAIL if `require_built_wasm=True`."""
    return _check_verified_wasm_manifest(
        root,
        manifest_rel="wen/spec/verified_gov_exec_wasm_manifest.json",
        expected_schema="daoli-verified-gov-exec-wasm-manifest/v1",
        emit_script_rel="wen/scripts/emit_verified_gov_exec_wasm.py",
        require_built_wasm=require_built_wasm,
    )


LIVE_CODE_FREEZE_PREFIXES: tuple[str, ...] = (
    "mirror/",
    "formal/Dao/",
    "wen/crates/",
    "wen/scripts/",
    "wen/spec/",
    "wen/atlas/",
)

_HEX64_RE: re.Pattern[str] = re.compile(r"^[0-9a-fA-F]{64}$")
_HEX40_RE: re.Pattern[str] = re.compile(r"^[0-9a-fA-F]{40}$")
_GIT_SHA_RE: re.Pattern[str] = re.compile(r"^[0-9a-fA-F]{7,40}$")


def _is_live_code_path(rel: str) -> bool:
    norm = rel.lstrip("./")
    return any(norm.startswith(pref) for pref in LIVE_CODE_FREEZE_PREFIXES)


def _find_working_tree_live_pins(obj: Any, path_prefix: str = "") -> list[dict[str, str]]:
    """Find any working-tree file-hash pin targeting LIVE_CODE_FREEZE_PREFIXES outside code_snapshot_pins."""
    hits: list[dict[str, str]] = []
    if isinstance(obj, dict):
        # Detect object form {"path": "mirror/...", "sha256": "<64hex>"}
        p_val = obj.get("path") or obj.get("file")
        h_val = obj.get("sha256") or obj.get("file_sha256") or obj.get("hash")
        if (
            isinstance(p_val, str)
            and _is_live_code_path(p_val)
            and isinstance(h_val, str)
            and _HEX64_RE.fullmatch(h_val)
        ):
            hits.append({"field": path_prefix or "(root)", "path": p_val})
        for k, v in obj.items():
            if path_prefix == "" and k == "code_snapshot_pins":
                continue
            sub_path = f"{path_prefix}.{k}" if path_prefix else str(k)
            if isinstance(k, str) and _is_live_code_path(k):
                if isinstance(v, str) and _HEX64_RE.fullmatch(v):
                    hits.append({"field": path_prefix or "(root)", "path": k})
                    continue
                if isinstance(v, dict) and any(
                    isinstance(v.get(hk), str) and _HEX64_RE.fullmatch(str(v.get(hk)))
                    for hk in ("sha256", "hash", "digest")
                ):
                    hits.append({"field": path_prefix or "(root)", "path": k})
                    continue
            hits.extend(_find_working_tree_live_pins(v, sub_path))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            hits.extend(_find_working_tree_live_pins(item, f"{path_prefix}[{idx}]"))
    return hits


def check_freeze_spec_live_code_guard(root: Path) -> dict[str, Any]:
    """Guard 1 (Disease 1): scan empirical/**/FREEZE-SPEC*.json.

    - FAIL if any working-tree hash dict pins live production/shared paths
      (mirror/, formal/Dao/, wen/crates/, wen/scripts/, wen/spec/, wen/atlas/).
    - Allow historical live-code pins ONLY inside `code_snapshot_pins`
      ({"git_commit": "<sha>", "verification_method": "git_show_sha256", "files": {...}}),
      and verify that `git_commit` exists and each `git show <git_commit>:<path>` SHA-256 matches.
    """
    root = root.resolve()
    emp_dir = root / "empirical"
    specs: list[Path] = []
    if emp_dir.is_dir():
        for dirpath, dirnames, filenames in os.walk(emp_dir):
            dirnames[:] = sorted(d for d in dirnames if d not in WALK_SKIP_DIRS)
            for fn in sorted(filenames):
                if fn.startswith("FREEZE-SPEC") and fn.endswith(".json"):
                    specs.append(Path(dirpath) / fn)

    has_git = (root / ".git").exists()
    commit_exists_cache: dict[str, bool] = {}
    git_blob_sha_cache: dict[tuple[str, str], str | None] = {}

    working_tree_violations: list[dict[str, str]] = []
    snapshot_errors: list[str] = []
    parse_errors: list[str] = []
    snapshot_pins_verified = 0

    with _GitBatchReader(root) as git_batch:
        def verify_commit(sha: str) -> bool:
            if sha not in commit_exists_cache:
                commit_exists_cache[sha] = git_batch.commit_exists(sha)
            return commit_exists_cache[sha]

        def git_show_sha256(commit: str, rel_path: str) -> str | None:
            key = (commit, rel_path)
            if key not in git_blob_sha_cache:
                git_blob_sha_cache[key] = git_batch.blob_sha256(commit, rel_path)
            return git_blob_sha_cache[key]

        for sp in specs:
            rel_spec = sp.relative_to(root).as_posix()
            try:
                data = json.loads(sp.read_text(encoding="utf-8"))
            except (OSError, ValueError) as exc:
                parse_errors.append(f"{rel_spec}: invalid JSON ({exc})")
                continue
            if not isinstance(data, dict):
                parse_errors.append(f"{rel_spec}: root must be a JSON object")
                continue

            for hit in _find_working_tree_live_pins(data):
                working_tree_violations.append(
                    {
                        "spec": rel_spec,
                        "field": hit["field"],
                        "path": hit["path"],
                    }
                )

            pins_raw = data.get("code_snapshot_pins")
            if pins_raw is not None:
                pin_blocks = pins_raw if isinstance(pins_raw, list) else [pins_raw]
                if not pin_blocks:
                    snapshot_errors.append(f"{rel_spec}: code_snapshot_pins must not be empty")
                for b_idx, block in enumerate(pin_blocks):
                    label = f"{rel_spec}:code_snapshot_pins[{b_idx}]"
                    if not isinstance(block, dict):
                        snapshot_errors.append(f"{label} must be a JSON object")
                        continue
                    commit = block.get("git_commit")
                    method = block.get("verification_method")
                    files_map = block.get("files")
                    if not isinstance(commit, str) or not _GIT_SHA_RE.fullmatch(commit):
                        snapshot_errors.append(f"{label} invalid git_commit: {commit!r}")
                        continue
                    if method != "git_show_sha256":
                        snapshot_errors.append(
                            f"{label} verification_method must be 'git_show_sha256', got {method!r}"
                        )
                        continue
                    if not isinstance(files_map, dict) or not files_map:
                        snapshot_errors.append(f"{label} 'files' must be a non-empty object")
                        continue
                    if not has_git:
                        snapshot_errors.append(
                            f"{label} cannot verify git_show_sha256 without .git"
                        )
                        continue
                    if not verify_commit(commit):
                        snapshot_errors.append(f"{label} git_commit {commit} not found in git history")
                        continue
                    for frel, expected_sha in sorted(files_map.items()):
                        if not isinstance(frel, str) or not frel.strip():
                            snapshot_errors.append(f"{label} invalid file key {frel!r}")
                            continue
                        if not isinstance(expected_sha, str) or not _HEX64_RE.fullmatch(expected_sha):
                            snapshot_errors.append(f"{label} invalid sha256 for {frel}: {expected_sha!r}")
                            continue
                        actual = git_show_sha256(commit, frel)
                        if actual is None:
                            snapshot_errors.append(f"{label} git show {commit}:{frel} failed")
                        elif actual != expected_sha.lower():
                            snapshot_errors.append(
                                f"{label} SHA-256 mismatch for {commit}:{frel} "
                                f"(actual={actual}, expected={expected_sha.lower()})"
                            )
                        else:
                            snapshot_pins_verified += 1

    ok = (
        len(working_tree_violations) == 0
        and len(snapshot_errors) == 0
        and len(parse_errors) == 0
    )
    return {
        "ok": ok,
        "specs_scanned": len(specs),
        "working_tree_live_pin_violations_count": len(working_tree_violations),
        "working_tree_live_pin_violations": working_tree_violations[:30],
        "code_snapshot_pins_verified": snapshot_pins_verified,
        "snapshot_errors": snapshot_errors[:30],
        "parse_errors": parse_errors[:20],
    }


FREEZE_BASELINE_REL: str = ".github/ci/freeze-baseline.json"


def _freeze_specs(root: Path) -> list[str]:
    return sorted(
        p.relative_to(root).as_posix()
        for p in (root / "empirical").rglob("FREEZE-SPEC*.json")
        if not WALK_SKIP_DIRS & set(p.relative_to(root).parts)
    )


def _load_freeze_baseline(root: Path) -> dict[str, dict[str, Any]]:
    data = json.loads((root / FREEZE_BASELINE_REL).read_text(encoding="utf-8"))
    specs = data["specs"]
    if not isinstance(specs, dict) or not specs:
        raise ValueError("no specs listed")
    return specs


def check_frozen_spec_files(root: Path) -> dict[str, Any]:
    """Hash every file that a FREEZE-SPEC locks, in the tree as it is now.

    This needs no Git range, so it also holds for a change that was committed long ago. A locked
    file that is absent fails unless the baseline already recorded it as absent.
    """
    if str(_SCRIPT_ROOT) not in sys.path:
        sys.path.insert(0, str(_SCRIPT_ROOT))
    from mirror.freeze_locks import verify_freeze_spec

    errors: list[str] = []
    verified = 0
    try:
        baseline = _load_freeze_baseline(root)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return {"ok": False, "errors": [f"cannot read {FREEZE_BASELINE_REL}: {exc}"]}
    specs = _freeze_specs(root)
    errors += [f"{rel}: this freeze was removed" for rel in sorted(set(baseline) - set(specs))]

    def _verify_one(rel: str) -> tuple[Any, Exception | None]:
        try:
            return verify_freeze_spec(root / rel, root), None
        except (OSError, ValueError) as exc:
            return None, exc

    if len(specs) > 1:
        with ThreadPoolExecutor(max_workers=4) as pool:
            reports = list(pool.map(_verify_one, specs))
    else:
        reports = [_verify_one(rel) for rel in specs]

    for rel, (report, exc) in zip(specs, reports):
        known = baseline.get(rel, {})
        if exc is not None:
            errors.append(f"{rel}: unreadable ({exc})")
            continue
        if rel in baseline and report.spec_sha256 != known.get("sha256"):
            errors.append(f"{rel}: the freeze itself changed. Restore it, or declare the re-freeze by "
                          f"recording its new SHA-256 in {FREEZE_BASELINE_REL}")
        verified += report.total_verified
        errors += [f"{rel}: {e.key} does not match its frozen SHA-256" for e in report.mismatched]
        absent = {e.key: e.reason for e in (*report.missing_required, *report.ambiguous, *report.malformed)}
        errors += [f"{rel}: {key} is locked but absent or unreadable ({absent[key]})"
                   for key in sorted(set(absent) - set(known.get("not_in_tree", [])))]
        if report.unsupported_layout and not known.get("no_file_hashes"):
            errors.append(f"{rel}: {', '.join(report.unsupported_layout)}")
    if verified == 0:
        errors.append("no locked file was checked")
    return {"ok": not errors, "specs": len(specs), "locked_files_verified": verified,
            "errors_count": len(errors), "errors": errors[:40]}


def _is_result_path(rel: str) -> bool:
    """`rel` is relative to the study folder."""
    name = rel.rsplit("/", 1)[-1]
    if name.startswith(".") or name.endswith((".py", ".mjs", ".js", ".sh", ".lean")):
        return False
    return (any(part in ("results", "runs") for part in rel.split("/")[:-1]) or name == "status.json"
            or re.search(r"(?:^|[_-])(?:results?|reports?|receipts?)(?=[._-]|$)", name, re.I) is not None)


def _new_study_errors(
    root: Path,
    rel: str,
    *,
    git_batch: _GitBatchReader | None = None,
    ancestor_cache: dict[str, bool] | None = None,
    baseline_entry: dict[str, Any] | None = None,
) -> list[str]:
    study = rel.rsplit("/", 1)[0]
    try:
        spec = json.loads((root / rel).read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return [f"{rel}: unreadable ({exc})"]
    if not isinstance(spec, dict):
        return [f"{rel}: must be a JSON object"]
    errors: list[str] = []

    def is_ancestor(commit: str) -> bool:
        if ancestor_cache is not None and commit in ancestor_cache:
            return ancestor_cache[commit]
        ok = _git(root, "merge-base", "--is-ancestor", commit, "HEAD")[0] == 0
        if ancestor_cache is not None:
            ancestor_cache[commit] = ok
        return ok

    def git_show_sha256(commit: str, frel: str) -> str | None:
        if git_batch is not None:
            return git_batch.blob_sha256(commit, frel)
        with _GitBatchReader(root) as tmp_batch:
            return tmp_batch.blob_sha256(commit, frel)

    # 1. The live code under test, as a commit. check_freeze_spec_live_code_guard checks the hashes
    #    for specs carrying code_snapshot_pins directly; a baseline code_pin_addendum (allowed only
    #    when check_order is True) is verified in full right here.
    pins = spec.get("code_snapshot_pins")
    reason = spec.get("no_live_code_reason")
    using_addendum = False
    if not pins and not (isinstance(reason, str) and reason.strip()):
        addendum = (
            baseline_entry.get("code_pin_addendum")
            if isinstance(baseline_entry, dict) and baseline_entry.get("check_order") is True
            else None
        )
        if isinstance(addendum, dict):
            using_addendum = True
            pins = addendum.get("code_snapshot_pins")
            reason = addendum.get("no_live_code_reason")

    if pins:
        for b_idx, block in enumerate(pins if isinstance(pins, list) else [pins]):
            if not using_addendum:
                commit = block.get("git_commit") if isinstance(block, dict) else None
                if not isinstance(commit, str) or not is_ancestor(commit):
                    errors.append(f"{rel}: code_snapshot_pins commit {commit!r} is not in the history of HEAD")
                continue
            label = f"{rel}:code_pin_addendum.code_snapshot_pins[{b_idx}]"
            if not isinstance(block, dict):
                errors.append(f"{label} must be a JSON object")
                continue
            commit = block.get("git_commit")
            commit_ok = False
            if not isinstance(commit, str) or not _HEX40_RE.fullmatch(commit):
                errors.append(f"{label} commit {commit!r} must be a 40-hex commit SHA")
            elif not is_ancestor(commit):
                errors.append(f"{label} commit {commit!r} is not in the history of HEAD")
            else:
                commit_ok = True
            method = block.get("verification_method")
            if method != "git_show_sha256":
                errors.append(
                    f"{label} verification_method must be 'git_show_sha256', got {method!r}"
                )
            files_map = block.get("files")
            if not isinstance(files_map, dict) or not files_map:
                errors.append(f"{label} 'files' must be a non-empty object")
                continue
            if not commit_ok:
                continue
            for frel, expected_sha in sorted(files_map.items()):
                if not isinstance(frel, str) or not frel.strip():
                    errors.append(f"{label} invalid file key {frel!r}")
                    continue
                if not isinstance(expected_sha, str) or not _HEX64_RE.fullmatch(expected_sha):
                    errors.append(f"{label} invalid sha256 for {frel}: {expected_sha!r}")
                    continue
                actual = git_show_sha256(commit, frel)
                if actual is None:
                    errors.append(f"{label} git show {commit}:{frel} failed")
                elif actual != expected_sha.lower():
                    errors.append(
                        f"{label} SHA-256 mismatch for {commit}:{frel} "
                        f"(actual={actual}, expected={expected_sha.lower()})"
                    )
    elif isinstance(reason, str) and reason.strip():
        users = sorted(
            p.relative_to(root).as_posix() for p in (root / study).rglob("*.py")
            if re.search(r"^\s*(?:from|import)\s+(?:mirror|formal|wen)\b", p.read_text("utf-8", "replace"), re.M)
        )
        errors += [f"{rel}: says it tests no live code, but {p} imports it" for p in users]
    else:
        errors.append(
            f"{rel}: record the commit of the live code under test in code_snapshot_pins, "
            "or say in no_live_code_reason why there is none"
        )

    # 2. The freeze as it stands now must be in Git before the commit that first adds each result.
    blob_cache: dict[str, str] = {}

    def resolve_blob(spec_ref: str) -> str:
        if spec_ref not in blob_cache:
            if git_batch is not None:
                info = git_batch.resolve_oid(spec_ref)
                blob_cache[spec_ref] = info[0] if info is not None else ""
            else:
                blob_cache[spec_ref] = _git(root, "rev-parse", "--verify", spec_ref)[1].strip()
        return blob_cache[spec_ref]

    frozen_blob = resolve_blob(f"HEAD:{rel}")
    on_disk = [
        p.relative_to(root / study).as_posix() for p in (root / study).rglob("*") if p.is_file()
    ]
    results = sorted(f"{study}/{r}" for r in on_disk if _is_result_path(r))
    if not frozen_blob:
        return [*errors, f"{rel}: results exist but the freeze is not committed"] if results else errors
    raw_spec = (root / rel).read_bytes()
    disk_blob = hashlib.sha1(b"blob %d\0" % len(raw_spec) + raw_spec, usedforsecurity=False).hexdigest()
    if disk_blob != frozen_blob:
        errors.append(f"{rel}: the freeze was edited after it was committed")
    rc, log, err = _git(root, "log", "--full-history", "--no-renames", "--diff-filter=A", "-c", "--name-only",
                        "--format=%x01%H %P", "HEAD", "--", study)
    if rc != 0:
        return [*errors, f"{rel}: git log failed: {err.strip()}"]
    added = set()
    for block in log.split("\x01")[1:]:
        head, _, names = block.partition("\n")
        commit, *parents = head.split()
        for path in filter(None, names.split("\n")):
            if not path.startswith(study + "/") or not _is_result_path(path[len(study) + 1:]):
                continue
            added.add(path)
            # A merge is listed only for a file that none of its parents has.
            before = {resolve_blob(f"{parent}:{rel}") for parent in parents}
            if frozen_blob not in before:
                errors.append(f"{rel}: {path} was added in {commit[:12]}, before this freeze was committed "
                              "or in the same commit, or the freeze changed later")
    tracked = set(_git(root, "ls-files", "--", study)[1].splitlines())
    errors += [f"{rel}: no commit adds {path}, so its order cannot be read"
               for path in results if path in tracked and path not in added]
    return errors


def check_new_study_freeze_order(root: Path) -> dict[str, Any]:
    """A study added after the baseline commits its freeze first, then its results, and says which
    commit of the live code it tests.

    Git shows the order of writing, not when the data were first seen. A folder with results and no
    FREEZE-SPEC is not covered. A new study may stand in the baseline to declare a withheld file, with
    `"check_order": true`; without that flag it counts in `exempt_specs`. A study with several stages gives each stage its own folder.
    Results are found by name: a results/ or runs/ folder, status.json, or a file name with the word
    result, report or receipt. Results under another name are not seen.
    """
    try:
        baseline = _load_freeze_baseline(root)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return {"ok": False, "errors": [f"cannot read {FREEZE_BASELINE_REL}: {exc}"]}
    exempt = {rel for rel, entry in baseline.items() if entry.get("check_order") is not True}
    new = [rel for rel in _freeze_specs(root) if rel not in exempt]
    errors: list[str] = [
        f"{rel}: code_pin_addendum requires \"check_order\": true in {FREEZE_BASELINE_REL}"
        for rel, entry in sorted(baseline.items())
        if "code_pin_addendum" in entry and entry.get("check_order") is not True
    ]
    if new:
        rc, shallow, _ = _git(root, "rev-parse", "--is-shallow-repository")
        if rc != 0 or shallow.strip() != "false":
            errors.append("the order of freeze and results needs the full Git history (fetch-depth: 0)")
        else:
            ancestor_cache: dict[str, bool] = {}
            with _GitBatchReader(root) as git_batch:
                for rel in new:
                    errors += _new_study_errors(
                        root,
                        rel,
                        git_batch=git_batch,
                        ancestor_cache=ancestor_cache,
                        baseline_entry=baseline.get(rel),
                    )
    return {"ok": not errors, "new_specs": new, "exempt_specs": len(exempt), "errors_count": len(errors), "errors": errors[:40]}


def check_doc_ssot_sync(root: Path) -> dict[str, Any]:
    """Guard 2 (Disease 2): run formal/scripts/sync_formal_docs.py --check."""
    script = root / "formal" / "scripts" / "sync_formal_docs.py"
    if not script.is_file():
        return {"ok": False, "error": f"missing {script.relative_to(root).as_posix()}"}
    ok, rc, tail = run_cmd(
        [sys.executable, "-B", "-O", str(script), "--check", "--root", str(root)],
        cwd=root,
        timeout_s=120,
    )
    return {"ok": ok, "rc": rc, "tail": tail}


_INVALID_PASSED_STATUS_VERDICTS: frozenset[str] = frozenset(
    {"PARTIAL", "DEFEATED", "INCONCLUSIVE", "QUARANTINED", "WITHDRAW", "MIXED"}
)

# Historical pre-schema empirical directories (2026-12-05..2026-12-15) that
# predate empirical-verdict-manifest/v1 status.json and carry no ERRATUM.md.
_HISTORICAL_PRE_SCHEMA_PASSED_DIRS: frozenset[str] = frozenset(
    {
        "empirical/agents/real-trace-pipeline",
        "empirical/synthetic/ex8-paraphrase-canonical-lab",
        "empirical/synthetic/inquiry-inheritance/alignment",
        "empirical/synthetic/inquiry-inheritance/before-reserving",
        "empirical/synthetic/inquiry-inheritance/before-reserving/asking/during",
        "empirical/synthetic/inquiry-inheritance/feedback",
        "empirical/synthetic/inquiry-inheritance/forms",
        "empirical/synthetic/inquiry-inheritance/questions",
        "empirical/synthetic/inquiry-inheritance/renewal",
        "empirical/synthetic/learning-opportunities/readback",
        "empirical/synthetic/multipolar-airgap-bootstrap",
        "empirical/synthetic/prospective-daoli-neural-guard",
    }
)


def check_doc_contract_anti_drift(root: Path) -> dict[str, Any]:
    """Lightweight static anti-drift checks:
    (a) docs/LOOP-NOTES.md has no stale '92 contracts' and matches formal/layers.toml
        [[declaration_contracts]] count.
    (b) docs/TCB-ASSUMPTIONS.zh.md & docs/design/TCB-THREAT-MODEL.zh.md match
        formal/layers.toml contract count and formal/INDEX.md total .lean count.
    (c) empirical/TESTS.md unqualified '## Passed' table (before any '### '
        subsection) has zero entries whose linked/sibling directory contains
        ERRATUM.md, has status.json overall_verdict in
        PARTIAL/DEFEATED/INCONCLUSIVE/QUARANTINED/WITHDRAW/MIXED, or lacks
        status.json outside _HISTORICAL_PRE_SCHEMA_PASSED_DIRS.
    """
    root = root.resolve()
    errors: list[str] = []

    layers_path = root / "formal" / "layers.toml"
    index_path = root / "formal" / "INDEX.md"
    expected_contracts: int | None = None
    expected_lean_total: int | None = None

    if not layers_path.is_file():
        errors.append("missing formal/layers.toml")
    else:
        try:
            layers = tomllib.loads(layers_path.read_text(encoding="utf-8"))
            dcs = layers.get("declaration_contracts", [])
            expected_contracts = len(dcs) if isinstance(dcs, list) else None
        except (OSError, ValueError) as exc:
            errors.append(f"cannot parse formal/layers.toml: {exc}")

    if not index_path.is_file():
        errors.append("missing formal/INDEX.md")
    else:
        idx_txt = index_path.read_text(encoding="utf-8", errors="replace")
        m_total = re.search(r"Total `\.lean` files under `formal/Dao/`: `(\d+)`", idx_txt)
        if m_total:
            expected_lean_total = int(m_total.group(1))
        else:
            errors.append("formal/INDEX.md: missing total .lean count line")

    # (a) docs/LOOP-NOTES.md
    auto_marker_re = re.compile(r"<!-- /?auto:[a-z0-9_]+ -->")
    loop_notes_path = root / "docs" / "LOOP-NOTES.md"
    if not loop_notes_path.is_file():
        errors.append("missing docs/LOOP-NOTES.md")
    else:
        ln_txt = auto_marker_re.sub(
            "", loop_notes_path.read_text(encoding="utf-8", errors="replace")
        )
        if re.search(r"\b92\s+contracts\b", ln_txt, re.I):
            errors.append("docs/LOOP-NOTES.md contains stale '92 contracts'")
        if expected_contracts is not None:
            ln_matches = [
                int(m.group(1))
                for m in re.finditer(r"`?(\d+)`?\s*`?\[\[declaration_contracts\]\]`?", ln_txt)
            ]
            ln_matches.extend(
                int(m.group(1))
                for m in re.finditer(r"Axioms\.lean\s*\(\s*(\d+)\s+contracts\s*\)", ln_txt, re.I)
            )
            for found in ln_matches:
                if found != expected_contracts:
                    errors.append(
                        f"docs/LOOP-NOTES.md contract count {found} != formal/layers.toml {expected_contracts}"
                    )

    # (b) docs/TCB-ASSUMPTIONS.zh.md & docs/design/TCB-THREAT-MODEL.zh.md
    for doc_rel in ("docs/TCB-ASSUMPTIONS.zh.md", "docs/design/TCB-THREAT-MODEL.zh.md"):
        doc_path = root / doc_rel
        if not doc_path.is_file():
            errors.append(f"missing {doc_rel}")
            continue
        dtxt = auto_marker_re.sub("", doc_path.read_text(encoding="utf-8", errors="replace"))
        if re.search(r"`?92`?\s*(?:contracts|条\s*声明契约)", dtxt, re.I):
            errors.append(f"{doc_rel} contains stale 92 contracts count")
        if expected_contracts is not None:
            c_vals = [
                int(next(g for g in m.groups() if g is not None))
                for m in re.finditer(r"(?:\*\*`?(\d+)`?\*\*|`(\d+)`|(\d+))\s*条\s*(?:`\[\[declaration_contracts\]\]`|声明契约)", dtxt)
            ]
            for found in c_vals:
                if found != expected_contracts:
                    errors.append(
                        f"{doc_rel} contract count {found} != formal/layers.toml {expected_contracts}"
                    )
            if not c_vals:
                errors.append(f"{doc_rel} missing declaration contract count")
        if expected_lean_total is not None:
            l_vals = [
                int(next(g for g in m.groups() if g is not None))
                for m in re.finditer(
                    r"formal/Dao/`?\s*(?:共\s*)?(?:\*\*`?(\d+)`?\*\*|`(\d+)`|(\d+))\s*个\s*`?\.lean`?",
                    dtxt,
                )
            ]
            for found in l_vals:
                if found != expected_lean_total:
                    errors.append(
                        f"{doc_rel} .lean count {found} != formal/INDEX.md {expected_lean_total}"
                    )
            if doc_rel == "docs/TCB-ASSUMPTIONS.zh.md" and not l_vals:
                errors.append(f"{doc_rel} missing formal/Dao/ total .lean count")

    # (c) empirical/TESTS.md unqualified ## Passed and empirical/TESTS.zh.md unqualified ## 通过
    #     vs ERRATUM.md & status.json
    empirical_root = (root / "empirical").resolve()
    passed_checked = 0
    ledger_specs = (
        ("empirical/TESTS.md", "Passed", "Test"),
        ("empirical/TESTS.zh.md", "通过", "检验"),
    )
    for ledger_rel, target_section, header_col in ledger_specs:
        ledger_path = root / ledger_rel
        if not ledger_path.is_file():
            errors.append(f"missing {ledger_rel}")
            continue
        t_txt = ledger_path.read_text(encoding="utf-8", errors="replace")
        section: str | None = None
        subsection: str | None = None
        for lineno, raw_line in enumerate(t_txt.splitlines(), 1):
            stripped = raw_line.strip()
            if stripped.startswith("## "):
                section = stripped[3:].strip()
                subsection = None
                continue
            if stripped.startswith("### "):
                subsection = stripped[4:].strip()
                continue
            if section != target_section or subsection is not None or not stripped.startswith("|"):
                continue
            cells = [c.strip() for c in stripped.strip("|").split("|")]
            if not cells or cells[0] == header_col or all(
                re.fullmatch(r":?-{3,}:?", c.replace(" ", "")) for c in cells
            ):
                continue
            seen_dirs: set[Path] = set()
            for m_link in re.finditer(r"\]\(([^)#]+\.md)(?:#[^)]*)?\)", stripped):
                rel = m_link.group(1)
                if rel.startswith(("http://", "https://", "/")):
                    continue
                target_md = (empirical_root / rel).resolve()
                study_dir = target_md.parent
                if study_dir in seen_dirs:
                    continue
                seen_dirs.add(study_dir)
                try:
                    rel_dir = study_dir.relative_to(root).as_posix()
                except ValueError:
                    rel_dir = str(study_dir)
                try:
                    study_dir.relative_to(empirical_root)
                    in_empirical = True
                except ValueError:
                    in_empirical = False

                if (study_dir / "ERRATUM.md").is_file():
                    errors.append(
                        f"{ledger_rel}:{lineno}: entry under unqualified '## {target_section}' links to directory with ERRATUM.md ({rel_dir})"
                    )

                status_path = study_dir / "status.json"
                if not status_path.is_file():
                    if in_empirical and study_dir.is_dir() and rel_dir not in _HISTORICAL_PRE_SCHEMA_PASSED_DIRS:
                        errors.append(
                            f"{ledger_rel}:{lineno}: entry under unqualified '## {target_section}' is missing status.json ({rel_dir})"
                        )
                    continue
                try:
                    status_data = json.loads(status_path.read_text(encoding="utf-8"))
                except (OSError, ValueError) as exc:
                    errors.append(f"{ledger_rel}:{lineno}: unreadable {status_path.name}: {exc}")
                    continue
                if not isinstance(status_data, dict):
                    errors.append(f"{ledger_rel}:{lineno}: non-object {status_path.name} ({rel_dir})")
                    continue
                verdict = status_data.get("overall_verdict")
                passed_checked += 1
                if isinstance(verdict, str) and verdict.upper() in _INVALID_PASSED_STATUS_VERDICTS:
                    errors.append(
                        f"{ledger_rel}:{lineno}: entry under unqualified '## {target_section}' has status.json overall_verdict={verdict!r} ({rel})"
                    )

    return {
        "ok": len(errors) == 0,
        "expected_contracts": expected_contracts,
        "expected_lean_total": expected_lean_total,
        "passed_status_checked": passed_checked,
        "errors": errors,
    }


_TRIAL_ANCHOR_RE: re.Pattern[str] = re.compile(r'<a\s+id="(trial-[^"]+)"\s*></a>')
_BOLD_TRIAL_RE: re.Pattern[str] = re.compile(r"\*\*([^*]+)\*\*")

_TESTS_EN_LEAD_SECTION_MAP: dict[str, str] = {
    "failed": "Failed",
    "mixed": "Mixed",
    "refused before scoring": "Refused before scoring",
    "decided nothing": "Decided nothing",
    "partly passed": "Partly passed",
    "not rejected": "Not rejected",
    "passed": "Passed",
    "decided by a registered rule": "Decided by a registered rule",
    "reported without a verdict": "Reported without a verdict",
    "frozen, not run": "Frozen, not run",
    "held": "Held",
    "dropped": "Dropped",
    "no prediction of the account": "No prediction of the account",
}

_TESTS_ZH_SCORED_SECTIONS: tuple[str, ...] = (
    "未通过",
    "有通过，有未通过",
    "评分之前被拒绝",
    "什么也没有判定",
    "部分通过",
    "未被拒绝",
    "通过",
    "由登记的规则判定",
)

_TESTS_ZH_TO_EN_SCORED: dict[str, str] = {
    "未通过": "Failed",
    "有通过，有未通过": "Mixed",
    "评分之前被拒绝": "Refused before scoring",
    "什么也没有判定": "Decided nothing",
    "部分通过": "Partly passed",
    "未被拒绝": "Not rejected",
    "通过": "Passed",
    "由登记的规则判定": "Decided by a registered rule",
}


def _parse_tests_ledger_file(
    path: Path,
    *,
    skip_sections: frozenset[str],
    header_first_col: str,
) -> dict[str, Any]:
    text = path.read_text(encoding="utf-8", errors="replace")
    section: str | None = None
    section_counts: dict[str, int] = {}
    anchors_seen: dict[str, list[int]] = {}
    trials_seen: dict[str, list[tuple[int, str]]] = {}

    for lineno, raw_line in enumerate(text.splitlines(), 1):
        for anchor in _TRIAL_ANCHOR_RE.findall(raw_line):
            anchors_seen.setdefault(anchor, []).append(lineno)
        stripped = raw_line.strip()
        if stripped.startswith("## "):
            section = stripped[3:].strip()
            if section not in skip_sections and not section.startswith(
                ("Reanalysis", "已发表材料的再分析")
            ):
                section_counts.setdefault(section, 0)
            continue
        if (
            section is None
            or section in skip_sections
            or section.startswith(("Reanalysis", "已发表材料的再分析"))
        ):
            continue
        if not stripped.startswith("|"):
            continue
        cells = [c.strip() for c in stripped.strip("|").split("|")]
        if not cells:
            continue
        if cells[0] == header_first_col or all(re.fullmatch(r":?-{3,}:?", c.replace(" ", "")) for c in cells):
            continue
        section_counts[section] = section_counts.get(section, 0) + 1
        m_bold = _BOLD_TRIAL_RE.search(cells[0])
        trial_id = m_bold.group(1).strip() if m_bold else cells[0]
        trials_seen.setdefault(trial_id, []).append((lineno, section))

    dup_anchors = {k: v for k, v in anchors_seen.items() if len(v) > 1}
    dup_trials = {k: v for k, v in trials_seen.items() if len(v) > 1}
    return {
        "text": text,
        "section_counts": section_counts,
        "unique_anchors": len(anchors_seen),
        "duplicate_anchors": dup_anchors,
        "duplicate_trials": dup_trials,
    }


def check_tests_ledger_integrity(root: Path) -> dict[str, Any]:
    """Guard 3 (Disease 3): parse empirical/TESTS.md & empirical/TESTS.zh.md.

    FAIL on any duplicate `<a id="trial-...">` anchor, any duplicate trial ID across tables,
    or any mismatch between the lead summary counts and actual parsed table row counts.
    """
    root = root.resolve()
    en_path = root / "empirical" / "TESTS.md"
    zh_path = root / "empirical" / "TESTS.zh.md"
    errors: list[str] = []

    if not en_path.is_file():
        errors.append("missing empirical/TESTS.md")
    if not zh_path.is_file():
        errors.append("missing empirical/TESTS.zh.md")
    if errors:
        return {"ok": False, "errors": errors}

    en = _parse_tests_ledger_file(
        en_path, skip_sections=frozenset({"By thesis"}), header_first_col="Test"
    )
    zh = _parse_tests_ledger_file(
        zh_path, skip_sections=frozenset({"按论题"}), header_first_col="检验"
    )

    for label, parsed in (("empirical/TESTS.md", en), ("empirical/TESTS.zh.md", zh)):
        if parsed["duplicate_anchors"]:
            for anc, lines in sorted(parsed["duplicate_anchors"].items()):
                errors.append(f"{label}: duplicate anchor {anc!r} at lines {lines}")
        if parsed["duplicate_trials"]:
            for tid, locs in sorted(parsed["duplicate_trials"].items()):
                errors.append(f"{label}: duplicate trial {tid!r} ({len(locs)} occurrences)")

    # Validate TESTS.md lead summary counts against exact parsed section row counts
    en_lead_total: int | None = None
    en_lead_counts: dict[str, int] = {}
    m_en = re.search(r"There are (\d+) entries \(([^)]+)\)", en["text"])
    if not m_en:
        errors.append("empirical/TESTS.md: missing lead summary count line 'There are N entries (...)'")
    else:
        en_lead_total = int(m_en.group(1))
        for part in m_en.group(2).split(";"):
            pm = re.match(r"^\s*(\d+)\s+(.+?)\s*$", part)
            if not pm:
                errors.append(f"empirical/TESTS.md: unparseable lead count clause {part!r}")
                continue
            cnt = int(pm.group(1))
            key = pm.group(2).strip().lower()
            sec_name = _TESTS_EN_LEAD_SECTION_MAP.get(key)
            if sec_name is None:
                errors.append(f"empirical/TESTS.md: unknown lead category {key!r}")
                continue
            en_lead_counts[sec_name] = cnt
        if sum(en_lead_counts.values()) != en_lead_total:
            errors.append(
                f"empirical/TESTS.md: lead total {en_lead_total} != sum of lead breakdown {sum(en_lead_counts.values())}"
            )
        parsed_total_en = sum(en["section_counts"].get(sec, 0) for sec in _TESTS_EN_LEAD_SECTION_MAP.values())
        if parsed_total_en != en_lead_total:
            errors.append(
                f"empirical/TESTS.md: parsed total rows {parsed_total_en} != lead total {en_lead_total}"
            )
        for sec, expected in en_lead_counts.items():
            actual = en["section_counts"].get(sec, 0)
            if actual != expected:
                errors.append(
                    f"empirical/TESTS.md: section {sec!r} has {actual} rows, lead claims {expected}"
                )

    # Validate TESTS.zh.md lead summary counts against exact parsed scored section row counts
    zh_scored_total: int | None = None
    zh_all_total: int | None = None
    zh_lead_counts: dict[str, int] = {}
    m_zh = re.search(r"已经评分的\s*(\d+)\s*项[^（]*（全部\s*(\d+)\s*项中：([^）]+)）", zh["text"])
    if not m_zh:
        errors.append("empirical/TESTS.zh.md: missing lead summary count line")
    else:
        zh_scored_total = int(m_zh.group(1))
        zh_all_total = int(m_zh.group(2))
        for cat, num in re.findall(r"「([^」]+)」\s*(\d+)", m_zh.group(3)):
            zh_lead_counts[cat] = int(num)
        scored_lead_sum = sum(zh_lead_counts.get(s, 0) for s in _TESTS_ZH_SCORED_SECTIONS)
        if scored_lead_sum != zh_scored_total:
            errors.append(
                f"empirical/TESTS.zh.md: lead scored total {zh_scored_total} != sum of 8 scored categories {scored_lead_sum}"
            )
        if sum(zh_lead_counts.values()) != zh_all_total:
            errors.append(
                f"empirical/TESTS.zh.md: lead overall total {zh_all_total} != sum of all 13 categories {sum(zh_lead_counts.values())}"
            )
        parsed_scored_zh = sum(zh["section_counts"].get(s, 0) for s in _TESTS_ZH_SCORED_SECTIONS)
        if parsed_scored_zh != zh_scored_total:
            errors.append(
                f"empirical/TESTS.zh.md: parsed scored rows {parsed_scored_zh} != lead scored total {zh_scored_total}"
            )
        for sec in _TESTS_ZH_SCORED_SECTIONS:
            expected = zh_lead_counts.get(sec)
            actual = zh["section_counts"].get(sec, 0)
            if expected is None:
                errors.append(f"empirical/TESTS.zh.md: missing lead count for {sec!r}")
            elif actual != expected:
                errors.append(
                    f"empirical/TESTS.zh.md: section {sec!r} has {actual} rows, lead claims {expected}"
                )

    # Cross-language parity check
    if en_lead_total is not None and zh_all_total is not None and en_lead_total != zh_all_total:
        errors.append(
            f"TESTS.md total ({en_lead_total}) != TESTS.zh.md total ({zh_all_total})"
        )
    for zh_sec, en_sec in _TESTS_ZH_TO_EN_SCORED.items():
        if zh["section_counts"].get(zh_sec) != en["section_counts"].get(en_sec):
            errors.append(
                f"cross-language row count mismatch: TESTS.md {en_sec!r}={en['section_counts'].get(en_sec)} "
                f"!= TESTS.zh.md {zh_sec!r}={zh['section_counts'].get(zh_sec)}"
            )

    return {
        "ok": len(errors) == 0,
        "en_total_rows": sum(en["section_counts"].values()),
        "en_lead_total": en_lead_total,
        "en_unique_anchors": en["unique_anchors"],
        "zh_scored_rows": sum(zh["section_counts"].get(s, 0) for s in _TESTS_ZH_SCORED_SECTIONS),
        "zh_lead_total": zh_all_total,
        "zh_unique_anchors": zh["unique_anchors"],
        "errors": errors[:30],
    }


def check_nanoda_receipts(root: Path) -> dict[str, Any]:
    """Guard 4 (Disease 3): non-vacuous nanoda-receipts-v3 integrity check.

    Fails whenever generate_receipts.py --check exits non-zero, lacks the PASS marker,
    or reports 0 modules verified and current.
    """
    nanoda_script = root / "empirical" / "mirror" / "nanoda-receipts-v3" / "generate_receipts.py"
    if not nanoda_script.is_file():
        return {"ok": False, "error": f"missing {nanoda_script}"}
    ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(nanoda_script), "--check"], cwd=root)
    marker = "nanoda-receipts-v3: PASS" in tail
    m_cur = re.search(r"nanoda-receipts-v3:\s+PASS\s+\((\d+)\s+modules?\s+verified\s+and\s+current", tail)
    verified_current = int(m_cur.group(1)) if m_cur else 0
    non_vacuous = verified_current > 0
    return {
        "ok": ok and marker and non_vacuous,
        "rc": rc,
        "pass_marker": marker,
        "verified_current": verified_current,
        "tail": tail,
    }


HOST_PATH_SCAN_DIRS: tuple[str, ...] = ("wen", "mirror", "formal", "docs", "empirical")
_URL_STRIP_RE: re.Pattern[str] = re.compile(r"https?://\S+")
_HOST_PATH_RE: re.Pattern[str] = re.compile(r"(?<![A-Za-z0-9._-])/(?:Users|home)/([A-Za-z0-9._-]+)/")
_HOST_PATH_SKIP_FILES: frozenset[str] = frozenset(
    {
        "wen/scripts/cutover_verify.py",
        "wen/tests/test_cutover_verify_guards.py",
    }
)
# Exact set-subtraction grandfather list for pre-existing historical audit reports & frozen
# empirical result logs under docs/ and empirical/ only. Zero entries permitted in wen/,
# formal/, or mirror/. Any new or unlisted file containing /Users/<user>/ or /home/<user>/ fails.
GRANDFATHERED_HOST_PATH_FILES: frozenset[str] = frozenset(
    {
        "docs/design/GENERATIVE-ALIGNMENT-UNIFIED.zh.md",
        "docs/design/LIVING-INQUIRY-WHOLE-PICTURE.zh.md",
        "docs/design/formal-spine-review/SPINE-AUDIT-2026-12-22.zh.md",
        "docs/design/nature-of-wen/08-slice2-admission-test.zh.md",
        "history/design-archive/nature-of-wen/15-deep-review-astra.zh.md",
        "history/design-archive/nature-of-wen/18-v2-review-astra.zh.md",
        "history/design-archive/nature-of-wen/21-v3-review-astra.zh.md",
        "history/design-archive/nature-of-wen/24-v4-review-claude-opus.zh.md",
        "history/design-archive/nature-of-wen/25-v4-review-astra.zh.md",
        "history/design-archive/nature-of-wen/29-worktree-cleanup-audit.zh.md",
        "history/design-archive/nature-of-wen/34-option-a-plus-astra-audit.zh.md",
        "history/design-archive/nature-of-wen/36-dual-track-astra-audit.zh.md",
        "history/design-archive/nature-of-wen/39-native-m1-live-loop.zh.md",
        "docs/design/unified-dynamics-foundation/docs/04_adversarial_audit_and_redteam.md",
        "docs/design/unified-dynamics-foundation/docs/05_phase3_final_verification.md",
        "docs/design/unified-dynamics-foundation/docs/07_capstone_final_audit.md",
        "docs/design/unified-dynamics-foundation/reports/02_frontier_advancement_report.md",
        "docs/design/unified-dynamics-foundation/reports/03_preprint_and_sandbox_deliverables.md",
        "docs/design/unified-dynamics-foundation/reports/06_v3_frontier_expedition_report.md",
        "empirical/agents/l11-deplayhouse-v2/REN-HUMAN-REVIEW-PACKET.zh.md",
        "empirical/agents/l11-deplayhouse-v2/rehearsal_ai_persona/human_persona_review.md",
        "empirical/agents/l11-external-llm-v1/pack_a_q14_v2/results/summary_full.json",
        "empirical/agents/q14-genesis-v2/runs/blinded-subagent-cohort-v1/audit_transcripts_v1.py",
        "empirical/agents/q14-genesis-v2/runs/blinded-subagent-cohort-v1/transcript_isolation_audit.json",
        "empirical/external/dep-cut-resilience-v1/fetch.py",
        "empirical/llm/rlvr-anti-self-locking/test_track2.py",
        "empirical/llm/shared-latent-anchored-erasure/test_track1.py",
        "empirical/mirror/mir-hw1-ai-cohort-v1/test_hw1_ai.py",
        "empirical/mirror/mirror-paraphrase-sentinel-v3/results/sm1_postfix_36of36.json",
        "empirical/mirror/real-repo-incidents-v3/RESULTS.md",
        "empirical/mirror/real-repo-incidents-v6/corpus_inputs_v6.json",
        "empirical/mirror/real-repo-incidents-v6/results/run_manifest.json",
        "empirical/mirror/situation-mirror-adversarial/RESULTS.md",
        "empirical/mirror/situation-mirror-adversarial/results/sm1_report.json",
        "empirical/synthetic/rediscovering-rigor-v1/RESULTS.md",
        "empirical/synthetic/rediscovering-rigor-v1/exp1_plasticity/FREEZE-SPEC.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp1_plasticity/results/dev.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp1_plasticity/results/heldout.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp1_plasticity/results/smoke.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp2_symmetry_breaking/FREEZE-SPEC.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp2_symmetry_breaking/results/heldout.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp2_symmetry_breaking/results/smoke.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp2_symmetry_breaking/results/theory.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp3a_norm_residual/FREEZE-SPEC.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp3a_norm_residual/results/heldout.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp3a_norm_residual/results/smoke.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp3b_attention_forgetting/FREEZE-SPEC.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp3b_attention_forgetting/results/dev.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp3b_attention_forgetting/results/heldout.json",
        "empirical/synthetic/rediscovering-rigor-v1/exp3b_attention_forgetting/results/smoke.json",
        "empirical/synthetic/unified-dynamics-lab/sandbox/results/bb3_bb4_metrics.json",
        "empirical/synthetic/unified-dynamics-lab/sandbox/results/llm_metrics.json",
        "empirical/synthetic/unified-dynamics-lab/v3_frontiers/04_symbiogenesis_phase_law/symbiogenesis_phase_sim.py",
        # Frozen SHA-256-locked verbatim public OSS GitHub workflow snapshots (MIR-WL-EXT-1)
        "empirical/external/workflow-lattice-blind-v1/snapshots/blobs/07b81efd682c462551827c55fc75cadbb597e4e98b44521c5b2de1435dfb7449.blob",
        "empirical/external/workflow-lattice-blind-v1/snapshots/blobs/19fee1d27ceec3bc92f03292e36e08c7664a3d3959791a14ddb925e690d89e41.blob",
        "empirical/external/workflow-lattice-blind-v1/snapshots/blobs/37815e70a32fb739da36c993eeaacf5ba5ac1d82b77f8de88554919c7354d30f.blob",
        "empirical/external/workflow-lattice-blind-v1/snapshots/blobs/7d09f0ae744ba64f7fa688beaf121af11273ae82c4f5e842d2a91caa9e565ed6.blob",
        # Frozen SHA-256-locked verbatim public OSS GitHub workflow snapshots (MIR-WL-EXT-2; generic CI runner/dependabot/linuxbrew paths only)
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/00700c9843ad287fd3a421c497bd6f4aa7d10bd3b70679c1d5af3ce91a41e271.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/12d644c305c2d12d5c1d710af0a8a8fd0ee1791f5a3ee638619a8c6d8dfe681f.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/16d1b1aaf7e5c100b29aac4170c6fc3f367aef3869f6ed534bc12bb4dfdae0ce.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/1c70b483b1763f3d0140715906041c8f13bb06450f71c9f4065a65bad1449d00.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/62dcb754a929a58d7e50fafa352b9b47fd85f0ea5f31c2e930f84512442befcb.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/67a8c7c60c6037eb38328afb85e52732e1dede0743b13849f591cd0114c1696c.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/69c4063d2b1e34b2e17097294ce35cdfe2b3be3d48243afd91bab82c5d0209fc.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/6f88bd6157ded59c80c25f3ae4aca59e5ff277d7edf60bbe746af156d2ab035f.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/7e38920c3d47b0f966bc2d6b6d7708f8b325d60d612083f86fef967f35a74193.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/8f0131cefafcf62f7ef973411a5b7e30235b67e28f2a1c13bc92551458034853.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/a7564e281a75db61064baab102bfb5d9a5d98253c696a0bbd17ae145070f5075.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/c1b0294e3245cae9651946c0cab112b111433c6e44f491217eda033f5decfe32.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/c860c3c4739e09c90ab749b4327712e549817a96f6ee2f44c38c9794d32b5e55.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/ca2d9f3d5751483368257283fe3738c707438b13a9d156ad5185c2f81941202a.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/cb036c5f6f9ccf9046b7bdb35017c070ff56b3fa536083143bfec8ecc742fb17.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/dfea7afaeb9e991d50ca9b2660dcda71f3738a167c6452c853687af4b651c045.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/e385a1beb2271fe25f924f95927e400eebfea458eee7989861b3253582b8f94c.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/f43c937d6f515e01fc2d902e978160298afb9326b3f2ee5ade2c07c76e0a30e0.blob",
        "empirical/external/workflow-lattice-blind-v2/snapshots/blobs/fa315435808753831742d7d34bfb766e20c6d505b0d3b49305e835c0f00152df.blob",
    }
)


def check_host_path_privacy(
    root: Path,
    *,
    tracked_files: tuple[str, ...] | None = None,
) -> dict[str, Any]:
    """Guard 6 (Disease 3): scan active tracked text/code/json files under wen/, mirror/, formal/,
    docs/, empirical/ for /Users/<user>/ or /home/<user>/ leaks (skipping history/ and binaries)."""
    root = root.resolve()
    root_str = str(root)
    rel_list: list[str] = []
    used_git = False
    if tracked_files is not None:
        used_git = True
        scan_prefixes = tuple(d + "/" for d in HOST_PATH_SCAN_DIRS)
        rel_list = [
            rel for rel in tracked_files
            if rel.startswith(scan_prefixes) or rel in HOST_PATH_SCAN_DIRS
        ]
    elif (root / ".git").exists():
        cp = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "-C", root_str, "ls-files", "-z", *HOST_PATH_SCAN_DIRS],
            capture_output=True,
            timeout=30,
            check=False,
        )
        if cp.returncode == 0:
            used_git = True
            rel_list = [s.decode("utf-8", errors="ignore") for s in cp.stdout.split(b"\0") if s]
    if not used_git:
        for top in HOST_PATH_SCAN_DIRS:
            base = os.path.join(root_str, top)
            if not os.path.isdir(base):
                continue
            for dirpath, dirnames, filenames in os.walk(base):
                dirnames[:] = sorted(d for d in dirnames if d not in WALK_SKIP_DIRS)
                rel_dir = os.path.relpath(dirpath, root_str).replace(os.sep, "/")
                prefix = rel_dir + "/"
                for fn in sorted(filenames):
                    rel_list.append(prefix + fn)

    binary_exts = frozenset(
        {".wasm", ".png", ".jpg", ".jpeg", ".gif", ".pdf", ".olean", ".ilean", ".gz", ".zip", ".tar"}
    )
    max_bytes = 2 * 1024 * 1024
    scanned = 0
    grandfathered_hits = 0
    findings: list[dict[str, str]] = []

    for rel in sorted(set(rel_list)):
        if rel in _HOST_PATH_SKIP_FILES or rel.startswith("history/"):
            continue
        if os.path.splitext(rel)[1].lower() in binary_exts:
            continue
        full = os.path.join(root_str, rel)
        try:
            st = os.lstat(full)
        except OSError:
            continue
        if not stat.S_ISREG(st.st_mode):
            continue
        if st.st_size > max_bytes:
            continue
        try:
            with open(full, "rb") as fh:
                raw = fh.read()
        except OSError:
            continue
        if b"\x00" in raw[:4096]:
            continue
        scanned += 1
        decoded = raw.decode("utf-8", errors="ignore")
        if "/Users/" not in decoded and "/home/" not in decoded:
            continue
        text = _URL_STRIP_RE.sub("", decoded)
        users = sorted(set(_HOST_PATH_RE.findall(text)))
        if rel == "mirror/tests/test_verify_seed.py":
            users = [u for u in users if u != "example"]
        if not users:
            continue
        if rel in GRANDFATHERED_HOST_PATH_FILES:
            grandfathered_hits += 1
            continue
        findings.append({"file": rel, "users": ",".join(users)})

    return {
        "ok": len(findings) == 0,
        "files_scanned": scanned,
        "grandfathered_present": grandfathered_hits,
        "finding_count": len(findings),
        "findings": findings[:30],
    }


def atlas_warnings(root: Path) -> list[str]:
    """List Lean modules with no entry in ``wen/atlas``, and any other atlas fault. Never a red gate."""
    tool = root / "wen" / "atlas" / "scripts" / "atlas_tool.py"
    rerun = "python3 -B wen/atlas/scripts/atlas_tool.py validate"
    if not tool.is_file():
        return [f"atlas not checked: missing {tool.relative_to(root)}"]
    _, data, err, _ = run_cmd_json([sys.executable, "-B", "-O", str(tool), "validate", "--json"], cwd=root)
    stats = data.get("stats") if isinstance(data, dict) else None
    uncovered = stats.get("uncovered_modules") if isinstance(stats, dict) else None
    if not isinstance(uncovered, list):
        return [f"atlas not checked: {err or 'the validator gave no list of modules'}; run `{rerun}`"]
    if uncovered:
        return [f"{len(uncovered)} Lean module(s) with no atlas entry: {', '.join(uncovered)}"]
    if data.get("ok") is not True:
        return [f"every Lean module has an atlas entry, but the atlas has other errors; run `{rerun}`"]
    return []


COLLAB_HARD_FLOOR_CODES: frozenset[str] = frozenset(
    {
        "FROZEN_SPEC_FILE_MUTATED",
        "IMMUTABLE_ARCHIVE_MUTATED",
        "LIVE_DEPENDS_ON_HISTORY",
        "RETRACTION_OR_RED_CARD_ERASED",
        "RETAINED_FORMAL_MODULE_ERASED",
        "INCOMPLETE_GIT_ANALYSIS",
    }
)


def resolve_frozen_range(
    root: Path, env: dict[str, str], explicit: str | None = None
) -> tuple[str | None, str | None]:
    """(range, error). (None, None) means: compare the working tree with HEAD, for local use.

    On GitHub Actions the range is what was pushed, or what the pull request would add. A clean
    checkout has no working-tree change, so without a range nothing would be inspected. Whenever the
    range cannot be established this returns an error: the gate then fails.
    """
    in_ci = env.get("GITHUB_ACTIONS") == "true"
    if explicit is None and not in_ci:
        return None, None
    by_hand = ("run the workflow by hand and give frozen_base, the last commit whose frozen files "
               "are known to be right")
    if explicit is not None:
        base, dots, head = explicit.partition("..")
        if not base or not dots or not head or head.startswith("."):
            return None, f"--diff-range must be <base>..<head>, got {explicit!r}"
    else:
        event = env.get("GITHUB_EVENT_NAME", "")
        try:
            payload = json.loads(Path(env["GITHUB_EVENT_PATH"]).read_text(encoding="utf-8"))
            if event == "push":
                base, head = payload["before"], payload["after"]
            elif event == "pull_request":
                base, head = payload["pull_request"]["base"]["sha"], payload["pull_request"]["head"]["sha"]
            elif event == "workflow_dispatch":
                base, head = (payload.get("inputs") or {}).get("frozen_base") or "", "HEAD"
                if not base:
                    return None, f"no base commit was given: {by_hand}"
            else:
                return None, f"no range is defined for the event {event!r}"
        except (KeyError, OSError, ValueError, TypeError) as exc:
            return None, f"cannot read the range from the {event!r} event: {type(exc).__name__}: {exc}"
        if not isinstance(base, str) or not isinstance(head, str):
            return None, f"the {event!r} event names no commits"
        if event == "push" and set(base) == {"0"}:
            return None, f"first push of this branch, so there is no earlier commit to compare with: {by_hand}"
        rc, shallow, _ = _git(root, "rev-parse", "--is-shallow-repository")
        if rc != 0 or shallow.strip() != "false":
            return None, "this is a shallow clone: check out with fetch-depth: 0"

    commits = []
    for name in (base, head):
        rc, sha, _ = _git(root, "rev-parse", "--verify", "--end-of-options", f"{name}^{{commit}}")
        if rc != 0:
            return None, f"commit {name} is not in this clone (force push or shallow clone?): {by_hand}"
        commits.append(sha.strip())
    base, head = commits
    if in_ci and explicit is None:
        # A pull request is checked out as a merge commit that contains its head.
        if _git(root, "merge-base", "--is-ancestor", head, "HEAD")[0] != 0:
            return None, f"the checked-out commit does not contain {head}"
        if env.get("GITHUB_EVENT_NAME") == "pull_request":
            rc, fork, _ = _git(root, "merge-base", base, head)
            if rc != 0:
                return None, f"{base} and {head} have no common ancestor"
            base = fork.strip()
    if _git(root, "merge-base", "--is-ancestor", base, head)[0] != 0:
        return None, f"{base} is not an ancestor of {head}, so history was rewritten: {by_hand}"
    if base == head:
        return None, f"the range {base}..{head} is empty, so nothing would be inspected"
    return f"{base}..{head}", None


def check_collab_lighthouse_hard_floors(
    root: Path, *, diff_range: str | None = None, env: dict[str, str] | None = None
) -> dict[str, Any]:
    """Read-only hard-floor check via mirror.collab_lighthouse.

    On GitHub Actions, or with an explicit range, it inspects the commits in that range; otherwise
    the uncommitted changes. Fails ONLY on hard-floor breaches (FROZEN_SPEC_FILE_MUTATED,
    IMMUTABLE_ARCHIVE_MUTATED, LIVE_DEPENDS_ON_HISTORY, RETRACTION_OR_RED_CARD_ERASED), git
    inspection errors, or a range that cannot be established.
    SLIPPERY_LIGHTHOUSE drift warnings (e.g. net insertions) never fail the gate.
    """
    env = dict(os.environ) if env is None else env
    in_ci = env.get("GITHUB_ACTIONS") == "true"
    if not (root / ".git").exists():
        if in_ci or diff_range is not None:
            return {"ok": False, "error": "not a git checkout"}
        return {"ok": True, "skipped": "not a git checkout"}
    commits, range_error = resolve_frozen_range(root, env, diff_range)
    if range_error is not None:
        return {"ok": False, "mode": "range", "error": range_error}
    child_env = os.environ.copy()
    child_env["PYTHONPATH"] = str(_SCRIPT_ROOT)
    rc, data, parse_err, tail = run_cmd_json(
        [
            sys.executable, "-B", "-O", "-m", "mirror.collab_lighthouse", "--repo", str(root),
            *(["--range", commits] if commits else ["--working-tree"]), "--json",
        ],
        cwd=root,
        env=child_env,
        timeout_s=300 if commits else 60,
    )
    if parse_err is not None or not isinstance(data, dict) or rc not in (0, 1, 2):
        return {
            "ok": False,
            "rc": rc,
            "error": parse_err or data.get("error") or f"unexpected_collab_lighthouse_rc:{rc}",
            "tail": tail,
        }
    breaches = data.get("hard_floor_breaches") or []
    hard_hits = [
        b
        for b in breaches
        if isinstance(b, dict) and b.get("code") in COLLAB_HARD_FLOOR_CODES
    ]
    git_errors = data.get("git_errors") or []
    drift_codes = [
        s.get("code") for s in (data.get("drift_signals") or []) if isinstance(s, dict)
    ]
    mode = "range" if commits else "working-tree"
    ok = len(hard_hits) == 0 and len(git_errors) == 0 and data.get("mode") == mode
    return {
        "ok": ok,
        "rc": rc,
        "mode": mode,
        "inspected": commits or "uncommitted changes only; for commits pass --diff-range <base>..<head>",
        "commits": (data.get("metrics") or {}).get("commit_count"),
        "zone": data.get("zone"),
        "hard_floor_breaches_count": len(hard_hits),
        "hard_floor_breaches": hard_hits[:20],
        "git_errors_count": len(git_errors),
        "advisory_drift_signals": drift_codes,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Standalone clean-root verification gate for Seeing the Way v1.0."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path.cwd(),
        help="Repository root to verify (default: current working directory).",
    )
    parser.add_argument(
        "--static-only",
        action="store_true",
        help="Run only static layout, .gitignore, frozen kernel, formal arch, wire parity, anchor registry, links, codenames, and secrets checks.",
    )
    parser.add_argument(
        "--with-lean",
        action="store_true",
        help="Additionally run `lake build` inside formal/ plus full Wen->Dao bridge verification (30 classic + 88 general .gwen bridges; uses --no-regen unless --with-cargo is also set).",
    )
    parser.add_argument(
        "--with-cargo",
        action="store_true",
        help="Additionally run `cargo test` over the active wen/Cargo.toml workspace. When combined with --with-lean, also enforce fresh Cargo exports for both bridge suites and run the 36-case Lean<->Rust Xing parity check.",
    )
    parser.add_argument(
        "--rebuilt-kernel-ok",
        action="store_true",
        help="For fresh CI source builds on Linux where daoli_kernel_wasm.wasm is rebuilt by rustc: verify WASM magic & non-empty binary rather than macOS frozen SHA-256.",
    )
    parser.add_argument(
        "--require-built-wasm",
        action="store_true",
        help="Require Lean-emitted WASM binaries (daoli_verified_verdict.wasm and daoli_verified_gov_exec.wasm) to exist on disk and match their manifests (hard FAIL if missing; used in CI).",
    )
    parser.add_argument(
        "--diff-range",
        metavar="BASE..HEAD",
        help="Commits in which frozen files, retractions and archives are compared. Default: the pushed or pull-request range on GitHub Actions, uncommitted changes elsewhere.",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()

    tracked_files = _list_tracked_files(root)
    if str(_SCRIPT_ROOT) not in sys.path:
        sys.path.insert(0, str(_SCRIPT_ROOT))

    def _run_formal_check_architecture() -> dict[str, Any]:
        arch_script = root / "formal" / "scripts" / "check_architecture.py"
        if arch_script.is_file():
            ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(arch_script)], cwd=root)
            return {"ok": ok, "rc": rc, "tail": tail}
        return {"ok": False, "error": f"missing {arch_script}"}

    def _run_formal_sitop_wire_parity() -> dict[str, Any]:
        parity_script = root / "formal" / "scripts" / "verify_sitop_wire_parity.py"
        if parity_script.is_file():
            ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(parity_script)], cwd=root)
            passed_marker = "sitop-wire-parity: PASS" in tail
            return {
                "ok": ok and passed_marker,
                "rc": rc,
                "pass_marker": passed_marker,
                "tail": tail,
            }
        return {"ok": False, "error": f"missing {parity_script}"}

    def _run_anchor_registry() -> dict[str, Any]:
        anchor_script = root / "formal" / "scripts" / "check_anchor_registry.py"
        if anchor_script.is_file():
            ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(anchor_script), "--root", str(root)], cwd=root)
            passed_marker = "anchor-registry: PASS" in tail
            return {"ok": ok and passed_marker, "rc": rc, "pass_marker": passed_marker, "tail": tail}
        return {"ok": False, "error": f"missing {anchor_script}"}

    def _run_spine_challenge_contract() -> dict[str, Any]:
        spine_script = root / "formal" / "scripts" / "check_spine_contract.py"
        if spine_script.is_file():
            ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(spine_script), "--root", str(root)], cwd=root)
            passed_marker = "OK: formal/Dao/Test/SpineChallengeContract.lean" in tail
            return {"ok": ok and passed_marker, "rc": rc, "pass_marker": passed_marker, "tail": tail}
        return {"ok": False, "error": f"missing {spine_script}"}

    def _run_comparator_readiness() -> dict[str, Any]:
        comp_script = root / "formal" / "scripts" / "audit_comparator_readiness.py"
        if comp_script.is_file():
            ok, rc, tail = run_cmd(
                [sys.executable, "-B", "-O", str(comp_script), "--root", str(root), "--check"],
                cwd=root,
            )
            passed_marker = "PASS: formal/Dao/Test/spine_comparator_manifest.json" in tail
            return {"ok": ok and passed_marker, "rc": rc, "pass_marker": passed_marker, "tail": tail}
        return {"ok": False, "error": f"missing {comp_script}"}

    def _run_monotonic_registry_modules() -> dict[str, Any]:
        mono_script = root / "wen" / "scripts" / "check_monotonic_registries.py"
        if not mono_script.is_file():
            return {"ok": False, "error": f"missing {mono_script}"}
        cmd = [sys.executable, "-B", "-O", str(mono_script), "--repo-root", str(root), "--json"]
        if args.diff_range:
            cmd.extend(["--diff-range", args.diff_range])
        rc, data, parse_err, tail = run_cmd_json(cmd, cwd=root)
        if parse_err is not None or not isinstance(data, dict):
            return {"ok": False, "rc": rc, "error": parse_err or "invalid_json", "tail": tail}
        return {
            "ok": rc == 0 and data.get("ok") is True,
            "rc": rc,
            "mode": data.get("mode"),
            "errors": data.get("errors", []),
            "registries": data.get("registries", {}),
            "tail": tail,
        }

    # All 29 static gates are strictly read-only and independent. Schedule slowest tasks first
    # across a bounded ThreadPoolExecutor while preserving exact deterministic output key order.
    static_gate_tasks: list[tuple[str, Callable[[], dict[str, Any]]]] = [
        ("root_entries", lambda: check_root_entries(root, tracked_files=tracked_files)),
        ("gitignore_privacy_rules", lambda: check_gitignore(root)),
        ("frozen_kernel_sha256", lambda: check_frozen_kernel(root, rebuilt_kernel_ok=bool(args.rebuilt_kernel_ok))),
        ("relative_links", lambda: check_relative_links(root)),
        ("zero_banned_codenames", lambda: check_banned_codenames(root)),
        ("secrets", lambda: check_secrets(root, tracked_files=tracked_files)),
        ("host_path_privacy_guard", lambda: check_host_path_privacy(root, tracked_files=tracked_files)),
        ("freeze_spec_live_code_guard", lambda: check_freeze_spec_live_code_guard(root)),
        ("frozen_spec_files", lambda: check_frozen_spec_files(root)),
        ("new_study_freeze_order", lambda: check_new_study_freeze_order(root)),
        ("tests_ledger_integrity", lambda: check_tests_ledger_integrity(root)),
        ("lean_location_firewall", lambda: check_lean_location_firewall(root)),
        ("front_door_isolation", lambda: check_front_door_isolation(root)),
        ("loop_ledger", lambda: check_loop_ledger(root)),
        ("history_integrity", lambda: check_history_integrity(root, diff_range=args.diff_range)),
        ("formal_check_architecture", _run_formal_check_architecture),
        ("doc_ssot_sync", lambda: check_doc_ssot_sync(root)),
        ("doc_contract_anti_drift", lambda: check_doc_contract_anti_drift(root)),
        ("formal_sitop_wire_parity", _run_formal_sitop_wire_parity),
        ("anchor_registry", _run_anchor_registry),
        ("spine_challenge_contract", _run_spine_challenge_contract),
        ("comparator_readiness", _run_comparator_readiness),
        ("wen_bridges_ledger", lambda: check_bridges_ledger(root)),
        ("wen_general_bridges_ledger", lambda: check_general_bridges_ledger(root)),
        ("verified_verdict_wasm", lambda: check_verified_verdict_wasm(root, require_built_wasm=bool(args.require_built_wasm))),
        ("verified_gov_exec_wasm", lambda: check_verified_gov_exec_wasm(root, require_built_wasm=bool(args.require_built_wasm))),
        ("nanoda_receipts", lambda: check_nanoda_receipts(root)),
        ("monotonic_registry_modules", _run_monotonic_registry_modules),
        ("collab_lighthouse_hard_floors", lambda: check_collab_lighthouse_hard_floors(root, diff_range=args.diff_range)),
    ]

    priority_names = (
        "nanoda_receipts",
        "formal_check_architecture",
        "doc_ssot_sync",
        "collab_lighthouse_hard_floors",
        "secrets",
        "anchor_registry",
        "frozen_spec_files",
        "new_study_freeze_order",
        "history_integrity",
        "host_path_privacy_guard",
        "relative_links",
        "freeze_spec_live_code_guard",
    )
    task_map = dict(static_gate_tasks)
    submit_order = [n for n in priority_names if n in task_map] + [
        n for n, _ in static_gate_tasks if n not in priority_names
    ]
    max_workers = min(8, max(2, os.cpu_count() or 4))
    static_results: dict[str, dict[str, Any]] = {}
    prefetched_warnings: list[str] | None = None
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        atlas_future = pool.submit(atlas_warnings, root) if args.static_only else None
        gate_futures = {name: pool.submit(task_map[name]) for name in submit_order}
        for name, fut in gate_futures.items():
            static_results[name] = fut.result()
        if atlas_future is not None:
            prefetched_warnings = atlas_future.result()

    gates: dict[str, Any] = {name: static_results[name] for name, _ in static_gate_tasks}

    if not args.static_only:
        # Open Mirror unit tests + 7/7 pure-stdlib golden check + PATH="" stdlib fallback
        ok, rc, tail = run_cmd(
            [sys.executable, "-B", "-O", "-m", "unittest", "discover", "-s", "mirror/tests", "-p", "test_*.py", "-v"],
            cwd=root,
            timeout_s=900,  # 402 tests with live Lean exports: 433 s on a busy machine (2026-12-22)
        )
        gates["mirror_unittest_suite"] = {"ok": ok, "rc": rc, "tail": tail}

        rc, data, perr, tail = run_cmd_json(
            [sys.executable, "-B", "-O", "-m", "mirror", "verify-golden", "--json"],
            cwd=root,
        )
        golden_errors: list[str] = []
        if rc != 0:
            golden_errors.append(f"nonzero_rc:{rc}")
        if perr:
            golden_errors.append(perr)
        if not isinstance(data, dict):
            golden_errors.append("payload_not_object")
            mirror_res: dict[str, Any] = {"ok": False, "rc": rc, "errors": golden_errors, "tail": tail}
        else:
            passed_g = data.get("passed")
            checked_g = data.get("checked")
            failed_g = data.get("failed")
            if data.get("available") is not True:
                golden_errors.append("golden_available_not_true")
            if failed_g != 0:
                golden_errors.append(f"expected_failed_0_got:{failed_g}")
            if not isinstance(passed_g, int) or isinstance(passed_g, bool) or passed_g < 7:
                golden_errors.append(f"expected_passed_ge_7_got:{passed_g}")
            mirror_res = {
                "ok": len(golden_errors) == 0,
                "rc": rc,
                "passed": passed_g,
                "checked": checked_g,
                "failed": failed_g,
                "errors": golden_errors,
            }
            if not mirror_res["ok"]:
                mirror_res["tail"] = tail
        gates["mirror_verify_golden"] = mirror_res

        empty_path_env = {
            "PATH": "",
            "HOME": os.environ.get("HOME", ""),
            "PYTHONDONTWRITEBYTECODE": "1",
            "EXACT_LEAN": "0",
        }
        ok, rc, tail = run_cmd(
            [sys.executable, "-B", "-O", "-m", "mirror", "demo", "--mode", "compact"],
            cwd=root,
            env=empty_path_env,
        )
        gates["mirror_stdlib_empty_path_fallback"] = {"ok": ok, "rc": rc, "tail": tail}

    cargo_bin = find_cargo() if args.with_cargo else None
    if args.with_cargo:
        if not cargo_bin:
            gates["cargo_test_wen_active_workspace"] = {
                "ok": False,
                "rc": -1,
                "tail": "cargo executable not found in PATH or ~/.cargo/bin",
            }
        else:
            cargo_env = os.environ.copy()
            _prepend_path(cargo_env, os.path.dirname(cargo_bin))
            ok, rc, tail = run_cmd(
                [cargo_bin, "test", "--manifest-path", str(root / "wen" / "Cargo.toml")],
                cwd=root,
                env=cargo_env,
                timeout_s=600,
            )
            gates["cargo_test_wen_active_workspace"] = {"ok": ok, "rc": rc, "tail": tail}

    if args.with_lean:
        lake_bin = find_lake()
        lean_env = os.environ.copy()
        lean_env["EXACT_LEAN"] = "1"
        lean_env.setdefault("LEAN_NUM_THREADS", "1")
        if lake_bin:
            _prepend_path(lean_env, os.path.dirname(lake_bin))
        if cargo_bin:
            _prepend_path(lean_env, os.path.dirname(cargo_bin))

        if not lake_bin:
            gates["formal_lake_build"] = {
                "ok": False,
                "rc": -1,
                "tail": "lake executable not found in PATH or ~/.elan/bin",
            }
        else:
            ok, rc, tail = run_cmd(
                [lake_bin, "build"],
                cwd=root / "formal",
                env=lean_env,
                timeout_s=900,
            )
            gates["formal_lake_build"] = {"ok": ok, "rc": rc, "tail": tail}

        formal_ok = bool(gates["formal_lake_build"].get("ok"))
        bridge_flags = ["--check", "--require-fresh"] if args.with_cargo else ["--check", "--no-regen"]
        bridge_flags.extend(["--formal-dir", str(root / "formal")])

        # Full classic Wen->Dao bridges verification (30 bridges + 3 downstream proofs)
        classic_bridges_script = root / "wen" / "bridges" / "verify_bridges.py"
        if not formal_ok:
            gates["wen_bridges_verify"] = {
                "ok": False,
                "rc": -1,
                "error": "skipped because formal_lake_build failed",
            }
        elif args.with_cargo and not cargo_bin:
            gates["wen_bridges_verify"] = {
                "ok": False,
                "rc": -1,
                "error": "cargo executable not found in PATH or ~/.cargo/bin (required for --require-fresh)",
            }
        elif not classic_bridges_script.is_file():
            gates["wen_bridges_verify"] = {
                "ok": False,
                "rc": -1,
                "error": f"missing {classic_bridges_script}",
            }
        else:
            b_env = lean_env.copy()
            b_env.setdefault("CARGO_BUILD_JOBS", "2")
            ok, rc, tail = run_cmd(
                [sys.executable, "-B", "-O", str(classic_bridges_script), *bridge_flags],
                cwd=root,
                env=b_env,
                timeout_s=900,
            )
            gates["wen_bridges_verify"] = validate_bridge_verify_output(
                ok, rc, tail, kind="classic", min_bridges=30
            )

        # Full general .gwen->Dao bridges verification (88 currently in ledger; floor >= 59)
        general_bridges_script = root / "wen" / "bridges" / "general" / "verify_general_bridges.py"
        if not formal_ok:
            gates["wen_general_bridges_verify"] = {
                "ok": False,
                "rc": -1,
                "error": "skipped because formal_lake_build failed",
            }
        elif args.with_cargo and not cargo_bin:
            gates["wen_general_bridges_verify"] = {
                "ok": False,
                "rc": -1,
                "error": "cargo executable not found in PATH or ~/.cargo/bin (required for --require-fresh)",
            }
        elif not general_bridges_script.is_file():
            gates["wen_general_bridges_verify"] = {
                "ok": False,
                "rc": -1,
                "error": f"missing {general_bridges_script}",
            }
        else:
            gb_env = lean_env.copy()
            gb_env.setdefault("CARGO_BUILD_JOBS", "2")
            ok, rc, tail = run_cmd(
                [sys.executable, "-B", "-O", str(general_bridges_script), *bridge_flags],
                cwd=root,
                env=gb_env,
                timeout_s=900,
            )
            gates["wen_general_bridges_verify"] = validate_bridge_verify_output(
                ok, rc, tail, kind="general", min_bridges=59
            )

        # 36-case Lean<->Rust Xing shared-vector parity check (requires both Lean and Cargo)
        if args.with_cargo:
            xing_parity_script = root / "wen" / "scripts" / "check_xing_lean_rust_parity.py"
            if not formal_ok:
                gates["xing_lean_rust_parity"] = {
                    "ok": False,
                    "rc": -1,
                    "error": "skipped because formal_lake_build failed",
                }
            elif not cargo_bin:
                gates["xing_lean_rust_parity"] = {
                    "ok": False,
                    "rc": -1,
                    "error": "cargo executable not found in PATH or ~/.cargo/bin",
                }
            elif not xing_parity_script.is_file():
                gates["xing_lean_rust_parity"] = {
                    "ok": False,
                    "rc": -1,
                    "error": f"missing {xing_parity_script}",
                }
            else:
                parity_env = lean_env.copy()
                parity_env.setdefault("CARGO_BUILD_JOBS", "2")
                rc, data, perr, tail = run_cmd_json(
                    [sys.executable, "-B", "-O", str(xing_parity_script)],
                    cwd=root,
                    env=parity_env,
                    timeout_s=600,
                )
                parity_res = validate_xing_parity_payload(rc, data, perr, min_total=36)
                if not parity_res["ok"]:
                    parity_res["tail"] = tail
                gates["xing_lean_rust_parity"] = parity_res

    failed = [name for name, res in gates.items() if not res.get("ok")]
    warnings = prefetched_warnings if prefetched_warnings is not None else atlas_warnings(root)
    vw_warn = gates.get("verified_verdict_wasm", {}).get("warning")
    if vw_warn:
        warnings.append(f"verified_verdict_wasm: {vw_warn}")
    gw_warn = gates.get("verified_gov_exec_wasm", {}).get("warning")
    if gw_warn:
        warnings.append(f"verified_gov_exec_wasm: {gw_warn}")
    report = {
        "overall_ok": len(failed) == 0,
        "root": str(root),
        "mode": (
            "static_only"
            if args.static_only
            else (
                "full_with_lean_and_cargo"
                if (args.with_lean and args.with_cargo)
                else ("full_with_lean" if args.with_lean else "full_exact_lean_0")
            )
        ),
        "gates_passed": len(gates) - len(failed),
        "gates_total": len(gates),
        "failed_gates": failed,
        "warnings": warnings,
        "firewalls": {
            "fw1": "NEVER_CERTIFIED_BY_FINITE_LOGS",
            "fw2": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        },
        "gates": gates,
    }
    print(json.dumps(report, ensure_ascii=False, indent=2))
    for text in warnings:
        print(f"WARNING: {text}", file=sys.stderr)
    return 0 if len(failed) == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
