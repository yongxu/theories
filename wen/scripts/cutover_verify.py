#!/usr/bin/env python3
"""Standalone Clean-Root Cutover Verification Gate for Seeing the Way v1.0.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``
(ZERO bare ``assert`` statements, ZERO floating-point literals).

Default mode runs with ``EXACT_LEAN=0`` (no ``lake``/``lean`` subprocesses).
Pass ``--with-lean`` to additionally run ``lake build`` inside ``formal/`` plus
full Wen→Dao bridge verification (30 classic bridges + 49 general ``.gwen`` bridges).
Pass ``--with-lean --with-cargo`` to additionally enforce fresh Cargo exports for
both bridge suites and run the 36-case Lean↔Rust Xing parity check
(``wen/scripts/check_xing_lean_rust_parity.py``).
Pass ``--static-only`` to run root layout, .gitignore, frozen kernel SHA-256,
formal architecture, SitOp wire parity, Lean anchor registry, Markdown relative links,
zero-codename, secrets, history integrity, LOOP.md 4-leg consistency, Wen→Dao bridges ledger,
verified verdict wasm, and nanoda receipt integrity gates (uncovered modules are counted, not failed)
without invoking Node/Cargo/Lean/unittest suites.

Every mode also lists, under ``warnings`` and on stderr, the Lean modules that have no entry in
``wen/atlas``. A warning never changes ``overall_ok`` or the exit code.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib
from typing import Any

FROZEN_KERNEL_BYTES: int = 178251
FROZEN_KERNEL_SHA256: str = (
    "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
)

EXPECTED_FROZEN_EXPLORATION_COUNT: int = 4058
EXPECTED_EXPLORATION_INVENTORY_SHA256: str = (
    "6c6ea22c85ea4350edd735e62f6fd8af3d485745aa56e8eecf614df67258f00b"
)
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
EXPECTED_LOOP_COLUMNS: int = 9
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
        "Makefile",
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
    "README.zh.md",
    "AGENTS.md",
)

SECRET_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("private_key_block", re.compile(r"-----BEGIN (?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----")),
    ("aws_access_key", re.compile(r"\bAKIA[0-9A-Z]{16}\b")),
    ("github_pat", re.compile(r"\bgh[pousr]_[A-Za-z0-9]{30,}\b")),
    ("openai_sk", re.compile(r"\bsk-(?:proj-|live-)?[A-Za-z0-9]{24,}\b")),
    ("anthropic_key", re.compile(r"\bsk-ant-[A-Za-z0-9_-]{20,}\b")),
    ("google_api_key", re.compile(r"\bAIza[0-9A-Za-z_-]{35}\b")),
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
# (136 pre-existing non-DR outliers + 3 synthetic fixtures extracted before archiving direction-review).
# Never replace this with a count ceiling; any new .lean outside formal/Dao/ or wen/{bridges,proofs}/ fails.
GRANDFATHERED_LEAN_PATHS: frozenset[str] = frozenset(
    {
        "docs/design/formal-spine-review/round1/lean/arch-MetaB.lean",
        "docs/design/formal-spine-review/round1/lean/arch-MotherA.lean",
        "docs/design/formal-spine-review/round1/lean/arch-UnitC.lean",
        "docs/design/formal-spine-review/round1/lean/codex-Spine.lean",
        "docs/design/formal-spine-review/round1/lean/pillars-Glue.lean",
        "docs/design/formal-spine-review/round1/lean/pillars-Joint.lean",
        "docs/design/formal-spine-review/round1/lean/pillars-Open.lean",
        "docs/design/formal-spine-review/round1/lean/pillars-Pipeline.lean",
        "docs/design/formal-spine-review/round2/lean/attack-Attack1.lean",
        "docs/design/formal-spine-review/round2/lean/attack-Attack2.lean",
        "docs/design/formal-spine-review/round2/lean/attack-Attack3.lean",
        "docs/design/formal-spine-review/round2/lean/build-Kernel.lean",
        "docs/design/formal-spine-review/round2/lean/build-MacroUnit.lean",
        "docs/design/formal-spine-review/round2/lean/build-Seams.lean",
        "docs/design/formal-spine-review/round2/lean/codex-M13.lean",
        "docs/design/formal-spine-review/round3/lean/zi-Zi.lean",
        "docs/design/formal-spine-review/round4/lean/build-Blind.lean",
        "docs/design/formal-spine-review/round4/lean/codex-LandedCatch.lean",
        "docs/design/formal-spine-review/round4/lean/codex-WindowBudget.lean",
        "docs/design/formal-spine-review/tools/depgraph.lean",
        "docs/design/formal-spine-review/tools/depgraph_with_private.lean",
        "docs/design/formal-spine-review/tools/extract_laws.lean",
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
        "wen/scripts/cert_sources/Finite.lean",
        "wen/scripts/cert_sources/FiniteRows.lean",
        "wen/scripts/cert_sources/Surface.lean",
        "wen/scripts/cert_sources/SurfaceCorrespondence.lean",
        "wen/scripts/cert_sources/SurfaceScope.lean",
        "wen/scripts/cert_sources/SurfaceTheorem.lean",
        "wen/scripts/cert_sources/Taint.lean",
        "wen/scripts/oracles/FiniteWitnessSoundness.lean",
        "wen/scripts/oracles/SurfaceCorrespondence.lean",
        "wen/scripts/oracles/TaintCorrespondence.lean",
        "wen/scripts/oracles/TaintPreservation.lean",
        "wen/scripts/oracles/TriSurfaceRoundtrip.lean",
        "wen/scripts/oracles/export_FiniteWitnessSoundness.lean",
        "wen/scripts/oracles/export_TaintPreservation.lean",
        "wen/scripts/oracles/export_TriSurfaceRoundtrip.lean",
        "wen/scripts/phase4b_audit_rows.lean",
        "wen/scripts/phase4b_translate.lean",
        "wen/tests/delegated_umegaki.lean",
        "wen/tests/finite_modal_oracle.lean",
        "wen/tests/finite_modal_refutation.lean",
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


def check_root_entries(root: Path) -> dict[str, Any]:
    actual_fs = {p.name for p in root.iterdir()}
    allowed = REQUIRED_ROOT_ENTRIES | OPTIONAL_ROOT_ENTRIES

    tracked_top: set[str] = set()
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
    kp = root / "wen" / "web" / "dist" / "daoli_kernel_wasm.wasm"
    if not kp.is_file():
        return {"ok": False, "error": f"missing {kp}"}
    raw = kp.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    wasm_magic = raw.startswith(b"\x00asm")
    if rebuilt_kernel_ok:
        ok = wasm_magic and len(raw) > 1000
    else:
        ok = wasm_magic and (len(raw) == FROZEN_KERNEL_BYTES) and (digest == FROZEN_KERNEL_SHA256)
    return {
        "ok": ok,
        "mode": "rebuilt_ci_wasm" if rebuilt_kernel_ok else "frozen_sha256_exact",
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

    def scan_file(md: Path, *, allow_retired_escape: bool) -> None:
        nonlocal links_checked
        text = md.read_text(encoding="utf-8", errors="replace")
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
                resolved = (md.parent / path_part).resolve()
                escapes_repo = False
                try:
                    resolved.relative_to(root)
                except ValueError:
                    escapes_repo = True
                if escapes_repo or not resolved.exists():
                    item = {
                        "file": md.relative_to(root).as_posix(),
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


def check_secrets(root: Path) -> dict[str, Any]:
    root = root.resolve()
    rel_set: set[str] = set()
    cp = subprocess.run(
        ["git", "-c", "core.fsmonitor=false", "-C", str(root), "ls-files", "-z"],
        capture_output=True,
        timeout=30,
        check=False,
    )
    if cp.returncode == 0:
        for s in cp.stdout.split(b"\0"):
            if s:
                rel_set.add(s.decode("utf-8", errors="ignore"))
    else:
        for dirpath, dirnames, filenames in os.walk(root):
            dirnames[:] = sorted(d for d in dirnames if d not in WALK_SKIP_DIRS)
            for fn in filenames:
                rel_set.add((Path(dirpath) / fn).relative_to(root).as_posix())

    # Always include all files under history/ and docs/LOOP.md even before git add.
    # Reject ALL file and directory symlinks under history/ (never silently skip).
    symlinks: list[str] = []
    hist_dir = root / "history"
    if hist_dir.is_symlink():
        symlinks.append("history")
    elif hist_dir.is_dir():
        for dirpath, dirnames, filenames in os.walk(hist_dir, followlinks=False):
            kept_dirs: list[str] = []
            for d in sorted(dirnames):
                dp = Path(dirpath) / d
                if dp.is_symlink():
                    symlinks.append(dp.relative_to(root).as_posix() + "/")
                    continue
                if d not in WALK_SKIP_DIRS:
                    kept_dirs.append(d)
            dirnames[:] = kept_dirs
            for fn in sorted(filenames):
                p = Path(dirpath) / fn
                rel = p.relative_to(root).as_posix()
                if p.is_symlink():
                    symlinks.append(rel)
                    continue
                rel_set.add(rel)
    if (root / "docs" / "LOOP.md").is_file() and not (root / "docs" / "LOOP.md").is_symlink():
        rel_set.add("docs/LOOP.md")

    hits: list[dict[str, str]] = []
    scanned = 0
    for rel in sorted(rel_set):
        p = root / rel
        if p.is_symlink():
            if rel not in symlinks:
                symlinks.append(rel)
            continue
        if not p.is_file():
            continue
        if p.suffix.lower() in (".wasm", ".png", ".jpg", ".jpeg", ".gif", ".pdf", ".olean", ".ilean"):
            continue
        if p.name == "cutover_verify.py":
            continue
        try:
            raw = p.read_bytes()
        except OSError:
            continue
        if b"\x00" in raw[:4096]:
            continue
        scanned += 1
        txt = raw.decode("utf-8", errors="ignore")
        for kind, pat in SECRET_PATTERNS:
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
      - Exact 9 distinct expected headers in exact positional order (`Row`,
        `Alignment Question / Claim`, `Evidential`, `Formal`, `Empirical`, `Runnable`,
        `Fidelity`, `Overall`, `Anchors & ...`).
      - Exact unique row set L1..L10 (no missing, extra, duplicate, or malformed rows).
      - Outer-only Markdown normalization (rejects internal underscores like `p_ass`).
      - Valid `Evidential` (`evidential` / `non-evidential`).
      - Valid 4 leg tokens (`pass` / `contested` / `open` / `n/a` before any parenthetical note).
      - Valid `Overall` (`closed` / `partial` / `open` before any parenthetical note).
      - No `closed` row has any `contested` or `open` verification leg.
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
        7: "overall",
    }
    leg_names = (("Formal", "formal"), ("Empirical", "empirical"), ("Runnable", "runnable"), ("Fidelity", "fidelity"))
    valid_evidential = frozenset({"evidential", "non-evidential"})
    leg_token_re = re.compile(r"^(pass|contested|open|n/a)(?:\s*\([^()]+\))?$")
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
            if not norm_headers[8].startswith("anchors"):
                hdr_mismatch.append(f"col[8]={norm_headers[8]!r} does not start with 'anchors'")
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
                "overall": 7,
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
        errors.append("docs/LOOP.md missing 9-column verification table header in '## Active Alignment Loop'")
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

    return {
        "ok": len(errors) == 0,
        "bytes": len(loop_text.encode("utf-8")),
        "linked_from": linked_from,
        "links_checked": links_checked,
        "broken": broken[:20],
        "rows_parsed": rows_parsed,
        "consistency_violations_count": len(violations),
        "consistency_violations": violations[:20],
        "propagation_errors": propagation_errors[:20],
        "errors": errors,
    }


LOOP_QUALIFICATION_RE: re.Pattern[str] = re.compile(
    r"\b(?:quarantined|defeated|contested|partial|open|erratum|falsified)\b",
    re.IGNORECASE,
)
LOOP_DEFEATED_REPORT_RE: re.Pattern[str] = re.compile(
    r"(?:verdict|headline|scoreboard|overall|status|kill rule)[^\n]{0,120}\bDEFEATED\b",
    re.IGNORECASE,
)
LOOP_MD_LINK_RE: re.Pattern[str] = re.compile(r"\[[^\]]*\]\(([^)#?]+)(?:[?#][^)]*)?\)")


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
            visible = re.sub(r"\]\([^)]+\)", "]", raw_line)
            if not LOOP_QUALIFICATION_RE.search(visible):
                errors.append(
                    f"docs/LOOP.md line {lineno} ({row_id}): links to {triggers} "
                    "without an explicit qualification (quarantined/DEFEATED/contested/partial/open/erratum/falsified)"
                )
    return errors


VALID_RED_CARD_STATUSES: frozenset[str] = frozenset({"standing", "narrowed", "resolved"})
EXPECTED_RED_CARD_IDS: frozenset[str] = frozenset(f"DE-{i:02d}" for i in range(1, 34))
RED_CARD_ID_PATTERN: re.Pattern[str] = re.compile(r"^DE-\d{2,}$")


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


def validate_red_card_statuses(items: list[Any], source_label: str) -> list[str]:
    """Validate contiguous monotonic DE-01..DE-N (N >= 33) red cards with valid status & status_as_of."""
    errs: list[str] = []
    seen_red_cards: set[str] = set()
    ordered_nums: list[int] = []
    for idx, it in enumerate(items):
        if not isinstance(it, dict):
            errs.append(f"{source_label} items[{idx}] is not a JSON object")
            continue
        it_id = str(it.get("id") or "").strip()
        st = it.get("status")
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


def check_history_integrity(root: Path) -> dict[str, Any]:
    """Tamper-resistance gate for history/ and docs/KEYS.toml: pinned .ignore + live rg check,
    query.py & test_query.py AST checks (0 bare asserts, 0 floats), docs/KEYS.toml tomllib parse,
    zero file/directory symlinks, history/pieces/MANIFEST.json <-> disk exact bijection + 100% SHA-256
    with exact 7 PIECE.md descriptors, history/branches/MANIFEST.json <-> disk exact bijection + 100%
    SHA-256, frozen INVENTORY.json pinned SHA-256 & exact 4,058/4,058 bidirectional set match,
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

    # 6b. Verify dead_ends.json and dead-ends-and-retractions.zh.md share contiguous monotonic DE-01..DE-N (N >= 33)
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
                errors.extend(validate_red_card_statuses(dedata["items"], "dead_ends.json"))
                json_ids = [
                    str(it.get("id") or "").strip()
                    for it in dedata["items"]
                    if isinstance(it, dict) and RED_CARD_ID_PATTERN.fullmatch(str(it.get("id") or "").strip())
                ]
                if not dead_ends_md_path.is_file() or dead_ends_md_path.is_symlink():
                    errors.append("missing or symlinked history/archaeology/ledgers/dead-ends-and-retractions.zh.md")
                else:
                    md_ids = re.findall(
                        r"^\|\s*\*\*(DE-\d{2,})\*\*\s*\|",
                        dead_ends_md_path.read_text(encoding="utf-8"),
                        re.MULTILINE,
                    )
                    if md_ids != json_ids:
                        errors.append(
                            f"dead-ends-and-retractions.zh.md IDs ({len(md_ids)}) drift from "
                            f"dead_ends.json ({len(json_ids)})"
                        )
        except (OSError, ValueError) as exc:
            errors.append(f"unreadable history/archaeology/data/dead_ends.json: {exc}")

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


def check_verified_verdict_wasm(root: Path) -> dict[str, Any]:
    """The Lean-emitted verdict wasm against its committed manifest. The wasm itself is not in Git,
    so a checkout that has not emitted it has nothing to compare."""
    manifest_rel = "wen/spec/verified_verdict_wasm_manifest.json"
    try:
        manifest = json.loads((root / manifest_rel).read_text(encoding="utf-8"))
        rel, size, sha = manifest["dist_relpath"], manifest["bytes"], manifest["sha256"]
        wasm = root / rel
        if not wasm.is_file():
            return {"ok": True, "skipped": f"{rel} has not been emitted in this checkout"}
        data = wasm.read_bytes()
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return {"ok": False, "error": f"cannot read {manifest_rel} or its wasm: {type(exc).__name__}: {exc}"}
    now = hashlib.sha256(data).hexdigest()
    ok = len(data) == size and now == sha
    return {
        "ok": ok,
        "bytes": len(data),
        "sha256": now,
        "hint": "" if ok else f"{rel} differs from {manifest_rel}; see wen/scripts/emit_verified_verdict_wasm.py",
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
        "INCOMPLETE_GIT_ANALYSIS",
    }
)


def check_collab_lighthouse_hard_floors(root: Path) -> dict[str, Any]:
    """Read-only hard-floor check via mirror.collab_lighthouse.

    Fails ONLY on hard-floor breaches (FROZEN_SPEC_FILE_MUTATED,
    IMMUTABLE_ARCHIVE_MUTATED, LIVE_DEPENDS_ON_HISTORY,
    RETRACTION_OR_RED_CARD_ERASED) or git inspection errors.
    SLIPPERY_LIGHTHOUSE drift warnings (e.g. net insertions) never fail the gate.
    """
    if not (root / ".git").exists():
        return {"ok": True, "skipped": "not a git checkout"}
    rc, data, parse_err, tail = run_cmd_json(
        [
            sys.executable,
            "-B",
            "-O",
            "-m",
            "mirror.collab_lighthouse",
            "--repo",
            str(root),
            "--working-tree",
            "--json",
        ],
        cwd=root,
        timeout_s=60,
    )
    if parse_err is not None or not isinstance(data, dict) or rc not in (0, 1, 2):
        return {
            "ok": False,
            "rc": rc,
            "error": parse_err or f"unexpected_collab_lighthouse_rc:{rc}",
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
    ok = len(hard_hits) == 0 and len(git_errors) == 0
    return {
        "ok": ok,
        "rc": rc,
        "mode": "working-tree",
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
        help="Additionally run `lake build` inside formal/ plus full Wen->Dao bridge verification (30 classic + 49 general .gwen bridges; uses --no-regen unless --with-cargo is also set).",
    )
    parser.add_argument(
        "--with-cargo",
        action="store_true",
        help="Additionally run `cargo test` in wen/Cargo.toml (-p daoli-cgg). When combined with --with-lean, also enforce fresh Cargo exports for both bridge suites and run the 36-case Lean<->Rust Xing parity check.",
    )
    parser.add_argument(
        "--rebuilt-kernel-ok",
        action="store_true",
        help="For fresh CI source builds on Linux where daoli_kernel_wasm.wasm is rebuilt by rustc: verify WASM magic & non-empty binary rather than macOS frozen SHA-256.",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()

    gates: dict[str, Any] = {}
    gates["root_entries"] = check_root_entries(root)
    gates["gitignore_privacy_rules"] = check_gitignore(root)
    gates["frozen_kernel_sha256"] = check_frozen_kernel(root, rebuilt_kernel_ok=bool(args.rebuilt_kernel_ok))
    gates["relative_links"] = check_relative_links(root)
    gates["zero_banned_codenames"] = check_banned_codenames(root)
    gates["secrets"] = check_secrets(root)
    gates["lean_location_firewall"] = check_lean_location_firewall(root)
    gates["front_door_isolation"] = check_front_door_isolation(root)
    gates["loop_ledger"] = check_loop_ledger(root)
    gates["history_integrity"] = check_history_integrity(root)

    # Formal architecture & Lean Wire <-> SitOp JSON parity checks (pure Python, zero Lean procs)
    arch_script = root / "formal" / "scripts" / "check_architecture.py"
    if arch_script.is_file():
        ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(arch_script)], cwd=root)
        gates["formal_check_architecture"] = {"ok": ok, "rc": rc, "tail": tail}
    else:
        gates["formal_check_architecture"] = {"ok": False, "error": f"missing {arch_script}"}

    parity_script = root / "formal" / "scripts" / "verify_sitop_wire_parity.py"
    if parity_script.is_file():
        ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(parity_script)], cwd=root)
        passed_marker = "sitop-wire-parity: PASS" in tail
        gates["formal_sitop_wire_parity"] = {
            "ok": ok and passed_marker,
            "rc": rc,
            "pass_marker": passed_marker,
            "tail": tail,
        }
    else:
        gates["formal_sitop_wire_parity"] = {"ok": False, "error": f"missing {parity_script}"}

    # Gate 9: every Lean name cited by wen/ and docs/papers resolves (pure Python, zero Lean procs)
    anchor_script = root / "formal" / "scripts" / "check_anchor_registry.py"
    if anchor_script.is_file():
        ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(anchor_script), "--root", str(root)], cwd=root)
        passed_marker = "anchor-registry: PASS" in tail
        gates["anchor_registry"] = {"ok": ok and passed_marker, "rc": rc, "pass_marker": passed_marker, "tail": tail}
    else:
        gates["anchor_registry"] = {"ok": False, "error": f"missing {anchor_script}"}

    # Wen <-> Dao bridges: the ledger's sha256s against the committed export and Dao sources
    gates["wen_bridges_ledger"] = check_bridges_ledger(root)
    gates["verified_verdict_wasm"] = check_verified_verdict_wasm(root)

    # Independent checker (nanoda) receipts: red only if a receipt itself is wrong; run --check for the uncovered modules
    nanoda_script = root / "empirical" / "mirror" / "nanoda-receipts-v3" / "generate_receipts.py"
    if nanoda_script.is_file():
        ok, rc, tail = run_cmd([sys.executable, "-B", "-O", str(nanoda_script), "--check"], cwd=root)
        marker = "nanoda-receipts-v3: PASS" in tail
        gates["nanoda_receipts"] = {"ok": ok and marker, "rc": rc, "tail": tail}
    else:
        gates["nanoda_receipts"] = {"ok": False, "error": f"missing {nanoda_script}"}

    # Read-only collab_lighthouse hard-floor check (never fails on SLIPPERY_LIGHTHOUSE drift warnings)
    gates["collab_lighthouse_hard_floors"] = check_collab_lighthouse_hard_floors(root)

    if not args.static_only:
        node_bin = find_node()
        if not node_bin:
            gates["node_runtime"] = {"ok": False, "error": "node executable not found"}
        else:
            # 1. stage2 == stage3 & wen-sitop.wasm (0 imports, 0 floats)
            ok, rc, tail = run_cmd(
                [sys.executable, "-B", "-O", str(root / "wen" / "history" / "wen3-archive" / "wen-sitop" / "verify_wen_sitop.py")],
                cwd=root,
            )
            gates["wen_sitop_bootstrap_and_abi"] = {"ok": ok, "rc": rc, "tail": tail}

            ok, rc, tail = run_cmd(
                [node_bin, "--no-maglev", str(root / "wen" / "tests" / "test_wen_sitop_wasm.mjs")],
                cwd=root,
            )
            gates["wen_sitop_wasm_suite"] = {"ok": ok, "rc": rc, "tail": tail}

            # 2. Unified CLI (26 golden + 6 tamper, JSON payload strictly parsed + test_sitop_cli)
            rc, data, perr, tail = run_cmd_json(
                [node_bin, "--no-maglev", str(root / "wen" / "scripts" / "sitop_cli.mjs"), "demo", "--engine", "wen-sitop", "--json"],
                cwd=root,
            )
            demo_res = validate_demo_payload(rc, data, perr, rebuilt_kernel_ok=bool(args.rebuilt_kernel_ok))
            if not demo_res["ok"]:
                demo_res["tail"] = tail
            gates["wen_sitop_cli_demo"] = demo_res

            rc, data, perr, tail = run_cmd_json(
                [node_bin, "--no-maglev", str(root / "wen" / "scripts" / "sitop_cli.mjs"), "tamper-check", "--engine", "wen-sitop", "--json"],
                cwd=root,
            )
            tamper_res = validate_tamper_payload(rc, data, perr, rebuilt_kernel_ok=bool(args.rebuilt_kernel_ok))
            if not tamper_res["ok"]:
                tamper_res["tail"] = tail
            gates["wen_sitop_cli_tamper"] = tamper_res

            ok, rc, tail = run_cmd(
                [node_bin, "--no-maglev", str(root / "wen" / "tests" / "test_sitop_cli.mjs")],
                cwd=root,
            )
            gates["wen_sitop_cli_suite"] = {"ok": ok, "rc": rc, "tail": tail}

            # 3. 5/5 Web IDE E2E suites
            for suite in (
                "test_web_ide_living_v1.mjs",
                "test_web_ide_v1.mjs",
                "test_web_ide_v2.mjs",
                "test_web_ide_wen3.mjs",
                "test_web_ide_wenli_abduce.mjs",
            ):
                ok, rc, tail = run_cmd(
                    [node_bin, "--no-maglev", str(root / "wen" / "tests" / suite)],
                    cwd=root,
                )
                gates[f"wen_web_{suite}"] = {"ok": ok, "rc": rc, "tail": tail}

        # 4. Open Mirror unit tests + 7/7 live wen-sitop.wasm parity (no silent fallback!) + PATH="" stdlib fallback
        ok, rc, tail = run_cmd(
            [sys.executable, "-B", "-O", "-m", "unittest", "discover", "-s", "mirror/tests", "-p", "test_*.py", "-v"],
            cwd=root,
            timeout_s=900,  # 402 tests with live Lean exports: 433 s on a busy machine (2026-12-22)
        )
        gates["mirror_unittest_suite"] = {"ok": ok, "rc": rc, "tail": tail}

        mirror_wasm_env = os.environ.copy()
        if node_bin:
            node_dir = os.path.dirname(node_bin)
            old_path = mirror_wasm_env.get("PATH", "")
            mirror_wasm_env["PATH"] = f"{node_dir}{os.pathsep}{old_path}" if old_path else node_dir
        rc, data, perr, tail = run_cmd_json(
            [sys.executable, "-B", "-O", "-m", "mirror", "verify-golden", "--wasm", "--json"],
            cwd=root,
            env=mirror_wasm_env,
        )
        mirror_res = validate_mirror_golden_payload(rc, data, perr)
        if not mirror_res["ok"]:
            mirror_res["tail"] = tail
        gates["mirror_verify_golden_wasm"] = mirror_res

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
            gates["cargo_test_daoli_cgg_default"] = {
                "ok": False,
                "rc": -1,
                "tail": "cargo executable not found in PATH or ~/.cargo/bin",
            }
        else:
            cargo_env = os.environ.copy()
            _prepend_path(cargo_env, os.path.dirname(cargo_bin))
            ok, rc, tail = run_cmd(
                [cargo_bin, "test", "--manifest-path", str(root / "wen" / "Cargo.toml"), "-p", "daoli-cgg"],
                cwd=root,
                env=cargo_env,
                timeout_s=600,
            )
            gates["cargo_test_daoli_cgg_default"] = {"ok": ok, "rc": rc, "tail": tail}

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
            if args.with_cargo:
                b_env.setdefault("RUSTFLAGS", "-D warnings")
            ok, rc, tail = run_cmd(
                [sys.executable, "-B", "-O", str(classic_bridges_script), *bridge_flags],
                cwd=root,
                env=b_env,
                timeout_s=900,
            )
            gates["wen_bridges_verify"] = validate_bridge_verify_output(
                ok, rc, tail, kind="classic", min_bridges=30
            )

        # Full general .gwen->Dao bridges verification (49 bridges across 16 files)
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
                ok, rc, tail, kind="general", min_bridges=49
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
    warnings = atlas_warnings(root)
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
