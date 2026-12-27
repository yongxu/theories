"""Single-entrypoint offline verification harness for the Seeing the Way seed.

Runs the deterministic offline verification checks across the zero-axiom Lean core,
architecture firewall, 30 classical + general cross-kernel bridges (count read
dynamically from `wen/bridges/general/general_bridges_ledger.json`), 3-way
governance parity, Dual-WASM verdict kernel & verified gov-exec WASM parity, Q2
native definition graph audit, Open Mirror unit tests, EX9 offline replay, static
repository integrity gates, and optional live independent second-kernel checking
(`nanoda_bin` + `lean4export`).

Pure Python 3 standard library only. Zero bare `assert` statements, zero float
literals or `float()` calls, and zero host-path leaks in emitted receipts.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any, Callable, Sequence

from mirror.verifiers import second_checker

SEED_VERIFY_SCHEMA = "seeing-the-way-seed-verify/v1"

GENERAL_BRIDGES_LEDGER_REL = "wen/bridges/general/general_bridges_ledger.json"


def _read_general_bridges_count(repo_root: Path) -> int | None:
    """Read current general bridge count dynamically from general_bridges_ledger.json."""
    ledger_path = repo_root / GENERAL_BRIDGES_LEDGER_REL
    try:
        data = json.loads(ledger_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    bridges = data.get("bridges") if isinstance(data, dict) else None
    if isinstance(bridges, list):
        return len(bridges)
    return None


def _general_bridges_description(repo_root: Path) -> str:
    count = _read_general_bridges_count(repo_root)
    if count is None:
        return "Verify general .gwen↔Dao bridges (verify_general_bridges.py)"
    return f"Verify {count}/{count} general .gwen↔Dao bridges (verify_general_bridges.py)"


_DEFAULT_REPO_ROOT = Path(__file__).resolve().parent.parent
_INITIAL_GENERAL_BRIDGES_COUNT = _read_general_bridges_count(_DEFAULT_REPO_ROOT)

SCOPE_BOUNDARY_NOTE = (
    "B-TCB / B-INPUT / L4 / 验 ⊭ scope boundary: machine-checked scope covers the zero-axiom "
    "Lean core (formal/core-isolated), import-rank firewall, "
    f"30 classical + {_INITIAL_GENERAL_BRIDGES_COUNT if _INITIAL_GENERAL_BRIDGES_COUNT is not None else 'general'} "
    "general cross-kernel Wen↔Dao bridges, live Dual-WASM / 3-way Lean-Rust-Python differential "
    "parity, verified gov-exec WASM checks, deterministic offline audits, and optional "
    "independent nanoda_bin proof-term checking. "
    "rustc/LLVM WASM32 binary-to-Lean compiler refinement and upstream prose-to-footprint "
    "lifting remain outside machine-checked scope."
)

_HOST_PATH_RE = re.compile(r"/(?:Users|home)/[^\s'\";:,)]+")


@dataclass(frozen=True)
class SeedCheckSpec:
    """Declarative specification for one verification check."""

    name: str
    description: str
    optional: bool = False


DEFAULT_CHECK_SPECS: tuple[SeedCheckSpec, ...] = (
    SeedCheckSpec(
        name="core_isolated_zero_axiom",
        description="Build zero-axiom Mathlib-free Lean core (formal/core-isolated)",
    ),
    SeedCheckSpec(
        name="formal_architecture",
        description="Audit 4-rank Lean import DAG & zero-axiom boundaries (check_architecture.py)",
    ),
    SeedCheckSpec(
        name="wen_bridges_30",
        description="Verify 30/30 cross-kernel Wen↔Dao Lean bridges (verify_bridges.py)",
    ),
    SeedCheckSpec(
        name="wen_general_bridges",
        description=_general_bridges_description(_DEFAULT_REPO_ROOT),
    ),
    SeedCheckSpec(
        name="governance_3way_parity",
        description="Verify bit-exact Lean == Rust == Python SovereignGovernance parity",
    ),
    SeedCheckSpec(
        name="verdict_kernel_parity",
        description="Verify bit-exact live WASM daoli_verdict_wasm == Lean VerdictKernel parity",
    ),
    SeedCheckSpec(
        name="verified_gov_exec_wasm",
        description="Verify Lean-compiled daoli_verified_gov_exec.wasm parity (verify_verified_gov_exec_wasm.py)",
    ),
    SeedCheckSpec(
        name="q2_native_def_graph",
        description="Verify Q2 native .wenz & formal/Dao definition graph SHA-256 audit",
    ),
    SeedCheckSpec(
        name="mirror_tests",
        description="Run Open Mirror stdlib unit & integration test suite",
    ),
    SeedCheckSpec(
        name="ex9_offline_replay",
        description="Verify deterministic zero-GPU EX9 cross-family scaling replay",
    ),
    SeedCheckSpec(
        name="static_repo_integrity",
        description="Run static repository layout, link, privacy, and oracle gates",
    ),
    SeedCheckSpec(
        name="nanoda_second_checker",
        description="Run live independent lean4export + nanoda_bin check on Dao.Core.Kernel.Continuation",
        optional=True,
    ),
)

ALL_CHECK_SPECS: tuple[SeedCheckSpec, ...] = DEFAULT_CHECK_SPECS

_FAST_PROFILE_CHECKS: tuple[str, ...] = (
    "formal_architecture",
    "q2_native_def_graph",
    "ex9_offline_replay",
    "static_repo_integrity",
)

SEED_PROFILES: dict[str, tuple[str, ...]] = {
    "fast": _FAST_PROFILE_CHECKS,
    "mirror": _FAST_PROFILE_CHECKS + ("mirror_tests",),
    "full": (
        "core_isolated_zero_axiom",
        "formal_architecture",
        "wen_bridges_30",
        "wen_general_bridges",
        "governance_3way_parity",
        "verdict_kernel_parity",
        "verified_gov_exec_wasm",
        "q2_native_def_graph",
        "mirror_tests",
        "ex9_offline_replay",
        "static_repo_integrity",
    ),
}

DEFAULT_SEED_PROFILE = "fast"


def _redact_host_paths(text: str, repo_root: Path) -> str:
    """Strip host-specific absolute home/repo paths from receipt summaries."""
    cleaned = text
    root_str = str(repo_root.resolve())
    if root_str:
        cleaned = cleaned.replace(root_str, "<repo>")
    raw_root_str = str(repo_root)
    if raw_root_str and raw_root_str != root_str:
        cleaned = cleaned.replace(raw_root_str, "<repo>")
    home_str = str(Path.home().resolve())
    if home_str:
        cleaned = cleaned.replace(home_str, "<home>")
    cleaned = _HOST_PATH_RE.sub("<host-path>", cleaned)
    return cleaned


def _summarize_output(stdout: str, stderr: str, repo_root: Path, returncode: int) -> str:
    lines = [
        ln.strip()
        for ln in (stdout + "\n" + stderr).splitlines()
        if ln.strip()
    ]
    if not lines:
        raw = f"exited with code {returncode}"
    else:
        raw = " | ".join(lines[-2:]) if returncode != 0 else lines[-1]
    redacted = _redact_host_paths(raw, repo_root)
    if len(redacted) > 320:
        return redacted[:317] + "..."
    return redacted


def _run_subprocess_check(
    name: str,
    cmd: Sequence[str],
    cwd: Path,
    repo_root: Path,
    timeout_s: int = 300,
) -> dict[str, Any]:
    start_ns = time.monotonic_ns()
    try:
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        proc = subprocess.run(
            list(cmd),
            cwd=str(cwd),
            capture_output=True,
            text=True,
            timeout=timeout_s,
            env=env,
            check=False,
        )
        duration_ms = (time.monotonic_ns() - start_ns) // 1_000_000
        status = "PASS" if proc.returncode == 0 else "FAIL"
        summary = _summarize_output(proc.stdout or "", proc.stderr or "", repo_root, proc.returncode)
        return {
            "name": name,
            "status": status,
            "returncode": int(proc.returncode),
            "duration_ms": int(duration_ms),
            "summary": summary,
        }
    except subprocess.TimeoutExpired:
        duration_ms = (time.monotonic_ns() - start_ns) // 1_000_000
        return {
            "name": name,
            "status": "FAIL",
            "returncode": -1,
            "duration_ms": int(duration_ms),
            "summary": f"timed out after {timeout_s}s",
        }
    except OSError as exc:
        duration_ms = (time.monotonic_ns() - start_ns) // 1_000_000
        return {
            "name": name,
            "status": "FAIL",
            "returncode": -1,
            "duration_ms": int(duration_ms),
            "summary": _redact_host_paths(str(exc), repo_root),
        }


def _run_nanoda_second_checker_check(repo_root: Path) -> dict[str, Any]:
    start_ns = time.monotonic_ns()
    tools = second_checker.find_second_checker_tools(repo_root=repo_root)
    if not tools.available:
        duration_ms = (time.monotonic_ns() - start_ns) // 1_000_000
        return {
            "name": "nanoda_second_checker",
            "status": "FAIL",
            "returncode": 1,
            "duration_ms": int(duration_ms),
            "summary": _redact_host_paths(
                f"independent second-checker unavailable ({tools.reason})", repo_root
            ),
        }
    try:
        receipt = second_checker.run_second_checker(
            "Dao.Core.Kernel.Continuation",
            repo_root=repo_root,
            permitted_axioms=(),
        )
        ver = second_checker.verify_second_checker_receipt(
            receipt,
            repo_root=repo_root,
            expected_target="Dao.Core.Kernel.Continuation",
            require_zero_axioms=True,
        )
    except Exception as exc:  # noqa: BLE001
        duration_ms = (time.monotonic_ns() - start_ns) // 1_000_000
        return {
            "name": "nanoda_second_checker",
            "status": "FAIL",
            "returncode": 1,
            "duration_ms": int(duration_ms),
            "summary": _redact_host_paths(f"second-checker error: {exc}", repo_root),
        }

    duration_ms = (time.monotonic_ns() - start_ns) // 1_000_000
    if not ver.valid:
        return {
            "name": "nanoda_second_checker",
            "status": "FAIL",
            "returncode": int(receipt.get("returncode", 1) or 1),
            "duration_ms": int(duration_ms),
            "summary": _redact_host_paths(
                f"receipt verification failed ({ver.error_code}): {ver.note}", repo_root
            ),
        }
    summary = (
        f"nanoda_bin verified Dao.Core.Kernel.Continuation "
        f"({ver.checked_declarations_count} decls, axioms={list(ver.axioms_observed)}, "
        f"sorry={ver.sorry_count})"
    )
    return {
        "name": "nanoda_second_checker",
        "status": "PASS",
        "returncode": 0,
        "duration_ms": int(duration_ms),
        "summary": summary,
    }


def compute_seed_receipt_sha256(payload: dict[str, Any]) -> str:
    """Compute canonical SHA-256 over a seed-verify receipt payload (excluding receipt_sha256)."""
    body = {k: v for k, v in payload.items() if k != "receipt_sha256"}
    canonical = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def verify_seed_receipt(receipt: dict[str, Any]) -> bool:
    """Verify schema, structural fields, and canonical receipt_sha256 integrity."""
    if not isinstance(receipt, dict):
        return False
    if receipt.get("schema") != SEED_VERIFY_SCHEMA:
        return False
    expected = receipt.get("receipt_sha256")
    if not isinstance(expected, str) or len(expected) != 64:
        return False
    actual = compute_seed_receipt_sha256(receipt)
    if expected != actual:
        return False
    checks = receipt.get("checks")
    if not isinstance(checks, list) or not checks:
        return False
    computed_all = all(
        isinstance(item, dict) and item.get("status") == "PASS" and item.get("returncode") == 0
        for item in checks
    )
    return receipt.get("all_passed") is computed_all


def _git_metadata(repo_root: Path) -> tuple[str, bool]:
    head_proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    git_head = head_proc.stdout.strip() if head_proc.returncode == 0 else "unknown"
    dirty_proc = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    git_dirty = bool(dirty_proc.stdout.strip()) if dirty_proc.returncode == 0 else True
    return git_head, git_dirty


def select_checks(
    *,
    only: Sequence[str] | None = None,
    with_nanoda: bool = False,
    profile: str | None = None,
) -> list[SeedCheckSpec]:
    """Resolve ordered checks to run, raising ValueError on unknown profile or check names."""
    if profile is not None and profile not in SEED_PROFILES:
        valid_profiles = ", ".join(SEED_PROFILES)
        raise ValueError(f"Unknown profile {profile!r}; valid profiles: {valid_profiles}")
    by_name = {spec.name: spec for spec in DEFAULT_CHECK_SPECS}
    if only:
        selected: list[SeedCheckSpec] = []
        seen: set[str] = set()
        for raw in only:
            name = raw.strip()
            if not name:
                continue
            if name not in by_name:
                valid = ", ".join(spec.name for spec in DEFAULT_CHECK_SPECS)
                raise ValueError(f"Unknown check {name!r}; valid checks: {valid}")
            if name not in seen:
                selected.append(by_name[name])
                seen.add(name)
        if with_nanoda and "nanoda_second_checker" not in seen:
            selected.append(by_name["nanoda_second_checker"])
        if not selected:
            raise ValueError("--only produced an empty check selection")
        return selected
    if profile is not None:
        selected = [by_name[name] for name in SEED_PROFILES[profile]]
        if with_nanoda and "nanoda_second_checker" not in SEED_PROFILES[profile]:
            selected.append(by_name["nanoda_second_checker"])
        return selected
    return [
        spec
        for spec in DEFAULT_CHECK_SPECS
        if (not spec.optional) or with_nanoda
    ]


def _run_verdict_kernel_parity_check(repo_root: Path) -> dict[str, Any]:
    """Run Rust-vs-Lean `verdict_kernel_parity` plus 3-way `verified_verdict_wasm` when built."""
    py = sys.executable
    base = _run_subprocess_check(
        "verdict_kernel_parity",
        [py, "-B", "-O", "wen/scripts/verify_verdict_kernel_parity.py"],
        repo_root,
        repo_root,
    )
    if base["status"] != "PASS":
        return base

    olean_exists = (
        repo_root / "formal" / ".lake" / "build" / "lib" / "lean" / "Dao" / "Alignment" / "Runtime" / "VerdictWasmModule.olean"
    ).is_file() or (
        repo_root / "formal" / "core-isolated" / ".lake" / "build" / "lib" / "lean" / "Dao" / "Alignment" / "Runtime" / "VerdictWasmModule.olean"
    ).is_file()
    dist_wasm_exists = (repo_root / "wen" / "web" / "dist" / "daoli_verified_verdict.wasm").is_file()
    if not olean_exists and not dist_wasm_exists:
        skip_suffix = " | verified_verdict_wasm skipped (artifact absent)"
        combined = f"{base['summary']}{skip_suffix}"
        if len(combined) > 320:
            combined = combined[: 320 - len(skip_suffix) - 3] + "..." + skip_suffix
        return {
            **base,
            "summary": combined,
            "verified_verdict_wasm_skipped": True,
        }

    total_ms = int(base["duration_ms"])
    emit_cmd = [py, "-B", "-O", "wen/scripts/emit_verified_verdict_wasm.py", "--check"]
    if not olean_exists:
        emit_cmd.append("--no-lean-repro")
    emit_res = _run_subprocess_check(
        "verdict_kernel_parity",
        emit_cmd,
        repo_root,
        repo_root,
    )
    total_ms += int(emit_res["duration_ms"])
    if emit_res["status"] != "PASS":
        emit_res["duration_ms"] = total_ms
        return emit_res

    verify_cmd = [py, "-B", "-O", "wen/scripts/verify_verified_verdict_wasm.py"]
    if not dist_wasm_exists:
        verify_cmd.append("--emit-if-missing")
    verify_res = _run_subprocess_check(
        "verdict_kernel_parity",
        verify_cmd,
        repo_root,
        repo_root,
    )
    total_ms += int(verify_res["duration_ms"])
    if verify_res["status"] != "PASS":
        verify_res["duration_ms"] = total_ms
        return verify_res

    combined = f"{base['summary']} | {verify_res['summary']}"
    if len(combined) > 320:
        combined = combined[:317] + "..."
    return {
        "name": "verdict_kernel_parity",
        "status": "PASS",
        "returncode": 0,
        "duration_ms": total_ms,
        "summary": combined,
    }


def _default_runners(repo_root: Path) -> dict[str, Callable[[], dict[str, Any]]]:
    py = sys.executable
    lakew = repo_root / "formal" / "lakew"
    return {
        "core_isolated_zero_axiom": lambda: _run_subprocess_check(
            "core_isolated_zero_axiom",
            [str(lakew), "-d", "core-isolated", "build"],
            repo_root,
            repo_root,
            timeout_s=600,
        ),
        "formal_architecture": lambda: _run_subprocess_check(
            "formal_architecture",
            [py, "-B", "-O", "formal/scripts/check_architecture.py"],
            repo_root,
            repo_root,
        ),
        "wen_bridges_30": lambda: _run_subprocess_check(
            "wen_bridges_30",
            [py, "-B", "-O", "wen/bridges/verify_bridges.py", "--check", "--no-regen"],
            repo_root,
            repo_root,
        ),
        "wen_general_bridges": lambda: _run_subprocess_check(
            "wen_general_bridges",
            [py, "-B", "-O", "wen/bridges/general/verify_general_bridges.py", "--check", "--formal-dir", "formal"],
            repo_root,
            repo_root,
        ),
        "governance_3way_parity": lambda: _run_subprocess_check(
            "governance_3way_parity",
            [py, "-B", "-O", "wen/scripts/verify_governance_parity.py"],
            repo_root,
            repo_root,
        ),
        "verdict_kernel_parity": lambda: _run_verdict_kernel_parity_check(repo_root),
        "verified_gov_exec_wasm": lambda: _run_subprocess_check(
            "verified_gov_exec_wasm",
            [py, "-B", "-O", "wen/scripts/verify_verified_gov_exec_wasm.py"],
            repo_root,
            repo_root,
        ),
        "q2_native_def_graph": lambda: _run_subprocess_check(
            "q2_native_def_graph",
            [py, "-B", "-O", "wen/scripts/audit_native_def_graph.py", "--check"],
            repo_root,
            repo_root,
        ),
        "mirror_tests": lambda: _run_subprocess_check(
            "mirror_tests",
            [py, "-B", "-O", "-m", "unittest", "discover", "-s", "mirror/tests", "-p", "test_*.py"],
            repo_root,
            repo_root,
            timeout_s=600,
        ),
        "ex9_offline_replay": lambda: _run_subprocess_check(
            "ex9_offline_replay",
            [py, "-B", "-O", "empirical/llm/real-llm-gpu-followup/replay_ex9.py", "--check"],
            repo_root,
            repo_root,
        ),
        "static_repo_integrity": lambda: _run_subprocess_check(
            "static_repo_integrity",
            [py, "-B", "-O", "wen/scripts/cutover_verify.py", "--static-only"],
            repo_root,
            repo_root,
        ),
        "nanoda_second_checker": lambda: _run_nanoda_second_checker_check(repo_root),
    }


def run_seed_verification(
    *,
    repo_root: Path | None = None,
    only: Sequence[str] | None = None,
    with_nanoda: bool = False,
    profile: str | None = None,
    runner_overrides: dict[str, Callable[[], dict[str, Any]]] | None = None,
) -> dict[str, Any]:
    """Execute selected offline seed verification checks and return an unkeyed SHA-256 JSON receipt."""
    root = Path(repo_root).resolve() if repo_root is not None else Path(__file__).resolve().parent.parent
    selected = select_checks(only=only, with_nanoda=with_nanoda, profile=profile)
    recorded_profile = "custom" if only else (profile if profile is not None else "full")
    runners = _default_runners(root)
    if runner_overrides:
        runners.update(runner_overrides)

    tools = second_checker.find_second_checker_tools(repo_root=root)
    git_head, git_dirty = _git_metadata(root)

    checks_out: list[dict[str, Any]] = []
    for spec in selected:
        raw = runners[spec.name]()
        summary = _redact_host_paths(str(raw.get("summary", "")), root)
        entry: dict[str, Any] = {
            "name": str(raw.get("name", spec.name)),
            "status": str(raw.get("status", "FAIL")),
            "returncode": int(raw.get("returncode", 1)),
            "duration_ms": int(raw.get("duration_ms", 0)),
            "summary": summary,
        }
        if "verified_verdict_wasm_skipped" in raw:
            entry["verified_verdict_wasm_skipped"] = bool(raw["verified_verdict_wasm_skipped"])
        checks_out.append(entry)

    all_passed = all(
        item["status"] == "PASS" and item["returncode"] == 0 for item in checks_out
    )
    payload: dict[str, Any] = {
        "schema": SEED_VERIFY_SCHEMA,
        "profile": recorded_profile,
        "git_head": git_head,
        "git_dirty": bool(git_dirty),
        "nanoda_tools_detected": bool(tools.available),
        "checks": checks_out,
        "all_passed": bool(all_passed),
        "scope_boundary": SCOPE_BOUNDARY_NOTE,
    }
    payload["receipt_sha256"] = compute_seed_receipt_sha256(payload)
    return payload


def format_seed_report(receipt: dict[str, Any]) -> str:
    """Render a concise human-readable summary of a verify-seed receipt."""
    lines = [
        f"Seeing the Way · Seed Verification ({receipt.get('schema', '')})",
        f"profile={receipt.get('profile', 'unknown')} | "
        f"git_head={str(receipt.get('git_head', ''))[:12]} | "
        f"git_dirty={receipt.get('git_dirty')} | "
        f"nanoda_tools_detected={receipt.get('nanoda_tools_detected')} | "
        f"all_passed={receipt.get('all_passed')}",
        "-" * 72,
    ]
    for item in receipt.get("checks", ()):
        lines.append(
            f"[{item['status']}] {item['name']} ({item['duration_ms']} ms): {item['summary']}"
        )
    lines.append("-" * 72)
    lines.append(f"Scope: {receipt.get('scope_boundary', '')}")
    lines.append(f"receipt_sha256={receipt.get('receipt_sha256', '')}")
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="verify-seed",
        description="Single-entrypoint offline verification for the Seeing the Way seed.",
    )
    parser.add_argument("--list", action="store_true", help="List available checks and exit.")
    parser.add_argument(
        "--profile",
        choices=("fast", "mirror", "full"),
        default="fast",
        help="Verification check profile (default: fast, pure Python stdlib).",
    )
    parser.add_argument(
        "--only",
        default=None,
        help="Comma-separated subset of check names to run.",
    )
    parser.add_argument(
        "--with-nanoda",
        action="store_true",
        help="Include live lean4export + nanoda_bin independent second-checker verification.",
    )
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON receipt.")
    parser.add_argument("--out", default=None, help="Optional file path to write JSON receipt.")
    parser.add_argument(
        "--repo-root",
        default=None,
        help="Repository root directory (defaults to parent of mirror/).",
    )
    args = parser.parse_args(argv)

    if args.list:
        payload = [
            {
                "name": spec.name,
                "optional": spec.optional,
                "description": spec.description,
            }
            for spec in DEFAULT_CHECK_SPECS
        ]
        if args.as_json:
            print(json.dumps(payload, ensure_ascii=False, indent=2))
        else:
            for item in payload:
                opt = " [optional: --with-nanoda]" if item["optional"] else ""
                print(f"- {item['name']}{opt}: {item['description']}")
            print("Profiles:")
            for prof_name, prof_checks in SEED_PROFILES.items():
                print(f"  - {prof_name}: {', '.join(prof_checks)}")
        return 0

    only_items = [part for part in args.only.split(",")] if args.only else None
    repo_root = Path(args.repo_root).resolve() if args.repo_root else None
    receipt = run_seed_verification(
        repo_root=repo_root,
        only=only_items,
        with_nanoda=bool(args.with_nanoda),
        profile=args.profile,
    )

    if args.out is not None:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(
            json.dumps(receipt, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
        )

    if args.as_json:
        print(json.dumps(receipt, ensure_ascii=False, indent=2))
    else:
        print(format_seed_report(receipt))

    return 0 if receipt["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
