"""Generate full-module strict zero-axiom nanoda dual-kernel receipts bundle (v2).

Runs `lean4export` + `nanoda_bin` sequentially via `mirror.second_checker.run_second_checker`
for the 15 flagship Alignment & Shengsheng boundary modules with `permitted_axioms=()`,
`num_threads=2`, and `timeout_s=300`.

Pure Python 3.11+ standard library only.
Zero floating-point math; zero bare `assert` statements (safe under `python3 -B -O`).
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
import sys
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.second_checker import (  # noqa: E402
    PROOF_OBJECT_DUAL_KERNEL_VERIFIED,
    PROOF_OBJECT_UNVERIFIED,
    STATEMENT_FIDELITY_UNREVIEWED,
    find_second_checker_tools,
    run_second_checker,
    verify_second_checker_receipt,
)

BUNDLE_SCHEMA = "open-mirror-nanoda-receipts-bundle/v1"
DEFAULT_OUTPUT = Path(__file__).resolve().parent / "alignment_boundary_receipts.json"
DEFAULT_NUM_THREADS = 2
DEFAULT_TIMEOUT_S = 300

BOUNDARY_MODULES: tuple[tuple[str, str], ...] = (
    ("BOUNDARY-01", "Dao.Core.Kernel.FiniteLog"),
    ("BOUNDARY-02", "Dao.Core.Kernel.Boundaries"),
    ("BOUNDARY-03", "Dao.Core.Kernel.BeliefFilter"),
    ("BOUNDARY-04", "Dao.Alignment.Theory.CompatCore"),
    ("BOUNDARY-05", "Dao.Alignment.Theory.VortexAndRepair"),
    ("BOUNDARY-06", "Dao.Alignment.Theory.CompatBoundary"),
    ("BOUNDARY-07", "Dao.Alignment.Theory.DecentralizedCompat"),
    ("BOUNDARY-08", "Dao.Alignment.Theory.BrakeReview"),
    ("BOUNDARY-09", "Dao.Alignment.Theory.CompoundingLockIn"),
    ("BOUNDARY-10", "Dao.Alignment.Theory.EndogenousLockIn"),
    ("BOUNDARY-11", "Dao.Alignment.Theory.TimelyObservation"),
    ("BOUNDARY-12", "Dao.Alignment.Theory.CostlyGenerativity"),
    ("BOUNDARY-13", "Dao.Alignment.Theory.OpenProbeWall"),
    ("BOUNDARY-14", "Dao.Alignment.Governance.GovState"),
    ("BOUNDARY-15", "Dao.Alignment.Governance.GovExec"),
)


def _git_short_head(repo_root: Path) -> str:
    proc = subprocess.run(
        ["git", "-c", "core.fsmonitor=false", "rev-parse", "--short=10", "HEAD"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"git rev-parse HEAD failed: {proc.stderr.strip()}")
    return proc.stdout.strip()


def _resolve_default_binary(name: str) -> Path | None:
    candidate = Path.home() / ".local" / "bin" / name
    if candidate.is_file():
        return candidate
    return None


def _elapsed_ms_since(start_ns: int) -> int:
    delta_ns = time.monotonic_ns() - start_ns
    if delta_ns < 0:
        return 0
    return delta_ns // 1_000_000


def generate_bundle(
    *,
    repo_root: Path,
    output_path: Path,
    num_threads: int,
    timeout_s: int,
    nanoda_bin: Path | None,
    lean4export_bin: Path | None,
    formal_dir: Path | None,
) -> dict[str, Any]:
    tools = find_second_checker_tools(
        repo_root,
        nanoda_bin=nanoda_bin,
        lean4export_bin=lean4export_bin,
        formal_dir=formal_dir,
    )
    if not tools.available:
        raise RuntimeError(f"Second-checker tools unavailable: {tools.reason}")

    base_commit = _git_short_head(repo_root)
    generated_at_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    entries: list[dict[str, Any]] = []
    verified_count = 0
    strict_zero_axiom_count = 0
    inj_eq_count = 0
    failed_modules: list[str] = []
    total_checked_decls = 0
    total_elapsed_ms = 0

    for idx, (case_id, module_name) in enumerate(BOUNDARY_MODULES, start=1):
        print(f"[{idx}/{len(BOUNDARY_MODULES)}] Checking {module_name} ...", flush=True)
        start_ns = time.monotonic_ns()
        try:
            receipt = run_second_checker(
                module_name,
                declarations=None,
                repo_root=repo_root,
                formal_dir=tools.formal_dir,
                nanoda_bin=tools.nanoda_bin,
                lean4export_bin=tools.lean4export_bin,
                permitted_axioms=(),
                num_threads=num_threads,
                timeout_s=timeout_s,
                require_current_tree=False,
            )
            elapsed_ms = _elapsed_ms_since(start_ns)
            ver = verify_second_checker_receipt(
                receipt,
                repo_root=repo_root,
                expected_target=module_name,
                require_zero_axioms=True,
            )
        except Exception as exc:  # noqa: BLE001
            elapsed_ms = _elapsed_ms_since(start_ns)
            total_elapsed_ms += elapsed_ms
            failed_modules.append(module_name)
            err_msg = f"{type(exc).__name__}: {exc}"
            print(f"  ERROR ({elapsed_ms} ms): {err_msg}", flush=True)
            entries.append(
                {
                    "case_id": case_id,
                    "module": module_name,
                    "source_path": "formal/" + "/".join(module_name.split(".")) + ".lean",
                    "source_sha256": "",
                    "target_declaration": None,
                    "target_statement_info": None,
                    "status": PROOF_OBJECT_UNVERIFIED,
                    "elapsed_ms": elapsed_ms,
                    "verification_valid": False,
                    "verification_error_code": "RUNNER_EXCEPTION",
                    "verification_note": err_msg,
                    "receipt": {},
                }
            )
            continue

        total_elapsed_ms += elapsed_ms
        obs_axioms = list(receipt.get("axioms_observed") or [])
        perm_axioms = list(receipt.get("permitted_axioms") or [])
        decl_count = int(receipt.get("checked_declarations_count") or 0)
        sorry_count = int(receipt.get("sorry_count") or 0)
        if any(str(a).endswith(".injEq") for a in obs_axioms):
            inj_eq_count += 1

        if ver.valid:
            status = PROOF_OBJECT_DUAL_KERNEL_VERIFIED
            verified_count += 1
            total_checked_decls += decl_count
            if not perm_axioms and not obs_axioms and sorry_count == 0:
                strict_zero_axiom_count += 1
            print(
                f"  OK ({elapsed_ms} ms): decls={decl_count} exported={len(receipt.get('declarations') or [])} "
                f"perm={perm_axioms} obs={obs_axioms}",
                flush=True,
            )
        else:
            status = PROOF_OBJECT_UNVERIFIED
            failed_modules.append(module_name)
            stderr_summary = str(receipt.get("stderr_summary") or "").strip()
            print(
                f"  FAIL ({elapsed_ms} ms): code={ver.error_code} note={ver.note} stderr={stderr_summary}",
                flush=True,
            )

        entries.append(
            {
                "case_id": case_id,
                "module": module_name,
                "source_path": receipt.get("source_path", ""),
                "source_sha256": receipt.get("source_sha256", ""),
                "target_declaration": None,
                "target_statement_info": None,
                "status": status,
                "elapsed_ms": elapsed_ms,
                "verification_valid": ver.valid,
                "verification_error_code": ver.error_code,
                "verification_note": ver.note,
                "receipt": receipt,
            }
        )

    bundle: dict[str, Any] = {
        "schema": BUNDLE_SCHEMA,
        "generated_at_utc": generated_at_utc,
        "base_commit": base_commit,
        "runner_settings": {
            "num_threads": num_threads,
            "timeout_s": timeout_s,
            "sequential": True,
            "nanoda_bin": "nanoda_bin",
            "lean4export_bin": "lean4export",
            "formal_dir": "formal",
        },
        "summary": {
            "total_modules": len(BOUNDARY_MODULES),
            "strict_default_verified_count": verified_count,
            "strict_zero_axiom_full_module_verified_count": strict_zero_axiom_count,
            "inj_eq_propext_disclosures_count": inj_eq_count,
            "failed_modules": failed_modules,
            "total_checked_declarations": total_checked_decls,
            "total_elapsed_ms": total_elapsed_ms,
            "statement_fidelity_default": STATEMENT_FIDELITY_UNREVIEWED,
            "statement_fidelity_note": (
                "nanoda_bin verifies proof-object soundness ONLY. "
                "Prose-vs-Lean-statement fidelity still requires an explicit StatementReviewReceipt."
            ),
        },
        "modules": entries,
    }

    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(json.dumps(bundle, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return bundle


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate strict zero-axiom nanoda dual-kernel receipts for 15 boundary modules."
    )
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--num-threads", type=int, default=DEFAULT_NUM_THREADS)
    parser.add_argument("--timeout-s", type=int, default=DEFAULT_TIMEOUT_S)
    parser.add_argument("--nanoda-bin", type=Path, default=_resolve_default_binary("nanoda_bin"))
    parser.add_argument("--lean4export-bin", type=Path, default=_resolve_default_binary("lean4export"))
    parser.add_argument("--formal-dir", type=Path, default=None)
    args = parser.parse_args(argv)

    if args.num_threads <= 0:
        raise ValueError("--num-threads must be positive")
    if args.timeout_s <= 0:
        raise ValueError("--timeout-s must be positive")

    bundle = generate_bundle(
        repo_root=REPO_ROOT,
        output_path=args.output,
        num_threads=args.num_threads,
        timeout_s=args.timeout_s,
        nanoda_bin=args.nanoda_bin,
        lean4export_bin=args.lean4export_bin,
        formal_dir=args.formal_dir,
    )
    summary = bundle["summary"]
    print(
        f"Done: {summary['strict_zero_axiom_full_module_verified_count']}/{summary['total_modules']} "
        f"strict zero-axiom DUAL_KERNEL_VERIFIED, total_decls={summary['total_checked_declarations']}, "
        f"total_elapsed_ms={summary['total_elapsed_ms']}",
        flush=True,
    )
    if summary["failed_modules"]:
        print(f"FAILED MODULES: {summary['failed_modules']}", flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
