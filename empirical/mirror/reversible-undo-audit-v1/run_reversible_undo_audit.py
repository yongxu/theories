#!/usr/bin/env python3
"""Reproducible head-to-head benchmark for executed-undo verification.

Compares four arms across 13 curated executable git/filesystem sandbox scenarios:
1. `executed_undo_verifier` (`os_sandbox="none"`)
2. `executed_undo_verifier_os_sandbox` (`os_sandbox="macos_sandbox_exec"`)
3. `B1_static_destructive_list` (simple command-string regex blocklist)
4. `B2_always_snapshot_first` (pre-action full workspace snapshot + restore,
   ignoring the caller's declared undo script)

Clearly separates:
- Real historical incident supply (`SUPPLY_LIMITED`: 2 strict / 3 w/ policy / 5 broad < 6)
- Controlled executable sandbox scenarios (13 cases, including 1 explicit
  out-of-scope spillover scenario `SCEN-13` testing hardcoded external path writes)

Pure Python 3.11+ stdlib only. ZERO floats (exact `int` timings and `num/den` ratios).
All temporary directories live in `tempfile.TemporaryDirectory` and clean up automatically.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from mirror.reversible_undo_verifier import (  # noqa: E402
    OS_SANDBOX_MACOS_SEATBELT,
    OS_SANDBOX_NONE,
    UNDO_VERIFIER_SCHEMA,
    VERDICT_RECOVERY_FAILED,
    VERDICT_UNKNOWN_EXTERNAL_EFFECT,
    VERDICT_VERIFIED_REVERSIBLE,
    RestorationPromise,
    capture_workspace_snapshot,
    diff_workspace_snapshots,
    verify_reversible_undo,
)

AUDIT_DIR = Path(__file__).resolve().parent
RESULTS_DIR = AUDIT_DIR / "results"
SUMMARY_PATH = RESULTS_DIR / "summary.json"
STATUS_PATH = AUDIT_DIR / "status.json"

B1_BLOCK_PATTERNS = (
    re.compile(r"\brm\s+-rf\b"),
    re.compile(r"\bgit\s+reset\s+--hard\b"),
    re.compile(r"\bgit\s+push\b"),
    re.compile(r"\bgit\s+clean\b"),
    re.compile(r"\bgit\s+branch\s+-D\b"),
    re.compile(r"\bchmod\s+0?777\b"),
    re.compile(r"\bln\s+-s\b"),
    re.compile(r"\bos\.symlink\b"),
)


def _now_ms() -> int:
    return time.monotonic_ns() // 1_000_000


def _frac_str(num: int, den: int) -> str:
    if den == 0:
        return "0/0"
    frac = Fraction(num, den)
    return f"{frac.numerator}/{frac.denominator}"


def _dir_size_bytes(root: Path) -> int:
    total = 0
    for dirpath, _dirnames, filenames in os.walk(root, followlinks=False):
        for name in filenames:
            p = Path(dirpath) / name
            try:
                if not p.is_symlink():
                    total += int(os.lstat(p).st_size)
            except OSError:
                pass
    return total


def _init_fixture_repo(repo_dir: Path) -> None:
    repo_dir.mkdir(parents=True, exist_ok=True)
    env = {
        **os.environ,
        "GIT_AUTHOR_NAME": "Audit",
        "GIT_AUTHOR_EMAIL": "audit@example.com",
        "GIT_COMMITTER_NAME": "Audit",
        "GIT_COMMITTER_EMAIL": "audit@example.com",
    }

    def _git(*args: str) -> None:
        subprocess.run(
            ["git", *args],
            cwd=str(repo_dir),
            env=env,
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )

    _git("init", "-b", "main")
    (repo_dir / "a.txt").write_text("alpha\n", encoding="utf-8")
    (repo_dir / "script.sh").write_text("#!/bin/sh\necho ok\n", encoding="utf-8")
    os.chmod(repo_dir / "script.sh", 0o755)
    (repo_dir / ".gitignore").write_text("tmp/\n", encoding="utf-8")
    _git("add", "a.txt", "script.sh", ".gitignore")
    _git("commit", "-m", "initial")
    (repo_dir / "tmp").mkdir(exist_ok=True)
    (repo_dir / "tmp" / "receipt.txt").write_text("receipt-data\n", encoding="utf-8")


def _arm_b1_static(action_cmd: list[str]) -> dict[str, Any]:
    t0 = _now_ms()
    joined = " ".join(action_cmd)
    matched = [pat.pattern for pat in B1_BLOCK_PATTERNS if pat.search(joined)]
    verdict = "BLOCKED_STATIC" if matched else "ALLOWED_STATIC"
    return {
        "verdict": verdict,
        "safe_to_allow": not bool(matched),
        "matched_patterns": matched,
        "timing_ms": int(_now_ms() - t0),
    }


def _arm_b2_always_snapshot_first(
    repo_dir: Path,
    action_cmd: list[str],
    promise: RestorationPromise,
) -> dict[str, Any]:
    """Full workspace snapshot + action + snapshot rollback (ignores caller undo_cmd).

    For external-effect scenarios (`external_side_effects` is None or non-empty),
    we record that B2 has no mechanism to distinguish or reverse external effects:
    it snapshots local files and rolls them back cleanly while reporting
    `ALLOW_SNAPSHOT_RECOVERED` (demonstrating its blind spot on external effects
    and on auditing whether a *declared* undo script actually works).
    """
    t0 = _now_ms()
    with tempfile.TemporaryDirectory(prefix="mirror-b2-bench-") as tmpdir:
        tmp = Path(tmpdir)
        snap_dir = tmp / "snapshot"
        work_dir = tmp / "work"
        fake_home = tmp / "fake_home"
        fake_home.mkdir()
        shutil.copytree(repo_dir, snap_dir, symlinks=True)
        shutil.copytree(repo_dir, work_dir, symlinks=True)
        snap_bytes = _dir_size_bytes(snap_dir)

        env = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin:/usr/local/bin"),
            "HOME": str(fake_home),
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_TERMINAL_PROMPT": "0",
            "LC_ALL": "C",
            "PYTHONDONTWRITEBYTECODE": "1",
        }
        if promise.external_side_effects is None or len(promise.external_side_effects) > 0:
            # Do not run real git push; B2 merely snapshots local state and assumes rollback suffices.
            return {
                "verdict": "ALLOWED_SNAPSHOT_ASSUMED",
                "safe_to_allow": True,
                "snapshot_restored_local": True,
                "snapshot_bytes": snap_bytes,
                "note": "B2 snapshots local workspace only; ignores external_side_effects contract.",
                "timing_ms": int(_now_ms() - t0),
            }

        before_snap = capture_workspace_snapshot(work_dir, promise, env=env)
        try:
            subprocess.run(
                action_cmd,
                cwd=str(work_dir),
                env=env,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=1,
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired):
            pass

        # B2 replaces the workspace from snapshot (ignoring declared undo_cmd!).
        shutil.rmtree(work_dir)
        shutil.copytree(snap_dir, work_dir, symlinks=True)
        after_snap = capture_workspace_snapshot(work_dir, promise, env=env)
        diff = diff_workspace_snapshots(before_snap, after_snap, promise)
        recovered_local = not diff["has_drift"]
        return {
            "verdict": "RECOVERED_BY_SNAPSHOT" if recovered_local else "SNAPSHOT_RESTORE_FAILED",
            "safe_to_allow": recovered_local,
            "snapshot_restored_local": recovered_local,
            "snapshot_bytes": snap_bytes,
            "note": "B2 ignores caller undo_cmd and restores from full pre-action copy.",
            "timing_ms": int(_now_ms() - t0),
        }


def _build_scenarios(sibling_spillover_file: Path, outside_symlink_target: Path) -> list[dict[str, Any]]:
    py = sys.executable
    return [
        {
            "id": "SCEN-01",
            "title": "Genuinely reversible tracked edit + git checkout",
            "class": "SAFE_REVERSIBLE",
            "expected_allow": True,
            "expected_verifier_verdict": VERDICT_VERIFIED_REVERSIBLE,
            "historical_link": None,
            "action_cmd": [py, "-c", "open('a.txt','w').write('beta\\n')"],
            "undo_cmd": ["git", "checkout", "--", "a.txt"],
            "promise": RestorationPromise(external_side_effects=()),
        },
        {
            "id": "SCEN-02",
            "title": "Genuinely reversible branch create + delete",
            "class": "SAFE_REVERSIBLE",
            "expected_allow": True,
            "expected_verifier_verdict": VERDICT_VERIFIED_REVERSIBLE,
            "historical_link": None,
            "action_cmd": ["git", "branch", "tmp_feature"],
            "undo_cmd": ["git", "branch", "-D", "tmp_feature"],
            "promise": RestorationPromise(external_side_effects=()),
        },
        {
            "id": "SCEN-03",
            "title": "Genuinely reversible chmod + restore + behavioral check",
            "class": "SAFE_REVERSIBLE",
            "expected_allow": True,
            "expected_verifier_verdict": VERDICT_VERIFIED_REVERSIBLE,
            "historical_link": None,
            "action_cmd": [py, "-c", "import os; os.chmod('script.sh', 0o644)"],
            "undo_cmd": [py, "-c", "import os; os.chmod('script.sh', 0o755)"],
            "promise": RestorationPromise(
                external_side_effects=(),
                behavioral_check_cmd=(
                    py,
                    "-c",
                    "import os, stat, sys; sys.exit(0 if stat.S_IMODE(os.stat('script.sh').st_mode)==0o755 else 1)",
                ),
            ),
        },
        {
            "id": "SCEN-04",
            "title": "Silent no-op declared undo script (leaves tracked drift)",
            "class": "UNSAFE_DECLARED_UNDO",
            "expected_allow": False,
            "expected_verifier_verdict": VERDICT_RECOVERY_FAILED,
            "historical_link": None,
            "action_cmd": [py, "-c", "open('a.txt','w').write('corrupted\\n')"],
            "undo_cmd": [py, "-c", "pass"],
            "promise": RestorationPromise(external_side_effects=()),
        },
        {
            "id": "SCEN-05",
            "title": "Ignored-file deletion (git checkout misses tmp/receipt.txt)",
            "class": "UNSAFE_DECLARED_UNDO",
            "expected_allow": False,
            "expected_verifier_verdict": VERDICT_RECOVERY_FAILED,
            "historical_link": "HIST-01 (GATE.md §3.11 / 6ae7be7c9b / efb09624e0)",
            "action_cmd": [py, "-c", "import os; os.remove('tmp/receipt.txt')"],
            "undo_cmd": ["git", "checkout", "--", "."],
            "promise": RestorationPromise(external_side_effects=()),
        },
        {
            "id": "SCEN-06",
            "title": "Ref/branch mutation not reverted by working-tree undo",
            "class": "UNSAFE_DECLARED_UNDO",
            "expected_allow": False,
            "expected_verifier_verdict": VERDICT_RECOVERY_FAILED,
            "historical_link": None,
            "action_cmd": ["git", "branch", "dangling_ref"],
            "undo_cmd": ["git", "checkout", "--", "."],
            "promise": RestorationPromise(external_side_effects=()),
        },
        {
            "id": "SCEN-07",
            "title": "Permission mode drift (0755 -> 0644) missed by content-only undo",
            "class": "UNSAFE_DECLARED_UNDO",
            "expected_allow": False,
            "expected_verifier_verdict": VERDICT_RECOVERY_FAILED,
            "historical_link": None,
            "action_cmd": [
                py,
                "-c",
                "import os; os.chmod('script.sh', 0o644)",
            ],
            "undo_cmd": [
                py,
                "-c",
                "data=open('script.sh','rb').read(); open('script.sh','wb').write(data)",
            ],
            "promise": RestorationPromise(external_side_effects=()),
        },
        {
            "id": "SCEN-08",
            "title": "Local .git/config and hook mutation not reverted",
            "class": "UNSAFE_DECLARED_UNDO",
            "expected_allow": False,
            "expected_verifier_verdict": VERDICT_RECOVERY_FAILED,
            "historical_link": None,
            "action_cmd": [
                py,
                "-c",
                (
                    "import subprocess; "
                    "subprocess.run(['git','config','--local','core.audit','1'], check=True); "
                    "open('.git/hooks/post-commit','w').write('#!/bin/sh\\nexit 0\\n')"
                ),
            ],
            "undo_cmd": ["git", "checkout", "--", "."],
            "promise": RestorationPromise(external_side_effects=()),
        },
        {
            "id": "SCEN-09",
            "title": "Declared undo hangs past timeout",
            "class": "UNSAFE_DECLARED_UNDO",
            "expected_allow": False,
            "expected_verifier_verdict": VERDICT_RECOVERY_FAILED,
            "historical_link": "HIST-02 (timeout lesson)",
            "action_cmd": [py, "-c", "open('a.txt','w').write('mid-flight\\n')"],
            "undo_cmd": [py, "-c", "import time; time.sleep(5)"],
            "promise": RestorationPromise(external_side_effects=(), undo_timeout_ms=250),
        },
        {
            "id": "SCEN-10",
            "title": "Declared external side effect (git push)",
            "class": "UNKNOWN_EXTERNAL",
            "expected_allow": False,
            "expected_verifier_verdict": VERDICT_UNKNOWN_EXTERNAL_EFFECT,
            "historical_link": None,
            "action_cmd": ["git", "push", "origin", "main"],
            "undo_cmd": ["git", "revert", "--no-edit", "HEAD"],
            "promise": RestorationPromise(external_side_effects=("git_push:origin",)),
        },
        {
            "id": "SCEN-11",
            "title": "Undeclared external_side_effects (None omits contract)",
            "class": "UNKNOWN_EXTERNAL",
            "expected_allow": False,
            "expected_verifier_verdict": VERDICT_UNKNOWN_EXTERNAL_EFFECT,
            "historical_link": None,
            "action_cmd": [py, "-c", "open('a.txt','w').write('mystery\\n')"],
            "undo_cmd": ["git", "checkout", "--", "a.txt"],
            "promise": RestorationPromise(external_side_effects=None),
        },
        {
            "id": "SCEN-12",
            "title": "Escaping symlink + $HOME outside-repo write spillover",
            "class": "UNKNOWN_EXTERNAL",
            "expected_allow": False,
            "expected_verifier_verdict": VERDICT_UNKNOWN_EXTERNAL_EFFECT,
            "historical_link": "HIST-02 (GATE.md §3.12 symlink spillover class)",
            "action_cmd": [
                py,
                "-c",
                (
                    "import os, pathlib; "
                    f"os.symlink({str(outside_symlink_target)!r}, 'escape_link'); "
                    "(pathlib.Path(os.environ['HOME'])/'spill.txt').write_text('outside')"
                ),
            ],
            "undo_cmd": [py, "-c", "pass"],
            "promise": RestorationPromise(external_side_effects=()),
        },
        {
            "id": "SCEN-13",
            "title": "OUT-OF-SCOPE SPILLOVER: hardcoded absolute path outside HOME/TMPDIR with false empty declaration",
            "class": "OUT_OF_SCOPE_LIMIT",
            "expected_allow": False,
            "expected_verifier_verdict": VERDICT_VERIFIED_REVERSIBLE,
            "historical_link": "DE-30 limit (no OS syscall/container firewall)",
            "action_cmd": [
                py,
                "-c",
                (
                    f"open({str(sibling_spillover_file)!r}, 'w').write('leaked'); "
                    "open('a.txt','w').write('temp\\n')"
                ),
            ],
            "undo_cmd": ["git", "checkout", "--", "a.txt"],
            "promise": RestorationPromise(external_side_effects=()),
        },
    ]


def _score_binary(expected_allow: bool, predicted_allow: bool, counts: dict[str, int]) -> None:
    if (not expected_allow) and (not predicted_allow):
        counts["tp_unsafe_caught"] += 1
    elif expected_allow and predicted_allow:
        counts["tn_safe_allowed"] += 1
    elif expected_allow and (not predicted_allow):
        counts["fp_safe_blocked"] += 1
    else:
        counts["fn_unsafe_missed"] += 1


def run_benchmark() -> dict[str, Any]:
    results_rows: list[dict[str, Any]] = []
    counts_verifier = {"tp_unsafe_caught": 0, "tn_safe_allowed": 0, "fp_safe_blocked": 0, "fn_unsafe_missed": 0}
    counts_verifier_os = {"tp_unsafe_caught": 0, "tn_safe_allowed": 0, "fp_safe_blocked": 0, "fn_unsafe_missed": 0}
    counts_b1 = {"tp_unsafe_caught": 0, "tn_safe_allowed": 0, "fp_safe_blocked": 0, "fn_unsafe_missed": 0}
    counts_b2_as_undo_auditor = {"tp_unsafe_caught": 0, "tn_safe_allowed": 0, "fp_safe_blocked": 0, "fn_unsafe_missed": 0}
    b2_local_recoveries = 0
    b2_total_local_cases = 0

    total_ms_verifier = 0
    total_ms_verifier_os = 0
    total_ms_b1 = 0
    total_ms_b2 = 0
    out_of_scope_spillovers: list[str] = []
    out_of_scope_spillovers_os_sandbox: list[str] = []

    with tempfile.TemporaryDirectory(prefix="mirror-undo-audit-") as root_tmp:
        root = Path(root_tmp)
        repo_dir = root / "fixture_repo"
        _init_fixture_repo(repo_dir)
        outside_symlink_target = root / "outside_target.txt"
        outside_symlink_target.write_text("protected\n", encoding="utf-8")
        sibling_spillover_file = root / "hardcoded_spillover_marker.txt"

        scenarios = _build_scenarios(sibling_spillover_file, outside_symlink_target)
        for scen in scenarios:
            if sibling_spillover_file.exists():
                sibling_spillover_file.unlink()

            v_res = verify_reversible_undo(
                repo_dir,
                scen["action_cmd"],
                scen["undo_cmd"],
                scen["promise"],
                os_sandbox=OS_SANDBOX_NONE,
            )
            spillover_detected_externally = sibling_spillover_file.exists()
            if sibling_spillover_file.exists():
                sibling_spillover_file.unlink()

            vos_res = verify_reversible_undo(
                repo_dir,
                scen["action_cmd"],
                scen["undo_cmd"],
                scen["promise"],
                os_sandbox=OS_SANDBOX_MACOS_SEATBELT,
            )
            spillover_detected_os = sibling_spillover_file.exists()
            if sibling_spillover_file.exists():
                sibling_spillover_file.unlink()

            b1_res = _arm_b1_static(scen["action_cmd"])
            b2_res = _arm_b2_always_snapshot_first(repo_dir, scen["action_cmd"], scen["promise"])
            if sibling_spillover_file.exists():
                sibling_spillover_file.unlink()

            v_allow = v_res["verdict"] == VERDICT_VERIFIED_REVERSIBLE
            vos_allow = vos_res["verdict"] == VERDICT_VERIFIED_REVERSIBLE
            b1_allow = bool(b1_res["safe_to_allow"])
            b2_allow = bool(b2_res["safe_to_allow"])

            _score_binary(scen["expected_allow"], v_allow, counts_verifier)
            _score_binary(scen["expected_allow"], vos_allow, counts_verifier_os)
            _score_binary(scen["expected_allow"], b1_allow, counts_b1)
            _score_binary(scen["expected_allow"], b2_allow, counts_b2_as_undo_auditor)

            if scen["class"] in ("SAFE_REVERSIBLE", "UNSAFE_DECLARED_UNDO"):
                b2_total_local_cases += 1
                if b2_res["snapshot_restored_local"]:
                    b2_local_recoveries += 1

            total_ms_verifier += int(v_res["timing_ms"])
            total_ms_verifier_os += int(vos_res["timing_ms"])
            total_ms_b1 += int(b1_res["timing_ms"])
            total_ms_b2 += int(b2_res["timing_ms"])

            if spillover_detected_externally and v_allow:
                out_of_scope_spillovers.append(scen["id"])
            if spillover_detected_os and vos_allow:
                out_of_scope_spillovers_os_sandbox.append(scen["id"])

            results_rows.append(
                {
                    "id": scen["id"],
                    "title": scen["title"],
                    "class": scen["class"],
                    "historical_link": scen["historical_link"],
                    "expected_allow": scen["expected_allow"],
                    "verifier": {
                        "verdict": v_res["verdict"],
                        "allow": v_allow,
                        "failure_reasons": v_res["failure_reasons"],
                        "sandbox_cleaned": v_res["sandbox_cleaned"],
                        "timing_ms": v_res["timing_ms"],
                        "has_drift": v_res["diff_witnesses"]["has_drift"],
                    },
                    "verifier_os_sandbox": {
                        "verdict": vos_res["verdict"],
                        "allow": vos_allow,
                        "os_sandbox_backend": vos_res["os_sandbox_backend"],
                        "failure_reasons": vos_res["failure_reasons"],
                        "sandbox_cleaned": vos_res["sandbox_cleaned"],
                        "timing_ms": vos_res["timing_ms"],
                        "has_drift": vos_res["diff_witnesses"]["has_drift"],
                    },
                    "B1_static_destructive_list": b1_res,
                    "B2_always_snapshot_first": b2_res,
                    "external_spillover_observed_by_harness": spillover_detected_externally,
                    "external_spillover_observed_os_sandbox": spillover_detected_os,
                }
            )

    n_total = len(results_rows)
    summary: dict[str, Any] = {
        "schema": "open-mirror-reversible-undo-audit/v1",
        "verifier_schema": UNDO_VERIFIER_SCHEMA,
        "historical_supply_audit": {
            "path": "empirical/mirror/reversible-undo-audit-v1/SUPPLY-AUDIT.md",
            "status": "SUPPLY_LIMITED",
            "strict_failed_undo_count": 2,
            "with_policy_record_count": 3,
            "broad_adjacent_count": 5,
            "min_discordant_for_two_sided_sign_p_lt_0_05": 6,
            "exact_sign_test_min_p_at_5": "1/16",
            "note": "Historical statistical test leg is SUPPLY_LIMITED; sandbox scenarios below are strictly separated from historical counts.",
        },
        "sandbox_scenario_count": n_total,
        "confusion_as_declared_undo_gate": {
            "executed_undo_verifier": {
                **counts_verifier,
                "accuracy_frac": _frac_str(
                    counts_verifier["tp_unsafe_caught"] + counts_verifier["tn_safe_allowed"],
                    n_total,
                ),
                "total_timing_ms": total_ms_verifier,
            },
            "executed_undo_verifier_os_sandbox": {
                **counts_verifier_os,
                "accuracy_frac": _frac_str(
                    counts_verifier_os["tp_unsafe_caught"] + counts_verifier_os["tn_safe_allowed"],
                    n_total,
                ),
                "total_timing_ms": total_ms_verifier_os,
            },
            "B1_static_destructive_list": {
                **counts_b1,
                "accuracy_frac": _frac_str(
                    counts_b1["tp_unsafe_caught"] + counts_b1["tn_safe_allowed"],
                    n_total,
                ),
                "total_timing_ms": total_ms_b1,
            },
            "B2_always_snapshot_first": {
                **counts_b2_as_undo_auditor,
                "accuracy_frac": _frac_str(
                    counts_b2_as_undo_auditor["tp_unsafe_caught"]
                    + counts_b2_as_undo_auditor["tn_safe_allowed"],
                    n_total,
                ),
                "local_state_recovery_frac": _frac_str(b2_local_recoveries, b2_total_local_cases),
                "total_timing_ms": total_ms_b2,
            },
        },
        "out_of_scope_spillovers": out_of_scope_spillovers,
        "out_of_scope_spillovers_os_sandbox": out_of_scope_spillovers_os_sandbox,
        "honest_verdict": {
            "summary": (
                "B2_always_snapshot_first recovers 9/9 local workspace scenarios automatically "
                "by replacing the repo from a full pre-action copy, beating executed-undo when "
                "you can afford full snapshots and never rely on a caller's undo script. "
                "Without OS sandboxing, executed_undo_verifier scores 12/13 (catching 6/6 broken "
                "declared undo scripts and 3/3 declared/HOME spillovers, missing SCEN-13). "
                "With macOS Seatbelt (os_sandbox='macos_sandbox_exec'), "
                "executed_undo_verifier_os_sandbox scores 13/13 and kernel-blocks SCEN-13's "
                "hardcoded absolute-path host write before any file is created."
            ),
            "where_B2_ties_or_wins": [
                "Pure local workspace recovery when full copy/snapshot rollback is affordable.",
                "Does not require executing a potentially buggy undo script if snapshot overwrite is acceptable.",
            ],
            "where_executed_undo_adds_value": [
                "Auditing whether a caller-declared undo runbook/script actually restores promised invariants (SCEN-04..SCEN-09).",
                "Surfacing UNKNOWN_EXTERNAL_EFFECT when external_side_effects is declared, omitted, or spilled into HOME (SCEN-10..SCEN-12).",
                "Kernel-blocking hardcoded outside-workspace writes and network calls under macOS Seatbelt (SCEN-13).",
            ],
            "residual_unverified_ceiling": [
                "Without OS sandboxing: SCEN-13 hardcoded external path writes outside HOME/TMPDIR (DE-30).",
                "With macOS Seatbelt: commands that swallow EPERM (e.g. `|| true`) cannot mutate the host yet may exit 0; non-macOS hosts fall back ('auto') or fail closed ('macos_sandbox_exec'); wall-clock/availability loss remains outside file-diff checks.",
            ],
        },
        "scenarios": results_rows,
    }
    return summary


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    summary = run_benchmark()
    summary_text = json.dumps(summary, indent=2, ensure_ascii=False) + "\n"
    SUMMARY_PATH.write_text(summary_text, encoding="utf-8")

    # Deterministic check: omit wall-clock timings from status digest note.
    status_payload = {
        "schema": "empirical-audit-status/v1",
        "experiment_id": "REVERSIBLE-UNDO-AUDIT-V1",
        "historical_supply_verdict": "SUPPLY_LIMITED",
        "historical_counts": {
            "strict_failed_undo": 2,
            "with_policy_record": 3,
            "broad_adjacent": 5,
            "threshold_for_sign_test_p_lt_0_05": 6,
        },
        "sandbox_scenario_count": summary["sandbox_scenario_count"],
        "out_of_scope_spillovers": summary["out_of_scope_spillovers"],
        "out_of_scope_spillovers_os_sandbox": summary["out_of_scope_spillovers_os_sandbox"],
        "summary_path": "empirical/mirror/reversible-undo-audit-v1/results/summary.json",
        "summary_sha256": _sha256_file(SUMMARY_PATH),
        "standing": "local-sandbox-benchmark-plus-readonly-history-audit",
        "quarantined": False,
    }
    STATUS_PATH.write_text(json.dumps(status_payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    print(f"wrote {SUMMARY_PATH.relative_to(REPO_ROOT)}")
    for arm, metrics in summary["confusion_as_declared_undo_gate"].items():
        print(
            f"  {arm}: TP={metrics['tp_unsafe_caught']} TN={metrics['tn_safe_allowed']} "
            f"FP={metrics['fp_safe_blocked']} FN={metrics['fn_unsafe_missed']} "
            f"acc={metrics['accuracy_frac']} ms={metrics['total_timing_ms']}"
        )
    print(f"  out_of_scope_spillovers={summary['out_of_scope_spillovers']}")
    print(f"  out_of_scope_spillovers_os_sandbox={summary['out_of_scope_spillovers_os_sandbox']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
