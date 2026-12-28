#!/usr/bin/env python3
"""Read-only swarm preflight and worktree audit CLI.

Pure Python 3.11+ standard library only; safe under ``python3 -B -O``.
Zero bare ``assert`` statements and zero floating-point verdict logic
(all load and swap comparisons use exact integer arithmetic).
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
from typing import Any, Callable

LOOSE_OBJECT_THRESHOLD: int = 6700
LOAD_AMBER_GT_HUNDREDTHS: int = 2000
LOAD_RED_GE_HUNDREDTHS: int = 2400

# Exact Single-Integrator SSOT list (26 paths).
SINGLE_INTEGRATOR_SSOT_PATHS: tuple[str, ...] = (
    "formal/Dao/Core.lean",
    "formal/Dao/Alignment.lean",
    "formal/Dao/Analysis.lean",
    "formal/Dao/Learning.lean",
    "formal/Dao/Test/Axioms.lean",
    "formal/Dao/Test/SpineChallengeContract.lean",
    "formal/Dao/Test/ExtensionChallengeContract.lean",
    "formal/Dao/Test/spine_comparator_manifest.json",
    "formal/Dao/Test/extension_comparator_manifest.json",
    "formal/INDEX.md",
    "formal/layers.toml",
    "wen/atlas/dynamics_catalog.json",
    "wen/spec/native_def_graph_audit.json",
    "empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json",
    "empirical/TESTS.md",
    "empirical/TESTS.zh.md",
    "docs/LOOP.md",
    "docs/LOOP-NOTES.md",
    "docs/THE-WHOLE-PICTURE.md",
    "docs/THE-WHOLE-PICTURE.zh.md",
    "docs/TCB-ASSUMPTIONS.zh.md",
    "docs/KERNEL.md",
    "docs/KERNEL.zh.md",
    "docs/README.md",
    "docs/design/README.md",
    "docs/design/TCB-THREAT-MODEL.zh.md",
)

DEFAULT_LIGHT_SLOT_DIR: str = "/tmp/theories-light-slot"

_LOAD_RE: re.Pattern[str] = re.compile(
    r"load averages?:\s*([0-9]+(?:\.[0-9]+)?)[,\s]+([0-9]+(?:\.[0-9]+)?)[,\s]+([0-9]+(?:\.[0-9]+)?)"
)
_SWAP_FIELD_RE: re.Pattern[str] = re.compile(
    r"\b(total|used|free)\s*=\s*([0-9]+)(?:\.([0-9]+))?\s*([BKMGT](?:i?B)?)\b",
    re.IGNORECASE,
)
_UNIT_MULT_BYTES: dict[str, int] = {
    "B": 1,
    "K": 1024,
    "KB": 1024,
    "KIB": 1024,
    "M": 1024 * 1024,
    "MB": 1024 * 1024,
    "MIB": 1024 * 1024,
    "G": 1024 * 1024 * 1024,
    "GB": 1024 * 1024 * 1024,
    "GIB": 1024 * 1024 * 1024,
    "T": 1024 * 1024 * 1024 * 1024,
    "TB": 1024 * 1024 * 1024 * 1024,
    "TIB": 1024 * 1024 * 1024 * 1024,
}


@dataclass(frozen=True)
class CmdResult:
    rc: int
    stdout: str
    stderr: str


Runner = Callable[..., CmdResult]


def _default_run(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    timeout_s: int = 10,
) -> CmdResult:
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd is not None else None,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        return CmdResult(rc=proc.returncode, stdout=proc.stdout, stderr=proc.stderr)
    except FileNotFoundError as exc:
        return CmdResult(rc=127, stdout="", stderr=str(exc))
    except subprocess.TimeoutExpired:
        return CmdResult(rc=124, stdout="", stderr=f"timeout_after_{timeout_s}s")
    except OSError as exc:
        return CmdResult(rc=126, stdout="", stderr=str(exc))


def _parse_hundredths(token: str) -> int | None:
    if not token:
        return None
    if "." in token:
        parts = token.split(".")
        if len(parts) != 2 or not parts[0].isdigit() or not parts[1].isdigit():
            return None
        whole = int(parts[0])
        frac = (parts[1] + "00")[:2]
        return whole * 100 + int(frac)
    if not token.isdigit():
        return None
    return int(token) * 100


def parse_uptime_output(text: str) -> dict[str, Any]:
    raw = text.strip()
    match = _LOAD_RE.search(raw)
    if match is None:
        return {
            "ok": False,
            "unknown": True,
            "error": "unparseable_uptime_load",
            "raw": raw,
        }
    l1 = _parse_hundredths(match.group(1))
    l5 = _parse_hundredths(match.group(2))
    l15 = _parse_hundredths(match.group(3))
    if l1 is None or l5 is None or l15 is None:
        return {
            "ok": False,
            "unknown": True,
            "error": "invalid_load_number",
            "raw": raw,
        }
    return {
        "ok": True,
        "load1m_hundredths": l1,
        "load5m_hundredths": l5,
        "load15m_hundredths": l15,
        "raw": raw,
    }


def _decimal_bytes(int_part: str, frac_part: str, unit: str) -> int | None:
    mult = _UNIT_MULT_BYTES.get(unit.upper())
    if mult is None or not int_part.isdigit():
        return None
    if frac_part and not frac_part.isdigit():
        return None
    digits = len(frac_part)
    scale = 10**digits
    numerator = (int(int_part) * scale + int(frac_part or "0")) * mult
    return numerator // scale


def parse_swapusage_output(text: str) -> dict[str, Any]:
    raw = text.strip()
    parsed: dict[str, int] = {}
    for match in _SWAP_FIELD_RE.finditer(raw):
        key = match.group(1).lower()
        val = _decimal_bytes(match.group(2), match.group(3) or "", match.group(4))
        if val is None:
            return {
                "ok": False,
                "unknown": True,
                "error": f"invalid_swap_value_{key}",
                "raw": raw,
            }
        parsed[key] = val
    if not all(k in parsed for k in ("total", "used", "free")):
        return {
            "ok": False,
            "unknown": True,
            "error": "missing_swap_fields",
            "raw": raw,
        }
    total_b = parsed["total"]
    used_b = parsed["used"]
    free_b = parsed["free"]
    used_bps = (used_b * 10000) // total_b if total_b > 0 else 0
    return {
        "ok": True,
        "total_bytes": total_b,
        "used_bytes": used_b,
        "free_bytes": free_b,
        "used_bps": used_bps,
        "raw": raw,
    }


def parse_df_k_output(text: str) -> dict[str, Any]:
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    if len(lines) < 2:
        return {
            "ok": False,
            "unknown": True,
            "error": "df_output_too_short",
            "raw": text.strip(),
        }
    parts = lines[-1].split()
    offset: int | None = None
    if len(parts) >= 6 and parts[1].isdigit() and parts[2].isdigit() and parts[3].isdigit():
        offset = 1
    elif len(parts) >= 5 and parts[0].isdigit() and parts[1].isdigit() and parts[2].isdigit():
        offset = 0
    if offset is None:
        return {
            "ok": False,
            "unknown": True,
            "error": "unparseable_df_line",
            "raw": lines[-1],
        }
    total_kib = int(parts[offset])
    used_kib = int(parts[offset + 1])
    available_kib = int(parts[offset + 2])
    capacity_pct = parts[offset + 3]
    mount = parts[-1]
    return {
        "ok": True,
        "total_kib": total_kib,
        "used_kib": used_kib,
        "available_kib": available_kib,
        "capacity_pct": capacity_pct,
        "mount": mount,
    }


def compute_verdict(load: dict[str, Any], swap: dict[str, Any]) -> dict[str, Any]:
    unknown: list[str] = []
    reasons: list[str] = []

    load_val = load.get("load1m_hundredths")
    load_ok = load.get("ok") is True and type(load_val) is int and load_val >= 0
    if not load_ok:
        unknown.append("uptime_load")

    swap_total = swap.get("total_bytes")
    swap_used = swap.get("used_bytes")
    swap_ok = (
        swap.get("ok") is True
        and type(swap_total) is int
        and type(swap_used) is int
        and swap_total >= 0
        and swap_used >= 0
    )
    if not swap_ok:
        unknown.append("swapusage")

    load_red = load_ok and load_val >= LOAD_RED_GE_HUNDREDTHS
    load_amber = load_ok and not load_red and load_val > LOAD_AMBER_GT_HUNDREDTHS

    swap_red = swap_ok and swap_total > 0 and swap_used * 10 > swap_total * 9
    swap_amber = (
        swap_ok
        and not swap_red
        and swap_total > 0
        and swap_used * 20 >= swap_total * 17
    )

    if load_red:
        reasons.append(f"load1m_hundredths={load_val}>={LOAD_RED_GE_HUNDREDTHS}")
    elif load_amber:
        reasons.append(f"load1m_hundredths={load_val}>{LOAD_AMBER_GT_HUNDREDTHS}")

    if swap_red:
        reasons.append("swap_used_gt_90pct")
    elif swap_amber:
        reasons.append("swap_used_ge_85pct")

    if load_red or swap_red:
        verdict = "RED"
    elif unknown:
        verdict = "UNKNOWN"
    elif load_amber or swap_amber:
        verdict = "AMBER"
    else:
        verdict = "GREEN"

    return {
        "verdict": verdict,
        "reasons": reasons,
        "unknown": unknown,
    }


def _pid_is_alive(pid: int) -> bool:
    if pid <= 0:
        return False
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    except OSError:
        return False
    return True


def inspect_light_slot(
    slot_dir: Path | None = None,
    *,
    pid_alive_fn: Callable[[int], bool] = _pid_is_alive,
) -> dict[str, Any]:
    target = (
        slot_dir
        if slot_dir is not None
        else Path(os.environ.get("DAO_LIGHT_SLOT_DIR", DEFAULT_LIGHT_SLOT_DIR))
    )
    try:
        st = os.lstat(target)
    except FileNotFoundError:
        return {
            "path": str(target),
            "exists": False,
            "is_symlink": False,
            "slots": [],
            "other_entries": [],
            "active_count": 0,
            "stale_count": 0,
        }
    except OSError as exc:
        return {
            "path": str(target),
            "exists": False,
            "unknown": True,
            "error": str(exc),
            "slots": [],
            "other_entries": [],
            "active_count": 0,
            "stale_count": 0,
        }

    if stat.S_ISLNK(st.st_mode):
        return {
            "path": str(target),
            "exists": True,
            "is_symlink": True,
            "warning": "symlinked_slot_dir",
            "slots": [],
            "other_entries": [],
            "active_count": 0,
            "stale_count": 0,
        }
    if not stat.S_ISDIR(st.st_mode):
        return {
            "path": str(target),
            "exists": True,
            "is_symlink": False,
            "warning": "not_a_directory",
            "slots": [],
            "other_entries": [],
            "active_count": 0,
            "stale_count": 0,
        }

    slots: list[dict[str, Any]] = []
    other_entries: list[str] = []
    active_count = 0
    stale_count = 0

    try:
        entries = sorted(os.listdir(target))
    except OSError as exc:
        return {
            "path": str(target),
            "exists": True,
            "is_symlink": False,
            "unknown": True,
            "error": str(exc),
            "slots": [],
            "other_entries": [],
            "active_count": 0,
            "stale_count": 0,
        }

    for name in entries:
        if not (name.startswith("slot-") and name.endswith(".lock")):
            other_entries.append(name)
            continue
        lock_path = target / name
        pid: int | None = None
        alive: bool | None = None
        mtime_epoch: int | None = None
        try:
            lst = os.lstat(lock_path)
            mtime_epoch = lst.st_mtime_ns // 1_000_000_000
        except OSError:
            pass
        pid_file = lock_path / "pid"
        if pid_file.is_file():
            try:
                raw_pid = pid_file.read_text(encoding="utf-8", errors="replace").strip()
                if raw_pid.isdigit():
                    pid = int(raw_pid)
                    alive = pid_alive_fn(pid)
            except OSError:
                pid = None
                alive = None
        if alive is True:
            active_count += 1
        elif alive is False:
            stale_count += 1
        slots.append(
            {
                "name": name,
                "pid": pid,
                "alive": alive,
                "mtime_epoch": mtime_epoch,
            }
        )

    return {
        "path": str(target),
        "exists": True,
        "is_symlink": False,
        "slots": slots,
        "other_entries": other_entries,
        "active_count": active_count,
        "stale_count": stale_count,
    }


def collect_bonfire_collab_status(
    *,
    run: Runner = _default_run,
    which_fn: Callable[[str], str | None] = shutil.which,
) -> dict[str, Any]:
    binary = which_fn("bonfire-collab")
    if not binary:
        return {"available": False, "ok": False, "reason": "not_found"}
    res = run([binary, "status"], timeout_s=5)
    summary_lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()][:5]
    return {
        "available": True,
        "ok": res.rc == 0,
        "rc": res.rc,
        "summary": summary_lines,
        "stderr": res.stderr.strip()[:200] if res.stderr else "",
    }


def parse_count_objects_v(text: str) -> dict[str, Any]:
    counts: dict[str, int] = {}
    warnings: list[str] = []
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("warning:"):
            warnings.append(line)
            continue
        if ":" in line:
            key, val = line.split(":", 1)
            val_s = val.strip()
            if val_s.isdigit():
                counts[key.strip()] = int(val_s)
    loose_count = counts.get("count")
    if loose_count is None:
        return {
            "ok": False,
            "unknown": True,
            "error": "missing_loose_object_count",
            "warnings": warnings,
            "raw_counts": counts,
        }
    return {
        "ok": True,
        "loose_count": loose_count,
        "in_pack": counts.get("in-pack", 0),
        "packs": counts.get("packs", 0),
        "garbage": counts.get("garbage", 0),
        "warnings": warnings,
        "raw_counts": counts,
    }


def inspect_git_health(
    repo_root: Path,
    *,
    loose_threshold: int = LOOSE_OBJECT_THRESHOLD,
    run: Runner = _default_run,
) -> dict[str, Any]:
    common_res = run(
        ["git", "-C", str(repo_root), "rev-parse", "--git-common-dir"],
        timeout_s=5,
    )
    if common_res.rc != 0 or not common_res.stdout.strip():
        return {
            "ok": False,
            "unknown": True,
            "error": "git_common_dir_failed",
            "stderr": common_res.stderr.strip()[:200],
        }
    raw_common = Path(common_res.stdout.strip())
    common_dir = raw_common if raw_common.is_absolute() else (repo_root / raw_common)
    common_dir = common_dir.resolve()

    gc_log_path = common_dir / "gc.log"
    gc_log: dict[str, Any]
    if gc_log_path.is_file():
        try:
            st = gc_log_path.stat()
            first_line = ""
            with gc_log_path.open("r", encoding="utf-8", errors="replace") as fh:
                for line in fh:
                    stripped = line.strip()
                    if stripped:
                        first_line = stripped[:200]
                        break
            gc_log = {
                "exists": True,
                "path": str(gc_log_path),
                "mtime_epoch": st.st_mtime_ns // 1_000_000_000,
                "size_bytes": st.st_size,
                "first_line": first_line,
            }
        except OSError as exc:
            gc_log = {
                "exists": True,
                "path": str(gc_log_path),
                "unknown": True,
                "error": str(exc),
            }
    else:
        gc_log = {
            "exists": False,
            "path": str(gc_log_path),
        }

    obj_res = run(["git", "-C", str(repo_root), "count-objects", "-v"], timeout_s=10)
    combined_obj = "\n".join(p for p in (obj_res.stderr, obj_res.stdout) if p)
    if obj_res.rc != 0:
        count_objects: dict[str, Any] = {
            "ok": False,
            "unknown": True,
            "error": f"count_objects_rc_{obj_res.rc}",
            "stderr": obj_res.stderr.strip()[:200],
        }
        loose_over = None
    else:
        count_objects = parse_count_objects_v(combined_obj)
        if count_objects.get("ok") is True:
            loose_over = count_objects["loose_count"] > loose_threshold
            count_objects["loose_threshold"] = loose_threshold
            count_objects["loose_over_threshold"] = loose_over
        else:
            loose_over = None

    return {
        "ok": count_objects.get("ok") is True,
        "common_git_dir": str(common_dir),
        "gc_log": gc_log,
        "count_objects": count_objects,
        "loose_threshold": loose_threshold,
        "loose_over_threshold": loose_over,
    }


def _normalize_repo_path(path: str) -> str:
    norm = path.strip().replace("\\", "/")
    while norm.startswith("./"):
        norm = norm[2:]
    return norm


def parse_worktree_list_porcelain(text: str) -> list[dict[str, Any]]:
    worktrees: list[dict[str, Any]] = []
    cur: dict[str, Any] | None = None
    for raw_line in text.splitlines():
        line = raw_line.rstrip("\r\n")
        if not line.strip():
            if cur is not None:
                worktrees.append(cur)
                cur = None
            continue
        if line.startswith("worktree "):
            if cur is not None:
                worktrees.append(cur)
            cur = {"path": line[len("worktree ") :]}
        elif cur is None:
            continue
        elif line.startswith("HEAD "):
            cur["head"] = line[len("HEAD ") :].strip()
        elif line.startswith("branch "):
            cur["branch"] = line[len("branch ") :].strip()
        elif line == "detached":
            cur["detached"] = True
        elif line == "bare":
            cur["bare"] = True
        elif line.startswith("locked"):
            cur["locked"] = True
        elif line.startswith("prunable"):
            cur["prunable"] = True
    if cur is not None:
        worktrees.append(cur)
    return worktrees


def parse_status_porcelain(text: str) -> list[str]:
    paths: list[str] = []
    for raw_line in text.splitlines():
        if len(raw_line) < 4:
            continue
        entry = raw_line[3:]
        if " -> " in entry:
            old_p, new_p = entry.split(" -> ", 1)
            for p in (old_p, new_p):
                norm = _normalize_repo_path(p.strip('"'))
                if norm and norm not in paths:
                    paths.append(norm)
        else:
            norm = _normalize_repo_path(entry.strip('"'))
            if norm and norm not in paths:
                paths.append(norm)
    return paths


def _paths_overlap(dirty_path: str, target_path: str) -> bool:
    d = _normalize_repo_path(dirty_path)
    t = _normalize_repo_path(target_path)
    if d == t:
        return True
    if d.endswith("/") and t.startswith(d):
        return True
    if t.endswith("/") and d.startswith(t):
        return True
    return False


def _find_overlaps(dirty_paths: list[str], targets: list[str] | tuple[str, ...]) -> list[str]:
    hits: list[str] = []
    for target in targets:
        t_norm = _normalize_repo_path(target)
        if any(_paths_overlap(dirty, t_norm) for dirty in dirty_paths):
            if t_norm not in hits:
                hits.append(t_norm)
    return sorted(hits)


def _is_main_checkout(wt_path: Path, common_git_dir: Path | None, index: int) -> bool:
    if common_git_dir is not None and common_git_dir.name == ".git":
        try:
            return wt_path.resolve() == common_git_dir.parent.resolve()
        except OSError:
            pass
    return index == 0


def inspect_worktrees(
    repo_root: Path,
    *,
    common_git_dir: Path | None = None,
    check_paths: list[str] | None = None,
    audit: bool = False,
    run: Runner = _default_run,
) -> dict[str, Any]:
    normalized_check_paths = [
        _normalize_repo_path(p) for p in (check_paths or []) if _normalize_repo_path(p)
    ]
    wt_res = run(
        ["git", "-C", str(repo_root), "worktree", "list", "--porcelain"],
        timeout_s=10,
    )
    if wt_res.rc != 0:
        return {
            "ok": False,
            "unknown": True,
            "error": f"worktree_list_rc_{wt_res.rc}",
            "stderr": wt_res.stderr.strip()[:200],
            "worktrees": [],
            "ssot_overlaps": [],
            "check_path_overlaps": [],
        }

    entries = parse_worktree_list_porcelain(wt_res.stdout)
    worktrees_out: list[dict[str, Any]] = []
    ssot_overlap_hits: list[dict[str, Any]] = []
    check_overlap_hits: list[dict[str, Any]] = []

    for idx, entry in enumerate(entries):
        wt_path = Path(entry["path"])
        head = entry.get("head", "")
        branch = entry.get("branch", "")
        is_main = _is_main_checkout(wt_path, common_git_dir, idx)

        st_res = run(
            ["git", "--no-optional-locks", "-C", str(wt_path), "status", "--porcelain"],
            timeout_s=10,
        )
        status_ok = st_res.rc == 0
        dirty_paths = parse_status_porcelain(st_res.stdout) if status_ok else []
        ssot_hits = _find_overlaps(dirty_paths, SINGLE_INTEGRATOR_SSOT_PATHS)
        check_hits = (
            _find_overlaps(dirty_paths, normalized_check_paths)
            if normalized_check_paths
            else []
        )

        if ssot_hits:
            ssot_overlap_hits.append(
                {
                    "worktree": str(wt_path),
                    "branch": branch,
                    "paths": ssot_hits,
                }
            )
        if check_hits:
            check_overlap_hits.append(
                {
                    "worktree": str(wt_path),
                    "branch": branch,
                    "paths": check_hits,
                }
            )

        record: dict[str, Any] = {
            "path": str(wt_path),
            "head": head,
            "branch": branch,
            "is_main_checkout": is_main,
            "status_ok": status_ok,
            "dirty_count": len(dirty_paths),
            "ssot_overlaps": ssot_hits,
            "check_path_overlaps": check_hits,
        }

        if audit:
            if is_main:
                record["classification"] = "main_checkout"
                record["classification_reason"] = "primary_checkout"
            elif not status_ok:
                record["classification"] = "active_dirty_preserve"
                record["classification_reason"] = "status_unreadable"
            elif dirty_paths:
                record["classification"] = "active_dirty_preserve"
                record["classification_reason"] = "dirty_working_tree"
            elif not head:
                record["classification"] = "unmerged_clean_preserve"
                record["classification_reason"] = "missing_head"
            else:
                anc_res = run(
                    [
                        "git",
                        "-C",
                        str(repo_root),
                        "merge-base",
                        "--is-ancestor",
                        head,
                        "main",
                    ],
                    timeout_s=5,
                )
                if anc_res.rc == 0:
                    record["classification"] = "merged_clean_candidate"
                    record["classification_reason"] = "clean_and_ancestor_of_main"
                elif anc_res.rc == 1:
                    record["classification"] = "unmerged_clean_preserve"
                    record["classification_reason"] = "clean_not_ancestor_of_main"
                else:
                    record["classification"] = "unmerged_clean_preserve"
                    record["classification_reason"] = f"ancestor_check_rc_{anc_res.rc}"

        worktrees_out.append(record)

    result: dict[str, Any] = {
        "ok": True,
        "worktree_count": len(worktrees_out),
        "ssot_path_count": len(SINGLE_INTEGRATOR_SSOT_PATHS),
        "check_paths": normalized_check_paths,
        "ssot_overlaps": ssot_overlap_hits,
        "check_path_overlaps": check_overlap_hits,
        "worktrees": worktrees_out,
    }
    if audit:
        summary: dict[str, int] = {
            "main_checkout": 0,
            "merged_clean_candidate": 0,
            "unmerged_clean_preserve": 0,
            "active_dirty_preserve": 0,
        }
        for rec in worktrees_out:
            cls = rec.get("classification")
            if cls in summary:
                summary[cls] += 1
        result["audit_summary"] = summary
    return result


def resolve_repo_root(explicit: Path | None, *, run: Runner = _default_run) -> Path:
    if explicit is not None:
        return explicit.resolve()
    res = run(["git", "rev-parse", "--show-toplevel"], cwd=Path.cwd(), timeout_s=5)
    if res.rc == 0 and res.stdout.strip():
        return Path(res.stdout.strip()).resolve()
    return Path.cwd().resolve()


def collect_preflight(
    repo_root: Path,
    *,
    check_paths: list[str] | None = None,
    worktree_audit: bool = False,
    light_slot_dir: Path | None = None,
    run: Runner = _default_run,
    which_fn: Callable[[str], str | None] = shutil.which,
    pid_alive_fn: Callable[[int], bool] = _pid_is_alive,
) -> dict[str, Any]:
    uptime_res = run(["uptime"], timeout_s=5)
    load = (
        parse_uptime_output(uptime_res.stdout)
        if uptime_res.rc == 0
        else {
            "ok": False,
            "unknown": True,
            "error": f"uptime_rc_{uptime_res.rc}",
            "raw": uptime_res.stderr.strip(),
        }
    )

    swap_res = run(["sysctl", "vm.swapusage"], timeout_s=5)
    swap = (
        parse_swapusage_output(swap_res.stdout)
        if swap_res.rc == 0
        else {
            "ok": False,
            "unknown": True,
            "error": f"sysctl_rc_{swap_res.rc}",
            "raw": swap_res.stderr.strip(),
        }
    )

    df_res = run(["df", "-k", str(repo_root)], timeout_s=5)
    disk = (
        parse_df_k_output(df_res.stdout)
        if df_res.rc == 0
        else {
            "ok": False,
            "unknown": True,
            "error": f"df_rc_{df_res.rc}",
            "raw": df_res.stderr.strip(),
        }
    )

    verdict_info = compute_verdict(load, swap)
    light_slot = inspect_light_slot(light_slot_dir, pid_alive_fn=pid_alive_fn)
    bonfire_collab = collect_bonfire_collab_status(run=run, which_fn=which_fn)
    git_health = inspect_git_health(repo_root, run=run)
    common_git_dir = (
        Path(git_health["common_git_dir"])
        if isinstance(git_health.get("common_git_dir"), str)
        else None
    )
    worktrees = inspect_worktrees(
        repo_root,
        common_git_dir=common_git_dir,
        check_paths=check_paths,
        audit=worktree_audit,
        run=run,
    )

    return {
        "repo_root": str(repo_root),
        "verdict": verdict_info["verdict"],
        "verdict_reasons": verdict_info["reasons"],
        "unknown": verdict_info["unknown"],
        "load": load,
        "swap": swap,
        "disk": disk,
        "light_slot": light_slot,
        "bonfire_collab": bonfire_collab,
        "git_health": git_health,
        "worktrees": worktrees,
    }


def _format_text(report: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append(f"verdict: {report['verdict']}")
    if report["verdict_reasons"]:
        lines.append(f"reasons: {', '.join(report['verdict_reasons'])}")
    if report["unknown"]:
        lines.append(f"unknown: {', '.join(report['unknown'])}")

    load = report["load"]
    if load.get("ok"):
        lines.append(
            "load_hundredths: "
            f"1m={load['load1m_hundredths']} 5m={load['load5m_hundredths']} 15m={load['load15m_hundredths']}"
        )
    else:
        lines.append(f"load_hundredths: unknown ({load.get('error', 'error')})")

    swap = report["swap"]
    if swap.get("ok"):
        lines.append(
            f"swap_bytes: used={swap['used_bytes']} total={swap['total_bytes']} "
            f"free={swap['free_bytes']} used_bps={swap['used_bps']}"
        )
    else:
        lines.append(f"swap_bytes: unknown ({swap.get('error', 'error')})")

    disk = report["disk"]
    if disk.get("ok"):
        lines.append(
            f"disk_available_kib: {disk['available_kib']} ({disk['capacity_pct']} on {disk['mount']})"
        )
    else:
        lines.append(f"disk_available_kib: unknown ({disk.get('error', 'error')})")

    slot = report["light_slot"]
    lines.append(
        f"light_slot: exists={slot['exists']} active={slot['active_count']} stale={slot['stale_count']}"
    )

    collab = report["bonfire_collab"]
    if collab.get("available"):
        lines.append(f"bonfire_collab: ok={collab['ok']} rc={collab['rc']}")
    else:
        lines.append("bonfire_collab: unavailable")

    gh = report["git_health"]
    gc_log = gh.get("gc_log", {})
    co = gh.get("count_objects", {})
    if co.get("ok"):
        lines.append(
            f"git_objects: loose={co['loose_count']} threshold={gh['loose_threshold']} "
            f"over={gh['loose_over_threshold']} gc_log_exists={gc_log.get('exists', False)}"
        )
    else:
        lines.append(
            f"git_objects: unknown gc_log_exists={gc_log.get('exists', False)}"
        )

    wt = report["worktrees"]
    lines.append(
        f"worktrees: count={wt.get('worktree_count', 0)} "
        f"ssot_overlaps={len(wt.get('ssot_overlaps', []))} "
        f"check_path_overlaps={len(wt.get('check_path_overlaps', []))}"
    )
    if "audit_summary" in wt:
        summary = wt["audit_summary"]
        lines.append(
            "worktree_audit: "
            f"main={summary['main_checkout']} "
            f"merged_clean_candidate={summary['merged_clean_candidate']} "
            f"unmerged_clean_preserve={summary['unmerged_clean_preserve']} "
            f"active_dirty_preserve={summary['active_dirty_preserve']}"
        )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Read-only swarm preflight telemetry and worktree audit."
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit structured JSON output.",
    )
    parser.add_argument(
        "--check-paths",
        nargs="+",
        default=[],
        help="Repo-relative paths to check for dirty overlaps across worktrees.",
    )
    parser.add_argument(
        "--worktree-audit",
        action="store_true",
        help="Classify each linked worktree (strictly read-only).",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=None,
        help="Repository root path (default: git toplevel of cwd).",
    )
    args = parser.parse_args(argv)
    repo_root = resolve_repo_root(args.repo_root)
    if not repo_root.is_dir():
        print(f"error: repo root not a directory: {repo_root}", file=sys.stderr)
        return 2

    report = collect_preflight(
        repo_root,
        check_paths=args.check_paths,
        worktree_audit=bool(args.worktree_audit),
    )
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=False))
    else:
        print(_format_text(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
