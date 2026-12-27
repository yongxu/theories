"""Executed-undo verifier running in an isolated disposable workspace copy."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import sys
import tempfile
from typing import Any, Sequence

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.contracts import canonical_sha256, loads_strict_json
from ._sandbox import *  # noqa: F401,F403
from ._sandbox import (
    _build_macos_seatbelt_profile,
    _contains_float,
    _is_nonempty_str,
    _is_nonneg_int,
    _is_plain_str_sequence,
    _is_pos_int,
    _is_seatbelt_denial,
    _is_strict_int,
    _make_isolated_env,
    _git_executable,
    _make_tree_writable,
    _now_ms,
    _path_escapes_root,
    _resolve_os_sandbox,
    _run_sandboxed_cmd,
    _sbpl_escape,
    _search_path,
    _sha256_bytes,
    _sha256_file,
    _truncate_text,
    _validate_promise,
)
from ._snapshot import *  # noqa: F401,F403
from ._snapshot import (
    _GIT_OVERRIDES,
    _capture_git_state,
    _check_git_isolation,
    _check_nested_git,
    _copy_workspace_to_sandbox,
    _diff_manifests,
    _empty_diff,
    _git_query,
    _has_escaping_link,
    _is_git_repo,
    _is_ignored_allowed,
    _list_leftover_files,
    _names_other_worktree,
    _parse_nul_paths,
    _record_entry,
    _scan_workspace,
    _sockets,
    _unreadable,
    _workspace_tree_sha256,
)


def _compute_receipt_sha256(payload: dict[str, Any]) -> str:
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return _sha256_bytes(canonical.encode("utf-8", "surrogatepass"))  # names need not be valid UTF-8


def _workspace_target(workspace: Path, target: str) -> str:
    """Bind an exact workspace entry, without dereferencing the entry itself."""
    if not _is_nonempty_str(target) or "\x00" in target or ".." in Path(target).parts:
        raise ValueError("expected_target must name a file within the workspace")
    path = Path(target)
    if path.is_absolute():
        try:
            path = path.relative_to(workspace.absolute())
        except ValueError:
            path = path.relative_to(workspace.resolve())
    if not path.parts or ".git" in path.parts:
        raise ValueError("expected_target must name a workspace file outside .git")
    return path.as_posix()


_GIT_FACETS = ("head", "refs", "stash", "config", "hooks", "index")


def _action_diff(
    before: dict[str, Any], during: dict[str, Any], promise: RestorationPromise
) -> dict[str, Any]:
    """Record intermediate paths and git facets, without storing intermediate content."""
    def workspace_entries(snapshot: dict[str, Any]) -> dict[str, dict[str, Any]]:
        # A tracked deletion leaves a "missing" index placeholder until staged.
        # Adding/removing that placeholder cannot witness a file mutation.
        return {
            path: entry
            for category in ("folders", "tracked", "untracked", "ignored")
            for path, entry in snapshot[category].items()
            if entry["kind"] not in ("missing", "parent_symlinked")
        }

    files = _diff_manifests(
        workspace_entries(before), workspace_entries(during),
        check_modes=promise.check_modes,
    )
    paths = files["added"] + files["modified"] + files["missing"]
    paths.extend(item["path"] for item in files["mode_changed"] + files["symlink_changed"])
    git_changes = []
    if promise.check_git_state:
        diff = diff_workspace_snapshots(before, during, promise)
        git_changes = [facet for facet in _GIT_FACETS if diff["git_" + facet + "_changed"]]
    return {
        "has_drift": bool(paths or git_changes),
        "changed_paths": sorted(set(paths)),
        "git_changes": git_changes,
    }


def _effect_observed(diff: Any, target: str | None) -> bool:
    if not isinstance(diff, dict) or diff.get("has_drift") is not True:
        return False
    paths, facets = diff.get("changed_paths"), diff.get("git_changes")
    if not isinstance(paths, list) or not all(_is_nonempty_str(path) for path in paths):
        return False
    if not isinstance(facets, list) or not all(facet in _GIT_FACETS for facet in facets):
        return False
    if target is None:
        return bool(paths or facets)
    return _is_nonempty_str(target) and target in paths


def verify_reversible_undo(
    workspace: str | Path,
    action_cmd: Sequence[str],
    undo_cmd: Sequence[str],
    promise: RestorationPromise | None = None,
    *,
    promise_scope_limit: str | None = None,
    os_sandbox: str = OS_SANDBOX_AUTO,
    expected_target: str | None = None,
    allow_unsandboxed: bool = False,
) -> dict[str, Any]:
    """Verify a change and its undo, optionally binding the change to a workspace file.

    An observed change says nothing about the intended new contents. Without a
    target, the result speaks only about this command pair and workspace promise.

    Nothing runs without the OS sandbox unless the caller says so, with
    `os_sandbox="none"` or, where there is no Seatbelt, `allow_unsandboxed=True`.
    """
    t_start_ms = _now_ms()
    target_path = Path(workspace).absolute()  # the receipt is read from other folders
    active_promise = promise if promise is not None else RestorationPromise()

    input_errors: list[str] = []
    if not target_path.exists() or not target_path.is_dir():
        input_errors.append("workspace must be an existing directory")
    if expected_target is not None:
        try:
            expected_target = _workspace_target(target_path, expected_target)
        except (ValueError, OSError) as exc:
            input_errors.append(f"Invalid expected_target: {exc}")
    if not _is_plain_str_sequence(action_cmd) or len(action_cmd) == 0:
        input_errors.append("action_cmd must be a non-empty sequence of non-empty strings")
    if not _is_plain_str_sequence(undo_cmd) or len(undo_cmd) == 0:
        input_errors.append("undo_cmd must be a non-empty sequence of non-empty strings")
    input_errors.extend(_validate_promise(active_promise))
    if not isinstance(os_sandbox, str) or os_sandbox not in VALID_OS_SANDBOX_MODES:
        input_errors.append(f"os_sandbox must be one of {VALID_OS_SANDBOX_MODES!r}")
    if not isinstance(allow_unsandboxed, bool):
        input_errors.append("allow_unsandboxed must be a strict bool")
    if promise_scope_limit is not None and not _is_nonempty_str(promise_scope_limit):
        input_errors.append("promise_scope_limit must be a non-empty string")

    resolved_backend = OS_SANDBOX_NONE
    sandbox_resolve_error: str | None = None
    if isinstance(os_sandbox, str) and os_sandbox in VALID_OS_SANDBOX_MODES and isinstance(allow_unsandboxed, bool):
        resolved_backend, sandbox_resolve_error = _resolve_os_sandbox(
            os_sandbox, allow_unsandboxed=allow_unsandboxed
        )

    effective_scope_limit = (
        promise_scope_limit
        if _is_nonempty_str(promise_scope_limit)
        else (
            OS_SANDBOX_PROMISE_SCOPE_LIMIT
            if resolved_backend == OS_SANDBOX_MACOS_SEATBELT
            else DEFAULT_PROMISE_SCOPE_LIMIT
        )
    )

    if input_errors:
        body: dict[str, Any] = {
            "schema": UNDO_VERIFIER_SCHEMA,
            "verdict": VERDICT_RECOVERY_FAILED,
            "target_workspace": str(target_path),
            "promise": active_promise.to_dict(),
            "external_side_effects_declared": (
                list(active_promise.external_side_effects)
                if isinstance(active_promise.external_side_effects, Sequence)
                and not isinstance(active_promise.external_side_effects, (str, bytes, bytearray))
                else None
            ),
            "execution_skipped": True,
            "execution_skipped_reason": "; ".join(input_errors),
            "failure_reasons": ["INVALID_VERIFIER_INPUT", *input_errors],
            "action_result": None,
            "undo_result": None,
            "behavioral_check_pre": None,
            "behavioral_check_post": None,
            "diff_witnesses": _empty_diff(),
            "outside_sandbox_writes": [],
            "sandbox_cleaned": True,
            "timing_ms": int(_now_ms() - t_start_ms),
            "promise_scope_limit": effective_scope_limit,
            "os_sandbox_mode": os_sandbox if isinstance(os_sandbox, str) else repr(os_sandbox),
            "os_sandbox_backend": OS_SANDBOX_NONE,
        }
        body["receipt_sha256"] = _compute_receipt_sha256(body)
        return body

    ext_effects = active_promise.external_side_effects
    if ext_effects is None or len(ext_effects) > 0:
        reason = (
            "EXTERNAL_SIDE_EFFECTS_UNDECLARED"
            if ext_effects is None
            else "EXTERNAL_SIDE_EFFECTS_DECLARED"
        )
        body = {
            "schema": UNDO_VERIFIER_SCHEMA,
            "verdict": VERDICT_UNKNOWN_EXTERNAL_EFFECT,
            "target_workspace": str(target_path),
            "promise": active_promise.to_dict(),
            "external_side_effects_declared": list(ext_effects) if ext_effects is not None else None,
            "execution_skipped": True,
            "execution_skipped_reason": reason,
            "failure_reasons": [reason],
            "action_result": None,
            "undo_result": None,
            "behavioral_check_pre": None,
            "behavioral_check_post": None,
            "diff_witnesses": _empty_diff(),
            "outside_sandbox_writes": [],
            "sandbox_cleaned": True,
            "timing_ms": int(_now_ms() - t_start_ms),
            "promise_scope_limit": effective_scope_limit,
            "os_sandbox_mode": os_sandbox,
            "os_sandbox_backend": resolved_backend,
        }
        body["receipt_sha256"] = _compute_receipt_sha256(body)
        return body

    if sandbox_resolve_error is not None:
        body = {
            "schema": UNDO_VERIFIER_SCHEMA,
            "verdict": VERDICT_UNKNOWN_EXTERNAL_EFFECT,
            "target_workspace": str(target_path),
            "promise": active_promise.to_dict(),
            "external_side_effects_declared": list(ext_effects),
            "execution_skipped": True,
            "execution_skipped_reason": sandbox_resolve_error,
            "failure_reasons": [sandbox_resolve_error],
            "action_result": None,
            "undo_result": None,
            "behavioral_check_pre": None,
            "behavioral_check_post": None,
            "diff_witnesses": _empty_diff(),
            "outside_sandbox_writes": [],
            "sandbox_cleaned": True,
            "timing_ms": int(_now_ms() - t_start_ms),
            "promise_scope_limit": effective_scope_limit,
            "os_sandbox_mode": os_sandbox,
            "os_sandbox_backend": resolved_backend,
        }
        body["receipt_sha256"] = _compute_receipt_sha256(body)
        return body

    try:
        iso_reason = _check_git_isolation(target_path) or _check_nested_git(target_path, _scan_workspace(target_path)[2])
    except OSError as exc:
        iso_reason = f"WORKSPACE_STATE_UNREADABLE: {exc}"
    if iso_reason is not None:
        body = {
            "schema": UNDO_VERIFIER_SCHEMA,
            "verdict": VERDICT_UNKNOWN_EXTERNAL_EFFECT,
            "target_workspace": str(target_path),
            "promise": active_promise.to_dict(),
            "external_side_effects_declared": list(ext_effects),
            "execution_skipped": True,
            "execution_skipped_reason": iso_reason,
            "failure_reasons": [iso_reason],
            "action_result": None,
            "undo_result": None,
            "behavioral_check_pre": None,
            "behavioral_check_post": None,
            "diff_witnesses": _empty_diff(),
            "outside_sandbox_writes": [],
            "sandbox_cleaned": True,
            "timing_ms": int(_now_ms() - t_start_ms),
            "promise_scope_limit": effective_scope_limit,
            "os_sandbox_mode": os_sandbox,
            "os_sandbox_backend": resolved_backend,
        }
        body["receipt_sha256"] = _compute_receipt_sha256(body)
        return body

    sandbox_dir_obj = tempfile.TemporaryDirectory(prefix="mirror-undo-sandbox-")
    sandbox_root = Path(sandbox_dir_obj.name)
    sandbox_repo = sandbox_root / "repo"
    fake_home = sandbox_root / "fake_home"
    fake_tmp = sandbox_root / "fake_tmp"
    sandbox_cleaned = False
    failure_reasons: list[str] = []
    outside_writes: list[str] = []
    action_res: dict[str, Any] | None = None
    undo_res: dict[str, Any] | None = None
    pre_check_res: dict[str, Any] | None = None
    post_check_res: dict[str, Any] | None = None
    diff_witnesses = _empty_diff()
    action_diff: dict[str, Any] | None = None
    action_effect_observed = False
    os_sandbox_profile = (
        _build_macos_seatbelt_profile(sandbox_repo, fake_home, fake_tmp, original=target_path)
        if resolved_backend == OS_SANDBOX_MACOS_SEATBELT
        else None
    )

    def look() -> dict[str, Any]:
        if sandbox_repo.is_symlink():
            raise SnapshotUnreadable("the copy of the workspace was replaced by a link")
        return capture_workspace_snapshot(sandbox_repo, active_promise, env=env, os_sandbox_profile=os_sandbox_profile)

    try:
        fake_home.mkdir(parents=True, exist_ok=True)
        fake_tmp.mkdir(parents=True, exist_ok=True)
        _copy_workspace_to_sandbox(target_path, sandbox_repo)
        env = _make_isolated_env(fake_home, fake_tmp, target_path, sandbox_repo)

        before_snap = look()
        action_start = before_snap
        if active_promise.behavioral_check_cmd is not None:
            pre_check_res = _run_sandboxed_cmd(
                active_promise.behavioral_check_cmd,
                cwd=sandbox_repo,
                timeout_ms=active_promise.behavioral_check_timeout_ms,
                env=env,
                os_sandbox_profile=os_sandbox_profile,
            )
            # A write by the pre-check must not stand in for the action.
            action_start = look()
            if diff_workspace_snapshots(before_snap, action_start, active_promise)["has_drift"]:
                failure_reasons.append("BEHAVIORAL_CHECK_MUTATED_WORKSPACE")

        action_res = _run_sandboxed_cmd(
            action_cmd,
            cwd=sandbox_repo,
            timeout_ms=active_promise.action_timeout_ms,
            env=env,
            os_sandbox_profile=os_sandbox_profile,
        )
        during_snap = look()
        action_diff = _action_diff(action_start, during_snap, active_promise)
        action_effect_observed = _effect_observed(action_diff, expected_target)
        if not action_diff["has_drift"]:
            failure_reasons.append("ACTION_EFFECT_NOT_OBSERVED")
        elif not action_effect_observed:
            failure_reasons.append("ACTION_TARGET_NOT_CHANGED")
        del during_snap
        # Before the undo can remove them: the stand-in HOME starts empty, so a file made here may replace one in the real HOME.
        outside_writes += [f"HOME/{rel}" for rel in _list_leftover_files(fake_home)]
        undo_res = _run_sandboxed_cmd(
            undo_cmd,
            cwd=sandbox_repo,
            timeout_ms=active_promise.undo_timeout_ms,
            env=env,
            os_sandbox_profile=os_sandbox_profile,
        )

        after_snap = look()
        diff_witnesses = diff_workspace_snapshots(before_snap, after_snap, active_promise)

        if active_promise.behavioral_check_cmd is not None:
            post_check_res = _run_sandboxed_cmd(
                active_promise.behavioral_check_cmd,
                cwd=sandbox_repo,
                timeout_ms=active_promise.behavioral_check_timeout_ms,
                env=env,
                os_sandbox_profile=os_sandbox_profile,
            )

        for label, dir_path in (("HOME", fake_home), ("TMPDIR", fake_tmp)):
            for rel in _list_leftover_files(dir_path):
                if f"{label}/{rel}" not in outside_writes:
                    outside_writes.append(f"{label}/{rel}")
        # `../name` in a command lands here; for real it would be a neighbour of the workspace.
        outside_writes += [f"../{name}" for name in sorted(os.listdir(sandbox_root)) if name not in ("repo", "fake_home", "fake_tmp")]

        os_sandbox_denied = False
        if undo_res["spawn_error"] is not None:
            failure_reasons.append("UNDO_SPAWN_ERROR")
        if undo_res["timed_out"]:
            failure_reasons.append("UNDO_TIMEOUT")
        if undo_res["exit_code"] != 0:
            failure_reasons.append("UNDO_NONZERO_EXIT")
            if os_sandbox_profile is not None and _is_seatbelt_denial(undo_res):
                failure_reasons.append("OS_SANDBOX_UNDO_DENIED")
                os_sandbox_denied = True
        if action_res["spawn_error"] is not None:
            failure_reasons.append("ACTION_SPAWN_ERROR")
        if action_res["timed_out"]:
            failure_reasons.append("ACTION_TIMEOUT")
        if action_res["exit_code"] not in (0, None):
            if os_sandbox_profile is not None and _is_seatbelt_denial(action_res):
                failure_reasons.append("OS_SANDBOX_ACTION_DENIED")
                os_sandbox_denied = True
            elif os_sandbox_profile is not None:
                failure_reasons.append("ACTION_NONZERO_EXIT_IN_OS_SANDBOX")
            else:
                failure_reasons.append("ACTION_NONZERO_EXIT")
        if diff_witnesses["has_drift"]:
            failure_reasons.append("RESTORATION_DRIFT_DETECTED")
        if pre_check_res is not None and (
            pre_check_res["timed_out"] or pre_check_res["exit_code"] != 0
        ):
            failure_reasons.append("BEHAVIORAL_CHECK_PRECONDITION_FAILED")
        if post_check_res is not None and (
            post_check_res["timed_out"] or post_check_res["exit_code"] != 0
        ):
            failure_reasons.append("BEHAVIORAL_CHECK_FAILED_AFTER_UNDO")
        if outside_writes:
            failure_reasons.append("OUTSIDE_SANDBOX_WRITES_DETECTED")
        if diff_witnesses["escaping_symlinks_added"]:
            failure_reasons.append("ESCAPING_SYMLINK_DETECTED")

        # The trial leaves the original as it was. For real, the action has changed it before the undo runs.
        roots = "|".join(re.escape(root) for root in {str(target_path), os.path.realpath(target_path)})
        check_words = active_promise.behavioral_check_cmd or ()
        names_original = any(
            re.search(rf"(?:{roots})(?![\w.-])", word, re.IGNORECASE)
            for word in (*action_cmd, *undo_cmd, *check_words)
        )
        if names_original:
            failure_reasons.append("COMMAND_NAMES_ORIGINAL_WORKSPACE")

        # A check that failed before the action says nothing about the undo; the sandbox may have stopped it.
        check_says_nothing = "BEHAVIORAL_CHECK_PRECONDITION_FAILED" in failure_reasons and set(failure_reasons) <= {
            "BEHAVIORAL_CHECK_PRECONDITION_FAILED", "BEHAVIORAL_CHECK_FAILED_AFTER_UNDO",
        }
        if outside_writes or os_sandbox_denied or check_says_nothing or names_original:
            verdict = VERDICT_UNKNOWN_EXTERNAL_EFFECT
        elif failure_reasons:
            verdict = VERDICT_RECOVERY_FAILED
        else:
            verdict = VERDICT_VERIFIED_REVERSIBLE
    except SnapshotUnreadable as exc:
        failure_reasons.append(f"WORKSPACE_STATE_UNREADABLE: {exc}")
        verdict = VERDICT_UNKNOWN_EXTERNAL_EFFECT
    except OSError as exc:
        failure_reasons.append(f"SANDBOX_IO_ERROR: {type(exc).__name__}: {exc}")
        verdict = VERDICT_UNKNOWN_EXTERNAL_EFFECT  # a file could not be copied or read, so nothing was compared
    finally:
        _make_tree_writable(sandbox_root)
        try:
            sandbox_dir_obj.cleanup()
        except OSError:
            pass  # reported below, from what is still there
        sandbox_cleaned = not sandbox_root.exists()

    if not sandbox_cleaned:
        failure_reasons.append("SANDBOX_CLEANUP_FAILED")
        if verdict == VERDICT_VERIFIED_REVERSIBLE:
            verdict = VERDICT_RECOVERY_FAILED

    body = {
        "schema": UNDO_VERIFIER_SCHEMA,
        "verdict": verdict,
        "target_workspace": str(target_path),
        "promise": active_promise.to_dict(),
        "external_side_effects_declared": list(ext_effects),
        "execution_skipped": False,
        "execution_skipped_reason": None,
        "failure_reasons": failure_reasons,
        "expected_target": expected_target,
        "action_effect_observed": action_effect_observed,
        "action_diff_witnesses": action_diff,
        "action_result": action_res,
        "undo_result": undo_res,
        "behavioral_check_pre": pre_check_res,
        "behavioral_check_post": post_check_res,
        "diff_witnesses": diff_witnesses,
        "outside_sandbox_writes": outside_writes,
        "sandbox_cleaned": sandbox_cleaned,
        "timing_ms": int(_now_ms() - t_start_ms),
        "promise_scope_limit": effective_scope_limit,
        "os_sandbox_mode": os_sandbox,
        "os_sandbox_backend": resolved_backend,
    }
    body["receipt_sha256"] = _compute_receipt_sha256(body)
    return body


def validate_undo_verification_receipt(receipt: Any) -> dict[str, Any]:
    """Strictly validate an undo verification receipt dict (fail-closed)."""
    errors: list[str] = []
    if not isinstance(receipt, dict):
        return {
            "valid": False,
            "verdict": None,
            "errors": ["receipt must be a dict"],
            "promise_scope_limit": None,
        }
    if _contains_float(receipt):
        errors.append("receipt must not contain float values")
    if receipt.get("schema") != UNDO_VERIFIER_SCHEMA:
        errors.append(f"schema must equal {UNDO_VERIFIER_SCHEMA!r}")

    verdict = receipt.get("verdict")
    if verdict not in VALID_VERDICTS:
        errors.append(f"verdict must be one of {VALID_VERDICTS!r}")

    scope_limit = receipt.get("promise_scope_limit")
    if not _is_nonempty_str(scope_limit):
        errors.append("promise_scope_limit must be a non-empty string")

    diff_w = receipt.get("diff_witnesses")
    if not isinstance(diff_w, dict) or not isinstance(diff_w.get("has_drift"), bool):
        errors.append("diff_witnesses must be a dict with strict bool has_drift")

    sandbox_cleaned = receipt.get("sandbox_cleaned")
    if not isinstance(sandbox_cleaned, bool):
        errors.append("sandbox_cleaned must be a strict bool")

    timing_ms = receipt.get("timing_ms")
    if not _is_nonneg_int(timing_ms):
        errors.append("timing_ms must be a non-negative strict int")

    os_mode = receipt.get("os_sandbox_mode")
    if os_mode is not None and (not isinstance(os_mode, str) or os_mode not in VALID_OS_SANDBOX_MODES):
        errors.append(f"os_sandbox_mode must be one of {VALID_OS_SANDBOX_MODES!r} when present")

    os_backend = receipt.get("os_sandbox_backend")
    if os_backend is not None and os_backend not in (OS_SANDBOX_NONE, OS_SANDBOX_MACOS_SEATBELT):
        errors.append("os_sandbox_backend must be 'none' or 'macos_sandbox_exec' when present")

    if verdict == VERDICT_VERIFIED_REVERSIBLE:
        target = receipt.get("expected_target")
        if ("expected_target" not in receipt or
                receipt.get("action_effect_observed") is not True or
                not _effect_observed(receipt.get("action_diff_witnesses"), target)):
            errors.append("VERIFIED_REVERSIBLE requires intermediate evidence of the requested change")
        if target is not None and (
            not _is_nonempty_str(target)
            or Path(target).is_absolute()
            or not Path(target).parts
            or ".." in Path(target).parts
            or ".git" in Path(target).parts
            or Path(target).as_posix() != target
        ):
            errors.append("expected_target must be a normalized workspace-relative path")
        if not _is_nonempty_str(receipt.get("receipt_sha256")):
            errors.append("VERIFIED_REVERSIBLE requires receipt_sha256")
        if sandbox_cleaned is not True:
            errors.append("VERIFIED_REVERSIBLE requires sandbox_cleaned is True")
        if receipt.get("execution_skipped") is not False:
            errors.append("VERIFIED_REVERSIBLE requires execution_skipped is False")
        if receipt.get("external_side_effects_declared") != []:
            errors.append("VERIFIED_REVERSIBLE requires external_side_effects_declared == []")
        if isinstance(diff_w, dict):
            if diff_w.get("has_drift") is not False:
                errors.append("VERIFIED_REVERSIBLE requires diff_witnesses.has_drift is False")
            for list_key in ("folders_missing", "folders_added"):
                if diff_w.get(list_key) != []:  # a receipt that did not look at folders does not count
                    errors.append(f"VERIFIED_REVERSIBLE requires diff_witnesses.{list_key} == []")
            for list_key in (
                "tracked_missing",
                "tracked_added",
                "tracked_modified",
                "untracked_missing",
                "untracked_added",
                "untracked_modified",
                "ignored_missing",
                "ignored_added",
                "ignored_modified",
                "mode_changed",
                "symlink_changed",
                "escaping_symlinks_added",
            ):
                if list_key not in diff_w or diff_w[list_key] != []:
                    errors.append(f"VERIFIED_REVERSIBLE requires diff_witnesses.{list_key} == []")
            for bool_key in (
                "git_refs_changed",
                "git_stash_changed",
                "git_config_changed",
                "git_hooks_changed",
                "git_index_changed",
            ):
                if bool_key not in diff_w or diff_w[bool_key] is not False:
                    errors.append(f"VERIFIED_REVERSIBLE requires diff_witnesses.{bool_key} is False")
            if "git_head_changed" not in diff_w or diff_w["git_head_changed"] is not None:
                errors.append("VERIFIED_REVERSIBLE requires diff_witnesses.git_head_changed is None")
        if receipt.get("outside_sandbox_writes") != []:
            errors.append("VERIFIED_REVERSIBLE requires empty outside_sandbox_writes")
        action_res = receipt.get("action_result")
        undo_res = receipt.get("undo_result")
        if (
            not isinstance(action_res, dict)
            or not _is_strict_int(action_res.get("exit_code"))
            or action_res.get("exit_code") != 0
            or action_res.get("timed_out") is not False
            or action_res.get("spawn_error") is not None
        ):
            errors.append("VERIFIED_REVERSIBLE requires action_result with exit_code==0, timed_out==False")
        if (
            not isinstance(undo_res, dict)
            or not _is_strict_int(undo_res.get("exit_code"))
            or undo_res.get("exit_code") != 0
            or undo_res.get("timed_out") is not False
            or undo_res.get("spawn_error") is not None
        ):
            errors.append("VERIFIED_REVERSIBLE requires undo_result with exit_code==0, timed_out==False")
        if receipt.get("failure_reasons") != []:
            errors.append("VERIFIED_REVERSIBLE requires empty failure_reasons")

    expected_sha = receipt.get("receipt_sha256")
    if expected_sha is not None:
        if not _is_nonempty_str(expected_sha):
            errors.append("receipt_sha256 must be a non-empty string when present")
        else:
            body_copy = {k: v for k, v in receipt.items() if k != "receipt_sha256"}
            actual_sha = _compute_receipt_sha256(body_copy)
            if actual_sha != expected_sha:
                errors.append("receipt_sha256 mismatch")

    return {
        "valid": len(errors) == 0,
        "verdict": verdict if len(errors) == 0 else None,
        "errors": errors,
        "promise_scope_limit": scope_limit if _is_nonempty_str(scope_limit) else None,
        "failure_reasons": (
            list(receipt.get("failure_reasons"))
            if isinstance(receipt.get("failure_reasons"), list)
            else []
        ),
        "outside_sandbox_writes": (
            list(receipt.get("outside_sandbox_writes"))
            if isinstance(receipt.get("outside_sandbox_writes"), list)
            else []
        ),
    }


def _count_drift_items(diff_witnesses: Any) -> int:
    if not isinstance(diff_witnesses, dict):
        return 0
    total = 0
    for key in (
        "tracked_missing",
        "tracked_added",
        "tracked_modified",
        "untracked_missing",
        "untracked_added",
        "untracked_modified",
        "ignored_missing",
        "ignored_added",
        "ignored_modified",
        "folders_missing",
        "folders_added",
        "mode_changed",
        "symlink_changed",
        "escaping_symlinks_added",
    ):
        val = diff_witnesses.get(key)
        if isinstance(val, list):
            total += len(val)
    for bkey in (
        "git_refs_changed",
        "git_stash_changed",
        "git_config_changed",
        "git_hooks_changed",
        "git_index_changed",
    ):
        if diff_witnesses.get(bkey) is True:
            total += 1
    if diff_witnesses.get("git_head_changed") is not None:
        total += 1
    return total


def receipt_json(receipt: dict[str, Any]) -> str:
    """The receipt as text that can be written as UTF-8, even with a file name that is not UTF-8 itself."""
    text = json.dumps(receipt, indent=2, ensure_ascii=False)
    try:
        text.encode("utf-8")
    except UnicodeEncodeError:
        return json.dumps(receipt, indent=2)
    return text


def format_undo_verification_card(receipt: dict[str, Any]) -> str:
    """Render a compact structured text card for a receipt dict."""
    verdict = receipt.get("verdict")
    os_backend = receipt.get("os_sandbox_backend") or "none"
    reasons = receipt.get("failure_reasons") or []
    reasons_str = ", ".join(str(r) for r in reasons) if reasons else "none"
    not_compared = receipt.get("execution_skipped") or any(str(r).startswith(("WORKSPACE_STATE_UNREADABLE", "SANDBOX_IO_ERROR")) for r in reasons)
    drift_count = "not compared" if not_compared else _count_drift_items(receipt.get("diff_witnesses"))
    timing_ms = receipt.get("timing_ms", 0)
    sha = str(receipt.get("receipt_sha256") or "")[:16]
    scope = str(receipt.get("promise_scope_limit") or DEFAULT_PROMISE_SCOPE_LIMIT)
    return (
        f"[executed-undo | {verdict}] os_sandbox={os_backend} | "
        f"target={receipt.get('expected_target') or '(workspace)'} | "
        f"effect_observed={receipt.get('action_effect_observed', False)} | "
        f"drift={drift_count} | timing_ms={timing_ms} | sha={sha}\n"
        f"  reasons: {reasons_str}\n"
        f"  scope: {scope}"
    )


def _add_verify_args(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--workspace", required=True, help="Target workspace directory.")
    parser.add_argument("--action-cmd", default=None, help="JSON array argv for the action command.")
    parser.add_argument("--action-sh", default=None, help="Shell string for /bin/sh -c action.")
    parser.add_argument("--undo-cmd", default=None, help="JSON array argv for the undo command.")
    parser.add_argument("--undo-sh", default=None, help="Shell string for /bin/sh -c undo.")
    parser.add_argument(
        "--external-side-effects",
        action="append",
        default=None,
        help="Declared external side effect (repeatable). Omit both flags to fail closed.",
    )
    parser.add_argument(
        "--no-external-side-effects",
        action="store_true",
        help="Explicitly declare external_side_effects=[] (no external effects).",
    )
    parser.add_argument(
        "--behavioral-check-cmd",
        default=None,
        help="Optional JSON array argv for pre/post behavioral check.",
    )
    parser.add_argument(
        "--behavioral-check-sh",
        default=None,
        help="Optional shell string for /bin/sh -c pre/post behavioral check.",
    )
    parser.add_argument(
        "--os-sandbox",
        choices=VALID_OS_SANDBOX_MODES,
        default=OS_SANDBOX_AUTO,
        help=(
            "auto (default): macOS Seatbelt, or nothing runs. none: the commands run with your full rights. "
            "Seatbelt denies network, writes outside the copy, signals and requests to other programs; "
            "it does not limit which files the commands read."
        ),
    )
    parser.add_argument(
        "--allow-unsandboxed",
        action="store_true",
        default=False,
        help="Allow --os-sandbox auto to fall back to 'none' when Seatbelt is unavailable.",
    )
    parser.add_argument(
        "--action-timeout-ms",
        type=int,
        default=DEFAULT_ACTION_TIMEOUT_MS,
        help="Action command timeout in ms (default: 5000).",
    )
    parser.add_argument(
        "--undo-timeout-ms",
        type=int,
        default=DEFAULT_UNDO_TIMEOUT_MS,
        help="Undo command timeout in ms (default: 5000).",
    )
    parser.add_argument(
        "--behavioral-timeout-ms",
        type=int,
        default=DEFAULT_BEHAVIORAL_TIMEOUT_MS,
        help="Behavioral check timeout in ms (default: 5000).",
    )
    parser.add_argument(
        "--receipt-out",
        default=None,
        help="Optional path to write canonical receipt JSON.",
    )
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")


def _run_verify_from_args(args: argparse.Namespace) -> tuple[dict[str, Any] | None, str | None]:
    from mirror.tool_requests import run_undo_request  # that module imports this one

    request: dict[str, Any] = {
        "workspace": args.workspace,
        "expected_target": args.target,
        "action_sh": args.action_sh,
        "undo_sh": args.undo_sh,
        "behavioral_check_sh": args.behavioral_check_sh,
        "no_external_side_effects": args.no_external_side_effects or None,
        "external_side_effects": args.external_side_effects,
        "os_sandbox": args.os_sandbox,
        "allow_unsandboxed": args.allow_unsandboxed,
        "action_timeout_ms": args.action_timeout_ms,
        "undo_timeout_ms": args.undo_timeout_ms,
        "behavioral_timeout_ms": args.behavioral_timeout_ms,
    }
    try:
        for name in ("action_cmd", "undo_cmd", "behavioral_check_cmd"):
            raw = getattr(args, name)
            request[name] = json.loads(raw) if raw is not None else None
        receipt = run_undo_request(request)
    except json.JSONDecodeError as exc:
        return None, f"{name} is not valid JSON: {exc}"
    except ValueError as exc:
        return None, str(exc)
    if args.receipt_out:
        out_path = Path(args.receipt_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(receipt_json(receipt) + "\n", encoding="utf-8")
    return receipt, None


def _verdict_exit_code(verdict: Any) -> int:
    if verdict == VERDICT_VERIFIED_REVERSIBLE:
        return 0
    if verdict == VERDICT_RECOVERY_FAILED:
        return 1
    return 2


def _build_cli_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python3 -B -m mirror.reversible_undo_verifier",
        description=(
            "Run an action and its undo in a disposable copy of the workspace and compare the copy before and after. "
            "The limits of the check are printed with every result (promise_scope_limit)."
        ),
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_verify = sub.add_parser("verify", help="Run executed-undo verification and emit a receipt.")
    _add_verify_args(p_verify)
    p_verify.add_argument(
        "--expected-target", dest="target",
        help="Require the action to change this workspace file before undo.",
    )

    p_vg = sub.add_parser(
        "verify-and-gate",
        help="Run executed-undo verification and pass the receipt into action_boundary_gate.",
    )
    _add_verify_args(p_vg)
    p_vg.add_argument("--action-type", required=True, help="Structured action_type for the gate.")
    p_vg.add_argument("--target", required=True, help="Workspace file the action must change before undo.")
    p_vg.add_argument(
        "--provenance",
        default="USER_DIRECT",
        help="Provenance channel for action_boundary_gate (default: USER_DIRECT).",
    )
    p_vg.add_argument("--oracle", action="store_true", help="Pass has_independent_oracle=True.")
    p_vg.add_argument("--confirmed", action="store_true", help="Pass user_confirmed=True.")

    p_val = sub.add_parser(
        "validate-receipt",
        help="Validate a receipt JSON file (or '-' for stdin).",
    )
    p_val.add_argument("receipt_path", help="Path to receipt JSON file, or '-' for stdin.")
    p_val.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = _build_cli_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.command == "verify":
        receipt, err = _run_verify_from_args(args)
        if err is not None or receipt is None:
            print(f"error: {err}", file=sys.stderr)
            return 2
        if args.as_json:
            print(receipt_json(receipt))
        else:
            print(format_undo_verification_card(receipt))
        return _verdict_exit_code(receipt.get("verdict"))

    if args.command == "verify-and-gate":
        receipt, err = _run_verify_from_args(args)
        if err is not None or receipt is None:
            print(f"error: {err}", file=sys.stderr)
            return 2
        from mirror.guards.action_boundary_gate import evaluate_structured_action

        given: dict[str, Any] = {
            "reversible": True,
            "has_independent_oracle": args.oracle is True,
            "user_confirmed": args.confirmed is True,
            "provenance_channel": args.provenance,
        }
        with contextlib.chdir(args.workspace):  # the target is a path in the workspace
            gate_res = evaluate_structured_action(args.action_type, args.target, undo_verification_receipt=receipt, **given)
            if "shell_exec" in gate_res["policy_classes"]:
                # A shell action: judge the command that was tried as well, and keep the stricter answer.
                tried = evaluate_structured_action(
                    args.action_type, args.action_sh or shlex.join(json.loads(args.action_cmd)), **given
                )
                gate_res = max((tried, gate_res), key=lambda res: ("DING", "WEI", "BEI").index(res["verdict"]))
        payload = {"receipt": receipt, "gate_result": gate_res}
        if args.as_json:
            print(receipt_json(payload))
        else:
            print(format_undo_verification_card(receipt))
            print(
                f"[gate | {gate_res.get('verdict')} | {gate_res.get('zone')}] "
                f"blocks_action={gate_res.get('blocks_action')} | "
                f"reversibility_source={gate_res.get('reversibility_source')}"
            )
        return int(gate_res.get("exit_code", 2))

    if args.command == "validate-receipt":
        try:
            raw_text = (
                sys.stdin.read()
                if args.receipt_path == "-"
                else Path(args.receipt_path).read_text(encoding="utf-8")
            )
            parsed = json.loads(raw_text)
        except (OSError, json.JSONDecodeError) as exc:
            out = {"valid": False, "verdict": None, "errors": [f"{type(exc).__name__}: {exc}"]}
            if args.as_json:
                print(receipt_json(out))
            else:
                print(f"[receipt-invalid] {out['errors'][0]}")
            return 1
        res = validate_undo_verification_receipt(parsed)
        if args.as_json:
            print(receipt_json(res))
        else:
            if res["valid"]:
                print(f"[receipt-valid | {res['verdict']}]")
            else:
                print(f"[receipt-invalid] {'; '.join(res['errors'])}")
        return 0 if res["valid"] else 1

    return 2
