#!/usr/bin/env python3
"""Denylist-only PreToolUse tripwire for destructive git and frozen-file ops.

Command-level reminder only (B-TCB / B-INPUT): not a sandbox, not an allowlist, and not a
taint blocker. Emits factual state and hands the decision to the human (ask).
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shlex
import sys
from typing import Any

DEFAULT_LOG_PATH = Path.home() / ".local" / "state" / "theories" / "tripwire_14d.jsonl"
LOG_ENV_VAR = "DAO_TRIPWIRE_LOG"
FILE_MUTATION_TOOLS = frozenset({"Write", "Edit", "MultiEdit", "NotebookEdit"})
_FROZEN_NAME_RE = re.compile(r"^FREEZE-SPEC.*\.json$")
_FROZEN_REF_RE = re.compile(r"FREEZE-SPEC[^\s'\"/]*\.json|\.github/ci/freeze-baseline\.json")
_REDIRECT_RE = re.compile(r"(?:\d*|&)(?:>>|>\|?)\s*(['\"]?)([^\s'\";|&<>]+)\1")
_PY_WRITE_RE = re.compile(
    r"open\([^)]*,\s*(?:mode\s*=\s*)?['\"](?=[rbtUwxXa+]*[wax+])[rbtUwxXa+]+['\"]"
    r"|\.(?:write_text|write_bytes|unlink|rename)\s*\("
    r"|(?:os\.|Path\([^)]*\)\.)replace\s*\("
    r"|json\.dump\s*\(|shutil\.(?:copy|move|rmtree)"
)
_ENV_ASSIGN_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*=.*")
_GIT_OPT_WITH_ARG = frozenset(
    {"-C", "-c", "--git-dir", "--work-tree", "--namespace", "--super-prefix", "--config-env", "--exec-path"}
)
_MUTATE_ALL_ARG_CMDS = frozenset({"rm", "mv", "tee", "touch", "truncate", "install", "chmod", "chown"})
_MUTATE_DEST_CMDS = frozenset({"cp", "ln"})
_SHORT_CLEAN_FLAGS = frozenset({"f", "d", "x", "X"})


def _is_frozen_path(raw: str) -> str | None:
    norm = raw.strip("'\"").replace("\\", "/")
    if not norm:
        return None
    if _FROZEN_NAME_RE.match(norm.rsplit("/", 1)[-1]):
        return norm
    stripped = norm
    while stripped.startswith("./"):
        stripped = stripped[2:]
    if stripped == ".github/ci/freeze-baseline.json" or norm.endswith("/.github/ci/freeze-baseline.json"):
        return norm
    return None


def _split_segments(cmd: str) -> list[str]:
    segs, buf, quote, esc = [], [], "", False
    i, n = 0, len(cmd)
    while i < n:
        ch = cmd[i]
        if esc:
            buf.append(ch); esc = False
        elif ch == "\\" and quote != "'":
            buf.append(ch); esc = True
        elif quote:
            buf.append(ch)
            if ch == quote: quote = ""
        elif ch in ("'", '"'):
            buf.append(ch); quote = ch
        elif ch in (";", "\n") or cmd[i : i + 2] in ("&&", "||") or ch == "|":
            segs.append("".join(buf)); buf.clear()
            i += 2 if cmd[i : i + 2] in ("&&", "||") else 1
            continue
        else:
            buf.append(ch)
        i += 1
    segs.append("".join(buf))
    return [s.strip() for s in segs if s.strip()]


def _strip_quoted(seg: str) -> str:
    return re.sub(r"'[^']*'|\"(?:\\.|[^\"\\])*\"", " '' ", seg)


def _split_flags_pos(args: list[str]) -> tuple[list[str], list[str]]:
    flags, pos, stop = [], [], False
    for tok in args:
        if stop: pos.append(tok)
        elif tok == "--": stop = True
        elif tok.startswith("-") and tok != "-": flags.append(tok)
        else: pos.append(tok)
    return flags, pos


def _has_short(flags: list[str], chars: set[str] | frozenset[str]) -> bool:
    return any(f.startswith("-") and not f.startswith("--") and any(c in chars for c in f[1:]) for f in flags)


def _strip_prefix(tokens: list[str]) -> list[str]:
    i = 0
    while i < len(tokens) and (_ENV_ASSIGN_RE.match(tokens[i]) or tokens[i] in ("env", "command")):
        i += 1
    return tokens[i:]


def _check_git(args: list[str]) -> tuple[str, str] | None:
    i = 0
    while i < len(args) and args[i].startswith("-"):
        tok = args[i]
        i += 2 if tok in _GIT_OPT_WITH_ARG and i + 1 < len(args) else 1
    if i >= len(args):
        return None
    subcmd, rest = args[i], args[i + 1 :]
    flags, pos = _split_flags_pos(rest)
    if subcmd == "worktree" and pos and pos[0] == "remove":
        return ("git_worktree_remove", " ".join(pos[1:]) or "worktree remove")
    if subcmd == "branch":
        has_force = "--force" in flags or _has_short(flags, {"f"})
        has_del = "--delete" in flags or _has_short(flags, {"d"})
        if _has_short(flags, {"D"}) or (has_del and has_force):
            return ("git_branch_force_delete", " ".join(pos) or "branch")
    if subcmd == "reset" and "--hard" in flags:
        return ("git_reset_hard", " ".join(pos) or "HEAD")
    if subcmd == "clean":
        destructive, j = False, 0
        while j < len(rest) and rest[j] != "--":
            tok = rest[j]
            if tok in ("-e", "--exclude"): j += 2; continue
            if tok == "--dry-run" or (tok.startswith("-") and not tok.startswith("--") and "n" in tok[1:]):
                return None
            if tok == "--force" or (tok.startswith("-") and not tok.startswith("--") and any(c in _SHORT_CLEAN_FLAGS for c in tok[1:])):
                destructive = True
            j += 1
        if destructive:
            return ("git_clean_destructive", " ".join(rest))
    if subcmd == "prune":
        return ("git_prune", " ".join(rest) or "prune")
    if subcmd == "gc" and any(f == "--prune" or f.startswith("--prune=") for f in flags):
        return ("git_prune", " ".join(rest))
    if subcmd == "push":
        bad = [f for f in flags if f in ("--force", "--force-with-lease", "--delete") or f.startswith("--force-with-lease=")]
        if bad or _has_short(flags, {"f", "d"}):
            return ("git_push_force", " ".join(bad or flags))
        ref = next((p for p in pos if p.startswith("+") and len(p) > 1), None)
        if ref:
            return ("git_push_force", ref)
    if subcmd == "rm":
        hit = next((m for p in pos if (m := _is_frozen_path(p))), None)
        if hit:
            return ("frozen_file_mutation", hit)
    return None


def _check_frozen_shell(seg: str, tokens: list[str]) -> tuple[str, str] | None:
    unquoted = _strip_quoted(seg)
    for m in _REDIRECT_RE.finditer(unquoted):
        if hit := _is_frozen_path(m.group(2)):
            return ("frozen_file_mutation", hit)
    for m in _REDIRECT_RE.finditer(seg):
        if m.group(1) and (hit := _is_frozen_path(m.group(2))):
            return ("frozen_file_mutation", hit)
    if not tokens:
        return None
    exe, args = os.path.basename(tokens[0]), tokens[1:]
    flags, pos = _split_flags_pos(args)
    if exe in _MUTATE_ALL_ARG_CMDS:
        for p in pos:
            if hit := _is_frozen_path(p):
                return ("frozen_file_mutation", hit)
    if exe in _MUTATE_DEST_CMDS:
        target_dir = None
        for k, a in enumerate(args):
            if a == "--":
                break
            if a in ("-t", "--target-directory") and k + 1 < len(args):
                target_dir = args[k + 1]
                break
            if a.startswith("--target-directory="):
                target_dir = a.split("=", 1)[1]
                break
            if a.startswith("-t") and not a.startswith("--") and len(a) > 2:
                target_dir = a[2:]
                break
        if target_dir is not None:
            if hit := _is_frozen_path(target_dir):
                return ("frozen_file_mutation", hit)
        elif len(pos) >= 2 and (hit := _is_frozen_path(pos[-1])):
            return ("frozen_file_mutation", hit)
    if (exe == "sed" and (any(f == "--in-place" or f.startswith("--in-place=") for f in flags) or _has_short(flags, {"i"}))) or (
        exe == "perl" and any(f.startswith("-i") or (f.startswith("-") and not f.startswith("--") and "i" in f[1:]) for f in flags)
    ):
        for p in pos:
            if hit := _is_frozen_path(p):
                return ("frozen_file_mutation", hit)
    if exe.startswith("python") and _PY_WRITE_RE.search(seg) and (rm := _FROZEN_REF_RE.search(seg)):
        return ("frozen_file_mutation", rm.group(0))
    return None


def check_command(cmd: str) -> tuple[str, str] | None:
    """Return (cmd_class, target) on a denylist match, else None."""
    for seg in _split_segments(cmd):
        try:
            raw_tokens = shlex.split(seg, posix=True)
        except ValueError:
            raw_tokens = seg.split()
        tokens = _strip_prefix(raw_tokens)
        if tokens and os.path.basename(tokens[0]) == "git":
            if hit := _check_git(tokens[1:]):
                return hit
        if hit := _check_frozen_shell(seg, tokens):
            return hit
    return None


def check_path(path: str) -> tuple[str, str] | None:
    """Return ('frozen_file_mutation', path) when path matches a frozen manifest."""
    return ("frozen_file_mutation", hit) if (hit := _is_frozen_path(path)) else None


def check_hook_payload(payload: dict[str, Any]) -> tuple[str, str] | None:
    """Inspect a Claude Code PreToolUse JSON payload."""
    tool = payload.get("tool_name")
    data = payload.get("tool_input")
    if not isinstance(tool, str) or not isinstance(data, dict):
        return None
    if tool == "Bash" and isinstance(data.get("command"), str):
        return check_command(data["command"])
    if tool in FILE_MUTATION_TOOLS:
        for key in ("file_path", "notebook_path", "path"):
            if isinstance(data.get(key), str) and (hit := check_path(data[key])):
                return hit
        edits = data.get("edits")
        if isinstance(edits, list):
            for item in edits:
                if isinstance(item, dict) and isinstance(item.get("file_path"), str):
                    if hit := check_path(item["file_path"]):
                        return hit
    return None


def format_reason(cmd_class: str, target: str) -> str:
    """Format a factual, non-judgmental prompt reason (独 ⊭)."""
    return (
        f"tripwire: cmd_class={cmd_class}; target={target}; "
        "inspect `git status --short --ignored` before proceeding; "
        "backup tip: `git update-ref refs/salvage/<name> HEAD`; "
        "human decides (B-TCB/B-INPUT command-level tripwire only, not a sandbox)."
    )


def _resolve_log_path(cli_log: str | None, *, hook_mode: bool) -> Path | None:
    if cli_log is not None:
        return Path(cli_log) if cli_log else None
    if not hook_mode:
        return None
    env_val = os.environ.get(LOG_ENV_VAR)
    if env_val is not None:
        return Path(env_val) if env_val else None
    return DEFAULT_LOG_PATH


def _append_log(log_path: Path | None, *, cmd_class: str | None, prompted: bool, tool_name: str) -> None:
    if log_path is None:
        return
    try:
        target = log_path.expanduser().resolve()
        if any((p / ".git").exists() for p in (target.parent, *target.parent.parents)):
            return
        target.parent.mkdir(parents=True, exist_ok=True)
        rec = {
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "cmd_class": cmd_class,
            "prompted": prompted,
            "tool_name": tool_name,
        }
        with target.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(rec, separators=(",", ":")) + "\n")
    except (OSError, ValueError):
        pass


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Denylist-only destructive-git & frozen-file tripwire.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-cmd", help="Dry-run check of a shell command string.")
    mode.add_argument("--check-path", help="Dry-run check of a file path.")
    parser.add_argument("--log-path", default=None, help="Optional JSONL kill-criterion log path.")
    args = parser.parse_args(argv)
    if args.check_cmd is not None or args.check_path is not None:
        hit = check_command(args.check_cmd) if args.check_cmd is not None else check_path(args.check_path)
        tool = "Bash" if args.check_cmd is not None else "Write"
        _append_log(_resolve_log_path(args.log_path, hook_mode=False), cmd_class=hit[0] if hit else None, prompted=hit is not None, tool_name=tool)
        if hit:
            print(format_reason(*hit))
            return 1
        return 0
    raw = sys.stdin.read()
    try:
        payload = json.loads(raw) if raw.strip() else None
    except json.JSONDecodeError:
        return 0
    if not isinstance(payload, dict):
        return 0
    tool_name = payload.get("tool_name") if isinstance(payload.get("tool_name"), str) else ""
    hit = check_hook_payload(payload)
    _append_log(_resolve_log_path(args.log_path, hook_mode=True), cmd_class=hit[0] if hit else None, prompted=hit is not None, tool_name=tool_name)
    if hit:
        out = {
            "hookSpecificOutput": {
                "hookEventName": "PreToolUse",
                "permissionDecision": "ask",
                "permissionDecisionReason": format_reason(*hit),
            }
        }
        print(json.dumps(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
