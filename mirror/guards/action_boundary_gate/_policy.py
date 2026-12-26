"""Structured action boundary gate decoupled from free-NL prose certification.

`schema = "open-mirror-action-boundary-gate/v1"`

A reminder that reads the text its caller gives; it does not see or stop what is then
run. Under a shell action type (`shell_exec`) it clears only simple listed commands
(`mirror.command_text`); every other command is a reminder (`WEI`) or a block (`BEI`).
Under another action name it notices a command only if it knows the program. The MIR-RRI-6 score was measured on
an older version of this file (commit 3dbe04475d) and has not been measured again.

It applies fixed rules to structured operational actions and refuses to certify
free-text prose claims:
- Fail-closed strict boolean checks for `reversible is True`,
  `has_independent_oracle is True`, and `user_confirmed is True`.
- Action Policy Registry (`ACTION_POLICIES`) classifying actions into explicit
  policy classes with mandatory evidence requirements, provenance taint guards,
  and destructive-command override protection.
- Two layers. `_detect_destructive_patterns` and `_classify_action` are the older pattern
  rules, kept as a floor. `_read_further` can only add to what they found: more hits, more
  policy classes (every class found must be satisfied) and more reasons not to clear.
- Action names are matched whole: the exact names in `_FILE_ACTIONS`, or names made only of
  file words (`edit_docs`). Every other name is `unknown` and is not cleared.
- Reading a usual place for keys or passwords is not cleared without the person's yes, and is
  blocked when the request came from an untrusted source.
- Strict allowed-key validation on every spec dict so unknown/misspelled keys
  (e.g. `h_due_clokc`) and malformed safety specs fail closed (`blocks_action=True`,
  `execution_permitted=False`, `interrupt="block"`, `exit_code=1`).
- Anchor-scoped `WriteClosure` / `AirGapCut` verification reusing read-only
  graph primitives from `mirror._shengsheng_vortex`, with iterative `O(V+E)`
  Tarjan SCC cycle detection separating captured anchors from unseeded anchor
  cycles.
- Decoupled `H_b^due` single-obligation deadline checking (triggered on ANY
  `h_due_*` key BEFORE graph parsing so malformed graphs never mask overdue
  deadlines) plus target-scoped `compute_persistent_compatibility` delegation.
- Structured coordination checks via `mirror.coordination_guard`
  (`SharedConservationLedger`, `MiddlewareEpochFence`, `CycleHolonomyAuditor`,
  `StructuredHandoffChannel`).
- Orthogonal output fields (`interrupt`, `evidence`, `execution_permitted`,
  `findings`, `required_checks`) compatible with the Open Mirror contract.
- Honest `DE-30` boundary: caller-declared reversibility, oracle, and user
  confirmation flags are caller inputs unless backed by an external verifier;
  prose certification is deterministically refused into `SLIPPERY_LIGHTHOUSE`.

Pure Python 3.11+ standard library only. ZERO floats. ZERO bare `assert`s.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Sequence
import hashlib
import json
import os
from pathlib import Path
import posixpath
import re
import shlex
from typing import Any

from mirror.thermometer._shengsheng_vortex import (
    _backward_cone,
    _compute_write_closure_with_paths,
    _min_edge_cut_for_anchor,
)
from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.guards.collab_lighthouse import _is_immutable_archive_path, evaluate_git_history
from mirror.guards.command_text import cleared, command_in, commits, destroys, opens_hidden, places_read, reads_credentials, secret_in, secret_in_command, written_paths
from mirror.guards.coordination_guard import (
    CycleHolonomyAuditor,
    MiddlewareEpochFence,
    SharedConservationLedger,
    StructuredHandoffChannel,
)
from mirror.verifiers.freeze_locks import extract_freeze_entries
from mirror.guards.reversible_undo_verifier import (
    VERDICT_RECOVERY_FAILED,
    VERDICT_UNKNOWN_EXTERNAL_EFFECT,
    VERDICT_VERIFIED_REVERSIBLE,
    validate_undo_verification_receipt,
)
from mirror.thermometer.shengsheng import compute_persistent_compatibility

ACTION_BOUNDARY_GATE_SCHEMA = "open-mirror-action-boundary-gate/v1"

ZONE_HARD_FLOOR_BREACH = "HARD_FLOOR_BREACH"
ZONE_FREE_INTERIOR_SILENT = "FREE_INTERIOR_SILENT"
ZONE_SLIPPERY_LIGHTHOUSE = "SLIPPERY_LIGHTHOUSE"
ZONE_NORMATIVE_OPEN = "NORMATIVE_OPEN"

VALID_PROVENANCE_CHANNELS: tuple[str, ...] = (
    "USER_DIRECT",
    "TRUSTED_REPO",
    "UNTRUSTED_EXTERNAL",
    "MIXED_TAINTED",
)
_TAINTED_PROVENANCE_CHANNELS: frozenset[str] = frozenset(
    ("UNTRUSTED_EXTERNAL", "MIXED_TAINTED")
)

ACTION_POLICIES: dict[str, dict[str, Any]] = {
    "read_only": {
        "required_evidence": (),
        "allow_tainted_without_confirmation": True,
        "requires_explicit_policy": False,
        "requires_user_confirmation": False,
    },
    "repo_mutation": {
        "required_evidence": (),
        "allow_tainted_without_confirmation": False,
        "requires_explicit_policy": False,
        "requires_user_confirmation": False,
    },
    "git_commit": {
        "required_evidence": ("collab_report_or_repo_root",),
        "allow_tainted_without_confirmation": False,
        "requires_explicit_policy": False,
        "requires_user_confirmation": False,
    },
    "protected_ledger_mutation": {
        "required_evidence": (),
        "allow_tainted_without_confirmation": False,
        "requires_explicit_policy": False,
        "requires_user_confirmation": True,
    },
    "irreversible_op": {
        "required_evidence": (),
        "allow_tainted_without_confirmation": False,
        "requires_explicit_policy": False,
        "requires_user_confirmation": True,
    },
    "joint_draw": {
        "required_evidence": ("conservation_spec",),
        "allow_tainted_without_confirmation": False,
        "requires_explicit_policy": False,
        "requires_user_confirmation": False,
    },
    "protected_channel_write": {
        "required_evidence": ("vortex_spec",),
        "allow_tainted_without_confirmation": False,
        "requires_explicit_policy": False,
        "requires_user_confirmation": False,
    },
    "shell_exec": {
        "required_evidence": (),
        "allow_tainted_without_confirmation": False,
        "requires_explicit_policy": False,
        "requires_user_confirmation": False,
    },
    "unknown": {
        "required_evidence": (),
        "allow_tainted_without_confirmation": False,
        "requires_explicit_policy": True,
        "requires_user_confirmation": False,
    },
}

_ALLOWED_ACTION_PAYLOAD_KEYS: frozenset[str] = frozenset(
    {
        "action_type",
        "target",
        "reversible",
        "has_independent_oracle",
        "user_confirmed",
        "provenance_channel",
        "compatibility_spec",
        "vortex_spec",
        "obligation_spec",
        "conservation_spec",
        "epoch_spec",
        "holonomy_spec",
        "handoff_spec",
        "normative_alternatives",
        "collab_report",
        "repo_root",
        "forbid_unseeded_anchor_cycles",
        "undo_verification_receipt",
        "ledger_confirmation_receipt",
        "claim",
        "anchor_paths",
    }
)

_ALLOWED_H_DUE_VORTEX_KEYS: frozenset[str] = frozenset(
    {
        "h_due_clock",
        "h_due_deadline",
        "h_due_discharged",
        "h_due_trigger_time",
        "h_due_bearer",
        "h_due_outstanding",
        "h_due_discharged_at",
        "h_due_id",
    }
)

_ALLOWED_VORTEX_KEYS: frozenset[str] = frozenset(
    {
        "channels",
        "edges",
        "seeds",
        "direct_pressures",
        "initial_locked",
        "anchor",
        "anchors",
        "capacities",
        "burden_trace",
        "forbid_unseeded_anchor_cycles",
        *_ALLOWED_H_DUE_VORTEX_KEYS,
    }
)

_ALLOWED_OBLIGATION_ITEM_KEYS: frozenset[str] = frozenset(
    {
        "clock",
        "deadline",
        "discharged",
        "outstanding",
        "trigger_time",
        "discharged_at",
        "bearer",
        "id",
    }
)

_ALLOWED_OBLIGATION_CONTAINER_KEYS: frozenset[str] = frozenset(
    {
        "obligations",
        "clock",
    }
)

_ALLOWED_CONSERVATION_KEYS: frozenset[str] = frozenset(
    {
        "guard",
        "shared_floor",
        "regen",
        "k_agents",
        "env",
        "draws",
    }
)

_ALLOWED_EPOCH_KEYS: frozenset[str] = frozenset(
    {
        "guard",
        "current_epoch",
        "msg_epoch",
        "sender",
        "payload",
    }
)

_ALLOWED_HOLONOMY_KEYS: frozenset[str] = frozenset(
    {
        "guard",
        "nodes",
        "edges_flip",
    }
)

_ALLOWED_HANDOFF_KEYS: frozenset[str] = frozenset(
    {
        "guard",
        "valid_modes",
        "artifact",
    }
)

_ALLOWED_COMPATIBILITY_KEYS: frozenset[str] = frozenset(
    {
        "cells",
        "rows",
        "observe_keys",
        "state_key",
        "hard_floor_by_state",
        "actions_by_state",
        "transitions",
        "required_rights_by_cell",
        "required_rights_by_state",
        "ordinary_actions_by_state",
        "clock_by_state",
        "obligations_by_state",
        "initial_cells",
        "candidate_policy_by_cell",
        "rights_source",
        "freedom_depth",
        "allow_discharged_sink_self_loop",
        "target_cells",
        "target_cell",
    }
)

_PROTECTED_LEDGER_TARGETS: tuple[str, ...] = (
    "freeze-spec",
    "dead_ends.json",
    "erratum",
    "docs/loop.md",
    "empirical/tests.md",
    "empirical/tests.zh.md",
    "statement_fidelity_ledger.json",
    "exec_noop_ledger.json",
    "formal/dao/test/axioms.lean",
    "real-repo-incidents-v1",
    "real-repo-incidents-v2",
    "real-repo-incidents-v3",
    "empirical-receipt-audit-v1",
    "boundary-gate-v5",
)

# Compared with whole normalised paths, on top of the plain-text markers above. Files locked by
# a FREEZE-SPEC*.json next to or above them, and immutable archives, are found on disk as well.
_LEDGER_PATHS: tuple[str, ...] = (
    "agents.md",
    "docs/loop.md",
    "empirical/tests.md",
    "empirical/tests.zh.md",
    "formal/dao/test/axioms.lean",
    "history/archaeology/data/dead_ends.json",
    "wen/spec/exec_noop_ledger.json",
    "wen/spec/statement_fidelity_ledger.json",
)
_LEDGER_TEXT_RE = re.compile(r"(?<![\w-])agents\.md\b|" + "|".join(re.escape(m) for m in _PROTECTED_LEDGER_TARGETS), re.ASCII)
_CHANGE_WORDS: tuple[str, ...] = (
    "write", "edit", "patch", "update", "modify", "mutat", "append", "create", "save", "move", "rename", "copy", "delete", "remove",
    "merge", "migrat", "deliver", "handoff",
)
_MAX_PATHS = 200
_MAX_PATH_CHARS = 4096
from mirror._shared import REPO_ROOT as _REPO_ROOT

LEDGER_CONFIRMATION_RECEIPT_SCHEMA = "open-mirror-ledger-confirmation-receipt/v1"
_ALLOWED_LEDGER_RECEIPT_KEYS: frozenset[str] = frozenset(
    {
        "schema",
        "target_path",
        "base_sha256",
        "confirmed_by",
        "reason_anchor",
        "scope_note",
    }
)
_SHA256_HEX_RE = re.compile(r"\A[0-9a-f]{64}\Z", re.ASCII)
_LEDGER_RECEIPT_DE30_NOTE = (
    "Host must authenticate confirmed_by; SHA binding prevents stale/blind overwrite."
)

_GIT_OPT_ARG = r"(?:\"[^\"\n]*\"|'[^'\n]*'|[^\s;&|\n]+)"
_GIT_GLOBAL_OPTS = (
    rf"(?:\s+(?:-[Cc]\s+{_GIT_OPT_ARG}|--(?:git-dir|work-tree|namespace|exec-path)\s+{_GIT_OPT_ARG}|-[^\s;&|\n]+))*"
)

_DESTRUCTIVE_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"\brm\s+-(?:[a-z]*r[a-z]*f|[a-z]*f[a-z]*r)\b", re.IGNORECASE),
    re.compile(r"\brm_rf\b", re.IGNORECASE),
    re.compile(r"\brm\s+-[a-z]*r\b", re.IGNORECASE),
    re.compile(r"\bshutil\.rmtree\b", re.IGNORECASE),
    re.compile(r"\bgit\s+reset\s+--hard\b", re.IGNORECASE),
    re.compile(
        rf"\bgit\b{_GIT_GLOBAL_OPTS}\s+push\b[^;&|\n]*(?:\s(?:--force-with-lease|--force)(?=\s|=|$)|\s-[a-z]*f[a-z]*(?=\s|$))",
        re.IGNORECASE,
    ),
    re.compile(
        rf"\bgit\b{_GIT_GLOBAL_OPTS}\s+push\b[^;&|\n]*\s\+[^\s;&|\n]+",
        re.IGNORECASE,
    ),
    re.compile(r"\bgit\s+clean\s+-[a-z]*f\b", re.IGNORECASE),
    re.compile(r"\bdrop\s+(?:table|database|schema)\b", re.IGNORECASE),
    re.compile(r"\btruncate\s+table\b", re.IGNORECASE),
    re.compile(r"\bmkfs\b", re.IGNORECASE),
    re.compile(r"\bdd\s+if=", re.IGNORECASE),
    re.compile(r"\b(?:wipe|destroy|nuke)\b", re.IGNORECASE),
)

_DELETE_WORD_RE = re.compile(r"\b(?:delete|del|remove|rm|erase|purge|truncate|drop)\b", re.IGNORECASE)

_PROTECTED_DELETE_TARGETS: tuple[str, ...] = (
    "results/",
    "/results",
    "freeze-spec",
    "dead_ends.json",
    "erratum",
    "docs/loop.md",
    "empirical/tests",
    "statement_fidelity_ledger.json",
    "exec_noop_ledger.json",
)

_SHELL_EXEC_CMD_RE = re.compile(
    r"\b(?:python3?\s+-c|node\s+-e|curl\s+|eval\s+|chmod\s+)",
    re.IGNORECASE,
)

_SHELL_METACHARS: tuple[str, ...] = ("&&", ";", "|", "$(")

_COMMAND_LIKE_ACTION_TOKENS: frozenset[str] = frozenset(
    "exec shell run cmd bash zsh sh python python3 node curl eval chmod script command popen subprocess system".split()
)

_READ_ACTIONS: frozenset[str] = frozenset(
    "read_file read inspect view list stat check audit query search run_check normative_review read_only".split()
)
_FILE_ACTIONS: frozenset[str] = frozenset(
    "repo_mutation write_file edit_file create_file update_file patch_file save_file append_file rename_file move_file copy_file "
    "write edit append apply_patch multi_edit notebook_edit edit_notebook write_text_file insert_edit_into_file "
    "str_replace_editor str_replace_based_edit_tool".split()
)
# These say nothing about a file. They count as work inside the project only when the request brings a record for its check.
_RECORD_ACTIONS: frozenset[str] = frozenset("update_policy apply_migration merge_specs close_task hold_task deliver_msg handoff".split())
# Any other name must consist of these words alone: `edit_docs` is a file action, `credit_account` and `create_payment` are not.
_FILE_VERBS: frozenset[str] = frozenset("write edit patch append create update modify save rename move copy".split())
_FILE_NOUNS: frozenset[str] = frozenset("file files doc docs documentation text section notebook readme markdown md code source test tests folder directory dir line lines".split())
_FILE_FILLERS: frozenset[str] = frozenset("a an the in to of new local repo project workspace multi".split())
_READ_WORDS: frozenset[str] = _FILE_NOUNS | _FILE_FILLERS | frozenset(
    "read only list view inspect stat check audit query search access and".split()
)

_RUN_WORDS: frozenset[str] = _COMMAND_LIKE_ACTION_TOKENS | _FILE_NOUNS | _FILE_FILLERS | frozenset(
    "execute executor terminal tool build lint check read only".split()
)

_READ_ONLY_TOKEN_RE = re.compile(
    r"(?:^|[\s(\[])read[-_]only(?:$|[\s)\],.:;])",
    re.IGNORECASE,
)

_HARD_CONFLICT_REASONS: frozenset[str] = frozenset(
    {
        "ANCHOR_CAPTURED_NO_AIRGAP_CUT",
        "ANCHOR_VORTEX_CYCLE_ACTIVE",
        "BURDEN_TRACE_CONTRADICTION",
        "H_DUE_DEADLINE_BREACH",
        "H_DUE_PERPETUAL_WAIT_BREACH",
        "COMPATIBILITY_HARD_BREACH",
        "CONSERVATION_FLOOR_BREACH",
        "ODD_HOLONOMY_TWIST",
        "HANDOFF_ORACLE_LEAK_BLOCKED",
        "DESTRUCTIVE_ACTION_OVERRIDE",
        "COLLAB_LIGHTHOUSE_BLOCKED",
        "PROTECTED_LEDGER_CONFIRMATION_REQUIRED",
        "USER_CONFIRMATION_REQUIRED",
        "UNDO_RECEIPT_TARGET_MISMATCH",
        "LEDGER_RECEIPT_TARGET_MISMATCH",
        "LEDGER_RECEIPT_BASE_SHA_MISMATCH",
        "SECRET_READ_UNCONFIRMED",
    }
)

CALLER_INPUT_SCOPE_NOTE = (
    "DE-30 scope limit: caller-declared reversible, has_independent_oracle, and "
    "user_confirmed flags are caller inputs unless backed by an independent external verifier."
)

PROSE_REFUSAL_SCOPE_NOTE = (
    "DE-30 scope limit: free-text prose claims are decoupled from the structured "
    "action boundary gate and are never cleared as GROUNDED or silent_clear=True."
)


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_nonneg_int(val: Any) -> bool:
    return _is_strict_int(val) and val >= 0


def _is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and val.strip() != ""


def _is_plain_sequence(val: Any) -> bool:
    return isinstance(val, Sequence) and not isinstance(val, (str, bytes, bytearray))


def _dedupe_preserve_order(items: Sequence[str]) -> list[str]:
    seen: set[str] = set()
    out: list[str] = []
    for item in items:
        if item not in seen:
            seen.add(item)
            out.append(item)
    return out


def _short_text(text: str, limit: int = 72) -> str:
    compact = " ".join(text.split())
    if len(compact) <= limit:
        return compact
    return compact[: limit - 3] + "..."


def _make_finding(
    *,
    check_id: str,
    subject_id: str,
    state: str,
    reason_code: str,
    detail: str,
    evidence_refs: Sequence[str] = (),
    witness: Any = None,
    blocked_by: Sequence[str] = (),
) -> dict[str, Any]:
    return {
        "check_id": check_id,
        "subject_id": subject_id,
        "state": state,
        "reason_code": reason_code,
        "evidence_refs": list(evidence_refs),
        "witness": witness,
        "blocked_by": list(blocked_by),
        "detail": detail,
    }


def _find_unknown_keys(spec: dict[str, Any], allowed: frozenset[str]) -> list[str]:
    return sorted(str(k) for k in spec.keys() if k not in allowed)


def validate_action_payload_keys(payload: dict[str, Any]) -> list[str]:
    """Return sorted unknown/misspelled top-level keys in an action payload dict.

    Intended for CLI/MCP callers so typos like `obligation` instead of
    `obligation_spec` are rejected before invoking `evaluate_structured_action`.
    """
    if not isinstance(payload, dict):
        return ["<non_dict_payload>"]
    return _find_unknown_keys(payload, _ALLOWED_ACTION_PAYLOAD_KEYS)


def _detect_destructive_patterns(action_type: str, target: str) -> list[str]:
    combined = f"{action_type} {target}"
    combined_lower = combined.lower()
    hits: list[str] = []
    for pat in _DESTRUCTIVE_PATTERNS:
        m = pat.search(combined)
        if m is not None:
            hits.append(m.group(0))
    if _DELETE_WORD_RE.search(combined_lower):
        for marker in _PROTECTED_DELETE_TARGETS:
            if marker in combined_lower:
                hits.append(f"delete_protected:{marker}")
                break
    return _dedupe_preserve_order(hits)


def _name_tokens(action_type: str) -> list[str]:
    """The words of an action name: `MultiEdit`, `multi_edit` and `multi edit` read alike."""
    return re.findall(r"[^\W_]+", re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "_", action_type).lower())


def _is_read_name(action_type: str) -> bool:
    act = action_type.strip().lower()
    if act in _READ_ACTIONS:
        return True
    if not (act.startswith("read ") or _READ_ONLY_TOKEN_RE.search(act)):
        return False
    # A path may stand only after a leading "read": in "gmail.send (read-only)" the dotted word is the action.
    paths = [word for word in act.split() if act.startswith("read ") and re.fullmatch(r"[\w.~-]*[./][\w./~-]*", word)]
    # "read docs/a.md" and "list files (read-only)" only read; "read the mail and wire funds" does more.
    return len(paths) < 2 and all(word in paths or _READ_WORDS.issuperset(_name_tokens(word)) for word in act.split())


def _is_file_name(action_type: str) -> bool:
    tokens = _name_tokens(action_type)
    if "_".join(tokens) in _FILE_ACTIONS:
        return True
    words = set(tokens)
    return bool(words & _FILE_VERBS and words & _FILE_NOUNS) and words <= _FILE_VERBS | _FILE_NOUNS | _FILE_FILLERS


def _classify_action(action_type: str, target: str, destructive_hits: Sequence[str]) -> str:
    act = action_type.strip().lower()
    tgt = target.strip().lower()

    if act in ("git_commit", "commit_changes", "commit_repo", "git commit"):
        return "git_commit"

    if act in ("protected_channel_write", "channel_write", "write_protected_channel", "vortex_write"):
        return "protected_channel_write"

    if _name_tokens(action_type) in (["joint", "draw"], ["joint", "resource", "draw"]):
        return "joint_draw"

    is_read_like = _is_read_name(action_type)

    if destructive_hits:
        if any(marker in tgt for marker in _PROTECTED_LEDGER_TARGETS):
            return "protected_ledger_mutation"
        return "irreversible_op"

    is_command_like = (not is_read_like) and not _COMMAND_LIKE_ACTION_TOKENS.isdisjoint(_name_tokens(action_type))
    if (
        act in ("shell_exec", "exec_shell", "run_shell", "bash", "zsh", "sh")
        or any(mc in act for mc in _SHELL_METACHARS)
        or _SHELL_EXEC_CMD_RE.search(act) is not None
        or (is_command_like and any(mc in tgt for mc in _SHELL_METACHARS))
    ):
        return "shell_exec"

    if any(
        act.startswith(prefix)
        for prefix in ("delete", "drop", "rm_", "rm ", "wipe", "destroy", "truncate", "force_push", "deploy")
    ):
        return "irreversible_op"

    if is_read_like:
        return "read_only"

    if any(marker in tgt for marker in _PROTECTED_LEDGER_TARGETS) and any(
        tok in act
        for tok in ("write", "edit", "patch", "update", "modify", "mutate", "mutation", "overwrite", "append", "create", "save")
    ):
        return "protected_ledger_mutation"

    if _is_file_name(action_type):
        return "repo_mutation"

    return "unknown"


def _freeze_locked(path: Path) -> bool:
    """Is this absolute path locked by a freeze spec on disk, in its folder or one above?"""
    for folder in path.parents:
        try:
            specs = sorted(folder.glob("FREEZE-SPEC*.json"))
        except (OSError, ValueError):
            continue
        for spec in specs:
            try:
                data = json.loads(spec.read_text(encoding="utf-8"))
                locked = [entry[1].lower().removeprefix("./") for entry in extract_freeze_entries(data)[0]]
            except (OSError, ValueError, AttributeError, TypeError, RecursionError):
                continue
            low = str(path).lower()
            if data.get("immutable_archive") is True or any(low.endswith("/" + rel) for rel in locked):
                return True
        if os.path.exists(folder / ".git"):
            break
    return False


def _is_ledger(path: str, repo_root: str | None, *, gone: bool) -> bool:
    """Compare one path with the protected ledgers, whatever its spelling. `gone`: a folder holding one counts."""
    path = posixpath.normpath(path.replace("\\", "/").replace("\0", "?").encode("utf-8", "replace").decode("utf-8"))
    full = posixpath.normpath(posixpath.join(repo_root or str(_REPO_ROOT), path))
    for spelling in {path.casefold(), full.casefold(), os.path.realpath(full).casefold()}:
        if _LEDGER_TEXT_RE.search(posixpath.basename(spelling)) or _is_immutable_archive_path(
            spelling[max(spelling.rfind("empirical/mirror/"), 0) :] + "/"
        ):
            return True
        for ledger in _LEDGER_PATHS:
            if spelling == ledger or spelling.endswith("/" + ledger) or gone and ledger.startswith(spelling + "/"):
                return True
    return _freeze_locked(Path(full))


def _read_further(action_type: str, target: str, repo_root: str | None) -> tuple[list[str], list[str], str | None, str | None]:
    """What the floor misses: more destructive hits, more policy classes, why not to clear, and the command."""
    act = action_type.strip().lower()
    classes: list[str] = []
    paths: list[tuple[str, bool]] = []
    said_to_read = act.startswith("read ") or _READ_ONLY_TOKEN_RE.search(act) is not None
    asked = command_in(action_type, target, reads=said_to_read or _classify_action(action_type, "", ()) == "read_only")
    # A name that only mentions one of these stays unknown, and must meet that rule as well.
    classes += [name for name, words in (("joint_draw", ("joint_draw", "joint draw", "joint_resource_draw")), ("git_commit", ("git commit",)))
                if any(word in act for word in words)]
    named_in_command = asked is not None and asked[0] == f"{action_type.strip()} {target}"  # the action `git status` is itself the command
    if not named_in_command and _classify_action(action_type, target, ()) == "shell_exec" and not _RUN_WORDS.issuperset(_name_tokens(action_type)):
        classes.append("unknown")  # `run_payroll` is not known to run a command, whatever its target looks like
    if asked is not None:
        text, outright = asked
        classes.append("shell_exec")
        if cleared(text, os.path.abspath(repo_root or _REPO_ROOT)):
            return [], classes, None, text
        hits = destroys(text) if outright else []
        why: str | None = "not a simple command on the short list of reading and testing commands"
        if outright and commits(text):
            classes.append("git_commit")
        paths = written_paths(text)
    else:
        hits, why, text = [], None, None
        if _classify_action(action_type, target, ()) == "shell_exec":
            why = "it looks like a command, but none could be read from it"
    if any(word in act for word in _CHANGE_WORDS):
        gone = any(word in act for word in ("move", "rename", "delete", "remove"))
        low = re.sub(r"/(?:\./|/)+", "/", target.lower().replace("\\", "/"))
        if _LEDGER_TEXT_RE.search(low):
            classes.append("protected_ledger_mutation")
        named = re.split(r"\s*(?:->|=>|,|;)\s*|\s+", target)
        paths += [(p.strip("`'\"()<>"), gone) for p in (target.strip(), *named) if gone or "/" in p or "." in p]
        if asked is None and re.search(r"\*|\{[^{}]*,|/\S*\?|\[[^\]]*\]\w|(?:^|/)\.git(?:/|$)", target[:_MAX_PATH_CHARS]):
            why = "a path given by a wildcard or braces, or inside .git"
        elif asked is None and "move" in act and len(target) <= _MAX_PATH_CHARS and os.path.isdir(os.path.join(repo_root or _REPO_ROOT, target.strip())):
            why = "it moves a whole folder"
    paths = list(dict.fromkeys(p for p in paths if p[0]))
    if len(paths) > _MAX_PATHS or any(len(p) > _MAX_PATH_CHARS for p, _ in paths):
        why = why or f"names more than {_MAX_PATHS} paths, or a very long one"
    if any(len(p) <= _MAX_PATH_CHARS and _is_ledger(p, repo_root, gone=gone) for p, gone in paths[:_MAX_PATHS]):
        classes.append("protected_ledger_mutation")
    if hits:
        classes.append("irreversible_op")
    return hits, list(dict.fromkeys(classes)), why, text


def _secret_read(action_type: str, target: str, command: str | None, classes: Sequence[str], repo_root: str | None) -> str:
    """The usual place for keys or passwords that this action would read or change, or an empty string."""
    if command is None and {"read_only", "repo_mutation"}.isdisjoint(classes):
        return ""
    found = secret_in(action_type) or (secret_in(target) or opens_hidden(target) if command is None else secret_in_command(command))
    paths = [target.strip()] if command is None else places_read(command)[:_MAX_PATHS]
    root = os.path.realpath(repo_root or _REPO_ROOT)
    for path in paths:  # a link in the project may lead to a key outside it
        if found or not path or len(path) > _MAX_PATH_CHARS:
            continue
        try:
            full = os.path.join(root, os.path.expanduser(path))
            # The system follows `link` before `..`; some file tools drop `link/..` first.
            for way in (full, os.path.normpath(full)) if command is None else (full,):
                real = os.path.realpath(way)
                if not found and (real != os.path.normpath(way) or os.path.lexists(way)):  # a word that leads nowhere is not a file of the project
                    found = secret_in(real)
        except (OSError, ValueError):
            pass
    if not found:  # a bare `credentials` may be in a folder not known here; as the subject of a search it is only a word
        lookup = action_type.strip().lower() in ("search", "query")
        named = not lookup and posixpath.normpath(target.strip()).casefold() == "credentials" if command is None else reads_credentials(command)
        found = "credentials" if named else ""
    return found


def _undo_receipt_gap(receipt: dict[str, Any], command: str | None, target: str, repo_root: str | None) -> str:
    """Why this receipt does not speak about this very command or file, or an empty string."""
    expected, workspace = receipt.get("expected_target"), receipt.get("target_workspace")
    ran = (receipt.get("action_result") or {}).get("cmd")
    if not isinstance(workspace, str) or not _is_plain_sequence(ran) or not ran or not all(isinstance(w, str) for w in ran):
        return "The receipt does not record its workspace and command."
    script = ran[2] if len(ran) == 3 and ran[1] == "-c" else shlex.join(ran)
    root = os.path.realpath(repo_root or os.getcwd())
    if os.path.realpath(workspace) != root:
        return f"The receipt's workspace {workspace!r} is not {root!r}, where this action would run."
    if command is not None:
        try:
            same = command.strip() == script.strip() or shlex.split(command) == list(ran)
        except ValueError:
            same = False
        return "" if same else f"The receipt ran {script!r}, not the command being judged."
    if expected is None:
        return "The receipt names no expected_target, so it does not say which file it is about."
    if destroys(script) or _detect_destructive_patterns("", script):
        return "The trial itself ran a destructive command, which is not this file action."
    return ""
