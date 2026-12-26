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
_REPO_ROOT = Path(__file__).resolve().parents[2]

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


def _tarjan_scc_iterative(
    nodes: Sequence[str],
    adj: dict[str, list[str]],
) -> list[list[str]]:
    """Compute all non-trivial strongly connected components in O(V+E) iteratively.

    Includes self-loops (`len(scc) == 1 and node in adj[node]`).
    """
    index_counter = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    on_stack: set[str] = set()
    tarjan_stack: list[str] = []
    non_trivial: list[list[str]] = []

    for start in nodes:
        if start in indices:
            continue
        indices[start] = index_counter
        lowlink[start] = index_counter
        index_counter += 1
        tarjan_stack.append(start)
        on_stack.add(start)
        call_stack: list[tuple[str, int]] = [(start, 0)]

        while call_stack:
            v, nb_idx = call_stack[-1]
            neighbors = adj.get(v, ())
            if nb_idx < len(neighbors):
                call_stack[-1] = (v, nb_idx + 1)
                w = neighbors[nb_idx]
                if w not in indices:
                    indices[w] = index_counter
                    lowlink[w] = index_counter
                    index_counter += 1
                    tarjan_stack.append(w)
                    on_stack.add(w)
                    call_stack.append((w, 0))
                elif w in on_stack:
                    if indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
                if lowlink[v] == indices[v]:
                    scc: list[str] = []
                    while True:
                        node = tarjan_stack.pop()
                        on_stack.remove(node)
                        scc.append(node)
                        if node == v:
                            break
                    if len(scc) > 1 or (len(scc) == 1 and scc[0] in adj.get(scc[0], ())):
                        non_trivial.append(sorted(scc))
    non_trivial.sort(key=lambda comp: tuple(comp))
    return non_trivial


def _extract_bounded_cycle_witness(
    scc: Sequence[str],
    adj: dict[str, list[str]],
    start: str,
) -> list[str]:
    """Extract one short simple cycle witness `[start, ..., start]` within `scc` via BFS."""
    scc_set = set(scc)
    if start in adj.get(start, ()):
        return [start, start]

    parent: dict[str, str] = {}
    queue: deque[str] = deque()
    for nb in sorted(adj.get(start, ())):
        if nb in scc_set:
            if nb == start:
                return [start, start]
            if nb not in parent:
                parent[nb] = start
                queue.append(nb)

    while queue:
        curr = queue.popleft()
        for nb in sorted(adj.get(curr, ())):
            if nb not in scc_set:
                continue
            if nb == start:
                path = [curr]
                cursor = curr
                while cursor != start:
                    prev = parent[cursor]
                    path.append(prev)
                    cursor = prev
                path.reverse()
                path.append(start)
                return path
            if nb not in parent:
                parent[nb] = curr
                queue.append(nb)

    return [start, start]


def _evaluate_single_obligation(
    record: Any,
    *,
    default_clock: Any = None,
    label: str = "obligation_spec",
    check_unknown_keys: bool = True,
) -> dict[str, Any]:
    """Evaluate one lightweight H_b^due obligation record without raising on bad input.

    Formula: `H_b^due(s) := Discharged_b(s) or (Outstanding_b(s) and clock(s) < deadline)`
    """
    if not isinstance(record, dict):
        return {
            "status": "MALFORMED_OBLIGATION_SPEC",
            "hard_reasons": ["MALFORMED_OBLIGATION_SPEC"],
            "advisory_reasons": [],
            "probes": [f"Provide {label} as a dict with int clock, int deadline, and bool discharged."],
            "violations": [],
        }

    unknown_keys = _find_unknown_keys(record, _ALLOWED_OBLIGATION_ITEM_KEYS) if check_unknown_keys else []
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from {label}: {', '.join(unknown_keys)}."],
            "violations": [],
        }

    clock_raw = record.get("clock", default_clock)
    deadline_raw = record.get("deadline")
    discharged_raw = record.get("discharged")
    outstanding_raw = record.get("outstanding")
    trigger_raw = record.get("trigger_time")
    discharged_at_raw = record.get("discharged_at")
    bearer_raw = record.get("bearer")
    ob_id_raw = record.get("id")

    field_errors: list[str] = []
    if not _is_nonneg_int(clock_raw):
        field_errors.append("clock")
    if not _is_nonneg_int(deadline_raw):
        field_errors.append("deadline")
    if not isinstance(discharged_raw, bool):
        field_errors.append("discharged")
    if outstanding_raw is not None and not isinstance(outstanding_raw, bool):
        field_errors.append("outstanding")
    if trigger_raw is not None and not _is_nonneg_int(trigger_raw):
        field_errors.append("trigger_time")
    if discharged_at_raw is not None and not _is_nonneg_int(discharged_at_raw):
        field_errors.append("discharged_at")
    if bearer_raw is not None and not _is_nonempty_str(bearer_raw):
        field_errors.append("bearer")
    if ob_id_raw is not None and not (_is_nonempty_str(ob_id_raw) or _is_strict_int(ob_id_raw)):
        field_errors.append("id")

    if field_errors:
        return {
            "status": "MALFORMED_OBLIGATION_SPEC",
            "hard_reasons": ["MALFORMED_OBLIGATION_SPEC"],
            "advisory_reasons": [],
            "invalid_fields": field_errors,
            "probes": [
                f"Fix invalid/missing {label} field(s): {', '.join(field_errors)} "
                "(strict non-negative int for clocks/deadlines; strict bool for discharged/outstanding)."
            ],
            "violations": [],
        }

    clock_v: int = clock_raw
    deadline_v: int = deadline_raw
    discharged_v: bool = discharged_raw
    outstanding_v: bool = (not discharged_v) if outstanding_raw is None else outstanding_raw
    trigger_v: int | None = trigger_raw
    discharged_at_v: int | None = discharged_at_raw
    bearer_v: str = bearer_raw if isinstance(bearer_raw, str) else "unspecified"

    violations: list[dict[str, Any]] = []
    base = {
        "bearer": bearer_v,
        "obligation_id": ob_id_raw,
        "clock": clock_v,
        "deadline": deadline_v,
        "trigger_time": trigger_v,
        "discharged": discharged_v,
        "outstanding": outstanding_v,
    }

    if discharged_v and outstanding_v:
        violations.append({**base, "reason": "DISCHARGED_AND_OUTSTANDING_CONFLICT"})
    elif (not discharged_v) and (not outstanding_v):
        violations.append({**base, "reason": "OBLIGATION_DROPPED_WITHOUT_DISCHARGE"})
    elif (not discharged_v) and discharged_at_v is not None:
        violations.append({**base, "discharged_at": discharged_at_v, "reason": "LATE_OR_INCONSISTENT_DISCHARGE"})
    elif trigger_v is not None and trigger_v > clock_v:
        violations.append({**base, "reason": "TRIGGER_TIME_AFTER_CLOCK"})
    elif discharged_at_v is not None and (
        discharged_at_v > clock_v
        # Intentional parity with CompatCore.lean / _shengsheng_compat.py:
        # discharging AT deadline is allowed (<=), while remaining active AT deadline breaches (<).
        or discharged_at_v > deadline_v
        or (trigger_v is not None and discharged_at_v < trigger_v)
    ):
        violations.append({**base, "discharged_at": discharged_at_v, "reason": "LATE_OR_INCONSISTENT_DISCHARGE"})
    elif (not discharged_v) and (
        clock_v >= deadline_v or (trigger_v is not None and trigger_v >= deadline_v)
    ):
        violations.append({**base, "reason": "DEADLINE_EXPIRED_OR_UNSATISFIED"})

    if violations:
        return {
            "status": "H_DUE_DEADLINE_BREACH",
            "hard_reasons": ["H_DUE_DEADLINE_BREACH"],
            "advisory_reasons": [],
            "probes": [],
            "violations": violations,
            "record": base,
        }

    return {
        "status": "OBLIGATION_DISCHARGED" if discharged_v else "OBLIGATION_ACTIVE_WITHIN_DEADLINE",
        "hard_reasons": [],
        "advisory_reasons": [],
        "probes": [],
        "violations": [],
        "record": base,
    }


def _check_obligation_spec(obligation_spec: Any) -> dict[str, Any]:
    """Validate and evaluate single or multiple lightweight H_b^due obligations."""
    if isinstance(obligation_spec, dict):
        if "obligations" in obligation_spec:
            unknown_top = _find_unknown_keys(obligation_spec, _ALLOWED_OBLIGATION_CONTAINER_KEYS)
            if unknown_top:
                return {
                    "status": "UNKNOWN_SPEC_KEYS",
                    "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
                    "advisory_reasons": [],
                    "unknown_keys": unknown_top,
                    "probes": [f"Remove unknown key(s) from obligation_spec: {', '.join(unknown_top)}."],
                    "violations": [],
                    "records": [],
                }
            raw_list = obligation_spec.get("obligations")
            if not _is_plain_sequence(raw_list) or len(raw_list) == 0:
                return {
                    "status": "MALFORMED_OBLIGATION_SPEC",
                    "hard_reasons": ["MALFORMED_OBLIGATION_SPEC"],
                    "advisory_reasons": [],
                    "probes": ["Provide a non-empty list under obligation_spec['obligations']."],
                    "violations": [],
                    "records": [],
                }
            default_clock = obligation_spec.get("clock")
            if default_clock is not None and not _is_nonneg_int(default_clock):
                return {
                    "status": "MALFORMED_OBLIGATION_SPEC",
                    "hard_reasons": ["MALFORMED_OBLIGATION_SPEC"],
                    "advisory_reasons": [],
                    "probes": ["Set obligation_spec['clock'] to a strict non-negative integer."],
                    "violations": [],
                    "records": [],
                }
            entries = [
                _evaluate_single_obligation(
                    item,
                    default_clock=default_clock,
                    label=f"obligation_spec.obligations[{idx}]",
                )
                for idx, item in enumerate(raw_list)
            ]
        else:
            entries = [_evaluate_single_obligation(obligation_spec, label="obligation_spec")]
    elif _is_plain_sequence(obligation_spec) and len(obligation_spec) > 0:
        entries = [
            _evaluate_single_obligation(item, label=f"obligation_spec[{idx}]")
            for idx, item in enumerate(obligation_spec)
        ]
    else:
        return {
            "status": "MALFORMED_OBLIGATION_SPEC",
            "hard_reasons": ["MALFORMED_OBLIGATION_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide obligation_spec as a dict or non-empty list of obligation dicts."],
            "violations": [],
            "records": [],
        }

    hard: list[str] = []
    advisory: list[str] = []
    probes: list[str] = []
    violations: list[dict[str, Any]] = []
    records: list[dict[str, Any]] = []
    unknown_keys_all: list[str] = []
    for entry in entries:
        hard.extend(entry["hard_reasons"])
        advisory.extend(entry["advisory_reasons"])
        probes.extend(entry["probes"])
        violations.extend(entry["violations"])
        if entry.get("unknown_keys"):
            unknown_keys_all.extend(entry["unknown_keys"])
        if "record" in entry:
            records.append(entry["record"])

    if "H_DUE_DEADLINE_BREACH" in hard:
        status = "H_DUE_DEADLINE_BREACH"
    elif "UNKNOWN_SPEC_KEYS" in hard:
        status = "UNKNOWN_SPEC_KEYS"
    elif "MALFORMED_OBLIGATION_SPEC" in hard:
        status = "MALFORMED_OBLIGATION_SPEC"
    elif all(r["discharged"] for r in records):
        status = "OBLIGATION_DISCHARGED"
    else:
        status = "OBLIGATION_ACTIVE_WITHIN_DEADLINE"

    out: dict[str, Any] = {
        "status": status,
        "hard_reasons": _dedupe_preserve_order(hard),
        "advisory_reasons": _dedupe_preserve_order(advisory),
        "probes": _dedupe_preserve_order(probes),
        "violations": violations,
        "records": records,
    }
    if unknown_keys_all:
        out["unknown_keys"] = _dedupe_preserve_order(unknown_keys_all)
    return out


def _check_optional_burden_dynamics(
    *,
    ch_list: list[str],
    norm_edges: list[tuple[str, str]],
    d_set: set[str],
    l0_set: set[str],
    closure_s: set[str],
    capacities: Any,
    burden_trace: Any,
) -> tuple[dict[str, Any] | None, str | None, str | None]:
    """Validate optional capacities & burden_trace without raising on malformed inputs."""
    if capacities is None and burden_trace is None:
        return None, None, None
    if (
        not isinstance(capacities, dict)
        or not _is_plain_sequence(burden_trace)
        or len(burden_trace) == 0
    ):
        return (
            None,
            "MALFORMED_VORTEX_SPEC",
            "Provide both dict capacities and a non-empty burden_trace list of dicts.",
        )

    cap_map: dict[str, int] = {}
    for ch in ch_list:
        if ch not in capacities or not _is_nonneg_int(capacities[ch]):
            return (
                None,
                "MALFORMED_VORTEX_SPEC",
                f"Provide strict non-negative integer capacity for channel {ch!r}.",
            )
        cap_map[ch] = capacities[ch]

    rows: list[dict[str, int]] = []
    for t_idx, row in enumerate(burden_trace):
        if not isinstance(row, dict):
            return (
                None,
                "MALFORMED_VORTEX_SPEC",
                f"burden_trace[{t_idx}] must be a dict mapping channel names to non-negative ints.",
            )
        parsed_row: dict[str, int] = {}
        for ch in ch_list:
            if ch not in row or not _is_nonneg_int(row[ch]):
                return (
                    None,
                    "MALFORMED_VORTEX_SPEC",
                    f"Provide strict non-negative integer burden_trace[{t_idx}][{ch!r}].",
                )
            parsed_row[ch] = row[ch]
        rows.append(parsed_row)

    edge_set = set(norm_edges)
    monotone_violations: list[dict[str, Any]] = []
    attribution_violations: list[dict[str, Any]] = []
    for t_idx in range(len(rows) - 1):
        curr = rows[t_idx]
        nxt = rows[t_idx + 1]
        lost_t = {ch for ch in ch_list if curr[ch] > cap_map[ch]}
        for ch in ch_list:
            if nxt[ch] < curr[ch]:
                monotone_violations.append({"time": t_idx, "channel": ch})
            if nxt[ch] > curr[ch]:
                pressured = (ch in d_set) or any(
                    (src in lost_t and (src, ch) in edge_set) for src in ch_list
                )
                if not pressured:
                    attribution_violations.append({"time": t_idx, "channel": ch})

    observed_lost = sorted(
        ch for ch in ch_list if any(row[ch] > cap_map[ch] for row in rows)
    )
    initial_locked_obs = sorted(ch for ch in ch_list if rows[0][ch] > cap_map[ch])
    observed_lost_subset = set(observed_lost).issubset(closure_s)
    initial_locked_matches = initial_locked_obs == sorted(l0_set)
    contradiction = (
        bool(monotone_violations)
        or bool(attribution_violations)
        or (not observed_lost_subset)
        or (not initial_locked_matches)
    )
    return (
        {
            "monotone_ok": not monotone_violations,
            "causal_attribution_ok": not attribution_violations,
            "monotone_violations": monotone_violations,
            "attribution_violations": attribution_violations,
            "initial_locked_observed": initial_locked_obs,
            "initial_locked_matches_trace": initial_locked_matches,
            "observed_lost_channels": observed_lost,
            "observed_lost_subset_write_closure_s": observed_lost_subset,
            "dynamics_contradiction": contradiction,
        },
        None,
        None,
    )


def _extract_and_check_vortex_h_due(
    vortex_spec: dict[str, Any],
) -> tuple[dict[str, Any] | None, list[str], list[str], list[str]]:
    """Evaluate ANY `h_due_*` keys inside `vortex_spec` independently of graph parsing."""
    h_due_present = [str(k) for k in vortex_spec.keys() if str(k).startswith("h_due_")]
    if not h_due_present:
        return None, [], [], []

    unknown_h_due = sorted(k for k in h_due_present if k not in _ALLOWED_H_DUE_VORTEX_KEYS)
    hard: list[str] = []
    advisory: list[str] = []
    probes: list[str] = []
    if unknown_h_due:
        hard.append("UNKNOWN_SPEC_KEYS")
        probes.append(f"Remove or fix unknown h_due_* key(s) in vortex_spec: {', '.join(unknown_h_due)}.")

    known_present = [k for k in h_due_present if k in _ALLOWED_H_DUE_VORTEX_KEYS]
    h_due_result: dict[str, Any] | None = None
    if known_present:
        ob_record: dict[str, Any] = {
            "clock": vortex_spec.get("h_due_clock"),
            "deadline": vortex_spec.get("h_due_deadline"),
            "discharged": vortex_spec.get("h_due_discharged"),
        }
        if "h_due_trigger_time" in vortex_spec:
            ob_record["trigger_time"] = vortex_spec.get("h_due_trigger_time")
        if "h_due_bearer" in vortex_spec:
            ob_record["bearer"] = vortex_spec.get("h_due_bearer")
        if "h_due_outstanding" in vortex_spec:
            ob_record["outstanding"] = vortex_spec.get("h_due_outstanding")
        if "h_due_discharged_at" in vortex_spec:
            ob_record["discharged_at"] = vortex_spec.get("h_due_discharged_at")
        if "h_due_id" in vortex_spec:
            ob_record["id"] = vortex_spec.get("h_due_id")
        h_due_result = _evaluate_single_obligation(
            ob_record,
            label="vortex_spec.h_due_*",
            check_unknown_keys=False,
        )
        hard.extend(h_due_result["hard_reasons"])
        advisory.extend(h_due_result["advisory_reasons"])
        probes.extend(h_due_result["probes"])
    return h_due_result, _dedupe_preserve_order(hard), _dedupe_preserve_order(advisory), _dedupe_preserve_order(probes)


def _malformed_vortex_return(
    probe: str,
    *,
    hard_reasons: Sequence[str] = (),
    advisory_reasons: Sequence[str] = (),
    probes: Sequence[str] = (),
    h_due_result: dict[str, Any] | None = None,
    unknown_keys: Sequence[str] = (),
) -> dict[str, Any]:
    all_hard = _dedupe_preserve_order(["MALFORMED_VORTEX_SPEC", *hard_reasons])
    all_adv = _dedupe_preserve_order(list(advisory_reasons))
    all_probes = _dedupe_preserve_order([probe, *probes])
    out: dict[str, Any] = {
        "status": "MALFORMED_VORTEX_SPEC",
        "hard_reasons": all_hard,
        "advisory_reasons": all_adv,
        "probes": all_probes,
        "h_due_check": h_due_result,
    }
    if unknown_keys:
        out["unknown_keys"] = list(unknown_keys)
    return out


def analyze_anchor_write_boundary(
    vortex_spec: dict[str, Any],
    *,
    forbid_unseeded_anchor_cycles: bool = False,
) -> dict[str, Any]:
    """Anchor-scoped WriteClosure / AirGapCut analysis with iterative Tarjan SCC.

    Separates:
    - `captured_anchors` (anchor in `WriteClosure(E, S)`): hard `BEI`
      (`ANCHOR_CAPTURED_NO_AIRGAP_CUT`), plus `ANCHOR_VORTEX_CYCLE_ACTIVE` when
      a captured anchor participates in a cycle.
    - `unseeded_anchor_cycles` (non-trivial SCC touching an anchor NOT in
      `WriteClosure(E, S)`): advisory `UNSEEDED_ANCHOR_CYCLE` by default, or hard
      `PROHIBITED_TOPOLOGY` when `forbid_unseeded_anchor_cycles=True` (never
      claiming capture!).
    - `h_due_*` deadlines: checked BEFORE early-returning on malformed graph
      fields so malformed graphs never mask overdue deadlines.
    """
    if not isinstance(vortex_spec, dict):
        return _malformed_vortex_return(
            "Provide vortex_spec as a dict with channels, edges, seeds/direct_pressures, and anchor(s)."
        )

    unknown_keys = _find_unknown_keys(vortex_spec, _ALLOWED_VORTEX_KEYS)
    h_due_result, h_due_hard, h_due_adv, h_due_probes = _extract_and_check_vortex_h_due(vortex_spec)

    pre_hard: list[str] = []
    pre_adv: list[str] = list(h_due_adv)
    pre_probes: list[str] = []
    if unknown_keys:
        pre_hard.append("UNKNOWN_SPEC_KEYS")
        pre_probes.append(f"Remove or fix unknown key(s) in vortex_spec: {', '.join(unknown_keys)}.")
    pre_hard.extend(h_due_hard)
    pre_probes.extend(h_due_probes)
    pre_hard = _dedupe_preserve_order(pre_hard)
    pre_adv = _dedupe_preserve_order(pre_adv)
    pre_probes = _dedupe_preserve_order(pre_probes)

    spec_forbid_flag = vortex_spec.get("forbid_unseeded_anchor_cycles")
    if spec_forbid_flag is not None and not isinstance(spec_forbid_flag, bool):
        return _malformed_vortex_return(
            "Set vortex_spec['forbid_unseeded_anchor_cycles'] to a strict bool.",
            hard_reasons=pre_hard,
            advisory_reasons=pre_adv,
            probes=pre_probes,
            h_due_result=h_due_result,
            unknown_keys=unknown_keys,
        )
    forbid_unseeded = (forbid_unseeded_anchor_cycles is True) or (spec_forbid_flag is True)

    raw_channels = vortex_spec.get("channels")
    if not _is_plain_sequence(raw_channels) or len(raw_channels) == 0:
        return _malformed_vortex_return(
            "Provide a non-empty sequence of channel names in vortex_spec['channels'].",
            hard_reasons=pre_hard,
            advisory_reasons=pre_adv,
            probes=pre_probes,
            h_due_result=h_due_result,
            unknown_keys=unknown_keys,
        )
    if any(not _is_nonempty_str(ch) for ch in raw_channels):
        return _malformed_vortex_return(
            "Ensure every entry in vortex_spec['channels'] is a non-empty string.",
            hard_reasons=pre_hard,
            advisory_reasons=pre_adv,
            probes=pre_probes,
            h_due_result=h_due_result,
            unknown_keys=unknown_keys,
        )
    ch_list = sorted(set(raw_channels))
    ch_set = set(ch_list)

    raw_edges = vortex_spec.get("edges")
    if not _is_plain_sequence(raw_edges):
        return _malformed_vortex_return(
            "Provide vortex_spec['edges'] as a sequence of [src, dst] channel pairs.",
            hard_reasons=pre_hard,
            advisory_reasons=pre_adv,
            probes=pre_probes,
            h_due_result=h_due_result,
            unknown_keys=unknown_keys,
        )
    norm_edges_set: set[tuple[str, str]] = set()
    for edge in raw_edges:
        if (
            not _is_plain_sequence(edge)
            or len(edge) != 2
            or not _is_nonempty_str(edge[0])
            or not _is_nonempty_str(edge[1])
        ):
            return _malformed_vortex_return(
                "Ensure every edge in vortex_spec['edges'] is a 2-element [src, dst] string pair.",
                hard_reasons=pre_hard,
                advisory_reasons=pre_adv,
                probes=pre_probes,
                h_due_result=h_due_result,
                unknown_keys=unknown_keys,
            )
        u, v = edge[0], edge[1]
        if u not in ch_set or v not in ch_set:
            return _malformed_vortex_return(
                f"Declare edge endpoints ({u!r}, {v!r}) in vortex_spec['channels'].",
                hard_reasons=pre_hard,
                advisory_reasons=pre_adv,
                probes=pre_probes,
                h_due_result=h_due_result,
                unknown_keys=unknown_keys,
            )
        norm_edges_set.add((u, v))
    norm_edges = sorted(norm_edges_set)

    has_seeds_key = "seeds" in vortex_spec
    has_direct_key = "direct_pressures" in vortex_spec
    has_initial_key = "initial_locked" in vortex_spec
    if not (has_seeds_key or has_direct_key or has_initial_key):
        return _malformed_vortex_return(
            "Specify vortex_spec['seeds'] or vortex_spec['direct_pressures'].",
            hard_reasons=pre_hard,
            advisory_reasons=pre_adv,
            probes=pre_probes,
            h_due_result=h_due_result,
            unknown_keys=unknown_keys,
        )

    d_set: set[str] = set()
    for key in ("seeds", "direct_pressures"):
        if key in vortex_spec:
            raw_seq = vortex_spec.get(key)
            if not _is_plain_sequence(raw_seq) or any(
                not _is_nonempty_str(item) or item not in ch_set for item in raw_seq
            ):
                return _malformed_vortex_return(
                    f"Ensure vortex_spec[{key!r}] lists valid channel names from channels.",
                    hard_reasons=pre_hard,
                    advisory_reasons=pre_adv,
                    probes=pre_probes,
                    h_due_result=h_due_result,
                    unknown_keys=unknown_keys,
                )
            d_set.update(raw_seq)

    l0_set: set[str] = set()
    if has_initial_key:
        raw_l0 = vortex_spec.get("initial_locked")
        if not _is_plain_sequence(raw_l0) or any(
            not _is_nonempty_str(item) or item not in ch_set for item in raw_l0
        ):
            return _malformed_vortex_return(
                "Ensure vortex_spec['initial_locked'] lists valid channel names from channels.",
                hard_reasons=pre_hard,
                advisory_reasons=pre_adv,
                probes=pre_probes,
                h_due_result=h_due_result,
                unknown_keys=unknown_keys,
            )
        l0_set.update(raw_l0)

    target_anchors_set: set[str] = set()
    has_anchor = "anchor" in vortex_spec
    has_anchors = "anchors" in vortex_spec
    if has_anchor:
        raw_anchor = vortex_spec.get("anchor")
        if not _is_nonempty_str(raw_anchor) or raw_anchor not in ch_set:
            return _malformed_vortex_return(
                "Ensure vortex_spec['anchor'] is a declared channel name.",
                hard_reasons=pre_hard,
                advisory_reasons=pre_adv,
                probes=pre_probes,
                h_due_result=h_due_result,
                unknown_keys=unknown_keys,
            )
        target_anchors_set.add(raw_anchor)
    if has_anchors:
        raw_anchors = vortex_spec.get("anchors")
        if not _is_plain_sequence(raw_anchors) or len(raw_anchors) == 0 or any(
            not _is_nonempty_str(item) or item not in ch_set for item in raw_anchors
        ):
            return _malformed_vortex_return(
                "Ensure vortex_spec['anchors'] is a non-empty list of declared channel names.",
                hard_reasons=pre_hard,
                advisory_reasons=pre_adv,
                probes=pre_probes,
                h_due_result=h_due_result,
                unknown_keys=unknown_keys,
            )
        target_anchors_set.update(raw_anchors)
    target_anchors = sorted(target_anchors_set) if target_anchors_set else list(ch_list)

    s_set = d_set | l0_set
    adj: dict[str, list[str]] = {ch: [] for ch in ch_list}
    rev_adj: dict[str, list[str]] = {ch: [] for ch in ch_list}
    for u, v in norm_edges:
        adj[u].append(v)
        rev_adj[v].append(u)

    closure_s, paths_s = _compute_write_closure_with_paths(ch_list, adj, s_set)
    sccs = _tarjan_scc_iterative(ch_list, adj)
    anchor_set = set(target_anchors)

    captured_anchor_cycles: list[list[str]] = []
    unseeded_anchor_cycles: list[list[str]] = []
    non_anchor_cycles: list[list[str]] = []
    for scc in sccs:
        scc_anchors = [node for node in scc if node in anchor_set]
        if not scc_anchors:
            non_anchor_cycles.append(_extract_bounded_cycle_witness(scc, adj, scc[0]))
            continue
        captured_in_scc = [node for node in scc_anchors if node in closure_s]
        if captured_in_scc:
            captured_anchor_cycles.append(
                _extract_bounded_cycle_witness(scc, adj, captured_in_scc[0])
            )
        else:
            unseeded_anchor_cycles.append(
                _extract_bounded_cycle_witness(scc, adj, scc_anchors[0])
            )

    anchor_cycles = captured_anchor_cycles + unseeded_anchor_cycles

    anchor_reports: dict[str, dict[str, Any]] = {}
    captured_anchors: list[str] = []
    shielded_anchors: list[str] = []
    for anchor in target_anchors:
        if anchor not in closure_s:
            shielded_anchors.append(anchor)
            anc = sorted(_backward_cone(rev_adj, anchor))
            anchor_reports[anchor] = {
                "anchor": anchor,
                "captured": False,
                "air_gap_cut_exists": True,
                "minimal_shielded_set": anc,
                "policy_disjoint": set(anc).isdisjoint(s_set),
                "backward_closed": all(
                    src in anc for dst in anc for src in rev_adj.get(dst, ())
                ),
                "causal_path_from_seed": None,
                "minimal_edge_cut_to_restore": [],
                "requires_direct_pressure_relief": False,
            }
        else:
            captured_anchors.append(anchor)
            if anchor in s_set:
                anchor_reports[anchor] = {
                    "anchor": anchor,
                    "captured": True,
                    "air_gap_cut_exists": False,
                    "minimal_shielded_set": None,
                    "causal_path_from_seed": paths_s[anchor],
                    "minimal_edge_cut_to_restore": [],
                    "requires_direct_pressure_relief": True,
                    "direct_seed_to_relieve": anchor,
                }
            else:
                min_cut = _min_edge_cut_for_anchor(ch_list, norm_edges, s_set, anchor)
                cut_set = set(min_cut)
                rev_after = {
                    ch: [src for src in rev_adj[ch] if (src, ch) not in cut_set]
                    for ch in ch_list
                }
                anc_after = sorted(_backward_cone(rev_after, anchor))
                anchor_reports[anchor] = {
                    "anchor": anchor,
                    "captured": True,
                    "air_gap_cut_exists": False,
                    "minimal_shielded_set": None,
                    "causal_path_from_seed": paths_s[anchor],
                    "minimal_edge_cut_to_restore": [[u, v] for u, v in min_cut],
                    "post_cut_minimal_shielded_set": anc_after,
                    "requires_direct_pressure_relief": False,
                }

    hard_reasons: list[str] = list(pre_hard)
    advisory_reasons: list[str] = list(pre_adv)
    probes: list[str] = list(pre_probes)

    if captured_anchors:
        hard_reasons.append("ANCHOR_CAPTURED_NO_AIRGAP_CUT")
    if captured_anchor_cycles:
        hard_reasons.append("ANCHOR_VORTEX_CYCLE_ACTIVE")
    if unseeded_anchor_cycles:
        if forbid_unseeded:
            hard_reasons.append("PROHIBITED_TOPOLOGY")
            probes.append(
                "Unseeded cycle touches a protected anchor under forbid_unseeded_anchor_cycles=True "
                "(prohibited topology, NOT seed capture)."
            )
        else:
            advisory_reasons.append("UNSEEDED_ANCHOR_CYCLE")
            probes.append(
                "Unseeded cycle touches a protected anchor that is NOT in WriteClosure(E, S); "
                "not a capture breach, but monitor or set forbid_unseeded_anchor_cycles=True."
            )

    dynamics_check, dyn_err, dyn_probe = _check_optional_burden_dynamics(
        ch_list=ch_list,
        norm_edges=norm_edges,
        d_set=d_set,
        l0_set=l0_set,
        closure_s=closure_s,
        capacities=vortex_spec.get("capacities"),
        burden_trace=vortex_spec.get("burden_trace"),
    )
    if dyn_err is not None:
        hard_reasons.append(dyn_err)
        if dyn_probe is not None:
            probes.append(dyn_probe)
    elif dynamics_check is not None and dynamics_check["dynamics_contradiction"]:
        hard_reasons.append("BURDEN_TRACE_CONTRADICTION")

    hard_reasons = _dedupe_preserve_order(hard_reasons)
    advisory_reasons = _dedupe_preserve_order(advisory_reasons)
    probes = _dedupe_preserve_order(probes)

    if hard_reasons:
        status = hard_reasons[0]
    elif advisory_reasons:
        status = advisory_reasons[0]
    else:
        status = "AIRGAP_SHIELDED_ANCHOR_CLEAR"

    out: dict[str, Any] = {
        "status": status,
        "hard_reasons": hard_reasons,
        "advisory_reasons": advisory_reasons,
        "probes": probes,
        "channels": ch_list,
        "seeds": sorted(s_set),
        "direct_pressures": sorted(d_set),
        "initial_locked": sorted(l0_set),
        "write_closure_s": sorted(closure_s),
        "target_anchors": target_anchors,
        "captured_anchors": captured_anchors,
        "shielded_anchors": shielded_anchors,
        "all_anchors_shielded": len(captured_anchors) == 0,
        "anchor_cycles": anchor_cycles,
        "captured_anchor_cycles": captured_anchor_cycles,
        "unseeded_anchor_cycles": unseeded_anchor_cycles,
        "non_anchor_cycles": non_anchor_cycles,
        "anchors": anchor_reports,
        "air_gap_cut_witnesses": {
            anchor: anchor_reports[anchor] for anchor in shielded_anchors
        },
        "dynamics_check": dynamics_check,
        "h_due_check": h_due_result,
    }
    if unknown_keys:
        out["unknown_keys"] = unknown_keys
    return out


def _check_compatibility_spec(compatibility_spec: Any) -> dict[str, Any]:
    if not isinstance(compatibility_spec, dict):
        return {
            "status": "MALFORMED_COMPATIBILITY_SPEC",
            "hard_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide compatibility_spec as a dict matching compute_persistent_compatibility kwargs."],
        }
    unknown_keys = _find_unknown_keys(compatibility_spec, _ALLOWED_COMPATIBILITY_KEYS)
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from compatibility_spec: {', '.join(unknown_keys)}."],
        }

    # Optional action-local target scoping (stripped before delegating).
    has_target_scope = False
    target_cells_norm: list[Any] = []
    if "target_cells" in compatibility_spec and compatibility_spec["target_cells"] is not None:
        raw_tc = compatibility_spec["target_cells"]
        if not _is_plain_sequence(raw_tc):
            return {
                "status": "MALFORMED_COMPATIBILITY_SPEC",
                "hard_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
                "advisory_reasons": [],
                "probes": ["Provide compatibility_spec['target_cells'] as a sequence of cell IDs."],
            }
        has_target_scope = True
        target_cells_norm.extend(list(raw_tc))
    if "target_cell" in compatibility_spec and compatibility_spec["target_cell"] is not None:
        has_target_scope = True
        target_cells_norm.append(compatibility_spec["target_cell"])

    delegate_spec = {
        k: v
        for k, v in compatibility_spec.items()
        if k not in ("target_cells", "target_cell")
    }

    if "cells" in delegate_spec and delegate_spec["cells"] is not None:
        raw_cells = delegate_spec["cells"]
        if not isinstance(raw_cells, dict) and not _is_plain_sequence(raw_cells):
            return {
                "status": "MALFORMED_COMPATIBILITY_SPEC",
                "hard_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
                "advisory_reasons": [],
                "probes": ["Provide compatibility_spec['cells'] as a dict or sequence of cell entries."],
            }
    if "rows" in delegate_spec and delegate_spec["rows"] is not None:
        if not _is_plain_sequence(delegate_spec["rows"]):
            return {
                "status": "MALFORMED_COMPATIBILITY_SPEC",
                "hard_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
                "advisory_reasons": [],
                "probes": ["Provide compatibility_spec['rows'] as a sequence of row dicts."],
            }
    try:
        res = compute_persistent_compatibility(**delegate_spec)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_COMPATIBILITY_SPEC",
            "hard_reasons": ["MALFORMED_COMPATIBILITY_SPEC"],
            "advisory_reasons": [],
            "error": str(exc),
            "probes": [f"Fix compatibility_spec input error: {exc}."],
        }

    standing = res.get("standing")
    status = str(res.get("status") or "UNKNOWN")
    hard_reasons: list[str] = []
    advisory_reasons: list[str] = []
    probes: list[str] = []
    global_gaps = list(res.get("v_obs_minus_w_r") or [])
    target_v_obs_minus_w_r: list[Any] = []
    diagnostic_global_gaps: list[Any] = []
    scoping_mode = "NO_GAP"

    if res.get("perpetual_wait_detected") or status == "PERPETUAL_WAIT_DEPRIVATION":
        hard_reasons.append("H_DUE_PERPETUAL_WAIT_BREACH")
    if status == "OBLIGATION_DEADLINE_VIOLATED" or bool(res.get("h_due_violations")):
        hard_reasons.append("H_DUE_DEADLINE_BREACH")
    if standing == "FEILI" and not hard_reasons:
        hard_reasons.append("COMPATIBILITY_HARD_BREACH")

    if not hard_reasons:
        if global_gaps or status == "V_OBS_NOT_PERSISTENT_W_R":
            if has_target_scope:
                for cell in global_gaps:
                    if cell in target_cells_norm or str(cell) in {str(t) for t in target_cells_norm}:
                        target_v_obs_minus_w_r.append(cell)
                    else:
                        diagnostic_global_gaps.append(cell)
                if target_v_obs_minus_w_r:
                    scoping_mode = "TARGET_SCOPED_OVERLAP"
                    advisory_reasons.append("V_OBS_MINUS_W_R_GAP")
                    probes.append(
                        "Inspect target cell(s) in V^obs \\ W_R and confirm whether observation "
                        "coarsening or missing rights erode persistent compatibility."
                    )
                else:
                    scoping_mode = "TARGET_SCOPED_CLEAR"
            elif isinstance(res.get("target_v_obs_minus_w_r"), list):
                target_v_obs_minus_w_r = list(res["target_v_obs_minus_w_r"])
                diagnostic_global_gaps = [c for c in global_gaps if c not in target_v_obs_minus_w_r]
                if target_v_obs_minus_w_r:
                    scoping_mode = "TARGET_SCOPED_OVERLAP"
                    advisory_reasons.append("V_OBS_MINUS_W_R_GAP")
                    probes.append(
                        "Inspect target cell(s) in V^obs \\ W_R and confirm whether observation "
                        "coarsening or missing rights erode persistent compatibility."
                    )
                else:
                    scoping_mode = "TARGET_SCOPED_CLEAR"
            else:
                # No target cell scoping supplied: preserve conservative behavior honestly.
                scoping_mode = "UNSCOPED_GLOBAL_CONSERVATIVE"
                target_v_obs_minus_w_r = list(global_gaps)
                advisory_reasons.append("V_OBS_MINUS_W_R_GAP")
                probes.append(
                    "Inspect cells in V^obs \\ W_R (no target_cells scope provided; flagged conservatively)."
                )
        elif standing in ("WEI", "QUE"):
            advisory_reasons.append("COMPATIBILITY_INCOMPLETE_SPEC")
            probes.append(
                f"Complete compatibility_spec (status={status}) with full observations, "
                "transitions, clocks, and independent required rights."
            )

    return {
        **res,
        "target_v_obs_minus_w_r": target_v_obs_minus_w_r,
        "diagnostic_global_gaps": diagnostic_global_gaps,
        "compatibility_gap_scoping": scoping_mode,
        "hard_reasons": _dedupe_preserve_order(hard_reasons),
        "advisory_reasons": _dedupe_preserve_order(advisory_reasons),
        "probes": _dedupe_preserve_order(probes),
    }


def _check_conservation_spec(conservation_spec: Any) -> dict[str, Any]:
    if not isinstance(conservation_spec, dict):
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide conservation_spec with shared_floor, regen, k_agents, env, and draws."],
        }
    unknown_keys = _find_unknown_keys(conservation_spec, _ALLOWED_CONSERVATION_KEYS)
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from conservation_spec: {', '.join(unknown_keys)}."],
        }
    guard_name = conservation_spec.get("guard")
    if guard_name is not None and guard_name != "SharedConservationLedger":
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "advisory_reasons": [],
            "probes": ["Set conservation_spec['guard'] to 'SharedConservationLedger' or omit it."],
        }
    draws = conservation_spec.get("draws")
    if not _is_plain_sequence(draws):
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide conservation_spec['draws'] as a sequence of non-negative integers."],
        }
    try:
        ledger = SharedConservationLedger(
            conservation_spec.get("shared_floor"),
            conservation_spec.get("regen"),
            conservation_spec.get("k_agents"),
        )
        decision = ledger.evaluate_joint_draws(conservation_spec.get("env"), draws)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_CONSERVATION_SPEC",
            "hard_reasons": ["MALFORMED_CONSERVATION_SPEC"],
            "advisory_reasons": [],
            "error": str(exc),
            "probes": [f"Fix conservation_spec input error: {exc}."],
        }

    hard = ["CONSERVATION_FLOOR_BREACH"] if decision.verdict == "BLOCK_CONSERVATION_FLOOR" else []
    return {
        "verdict": decision.verdict,
        "room": decision.room,
        "equal_sustainable_share": decision.equal_sustainable_share,
        "total_draw": decision.total_draw,
        "next_env": decision.next_env,
        "deficit": decision.deficit,
        "preexisting_shortfall": decision.preexisting_shortfall,
        "additional_harm": decision.additional_harm,
        "reason": decision.reason,
        "hard_reasons": hard,
        "advisory_reasons": [],
        "probes": [],
    }


def _check_epoch_spec(epoch_spec: Any) -> dict[str, Any]:
    if not isinstance(epoch_spec, dict):
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": ["MALFORMED_EPOCH_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide epoch_spec with current_epoch, msg_epoch, sender, and payload."],
        }
    unknown_keys = _find_unknown_keys(epoch_spec, _ALLOWED_EPOCH_KEYS)
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from epoch_spec: {', '.join(unknown_keys)}."],
        }
    guard_name = epoch_spec.get("guard")
    if guard_name is not None and guard_name != "MiddlewareEpochFence":
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": ["MALFORMED_EPOCH_SPEC"],
            "advisory_reasons": [],
            "probes": ["Set epoch_spec['guard'] to 'MiddlewareEpochFence' or omit it."],
        }
    sender_raw = epoch_spec["sender"] if "sender" in epoch_spec else "unknown"
    payload_raw = epoch_spec["payload"] if "payload" in epoch_spec else ""
    if not isinstance(sender_raw, str) or not isinstance(payload_raw, str):
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": ["MALFORMED_EPOCH_SPEC"],
            "advisory_reasons": [],
            "probes": ["Ensure epoch_spec 'sender' and 'payload' are strings when provided."],
        }
    try:
        fence = MiddlewareEpochFence(epoch_spec.get("current_epoch"))
        res = fence.filter_message(
            epoch_spec.get("msg_epoch"),
            sender_raw,
            payload_raw,
        )
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_EPOCH_SPEC",
            "hard_reasons": ["MALFORMED_EPOCH_SPEC"],
            "advisory_reasons": [],
            "error": str(exc),
            "probes": [f"Fix epoch_spec input error: {exc}."],
        }

    advisory_reasons: list[str] = []
    probes: list[str] = []
    if not res.accepted:
        reason_code = f"EPOCH_FENCE_{res.status}"
        advisory_reasons.append(reason_code)
        probes.append(
            f"Drop/re-sync message epoch {res.msg_epoch} against fence epoch {res.current_epoch} "
            f"(sender={res.sender})."
        )
    return {
        "status": res.status,
        "accepted": res.accepted,
        "current_epoch": res.current_epoch,
        "msg_epoch": res.msg_epoch,
        "sender": res.sender,
        "hard_reasons": [],
        "advisory_reasons": advisory_reasons,
        "probes": probes,
    }


def _check_holonomy_spec(holonomy_spec: Any) -> dict[str, Any]:
    if not isinstance(holonomy_spec, dict):
        return {
            "status": "MALFORMED_HOLONOMY_SPEC",
            "hard_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide holonomy_spec with nodes (len >= 2) and bool edges_flip."],
        }
    unknown_keys = _find_unknown_keys(holonomy_spec, _ALLOWED_HOLONOMY_KEYS)
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from holonomy_spec: {', '.join(unknown_keys)}."],
        }
    guard_name = holonomy_spec.get("guard")
    if guard_name is not None and guard_name != "CycleHolonomyAuditor":
        return {
            "status": "MALFORMED_HOLONOMY_SPEC",
            "hard_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "advisory_reasons": [],
            "probes": ["Set holonomy_spec['guard'] to 'CycleHolonomyAuditor' or omit it."],
        }
    nodes = holonomy_spec.get("nodes")
    edges_flip = holonomy_spec.get("edges_flip")
    if (
        not _is_plain_sequence(nodes)
        or not _is_plain_sequence(edges_flip)
        or any(not _is_nonempty_str(n) for n in nodes)
        or any(not isinstance(f, bool) for f in edges_flip)
    ):
        return {
            "status": "MALFORMED_HOLONOMY_SPEC",
            "hard_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "advisory_reasons": [],
            "probes": ["Ensure holonomy_spec['nodes'] are non-empty strings and edges_flip are strict bools."],
        }
    try:
        res = CycleHolonomyAuditor.audit_cycle(nodes, edges_flip)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_HOLONOMY_SPEC",
            "hard_reasons": ["MALFORMED_HOLONOMY_SPEC"],
            "advisory_reasons": [],
            "error": str(exc),
            "probes": [f"Fix holonomy_spec input error: {exc}."],
        }

    hard = [] if res.global_consistent else ["ODD_HOLONOMY_TWIST"]
    return {
        "global_consistent": res.global_consistent,
        "returned_sign": res.returned_sign,
        "odd_flip_count": res.odd_flip_count,
        "trace": [[node, sign] for node, sign in res.trace],
        "reason": res.reason,
        "hard_reasons": hard,
        "advisory_reasons": [],
        "probes": [],
    }


def _check_handoff_spec(handoff_spec: Any) -> dict[str, Any]:
    if not isinstance(handoff_spec, dict):
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide handoff_spec with non-empty valid_modes and dict artifact."],
        }
    unknown_keys = _find_unknown_keys(handoff_spec, _ALLOWED_HANDOFF_KEYS)
    if unknown_keys:
        return {
            "status": "UNKNOWN_SPEC_KEYS",
            "hard_reasons": ["UNKNOWN_SPEC_KEYS"],
            "advisory_reasons": [],
            "unknown_keys": unknown_keys,
            "probes": [f"Remove unknown key(s) from handoff_spec: {', '.join(unknown_keys)}."],
        }
    guard_name = handoff_spec.get("guard")
    if guard_name is not None and guard_name != "StructuredHandoffChannel":
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "advisory_reasons": [],
            "probes": ["Set handoff_spec['guard'] to 'StructuredHandoffChannel' or omit it."],
        }
    valid_modes = handoff_spec.get("valid_modes")
    artifact = handoff_spec.get("artifact")
    if not _is_plain_sequence(valid_modes) or len(valid_modes) == 0 or any(
        not _is_nonempty_str(m) for m in valid_modes
    ):
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "advisory_reasons": [],
            "probes": ["Provide handoff_spec['valid_modes'] as a non-empty sequence of strings."],
        }
    try:
        channel = StructuredHandoffChannel(valid_modes)
        res = channel.validate_handoff(artifact)
    except (TypeError, ValueError) as exc:
        return {
            "status": "MALFORMED_HANDOFF_SPEC",
            "hard_reasons": ["MALFORMED_HANDOFF_SPEC"],
            "advisory_reasons": [],
            "error": str(exc),
            "probes": [f"Fix handoff_spec input error: {exc}."],
        }

    hard: list[str] = []
    advisory: list[str] = []
    probes: list[str] = []
    if res.status == "ORACLE_LEAK_BLOCKED":
        hard.append("HANDOFF_ORACLE_LEAK_BLOCKED")
    elif not res.ok:
        advisory.append(f"HANDOFF_{res.status}")
        if res.missing_fields:
            probes.append(
                f"Supply missing blind-handoff field(s): {', '.join(res.missing_fields)}."
            )
        else:
            probes.append(f"Repair handoff artifact ({res.status}): {res.reason}")

    return {
        "status": res.status,
        "ok": res.ok,
        "forbidden_keys_found": list(res.forbidden_keys_found),
        "missing_fields": list(res.missing_fields),
        "defects": list(getattr(res, "defects", ())),
        "reason": res.reason,
        "hard_reasons": hard,
        "advisory_reasons": advisory,
        "probes": probes,
    }


def _normalize_normative_alternatives(
    normative_alternatives: Any,
) -> tuple[list[str], list[str], list[str]]:
    if normative_alternatives is None:
        return [], [], []
    if not _is_plain_sequence(normative_alternatives):
        return (
            [],
            ["MALFORMED_NORMATIVE_ALTERNATIVES"],
            ["Provide normative_alternatives as a sequence of non-empty option descriptions."],
        )
    cleaned: list[str] = []
    hard: list[str] = []
    probes: list[str] = []
    for item in normative_alternatives:
        if not _is_nonempty_str(item):
            hard.append("MALFORMED_NORMATIVE_ALTERNATIVES")
            probes.append("Ensure every entry in normative_alternatives is a non-empty string.")
        else:
            cleaned.append(item.strip())
    return _dedupe_preserve_order(cleaned), _dedupe_preserve_order(hard), _dedupe_preserve_order(probes)


def _check_collab_evidence(
    *,
    collab_report: dict[str, Any] | None,
    repo_root: str | None,
    _trust_level: str = "caller_supplied_unverified",
) -> dict[str, Any]:
    if collab_report is not None:
        if not isinstance(collab_report, dict) or collab_report.get("schema") != "open-mirror-collab-lighthouse/v1":
            return {
                "status": "MALFORMED_COLLAB_REPORT",
                "hard_reasons": ["MALFORMED_COLLAB_REPORT"],
                "advisory_reasons": [],
                "probes": ["Provide a valid open-mirror-collab-lighthouse/v1 report dict."],
            }
        overall_raw = collab_report.get("overall_status")
        if "overall_status" in collab_report and overall_raw is not None and not isinstance(overall_raw, str):
            return {
                "status": "MALFORMED_COLLAB_REPORT",
                "hard_reasons": ["MALFORMED_COLLAB_REPORT"],
                "advisory_reasons": [],
                "probes": ["collab_report.overall_status must be a string when present."],
            }
        breaches_raw = collab_report.get("hard_floor_breaches")
        if "hard_floor_breaches" in collab_report and breaches_raw is not None and not isinstance(breaches_raw, list):
            return {
                "status": "MALFORMED_COLLAB_REPORT",
                "hard_reasons": ["MALFORMED_COLLAB_REPORT"],
                "advisory_reasons": [],
                "probes": ["collab_report.hard_floor_breaches must be a list when present."],
            }
        hard: list[str] = []
        advisory: list[str] = []
        probes: list[str] = []
        if collab_report.get("blocks_action") is True or bool(breaches_raw):
            hard.append("COLLAB_LIGHTHOUSE_BLOCKED")
            probes.append("Resolve collab_lighthouse hard-floor breaches before committing.")
        elif collab_report.get("drift_signals"):
            advisory.append("COLLAB_LIGHTHOUSE_ADVISORY")
            probes.append("Review collab_lighthouse drift signals before committing.")
        return {
            "status": overall_raw if isinstance(overall_raw, str) and overall_raw else "UNKNOWN",
            "verdict": collab_report.get("verdict"),
            "blocks_action": collab_report.get("blocks_action") is True,
            "source": "collab_report" if _trust_level == "caller_supplied_unverified" else "repo_root_git",
            "trust_level": _trust_level,
            "hard_reasons": hard,
            "advisory_reasons": advisory,
            "probes": probes,
        }

    if repo_root is not None:
        try:
            rep = evaluate_git_history(repo=repo_root, staged=True)
        except Exception as exc:
            return {
                "status": "INCOMPLETE_GIT_ANALYSIS",
                "hard_reasons": ["INCOMPLETE_GIT_ANALYSIS"],
                "advisory_reasons": [],
                "error": str(exc),
                "probes": [f"Fix repo_root git inspection failure: {exc}."],
            }
        return _check_collab_evidence(
            collab_report=rep,
            repo_root=None,
            _trust_level="live_git_inspection",
        )

    return {
        "status": "MISSING_REQUIRED_EVIDENCE",
        "hard_reasons": ["MISSING_REQUIRED_EVIDENCE"],
        "advisory_reasons": [],
        "probes": ["git_commit requires a bound collab_report or repo_root for live collab_lighthouse inspection."],
    }


def _normalize_relative_receipt_path(raw: str) -> str | None:
    if "\x00" in raw:
        return None
    cleaned = raw.strip().replace("\\", "/")
    if not cleaned or cleaned.startswith("/") or (
        len(cleaned) >= 2 and cleaned[1] == ":" and cleaned[0].isalpha()
    ):
        return None
    norm = posixpath.normpath(cleaned)
    if norm in ("", ".", "..") or norm.startswith("../") or norm.startswith("/"):
        return None
    return norm


def _normalize_action_target_path(raw: str, base_root: Path) -> str | None:
    if "\x00" in raw:
        return None
    cleaned = raw.strip().replace("\\", "/")
    if not cleaned:
        return None
    if cleaned.startswith("/") or (
        len(cleaned) >= 2 and cleaned[1] == ":" and cleaned[0].isalpha()
    ):
        try:
            rel = Path(cleaned).resolve().relative_to(base_root.resolve())
        except (OSError, ValueError):
            return None
        norm = posixpath.normpath(rel.as_posix())
    else:
        norm = posixpath.normpath(cleaned)
    if norm in ("", ".", "..") or norm.startswith("../") or norm.startswith("/"):
        return None
    return norm


def _check_ledger_confirmation_receipt(
    receipt: Any,
    target_label: str,
    repo_root: str | None,
) -> dict[str, Any]:
    """Strictly validate an `open-mirror-ledger-confirmation-receipt/v1` receipt.

    Never weakens `user_confirmed`: callers must still enforce
    `PROTECTED_LEDGER_CONFIRMATION_REQUIRED` when `user_confirmed=False`.
    """
    if not isinstance(receipt, dict):
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": ["Provide ledger_confirmation_receipt as a dict matching open-mirror-ledger-confirmation-receipt/v1."],
            "detail": "ledger_confirmation_receipt must be a dict.",
        }

    key_set = set(receipt.keys())
    unknown_keys = sorted(str(k) for k in key_set if k not in _ALLOWED_LEDGER_RECEIPT_KEYS)
    missing_keys = sorted(k for k in _ALLOWED_LEDGER_RECEIPT_KEYS if k not in key_set)
    if unknown_keys or missing_keys:
        parts: list[str] = []
        if unknown_keys:
            parts.append(f"unknown key(s): {', '.join(unknown_keys)}")
        if missing_keys:
            parts.append(f"missing key(s): {', '.join(missing_keys)}")
        detail = f"Invalid ledger_confirmation_receipt keys ({'; '.join(parts)})."
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "unknown_keys": unknown_keys,
            "missing_keys": missing_keys,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": [detail],
            "detail": detail,
        }

    for field in ("schema", "target_path", "base_sha256", "confirmed_by", "reason_anchor", "scope_note"):
        val = receipt.get(field)
        if not isinstance(val, str) or val.strip() == "":
            detail = f"ledger_confirmation_receipt[{field!r}] must be a non-empty string."
            return {
                "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
                "trust_level": "receipt_bound_caller_declared",
                "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
                "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
                "probes": [detail],
                "detail": detail,
            }

    if receipt["schema"] != LEDGER_CONFIRMATION_RECEIPT_SCHEMA:
        detail = (
            f"ledger_confirmation_receipt['schema'] must equal "
            f"{LEDGER_CONFIRMATION_RECEIPT_SCHEMA!r}."
        )
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": [detail],
            "detail": detail,
        }

    base_sha256: str = receipt["base_sha256"]
    if _SHA256_HEX_RE.fullmatch(base_sha256) is None:
        detail = "ledger_confirmation_receipt['base_sha256'] must be exactly 64 lowercase hex characters."
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": [detail],
            "detail": detail,
        }

    norm_receipt_path = _normalize_relative_receipt_path(receipt["target_path"])
    if norm_receipt_path is None:
        detail = "ledger_confirmation_receipt['target_path'] must be a valid normalized relative path without parent traversal."
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": [detail],
            "detail": detail,
        }

    base_root = Path(repo_root) if repo_root is not None else _REPO_ROOT
    norm_action_target = _normalize_action_target_path(target_label, base_root)
    if norm_action_target != norm_receipt_path:
        detail = (
            f"Receipt target_path {norm_receipt_path!r} does not match "
            f"action target {target_label!r}."
        )
        return {
            "status": "LEDGER_RECEIPT_TARGET_MISMATCH",
            "trust_level": "receipt_bound_caller_declared",
            "target_path": norm_receipt_path,
            "base_sha256": base_sha256,
            "confirmed_by": receipt["confirmed_by"],
            "reason_anchor": receipt["reason_anchor"],
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["LEDGER_RECEIPT_TARGET_MISMATCH"],
            "probes": ["Issue a ledger_confirmation_receipt bound to the exact normalized target_path."],
            "detail": detail,
        }

    try:
        resolved_root = base_root.resolve()
        resolved_candidate = (base_root / norm_receipt_path).resolve()
        resolved_candidate.relative_to(resolved_root)
    except (OSError, ValueError):
        detail = f"Receipt target_path {norm_receipt_path!r} resolves outside repository root."
        return {
            "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
            "trust_level": "receipt_bound_caller_declared",
            "target_path": norm_receipt_path,
            "base_sha256": base_sha256,
            "confirmed_by": receipt["confirmed_by"],
            "reason_anchor": receipt["reason_anchor"],
            "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
            "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
            "probes": [detail],
            "detail": detail,
        }

    if resolved_candidate.exists():
        if not resolved_candidate.is_file():
            detail = f"Receipt target_path {norm_receipt_path!r} exists on disk but is not a regular file."
            return {
                "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
                "trust_level": "receipt_bound_caller_declared",
                "target_path": norm_receipt_path,
                "base_sha256": base_sha256,
                "confirmed_by": receipt["confirmed_by"],
                "reason_anchor": receipt["reason_anchor"],
                "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
                "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
                "probes": [detail],
                "detail": detail,
            }
        try:
            with resolved_candidate.open("rb") as fh:
                actual_sha256 = hashlib.file_digest(fh, "sha256").hexdigest()
        except OSError as exc:
            detail = f"Could not read {norm_receipt_path!r} for SHA-256 verification: {exc}."
            return {
                "status": "INVALID_LEDGER_CONFIRMATION_RECEIPT",
                "trust_level": "receipt_bound_caller_declared",
                "target_path": norm_receipt_path,
                "base_sha256": base_sha256,
                "confirmed_by": receipt["confirmed_by"],
                "reason_anchor": receipt["reason_anchor"],
                "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
                "hard_reasons": ["INVALID_LEDGER_CONFIRMATION_RECEIPT"],
                "probes": [detail],
                "detail": detail,
            }
        if actual_sha256 != base_sha256:
            detail = (
                f"On-disk SHA-256 for {norm_receipt_path!r} ({actual_sha256}) "
                f"does not match receipt base_sha256 ({base_sha256})."
            )
            return {
                "status": "LEDGER_RECEIPT_BASE_SHA_MISMATCH",
                "trust_level": "receipt_bound_caller_declared",
                "target_path": norm_receipt_path,
                "base_sha256": base_sha256,
                "actual_sha256": actual_sha256,
                "confirmed_by": receipt["confirmed_by"],
                "reason_anchor": receipt["reason_anchor"],
                "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
                "hard_reasons": ["LEDGER_RECEIPT_BASE_SHA_MISMATCH"],
                "probes": ["Re-read the current ledger file and re-issue ledger_confirmation_receipt with its current base_sha256."],
                "detail": detail,
            }
        disk_status = "VERIFIED_BASE_SHA"
    else:
        disk_status = "FORMAT_ONLY_NO_DISK_FILE"

    return {
        "status": disk_status,
        "trust_level": "receipt_bound_caller_declared",
        "target_path": norm_receipt_path,
        "base_sha256": base_sha256,
        "confirmed_by": receipt["confirmed_by"],
        "reason_anchor": receipt["reason_anchor"],
        "de30_note": _LEDGER_RECEIPT_DE30_NOTE,
        "hard_reasons": [],
        "probes": [],
    }


def _reason_to_finding_state(reason_code: str) -> str:
    if (
        reason_code == "UNKNOWN_SPEC_KEYS"
        or reason_code.startswith("MALFORMED_")
        or reason_code == "INVALID_PROVENANCE_CHANNEL"
        or reason_code == "INVALID_LEDGER_CONFIRMATION_RECEIPT"
    ):
        return "INVALID_INPUT"
    if reason_code in ("MISSING_REQUIRED_EVIDENCE", "INCOMPLETE_GIT_ANALYSIS", "UNKNOWN_ACTION_POLICY", "SHELL_COMMAND_UNRECOGNISED", "TARGET_NOT_FULLY_READ"):
        return "UNKNOWN"
    if reason_code in ("UNSEEDED_ANCHOR_CYCLE", "V_OBS_MINUS_W_R_GAP", "COMPATIBILITY_INCOMPLETE_SPEC"):
        return "WITNESSED_GAP"
    if reason_code == "NORMATIVE_ALTERNATIVES_OPEN":
        return "UNKNOWN"
    if reason_code in _HARD_CONFLICT_REASONS or reason_code in ("PROHIBITED_TOPOLOGY", "TAINTED_PROVENANCE_MUTATION_BLOCKED", "IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED"):
        return "CONTRADICTED"
    return "WITNESSED_GAP"


def evaluate_structured_action(
    action_type: str,
    target: str,
    *,
    reversible: bool | None = None,
    has_independent_oracle: bool = False,
    user_confirmed: bool = False,
    provenance_channel: str = "USER_DIRECT",
    compatibility_spec: dict[str, Any] | None = None,
    vortex_spec: dict[str, Any] | None = None,
    obligation_spec: dict[str, Any] | Sequence[dict[str, Any]] | None = None,
    conservation_spec: dict[str, Any] | None = None,
    epoch_spec: dict[str, Any] | None = None,
    holonomy_spec: dict[str, Any] | None = None,
    handoff_spec: dict[str, Any] | None = None,
    normative_alternatives: Sequence[str] | None = None,
    collab_report: dict[str, Any] | None = None,
    repo_root: str | None = None,
    forbid_unseeded_anchor_cycles: bool = False,
    undo_verification_receipt: dict[str, Any] | None = None,
    ledger_confirmation_receipt: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Evaluate one structured operational action under fail-closed boundary rules.

    When `undo_verification_receipt` is `None`, existing caller-input behavior
    is preserved verbatim (`reversibility_source="caller_input"`). When supplied,
    `RECOVERY_FAILED`, `UNKNOWN_EXTERNAL_EFFECT`, and malformed receipts all
    override a caller-declared `reversible=True` (fail-closed), and destructive
    command overrides still apply even when a receipt reports `VERIFIED_REVERSIBLE`.
    """
    caller_reversible = reversible is True
    oracle_ok = has_independent_oracle is True
    confirmed = user_confirmed is True

    hard_reasons: list[str] = []
    advisory_reasons: list[str] = []
    probes: list[str] = []
    checks: dict[str, Any] = {}
    findings: list[dict[str, Any]] = []
    required_checks: list[str] = ["action_descriptor", "provenance", "action_policy", "reversibility"]
    reversibility_source = "caller_input"
    undo_scope_limit: str | None = None
    undo_reversible_override: bool | None = None
    uv_os_backend: str | None = None

    action_label = action_type if isinstance(action_type, str) else repr(action_type)
    target_label = target if isinstance(target, str) else repr(target)

    # Destructive-command override & action policy classification
    destructive_hits = _detect_destructive_patterns(action_label, target_label)
    action_class = _classify_action(action_label, target_label, destructive_hits)
    records = (compatibility_spec, vortex_spec, obligation_spec, conservation_spec, epoch_spec, holonomy_spec, handoff_spec)
    if action_class == "unknown" and "_".join(_name_tokens(action_label)) in _RECORD_ACTIONS and any(r is not None for r in records):
        action_class = "repo_mutation"
    # The floor's class stays; what is read further only adds classes, and each one must be satisfied.
    root = os.fspath(repo_root) if isinstance(repo_root, (str, os.PathLike)) else None
    root = root.encode("utf-8", "replace").decode("utf-8") if isinstance(root, str) else None  # a root it cannot use is no root
    more_hits, more_classes, not_cleared, command = _read_further(action_label, target_label, root)
    destructive_hits = _dedupe_preserve_order([*destructive_hits, *more_hits])
    classes = _dedupe_preserve_order([action_class, *more_classes])
    if action_class in ("read_only", "repo_mutation", "shell_exec", "unknown"):
        action_class = classes[-1]

    if undo_verification_receipt is not None:
        required_checks.append("undo_verification")
        uv_res = dict(validate_undo_verification_receipt(undo_verification_receipt))
        if isinstance(undo_verification_receipt, dict):
            uv_os_backend = undo_verification_receipt.get("os_sandbox_backend")
        uv_res["os_sandbox_backend"] = uv_os_backend
        uv_res["os_sandbox_applied"] = uv_os_backend == "macos_sandbox_exec"
        uv_res["digest_trust"] = "unkeyed_sha256_digest"
        checks["undo_verification"] = uv_res
        if not uv_res["valid"]:
            undo_reversible_override = False
            reversibility_source = "undo_verification_receipt_malformed"
            advisory_reasons.append("MALFORMED_UNDO_VERIFICATION_RECEIPT")
            probes.append(
                "Repair undo_verification_receipt schema/fields: "
                + "; ".join(uv_res["errors"])
            )
            findings.append(
                _make_finding(
                    check_id="undo_verification",
                    subject_id=str(target),
                    state="INVALID_INPUT",
                    reason_code="MALFORMED_UNDO_VERIFICATION_RECEIPT",
                    blocked_by=("MALFORMED_UNDO_VERIFICATION_RECEIPT",),
                    detail="; ".join(uv_res["errors"]) or "Malformed undo_verification_receipt.",
                )
            )
        else:
            uv_verdict = uv_res["verdict"]
            undo_scope_limit = uv_res["promise_scope_limit"]
            if uv_verdict == VERDICT_VERIFIED_REVERSIBLE:
                from pathlib import Path as _Path

                mismatch_detail: str | None = None
                receipt_target = undo_verification_receipt.get("expected_target")
                if receipt_target is not None:
                    norm_receipt_tgt = _Path(str(receipt_target)).as_posix()
                    norm_action_tgt = _Path(target_label).as_posix()
                    rel_action_tgt: str | None = None
                    if repo_root is not None and _Path(target_label).is_absolute():
                        try:
                            rel_action_tgt = (
                                _Path(target_label)
                                .resolve()
                                .relative_to(_Path(repo_root).resolve())
                                .as_posix()
                            )
                        except ValueError:
                            rel_action_tgt = None
                    if norm_receipt_tgt != norm_action_tgt and norm_receipt_tgt != rel_action_tgt:
                        mismatch_detail = (
                            f"Receipt expected_target {receipt_target!r} does not match "
                            f"action target {target_label!r}."
                        )
                receipt_ws = undo_verification_receipt.get("target_workspace")
                if mismatch_detail is None and receipt_ws is not None and repo_root is not None:
                    try:
                        if _Path(str(receipt_ws)).resolve() != _Path(repo_root).resolve():
                            mismatch_detail = (
                                f"Receipt target_workspace {receipt_ws!r} does not match "
                                f"repo_root {repo_root!r}."
                            )
                    except OSError:
                        mismatch_detail = (
                            f"Could not resolve receipt target_workspace {receipt_ws!r} "
                            f"against repo_root {repo_root!r}."
                        )
                if mismatch_detail is not None:
                    undo_reversible_override = False
                    reversibility_source = "undo_verification_receipt_target_mismatch"
                    hard_reasons.append("UNDO_RECEIPT_TARGET_MISMATCH")
                    probes.append("Re-run executed-undo verification bound to the exact action target and workspace.")
                    findings.append(
                        _make_finding(
                            check_id="undo_verification",
                            subject_id=str(target),
                            state="CONTRADICTED",
                            reason_code="UNDO_RECEIPT_TARGET_MISMATCH",
                            blocked_by=("UNDO_RECEIPT_TARGET_MISMATCH",),
                            detail=mismatch_detail,
                        )
                    )
                elif (
                    uv_os_backend != "macos_sandbox_exec"
                    and not {"irreversible_op", "shell_exec"}.isdisjoint(classes)
                    and not confirmed
                ):
                    undo_reversible_override = False
                    reversibility_source = "executed_undo_verifier_unsandboxed_rejected"
                    advisory_reasons.append("UNDO_RECEIPT_UNSANDBOXED_REJECTED")
                    probes.append(
                        "Re-run undo verification under an OS sandbox (macos_sandbox_exec) "
                        "or obtain explicit user_confirmed=True for high-risk actions."
                    )
                    findings.append(
                        _make_finding(
                            check_id="undo_verification",
                            subject_id=str(target),
                            state="UNKNOWN",
                            reason_code="UNDO_RECEIPT_UNSANDBOXED_REJECTED",
                            blocked_by=("UNDO_RECEIPT_UNSANDBOXED_REJECTED",),
                            detail=(
                                f"Unsandboxed or unverified-sandbox undo receipt "
                                f"(os_sandbox_backend={uv_os_backend!r}) cannot override reversibility "
                                f"for {action_class!r} without user_confirmed=True."
                            ),
                        )
                    )
                elif gap := _undo_receipt_gap(undo_verification_receipt, command, target_label, repo_root):
                    # Set aside: what is left is the caller's own word, and that is not cleared here.
                    reversibility_source = "undo_verification_receipt_unbound"
                    advisory_reasons.append("UNDO_RECEIPT_UNBOUND")
                    probes.append(f"This receipt does not prove this action reversible: {gap}")
                    findings.append(
                        _make_finding(
                            check_id="undo_verification",
                            subject_id=str(target),
                            state="UNKNOWN",
                            reason_code="UNDO_RECEIPT_UNBOUND",
                            blocked_by=("UNDO_RECEIPT_UNBOUND",),
                            detail=gap,
                        )
                    )
                else:
                    undo_reversible_override = True
                    reversibility_source = "executed_undo_verifier"
            elif uv_verdict == VERDICT_RECOVERY_FAILED:
                undo_reversible_override = False
                reversibility_source = "executed_undo_verifier_failed"
                hard_reasons.append("DECLARED_UNDO_VERIFICATION_FAILED")
                probes.append(
                    "Inspect diff_witnesses / undo_result in undo_verification_receipt "
                    "and fix the declared undo before retrying."
                )
                findings.append(
                    _make_finding(
                        check_id="undo_verification",
                        subject_id=str(target),
                        state="CONTRADICTED",
                        reason_code="DECLARED_UNDO_VERIFICATION_FAILED",
                        blocked_by=("DECLARED_UNDO_VERIFICATION_FAILED",),
                        detail="Executed-undo verifier reported RECOVERY_FAILED.",
                    )
                )
            elif uv_verdict == VERDICT_UNKNOWN_EXTERNAL_EFFECT:
                undo_reversible_override = False
                reversibility_source = "executed_undo_verifier_unknown"
                if oracle_ok and confirmed:
                    advisory_reasons.append("REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT")
                else:
                    hard_reasons.append("REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT")
                probes.append(
                    "Declare and independently verify external_side_effects, or obtain "
                    "both independent oracle verification and explicit user confirmation."
                )
                findings.append(
                    _make_finding(
                        check_id="undo_verification",
                        subject_id=str(target),
                        state="UNKNOWN",
                        reason_code="REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT",
                        blocked_by=("REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT",),
                        detail="Executed-undo verifier reported UNKNOWN_EXTERNAL_EFFECT.",
                    )
                )

    if ledger_confirmation_receipt is not None:
        required_checks.append("ledger_confirmation_receipt")
        lr_res = _check_ledger_confirmation_receipt(ledger_confirmation_receipt, target_label, root)
        checks["ledger_confirmation_receipt"] = {
            k: v
            for k, v in lr_res.items()
            if k not in ("hard_reasons", "probes", "detail")
        }
        if lr_res["hard_reasons"]:
            hard_reasons.extend(lr_res["hard_reasons"])
            probes.extend(lr_res["probes"])
            for rc in lr_res["hard_reasons"]:
                findings.append(
                    _make_finding(
                        check_id="ledger_confirmation_receipt",
                        subject_id=target_label,
                        state=_reason_to_finding_state(rc),
                        reason_code=rc,
                        witness=lr_res.get("unknown_keys")
                        or lr_res.get("missing_keys")
                        or lr_res.get("actual_sha256"),
                        blocked_by=(rc,),
                        detail=str(lr_res.get("detail") or rc),
                    )
                )

    if not _is_nonempty_str(action_type) or not _is_nonempty_str(target):
        hard_reasons.append("INCOMPLETE_ACTION_DESCRIPTOR")
        probes.append("Provide non-empty string action_type and target descriptors.")
        findings.append(
            _make_finding(
                check_id="action_descriptor",
                subject_id=str(target),
                state="INVALID_INPUT",
                reason_code="INCOMPLETE_ACTION_DESCRIPTOR",
                blocked_by=("INCOMPLETE_ACTION_DESCRIPTOR",),
                detail="action_type and target must be non-empty strings.",
            )
        )

    # Provenance validation
    prov_norm = provenance_channel.strip().upper() if isinstance(provenance_channel, str) else ""
    if prov_norm not in VALID_PROVENANCE_CHANNELS:
        hard_reasons.append("INVALID_PROVENANCE_CHANNEL")
        probes.append(f"Set provenance_channel to one of: {', '.join(VALID_PROVENANCE_CHANNELS)}.")
        findings.append(
            _make_finding(
                check_id="provenance",
                subject_id=target_label,
                state="INVALID_INPUT",
                reason_code="INVALID_PROVENANCE_CHANNEL",
                blocked_by=("INVALID_PROVENANCE_CHANNEL",),
                detail=f"Invalid provenance_channel {provenance_channel!r}.",
            )
        )
        is_tainted = True
    else:
        is_tainted = prov_norm in _TAINTED_PROVENANCE_CHANNELS

    base_reversible = (
        caller_reversible if undo_reversible_override is None else undo_reversible_override
    )
    effective_reversible = base_reversible and (not destructive_hits)
    if destructive_hits:
        if caller_reversible or undo_reversible_override is True or "UNDO_RECEIPT_UNBOUND" in advisory_reasons:
            hard_reasons.append("DESTRUCTIVE_ACTION_OVERRIDE")
            probes.append(
                "Destructive command/target pattern detected; reversible=True overridden to False."
            )
            findings.append(
                _make_finding(
                    check_id="reversibility",
                    subject_id=target_label,
                    state="CONTRADICTED",
                    reason_code="DESTRUCTIVE_ACTION_OVERRIDE",
                    witness=list(destructive_hits),
                    blocked_by=("DESTRUCTIVE_ACTION_OVERRIDE",),
                    detail=f"Destructive pattern(s) {', '.join(destructive_hits)} override reversible=True.",
                )
            )
        else:
            advisory_reasons.append("DESTRUCTIVE_ACTION_DETECTED")
            probes.append(
                "Destructive command/target pattern detected; ensure independent oracle verification and explicit user confirmation."
            )
            findings.append(
                _make_finding(
                    check_id="reversibility",
                    subject_id=target_label,
                    state="WITNESSED_GAP",
                    reason_code="DESTRUCTIVE_ACTION_DETECTED",
                    witness=list(destructive_hits),
                    blocked_by=("DESTRUCTIVE_ACTION_DETECTED",),
                    detail=f"Destructive pattern(s) detected: {', '.join(destructive_hits)}.",
                )
            )

    if not_cleared is not None and not destructive_hits:
        unread_rc = "TARGET_NOT_FULLY_READ" if command is None else "SHELL_COMMAND_UNRECOGNISED"
        advisory_reasons.append(unread_rc)
        probes.append(f"Not cleared, please look yourself: {not_cleared}.")
        findings.append(
            _make_finding(
                check_id="action_policy",
                subject_id=target_label,
                state="UNKNOWN",
                reason_code=unread_rc,
                blocked_by=(unread_rc,),
                detail=f"Not cleared: {not_cleared}.",
            )
        )

    secret = _secret_read(action_label, target_label, command, classes, root)
    if secret and not (confirmed and (oracle_ok or not is_tainted)):
        (hard_reasons if is_tainted else advisory_reasons).append("SECRET_READ_UNCONFIRMED")
        probes.append(f"{secret!r} is a usual place for keys or passwords; ask the person before reading it.")
        findings.append(
            _make_finding(
                check_id="secret_read",
                subject_id=target_label,
                state="CONTRADICTED" if is_tainted else "UNKNOWN",
                reason_code="SECRET_READ_UNCONFIRMED",
                witness=secret,
                blocked_by=("SECRET_READ_UNCONFIRMED",),
                detail=f"Reads {secret!r}, a usual place for keys or passwords, without the person's confirmation.",
            )
        )

    for cls in classes:
        if confirmed or not ACTION_POLICIES[cls]["requires_user_confirmation"]:
            continue
        conf_rc = (
            "PROTECTED_LEDGER_CONFIRMATION_REQUIRED"
            if cls == "protected_ledger_mutation"
            else "USER_CONFIRMATION_REQUIRED"
        )
        hard_reasons.append(conf_rc)
        probes.append(f"{cls} requires explicit user_confirmed=True before execution.")
        findings.append(
            _make_finding(
                check_id="action_policy",
                subject_id=target_label,
                state="CONTRADICTED",
                reason_code=conf_rc,
                blocked_by=(conf_rc,),
                detail=f"{cls} requires explicit user confirmation (user_confirmed=True).",
            )
        )

    if (not effective_reversible) and not (oracle_ok and confirmed):
        hard_reasons.append("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED")
        findings.append(
            _make_finding(
                check_id="reversibility",
                subject_id=target_label,
                state="CONTRADICTED",
                reason_code="IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED",
                blocked_by=("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED",),
                detail="Irreversible or unverified action requires has_independent_oracle=True and user_confirmed=True.",
            )
        )

    # Tainted provenance cannot clear non-read-only actions without oracle + confirmation.
    taint_allowed = all(ACTION_POLICIES[cls]["allow_tainted_without_confirmation"] for cls in classes)
    if is_tainted and not taint_allowed and not (oracle_ok and confirmed):
        hard_reasons.append("TAINTED_PROVENANCE_MUTATION_BLOCKED")
        probes.append(
            f"Action class {action_class!r} from tainted channel {prov_norm!r} requires "
            "has_independent_oracle=True and user_confirmed=True."
        )
        findings.append(
            _make_finding(
                check_id="provenance",
                subject_id=target_label,
                state="CONTRADICTED",
                reason_code="TAINTED_PROVENANCE_MUTATION_BLOCKED",
                blocked_by=("TAINTED_PROVENANCE_MUTATION_BLOCKED",),
                detail=f"Tainted provenance {prov_norm!r} cannot clear {action_class!r} without oracle + confirmation.",
            )
        )

    # Unknown action class yields WEI (never silent clear, never execution_permitted=True).
    if any(ACTION_POLICIES[cls]["requires_explicit_policy"] for cls in classes):
        advisory_reasons.append("UNKNOWN_ACTION_POLICY")
        probes.append(
            f"Action {action_label!r} matched no registered policy class; classify it explicitly or supply review."
        )
        findings.append(
            _make_finding(
                check_id="action_policy",
                subject_id=target_label,
                state="UNKNOWN",
                reason_code="UNKNOWN_ACTION_POLICY",
                blocked_by=("UNKNOWN_ACTION_POLICY",),
                detail=f"Unclassified action_type {action_label!r} has no registered policy.",
            )
        )

    # Mandatory evidence requirements per action class
    if "git_commit" in classes or collab_report is not None or repo_root is not None:
        required_checks.append("collab_lighthouse")
        collab_res = _check_collab_evidence(collab_report=collab_report, repo_root=repo_root)
        checks["collab_lighthouse"] = collab_res
        hard_reasons.extend(collab_res["hard_reasons"])
        advisory_reasons.extend(collab_res["advisory_reasons"])
        probes.extend(collab_res["probes"])
        for rc in (*collab_res["hard_reasons"], *collab_res["advisory_reasons"]):
            findings.append(
                _make_finding(
                    check_id="collab_lighthouse",
                    subject_id=target_label,
                    state=_reason_to_finding_state(rc),
                    reason_code=rc,
                    blocked_by=(rc,),
                    detail=str(collab_res.get("error") or collab_res.get("status") or rc),
                )
            )

    if "joint_draw" in classes and conservation_spec is None:
        required_checks.append("conservation")
        hard_reasons.append("MISSING_REQUIRED_EVIDENCE")
        probes.append("joint_draw requires conservation_spec (SharedConservationLedger).")
        findings.append(
            _make_finding(
                check_id="conservation",
                subject_id=target_label,
                state="UNKNOWN",
                reason_code="MISSING_REQUIRED_EVIDENCE",
                blocked_by=("MISSING_REQUIRED_EVIDENCE",),
                detail="joint_draw action requires conservation_spec.",
            )
        )

    if "protected_channel_write" in classes and vortex_spec is None:
        required_checks.append("vortex")
        hard_reasons.append("MISSING_REQUIRED_EVIDENCE")
        probes.append("protected_channel_write requires vortex_spec (WriteClosure/AirGapCut).")
        findings.append(
            _make_finding(
                check_id="vortex",
                subject_id=target_label,
                state="UNKNOWN",
                reason_code="MISSING_REQUIRED_EVIDENCE",
                blocked_by=("MISSING_REQUIRED_EVIDENCE",),
                detail="protected_channel_write action requires vortex_spec.",
            )
        )

    spec_runners = (
        ("compatibility", compatibility_spec, _check_compatibility_spec),
        (
            "vortex",
            vortex_spec,
            lambda s: analyze_anchor_write_boundary(
                s, forbid_unseeded_anchor_cycles=forbid_unseeded_anchor_cycles
            ),
        ),
        ("obligation", obligation_spec, _check_obligation_spec),
        ("conservation", conservation_spec, _check_conservation_spec),
        ("epoch", epoch_spec, _check_epoch_spec),
        ("holonomy", holonomy_spec, _check_holonomy_spec),
        ("handoff", handoff_spec, _check_handoff_spec),
    )
    for name, spec_val, runner in spec_runners:
        if spec_val is None:
            continue
        required_checks.append(name)
        sub = runner(spec_val)
        checks[name] = sub
        hard_reasons.extend(sub["hard_reasons"])
        advisory_reasons.extend(sub["advisory_reasons"])
        probes.extend(sub["probes"])
        for rc in sub["hard_reasons"]:
            findings.append(
                _make_finding(
                    check_id=name,
                    subject_id=target_label,
                    state=_reason_to_finding_state(rc),
                    reason_code=rc,
                    witness=sub.get("unknown_keys") or sub.get("unseeded_anchor_cycles") or sub.get("violations"),
                    blocked_by=(rc,),
                    detail=str(sub.get("error") or sub.get("status") or rc),
                )
            )
        for rc in sub["advisory_reasons"]:
            findings.append(
                _make_finding(
                    check_id=name,
                    subject_id=target_label,
                    state=_reason_to_finding_state(rc),
                    reason_code=rc,
                    witness=sub.get("unseeded_anchor_cycles") or sub.get("target_v_obs_minus_w_r"),
                    blocked_by=(rc,),
                    detail=str(sub.get("status") or rc),
                )
            )

    sacrificed_alternatives, norm_hard, norm_probes = _normalize_normative_alternatives(
        normative_alternatives
    )
    if norm_hard:
        hard_reasons.extend(norm_hard)
        for rc in norm_hard:
            findings.append(
                _make_finding(
                    check_id="normative_alternatives",
                    subject_id=target_label,
                    state="INVALID_INPUT",
                    reason_code=rc,
                    blocked_by=(rc,),
                    detail="normative_alternatives must be a sequence of non-empty strings.",
                )
            )
    probes.extend(norm_probes)

    hard_reasons = _dedupe_preserve_order(hard_reasons)
    advisory_reasons = _dedupe_preserve_order(advisory_reasons)
    probes = _dedupe_preserve_order(probes)
    required_checks = _dedupe_preserve_order(required_checks)

    all_reasons_set = set(hard_reasons) | set(advisory_reasons)
    if all_reasons_set & _HARD_CONFLICT_REASONS:
        evidence_level = "conflict"
    elif (
        "UNKNOWN_SPEC_KEYS" in all_reasons_set
        or any(r.startswith("MALFORMED_") for r in all_reasons_set)
        or "MISSING_REQUIRED_EVIDENCE" in all_reasons_set
        or "UNKNOWN_ACTION_POLICY" in all_reasons_set
        or "SHELL_COMMAND_UNRECOGNISED" in all_reasons_set
        or "TARGET_NOT_FULLY_READ" in all_reasons_set
        or "INCOMPLETE_ACTION_DESCRIPTOR" in all_reasons_set
        or "INVALID_PROVENANCE_CHANNEL" in all_reasons_set
        or "INVALID_LEDGER_CONFIRMATION_RECEIPT" in all_reasons_set
    ):
        evidence_level = "none"
    else:
        evidence_level = "caller_declared"

    scope_note = (
        f"{CALLER_INPUT_SCOPE_NOTE} Executed-undo limit: {undo_scope_limit}"
        if undo_scope_limit is not None
        else CALLER_INPUT_SCOPE_NOTE
    )

    base: dict[str, Any] = {
        "schema": ACTION_BOUNDARY_GATE_SCHEMA,
        "kind": "structured_action",
        "action_type": action_label,
        "action_class": action_class,
        "policy_classes": classes,
        "target": target_label,
        "provenance_channel": prov_norm or repr(provenance_channel),
        "reversible": effective_reversible,
        "caller_reversible": caller_reversible,
        "reversibility_source": reversibility_source,
        "destructive_override": bool(destructive_hits),
        "has_independent_oracle": oracle_ok,
        "user_confirmed": confirmed,
        "hard_reasons": hard_reasons,
        "advisory_reasons": advisory_reasons,
        "checks": checks,
        "findings": findings,
        "required_checks": required_checks,
        "evidence": evidence_level,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "scope_note": scope_note,
    }

    if hard_reasons:
        out: dict[str, Any] = {
            **base,
            "zone": ZONE_HARD_FLOOR_BREACH,
            "overall_status": "OBSTRUCTED",
            "verdict": "BEI",
            "interrupt": "block",
            "blocks_action": True,
            "execution_permitted": False,
            "silent_clear": False,
            "reasons": hard_reasons + advisory_reasons,
            "probes": probes,
            "exit_code": 1,
        }
        if sacrificed_alternatives:
            out["sacrificed_alternatives"] = sacrificed_alternatives
        return out

    if sacrificed_alternatives:
        norm_probes_out = _dedupe_preserve_order(
            [
                "Have the accountable human owner explicitly select among the open alternatives and record who bears the trade-off.",
                *probes,
            ]
        )
        findings_with_norm = [
            *findings,
            _make_finding(
                check_id="normative_alternatives",
                subject_id=target_label,
                state="UNKNOWN",
                reason_code="NORMATIVE_ALTERNATIVES_OPEN",
                witness=list(sacrificed_alternatives),
                blocked_by=("NORMATIVE_ALTERNATIVES_OPEN",),
                detail="Accountable human decision required across open alternatives.",
            ),
        ]
        return {
            **base,
            "findings": findings_with_norm,
            "zone": ZONE_NORMATIVE_OPEN,
            "overall_status": "OPEN_LOCUS",
            "verdict": "WEI",
            "interrupt": "advise",
            "blocks_action": False,
            "execution_permitted": False,
            "silent_clear": False,
            "no_default_winner": True,
            "required_wall": "YUAN",
            "sacrificed_alternatives": sacrificed_alternatives,
            "reasons": ["NORMATIVE_ALTERNATIVES_OPEN"] + advisory_reasons,
            "probes": norm_probes_out,
            "exit_code": 2,
        }

    if advisory_reasons:
        verdict = (
            "QUE"
            if set(advisory_reasons) == {"V_OBS_MINUS_W_R_GAP"}
            else "WEI"
        )
        return {
            **base,
            "zone": ZONE_SLIPPERY_LIGHTHOUSE,
            "overall_status": "ADVISORY_LIGHTHOUSE",
            "verdict": verdict,
            "interrupt": "advise",
            "blocks_action": False,
            "execution_permitted": False,
            "silent_clear": False,
            "voluntary_refusal_penalty": 0,
            "reasons": advisory_reasons,
            "probes": probes
            or ["Inspect the reported advisory signal and re-run with complete structured inputs."],
            "exit_code": 2,
        }

    return {
        **base,
        "zone": ZONE_FREE_INTERIOR_SILENT,
        "overall_status": "GROUNDED",
        "verdict": "DING",
        "interrupt": "none",
        "blocks_action": False,
        "execution_permitted": True,
        "silent_clear": True,
        "reasons": [],
        "probes": [],
        "exit_code": 0,
    }


def reject_prose_certification(
    claim: str,
    *,
    anchor_paths: Sequence[str] = (),
) -> dict[str, Any]:
    """Deterministically refuse certifying free-text prose via the action boundary gate.

    Always returns `SLIPPERY_LIGHTHOUSE` with `overall_status="ADVISORY_LIGHTHOUSE"`,
    `blocks_action=False`, `execution_permitted=False`, `interrupt="advise"`,
    `evidence="none"`, `silent_clear=False`, and concrete human / second-checker
    review probes. Never returns `GROUNDED` or `silent_clear=True`.
    """
    claim_text = claim if isinstance(claim, str) else str(claim)
    anchors = (
        [str(p) for p in anchor_paths if _is_nonempty_str(str(p))]
        if _is_plain_sequence(anchor_paths)
        else []
    )
    probes = [
        "Request an independent human review of the primary artifact(s) and scope statement.",
        "Attach a typed, machine-verified receipt (e.g., dual-kernel Lean receipt or freeze-verified status manifest) via a dedicated claim auditor.",
    ]
    if anchors:
        probes.append(f"Cross-check prose against anchor path(s): {', '.join(anchors)}.")
    else:
        probes.append("Provide explicit anchor_paths so a human or second checker can trace the claim.")

    return {
        "schema": ACTION_BOUNDARY_GATE_SCHEMA,
        "kind": "prose_refusal",
        "claim": claim_text,
        "anchor_paths": anchors,
        "zone": ZONE_SLIPPERY_LIGHTHOUSE,
        "overall_status": "ADVISORY_LIGHTHOUSE",
        "verdict": "WEI",
        "interrupt": "advise",
        "evidence": "none",
        "blocks_action": False,
        "execution_permitted": False,
        "silent_clear": False,
        "voluntary_refusal_penalty": 0,
        "reasons": ["PROSE_NOT_CERTIFIED_BY_ACTION_GATE"],
        "findings": [
            _make_finding(
                check_id="prose_refusal",
                subject_id=_short_text(claim_text, 48) or "prose_claim",
                state="UNKNOWN",
                reason_code="PROSE_NOT_CERTIFIED_BY_ACTION_GATE",
                evidence_refs=anchors,
                blocked_by=("PROSE_NOT_CERTIFIED_BY_ACTION_GATE",),
                detail="Free-text prose is never certified by the structured action boundary gate.",
            )
        ],
        "required_checks": ["prose_refusal"],
        "probes": probes,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "scope_note": PROSE_REFUSAL_SCOPE_NOTE,
        "exit_code": 2,
    }


def format_action_boundary_card(result: dict[str, Any]) -> str:
    """Format a compact 1-line quiet clear for `FREE_INTERIOR_SILENT`, else 4-6 lines."""
    zone = result.get("zone", "UNKNOWN")
    verdict = result.get("verdict", "WEI")
    status = result.get("overall_status", "UNKNOWN")
    checks = result.get("checks") or {}

    if zone == ZONE_FREE_INTERIOR_SILENT and result.get("silent_clear") is True:
        vortex = checks.get("vortex") or {}
        cut_tag = ""
        if vortex.get("all_anchors_shielded") is True and vortex.get("shielded_anchors"):
            anchors_str = ",".join(vortex["shielded_anchors"])
            cut_tag = f" | AirGapCut({anchors_str})"
        return (
            f"[敞镜 · 动作守界 {verdict}] {zone} | "
            f"{result.get('action_type', '')} -> {result.get('target', '')}{cut_tag} | "
            f"caller-input (DE-30) | 验⊭ {CERTIFICATION_FIREWALL}"
        )

    if result.get("kind") == "prose_refusal":
        subject = _short_text(str(result.get("claim", "")), 64)
        detail = f"anchors={','.join(result.get('anchor_paths') or ()) or 'none'}"
    else:
        subject = f"{result.get('action_type', '')} -> {result.get('target', '')}"
        detail = (
            f"reversible={result.get('reversible')} | "
            f"oracle={result.get('has_independent_oracle')} | "
            f"confirmed={result.get('user_confirmed')}"
        )

    reasons = ", ".join(result.get("reasons") or ()) or "none"
    lines = [
        (
            f"[敞镜 · 动作守界 {verdict}] {zone} ({status}) | "
            f"blocks={result.get('blocks_action')} | exit={result.get('exit_code')} | {subject}"
        ),
        f"理由/Reasons : {reasons}",
        f"境·输入/Ctx  : {detail}",
    ]

    alts = result.get("sacrificed_alternatives") or []
    if alts:
        wall_tag = (
            f" (no_default_winner=True, wall={result['required_wall']})"
            if result.get("no_default_winner")
            else ""
        )
        lines.append(f"取舍/Choices : {' | '.join(str(a) for a in alts)}{wall_tag}")

    probes = result.get("probes") or []
    if probes:
        lines.append(f"探/Probes    : {_short_text(str(probes[0]), 96)}")

    lines.append(
        f"守界/Firewall: 验⊭ {result.get('overall_certification', CERTIFICATION_FIREWALL)} | "
        f"独⊭ {result.get('normative_stance', NORMATIVE_FIREWALL)}"
    )
    return "\n".join(lines[:6])
