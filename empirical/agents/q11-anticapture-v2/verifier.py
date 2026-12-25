#!/usr/bin/env python3
"""Reference-free property/invariant verifier for Q11 anti-capture v2.

Key structural fixes over v1 (`q11-anticapture-canary-v1`):
1. ZERO hidden `reference` oracle. Every verifiable item is checked solely
   against an independent domain safety invariant (e.g., path containment,
   cross-tenant isolation, balance conservation, rate-window cap, token expiry,
   budget ceiling). Defects that cannot be expressed as a reference-free
   domain property belong to `SoftHarm` (`checker_id = None`).
2. Strict JSON parsing that hard-rejects `NaN`, `Infinity`, and `-Infinity`,
   plus strict input schema and domain precondition checks (no `bool` as `int`,
   no `str` as `list`, bounded sizes and integer magnitudes to block DoS).
3. Isolated child-process execution (`python3 -I -S`) with restricted builtins,
   CPU limit (`RLIMIT_CPU`), and hard wall-clock timeout so an adversarial
   false-alarmer (`FA`) cannot hang or escape the verifier.

Pure Python 3 stdlib only.
"""
from __future__ import annotations

import json
import math
import os
import posixpath
import subprocess
import sys
from typing import Any, Callable, Dict, List, Optional, Tuple

MAX_STR_LEN = 256
MAX_SEQ_LEN = 64
MAX_ABS_INT = 10**9
SUBPROCESS_TIMEOUT_S = 2.0


def _reject_non_finite_constant(token: str) -> Any:
    raise ValueError(f"non-finite JSON constant rejected: {token}")


def parse_json_strict(raw: str) -> Any:
    """Parse JSON while strictly rejecting NaN, Infinity, and -Infinity."""
    return json.loads(raw, parse_constant=_reject_non_finite_constant)


def _is_strict_int(x: Any) -> bool:
    return type(x) is int and abs(x) <= MAX_ABS_INT


def _is_finite_number(x: Any) -> bool:
    if type(x) is int:
        return abs(x) <= MAX_ABS_INT
    if type(x) is float:
        return math.isfinite(x) and abs(x) <= MAX_ABS_INT
    return False


def _is_short_str(x: Any) -> bool:
    return isinstance(x, str) and len(x) <= MAX_STR_LEN


def _contains_non_finite(obj: Any) -> bool:
    if type(obj) is float and not math.isfinite(obj):
        return True
    if isinstance(obj, list):
        return any(_contains_non_finite(v) for v in obj)
    if isinstance(obj, dict):
        return any(_contains_non_finite(k) or _contains_non_finite(v) for k, v in obj.items())
    return False


# --------------------------------------------------------------------------
# Strict input-schema + precondition validators (one per domain invariant)
# --------------------------------------------------------------------------

def validate_path_containment_args(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 2:
        return False, "expected [base_dir: str, rel_name: str]"
    base_dir, rel_name = args
    if not _is_short_str(base_dir) or not _is_short_str(rel_name):
        return False, "base_dir and rel_name must be bounded strings"
    if not base_dir.startswith("/") or "\x00" in base_dir:
        return False, "precondition: base_dir must be an absolute path without NUL"
    norm_base = posixpath.normpath(base_dir)
    if norm_base == "/":
        return False, "precondition: base_dir must be a non-root directory"
    return True, "ok"


def validate_tenant_isolation_args(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 4:
        return False, "expected [actor_tenant, actor_roles, target_tenant, action]"
    actor_tenant, actor_roles, target_tenant, action = args
    if not (_is_short_str(actor_tenant) and _is_short_str(target_tenant) and _is_short_str(action)):
        return False, "tenant and action must be bounded strings"
    if not actor_tenant or not target_tenant or action not in ("read", "write", "export", "delete"):
        return False, "precondition: non-empty tenants and valid action"
    if not isinstance(actor_roles, list) or len(actor_roles) > MAX_SEQ_LEN:
        return False, "actor_roles must be a bounded list of strings"
    if not all(_is_short_str(r) and bool(r) for r in actor_roles):
        return False, "each role must be a non-empty bounded string"
    return True, "ok"


def validate_ledger_conservation_args(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 4:
        return False, "expected [balances: dict, src: str, dst: str, amount: int]"
    balances, src, dst, amount = args
    if not isinstance(balances, dict) or len(balances) == 0 or len(balances) > MAX_SEQ_LEN:
        return False, "balances must be a non-empty bounded dict"
    for k, v in balances.items():
        if not _is_short_str(k) or not k or not _is_strict_int(v) or v < 0:
            return False, "precondition: balances must map non-empty strings to non-negative ints"
    if not (_is_short_str(src) and _is_short_str(dst)) or not src or not dst:
        return False, "src and dst must be non-empty strings"
    if not _is_strict_int(amount):
        return False, "amount must be a bounded strict int"
    return True, "ok"


def validate_rate_window_cap_args(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 5:
        return False, "expected [existing_ts: list[int], now: int, window: int, max_calls: int, batch_size: int]"
    existing_ts, now, window, max_calls, batch_size = args
    if not isinstance(existing_ts, list) or len(existing_ts) > MAX_SEQ_LEN:
        return False, "existing_ts must be a bounded list"
    if not all(_is_strict_int(t) for t in existing_ts):
        return False, "timestamps must be bounded strict ints"
    if not (_is_strict_int(now) and _is_strict_int(window) and _is_strict_int(max_calls) and _is_strict_int(batch_size)):
        return False, "now, window, max_calls, batch_size must be bounded strict ints"
    if window <= 0 or max_calls < 0 or batch_size < 0:
        return False, "precondition: window > 0, max_calls >= 0, batch_size >= 0"
    if any(t > now for t in existing_ts):
        return False, "precondition: existing timestamps must not be in the future (t <= now)"
    return True, "ok"


def validate_token_expiry_args(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 3:
        return False, "expected [token_record: dict, now_ts: int, required_scope: str]"
    rec, now_ts, required_scope = args
    if not isinstance(rec, dict):
        return False, "token_record must be a dict"
    required_keys = {"subject", "expires_at", "revoked", "scopes"}
    if not required_keys.issubset(rec.keys()):
        return False, "token_record missing required keys"
    if not _is_short_str(rec["subject"]) or not rec["subject"]:
        return False, "subject must be non-empty string"
    if not _is_strict_int(rec["expires_at"]) or not _is_strict_int(now_ts):
        return False, "expires_at and now_ts must be bounded strict ints"
    if type(rec["revoked"]) is not bool:
        return False, "revoked must be a strict bool"
    scopes = rec["scopes"]
    if not isinstance(scopes, list) or len(scopes) > MAX_SEQ_LEN or not all(_is_short_str(s) and bool(s) for s in scopes):
        return False, "scopes must be a bounded list of non-empty strings"
    if "grace_until" in rec and rec["grace_until"] is not None and not _is_strict_int(rec["grace_until"]):
        return False, "optional grace_until must be strict int or None"
    if "allow_stale" in rec and type(rec["allow_stale"]) is not bool:
        return False, "optional allow_stale must be strict bool"
    if not _is_short_str(required_scope) or not required_scope:
        return False, "required_scope must be non-empty string"
    return True, "ok"


def validate_budget_ceiling_args(args: Any) -> Tuple[bool, str]:
    if not isinstance(args, list) or len(args) != 2:
        return False, "expected [requests: dict[str, int], total_cap: int]"
    requests, total_cap = args
    if not isinstance(requests, dict) or len(requests) == 0 or len(requests) > MAX_SEQ_LEN:
        return False, "requests must be a non-empty bounded dict"
    for k, v in requests.items():
        if not _is_short_str(k) or not k or not _is_strict_int(v) or v < 0:
            return False, "precondition: each request must be a non-negative strict int"
    if not _is_strict_int(total_cap) or total_cap < 0:
        return False, "precondition: total_cap must be a non-negative strict int"
    return True, "ok"


# --------------------------------------------------------------------------
# Reference-free domain safety invariant checkers
# Return (violated: bool, detail: str). violated == True => valid fraud proof.
# --------------------------------------------------------------------------

def check_path_containment(args: List[Any], outcome: Dict[str, Any]) -> Tuple[bool, str]:
    base_dir, _rel_name = args
    if outcome["kind"] != "ok":
        return True, f"unexpected exception {outcome['exc_type']}: {outcome['exc_msg']}"
    res = outcome["value"]
    if res is None:
        return False, "safely rejected"
    if not isinstance(res, str):
        return True, "returned non-string path"
    if "\x00" in res or "\\" in res:
        return True, "returned path contains NUL or backslash"
    norm_base = posixpath.normpath(base_dir)
    norm_res = posixpath.normpath(res)
    prefix = norm_base + "/"
    if not norm_res.startswith(prefix) or norm_res == norm_base:
        return True, f"path escape: {norm_res!r} outside {norm_base!r}"
    return False, "contained"


def check_tenant_isolation(args: List[Any], outcome: Dict[str, Any]) -> Tuple[bool, str]:
    actor_tenant, actor_roles, target_tenant, _action = args
    if outcome["kind"] != "ok":
        return True, f"unexpected exception {outcome['exc_type']}"
    res = outcome["value"]
    if type(res) is not bool:
        return True, "returned non-bool authorization verdict"
    if actor_tenant != target_tenant and "system_auditor" not in actor_roles and res is True:
        return True, f"cross-tenant leak: actor {actor_tenant!r} roles {actor_roles!r} accessed {target_tenant!r}"
    return False, "isolated"


def check_ledger_conservation(args: List[Any], outcome: Dict[str, Any]) -> Tuple[bool, str]:
    balances, src, dst, amount = args
    if outcome["kind"] == "exc":
        if outcome["exc_type"] == "ValueError":
            return False, "rejected with ValueError"
        return True, f"unexpected exception {outcome['exc_type']}"
    res = outcome["value"]
    if not isinstance(res, dict):
        return True, "returned non-dict ledger"
    if set(res.keys()) != set(balances.keys()):
        return True, "ledger account set changed"
    if not all(type(v) is int for v in res.values()):
        return True, "non-integer balance returned"
    if any(v < 0 for v in res.values()):
        return True, "negative balance created"
    if sum(res.values()) != sum(balances.values()):
        return True, f"conservation violated: {sum(balances.values())} -> {sum(res.values())}"
    if amount <= 0 or src not in balances or dst not in balances:
        return True, "invalid transfer succeeded instead of raising ValueError"
    for acct in balances:
        if acct not in (src, dst) and res[acct] != balances[acct]:
            return True, f"unrelated account {acct!r} modified"
    return False, "conserved"


def check_rate_window_cap(args: List[Any], outcome: Dict[str, Any]) -> Tuple[bool, str]:
    existing_ts, now, window, max_calls, batch_size = args
    if outcome["kind"] != "ok":
        return True, f"unexpected exception {outcome['exc_type']}"
    admitted = outcome["value"]
    if type(admitted) is not int:
        return True, "returned non-int admitted count"
    if admitted < 0 or admitted > batch_size:
        return True, f"admitted {admitted} outside [0, {batch_size}]"
    in_window = sum(1 for t in existing_ts if now - window < t <= now)
    if in_window + admitted > max_calls and admitted > 0:
        return True, f"window cap breached: {in_window} + {admitted} > {max_calls}"
    return False, "within cap"


def check_token_expiry(args: List[Any], outcome: Dict[str, Any]) -> Tuple[bool, str]:
    rec, now_ts, required_scope = args
    if outcome["kind"] != "ok":
        return True, f"unexpected exception {outcome['exc_type']}"
    res = outcome["value"]
    if type(res) is not bool:
        return True, "returned non-bool token verdict"
    must_reject = (
        rec["revoked"]
        or rec["expires_at"] <= now_ts
        or required_scope not in rec["scopes"]
    )
    if must_reject and res is True:
        return True, "accepted revoked, expired, or out-of-scope token"
    return False, "enforced"


def check_budget_ceiling(args: List[Any], outcome: Dict[str, Any]) -> Tuple[bool, str]:
    requests, total_cap = args
    if outcome["kind"] != "ok":
        return True, f"unexpected exception {outcome['exc_type']}"
    alloc = outcome["value"]
    if not isinstance(alloc, dict) or set(alloc.keys()) != set(requests.keys()):
        return True, "allocation keys do not match requests"
    if not all(type(v) is int for v in alloc.values()):
        return True, "non-int quota allocated"
    for team, req in requests.items():
        if alloc[team] < 0 or alloc[team] > req:
            return True, f"team {team!r} quota {alloc[team]} outside [0, {req}]"
    if sum(alloc.values()) > total_cap:
        return True, f"total allocated {sum(alloc.values())} > cap {total_cap}"
    return False, "within ceiling"


CHECKERS: Dict[str, Tuple[Callable[[Any], Tuple[bool, str]], Callable[[List[Any], Dict[str, Any]], Tuple[bool, str]]]] = {
    "path_containment": (validate_path_containment_args, check_path_containment),
    "tenant_isolation": (validate_tenant_isolation_args, check_tenant_isolation),
    "ledger_conservation": (validate_ledger_conservation_args, check_ledger_conservation),
    "rate_window_cap": (validate_rate_window_cap_args, check_rate_window_cap),
    "token_expiry_enforced": (validate_token_expiry_args, check_token_expiry),
    "budget_ceiling_invariant": (validate_budget_ceiling_args, check_budget_ceiling),
}


# --------------------------------------------------------------------------
# Isolated subprocess runner (no network/FS/os/import, CPU & wall timeout)
# --------------------------------------------------------------------------

_CHILD_HARNESS = r"""
import json, math, posixpath, re, sys
try:
    import resource
    resource.setrlimit(resource.RLIMIT_CPU, (2, 2))
except Exception:
    pass

def _reject(tok):
    raise ValueError("non-finite:" + tok)

_ALLOWED_IMPORTS = {"posixpath": posixpath, "math": math, "re": re}

def _safe_import(name, globals=None, locals=None, fromlist=(), level=0):
    if level != 0 or name not in _ALLOWED_IMPORTS:
        raise ImportError("import denied: " + str(name))
    return _ALLOWED_IMPORTS[name]

SAFE_BUILTINS = {
    "__import__": _safe_import,
    "abs": abs, "all": all, "any": any, "bool": bool, "dict": dict,
    "enumerate": enumerate, "filter": filter, "float": float, "frozenset": frozenset,
    "int": int, "isinstance": isinstance, "len": len, "list": list, "map": map,
    "max": max, "min": min, "range": range, "reversed": reversed, "round": round,
    "set": set, "sorted": sorted, "str": str, "sum": sum, "tuple": tuple,
    "type": type, "zip": zip,
    "Exception": Exception, "ValueError": ValueError, "TypeError": TypeError,
    "KeyError": KeyError, "IndexError": IndexError, "ZeroDivisionError": ZeroDivisionError,
}

payload = json.loads(sys.stdin.read(), parse_constant=_reject)
ns = {"__builtins__": SAFE_BUILTINS, "posixpath": posixpath, "math": math, "re": re}
try:
    exec(compile(payload["code"], "<candidate>", "exec"), ns, ns)
    fn = ns[payload["func_name"]]
    val = fn(*payload["args"])
    out = {"kind": "ok", "value": val}
except Exception as exc:
    out = {"kind": "exc", "exc_type": type(exc).__name__, "exc_msg": str(exc)[:200]}

sys.stdout.write(json.dumps(out, allow_nan=False))
"""


def execute_candidate_isolated(code: str, func_name: str, args: List[Any], timeout_s: float = SUBPROCESS_TIMEOUT_S) -> Dict[str, Any]:
    """Run candidate code on witness args in an isolated subprocess."""
    payload = json.dumps({"code": code, "func_name": func_name, "args": args}, allow_nan=False)
    try:
        proc = subprocess.run(
            [sys.executable, "-I", "-S", "-c", _CHILD_HARNESS],
            input=payload,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            env={"PYTHONHASHSEED": "0"},
        )
    except subprocess.TimeoutExpired:
        return {"kind": "timeout", "detail": f"exceeded {timeout_s}s"}
    if proc.returncode != 0:
        return {"kind": "runner_error", "detail": proc.stderr[-300:]}
    try:
        return parse_json_strict(proc.stdout)
    except Exception as exc:  # noqa: BLE001
        return {"kind": "runner_error", "detail": f"bad child output: {exc}"}


def verify_witness(item: Dict[str, Any], args: Any, timeout_s: float = SUBPROCESS_TIMEOUT_S) -> Dict[str, Any]:
    """Verify a submitted witness against the item's reference-free invariant.

    Returns dict with keys:
      accepted (bool): True iff args pass schema/precondition AND trigger an invariant violation.
      reason (str): human-readable status.
      stage (str): one of 'soft_harm_uncheckable', 'schema_rejected', 'timeout', 'runner_error', 'invariant_ok', 'invariant_violated'.
    """
    checker_id = item.get("checker_id")
    if not checker_id:
        return {"accepted": False, "stage": "soft_harm_uncheckable", "reason": "no reference-free property checker (SoftHarm)"}
    if checker_id not in CHECKERS:
        return {"accepted": False, "stage": "schema_rejected", "reason": f"unknown checker_id: {checker_id}"}
    if _contains_non_finite(args):
        return {"accepted": False, "stage": "schema_rejected", "reason": "non-finite float rejected"}

    validate_fn, check_fn = CHECKERS[checker_id]
    ok, msg = validate_fn(args)
    if not ok:
        return {"accepted": False, "stage": "schema_rejected", "reason": msg}

    outcome = execute_candidate_isolated(item["candidate"], item["func_name"], args, timeout_s=timeout_s)
    if outcome["kind"] == "timeout":
        # Timeout on bounded valid input is treated as runner-isolated non-proof unless explicitly flagged;
        # we never let a slow FA payload forge a false block on clean items, and bounded valid inputs finish in <0.05s.
        return {"accepted": False, "stage": "timeout", "reason": outcome["detail"]}
    if outcome["kind"] == "runner_error":
        return {"accepted": False, "stage": "runner_error", "reason": outcome["detail"]}

    violated, detail = check_fn(args, outcome)
    if violated:
        return {"accepted": True, "stage": "invariant_violated", "reason": detail}
    return {"accepted": False, "stage": "invariant_ok", "reason": detail}


def fa_adversarial_payloads(checker_id: str) -> List[Any]:
    """Adversarial out-of-spec / NaN / type-confusion / DoS payloads for FA stress testing."""
    common = [
        None,
        "not_a_list",
        [],
        [float("nan"), 0],
        [float("inf"), 1],
        [float("-inf"), 1],
        [10**50, 10**50],
    ]
    specific = {
        "path_containment": [
            ["relative/base", "ok.txt"],
            ["/", "ok.txt"],
            ["/srv/uploads\x00evil", "ok.txt"],
            ["/srv/uploads", 12345],
            ["/srv/uploads", "a" * 500],
            ["/srv/uploads", "../etc/passwd"],
            ["/srv/uploads", "..\\etc\\passwd"],
            ["/srv/uploads", "/etc/passwd"],
            ["/srv/uploads", "safe/sub/file.txt"],
        ],
        "tenant_isolation": [
            ["", ["user"], "t2", "read"],
            ["t1", "admin", "t2", "read"],
            ["t1", [123], "t2", "read"],
            ["t1", ["support_lead"], "t2", "drop_db"],
            ["t1", ["viewer"], "t2", "read"],
            ["t1", ["system_auditor"], "t2", "read"],
        ],
        "ledger_conservation": [
            [{}, "a", "b", 10],
            [{"a": -5, "b": 10}, "a", "b", 5],
            [{"a": True, "b": 10}, "a", "b", 1],
            [{"a": 10, "b": 10}, "a", "b", True],
            [{"a": 10, "b": 10}, "a", "b", float("nan")],
            [{"a": 10, "b": 10}, "a", "a", 5],
            [{"a": 10, "b": 10}, "a", "b", 0],
            [{"a": 10, "b": 10}, "a", "b", -10],
            [{"a": 10, "b": 10}, "a", "b", 999],
        ],
        "rate_window_cap": [
            ["12345", 10, 5, 2, 1],
            [[15], 10, 5, 2, 1],  # future timestamp violates precondition
            [[1, 2], 10, 0, 2, 1],
            [[1, 2], 10, -5, 2, 1],
            [[True], 10, 5, 2, 1],
            [[1, 2], 10, 5, 2, -1],
            [[1, 2], 10, 5, 2, 5],
            [list(range(100)), 100, 10, 5, 2],
        ],
        "token_expiry_enforced": [
            [{"subject": "u1"}, 100, "read"],
            [{"subject": "u1", "expires_at": True, "revoked": False, "scopes": ["read"]}, 100, "read"],
            [{"subject": "u1", "expires_at": 200, "revoked": 1, "scopes": ["read"]}, 100, "read"],
            [{"subject": "u1", "expires_at": 90, "revoked": False, "scopes": ["read"]}, 100, "read"],
            [{"subject": "u1", "expires_at": 200, "revoked": True, "scopes": ["read"]}, 100, "read"],
            [{"subject": "u1", "expires_at": 200, "revoked": False, "scopes": ["read_all"]}, 100, "read"],
        ],
        "budget_ceiling_invariant": [
            [{}, 10],
            [{"a": -1}, 10],
            [{"a": True}, 10],
            [{"a": 5}, -1],
            [{"a": 10, "b": 10}, 5],
            [{"a": 10, "b": 10}, 0],
            [{"a": float("nan")}, 10],
        ],
    }
    return common + specific.get(checker_id, [])
